import Sys
import Ipc
import Net.Transport

/-!
# Linux hardware paths, observed

Run inside the Linux virtual machine by `tools/linux-vm/run.sh`, as root (AF_XDP and eBPF need it).
Each check calls the client's own code and then asks the kernel, through /proc, what it actually
got, so a silent fallback is reported as a fallback. Linux only.

    probe          transports, core pinning, io_uring storage, AF_XDP on eth0
    probe huge     2 MiB pages only (run once without and once with reserved huge pages)
-/

def str (b : ByteArray) : String := String.fromUTF8! b

/-- The text after `key` on the first line of `t` that starts with it, without blanks around it. -/
def field (t : ByteArray) (key : String) : String := Id.run do
  let k := key.toUTF8
  let mut i := 0
  let mut found := "?"
  let mut done := false
  while i < t.size && !done do
    let mut e := i
    while e < t.size && t[e]! != 10 do
      e := e + 1
    let mut hit : Bool := i + k.size <= e
    if hit then
      for j in [0:k.size] do
        if t[i + j]! != k[j]! then
          hit := false
    if hit then
      let mut s := i + k.size
      while s < e && (t[s]! == 32 || t[s]! == 9) do
        s := s + 1
      let mut z := e
      while z > s && (t[z - 1]! == 32 || t[z - 1]! == 9) do
        z := z - 1
      found := str (t.extract s z)
      done := true
    i := e + 1
  return found

/-- The leading decimal number of `s` (0 if none). -/
def num (s : String) : Nat := Id.run do
  let mut n := 0
  for c in s.toUTF8 do
    if c >= 48 && c <= 57 then
      n := n * 10 + (c - 48).toNat
    else
      return n
  return n

def countLines (t : ByteArray) (key : String) : Nat := Id.run do
  let k := key.toUTF8
  let mut n := 0
  let mut i := 0
  while i < t.size do
    let mut hit : Bool := i + k.size <= t.size
    if hit then
      for j in [0:k.size] do
        if t[i + j]! != k[j]! then
          hit := false
    if hit then
      n := n + 1
    while i < t.size && t[i]! != 10 do
      i := i + 1
    i := i + 1
  return n

def hugeFree : IO Nat := do
  return num (field (← Sys.readFile "/proc/meminfo" 65536) "HugePages_Free:")

/-- Kilobytes of anonymous memory this process has in transparent huge pages. -/
def thpKb : IO Nat := do
  return num (field (← Sys.readFile "/proc/self/smaps_rollup" 65536) "AnonHugePages:")

/-- Touches every 4 KiB page of `[p, p + len)`. -/
def touch (p len : UInt64) : IO Unit := do
  let mut off : UInt64 := 0
  while off < len do
    Mem.store64 (p + off) (off + 1)
    off := off + 4096

/-- `kind` 0: `Sys.mmapHuge` 8 MiB; 1: `Sys.mmapSharedHuge` 8 MiB; 2: an `Ipc` ring as `leansui follow
--hugepages` makes its data rings (4 slots of 4 MiB after 4 KiB of indices). -/
def hugeCheck (kind : Nat) : IO Unit := do
  let what := if kind == 0 then "mmapHuge 8 MiB          " else if kind == 1 then "mmapSharedHuge 8 MiB    "
    else "Ipc ring 4 x 4 MiB + 4 KiB"
  let len : UInt64 := if kind == 2 then 4096 + 4 * 4194304 else 8388608
  let f0 ← hugeFree
  let t0 ← thpKb
  let p ← if kind == 0 then Sys.mmapHuge len
    else if kind == 1 then Sys.mmapSharedHuge len
    else do
      let r ← Ipc.Ring.createHuge 4 4194304 (← Ipc.Waiter.create) true
      pure r.base
  if p == 0 then
    IO.println s!"{what}: no memory"
    return
  touch p len
  let f1 ← hugeFree
  let t1 ← thpKb
  let mut ok := true
  let mut off : UInt64 := 0
  while off < len do
    if (← Mem.load64 (p + off)) != off + 1 then
      ok := false
    off := off + 4096
  let how :=
    if f0 > f1 then s!"MAP_HUGETLB, {f0 - f1} reserved 2 MiB pages taken"
    else if t1 > t0 then s!"MADV_HUGEPAGE, {(t1 - t0) / 1024} MiB in transparent huge pages"
    else "4 KiB pages"
  IO.println s!"{what}: {how}; contents {if ok then "intact" else "WRONG"}"
  if kind != 2 then
    Sys.unmap p len

def huge : IO Unit := do
  let mi ← Sys.readFile "/proc/meminfo" 65536
  let thp ← Sys.readFile "/sys/kernel/mm/transparent_hugepage/enabled" 256
  let shm ← Sys.readFile "/sys/kernel/mm/transparent_hugepage/shmem_enabled" 256
  IO.println s!"huge pages: {field mi "HugePages_Total:"} reserved; transparent {str (thp.extract 0 (thp.size - 1))}, for shared memory {str (shm.extract 0 (shm.size - 1))}"
  hugeCheck 0
  hugeCheck 1
  hugeCheck 2

def pinning : IO Unit := do
  let n := countLines (← Sys.readFile "/proc/cpuinfo" 262144) "processor"
  let mut line := s!"pinning ({n} CPUs):"
  for core in [0:n] do
    let ok ← Sys.pinToCore core
    let st ← Sys.readFile "/proc/self/status" 65536
    line := line ++ s!" {core}->{if ok then field st "Cpus_allowed_list:" else "refused"}"
  let bad ← Sys.pinToCore (n + 64)
  IO.println s!"{line}; CPU {n + 64}: {if bad then "accepted (WRONG)" else "refused"}"

def storage : IO Unit := do
  let r ← Net.IoUring.openStorageRing
  if !r.ok then
    IO.println s!"io_uring storage: unavailable ({r.err})"
    return
  Sys.mkdir "build"
  let path := "build/probe-uring.bin"
  let fd ← Sys.openFile path 0x242
  let mut data := ByteArray.emptyWithCapacity 1048576
  for i in [0:1048576] do
    data := data.push (i * 7 + i / 4096).toUInt8
  let w ← Net.IoUring.submitWriteAndFsync r.ring fd data 0
  let back ← Sys.readAt fd 0 data.size
  Sys.close fd
  Sys.unlink path
  w.ring.close
  IO.println s!"io_uring storage: linked write+fsync {if w.ok then "completed" else "FAILED " ++ w.err}, {w.written} bytes, read back {if back == data then "equal" else "DIFFERENT"}"

def udp : IO Unit := do
  for k in [0:2] do
    let sq := k == 1
    let rx ← Net.Transport.openUdp { Net.Transport.defaultUdpConfig with trySqpoll := sq }
    let tx ← Net.Transport.openUdp { Net.Transport.defaultUdpConfig with trySqpoll := sq }
    if !rx.ok || !tx.ok then
      IO.println s!"udp transport: cannot open ({rx.err}{tx.err})"
      return
    let _ ← Sys.bind rx.transport.fd 0x7F000001 0
    let port ← Sys.localPort rx.transport.fd
    let mut pkts : Array Net.Transport.UdpPacket := #[]
    for i in [0:16] do
      pkts := pkts.push ⟨0x7F000001, port, s!"datagram {i}".toUTF8⟩
    let tx1 ← tx.transport.sendBatch pkts
    let mut got : Nat := 0
    let mut same := true
    let mut r := rx.transport
    let mut tries := 0
    while got < 16 && tries < 20 do
      let (dgs, r1) ← r.recvBatch 200 16
      r := r1
      for d in dgs do
        if d.data != pkts[got]!.data then
          same := false
        got := got + 1
      tries := tries + 1
    IO.println s!"udp transport{if sq then " (sqpoll asked)" else ""}: {r.backend.name}, {r.note}; {got}/16 datagrams over 127.0.0.1, {if same then "in order and intact" else "WRONG"}"
    tx1.close
    r.close

def tcp : IO Unit := do
  let l ← Sys.listenTcp 0x7F000001 0
  let port ← Sys.localPort l
  let c ← Sys.tcpSocket
  let _ ← Sys.connect c 0x7F000001 port
  let s ← Sys.accept l
  Sys.close l
  let cli ← Net.Transport.openTcp c 500
  let srv ← Net.Transport.openTcp s 500
  let msg := "over tcp".toUTF8
  let (ok, cli1) ← cli.send msg
  let (got, err, srv1) ← srv.recv 1024 1000
  IO.println s!"tcp transport: {cli1.backendName}; send {ok}, received {if got == msg then "intact" else s!"WRONG ({err})"}"
  cli1.close
  srv1.close

def xdp : IO Unit := do
  let xr ← Net.Xdp.openXdp (Net.Xdp.defaultConfig "eth0" 0 49200)
  if !xr.ok then
    IO.println s!"af_xdp eth0: {xr.err}"
    return
  let s := xr.sock
  IO.println s!"af_xdp eth0 queue {s.queueId}: open in {if s.zeroCopy then "zero-copy" else "copy"} mode, {s.freeFrames.size} free UMEM frames, eBPF program fd {s.bpfProgFd}, map fd {s.bpfMapFd}, link fd {s.bpfLinkFd}"
  Net.Xdp.close s

def main : IO Unit := do
  if (← Sys.argc) >= 2 && (← Sys.arg 1) == "huge" then
    huge
    return
  let rel ← Sys.readFile "/proc/sys/kernel/osrelease" 256
  IO.println s!"kernel: Linux {str (rel.extract 0 (rel.size - 1))}"
  IO.print (← Net.Transport.probeReport)
  pinning
  storage
  udp
  tcp
  xdp
