import Sys

/-! The system layer through `Sys`'s API: files, pipes, clocks, randomness, TCP and UDP on the loopback
interface, `fork` and `wait`. On Linux these are the system calls themselves; on macOS each goes through
`rt/Darwin.lean`. Machine code only (the interpreter has no system calls). -/

def str (b : ByteArray) : String := String.fromUTF8! b

def main : IO Unit := do
  -- files
  let dir := "build/sys-test"
  Sys.mkdir "build"
  Sys.mkdir dir
  let path := dir ++ "/f.txt"
  let ok ← Sys.writeFileAtomic path "hello, file".toUTF8
  let back ← Sys.readFile path 100
  IO.println s!"file: {ok} {str back}"
  let fd ← Sys.openFile path 0
  let size ← Sys.fileSize fd
  let part ← Sys.readAt fd 7 4
  Sys.close fd
  IO.println s!"size {size}, at 7: {str part}"
  let fd ← Sys.openFile path 0x441
  let _ ← Sys.writeFully fd "!".toUTF8
  Sys.close fd
  let back ← Sys.readFile path 100
  IO.println s!"appended: {str back}"
  Sys.unlink path
  let gone ← Sys.readFile path 100
  IO.println s!"unlinked: {gone.size}"
  let free ← Sys.freeSpace "."
  IO.println s!"free space known: {free > 0}"
  let tty ← Sys.isTty 1000
  IO.println s!"fd 1000 is a tty: {tty}"
  -- clocks and randomness
  let t0 ← Sys.nowUs
  let wall ← Sys.nowMs
  let t1 ← Sys.nowUs
  IO.println s!"clocks: {t1 >= t0} {wall > 1600000000000}"
  let r1 ← IO.getRandomBytes 300
  let r2 ← IO.getRandomBytes 300
  IO.println s!"random: {r1.size} {r1 != r2}"
  -- a pipe between two processes
  let (rd, wr) ← Sys.pipe
  let pid ← Sys.fork
  if pid == 0 then
    Sys.close rd
    let _ ← Sys.writeFully wr "through the pipe".toUTF8
    Sys.exit 7
  Sys.close wr
  let got ← Sys.read rd 100
  let (child, status) ← Sys.waitChild
  IO.println s!"pipe: {str got}; child {child == pid} exited {status >>> 8}"
  -- TCP on the loopback interface
  let lfd ← Sys.listenTcp 0x7F000001 0
  let port ← Sys.localPort lfd
  IO.println s!"listening: {!Sys.isErr lfd} {port != 0}"
  let pid ← Sys.fork
  if pid == 0 then
    let c ← Sys.tcpSocket
    let r ← Sys.connect c 0x7F000001 port
    if Sys.isErr r then
      Sys.exit 1
    let _ ← Sys.sendAll c "ping over tcp".toUTF8
    let reply ← Sys.read c 100
    Sys.exit (if str reply == "pong" then 0 else 2)
  let conn ← Sys.accept lfd
  Sys.setTimeout conn 20 2000
  let msg ← Sys.read conn 100
  let _ ← Sys.sendAll conn "pong".toUTF8
  let (_, status) ← Sys.waitChild
  IO.println s!"tcp: {str msg}; client exited {status >>> 8}"
  Sys.close conn
  Sys.close lfd
  -- sending to a peer that hung up is an error, not the end of the process
  Sys.ignoreBrokenPipes
  let (rd2, wr2) ← Sys.pipe
  Sys.close rd2
  let w ← Sys.write wr2 "x".toUTF8
  IO.println s!"write to a closed pipe: errno {Sys.errno w}"
  -- UDP
  let u1 ← Sys.udpSocket
  let _ ← Sys.bind u1 0x7F000001 0
  let p1 ← Sys.localPort u1
  let u2 ← Sys.udpSocket
  let _ ← Sys.bind u2 0x7F000001 0
  let p2 ← Sys.localPort u2
  let _ ← Sys.sendTo u2 0x7F000001 p1 "datagram".toUTF8
  Sys.setTimeout u1 20 2000
  let d ← Sys.recvFrom u1 100
  IO.println s!"udp: {str d.data} from 127.0.0.1: {d.ip == 0x7F000001} port matches: {d.port == p2}"
  -- a refused connection
  Sys.close u1
  let c ← Sys.tcpSocket
  let r ← Sys.connect c 0x7F000001 1
  IO.println s!"refused: errno {Sys.errno r}"
