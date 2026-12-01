#!/usr/bin/busybox sh
# PID 1 of the Linux test machine that tools/linux-vm/run.sh boots (Alpine's netboot kernel and
# initramfs, with this file appended as /init). It mounts the repository read-only at /repo and the
# result directory at /out, does what /out/plan asks, writes every program's output under /out,
# and powers off. Everything the programs touch at run time is in a tmpfs at /work.
/usr/bin/busybox --install -s /usr/bin 2> /dev/null
export PATH=/usr/bin:/usr/sbin
mkdir -p /proc /sys /dev /run /tmp /repo /out /work
mount -t proc proc /proc
mount -t sysfs sys /sys
mount -t devtmpfs dev /dev 2> /dev/null
log() { echo "guest: $*"; }
modprobe virtiofs
mount -t virtiofs repo /repo -o ro || { log "no repository share"; poweroff -f; }
mount -t virtiofs out /out || { log "no result share"; poweroff -f; }
. /out/plan
mount -t tmpfs -o size=2g work /work
mkdir -p /out/res /out/live
log "Linux $(uname -r) $(uname -m), $(grep -c ^processor /proc/cpuinfo) CPUs, $(awk '/MemTotal/ { print int($2 / 1024) }' /proc/meminfo) MiB"

# The full module set (binfmt_misc for Rosetta) is in Alpine's modloop, next to the kernel.
modprobe loop
modprobe squashfs
mkdir -p /.modloop
if mount -t squashfs -o loop,ro "/repo/$CACHE/modloop-virt" /.modloop; then
  mount --bind /.modloop/modules /usr/lib/modules
fi

# Network: virtio-net behind the Mac's NAT, address from its DHCP server.
modprobe virtio_net
ip link set lo up
ip link set eth0 up 2> /dev/null
cat > /run/udhcpc.sh << 'EOF'
#!/bin/sh
case "$1" in
bound|renew)
  ip addr flush dev "$interface"
  ip addr add "$ip/${mask:-24}" dev "$interface"
  [ -n "$router" ] && ip route add default via "${router%% *}" dev "$interface"
  : > /etc/resolv.conf
  for d in $dns; do echo "nameserver $d" >> /etc/resolv.conf; done ;;
esac
EOF
chmod +x /run/udhcpc.sh
if udhcpc -i eth0 -s /run/udhcpc.sh -q -n -t 10 > /dev/null 2>&1; then
  log "eth0 $(ip -4 -o addr show eth0 | awk '{ print $4 }'), gateway $(ip route | awk '/default/ { print $3 }'), $(grep -m1 nameserver /etc/resolv.conf || echo 'no nameserver')"
  # (the NAT's own DNS proxy at the gateway is not always running on the Mac: then a public resolver)
  if ! nslookup fullnode.mainnet.sui.io > /dev/null 2>&1; then
    for ns in 1.1.1.1 8.8.8.8; do
      if nslookup fullnode.mainnet.sui.io $ns > /dev/null 2>&1; then
        echo "nameserver $ns" > /etc/resolv.conf
        log "the gateway does not answer DNS; using $ns"
        break
      fi
    done
  fi
  ping -c 1 -W 2 "$(ip route | awk '/default/ { print $3 }')" > /dev/null 2>&1 # fills the ARP table for AF_XDP
else
  log "no network"
fi

if [ "$ARCH" = x86_64 ]; then
  modprobe binfmt_misc
  mount -t binfmt_misc binfmt_misc /proc/sys/fs/binfmt_misc 2> /dev/null
  mkdir -p /mnt/rosetta
  mount -t virtiofs rosetta /mnt/rosetta || { log "no Rosetta share"; poweroff -f; }
  printf '%s' ':rosetta:M::\x7fELF\x02\x01\x01\x00\x00\x00\x00\x00\x00\x00\x00\x00\x02\x00\x3e\x00:\xff\xff\xff\xff\xff\xfe\xfe\x00\xff\xff\xff\xff\xff\xff\xff\xff\xfe\xff\xff\xff:/mnt/rosetta/rosetta:F' > /proc/sys/fs/binfmt_misc/register
  log "x86-64 ELFs run through Rosetta"
fi

# The working copy the tests expect: fixtures and data, and a writable build/.
cd /work
mkdir -p tests build
cp -r /repo/tests/fixtures /repo/tests/zstd /repo/tests/expected tests/
cp /repo/tests/follow_dir.sh tests/
cp -r /repo/data .
B=/out/bin

for n in $TESTS; do
  t0=$(date +%s)
  timeout 900 "$B/$n" > "/out/res/$n.out" 2> "/out/res/$n.stderr"
  echo $? > "/out/res/$n.code"
  log "ran $n: exit $(cat "/out/res/$n.code") in $(( $(date +%s) - t0 )) s"
done

if [ -x "$B/deep" ]; then
  out=$("$B/deep" "$DEEP_FITS" 2> /dev/null)
  echo "fits $DEEP_FITS $? $out" > /out/res/backend.txt
  out=$("$B/deep" 16777216 2> /dev/null)
  echo "deep 16777216 $? $out" >> /out/res/backend.txt
fi

if [ "${FOLLOW:-0}" = 1 ] && [ -x "$B/leansui" ]; then
  sh tests/follow_dir.sh "$B/leansui" > /out/live/follow_dir.txt 2>&1
  echo $? >> /out/live/follow_dir.txt
  log "follow_dir: exit $(tail -1 /out/live/follow_dir.txt)"
fi

if [ -x "$B/probe" ]; then
  "$B/probe" > /out/live/probe.txt 2>&1
  "$B/probe" huge > /out/live/probe-huge.txt 2>&1
  echo 16 > /proc/sys/vm/nr_hugepages
  "$B/probe" huge >> /out/live/probe-huge.txt 2>&1
  echo 0 > /proc/sys/vm/nr_hugepages
  log "probe done"
fi

if [ "${LIVE:-0}" = 1 ] && [ -x "$B/leansui" ]; then
  "$B/leansui" cpu > /out/live/cpu.txt 2>&1
  # the follower on mainnet for 30 s with its tiles pinned to cores and its rings in 2 MiB pages;
  # halfway, which CPU each of its processes may run on and how many huge pages it holds
  echo 384 > /proc/sys/vm/nr_hugepages
  "$B/leansui" follow --duration 30 --plain --pin-cores --hugepages > /out/live/follow.txt 2>&1 &
  fp=$!
  sleep 15
  {
    for p in $(pgrep -f "$B/leansui"); do echo "pid $p: Cpus_allowed_list $(awk '/Cpus_allowed_list/ { print $2 }' /proc/$p/status)"; done
    grep -E 'HugePages_(Total|Free|Rsvd)' /proc/meminfo
  } > /out/live/follow-procs.txt
  wait $fp
  echo "exit $?" >> /out/live/follow.txt
  echo 0 > /proc/sys/vm/nr_hugepages
  log "follow --pin-cores --hugepages: $(tail -1 /out/live/follow.txt)"
  # and with its P2P tile on AF_XDP
  timeout 90 "$B/leansui" follow --duration 30 --plain --p2p --transport xdp > /out/live/follow-p2p-xdp.txt 2>&1
  echo "exit $?" >> /out/live/follow-p2p-xdp.txt
  log "follow --p2p --transport xdp: $(tail -1 /out/live/follow-p2p-xdp.txt)"
  for tr in socket io_uring xdp; do
    extra=""
    [ $tr = xdp ] && extra="--iface eth0"
    t0=$(date +%s)
    timeout 120 "$B/leansui" p2p --verify --transport $tr $extra > "/out/live/p2p-$tr.txt" 2>&1
    echo "exit $?" >> "/out/live/p2p-$tr.txt"
    log "p2p --transport $tr: $(tail -1 "/out/live/p2p-$tr.txt") in $(( $(date +%s) - t0 )) s"
  done
  for id in $OBJECTS; do
    timeout 300 "$B/leansui" verify-object "$id" --state /work/committee.bin > "/out/live/verify-$id.txt" 2>&1
    echo "exit $?" >> "/out/live/verify-$id.txt"
    log "verify-object ${id%"${id#??????}"}...: $(tail -1 "/out/live/verify-$id.txt")"
  done
fi

if [ -n "${SEEDS:-}" ]; then
  mkdir -p /out/seed
  for s in $SEEDS; do
    timeout 900 "/repo/$s" -I /repo/rt -I /repo/lib -I /repo/client -o "/out/seed/$(basename "$s").leansui" /repo/client/Main.lean > "/out/seed/$(basename "$s").log" 2>&1
    echo "exit $?" >> "/out/seed/$(basename "$s").log"
    log "seed $s: $(tail -1 "/out/seed/$(basename "$s").log")"
  done
fi

sync
log "done"
poweroff -f
