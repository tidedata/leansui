# bootstrap/leanc

A prebuilt `leanc`: the compiler in `../leanc/`, compiled once and checked in
so that building this repository needs no C toolchain. `make` copies it to
`build/leanc` and uses it to turn the Lean sources into executables.

It is a 380 KB static x86-64 Linux binary with no dynamic dependencies
(SHA-256 `69959e1f4f620efad4ac0f01b13a91e40010550d07b9ec8d6fdec30d13edcacc`),
built from `leanc/*.c` as of the AArch64/wasm32 backend merge: the AArch64 and wasm32
backends and the hardware intrinsics (CRC-32C, AES, GHASH, 32-bit
acquire/release). The seed before it predated all of these and could no longer
parse `lib/Net/Quic.lean`.

## Trusting it

You do not have to. The compiler's source is in `leanc/`, and

    make verify-seed

builds a second `leanc` from that source with your own C compiler, compiles
the client with both, and requires the two outputs to be byte-identical.
Continuous integration runs this on every push. To skip the seed entirely:

    make from-c

The seed's own bytes depend on the C compiler that produced it. This one was
built on a Mac by clang through zig 0.17.1, with the flags `make build/leanc-c`
uses (the build is reproducible, the same bytes every time):

    zig cc -target x86_64-linux-none -std=gnu11 -O2 -g0 -Wall -Wextra -Wno-unused-parameter \
      -Wno-missing-field-initializers -ffreestanding -fno-stack-protector -fno-builtin \
      -nostdlib -static -o bootstrap/leanc leanc/*.c

Its *output* does not depend on that: `leanc` built with gcc or clang, as C99,
C11 or C23, emits exactly the same executables. Before it was checked in, it
ran on Linux (x86-64 through Rosetta, in the virtual machine of
`tools/linux-vm/run.sh --x86 --seed`) and compiled `client/Main.lean` to the
same 4,293,817 bytes as `build/leanc-host --target x86_64-linux` on macOS.

## Updating it

After changing anything in `leanc/`, on Linux x86-64:

    make update-seed && make verify-seed

On a Mac with Apple silicon, `make test-linux-vm-x86` (with `ZIG=` pointing
at zig if it is not on `PATH`) builds the candidate as above into
`build/linux-vm/out-x86_64/leanc-c` and runs both it and the current seed in
the Linux virtual machine; copy the candidate over `bootstrap/leanc` once it
reports the same bytes as `build/leanc-host`.
