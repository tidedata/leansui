# leansui build.
#
# No C toolchain is involved: the compiler is the prebuilt bootstrap/leanc
# (a 380 KB static binary), and everything after that is leanc turning Lean
# into machine code. `make from-c` rebuilds the compiler from its C source
# for those who want to; `make verify-seed` checks that both compilers emit
# the same bytes.

CC      ?= cc
CFLAGS  ?= -O2 -Wall -Wextra -Wno-unused-parameter -Wno-missing-field-initializers
LEANC   := build/leanc
SEED    := bootstrap/leanc
SRC     := $(wildcard leanc/*.c) leanc/leanc.h leanc/wasm.h
LEAN_SRC := $(wildcard rt/*.lean lib/*.lean lib/*/*.lean client/*.lean)
INCLUDE := -I rt -I lib -I client

all: $(LEANC) build/leansui

# The compiler: by default, the checked-in seed.
$(LEANC): $(SEED)
	@mkdir -p build
	cp $(SEED) $@

# The client: Lean in, static x86-64 ELF out.
build/leansui: $(LEANC) $(LEAN_SRC)
	$(LEANC) -v $(INCLUDE) -o $@ client/Main.lean

run: build/leansui
	./build/leansui

test:
	@if [ "$$(uname -s)" = "Darwin" ]; then \
	  $(MAKE) build/leanc-host && LEANC=build/leanc-host LEANC_FLAGS="--target arm64-macos" tests/run.sh; \
	else \
	  $(MAKE) $(LEANC) && tests/run.sh; \
	fi

# ---- optional: the compiler from its C source ------------------------------

# No libc, no dynamic linker: leanc itself is a static, freestanding binary.
build/leanc-c: $(SRC)
	@mkdir -p build
	$(CC) -std=gnu11 $(CFLAGS) -ffreestanding -fno-stack-protector -fno-builtin -nostdlib -static \
		-o $@ leanc/*.c

# Use the compiler built from C instead of the seed.
from-c: build/leanc-c
	cp build/leanc-c $(LEANC)

# The seed's machine code depends on which C compiler built it; what must not
# depend on anything is its output. Compile the client with the seed and with
# a compiler built here from C, and require identical bytes.
verify-seed: build/leanc-c
	build/leanc-c $(INCLUDE) -o build/leansui.from-c client/Main.lean
	$(SEED) $(INCLUDE) -o build/leansui.from-seed client/Main.lean
	cmp build/leansui.from-c build/leansui.from-seed
	@echo "seed and source agree: identical client binary ($$(sha256sum < build/leansui.from-seed | cut -c1-16)...)"

# After changing leanc/*.c: refresh the seed.
update-seed: build/leanc-c
	cp build/leanc-c $(SEED)

# Hosted build with sanitizers, for working on the compiler itself.
build/leanc-debug: $(SRC)
	@mkdir -p build
	$(CC) -std=gnu11 -g -O0 -Wall -Wextra -Wno-unused-parameter -DLEANC_HOSTED -fsanitize=address,undefined \
		-fno-builtin -o $@ leanc/*.c

# The compiler built against the C library, for machines that cannot run the static Linux seed (macOS).
build/leanc-host: $(SRC)
	@mkdir -p build
	$(CC) -std=gnu11 $(CFLAGS) -DLEANC_HOSTED -fno-builtin -o $@ leanc/*.c

# Native AArch64: Mach-O on macOS.
build/leansui-arm64: build/leanc-host $(LEAN_SRC)
	build/leanc-host --target arm64-macos -v $(INCLUDE) -o $@ client/Main.lean

# Light-mode Sui object verification tests (positive + negative + raw-bytes ABI).
test-objverify:
	@if [ "$$(uname -s)" = "Darwin" ]; then \
	  $(MAKE) build/leanc-host && LEANC=build/leanc-host LEANC_FLAGS="--target arm64-macos" tests/run.sh sui_objverify; \
	else \
	  $(MAKE) $(LEANC) && tests/run.sh sui_objverify; \
	fi

# Mid-epoch 0x7 JWK & 0xa AddressAliases bootstrap tests (offline suite + live mainnet target).
test-midepoch:
	@if [ "$$(uname -s)" = "Darwin" ]; then \
	  $(MAKE) build/leanc-host && LEANC=build/leanc-host LEANC_FLAGS="--target arm64-macos" tests/run.sh midepoch_bootstrap; \
	else \
	  $(MAKE) $(LEANC) && tests/run.sh midepoch_bootstrap; \
	fi

test-midepoch-live:
	@mkdir -p build/tests
	@if [ "$$(uname -s)" = "Darwin" ]; then \
	  $(MAKE) build/leanc-host && build/leanc-host --target arm64-macos -I rt -I lib -o build/tests/midepoch_bootstrap tests/midepoch_bootstrap.lean && build/tests/midepoch_bootstrap --live; \
	else \
	  $(MAKE) $(LEANC) && $(LEANC) -I rt -I lib -o build/tests/midepoch_bootstrap tests/midepoch_bootstrap.lean && build/tests/midepoch_bootstrap --live; \
	fi

# TLS 1.3 + X.509 certificate validation tests (offline + live HTTPS/badssl).
test-tls-x509:
	@if [ "$$(uname -s)" = "Darwin" ]; then \
	  $(MAKE) build/leanc-host && LEANC=build/leanc-host LEANC_FLAGS="--target arm64-macos" tests/run.sh tls_x509 tls13 tls13_loop https; \
	else \
	  $(MAKE) $(LEANC) && tests/run.sh tls_x509 tls13 tls13_loop https; \
	fi

test-tls-x509-live: build/leanc-host
	LEANC=build/leanc-host LEANC_FLAGS="--target arm64-macos" tests/live/run_tls_x509.sh

test-arm64: build/leanc-host
	LEANC=build/leanc-host LEANC_FLAGS="--target arm64-macos" tests/run.sh
	LEANC=build/leanc-host LEANC_FLAGS="--target arm64-macos" tests/backend/run.sh


# WebAssembly (wasm32): browser/worker verification module + Node test suite (see docs/WASM.md).
WASM_VERIFY_EXPORTS := \
	--export VerifyWasm.alloc \
	--export VerifyWasm.free \
	--export VerifyWasm.out_ptr \
	--export VerifyWasm.out_len \
	--export VerifyWasm.clear_output \
	--export VerifyWasm.verify_committee_bundle \
	--export VerifyWasm.verify_committee_bundle_part \
	--export VerifyWasm.verify_checkpoint \
	--export VerifyWasm.verify_output_object \
	--export VerifyWasm.blake2b_256 \
	--export VerifyWasm.sha256 \
	--export VerifyWasm.verify_object_light \
	--export VerifyWasm.advance_committee \
	--export VerifyWasm.facts \
	--export VerifyWasm.run_op

build/leanverify.wasm: build/leanc-host $(LEAN_SRC)
	build/leanc-host --target wasm32 -v $(INCLUDE) $(WASM_VERIFY_EXPORTS) -o $@ client/VerifyWasm.lean

# The same module with the SIMD128 kernels (the byte scans): for engines that validate SIMD128, which
# tools/wasm/detect.mjs tells the host (docs/WASM.md, "Which module a host loads").
build/leanverify-simd.wasm: build/leanc-host $(LEAN_SRC)
	build/leanc-host --target wasm32 --simd -v $(INCLUDE) $(WASM_VERIFY_EXPORTS) -o $@ client/VerifyWasm.lean

build/leansui.wasm: build/leanc-host $(LEAN_SRC)
	build/leanc-host --target wasm32 -v $(INCLUDE) -o $@ client/Main.lean

build/leansui-simd.wasm: build/leanc-host $(LEAN_SRC)
	build/leanc-host --target wasm32 --simd -v $(INCLUDE) -o $@ client/Main.lean

test-wasm: build/leanc-host build/leanverify.wasm build/leanverify-simd.wasm
	LEANC=build/leanc-host tests/wasm/run_suite.sh $(TESTS)
	LEANC=build/leanc-host WASM_FLAGS=--simd tests/wasm/run_suite.sh $(TESTS)
	node tests/wasm/test_parallel_replay.mjs build/wasm-tests__simd/sui_exec_parallel.wasm
	node tests/wasm/test_leanverify.mjs build/leanverify.wasm
	node tests/wasm/test_leanverify.mjs build/leanverify-simd.wasm
	node tests/wasm/test_pool.mjs build/leanverify.wasm build/leanverify-simd.wasm
	node tests/wasm/test_facts.mjs build/leanverify.wasm
	node tests/wasm/test_facts.mjs build/leanverify-simd.wasm
	build/leanc-host --target wasm32 --all $(INCLUDE) -o build/wasm-tests/client_all.wasm client/Main.lean
	node -e 'const fs=require("fs"); const b=fs.readFileSync("build/wasm-tests/client_all.wasm"); if(!WebAssembly.validate(b)) process.exit(1); console.log("ok    client/Main.lean --all validated (" + b.length + " bytes)");'

# `leansui follow` end to end over tests/fixtures, natively, without the network; and how it ends on signals.
test-follow-arm64: build/leansui-arm64
	tests/follow_dir.sh build/leansui-arm64
	tests/follow_signals.sh build/leansui-arm64

# `leansui serve` JSON-RPC + Sui gRPC v2 (HTTP/2 h2c + gRPC-Web + SubscribeCheckpoints) tests.
test-rpc:
	@if [ "$$(uname -s)" = "Darwin" ]; then \
	  $(MAKE) build/leanc-host build/leansui-arm64 && \
	  LEANC=build/leanc-host LEANC_FLAGS="--target arm64-macos" tests/run.sh rpc_server && \
	  tests/rpc_server.sh build/leansui-arm64; \
	else \
	  $(MAKE) $(LEANC) build/leansui && \
	  tests/run.sh rpc_server && \
	  tests/rpc_server.sh build/leansui; \
	fi

# x86-64 on a Mac: Mach-O, run by Rosetta 2 on Apple Silicon (natively on an Intel Mac).
# The suite runs twice: as Rosetta presents the processor (no AVX, nothing in cpuid leaf 7) and with
# ROSETTA_ADVERTISE_AVX=1 (AVX2, BMI1, BMI2). Rosetta has no AVX-512, ADX or SHA-NI, so Fast takes its
# other paths there by itself. TESTS="a b" runs only those.
build/leansui-x86-macos: build/leanc-host $(LEAN_SRC)
	build/leanc-host --target x86_64-macos -v $(INCLUDE) -o $@ client/Main.lean

test-x86-rosetta: build/leanc-host build/leansui-x86-macos
	@status=0; for avx in 0 1; do \
	  echo "== ROSETTA_ADVERTISE_AVX=$$avx"; \
	  ROSETTA_ADVERTISE_AVX=$$avx build/leansui-x86-macos cpu; \
	  ROSETTA_ADVERTISE_AVX=$$avx LEANC=build/leanc-host LEANC_FLAGS="--target x86_64-macos" tests/run.sh $(TESTS) || status=1; \
	done; \
	LEANC=build/leanc-host LEANC_FLAGS="--target x86_64-macos" tests/backend/run.sh || status=1; exit $$status

# The x86-64 kernels no Mac can run (mulx/adcx/adox, AVX-512, IFMA): their bytes as leanc writes them,
# decoded by objdump and run by tools/x86emu against their definitions, and re-encoded by clang; and
# Fast.cpuBits's code on processors and systems no machine here is.
check-x86-kernels: build/leanc-host
	@mkdir -p build/x86emu
	build/leanc-host -I rt -I lib -o build/x86emu/fast tests/fast.lean
	build/leanc-host -I rt -I lib -o build/x86emu/blake2b tests/blake2b.lean
	python3 tools/x86emu/mont381.py build/x86emu/fast
	python3 tools/x86emu/blake2b8.py build/x86emu/blake2b
	python3 tools/x86emu/fpmul8.py build/x86emu/fast
	build/leanc-host --target x86_64-macos -I rt -I lib -o build/x86emu/fast-macos tests/fast.lean
	python3 tools/x86emu/cpubits.py build/x86emu/fast build/x86emu/fast-macos

# x86-64 Linux, on such a machine: the suite as static ELFs from a compiler built here from C (the seed
# predates later front-end work), after the processor's features; Fast takes the AVX-512 paths where cpuid
# reports them. From a Mac, `tools/remote-test.sh HOST` builds the same binaries here and runs them on HOST.
test-x86-linux:
	@[ "$$(uname -s) $$(uname -m)" = "Linux x86_64" ] || { echo "test-x86-linux runs on Linux x86-64 (elsewhere: tools/remote-test.sh HOST)"; exit 2; }
	$(MAKE) build/leanc-c
	build/leanc-c $(INCLUDE) -o build/leansui-x86-linux client/Main.lean
	build/leansui-x86-linux | sed 1d
	LEANC=build/leanc-c tests/run.sh $(TESTS)

# Linux on a Mac with Apple silicon: the suite, tests/backend's stack checks, follow_dir, which hardware
# paths the kernel gives (io_uring, AF_XDP + eBPF, core pinning, 2 MiB pages) and live mainnet runs
# (p2p over each transport, follow --pin-cores --hugepages, verify-object), in a Linux virtual machine of
# its own (Apple's Virtualization framework, Alpine's netboot kernel); see tools/linux-vm/run.sh.
# The x86-64 ELFs run there through Rosetta; --seed also checks bootstrap/leanc against leanc/*.c.
test-linux-vm: build/leanc-host
	tools/linux-vm/run.sh $(TESTS)

test-linux-vm-x86: build/leanc-host
	tools/linux-vm/run.sh --x86 --seed $(TESTS)

# Native hardware probe & verification suite (CPU features, AVX-512/IFMA/ADX/SHA-NI & AArch64 kernels,
# Linux io_uring, MAP_HUGETLB + /proc/self/smaps, sched_setaffinity, AF_XDP + eBPF XSKMAP).
build/hw-probe-x86_64-linux: build/leanc-host tools/hw-probe/HwProbe.lean $(LEAN_SRC)
	build/leanc-host --target x86_64-linux -I rt -I lib -o $@ tools/hw-probe/HwProbe.lean

build/hw-probe-arm64-linux: build/leanc-host tools/hw-probe/HwProbe.lean $(LEAN_SRC)
	build/leanc-host --target arm64-linux -I rt -I lib -o $@ tools/hw-probe/HwProbe.lean

test-hw-probe: build/leanc-host
	@os=$$(uname -s); arch=$$(uname -m); \
	if [ "$$os $$arch" = "Linux x86_64" ]; then \
	  build/leanc-host --target x86_64-linux -I rt -I lib -o build/hw-probe-x86_64-linux tools/hw-probe/HwProbe.lean && \
	  build/leanc-host --target arm64-linux -I rt -I lib -o build/hw-probe-arm64-linux tools/hw-probe/HwProbe.lean && \
	  ./build/hw-probe-x86_64-linux $(HW_PROBE_FLAGS); \
	elif [ "$$os $$arch" = "Linux aarch64" ]; then \
	  build/leanc-host --target arm64-linux -I rt -I lib -o build/hw-probe-arm64-linux tools/hw-probe/HwProbe.lean && \
	  build/leanc-host --target x86_64-linux -I rt -I lib -o build/hw-probe-x86_64-linux tools/hw-probe/HwProbe.lean && \
	  ./build/hw-probe-arm64-linux $(HW_PROBE_FLAGS); \
	elif [ "$$os $$arch" = "Darwin arm64" ]; then \
	  build/leanc-host --target arm64-macos -I rt -I lib -o build/hw-probe-macos tools/hw-probe/HwProbe.lean && \
	  build/leanc-host --target x86_64-linux -I rt -I lib -o build/hw-probe-x86_64-linux tools/hw-probe/HwProbe.lean && \
	  build/leanc-host --target arm64-linux -I rt -I lib -o build/hw-probe-arm64-linux tools/hw-probe/HwProbe.lean && \
	  ./build/hw-probe-macos $(HW_PROBE_FLAGS); \
	else \
	  build/leanc-host --target x86_64-macos -I rt -I lib -o build/hw-probe-x86-macos tools/hw-probe/HwProbe.lean && \
	  ./build/hw-probe-x86-macos $(HW_PROBE_FLAGS); \
	fi

# Optional: have the official Lean toolchain type-check every Lean file here
# and re-run the tests under it. Needs `lake` (https://lean-lang.org).
lean-check: $(LEANC)
	lake build
	tests/run.sh --oracle

# The same check on a machine that cannot run leanc's output (macOS, arm64):
# type-check everything and run the tests under the official toolchain only.
oracle-only:
	lake build
	tests/run.sh --oracle-only

# Formal verification gate: static hygiene, memory-safe batched `lake build`
# across Rt/Lib/Client/Proofs, Lean kernel axiom audit (trustLevel=0), and
# 100% production module coverage check (141/141 modules).
verify-proofs:
	python3 tools/verify_proofs.py

clean:
	rm -rf build

.PHONY: all run test test-objverify test-midepoch test-midepoch-live test-tls-x509 test-tls-x509-live test-arm64 test-wasm test-follow-arm64 test-rpc test-x86-rosetta test-x86-linux test-linux-vm test-linux-vm-x86 test-hw-probe check-x86-kernels from-c verify-seed update-seed lean-check oracle-only verify-proofs clean
