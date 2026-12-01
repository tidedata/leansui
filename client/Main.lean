import Fast
import Cpu
import Fmt
import Sys
import Follower
import RunCheckpoint
import RunBundle
import RunP2p
import RunStore
import RunReplay
import RunVerifyObject
import RunServe
import RunZui
import Net.Transport

/-!
# leansui

    leansui follow [options]        follow mainnet, verifying every checkpoint (the default)
    leansui checkpoint [SEQ]        fetch one checkpoint and verify it, with a report
    leansui bundle                  verify the epoch bundle from genesis and time it
    leansui p2p [options]           connect to Sui peers over QUIC v1 / Anemo P2P
    leansui snapshot <cmd> ...      verify, restore, inspect, or build formal snapshots
    leansui object --store DIR ...  inspect the persistent state store and query objects
    leansui replay FILE [options]   execute checkpoint transactions via the Move VM
    leansui verify-object ID [...]  cryptographically verify a Sui object in light mode
    leansui serve --store DIR ...   serve Sui JSON-RPC + gRPC v2 (h2c & gRPC-Web)
    leansui consensus [options]     run Mysticeti DAG consensus & Byzantine simulator
    leansui validator               run 4-validator Sui localnet (BLS PoP, DKG, certs)
    leansui config [--config-path]  parse & validate sui-node drop-in fullnode.yaml
    leansui dst [--cycles N]        run deterministic crash & fault storage simulator
    leansui gpu [--mode ...]        GPU backend calibration & Metal MSL / CUDA PTX kernels
    leansui shadow                  run RPC shadow-diff comparator & cutover gate check
    leansui cpu                     what this processor offers the crypto code
-/

def mainUsage : String :=
  "leansui — a Sui client in Lean, compiled by leanc\n" ++
  "\n" ++
  "usage: leansui [follow] [options]     follow mainnet's checkpoints, verifying every one\n" ++
  "                                      (see `leansui follow --help`)\n" ++
  "       leansui checkpoint [SEQ]       fetch one checkpoint and verify it, with a report\n" ++
  "       leansui bundle                 verify the epoch bundle from genesis and time it\n" ++
  "       leansui p2p [options]          connect to Sui mainnet peers over QUIC v1 / Anemo P2P\n" ++
  "       leansui snapshot <cmd> ...     verify, restore, inspect, or build formal snapshots\n" ++
  "       leansui object --store DIR ... inspect a persistent state store and query objects\n" ++
  "       leansui replay FILE [options]  execute checkpoint transactions via the Move VM\n" ++
  "       leansui verify-object ID [...] cryptographically verify a Sui object in light mode\n" ++
  "       leansui serve --store DIR ...  serve Sui JSON-RPC + gRPC v2 (h2c & gRPC-Web)\n" ++
  "       leansui consensus [options]    run Mysticeti DAG consensus & Byzantine simulator\n" ++
  "       leansui validator              run 4-validator Sui localnet (BLS PoP, DKG, certs)\n" ++
  "       leansui config [--config-path] parse & validate sui-node drop-in fullnode.yaml\n" ++
  "       leansui dst [--cycles N]       run deterministic crash & fault storage simulator\n" ++
  "       leansui gpu [--mode ...]       GPU calibration & Metal MSL / CUDA PTX kernels\n" ++
  "       leansui shadow                 run RPC shadow-diff comparator & cutover gate check\n" ++
  "       leansui cpu                    the CPU features the crypto code can use\n"

def cpuMain : IO Unit := do
  IO.print Cpu.report
  IO.print (← Net.Transport.probeReport)

def main : IO Unit := do
  let argc ← Sys.argc
  let cmd ← if argc >= 2 then Sys.arg 1 else pure ""
  if cmd == "checkpoint" then
    checkpointMain 2
  else if cmd == "bundle" then
    bundleMain 2
  else if cmd == "p2p" then
    p2pMain 2
  else if cmd == "snapshot" then
    snapshotMain 2
  else if cmd == "object" then
    objectMain 2
  else if cmd == "replay" then
    replayMain 2
  else if cmd == "verify-object" then
    verifyObjectMain 2
  else if cmd == "serve" then
    RunServe.serveMain 2
  else if cmd == "consensus" then
    RunZui.consensusMain 2
  else if cmd == "validator" then
    RunZui.validatorMain 2
  else if cmd == "config" then
    RunZui.configMain 2
  else if cmd == "dst" then
    RunZui.dstMain 2
  else if cmd == "gpu" then
    RunZui.gpuMain 2
  else if cmd == "shadow" then
    RunZui.shadowMain 2
  else if cmd == "cpu" then
    cpuMain
  else if cmd == "help" || cmd == "--help" || cmd == "-h" then
    IO.print mainUsage
  else if cmd == "follow" then
    followMain 2
  else
    followMain 1
