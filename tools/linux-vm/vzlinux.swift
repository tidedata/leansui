// A minimal Linux virtual machine on Apple's Virtualization framework, for running the Linux builds
// (static arm64 ELFs, and x86-64 ELFs through Rosetta) on a Mac. tools/linux-vm/run.sh builds and
// signs it; see that script for how the guest is assembled.
//
//   vzlinux --kernel IMAGE --initrd CPIO.gz [--cmdline "..."] [--cpus N] [--mem MiB]
//           [--share TAG=DIR[:ro]]... [--net] [--rosetta] [--timeout SECONDS]
//
// The guest's console (hvc0) is this process's standard output; standard input is not connected.
// Exit status: 0 when the guest powers off, 1 on a virtual machine error, 124 on timeout.

import Foundation
import Virtualization

func die(_ msg: String) -> Never {
  FileHandle.standardError.write(("vzlinux: " + msg + "\n").data(using: .utf8)!)
  exit(2)
}

var kernel: String?
var initrd: String?
var cmdline = "console=hvc0"
var cpus = 4
var memMiB: UInt64 = 4096
var shares: [(String, String, Bool)] = []
var net = false
var rosetta = false
var timeout: Double = 0

var args = Array(CommandLine.arguments.dropFirst())
while !args.isEmpty {
  let k = args.removeFirst()
  func val() -> String {
    if args.isEmpty { die("\(k) needs a value") }
    return args.removeFirst()
  }
  switch k {
  case "--kernel": kernel = val()
  case "--initrd": initrd = val()
  case "--cmdline": cmdline = val()
  case "--cpus":
    guard let n = Int(val()) else { die("--cpus expects a number") }
    cpus = n
  case "--mem":
    guard let n = UInt64(val()) else { die("--mem expects MiB") }
    memMiB = n
  case "--share":
    let v = val()
    guard let eq = v.firstIndex(of: "=") else { die("--share expects TAG=DIR[:ro]") }
    var dir = String(v[v.index(after: eq)...])
    var ro = false
    if dir.hasSuffix(":ro") { ro = true; dir = String(dir.dropLast(3)) }
    shares.append((String(v[..<eq]), dir, ro))
  case "--net": net = true
  case "--rosetta": rosetta = true
  case "--timeout":
    guard let n = Double(val()) else { die("--timeout expects seconds") }
    timeout = n
  default: die("unknown argument \(k)")
  }
}
guard let kernel = kernel, let initrd = initrd else { die("--kernel and --initrd are required") }

let config = VZVirtualMachineConfiguration()
let boot = VZLinuxBootLoader(kernelURL: URL(fileURLWithPath: kernel))
boot.initialRamdiskURL = URL(fileURLWithPath: initrd)
boot.commandLine = cmdline
config.bootLoader = boot
config.platform = VZGenericPlatformConfiguration()
config.cpuCount = max(VZVirtualMachineConfiguration.minimumAllowedCPUCount,
                      min(cpus, VZVirtualMachineConfiguration.maximumAllowedCPUCount))
config.memorySize = max(VZVirtualMachineConfiguration.minimumAllowedMemorySize,
                        min(memMiB * 1024 * 1024, VZVirtualMachineConfiguration.maximumAllowedMemorySize))

let console = VZVirtioConsoleDeviceSerialPortConfiguration()
console.attachment = VZFileHandleSerialPortAttachment(
  fileHandleForReading: FileHandle(forReadingAtPath: "/dev/null"),
  fileHandleForWriting: FileHandle.standardOutput)
config.serialPorts = [console]
config.entropyDevices = [VZVirtioEntropyDeviceConfiguration()]

var fsDevices: [VZDirectorySharingDeviceConfiguration] = []
for (tag, dir, ro) in shares {
  var isDir: ObjCBool = false
  guard FileManager.default.fileExists(atPath: dir, isDirectory: &isDir), isDir.boolValue else {
    die("--share \(tag): \(dir) is not a directory")
  }
  let dev = VZVirtioFileSystemDeviceConfiguration(tag: tag)
  dev.share = VZSingleDirectoryShare(directory: VZSharedDirectory(url: URL(fileURLWithPath: dir), readOnly: ro))
  fsDevices.append(dev)
}
if rosetta {
  switch VZLinuxRosettaDirectoryShare.availability {
  case .installed:
    let dev = VZVirtioFileSystemDeviceConfiguration(tag: "rosetta")
    do { dev.share = try VZLinuxRosettaDirectoryShare() } catch { die("rosetta share: \(error)") }
    fsDevices.append(dev)
  case .notInstalled: die("Rosetta is not installed (softwareupdate --install-rosetta)")
  case .notSupported: die("Rosetta for Linux is not supported on this Mac")
  @unknown default: die("Rosetta availability unknown")
  }
}
config.directorySharingDevices = fsDevices

if net {
  let nic = VZVirtioNetworkDeviceConfiguration()
  nic.attachment = VZNATNetworkDeviceAttachment()
  config.networkDevices = [nic]
}

do { try config.validate() } catch { die("invalid configuration: \(error)") }

final class Delegate: NSObject, VZVirtualMachineDelegate {
  func guestDidStop(_ vm: VZVirtualMachine) { exit(0) }
  func virtualMachine(_ vm: VZVirtualMachine, didStopWithError error: Error) {
    FileHandle.standardError.write("vzlinux: stopped with error: \(error)\n".data(using: .utf8)!)
    exit(1)
  }
}

let vm = VZVirtualMachine(configuration: config)
let delegate = Delegate()
vm.delegate = delegate
vm.start { result in
  if case .failure(let error) = result {
    FileHandle.standardError.write("vzlinux: cannot start: \(error)\n".data(using: .utf8)!)
    exit(1)
  }
}
if timeout > 0 {
  DispatchQueue.main.asyncAfter(deadline: .now() + timeout) {
    FileHandle.standardError.write("vzlinux: timed out after \(Int(timeout)) s\n".data(using: .utf8)!)
    exit(124)
  }
}
RunLoop.main.run()
