import Table
import Fmt

def main : IO Unit := do
  let mut s := Set64.create (1 <<< 12)
  for i in [0:1500] do
    s := s.insert (i.toUInt64 * 0x9E3779B97F4A7C15 + 1)
  let mut hits := 0
  for i in [0:3000] do
    if s.contains (i.toUInt64 * 0x9E3779B97F4A7C15 + 1) then
      hits := hits + 1
  IO.println s!"set: count {s.count}, hits {hits}"
  IO.println s!"[{Fmt.padLeft (Fmt.thousands 474241109) 14}] [{Fmt.padRight "abc" 6}] {Fmt.clock 3725} {Fmt.rate 1234567} {Fmt.rate 999} [{Fmt.bar 5 8 8}] [{Fmt.bar 8 8 4}] {Fmt.thousands 12} {Fmt.thousands 1234}"
