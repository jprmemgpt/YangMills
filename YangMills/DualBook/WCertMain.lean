import YangMills.DualBook.WCertRunner

open WCert

def main (args : List String) : IO UInt32 := do
  let Ls := if args.isEmpty then allLs else args.filterMap (fun a => a.toNat?)
  if args.isEmpty then
    IO.println "WCert R250 full run L=3..8 (battery + count referee + FNV-1a hash commit)"
  else
    IO.println ("WCert R250 SPLIT run L=" ++ toString Ls
      ++ " (battery only — hash commit owed to the full run)")
  runSome Ls
