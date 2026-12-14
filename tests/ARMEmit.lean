/- Cross-assembly fixture generator. See arm-smoke.sh. -/
import LCC.ARM.LinearBackend
import LCC.ARM.CoreExample

namespace LCC.ARM.Emission

def names (id : Ident) : String :=
  match id.toNat with
  | 1 => "main"
  | 2 => "mixed"
  | 3 => "constant"
  | 4 => "getword"
  | 5 => "copybytes"
  | 6 => "choose"
  | 7 => "first_vararg"
  | 8 => "identity"
  | 9 => "caller"
  | 10 => "spills"
  | _ => "unnamed_" ++ toString id.toNat

def mixedSig : Signature := ⟨[.Xsingle,.Xsingle],.Xfloat,cc_default⟩

def mixed : Mach.Function :=
  ⟨mixedSig, [.Mop .Ofloatofsingle [.F1] .F1,
    .Mop (.Ofloatconst (Float.of_bits 0x400A000000000000)) [] .F0,
    .Mop .Oaddf [.F1,.F0] .F0,.Mreturn],8,0,4⟩

def constant : Globvar Unit := ⟨(),[.Init_int64 0x123456789ABCDEF0],true,false⟩

def getword : Mach.Function :=
  ⟨signature_main, [.Mop (.Oaddrsymbol (.xI .xH) 4) [] .R1,
    .Mload .Mint32 (.Aindexed 0) [.R1] .R0,.Mreturn],4104,4096,4⟩

def copybytes : Mach.Function :=
  ⟨⟨[.Xptr,.Xptr],.Xvoid,cc_default⟩,
    [.Mbuiltin (.EF_memcpy 64 4) [.BA .R0,.BA .R1] .BR_none,.Mreturn],8,0,4⟩

def choose : Mach.Function :=
  ⟨⟨[.Xint],.Xint,cc_default⟩,
    [.Mop (.Ocmp (.Ccompimm .Clt 3)) [.R0] .R1,
     .Mjumptable .R1 [.xH,.xO .xH],
     .Mlabel .xH,.Mop (.Ointconst 44) [] .R0,.Mreturn,
     .Mlabel (.xO .xH),.Mop (.Ointconst 33) [] .R0,.Mreturn],8,0,4⟩

def firstVararg : Mach.Function :=
  ⟨⟨[.Xptr],.Xint,{cc_default with cc_vararg := some 1}⟩,
    [.Mbuiltin (.EF_builtin "__builtin_va_start" signature_main) [.BA .R0] .BR_none,
     .Mload .Mint32 (.Aindexed 0) [.R0] .R0,
     .Mload .Mint32 (.Aindexed 0) [.R0] .R0,.Mreturn],8,0,4⟩

def identity : Mach.Function := ⟨⟨[.Xfloat],.Xfloat,cc_default⟩,[.Mreturn],8,0,4⟩

def caller : Mach.Function :=
  ⟨identity.fn_sig,[.Mcall identity.fn_sig (.inr (Pos.ofNat 8)),.Mreturn],8,0,4⟩

def spills : Linear.Function :=
  ⟨⟨[.Xint],.Xint,cc_default⟩,16,
    [.Lop (.Oaddimm 5) [.R0] .R4,
     .Lsetstack .R4 .Local 0 .Tany32,
     .Lop (.Ofloatconst (Float.of_bits 0x400A000000000000)) [] .F8,
     .Lgetstack .Local 0 .Tany32 .R0,.Lreturn]⟩

def program (cfg : Config) : Res Mach.Program := do
  let spillCode ← Stacking.transf_function cfg spills
  let fn (id : Nat) (f : Mach.Function) := (Pos.ofNat id,Globdef.Gfun (Fundef.Internal f))
  return ⟨[fn 1 (Asmgen.Affine.fn 0x12345678 0xFEDCBA98),fn 2 mixed,(.xI .xH,.Gvar constant),
    fn 4 getword,fn 5 copybytes,fn 6 choose,fn 7 firstVararg,fn 8 identity,fn 9 caller,fn 10 spillCode],
   (List.range 10).map (fun i => Pos.ofNat (i+1)),.xH⟩

def writeFiles (dir : System.FilePath) : IO Unit := do
  for model in ([.armv6,.armv6t2,.armv7a,.armv7r,.armv7m] : List Target.ArmModel) do
    for big in [false,true] do
      for abi in ([.eabi,.hardfloat] : List Target.ArmAbi) do
        for thumb in [false,true] do
          if let some cfg := Config.ofTarget (.arm model big abi) (some thumb) then
            let stem := (if big then "armeb" else "arm") ++ "_" ++ TargetPrinter.architecture model ++
              (if thumb then "_thumb" else "_arm") ++ (if abi = .hardfloat then "_hf" else "_sf")
            match program cfg >>= TargetPrinter.emitMach cfg names with
            | .ok source => IO.FS.writeFile (dir / (stem ++ ".s")) source
            | .error e => throw (IO.userError (stem ++ " " ++ reprStr e))

end LCC.ARM.Emission

def main (args : List String) : IO Unit := do
  match args with
  | [dir] => LCC.ARM.Emission.writeFiles dir
  | _ => throw (IO.userError "usage: lean --run tests/ARMEmit.lean <output-directory>")
