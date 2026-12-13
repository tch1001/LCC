import LCC.Cfrontend.C2CDriver

namespace LCC.Cfrontend.C2CProof.Direct
open Driver.FrontendHook

#print axioms cleanup_prototypes
#print axioms composite_prototypes
#print axioms global_prototypes
#print axioms afterCleanup_correct
#print axioms replay
#print axioms convertWithPreload
#print axioms driver_prototypes
#print axioms convertDriver_correct
#print axioms checkedDriver_complete
#print axioms validate_driver

private def body (i : Int) : C.stmt :=
  .mk (.Sreturn (some (node (.EConst (.CInt i .IInt ""))))) ("driver.c", 1)

example (i : Int) (stamp : Nat) (loc : C.location) (events : List Cparser.Unblock.DebugEvent)
    (st : C2C.State) (hname : st.flags.main_function_name = "main")
    (d : Cparser.Diagnostics.DiagState) :
    ∃ p st', checkedConvert initialEnvironment.1 events (unit stamp loc (body i)) st d =
      some (p, st', d.reset, I32.repr i) :=
  checkedDriver_complete (.ret _ (.literal i "")) (unit_eval.mpr (by
    rw [Cparser.CSemantics.evalStmt, Cparser.CSemantics.evalExp]
    rfl)) events st hname d

-- Debug events enabled, stale diagnostics and a nonempty string counter.
#guard match checkedConvert initialEnvironment.1 [.enterFunctionScope 1 9, .enterScope 1 9 10]
    (unit 1 ("driver.c", 1) (body 42))
    { flags := { option_g := true }, stringNum := 5 }
    { num_errors := 8, num_warnings := 3 } with
  | some (_, st', d', r) =>
    st'.flags.option_g && d'.num_errors == 0 && d'.num_warnings == 0 && r == 42
  | none => false

end LCC.Cfrontend.C2CProof.Direct
