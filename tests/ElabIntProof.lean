import LCC.Cparser.ElabIntProof

namespace LCC.Cparser.ElabProof.Tests

#print axioms parse_int_exact
#print axioms parse_int_sound
#print axioms parse_int_iff
#print axioms parse_int_correct
#print axioms elab_int_constant_correct
#print axioms elab_constant_correct

/- Exercise the arithmetic limit, including the final decimal digit for
    which Elab needs an extra overflow check. -/
#guard match Elab.parse_int 10 "18446744073709551615" with | .ok (-1) => true | _ => false
#guard match Elab.parse_int 10 "18446744073709551616" with | .error .Overflow => true | _ => false
#guard match Elab.parse_int 16 "FFFFFFFFFFFFFFFF" with | .ok (-1) => true | _ => false
#guard match Elab.parse_int 16 "10000000000000000" with | .error .Overflow => true | _ => false
#guard match Elab.parse_int 8 "1777777777777777777777" with | .ok (-1) => true | _ => false
#guard match Elab.parse_int 8 "2000000000000000000000" with | .error .Overflow => true | _ => false

example (l : loc) : Elab.elab_constant l (.CONST_INT "0X7fFfFFfF") =
    pure (.CInt 2147483647 .IInt "0X7fFfFFfF") :=
  elab_constant_correct (by decide) l

example (l : loc) : Elab.elab_int_constant l "017777777777" =
    pure (2147483647, .IInt) :=
  elab_int_constant_correct (by decide) l

example (l : loc) : Elab.elab_int_constant l "2147483647" =
    pure (2147483647, .IInt) :=
  elab_int_constant_correct (by decide) l

example : Elab.parse_int 10 "18446744073709551616" = .error .Overflow := by
  rw [parse_int_exact (cs := "18446744073709551616".toList) (n := 2^64)
    (Or.inr (Or.inl rfl)) (by decide) (by decide)]
  simp

example (v : Int) : Elab.parse_int 8 "018" ≠ .ok v := by
  intro h
  obtain ⟨_, hd, _, _⟩ := parse_int_sound (Or.inl rfl) h
  rw [show digits 8 0 "018".toList = none from by decide] at hd
  contradiction

end LCC.Cparser.ElabProof.Tests
