/-
  LCC — Lean C Compiler
  Port of CompCert `driver/Compopts.v`.

  The Coq development declares these option queries as extraction
  parameters whose implementations read `Clflags`.  In Lean we keep the
  same query API while making the dependency constructive and explicit:
  an executable compiler supplies a `CompilerOptions` instance.
-/

namespace LCC

/-- Constructive configuration corresponding to the extraction parameters
    in `driver/Compopts.v`. -/
class CompilerOptions : Type where
  /-- Flag `-Os`. -/
  optimForSize : Bool
  /-- Flag `-ffloat-const-prop`. -/
  propagateFloatConstants : Bool
  /-- Whether generated code may materialize floating-point constants. -/
  generateFloatConstants : Bool
  /-- Strict value analysis mode (currently false in CompCert). -/
  vaStrict : Bool
  /-- Flag `-ftailcalls`. -/
  optimTailcalls : Bool
  /-- Flag `-fconstprop`. -/
  optimConstprop : Bool
  /-- Flag `-fcse`. -/
  optimCSE : Bool
  /-- Flag `-fredundancy`. -/
  optimRedundancy : Bool
  /-- Flag `-fthumb`. -/
  thumb : Bool
  /-- Flag `-g`. -/
  debug : Bool

/-- `Compopts.optim_for_size`. -/
def optim_for_size [o : CompilerOptions] (_ : Unit) : Bool := o.optimForSize

/-- `Compopts.propagate_float_constants`. -/
def propagate_float_constants [o : CompilerOptions] (_ : Unit) : Bool :=
  o.propagateFloatConstants

/-- `Compopts.generate_float_constants`. -/
def generate_float_constants [o : CompilerOptions] (_ : Unit) : Bool :=
  o.generateFloatConstants

/-- `Compopts.va_strict`. -/
def va_strict [o : CompilerOptions] (_ : Unit) : Bool := o.vaStrict

/-- `Compopts.optim_tailcalls`. -/
def optim_tailcalls [o : CompilerOptions] (_ : Unit) : Bool := o.optimTailcalls

/-- `Compopts.optim_constprop`. -/
def optim_constprop [o : CompilerOptions] (_ : Unit) : Bool := o.optimConstprop

/-- `Compopts.optim_CSE`. -/
def optim_CSE [o : CompilerOptions] (_ : Unit) : Bool := o.optimCSE

/-- `Compopts.optim_redundancy`. -/
def optim_redundancy [o : CompilerOptions] (_ : Unit) : Bool :=
  o.optimRedundancy

/-- `Compopts.thumb`. -/
def thumb [o : CompilerOptions] (_ : Unit) : Bool := o.thumb

/-- `Compopts.debug`. -/
def debug [o : CompilerOptions] (_ : Unit) : Bool := o.debug

/-! ## Query contract -/

/-- The ten `Compopts` queries expose exactly the corresponding fields of the
    explicit compiler configuration. -/
theorem compilerOptions_query_spec [o : CompilerOptions] :
    optim_for_size () = o.optimForSize ∧
    propagate_float_constants () = o.propagateFloatConstants ∧
    generate_float_constants () = o.generateFloatConstants ∧
    va_strict () = o.vaStrict ∧
    optim_tailcalls () = o.optimTailcalls ∧
    optim_constprop () = o.optimConstprop ∧
    optim_CSE () = o.optimCSE ∧
    optim_redundancy () = o.optimRedundancy ∧
    thumb () = o.thumb ∧
    debug () = o.debug := by
  simp [optim_for_size, propagate_float_constants, generate_float_constants,
    va_strict, optim_tailcalls, optim_constprop, optim_CSE, optim_redundancy,
    thumb, debug]

@[reducible] private def querySmokeOptions : CompilerOptions where
  optimForSize := true
  propagateFloatConstants := false
  generateFloatConstants := true
  vaStrict := false
  optimTailcalls := true
  optimConstprop := false
  optimCSE := true
  optimRedundancy := false
  thumb := true
  debug := false

#guard
  @optim_for_size querySmokeOptions () &&
  !@propagate_float_constants querySmokeOptions () &&
  @generate_float_constants querySmokeOptions () &&
  !@va_strict querySmokeOptions () &&
  @optim_tailcalls querySmokeOptions () &&
  !@optim_constprop querySmokeOptions () &&
  @optim_CSE querySmokeOptions () &&
  !@optim_redundancy querySmokeOptions () &&
  @thumb querySmokeOptions () &&
  !@debug querySmokeOptions ()

end LCC
