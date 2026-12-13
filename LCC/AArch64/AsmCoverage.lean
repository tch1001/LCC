/- Operation coverage of the simulations follows from translation itself.
   Wrong arities and split-long-only operators cannot translate. -/
import LCC.AArch64.AsmParam
import LCC.AArch64.AsmBranchPlan

namespace LCC.AArch64.Asmgen
open Asm

inductive SupportedOp : Operation → List Mreg → Prop where
  | cmp (c : Condition) (args : List Mreg) : SupportedOp (.Ocmp c) args
  | sel (c : Condition) (ty : Typ) (a b : Mreg) (args : List Mreg) :
      SupportedOp (.Osel c ty) (a :: b :: args)
  | rounded (sz : Isize) (n : Int32) (r : Mreg) : SupportedOp (rounded_op sz n) [r]
  | reg {op args} (ok : RegisterOp op args) : SupportedOp op args
  | int (x : Int32) : SupportedOp (.Ointconst x) []
  | long (x : Int64) : SupportedOp (.Olongconst x) []
  | bin (b : BinaryInt) (a1 a2 : Mreg) : SupportedOp b.op [a1, a2]

/-- This predicate only inspects instruction syntax. -/
inductive SupportedCode (calls : Bool) : Mach.code → Prop where
  | nil : SupportedCode calls []
  | returning {c} (tail : SupportedCode calls c) : SupportedCode calls (.Mreturn :: c)
  | op {op args dst c} (ok : SupportedOp op args) (tail : SupportedCode calls c) :
      SupportedCode calls (.Mop op args dst :: c)
  | get {ofs ty dst c} (tail : SupportedCode calls c) : SupportedCode calls (.Mgetstack ofs ty dst :: c)
  | param {ofs ty dst c} (tail : SupportedCode calls c) :
      SupportedCode calls (.Mgetparam ofs ty dst :: c)
  | put {src ofs ty c} (tail : SupportedCode calls c) : SupportedCode calls (.Msetstack src ofs ty :: c)
  | load {chunk addr args dst c} (tail : SupportedCode calls c) :
      SupportedCode calls (.Mload chunk addr args dst :: c)
  | store {chunk addr args src c} (tail : SupportedCode calls c) :
      SupportedCode calls (.Mstore chunk addr args src :: c)
  | builtin {ef args res c} (tail : SupportedCode calls c) :
      SupportedCode calls (.Mbuiltin ef args res :: c)
  | label {lbl c} (tail : SupportedCode calls c) : SupportedCode calls (.Mlabel lbl :: c)
  | jump {lbl c} (tail : SupportedCode calls c) : SupportedCode calls (.Mgoto lbl :: c)
  | branch {cond args lbl c} (tail : SupportedCode calls c) :
      SupportedCode calls (.Mcond cond args lbl :: c)
  | table {a tbl c} (tail : SupportedCode calls c) : SupportedCode calls (.Mjumptable a tbl :: c)

  | tailcall {sg ros c} (enabled : calls = true) (tail : SupportedCode calls c) :
      SupportedCode calls (.Mtailcall sg ros :: c)
  | call {sg ros c} (enabled : calls = true) (tail : SupportedCode calls c) :
      SupportedCode calls (.Mcall sg ros :: c)

theorem SupportedCode.cond {calls : Bool} (z : ZeroTest) {a lbl c} (tail : SupportedCode calls c) :
    SupportedCode calls (.Mcond z.cond [a] lbl :: c) := .branch tail

theorem SupportedCode.ret {calls : Bool} : SupportedCode calls [.Mreturn] := .returning .nil

abbrev IntegerCode := SupportedCode false

theorem transl_cons_inv {syms : Symbols} {f : Mach.Function} {p : Bool}
    {i : Mach.Instruction} {c : Mach.code} {ac : Code}
    (tr : transl_code syms f (i :: c) p = .ok ac) :
    ∃ k, transl_code syms f c (it1_is_parent p i) = .ok k ∧
      transl_instr syms f i p k = .ok ac := by
  simp only [transl_code, Res.bind_def] at tr
  cases ht : transl_code syms f c (it1_is_parent p i) <;>
    simp only [ht, Res.bind] at tr <;> try contradiction
  exact ⟨_, rfl, tr⟩

set_option maxHeartbeats 2000000 in
theorem SupportedOp.of_translation {op : Operation} {args : List Mreg} {dst : Mreg}
    {reloc : Ident → Bool} {k ac : Code} (tr : transl_op reloc op args dst k = .ok ac) :
    SupportedOp op args := by
  match args with
  | [] =>
    cases op with
    | Ointconst n => exact .int n
    | Olongconst n => exact .long n
    | Ofloatconst n => exact .reg (.float n)
    | Osingleconst n => exact .reg (.single n)
    | Oaddrsymbol id ofs => exact .reg (.symbol id ofs)
    | Oaddrstack ofs => exact .reg (.stack ofs)
    | Ocmp c => exact .cmp c _
    | _ => contradiction
  | [r] =>
    cases op with
    | Omove => exact .reg (.move r)
    | Oshift s a => exact .reg (.shifted (.Oshift s a r))
    | Oaddimm n => exact .reg (.add n r)
    | Oneg => exact .reg (.shifted (.Oneg r))
    | Onegshift s a => exact .reg (.shifted (.Onegshift s a r))
    | Oandimm n => exact .reg (.logical (.Oandimm n r))
    | Oorimm n => exact .reg (.logical (.Oorimm n r))
    | Oxorimm n => exact .reg (.logical (.Oxorimm n r))
    | Onot => exact .reg (.shifted (.Onot r))
    | Onotshift s a => exact .reg (.shifted (.Onotshift s a r))
    | Oshrximm n => exact .rounded .W n r
    | Ozext s => exact .reg (.field (.Ozext s) r)
    | Osext s => exact .reg (.field (.Osext s) r)
    | Oshlzext s a => exact .reg (.field (.Oshlzext s a) r)
    | Oshlsext s a => exact .reg (.field (.Oshlsext s a) r)
    | Ozextshr a s => exact .reg (.field (.Ozextshr a s) r)
    | Osextshr a s => exact .reg (.field (.Osextshr a s) r)
    | Oshiftl s a => exact .reg (.shifted (.Oshiftl s a r))
    | Oextend x a => exact .reg (.extend x a r)
    | Olowlong => exact .reg (.low r)
    | Oaddlimm n => exact .reg (.addl n r)
    | Onegl => exact .reg (.shifted (.Onegl r))
    | Oneglshift s a => exact .reg (.shifted (.Oneglshift s a r))
    | Oandlimm n => exact .reg (.logical (.Oandlimm n r))
    | Oorlimm n => exact .reg (.logical (.Oorlimm n r))
    | Oxorlimm n => exact .reg (.logical (.Oxorlimm n r))
    | Onotl => exact .reg (.shifted (.Onotl r))
    | Onotlshift s a => exact .reg (.shifted (.Onotlshift s a r))
    | Oshrlximm n => exact .rounded .X n r
    | Ozextl s => exact .reg (.field (.Ozextl s) r)
    | Osextl s => exact .reg (.field (.Osextl s) r)
    | Oshllzext s a => exact .reg (.field (.Oshllzext s a) r)
    | Oshllsext s a => exact .reg (.field (.Oshllsext s a) r)
    | Ozextshrl a s => exact .reg (.field (.Ozextshrl a s) r)
    | Osextshrl a s => exact .reg (.field (.Osextshrl a s) r)
    | Onegf => exact .reg (.scalar (.Onegf r))
    | Oabsf => exact .reg (.scalar (.Oabsf r))
    | Onegfs => exact .reg (.scalar (.Onegfs r))
    | Oabsfs => exact .reg (.scalar (.Oabsfs r))
    | Osingleoffloat => exact .reg (.scalar (.Osingleoffloat r))
    | Ofloatofsingle => exact .reg (.scalar (.Ofloatofsingle r))
    | Ointoffloat => exact .reg (.scalar (.Ointoffloat r))
    | Ointuoffloat => exact .reg (.scalar (.Ointuoffloat r))
    | Ofloatofint => exact .reg (.scalar (.Ofloatofint r))
    | Ofloatofintu => exact .reg (.scalar (.Ofloatofintu r))
    | Ointofsingle => exact .reg (.scalar (.Ointofsingle r))
    | Ointuofsingle => exact .reg (.scalar (.Ointuofsingle r))
    | Osingleofint => exact .reg (.scalar (.Osingleofint r))
    | Osingleofintu => exact .reg (.scalar (.Osingleofintu r))
    | Olongoffloat => exact .reg (.scalar (.Olongoffloat r))
    | Olonguoffloat => exact .reg (.scalar (.Olonguoffloat r))
    | Ofloatoflong => exact .reg (.scalar (.Ofloatoflong r))
    | Ofloatoflongu => exact .reg (.scalar (.Ofloatoflongu r))
    | Olongofsingle => exact .reg (.scalar (.Olongofsingle r))
    | Olonguofsingle => exact .reg (.scalar (.Olonguofsingle r))
    | Osingleoflong => exact .reg (.scalar (.Osingleoflong r))
    | Osingleoflongu => exact .reg (.scalar (.Osingleoflongu r))
    | Ocmp c => exact .cmp c _
    | _ => contradiction
  | [r, q] =>
    cases op with
    | Oadd => exact .bin .Oadd r q
    | Oaddshift s a => exact .reg (.shifted (.Oaddshift s a r q))
    | Osub => exact .bin .Osub r q
    | Osubshift s a => exact .reg (.shifted (.Osubshift s a r q))
    | Omul => exact .bin .Omul r q
    | Odiv => exact .reg (.scalar (.Odiv r q))
    | Odivu => exact .reg (.scalar (.Odivu r q))
    | Oand => exact .bin .Oand r q
    | Oandshift s a => exact .reg (.shifted (.Oandshift s a r q))
    | Oor => exact .bin .Oor r q
    | Oorshift s a => exact .reg (.shifted (.Oorshift s a r q))
    | Oxor => exact .bin .Oxor r q
    | Oxorshift s a => exact .reg (.shifted (.Oxorshift s a r q))
    | Obic => exact .bin .Obic r q
    | Obicshift s a => exact .reg (.shifted (.Obicshift s a r q))
    | Oorn => exact .bin .Oorn r q
    | Oornshift s a => exact .reg (.shifted (.Oornshift s a r q))
    | Oeqv => exact .bin .Oeqv r q
    | Oeqvshift s a => exact .reg (.shifted (.Oeqvshift s a r q))
    | Oshl => exact .bin .Oshl r q
    | Oshr => exact .bin .Oshr r q
    | Oshru => exact .bin .Oshru r q
    | Oaddl => exact .bin .Oaddl r q
    | Oaddlshift s a => exact .reg (.shifted (.Oaddlshift s a r q))
    | Oaddlext x a => exact .reg (.addext x a r q)
    | Osubl => exact .bin .Osubl r q
    | Osublshift s a => exact .reg (.shifted (.Osublshift s a r q))
    | Osublext x a => exact .reg (.subext x a r q)
    | Omull => exact .bin .Omull r q
    | Omullhs => exact .bin .Omullhs r q
    | Omullhu => exact .bin .Omullhu r q
    | Odivl => exact .reg (.scalar (.Odivl r q))
    | Odivlu => exact .reg (.scalar (.Odivlu r q))
    | Oandl => exact .bin .Oandl r q
    | Oandlshift s a => exact .reg (.shifted (.Oandlshift s a r q))
    | Oorl => exact .bin .Oorl r q
    | Oorlshift s a => exact .reg (.shifted (.Oorlshift s a r q))
    | Oxorl => exact .bin .Oxorl r q
    | Oxorlshift s a => exact .reg (.shifted (.Oxorlshift s a r q))
    | Obicl => exact .bin .Obicl r q
    | Obiclshift s a => exact .reg (.shifted (.Obiclshift s a r q))
    | Oornl => exact .bin .Oornl r q
    | Oornlshift s a => exact .reg (.shifted (.Oornlshift s a r q))
    | Oeqvl => exact .bin .Oeqvl r q
    | Oeqvlshift s a => exact .reg (.shifted (.Oeqvlshift s a r q))
    | Oshll => exact .bin .Oshll r q
    | Oshrl => exact .bin .Oshrl r q
    | Oshrlu => exact .bin .Oshrlu r q
    | Oaddf => exact .reg (.scalar (.Oaddf r q))
    | Osubf => exact .reg (.scalar (.Osubf r q))
    | Omulf => exact .reg (.scalar (.Omulf r q))
    | Odivf => exact .reg (.scalar (.Odivf r q))
    | Oaddfs => exact .reg (.scalar (.Oaddfs r q))
    | Osubfs => exact .reg (.scalar (.Osubfs r q))
    | Omulfs => exact .reg (.scalar (.Omulfs r q))
    | Odivfs => exact .reg (.scalar (.Odivfs r q))
    | Ocmp c => exact .cmp c _
    | Osel c ty => exact .sel c ty r q _
    | _ => contradiction
  | [r, q, u] =>
    cases op with
    | Omuladd => exact .reg (.scalar (.Omuladd r q u))
    | Omulsub => exact .reg (.scalar (.Omulsub r q u))
    | Omulladd => exact .reg (.scalar (.Omulladd r q u))
    | Omullsub => exact .reg (.scalar (.Omullsub r q u))
    | Ocmp c => exact .cmp c _
    | Osel c ty => exact .sel c ty r q _
    | _ => contradiction
  | r :: q :: u :: z :: rest =>
    cases op with
    | Ocmp c => exact .cmp c _
    | Osel c ty => exact .sel c ty r q _
    | _ => contradiction

theorem SupportedCode.of_translation {syms : Symbols} {f : Mach.Function} {c : Mach.code}
    {before : Bool} {ac : Code} (tr : transl_code syms f c before = .ok ac) :
    SupportedCode true c := by
  induction c generalizing ac before with
  | nil => exact .nil
  | cons i c ih =>
    obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
    have tail := ih hk
    cases i with
    | Mgetstack => exact .get tail
    | Msetstack => exact .put tail
    | Mgetparam => exact .param tail
    | Mop op args dst =>
      change transl_op syms.relocatable op args dst k = .ok ac at hi
      exact .op (.of_translation hi) tail
    | Mload => exact .load tail
    | Mstore => exact .store tail
    | Mcall => exact .call rfl tail
    | Mtailcall => exact .tailcall rfl tail
    | Mbuiltin => exact .builtin tail
    | Mlabel => exact .label tail
    | Mgoto => exact .jump tail
    | Mcond => exact .branch tail
    | Mjumptable => exact .table tail
    | Mreturn => exact .returning tail

end LCC.AArch64.Asmgen
