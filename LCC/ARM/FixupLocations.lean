/- Connect the argument-shuffle plan to Conventions1.loc_arguments. -/
import LCC.ARM.Fixup

namespace LCC.ARM.Asmexpand

def Copy.mreg : Copy → Mreg
  | .single f _ | .double f _ | .coreSingle f | .coreDouble _ f => freg_param f

def fpLocation : Rpair Loc → Option Mreg
  | .One (.R r) => if mreg_type r = .Tany64 then some r else none
  | _ => none

@[simp] private theorem fp_long (big : Bool) (x y : Loc) :
    fpLocation (longPair big x y) = none := by cases big <;> rfl

@[simp] private theorem fp_ireg (i : Int) :
    fpLocation (.One (.R (ireg_param i))) = none := by simp [fpLocation]

@[simp] private theorem fp_freg (i : Int) :
    fpLocation (.One (.R (freg_param i))) = some (freg_param i) := by simp [fpLocation]

@[simp] private theorem fp_stack (i : Int) (t : Typ) :
    fpLocation (.One (.S .Outgoing i t)) = none := rfl

private theorem frozenHF (ts : List Typ) (p : Pack) (h : 8 ≤ p.fr) : actionsHF ts p = [] := by
  cases ts
  · rfl
  · rw [actionsHF.eq_def]
    dsimp only
    rw [if_pos h]

private theorem frozenSF (ts : List Typ) (big : Bool) (i : Nat) (h : 4 ≤ i) :
    actionsSF big ts i = [] := by
  cases ts
  · rfl
  · rw [actionsSF.eq_def]
    dsimp only
    rw [if_pos h]

private theorem fpHF (big : Bool) (ts : List Typ) (p : Pack) (ir ofs : Int) :
    (loc_arguments_hf big ts ir p.fr ofs).filterMap fpLocation =
      (actionsHF ts p).map Copy.mreg := by
  induction ts generalizing ir ofs p with
  | nil => rfl
  | cons t ts ih =>
    unfold loc_arguments_hf at *
    rw [actionsHF.eq_def]
    dsimp only
    by_cases h : 8 ≤ p.fr
    · rw [if_pos h]
      have hc : ¬(p.fr : Int) < 8 := by omega
      have hh (i k : Int) : (assign (placeHF big) ts ⟨i,p.fr,k⟩).filterMap fpLocation = [] := by
        rw [ih, frozenHF _ _ h]; rfl
      cases t <;> simp [assign, placeHF, hc, regPair, stackPair, hh, -List.filterMap_eq_nil_iff]
      all_goals split <;> simp [hh, -List.filterMap_eq_nil_iff]
    · rw [if_neg h]
      have hc : (p.fr : Int) < 8 := by omega
      cases t <;> simp [assign, placeHF, hc, regPair, stackPair]
      all_goals try split <;> simp [ih]
      all_goals
        rcases p with ⟨f,d,_|s⟩
        all_goals simp [Copy.mreg, Pack.single, Pack.double] at *
        all_goals
          generalize hq : Pack.mk (f+1) _ _ = q
          have hh := ih q ir ofs
          rw [← hq] at hh ⊢
          simpa using hh

private theorem fpSF (big : Bool) (ts : List Typ) (i : Nat) :
    (loc_arguments_sf big ts (i-4)).filterMap fpLocation =
      (actionsSF big ts i).map Copy.mreg := by
  induction ts generalizing i with
  | nil => rfl
  | cons t ts ih =>
    unfold loc_arguments_sf at *
    rw [actionsSF.eq_def]
    dsimp only
    have h1 : (i:Int) - 4 + 1 = ↑(i+1 : Nat) - (4:Int) := by omega
    have h2 : align (i-4) 2 = ↑(evenWord i) - (4:Int) := by unfold align evenWord; omega
    have h3 : (evenWord i:Int) - 4 + 2 = ↑(evenWord i+2 : Nat) - (4:Int) := by omega
    by_cases h : 4 ≤ i
    · rw [if_pos h]
      have hc : ¬(i : Int)-4 < 0 := by omega
      have hd : ¬(evenWord i : Int)-4 < 0 := by unfold evenWord; omega
      cases t <;> simp [assign, placeSF, slot_typesize, h2, hc, hd, h1, h3, ih, stackPair,
        -Int.natCast_add, -List.filterMap_eq_nil_iff, frozenSF ts big (i+1) (by omega),
        frozenSF ts big (evenWord i+2) (by omega)]
    · rw [if_neg h]
      have hc : (i : Int)-4 < 0 := by omega
      have hd : (evenWord i : Int)-4 < 0 ↔ evenWord i < 4 := by omega
      cases t <;> simp [assign, placeSF, slot_typesize, h2, hc, hd, h1, h3, ih, regPair, stackPair,
        -Int.natCast_add, -List.filterMap_eq_nil_iff, Copy.mreg]
      all_goals
        by_cases he : evenWord i < 4
        · simp [he, ih, -Int.natCast_add, Copy.mreg]
        · simp [he, ih, -List.filterMap_eq_nil_iff, -Int.natCast_add, frozenSF ts big (evenWord i+2) (by omega)]

/-- Exactly one action per floating argument in a pre-expansion VFP
    register. Arguments in memory, long pairs and integer arguments
    contribute no actions. -/
theorem argument_locations (cfg : Config) (sg : Signature) :
    (loc_arguments cfg sg).filterMap fpLocation = (argumentCopies cfg sg).map Copy.mreg := by
  unfold loc_arguments argumentCopies
  split
  · exact fpHF _ _ .start 0 0
  · exact fpSF _ _ 0

end LCC.ARM.Asmexpand
