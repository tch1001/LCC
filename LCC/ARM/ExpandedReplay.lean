/- Expanded code replays the paths of plain instructions, and runs the
   copies at the borders of calls. -/
import LCC.ARM.ExpandedLayout
import LCC.ARM.ExpandedCopies

namespace LCC.ARM.Expanded
open Asm Asmexpand Preg Asmgen

variable [Offsets] [Caller]

/-- Silent steps, counted. -/
inductive Runs (cfg : Config) (ge : Genv Asm.Fundef) : Nat → State → State → Prop where
  | refl (s : State) : Runs cfg ge 0 s s
  | cons {n : Nat} {s mid t : State} (h : advance cfg ge s = some mid) (run : Runs cfg ge n mid t) :
      Runs cfg ge (n+1) s t

theorem Runs.trans {cfg : Config} {ge : Genv Asm.Fundef} {n k : Nat} {s mid t : State}
    (h : Runs cfg ge n s mid) (g : Runs cfg ge k mid t) : Runs cfg ge (n+k) s t := by
  induction h with
  | refl => rwa [Nat.zero_add]
  | @cons n _ _ _ step _ ih => rw [Nat.add_right_comm]; exact .cons step (ih g)

theorem Runs.one {cfg : Config} {ge : Genv Asm.Fundef} {s t : State} (h : advance cfg ge s = some t) :
    Runs cfg ge 1 s t := .cons h (.refl _)

/-- A function before and after expansion. -/
structure Here (cfg : Config) (te xe : Genv Asm.Fundef) (fb : Block) (f xf : Function) : Prop where
  find : te.find_funct_ptr fb = some (.Internal f)
  xfind : xe.find_funct_ptr fb = some (.Internal xf)
  layout : Layout cfg f xf
  small : (f.fn_code.length : Int) ≤ I32.max_unsigned
  symbols : xe.symbols = te.symbols

/-- The same registers, at the corresponding instruction. -/
def Follows (cfg : Config) (fb : Block) (f : Function) (xs rs : Regset) : Prop :=
  ∃ n : Nat, n ≤ f.fn_code.length ∧ rs PC = Vptr fb (I32.repr n) ∧
    xs = at_ rs (Vptr fb (I32.repr (place cfg f n)))

theorem repr_toNat {n : Nat} (h : (n : Int) ≤ I32.max_unsigned) : (I32.repr n).toNat = n := by
  have := I32.unsigned_repr n (by omega) h
  unfold I32.unsigned at this
  omega

theorem repr_next (n k : Nat) : I32.add (I32.repr n) (I32.repr k) = I32.repr ((n+k : Nat) : Int) := by
  unfold I32.repr I32.add
  rw [← BitVec.ofInt_add]; simp

theorem next_place (fb : Block) (n : Nat) :
    Val.offset_ptr (Vptr fb (I32.repr n)) 1 = Vptr fb (I32.repr ((n+1 : Nat) : Int)) :=
  congrArg (Vptr fb) (repr_next n 1)

variable {cfg : Config} {te xe : Genv Asm.Fundef} {fb : Block} {f xf : Function} {rs rs' xs : Regset}
  {ext : ExternalCall} {m m' : Mem} {c k : Code} {i : Instruction} {n : Nat}

/-- Execution inside of an expanded function. -/
theorem at_code (H : Here cfg te xe fb f xf) (hx : xs PC = Vptr fb (I32.repr n))
    (hn : n ≤ xf.fn_code.length) (hc : xf.fn_code.drop n = c) : AtCode xe fb xf xs c := by
  have small := H.layout.small
  refine ⟨_,hx,H.xfind,small,?_,?_⟩ <;> rw [repr_toNat (by omega)]
  · exact hn
  · exact hc

/-- Neither a call nor a jump to an address. -/
def stays : Instruction → Bool
  | .Pbreg .. | .Pblsymb .. | .Pblreg .. => false
  | _ => true

theorem linked_stays {s t : State} (hi : stays i = true) : linked xe xf i s t = t := by
  cases i <;> first | rfl | cases hi

theorem advance_linked {r : Regs} {s : State} (h : AtCode xe fb xf r.rs (i :: k))
    (e : exec cfg xe.symbols xf i ⟨r,m⟩ = some s) : advance cfg xe ⟨r,m⟩ = some (linked xe xf i ⟨r,m⟩ s) := by
  simp only [advance,h.fetch_head,Option.bind_eq_bind,Option.bind_some,e,Option.map_some]

theorem advance_of {r : Regs} {s : State} (h : AtCode xe fb xf r.rs (i :: k)) (hi : stays i = true)
    (e : exec cfg xe.symbols xf i ⟨r,m⟩ = some s) : advance cfg xe ⟨r,m⟩ = some s := by
  rw [advance_linked h e,linked_stays hi]

theorem plain_stays (h : plain i = true) : stays i = true := by
  cases i <;> first | rfl | cases h

private theorem plain_expand (hp : plain i = true) (sg : Signature) (l : Pos) :
    lower cfg sg l i = .ok [i] := by
  cases i <;> first | rfl | cases hp

theorem replay_step (H : Here cfg te xe fb f xf) (hf : Follows cfg fb f xs rs) (odd : Freg → Val)
    (calm : Calm te ⟨rs,m⟩) (h : Asm.Step cfg te ext ⟨rs,m⟩ [] ⟨rs',m'⟩) :
    ∃ xs' odd', advance cfg xe ⟨⟨xs,odd⟩,m⟩ = some ⟨⟨xs',odd'⟩,m'⟩ ∧ Follows cfg fb f xs' rs' := by
  obtain ⟨n,hn,pc,rfl⟩ := hf
  obtain ⟨f',i,hfetch,hp⟩ := calm
  have small := H.small
  have hi : f' = f ∧ f.fn_code[n]? = some i := by
    simp only [fetch,pc,H.find,find_instr,repr_toNat (show (n : Int) ≤ _ by omega),
      Option.bind_eq_bind,Option.pure_def] at hfetch
    obtain ⟨j,hj,e⟩ := Option.bind_eq_some_iff.mp hfetch
    cases e
    exact ⟨rfl,hj⟩
  obtain ⟨rfl,hi⟩ := hi
  have step : exec_instr cfg te.symbols f' i rs m = some ⟨rs',m'⟩ := by
    generalize e : (⟨rs',m'⟩ : Asm.State) = s' at h
    cases h with
    | internal h =>
      simp only [internal_step,hfetch,Option.bind_eq_bind,Option.bind_some] at h
      exact h
    | builtin h => rw [hfetch] at h; cases h; cases hp
    | external_fn hpc hf =>
      rw [pc] at hpc
      obtain ⟨rfl,_⟩ := Val.Vptr.inj hpc
      rw [H.find] at hf; cases hf
  obtain ⟨lt,gi⟩ := List.getElem?_eq_some_iff.mp hi
  have hd : f'.fn_code.drop n = i :: f'.fn_code.drop (n+1) := by
    rw [List.drop_eq_getElem_cons lt,gi]
  have pn := H.layout.bound hd
  obtain ⟨a,ha,code,next⟩ := H.layout.head hd
  rw [plain_expand hp] at ha; cases ha
  have atx := at_code (xs := at_ rs (Vptr fb (I32.repr (place cfg f' n)))) H at_pc pn code
  have run : ∀ {r'}, exec_instr cfg te.symbols xf i (at_ rs (Vptr fb (I32.repr (place cfg f' n)))) m =
      some ⟨r',m'⟩ → ∃ odd', advance cfg xe ⟨⟨at_ rs (Vptr fb (I32.repr (place cfg f' n))),odd⟩,m⟩ =
        some ⟨⟨r',odd'⟩,m'⟩ := by
    intro r' e
    rw [← H.symbols] at e
    obtain ⟨odd',e⟩ := exec_plain (r := ⟨_,odd⟩) hp e
    exact ⟨odd',advance_of atx (plain_stays hp) e⟩
  rcases plain_moves hp step with ⟨fall,all⟩|⟨l,b,pos,hl,pc',⟨o,old⟩,all⟩
  · obtain ⟨odd',e⟩ := run (all xf _)
    refine ⟨_,odd',e,n+1,lt,?_,?_⟩
    · rw [fall,pc,next_place]
    · rw [next_place,next]; rfl
  · obtain ⟨hl',le⟩ := H.layout.label hl
    rw [pc] at old; cases old
    obtain ⟨odd',e⟩ := run (all xf _ _ _ hl')
    exact ⟨_,odd',e,pos,le,pc',rfl⟩

theorem replay (H : Here cfg te xe fb f xf) {s s' : Asm.State} (run : Quiet cfg te ext s s')
    {xs : Regset} (hf : Follows cfg fb f xs s.rs) (odd : Freg → Val) :
    ∃ n xs' odd', Runs cfg xe n ⟨⟨xs,odd⟩,s.m⟩ ⟨⟨xs',odd'⟩,s'.m⟩ ∧ Follows cfg fb f xs' s'.rs := by
  induction run generalizing xs odd with
  | refl => exact ⟨0,xs,odd,.refl _,hf⟩
  | cons calm h _ ih =>
    obtain ⟨xs',odd',e,hf⟩ := replay_step H hf odd calm h
    obtain ⟨n,xs₂,odd₂,run,hf⟩ := ih hf odd'
    exact ⟨n+1,xs₂,odd₂,.cons e run,hf⟩

theorem replay_progress (H : Here cfg te xe fb f xf) {s s' : Asm.State}
    (run : QuietProgress cfg te ext s s') {xs : Regset} (hf : Follows cfg fb f xs s.rs)
    (odd : Freg → Val) :
    ∃ n xs' odd', 0 < n ∧ Runs cfg xe n ⟨⟨xs,odd⟩,s.m⟩ ⟨⟨xs',odd'⟩,s'.m⟩ ∧ Follows cfg fb f xs' s'.rs := by
  cases run with
  | cons calm h run =>
    obtain ⟨xs',odd',e,hf⟩ := replay_step H hf odd calm h
    obtain ⟨n,xs₂,odd₂,run,hf⟩ := replay H run hf odd'
    exact ⟨n+1,xs₂,odd₂,Nat.succ_pos _,.cons e run,hf⟩

/-! ## Copies -/

def isCopy : Instruction → Bool
  | .Pfcpyd .. | .Pfcpy_sf .. | .Pfcpy_fs .. | .Pfcpy_if .. | .Pfcpy_fi .. | .Pfcpy_iif .. | .Pfcpy_fii .. => true
  | _ => false

theorem emit_copies {dir : Direction} {xs : List Copy} : ∀ i ∈ emitCopies dir xs, isCopy i = true := by
  intro i h
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp h
  cases a <;> cases dir <;> simp only [Copy.emit] at h <;> (try split at h) <;> simp at h <;> subst h <;> rfl

/-- The same registers at another address. -/
def Regs.at (r : Regs) (v : Val) : Regs := ⟨at_ r.rs v,r.odd⟩

private theorem get_at (r : Regs) (v : Val) (s : Freg × Bool) : (r.at v).get s = r.get s := rfl

private theorem set_at (r : Regs) (v x : Val) (s : Freg × Bool) : (r.at v).set s x = (r.set s x).at v := by
  obtain ⟨f,b⟩ := s
  cases b <;> simp [Regs.set,Regs.at,Regs.setOdd,Regs.get]

theorem move_at {i : Instruction} (h : isCopy i = true) (r : Regs) (v : Val) :
    ∃ r', r.move i = some r' ∧ (r.at v).move i = some (r'.at v) ∧ r'.rs PC = r.rs PC := by
  have pc : ∀ s x, (r.set s x).rs PC = r.rs PC := fun s x => r.set_rest _ _ _ (by simp)
  cases i <;> first | (cases h; done) | skip
  case Pfcpyd => exact ⟨_,rfl,by simp [Regs.move,Regs.at,Regs.setOdd],rfl⟩
  case Pfcpy_sf => exact ⟨_,rfl,by simp [Regs.move,get_at,set_at],pc _ _⟩
  case Pfcpy_fs => exact ⟨_,rfl,by simp [Regs.move,get_at,set_at],pc _ _⟩
  case Pfcpy_if => exact ⟨_,rfl,by simp [Regs.move,get_at]; simp [Regs.at],rfl⟩
  case Pfcpy_fi => exact ⟨_,rfl,by simp [Regs.move,set_at]; simp [Regs.at],pc _ _⟩
  case Pfcpy_iif => exact ⟨_,rfl,by simp [Regs.move,get_at]; simp [Regs.at],rfl⟩
  case Pfcpy_fii => exact ⟨_,rfl,by simp [Regs.move,Regs.at,Regs.setOdd],rfl⟩

theorem moves_at {code : Code} (h : ∀ i ∈ code, isCopy i = true) (r : Regs) (v : Val) :
    moves code (r.at v) = (moves code r).at v ∧ (moves code r).rs PC = r.rs PC := by
  induction code generalizing r with
  | nil => exact ⟨rfl,rfl⟩
  | cons i code ih =>
    obtain ⟨r',e,e',pc⟩ := move_at (h i (by simp)) r v
    obtain ⟨a,b⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) r'
    have c : ∀ x, moves (i :: code) x = moves code ((x.move i).getD x) := fun _ => rfl
    rw [c,c,e,e']
    exact ⟨a,b.trans pc⟩

/-- Copies in the code run as a function on registers. -/
theorem run_copies (H : Here cfg te xe fb f xf) {code : Code} (hc : ∀ i ∈ code, isCopy i = true)
    (r : Regs) (m : Mem) (hx : r.rs PC = Vptr fb (I32.repr n))
    (hn : n ≤ xf.fn_code.length) (hd : xf.fn_code.drop n = code ++ k) :
    Runs cfg xe code.length ⟨r,m⟩
      ⟨(moves code r).at (Vptr fb (I32.repr ((n + code.length : Nat) : Int))),m⟩ ∧
    n + code.length ≤ xf.fn_code.length ∧ xf.fn_code.drop (n + code.length) = k := by
  induction code generalizing r n with
  | nil =>
    refine ⟨?_,hn,hd⟩
    have : r.at (Vptr fb (I32.repr ((n + 0 : Nat) : Int))) = r := by
      simp only [Regs.at,Nat.add_zero,← hx,at_self]
    simp only [moves_nil,List.length_nil,this]
    exact .refl _
  | cons i code ih =>
    obtain ⟨r',e,_,pc⟩ := move_at (hc i (by simp)) r Vundef
    have here := at_code H hx hn hd
    have lt : n < xf.fn_code.length := by
      have := congrArg List.length hd
      simp at this; omega
    have hd' : xf.fn_code.drop (n+1) = code ++ k := by
      rw [← List.drop_drop,hd]; rfl
    have step : advance cfg xe ⟨r,m⟩ = some ⟨⟨nextinstr r'.rs,r'.odd⟩,m⟩ :=
      advance_of here (by have := hc i (by simp); cases i <;> first | rfl | cases this) (by simp only [exec,e])
    have eq : (⟨nextinstr r'.rs,r'.odd⟩ : Regs) = r'.at (Vptr fb (I32.repr ((n+1 : Nat) : Int))) := by
      simp only [Regs.at,nextinstr,pc,hx,next_place,at_]
    rw [eq] at step
    obtain ⟨run,le,rest⟩ := ih (fun j hj => hc j (List.mem_cons_of_mem _ hj))
      (r'.at (Vptr fb (I32.repr ((n+1 : Nat) : Int)))) (at_pc (rs := r'.rs)) lt hd'
    obtain ⟨a,_⟩ := moves_at (fun j hj => hc j (List.mem_cons_of_mem _ hj)) r'
      (Vptr fb (I32.repr ((n+1 : Nat) : Int)))
    have c : moves (i :: code) r = moves code r' := by
      change moves code ((r.move i).getD r) = _; rw [e]; rfl
    rw [a] at run
    have len : n + (code.length + 1) = n + 1 + code.length := by omega
    simp only [List.length_cons,c,len]
    refine ⟨?_,le,rest⟩
    simp only [Regs.at,at_at] at run
    exact .cons step run

end LCC.ARM.Expanded
