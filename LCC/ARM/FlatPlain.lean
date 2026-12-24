/- Mach instructions that stay in their function run as plain assembly
   instructions, and expanded code replays them. -/
import LCC.ARM.ExpandedFrame
import LCC.ARM.ForwardSimulation

namespace LCC.ARM.Flat
open Asm Asmexpand Preg Asmgen Expanded

variable [Offsets] [Caller] {cfg : Config} {ge : Mach.genv} {te xe : Genv Asm.Fundef} {ext : ExternalCall}
  {below : List Mach.Stackframe} {fb : Block} {sp : Val} {i : Mach.Instruction} {c c' : Mach.Code}
  {ms ms' : Mach.regset} {rs : Regset} {m m' tm : Mem}

/-- The next instruction neither leaves the function nor calls a builtin. -/
def Ahead : Mach.State → Prop
  | .State _ _ _ (i :: _) _ _ => plain i = true
  | _ => False

theorem plain_progress {st st' : Mach.State} {tr : Trace} {t : Asm.State} (hp : Ahead st)
    (h : Mach.Step cfg ext (return_address_offset cfg) ge st tr st')
    (hm : ExtMatch cfg ge te st t) (env : Asmgen.EnvMatch cfg ge te) :
    ∃ t', QuietProgress cfg te ext t t' ∧ ExtMatch cfg ge te st' t' := by
  obtain ⟨rs, tm⟩ := t
  obtain ⟨mem,live,hm⟩ := hm
  have next := live.step h
  cases h <;> simp only [state_mem,with_mem] at mem hm <;> try (simp [Ahead,plain] at hp; done)
  case exec_Mlabel =>
    obtain ⟨out,steps,mt⟩ := exec_Mlabel ext hm
    exact ⟨_,steps,mem,next,mt⟩
  case exec_Mop ev hrs =>
    subst_vars
    rw [mem.valid] at ev
    obtain ⟨out,steps,mt⟩ := exec_Mop env ext hm ev
    exact ⟨_,steps,mem,next,mt⟩
  case exec_Mcond_true ev find lookup hrs =>
    subst_vars
    rw [mem.valid] at ev
    obtain ⟨out,steps,mt⟩ := exec_Mcond_true ext hm ev find lookup
    exact ⟨_,steps,mem,next,mt⟩
  case exec_Mcond_false ev hrs =>
    subst_vars
    rw [mem.valid] at ev
    obtain ⟨out,steps,mt⟩ := exec_Mcond_false ext hm ev
    exact ⟨_,steps,mem,next,mt⟩
  case exec_Mgoto find lookup =>
    obtain ⟨out,steps,mt⟩ := exec_Mgoto ext hm find lookup
    exact ⟨_,steps,mem,next,mt⟩
  case exec_Mjumptable arg idx find lookup hrs =>
    subst_vars
    obtain ⟨out,steps,mt⟩ := exec_Mjumptable ext hm arg idx find lookup
    exact ⟨_,steps,mem,next,mt⟩
  case exec_Mgetstack ld =>
    obtain ⟨_,tl,less⟩ := mem.load_stack ld
    obtain ⟨out,steps,mt⟩ := exec_Mgetstack ext hm tl
    exact ⟨_,steps,mem,next,mt.lower less⟩
  case exec_Mgetparam find link ld hrs =>
    subst_vars
    obtain ⟨_,tl,less⟩ := mem.load_stack ld
    obtain ⟨out,steps,mt⟩ := exec_Mgetparam ext hm find
      (mem.load_frame link (LiveStack.links live.2).1) tl
    exact ⟨_,steps,mem,next,mt.lower less⟩
  case exec_Mload ev ld hrs =>
    subst_vars
    obtain ⟨_,tl,less⟩ := mem.load ld
    obtain ⟨out,steps,mt⟩ := exec_Mload ext hm ev tl
    exact ⟨_,steps,mem,next,mt.lower less⟩
  case exec_Mstore ev save hrs =>
    subst_vars
    obtain ⟨_,ts,mem'⟩ := mem.store save (hm.agree.data _)
    obtain ⟨out,steps,mt⟩ := exec_Mstore ext hm ev ts
    exact ⟨_,steps,mem',next,mt⟩
  case exec_Msetstack save hrs =>
    subst_vars
    obtain ⟨_,ts,mem'⟩ := mem.store_stack save (hm.agree.data _)
    obtain ⟨out,steps,mt⟩ := exec_Msetstack ext hm ts
    exact ⟨_,steps,mem',next,mt⟩

/-! ## States -/

/-- A function through both translations. -/
structure Built (cfg : Config) (ge : Mach.genv) (te xe : Genv Asm.Fundef) (fb : Block) (f : Mach.Function)
    (tf xf : Asm.Function) : Prop where
  find : ge.find_funct_ptr fb = some (.Internal f)
  trans : transf_function cfg f = .ok tf
  here : Here cfg te xe fb tf xf
  fixed : f.fn_sig.sig_cc.cc_vararg = none

/-- The function was entered with this much stack below its caller. -/
def Below (f : Mach.Function) (s : Stack) (sp : Val) : Prop :=
  ∃ b p, s.sp = Vptr b p ∧ sp = Vptr b (p - I32.repr f.fn_stacksize)

/-- The code `c` starts at position `n` of the assembly function. -/
structure Site (cfg : Config) (f : Mach.Function) (tf : Asm.Function) (c : Mach.Code) (ep : Bool)
    (n : Nat) (tc : Asm.Code) : Prop where
  body : transl_code cfg f c ep = .ok tc
  le : n ≤ tf.fn_code.length
  code : tf.fn_code.drop n = tc

def pc_at (cfg : Config) (fb : Block) (tf : Asm.Function) (n : Nat) : Val :=
  Vptr fb (I32.repr (place cfg tf n))

inductive Stacks (cfg : Config) (ge : Mach.genv) (te xe : Genv Asm.Fundef) : Stack → Prop where
  | base {b p} : Stacks cfg ge te xe (.base (Vptr b p))
  | frame {fb sp ra sg c s f tf xf n tc} {p : Nat} (rest : Stacks cfg ge te xe s)
      (built : Built cfg ge te xe fb f tf xf) (under : Below f s sp) (site : Site cfg f tf c false n tc)
      (ret : ra = Vptr fb (Offsets.saved xf.fn_code p))
      (back : Offsets.found xf.fn_code (Offsets.saved xf.fn_code p) = I32.repr p) (le : p ≤ xf.fn_code.length)
      (code : xf.fn_code.drop p = fixup_result cfg .incoming sg ++ xf.fn_code.drop (place cfg tf n))
      (after : place cfg tf n = p + (fixup_result cfg .incoming sg).length) :
      Stacks cfg ge te xe (.frame fb sp ra sg c s)

/-- Registers as the callee, or the caller on return, finds them. -/
def Lands (code : Code) (rs : Mach.regset) (r : Regs) : Prop :=
  ∀ q, Lessdef (rs q) ((moves code r).rs (preg_of q))

inductive MatchX (cfg : Config) (ge : Mach.genv) (te xe : Genv Asm.Fundef) :
    Flat.State → Expanded.State → Prop where
  | state {s fb sp c rs m f tf xf ep n tc r tm} (stack : Stacks cfg ge te xe s)
      (built : Built cfg ge te xe fb f tf xf) (under : Below f s sp) (site : Site cfg f tf c ep n tc)
      (pc : r.rs PC = pc_at cfg fb tf n) (ag : Agree rs sp r.rs) (parent : ep → r.rs (IR .IR12) = s.sp)
      (mem : Extends m tm) : MatchX cfg ge te xe (.State s fb sp c rs m) ⟨r,tm⟩
  | call {s fb rs m r tm} (stack : Stacks cfg ge te xe s) (pc : r.rs PC = Vptr fb 0)
      (lr : r.rs (IR RA) = s.ra) (hsp : r.rs (IR SP) = s.sp)
      (args : ∀ fd, ge.find_funct_ptr fb = some fd →
        Lands (fixup_arguments cfg .incoming (Mach.funsig fd))
          (cross (argumentCopies cfg (Mach.funsig fd)) rs) r)
      (mem : Extends m tm) : MatchX cfg ge te xe (.Call s fb rs m) ⟨r,tm⟩
  | ret {s sg rs m r tm} (stack : Stacks cfg ge te xe s) (pc : r.rs PC = arrive xe s.ra) (hsp : r.rs (IR SP) = s.sp)
      (res : Lands (fixup_result cfg .incoming sg) (cross (resultCopies cfg sg) rs) r)
      (mem : Extends m tm) : MatchX cfg ge te xe (.Return s sg rs m) ⟨r,tm⟩

theorem Stacks.sp_pointer {s : Stack} (h : Stacks cfg ge te xe s) : ∃ b p, s.sp = Vptr b p := by
  cases h with
  | base => exact ⟨_,_,rfl⟩
  | frame _ _ under => obtain ⟨b,p,_,e⟩ := under; exact ⟨_,_,e⟩

theorem at_agree {r : Regset} {v : Val} (ag : Agree ms sp r) : Agree ms sp (at_ r v) :=
  ⟨ag.stack,fun q => by rw [at_other (by cases q <;> nofun)]; exact ag.data q⟩

/-- A frame that shows the caller's stack pointer to the simulation of
    assembly generation. -/
private theorem shadow {f : Mach.Function} {tf xf : Asm.Function} {n : Nat} {tc : Asm.Code} {ep : Bool}
    {s : Stack} {r : Regs} (stack : Stacks cfg ge te xe s) (built : Built cfg ge te xe fb f tf xf)
    (under : Below f s sp) (site : Site cfg f tf c ep n tc) (ag : Agree ms sp r.rs)
    (parent : ep → r.rs (IR .IR12) = s.sp) (mem : Extends m tm) :
    ∃ ra, ExtMatch cfg ge te
      (.State [.Stackframe fb s.sp (Vptr fb ra) []] fb sp c ms m) ⟨at_ r.rs (Vptr fb (I32.repr n)),tm⟩ := by
  have size := (transf_function_inv built.trans).2.1
  have len := repr_toNat size
  obtain ⟨b,p,e,e'⟩ := under
  refine ⟨I32.repr tf.fn_code.length,mem,⟨by rw [e']; simp,by rw [e]; simp,by simp,trivial⟩,
    .state (.cons .nil built.find ?_ ⟨[],rfl⟩) built.find built.trans site.body ?_ (at_agree ag) parent⟩
  · intro tf' tc' h h'
    rw [built.trans] at h; cases h
    cases h'
    rw [len]; exact ⟨Nat.le_refl _,List.drop_length⟩
  · have := site.le
    have small := repr_toNat (n := n) (by omega)
    exact ⟨_,at_pc,built.here.find,size,by rw [small]; exact site.le,by rw [small]; exact site.code⟩

/-- One Mach instruction in expanded code. -/
theorem plain_step {s : Stack} {r : Regs} (env : Asmgen.EnvMatch cfg ge te) (hp : plain i = true)
    (h : ∀ below, Mach.parent_sp below = s.sp →
      Mach.Step cfg ext (return_address_offset cfg) ge (.State below fb sp (i :: c) ms m) []
        (.State below fb sp c' ms' m'))
    (hm : MatchX cfg ge te xe (.State s fb sp (i :: c) ms m) ⟨r,tm⟩) :
    ∃ n t, 0 < n ∧ Runs cfg xe n ⟨r,tm⟩ t ∧ MatchX cfg ge te xe (.State s fb sp c' ms' m') t := by
  cases hm with
  | @state _ _ _ _ _ _ f tf xf ep n _ _ _ stack built under site pc ag parent mem =>
    obtain ⟨ra,hm⟩ := shadow stack built under site ag parent mem
    obtain ⟨⟨rs',tm'⟩,steps,mem',_,hm'⟩ := plain_progress (t := ⟨_,_⟩) (show Ahead (.State _ _ _ (i :: c) _ _) from hp) (h _ rfl) hm env
    have fol : Follows cfg fb tf r.rs (at_ r.rs (Vptr fb (I32.repr n))) :=
      ⟨n,site.le,at_pc,by rw [at_at,← show r.rs PC = Vptr fb (I32.repr (place cfg tf n)) from pc,at_self]⟩
    obtain ⟨k,xs',odd',pos,run,n',hn',pc',eq⟩ := replay_progress built.here steps fol r.odd
    cases hm' with
    | state _ find' trans' body' atc ag' parent' =>
      rw [built.find] at find'; cases find'
      rw [built.trans] at trans'; cases trans'
      obtain ⟨ofs,ep',_,_,_,hc⟩ := atc
      have e : I32.repr n' = ofs := (Val.Vptr.inj (pc'.symm.trans ep')).2
      have size := (transf_function_inv built.trans).2.1
      rw [← e,repr_toNat (by omega)] at hc
      subst eq
      exact ⟨k,_,pos,run,.state stack built under ⟨body',hn',hc⟩ (at_pc (rs := rs')) (at_agree ag') parent' mem'⟩

end LCC.ARM.Flat
