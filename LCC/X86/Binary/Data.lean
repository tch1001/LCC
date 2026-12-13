/- Public, file-backed, writable integer globals and RIP-relative PC32
   references. No COMMON, NOBITS or address-bearing initializers. -/
import LCC.X86.Binary.Input

namespace LCC.Binary
open Elf Asm

abbrev WritableObject (b : ByteArray) (linked : Bool) (s : Symbol) : Prop :=
  let c := sh b s.sec
  0 < s.index ∧ s.info = 0x11 ∧ s.visibility = 0 ∧
  InFile b s.sec ∧ c.kind = 1 ∧ c.flags = 3 ∧
  (linked = true ∨ c.addr = 0) ∧ c.addr ≤ s.addr ∧ 0 < s.size ∧
  s.addr + s.size ≤ c.addr + c.size ∧ c.addr + c.size ≤ 2^64 ∧
  s.off b + s.size ≤ b.size

def variableIds (p : Asm.program) : List Ident :=
  (p.prog_defs.filter fun d => match d.2 with | .Gvar _ => true | _ => false).map Prod.fst

def DataAt (u : Input) (id : Ident) (s : Location) : Prop :=
  id ∈ variableIds u.program ∧ id ∈ u.program.prog_public ∧
  Record u.obj (WritableObject u.obj false) (u.name id) s.obj ∧
  Record u.exe (WritableObject u.exe true) (u.name id) s.exe ∧
  s.obj.size = s.exe.size ∧
  ∃ i < phnum u.exe, Load u.exe i s.exe.addr (s.exe.off u.exe) s.exe.size 6

theorem DataAt.unique {u id s t} (hs : DataAt u id s) (ht : DataAt u id t) : s = t := by
  have h₁ := hs.2.2.1.unique ht.2.2.1
  have h₂ := hs.2.2.2.1.unique ht.2.2.2.1
  cases s; cases t
  simp_all only

def locateData (u : Input) (id : Ident) : Option {s // DataAt u id s} :=
  if hp : id ∈ variableIds u.program ∧ id ∈ u.program.prog_public then
    match ho : lookupWith u.obj (WritableObject u.obj false) (u.name id),
          he : lookupWith u.exe (WritableObject u.exe true) (u.name id) with
    | some a, some b =>
      if h : a.size = b.size ∧ (List.range (phnum u.exe)).any (fun i =>
            decide (Load u.exe i b.addr (b.off u.exe) b.size 6)) = true then
        some ⟨⟨a,b⟩, hp.1,hp.2,lookupWith_sound ho,lookupWith_sound he,h.1,by
          simpa only [List.any_eq_true,List.mem_range,decide_eq_true_eq] using h.2⟩
      else none
    | _, _ => none
  else none

/-- The exact little-endian initialization sequence, including truncation
    of the low 8 and 16 bits of the C integer representation. -/
inductive Initial : List InitData → Bytes → Prop
  | nil : Initial [] []
  | byte {v rest xs} (h : Initial rest xs) :
      Initial (.Init_int8 v :: rest) (digits 1 v.toNat ++ xs)
  | half {v rest xs} (h : Initial rest xs) :
      Initial (.Init_int16 v :: rest) (digits 2 v.toNat ++ xs)
  | word {v rest xs} (h : Initial rest xs) :
      Initial (.Init_int32 v :: rest) (digits 4 v.toNat ++ xs)
  | long {v rest xs} (h : Initial rest xs) :
      Initial (.Init_int64 v :: rest) (digits 8 v.toNat ++ xs)

theorem Initial.size {ds xs} (h : Initial ds xs) :
    init_data_list_size ds = (xs.length : Int) := by
  induction h <;> simp_all [init_data_list_size,init_data_size] <;> omega

def initial : (ds : List InitData) → Option {xs // Initial ds xs}
  | [] => some ⟨_,.nil⟩
  | .Init_int8 _ :: ds => (initial ds).map fun r => ⟨_,.byte r.property⟩
  | .Init_int16 _ :: ds => (initial ds).map fun r => ⟨_,.half r.property⟩
  | .Init_int32 _ :: ds => (initial ds).map fun r => ⟨_,.word r.property⟩
  | .Init_int64 _ :: ds => (initial ds).map fun r => ⟨_,.long r.property⟩
  | _ => none

def Initialized (u : Input) (v : Globvar Unit) (s : Location) : Prop :=
  v.gvar_readonly = false ∧ Relocations u.obj s.obj [] ∧
  Initial v.gvar_init (s.obj.bytes u.obj) ∧ s.obj.bytes u.obj = s.exe.bytes u.exe

def checkInitial (u : Input) (v : Globvar Unit) (s : Location) : Bool :=
  match initial v.gvar_init with
  | none => false
  | some ⟨xs,_⟩ =>
    !v.gvar_readonly && checkRelocations u.obj s.obj [] &&
    decide (xs = s.obj.bytes u.obj ∧ xs = s.exe.bytes u.exe)

theorem checkInitial_sound {u v s} (h : checkInitial u v s = true) :
    Initialized u v s := by
  unfold checkInitial at h
  split at h
  · contradiction
  next xs hxs _ =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨hw,hr⟩,ho,he⟩ := h
    exact ⟨hw,checkRelocations_sound hr,ho ▸ hxs,ho.symm.trans he⟩

def ripHead (wide : Bool) (op : Nat) (r : Ireg) : Bytes :=
  rex wide (reg r) 0 0 ++ [op,modrm 0 (reg r) 5]

/-- Only the non-SIB, mod=00, r/m=101 form is RIP relative in this
    address size. The displacement immediately follows this head. -/
inductive Rip : Instruction → Ident → Nat → Nat → Bytes → Prop
  | addr {r id offs} :
      Rip (.Pleaq r (.Addrmode none none (.inr (id,offs)))) id offs.toNat 0
        (ripHead true 0x8d r)
  | load32 {r id offs} :
      Rip (.Pmovl_rm r (.Addrmode none none (.inr (id,offs)))) id offs.toNat 4
        (ripHead false 0x8b r)
  | load64 {r id offs} :
      Rip (.Pmovq_rm r (.Addrmode none none (.inr (id,offs)))) id offs.toNat 8
        (ripHead true 0x8b r)
  | store32 {r id offs} :
      Rip (.Pmovl_mr (.Addrmode none none (.inr (id,offs))) r) id offs.toNat 4
        (ripHead false 0x89 r)
  | store64 {r id offs} :
      Rip (.Pmovq_mr (.Addrmode none none (.inr (id,offs))) r) id offs.toNat 8
        (ripHead true 0x89 r)

structure Reference (i : Instruction) where
  id : Ident
  offset : Nat
  size : Nat
  head : Bytes
  spec : Rip i id offset size head

def reference : (i : Instruction) → Option (Reference i)
  | .Pleaq _ (.Addrmode none none (.inr _)) => some ⟨_,_,_,_,.addr⟩
  | .Pmovl_rm _ (.Addrmode none none (.inr _)) => some ⟨_,_,_,_,.load32⟩
  | .Pmovq_rm _ (.Addrmode none none (.inr _)) => some ⟨_,_,_,_,.load64⟩
  | .Pmovl_mr (.Addrmode none none (.inr _)) _ => some ⟨_,_,_,_,.store32⟩
  | .Pmovq_mr (.Addrmode none none (.inr _)) _ => some ⟨_,_,_,_,.store64⟩
  | _ => none

def dataReloc (place index offset : Nat) : Rela :=
  ⟨place,index,2,(((offset : Int) - 4) % 2^64).toNat⟩

end LCC.Binary
