# Globalenvs de-axiomatization: removing the `native_decide` escape

Scope: `LCC/Common/Globalenvs.lean` only. No other file touched, no commit made.

## What was wrong

`Genv.store_zeros_read_as_zero` ended with

```lean
  rw [Mem.loadbytes_load chunk m' b q _ hbytes halign]
  congr 1
  cases chunk <;> native_decide
```

`native_decide` trusts the native (compiled) evaluator instead of the Lean
kernel, and each of the 11 `MemoryChunk` cases minted its own
`._native.native_decide.ax_*` axiom. All eleven propagated into
`LCC.Compiler.transf_c_program_correct`, making this the single largest
contributor to the project's trusted base. CompCert's Coq proof
(`common/Globalenvs.v:1006-1016`) uses no such escape.

## Coq counterpart

```coq
Lemma store_zeros_read_as_zero: ...
Proof.
  intros; red; intros.
  transitivity (Some(decode_val chunk (List.repeat (Byte Byte.zero) (size_chunk_nat chunk)))).
  apply Mem.loadbytes_load; auto. rewrite size_chunk_conv.
  eapply store_zeros_loadbytes; eauto. rewrite <- size_chunk_conv; auto.
  f_equal. destruct chunk; unfold decode_val; unfold decode_int; unfold rev_if_be;
    destruct Archi.big_endian; reflexivity.
Qed.
```

The last line is a plain per-chunk `reflexivity`: every case is a *closed*
computation, so conversion alone settles it.

## What was done

The `f_equal` + `destruct chunk; ...; reflexivity` tail was factored into a
private remark that mirrors the Coq line exactly and is discharged by kernel
`rfl`:

```lean
private theorem decode_val_zero_bytes (chunk : MemoryChunk) :
    decode_val chunk (List.replicate (size_chunk_nat chunk) (.Byte 0#8)) =
      (match chunk with
       | .Mbool | .Mint8unsigned | .Mint8signed | .Mint16unsigned
       | .Mint16signed | .Mint32 => Vzero
       | .Mint64 => .Vlong 0#64
       | .Mfloat32 => .Vsingle Float32'.zero
       | .Mfloat64 => .Vfloat Float.zero
       | .Many32 | .Many64 => Vundef) := by
  cases chunk <;> rfl
```

and the main proof now closes with

```lean
  exact congrArg some (decode_val_zero_bytes chunk)
```

The statement of `store_zeros_read_as_zero` is **unchanged** (its hypotheses,
conclusion, and the `read_as_zero` definition are all byte-for-byte as before).

## Why plain `rfl` suffices here (and is cheap)

Each case is a ground term:

- `proj_bytes (inj_bytes ...)`-shaped list of `Memval.Byte 0#8` reduces to
  `some (List.replicate n 0#8)`;
- `decode_int` = `int_of_bytes ∘ rev_if_be`, and `Archi.big_endian` is a
  definitional `false`, so `rev_if_be` is the identity; `int_of_bytes` of zero
  bytes reduces to `0`;
- `I32.repr`/`I64.repr`/`zero_ext`/`sign_ext`/`Val.norm_bool` at `0` are
  `BitVec` operations on numerals, evaluated by the kernel's GMP-backed
  `Nat`/`Int` literal support;
- `Float32'.of_bits 0` / `Float.of_bits 0` unfold to
  `Flocq.binary_float_of_bits (23,8)` / `(52,11)` at `0`, whose
  `split_bits` yields `(false, 0, 0)`, taking the `F754_zero false` branch of
  `binary_float_of_bits_aux`; `FF2B` then yields `B754_zero false`, which *is*
  `Float32'.zero` / `Float.zero` by definition. The erased correctness proof
  argument is never forced.

So the kernel work is a handful of numeral reductions — the whole module still
builds in ~1.4 s.

## Verification

```
$ ~/.elan/bin/lake build LCC.Common.Globalenvs
✔ [17/17] Built LCC.Common.Globalenvs (1.4s)
Build completed successfully (17 jobs).

$ ~/.elan/bin/lake build
✔ [141/142] Built LCC (358ms)
Build completed successfully (142 jobs).

$ ~/.elan/bin/lake env lean scratch/ax.lean     -- `import LCC` + `#print axioms`
'LCC.Genv.store_zeros_read_as_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`grep -n "native_decide\|sorry\|axiom" LCC/Common/Globalenvs.lean` is empty.

## Remaining `native_decide` / `bv_decide` in the trusted base

After this change, `#print axioms LCC.Compiler.transf_c_program_correct` reports:

```
[propext, Classical.choice, Quot.sound,
 LCC.ConstpropOpproof.make_mulfimm_correct_2._native.native_decide.ax_1_2,
 LCC.ConstpropOpproof.make_mulfsimm_correct_2._native.native_decide.ax_1_2,
 LCC.Float.mul2_add_finite._native.native_decide.ax_1_32,
 LCC.Float.mul2_add_finite._native.native_decide.ax_1_33,
 LCC.Float.of_int_two._native.native_decide.ax_1_1,
 LCC.Float.two._native.native_decide.ax_1,
 LCC.Float32'.mul2_add_finite._native.native_decide.ax_1_32,
 LCC.Float32'.mul2_add_finite._native.native_decide.ax_1_33,
 LCC.Float32'.of_int_two._native.native_decide.ax_1_1,
 LCC.Float32'.two._native.native_decide.ax_1,
 LCC.SelectDivproof.one_bits64_decomp._native.bv_decide.ax_1_9,
 LCC.SelectLongproof.one_bits64_decomp._native.bv_decide.ax_1_9,
 LCC.SelectOpproof.one_bits_decomp_local._native.bv_decide.ax_1_12]
```

Next targets, in rough order of tractability:

1. `LCC/Lib/Floats.lean`: `Float.two`, `Float32'.two`, `Float.of_int_two`,
   `Float32'.of_int_two` — these look like the same shape as the case handled
   here (closed Flocq computations); try `rfl`/`decide` first.
2. `LCC/Lib/Floats.lean`: `Float.mul2_add_finite`, `Float32'.mul2_add_finite`.
3. `LCC/X86/ConstpropOpproof.lean`: several `native_decide` sites building
   `B754_finite` literals; the `by native_decide` side conditions on `bounded`
   should be `decide`-able or provable by `Pos.digits2` lemmas.
4. `SelectOpproof`/`SelectLongproof`/`SelectDivproof` `one_bits*_decomp`:
   `bv_decide` (SAT-certificate based, also outside the kernel). Needs a real
   bit-arithmetic argument.
