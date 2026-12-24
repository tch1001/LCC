/-
  Properties of the exact canonical text passed to the parser. These
  statements use no assumptions on the downstream lexer or parser.
-/
import LCC.Cparser.PreprocessProof

namespace LCC.Cparser.Preprocess

private def inToken : Body → Bool
  | .blockComment .. | .lineComment => false
  | _ => true

private theorem shift_no_newline (reg : inToken s = true)
    (shift : s.shift c = some next) : c ≠ '\n' ∧ inToken next = true := by
  cases s <;> simp [inToken] at reg
  all_goals
    constructor
    · intro h
      subst c
      simp [Body.shift, idChar, idStart, Char.isAlpha, Char.isDigit] at shift
    · unfold Body.shift at shift
      split at shift <;> grind [inToken]

private theorem path_no_newline (path : MaxPath s input piece tail) (reg : inToken s = true) :
    '\n' ∉ piece := by
  induction path with
  | eof | stuck => simp
  | step shift _ ih =>
    obtain ⟨different, ok⟩ := shift_no_newline reg shift
    simp [Ne.symm different, ih ok]

private theorem literal_no_newline (h : literalStart cs = some (start, c, tail)) :
    '\n' ∉ start := by
  rw [literalStart.eq_def] at h
  split at h <;> grind

private theorem opening_no_newline (op : opening c cs = .token s start rest) :
    inToken s = true ∧ '\n' ∉ start := by
  unfold opening at op
  split at op
  · contradiction
  · rename_i different
    simp only [beq_iff_eq] at different
    split at op
    · contradiction
    split at op
    · contradiction
    split at op
    · contradiction
    split at op
    · rename_i _ _ _ lit
      cases op
      exact ⟨rfl, literal_no_newline lit⟩
    · split at op
      · cases op; exact ⟨rfl, by simp [Ne.symm different]⟩
      · split at op
        · cases op; exact ⟨rfl, by simp [Ne.symm different]⟩
        · contradiction

set_option maxRecDepth 4096 in
private theorem punct_no_newline : ∀ p ∈ punctuation, '\n' ∉ p.toList := by
  decide +kernel

theorem One.no_newline (h : One input tok tail) (content : tok ≠ "\n") :
    '\n' ∉ tok.toList := by
  cases h with
  | space | comment => decide
  | newline => contradiction
  | token op path _ =>
    obtain ⟨reg, start⟩ := opening_no_newline op
    simpa using And.intro start (path_no_newline path reg)
  | punct _ longest => exact punct_no_newline _ longest.1

theorem Scans.no_newline (h : Scans input ts) :
    ∀ t ∈ spellings ts, '\n' ∉ t.toList := by
  intro t mem
  obtain ⟨inTs, ok⟩ := List.mem_filter.mp mem
  clear mem
  have content : t ≠ "\n" := by simp at ok; exact ok.2
  induction h with
  | nil => contradiction
  | cons head _ ih =>
    rcases List.mem_cons.mp inTs with rfl | rest
    · exact head.no_newline content
    · exact ih rest

private theorem joined_no_newline (ok : ∀ t ∈ ts, '\n' ∉ t.toList) :
    '\n' ∉ (String.intercalate " " ts).toList := by
  induction ts with
  | nil => simp
  | cons t rest ih =>
    have head := ok t (by simp)
    have tail := ih (fun u hu => ok u (List.mem_cons_of_mem _ hu))
    cases rest with
    | nil => simpa only [String.intercalate_singleton]
    | cons =>
      rw [String.intercalate_cons_cons]
      have space : '\n' ∉ " ".toList := by decide
      simp only [String.toList_append, List.mem_append, not_or]
      exact ⟨⟨head, space⟩, tail⟩

theorem Translates.single_line (h : Translates env source text) :
    ∃ body, text.toList = body ++ ['\n'] ∧ '\n' ∉ body := by
  obtain ⟨_, _, _, rfl, ⟨_, _, path⟩, rfl⟩ := h
  exact ⟨_, String.toList_append, joined_no_newline path.no_newline⟩

private def FinalSplice (xs : Chars) : Prop :=
  xs = ['\\', '\n'] ∨ xs = ['?', '?', '/', '\n']

private theorem ordinary_append (h : Ordinary c xs) (bad : FinalSplice endSeq) :
    Ordinary c (xs ++ endSeq) := by
  rcases bad with rfl | rfl <;>
    rcases xs with _ | ⟨_, _ | ⟨_, _⟩⟩ <;>
      simp [Ordinary] at h ⊢ <;> grind [trigraph]

private theorem normalizes_append (h : Normalizes xs ys) (bad : FinalSplice endSeq) :
    Normalizes (xs ++ endSeq) (ys ++ ['\\', '\n']) := by
  induction h with
  | nil =>
    rcases bad with rfl | rfl
    · exact normalize_correct _
    · exact .tri (d := '/') rfl (normalize_correct _)
  | crlf _ ih => exact .crlf ih
  | tri lookup _ ih => exact .tri lookup ih
  | copy ok _ ih => exact .copy (ordinary_append ok bad) ih

private theorem no_final_splice (h : Translates env source text) (bad : FinalSplice endSeq) :
    ¬ List.IsInfix endSeq text.toList := by
  obtain ⟨body, single, noLF⟩ := h.single_line
  obtain ⟨_, _, _, _, ⟨_, ⟨_, cs, norm, _, ending, _⟩, _⟩, _⟩ := h
  intro occurs
  rw [single, List.infix_concat_iff] at occurs
  rcases occurs with ⟨pre, eq⟩ | embedded
  · rw [single, ← eq] at norm
    have result := norm.unique.symm.trans (normalizes_append (normalize_correct pre) bad).unique
    simp [result, endsLine] at ending
  · exact noLF (embedded.mem (by rcases bad with rfl | rfl <;> simp))

/-- Exactly the raw character conditions checked by Parse.check_preprocessed. -/
theorem Translates.no_splices (h : Translates env source text) :
    ¬ List.IsInfix "\\\n".toList text.toList ∧ ¬ List.IsInfix "??/\n".toList text.toList :=
  ⟨no_final_splice h (.inl rfl), no_final_splice h (.inr rfl)⟩

theorem Step.emit_ordinary (h : Step s d next (.emit out)) :
    ∀ t ∈ out, ordinaryToken t = true := by
  cases h <;> try simp
  rename_i expansion _
  intro t mem
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_filter.mp mem).1
  exact expansion.ordinary u hu

theorem Processes.ordinary (h : Processes headers paths s ds final ts) :
    ∀ t ∈ ts, ordinaryToken t = true := by
  induction h with
  | nil => simp
  | emit hd _ rest => exact List.forall_mem_append.mpr ⟨hd.emit_ordinary, rest⟩
  | includeFile _ _ _ _ _ first rest => exact List.forall_mem_append.mpr ⟨first, rest⟩

theorem Preprocesses.ordinary (h : Preprocesses env source ts) :
    ∀ t ∈ ts, ordinaryToken t = true := by
  obtain ⟨_, _, _, _, execution⟩ := h
  exact execution.ordinary

end LCC.Cparser.Preprocess
