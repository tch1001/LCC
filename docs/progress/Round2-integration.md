# Round 2 integration

## 2026-12-14 · Diagnosing the original source checker

The starting point is `48f3103`. The normal profile checks an untrusted
preprocessor transcript, object and linked image against a raw source file
with no supplied headers. The original `CandidateCorpus` run reproduced
31 matching transcripts and two accepted source-to-linked-image checks
on the 74 default-option inputs. The ten tests with explicit flags are
outside this count.

`LCC.Driver.Integration.CandidateAudit.inspect` replays the original checks
in order with a distinct rejection reason. `inspect_erase` proves that
discarding its diagnostic yields exactly `checkCandidate`, on arbitrary
inputs, options and budgets. `accepted_iff`, `rejected_iff` and
`inspect_sound` give acceptance, rejection and full semantic evidence
respectively. The original acceptance rule is unchanged. The explicit
module and root build completed 2,364 jobs. All nine guards in
`tests/integration/CandidateAudit.lean` passed and all four axiom reports
used only the standard three axioms.

Both structured-loop examples stop at typed statement validation. Later
checks independently pass on their driver translations for the typed
loop shape and run, expansion, strict assembly readback and ELF validation.
They fail the original constant-frame test. These separate successes do
not compose to a source execution theorem yet. Next complete the per-file
breakdown and connect the new loop proofs.
