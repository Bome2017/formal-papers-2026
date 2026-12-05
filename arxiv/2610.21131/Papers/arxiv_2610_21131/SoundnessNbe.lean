module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21131.NbeComputeBridge
public import Papers.arxiv_2610_21131.SoundnessRealizability
import Papers.arxiv_2610_21131.CompletenessComp
import Papers.arxiv_2610_21131.SoundnessElim
import Papers.arxiv_2610_21131.SoundnessRules

/-!
# Fundamental Soundness, Soundness of NbE, and Decidability (`sec_sound.tex:3913–4016`)

This module formalizes Sections 7.8–7.10 of Jason Z. S. Hu, *"Normalization by Evaluation with
Substitutions as Operations"* (`arXiv:2610.21131v1`), under standard Lean axioms, completing the
Kripke gluing soundness proof and combining it with PER completeness and the fuel-bounded
evaluator to obtain a computable normalization function and decision procedure for judgmental
equality.

## Main declarations

* `fundamental_soundness`, `CtxWf.semCtxGluing`, `Typing.semCtxGluing_and_semTyping`,
  `Typing.semTyping`, `semCtxGluing_iff_ctxWf`, `semTyping_iff_typing`: the Fundamental Theorem
  of Soundness in the Kripke gluing model and equivalence with syntactic typing.
* `Typing.soundness_of_nbe`, `soundness_of_nbe`, `Typing.termEq_of_nbe`: Soundness of
  Normalization by Evaluation (`Γ ⊢ t : T` implies `nbe_Γ^T(t) ↘ v` with `Γ ⊢ t ≈ v : T`).
* `nbeCompute`, `nbeCompute_spec`, `nbeCompute_sound`, `nbeCompute_typing`,
  `nbeCompute_eq_of_nbe`, `nbeCompute_eq_of_nbeFuel`, `nbeCompute_idempotent`,
  `nbeCompute_complete`, `termEq_iff_nbeCompute_eq`, `termEq_iff_exists_common_nbe`: computable
  total NbE normalizer on well-typed expressions and full soundness-and-completeness
  characterizations of judgmental equality.
* `decideTermEq`, `decidable_termEq`, `decideTermEq_decide`: computable `Decidable` procedure for
  judgmental equality `Γ ⊢ s ≈ t : T` given `Γ ⊢ s : T` and `Γ ⊢ t : T`.
* Concrete MLTT benchmarks verifying recursive natural-number addition (`2 + 1 ≈ 3 : Nat`),
  universe-polymorphic identity application (`(λ A x. x) Nat ze ≈ ze : Nat` across cumulative
  universes `Ty_0 ≲ Ty_1`), type-level `Nat` recursion in Russell universes, open-context
  `η`-expansion of a neutral function variable, and equational consistency (`ze ≉ su(ze) : Nat`,
  `x ≉ su(x) : Nat` in `x : Nat`, and `Nat ≉ (Nat → Nat) : Ty_0`).
* `gnNe_neuTermPred_counterexample`: witness showing that the reflected fresh variable
  `x_0 : Nat` in `[Nat]` inhabits `NatTermPred 0 [.nat] (.var 0) .nat (.up .n (.var 0))` while
  `NeuTermPred i e [.nat] (.var 0) .nat (.up .n (.var 0))` is uninhabited for every `i` and `e`.

## Source correspondence

* Section 7.8 (`\label{sec:sound:fundamental}`, `sec_sound.tex:3913–3939`):
  `\label{thm:fundamental-sound}` (`fundamental_soundness`, `CtxWf.semCtxGluing`,
  `Typing.semCtxGluing_and_semTyping`, `Typing.semTyping`).
* Section 7.9 (`\label{sec:sound:init-env}`, `sec_sound.tex:3942–3975`):
  `\label{thm:soundness}` (`Typing.soundness_of_nbe`, `soundness_of_nbe`,
  `Typing.termEq_of_nbe`).
* Section 7.10 (`\label{sec:sound:discussion}`, `sec_sound.tex:3978–4015`):
  computable NbE (`nbeCompute`, `nbeCompute_sound`, `nbeCompute_complete`,
  `termEq_iff_nbeCompute_eq`) and `\label{cor:decidability}` (`decideTermEq`,
  `decidable_termEq`).

## Formalization Notes

* In `arXiv:2610.21131v1` (`sec_sound.tex:183–185`, rule `GN-Ne`),
  the displayed premise writes `\textsf{Neu}_i^e` with an unbound neutral type `e`, which by
  `\label{def:neu-term-pred}` (`sec_sound.tex:155`) would require `[Nat] ⊢ Nat : Ty_i` to glue to
  a neutral semantic type `e` rather than `N`. As witnessed by `gnNe_neuTermPred_counterexample`,
  `NatTermPred 0 [.nat] (.var 0) .nat (.up .n (.var 0))` holds (using `NePred` in `NatValPred.ne`,
  matching the downstream proofs at `sec_sound.tex:1500, 1868, 2327`), whereas
  `NeuTermPred i e [.nat] (.var 0) .nat (.up .n (.var 0))` fails for all `i` and `e`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Section 7.8: The Fundamental Theorem of Soundness
(`\label{sec:sound:fundamental}`, `sec_sound.tex:3913–3939`) -/

/-- Fundamental Theorem of Soundness in the Kripke gluing model:
(1) every syntactically well-formed context `⊢ Γ` is semantically glued (`⊩ Γ`), and
(2) every syntactic typing derivation `Γ ⊢ t : T` yields both `⊩ Γ` and semantic typing
`Γ ⊩ t : T`. -/
theorem fundamental_soundness :
    (∀ {Γ : Ctx}, CtxWf Γ → SemCtxGluing Γ) ∧
    (∀ {Γ : Ctx} {t T : Exp}, Typing Γ t T → SemCtxGluing Γ ∧ SemTyping Γ t T) := by
  have hAll := judge_mutual_ind
    (fun {Γ} _ => SemCtxGluing Γ)
    (fun {Γ t T} _ => SemCtxGluing Γ ∧ SemTyping Γ t T)
    (fun {_ _ _} _ => True)
    (fun {_ _ _ _} _ => True)
    semCtxGluing_emp
    (fun _ _ ihΓ ihS => semCtxGluing_ext ihΓ ihS.2)
    (fun i _ ihΓ => ⟨ihΓ, semTyping_u_wf_succ i ihΓ⟩)
    (fun _ ihΓ => ⟨ihΓ, semTyping_n_wf 0 ihΓ⟩)
    (fun _ _ ihS ihT => ⟨ihS.1, semTyping_pi_wf ihS.2 ihT.2⟩)
    (fun _ hx ihΓ => ⟨ihΓ, semTyping_var ihΓ hx⟩)
    (fun _ ihΓ => ⟨ihΓ, semTyping_ze ihΓ⟩)
    (fun _ iht => ⟨iht.1, semTyping_su iht.2⟩)
    (fun _ _ ihS iht => ⟨ihS.1, semTyping_lam_of_dom ihS.2 iht.2⟩)
    (fun _ _ _ _ ihS ihT ihr ihs => ⟨ihS.1, semTyping_app ihT.2 ihr.2 ihs.2⟩)
    (fun _ _ _ _ ihT ihz ihs iht => ⟨iht.1, semTyping_rec ihT.2 ihz.2 ihs.2 iht.2⟩)
    (fun _ _ hsub ihT iht _ => ⟨iht.1, semTyping_subsump iht.2 ihT.2 hsub⟩)
    (fun _ _ _ => trivial)
    (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ => trivial)
    (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ => trivial)
    (fun _ _ _ => trivial)
    (fun _ _ => trivial)
    (fun _ _ _ _ => trivial)
    (fun _ _ => trivial)
    (fun _ _ => trivial)
    (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial)
  exact ⟨fun h => hAll.1 h, fun h => hAll.2.1 h⟩

/-- Every syntactically well-formed context `⊢ Γ` is semantically glued (`⊩ Γ`). -/
theorem CtxWf.semCtxGluing {Γ : Ctx} (h : CtxWf Γ) : SemCtxGluing Γ :=
  fundamental_soundness.1 h

/-- Every syntactic typing derivation `Γ ⊢ t : T` yields semantic context gluing `⊩ Γ` and
semantic typing `Γ ⊩ t : T`. -/
theorem Typing.semCtxGluing_and_semTyping {Γ : Ctx} {t T : Exp}
    (h : Typing Γ t T) : SemCtxGluing Γ ∧ SemTyping Γ t T :=
  fundamental_soundness.2 h

/-- Every syntactically well-typed term `Γ ⊢ t : T` is semantically well-typed (`Γ ⊩ t : T`) in
the Kripke gluing model. -/
theorem Typing.semTyping {Γ : Ctx} {t T : Exp} (h : Typing Γ t T) : SemTyping Γ t T :=
  (fundamental_soundness.2 h).2

/-- Exact logical equivalence between semantic context gluing `⊩ Γ` and syntactic context
well-formedness `⊢ Γ`. -/
theorem semCtxGluing_iff_ctxWf {Γ : Ctx} : SemCtxGluing Γ ↔ CtxWf Γ :=
  ⟨SemCtxGluing.ctxWf, CtxWf.semCtxGluing⟩

/-- Exact logical equivalence between semantic typing `Γ ⊩ t : T` in the Kripke gluing model and
syntactic typing `Γ ⊢ t : T`. -/
theorem semTyping_iff_typing {Γ : Ctx} {t T : Exp} : SemTyping Γ t T ↔ Typing Γ t T :=
  ⟨SemTyping.typing_escape, Typing.semTyping⟩

/-! ## Section 7.9: Initial Environment and Soundness of NbE
(`\label{sec:sound:init-env}`, `sec_sound.tex:3942–3975`) -/

/-- Soundness of Normalization by Evaluation: if `Γ ⊢ t : T`, then NbE terminates on `t` at type
`T` in context `Γ` with a syntactic normal form `v` judgmentally equal to `t`
(`Γ ⊢ t ≈ v : T`). -/
theorem Typing.soundness_of_nbe {Γ : Ctx} {t T : Exp} (ht : Typing Γ t T) :
    ∃ v : Exp, Nbe Γ t T v ∧ TermEq Γ t v T := by
  rcases ht.semCtxGluing_and_semTyping with ⟨hSemCtx, hSemTy⟩
  rcases semCtxGluing_iff.mp hSemCtx with ⟨Sb, hΓ⟩
  rcases semTyping_iff.mp hSemTy with ⟨i, htAt⟩
  rcases hΓ.exists_initEnv with ⟨ρ, hInit, _⟩
  have hSbId : Sb Γ substId ρ := hΓ.initEnv_valid hInit
  rcases htAt.inst hΓ hSbId with ⟨a, b, P, El, hEvT, hEvt, hGa, _, hElt_id⟩
  have hElt : El Γ t T b := by
    simpa only [Exp.subst_id] using hElt_id
  have hNf : NfPred a Γ t T b := hGa.el_enters_nf hElt
  rcases (nfPred_iff.mp hNf).2.2 (KripkeWk.id ht.ctxWf) with ⟨v, hRead, hEqWk⟩
  have hEq : TermEq Γ t v T := by
    simpa only [Exp.wk_id] using hEqWk
  exact ⟨v, nbe_iff.mpr ⟨ρ, a, b, hInit, hEvT, hEvt, hRead⟩, hEq⟩

/-- Top-level statement of Soundness of Normalization by Evaluation: every well-typed term
`Γ ⊢ t : T` normalizes under `Nbe Γ t T` to a normal form `v` satisfying `Γ ⊢ t ≈ v : T`. -/
theorem soundness_of_nbe {Γ : Ctx} {t T : Exp} (ht : Typing Γ t T) :
    ∃ v : Exp, Nbe Γ t T v ∧ TermEq Γ t v T :=
  ht.soundness_of_nbe

/-- Deterministic soundness of `Nbe`: if `Γ ⊢ t : T` and `Nbe Γ t T v`, then `Γ ⊢ t ≈ v : T`. -/
theorem Typing.termEq_of_nbe {Γ : Ctx} {t T v : Exp}
    (ht : Typing Γ t T) (hnbe : Nbe Γ t T v) :
    TermEq Γ t v T := by
  rcases ht.soundness_of_nbe with ⟨v₀, hnbe₀, heq₀⟩
  cases hnbe₀.det hnbe
  exact heq₀

/-! ## Section 7.10: Computable NbE, Full Correctness, and Decidability of Judgmental Equality
(`\label{sec:sound:discussion}`, `sec_sound.tex:3978–4015`) -/

/-- Computable total Normalization by Evaluation function `nbe_Γ^T(t)` on well-typed expressions
`Γ ⊢ t : T`, obtained via `computeNbe` and the termination witness from `soundness_of_nbe`. -/
def nbeCompute {Γ : Ctx} {t T : Exp} (ht : Typing Γ t T) : Exp :=
  (computeNbe Γ t T (ht.soundness_of_nbe.imp fun _ hw => hw.1)).1

/-- Definitional unfolding of `nbeCompute` in terms of `computeNbe`. -/
theorem nbeCompute_def {Γ : Ctx} {t T : Exp} (ht : Typing Γ t T) :
    nbeCompute ht = (computeNbe Γ t T (ht.soundness_of_nbe.imp fun _ hw => hw.1)).1 := by
  unfold nbeCompute
  rfl

/-- Relational specification of `nbeCompute`: the normal form produced by `nbeCompute ht`
satisfies `Nbe Γ t T (nbeCompute ht)`. -/
theorem nbeCompute_spec {Γ : Ctx} {t T : Exp} (ht : Typing Γ t T) :
    Nbe Γ t T (nbeCompute ht) :=
  (computeNbe Γ t T (ht.soundness_of_nbe.imp fun _ hw => hw.1)).2

/-- Soundness of `nbeCompute`: every well-typed term `Γ ⊢ t : T` is judgmentally equal to its
computed NbE normal form `nbeCompute ht` at type `T`. -/
theorem nbeCompute_sound {Γ : Ctx} {t T : Exp} (ht : Typing Γ t T) :
    TermEq Γ t (nbeCompute ht) T :=
  ht.termEq_of_nbe (nbeCompute_spec ht)

/-- Type preservation of `nbeCompute`: if `Γ ⊢ t : T`, then `Γ ⊢ nbeCompute ht : T`. -/
theorem nbeCompute_typing {Γ : Ctx} {t T : Exp} (ht : Typing Γ t T) :
    Typing Γ (nbeCompute ht) T :=
  (nbeCompute_sound ht).presup.2.2.1

/-- Uniqueness characterization of `nbeCompute` against any relational `Nbe` derivation. -/
theorem nbeCompute_eq_of_nbe {Γ : Ctx} {t T v : Exp}
    (ht : Typing Γ t T) (hv : Nbe Γ t T v) :
    nbeCompute ht = v :=
  (nbeCompute_spec ht).det hv

/-- Evaluation of `nbeCompute` from any concrete fuel bound `k` satisfying
`nbeFuel k Γ t T = some v`. -/
theorem nbeCompute_eq_of_nbeFuel {Γ : Ctx} {t T v : Exp} {k : ℕ}
    (ht : Typing Γ t T) (hk : nbeFuel k Γ t T = some v) :
    nbeCompute ht = v :=
  nbeCompute_eq_of_nbe ht (nbeFuel_sound hk)

/-- Completeness of `nbeCompute`: judgmentally equal well-typed terms `Γ ⊢ s ≈ t : T` compute to
identical syntactic normal forms. -/
theorem nbeCompute_complete {Γ : Ctx} {s t T : Exp}
    (hs : Typing Γ s T) (ht : Typing Γ t T) (heq : TermEq Γ s t T) :
    nbeCompute hs = nbeCompute ht :=
  heq.nbe_eq (nbeCompute_spec hs) (nbeCompute_spec ht)

/-- Idempotence of `nbeCompute`: re-normalizing `nbeCompute ht` at type `T` returns the same
normal form. -/
@[simp]
theorem nbeCompute_idempotent {Γ : Ctx} {t T : Exp} (ht : Typing Γ t T) :
    nbeCompute (nbeCompute_typing ht) = nbeCompute ht :=
  nbeCompute_complete (nbeCompute_typing ht) ht (nbeCompute_sound ht).tmSym

/-- Two well-typed terms `Γ ⊢ s : T` and `Γ ⊢ t : T` with identical computed normal forms are
judgmentally equal. -/
theorem termEq_of_nbeCompute_eq {Γ : Ctx} {s t T : Exp}
    (hs : Typing Γ s T) (ht : Typing Γ t T) (h : nbeCompute hs = nbeCompute ht) :
    TermEq Γ s t T := by
  have hsEq : TermEq Γ s (nbeCompute hs) T := nbeCompute_sound hs
  have htEq : TermEq Γ t (nbeCompute ht) T := nbeCompute_sound ht
  rw [h] at hsEq
  exact TermEq.tmTrans hsEq htEq.tmSym

/-- Exact characterization of judgmental equality on well-typed terms via `nbeCompute`:
`Γ ⊢ s ≈ t : T` holds if and only if `nbeCompute hs = nbeCompute ht`. -/
theorem termEq_iff_nbeCompute_eq {Γ : Ctx} {s t T : Exp}
    (hs : Typing Γ s T) (ht : Typing Γ t T) :
    TermEq Γ s t T ↔ nbeCompute hs = nbeCompute ht :=
  ⟨nbeCompute_complete hs ht, termEq_of_nbeCompute_eq hs ht⟩

/-- Relational soundness-and-completeness characterization of judgmental equality on well-typed
terms: `Γ ⊢ s ≈ t : T` holds if and only if `s` and `t` admit a common `Nbe` normal form. -/
theorem termEq_iff_exists_common_nbe {Γ : Ctx} {s t T : Exp}
    (hs : Typing Γ s T) (ht : Typing Γ t T) :
    TermEq Γ s t T ↔ ∃ w : Exp, Nbe Γ s T w ∧ Nbe Γ t T w :=
  ⟨TermEq.exists_common_nbe, fun ⟨_, hsw, htw⟩ =>
    TermEq.tmTrans (hs.termEq_of_nbe hsw) (ht.termEq_of_nbe htw).tmSym⟩

/-- Computable decision procedure for judgmental equality `Γ ⊢ s ≈ t : T` given typing derivations
`Γ ⊢ s : T` and `Γ ⊢ t : T`, comparing `nbeCompute hs` and `nbeCompute ht` via syntactic equality
on `Exp`. -/
def decideTermEq {Γ : Ctx} {s t T : Exp}
    (hs : Typing Γ s T) (ht : Typing Γ t T) : Decidable (TermEq Γ s t T) :=
  decidable_of_iff (nbeCompute hs = nbeCompute ht) (termEq_iff_nbeCompute_eq hs ht).symm

/-- Definitional unfolding of `decideTermEq`. -/
theorem decideTermEq_def {Γ : Ctx} {s t T : Exp}
    (hs : Typing Γ s T) (ht : Typing Γ t T) :
    decideTermEq hs ht =
      decidable_of_iff (nbeCompute hs = nbeCompute ht) (termEq_iff_nbeCompute_eq hs ht).symm := by
  unfold decideTermEq
  rfl

/-- Decidability of judgmental equality `Γ ⊢ s ≈ t : T` for well-typed expressions `Γ ⊢ s : T` and
`Γ ⊢ t : T`. -/
theorem decidable_termEq {Γ : Ctx} {s t T : Exp}
    (hs : Typing Γ s T) (ht : Typing Γ t T) :
    Nonempty (Decidable (TermEq Γ s t T)) :=
  ⟨decideTermEq hs ht⟩

/-- The boolean projection of `decideTermEq hs ht` coincides with syntactic normal-form equality
`decide (nbeCompute hs = nbeCompute ht)`. -/
@[simp]
theorem decideTermEq_decide {Γ : Ctx} {s t T : Exp}
    (hs : Typing Γ s T) (ht : Typing Γ t T) :
    @decide (TermEq Γ s t T) (decideTermEq hs ht) = decide (nbeCompute hs = nbeCompute ht) := by
  unfold decideTermEq
  cases decEq (nbeCompute hs) (nbeCompute ht) <;> rfl

/-! ## Concrete Intended-Domain MLTT Benchmarks and Consistency Checks -/

/-- Closed natural-number numeral helper `su^n(ze)` for concrete MLTT benchmarks. -/
@[expose] def natNumeral : ℕ → Exp
  | 0 => .ze
  | n + 1 => .su (natNumeral n)

/-- Base case `natNumeral 0 = ze`. -/
@[simp]
theorem natNumeral_zero : natNumeral 0 = .ze := rfl

/-- Successor step `natNumeral (n + 1) = su (natNumeral n)`. -/
@[simp]
theorem natNumeral_succ (n : ℕ) : natNumeral (n + 1) = .su (natNumeral n) := rfl

/-- Every closed numeral `natNumeral n` is well-typed of type `Nat` in any well-formed context. -/
theorem typing_natNumeral {Γ : Ctx} (hΓ : CtxWf Γ) :
    ∀ n : ℕ, Typing Γ (natNumeral n) .nat
  | 0 => Typing.zeI hΓ
  | n + 1 => Typing.suI (typing_natNumeral hΓ n)

/-- Well-formedness of the `n`-fold homogeneous `Nat` context `List.replicate n .nat`. -/
private theorem ctxWf_replicate_nat : ∀ n : ℕ, CtxWf (List.replicate n .nat)
  | 0 => CtxWf.emp
  | n + 1 => CtxWf.ext (ctxWf_replicate_nat n) (Typing.nWf (ctxWf_replicate_nat n))

/-- Well-typedness of `Nat : Ty_0` in `List.replicate n .nat`. -/
private theorem typing_nat_replicate (n : ℕ) :
    Typing (List.replicate n .nat) .nat (.ty 0) :=
  Typing.nWf (ctxWf_replicate_nat n)

/-- Recursive natural-number addition `λ m n. elim_N(x. Nat, n, x y. su y, m)` in MLTT. -/
@[expose] def mlttAdd : Exp :=
  .lam (.lam (.elimN .nat (.var 0) (.su (.var 0)) (.var 1)))

/-- Definitional unfolding of `mlttAdd`. -/
theorem mlttAdd_def :
    mlttAdd = .lam (.lam (.elimN .nat (.var 0) (.su (.var 0)) (.var 1))) :=
  rfl

/-- Well-typedness of recursive addition `[] ⊢ mlttAdd : Nat → Nat → Nat`. -/
theorem typing_mlttAdd : Typing [] mlttAdd (.pi .nat (.pi .nat .nat)) := by
  have hz : Typing [.nat, .nat] (.var 0) (Exp.nat.subst (substSingle .ze)) :=
    Typing.var (ctxWf_replicate_nat 2) (CtxLookup.here [.nat] .nat)
  have hs : Typing [.nat, .nat, .nat, .nat] (.su (.var 0))
      (Exp.nat.subst recStepMotiveSubst) :=
    Typing.suI (Typing.var (ctxWf_replicate_nat 4)
      (CtxLookup.here [.nat, .nat, .nat] .nat))
  have hm : Typing [.nat, .nat] (.var 1) .nat :=
    Typing.var (ctxWf_replicate_nat 2) (CtxLookup.there .nat (CtxLookup.here [] .nat))
  have hElim : Typing [.nat, .nat]
      (.elimN .nat (.var 0) (.su (.var 0)) (.var 1)) .nat :=
    Typing.nE (typing_nat_replicate 3) hz hs hm
  exact Typing.lamI (typing_nat_replicate 0) (Typing.lamI (typing_nat_replicate 1) hElim)

/-- Well-typedness of `mlttAdd (su (su ze)) (su ze) : Nat` (`2 + 1 : Nat`). -/
theorem typing_mlttAdd_two_one :
    Typing [] (.app (.app mlttAdd (natNumeral 2)) (natNumeral 1)) .nat := by
  have hPi1 : Typing [.nat] (.pi .nat .nat) (.ty 0) :=
    Typing.piWf (typing_nat_replicate 1) (typing_nat_replicate 2)
  have hApp1 : Typing [] (.app mlttAdd (natNumeral 2)) (.pi .nat .nat) :=
    Typing.lamE (typing_nat_replicate 0) hPi1 typing_mlttAdd (typing_natNumeral CtxWf.emp 2)
  exact Typing.lamE (typing_nat_replicate 0) (typing_nat_replicate 1) hApp1
    (typing_natNumeral CtxWf.emp 1)

/-- NbE computes `2 + 1` to `3` (`su (su (su ze))`), and soundness yields the judgmental equality
`[] ⊢ mlttAdd 2 1 ≈ 3 : Nat`. -/
theorem nbeCompute_mlttAdd_two_one :
    nbeCompute typing_mlttAdd_two_one = natNumeral 3 ∧
      TermEq [] (.app (.app mlttAdd (natNumeral 2)) (natNumeral 1)) (natNumeral 3) .nat := by
  have hNbe : nbeCompute typing_mlttAdd_two_one = natNumeral 3 :=
    nbeCompute_eq_of_nbeFuel typing_mlttAdd_two_one (k := 12) rfl
  refine ⟨hNbe, ?_⟩
  have hSound := nbeCompute_sound typing_mlttAdd_two_one
  rwa [hNbe] at hSound

/-- Universe-polymorphic identity `λ (A : Ty_0) (x : A). x` in Russell-style MLTT. -/
@[expose] def mlttPolyId : Exp :=
  .lam (.lam (.var 0))

/-- Definitional unfolding of `mlttPolyId`. -/
theorem mlttPolyId_def : mlttPolyId = .lam (.lam (.var 0)) := rfl

/-- Well-typedness of `mlttPolyId : Π (A : Ty_0). Π (x : A). A` using cumulative universe
subtyping `Ty_0 ≲ Ty_1`. -/
theorem typing_mlttPolyId :
    Typing [] mlttPolyId (.pi (.ty 0) (.pi (.var 0) (.var 1))) := by
  have h0 : CtxWf [] := CtxWf.emp
  have hU0 : Typing [] (.ty 0) (.ty 1) := Typing.uWf 0 h0
  have h1 : CtxWf [.ty 0] := CtxWf.ext h0 hU0
  have hA0 : Typing [.ty 0] (.var 0) (.ty 0) :=
    Typing.var h1 (CtxLookup.here [] (.ty 0))
  have hA1 : Typing [.ty 0] (.var 0) (.ty 1) := hA0.liftUniv (Nat.zero_le 1)
  have h2 : CtxWf [.var 0, .ty 0] := CtxWf.ext h1 hA1
  have hx : Typing [.var 0, .ty 0] (.var 0) (.var 1) :=
    Typing.var h2 (CtxLookup.here [.ty 0] (.var 0))
  exact Typing.lamI hU0 (Typing.lamI hA1 hx)

/-- Application `(mlttPolyId Nat) ze` is well-typed of type `Nat` across universe levels. -/
theorem typing_mlttPolyId_nat_ze :
    Typing [] (.app (.app mlttPolyId .nat) .ze) .nat := by
  have h0 : CtxWf [] := CtxWf.emp
  have hU0 : Typing [] (.ty 0) (.ty 1) := Typing.uWf 0 h0
  have h1 : CtxWf [.ty 0] := CtxWf.ext h0 hU0
  have hA0 : Typing [.ty 0] (.var 0) (.ty 0) :=
    Typing.var h1 (CtxLookup.here [] (.ty 0))
  have hA1 : Typing [.ty 0] (.var 0) (.ty 1) := hA0.liftUniv (Nat.zero_le 1)
  have h2 : CtxWf [.var 0, .ty 0] := CtxWf.ext h1 hA1
  have hVar1_ty0 : Typing [.var 0, .ty 0] (.var 1) (.ty 0) :=
    Typing.var h2 (CtxLookup.there (.var 0) (CtxLookup.here [] (.ty 0)))
  have hInnerPi : Typing [.ty 0] (.pi (.var 0) (.var 1)) (.ty 1) :=
    Typing.piWf hA1 (hVar1_ty0.liftUniv (Nat.zero_le 1))
  have hAppNat : Typing [] (.app mlttPolyId .nat) (.pi .nat .nat) :=
    Typing.lamE hU0 hInnerPi typing_mlttPolyId (typing_nat_replicate 0)
  exact Typing.lamE (typing_nat_replicate 0) (typing_nat_replicate 1) hAppNat (Typing.zeI h0)

/-- NbE normalizes `(mlttPolyId Nat) ze` to `ze`, witnessing
`[] ⊢ (mlttPolyId Nat) ze ≈ ze : Nat`. -/
theorem nbeCompute_mlttPolyId_nat_ze :
    nbeCompute typing_mlttPolyId_nat_ze = .ze ∧
      TermEq [] (.app (.app mlttPolyId .nat) .ze) .ze .nat := by
  have hNbe : nbeCompute typing_mlttPolyId_nat_ze = .ze :=
    nbeCompute_eq_of_nbeFuel typing_mlttPolyId_nat_ze (k := 8) rfl
  refine ⟨hNbe, ?_⟩
  have hSound := nbeCompute_sound typing_mlttPolyId_nat_ze
  rwa [hNbe] at hSound

/-- Large elimination computing an iterated function space `elim_N(x. Ty_0, Nat, x A. Nat → A, 1)`
inside universe `Ty_0` (under the `Π`-binder, `A` has de Bruijn index `1`). -/
@[expose] def mlttIterArrOne : Exp :=
  .elimN (.ty 0) .nat (.pi .nat (.var 1)) (.su .ze)

/-- Definitional unfolding of `mlttIterArrOne`. -/
theorem mlttIterArrOne_def :
    mlttIterArrOne = .elimN (.ty 0) .nat (.pi .nat (.var 1)) (.su .ze) :=
  rfl

/-- Well-typedness of the type-level `Nat` eliminator `[] ⊢ mlttIterArrOne : Ty_0`. -/
theorem typing_mlttIterArrOne : Typing [] mlttIterArrOne (.ty 0) := by
  have hMotive : Typing [.nat] (.ty 0) (.ty 1) := Typing.uWf 0 (ctxWf_replicate_nat 1)
  have h2 : CtxWf [.ty 0, .nat] := CtxWf.ext (ctxWf_replicate_nat 1) hMotive
  have hNat2 : Typing [.ty 0, .nat] .nat (.ty 0) := Typing.nWf h2
  have h3 : CtxWf [.nat, .ty 0, .nat] := CtxWf.ext h2 hNat2
  have hCod : Typing [.nat, .ty 0, .nat] (.var 1) (.ty 0) :=
    Typing.var h3 (CtxLookup.there .nat (CtxLookup.here [.nat] (.ty 0)))
  have hs : Typing [.ty 0, .nat] (.pi .nat (.var 1)) ((Exp.ty 0).subst recStepMotiveSubst) :=
    Typing.piWf hNat2 hCod
  exact Typing.nE hMotive (typing_nat_replicate 0) hs (Typing.suI (Typing.zeI CtxWf.emp))

/-- NbE evaluates the large eliminator `mlttIterArrOne` at `Ty_0` to `Nat → Nat`, establishing
`[] ⊢ mlttIterArrOne ≈ (Nat → Nat) : Ty_0`. -/
theorem nbeCompute_mlttIterArrOne :
    nbeCompute typing_mlttIterArrOne = .pi .nat .nat ∧
      TermEq [] mlttIterArrOne (.pi .nat .nat) (.ty 0) := by
  have hNbe : nbeCompute typing_mlttIterArrOne = .pi .nat .nat :=
    nbeCompute_eq_of_nbeFuel typing_mlttIterArrOne (k := 8) rfl
  refine ⟨hNbe, ?_⟩
  have hSound := nbeCompute_sound typing_mlttIterArrOne
  rwa [hNbe] at hSound

/-- Typing a `β`-redex function `λ x. (λ y. su y) x` directly at the `elimN`-computed Russell
universe type `mlttIterArrOne` via type conversion (`Typing.conv_eq`). -/
theorem typing_redex_at_mlttIterArrOne :
    Typing [] (.lam (.app (.lam (.su (.var 0))) (.var 0))) mlttIterArrOne := by
  have hy : Typing [.nat, .nat] (.var 0) .nat :=
    Typing.var (ctxWf_replicate_nat 2) (CtxLookup.here [.nat] .nat)
  have hInnerLam : Typing [.nat] (.lam (.su (.var 0))) (.pi .nat .nat) :=
    Typing.lamI (typing_nat_replicate 1) (Typing.suI hy)
  have hx : Typing [.nat] (.var 0) .nat :=
    Typing.var (ctxWf_replicate_nat 1) (CtxLookup.here [] .nat)
  have hBody : Typing [.nat] (.app (.lam (.su (.var 0))) (.var 0)) .nat :=
    Typing.lamE (typing_nat_replicate 1) (typing_nat_replicate 2) hInnerLam hx
  have hLamPi : Typing [] (.lam (.app (.lam (.su (.var 0))) (.var 0))) (.pi .nat .nat) :=
    Typing.lamI (typing_nat_replicate 0) hBody
  exact hLamPi.conv_eq nbeCompute_mlttIterArrOne.2.tmSym

/-- Normalizing `λ x. (λ y. su y) x` at the `elimN`-computed type `mlttIterArrOne` evaluates both
the type-level recursor and the under-binder `β`-redex, yielding `λ x. su x`. -/
theorem nbeCompute_redex_at_mlttIterArrOne :
    nbeCompute typing_redex_at_mlttIterArrOne = .lam (.su (.var 0)) ∧
      TermEq [] (.lam (.app (.lam (.su (.var 0))) (.var 0)))
        (.lam (.su (.var 0))) mlttIterArrOne := by
  have hNbe : nbeCompute typing_redex_at_mlttIterArrOne = .lam (.su (.var 0)) :=
    nbeCompute_eq_of_nbeFuel typing_redex_at_mlttIterArrOne (k := 8) rfl
  refine ⟨hNbe, ?_⟩
  have hSound := nbeCompute_sound typing_redex_at_mlttIterArrOne
  rwa [hNbe] at hSound

/-- Well-typedness of a neutral function variable `x_0 : Nat → Nat` in open context
`[Nat → Nat]`. -/
theorem typing_open_fun_var :
    Typing [.pi .nat .nat] (.var 0) (.pi .nat .nat) := by
  have h0 : CtxWf [] := CtxWf.emp
  have hNat0 : Typing [] .nat (.ty 0) := Typing.nWf h0
  have h1 : CtxWf [.nat] := CtxWf.ext h0 hNat0
  have hPi : Typing [] (.pi .nat .nat) (.ty 0) := Typing.piWf hNat0 (Typing.nWf h1)
  have hCtx : CtxWf [.pi .nat .nat] := CtxWf.ext h0 hPi
  simpa only [Exp.wk_pi, Exp.wk_nat] using
    Typing.var hCtx (CtxLookup.here [] (.pi .nat .nat))

/-- NbE `η`-expands a neutral function variable `x_0 : Nat → Nat` in open context `[Nat → Nat]`
to `λ x. x_1 x_0`, witnessing open-context `Π-η` soundness. -/
theorem nbeCompute_open_fun_var_eta :
    nbeCompute typing_open_fun_var = .lam (.app (.var 1) (.var 0)) ∧
      TermEq [.pi .nat .nat] (.var 0) (.lam (.app (.var 1) (.var 0))) (.pi .nat .nat) := by
  have hNbe : nbeCompute typing_open_fun_var = .lam (.app (.var 1) (.var 0)) :=
    nbeCompute_eq_of_nbeFuel typing_open_fun_var (k := 8) rfl
  refine ⟨hNbe, ?_⟩
  have hSound := nbeCompute_sound typing_open_fun_var
  rwa [hNbe] at hSound

/-- Equational consistency on closed numerals: `ze` and `su ze` are not judgmentally equal at
`Nat` in the empty context (`¬ ([] ⊢ ze ≈ su ze : Nat)`). -/
theorem not_termEq_ze_su_ze : ¬ TermEq [] .ze (.su .ze) .nat := by
  have hZe : Typing [] .ze .nat := Typing.zeI CtxWf.emp
  have hOne : Typing [] (.su .ze) .nat := Typing.suI hZe
  rw [termEq_iff_nbeCompute_eq hZe hOne,
    nbeCompute_eq_of_nbeFuel hZe (k := 4) rfl,
    nbeCompute_eq_of_nbeFuel hOne (k := 4) rfl]
  rintro ⟨⟩

/-- Open-context equational separation: a free variable `x_0` and its successor `su x_0` are not
judgmentally equal in `[Nat]` (`¬ ([Nat] ⊢ x_0 ≈ su x_0 : Nat)`). -/
theorem not_termEq_open_var_su_var : ¬ TermEq [.nat] (.var 0) (.su (.var 0)) .nat := by
  have hCtx : CtxWf [.nat] := CtxWf.ext CtxWf.emp (Typing.nWf CtxWf.emp)
  have hVar : Typing [.nat] (.var 0) .nat := by
    simpa only [Exp.wk_nat] using Typing.var hCtx (CtxLookup.here [] .nat)
  have hSuVar : Typing [.nat] (.su (.var 0)) .nat := Typing.suI hVar
  rw [termEq_iff_nbeCompute_eq hVar hSuVar,
    nbeCompute_eq_of_nbeFuel hVar (k := 4) rfl,
    nbeCompute_eq_of_nbeFuel hSuVar (k := 4) rfl]
  rintro ⟨⟩

/-- Universe-level type distinctness: `Nat` and `Nat → Nat` are not judgmentally equal at `Ty_0`
(`¬ ([] ⊢ Nat ≈ (Nat → Nat) : Ty_0)`). -/
theorem not_termEq_nat_pi_nat_nat : ¬ TermEq [] .nat (.pi .nat .nat) (.ty 0) := by
  have h0 : CtxWf [] := CtxWf.emp
  have hNat : Typing [] .nat (.ty 0) := Typing.nWf h0
  have hPi : Typing [] (.pi .nat .nat) (.ty 0) :=
    Typing.piWf hNat (Typing.nWf (CtxWf.ext h0 hNat))
  rw [termEq_iff_nbeCompute_eq hNat hPi,
    nbeCompute_eq_of_nbeFuel hNat (k := 4) rfl,
    nbeCompute_eq_of_nbeFuel hPi (k := 6) rfl]
  rintro ⟨⟩

/-- Positive and negative boolean outcomes of the computable decision procedure `decideTermEq`:
`decideTermEq` accepts `mlttAdd 2 1 ≈ 3 : Nat` and rejects `ze ≈ su ze : Nat`. -/
theorem decideTermEq_benchmarks :
    @decide _ (decideTermEq typing_mlttAdd_two_one (typing_natNumeral CtxWf.emp 3)) = true ∧
      @decide _ (decideTermEq (Typing.zeI CtxWf.emp)
        (Typing.suI (Typing.zeI CtxWf.emp))) = false := by
  refine ⟨?_, ?_⟩
  · rw [decideTermEq_decide, nbeCompute_mlttAdd_two_one.1,
      nbeCompute_eq_of_nbeFuel (typing_natNumeral CtxWf.emp 3) (k := 6) rfl]
    exact decide_eq_true rfl
  · rw [decideTermEq_decide,
      nbeCompute_eq_of_nbeFuel (Typing.zeI CtxWf.emp) (k := 4) rfl,
      nbeCompute_eq_of_nbeFuel (Typing.suI (Typing.zeI CtxWf.emp)) (k := 4) rfl]
    exact decide_eq_false (by rintro ⟨⟩)

/-! ## Counterexample to the Displayed `GN-Ne` Premise
(`\label{def:nat-term-pred}`, `sec_sound.tex:183–185`) -/

private theorem eval_up_of_readNe_one :
    ∀ {u : Exp} {e : Dn} {U : D},
      ReadNe 1 e u →
      Eval u (envExt (fun _ => .ze) (.up .n (.var 0))) U →
      ∃ (B : D) (w : Dn), U = .up B w
  | .var _, _, _, .var _ k, .var _ _ => by
    have hx : 1 - k - 1 = 0 := by omega
    exact ⟨.n, .var 0, by simp [hx]⟩
  | .app _ _, _, _, .app he _, .app hr _ happ => by
    rcases eval_up_of_readNe_one he hr with ⟨_, _, rfl⟩
    cases happ with | ne _ => exact ⟨_, _, rfl⟩
  | .elimN _ _ _ _, _, _, .recN _ _ _ _ _ _ _ he, .recN ht hrec => by
    rcases eval_up_of_readNe_one he ht with ⟨_, _, rfl⟩
    cases hrec with | ne _ _ => exact ⟨_, _, rfl⟩

/-- In context `[Nat]`, the fresh variable `x_0 : Nat` with reflected semantic neutral `↑^N(ℓ_0)`
satisfies `NatTermPred 0 [.nat] (.var 0) .nat (.up .n (.var 0))` via `NatValPred.ne`, whereas no
universe level `i` and semantic neutral `e ∈ D_n` satisfy
`NeuTermPred i e [.nat] (.var 0) .nat (.up .n (.var 0))`. -/
theorem gnNe_neuTermPred_counterexample :
    NatTermPred 0 [.nat] (.var 0) .nat (.up .n (.var 0)) ∧
      ∀ (i : ℕ) (e : Dn), ¬ NeuTermPred i e [.nat] (.var 0) .nat (.up .n (.var 0)) := by
  have hCtx : CtxWf [.nat] := ctxWf_replicate_nat 1
  refine ⟨natTermPred_iff.mpr ⟨natTypePred_iff.mpr (TermEq.nCong hCtx), ?_⟩, fun i e hNeu => ?_⟩
  · exact NatValPred.ne (NePred.var_zero (Typing.nWf CtxWf.emp))
  · rcases (neuTypePred_iff.mp (neuTermPred_iff.mp hNeu).1).2 (KripkeWk.id hCtx) with
      ⟨u, hRead, hEqWk⟩
    have hEq : TermEq [.nat] .nat u (.ty i) := by
      simpa only [Exp.wk_id] using hEqWk
    let ρ : Env := envExt (fun _ => .ze) (.up .n (.var 0))
    have hInit : InitEnv [.nat] ρ := InitEnv.cons InitEnv.nil (Eval.n _)
    rcases hEq.presup.1.semCtxWf.ctxPer with ⟨_, hΓ⟩
    rcases hEq.semTermEq.ty_inst_id hΓ (hΓ.init_in_per hInit) with
      ⟨A, U, _, hEvNat, hEvU, hUniv⟩
    cases hEvNat.det (Eval.n ρ)
    cases univPer_iff.mp hUniv
    rcases eval_up_of_readNe_one hRead hEvU with ⟨_, _, hU⟩
    cases hU

end Papers.arxiv_2610_21131
