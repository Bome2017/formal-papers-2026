module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Linghao Zhang, Ioana Dumitriu, and Jiawang Nie,
"Rank One Completion for Higher Order Tensors", arXiv:2604.23104 (v1),
https://arxiv.org/abs/2604.23104. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_23104.AcyclicExtractable
public import Papers.arxiv_2604_23104.LeastSquaresPerturbation
public import Papers.arxiv_2604_23104.NullspacePerturbation
public import Papers.arxiv_2604_23104.RecursiveCompletion

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perturbation Analysis for Higher-Order Rank-One Tensor Completion

Formalizes Section 5 (`\label{sc:perturb}`, Theorem 5.1 `\label{thm:tensor_perturb}`) of
`arXiv:2604.23104v1` inside `namespace Papers.arxiv_2604_23104`, under standard Lean axioms:

1. **Chain separation, sparsity, and sign alignment**:
   `AlgChain.AllStepsGapSeparated`, `AlgChain.AllStepsSparse`, `AlgChain.SignAligned`,
   `AlgChain.StepNormBounded`, and `exists_signAligned_chain_same_outerProd`.
2. **Core Lipschitz perturbation engine and repaired Theorem 5.1**:
   `thm_tensor_perturb_of_origMode_eq`, `thm_tensor_perturb_tree`, and `thm_tensor_perturb_gap`.

The vacuity disproofs, cycle counterexample, and `3 × 3 × 3` non-vacuity witness are in
`Papers.arxiv_2604_23104.TensorPerturbationExamples`.

## Source correspondence

* `arXiv:2604.23104v1`, Section 5 (`\label{sc:perturb}`, lines 1713–2067):
  `AlgChain.SignAligned`, `exists_signAligned_chain_same_outerProd`,
  `thm_tensor_perturb_of_origMode_eq`, `thm_tensor_perturb_tree`, `thm_tensor_perturb_gap`.

## Formalization Notes

* Replacing literal Hypothesis 5.1(b) with strict `singularValueGap` separation
  (`AlgChain.AllStepsGapSeparated`) yields full mode-and-factor Lipschitz stability for unmodified
  Algorithm 4.1 on sparse/acyclic flattenings (`thm_tensor_perturb_tree`) and for gap-first mode
  selection on arbitrary observation sets (`thm_tensor_perturb_gap`), as well as whenever the
  perturbed mode sequence agrees (`thm_tensor_perturb_of_origMode_eq`). See
  `Papers.arxiv_2604_23104.TensorPerturbationExamples` for the literal vacuity disproof,
  cycle-instability counterexample, and `3 × 3 × 3` non-vacuity witness.
-/

public section

namespace Papers.arxiv_2604_23104

open Matrix
open scoped InnerProductSpace

/-! ### 1. Chain Gap Separation, Sparsity, Sign Alignment, and Completion Helpers -/

namespace AlgChain
section PerturbPredicates
variable {P Q : ModePred} {m : ℕ} {n : Fin m → ℕ}
  {A A' : ((t : Fin m) → Fin (n t)) → ℝ} {Ω : Finset ((t : Fin m) → Fin (n t))}

/-- Strict `singularValueGap` margin `μ_j > 0` at every active step `0 ≤ j ≤ m - 2` of `c`. -/
abbrev AllStepsGapSeparated (c : AlgChain P A Ω) : Prop :=
  c.AllStepsHold fun _ _ B S k ↦ ∃ μ > 0, ∀ i, i ≠ k →
    singularValueGap (flatSysMatrix B S i) + μ ≤ singularValueGap (flatSysMatrix B S k)

/-- Edge-count sparsity `|Ω_j^{(k_j)}| < |obsRows| + |obsCols|` at every active step of `c`. -/
abbrev AllStepsSparse (c : AlgChain P A Ω) : Prop :=
  c.AllStepsHold fun _ _ _ S k ↦
    (flatObs S k).card < (obsRows (flatObs S k)).card + (obsCols (flatObs S k)).card

private def castChainAt {m : ℕ} {n : Fin m → ℕ}
    {Ω : Finset ((t : Fin m) → Fin (n t))} {k₁ k₂ : Fin m} (hk : k₁ = k₂)
    {x : obsRows (flatObs Ω k₁) → ℝ} {u : (t : Fin (m - 1)) → Fin (dropModeDim n k₁ t) → ℝ}
    (t : AlgChainAt Q (reshapeObsTensor x) (reshapeObsSet Ω k₁) u) :
    AlgChainAt Q (reshapeObsTensor (hk ▸ x)) (reshapeObsSet Ω k₂) (hk ▸ u) := by
  subst hk; exact t

private def signAlignedAt : ∀ {m : ℕ} {n : Fin m → ℕ}
    {A A' : ((t : Fin m) → Fin (n t)) → ℝ} {Ω : Finset ((t : Fin m) → Fin (n t))}
    {u u' : (t : Fin m) → Fin (n t) → ℝ}, AlgChainAt Q A' Ω u' → AlgChainAt P A Ω u → Prop
  | 2, _, _, _, _, _, _, .base k₀' _ x' _ _ _ _ _, .base k₀ _ xStar _ _ _ _ _ =>
      ∀ hk : k₀' = k₀, 0 ≤ ⟪WithLp.toLp 2 xStar, WithLp.toLp 2 (hk ▸ x')⟫_ℝ
  | _ + 3, _, _, _, _, _, _, .step k₀' _ x' _ tail' _ _, .step k₀ _ xStar _ tail _ _ =>
      ∀ hk : k₀' = k₀, 0 ≤ ⟪WithLp.toLp 2 xStar, WithLp.toLp 2 (hk ▸ x')⟫_ℝ ∧
        signAlignedAt (castChainAt hk tail') tail

/-- Stepwise inner-product alignment `0 ≤ ⟪x^{(j)}, x'^{(j)}⟫_ℝ` between `c'` and `c`. -/
def SignAligned (c' : AlgChain Q A' Ω) (c : AlgChain P A Ω) : Prop :=
  signAlignedAt c'.trace c.trace

/-- Coincidence of observation sets and `B`-boundedness of `tensorObsNorm` at step `r : Fin m`
on the exposed `stepTripleAt` trace triples (`\eqref{tA-A<=dA}`). -/
def StepNormBounded (c' : AlgChain Q A' Ω) (c : AlgChain P A Ω) (r : Fin m) (B : ℝ) : Prop :=
  ∃ hdim : (stepTripleAt c'.trace r).1 = (stepTripleAt c.trace r).1,
    hdim ▸ (stepTripleAt c'.trace r).2.2 = (stepTripleAt c.trace r).2.2 ∧
      tensorObsNorm ((hdim ▸ (stepTripleAt c'.trace r).2.1) - (stepTripleAt c.trace r).2.1)
        (stepTripleAt c.trace r).2.2 ≤ B

theorem stepNormBounded_def (c' : AlgChain Q A' Ω) (c : AlgChain P A Ω) (r : Fin m) (B : ℝ) :
    c'.StepNormBounded c r B ↔ ∃ hdim : (stepTripleAt c'.trace r).1 = (stepTripleAt c.trace r).1,
      hdim ▸ (stepTripleAt c'.trace r).2.2 = (stepTripleAt c.trace r).2.2 ∧
        tensorObsNorm ((hdim ▸ (stepTripleAt c'.trace r).2.1) - (stepTripleAt c.trace r).2.1)
          (stepTripleAt c.trace r).2.2 ≤ B := Iff.rfl

theorem allStepsGapSeparated_iff_forall (c : AlgChain P A Ω) :
    c.AllStepsGapSeparated ↔ ∀ j : Fin (m - 1), ∃ μ > 0, ∀ i : Fin (m - j.1),
      i ≠ c.stepLocalMode j →
        singularValueGap (flatSysMatrix (c.stepTensor ⟨j.1, by omega⟩)
          (c.stepObs ⟨j.1, by omega⟩) i) + μ ≤
        singularValueGap (flatSysMatrix (c.stepTensor ⟨j.1, by omega⟩)
          (c.stepObs ⟨j.1, by omega⟩) (c.stepLocalMode j)) :=
  c.allStepsHold_iff_forall _

theorem allStepsSparse_iff_forall (c : AlgChain P A Ω) :
    c.AllStepsSparse ↔ ∀ j : Fin (m - 1),
      (flatObs (c.stepObs ⟨j.1, by omega⟩) (c.stepLocalMode j)).card <
        (obsRows (flatObs (c.stepObs ⟨j.1, by omega⟩) (c.stepLocalMode j))).card +
          (obsCols (flatObs (c.stepObs ⟨j.1, by omega⟩) (c.stepLocalMode j))).card :=
  c.allStepsHold_iff_forall _

theorem allStepsSparse_of_isAcyclic (hΩ : Ω.Nonempty) (c : AlgChain P A Ω)
    (hacyc : c.AllStepsHold fun _ _ _ S k ↦ (obsBipartiteGraph (flatObs S k)).IsAcyclic) :
    c.AllStepsSparse := by
  revert hΩ hacyc
  induction c using AlgChain.induct with
  | @base n A Ω =>
    intro hΩ hacyc; rw [AllStepsSparse, allStepsHold_base]; rw [allStepsHold_base] at hacyc
    exact card_lt_of_isAcyclic (flatObs_nonempty_iff.mpr hΩ) hacyc
  | @step d n A Ω _ _ _ _ _ _ _ ih =>
    intro hΩ hacyc; rw [AllStepsSparse, allStepsHold_step]; rw [allStepsHold_step] at hacyc
    exact ⟨card_lt_of_isAcyclic (flatObs_nonempty_iff.mpr hΩ) hacyc.1,
      ih (reshapeObsSet_nonempty_iff.mpr hΩ) hacyc.2⟩

theorem allStepsSparse_of_isTree (hΩ : Ω.Nonempty) (c : AlgChain P A Ω)
    (htree : c.AllStepsHold fun _ _ _ S k ↦ (obsBipartiteGraph (flatObs S k)).IsTree) :
    c.AllStepsSparse :=
  c.allStepsSparse_of_isAcyclic hΩ
    ((allStepsHold_iff_forall _ c).mpr fun j ↦ ((allStepsHold_iff_forall _ c).mp htree j).isAcyclic)

theorem StepNormBounded.mono {c' : AlgChain Q A' Ω} {c : AlgChain P A Ω} {r : Fin m} {B₁ B₂ : ℝ}
    (h : c'.StepNormBounded c r B₁) (hle : B₁ ≤ B₂) : c'.StepNormBounded c r B₂ := by
  rw [stepNormBounded_def] at h ⊢; obtain ⟨hd, ho, hb⟩ := h; exact ⟨hd, ho, hb.trans hle⟩

private lemma stepNormBounded_zero_of_le (c' : AlgChain Q A' Ω) (c : AlgChain P A Ω) {B : ℝ}
    (hbd : tensorObsNorm (A' - A) Ω ≤ B) :
    c'.StepNormBounded c ⟨0, by have := c.two_le; omega⟩ B := by
  revert A' c' hbd
  induction c using AlgChain.induct with
  | @base n A Ω =>
    intro A' c' hbd; obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := c'.exists_eq_base
    exact ⟨rfl, rfl, hbd⟩
  | @step d n A Ω =>
    intro A' c' hbd; obtain ⟨_, _, _, _, _, _, _, rfl⟩ := c'.exists_eq_step
    exact ⟨rfl, rfl, hbd⟩
end PerturbPredicates

section BasePreds
variable {P Q : ModePred} {n : Fin 2 → ℕ} {A A' : ((t : Fin 2) → Fin (n t)) → ℝ}
  {Ω : Finset ((t : Fin 2) → Fin (n t))} (k₀ : Fin 2) (hk₀ : P 2 n A Ω k₀)
  (xStar : obsRows (flatObs Ω k₀) → ℝ) (hxStar : IsStep2Vec A Ω k₀ xStar)
  (u_rem : (t : Fin 1) → Fin (dropModeDim n k₀ t) → ℝ)
  (hu_rem : IsOrderOneCompletion (reshapeObsTensor xStar) (reshapeObsSet Ω k₀) u_rem)
  (u_k : Fin (n k₀) → ℝ) (hu_k : IsTensorModeLSMinimizer A Ω k₀ u_rem u_k)

theorem allStepsGapSeparated_base :
    (base k₀ hk₀ xStar hxStar u_rem hu_rem u_k hu_k).AllStepsGapSeparated ↔
      ∃ μ > 0, ∀ i : Fin 2, i ≠ k₀ →
        singularValueGap (flatSysMatrix A Ω i) + μ ≤ singularValueGap (flatSysMatrix A Ω k₀) :=
  allStepsHold_base ..

theorem allStepsSparse_base :
    (base k₀ hk₀ xStar hxStar u_rem hu_rem u_k hu_k).AllStepsSparse ↔
      (flatObs Ω k₀).card < (obsRows (flatObs Ω k₀)).card + (obsCols (flatObs Ω k₀)).card :=
  allStepsHold_base ..

@[simp] theorem signAligned_base_same (hk₀' : Q 2 n A' Ω k₀) (x' : obsRows (flatObs Ω k₀) → ℝ)
    (hx' : IsStep2Vec A' Ω k₀ x') (ur' : (t : Fin 1) → Fin (dropModeDim n k₀ t) → ℝ)
    (hur' : IsOrderOneCompletion (reshapeObsTensor x') (reshapeObsSet Ω k₀) ur')
    (uk' : Fin (n k₀) → ℝ) (huk' : IsTensorModeLSMinimizer A' Ω k₀ ur' uk') :
    (base k₀ hk₀' x' hx' ur' hur' uk' huk').SignAligned
        (base k₀ hk₀ xStar hxStar u_rem hu_rem u_k hu_k) ↔
      0 ≤ ⟪WithLp.toLp 2 xStar, WithLp.toLp 2 x'⟫_ℝ := by
  dsimp [SignAligned, signAlignedAt]
  exact ⟨fun h ↦ h rfl, fun h hk ↦ by rw [Subsingleton.elim hk rfl]; exact h⟩

theorem stepNormBounded_base_one (hk₀' : Q 2 n A' Ω k₀) (x' : obsRows (flatObs Ω k₀) → ℝ)
    (hx' : IsStep2Vec A' Ω k₀ x') (ur' : (t : Fin 1) → Fin (dropModeDim n k₀ t) → ℝ)
    (hur' : IsOrderOneCompletion (reshapeObsTensor x') (reshapeObsSet Ω k₀) ur')
    (uk' : Fin (n k₀) → ℝ) (huk' : IsTensorModeLSMinimizer A' Ω k₀ ur' uk') (B : ℝ) :
    StepNormBounded (base k₀ hk₀' x' hx' ur' hur' uk' huk')
        (base k₀ hk₀ xStar hxStar u_rem hu_rem u_k hu_k) ⟨1, by omega⟩ B ↔
      ‖WithLp.toLp 2 (x' - xStar)‖ ≤ B := by
  rw [stepNormBounded_def]
  refine ⟨fun ⟨hdim, _, hb⟩ ↦ ?_, fun hb ↦
    ⟨rfl, rfl, (tensorObsNorm_reshapeObsTensor_sub x' xStar).trans_le hb⟩⟩
  rw [Subsingleton.elim hdim rfl] at hb
  exact (tensorObsNorm_reshapeObsTensor_sub x' xStar).symm.trans_le hb
end BasePreds

section StepPreds
variable {P Q : ModePred} {d : ℕ} {n : Fin (d + 3) → ℕ}
  {A A' : ((t : Fin (d + 3)) → Fin (n t)) → ℝ} {Ω : Finset ((t : Fin (d + 3)) → Fin (n t))}
  (k₀ : Fin (d + 3)) (hk₀ : P (d + 3) n A Ω k₀) (xStar : obsRows (flatObs Ω k₀) → ℝ)
  (hxStar : IsStep2Vec A Ω k₀ xStar)
  (tail : AlgChain P (reshapeObsTensor xStar) (reshapeObsSet Ω k₀))
  (u_k : Fin (n k₀) → ℝ) (hu_k : IsTensorModeLSMinimizer A Ω k₀ tail.output u_k)

theorem allStepsGapSeparated_step :
    (step k₀ hk₀ xStar hxStar tail u_k hu_k).AllStepsGapSeparated ↔
      (∃ μ > 0, ∀ i : Fin (d + 3), i ≠ k₀ →
        singularValueGap (flatSysMatrix A Ω i) + μ ≤ singularValueGap (flatSysMatrix A Ω k₀)) ∧
        tail.AllStepsGapSeparated :=
  allStepsHold_step ..

theorem allStepsSparse_step :
    (step k₀ hk₀ xStar hxStar tail u_k hu_k).AllStepsSparse ↔
      (flatObs Ω k₀).card < (obsRows (flatObs Ω k₀)).card + (obsCols (flatObs Ω k₀)).card ∧
        tail.AllStepsSparse :=
  allStepsHold_step ..

@[simp] theorem signAligned_step_same (hk₀' : Q (d + 3) n A' Ω k₀)
    (x' : obsRows (flatObs Ω k₀) → ℝ) (hx' : IsStep2Vec A' Ω k₀ x')
    (tail' : AlgChain Q (reshapeObsTensor x') (reshapeObsSet Ω k₀))
    (uk' : Fin (n k₀) → ℝ) (huk' : IsTensorModeLSMinimizer A' Ω k₀ tail'.output uk') :
    (step k₀ hk₀' x' hx' tail' uk' huk').SignAligned (step k₀ hk₀ xStar hxStar tail u_k hu_k) ↔
      0 ≤ ⟪WithLp.toLp 2 xStar, WithLp.toLp 2 x'⟫_ℝ ∧ tail'.SignAligned tail := by
  dsimp [SignAligned, signAlignedAt]
  exact ⟨fun h ↦ h rfl, fun h hk ↦ by rw [Subsingleton.elim hk rfl]; exact h⟩

private lemma stepNormBounded_transport {a b : ℕ} (h : a = b) (T' T : StepTriple a) (B : ℝ) :
    (∃ hd : (h ▸ T').1 = (h ▸ T).1, hd ▸ (h ▸ T').2.2 = (h ▸ T).2.2 ∧
      tensorObsNorm ((hd ▸ (h ▸ T').2.1) - (h ▸ T).2.1) (h ▸ T).2.2 ≤ B) ↔
    ∃ hd : T'.1 = T.1, hd ▸ T'.2.2 = T.2.2 ∧
      tensorObsNorm ((hd ▸ T'.2.1) - T.2.1) T.2.2 ≤ B := by subst h; rfl

theorem stepNormBounded_step_succ (hk₀' : Q (d + 3) n A' Ω k₀) (x' : obsRows (flatObs Ω k₀) → ℝ)
    (hx' : IsStep2Vec A' Ω k₀ x')
    (tail' : AlgChain Q (reshapeObsTensor x') (reshapeObsSet Ω k₀))
    (uk' : Fin (n k₀) → ℝ) (huk' : IsTensorModeLSMinimizer A' Ω k₀ tail'.output uk')
    (s : Fin (d + 2)) (B : ℝ) :
    StepNormBounded (step k₀ hk₀' x' hx' tail' uk' huk')
        (step k₀ hk₀ xStar hxStar tail u_k hu_k) ⟨s.1 + 1, by omega⟩ B ↔
      StepNormBounded tail' tail s B := by
  rw [stepNormBounded_def, stepNormBounded_def]
  exact stepNormBounded_transport _ (stepTripleAt tail'.trace s) (stepTripleAt tail.trace s) B
end StepPreds
end AlgChain

section SignInvarianceAndCompletion
variable {P Q : ModePred} {m : ℕ} {n : Fin m → ℕ}
  {A A' : ((t : Fin m) → Fin (n t)) → ℝ} {Ω : Finset ((t : Fin m) → Fin (n t))}

private lemma castAlgChain_props (P : ModePred) {r : ℕ} {d : Fin r → ℕ}
    {B₁ B₂ : ((t : Fin r) → Fin (d t)) → ℝ} {S : Finset ((t : Fin r) → Fin (d t))}
    (h : B₁ = B₂) (c : AlgChain Q B₁ S) :
    (h ▸ c).origMode = c.origMode ∧ (h ▸ c).output = c.output ∧
      (∀ {B₀ : ((t : Fin r) → Fin (d t)) → ℝ} (c₀ : AlgChain P B₀ S),
        (h ▸ c).SignAligned c₀ ↔ c.SignAligned c₀) ∧
      (∀ {B₀ : ((t : Fin r) → Fin (d t)) → ℝ} (c₀ : AlgChain P B₀ S) (s : Fin r) (B : ℝ),
        (h ▸ c).StepNormBounded c₀ s B ↔ c.StepNormBounded c₀ s B) := by
  subst h; exact ⟨rfl, rfl, fun _ ↦ Iff.rfl, fun _ _ _ ↦ Iff.rfl⟩

private lemma flatSysMatrix_neg (B : ((t : Fin m) → Fin (n t)) → ℝ)
    (S : Finset ((t : Fin m) → Fin (n t))) (k : Fin m) :
    flatSysMatrix (-B) S k = -flatSysMatrix B S k := by
  have h0 : flatSysMatrix (0 : ((t : Fin m) → Fin (n t)) → ℝ) S k = 0 := by
    ext r s; simp [flatSysMatrix_def, extractableSysMatrix_apply]
  rw [show -B = 0 - B from (zero_sub B).symm, flatSysMatrix_sub, h0, zero_sub]

private lemma minSingularValue_flatSysMatrix_neg (B : ((t : Fin m) → Fin (n t)) → ℝ)
    (S : Finset ((t : Fin m) → Fin (n t))) (k : Fin m) :
    (flatSysMatrix (-B) S k).minSingularValue = (flatSysMatrix B S k).minSingularValue := by
  rw [flatSysMatrix_neg]
  exact minSingularValue_eq_of_row_col_sign_equiv (Equiv.refl _) (Equiv.refl _)
    (fun _ ↦ -1) (by simp) (by simp)

private lemma singularValueGap_flatSysMatrix_neg (B : ((t : Fin m) → Fin (n t)) → ℝ)
    (S : Finset ((t : Fin m) → Fin (n t))) (k : Fin m) :
    singularValueGap (flatSysMatrix (-B) S k) = singularValueGap (flatSysMatrix B S k) := by
  rw [flatSysMatrix_neg, show -flatSysMatrix B S k = (-1 : ℝ) • flatSysMatrix B S k by simp,
    singularValueGap_smul, abs_neg, abs_one, one_mul]

private lemma isStep1Mode_neg_iff {k : Fin m} : IsStep1Mode (-A) Ω k ↔ IsStep1Mode A Ω k := by
  simp only [isStep1Mode_iff, minSingularValue_flatSysMatrix_neg,
    singularValueGap_flatSysMatrix_neg]

private lemma isStep1GapMode_neg_iff {k : Fin m} :
    IsStep1GapMode (-A) Ω k ↔ IsStep1GapMode A Ω k := by
  simp only [isStep1GapMode_iff, singularValueGap_flatSysMatrix_neg]

private lemma isStep2Vec_neg_iff {k : Fin m} {xStar : obsRows (flatObs Ω k) → ℝ} :
    IsStep2Vec (-A) Ω k xStar ↔ IsStep2Vec A Ω k xStar := by
  rw [isStep2Vec_def, isStep2Vec_def]; split_ifs
  · rw [isMinRightSingularVector_iff_norm_eq, isMinRightSingularVector_iff_norm_eq,
      minSingularValue_flatSysMatrix_neg, flatSysMatrix_neg, map_neg, LinearMap.neg_apply, norm_neg]
  · rw [flatSysMatrix_neg, map_neg, LinearMap.neg_apply, neg_eq_zero]

private lemma isTensorModeLSMinimizer_congr_outerProd {k : Fin m}
    {ur₁ ur₂ : (t : Fin (m - 1)) → Fin (dropModeDim n k t) → ℝ}
    (hout : outerProd ur₁ = outerProd ur₂) {u_k : Fin (n k) → ℝ} :
    IsTensorModeLSMinimizer A Ω k ur₁ u_k ↔ IsTensorModeLSMinimizer A Ω k ur₂ u_k := by
  have heq (v : Fin (n k) → ℝ) :
      outerProd (insertModeTuple k ur₁ v) = outerProd (insertModeTuple k ur₂ v) := by
    ext idx; rw [outerProd_insertModeTuple_apply, outerProd_insertModeTuple_apply, congrFun hout]
  simp only [isTensorModeLSMinimizer_def, heq]

private lemma isTensorModeLSMinimizer_neg_tensor {k : Fin m}
    {u_rem : (t : Fin (m - 1)) → Fin (dropModeDim n k t) → ℝ} {u_k : Fin (n k) → ℝ}
    (h : IsTensorModeLSMinimizer A Ω k u_rem u_k) :
    IsTensorModeLSMinimizer (-A) Ω k u_rem (-u_k) := by
  have hnorm (v : Fin (n k) → ℝ) :
      tensorObsNorm (-A - outerProd (insertModeTuple k u_rem (-v))) Ω =
        tensorObsNorm (A - outerProd (insertModeTuple k u_rem v)) Ω := by
    have hneg : -A - outerProd (insertModeTuple k u_rem (-v)) =
        -(A - outerProd (insertModeTuple k u_rem v)) := by
      ext idx; simp only [Pi.sub_apply, Pi.neg_apply, outerProd_insertModeTuple_apply]; ring
    rw [hneg, tensorObsNorm_neg]
  rw [isTensorModeLSMinimizer_def] at h ⊢
  refine ⟨⟨-u_k, rfl⟩, ?_⟩; rintro _ ⟨v, rfl⟩; dsimp only
  rw [show v = -(-v) from (neg_neg v).symm, hnorm (-v), hnorm u_k]; exact h.2 ⟨-v, rfl⟩

private lemma isTensorModeLSMinimizer_neg_outerProd {k : Fin m}
    {ur₁ ur₂ : (t : Fin (m - 1)) → Fin (dropModeDim n k t) → ℝ}
    (hout : outerProd ur₂ = -outerProd ur₁) {u_k : Fin (n k) → ℝ}
    (h : IsTensorModeLSMinimizer A Ω k ur₁ u_k) :
    IsTensorModeLSMinimizer A Ω k ur₂ (-u_k) := by
  have heq (v : Fin (n k) → ℝ) :
      outerProd (insertModeTuple k ur₂ (-v)) = outerProd (insertModeTuple k ur₁ v) := by
    ext idx; simp only [outerProd_insertModeTuple_apply, congrFun hout, Pi.neg_apply]; ring
  rw [isTensorModeLSMinimizer_def] at h ⊢
  refine ⟨⟨-u_k, rfl⟩, ?_⟩; rintro _ ⟨v, rfl⟩; dsimp only
  rw [show v = -(-v) from (neg_neg v).symm, heq (-v), heq u_k]; exact h.2 ⟨-v, rfl⟩

private lemma exists_negChain
    (hQ : ∀ {r : ℕ} {d : Fin r → ℕ} (B : ((t : Fin r) → Fin (d t)) → ℝ)
      (S : Finset ((t : Fin r) → Fin (d t))) (k : Fin r), Q r d (-B) S k ↔ Q r d B S k)
    {m : ℕ} {n : Fin m → ℕ} {B : ((t : Fin m) → Fin (n t)) → ℝ}
    {S : Finset ((t : Fin m) → Fin (n t))} (c : AlgChain Q B S) :
    ∃ c_neg : AlgChain Q (-B) S,
      c_neg.origMode = c.origMode ∧ outerProd c_neg.output = -outerProd c.output := by
  induction c using AlgChain.induct with
  | @base n B S k₀ hk₀ xStar hxStar u_rem hu_rem u_k hu_k =>
    refine ⟨AlgChain.base k₀ ((hQ B S k₀).mpr hk₀) xStar (isStep2Vec_neg_iff.mpr hxStar)
      u_rem hu_rem (-u_k) (isTensorModeLSMinimizer_neg_tensor hu_k), funext fun j ↦ by simp, ?_⟩
    ext idx; simp only [AlgChain.output_base, Pi.neg_apply, outerProd_insertModeTuple_apply]; ring
  | @step d n B S k₀ hk₀ xStar hxStar tail u_k hu_k _ =>
    refine ⟨AlgChain.step k₀ ((hQ B S k₀).mpr hk₀) xStar (isStep2Vec_neg_iff.mpr hxStar)
      tail (-u_k) (isTensorModeLSMinimizer_neg_tensor hu_k), funext fun ⟨s, hs⟩ ↦ ?_, ?_⟩
    · cases s with
      | zero => rw [AlgChain.origMode_step_zero, AlgChain.origMode_step_zero]
      | succ s =>
        exact (AlgChain.origMode_step_succ _ _ _ _ _ _ _ ⟨s, by omega⟩).trans
          (AlgChain.origMode_step_succ _ _ _ _ _ _ _ ⟨s, by omega⟩).symm
    · ext idx; simp only [AlgChain.output_step, Pi.neg_apply, outerProd_insertModeTuple_apply]; ring

/-- For any sign-invariant mode predicate `Q`, any perturbed chain `c' : AlgChain Q A' Ω` sharing
`c.origMode` can be Step-2 sign-aligned to `c'' : AlgChain Q A' Ω` without changing `origMode` or
`outerProd c'.output`. -/
theorem exists_signAligned_chain_same_outerProd
    (hQ : ∀ {r : ℕ} {d : Fin r → ℕ} (B : ((t : Fin r) → Fin (d t)) → ℝ)
      (S : Finset ((t : Fin r) → Fin (d t))) (k : Fin r), Q r d (-B) S k ↔ Q r d B S k)
    (c' : AlgChain Q A' Ω) (c : AlgChain P A Ω) (hmode : c'.origMode = c.origMode) :
    ∃ c'' : AlgChain Q A' Ω, c''.origMode = c'.origMode ∧ c''.SignAligned c ∧
      outerProd c''.output = outerProd c'.output := by
  revert A' c' hmode
  induction c using AlgChain.induct with
  | @base n A Ω k₀ hk₀ xStar hxStar u_rem hu_rem u_k hu_k =>
    intro A' c' hmode
    obtain ⟨k₀', hk₀', x', hx', ur', hur', uk', huk', rfl⟩ := c'.exists_eq_base
    have hk : k₀' = k₀ := by simpa using congrFun hmode ⟨0, by omega⟩
    subst hk
    rcases le_or_gt 0 ⟪WithLp.toLp 2 xStar, WithLp.toLp 2 x'⟫_ℝ with hpos | hneg
    · exact ⟨_, rfl, (AlgChain.signAligned_base_same ..).mpr hpos, rfl⟩
    · have hres_neg : reshapeObsTensor (-x') = -reshapeObsTensor x' := by
        simpa using reshapeObsTensor_smul (-1 : ℝ) x'
      have hur'' : IsOrderOneCompletion (reshapeObsTensor (-x')) (reshapeObsSet Ω k₀') (-ur') :=
        isOrderOneCompletion_iff.mpr fun idx hidx ↦ by
          rw [hres_neg]; simp [isOrderOneCompletion_iff.mp hur' idx hidx]
      have hout_ur : outerProd (-ur') = -outerProd ur' := by ext idx; simp [outerProd_apply]
      refine ⟨AlgChain.base k₀' hk₀' (-x') hx'.neg (-ur') hur'' (-uk')
        (isTensorModeLSMinimizer_neg_outerProd hout_ur huk'), funext fun j ↦ by simp, ?_, ?_⟩
      · rw [AlgChain.signAligned_base_same]
        change 0 ≤ ⟪WithLp.toLp 2 xStar, -WithLp.toLp 2 x'⟫_ℝ; rw [inner_neg_right]; linarith
      · ext idx
        simp only [AlgChain.output_base, outerProd_insertModeTuple_apply, congrFun hout_ur,
          Pi.neg_apply]
        ring
  | @step d n A Ω k₀ hk₀ xStar hxStar tail u_k hu_k ih =>
    intro A' c' hmode
    obtain ⟨k₀', hk₀', x', hx', tail', uk', huk', rfl⟩ := c'.exists_eq_step
    have hk : k₀' = k₀ := by
      have h0 := congrFun hmode ⟨0, by omega⟩
      rwa [AlgChain.origMode_step_zero, AlgChain.origMode_step_zero] at h0
    subst hk
    have htail_mode : tail'.origMode = tail.origMode := funext fun j ↦
      succAbovePred_injective k₀'
        (by simpa [AlgChain.origMode_step_succ] using congrFun hmode ⟨j.1 + 1, by omega⟩)
    have hstep1 : ∃ (x₁ : obsRows (flatObs Ω k₀') → ℝ) (hx₁ : IsStep2Vec A' Ω k₀' x₁)
        (tail₁ : AlgChain Q (reshapeObsTensor x₁) (reshapeObsSet Ω k₀'))
        (uk₁ : Fin _ → ℝ) (huk₁ : IsTensorModeLSMinimizer A' Ω k₀' tail₁.output uk₁),
        0 ≤ ⟪WithLp.toLp 2 xStar, WithLp.toLp 2 x₁⟫_ℝ ∧ tail₁.origMode = tail.origMode ∧
          outerProd (insertModeTuple k₀' tail₁.output uk₁) =
            outerProd (insertModeTuple k₀' tail'.output uk') := by
      rcases le_or_gt 0 ⟪WithLp.toLp 2 xStar, WithLp.toLp 2 x'⟫_ℝ with hpos | hneg
      · exact ⟨x', hx', tail', uk', huk', hpos, htail_mode, rfl⟩
      · have hres_neg : -reshapeObsTensor x' = reshapeObsTensor (-x') := by
          simpa using (reshapeObsTensor_smul (-1 : ℝ) x').symm
        obtain ⟨c_neg, hc_neg_mode, hc_neg_out⟩ := exists_negChain hQ tail'
        let tail₁ : AlgChain Q (reshapeObsTensor (-x')) (reshapeObsSet Ω k₀') := hres_neg ▸ c_neg
        have hc_cast := castAlgChain_props P hres_neg c_neg
        have hprops : tail₁.origMode = tail'.origMode ∧
            outerProd tail₁.output = -outerProd tail'.output :=
          ⟨hc_cast.1.trans hc_neg_mode, (congrArg outerProd hc_cast.2.1).trans hc_neg_out⟩
        refine ⟨-x', hx'.neg, tail₁, -uk', isTensorModeLSMinimizer_neg_outerProd hprops.2 huk',
          ?_, hprops.1.trans htail_mode, ?_⟩
        · change 0 ≤ ⟪WithLp.toLp 2 xStar, -WithLp.toLp 2 x'⟫_ℝ; rw [inner_neg_right]; linarith
        · ext idx
          simp only [outerProd_insertModeTuple_apply, congrFun hprops.2, Pi.neg_apply]; ring
    obtain ⟨x₁, hx₁, tail₁, uk₁, huk₁, hinner, htail₁_mode, hout₁⟩ := hstep1
    obtain ⟨tail₂, htail₂_mode, halign₂, hout₂⟩ := ih tail₁ htail₁_mode
    refine ⟨AlgChain.step k₀' hk₀' x₁ hx₁ tail₂ uk₁
      ((isTensorModeLSMinimizer_congr_outerProd hout₂.symm).mp huk₁), funext fun ⟨s, hs⟩ ↦ ?_,
      (AlgChain.signAligned_step_same ..).mpr ⟨hinner, halign₂⟩, ?_⟩
    · cases s with
      | zero => rw [AlgChain.origMode_step_zero, AlgChain.origMode_step_zero]
      | succ s =>
        rw [AlgChain.origMode_step_succ _ _ _ _ _ _ _ ⟨s, by omega⟩,
          AlgChain.origMode_step_succ _ _ _ _ _ _ _ ⟨s, by omega⟩,
          htail₂_mode, htail₁_mode, htail_mode]
    · refine (funext fun idx ↦ ?_).trans hout₁
      simp only [AlgChain.output_step, outerProd_insertModeTuple_apply, congrFun hout₂]

private lemma step2Vec_smul_factor_of_completable {k₀ : Fin m} {xStar : obsRows (flatObs Ω k₀) → ℝ}
    (hA : ∀ idx ∈ Ω, A idx ≠ 0) (hcomp : IsTensorRankOneCompletable A Ω)
    (hext : IsRankOneExtractable (flatMatrix A k₀) (flatObs Ω k₀))
    (hxStar : IsStep2Vec A Ω k₀ xStar) :
    ∃ (u : (t : Fin m) → Fin (n t) → ℝ) (α : ℝ), IsTensorRankOneCompletion A Ω u ∧ α ≠ 0 ∧
      (∀ r : obsRows (flatObs Ω k₀), xStar r = α * outerProd (fun s ↦ u (succAbovePred k₀ s))
        (ofLex r.1)) ∧
      (∀ slice ∈ reshapeObsSet Ω k₀, reshapeObsTensor xStar slice ≠ 0) := by
  obtain ⟨u, hu⟩ := isTensorRankOneCompletable_iff.mp hcomp
  let u_rem := fun s : Fin (m - 1) ↦ u (succAbovePred k₀ s)
  have hu_mat : IsMatrixRankOneCompletion (flatMatrix A k₀) (flatObs Ω k₀)
      (fun r ↦ outerProd u_rem (ofLex r)) (u k₀) :=
    isMatrixRankOneCompletion_flatMatrix_iff.mpr ((insertModeTuple_drop_self k₀ u).symm ▸ hu)
  obtain ⟨hU_mem, hU_nz⟩ := obsRow_factor_mem_extractableSolSubspace_and_entirelyNonzero hu_mat
    (fun p hp ↦ by rw [flatMatrix_apply]; exact hA _ (mem_flatObs.mp hp))
  obtain ⟨r₀, hr₀⟩ := hext.obsRows_nonempty
  set U : obsRows (flatObs Ω k₀) → ℝ := fun r ↦ outerProd u_rem (ofLex r.1)
  have hU_ne : U ≠ 0 := fun h0 ↦ isEntirelyNonzero_iff.mp hU_nz ⟨r₀, hr₀⟩ (congrFun h0 _)
  have hmin0 := minSingularValue_flatSysMatrix_eq_zero_of_isRankOneExtractable hext
  have hx_mem :=
    ((isStep2Vec_iff_mem_extractableSolSubspace_of_minSingularValue_eq_zero hmin0 xStar).mp
      hxStar).1
  obtain ⟨α, hα_eq⟩ := hext.exists_smul_eq hU_mem hU_ne hx_mem
  have hα_ne : α ≠ 0 := fun h0 ↦ hxStar.ne_zero (by simp [hα_eq, h0])
  refine ⟨u, α, hu, hα_ne, fun r ↦ congrFun hα_eq r, fun slice hs ↦ ?_⟩
  rw [reshapeObsTensor_of_mem xStar hs, congrFun hα_eq]
  exact mul_ne_zero hα_ne (isEntirelyNonzero_iff.mp hU_nz _)

end SignInvarianceAndCompletion

/-! ### 2. Core Perturbation Engine and Repaired Theorem 5.1 (`thm_tensor_perturb_*`) -/

section PerturbationTheorems
variable {P Q : ModePred} {m : ℕ} {n : Fin m → ℕ}
  {A : ((t : Fin m) → Fin (n t)) → ℝ} {Ω : Finset ((t : Fin m) → Fin (n t))}

private lemma norm_toLp_outerProd_ofLex_sub {k₀ : Fin m}
    (ur' u_rem : (t : Fin (m - 1)) → Fin (dropModeDim n k₀ t) → ℝ) :
    ‖WithLp.toLp 2 ((fun r : FlatRowIdx n k₀ ↦ outerProd ur' (ofLex r)) -
        (fun r : FlatRowIdx n k₀ ↦ outerProd u_rem (ofLex r)))‖ =
      frobeniusNorm (outerProd ur' - outerProd u_rem) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (frobeniusNorm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, sq_frobeniusNorm, frobeniusInner_def]
  refine Fintype.sum_equiv ofLex _ _ fun r ↦ ?_
  simp [Pi.sub_apply, Real.norm_eq_abs, sq]

private lemma step5_and_outerProd_perturbation {k₀ : Fin m}
    {u_rem : (t : Fin (m - 1)) → Fin (dropModeDim n k₀ t) → ℝ} {u_k : Fin (n k₀) → ℝ}
    (hfull_k : IsModeFull Ω k₀) (hA : ∀ idx ∈ Ω, A idx ≠ 0)
    (hcomp : IsTensorRankOneCompletion A Ω (insertModeTuple k₀ u_rem u_k))
    {C₁_rem C₂_rem : ℝ} (hC₁_rem : 0 < C₁_rem) (hC₂_rem : 0 < C₂_rem) :
    ∃ ε_s > 0, ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ (δA : ((t : Fin m) → Fin (n t)) → ℝ)
        (ur' : (t : Fin (m - 1)) → Fin (dropModeDim n k₀ t) → ℝ) (uk' : Fin (n k₀) → ℝ),
        tensorObsNorm δA Ω < ε_s →
        (∀ s, ‖WithLp.toLp 2 (ur' s - u_rem s)‖ ≤ C₁_rem * tensorObsNorm δA Ω) →
        frobeniusNorm (outerProd ur' - outerProd u_rem) ≤ C₂_rem * tensorObsNorm δA Ω →
        IsTensorModeLSMinimizer (A + δA) Ω k₀ ur' uk' →
        (∀ t : Fin m, ‖WithLp.toLp 2 (insertModeTuple k₀ ur' uk' t -
            insertModeTuple k₀ u_rem u_k t)‖ ≤ C₁ * tensorObsNorm δA Ω) ∧
          frobeniusNorm (outerProd (insertModeTuple k₀ ur' uk') -
            outerProd (insertModeTuple k₀ u_rem u_k)) ≤ C₂ * tensorObsNorm δA Ω := by
  have hmat := isMatrixRankOneCompletion_flatMatrix_iff.mpr hcomp
  have hcol := isColFull_flatObs_iff.mpr hfull_k
  have hne : ∀ p ∈ flatObs Ω k₀, flatMatrix A k₀ p.1 p.2 ≠ 0 :=
    fun p hp ↦ by rw [flatMatrix_apply]; exact hA _ (mem_flatObs.mp hp)
  obtain ⟨ε_ls, hε_ls, L, hL, hls_bd⟩ := exists_colLeastSquares_perturbation_bound hmat hcol hne
  set C₁ := max C₁_rem (L * (1 + C₂_rem))
  have hC₁ : 0 < C₁ := lt_max_of_lt_left hC₁_rem
  obtain ⟨C₂, hC₂, hout_bd⟩ :=
    exists_frobeniusNorm_outerProd_sub_le_of_le_mul (insertModeTuple k₀ u_rem u_k) hC₁
  set ε_s := min ε_ls (min (ε_ls / C₂_rem) (1 / C₁))
  refine ⟨ε_s, by positivity, C₁, hC₁, C₂, hC₂, fun δA ur' uk' hδA hur' hfr' huk' ↦ ?_⟩
  have hδA_ls : matObsNorm (flatMatrix (A + δA) k₀ - flatMatrix A k₀) (flatObs Ω k₀) < ε_ls := by
    rw [← flatMatrix_sub, add_sub_cancel_left, matObsNorm_flatMatrix]
    exact hδA.trans_le (min_le_left _ _)
  have hw_ls : ‖WithLp.toLp 2 ((fun r ↦ outerProd ur' (ofLex r)) -
      (fun r ↦ outerProd u_rem (ofLex r)))‖ < ε_ls := by
    rw [norm_toLp_outerProd_ofLex_sub]
    calc frobeniusNorm (outerProd ur' - outerProd u_rem) ≤ C₂_rem * tensorObsNorm δA Ω := hfr'
      _ < C₂_rem * (ε_ls / C₂_rem) := mul_lt_mul_of_pos_left
          (hδA.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hC₂_rem
      _ = ε_ls := mul_div_cancel₀ ε_ls hC₂_rem.ne'
  have huk_bd := (hls_bd (flatMatrix (A + δA) k₀) (fun r ↦ outerProd ur' (ofLex r)) uk'
    hδA_ls hw_ls (isTensorModeLSMinimizer_iff_isColLeastSquaresMinimizer.mp huk')).2
  rw [← flatMatrix_sub, add_sub_cancel_left, matObsNorm_flatMatrix,
    norm_toLp_outerProd_ofLex_sub] at huk_bd
  have huk_le : ‖WithLp.toLp 2 (uk' - u_k)‖ ≤ C₁ * tensorObsNorm δA Ω := by
    have hmax : L * (1 + C₂_rem) ≤ C₁ := le_max_right _ _
    nlinarith [tensorObsNorm_nonneg δA Ω]
  have hfac_all : ∀ t : Fin m, ‖WithLp.toLp 2 (insertModeTuple k₀ ur' uk' t -
      insertModeTuple k₀ u_rem u_k t)‖ ≤ C₁ * tensorObsNorm δA Ω := by
    rw [forall_fin_succAbovePred_iff k₀]
    refine ⟨by simpa using huk_le, fun s ↦ ?_⟩
    simpa using (hur' s).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (tensorObsNorm_nonneg _ _))
  have hC₁δ : C₁ * tensorObsNorm δA Ω ≤ 1 :=
    (mul_lt_mul_of_pos_left (hδA.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      hC₁).le.trans_eq (mul_one_div_cancel hC₁.ne')
  exact ⟨hfac_all, hout_bd _ _ (tensorObsNorm_nonneg _ _) hC₁δ hfac_all⟩

/-- **Core perturbation stability theorem under mode-sequence coincidence** (Section 5,
Theorem 5.1 `\label{thm:tensor_perturb}` core engine): whenever `c'.origMode = c.origMode` and
`c'.SignAligned c`, sufficiently small perturbations satisfy `\eqref{tA-A<=dA}`,
`\eqref{tu_i-u_i<=dA}`, and `\eqref{tu-u<=dA}`. -/
theorem thm_tensor_perturb_of_origMode_eq (hfull : ∀ t : Fin m, IsModeFull Ω t)
    (hA : ∀ idx ∈ Ω, A idx ≠ 0) (c : AlgChain P A Ω)
    (hcomp : IsTensorRankOneCompletion A Ω c.output) (hext : c.AllStepsExtractable) :
    ∃ ε > 0, ∃ ρ : Fin (m - 1) → ℝ, (∀ j, 0 < ρ j) ∧
      ∃ C₁ > 0, ∃ C₂ > 0,
        ∀ δA : ((t : Fin m) → Fin (n t)) → ℝ, tensorObsNorm δA Ω < ε →
          ∀ c' : AlgChain Q (A + δA) Ω, c'.origMode = c.origMode → c'.SignAligned c →
            (∀ j : Fin (m - 1),
              c'.StepNormBounded c ⟨j.1 + 1, by omega⟩ (ρ j * tensorObsNorm δA Ω)) ∧
            (∀ t : Fin m,
              ‖WithLp.toLp 2 (c'.output t - c.output t)‖ ≤ C₁ * tensorObsNorm δA Ω) ∧
            frobeniusNorm (outerProd c'.output - outerProd c.output) ≤
              C₂ * tensorObsNorm δA Ω := by
  revert hfull hA hcomp hext
  induction c using AlgChain.induct with
  | @base n A Ω k₀ hk₀ xStar hxStar u_rem hu_rem u_k hu_k =>
    intro hfull hA hcomp hext; rw [AlgChain.allStepsExtractable_base] at hext
    have hmin0 := minSingularValue_flatSysMatrix_eq_zero_of_isRankOneExtractable hext
    obtain ⟨hx_mem, hx_norm⟩ :=
      (isStep2Vec_iff_mem_extractableSolSubspace_of_minSingularValue_eq_zero hmin0 xStar).mp hxStar
    obtain ⟨δ₁, hδ₁, ρ₀, hρ₀, hstep2⟩ := step2Vec_perturbation hext hx_mem hx_norm
    obtain ⟨ε_s, hε_s, C₁, hC₁, C₂, hC₂, hstep5⟩ :=
      step5_and_outerProd_perturbation (hfull k₀) hA hcomp hρ₀ hρ₀
    have hfull_rem : IsModeFull (reshapeObsSet Ω k₀) 0 :=
      (isModeFull_reshapeObsSet_iff Ω k₀ 0).mpr (hfull (succAbovePred k₀ 0))
    have hS_univ : reshapeObsSet Ω k₀ = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun s ↦ by
        obtain ⟨idx, hidx, h0⟩ := isModeFull_iff.mp hfull_rem (s 0)
        suffices idx = s from this ▸ hidx
        funext t; cases Subsingleton.elim (0 : Fin 1) t; exact h0
    have hur_eq := eq_canonicalOrderOneCompletion_of_isModeFull hfull_rem hu_rem
    refine ⟨min δ₁ ε_s, lt_min hδ₁ hε_s, fun _ ↦ ρ₀, fun _ ↦ hρ₀, C₁, hC₁, C₂, hC₂,
      fun δA hδA c' hmode halign ↦ ?_⟩
    obtain ⟨k₀', hk₀', x', hx', ur', hur', uk', huk', rfl⟩ := c'.exists_eq_base
    have hk : k₀' = k₀ := by simpa using congrFun hmode ⟨0, by omega⟩
    subst hk
    have hinner := (AlgChain.signAligned_base_same ..).mp halign
    have hx_bd : ‖WithLp.toLp 2 (x' - xStar)‖ ≤ ρ₀ * tensorObsNorm δA Ω := by
      have hsub : A + δA - A = δA := add_sub_cancel_left A δA
      simpa [hsub] using hstep2 (A + δA)
        (by rw [hsub]; exact hδA.trans_le (min_le_left _ _)) x' hx' hinner
    have hur'_eq := eq_canonicalOrderOneCompletion_of_isModeFull hfull_rem hur'
    have hout_ur_eq : frobeniusNorm (outerProd ur' - outerProd u_rem) =
        ‖WithLp.toLp 2 (x' - xStar)‖ := by
      have hfun : outerProd ur' - outerProd u_rem =
          reshapeObsTensor x' - reshapeObsTensor xStar := by
        ext s; rw [Pi.sub_apply, outerProd_apply, Fin.prod_univ_one, outerProd_apply,
          Fin.prod_univ_one, hur'_eq, hur_eq, canonicalOrderOneCompletion_apply,
          canonicalOrderOneCompletion_apply, Pi.sub_apply]
        congr 2 <;> (ext t; cases Subsingleton.elim (0 : Fin 1) t; rfl)
      rw [hfun, ← tensorObsNorm_univ, ← hS_univ, tensorObsNorm_reshapeObsTensor_sub]
    have hur_norm : ∀ s : Fin 1, ‖WithLp.toLp 2 (ur' s - u_rem s)‖ ≤ ρ₀ * tensorObsNorm δA Ω := by
      intro s; cases Subsingleton.elim (0 : Fin 1) s
      have hsq : ‖WithLp.toLp 2 (ur' 0 - u_rem 0)‖ =
          frobeniusNorm (outerProd ur' - outerProd u_rem) := by
        refine (sq_eq_sq₀ (norm_nonneg _) (frobeniusNorm_nonneg _)).mp ?_
        rw [PiLp.norm_sq_eq_of_L2, sq_frobeniusNorm, frobeniusInner_def]
        let e : Fin (dropModeDim n k₀' 0) ≃ ((t : Fin 1) → Fin (dropModeDim n k₀' t)) :=
          ⟨fun a t ↦ Fin.cast (congrArg (dropModeDim n k₀') (Subsingleton.elim 0 t)) a,
           fun f ↦ f 0, fun _ ↦ Fin.ext rfl,
           fun _ ↦ funext fun t ↦ by cases Subsingleton.elim (0 : Fin 1) t; rfl⟩
        refine Fintype.sum_equiv e _ _ fun i ↦ ?_
        simp [e, Pi.sub_apply, outerProd_apply, Real.norm_eq_abs, sq]
      rw [hsq, hout_ur_eq]; exact hx_bd
    obtain ⟨hfac, hout⟩ := hstep5 δA ur' uk' (hδA.trans_le (min_le_right _ _))
      hur_norm (hout_ur_eq ▸ hx_bd) huk'
    exact ⟨fun ⟨j, hj⟩ ↦ match j, hj with
        | 0, _ => (AlgChain.stepNormBounded_base_one ..).mpr hx_bd,
      hfac, hout⟩
  | @step d n A Ω k₀ hk₀ xStar hxStar tail u_k hu_k ih =>
    intro hfull hA hcomp hext; rw [AlgChain.allStepsExtractable_step] at hext
    have hmin0 := minSingularValue_flatSysMatrix_eq_zero_of_isRankOneExtractable hext.1
    obtain ⟨hx_mem, hx_norm⟩ :=
      (isStep2Vec_iff_mem_extractableSolSubspace_of_minSingularValue_eq_zero hmin0 xStar).mp hxStar
    obtain ⟨δ₁, hδ₁, ρ₀, hρ₀, hstep2⟩ := step2Vec_perturbation hext.1 hx_mem hx_norm
    obtain ⟨u, α, _, _, hx_eq, hx_nz⟩ :=
      step2Vec_smul_factor_of_completable hA (isTensorRankOneCompletable_iff.mpr ⟨_, hcomp⟩)
        hext.1 hxStar
    let ur := fun s ↦ u (succAbovePred k₀ s)
    let z₀ : Fin (d + 3 - 1) := ⟨0, by omega⟩
    have hcomp_sub : IsTensorRankOneCompletable (reshapeObsTensor xStar) (reshapeObsSet Ω k₀) := by
      refine isTensorRankOneCompletable_iff.mpr
        ⟨Function.update ur z₀ (α • ur z₀), isTensorRankOneCompletion_iff.mpr fun slice hs ↦ ?_⟩
      have hout := congrFun (Matrix.outerProd_update_smul ur z₀ α (ur z₀)) slice
      rw [Function.update_eq_self] at hout; rw [reshapeObsTensor_of_mem xStar hs, hout]
      exact hx_eq ⟨toLex slice, mem_reshapeObsSet.mp hs⟩
    have hfull_sub := fun s ↦ (isModeFull_reshapeObsSet_iff Ω k₀ s).mpr (hfull (succAbovePred k₀ s))
    have htail_comp := isTensorRankOneCompletion_of_algChain
      hfull_sub hx_nz hcomp_sub tail hext.2
    obtain ⟨ε', hε', ρ', hρ', C₁', hC₁', C₂', hC₂', hih⟩ :=
      ih hfull_sub hx_nz htail_comp hext.2
    obtain ⟨ε_s, hε_s, C₁, hC₁, C₂, hC₂, hstep5⟩ :=
      step5_and_outerProd_perturbation (hfull k₀) hA hcomp
        (mul_pos hC₁' hρ₀) (mul_pos hC₂' hρ₀)
    set ε := min δ₁ (min (ε' / ρ₀) ε_s)
    let ρ : Fin (d + 2) → ℝ := Fin.cons ρ₀ (fun s ↦ ρ' s * ρ₀)
    refine ⟨ε, by positivity, ρ, Fin.cases hρ₀ (fun s ↦ mul_pos (hρ' s) hρ₀), C₁, hC₁, C₂, hC₂,
      fun δA hδA c' hmode halign ↦ ?_⟩
    obtain ⟨k₀', hk₀', x', hx', tail', uk', huk', rfl⟩ := c'.exists_eq_step
    have hk : k₀' = k₀ := by
      have h0 := congrFun hmode ⟨0, by omega⟩
      rwa [AlgChain.origMode_step_zero, AlgChain.origMode_step_zero] at h0
    subst hk
    obtain ⟨hinner, halign_tail⟩ := (AlgChain.signAligned_step_same ..).mp halign
    have htail_mode : tail'.origMode = tail.origMode := funext fun j ↦
      succAbovePred_injective k₀'
        (by simpa [AlgChain.origMode_step_succ] using congrFun hmode ⟨j.1 + 1, by omega⟩)
    have hx_bd : ‖WithLp.toLp 2 (x' - xStar)‖ ≤ ρ₀ * tensorObsNorm δA Ω := by
      have hsub : A + δA - A = δA := add_sub_cancel_left A δA
      simpa [hsub] using hstep2 (A + δA)
        (by rw [hsub]; exact hδA.trans_le (min_le_left _ _)) x' hx' hinner
    let δA₁ := reshapeObsTensor x' - reshapeObsTensor xStar
    have hδA₁_norm : tensorObsNorm δA₁ (reshapeObsSet Ω k₀') = ‖WithLp.toLp 2 (x' - xStar)‖ :=
      tensorObsNorm_reshapeObsTensor_sub x' xStar
    have hδA₁_lt : tensorObsNorm δA₁ (reshapeObsSet Ω k₀') < ε' := calc
      tensorObsNorm δA₁ (reshapeObsSet Ω k₀') ≤ ρ₀ * tensorObsNorm δA Ω := hδA₁_norm ▸ hx_bd
      _ < ρ₀ * (ε' / ρ₀) :=
          mul_lt_mul_of_pos_left (hδA.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hρ₀
      _ = ε' := mul_div_cancel₀ ε' hρ₀.ne'
    have hres_eq : reshapeObsTensor x' = reshapeObsTensor xStar + δA₁ := (add_sub_cancel _ _).symm
    let tail'_cast : AlgChain Q (reshapeObsTensor xStar + δA₁) (reshapeObsSet Ω k₀') :=
      hres_eq ▸ tail'
    have hcast := castAlgChain_props P hres_eq tail'
    obtain ⟨hih_step, hih_fac, hih_out⟩ := hih δA₁ hδA₁_lt tail'_cast
      (hcast.1.trans htail_mode) ((hcast.2.2.1 tail).mpr halign_tail)
    rw [hcast.2.1] at hih_fac hih_out
    have hur_norm : ∀ s, ‖WithLp.toLp 2 (tail'.output s - tail.output s)‖ ≤
        (C₁' * ρ₀) * tensorObsNorm δA Ω := fun s ↦
      (hih_fac s).trans
        (by rw [hδA₁_norm, mul_assoc]; exact mul_le_mul_of_nonneg_left hx_bd hC₁'.le)
    have hfr_norm : frobeniusNorm (outerProd tail'.output - outerProd tail.output) ≤
        (C₂' * ρ₀) * tensorObsNorm δA Ω :=
      hih_out.trans (by rw [hδA₁_norm, mul_assoc]; exact mul_le_mul_of_nonneg_left hx_bd hC₂'.le)
    obtain ⟨hfac, hout⟩ := hstep5 δA tail'.output uk'
      (hδA.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hur_norm hfr_norm huk'
    refine ⟨?_, hfac, hout⟩
    intro ⟨j, hj⟩; cases j with
    | zero =>
      rw [AlgChain.stepNormBounded_step_succ]
      simpa [ρ] using AlgChain.stepNormBounded_zero_of_le tail' tail (hδA₁_norm ▸ hx_bd)
    | succ s =>
      rw [AlgChain.stepNormBounded_step_succ]
      refine ((hcast.2.2.2 tail ⟨s + 1, by omega⟩ _).mp (hih_step ⟨s, by omega⟩)).mono ?_
      change ρ' ⟨s, by omega⟩ * tensorObsNorm δA₁ (reshapeObsSet Ω k₀') ≤
        (ρ' ⟨s, by omega⟩ * ρ₀) * tensorObsNorm δA Ω
      rw [hδA₁_norm, mul_assoc]; exact mul_le_mul_of_nonneg_left hx_bd (hρ' ⟨s, by omega⟩).le

private lemma exists_delta_origMode_eq (R_extra : ModePred)
    (hP_neg : ∀ {r : ℕ} {d : Fin r → ℕ} (B : ((t : Fin r) → Fin (d t)) → ℝ)
      (S : Finset ((t : Fin r) → Fin (d t))) (k : Fin r), P r d (-B) S k ↔ P r d B S k)
    (hP_stab : ∀ {r : ℕ} {d : Fin r → ℕ} {B : ((t : Fin r) → Fin (d t)) → ℝ}
      {S : Finset ((t : Fin r) → Fin (d t))} {k : Fin r}, R_extra r d B S k →
      (∃ μ > 0, ∀ i, i ≠ k →
        singularValueGap (flatSysMatrix B S i) + μ ≤ singularValueGap (flatSysMatrix B S k)) →
      ∃ δ > 0, ∀ B' : ((t : Fin r) → Fin (d t)) → ℝ, tensorObsNorm (B' - B) S < δ →
        ∀ k' : Fin r, P r d B' S k' → k' = k)
    (c : AlgChain P A Ω) (hext : c.AllStepsExtractable) (hgap : c.AllStepsGapSeparated)
    (hextra : c.AllStepsHold R_extra) :
    ∃ δ > 0, ∀ A' : ((t : Fin m) → Fin (n t)) → ℝ, tensorObsNorm (A' - A) Ω < δ →
      ∀ c' : AlgChain P A' Ω, c'.origMode = c.origMode := by
  revert hext hgap hextra
  induction c using AlgChain.induct with
  | @base n A Ω k₀ =>
    intro _ hgap hextra
    rw [AlgChain.allStepsGapSeparated_base] at hgap; rw [AlgChain.allStepsHold_base] at hextra
    obtain ⟨δ₀, hδ₀, hstab₀⟩ := hP_stab hextra hgap
    refine ⟨δ₀, hδ₀, fun A' hA' c' ↦ ?_⟩
    obtain ⟨k₀', hk₀', _, _, _, _, _, _, rfl⟩ := c'.exists_eq_base
    exact funext fun j ↦ by simp [hstab₀ A' hA' k₀' hk₀']
  | @step d n A Ω k₀ _ xStar hxStar tail _ _ ih =>
    intro hext hgap hextra
    rw [AlgChain.allStepsExtractable_step] at hext
    rw [AlgChain.allStepsGapSeparated_step] at hgap
    rw [AlgChain.allStepsHold_step] at hextra
    obtain ⟨δ₀, hδ₀, hstab₀⟩ := hP_stab hextra.1 hgap.1
    have hmin0 := minSingularValue_flatSysMatrix_eq_zero_of_isRankOneExtractable hext.1
    obtain ⟨hx_mem, hx_norm⟩ :=
      (isStep2Vec_iff_mem_extractableSolSubspace_of_minSingularValue_eq_zero hmin0 xStar).mp hxStar
    obtain ⟨δ₁, hδ₁, ρ₀, hρ₀, hstep2⟩ := step2Vec_perturbation hext.1 hx_mem hx_norm
    obtain ⟨ε', hε', hih⟩ := ih hext.2 hgap.2 hextra.2
    set δ := min δ₀ (min δ₁ (ε' / ρ₀))
    refine ⟨δ, by positivity, fun A' hA' c' ↦ ?_⟩
    obtain ⟨k₀', hk₀', x', hx', tail', _, _, rfl⟩ := c'.exists_eq_step
    have hk : k₀' = k₀ := hstab₀ A' (hA'.trans_le (min_le_left _ _)) k₀' hk₀'; subst hk
    have htail_eq : tail'.origMode = tail.origMode := by
      rcases le_or_gt 0 ⟪WithLp.toLp 2 xStar, WithLp.toLp 2 x'⟫_ℝ with hpos | hneg
      · have hx_bd := hstep2 A' (hA'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
          x' hx' hpos
        have hlt : tensorObsNorm (reshapeObsTensor x' - reshapeObsTensor xStar)
            (reshapeObsSet Ω k₀') < ε' := calc
          _ = ‖WithLp.toLp 2 (x' - xStar)‖ := tensorObsNorm_reshapeObsTensor_sub x' xStar
          _ ≤ ρ₀ * tensorObsNorm (A' - A) Ω := hx_bd
          _ < ρ₀ * (ε' / ρ₀) := mul_lt_mul_of_pos_left
              (hA'.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hρ₀
          _ = ε' := mul_div_cancel₀ ε' hρ₀.ne'
        exact hih (reshapeObsTensor x') hlt tail'
      · have hpos' : 0 ≤ ⟪WithLp.toLp 2 xStar, WithLp.toLp 2 (-x')⟫_ℝ := by
          change 0 ≤ ⟪WithLp.toLp 2 xStar, -WithLp.toLp 2 x'⟫_ℝ; rw [inner_neg_right]; linarith
        have hx_bd := hstep2 A' (hA'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
          (-x') hx'.neg hpos'
        have hlt : tensorObsNorm (reshapeObsTensor (-x') - reshapeObsTensor xStar)
            (reshapeObsSet Ω k₀') < ε' := calc
          _ = ‖WithLp.toLp 2 (-x' - xStar)‖ := tensorObsNorm_reshapeObsTensor_sub (-x') xStar
          _ ≤ ρ₀ * tensorObsNorm (A' - A) Ω := hx_bd
          _ < ρ₀ * (ε' / ρ₀) := mul_lt_mul_of_pos_left
              (hA'.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hρ₀
          _ = ε' := mul_div_cancel₀ ε' hρ₀.ne'
        have hres_neg : -reshapeObsTensor x' = reshapeObsTensor (-x') := by
          simpa using (reshapeObsTensor_smul (-1 : ℝ) x').symm
        obtain ⟨c_neg, hc_neg_mode, _⟩ := exists_negChain hP_neg tail'
        let tail₁ : AlgChain P (reshapeObsTensor (-x')) (reshapeObsSet Ω k₀') := hres_neg ▸ c_neg
        have hm₁ : tail₁.origMode = tail'.origMode :=
          (castAlgChain_props P hres_neg c_neg).1.trans hc_neg_mode
        exact hm₁.symm.trans (hih (reshapeObsTensor (-x')) hlt tail₁)
    refine funext fun ⟨s, hs⟩ ↦ ?_
    cases s with
    | zero => rw [AlgChain.origMode_step_zero, AlgChain.origMode_step_zero]
    | succ s =>
      rw [AlgChain.origMode_step_succ _ _ _ _ _ _ _ ⟨s, by omega⟩,
        AlgChain.origMode_step_succ _ _ _ _ _ _ _ ⟨s, by omega⟩, htail_eq]

/-- **Repaired Theorem 5.1 for unmodified Algorithm 4.1 on sparse / acyclic flattenings**:
sufficiently small perturbations preserve `c'.origMode = c.origMode` and satisfy full outer-product
Lipschitz stability for **every** `c' : RecursiveChain (A + δA) Ω` (including `algRecursive`), while
sign-aligned chains exist and satisfy intermediate-tensor and mode-factor Lipschitz bounds. -/
theorem thm_tensor_perturb_tree (hfull : ∀ t : Fin m, IsModeFull Ω t)
    (hA : ∀ idx ∈ Ω, A idx ≠ 0) (hdet : IsRankOneDeterminable A Ω)
    (c : RecursiveChain A Ω) (hcomp : IsTensorRankOneCompletion A Ω c.output)
    (hext : c.AllStepsExtractable) (hsparse : c.AllStepsSparse)
    (hgap : c.AllStepsGapSeparated) :
    ∃ ε > 0, ∃ ρ : Fin (m - 1) → ℝ, (∀ j, 0 < ρ j) ∧
      ∃ C₁ > 0, ∃ C₂ > 0,
        ∀ δA : ((t : Fin m) → Fin (n t)) → ℝ, tensorObsNorm δA Ω < ε →
          (∀ c' : RecursiveChain (A + δA) Ω,
            c'.origMode = c.origMode ∧
              frobeniusNorm (outerProd c'.output - outerProd c.output) ≤
                C₂ * tensorObsNorm δA Ω) ∧
          frobeniusNorm
              (outerProd (algRecursive hdet.two_le_and_nonempty.1 (A + δA) Ω
                hdet.two_le_and_nonempty.2) - outerProd c.output) ≤
            C₂ * tensorObsNorm δA Ω ∧
          (∃ c' : RecursiveChain (A + δA) Ω, c'.SignAligned c) ∧
          (∀ c' : RecursiveChain (A + δA) Ω, c'.SignAligned c →
            (∀ j : Fin (m - 1),
              c'.StepNormBounded c ⟨j.1 + 1, by omega⟩ (ρ j * tensorObsNorm δA Ω)) ∧
            (∀ t : Fin m,
              ‖WithLp.toLp 2 (c'.output t - c.output t)‖ ≤ C₁ * tensorObsNorm δA Ω) ∧
            frobeniusNorm (outerProd c'.output - outerProd c.output) ≤
              C₂ * tensorObsNorm δA Ω) := by
  obtain ⟨δ_m, hδ_m, hmode_eq⟩ := exists_delta_origMode_eq
    (fun _ _ _ S k ↦ (flatObs S k).card <
      (obsRows (flatObs S k)).card + (obsCols (flatObs S k)).card)
    (fun _ _ _ ↦ isStep1Mode_neg_iff)
    (fun hcard ⟨μ, hμ, hμ_le⟩ ↦ by
      obtain ⟨δ, hδ, h⟩ := exists_delta_isStep1Mode_eq_of_minSingularValue_eq_zero
        (fun i hi ↦ by linarith [hμ_le i hi])
      exact ⟨δ, hδ, fun B' hB' ↦ h B'
        (by rw [flatSysMatrix_def]
            exact minSingularValue_extractableSysMatrix_eq_zero_of_card_lt _ hcard) hB'⟩)
    c hext hgap hsparse
  obtain ⟨ε₀, hε₀, ρ, hρ, C₁, hC₁, C₂, hC₂, hcore⟩ :=
    thm_tensor_perturb_of_origMode_eq (Q := fun _ _ ↦ IsStep1Mode) hfull hA c hcomp hext
  refine ⟨min δ_m ε₀, lt_min hδ_m hε₀, ρ, hρ, C₁, hC₁, C₂, hC₂, fun δA hδA ↦ ?_⟩
  have hm_all : ∀ c' : RecursiveChain (A + δA) Ω, c'.origMode = c.origMode := fun c' ↦
    hmode_eq (A + δA) (by rw [add_sub_cancel_left]; exact hδA.trans_le (min_le_left _ _)) c'
  have hout_all : ∀ c' : RecursiveChain (A + δA) Ω,
      frobeniusNorm (outerProd c'.output - outerProd c.output) ≤ C₂ * tensorObsNorm δA Ω := by
    intro c'
    obtain ⟨c'', hc''_m, hc''_al, hc''_out⟩ := exists_signAligned_chain_same_outerProd
      (fun _ _ _ ↦ isStep1Mode_neg_iff) c' c (hm_all c')
    rw [← hc''_out]
    exact (hcore δA (hδA.trans_le (min_le_right _ _)) c'' (hc''_m.trans (hm_all c')) hc''_al).2.2
  let c₀ := algRecursiveChain hdet.two_le_and_nonempty.1 (A + δA) Ω hdet.two_le_and_nonempty.2
  obtain ⟨c_al, _, hc_al, _⟩ := exists_signAligned_chain_same_outerProd
    (fun _ _ _ ↦ isStep1Mode_neg_iff) c₀ c (hm_all c₀)
  exact ⟨fun c' ↦ ⟨hm_all c', hout_all c'⟩, by rw [algRecursive_def]; exact hout_all c₀,
    ⟨c_al, hc_al⟩, fun c' hal ↦ hcore δA (hδA.trans_le (min_le_right _ _)) c' (hm_all c') hal⟩

/-- **Repaired Theorem 5.1 for gap-first mode selection (`GapRecursiveChain`) on general
observation graphs**: without any acyclicity or sparsity restriction on `Ω`, sufficiently small
perturbations preserve `c'.origMode = c.origMode` and satisfy full Lipschitz stability. -/
theorem thm_tensor_perturb_gap (hfull : ∀ t : Fin m, IsModeFull Ω t)
    (hA : ∀ idx ∈ Ω, A idx ≠ 0) (hdet : IsRankOneDeterminable A Ω)
    (c : GapRecursiveChain A Ω) (hcomp : IsTensorRankOneCompletion A Ω c.output)
    (hext : c.AllStepsExtractable) (hgap : c.AllStepsGapSeparated) :
    ∃ ε > 0, ∃ ρ : Fin (m - 1) → ℝ, (∀ j, 0 < ρ j) ∧
      ∃ C₁ > 0, ∃ C₂ > 0,
        ∀ δA : ((t : Fin m) → Fin (n t)) → ℝ, tensorObsNorm δA Ω < ε →
          (∀ c' : GapRecursiveChain (A + δA) Ω,
            c'.origMode = c.origMode ∧
              frobeniusNorm (outerProd c'.output - outerProd c.output) ≤
                C₂ * tensorObsNorm δA Ω) ∧
          frobeniusNorm
              (outerProd (gapAlgRecursive hdet.two_le_and_nonempty.1 (A + δA) Ω
                hdet.two_le_and_nonempty.2) - outerProd c.output) ≤
            C₂ * tensorObsNorm δA Ω ∧
          (∃ c' : GapRecursiveChain (A + δA) Ω, c'.SignAligned c) ∧
          (∀ c' : GapRecursiveChain (A + δA) Ω, c'.SignAligned c →
            (∀ j : Fin (m - 1),
              c'.StepNormBounded c ⟨j.1 + 1, by omega⟩ (ρ j * tensorObsNorm δA Ω)) ∧
            (∀ t : Fin m,
              ‖WithLp.toLp 2 (c'.output t - c.output t)‖ ≤ C₁ * tensorObsNorm δA Ω) ∧
            frobeniusNorm (outerProd c'.output - outerProd c.output) ≤
              C₂ * tensorObsNorm δA Ω) := by
  have htrue : c.AllStepsHold (fun _ _ _ _ _ ↦ True) :=
    (AlgChain.allStepsHold_iff_forall _ c).mpr fun _ ↦ trivial
  obtain ⟨δ_m, hδ_m, hmode_eq⟩ := exists_delta_origMode_eq (fun _ _ _ _ _ ↦ True)
    (fun _ _ _ ↦ isStep1GapMode_neg_iff)
    (fun _ ⟨μ, hμ, hμ_le⟩ ↦ exists_delta_isStep1GapMode_eq (fun i hi ↦ by linarith [hμ_le i hi]))
    c hext hgap htrue
  obtain ⟨ε₀, hε₀, ρ, hρ, C₁, hC₁, C₂, hC₂, hcore⟩ :=
    thm_tensor_perturb_of_origMode_eq (Q := fun _ _ ↦ IsStep1GapMode) hfull hA c hcomp hext
  refine ⟨min δ_m ε₀, lt_min hδ_m hε₀, ρ, hρ, C₁, hC₁, C₂, hC₂, fun δA hδA ↦ ?_⟩
  have hm_all : ∀ c' : GapRecursiveChain (A + δA) Ω, c'.origMode = c.origMode := fun c' ↦
    hmode_eq (A + δA) (by rw [add_sub_cancel_left]; exact hδA.trans_le (min_le_left _ _)) c'
  have hout_all : ∀ c' : GapRecursiveChain (A + δA) Ω,
      frobeniusNorm (outerProd c'.output - outerProd c.output) ≤ C₂ * tensorObsNorm δA Ω := by
    intro c'
    obtain ⟨c'', hc''_m, hc''_al, hc''_out⟩ := exists_signAligned_chain_same_outerProd
      (fun _ _ _ ↦ isStep1GapMode_neg_iff) c' c (hm_all c')
    rw [← hc''_out]
    exact (hcore δA (hδA.trans_le (min_le_right _ _)) c'' (hc''_m.trans (hm_all c')) hc''_al).2.2
  let c₀ := gapAlgRecursiveChain hdet.two_le_and_nonempty.1 (A + δA) Ω hdet.two_le_and_nonempty.2
  obtain ⟨c_al, _, hc_al, _⟩ := exists_signAligned_chain_same_outerProd
    (fun _ _ _ ↦ isStep1GapMode_neg_iff) c₀ c (hm_all c₀)
  exact ⟨fun c' ↦ ⟨hm_all c', hout_all c'⟩, by rw [gapAlgRecursive_def]; exact hout_all c₀,
    ⟨c_al, hc_al⟩, fun c' hal ↦ hcore δA (hδA.trans_le (min_le_right _ _)) c' (hm_all c') hal⟩

end PerturbationTheorems

end Papers.arxiv_2604_23104
