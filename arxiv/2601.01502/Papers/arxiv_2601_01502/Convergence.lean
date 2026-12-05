module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milind Nakul, Tianjiao Li, Ashwin
   Pananjady, "Multiscale replay: A robust algorithm for stochastic variational inequalities
   with a Markovian buffer", arXiv:2601.01502, https://arxiv.org/abs/2601.01502. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01502.Defs
public import Papers.arxiv_2601_01502.ProbTools

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Multiscale Experience Replay: Pointwise Decomposition and Telescoping Weights

This module formalizes the pointwise delay decomposition (`claim_inner_prod`,
`claim_inner_prod_tight`), the one-step expected squared error recursion
(`one_step_pointwise_bound`), filtration measurability and square-integrability of iterates, and the
exponential weights and telescoping coefficient bounds (`merExpWeight`, `merCoeffA`, `merCoeffG`,
`merCoeffH`, `merCoeffG_succ_le_merCoeffA`) used in Nakul, Li, and Pananjady, *"Multiscale replay: A
robust algorithm for stochastic variational inequalities with a Markovian buffer"*
(`arXiv:2601.01502`).

## Main declarations

- **Projection regularity and schedule operators**: `continuous_nearestPointProj_hilbert`,
  `scheduledEpochIterate`, `scheduledEpochIterate_static_eq_merIterate`.
- **Delayed inner-product decompositions**: `claim_inner_prod`, `claim_inner_prod_tight`.
- **One-step and telescoping recursion**: `one_step_pointwise_bound`, `merExpWeight`,
  `merCoeffA`, `merCoeffG`, `merCoeffH`, `merExpWeight_ceil_le`, `merExpWeight_ceil_succ_le`,
  `merCoeffG_succ_le_merCoeffA`.

## Source correspondence

- `\label{claim:inner_prod}`: `claim_inner_prod`, `claim_inner_prod_tight`.
- `\label{sec:pf_prop1}` (one-step decomposition and weight bounds): `one_step_pointwise_bound`,
  `merExpWeight`, `merCoeffA`, `merCoeffG`, `merCoeffH`, `merCoeffG_succ_le_merCoeffA`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped InnerProductSpace MeasureTheory Topology ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2601_01502

/-! ### Projection Regularity, Extension Operators, and Elementary Bounds -/

section Helpers

private lemma neg_norm_mul_norm_le_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) :
    -‖u‖ * ‖v‖ ≤ inner ℝ u v := by
  have h := real_inner_le_norm (-u) v
  rw [inner_neg_left, norm_neg] at h
  linarith

private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have hpos : (0 : ℝ) < 1 - x := by linarith
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [Real.exp_neg] at h1
  simpa only [inv_inv] using inv_anti₀ hpos h1

/-- Continuity of `Metric.nearestPointProj X` on any Hilbert space for a nonempty closed convex
set `X`. -/
theorem continuous_nearestPointProj_hilbert {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E} (hX_ne : X.Nonempty)
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) :
    Continuous (Metric.nearestPointProj X) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε, hε, fun v hvu ↦ ?_⟩
  rw [dist_eq_norm] at hvu ⊢
  exact (viProjStep_nonexpansive hX_ne hX_closed hX_conv v u).trans_lt hvu

/-- Borel measurability of `Metric.nearestPointProj X` on any measurable Hilbert space for a
nonempty closed convex set `X`. -/
theorem measurable_nearestPointProj_hilbert {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : Set E} (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) :
    Measurable (Metric.nearestPointProj X) :=
  (continuous_nearestPointProj_hilbert hX_ne hX_closed hX_conv).measurable

/-- Projection-extended deterministic operator `x ↦ F (nearestPointProj X x)` agreeing with `F`
on `X`. -/
def projExtendOp {E : Type*} [NormedAddCommGroup E] (X : Set E) (F : E → E) (x : E) : E :=
  F (Metric.nearestPointProj X x)

/-- Projection-extended stochastic operator `(x, ξ) ↦ Ftilde (nearestPointProj X x) ξ` agreeing
with `Ftilde` on `X × Ξ`. -/
def projExtendStochOp {E Ξ : Type*} [NormedAddCommGroup E] (X : Set E)
    (Ftilde : E → Ξ → E) (x : E) (ξ : Ξ) : E :=
  Ftilde (Metric.nearestPointProj X x) ξ

@[simp]
theorem projExtendOp_of_mem {E : Type*} [NormedAddCommGroup E] {X : Set E} {F : E → E}
    {x : E} (hx : x ∈ X) :
    projExtendOp X F x = F x := by
  rw [projExtendOp, Metric.nearestPointProj_of_mem hx]

@[simp]
theorem projExtendStochOp_of_mem {E Ξ : Type*} [NormedAddCommGroup E] {X : Set E}
    {Ftilde : E → Ξ → E} {x : E} (hx : x ∈ X) (ξ : Ξ) :
    projExtendStochOp X Ftilde x ξ = Ftilde x ξ := by
  rw [projExtendStochOp, Metric.nearestPointProj_of_mem hx]

private lemma nearestPointProj_mem_set {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E} (hX_ne : X.Nonempty)
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (x : E) :
    Metric.nearestPointProj X x ∈ X := by
  have hmem := viProjStep_mem hX_ne hX_closed hX_conv 0 x 0
  rwa [viProjStep_def, zero_smul, sub_zero] at hmem

private lemma projExtendOp_lipschitz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E} (hX_ne : X.Nonempty)
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) {F : E → E} {L : ℝ}
    (hL : 0 ≤ L) (hF : IsLipschitzOnSet X F L) (x₁ x₂ : E) :
    ‖projExtendOp X F x₁ - projExtendOp X F x₂‖ ≤ L * ‖x₁ - x₂‖ :=
  (hF _ (nearestPointProj_mem_set hX_ne hX_closed hX_conv x₁) _
    (nearestPointProj_mem_set hX_ne hX_closed hX_conv x₂)).trans
    (mul_le_mul_of_nonneg_left (viProjStep_nonexpansive hX_ne hX_closed hX_conv x₁ x₂) hL)

/-- Telescoping triangle inequality `‖u b - u a‖ ≤ ∑ t' ∈ Finset.Ico a b, ‖u (t' + 1) - u t'‖`
for any `a ≤ b`. -/
theorem norm_sub_le_sum_Ico {V : Type*} [SeminormedAddCommGroup V] (u : ℕ → V)
    {a b : ℕ} (hab : a ≤ b) :
    ‖u b - u a‖ ≤ ∑ t' ∈ Finset.Ico a b, ‖u (t' + 1) - u t'‖ := by
  induction b with
  | zero =>
      obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
      simp
  | succ m ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have ham : a ≤ m := Nat.lt_succ_iff.mp hlt
        have hIco : Finset.Ico a (m + 1) = insert m (Finset.Ico a m) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (fun hm ↦ by simp only [Finset.mem_Ico] at hm; omega)]
        exact (norm_sub_le_norm_sub_add_norm_sub (u (m + 1)) (u m) (u a)).trans
          (add_le_add_right (ih ham) ‖u (m + 1) - u m‖ |> fun h ↦ by linarith)

/-- One-indexed projected stochastic approximation trajectory driven by an arbitrary 1-indexed
sample schedule `s : ℕ → ℕ`. -/
def scheduledEpochIterate {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Set E) (Ftilde : E → Ξ → E) (η : ℝ) (xInit : E) (ξ : ℕ → Ξ) (s : ℕ → ℕ)
    (t : ℕ) : E :=
  saEpochIterates X Ftilde η xInit (fun m ↦ ξ (s (m + 1))) (t - 1)

@[simp]
theorem scheduledEpochIterate_one {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : Set E) (Ftilde : E → Ξ → E) (η : ℝ) (xInit : E)
    (ξ : ℕ → Ξ) (s : ℕ → ℕ) :
    scheduledEpochIterate X Ftilde η xInit ξ s 1 = xInit :=
  rfl

theorem scheduledEpochIterate_succ {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : Set E) (Ftilde : E → Ξ → E) (η : ℝ) (xInit : E)
    (ξ : ℕ → Ξ) (s : ℕ → ℕ) {t : ℕ} (ht : 1 ≤ t) :
    scheduledEpochIterate X Ftilde η xInit ξ s (t + 1) =
      viProjStep X η (scheduledEpochIterate X Ftilde η xInit ξ s t)
        (Ftilde (scheduledEpochIterate X Ftilde η xInit ξ s t) (ξ (s t))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rfl

theorem scheduledEpochIterate_mem {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E} (hX_closed : IsClosed X)
    (hX_conv : Convex ℝ X) (Ftilde : E → Ξ → E) (η : ℝ) {xInit : E} (hxInit : xInit ∈ X)
    (ξ : ℕ → Ξ) (s : ℕ → ℕ) (t : ℕ) :
    scheduledEpochIterate X Ftilde η xInit ξ s t ∈ X :=
  saEpochIterates_mem hX_closed hX_conv Ftilde η hxInit _ (t - 1)

theorem scheduledEpochIterate_static_eq_merIterate {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : Set E) (Ftilde : E → Ξ → E) (B : ℕ) (η : ℕ → ℝ)
    (xInit : ℕ → E) (ξ : ℕ → Ξ) (k t : ℕ) :
    scheduledEpochIterate X Ftilde (η k) (xInit k) ξ (fun m ↦ m * replayGap B k) t =
      merIterate X Ftilde B η xInit ξ k t :=
  rfl

end Helpers

/-! ### Inner-Product Delay Decomposition Claims -/

section InnerProductClaims

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma inner_prod_decomp_core {X : Set E} {F : E → E} {Ftilde : E → Ξ → E}
    {L L1Tilde : ℝ} (hL : 0 ≤ L) (hL1 : 0 ≤ L1Tilde) (hF : IsLipschitzOnSet X F L)
    (hFtilde : IsStochasticLipschitz1 Ftilde L1Tilde)
    (sample : ℕ → Ξ) (xSeq : ℕ → E) (hxSeq : ∀ t', xSeq t' ∈ X) (x : E) (t κ : ℕ) :
    let Lbar := combinedLipschitz L L1Tilde;
    0 ≤ Lbar ∧
    -‖Ftilde (xSeq t) (sample t) - F (xSeq t)‖ * ‖xSeq (t + 1) - xSeq t‖ +
      inner ℝ (Ftilde (xSeq (t - κ)) (sample t) - F (xSeq (t - κ))) (xSeq (t - κ) - x) -
      (‖Ftilde (xSeq t) (sample t) - F (xSeq t)‖ + Lbar * ‖xSeq (t - κ) - x‖) *
        ‖xSeq t - xSeq (t - κ)‖ ≤
    inner ℝ (Ftilde (xSeq t) (sample t) - F (xSeq t)) (xSeq (t + 1) - x) := by
  refine ⟨combinedLipschitz_nonneg hL hL1, ?_⟩
  set g := Ftilde (xSeq t) (sample t)
  set f := F (xSeq t)
  set gp := Ftilde (xSeq (t - κ)) (sample t)
  set fp := F (xSeq (t - κ))
  have hsplit : inner ℝ (g - f) (xSeq (t + 1) - x) =
      inner ℝ (g - f) (xSeq (t + 1) - xSeq (t - κ)) +
        inner ℝ (g - gp) (xSeq (t - κ) - x) +
        inner ℝ (gp - fp) (xSeq (t - κ) - x) +
        inner ℝ (fp - f) (xSeq (t - κ) - x) := by
    have h1 : xSeq (t + 1) - x =
        (xSeq (t + 1) - xSeq (t - κ)) + (xSeq (t - κ) - x) := by abel
    have h2 : g - f = (g - gp) + (gp - fp) + (fp - f) := by abel
    rw [h1, inner_add_right, h2, inner_add_left, inner_add_left, inner_add_left, inner_add_left]
    ring
  have hb1 : -‖g - f‖ * (‖xSeq (t + 1) - xSeq t‖ + ‖xSeq t - xSeq (t - κ)‖) ≤
      inner ℝ (g - f) (xSeq (t + 1) - xSeq (t - κ)) := by
    have hcs := neg_norm_mul_norm_le_inner (g - f) (xSeq (t + 1) - xSeq (t - κ))
    have htri := norm_sub_le_norm_sub_add_norm_sub (xSeq (t + 1)) (xSeq t) (xSeq (t - κ))
    have hmul := mul_le_mul_of_nonneg_left htri (norm_nonneg (g - f))
    linarith
  have hb2 : -L1Tilde * ‖xSeq (t - κ) - x‖ * ‖xSeq t - xSeq (t - κ)‖ ≤
      inner ℝ (g - gp) (xSeq (t - κ) - x) := by
    have hcs := neg_norm_mul_norm_le_inner (g - gp) (xSeq (t - κ) - x)
    have hmul := mul_le_mul_of_nonneg_right (hFtilde (xSeq t) (xSeq (t - κ)) (sample t))
      (norm_nonneg (xSeq (t - κ) - x))
    linarith
  have hb3 : -L * ‖xSeq (t - κ) - x‖ * ‖xSeq t - xSeq (t - κ)‖ ≤
      inner ℝ (fp - f) (xSeq (t - κ) - x) := by
    have hcs := neg_norm_mul_norm_le_inner (fp - f) (xSeq (t - κ) - x)
    have hlip : ‖fp - f‖ ≤ L * ‖xSeq t - xSeq (t - κ)‖ := by
      rw [norm_sub_rev (xSeq t) (xSeq (t - κ))]
      exact hF (xSeq (t - κ)) (hxSeq (t - κ)) (xSeq t) (hxSeq t)
    have hmul := mul_le_mul_of_nonneg_right hlip (norm_nonneg (xSeq (t - κ) - x))
    linarith
  have hcomb : combinedLipschitz L L1Tilde * ‖xSeq (t - κ) - x‖ * ‖xSeq t - xSeq (t - κ)‖ =
      L * ‖xSeq (t - κ) - x‖ * ‖xSeq t - xSeq (t - κ)‖ +
        L1Tilde * ‖xSeq (t - κ) - x‖ * ‖xSeq t - xSeq (t - κ)‖ := by
    rw [combinedLipschitz_def]; ring
  linarith

private lemma sum_Ico_step_norm_le {X : Set E} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {Ftilde : E → Ξ → E} {L L1Tilde : ℝ} (hL : 0 ≤ L) (_hL1 : 0 ≤ L1Tilde)
    (hFtilde : IsStochasticLipschitz1 Ftilde L1Tilde) {η : ℝ} (hη : 0 ≤ η)
    (sample : ℕ → Ξ) (xSeq : ℕ → E)
    (hstep : ∀ t', 1 ≤ t' → xSeq (t' + 1) = viProjStep X η (xSeq t') (Ftilde (xSeq t') (sample t')))
    (hxSeq : ∀ t', xSeq t' ∈ X) (x : E) {t κ : ℕ} (ht : 1 ≤ t) (hκ : κ ≤ t - 1) :
    ‖xSeq t - xSeq (t - κ)‖ ≤
      ∑ t' ∈ Finset.Ico (t - κ) t,
        η * (combinedLipschitz L L1Tilde * ‖xSeq t' - x‖ + ‖Ftilde x (sample t')‖) := by
  refine (norm_sub_le_sum_Ico xSeq (Nat.sub_le t κ)).trans (Finset.sum_le_sum fun t' ht' ↦ ?_)
  rw [Finset.mem_Ico] at ht'
  rw [hstep t' (by omega)]
  have hc := contraction_lemma_tight hX_closed hX_conv hη (hxSeq t') (Ftilde (xSeq t') (sample t'))
  have hsplit : Ftilde (xSeq t') (sample t') =
      (Ftilde (xSeq t') (sample t') - Ftilde x (sample t')) + Ftilde x (sample t') := by abel
  have hnorm : ‖Ftilde (xSeq t') (sample t')‖ ≤
      combinedLipschitz L L1Tilde * ‖xSeq t' - x‖ + ‖Ftilde x (sample t')‖ := by
    have h1 : ‖Ftilde (xSeq t') (sample t')‖ ≤
        ‖Ftilde (xSeq t') (sample t') - Ftilde x (sample t')‖ + ‖Ftilde x (sample t')‖ := by
      nth_rw 1 [hsplit]; exact norm_add_le _ _
    have h2 := hFtilde (xSeq t') x (sample t')
    have h3 : L1Tilde * ‖xSeq t' - x‖ ≤ combinedLipschitz L L1Tilde * ‖xSeq t' - x‖ :=
      mul_le_mul_of_nonneg_right (by rw [combinedLipschitz_def]; linarith) (norm_nonneg _)
    linarith
  exact hc.trans (mul_le_mul_of_nonneg_left hnorm hη)

/-- Inner-product delay decomposition bound for projected stochastic approximation
iterates `x_{t+1} = viProjStep X η x_t (Ftilde x_t (sample t))`. -/
theorem claim_inner_prod {X : Set E} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {F : E → E} {Ftilde : E → Ξ → E} {L L1Tilde : ℝ} (hL : 0 ≤ L) (hL1 : 0 ≤ L1Tilde)
    (hF : IsLipschitzOnSet X F L) (hFtilde : IsStochasticLipschitz1 Ftilde L1Tilde)
    {η : ℝ} (hη : 0 ≤ η) (sample : ℕ → Ξ) (xSeq : ℕ → E)
    (hstep : ∀ t', xSeq (t' + 1) = viProjStep X η (xSeq t') (Ftilde (xSeq t') (sample t')))
    (hxSeq : ∀ t', xSeq t' ∈ X) {x : E} (_hx : x ∈ X) {t κ : ℕ} (_hκ : κ ≤ t) :
    let Lbar := combinedLipschitz L L1Tilde;
    -‖Ftilde (xSeq t) (sample t) - F (xSeq t)‖ * ‖xSeq (t + 1) - xSeq t‖ +
      inner ℝ (Ftilde (xSeq (t - κ)) (sample t) - F (xSeq (t - κ))) (xSeq (t - κ) - x) -
      ∑ t' ∈ Finset.Ico (t - κ) t,
        η * (2 * Lbar ^ 2 * ‖xSeq t' - x‖ ^ 2 + 2 * ‖Ftilde x (sample t')‖ ^ 2 +
          2 * Lbar ^ 2 * ‖xSeq (t - κ) - x‖ ^ 2 +
          2 * ‖Ftilde (xSeq t) (sample t) - F (xSeq t)‖ ^ 2) ≤
    inner ℝ (Ftilde (xSeq t) (sample t) - F (xSeq t)) (xSeq (t + 1) - x) := by
  dsimp only
  set Lbar := combinedLipschitz L L1Tilde
  set e := ‖Ftilde (xSeq t) (sample t) - F (xSeq t)‖
  set b := ‖xSeq (t - κ) - x‖
  obtain ⟨hLbar_nn, hcore⟩ := inner_prod_decomp_core hL hL1 hF hFtilde sample xSeq hxSeq x t κ
  have hdiff_le : ‖xSeq t - xSeq (t - κ)‖ ≤
      ∑ t' ∈ Finset.Ico (t - κ) t, η * (Lbar * ‖xSeq t' - x‖ + ‖Ftilde x (sample t')‖) := by
    refine (norm_sub_le_sum_Ico xSeq (Nat.sub_le t κ)).trans (Finset.sum_le_sum fun t' _ ↦ ?_)
    rw [hstep t']
    have hc :=
      contraction_lemma_tight hX_closed hX_conv hη (hxSeq t') (Ftilde (xSeq t') (sample t'))
    have hsplit : Ftilde (xSeq t') (sample t') =
        (Ftilde (xSeq t') (sample t') - Ftilde x (sample t')) + Ftilde x (sample t') := by abel
    have hnorm : ‖Ftilde (xSeq t') (sample t')‖ ≤
        Lbar * ‖xSeq t' - x‖ + ‖Ftilde x (sample t')‖ := by
      have h1 : ‖Ftilde (xSeq t') (sample t')‖ ≤
          ‖Ftilde (xSeq t') (sample t') - Ftilde x (sample t')‖ + ‖Ftilde x (sample t')‖ := by
        nth_rw 1 [hsplit]; exact norm_add_le _ _
      have h2 := hFtilde (xSeq t') x (sample t')
      have hcomb : Lbar = L + L1Tilde := combinedLipschitz_def L L1Tilde
      have h3 : L1Tilde * ‖xSeq t' - x‖ ≤ Lbar * ‖xSeq t' - x‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      linarith
    exact hc.trans (mul_le_mul_of_nonneg_left hnorm hη)
  have hnonneg : 0 ≤ e + Lbar * b :=
    add_nonneg (norm_nonneg _) (mul_nonneg hLbar_nn (norm_nonneg _))
  have hprod : (e + Lbar * b) * ‖xSeq t - xSeq (t - κ)‖ ≤
      ∑ t' ∈ Finset.Ico (t - κ) t,
        η * (2 * Lbar ^ 2 * ‖xSeq t' - x‖ ^ 2 + 2 * ‖Ftilde x (sample t')‖ ^ 2 +
          2 * Lbar ^ 2 * b ^ 2 + 2 * e ^ 2) := by
    calc (e + Lbar * b) * ‖xSeq t - xSeq (t - κ)‖
        ≤ (e + Lbar * b) * ∑ t' ∈ Finset.Ico (t - κ) t,
            η * (Lbar * ‖xSeq t' - x‖ + ‖Ftilde x (sample t')‖) :=
          mul_le_mul_of_nonneg_left hdiff_le hnonneg
      _ = ∑ t' ∈ Finset.Ico (t - κ) t,
            η * ((e + Lbar * b) * (Lbar * ‖xSeq t' - x‖ + ‖Ftilde x (sample t')‖)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t' _ ↦ ?_; ring
      _ ≤ ∑ t' ∈ Finset.Ico (t - κ) t,
            η * (2 * Lbar ^ 2 * ‖xSeq t' - x‖ ^ 2 + 2 * ‖Ftilde x (sample t')‖ ^ 2 +
              2 * Lbar ^ 2 * b ^ 2 + 2 * e ^ 2) := by
          refine Finset.sum_le_sum fun t' _ ↦ mul_le_mul_of_nonneg_left ?_ hη
          nlinarith [sq_nonneg (e - Lbar * ‖xSeq t' - x‖), sq_nonneg (e - ‖Ftilde x (sample t')‖),
            sq_nonneg (Lbar * ‖xSeq t' - x‖ - Lbar * b),
            sq_nonneg (‖Ftilde x (sample t')‖ - Lbar * b)]
  linarith

/-- Tight inner-product delay decomposition bound using `contraction_lemma_tight` (`‖x_{t+1} - x_t‖
≤ η * ‖g_t‖`) and balanced Young weights. -/
theorem claim_inner_prod_tight {X : Set E} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {F : E → E} {Ftilde : E → Ξ → E} {L L1Tilde : ℝ} (hL : 0 ≤ L) (hL1 : 0 ≤ L1Tilde)
    (hF : IsLipschitzOnSet X F L) (hFtilde : IsStochasticLipschitz1 Ftilde L1Tilde)
    {η : ℝ} (hη : 0 ≤ η) (sample : ℕ → Ξ) (xSeq : ℕ → E)
    (hstep : ∀ t', 1 ≤ t' → xSeq (t' + 1) = viProjStep X η (xSeq t') (Ftilde (xSeq t') (sample t')))
    (hxSeq : ∀ t', xSeq t' ∈ X) {x : E} (_hx : x ∈ X) {t κ : ℕ} (ht : 1 ≤ t) (hκ : κ ≤ t - 1) :
    let Lbar := combinedLipschitz L L1Tilde;
    -‖Ftilde (xSeq t) (sample t) - F (xSeq t)‖ * ‖xSeq (t + 1) - xSeq t‖ +
      inner ℝ (Ftilde (xSeq (t - κ)) (sample t) - F (xSeq (t - κ))) (xSeq (t - κ) - x) -
      ∑ t' ∈ Finset.Ico (t - κ) t,
        η * ((1 / 2 : ℝ) * ‖Ftilde (xSeq t) (sample t) - F (xSeq t)‖ ^ 2 +
          (3 / 2 : ℝ) * Lbar ^ 2 * ‖xSeq t' - x‖ ^ 2 +
          Lbar ^ 2 * ‖xSeq (t - κ) - x‖ ^ 2 +
          (3 / 2 : ℝ) * ‖Ftilde x (sample t')‖ ^ 2) ≤
    inner ℝ (Ftilde (xSeq t) (sample t) - F (xSeq t)) (xSeq (t + 1) - x) := by
  dsimp only
  set Lbar := combinedLipschitz L L1Tilde
  set e := ‖Ftilde (xSeq t) (sample t) - F (xSeq t)‖
  set b := ‖xSeq (t - κ) - x‖
  obtain ⟨hLbar_nn, hcore⟩ := inner_prod_decomp_core hL hL1 hF hFtilde sample xSeq hxSeq x t κ
  have hdiff_le :=
    sum_Ico_step_norm_le hX_closed hX_conv hL hL1 hFtilde hη sample xSeq hstep hxSeq x ht hκ
  have hnonneg : 0 ≤ e + Lbar * b :=
    add_nonneg (norm_nonneg _) (mul_nonneg hLbar_nn (norm_nonneg _))
  have hprod : (e + Lbar * b) * ‖xSeq t - xSeq (t - κ)‖ ≤
      ∑ t' ∈ Finset.Ico (t - κ) t,
        η * ((1 / 2 : ℝ) * e ^ 2 + (3 / 2 : ℝ) * Lbar ^ 2 * ‖xSeq t' - x‖ ^ 2 +
          Lbar ^ 2 * b ^ 2 + (3 / 2 : ℝ) * ‖Ftilde x (sample t')‖ ^ 2) := by
    calc (e + Lbar * b) * ‖xSeq t - xSeq (t - κ)‖
        ≤ (e + Lbar * b) * ∑ t' ∈ Finset.Ico (t - κ) t,
            η * (Lbar * ‖xSeq t' - x‖ + ‖Ftilde x (sample t')‖) :=
          mul_le_mul_of_nonneg_left hdiff_le hnonneg
      _ = ∑ t' ∈ Finset.Ico (t - κ) t,
            η * ((e + Lbar * b) * (Lbar * ‖xSeq t' - x‖ + ‖Ftilde x (sample t')‖)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t' _ ↦ ?_; ring
      _ ≤ ∑ t' ∈ Finset.Ico (t - κ) t,
            η * ((1 / 2 : ℝ) * e ^ 2 + (3 / 2 : ℝ) * Lbar ^ 2 * ‖xSeq t' - x‖ ^ 2 +
              Lbar ^ 2 * b ^ 2 + (3 / 2 : ℝ) * ‖Ftilde x (sample t')‖ ^ 2) := by
          refine Finset.sum_le_sum fun t' _ ↦ mul_le_mul_of_nonneg_left ?_ hη
          set a := ‖xSeq t' - x‖
          set c := ‖Ftilde x (sample t')‖
          nlinarith [sq_nonneg ((1 / 2 : ℝ) * e - Lbar * a), sq_nonneg ((1 / 2 : ℝ) * e - c),
            mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (sq_nonneg (Lbar * a - Lbar * b)),
            mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (sq_nonneg (c - Lbar * b))]
  linarith

/-- Pointwise one-step quadratic contraction bound for projected stochastic approximation with
lookback parameter `κ`. -/
theorem one_step_pointwise_bound {X : Set E} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {F : E → E} {Ftilde : E → Ξ → E} {L L1Tilde μ : ℝ} (hL : 0 ≤ L) (hL1 : 0 ≤ L1Tilde)
    (hF : IsLipschitzOnSet X F L) {xStar : E} (hxStar : xStar ∈ X)
    (hmono : IsGenStronglyMonotone X F xStar μ) (hFtilde : IsStochasticLipschitz1 Ftilde L1Tilde)
    {η : ℝ} (hη : 0 ≤ η) (sample : ℕ → Ξ) (xSeq : ℕ → E)
    (hstep : ∀ t', 1 ≤ t' → xSeq (t' + 1) = viProjStep X η (xSeq t') (Ftilde (xSeq t') (sample t')))
    (hxSeq : ∀ t', xSeq t' ∈ X) {t κ : ℕ} (ht : 1 ≤ t) (hκ : κ ≤ t - 1) :
    let Lbar := combinedLipschitz L L1Tilde;
    ((1 / 2 : ℝ) - η ^ 2 * Lbar ^ 2 + μ * η) * ‖xSeq (t + 1) - xStar‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖xSeq t - xStar‖ ^ 2 -
        η * inner ℝ (Ftilde (xSeq (t - κ)) (sample t) - F (xSeq (t - κ)))
          (xSeq (t - κ) - xStar) +
        η ^ 2 * ‖Ftilde (xSeq t) (sample t) - F (xSeq t)‖ ^ 2 +
        ∑ t' ∈ Finset.Ico (t - κ) t,
          η ^ 2 * ((1 / 2 : ℝ) * ‖Ftilde (xSeq t) (sample t) - F (xSeq t)‖ ^ 2 +
            (3 / 2 : ℝ) * Lbar ^ 2 * ‖xSeq t' - xStar‖ ^ 2 +
            Lbar ^ 2 * ‖xSeq (t - κ) - xStar‖ ^ 2 +
            (3 / 2 : ℝ) * ‖Ftilde xStar (sample t')‖ ^ 2) := by
  dsimp only
  set Lbar := combinedLipschitz L L1Tilde
  have h3pt := three_point_MER ⟨xStar, hxStar⟩ hX_closed hX_conv η
    (xSeq t) (Ftilde (xSeq t) (sample t)) hxStar
  rw [← hstep t ht] at h3pt
  have hclaim := claim_inner_prod_tight hX_closed hX_conv hL hL1 hF hFtilde hη
    sample xSeq hstep hxSeq hxStar ht hκ
  have hinner_decomp :
      inner ℝ (Ftilde (xSeq t) (sample t)) (xSeq (t + 1) - xStar) =
        inner ℝ (F (xSeq (t + 1))) (xSeq (t + 1) - xStar) +
          inner ℝ (F (xSeq t) - F (xSeq (t + 1))) (xSeq (t + 1) - xStar) +
          inner ℝ (Ftilde (xSeq t) (sample t) - F (xSeq t)) (xSeq (t + 1) - xStar) := by
    have h1 : Ftilde (xSeq t) (sample t) =
        F (xSeq (t + 1)) + (F (xSeq t) - F (xSeq (t + 1))) +
          (Ftilde (xSeq t) (sample t) - F (xSeq t)) := by abel
    nth_rw 1 [h1]
    rw [inner_add_left, inner_add_left]
  have hsm := hmono (xSeq (t + 1)) (hxSeq (t + 1))
  have hflip : -L * ‖xSeq (t + 1) - xSeq t‖ * ‖xSeq (t + 1) - xStar‖ ≤
      inner ℝ (F (xSeq t) - F (xSeq (t + 1))) (xSeq (t + 1) - xStar) := by
    have hcs := neg_norm_mul_norm_le_inner (F (xSeq t) - F (xSeq (t + 1))) (xSeq (t + 1) - xStar)
    have hlip : ‖F (xSeq t) - F (xSeq (t + 1))‖ ≤ L * ‖xSeq (t + 1) - xSeq t‖ := by
      rw [norm_sub_rev (xSeq (t + 1)) (xSeq t)]
      exact hF (xSeq t) (hxSeq t) (xSeq (t + 1)) (hxSeq (t + 1))
    have hmul := mul_le_mul_of_nonneg_right hlip (norm_nonneg (xSeq (t + 1) - xStar))
    linarith
  have hcombine_inner :
      μ * ‖xSeq (t + 1) - xStar‖ ^ 2 - L * ‖xSeq (t + 1) - xSeq t‖ * ‖xSeq (t + 1) - xStar‖ -
        ‖Ftilde (xSeq t) (sample t) - F (xSeq t)‖ * ‖xSeq (t + 1) - xSeq t‖ +
        inner ℝ (Ftilde (xSeq (t - κ)) (sample t) - F (xSeq (t - κ))) (xSeq (t - κ) - xStar) -
        ∑ t' ∈ Finset.Ico (t - κ) t,
          η * ((1 / 2 : ℝ) * ‖Ftilde (xSeq t) (sample t) - F (xSeq t)‖ ^ 2 +
            (3 / 2 : ℝ) * Lbar ^ 2 * ‖xSeq t' - xStar‖ ^ 2 +
            Lbar ^ 2 * ‖xSeq (t - κ) - xStar‖ ^ 2 +
            (3 / 2 : ℝ) * ‖Ftilde xStar (sample t')‖ ^ 2) ≤
      inner ℝ (Ftilde (xSeq t) (sample t)) (xSeq (t + 1) - xStar) := by
    linarith
  have hmul_eta := mul_le_mul_of_nonneg_left hcombine_inner hη
  have hy1 : 0 ≤ ((1 / 2 : ℝ) * ‖xSeq (t + 1) - xSeq t‖ - η * L * ‖xSeq (t + 1) - xStar‖) ^ 2 :=
    sq_nonneg _
  have hy2 : 0 ≤ ((1 / 2 : ℝ) * ‖xSeq (t + 1) - xSeq t‖ -
      η * ‖Ftilde (xSeq t) (sample t) - F (xSeq t)‖) ^ 2 :=
    sq_nonneg _
  have hL_le : L ^ 2 ≤ Lbar ^ 2 :=
    (sq_le_sq₀ hL (combinedLipschitz_nonneg hL hL1)).mpr (by rw [combinedLipschitz_def]; linarith)
  have hLsq : η ^ 2 * L ^ 2 * ‖xSeq (t + 1) - xStar‖ ^ 2 ≤
      η ^ 2 * Lbar ^ 2 * ‖xSeq (t + 1) - xStar‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_le (sq_nonneg η)) (sq_nonneg _)
  have hsum_eq :
      η * ∑ t' ∈ Finset.Ico (t - κ) t,
          η * ((1 / 2 : ℝ) * ‖Ftilde (xSeq t) (sample t) - F (xSeq t)‖ ^ 2 +
            (3 / 2 : ℝ) * Lbar ^ 2 * ‖xSeq t' - xStar‖ ^ 2 +
            Lbar ^ 2 * ‖xSeq (t - κ) - xStar‖ ^ 2 +
            (3 / 2 : ℝ) * ‖Ftilde xStar (sample t')‖ ^ 2) =
        ∑ t' ∈ Finset.Ico (t - κ) t,
          η ^ 2 * ((1 / 2 : ℝ) * ‖Ftilde (xSeq t) (sample t) - F (xSeq t)‖ ^ 2 +
            (3 / 2 : ℝ) * Lbar ^ 2 * ‖xSeq t' - xStar‖ ^ 2 +
            Lbar ^ 2 * ‖xSeq (t - κ) - xStar‖ ^ 2 +
            (3 / 2 : ℝ) * ‖Ftilde xStar (sample t')‖ ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t' _ ↦ ?_; ring
  rw [mul_sub, mul_add, mul_sub, mul_sub, hsum_eq] at hmul_eta
  nlinarith

end InnerProductClaims

/-! ### Weighted Error Recursion and Step-Size Bound -/

section RecursionAndStepSize

/-- Exponential weight `Γ_t = (1 + (259 / 256) * μ * η) ^ t`. -/
def merExpWeight (μ η : ℝ) (t : ℕ) : ℝ :=
  (1 + (259 / 256 : ℝ) * μ * η) ^ t

@[simp, grind =]
theorem merExpWeight_def (μ η : ℝ) (t : ℕ) :
    merExpWeight μ η t = (1 + (259 / 256 : ℝ) * μ * η) ^ t :=
  rfl

/-- Left-hand recursion weight `A_t = (1 / 2 - η ^ 2 * Lbar ^ 2 + μ * η) * Γ_t`. -/
def merCoeffA (Lbar μ η : ℝ) (t : ℕ) : ℝ :=
  ((1 / 2 : ℝ) - η ^ 2 * Lbar ^ 2 + μ * η) * merExpWeight μ η t

@[simp, grind =]
theorem merCoeffA_def (Lbar μ η : ℝ) (t : ℕ) :
    merCoeffA Lbar μ η t = ((1 / 2 : ℝ) - η ^ 2 * Lbar ^ 2 + μ * η) * merExpWeight μ η t :=
  rfl

/-- Right-hand recursion weight `G_t` accumulating self, lookback-window, and mixing
contributions for `1 ≤ t ≤ T_k` with lookback cap `K0 = Nat.ceil α_k`. -/
def merCoeffG (C Lbar ζ μ η ρ : ℝ) (τk T_k K0 t : ℕ) : ℝ :=
  let Γ := merExpWeight μ η
  let κ : ℕ → ℕ := fun m ↦ min (m - 1) K0
  ((1 / 2 : ℝ) + (1 + (κ t : ℝ) / 2) * η ^ 2 * (ζ ^ 2 + 8 * Lbar ^ 2) +
      (if κ t = 0 then η * C * ρ ^ (τk - 1) else 0)) * Γ t +
    ∑ m ∈ (Finset.Icc (t + 1) T_k).filter (fun m ↦ m - κ m ≤ t),
      (3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * Γ m +
    ∑ m ∈ (Finset.Icc (t + 1) T_k).filter (fun m ↦ m - κ m = t),
      (η * C * ρ ^ ((κ m + 1) * τk - 1) + (κ m : ℝ) * η ^ 2 * Lbar ^ 2) * Γ m

theorem merCoeffG_def (C Lbar ζ μ η ρ : ℝ) (τk T_k K0 t : ℕ) :
    merCoeffG C Lbar ζ μ η ρ τk T_k K0 t =
      let Γ := merExpWeight μ η
      let κ : ℕ → ℕ := fun m ↦ min (m - 1) K0
      ((1 / 2 : ℝ) + (1 + (κ t : ℝ) / 2) * η ^ 2 * (ζ ^ 2 + 8 * Lbar ^ 2) +
          (if κ t = 0 then η * C * ρ ^ (τk - 1) else 0)) * Γ t +
        ∑ m ∈ (Finset.Icc (t + 1) T_k).filter (fun m ↦ m - κ m ≤ t),
          (3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * Γ m +
        ∑ m ∈ (Finset.Icc (t + 1) T_k).filter (fun m ↦ m - κ m = t),
          (η * C * ρ ^ ((κ m + 1) * τk - 1) + (κ m : ℝ) * η ^ 2 * Lbar ^ 2) * Γ m :=
  rfl

/-- Weighted lookback multiplicity `H = ∑ t ∈ Finset.Icc 1 T_k, (κ t + 1) * Γ_t`. -/
def merCoeffH (μ η : ℝ) (T_k K0 : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T_k, ((min (t - 1) K0 : ℝ) + 1) * merExpWeight μ η t

theorem merCoeffH_def (μ η : ℝ) (T_k K0 : ℕ) :
    merCoeffH μ η T_k K0 =
      ∑ t ∈ Finset.Icc 1 T_k, ((min (t - 1) K0 : ℝ) + 1) * merExpWeight μ η t :=
  rfl

/-- Previous sample filtration index for conditional expectation at lookback `κ`. -/
def prevSampleIdx (s : ℕ → ℕ) (t κ : ℕ) : ℕ :=
  if t - κ ≤ 1 then 0 else s (t - κ - 1)

theorem prevSampleIdx_def (s : ℕ → ℕ) (t κ : ℕ) :
    prevSampleIdx s t κ = if t - κ ≤ 1 then 0 else s (t - κ - 1) :=
  rfl

theorem prevSampleIdx_of_le_one {s : ℕ → ℕ} {t κ : ℕ} (h : t - κ ≤ 1) :
    prevSampleIdx s t κ = 0 := by
  simp only [prevSampleIdx_def, h, ↓reduceIte]

theorem prevSampleIdx_of_gt_one {s : ℕ → ℕ} {t κ : ℕ} (h : ¬ t - κ ≤ 1) :
    prevSampleIdx s t κ = s (t - κ - 1) := by
  simp only [prevSampleIdx_def, h, ↓reduceIte]

/-- Strong measurability of `scheduledEpochIterate` at time `t - κ` with respect to
`ℱ (prevSampleIdx s t κ)`. -/
theorem scheduledEpochIterate_stronglyMeasurable {Ω Ξ E : Type*}
    {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {ℱ : Filtration ℕ m₀} {X : Set E}
    (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (Ftilde : E → Ξ → E) (hFtilde_meas : Measurable (Function.uncurry Ftilde))
    (η : ℝ) (xInit : Ω → E) (hxInit_meas : StronglyMeasurable[ℱ 0] xInit)
    (ξ : ℕ → Ω → Ξ) (hξ_adapt : ∀ n, Measurable[ℱ n] (ξ n))
    (s : ℕ → ℕ) (hs_mono : ∀ t, 1 ≤ t → s t ≤ s (t + 1)) (t κ : ℕ) :
    StronglyMeasurable[ℱ (prevSampleIdx s t κ)]
      (fun ω ↦ scheduledEpochIterate X Ftilde η (xInit ω) (fun n ↦ ξ n ω) s (t - κ)) := by
  have hproj_meas : Measurable (Metric.nearestPointProj X) :=
    measurable_nearestPointProj_hilbert hX_ne hX_closed hX_conv
  have hstep_meas : ∀ m, 1 ≤ m →
      StronglyMeasurable[ℱ (s m)]
        (fun ω ↦ scheduledEpochIterate X Ftilde η (xInit ω) (fun n ↦ ξ n ω) s (m + 1)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m' ih =>
        have hprev : StronglyMeasurable[ℱ (s (m' + 1))]
            (fun ω ↦ scheduledEpochIterate X Ftilde η (xInit ω) (fun n ↦ ξ n ω) s (m' + 1)) := by
          rcases m' with _ | m''
          · exact hxInit_meas.mono (ℱ.mono (Nat.zero_le _))
          · exact (ih (by omega)).mono (ℱ.mono (hs_mono (m'' + 1) (by omega)))
        have hft : StronglyMeasurable[ℱ (s (m' + 1))]
            (fun ω ↦ Ftilde
              (scheduledEpochIterate X Ftilde η (xInit ω) (fun n ↦ ξ n ω) s (m' + 1))
              (ξ (s (m' + 1)) ω)) :=
          hFtilde_meas.stronglyMeasurable.comp_measurable
            (hprev.measurable.prodMk (hξ_adapt (s (m' + 1))))
        have hcomp : StronglyMeasurable[ℱ (s (m' + 1))]
            (fun ω ↦ viProjStep X η
              (scheduledEpochIterate X Ftilde η (xInit ω) (fun n ↦ ξ n ω) s (m' + 1))
              (Ftilde
                (scheduledEpochIterate X Ftilde η (xInit ω) (fun n ↦ ξ n ω) s (m' + 1))
                (ξ (s (m' + 1)) ω))) :=
          hproj_meas.stronglyMeasurable.comp_measurable
            (hprev.measurable.sub (hft.measurable.const_smul η))
        have heq : (fun ω ↦
            scheduledEpochIterate X Ftilde η (xInit ω) (fun n ↦ ξ n ω) s (m' + 1 + 1)) =
            fun ω ↦ viProjStep X η
              (scheduledEpochIterate X Ftilde η (xInit ω) (fun n ↦ ξ n ω) s (m' + 1))
              (Ftilde
                (scheduledEpochIterate X Ftilde η (xInit ω) (fun n ↦ ξ n ω) s (m' + 1))
                (ξ (s (m' + 1)) ω)) :=
          funext fun ω ↦ scheduledEpochIterate_succ X Ftilde η (xInit ω) (fun n ↦ ξ n ω) s hm
        rw [heq]
        exact hcomp
  by_cases hle : t - κ ≤ 1
  · obtain h0 | h1 : t - κ = 0 ∨ t - κ = 1 := by omega
    · rw [h0]; exact hxInit_meas.mono (ℱ.mono (Nat.zero_le _))
    · rw [h1]; exact hxInit_meas.mono (ℱ.mono (Nat.zero_le _))
  · obtain ⟨m, hm⟩ : ∃ m, t - κ = m + 1 ∧ 1 ≤ m := ⟨t - κ - 1, by omega, by omega⟩
    have hle_idx : s m ≤ prevSampleIdx s t κ := by
      simp only [prevSampleIdx, hm.1, Nat.add_sub_cancel]
      rw [ite_eq_right (by omega)]
    rw [hm.1]
    exact (hstep_meas m hm.2).mono (ℱ.mono hle_idx)

/-- Square-integrability of `‖scheduledEpochIterate ... t - xStar‖ ^ 2`. -/
theorem scheduledEpochIterate_integrable_sq {Ω Ξ E : Type*}
    {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m₀} {X : Set E} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {Ftilde : E → Ξ → E} {L1Tilde : ℝ}
    (hFtilde_meas : Measurable (Function.uncurry Ftilde))
    (hFtilde : IsStochasticLipschitz1 Ftilde L1Tilde)
    {xStar : E} (hxStar : xStar ∈ X) {D : ℝ}
    (xInit : Ω → E) (hbound : HasBoundedDomainAndInit X xStar xInit D)
    (hxInit_meas : StronglyMeasurable[ℱ 0] xInit)
    (ξ : ℕ → Ω → Ξ) (hξ_adapt : ∀ n, Measurable[ℱ n] (ξ n))
    (hIntStarSq : ∀ n, Integrable (fun ω ↦ ‖Ftilde xStar (ξ n ω)‖ ^ 2) P)
    (η : ℝ) (s : ℕ → ℕ) (hs_mono : ∀ t, 1 ≤ t → s t ≤ s (t + 1)) (t : ℕ) :
    Integrable (fun ω ↦
      ‖scheduledEpochIterate X Ftilde η (xInit ω) (fun n ↦ ξ n ω) s t - xStar‖ ^ 2) P := by
  have hX_ne : X.Nonempty := ⟨xStar, hxStar⟩
  have hsm_all : ∀ m, StronglyMeasurable
      (fun ω ↦ scheduledEpochIterate X Ftilde η (xInit ω) (fun n ↦ ξ n ω) s m) := by
    intro m
    have h0 := scheduledEpochIterate_stronglyMeasurable hX_ne hX_closed hX_conv Ftilde
      hFtilde_meas η xInit hxInit_meas ξ hξ_adapt s hs_mono m 0
    rw [Nat.sub_zero] at h0
    exact h0.mono (ℱ.le _)
  induction t with
  | zero =>
      refine Integrable.of_bound
        (((hsm_all 0).sub stronglyMeasurable_const).norm.pow 2).aestronglyMeasurable
        (D ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_sub_sq_le_of_hasBoundedDomainAndInit hbound ω
  | succ m ih =>
      rcases m with _ | m'
      · refine Integrable.of_bound
          (((hsm_all 1).sub stronglyMeasurable_const).norm.pow 2).aestronglyMeasurable
          (D ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact norm_sub_sq_le_of_hasBoundedDomainAndInit hbound ω
      · have hm1 : 1 ≤ m' + 1 := by omega
        have hdom : Integrable (fun ω ↦
            2 * (1 + |η| * |L1Tilde|) ^ 2 *
              ‖scheduledEpochIterate X Ftilde η (xInit ω) (fun n ↦ ξ n ω) s (m' + 1) -
                xStar‖ ^ 2 +
            2 * |η| ^ 2 * ‖Ftilde xStar (ξ (s (m' + 1)) ω)‖ ^ 2) P :=
          (ih.const_mul _).add ((hIntStarSq (s (m' + 1))).const_mul _)
        refine hdom.mono'
          (((hsm_all (m' + 2)).sub stronglyMeasurable_const).norm.pow 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        set u := scheduledEpochIterate X Ftilde η (xInit ω) (fun n ↦ ξ n ω) s (m' + 1)
        set ξm := ξ (s (m' + 1)) ω
        rw [scheduledEpochIterate_succ X Ftilde η (xInit ω) (fun n ↦ ξ n ω) s hm1, viProjStep_def]
        have hne : ‖Metric.nearestPointProj X (u - η • Ftilde u ξm) - xStar‖ ≤
            ‖u - xStar - η • Ftilde u ξm‖ := by
          have h := viProjStep_nonexpansive hX_ne hX_closed hX_conv (u - η • Ftilde u ξm) xStar
          rw [Metric.nearestPointProj_of_mem hxStar] at h
          have heq : (u - η • Ftilde u ξm) - xStar = u - xStar - η • Ftilde u ξm := by abel
          rwa [heq] at h
        have hft : Ftilde u ξm = (Ftilde u ξm - Ftilde xStar ξm) + Ftilde xStar ξm := by abel
        have htri : ‖Metric.nearestPointProj X (u - η • Ftilde u ξm) - xStar‖ ≤
            (1 + |η| * |L1Tilde|) * ‖u - xStar‖ + |η| * ‖Ftilde xStar ξm‖ := by
          have h1 : ‖u - xStar - η • Ftilde u ξm‖ ≤ ‖u - xStar‖ + |η| * ‖Ftilde u ξm‖ := by
            have hsub : u - xStar - η • Ftilde u ξm = (u - xStar) + (-(η • Ftilde u ξm)) := by abel
            rw [hsub]
            exact (norm_add_le _ _).trans (by rw [norm_neg, norm_smul, Real.norm_eq_abs])
          have h2 : ‖Ftilde u ξm‖ ≤ |L1Tilde| * ‖u - xStar‖ + ‖Ftilde xStar ξm‖ := by
            nth_rw 1 [hft]
            exact (norm_add_le _ _).trans
              (add_le_add ((hFtilde u xStar ξm).trans
                (mul_le_mul_of_nonneg_right (le_abs_self L1Tilde) (norm_nonneg _))) le_rfl)
          nlinarith [abs_nonneg η]
        have hsq := mul_self_le_mul_self (norm_nonneg _) htri
        simp only [sq] at hsq ⊢
        nlinarith [sq_nonneg ((1 + |η| * |L1Tilde|) * ‖u - xStar‖ - |η| * ‖Ftilde xStar ξm‖)]

/-- Conditional expectation of a product functional via the regular conditional distribution. -/
theorem condExp_prod_eq_condDistrib {Ω Ξ F : Type*} {m m0 : MeasurableSpace Ω}
    [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m0)
    {Y : Ω → Ξ} (hY : Measurable Y) (f : Ω × Ξ → F)
    (hf_sm : @StronglyMeasurable (Ω × Ξ) F _ (m.prod ‹MeasurableSpace Ξ›) f)
    (hf_int : Integrable (fun ω ↦ f (ω, Y ω)) P) :
    MeasureTheory.condExp m P (fun ω ↦ f (ω, Y ω)) =ᵐ[P] fun ω ↦
      ∫ ξ, f (ω, ξ) ∂(@ProbabilityTheory.condDistrib Ω Ω Ξ _ _ _ m0 m Y id P _ ω) := by
  simpa only [MeasurableSpace.comap_id, id_eq] using
    @ProbabilityTheory.condExp_prod_ae_eq_integral_condDistrib Ω Ω Ξ F
      _ _ _ _ m0 P _ id Y m f _ _ (measurable_id'' hm) hY.aemeasurable hf_sm hf_int

/-- Conditional expectation mixing norm bound evaluated at an `ℱ (t_cond - 1)`-measurable
random variable `X_rv`. -/
theorem condExp_mixing_norm_ae {Ω Ξ E : Type*} {m₀ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀}
    {X : Set E} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {F : E → E} {Ftilde : E → Ξ → E} {ξ : ℕ → Ω → Ξ} {xStar : E}
    {L L1Tilde CM CB ρ1 ρ2 : ℝ} (hxStar : xStar ∈ X)
    (hL : 0 ≤ L) (hF : IsLipschitzOnSet X F L)
    (hFtilde_meas : Measurable (Function.uncurry Ftilde))
    (hFtilde : IsStochasticLipschitz1 Ftilde L1Tilde)
    (hopt : HasOptimalBiasDecay P ℱ F Ftilde ξ xStar CM ρ1)
    (hdiff : HasDiffBiasDecay P ℱ X F Ftilde ξ CB ρ2)
    (hCM : 0 ≤ CM) (hCB : 0 ≤ CB) (hρ1 : 0 ≤ ρ1) (hρ2 : 0 ≤ ρ2)
    {t_cond t' : ℕ} (ht : 1 ≤ t_cond) (htt' : t_cond ≤ t')
    (hξ_meas : Measurable (ξ t'))
    {X_rv : Ω → E} (hX_sm : StronglyMeasurable[ℱ (t_cond - 1)] X_rv)
    (hX_mem : ∀ ω, X_rv ω ∈ X)
    (hIntX : Integrable (fun ω ↦ Ftilde (X_rv ω) (ξ t' ω)) P)
    (hIntStar : Integrable (fun ω ↦ Ftilde xStar (ξ t' ω)) P) :
    ∀ᵐ ω ∂P,
      ‖MeasureTheory.condExp (ℱ (t_cond - 1)) P
          (fun ω' ↦ Ftilde (X_rv ω') (ξ t' ω')) ω - F (X_rv ω)‖ ≤
        CM * (max ρ1 ρ2) ^ (t' - t_cond) +
          CB * (max ρ1 ρ2) ^ (t' - t_cond) * ‖X_rv ω - xStar‖ := by
  have hX_ne : X.Nonempty := ⟨xStar, hxStar⟩
  let m := ℱ (t_cond - 1)
  have hm : m ≤ m₀ := ℱ.le (t_cond - 1)
  let κ : @ProbabilityTheory.Kernel Ω Ξ m _ :=
    @ProbabilityTheory.condDistrib Ω Ω Ξ _ _ _ m₀ m (ξ t') id P _
  have hid_meas : @Measurable Ω Ω m₀ m id := measurable_id'' hm
  have hκ_prob : ∀ ω, IsProbabilityMeasure (κ ω) := fun ω ↦ inferInstance
  let FX := projExtendOp X F
  let FtildeX := projExtendStochOp X Ftilde
  have hproj_cont := continuous_nearestPointProj_hilbert hX_ne hX_closed hX_conv
  have hFX_cont : Continuous FX := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (L + 1), by positivity, fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy ⊢
    calc ‖FX y - FX x‖ ≤ L * ‖y - x‖ := projExtendOp_lipschitz hX_ne hX_closed hX_conv hL hF y x
      _ < (L + 1) * (ε / (L + 1)) := by
          rcases eq_or_lt_of_le (norm_nonneg (y - x)) with h0 | hpos
          · rw [← h0, mul_zero]; positivity
          · exact (mul_lt_mul_of_pos_right (by linarith) hpos).trans
              (mul_lt_mul_of_pos_left hy (by positivity))
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hFt_meas : Measurable (Function.uncurry FtildeX) := by
    have heq : Function.uncurry FtildeX =
        Function.uncurry Ftilde ∘ Prod.map (Metric.nearestPointProj X) id := rfl
    rw [heq]
    exact hFtilde_meas.comp (hproj_cont.measurable.prodMap measurable_id)
  have hIntX' : Integrable (fun ω ↦ FtildeX (X_rv ω) (ξ t' ω)) P :=
    hIntX.congr (Filter.Eventually.of_forall fun ω ↦ (projExtendStochOp_of_mem (hX_mem ω) _).symm)
  have hIntStar' : Integrable (fun ω ↦ FtildeX xStar (ξ t' ω)) P :=
    hIntStar.congr (Filter.Eventually.of_forall fun ω ↦ (projExtendStochOp_of_mem hxStar _).symm)
  let mΞ : MeasurableSpace Ξ := inferInstance
  have hprod_meas : @AEMeasurable Ω (Ω × Ξ) (m.prod mΞ) m₀ (fun ω ↦ (id ω, ξ t' ω)) P :=
    @Measurable.aemeasurable Ω (Ω × Ξ) m₀ (m.prod mΞ) _ P
      (@Measurable.prodMk Ω m₀ Ω Ξ m mΞ id (ξ t') hid_meas hξ_meas)
  have hp_rv_sm :
      @StronglyMeasurable (Ω × Ξ) E _ (m.prod mΞ) (fun p ↦ FtildeX (X_rv p.1) p.2) :=
    hFt_meas.stronglyMeasurable.comp_measurable
      ((hX_sm.measurable.comp measurable_fst).prodMk measurable_snd)
  have hcond_rv := condExp_prod_eq_condDistrib hm hξ_meas
    (fun p ↦ FtildeX (X_rv p.1) p.2) hp_rv_sm hIntX'
  have hstar_kint : ∀ᵐ ω ∂P, Integrable (fun ξv ↦ FtildeX xStar ξv) (κ ω) := by
    have hmap : Integrable[m.prod mΞ] (fun p : Ω × Ξ ↦ FtildeX xStar p.2)
        (@Measure.map Ω (Ω × Ξ) m₀ (m.prod mΞ) (fun ω ↦ (id ω, ξ t' ω)) P) :=
      (@integrable_map_measure Ω E m₀ P _ _ (Ω × Ξ) (m.prod mΞ) (fun ω ↦ (id ω, ξ t' ω))
        (fun p ↦ FtildeX xStar p.2)
        (hFt_meas.stronglyMeasurable.comp_measurable
          (measurable_const.prodMk measurable_snd)).aestronglyMeasurable hprod_meas).2 hIntStar'
    exact @MeasureTheory.Integrable.condDistrib_ae Ω Ω Ξ E _ _ _ _ m₀ P _ id (ξ t') m
      (fun p ↦ FtildeX xStar p.2) hid_meas.aemeasurable hξ_meas.aemeasurable hmap
  obtain ⟨D_set, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  have : Countable D_set := hD_count.to_subtype
  have hpt : ∀ q : E, ∀ᵐ ω ∂P,
      ‖FX q - ∫ ξv, FtildeX q ξv ∂(κ ω)‖ ≤
        CM * (max ρ1 ρ2) ^ (t' - t_cond) +
          CB * (max ρ1 ρ2) ^ (t' - t_cond) * ‖q - xStar‖ := by
    intro q
    set u := Metric.nearestPointProj X q
    have huX : u ∈ X := nearestPointProj_mem_set hX_ne hX_closed hX_conv q
    have hu_dist : ‖u - xStar‖ ≤ ‖q - xStar‖ := by
      have h := viProjStep_nonexpansive hX_ne hX_closed hX_conv q xStar
      rwa [Metric.nearestPointProj_of_mem hxStar] at h
    have huInt : Integrable (fun ω ↦ Ftilde u (ξ t' ω)) P := by
      refine (hIntStar.norm.add (integrable_const (|L1Tilde| * ‖u - xStar‖))).mono'
        (hFtilde_meas.comp
          (measurable_const.prodMk hξ_meas)).stronglyMeasurable.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hid : Ftilde u (ξ t' ω) =
          Ftilde xStar (ξ t' ω) + (Ftilde u (ξ t' ω) - Ftilde xStar (ξ t' ω)) := by abel
      nth_rw 1 [hid]
      exact (norm_add_le _ _).trans (add_le_add le_rfl ((hFtilde u xStar (ξ t' ω)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self L1Tilde) (norm_nonneg _))))
    have h1_sm : @StronglyMeasurable (Ω × Ξ) E _ (m.prod mΞ) (fun p ↦ FtildeX q p.2) :=
      hFt_meas.stronglyMeasurable.comp_measurable (measurable_const.prodMk measurable_snd)
    have huInt' : Integrable (fun ω ↦ FtildeX q (ξ t' ω)) P :=
      huInt.congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hcond_u := condExp_prod_eq_condDistrib hm hξ_meas (fun p ↦ FtildeX q p.2) h1_sm huInt'
    have hmix := @mixing_norm_le Ω Ξ E m₀ _ _ P ℱ X F Ftilde ξ xStar CM CB ρ1 ρ2
      hxStar hopt hdiff hCM hCB hρ1 hρ2 u huX t_cond t' ht htt'
    filter_upwards [hcond_u, hmix] with ω hcu hmω
    have hcu' : MeasureTheory.condExp m P (fun ω' ↦ FtildeX q (ξ t' ω')) ω =
        ∫ ξv, FtildeX q ξv ∂(κ ω) := hcu
    rw [← hcu']
    have hfx_eq : FX q = F u := rfl
    have hce_eq : MeasureTheory.condExp m P (fun ω' ↦ FtildeX q (ξ t' ω')) ω =
        MeasureTheory.condExp m P (fun ω' ↦ Ftilde u (ξ t' ω')) ω := rfl
    rw [hfx_eq, hce_eq]
    have h2 : CB * (max ρ1 ρ2) ^ (t' - t_cond) * ‖u - xStar‖ ≤
        CB * (max ρ1 ρ2) ^ (t' - t_cond) * ‖q - xStar‖ :=
      mul_le_mul_of_nonneg_left hu_dist
        (mul_nonneg hCB (pow_nonneg (le_max_of_le_left hρ1) _))
    linarith
  have hall_dense : ∀ᵐ ω ∂P, ∀ q : D_set,
      ‖FX (q : E) - ∫ ξv, FtildeX (q : E) ξv ∂(κ ω)‖ ≤
        CM * (max ρ1 ρ2) ^ (t' - t_cond) +
          CB * (max ρ1 ρ2) ^ (t' - t_cond) * ‖(q : E) - xStar‖ :=
    ae_all_iff.2 fun q : D_set ↦ hpt (q : E)
  have hce_congr : MeasureTheory.condExp (ℱ (t_cond - 1)) P
      (fun ω' ↦ Ftilde (X_rv ω') (ξ t' ω')) =ᵐ[P]
      MeasureTheory.condExp m P (fun ω' ↦ FtildeX (X_rv ω') (ξ t' ω')) :=
    condExp_congr_ae (Filter.Eventually.of_forall fun ω' ↦
      (projExtendStochOp_of_mem (hX_mem ω') _).symm)
  filter_upwards [hcond_rv, hce_congr, hstar_kint, hall_dense] with ω hcrv hce_ω hkint hd
  have := hκ_prob ω
  have hint_cont : Continuous (fun y : E ↦ ∫ ξv, FtildeX y ξv ∂(κ ω)) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (|L1Tilde| + 1), by positivity, fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy ⊢
    have hmem_int : ∀ z : E, Integrable (fun ξv ↦ FtildeX z ξv) (κ ω) := by
      intro z
      refine (hkint.norm.add (integrable_const (|L1Tilde| * ‖z - xStar‖))).mono'
        (hFt_meas.comp
          (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξv ↦ ?_)
      have hid : FtildeX z ξv = FtildeX xStar ξv + (FtildeX z ξv - FtildeX xStar ξv) := by abel
      nth_rw 1 [hid]
      exact (norm_add_le _ _).trans (add_le_add le_rfl ((hFtilde _ _ ξv).trans
        ((mul_le_mul_of_nonneg_right (le_abs_self L1Tilde) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left
            (viProjStep_nonexpansive hX_ne hX_closed hX_conv z xStar)
            (abs_nonneg _)))))
    have hx_int := hmem_int x
    have hy_int := hmem_int y
    rw [← integral_sub hy_int hx_int]
    calc ‖∫ ξv, (FtildeX y ξv - FtildeX x ξv) ∂(κ ω)‖
        ≤ ∫ ξv, ‖FtildeX y ξv - FtildeX x ξv‖ ∂(κ ω) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Ξ, |L1Tilde| * ‖y - x‖ ∂(κ ω) :=
          integral_mono (hy_int.sub hx_int).norm (integrable_const _) fun ξv ↦
            (hFtilde _ _ ξv).trans
              ((mul_le_mul_of_nonneg_right (le_abs_self L1Tilde) (norm_nonneg _)).trans
                (mul_le_mul_of_nonneg_left
                  (viProjStep_nonexpansive hX_ne hX_closed hX_conv y x) (abs_nonneg _)))
      _ = |L1Tilde| * ‖y - x‖ := by rw [integral_const, probReal_univ, one_smul]
      _ < (|L1Tilde| + 1) * (ε / (|L1Tilde| + 1)) := by
          rcases eq_or_lt_of_le (norm_nonneg (y - x)) with h0 | hpos
          · rw [← h0, mul_zero]; positivity
          · exact (mul_lt_mul_of_pos_right (by linarith) hpos).trans
              (mul_lt_mul_of_pos_left hy (by positivity))
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hclosed_set : IsClosed {y : E |
      ‖FX y - ∫ ξv, FtildeX y ξv ∂(κ ω)‖ ≤
        CM * (max ρ1 ρ2) ^ (t' - t_cond) +
          CB * (max ρ1 ρ2) ^ (t' - t_cond) * ‖y - xStar‖} :=
    isClosed_le (hFX_cont.sub hint_cont).norm
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const).norm))
  have huniv : Set.univ ⊆ {y : E |
      ‖FX y - ∫ ξv, FtildeX y ξv ∂(κ ω)‖ ≤
        CM * (max ρ1 ρ2) ^ (t' - t_cond) +
          CB * (max ρ1 ρ2) ^ (t' - t_cond) * ‖y - xStar‖} := by
    rw [← hD_dense.closure_eq]
    exact hclosed_set.closure_subset_iff.2 fun q hq ↦ hd ⟨q, hq⟩
  have hωy : ‖FX (X_rv ω) - ∫ ξv, FtildeX (X_rv ω) ξv ∂(κ ω)‖ ≤
      CM * (max ρ1 ρ2) ^ (t' - t_cond) +
        CB * (max ρ1 ρ2) ^ (t' - t_cond) * ‖X_rv ω - xStar‖ :=
    huniv (Set.mem_univ (X_rv ω))
  have hcrv' : MeasureTheory.condExp m P (fun ω' ↦ FtildeX (X_rv ω') (ξ t' ω')) ω =
      ∫ ξv, FtildeX (X_rv ω) ξv ∂(κ ω) := hcrv
  have hfx_eq : FX (X_rv ω) = F (X_rv ω) := projExtendOp_of_mem (hX_mem ω)
  rw [hce_ω, hcrv', norm_sub_rev, ← hfx_eq]
  exact hωy

/-- Jensen–Young inequality `∫ f ∂P ≤ 10 + (1 / 40) * ∫ f ^ 2 ∂P` on a probability space. -/
theorem jensen_young_norm_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (_hf_nonneg : ∀ ω, 0 ≤ f ω)
    (hf_int : Integrable f P) (hf_sq_int : Integrable (fun ω ↦ f ω ^ 2) P) :
    ∫ ω, f ω ∂P ≤ 10 + (1 / 40 : ℝ) * ∫ ω, f ω ^ 2 ∂P := by
  have hnonneg_dev : 0 ≤ ∫ ω, (f ω - 20) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have hrew_dev : ∫ ω, (f ω - 20) ^ 2 ∂P = ∫ ω, f ω ^ 2 ∂P - 40 * ∫ ω, f ω ∂P + 400 := by
    have h1 : Integrable (fun ω ↦ f ω ^ 2 - 40 * f ω) P := hf_sq_int.sub (hf_int.const_mul 40)
    calc ∫ ω, (f ω - 20) ^ 2 ∂P
        = ∫ ω, ((f ω ^ 2 - 40 * f ω) + 400) ∂P := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_); ring
      _ = ∫ ω, (f ω ^ 2 - 40 * f ω) ∂P + ∫ _ : Ω, (400 : ℝ) ∂P :=
            integral_add h1 (integrable_const 400)
      _ = (∫ ω, f ω ^ 2 ∂P - ∫ ω, 40 * f ω ∂P) + 400 := by
            rw [integral_sub hf_sq_int (hf_int.const_mul 40), integral_const, probReal_univ,
              one_smul]
      _ = ∫ ω, f ω ^ 2 ∂P - 40 * ∫ ω, f ω ∂P + 400 := by
            rw [integral_const_mul]
  linarith

/-- Interchanging double sums over `m ∈ Icc 1 T` and `t' ∈ Ico (m - κ m) m`. -/
theorem double_sum_Icc_Ico_eq (T : ℕ) (κ : ℕ → ℕ)
    (hκ : ∀ m ∈ Finset.Icc 1 T, κ m ≤ m - 1) (f : ℕ → ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 T, ∑ t' ∈ Finset.Ico (m - κ m) m, f m t' =
      ∑ t' ∈ Finset.Icc 1 T,
        ∑ m ∈ (Finset.Icc (t' + 1) T).filter (fun m ↦ m - κ m ≤ t'), f m t' := by
  classical
  let S : Finset (ℕ × ℕ) := (Finset.Icc 1 T).biUnion (fun m ↦
    (Finset.Ico (m - κ m) m).image (fun t' ↦ (m, t')))
  have hLHS : ∑ m ∈ Finset.Icc 1 T, ∑ t' ∈ Finset.Ico (m - κ m) m, f m t' =
      ∑ p ∈ S, f p.1 p.2 := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_image]
      intro a _ b _ h
      exact (Prod.mk.inj h).2
    · intro a _ b _ hab
      refine Finset.disjoint_left.mpr fun x hxa hxb ↦ ?_
      simp only [Finset.mem_image] at hxa hxb
      rcases hxa with ⟨u, _, rfl⟩
      rcases hxb with ⟨v, _, h⟩
      exact hab (Prod.mk.inj h).1.symm
  have hRHS : ∑ t' ∈ Finset.Icc 1 T,
      ∑ m ∈ (Finset.Icc (t' + 1) T).filter (fun m ↦ m - κ m ≤ t'), f m t' =
      ∑ p ∈ S, f p.1 p.2 := by
    have hS_eq : S = (Finset.Icc 1 T).biUnion (fun t' ↦
        ((Finset.Icc (t' + 1) T).filter (fun m ↦ m - κ m ≤ t')).image (fun m ↦ (m, t'))) := by
      ext ⟨m, t'⟩
      simp only [S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc, Finset.mem_Ico,
        Finset.mem_filter]
      constructor
      · rintro ⟨m₀, hm₀, t₀, ⟨ht₀1, ht₀2⟩, hmt⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmt
        have hm₀κ := hκ m₀ (Finset.mem_Icc.mpr hm₀)
        exact ⟨t₀, ⟨by omega, by omega⟩, m₀, ⟨⟨by omega, hm₀.2⟩, ht₀1⟩, rfl⟩
      · rintro ⟨t₀, ht₀, m₀, ⟨⟨hm₀1, hm₀2⟩, hm₀le⟩, hmt⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmt
        exact ⟨m₀, ⟨by omega, hm₀2⟩, t₀, ⟨hm₀le, by omega⟩, rfl⟩
    rw [hS_eq, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun t' _ ↦ ?_
      rw [Finset.sum_image]
      intro a _ b _ h
      exact (Prod.mk.inj h).1
    · intro a _ b _ hab
      refine Finset.disjoint_left.mpr fun x hxa hxb ↦ ?_
      simp only [Finset.mem_image] at hxa hxb
      rcases hxa with ⟨u, _, rfl⟩
      rcases hxb with ⟨v, _, h⟩
      exact hab (Prod.mk.inj h).2.symm
  exact hLHS.trans hRHS.symm

/-- Reindexing past-iterate terms `b m * x (m - κ m)` for `κ m > 0` by `t' = m - κ m`. -/
theorem double_sum_past_eq (T : ℕ) (κ : ℕ → ℕ)
    (hκ : ∀ m ∈ Finset.Icc 1 T, κ m ≤ m - 1) (b x : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 T, (if κ m = 0 then (0 : ℝ) else b m * x (m - κ m)) =
      ∑ t' ∈ Finset.Icc 1 T,
        (∑ m ∈ (Finset.Icc (t' + 1) T).filter (fun m ↦ m - κ m = t'), b m) * x t' := by
  classical
  have h1 : ∑ m ∈ Finset.Icc 1 T, (if κ m = 0 then (0 : ℝ) else b m * x (m - κ m)) =
      ∑ m ∈ Finset.Icc 1 T, ∑ t' ∈ Finset.Ico (m - κ m) m,
        (if m - κ m = t' then b m * x t' else 0) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmκ := hκ m hm
    by_cases hk0 : κ m = 0
    · simp [hk0]
    · rw [ite_eq_right (fun h ↦ absurd h hk0), Finset.sum_eq_single (m - κ m)]
      · simp
      · intro t' _ ht'
        exact ite_eq_right fun h ↦ absurd h.symm ht'
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.mem_Ico]
        exact ⟨le_rfl, Nat.sub_lt (by rw [Finset.mem_Icc] at hm; omega) (Nat.pos_of_ne_zero hk0)⟩
  rw [h1, double_sum_Icc_Ico_eq T κ hκ]
  refine Finset.sum_congr rfl fun t' _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hle : m - κ m ≤ t'
  · by_cases heq : m - κ m = t' <;> simp [heq]
  · have hne : m - κ m ≠ t' := fun h ↦ hle h.le
    simp [hle, hne]

/-- Weighted telescoping inequality for nonnegative sequences satisfying `G (t + 1) ≤ A t`. -/
theorem sum_Icc_sub_sum_Icc_ge {T : ℕ} (hT : 1 ≤ T) (A G x : ℕ → ℝ)
    (hAG : ∀ t ∈ Finset.Icc 1 (T - 1), G (t + 1) ≤ A t)
    (hx : ∀ t, 0 ≤ x t) :
    A T * x (T + 1) - G 1 * x 1 ≤
      ∑ t ∈ Finset.Icc 1 T, (A t * x (t + 1) - G t * x t) := by
  induction T with
  | zero => omega
  | succ m ih =>
      rcases m with _ | m'
      · simp
      · have hm1 : 1 ≤ m' + 1 := by omega
        have hAG' : ∀ t ∈ Finset.Icc 1 (m' + 1 - 1), G (t + 1) ≤ A t := fun t ht ↦
          hAG t (by rw [Finset.mem_Icc] at ht ⊢; omega)
        have ihm := ih hm1 hAG'
        have hIcc : Finset.Icc 1 (m' + 2) = insert (m' + 2) (Finset.Icc 1 (m' + 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (fun hk ↦ by simp only [Finset.mem_Icc] at hk; omega)]
        have hstep : G (m' + 2) ≤ A (m' + 1) :=
          hAG (m' + 1) (by rw [Finset.mem_Icc]; omega)
        have hmul : G (m' + 2) * x (m' + 2) ≤ A (m' + 1) * x (m' + 2) :=
          mul_le_mul_of_nonneg_right hstep (hx (m' + 2))
        linarith

/-- Geometric sum upper bound for `merExpWeight μ η` on `Finset.Icc a T`. -/
theorem geom_sum_merExpWeight {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η) (a T : ℕ) :
    ∑ t ∈ Finset.Icc a T, merExpWeight μ η t ≤
      merExpWeight μ η (T + 1) / ((259 / 256 : ℝ) * μ * η) := by
  set r : ℝ := (259 / 256 : ℝ) * μ * η
  have hr_pos : 0 < r := by positivity
  have htele : ∑ t ∈ Finset.Icc a T, (merExpWeight μ η (t + 1) - merExpWeight μ η t) ≤
      merExpWeight μ η (T + 1) := by
    induction T with
    | zero =>
        rcases Nat.eq_zero_or_pos a with rfl | ha
        · have hIcc : Finset.Icc 0 0 = {0} := rfl
          rw [hIcc, Finset.sum_singleton]
          simp only [merExpWeight_def, pow_zero]
          linarith [sq_nonneg r]
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
          exact pow_nonneg (by positivity) _
    | succ m ih =>
        rcases lt_or_ge (m + 1) a with hlt | hle
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
          exact pow_nonneg (by positivity) _
        · have hIcc : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (fun hk ↦ by simp only [Finset.mem_Icc] at hk; omega)]
          have h1r_nn : (0 : ℝ) ≤ 1 + r := by positivity
          linarith [pow_nonneg h1r_nn (m + 1)]
  have hmul : r * ∑ t ∈ Finset.Icc a T, merExpWeight μ η t =
      ∑ t ∈ Finset.Icc a T, (merExpWeight μ η (t + 1) - merExpWeight μ η t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [merExpWeight_def, pow_succ]
    ring
  rw [← hmul] at htele
  exact (le_div_iff₀' hr_pos).mpr htele

/-- Upper bound `merExpWeight μ η K0 ≤ 32768 / 31991` under the step-size bound
`η ≤ 3 * μ / (8 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))`. -/
theorem merExpWeight_ceil_le {ζ Lbar μ αk η : ℝ} {K0 : ℕ}
    (hK0 : (K0 : ℝ) ≤ αk + 1) (_hα : 0 ≤ αk) (hμ : 0 < μ) (hμL : μ ≤ Lbar)
    (hη0 : 0 ≤ η) (hη2 : η ≤ 3 * μ / (8 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) :
    merExpWeight μ η K0 ≤ 32768 / 31991 := by
  simp only [merExpWeight_def]
  have hLbar_pos : 0 < Lbar := hμ.trans_le hμL
  have hden_pos : 0 < ζ ^ 2 + 16 * Lbar ^ 2 := by positivity
  have hK0_nn : (0 : ℝ) ≤ (K0 : ℝ) := Nat.cast_nonneg K0
  have hα_pos : 0 < αk + 1 := by linarith
  have hfrac_le : μ ^ 2 / (ζ ^ 2 + 16 * Lbar ^ 2) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    have hms : μ ^ 2 ≤ Lbar ^ 2 := (sq_le_sq₀ hμ.le hLbar_pos.le).mpr hμL
    nlinarith [sq_nonneg ζ]
  have hK0_div : (K0 : ℝ) / (αk + 1) ≤ 1 :=
    (div_le_one hα_pos).mpr hK0
  have hmulK0 : μ * η * (K0 : ℝ) ≤ 3 / 128 := by
    have h1 : μ * η * (K0 : ℝ) ≤
        μ * (3 * μ / (8 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) * (K0 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη2 hμ.le) hK0_nn
    have h2 : μ * (3 * μ / (8 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) * (K0 : ℝ) =
        (3 / 8 : ℝ) * ((μ ^ 2 / (ζ ^ 2 + 16 * Lbar ^ 2)) * ((K0 : ℝ) / (αk + 1))) := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    have h3 : (μ ^ 2 / (ζ ^ 2 + 16 * Lbar ^ 2)) * ((K0 : ℝ) / (αk + 1)) ≤ (1 / 16 : ℝ) * 1 :=
      mul_le_mul hfrac_le hK0_div (div_nonneg hK0_nn hα_pos.le) (by positivity)
    linarith
  set r : ℝ := (259 / 256 : ℝ) * μ * η
  have hrK0 : r * (K0 : ℝ) ≤ 777 / 32768 := by
    calc r * (K0 : ℝ) = (259 / 256 : ℝ) * (μ * η * (K0 : ℝ)) := by ring
      _ ≤ (259 / 256 : ℝ) * (3 / 128) := mul_le_mul_of_nonneg_left hmulK0 (by positivity)
      _ = 777 / 32768 := by norm_num
  rcases Nat.eq_zero_or_pos K0 with rfl | hK0_pos
  · norm_num
  · have hK0_rpos : (0 : ℝ) < K0 := Nat.cast_pos.mpr hK0_pos
    have hr_nn : 0 ≤ r * (K0 : ℝ) := by
      have hrew : r * (K0 : ℝ) = (259 / 256 : ℝ) * (μ * η) * (K0 : ℝ) := by ring
      rw [hrew]; positivity
    calc (1 + r) ^ K0
        = (1 + (r * (K0 : ℝ)) / (K0 : ℝ)) ^ K0 := by
          congr 2; rw [mul_div_cancel_right₀ _ hK0_rpos.ne']
      _ ≤ Real.exp (r * (K0 : ℝ)) := one_add_div_pow_le_exp hr_nn hK0_pos
      _ ≤ (1 - r * (K0 : ℝ))⁻¹ := exp_le_inv_one_sub (by linarith)
      _ ≤ (1 - (777 / 32768 : ℝ))⁻¹ := inv_anti₀ (by linarith) (by linarith)
      _ = 32768 / 31991 := by norm_num

/-- Upper bound `merExpWeight μ η (K0 + 1) ≤ 33545 / 31991` under the step-size bound
`η ≤ 3 * μ / (8 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))`. -/
theorem merExpWeight_ceil_succ_le {ζ Lbar μ αk η : ℝ} {K0 : ℕ}
    (hK0 : (K0 : ℝ) ≤ αk + 1) (hα : 0 ≤ αk) (hμ : 0 < μ) (hμL : μ ≤ Lbar)
    (hη0 : 0 ≤ η) (hη2 : η ≤ 3 * μ / (8 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) :
    merExpWeight μ η (K0 + 1) ≤ 33545 / 31991 := by
  have hK0_le := merExpWeight_ceil_le hK0 hα hμ hμL hη0 hη2
  have hLbar_pos : 0 < Lbar := hμ.trans_le hμL
  have hden_pos : 0 < ζ ^ 2 + 16 * Lbar ^ 2 := by positivity
  have h1 : μ * η ≤ 3 / 128 := by
    have hα1 : (1 : ℝ) ≤ αk + 1 := by linarith
    have hden_le : 8 * 1 * (0 + 16 * Lbar ^ 2) ≤ 8 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2) := by
      nlinarith [sq_nonneg ζ, sq_nonneg Lbar]
    have hnum_nn : (0 : ℝ) ≤ 3 * μ := mul_nonneg (by norm_num) hμ.le
    have hden_pos1 : (0 : ℝ) < 8 * 1 * (0 + 16 * Lbar ^ 2) := by positivity
    calc μ * η ≤ μ * (3 * μ / (8 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) :=
            mul_le_mul_of_nonneg_left hη2 hμ.le
      _ ≤ μ * (3 * μ / (8 * 1 * (0 + 16 * Lbar ^ 2))) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left hnum_nn hden_pos1 hden_le)
              hμ.le
      _ = (3 / 128 : ℝ) * (μ / Lbar) ^ 2 := by
            simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ (3 / 128 : ℝ) * 1 ^ 2 :=
            mul_le_mul_of_nonneg_left
              ((sq_le_sq₀ (div_nonneg hμ.le hLbar_pos.le) zero_le_one).mpr
                ((div_le_one hLbar_pos).mpr hμL))
              (by positivity)
      _ = 3 / 128 := by ring
  have h1r : 1 + (259 / 256 : ℝ) * μ * η ≤ 33545 / 32768 := by
    calc (1 : ℝ) + (259 / 256 : ℝ) * μ * η
        = 1 + (259 / 256 : ℝ) * (μ * η) := by ring
      _ ≤ 1 + (259 / 256 : ℝ) * (3 / 128) := by gcongr
      _ = 33545 / 32768 := by norm_num
  have hsucc : merExpWeight μ η (K0 + 1) =
      merExpWeight μ η K0 * (1 + (259 / 256 : ℝ) * μ * η) := pow_succ _ _
  rw [hsucc]
  have h1r_nn : 0 ≤ 1 + (259 / 256 : ℝ) * μ * η := by
    have := mul_nonneg hμ.le hη0
    linarith
  calc merExpWeight μ η K0 * (1 + (259 / 256 : ℝ) * μ * η)
      ≤ (32768 / 31991 : ℝ) * (33545 / 32768) :=
        mul_le_mul hK0_le h1r h1r_nn (by positivity)
    _ = 33545 / 31991 := by norm_num

/-- Step-index monotonicity bound `G_{t+1} ≤ A_t` for the weighted MER recursion. -/
theorem merCoeffG_succ_le_merCoeffA {C Lbar ζ μ η ρ τM αk : ℝ}
    {τk T_k K0 t : ℕ} (_ht1 : 1 ≤ t) (_htT : t ≤ T_k - 1) (hτ : 1 ≤ τk)
    (hC : 0 ≤ C) (_hLbar : 0 ≤ Lbar) (hμ : 0 < μ) (hμL : μ ≤ Lbar)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hτM_le : τM ≤ (K0 : ℝ) * τk) (hρτM : C = 0 ∨ ρ ^ τM = μ / (18 * C))
    (hα : 0 ≤ αk) (hK0 : (K0 : ℝ) ≤ αk + 1)
    (hη0 : 0 ≤ η)
    (hη1 : η ≤ 3 * μ / (16 * (ζ ^ 2 + 16 * Lbar ^ 2)))
    (hη2 : η ≤ 3 * μ / (8 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) :
    merCoeffG C Lbar ζ μ η ρ τk T_k K0 (t + 1) ≤ merCoeffA Lbar μ η t := by
  set u := t + 1
  have hu2 : 2 ≤ u := by omega
  set Γ := merExpWeight μ η
  set κ : ℕ → ℕ := fun m ↦ min (m - 1) K0
  have h1r_nn : ∀ n, 0 ≤ Γ n := fun n ↦ pow_nonneg (by linarith [mul_nonneg hμ.le hη0]) n
  have hΓ_mono : ∀ {a b : ℕ}, a ≤ b → Γ a ≤ Γ b := fun {a b} hab ↦
    pow_le_pow_right₀ (by linarith [mul_nonneg hμ.le hη0]) hab
  have hΓ_shift : ∀ a b : ℕ, Γ (a + b) = Γ a * Γ b := fun a b ↦ pow_add _ a b
  have hLbar_pos : 0 < Lbar := hμ.trans_le hμL
  have hden_pos : 0 < ζ ^ 2 + 16 * Lbar ^ 2 := by positivity
  have hηL : η * Lbar ^ 2 ≤ (3 / 256 : ℝ) * μ := by
    calc η * Lbar ^ 2
        ≤ (3 * μ / (16 * (ζ ^ 2 + 16 * Lbar ^ 2))) * Lbar ^ 2 :=
          mul_le_mul_of_nonneg_right hη1 (sq_nonneg _)
      _ ≤ (3 * μ / (16 * (0 + 16 * Lbar ^ 2))) * Lbar ^ 2 := by
          refine mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) (sq_nonneg _)
          linarith [sq_nonneg ζ]
      _ = (3 / 256 : ℝ) * μ * (Lbar ^ 2 / Lbar ^ 2) := by ring
      _ = (3 / 256 : ℝ) * μ := by rw [div_self (sq_pos_of_pos hLbar_pos).ne', mul_one]
  have hmix_helper : ∀ m_exp : ℕ, τM ≤ (m_exp : ℝ) → C * ρ ^ m_exp ≤ μ / 18 := by
    intro m_exp hm_exp
    rcases hρτM with rfl | hpow
    · simp only [zero_mul]; positivity
    · have hC_pos : 0 < C := by
        rcases eq_or_lt_of_le hC with h0 | hpos
        · exfalso; rw [← h0, mul_zero, div_zero] at hpow
          exact (Real.rpow_pos_of_pos hρ0 τM).ne' hpow
        · exact hpos
      have hrpow : ρ ^ m_exp ≤ ρ ^ τM := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 hm_exp
      calc C * ρ ^ m_exp ≤ C * ρ ^ τM := mul_le_mul_of_nonneg_left hrpow hC
        _ = C * (μ / (18 * C)) := by rw [hpow]
        _ = (μ / 18) * (C / C) := by ring
        _ = μ / 18 := by rw [div_self hC_pos.ne', mul_one]
  have hmix_le : C * ρ ^ ((K0 + 1) * τk - 1) ≤ μ / 18 := by
    apply hmix_helper
    have h1 : 1 ≤ (K0 + 1) * τk := Nat.mul_pos (Nat.succ_pos K0) hτ
    rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hτ_ge1 : (1 : ℝ) ≤ (τk : ℝ) := Nat.one_le_cast.mpr hτ
    nlinarith
  have hS1_card : ((Finset.Icc (u + 1) T_k).filter (fun m ↦ m - κ m ≤ u)).card ≤ K0 := by
    have hsub : (Finset.Icc (u + 1) T_k).filter (fun m ↦ m - κ m ≤ u) ⊆
        Finset.Icc (u + 1) (u + K0) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      have hκ_le : κ m ≤ K0 := min_le_right _ _
      omega
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  have hηL2_nn : 0 ≤ (3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (sq_nonneg η)) (sq_nonneg Lbar)
  have hS1_sum :
      ∑ m ∈ (Finset.Icc (u + 1) T_k).filter (fun m ↦ m - κ m ≤ u),
        (3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * Γ m ≤
      (K0 : ℝ) * ((3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * Γ (t + (K0 + 1))) := by
    have hterm : ∀ m ∈ (Finset.Icc (u + 1) T_k).filter (fun m ↦ m - κ m ≤ u),
        (3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * Γ m ≤
          (3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * Γ (t + (K0 + 1)) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      have hκ_le : κ m ≤ K0 := min_le_right _ _
      exact mul_le_mul_of_nonneg_left (hΓ_mono (by omega)) hηL2_nn
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS1_card)
      (mul_nonneg hηL2_nn (h1r_nn _))
  have hS2_sub : (Finset.Icc (u + 1) T_k).filter (fun m ↦ m - κ m = u) ⊆ {u + K0} := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton] at hm ⊢
    rcases le_or_gt (m - 1) K0 with hle | hgt
    · have hκm : κ m = m - 1 := min_eq_left hle
      exfalso; omega
    · have hκm : κ m = K0 := min_eq_right hgt.le
      omega
  have hS2_sum :
      ∑ m ∈ (Finset.Icc (u + 1) T_k).filter (fun m ↦ m - κ m = u),
        (η * C * ρ ^ ((κ m + 1) * τk - 1) + (κ m : ℝ) * η ^ 2 * Lbar ^ 2) * Γ m ≤
      ((if K0 = 0 then (0 : ℝ) else η * (μ / 18)) + (K0 : ℝ) * η ^ 2 * Lbar ^ 2) *
        Γ (t + (K0 + 1)) := by
    rcases Nat.eq_zero_or_pos K0 with rfl | hK0_pos
    · have hemp : (Finset.Icc (u + 1) T_k).filter (fun m ↦ m - κ m = u) = ∅ := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
        intro hm1 _
        have hκm : κ m = 0 := min_eq_right (Nat.zero_le _)
        omega
      rw [hemp, Finset.sum_empty]
      simp
    · have hk0_ne : K0 ≠ 0 := hK0_pos.ne'
      rw [ite_eq_right (fun h ↦ absurd h hk0_ne)]
      have hterm_nn : ∀ m ∈ ({u + K0} : Finset ℕ),
          m ∉ (Finset.Icc (u + 1) T_k).filter (fun m ↦ m - κ m = u) →
          0 ≤ (η * C * ρ ^ ((κ m + 1) * τk - 1) + (κ m : ℝ) * η ^ 2 * Lbar ^ 2) * Γ m :=
        fun m _ _ ↦ mul_nonneg
          (add_nonneg (mul_nonneg (mul_nonneg hη0 hC) (pow_nonneg hρ0.le _))
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg η)) (sq_nonneg Lbar)))
          (h1r_nn m)
      refine (Finset.sum_le_sum_of_subset_of_nonneg hS2_sub hterm_nn).trans ?_
      rw [Finset.sum_singleton]
      have hκ_eq : κ (u + K0) = K0 := by simp only [κ]; exact min_eq_right (by omega)
      have huK_eq : u + K0 = t + (K0 + 1) := by omega
      rw [hκ_eq, huK_eq]
      refine mul_le_mul_of_nonneg_right ?_ (h1r_nn _)
      have hmul_eta : η * (C * ρ ^ ((K0 + 1) * τk - 1)) ≤ η * (μ / 18) :=
        mul_le_mul_of_nonneg_left hmix_le hη0
      linarith
  have hself_mix_le :
      (if κ u = 0 then η * C * ρ ^ (τk - 1) else 0) +
        (if K0 = 0 then (0 : ℝ) else η * (μ / 18)) ≤ η * (μ / 18) := by
    rcases Nat.eq_zero_or_pos K0 with rfl | hK0_pos
    · have hκu : κ u = 0 := min_eq_right (Nat.zero_le _)
      simp only [hκu, ↓reduceIte, add_zero]
      have hτM_le0 : τM ≤ (((τk - 1 : ℕ) : ℝ)) := by
        have h1 : τM ≤ ((0 : ℕ) : ℝ) * τk := hτM_le
        simp only [CharP.cast_eq_zero, zero_mul] at h1
        exact h1.trans (Nat.cast_nonneg _)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hmix_helper (τk - 1) hτM_le0) hη0
    · have hku_ne : κ u ≠ 0 := by simp only [κ]; omega
      simp [hku_ne, hK0_pos.ne']
  have hΓ_K1 := merExpWeight_ceil_succ_le hK0 hα hμ hμL hη0 hη2
  have hΓt_nn : 0 ≤ Γ t := h1r_nn t
  have hself : Γ u = Γ t * (1 + (259 / 256 : ℝ) * μ * η) := pow_succ _ t
  have hfut : Γ (t + (K0 + 1)) = Γ t * Γ (K0 + 1) := hΓ_shift t (K0 + 1)
  have h1r_le : 1 + (259 / 256 : ℝ) * μ * η ≤ Γ (K0 + 1) := by
    calc 1 + (259 / 256 : ℝ) * μ * η = Γ 1 := (pow_one _).symm
      _ ≤ Γ (K0 + 1) := hΓ_mono (by omega)
  have hquad_le : (1 + (κ u : ℝ) / 2) * η * (ζ ^ 2 + 8 * Lbar ^ 2) +
      ((3 / 2 : ℝ) * (K0 : ℝ) + (K0 : ℝ)) * η * Lbar ^ 2 ≤ (3 / 8 : ℝ) * μ := by
    have hκu_le : κ u ≤ K0 := min_le_right _ _
    have hκu_r : (κ u : ℝ) ≤ (K0 : ℝ) := Nat.cast_le.mpr hκu_le
    have h1 : (1 + (κ u : ℝ) / 2) * η * (ζ ^ 2 + 8 * Lbar ^ 2) +
        ((3 / 2 : ℝ) * (K0 : ℝ) + (K0 : ℝ)) * η * Lbar ^ 2 ≤
        η * ((1 + (K0 : ℝ) / 2) * ζ ^ 2 + (8 + (13 / 2 : ℝ) * (K0 : ℝ)) * Lbar ^ 2) := by
      have hsub : (1 + (κ u : ℝ) / 2) * (ζ ^ 2 + 8 * Lbar ^ 2) ≤
          (1 + (K0 : ℝ) / 2) * (ζ ^ 2 + 8 * Lbar ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hsub hη0
      linarith
    have h2 : η * ((1 + (K0 : ℝ) / 2) * ζ ^ 2 + (8 + (13 / 2 : ℝ) * (K0 : ℝ)) * Lbar ^ 2) ≤
        (3 / 8 : ℝ) * μ := by
      rcases le_or_gt 1 αk with hα_ge | hα_lt
      · have hc1 : 1 + (K0 : ℝ) / 2 ≤ αk + 1 := by linarith
        have hc2 : 8 + (13 / 2 : ℝ) * (K0 : ℝ) ≤ 16 * (αk + 1) := by linarith
        have hsum_le : (1 + (K0 : ℝ) / 2) * ζ ^ 2 + (8 + (13 / 2 : ℝ) * (K0 : ℝ)) * Lbar ^ 2 ≤
            (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2) := by
          have ha := mul_le_mul_of_nonneg_right hc1 (sq_nonneg ζ)
          have hb := mul_le_mul_of_nonneg_right hc2 (sq_nonneg Lbar)
          linarith
        have ha1 : αk + 1 ≠ 0 := by linarith
        have hd1 : ζ ^ 2 + 16 * Lbar ^ 2 ≠ 0 := hden_pos.ne'
        calc η * ((1 + (K0 : ℝ) / 2) * ζ ^ 2 + (8 + (13 / 2 : ℝ) * (K0 : ℝ)) * Lbar ^ 2)
            ≤ (3 * μ / (8 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) *
                ((αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2)) :=
              mul_le_mul hη2 hsum_le (by positivity) (by positivity)
          _ = (3 * μ / 8) / ((αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2)) *
                ((αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2)) := by
              rw [mul_assoc 8 (αk + 1) _, ← div_div]
          _ = 3 * μ / 8 := div_mul_cancel₀ _ (mul_ne_zero ha1 hd1)
          _ = (3 / 8 : ℝ) * μ := by ring
      · have hK0_eq : K0 = 0 ∨ K0 = 1 := by
          have hlt : (K0 : ℝ) < 2 := by linarith
          have hlt_nat : K0 < 2 := by exact_mod_cast hlt
          omega
        have hc1 : 1 + (K0 : ℝ) / 2 ≤ 2 := by rcases hK0_eq with rfl | rfl <;> norm_num
        have hc2 : 8 + (13 / 2 : ℝ) * (K0 : ℝ) ≤ 32 := by rcases hK0_eq with rfl | rfl <;> norm_num
        have hsum_le : (1 + (K0 : ℝ) / 2) * ζ ^ 2 + (8 + (13 / 2 : ℝ) * (K0 : ℝ)) * Lbar ^ 2 ≤
            2 * (ζ ^ 2 + 16 * Lbar ^ 2) := by
          have ha := mul_le_mul_of_nonneg_right hc1 (sq_nonneg ζ)
          have hb := mul_le_mul_of_nonneg_right hc2 (sq_nonneg Lbar)
          linarith
        have hd1 : ζ ^ 2 + 16 * Lbar ^ 2 ≠ 0 := hden_pos.ne'
        calc η * ((1 + (K0 : ℝ) / 2) * ζ ^ 2 + (8 + (13 / 2 : ℝ) * (K0 : ℝ)) * Lbar ^ 2)
            ≤ (3 * μ / (16 * (ζ ^ 2 + 16 * Lbar ^ 2))) * (2 * (ζ ^ 2 + 16 * Lbar ^ 2)) :=
              mul_le_mul hη1 hsum_le (by positivity) (by positivity)
          _ = ((3 * μ / 16) * 2) * ((ζ ^ 2 + 16 * Lbar ^ 2) / (ζ ^ 2 + 16 * Lbar ^ 2)) := by
              rw [← div_div]; ring
          _ = (3 / 8 : ℝ) * μ := by rw [div_self hd1]; ring
    exact h1.trans h2
  have hcoeff_comb :
      ((1 + (κ u : ℝ) / 2) * η * (ζ ^ 2 + 8 * Lbar ^ 2) +
        ((3 / 2 : ℝ) * (K0 : ℝ) + (K0 : ℝ)) * η * Lbar ^ 2 + μ / 18) * Γ (K0 + 1) +
        η * Lbar ^ 2 ≤ (253 / 512 : ℝ) * μ := by
    have hbr : (1 + (κ u : ℝ) / 2) * η * (ζ ^ 2 + 8 * Lbar ^ 2) +
        ((3 / 2 : ℝ) * (K0 : ℝ) + (K0 : ℝ)) * η * Lbar ^ 2 + μ / 18 ≤
        (3 / 8 + 1 / 18 : ℝ) * μ := by linarith
    have hmul : ((1 + (κ u : ℝ) / 2) * η * (ζ ^ 2 + 8 * Lbar ^ 2) +
        ((3 / 2 : ℝ) * (K0 : ℝ) + (K0 : ℝ)) * η * Lbar ^ 2 + μ / 18) * Γ (K0 + 1) ≤
        ((3 / 8 + 1 / 18 : ℝ) * μ) * (33545 / 31991) :=
      mul_le_mul hbr hΓ_K1 (h1r_nn (K0 + 1)) (by positivity)
    nlinarith
  have hG_le :
      merCoeffG C Lbar ζ μ η ρ τk T_k K0 u ≤
        Γ t * ((1 / 2 : ℝ) + (259 / 512 : ℝ) * μ * η +
          η * (((1 + (κ u : ℝ) / 2) * η * (ζ ^ 2 + 8 * Lbar ^ 2) +
            ((3 / 2 : ℝ) * (K0 : ℝ) + (K0 : ℝ)) * η * Lbar ^ 2 + μ / 18) *
            Γ (K0 + 1))) := by
    dsimp only [merCoeffG]
    change (1 / 2 + (1 + (κ u : ℝ) / 2) * η ^ 2 * (ζ ^ 2 + 8 * Lbar ^ 2) +
        (if κ u = 0 then η * C * ρ ^ (τk - 1) else 0)) * Γ u +
        ∑ m ∈ (Finset.Icc (u + 1) T_k).filter (fun m ↦ m - κ m ≤ u),
          3 / 2 * η ^ 2 * Lbar ^ 2 * Γ m +
        ∑ m ∈ (Finset.Icc (u + 1) T_k).filter (fun m ↦ m - κ m = u),
          (η * C * ρ ^ ((κ m + 1) * τk - 1) + (κ m : ℝ) * η ^ 2 * Lbar ^ 2) * Γ m ≤ _
    have hfirst : (1 / 2 : ℝ) * Γ u = Γ t * ((1 / 2 : ℝ) + (259 / 512 : ℝ) * μ * η) := by
      rw [hself]; ring
    have hself_nonvar : (1 + (κ u : ℝ) / 2) * η ^ 2 * (ζ ^ 2 + 8 * Lbar ^ 2) * Γ u ≤
        Γ t * (η * ((1 + (κ u : ℝ) / 2) * η * (ζ ^ 2 + 8 * Lbar ^ 2) * Γ (K0 + 1))) := by
      have h1 : (1 + (κ u : ℝ) / 2) * η ^ 2 * (ζ ^ 2 + 8 * Lbar ^ 2) * Γ u =
          Γ t * (η * ((1 + (κ u : ℝ) / 2) * η * (ζ ^ 2 + 8 * Lbar ^ 2) *
            (1 + (259 / 256 : ℝ) * μ * η))) := by rw [hself]; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h1r_le
            (mul_nonneg (mul_nonneg (by positivity) hη0) (by positivity))) hη0) hΓt_nn
    have hmix_combined :
        (if κ u = 0 then η * C * ρ ^ (τk - 1) else 0) * Γ u +
          (if K0 = 0 then (0 : ℝ) else η * (μ / 18)) * Γ (t + (K0 + 1)) ≤
        Γ t * (η * (μ / 18) * Γ (K0 + 1)) := by
      have h1 : Γ u ≤ Γ (t + (K0 + 1)) := hΓ_mono (by omega)
      have hself_nn : 0 ≤ (if κ u = 0 then η * C * ρ ^ (τk - 1) else 0) := by
        split_ifs
        · exact mul_nonneg (mul_nonneg hη0 hC) (pow_nonneg hρ0.le _)
        · exact le_rfl
      have h2 := mul_le_mul_of_nonneg_left h1 hself_nn
      have h3 : ((if κ u = 0 then η * C * ρ ^ (τk - 1) else 0) +
          (if K0 = 0 then (0 : ℝ) else η * (μ / 18))) * Γ (t + (K0 + 1)) ≤
          (η * (μ / 18)) * Γ (t + (K0 + 1)) :=
        mul_le_mul_of_nonneg_right hself_mix_le (h1r_nn _)
      rw [hfut] at h2 h3 ⊢
      linarith
    have hquad_fut :
        (K0 : ℝ) * ((3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * Γ (t + (K0 + 1))) +
          ((K0 : ℝ) * η ^ 2 * Lbar ^ 2) * Γ (t + (K0 + 1)) =
        Γ t * (η * ((((3 / 2 : ℝ) * (K0 : ℝ) + (K0 : ℝ)) * η * Lbar ^ 2) *
          Γ (K0 + 1))) := by rw [hfut]; ring
    linarith
  have hA_eq : merCoeffA Lbar μ η t =
      Γ t * ((1 / 2 : ℝ) + (259 / 512 : ℝ) * μ * η +
        η * ((253 / 512 : ℝ) * μ - η * Lbar ^ 2)) := by
    simp only [merCoeffA_def]; ring
  rw [hA_eq]
  refine hG_le.trans (mul_le_mul_of_nonneg_left ?_ hΓt_nn)
  have hη_coeff := mul_le_mul_of_nonneg_left hcoeff_comb hη0
  linarith

end RecursionAndStepSize

end Papers.arxiv_2601_01502
