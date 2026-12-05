module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Murari, Erik Jansson, Chris Budd OBE,
   and Carola-Bibiane Schönlieb, "Learning piecewise-smooth dynamical systems", arXiv:2608.19785,
   https://arxiv.org/abs/2608.19785. Original paper copyright (c) 2026 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2608_19785.VelocityEstimators

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Independence.InfinitePi

/-!
# Velocity-Jump Detectability, Erratum Witness, and RANSAC Iteration Bounds

Formalizes the Section 4.1 detectability proposition, a concrete Gaussian transversal-crossing
detectability witness, the counterexample and repaired identity for the omitted curvature term in
line 599 of Section 4.1, and the Appendix A RANSAC hypergeometric probability and iteration-count
bounds from Davide Murari, Erik Jansson, Chris Budd OBE, and Carola-Bibiane Schönlieb, *Learning
piecewise-smooth dynamical systems* (`arXiv:2608.19785`, dated `2026-08-20`).

## Main declarations

- **Detectability proposition, witness, and proof-line-599 erratum**:
  `Papers.arxiv_2608_19785.detectabilityR`,
  `Papers.arxiv_2608_19785.detectabilityAlpha`,
  `Papers.arxiv_2608_19785.detectabilityBeta`,
  `Papers.arxiv_2608_19785.detectability_mu1_identity_repair`,
  `Papers.arxiv_2608_19785.detectability_proposition`,
  `Papers.arxiv_2608_19785.transversalCrossingWitness_detectable`,
  `Papers.arxiv_2608_19785.erratum_line599_counterexample`.
- **Appendix A RANSAC probability and iteration bound**:
  `Papers.arxiv_2608_19785.ransacSingleDrawSuccessProb`,
  `Papers.arxiv_2608_19785.ransacAllMissProb`,
  `Papers.arxiv_2608_19785.ransacSuccessProb`,
  `Papers.arxiv_2608_19785.card_filter_subset_powersetCard`,
  `Papers.arxiv_2608_19785.ransacSingleDrawSuccessProb_eq_ratio`,
  `Papers.arxiv_2608_19785.ransacSuccessProb_ge_iff`.

## Source correspondence

From `arXiv:2608.19785` (`arXiv:2608.19785`, dated `2026-08-20`):
- Detectability Proposition (`mainArxiv.tex:553-615`): `detectabilityR`, `detectabilityAlpha`,
  `detectabilityBeta`, `detectability_proposition`, `transversalCrossingWitness_detectable`.
- Section 4.1 proof discrepancy (`mainArxiv.tex:599`): `erratum_line599_counterexample`,
  `detectability_mu1_identity_repair`.
- Appendix A (`appendix.tex:1-16`): `ransacSingleDrawSuccessProb`,
  `ransacAllMissProb`, `ransacSuccessProb`, `card_filter_subset_powersetCard`,
  `ransacSingleDrawSuccessProb_eq_ratio`, `ransacSuccessProb_ge_iff`.

## Formalization Notes

- `mainArxiv.tex:599`: `erratum_line599_counterexample` and `detectability_mu1_identity_repair`
  (the second equality drops `μ₂`; see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2608_19785

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace NNReal Topology

/-! ### 1. Section 4.1 Detectability Proposition, Crossing Witness, and Erratum Witness/Repair -/

section Detectability

private lemma norm_taylor_remainder_one_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : ContDiff ℝ 2 f) {M : ℝ}
    (hM : ∀ t, ‖iteratedDeriv 2 f t‖ ≤ M) (x₀ x : ℝ) :
    ‖f x - (f x₀ + (x - x₀) • deriv f x₀)‖ ≤ (M / 2) * (x - x₀) ^ 2 := by
  rcases eq_or_ne x₀ x with rfl | hne
  · simp
  · have hrem := taylor_integral_remainder (n := 1) (x := x) (x₀ := x₀) hf.contDiffOn
    have hu : UniqueDiffOn ℝ (uIcc x₀ x) := uniqueDiffOn_uIcc hne
    have htaylor : taylorWithinEval f 1 (uIcc x₀ x) x₀ x = f x₀ + (x - x₀) • deriv f x₀ := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
      have hd1 : iteratedDerivWithin 1 f (uIcc x₀ x) x₀ = deriv f x₀ := by
        rw [iteratedDerivWithin_eq_iteratedDeriv hu
          (hf.contDiffAt.of_le (by norm_num)) left_mem_uIcc, iteratedDeriv_one]
      simp [hd1]
    have hcongr : ∫ t in x₀..x, ((x - t) ^ 1 / (Nat.factorial 1 : ℝ)) •
          iteratedDerivWithin 2 f (uIcc x₀ x) t =
        ∫ t in x₀..x, (x - t) • iteratedDeriv 2 f t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [pow_one, Nat.factorial_one, Nat.cast_one, div_one,
        iteratedDerivWithin_eq_iteratedDeriv hu hf.contDiffAt ht]
    rw [htaylor, hcongr] at hrem
    rw [hrem]
    have hcont_f2 : Continuous (iteratedDeriv 2 f) :=
      hf.continuous_iteratedDeriv 2 (by norm_num)
    rcases le_total x₀ x with hle | hle
    · have hint1 : IntervalIntegrable (fun t ↦ ‖(x - t) • iteratedDeriv 2 f t‖) volume x₀ x :=
        ((continuous_const.sub continuous_id).smul hcont_f2).norm.intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun t ↦ M * (x - t)) volume x₀ x :=
        (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _
      have hmono : ∫ t in x₀..x, ‖(x - t) • iteratedDeriv 2 f t‖ ≤
          ∫ t in x₀..x, M * (x - t) := by
        refine intervalIntegral.integral_mono_on hle hint1 hint2 fun t ht ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
        exact mul_le_mul_of_nonneg_left (hM t) (sub_nonneg.mpr ht.2) |>.trans_eq (mul_comm _ _)
      have hanti : ∫ t in x₀..x, M * (x - t) = (M / 2) * (x - x₀) ^ 2 := by
        have hderiv : ∀ t ∈ uIcc x₀ x,
            HasDerivAt (fun s ↦ -(M / 2) * (x - s) ^ 2) (M * (x - t)) t := fun t _ ↦ by
          have hd := ((hasDerivAt_id t).const_sub x).pow 2 |>.const_mul (-(M / 2))
          convert hd using 1
          · ext s; simp only [id_eq, Pi.pow_apply]
          · simp only [id_eq]; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
        ring
      exact (intervalIntegral.norm_integral_le_integral_norm hle).trans (hmono.trans_eq hanti)
    · rw [intervalIntegral.integral_symm x x₀, norm_neg]
      have hint1 : IntervalIntegrable (fun t ↦ ‖(x - t) • iteratedDeriv 2 f t‖) volume x x₀ :=
        ((continuous_const.sub continuous_id).smul hcont_f2).norm.intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun t ↦ M * (t - x)) volume x x₀ :=
        (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _
      have hmono : ∫ t in x..x₀, ‖(x - t) • iteratedDeriv 2 f t‖ ≤
          ∫ t in x..x₀, M * (t - x) := by
        refine intervalIntegral.integral_mono_on hle hint1 hint2 fun t ht ↦ ?_
        rw [norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr ht.1), neg_sub]
        exact mul_le_mul_of_nonneg_left (hM t) (sub_nonneg.mpr ht.1) |>.trans_eq (mul_comm _ _)
      have hanti : ∫ t in x..x₀, M * (t - x) = (M / 2) * (x - x₀) ^ 2 := by
        have hderiv : ∀ t ∈ uIcc x x₀,
            HasDerivAt (fun s ↦ (M / 2) * (s - x) ^ 2) (M * (t - x)) t := fun t _ ↦ by
          have hd := ((hasDerivAt_id t).sub_const x).pow 2 |>.const_mul (M / 2)
          convert hd using 1
          · ext s; simp only [id_eq, Pi.pow_apply]
          · simp only [id_eq]; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
        ring
      exact (intervalIntegral.norm_integral_le_integral_norm hle).trans (hmono.trans_eq hanti)

/-- Post-crossing linear ramp factor `R = ∑_{k=-r}^{r+1} c_k max(t_{j+k} - τ, 0)`
(`mainArxiv.tex:560`). -/
noncomputable def detectabilityR (r : ℕ) (w : ℤ → ℝ) (t₀ h τ : ℝ) (j : ℤ) : ℝ :=
  ∑ k ∈ jumpStencilIndexSet r, jumpWeights r w k * max (t₀ + ((j + k : ℤ) : ℝ) * h - τ) 0

/-- Post-crossing quadratic Taylor remainder bound `α = M ∑_{t_{j+k} > τ} |c_k| (t_{j+k} - τ)^2`
(`mainArxiv.tex:560`). -/
noncomputable def detectabilityAlpha (r : ℕ) (w : ℤ → ℝ) (t₀ h τ M : ℝ) (j : ℤ) : ℝ :=
  M * ∑ k ∈ (jumpStencilIndexSet r).filter (fun k ↦ τ < t₀ + ((j + k : ℤ) : ℝ) * h),
    |jumpWeights r w k| * (t₀ + ((j + k : ℤ) : ℝ) * h - τ) ^ 2

/-- Smooth curvature Taylor remainder bound `β = (M / 2) ∑_{k=-r}^{r+1} |c_k| (t_{j+k} - t_j)^2`
(`mainArxiv.tex:560`). -/
noncomputable def detectabilityBeta (r : ℕ) (w : ℤ → ℝ) (h M : ℝ) : ℝ :=
  (M / 2) * ∑ k ∈ jumpStencilIndexSet r, |jumpWeights r w k| * ((k : ℝ) * h) ^ 2

/-- Exact algebraic decomposition of the mean jump difference `μ₁ - μ₂ = κ R e + ∑ c_k ϱ_k`
(repaired Section 4.1 proof line 599 identity). -/
theorem detectability_mu1_identity_repair {d : ℕ} (r : ℕ) (w : ℤ → ℝ) (t₀ h τ : ℝ) (j : ℤ)
    (xPlus xMinus : ℝ → EuclideanSpace ℝ (Fin d)) (κ : ℝ) (e : EuclideanSpace ℝ (Fin d)) :
    let xSwitch := fun t : ℝ ↦ if τ < t then xPlus t else xMinus t
    let μ₁ := ∑ k ∈ jumpStencilIndexSet r, jumpWeights r w k • xSwitch (t₀ + ((j + k : ℤ) : ℝ) * h)
    let μ₂ := ∑ k ∈ jumpStencilIndexSet r, jumpWeights r w k • xMinus (t₀ + ((j + k : ℤ) : ℝ) * h)
    let ϱk := fun k : ℤ ↦ (xPlus (t₀ + ((j + k : ℤ) : ℝ) * h) -
        xMinus (t₀ + ((j + k : ℤ) : ℝ) * h)) -
      ((t₀ + ((j + k : ℤ) : ℝ) * h) - τ) • (κ • e)
    μ₁ = μ₂ + (κ * detectabilityR r w t₀ h τ j) • e +
      ∑ k ∈ (jumpStencilIndexSet r).filter (fun k ↦ τ < t₀ + ((j + k : ℤ) : ℝ) * h),
        jumpWeights r w k • ϱk k := by
  classical
  dsimp only
  set S_post := (jumpStencilIndexSet r).filter (fun k ↦ τ < t₀ + ((j + k : ℤ) : ℝ) * h)
  have hdiff :
      (∑ k ∈ jumpStencilIndexSet r,
          jumpWeights r w k •
            (if τ < t₀ + ((j + k : ℤ) : ℝ) * h then xPlus (t₀ + ((j + k : ℤ) : ℝ) * h)
              else xMinus (t₀ + ((j + k : ℤ) : ℝ) * h))) -
        (∑ k ∈ jumpStencilIndexSet r,
          jumpWeights r w k • xMinus (t₀ + ((j + k : ℤ) : ℝ) * h)) =
      ∑ k ∈ S_post, jumpWeights r w k •
        (xPlus (t₀ + ((j + k : ℤ) : ℝ) * h) - xMinus (t₀ + ((j + k : ℤ) : ℝ) * h)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : τ < t₀ + ((j + k : ℤ) : ℝ) * h
    · simp only [hk, ↓reduceIte, smul_sub]
    · simp only [hk, ↓reduceIte, sub_self]
  have hR_post :
      (κ * detectabilityR r w t₀ h τ j) • e =
        ∑ k ∈ S_post, jumpWeights r w k • ((t₀ + ((j + k : ℤ) : ℝ) * h - τ) • (κ • e)) := by
    dsimp only [detectabilityR]
    rw [Finset.mul_sum, Finset.sum_smul]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : τ < t₀ + ((j + k : ℤ) : ℝ) * h
    · have hmax : max (t₀ + ((j + k : ℤ) : ℝ) * h - τ) 0 = t₀ + ((j + k : ℤ) : ℝ) * h - τ :=
        max_eq_left (sub_pos.mpr hk).le
      simp only [hk, ↓reduceIte, hmax, smul_smul]
      ring_nf
    · have hmax : max (t₀ + ((j + k : ℤ) : ℝ) * h - τ) 0 = 0 :=
        max_eq_right (sub_nonpos.mpr (not_lt.mp hk))
      simp only [hk, ↓reduceIte, hmax, mul_zero, zero_smul]
  have hcombine :
      ∑ k ∈ S_post, jumpWeights r w k •
        (xPlus (t₀ + ((j + k : ℤ) : ℝ) * h) - xMinus (t₀ + ((j + k : ℤ) : ℝ) * h)) =
      (κ * detectabilityR r w t₀ h τ j) • e +
        ∑ k ∈ S_post, jumpWeights r w k •
          ((xPlus (t₀ + ((j + k : ℤ) : ℝ) * h) - xMinus (t₀ + ((j + k : ℤ) : ℝ) * h)) -
            (t₀ + ((j + k : ℤ) : ℝ) * h - τ) • (κ • e)) := by
    rw [hR_post, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← smul_add, add_sub_cancel]
  rw [eq_add_of_sub_eq (hdiff.trans hcombine)]
  abel

/-- **Detectability of velocity jumps across a hyperplane** (Section 4.1 Proposition,
`mainArxiv.tex:553-615`). -/
theorem detectability_proposition {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (r : ℕ) {h : ℝ} {w : ℤ → ℝ}
    (hw : IsConsistentVelocityWeights r h w) (S : HyperplaneSwitching d)
    (xPlus xMinus : ℝ → EuclideanSpace ℝ (Fin d)) {τ t₀ M κ σ : ℝ}
    (hp : xMinus τ = xPlus τ)
    (hxPlus_deriv : ∀ t, HasDerivAt xPlus (S.fPlus (xPlus t) t) t)
    (hxMinus_deriv : ∀ t, HasDerivAt xMinus (S.fMinus (xMinus t) t) t)
    (hc2Plus : ContDiff ℝ 2 xPlus) (hc2Minus : ContDiff ℝ 2 xMinus)
    (hMPlus : ∀ t, ‖iteratedDeriv 2 xPlus t‖ ≤ M)
    (hMMinus : ∀ t, ‖iteratedDeriv 2 xMinus t‖ ≤ M)
    {e : EuclideanSpace ℝ (Fin d)} (hκ : 0 < κ) (he : ‖e‖ = 1)
    (hjump : S.fPlus (xMinus τ) τ - S.fMinus (xMinus τ) τ = κ • e)
    (hσ : 0 ≤ σ) {j : ℤ} {η : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (hind : iIndepFun η P)
    (hlaw : ∀ k ∈ jumpStencilIndexSet r, HasLaw (η (j + k))
      (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P) :
    let tGrid := fun k : ℤ ↦ t₀ + (k : ℝ) * h
    let xSwitch := fun t : ℝ ↦ if τ < t then xPlus t else xMinus t
    let Δ₁ := fun ω ↦ velocityJumpEstimate r w (fun k ↦ xSwitch (tGrid k) + η k ω) j
    let Δ₂ := fun ω ↦ velocityJumpEstimate r w (fun k ↦ xMinus (tGrid k) + η k ω) j
    let μ₁ := ∑ k ∈ jumpStencilIndexSet r, jumpWeights r w k • xSwitch (tGrid (j + k))
    let μ₂ := ∑ k ∈ jumpStencilIndexSet r, jumpWeights r w k • xMinus (tGrid (j + k))
    let cSq := ∑ k ∈ jumpStencilIndexSet r, jumpWeights r w k ^ 2
    let R := detectabilityR r w t₀ h τ j
    let α := detectabilityAlpha r w t₀ h τ M j
    let β := detectabilityBeta r w h M
    HasLaw Δ₁ (multivariateGaussian μ₁ ((σ ^ 2 * cSq) • (1 : Matrix (Fin d) (Fin d) ℝ))) P ∧
      HasLaw Δ₂ (multivariateGaussian μ₂ ((σ ^ 2 * cSq) • (1 : Matrix (Fin d) (Fin d) ℝ))) P ∧
      ‖μ₂‖ ≤ β ∧
      (∃ ϱ : EuclideanSpace ℝ (Fin d), μ₁ - μ₂ = (κ * R) • e + ϱ ∧ ‖ϱ‖ ≤ α) ∧
      κ * |R| - β - α ≤ ∫ ω, ‖Δ₁ ω‖ ∂P ∧
      ∫ ω, ‖Δ₂ ω‖ ∂P ≤ β + σ * Real.sqrt cSq * Real.sqrt (d : ℝ) ∧
      (2 * β + α + σ * Real.sqrt cSq * Real.sqrt (d : ℝ) < κ * |R| →
        ∫ ω, ‖Δ₂ ω‖ ∂P < ∫ ω, ‖Δ₁ ω‖ ∂P) := by
  classical
  dsimp only
  set tGrid := fun k : ℤ ↦ t₀ + (k : ℝ) * h
  set xSwitch := fun t : ℝ ↦ if τ < t then xPlus t else xMinus t
  set Δ₁ := fun ω ↦ velocityJumpEstimate r w (fun k ↦ xSwitch (tGrid k) + η k ω) j
  set Δ₂ := fun ω ↦ velocityJumpEstimate r w (fun k ↦ xMinus (tGrid k) + η k ω) j
  set μ₁ := ∑ k ∈ jumpStencilIndexSet r, jumpWeights r w k • xSwitch (tGrid (j + k))
  set μ₂ := ∑ k ∈ jumpStencilIndexSet r, jumpWeights r w k • xMinus (tGrid (j + k))
  set cSq := ∑ k ∈ jumpStencilIndexSet r, jumpWeights r w k ^ 2
  set R := detectabilityR r w t₀ h τ j
  set α := detectabilityAlpha r w t₀ h τ M j
  set β := detectabilityBeta r w h M
  have hind_shift : iIndepFun (fun k ω ↦ η (j + k) ω) P :=
    hind.precomp (g := fun k : ℤ ↦ j + k) fun _ _ hab ↦ add_left_cancel hab
  have hΔ₁_eq : Δ₁ = fun ω ↦ μ₁ + ∑ k ∈ jumpStencilIndexSet r, jumpWeights r w k • η (j + k) ω := by
    ext ω i
    dsimp only [Δ₁]
    rw [velocityJumpEstimate_eq_sum]
    simp only [smul_add, Finset.sum_add_distrib]
    rfl
  have hΔ₂_eq : Δ₂ = fun ω ↦ μ₂ + ∑ k ∈ jumpStencilIndexSet r, jumpWeights r w k • η (j + k) ω := by
    ext ω i
    dsimp only [Δ₂]
    rw [velocityJumpEstimate_eq_sum]
    simp only [smul_add, Finset.sum_add_distrib]
    rfl
  have hlaw₁ : HasLaw Δ₁
      (multivariateGaussian μ₁ ((σ ^ 2 * cSq) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
    rw [hΔ₁_eq]
    exact hasLaw_linearComb_multivariateGaussian (sq_nonneg σ) hind_shift hlaw (jumpWeights r w) μ₁
  have hlaw₂ : HasLaw Δ₂
      (multivariateGaussian μ₂ ((σ ^ 2 * cSq) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
    rw [hΔ₂_eq]
    exact hasLaw_linearComb_multivariateGaussian (sq_nonneg σ) hind_shift hlaw (jumpWeights r w) μ₂
  have hμ₂_le : ‖μ₂‖ ≤ β := by
    let tj := tGrid j
    let rk : ℤ → EuclideanSpace ℝ (Fin d) := fun k ↦
      xMinus (tGrid (j + k)) - (xMinus tj + ((k : ℝ) * h) • deriv xMinus tj)
    have hrk_bd : ∀ k : ℤ, ‖rk k‖ ≤ (M / 2) * ((k : ℝ) * h) ^ 2 := fun k ↦ by
      have hgrid : tGrid (j + k) - tj = (k : ℝ) * h := by
        dsimp only [tj, tGrid]; push_cast; ring
      simpa only [rk, hgrid] using norm_taylor_remainder_one_le hc2Minus hMMinus tj (tGrid (j + k))
    have hμ₂_rep : μ₂ = ∑ k ∈ jumpStencilIndexSet r, jumpWeights r w k • rk k := by
      have hsplit : ∀ k ∈ jumpStencilIndexSet r,
          jumpWeights r w k • xMinus (tGrid (j + k)) =
            jumpWeights r w k • xMinus tj +
              (jumpWeights r w k * ((k : ℝ) * h)) • deriv xMinus tj +
              jumpWeights r w k • rk k := by
        intro k _
        simp only [rk, smul_sub, smul_add, smul_smul]
        abel
      dsimp only [μ₂]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_smul, ← Finset.sum_smul, sum_jumpWeights_eq_zero r w,
        sum_jumpWeights_mul_eq_zero r h w hw, zero_smul, zero_smul, add_zero, zero_add]
    calc ‖μ₂‖ = ‖∑ k ∈ jumpStencilIndexSet r, jumpWeights r w k • rk k‖ := by rw [hμ₂_rep]
      _ ≤ ∑ k ∈ jumpStencilIndexSet r, ‖jumpWeights r w k • rk k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ jumpStencilIndexSet r, |jumpWeights r w k| * ((M / 2) * ((k : ℝ) * h) ^ 2) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hrk_bd k) (abs_nonneg _)
      _ = β := by
          dsimp only [β, detectabilityBeta]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  let diffFun : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ xPlus t - xMinus t
  have hdiff_c2 : ContDiff ℝ 2 diffFun := hc2Plus.sub hc2Minus
  have hdiff_2 : ∀ t, ‖iteratedDeriv 2 diffFun t‖ ≤ 2 * M := fun t ↦ by
    have hlin : iteratedDeriv 2 diffFun t =
        iteratedDeriv 2 xPlus t - iteratedDeriv 2 xMinus t := by
      have hp := (hc2Plus.contDiffAt (x := t)).of_le (le_refl 2)
      have hm := (hc2Minus.contDiffAt (x := t)).of_le (le_refl 2)
      simp only [diffFun]
      exact iteratedDeriv_sub hp hm
    rw [hlin]
    exact (norm_sub_le _ _).trans (by linarith [hMPlus t, hMMinus t])
  have hdiff_at_tau : diffFun τ = 0 := by simp [diffFun, hp]
  have hdiff_deriv_tau : deriv diffFun τ = κ • e := by
    have hp_d := (hxPlus_deriv τ).sub (hxMinus_deriv τ)
    change HasDerivAt diffFun _ τ at hp_d
    rw [hp_d.deriv, ← hp, hjump]
  let S_post := (jumpStencilIndexSet r).filter (fun k ↦ τ < tGrid (j + k))
  let ϱk : ℤ → EuclideanSpace ℝ (Fin d) := fun k ↦
    (xPlus (tGrid (j + k)) - xMinus (tGrid (j + k))) - (tGrid (j + k) - τ) • (κ • e)
  let ϱ : EuclideanSpace ℝ (Fin d) := ∑ k ∈ S_post, jumpWeights r w k • ϱk k
  have hμ₁_rep : μ₁ - μ₂ = (κ * R) • e + ϱ := by
    have hid := detectability_mu1_identity_repair r w t₀ h τ j xPlus xMinus κ e
    change μ₁ = μ₂ + (κ * R) • e + ϱ at hid
    rw [hid]
    abel
  have hϱ_le : ‖ϱ‖ ≤ α := by
    have hbd_k : ∀ k ∈ S_post, ‖ϱk k‖ ≤ M * (tGrid (j + k) - τ) ^ 2 := fun k _ ↦ by
      have hrem := norm_taylor_remainder_one_le hdiff_c2 hdiff_2 τ (tGrid (j + k))
      simpa only [ϱk, hdiff_at_tau, zero_add, hdiff_deriv_tau,
        show (2 * M) / 2 = M by ring] using hrem
    calc ‖ϱ‖ ≤ ∑ k ∈ S_post, ‖jumpWeights r w k • ϱk k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ S_post, |jumpWeights r w k| * (M * (tGrid (j + k) - τ) ^ 2) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hbd_k k hk) (abs_nonneg _)
      _ = α := by
          dsimp only [α, detectabilityAlpha, S_post, tGrid]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hE₁ : κ * |R| - β - α ≤ ∫ ω, ‖Δ₁ ω‖ ∂P := by
    have hnorm_tri : κ * |R| - β - α ≤ ‖μ₁‖ := by
      have hreord : μ₁ = (κ * R) • e + (μ₂ + ϱ) := by
        rw [sub_eq_iff_eq_add.mp hμ₁_rep]
        abel
      have hmain : ‖(κ * R) • e‖ - ‖μ₂ + ϱ‖ ≤ ‖μ₁‖ := by
        have h1 := norm_add_le ((κ * R) • e + (μ₂ + ϱ)) (-(μ₂ + ϱ))
        rw [show ((κ * R) • e + (μ₂ + ϱ)) + (-(μ₂ + ϱ)) = (κ * R) • e by abel,
          norm_neg, ← hreord] at h1
        linarith
      have hkr : ‖(κ * R) • e‖ = κ * |R| := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hκ, he, mul_one]
      have hsub : ‖μ₂ + ϱ‖ ≤ β + α := (norm_add_le μ₂ ϱ).trans (add_le_add hμ₂_le hϱ_le)
      linarith
    exact hnorm_tri.trans (norm_integral_le_integral_norm_hasLaw hlaw₁)
  have hcSq_nonneg : 0 ≤ cSq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE₂ : ∫ ω, ‖Δ₂ ω‖ ∂P ≤ β + σ * Real.sqrt cSq * Real.sqrt (d : ℝ) := by
    have hbd := integral_norm_le_sqrt_multivariateGaussian (mul_nonneg (sq_nonneg σ) hcSq_nonneg)
      hlaw₂
    have hsqrt : Real.sqrt (σ ^ 2 * cSq) = σ * Real.sqrt cSq := by
      rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ]
    rw [hsqrt] at hbd
    exact hbd.trans (by linarith [hμ₂_le])
  refine ⟨hlaw₁, hlaw₂, hμ₂_le, ⟨ϱ, hμ₁_rep, hϱ_le⟩, hE₁, hE₂, fun hsep ↦ ?_⟩
  linarith

private lemma jumpWeights_centralDiff_eq (h : ℝ) :
    jumpWeights 1 (centralDiffWeights h) (-1) = 1 / (2 * h) ∧
      jumpWeights 1 (centralDiffWeights h) 0 = -(1 / (2 * h)) ∧
      jumpWeights 1 (centralDiffWeights h) 1 = -(1 / (2 * h)) ∧
      jumpWeights 1 (centralDiffWeights h) 2 = 1 / (2 * h) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl, jumpWeights_eq_left, centralDiffWeights_def]
    norm_num
  · rw [jumpWeights_eq_mid _ (by norm_num) (by norm_num), centralDiffWeights_def,
      centralDiffWeights_def]
    norm_num
  · rw [jumpWeights_eq_mid _ (by norm_num) (by norm_num), centralDiffWeights_def,
      centralDiffWeights_def]
    norm_num
  · rw [show (2 : ℤ) = ((1 : ℕ) : ℤ) + 1 from rfl, jumpWeights_eq_right, centralDiffWeights_def]
    norm_num

private lemma sum_jumpWeights_centralDiff {M : Type*} [AddCommGroup M] [Module ℝ M]
    (h : ℝ) (f : ℤ → M) :
    ∑ k ∈ jumpStencilIndexSet 1, jumpWeights 1 (centralDiffWeights h) k • f k =
      (1 / (2 * h)) • f (-1) - (1 / (2 * h)) • f 0 -
        (1 / (2 * h)) • f 1 + (1 / (2 * h)) • f 2 := by
  rcases jumpWeights_centralDiff_eq h with ⟨hcm1, hc0, hc1, hc2⟩
  have hset : jumpStencilIndexSet 1 = {-1, 0, 1, 2} := by
    rw [jumpStencilIndexSet_def]; decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, hcm1, hc0, hc1, hc2, neg_smul, neg_smul]
  abel

/-- Intended-domain transversal-crossing witness satisfying every deterministic and probabilistic
hypothesis of `detectability_proposition` (`d = 2`, `Σ = {x₀ = 0}`, i.i.d. isotropic Gaussian
noise at `σ = 1 / 100` on `Measure.infinitePi`), deriving the strict expected-jump separation
`∫ ω, ‖Δ₂ ω‖ ∂P < ∫ ω, ‖Δ₁ ω‖ ∂P` directly from `detectability_proposition`. -/
theorem transversalCrossingWitness_detectable :
    let S : HyperplaneSwitching 2 :=
      ⟨⟨vec2 1 0, 0⟩, fun _ _ ↦ vec2 2 0, fun _ _ ↦ vec2 1 0⟩
    let xPlus : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ vec2 (2 * (t - 1)) 0
    let xMinus : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ vec2 (t - 1) 0
    let w := centralDiffWeights (1 / 2)
    let σ : ℝ := 1 / 100
    let P : Measure (ℤ → EuclideanSpace ℝ (Fin 2)) :=
      Measure.infinitePi fun _ : ℤ ↦
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
          (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    let tGrid : ℤ → ℝ := fun k ↦ 0 + (k : ℝ) * (1 / 2)
    let xSwitch : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if (1 : ℝ) < t then xPlus t else xMinus t
    let Δ₁ := fun ω : ℤ → EuclideanSpace ℝ (Fin 2) ↦
      velocityJumpEstimate 1 w (fun k ↦ xSwitch (tGrid k) + ω k) 2
    let Δ₂ := fun ω : ℤ → EuclideanSpace ℝ (Fin 2) ↦
      velocityJumpEstimate 1 w (fun k ↦ xMinus (tGrid k) + ω k) 2
    S.hyperplane.eval (xMinus 1) = 0 ∧
      (∀ t < 1, S.hyperplane.eval (xMinus t) < 0) ∧
      (∀ t > 1, 0 < S.hyperplane.eval (xPlus t)) ∧
      IsCrossingAt S (xMinus 1) 1 ∧
      ∫ ω, ‖Δ₂ ω‖ ∂P < ∫ ω, ‖Δ₁ ω‖ ∂P := by
  dsimp only
  let S : HyperplaneSwitching 2 :=
    ⟨⟨vec2 1 0, 0⟩, fun _ _ ↦ vec2 2 0, fun _ _ ↦ vec2 1 0⟩
  let xPlus : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ vec2 (2 * (t - 1)) 0
  let xMinus : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ vec2 (t - 1) 0
  let w := centralDiffWeights (1 / 2)
  let σ : ℝ := 1 / 100
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
      (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  let P : Measure (ℤ → EuclideanSpace ℝ (Fin 2)) := Measure.infinitePi fun _ : ℤ ↦ μ₀
  have hS_eval : ∀ c : ℝ, S.hyperplane.eval (vec2 c 0) = c := fun c ↦ by
    simp [S, AffineHyperplane.eval_def, inner_vec2]
  have hxp_eq : xPlus = fun s ↦ (2 * (s - 1)) • EuclideanSpace.single (0 : Fin 2) 1 := by
    ext s i; fin_cases i <;> simp [xPlus]
  have hxm_eq : xMinus = fun s ↦ (s - 1) • EuclideanSpace.single (0 : Fin 2) 1 := by
    ext s i; fin_cases i <;> simp [xMinus]
  have hderivP : ∀ t, HasDerivAt xPlus (S.fPlus (xPlus t) t) t := fun t ↦ by
    rw [hxp_eq]
    change HasDerivAt (fun s ↦ (2 * (s - 1)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (vec2 2 0) t
    rw [show vec2 2 0 = (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) by
      ext i; fin_cases i <;> simp]
    exact (by simpa using ((hasDerivAt_id t).sub_const 1).const_mul (2 : ℝ) :
      HasDerivAt (fun s : ℝ ↦ 2 * (s - 1)) 2 t).smul_const _
  have hderivM : ∀ t, HasDerivAt xMinus (S.fMinus (xMinus t) t) t := fun t ↦ by
    rw [hxm_eq]
    change HasDerivAt (fun s ↦ (s - 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (vec2 1 0) t
    rw [show vec2 1 0 = (1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) by
      ext i; fin_cases i <;> simp]
    exact ((hasDerivAt_id t).sub_const 1).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hd2P : ∀ t, ‖iteratedDeriv 2 xPlus t‖ ≤ 0 := fun t ↦ by
    have h1 : iteratedDeriv 1 xPlus = fun _ ↦ vec2 2 0 := by
      funext s; rw [iteratedDeriv_one]; exact (hderivP s).deriv
    rw [iteratedDeriv_succ, h1]; simp
  have hd2M : ∀ t, ‖iteratedDeriv 2 xMinus t‖ ≤ 0 := fun t ↦ by
    have h1 : iteratedDeriv 1 xMinus = fun _ ↦ vec2 1 0 := by
      funext s; rw [iteratedDeriv_one]; exact (hderivM s).deriv
    rw [iteratedDeriv_succ, h1]; simp
  have he₀_norm : ‖vec2 1 0‖ = 1 := by
    have heq : vec2 1 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    simp [heq]
  have hjump : S.fPlus (xMinus 1) 1 - S.fMinus (xMinus 1) 1 = (1 : ℝ) • vec2 1 0 := by
    ext i; fin_cases i <;> simp [S]; norm_num
  have hR_val : detectabilityR 1 w 0 (1 / 2) 1 2 = 1 / 2 := by
    dsimp only [detectabilityR, w]
    have h := sum_jumpWeights_centralDiff (1 / 2)
      (fun k : ℤ ↦ max ((0 : ℝ) + ((2 + k : ℤ) : ℝ) * (1 / 2) - 1) 0)
    simpa [smul_eq_mul] using h.trans (by norm_num)
  have hcSq_val : ∑ k ∈ jumpStencilIndexSet 1, jumpWeights 1 w k ^ 2 = 4 := by
    rcases jumpWeights_centralDiff_eq (1 / 2) with ⟨hcm1, hc0, hc1, hc2⟩
    have hset : jumpStencilIndexSet 1 = {-1, 0, 1, 2} := by
      rw [jumpStencilIndexSet_def]; decide
    dsimp only [w]
    rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hcm1, hc0, hc1, hc2]
    norm_num
  have hind : iIndepFun (fun k (ω : ℤ → EuclideanSpace ℝ (Fin 2)) ↦ ω k) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℤ ↦ μ₀)
  have hlaw : ∀ k ∈ jumpStencilIndexSet 1,
      HasLaw (fun ω : ℤ → EuclideanSpace ℝ (Fin 2) ↦ ω (2 + k)) μ₀ P := fun k _ ↦
    ⟨(measurable_pi_apply (2 + k)).aemeasurable,
      Measure.infinitePi_map_eval (μ := fun _ : ℤ ↦ μ₀) (2 + k)⟩
  have hprop := detectability_proposition (P := P) 1
    (centralDiffWeights_isConsistent (h := 1 / 2) (by norm_num))
    S xPlus xMinus (τ := 1) (t₀ := 0) (M := 0) (κ := 1) (σ := σ)
    (by simp [xPlus, xMinus]) hderivP hderivM
    (by rw [hxp_eq]; fun_prop) (by rw [hxm_eq]; fun_prop) hd2P hd2M
    (e := vec2 1 0) (by norm_num) he₀_norm hjump (by norm_num [σ]) (j := 2) hind hlaw
  have hsep : 2 * detectabilityBeta 1 w (1 / 2) 0 + detectabilityAlpha 1 w 0 (1 / 2) 1 0 2 +
      σ * Real.sqrt (∑ k ∈ jumpStencilIndexSet 1, jumpWeights 1 w k ^ 2) * Real.sqrt (2 : ℝ) <
      1 * |detectabilityR 1 w 0 (1 / 2) 1 2| := by
    rw [hR_val, hcSq_val]
    simp only [detectabilityAlpha, detectabilityBeta, zero_mul, zero_add]
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt2 : Real.sqrt (2 : ℝ) < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [hsqrt4, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    dsimp only [σ]
    linarith
  refine ⟨by simpa [xMinus] using hS_eval (1 - 1),
    fun t ht ↦ by rw [hS_eval]; linarith,
    fun t ht ↦ by rw [hS_eval]; linarith, ?_, hprop.2.2.2.2.2.2 hsep⟩
  rw [isCrossingAt_iff, normalVelPlus_def, normalVelMinus_def]
  dsimp only [S]
  rw [inner_vec2, inner_vec2]
  norm_num

/-- **Section 4.1 proof line 599 erratum counterexample**: the second equality of line 599 in
`mainArxiv.tex` claims
`μ₁ = κ e R + ∑_{t_{j+k} > τ} c_k ϱ_k`, dropping the smooth curvature term `μ₂`. On the genuine
2D transversal-crossing trajectories `x⁻(t) = (2 t + t^2 / (1 + t^2)) e₀` and
`x⁺(t) = (3 t + t^2 / (1 + t^2)) e₀` across `Σ = {x₀ = 0}` satisfying all standing and
proposition assumptions (`M = 6`, `κ = 1`, `e = e₀`, `s(x⁻(t)) < 0` for `t < 0`, `s(x⁺(t)) > 0`
for `t > 0`, and `IsCrossingAt S (x⁻ 0) 0`), one has `μ₂ = (2/5) e₀ ≠ 0`, `R = 1/2`, `ϱ_k = 0`,
and `μ₁ = (9/10) e₀ ≠ (1/2) e₀`. -/
theorem erratum_line599_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 2) := vec2 1 0
    let g : ℝ → ℝ := fun t ↦ 2 * t + t ^ 2 / (1 + t ^ 2)
    let gp : ℝ → ℝ := fun t ↦ 2 + 2 * t / (1 + t ^ 2) ^ 2
    let S : HyperplaneSwitching 2 :=
      ⟨⟨e₀, 0⟩, fun _ t ↦ (gp t + 1) • e₀, fun _ t ↦ (gp t) • e₀⟩
    let xPlus : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (g t + t) • e₀
    let xMinus : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (g t) • e₀
    let w := centralDiffWeights 1
    let xSwitch := fun t : ℝ ↦ if (0 : ℝ) < t then xPlus t else xMinus t
    let μ₁ := ∑ k ∈ jumpStencilIndexSet 1, jumpWeights 1 w k • xSwitch (k : ℝ)
    let μ₂ := ∑ k ∈ jumpStencilIndexSet 1, jumpWeights 1 w k • xMinus (k : ℝ)
    let R := detectabilityR 1 w 0 1 0 0
    let ϱk := fun k : ℤ ↦ (xPlus (k : ℝ) - xMinus (k : ℝ)) - (k : ℝ) • ((1 : ℝ) • e₀)
    IsConsistentVelocityWeights 1 1 w ∧
      ‖S.hyperplane.normal‖ = 1 ∧
      S.hyperplane.eval (xMinus 0) = 0 ∧
      (∀ t < 0, S.hyperplane.eval (xMinus t) < 0) ∧
      (∀ t > 0, 0 < S.hyperplane.eval (xPlus t)) ∧
      IsCrossingAt S (xMinus 0) 0 ∧
      xMinus 0 = xPlus 0 ∧
      (∀ t, HasDerivAt xPlus (S.fPlus (xPlus t) t) t) ∧
      (∀ t, HasDerivAt xMinus (S.fMinus (xMinus t) t) t) ∧
      ContDiff ℝ 2 xPlus ∧ ContDiff ℝ 2 xMinus ∧
      (∀ t, ‖iteratedDeriv 2 xPlus t‖ ≤ 6) ∧
      (∀ t, ‖iteratedDeriv 2 xMinus t‖ ≤ 6) ∧
      ‖e₀‖ = 1 ∧
      S.fPlus (xMinus 0) 0 - S.fMinus (xMinus 0) 0 = (1 : ℝ) • e₀ ∧
      μ₂ = (2 / 5 : ℝ) • e₀ ∧ R = 1 / 2 ∧
      (∀ k, ϱk k = 0) ∧
      μ₁ = (9 / 10 : ℝ) • e₀ ∧
      μ₁ ≠ (1 * R) • e₀ +
        ∑ k ∈ (jumpStencilIndexSet 1).filter (fun k : ℤ ↦ (0 : ℝ) < k),
          jumpWeights 1 w k • ϱk k := by
  dsimp only
  set e₀ : EuclideanSpace ℝ (Fin 2) := vec2 1 0
  let g : ℝ → ℝ := fun t ↦ 2 * t + t ^ 2 / (1 + t ^ 2)
  let gp : ℝ → ℝ := fun t ↦ 2 + 2 * t / (1 + t ^ 2) ^ 2
  let gpp : ℝ → ℝ := fun t ↦ (2 - 6 * t ^ 2) / (1 + t ^ 2) ^ 3
  have he₀_norm : ‖e₀‖ = 1 := by
    have heq : e₀ = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [e₀]
    simp [heq]
  have hw := centralDiffWeights_isConsistent (h := 1) one_ne_zero
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (gp t) t := fun t ↦ by
    have hnum : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hq := hnum.div (hnum.const_add (1 : ℝ)) (by positivity : 1 + t ^ 2 ≠ 0)
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    convert hlin.add hq using 1
    simp only [gp]; field_simp; ring
  have hgp_deriv : ∀ t : ℝ, HasDerivAt gp (gpp t) t := fun t ↦ by
    have hnum : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hbase : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
    have hq := hnum.div (hbase.pow 2) (by positivity : (1 + t ^ 2) ^ 2 ≠ 0)
    convert hq.const_add (2 : ℝ) using 1
    simp only [gpp]
    have hpow : ((fun s : ℝ ↦ 1 + s ^ 2) ^ 2) t = (1 + t ^ 2) ^ 2 := rfl
    rw [hpow]
    field_simp
    ring
  have hderivP : ∀ t, HasDerivAt (fun s : ℝ ↦ (g s + s) • e₀) ((gp t + 1) • e₀) t := fun t ↦
    ((hg_deriv t).add (hasDerivAt_id t)).smul_const e₀
  have hderivM : ∀ t, HasDerivAt (fun s : ℝ ↦ (g s) • e₀) ((gp t) • e₀) t := fun t ↦
    (hg_deriv t).smul_const e₀
  have hc2_g : ContDiff ℝ 2 g :=
    (contDiff_const.mul contDiff_id).add
      ((contDiff_id.pow 2).div (contDiff_const.add (contDiff_id.pow 2)) fun s ↦ by positivity)
  have hc2P : ContDiff ℝ 2 (fun s : ℝ ↦ (g s + s) • e₀) :=
    (hc2_g.add contDiff_id).smul contDiff_const
  have hc2M : ContDiff ℝ 2 (fun s : ℝ ↦ (g s) • e₀) := hc2_g.smul contDiff_const
  have hgpp_bd : ∀ t : ℝ, |gpp t| ≤ 6 := fun t ↦ by
    dsimp only [gpp]
    have hden : 0 < (1 + t ^ 2) ^ 3 := by positivity
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden, abs_le]
    constructor <;> nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  have hd2P : ∀ t, ‖iteratedDeriv 2 (fun s : ℝ ↦ (g s + s) • e₀) t‖ ≤ 6 := fun t ↦ by
    have h1 : iteratedDeriv 1 (fun s : ℝ ↦ (g s + s) • e₀) = fun s ↦ (gp s + 1) • e₀ := by
      funext s; rw [iteratedDeriv_one]; exact (hderivP s).deriv
    rw [iteratedDeriv_succ, h1]
    have hd : HasDerivAt (fun s ↦ (gp s + 1) • e₀) ((gpp t) • e₀) t := by
      simpa using ((hgp_deriv t).add_const (1 : ℝ)).smul_const e₀
    rw [hd.deriv, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]; exact hgpp_bd t
  have hd2M : ∀ t, ‖iteratedDeriv 2 (fun s : ℝ ↦ (g s) • e₀) t‖ ≤ 6 := fun t ↦ by
    have h1 : iteratedDeriv 1 (fun s : ℝ ↦ (g s) • e₀) = fun s ↦ (gp s) • e₀ := by
      funext s; rw [iteratedDeriv_one]; exact (hderivM s).deriv
    rw [iteratedDeriv_succ, h1]
    have hd : HasDerivAt (fun s ↦ (gp s) • e₀) ((gpp t) • e₀) t := (hgp_deriv t).smul_const e₀
    rw [hd.deriv, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]; exact hgpp_bd t
  have heval_smul : ∀ c : ℝ, (⟨e₀, 0⟩ : AffineHyperplane 2).eval (c • e₀) = c := fun c ↦ by
    rw [AffineHyperplane.eval_def, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm]
    ring
  have hpre : ∀ t < 0, (⟨e₀, 0⟩ : AffineHyperplane 2).eval ((g t) • e₀) < 0 := fun t ht ↦ by
    rw [heval_smul]; dsimp only [g]
    have hden : 0 < 1 + t ^ 2 := by positivity
    rw [show 2 * t + t ^ 2 / (1 + t ^ 2) = t * (2 + 2 * t ^ 2 + t) / (1 + t ^ 2) by field_simp]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos ht (by nlinarith [sq_nonneg (t + 1 / 2)])) hden
  have hpost : ∀ t > 0, 0 < (⟨e₀, 0⟩ : AffineHyperplane 2).eval ((g t + t) • e₀) := fun t ht ↦ by
    rw [heval_smul]; dsimp only [g]; positivity
  have hcross : IsCrossingAt ⟨⟨e₀, 0⟩, fun _ t ↦ (gp t + 1) • e₀, fun _ t ↦ (gp t) • e₀⟩
      ((g 0) • e₀) 0 := by
    rw [isCrossingAt_iff, normalVelPlus_def, normalVelMinus_def]
    dsimp only
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm]
    norm_num [gp]
  have hμ₂ : ∑ k ∈ jumpStencilIndexSet 1,
      jumpWeights 1 (centralDiffWeights 1) k • (g (k : ℝ) • e₀) = (2 / 5 : ℝ) • e₀ := by
    rw [sum_jumpWeights_centralDiff 1 (fun k ↦ g (k : ℝ) • e₀)]; dsimp only [g]; norm_num; module
  have hR : detectabilityR 1 (centralDiffWeights 1) 0 1 0 0 = 1 / 2 := by
    dsimp only [detectabilityR]
    have h := sum_jumpWeights_centralDiff 1
      (fun k : ℤ ↦ max ((0 : ℝ) + ((0 + k : ℤ) : ℝ) * 1 - 0) 0)
    simpa [smul_eq_mul] using h.trans (by norm_num)
  have hϱk : ∀ k : ℤ,
      ((g (k : ℝ) + (k : ℝ)) • e₀ - g (k : ℝ) • e₀) - (k : ℝ) • ((1 : ℝ) • e₀) = 0 :=
    fun k ↦ by module
  have hμ₁ : ∑ k ∈ jumpStencilIndexSet 1, jumpWeights 1 (centralDiffWeights 1) k •
        (if (0 : ℝ) < (k : ℝ) then (g (k : ℝ) + (k : ℝ)) • e₀ else g (k : ℝ) • e₀) =
      (9 / 10 : ℝ) • e₀ := by
    rw [sum_jumpWeights_centralDiff 1
      (fun k : ℤ ↦ if (0 : ℝ) < (k : ℝ) then (g (k : ℝ) + (k : ℝ)) • e₀ else g (k : ℝ) • e₀)]
    dsimp only [g]; norm_num; module
  refine ⟨hw, he₀_norm, by simp [AffineHyperplane.eval_def], hpre, hpost, hcross, by simp,
    hderivP, hderivM, hc2P, hc2M, hd2P, hd2M, he₀_norm, by norm_num [gp]; module,
    hμ₂, hR, hϱk, hμ₁, ?_⟩
  rw [hμ₁, hR]
  have hsum0 : ∑ k ∈ (jumpStencilIndexSet 1).filter (fun k : ℤ ↦ (0 : ℝ) < k),
      jumpWeights 1 (centralDiffWeights 1) k •
        (((g (k : ℝ) + (k : ℝ)) • e₀ - g (k : ℝ) • e₀) - (k : ℝ) • ((1 : ℝ) • e₀)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hϱk k, smul_zero]
  rw [hsum0, add_zero]
  intro heq
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  simp [e₀] at hcoord; norm_num at hcoord

end Detectability

/-! ### 2. Appendix A: RANSAC Hypergeometric Probability and Iteration Bound (`app:ransaclinreg`) -/

section RansacBounds

/-- Probability `r = C(M_i, d) / C(M, d)` of drawing an all-inlier minimal sample of size `d`
without replacement (`appendix.tex:7-9`). -/
noncomputable def ransacSingleDrawSuccessProb (M Mᵢ d : ℕ) : ℝ :=
  (Nat.choose Mᵢ d : ℝ) / (Nat.choose M d : ℝ)

/-- Probability `(1 - r)^k` of failing to sample an all-inlier `d`-tuple across `k` independent
RANSAC iterations (`appendix.tex:10`). -/
def ransacAllMissProb (r : ℝ) (k : ℕ) : ℝ := (1 - r) ^ k

/-- Probability `1 - (1 - r)^k` that at least one of `k` RANSAC iterations draws an all-inlier
`d`-tuple (`appendix.tex:10`). -/
def ransacSuccessProb (r : ℝ) (k : ℕ) : ℝ := 1 - ransacAllMissProb r k

/-- Exact hypergeometric favorable-subset count (`appendix.tex:6-9`):
among all `d`-element subsets of candidate cloud `C`, the number contained in the inlier set
`I ⊆ C` (`#I = Mᵢ`) is `C(Mᵢ, d)`. -/
theorem card_filter_subset_powersetCard {α : Type*} [DecidableEq α]
    {C I : Finset α} (hIC : I ⊆ C) (d : ℕ) :
    ((C.powersetCard d).filter (· ⊆ I)).card = Nat.choose I.card d := by
  have heq : (C.powersetCard d).filter (· ⊆ I) = I.powersetCard d := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨_, hcard⟩, hsI⟩ ↦ ⟨hsI, hcard⟩,
      fun ⟨hsI, hcard⟩ ↦ ⟨⟨hsI.trans hIC, hcard⟩, hsI⟩⟩
  rw [heq, Finset.card_powersetCard]

/-- Ratio of favorable `d`-subsets to all `d`-subsets equals `ransacSingleDrawSuccessProb`. -/
theorem ransacSingleDrawSuccessProb_eq_ratio {α : Type*} [DecidableEq α]
    {C I : Finset α} (hIC : I ⊆ C) (d : ℕ) :
    (((C.powersetCard d).filter (· ⊆ I)).card : ℝ) / ((C.powersetCard d).card : ℝ) =
      ransacSingleDrawSuccessProb C.card I.card d := by
  rw [card_filter_subset_powersetCard hIC d, Finset.card_powersetCard]
  rfl

/-- `ransacSingleDrawSuccessProb` is always nonnegative. -/
theorem ransacSingleDrawSuccessProb_nonneg (M Mᵢ d : ℕ) :
    0 ≤ ransacSingleDrawSuccessProb M Mᵢ d :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `ransacSingleDrawSuccessProb` is at most `1` whenever `Mᵢ ≤ M`. -/
theorem ransacSingleDrawSuccessProb_le_one {M Mᵢ : ℕ} (h : Mᵢ ≤ M) (d : ℕ) :
    ransacSingleDrawSuccessProb M Mᵢ d ≤ 1 := by
  dsimp only [ransacSingleDrawSuccessProb]
  by_cases hzero : Nat.choose M d = 0
  · simp [hzero]
  · have hpos : (0 : ℝ) < (Nat.choose M d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
    rw [div_le_one hpos]
    exact_mod_cast Nat.choose_le_choose d h

/-- RANSAC iteration-count bound (`appendix.tex:11-14`): for `0 < r < 1` and `p < 1`,
`1 - (1 - r)^k ≥ p ↔ k ≥ log(1 - p) / log(1 - r)`. -/
theorem ransacSuccessProb_ge_iff {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hp1 : p < 1) (k : ℕ) :
    p ≤ ransacSuccessProb r k ↔ Real.log (1 - p) / Real.log (1 - r) ≤ (k : ℝ) := by
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1mr_lt : 1 - r < 1 := sub_lt_self 1 hr0
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hlog_r_neg : Real.log (1 - r) < 0 := Real.log_neg h1mr_pos h1mr_lt
  have hpow_pos : 0 < (1 - r) ^ k := pow_pos h1mr_pos k
  dsimp only [ransacSuccessProb, ransacAllMissProb]
  calc p ≤ 1 - (1 - r) ^ k
      ↔ (1 - r) ^ k ≤ 1 - p := by constructor <;> intro h <;> linarith
    _ ↔ Real.log ((1 - r) ^ k) ≤ Real.log (1 - p) :=
        (Real.log_le_log_iff hpow_pos h1mp_pos).symm
    _ ↔ (k : ℝ) * Real.log (1 - r) ≤ Real.log (1 - p) := by rw [Real.log_pow]
    _ ↔ Real.log (1 - p) / Real.log (1 - r) ≤ (k : ℝ) := by
        rw [div_le_iff_of_neg hlog_r_neg]

end RansacBounds

end Papers.arxiv_2608_19785
