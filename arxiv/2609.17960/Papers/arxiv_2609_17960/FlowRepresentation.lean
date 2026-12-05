module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phil Howlett, Brendan K Beare, "The natural
   components of an autoregressive time series on Banach space", arXiv:2609.17960,
   https://arxiv.org/abs/2609.17960. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17960.WeightedDifferences
public import Papers.arxiv_2609_17960.SpectralDecomposition
import Mathlib.Analysis.Analytic.Binomial

/-!
# Projected Recursions and Regular-Regime Natural Component Flows

Projected autoregressive recursions on each spectral subspace $X_\zeta$
($\zeta \in \mathbb{C} \setminus \{0\}$, $\zeta = \infty$, and $\zeta = 0$) together with the
forward and backward flow representations for regular isolated spectral points ($|\zeta| > 1$ and
$0 < |\zeta| < 1$) of an $\mathrm{AR}(1)$ time series on a complex Banach space (Appendix A,
Lemma 1, and Section 4, Theorem 1 `(i)–(ii)` of Howlett and Beare, `arXiv:2609.17960`).

## Main declarations

* Projected recursions (`sar:lem1`):
  `Papers.arxiv_2609_17960.projected_recursion_finite`,
  `Papers.arxiv_2609_17960.isAR1Solution_iff_projected_recursion_finite`,
  `Papers.arxiv_2609_17960.isAR1Solution_iff_projected_recursion_finite_bwd`,
  `Papers.arxiv_2609_17960.projected_recursion_infty`,
  `Papers.arxiv_2609_17960.isAR1Solution_iff_projected_recursion_infty`,
  `Papers.arxiv_2609_17960.projected_recursion_zero`, and
  `Papers.arxiv_2609_17960.isAR1Solution_iff_projected_recursion_zero`.
* Forward flow for $|\zeta| > 1$ (`mr:thm1` `(i)`):
  `Papers.arxiv_2609_17960.particularFlowGtOne`,
  `Papers.arxiv_2609_17960.particularFlowGtOne_eq_particularCumulation`,
  `Papers.arxiv_2609_17960.isSubexponentialSeries_particularFlowGtOne`, and
  `Papers.arxiv_2609_17960.flowRepresentation_gt_one`.
* Backward flow for $0 < |\zeta| < 1$ (`mr:thm1` `(ii)`):
  `Papers.arxiv_2609_17960.particularFlowLtOne`,
  `Papers.arxiv_2609_17960.particularFlowLtOne_eq_particularCumulation`,
  `Papers.arxiv_2609_17960.isSubexponentialSeries_particularFlowLtOne`, and
  `Papers.arxiv_2609_17960.flowRepresentation_lt_one`.

## Source correspondence

* Appendix A, Lemma 1 (`sar:lem1`): `projected_recursion_finite`, `projected_recursion_infty`,
  and `projected_recursion_zero`.
* Section 4, Theorem 1 (`mr:thm1` `(i)–(ii)`): `flowRepresentation_gt_one` and
  `flowRepresentation_lt_one`.
-/

@[expose] public section

open Complex Set Metric Filter Topology
open scoped Real NNReal ENNReal Topology

namespace Papers.arxiv_2609_17960

/-! ### 1. Private operator, recursion, and growth helpers -/

section Helpers

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private lemma IsSubexponentialSeries.congr_eq {E : Type*} [NormedAddCommGroup E]
    {x y : ℤ → E} (hx : IsSubexponentialSeries x) (h : ∀ t : ℤ, y t = x t) :
    IsSubexponentialSeries y := fun r hr =>
  (hx r hr).congr fun t => by rw [h t]

private lemma laurentCoeff_neg_one_comp_projY {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) :
    (laurentCoeff A₀ A₁ ζ (-1)).comp (projY A₀ A₁ ζ) = laurentCoeff A₀ A₁ ζ (-1) := by
  have h := laurentCoeff_mul_A₁_mul_laurentCoeff_neg_one hr hsub (-1)
  rwa [ite_eq_left (by decide)] at h

private lemma projX_comp_laurentCoeff_neg {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) (k : ℕ) :
    (projX A₀ A₁ ζ).comp (laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))) =
      laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ)) := by
  have h := laurentCoeff_neg_one_mul_A₁_mul_laurentCoeff hr hsub (-((k + 1 : ℕ) : ℤ))
  rwa [ite_eq_left (by omega)] at h

private lemma inftyLaurentCoeff_zero_comp_projYInfty {A₀ A₁ : X →L[ℂ] Y} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ) :
    (inftyLaurentCoeff A₀ A₁ 0).comp (projYInfty A₀ A₁) = inftyLaurentCoeff A₀ A₁ 0 := by
  have h := laurentCoeff_mul_A₁_mul_laurentCoeff_neg_one hr hsub (-1)
  rw [ite_eq_left (by decide)] at h
  exact h

private lemma propagatorFinite_apply_projX [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) (x : X) :
    propagatorFinite A₀ A₁ ζ (projX A₀ A₁ ζ x) = -((laurentCoeff A₀ A₁ ζ (-1)) (A₀ x)) := by
  have hP2 : projX A₀ A₁ ζ (projX A₀ A₁ ζ x) = projX A₀ A₁ ζ x := by
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun (projX_mul_self hr hsub) x
  have hQ0 : projY A₀ A₁ ζ (A₀ x) = A₀ (projX A₀ A₁ ζ x) :=
    DFunLike.congr_fun (projY_mul_A₀ hr hsub) x
  have hRQ : laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (A₀ x)) = laurentCoeff A₀ A₁ ζ (-1) (A₀ x) :=
    DFunLike.congr_fun (laurentCoeff_neg_one_comp_projY hr hsub) (A₀ x)
  have hRA1 : laurentCoeff A₀ A₁ ζ (-1) (A₁ (projX A₀ A₁ ζ x)) = projX A₀ A₁ ζ x := by
    change projX A₀ A₁ ζ (projX A₀ A₁ ζ x) = projX A₀ A₁ ζ x; exact hP2
  simp only [propagatorFinite_def, shiftedPencil_def, sub_apply, smul_apply, one_apply_eq_self,
    ContinuousLinearMap.comp_apply, add_apply, map_add, map_smul, hRA1, ← hQ0, hRQ]
  abel

private lemma ringInverse_propagatorFinite_mul_self {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) (hζ : ζ ≠ 0) :
    Ring.inverse (propagatorFinite A₀ A₁ ζ) * propagatorFinite A₀ A₁ ζ = 1 := by
  obtain ⟨u, hu⟩ := isUnit_propagatorFinite hr hsub hζ
  rw [← hu, Ring.inverse_unit, ← Units.val_mul, inv_mul_cancel, Units.val_one]

private lemma propagatorFinite_mul_ringInverse {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) (hζ : ζ ≠ 0) :
    propagatorFinite A₀ A₁ ζ * Ring.inverse (propagatorFinite A₀ A₁ ζ) = 1 := by
  obtain ⟨u, hu⟩ := isUnit_propagatorFinite hr hsub hζ
  rw [← hu, Ring.inverse_unit, ← Units.val_mul, mul_inv_cancel, Units.val_one]

omit [CompleteSpace X] in
private lemma ringInverse_pow_mul_pow {H : X →L[ℂ] X} (hH : IsUnit H) (n : ℕ) :
    (Ring.inverse H) ^ n * H ^ n = 1 := by
  obtain ⟨u, rfl⟩ := hH
  rw [Ring.inverse_unit, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one]

omit [CompleteSpace X] in
private lemma pow_mul_ringInverse_pow {H : X →L[ℂ] X} (hH : IsUnit H) (n : ℕ) :
    H ^ n * (Ring.inverse H) ^ n = 1 := by
  obtain ⟨u, rfl⟩ := hH
  rw [Ring.inverse_unit, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one]

omit [CompleteSpace X] in
private lemma clmZpow_neg_natCast (H : X →L[ℂ] X) (n : ℕ) :
    clmZpow H (-(n : ℤ)) = (Ring.inverse H) ^ n := by
  cases n with | zero => simp | succ m => rfl

private lemma mem_range_projX_iff {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) {x : X} :
    x ∈ LinearMap.range (projX A₀ A₁ ζ).toLinearMap ↔ projX A₀ A₁ ζ x = x := by
  refine ⟨?_, fun hx => ⟨x, hx⟩⟩
  rintro ⟨u, rfl⟩
  simpa [mul_apply_eq_comp] using DFunLike.congr_fun (projX_mul_self hr hsub) u

private lemma mem_range_projXInfty_iff {A₀ A₁ : X →L[ℂ] Y} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ) {x : X} :
    x ∈ LinearMap.range (projXInfty A₀ A₁).toLinearMap ↔ projXInfty A₀ A₁ x = x := by
  refine ⟨?_, fun hx => ⟨x, hx⟩⟩
  rintro ⟨u, rfl⟩
  simpa [mul_apply_eq_comp] using DFunLike.congr_fun (projXInfty_mul_self hr hsub) u

private lemma eq_of_laurentCoeff_neg_one_eq {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) {y₁ y₂ : Y}
    (hy₁ : y₁ ∈ LinearMap.range (projY A₀ A₁ ζ).toLinearMap)
    (hy₂ : y₂ ∈ LinearMap.range (projY A₀ A₁ ζ).toLinearMap)
    (heq : laurentCoeff A₀ A₁ ζ (-1) y₁ = laurentCoeff A₀ A₁ ζ (-1) y₂) : y₁ = y₂ := by
  rcases hy₁ with ⟨v₁, rfl⟩; rcases hy₂ with ⟨v₂, rfl⟩
  simp only [ContinuousLinearMap.coe_coe] at heq ⊢
  have hQ1 : projY A₀ A₁ ζ (projY A₀ A₁ ζ v₁) = projY A₀ A₁ ζ v₁ := by
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun (projY_mul_self hr hsub) v₁
  have hQ2 : projY A₀ A₁ ζ (projY A₀ A₁ ζ v₂) = projY A₀ A₁ ζ v₂ := by
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun (projY_mul_self hr hsub) v₂
  rw [← hQ1, ← hQ2]; exact congrArg A₁ heq

private lemma eq_of_inftyLaurentCoeff_zero_eq {A₀ A₁ : X →L[ℂ] Y} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ) {y₁ y₂ : Y}
    (hy₁ : y₁ ∈ LinearMap.range (projYInfty A₀ A₁).toLinearMap)
    (hy₂ : y₂ ∈ LinearMap.range (projYInfty A₀ A₁).toLinearMap)
    (heq : inftyLaurentCoeff A₀ A₁ 0 y₁ = inftyLaurentCoeff A₀ A₁ 0 y₂) : y₁ = y₂ := by
  rcases hy₁ with ⟨v₁, rfl⟩; rcases hy₂ with ⟨v₂, rfl⟩
  simp only [ContinuousLinearMap.coe_coe] at heq ⊢
  have hQ1 : projYInfty A₀ A₁ (projYInfty A₀ A₁ v₁) = projYInfty A₀ A₁ v₁ := by
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun (projYInfty_mul_self hr hsub) v₁
  have hQ2 : projYInfty A₀ A₁ (projYInfty A₀ A₁ v₂) = projYInfty A₀ A₁ v₂ := by
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun (projYInfty_mul_self hr hsub) v₂
  rw [← hQ1, ← hQ2]; exact congrArg A₀ heq

omit [CompleteSpace X] in
private lemma fwd_recursion_iterate {H : X →L[ℂ] X} {y b : ℤ → X}
    (hrec : ∀ s : ℤ, y s = -((Ring.inverse H) (b s)) + (Ring.inverse H) (y (s - 1)))
    (t : ℤ) (n : ℕ) :
    y t = -∑ l ∈ Finset.range n, ((Ring.inverse H) ^ (l + 1)) (b (t - l)) +
      ((Ring.inverse H) ^ n) (y (t - n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, hrec (t - n), map_add, map_neg, Finset.sum_range_succ, neg_add, ← add_assoc]
    congr 1
    have hidx : t - (n : ℤ) - 1 = t - ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hidx, pow_succ, mul_apply_eq_comp]

omit [CompleteSpace X] in
private lemma bwd_recursion_iterate {H : X →L[ℂ] X} {y b : ℤ → X}
    (hrec : ∀ s : ℤ, y s = b (s + 1) + H (y (s + 1))) (t : ℤ) (n : ℕ) :
    y t = ∑ m ∈ Finset.range n, (H ^ m) (b (t + (m + 1))) + (H ^ n) (y (t + n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, hrec (t + n), map_add, Finset.sum_range_succ, ← add_assoc]
    have hidx : t + (n : ℤ) + 1 = t + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hidx, pow_succ, mul_apply_eq_comp]
    rfl

private lemma exists_norm_propagatorFinite_pow_le {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    {α : ℝ} (hα : ‖ζ‖ < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖(propagatorFinite A₀ A₁ ζ) ^ n‖ ≤ C * α ^ n := by
  let N : X →L[ℂ] X := (laurentCoeff A₀ A₁ ζ (-1)).comp (shiftedPencil A₀ A₁ ζ)
  let δ : ℝ := (α - ‖ζ‖) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [norm_nonneg ζ]
  have hqn : IsQuasinilpotent N := isQuasinilpotent_laurentCoeff_neg_one_mul_shifted hr hsub
  obtain ⟨C, hC0, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt N (r := δ)
    (by rw [isQuasinilpotent_iff.mp hqn]; exact hδ)
  refine ⟨C, hC0, fun n => ?_⟩
  have hcomm : Commute (ζ • (1 : X →L[ℂ] X)) (-N) := by rw [Commute, SemiconjBy]; ext x; simp
  have hpow : (propagatorFinite A₀ A₁ ζ) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        ((Nat.choose n k : ℂ) * ζ ^ (n - k) * (-1 : ℂ) ^ k) • (N ^ k) := by
    have hsub_eq : propagatorFinite A₀ A₁ ζ = ζ • (1 : X →L[ℂ] X) + (-N) := sub_eq_add_neg _ _
    rw [hsub_eq, add_comm (ζ • (1 : X →L[ℂ] X)) (-N), hcomm.symm.add_pow]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    have h1 : (ζ • (1 : X →L[ℂ] X)) ^ (n - k) = (ζ ^ (n - k)) • (1 : X →L[ℂ] X) := by
      rw [smul_pow, one_pow]
    have h2 : (-N) ^ k = ((-1 : ℂ) ^ k) • (N ^ k) := by rw [← neg_one_smul ℂ N, smul_pow]
    have hchoose : ((Nat.choose n k : ℕ) : X →L[ℂ] X) = (Nat.choose n k : ℂ) • (1 : X →L[ℂ] X) := by
      ext x; exact (Nat.cast_smul_eq_nsmul ℂ (Nat.choose n k) x).symm
    rw [h2, h1, hchoose, smul_mul_smul_comm, smul_mul_smul_comm, mul_one, mul_one]; congr 1; ring
  calc ‖(propagatorFinite A₀ A₁ ζ) ^ n‖
      ≤ ∑ k ∈ Finset.range (n + 1),
          ‖((Nat.choose n k : ℂ) * ζ ^ (n - k) * (-1 : ℂ) ^ k) • (N ^ k)‖ := by
        rw [hpow]; exact norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * ‖ζ‖ ^ (n - k) * (C * δ ^ k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        simp only [norm_smul, norm_mul, Complex.norm_natCast, norm_pow, norm_neg, norm_one,
          one_pow, mul_one]
        exact mul_le_mul_of_nonneg_left (hC k) (by positivity)
    _ = C * ∑ k ∈ Finset.range (n + 1), δ ^ k * ‖ζ‖ ^ (n - k) * (Nat.choose n k : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ = C * (δ + ‖ζ‖) ^ n := by rw [← add_pow δ ‖ζ‖ n]
    _ = C * (‖ζ‖ + δ) ^ n := by rw [add_comm δ ‖ζ‖]
    _ ≤ C * α ^ n := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by dsimp [δ]; linarith) n) hC0.le

private lemma summable_choose_mul_pow_real (a : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (Nat.choose (a + n) n : ℝ) * r ^ n) := by
  have hfps := Real.one_div_sub_pow_hasFPowerSeriesOnBall_zero a (r := 1) one_ne_zero
  have hr' : r ∈ Metric.eball (0 : ℝ) ‖(1 : ℝ)‖ₑ := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      abs_of_pos zero_lt_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    simpa [abs_of_nonneg hr0] using hr1
  refine (hfps.hasSum hr').summable.congr fun n => ?_
  simp only [FormalMultilinearSeries.ofScalars, one_pow, inv_one, one_mul,
    smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
    List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [Nat.choose_symm_add]

private lemma tsum_choose_mul_pow_real_eq (a : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, (Nat.choose (a + n) n : ℝ) * r ^ n = 1 / (1 - r) ^ (a + 1) := by
  have hfps := Real.one_div_sub_pow_hasFPowerSeriesOnBall_zero a (r := 1) one_ne_zero
  have hr' : r ∈ Metric.eball (0 : ℝ) ‖(1 : ℝ)‖ₑ := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      abs_of_pos zero_lt_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    simpa [abs_of_nonneg hr0] using hr1
  have hsum := hfps.hasSum hr'
  simp only [zero_add] at hsum; rw [← hsum.tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [FormalMultilinearSeries.ofScalars, one_pow, inv_one, one_mul,
    smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
    List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [Nat.choose_symm_add]

private lemma exists_norm_ringInverse_propagatorFinite_pow_le {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) (hζ : ζ ≠ 0)
    {β : ℝ} (hβ : ‖ζ‖⁻¹ < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖(Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ n‖ ≤ C * β ^ n := by
  have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have hinv_pos : 0 < ‖ζ‖⁻¹ := inv_pos.mpr hζ_pos
  let γ : ℝ := (‖ζ‖⁻¹ + β) / 2
  have hγ0 : 0 < γ := by dsimp [γ]; linarith
  have hinv_lt_γ : ‖ζ‖⁻¹ < γ := by dsimp [γ]; linarith
  have hγ_le_β : γ ≤ β := by dsimp [γ]; linarith
  let s : ℝ := 1 - ‖ζ‖⁻¹ / γ
  have hs0 : 0 < s := sub_pos.mpr ((div_lt_one hγ0).mpr hinv_lt_γ)
  have hs1 : s < 1 := sub_lt_self 1 (div_pos hinv_pos hγ0)
  let N : X →L[ℂ] X := (laurentCoeff A₀ A₁ ζ (-1)).comp (shiftedPencil A₀ A₁ ζ)
  let δ : ℝ := s / ‖ζ‖⁻¹
  have hδ : 0 < δ := div_pos hs0 hinv_pos
  have hqn : IsQuasinilpotent N := isQuasinilpotent_laurentCoeff_neg_one_mul_shifted hr hsub
  obtain ⟨C, hC0, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt N (r := δ)
    (by rw [isQuasinilpotent_iff.mp hqn]; exact hδ)
  refine ⟨max C 1, by positivity, fun n => ?_⟩
  cases n with
  | zero =>
      rw [pow_zero, pow_zero, mul_one]
      exact ContinuousLinearMap.norm_id_le.trans (le_max_right C 1)
  | succ l =>
    have hsum := hasSum_ringInverse_propagatorFinite_pow hr hsub hζ l
    have hbin : Summable (fun j : ℕ => (Nat.choose (l + j) j : ℝ) * s ^ j) :=
      summable_choose_mul_pow_real l hs0.le hs1
    have hdom : Summable (fun j : ℕ =>
        (C * ‖ζ‖⁻¹ ^ (l + 1)) * ((Nat.choose (l + j) j : ℝ) * s ^ j)) :=
      hbin.mul_left (C * ‖ζ‖⁻¹ ^ (l + 1))
    have hle_j : ∀ j : ℕ,
        ‖((Nat.choose (l + j) j : ℂ) * ζ ^ (-((l : ℤ) + 1 + j))) • (N ^ j)‖ ≤
          (C * ‖ζ‖⁻¹ ^ (l + 1)) * ((Nat.choose (l + j) j : ℝ) * s ^ j) := by
      intro j
      have hexp : -((l : ℤ) + 1 + j) = -((l + 1 : ℕ) : ℤ) + -(j : ℤ) := by push_cast; ring
      simp only [norm_smul, norm_mul, Complex.norm_natCast, hexp, zpow_add₀ hζ, zpow_neg,
        zpow_natCast, norm_pow, norm_inv]
      have hδ_eq : ‖ζ‖⁻¹ * δ = s := mul_div_cancel₀ s hinv_pos.ne'
      calc (Nat.choose (l + j) j : ℝ) * ((‖ζ‖ ^ (l + 1))⁻¹ * (‖ζ‖ ^ j)⁻¹) * ‖N ^ j‖
          ≤ (Nat.choose (l + j) j : ℝ) * (‖ζ‖⁻¹ ^ (l + 1) * ‖ζ‖⁻¹ ^ j) * (C * δ ^ j) := by
            rw [inv_pow, inv_pow]; exact mul_le_mul_of_nonneg_left (hC j) (by positivity)
        _ = (C * ‖ζ‖⁻¹ ^ (l + 1)) * ((Nat.choose (l + j) j : ℝ) * (‖ζ‖⁻¹ * δ) ^ j) := by
            rw [mul_pow]; ring
        _ = _ := by rw [hδ_eq]
    have hnorm_le : ‖(Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1)‖ ≤
        ∑' j : ℕ, (C * ‖ζ‖⁻¹ ^ (l + 1)) * ((Nat.choose (l + j) j : ℝ) * s ^ j) :=
      hsum.norm_le_of_bounded hdom.hasSum hle_j
    rw [tsum_mul_left, tsum_choose_mul_pow_real_eq l hs0.le hs1] at hnorm_le
    have h1ms : 1 - s = ‖ζ‖⁻¹ / γ := by dsimp [s]; ring
    rw [h1ms, one_div, div_pow, inv_div, mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero _ hinv_pos.ne')] at hnorm_le
    exact hnorm_le.trans (mul_le_mul (le_max_left C 1)
      (pow_le_pow_left₀ hγ0.le hγ_le_β (l + 1)) (pow_nonneg hγ0.le _) (by positivity))

private lemma isSubexponentialSeries_of_bdd_norm_mul_pow {E : Type*} [NormedAddCommGroup E]
    {x : ℤ → E}
    (hbdd : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ B : ℝ, ∀ t : ℤ, ‖x t‖ * r ^ t.natAbs ≤ B) :
    IsSubexponentialSeries x := by
  intro r hr
  let r₀ : ℝ := (r + 1) / 2
  have hr₀_mem : r₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [r₀]; linarith [hr.1], by dsimp [r₀]; linarith [hr.2]⟩
  have hr₀_pos : 0 < r₀ := hr₀_mem.1
  obtain ⟨B, hB⟩ := hbdd r₀ hr₀_mem
  let q : ℝ := r / r₀
  have hq0 : 0 ≤ q := div_nonneg hr.1.le hr₀_pos.le
  have hq1 : q < 1 := (div_lt_one hr₀_pos).mpr (by dsimp [r₀]; linarith [hr.2])
  have hdom : Summable (fun t : ℤ => max B 0 * q ^ t.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · simpa only [Int.natAbs_natCast] using
        (summable_geometric_of_lt_one hq0 hq1).mul_left (max B 0)
    · rw [← summable_nat_add_iff 1]
      refine (((summable_geometric_of_lt_one hq0 hq1).mul_left (max B 0)).mul_right q).congr
        fun n => ?_
      have habs : (-((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := by omega
      rw [habs, pow_succ]; ring
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr.1.le _))
    (fun t => ?_) hdom
  have hr_eq : r ^ t.natAbs = r₀ ^ t.natAbs * q ^ t.natAbs := by
    rw [← mul_pow]; congr 1; dsimp [q]; field_simp [hr₀_pos.ne']
  rw [hr_eq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hB t).trans (le_max_left B 0)) (pow_nonneg hq0 _)

private lemma isSubexponentialSeries_tsum_pow_sub {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : ℤ → ℕ → E} {g : ℤ → F} {C₀ β : ℝ} (hC₀ : 0 ≤ C₀) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hg : IsSubexponentialSeries g)
    (hle : ∀ (t : ℤ) (l : ℕ), ‖f t l‖ ≤ C₀ * β ^ l * ‖g (t - l)‖) :
    IsSubexponentialSeries (fun t : ℤ => ∑' l : ℕ, f t l) := by
  refine isSubexponentialSeries_of_bdd_norm_mul_pow fun ρ hρ => ?_
  let r : ℝ := max ρ ((β + 1) / 2)
  have hr_gt_β : β < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hρ.1.trans_le (le_max_left _ _), max_lt hρ.2 (by linarith)⟩
  let q : ℝ := β / r
  have hq0 : 0 ≤ q := div_nonneg hβ0 hr_mem.1.le
  have hq1 : q < 1 := (div_lt_one hr_mem.1).mpr hr_gt_β
  let M : ℝ := ∑' s : ℤ, ‖g s‖ * r ^ s.natAbs
  refine ⟨C₀ * M * ∑' l : ℕ, q ^ l, fun t => ?_⟩
  have hdom : Summable (fun l : ℕ => C₀ * M * q ^ l) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left (C₀ * M)
  have hterm : ∀ l : ℕ, ‖f t l‖ * r ^ t.natAbs ≤ C₀ * M * q ^ l := fun l => by
    have habs : (t - (l : ℤ)).natAbs ≤ t.natAbs + l := by
      have h := Int.natAbs_sub_le t (l : ℤ); omega
    have hpow : r ^ t.natAbs * r ^ l ≤ r ^ (t - (l : ℤ)).natAbs := by
      rw [← pow_add]; exact pow_le_pow_of_le_one hr_mem.1.le hr_mem.2.le habs
    have hg_le : ‖g (t - l)‖ * r ^ (t - (l : ℤ)).natAbs ≤ M :=
      (hg r hr_mem).le_tsum (t - (l : ℤ)) (fun _ _ => by positivity)
    have hβ_eq : β ^ l = q ^ l * r ^ l := by
      rw [← mul_pow]; congr 1; dsimp [q]; field_simp [hr_mem.1.ne']
    calc ‖f t l‖ * r ^ t.natAbs
        ≤ (C₀ * β ^ l * ‖g (t - l)‖) * r ^ t.natAbs :=
          mul_le_mul_of_nonneg_right (hle t l) (pow_nonneg hr_mem.1.le _)
      _ = C₀ * q ^ l * (‖g (t - l)‖ * (r ^ t.natAbs * r ^ l)) := by rw [hβ_eq]; ring
      _ ≤ C₀ * q ^ l * (‖g (t - l)‖ * r ^ (t - (l : ℤ)).natAbs) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) (by positivity)
      _ ≤ C₀ * M * q ^ l := by nlinarith [mul_nonneg hC₀ (pow_nonneg hq0 l)]
  have hnorm_sum : Summable (fun l : ℕ => ‖f t l‖) :=
    ((Summable.of_nonneg_of_le (fun _ => by positivity) hterm hdom).mul_right
      (r ^ t.natAbs)⁻¹).congr fun l => mul_inv_cancel_right₀ (pow_ne_zero _ hr_mem.1.ne') _
  have hbd_r : ‖∑' l : ℕ, f t l‖ * r ^ t.natAbs ≤ C₀ * M * ∑' l : ℕ, q ^ l := by
    calc ‖∑' l : ℕ, f t l‖ * r ^ t.natAbs
        ≤ (∑' l : ℕ, ‖f t l‖) * r ^ t.natAbs :=
          mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hnorm_sum) (pow_nonneg hr_mem.1.le _)
      _ = ∑' l : ℕ, ‖f t l‖ * r ^ t.natAbs :=
          (tsum_mul_right (f := fun l : ℕ => (‖f t l‖ : ℝ)) (a := r ^ t.natAbs)).symm
      _ ≤ ∑' l : ℕ, C₀ * M * q ^ l := (hnorm_sum.mul_right _).tsum_le_tsum hterm hdom
      _ = C₀ * M * ∑' l : ℕ, q ^ l := tsum_mul_left
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.1.le (le_max_left _ _) _)
    (norm_nonneg _)).trans hbd_r

private lemma isSubexponentialSeries_tsum_pow_add {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : ℤ → ℕ → E} {g : ℤ → F} {C₀ α : ℝ} (hC₀ : 0 ≤ C₀) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hg : IsSubexponentialSeries g)
    (hle : ∀ (t : ℤ) (m : ℕ), ‖f t m‖ ≤ C₀ * α ^ m * ‖g (t + (m + 1))‖) :
    IsSubexponentialSeries (fun t : ℤ => ∑' m : ℕ, f t m) := by
  refine isSubexponentialSeries_of_bdd_norm_mul_pow fun ρ hρ => ?_
  let r : ℝ := max ρ ((α + 1) / 2)
  have hr_gt_α : α < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hρ.1.trans_le (le_max_left _ _), max_lt hρ.2 (by linarith)⟩
  let q : ℝ := α / r
  have hq0 : 0 ≤ q := div_nonneg hα0 hr_mem.1.le
  have hq1 : q < 1 := (div_lt_one hr_mem.1).mpr hr_gt_α
  let M : ℝ := ∑' s : ℤ, ‖g s‖ * r ^ s.natAbs
  refine ⟨C₀ * M * r⁻¹ * ∑' m : ℕ, q ^ m, fun t => ?_⟩
  have hdom : Summable (fun m : ℕ => C₀ * M * r⁻¹ * q ^ m) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left (C₀ * M * r⁻¹)
  have hterm : ∀ m : ℕ, ‖f t m‖ * r ^ t.natAbs ≤ C₀ * M * r⁻¹ * q ^ m := fun m => by
    have habs : (t + ((m : ℤ) + 1)).natAbs ≤ t.natAbs + (m + 1) := by omega
    have hpow : r ^ t.natAbs * (r ^ m * r) ≤ r ^ (t + ((m : ℤ) + 1)).natAbs := by
      rw [← pow_succ, ← pow_add]; exact pow_le_pow_of_le_one hr_mem.1.le hr_mem.2.le habs
    have hg_le : ‖g (t + (m + 1))‖ * r ^ (t + ((m : ℤ) + 1)).natAbs ≤ M :=
      (hg r hr_mem).le_tsum (t + ((m : ℤ) + 1)) (fun _ _ => by positivity)
    have hα_eq : α ^ m = r⁻¹ * q ^ m * (r ^ m * r) := by
      have h1 : α ^ m = q ^ m * r ^ m := by
        rw [← mul_pow]; congr 1; dsimp [q]; field_simp [hr_mem.1.ne']
      rw [h1]; field_simp [hr_mem.1.ne']
    calc ‖f t m‖ * r ^ t.natAbs
        ≤ (C₀ * α ^ m * ‖g (t + (m + 1))‖) * r ^ t.natAbs :=
          mul_le_mul_of_nonneg_right (hle t m) (pow_nonneg hr_mem.1.le _)
      _ = C₀ * r⁻¹ * q ^ m * (‖g (t + (m + 1))‖ * (r ^ t.natAbs * (r ^ m * r))) := by
          rw [hα_eq]; ring
      _ ≤ C₀ * r⁻¹ * q ^ m * (‖g (t + (m + 1))‖ * r ^ (t + ((m : ℤ) + 1)).natAbs) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) (by positivity)
      _ ≤ C₀ * M * r⁻¹ * q ^ m := by
          have hnonneg : 0 ≤ C₀ * r⁻¹ * q ^ m := by positivity
          calc C₀ * r⁻¹ * q ^ m * (‖g (t + (m + 1))‖ * r ^ (t + ((m : ℤ) + 1)).natAbs)
              ≤ C₀ * r⁻¹ * q ^ m * M := mul_le_mul_of_nonneg_left hg_le hnonneg
            _ = C₀ * M * r⁻¹ * q ^ m := by ring
  have hnorm_sum : Summable (fun m : ℕ => ‖f t m‖) :=
    ((Summable.of_nonneg_of_le (fun _ => by positivity) hterm hdom).mul_right
      (r ^ t.natAbs)⁻¹).congr fun m => mul_inv_cancel_right₀ (pow_ne_zero _ hr_mem.1.ne') _
  have hbd_r : ‖∑' m : ℕ, f t m‖ * r ^ t.natAbs ≤ C₀ * M * r⁻¹ * ∑' m : ℕ, q ^ m := by
    calc ‖∑' m : ℕ, f t m‖ * r ^ t.natAbs
        ≤ (∑' m : ℕ, ‖f t m‖) * r ^ t.natAbs :=
          mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hnorm_sum) (pow_nonneg hr_mem.1.le _)
      _ = ∑' m : ℕ, ‖f t m‖ * r ^ t.natAbs :=
          (tsum_mul_right (f := fun m : ℕ => (‖f t m‖ : ℝ)) (a := r ^ t.natAbs)).symm
      _ ≤ ∑' m : ℕ, C₀ * M * r⁻¹ * q ^ m := (hnorm_sum.mul_right _).tsum_le_tsum hterm hdom
      _ = C₀ * M * r⁻¹ * ∑' m : ℕ, q ^ m := tsum_mul_left
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.1.le (le_max_left _ _) _)
    (norm_nonneg _)).trans hbd_r

omit [CompleteSpace X] in
private lemma eq_zero_of_isSubexponentialSeries_clmZpow {H : X →L[ℂ] X}
    {N : ℕ → ℤ} {expN : ℕ → ℤ} {powOp invOp : ℕ → (X →L[ℂ] X)}
    {C β : ℝ} {t₀ : ℤ} {c : X}
    (hC0 : 0 < C) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hinj : Function.Injective N)
    (habs : ∀ n : ℕ, (N n).natAbs ≤ t₀.natAbs + n)
    (hexp : ∀ n : ℕ, -(N n - t₀) = expN n)
    (hclm : ∀ n : ℕ, clmZpow H (expN n) = powOp n)
    (hinv_mul : ∀ n : ℕ, invOp n * powOp n = 1)
    (hinv_norm : ∀ n : ℕ, ‖invOp n‖ ≤ C * β ^ n)
    (hhom : IsSubexponentialSeries (fun t : ℤ => clmZpow H (-(t - t₀)) c)) :
    c = 0 := by
  let r₁ : ℝ := (β + 1) / 2
  have hr₁_mem : r₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [r₁]; linarith, by dsimp [r₁]; linarith⟩
  have hβ_le_r₁ : β ≤ r₁ := by dsimp [r₁]; linarith
  have hlim0 := (hhom r₁ hr₁_mem).tendsto_cofinite_zero
  have hsub_seq : Tendsto
      (fun n : ℕ => ‖clmZpow H (-(N n - t₀)) c‖ * r₁ ^ (N n).natAbs) atTop (𝓝 0) :=
    hlim0.comp (hinj.tendsto_cofinite.comp (Nat.cofinite_eq_atTop.symm.le))
  have hconst_le : Tendsto
      (fun _ : ℕ => ‖c‖ * r₁ ^ t₀.natAbs / C) atTop
      (𝓝 (‖c‖ * r₁ ^ t₀.natAbs / C)) := tendsto_const_nhds
  have hle_zero : ‖c‖ * r₁ ^ t₀.natAbs / C ≤ 0 := by
    refine le_of_tendsto_of_tendsto hconst_le hsub_seq (.of_forall fun n => ?_)
    dsimp only
    rw [div_le_iff₀ hC0]
    have hpow_eq : clmZpow H (-(N n - t₀)) = powOp n := by rw [hexp n, hclm n]
    have hc_le : ‖c‖ ≤ C * β ^ n * ‖powOp n c‖ := by
      calc ‖c‖ = ‖invOp n (powOp n c)‖ := by
            simpa [mul_apply_eq_comp] using congrArg norm (DFunLike.congr_fun (hinv_mul n) c).symm
        _ ≤ ‖invOp n‖ * ‖powOp n c‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C * β ^ n * ‖powOp n c‖ := mul_le_mul_of_nonneg_right (hinv_norm n) (norm_nonneg _)
    have hr₁_pow : r₁ ^ t₀.natAbs * r₁ ^ n ≤ r₁ ^ (N n).natAbs := by
      rw [← pow_add]; exact pow_le_pow_of_le_one hr₁_mem.1.le hr₁_mem.2.le (habs n)
    rw [hpow_eq]
    calc ‖c‖ * r₁ ^ t₀.natAbs
        ≤ (C * β ^ n * ‖powOp n c‖) * r₁ ^ t₀.natAbs :=
          mul_le_mul_of_nonneg_right hc_le (pow_nonneg hr₁_mem.1.le _)
      _ ≤ (C * r₁ ^ n * ‖powOp n c‖) * r₁ ^ t₀.natAbs :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ0 hβ_le_r₁ n) hC0.le)
            (norm_nonneg _)) (pow_nonneg hr₁_mem.1.le _)
      _ = ‖powOp n c‖ * (r₁ ^ t₀.natAbs * r₁ ^ n) * C := by ring
      _ ≤ ‖powOp n c‖ * r₁ ^ (N n).natAbs * C :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr₁_pow (norm_nonneg _)) hC0.le
  have heq0 : ‖c‖ * r₁ ^ t₀.natAbs = 0 :=
    (div_eq_zero_iff.mp (le_antisymm hle_zero (by positivity))).resolve_right hC0.ne'
  exact norm_eq_zero.mp ((mul_eq_zero.mp heq0).resolve_right (pow_ne_zero _ hr₁_mem.1.ne'))

end Helpers

/-! ### 2. Appendix Lemma 1 (`sar:lem1`): Projected Recursions -/

section ProjectedRecursions

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- Projected forward and backward recursions (`sar:lem1` `(i)`) on $X_\zeta$ for an isolated
finite spectral point $\zeta \ne 0$. -/
theorem projected_recursion_finite {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) (hζ : ζ ≠ 0)
    {x : ℤ → X} {ε : ℤ → Y} (hsol : IsAR1Solution A₀ A₁ x ε) (t : ℤ) :
    (projX A₀ A₁ ζ (x t) =
      -((Ring.inverse (propagatorFinite A₀ A₁ ζ))
        (laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε t)))) +
      (Ring.inverse (propagatorFinite A₀ A₁ ζ)) (projX A₀ A₁ ζ (x (t - 1)))) ∧
    (projX A₀ A₁ ζ (x t) =
      laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε (t + 1))) +
      propagatorFinite A₀ A₁ ζ (projX A₀ A₁ ζ (x (t + 1)))) := by
  have hstep : ∀ s : ℤ,
      -(propagatorFinite A₀ A₁ ζ (projX A₀ A₁ ζ (x s))) + projX A₀ A₁ ζ (x (s - 1)) =
        laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε s)) := by
    intro s
    have h1 := congrArg (laurentCoeff A₀ A₁ ζ (-1)) (hsol s)
    have hA₀ : (laurentCoeff A₀ A₁ ζ (-1)) (A₀ (x s)) =
        -(propagatorFinite A₀ A₁ ζ (projX A₀ A₁ ζ (x s))) := by
      rw [propagatorFinite_apply_projX hr hsub (x s), neg_neg]
    have hA₁ : (laurentCoeff A₀ A₁ ζ (-1)) (A₁ (x (s - 1))) = projX A₀ A₁ ζ (x (s - 1)) := rfl
    rw [map_add, hA₀, hA₁,
      ← DFunLike.congr_fun (laurentCoeff_neg_one_comp_projY hr hsub) (ε s)] at h1
    exact h1
  refine ⟨?_, ?_⟩
  · have h1 := congrArg (fun v => Ring.inverse (propagatorFinite A₀ A₁ ζ) v) (hstep t)
    have hinv := DFunLike.congr_fun
      (ringInverse_propagatorFinite_mul_self hr hsub hζ) (projX A₀ A₁ ζ (x t))
    simp only [mul_apply_eq_comp, one_apply_eq_self] at hinv
    rw [map_add, map_neg, hinv] at h1
    calc projX A₀ A₁ ζ (x t)
        = -(Ring.inverse (propagatorFinite A₀ A₁ ζ)
            (laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε t)))) +
          (-(projX A₀ A₁ ζ (x t)) +
            Ring.inverse (propagatorFinite A₀ A₁ ζ) (projX A₀ A₁ ζ (x (t - 1))) +
            projX A₀ A₁ ζ (x t)) := by rw [h1]; abel
      _ = _ := by abel
  · have h1 := hstep (t + 1)
    rw [add_sub_cancel_right] at h1
    calc projX A₀ A₁ ζ (x t)
        = (-(propagatorFinite A₀ A₁ ζ (projX A₀ A₁ ζ (x (t + 1)))) +
            projX A₀ A₁ ζ (x t)) +
          propagatorFinite A₀ A₁ ζ (projX A₀ A₁ ζ (x (t + 1))) := by abel
      _ = _ := by rw [h1]

/-- Equivalence between the projected $\mathrm{AR}(1)$ equation on $X_\zeta$ ($\zeta \ne 0$) and
the forward recursion in $H_\zeta^{-1}$. -/
theorem isAR1Solution_iff_projected_recursion_finite {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) (hζ : ζ ≠ 0)
    {xζ : ℤ → X} (hxζ : ∀ t : ℤ, xζ t ∈ LinearMap.range (projX A₀ A₁ ζ).toLinearMap)
    (ε : ℤ → Y) :
    IsAR1Solution A₀ A₁ xζ (fun s => projY A₀ A₁ ζ (ε s)) ↔
      ∀ t : ℤ, xζ t =
        -((Ring.inverse (propagatorFinite A₀ A₁ ζ))
          (laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε t)))) +
        (Ring.inverse (propagatorFinite A₀ A₁ ζ)) (xζ (t - 1)) := by
  have hx_fix : ∀ t : ℤ, projX A₀ A₁ ζ (xζ t) = xζ t := fun t =>
    (mem_range_projX_iff hr hsub).mp (hxζ t)
  constructor
  · intro hsol t
    have h := (projected_recursion_finite hr hsub hζ hsol t).1
    have hQ : projY A₀ A₁ ζ (projY A₀ A₁ ζ (ε t)) = projY A₀ A₁ ζ (ε t) := by
      simpa [mul_apply_eq_comp] using DFunLike.congr_fun (projY_mul_self hr hsub) (ε t)
    simpa only [hx_fix, hQ] using h
  · intro hrec t
    have hy1 : A₀ (xζ t) + A₁ (xζ (t - 1)) ∈ LinearMap.range (projY A₀ A₁ ζ).toLinearMap := by
      refine ⟨A₀ (xζ t) + A₁ (xζ (t - 1)), ?_⟩
      simp only [ContinuousLinearMap.coe_coe]
      have h0 := DFunLike.congr_fun (projY_mul_A₀ hr hsub) (xζ t)
      have h1 := DFunLike.congr_fun (projY_mul_A₁ A₀ A₁ ζ) (xζ (t - 1))
      simp only [ContinuousLinearMap.comp_apply] at h0 h1
      rw [map_add, h0, h1, hx_fix t, hx_fix (t - 1)]
    refine eq_of_laurentCoeff_neg_one_eq hr hsub hy1 ⟨ε t, rfl⟩ ?_
    dsimp only
    have hA₀ : (laurentCoeff A₀ A₁ ζ (-1)) (A₀ (xζ t)) =
        -(propagatorFinite A₀ A₁ ζ (xζ t)) := by
      rw [← hx_fix t, propagatorFinite_apply_projX hr hsub (xζ t), hx_fix t, neg_neg]
    have hA₁ : (laurentCoeff A₀ A₁ ζ (-1)) (A₁ (xζ (t - 1))) = xζ (t - 1) := by
      change projX A₀ A₁ ζ (xζ (t - 1)) = xζ (t - 1); exact hx_fix (t - 1)
    have hcoeff : laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε t)) =
        laurentCoeff A₀ A₁ ζ (-1) (ε t) := by
      simpa [mul_apply_eq_comp] using
        DFunLike.congr_fun (laurentCoeff_neg_one_comp_projY hr hsub) (ε t)
    rw [map_add, hA₀, hA₁, hcoeff]
    have hH := congrArg (fun v => propagatorFinite A₀ A₁ ζ v) (hrec t)
    have hinv := DFunLike.congr_fun
      (propagatorFinite_mul_ringInverse hr hsub hζ)
      (laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε t)))
    have hinv2 := DFunLike.congr_fun
      (propagatorFinite_mul_ringInverse hr hsub hζ) (xζ (t - 1))
    simp only [mul_apply_eq_comp, one_apply_eq_self] at hinv hinv2
    rw [map_add, map_neg, hinv, hinv2] at hH
    rw [hH]; abel_nf
    simpa using hcoeff

/-- Equivalence between the projected $\mathrm{AR}(1)$ equation on $X_\zeta$ ($\zeta \ne 0$) and
the backward recursion in $H_\zeta$. -/
theorem isAR1Solution_iff_projected_recursion_finite_bwd {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) (hζ : ζ ≠ 0)
    {xζ : ℤ → X} (hxζ : ∀ t : ℤ, xζ t ∈ LinearMap.range (projX A₀ A₁ ζ).toLinearMap)
    (ε : ℤ → Y) :
    IsAR1Solution A₀ A₁ xζ (fun s => projY A₀ A₁ ζ (ε s)) ↔
      ∀ t : ℤ, xζ t =
        laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε (t + 1))) +
        propagatorFinite A₀ A₁ ζ (xζ (t + 1)) := by
  rw [isAR1Solution_iff_projected_recursion_finite hr hsub hζ hxζ ε]
  constructor
  · intro hfwd t
    have h1 := congrArg (fun v => propagatorFinite A₀ A₁ ζ v) (hfwd (t + 1))
    have hinv1 := DFunLike.congr_fun (propagatorFinite_mul_ringInverse hr hsub hζ)
      (laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε (t + 1))))
    have hinv2 := DFunLike.congr_fun (propagatorFinite_mul_ringInverse hr hsub hζ) (xζ t)
    simp only [mul_apply_eq_comp, one_apply_eq_self, add_sub_cancel_right] at h1 hinv1 hinv2
    rw [map_add, map_neg, hinv1, hinv2] at h1
    calc xζ t = (-(laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε (t + 1)))) + xζ t) +
          laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε (t + 1))) := by abel
      _ = _ := by rw [← h1, add_comm]
  · intro hbwd t
    have h1 := congrArg (fun v => Ring.inverse (propagatorFinite A₀ A₁ ζ) v) (hbwd (t - 1))
    have hinv := DFunLike.congr_fun (ringInverse_propagatorFinite_mul_self hr hsub hζ) (xζ t)
    simp only [mul_apply_eq_comp, one_apply_eq_self, sub_add_cancel] at h1 hinv
    rw [map_add, hinv] at h1
    calc xζ t = (Ring.inverse (propagatorFinite A₀ A₁ ζ)
          (laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε t))) + xζ t) -
          Ring.inverse (propagatorFinite A₀ A₁ ζ)
            (laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε t))) := by abel
      _ = _ := by rw [← h1]; abel

/-- Projected forward recursion (`sar:lem1` `(ii)`) on $X_\infty$. -/
theorem projected_recursion_infty {A₀ A₁ : X →L[ℂ] Y} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ)
    {x : ℤ → X} {ε : ℤ → Y} (hsol : IsAR1Solution A₀ A₁ x ε) (t : ℤ) :
    projXInfty A₀ A₁ (x t) =
      inftyLaurentCoeff A₀ A₁ 0 (projYInfty A₀ A₁ (ε t)) -
        propagatorInfty A₀ A₁ (projXInfty A₀ A₁ (x (t - 1))) := by
  have h1 := congrArg (inftyLaurentCoeff A₀ A₁ 0) (hsol t)
  have hQ1 : projYInfty A₀ A₁ (A₁ (x (t - 1))) = A₁ (projXInfty A₀ A₁ (x (t - 1))) :=
    DFunLike.congr_fun (projYInfty_mul_A₁ hr hsub) (x (t - 1))
  have hRQ : inftyLaurentCoeff A₀ A₁ 0 (projYInfty A₀ A₁ (A₁ (x (t - 1)))) =
      inftyLaurentCoeff A₀ A₁ 0 (A₁ (x (t - 1))) :=
    DFunLike.congr_fun (inftyLaurentCoeff_zero_comp_projYInfty hr hsub) (A₁ (x (t - 1)))
  have hRQε : inftyLaurentCoeff A₀ A₁ 0 (projYInfty A₀ A₁ (ε t)) =
      inftyLaurentCoeff A₀ A₁ 0 (ε t) :=
    DFunLike.congr_fun (inftyLaurentCoeff_zero_comp_projYInfty hr hsub) (ε t)
  rw [map_add] at h1
  change projXInfty A₀ A₁ (x t) + propagatorInfty A₀ A₁ (x (t - 1)) =
    inftyLaurentCoeff A₀ A₁ 0 (ε t) at h1
  have hG : propagatorInfty A₀ A₁ (projXInfty A₀ A₁ (x (t - 1))) =
      propagatorInfty A₀ A₁ (x (t - 1)) := by
    simp only [propagatorInfty_def, ContinuousLinearMap.comp_apply, ← hQ1, hRQ]
  rw [hG, hRQε, ← h1]; abel

/-- Equivalence between the projected $\mathrm{AR}(1)$ equation on $X_\infty$ and the forward
recursion in $G_\infty$. -/
theorem isAR1Solution_iff_projected_recursion_infty {A₀ A₁ : X →L[ℂ] Y} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ)
    {xinf : ℤ → X} (hxinf : ∀ t : ℤ, xinf t ∈ LinearMap.range (projXInfty A₀ A₁).toLinearMap)
    (ε : ℤ → Y) :
    IsAR1Solution A₀ A₁ xinf (fun s => projYInfty A₀ A₁ (ε s)) ↔
      ∀ t : ℤ, xinf t =
        inftyLaurentCoeff A₀ A₁ 0 (projYInfty A₀ A₁ (ε t)) -
          propagatorInfty A₀ A₁ (xinf (t - 1)) := by
  have hx_fix : ∀ t : ℤ, projXInfty A₀ A₁ (xinf t) = xinf t := fun t =>
    (mem_range_projXInfty_iff hr hsub).mp (hxinf t)
  constructor
  · intro hsol t
    have h := projected_recursion_infty hr hsub hsol t
    have hQ : projYInfty A₀ A₁ (projYInfty A₀ A₁ (ε t)) = projYInfty A₀ A₁ (ε t) := by
      simpa [mul_apply_eq_comp] using DFunLike.congr_fun (projYInfty_mul_self hr hsub) (ε t)
    simpa only [hx_fix, hQ] using h
  · intro hrec t
    have hy1 :
        A₀ (xinf t) + A₁ (xinf (t - 1)) ∈ LinearMap.range (projYInfty A₀ A₁).toLinearMap := by
      refine ⟨A₀ (xinf t) + A₁ (xinf (t - 1)), ?_⟩
      simp only [ContinuousLinearMap.coe_coe]
      have h0 := DFunLike.congr_fun (projYInfty_mul_A₀ A₀ A₁) (xinf t)
      have h1 := DFunLike.congr_fun (projYInfty_mul_A₁ hr hsub) (xinf (t - 1))
      simp only [ContinuousLinearMap.comp_apply] at h0 h1
      rw [map_add, h0, h1, hx_fix t, hx_fix (t - 1)]
    refine eq_of_inftyLaurentCoeff_zero_eq hr hsub hy1 ⟨ε t, rfl⟩ ?_
    dsimp only
    rw [map_add]
    change projXInfty A₀ A₁ (xinf t) + propagatorInfty A₀ A₁ (xinf (t - 1)) =
      inftyLaurentCoeff A₀ A₁ 0 (projYInfty A₀ A₁ (ε t))
    rw [hx_fix t, hrec t]; abel

/-- Projected backward recursion (`sar:lem1` `(iii)`) on $X_0$. -/
theorem projected_recursion_zero {A₀ A₁ : X →L[ℂ] Y} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    {x : ℤ → X} {ε : ℤ → Y} (hsol : IsAR1Solution A₀ A₁ x ε) (t : ℤ) :
    projX A₀ A₁ 0 (x t) =
      laurentCoeff A₀ A₁ 0 (-1) (projY A₀ A₁ 0 (ε (t + 1))) -
        propagatorZero A₀ A₁ (projX A₀ A₁ 0 (x (t + 1))) := by
  have h1 := congrArg (laurentCoeff A₀ A₁ 0 (-1)) (hsol (t + 1))
  rw [add_sub_cancel_right, map_add] at h1
  have hQ0 : projY A₀ A₁ 0 (A₀ (x (t + 1))) = A₀ (projX A₀ A₁ 0 (x (t + 1))) :=
    DFunLike.congr_fun (projY_mul_A₀ hr hsub) (x (t + 1))
  have hRQ : laurentCoeff A₀ A₁ 0 (-1) (projY A₀ A₁ 0 (A₀ (x (t + 1)))) =
      laurentCoeff A₀ A₁ 0 (-1) (A₀ (x (t + 1))) :=
    DFunLike.congr_fun (laurentCoeff_neg_one_comp_projY hr hsub) (A₀ (x (t + 1)))
  have hRQε : laurentCoeff A₀ A₁ 0 (-1) (projY A₀ A₁ 0 (ε (t + 1))) =
      laurentCoeff A₀ A₁ 0 (-1) (ε (t + 1)) :=
    DFunLike.congr_fun (laurentCoeff_neg_one_comp_projY hr hsub) (ε (t + 1))
  change propagatorZero A₀ A₁ (x (t + 1)) + projX A₀ A₁ 0 (x t) =
    laurentCoeff A₀ A₁ 0 (-1) (ε (t + 1)) at h1
  have hG : propagatorZero A₀ A₁ (projX A₀ A₁ 0 (x (t + 1))) =
      propagatorZero A₀ A₁ (x (t + 1)) := by
    simp only [propagatorZero_def, ContinuousLinearMap.comp_apply, ← hQ0, hRQ]
  rw [hG, hRQε, ← h1]; abel

/-- Equivalence between the projected $\mathrm{AR}(1)$ equation on $X_0$ and the backward
recursion in $G_0$. -/
theorem isAR1Solution_iff_projected_recursion_zero {A₀ A₁ : X →L[ℂ] Y} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    {x₀ : ℤ → X} (hx₀ : ∀ t : ℤ, x₀ t ∈ LinearMap.range (projX A₀ A₁ 0).toLinearMap)
    (ε : ℤ → Y) :
    IsAR1Solution A₀ A₁ x₀ (fun s => projY A₀ A₁ 0 (ε s)) ↔
      ∀ t : ℤ, x₀ t =
        laurentCoeff A₀ A₁ 0 (-1) (projY A₀ A₁ 0 (ε (t + 1))) -
          propagatorZero A₀ A₁ (x₀ (t + 1)) := by
  have hx_fix : ∀ t : ℤ, projX A₀ A₁ 0 (x₀ t) = x₀ t := fun t =>
    (mem_range_projX_iff hr hsub).mp (hx₀ t)
  constructor
  · intro hsol t
    have h := projected_recursion_zero hr hsub hsol t
    have hQ : projY A₀ A₁ 0 (projY A₀ A₁ 0 (ε (t + 1))) = projY A₀ A₁ 0 (ε (t + 1)) := by
      simpa [mul_apply_eq_comp] using DFunLike.congr_fun (projY_mul_self hr hsub) (ε (t + 1))
    simpa only [hx_fix, hQ] using h
  · intro hrec t
    have hy1 : A₀ (x₀ t) + A₁ (x₀ (t - 1)) ∈ LinearMap.range (projY A₀ A₁ 0).toLinearMap := by
      refine ⟨A₀ (x₀ t) + A₁ (x₀ (t - 1)), ?_⟩
      simp only [ContinuousLinearMap.coe_coe]
      have h0 := DFunLike.congr_fun (projY_mul_A₀ hr hsub) (x₀ t)
      have h1 := DFunLike.congr_fun (projY_mul_A₁ A₀ A₁ 0) (x₀ (t - 1))
      simp only [ContinuousLinearMap.comp_apply] at h0 h1
      rw [map_add, h0, h1, hx_fix t, hx_fix (t - 1)]
    refine eq_of_laurentCoeff_neg_one_eq hr hsub hy1 ⟨ε t, rfl⟩ ?_
    dsimp only
    rw [map_add]
    change propagatorZero A₀ A₁ (x₀ t) + projX A₀ A₁ 0 (x₀ (t - 1)) =
      laurentCoeff A₀ A₁ 0 (-1) (projY A₀ A₁ 0 (ε t))
    have h := hrec (t - 1)
    rw [sub_add_cancel] at h
    rw [hx_fix (t - 1), h]; abel

end ProjectedRecursions

/-! ### 3. Theorem 1 (`mr:thm1`), Part `(i)`: Forward flow for `1 < ‖ζ‖` -/

section FlowGtOne

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Particular cumulation series (`mr:e1`) for $|\zeta| > 1$, expressed in terms of inverse
powers of weighted backward differences. -/
noncomputable def particularFlowGtOne (A₀ A₁ : X →L[ℂ] Y) (ζ : ℂ) (ε : ℤ → Y) (t : ℤ) : X :=
  ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) •
    laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))
      (invBwdWeightedDiff ζ (k + 1) (fun s => projY A₀ A₁ ζ (ε s)) t)

/-- Equivalence between `particularFlowGtOne` and the Neumann-type series in $H_\zeta^{-1}$
when $|\zeta| > 1$. -/
theorem particularFlowGtOne_eq_particularCumulation [CompleteSpace Y]
    {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    (hζ : 1 < ‖ζ‖) {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) (t : ℤ) :
    particularFlowGtOne A₀ A₁ ζ ε t =
      -∑' l : ℕ,
        ((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1))
          (laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε (t - l)))) :=
  (particularCumulation_eq_invBwdWeightedDiff_gt_one hr hsub hζ
    (hε.map_clm (projY A₀ A₁ ζ)) t).symm

private lemma summable_particularFlowGtOne_cumulation {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    (hζ : 1 < ‖ζ‖) {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) (t : ℤ) :
    Summable (fun l : ℕ =>
      ((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1))
        (laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε (t - l))))) := by
  have hζ_pos : 0 < ‖ζ‖ := zero_lt_one.trans hζ
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp hζ_pos.ne'
  let β : ℝ := (‖ζ‖⁻¹ + 1) / 2
  have hβ_gt : ‖ζ‖⁻¹ < β := by dsimp [β]; linarith [inv_lt_one_of_one_lt₀ hζ]
  have hβ0 : 0 ≤ β := (inv_nonneg.mpr hζ_pos.le).trans hβ_gt.le
  have hβ1 : β < 1 := by dsimp [β]; linarith [inv_lt_one_of_one_lt₀ hζ]
  obtain ⟨C, _, hC⟩ := exists_norm_ringInverse_propagatorFinite_pow_le hr hsub hζ_ne hβ_gt
  have hε_sub : Summable (fun l : ℕ => ‖projY A₀ A₁ ζ (ε (t - l))‖ * β ^ l) :=
    (hε.map_clm (projY A₀ A₁ ζ)).summable_norm_mul_pow_sub t ⟨hβ0, hβ1⟩
  refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => ?_)
    (hε_sub.mul_left (C * β * ‖laurentCoeff A₀ A₁ ζ (-1)‖))).of_norm
  calc ‖((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1))
          (laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε (t - l))))‖
      ≤ (C * β ^ (l + 1)) * (‖laurentCoeff A₀ A₁ ζ (-1)‖ * ‖projY A₀ A₁ ζ (ε (t - l))‖) :=
        (((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1)).le_opNorm_of_le
          ((laurentCoeff A₀ A₁ ζ (-1)).le_opNorm _)).trans
          (mul_le_mul_of_nonneg_right (hC (l + 1)) (by positivity))
    _ = (C * β * ‖laurentCoeff A₀ A₁ ζ (-1)‖) * (‖projY A₀ A₁ ζ (ε (t - l))‖ * β ^ l) := by
        rw [pow_succ]; ring

/-- Subexponentiality of the particular forward cumulation series for $|\zeta| > 1$. -/
theorem isSubexponentialSeries_particularFlowGtOne [CompleteSpace Y]
    {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    (hζ : 1 < ‖ζ‖) {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) :
    IsSubexponentialSeries (particularFlowGtOne A₀ A₁ ζ ε) := by
  have hζ_pos : 0 < ‖ζ‖ := zero_lt_one.trans hζ
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp hζ_pos.ne'
  let β : ℝ := (‖ζ‖⁻¹ + 1) / 2
  have hβ_gt : ‖ζ‖⁻¹ < β := by dsimp [β]; linarith [inv_lt_one_of_one_lt₀ hζ]
  have hβ0 : 0 ≤ β := (inv_nonneg.mpr hζ_pos.le).trans hβ_gt.le
  have hβ1 : β < 1 := by dsimp [β]; linarith [inv_lt_one_of_one_lt₀ hζ]
  obtain ⟨C, _, hC⟩ := exists_norm_ringInverse_propagatorFinite_pow_le hr hsub hζ_ne hβ_gt
  refine (isSubexponentialSeries_tsum_pow_sub
    (f := fun (t : ℤ) (l : ℕ) =>
      ((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1))
        (laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε (t - l)))))
    (C₀ := C * β * ‖laurentCoeff A₀ A₁ ζ (-1)‖) (by positivity) hβ0 hβ1
    (hε.map_clm (projY A₀ A₁ ζ))
    (fun t l => ?_)).neg.congr_eq fun t => ?_
  · calc ‖((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1))
            (laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε (t - l))))‖
        ≤ (C * β ^ (l + 1)) * (‖laurentCoeff A₀ A₁ ζ (-1)‖ * ‖projY A₀ A₁ ζ (ε (t - l))‖) :=
          (((Ring.inverse (propagatorFinite A₀ A₁ ζ)) ^ (l + 1)).le_opNorm_of_le
            ((laurentCoeff A₀ A₁ ζ (-1)).le_opNorm _)).trans
            (mul_le_mul_of_nonneg_right (hC (l + 1)) (by positivity))
      _ = (C * β * ‖laurentCoeff A₀ A₁ ζ (-1)‖) * β ^ l * ‖projY A₀ A₁ ζ (ε (t - l))‖ := by
          rw [pow_succ]; ring
  · rw [particularFlowGtOne_eq_particularCumulation hr hsub hζ hε t]

private lemma particularFlowGtOne_mem_range [CompleteSpace Y]
    {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    (hζ : 1 < ‖ζ‖) {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) (t : ℤ) :
    particularFlowGtOne A₀ A₁ ζ ε t ∈ LinearMap.range (projX A₀ A₁ ζ).toLinearMap := by
  rw [mem_range_projX_iff hr hsub, particularFlowGtOne_eq_particularCumulation hr hsub hζ hε t,
    map_neg]
  congr 1
  have hsum := summable_particularFlowGtOne_cumulation hr hsub hζ hε t
  rw [(projX A₀ A₁ ζ).map_tsum hsum]
  refine tsum_congr fun l => ?_
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hζ).ne'
  have h1 : laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε (t - l))) ∈
      LinearMap.range (projX A₀ A₁ ζ).toLinearMap := by
    rw [mem_range_projX_iff hr hsub]
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun
      (projX_comp_laurentCoeff_neg hr hsub 0) (projY A₀ A₁ ζ (ε (t - l)))
  exact (mem_range_projX_iff hr hsub).mp
    (mapsTo_clmZpow_propagatorFinite_range_projX hr hsub hζ_ne (-((l + 1 : ℕ) : ℤ)) h1)

private lemma isAR1Solution_particularFlowGtOne [CompleteSpace Y]
    {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    (hζ : 1 < ‖ζ‖) {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) :
    IsAR1Solution A₀ A₁ (particularFlowGtOne A₀ A₁ ζ ε) (fun s => projY A₀ A₁ ζ (ε s)) := by
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hζ).ne'
  rw [isAR1Solution_iff_projected_recursion_finite hr hsub hζ_ne
    (particularFlowGtOne_mem_range hr hsub hζ hε)]
  intro t
  have hsum_tm1 := summable_particularFlowGtOne_cumulation hr hsub hζ hε (t - 1)
  have hsum_t := summable_particularFlowGtOne_cumulation hr hsub hζ hε t
  rw [particularFlowGtOne_eq_particularCumulation hr hsub hζ hε t,
    particularFlowGtOne_eq_particularCumulation hr hsub hζ hε (t - 1),
    hsum_t.tsum_eq_zero_add, neg_add, map_neg]
  congr 1
  · simp [pow_one]
  · rw [neg_inj, (Ring.inverse (propagatorFinite A₀ A₁ ζ)).map_tsum hsum_tm1]
    refine tsum_congr fun l => ?_
    have hidx : t - 1 - (l : ℤ) = t - ((l + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hidx, pow_succ', mul_apply_eq_comp]

private lemma isAR1Solution_clmZpow_propagatorFinite [CompleteSpace Y]
    {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) (hζ : ζ ≠ 0)
    (t₀ : ℤ) {c : X} (hc : c ∈ LinearMap.range (projX A₀ A₁ ζ).toLinearMap) :
    IsAR1Solution A₀ A₁ (fun t => clmZpow (propagatorFinite A₀ A₁ ζ) (-(t - t₀)) c) 0 := by
  have hunit := isUnit_propagatorFinite hr hsub hζ
  have hQ0 : (fun s : ℤ => projY A₀ A₁ ζ ((0 : ℤ → Y) s)) = 0 := by ext s; simp
  rw [← hQ0, isAR1Solution_iff_projected_recursion_finite hr hsub hζ
    (fun t => mapsTo_clmZpow_propagatorFinite_range_projX hr hsub hζ _ hc) 0]
  intro t
  simp only [Pi.zero_apply, map_zero, neg_zero, zero_add]
  have hexp : -(t - t₀) = -1 + -(t - 1 - t₀) := by ring
  rw [hexp, clmZpow_add hunit (-1) (-(t - 1 - t₀)), clmZpow_neg_one]; rfl

/-- Theorem 1 (`mr:thm1`, part `(i)`): forward flow representation on $X_\zeta$ for $|\zeta| > 1$.
-/
theorem flowRepresentation_gt_one [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    (hζ : 1 < ‖ζ‖) {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) (t₀ : ℤ) :
    let Hζ := propagatorFinite A₀ A₁ ζ
    let Xζ := LinearMap.range (projX A₀ A₁ ζ).toLinearMap
    let εζ := fun s => projY A₀ A₁ ζ (ε s)
    (∀ c ∈ Xζ,
      let xζ := fun t : ℤ => particularFlowGtOne A₀ A₁ ζ ε t + clmZpow Hζ (-(t - t₀)) c
      (∀ t : ℤ, xζ t ∈ Xζ) ∧
      IsAR1Solution A₀ A₁ xζ εζ ∧
      Tendsto (fun k : ℕ => clmZpow Hζ (-(k : ℤ) - t₀) (xζ (-(k : ℤ)))) atTop (𝓝 c)) ∧
    (∀ xζ : ℤ → X, (∀ t : ℤ, xζ t ∈ Xζ) → IsAR1Solution A₀ A₁ xζ εζ →
      ∃! c : X, c ∈ Xζ ∧
        Tendsto (fun k : ℕ => clmZpow Hζ (-(k : ℤ) - t₀) (xζ (-(k : ℤ)))) atTop (𝓝 c) ∧
        ∀ t : ℤ, xζ t = particularFlowGtOne A₀ A₁ ζ ε t + clmZpow Hζ (-(t - t₀)) c) ∧
    (∀ c ∈ Xζ,
      IsSubexponentialSeries
        (fun t : ℤ => particularFlowGtOne A₀ A₁ ζ ε t + clmZpow Hζ (-(t - t₀)) c) ↔ c = 0) := by
  have hζ_pos : 0 < ‖ζ‖ := zero_lt_one.trans hζ
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp hζ_pos.ne'
  have hunit := isUnit_propagatorFinite hr hsub hζ_ne
  intro Hζ Xζ εζ
  have hgeneral : ∀ xζ : ℤ → X, (∀ t : ℤ, xζ t ∈ Xζ) → IsAR1Solution A₀ A₁ xζ εζ →
      let c := xζ t₀ - particularFlowGtOne A₀ A₁ ζ ε t₀
      c ∈ Xζ ∧
      Tendsto (fun k : ℕ => clmZpow Hζ (-(k : ℤ) - t₀) (xζ (-(k : ℤ)))) atTop (𝓝 c) ∧
      ∀ t : ℤ, xζ t = particularFlowGtOne A₀ A₁ ζ ε t + clmZpow Hζ (-(t - t₀)) c := by
    intro xζ hxζ hsol c
    have hc_mem : c ∈ Xζ := Xζ.sub_mem (hxζ t₀) (particularFlowGtOne_mem_range hr hsub hζ hε t₀)
    have hrec := (isAR1Solution_iff_projected_recursion_finite hr hsub hζ_ne hxζ ε).mp hsol
    have hformula_t : ∀ t : ℤ,
        Tendsto (fun k : ℕ => clmZpow Hζ (-(k : ℤ) - t₀) (xζ (-(k : ℤ)))) atTop
          (𝓝 (clmZpow Hζ (t - t₀) (xζ t - particularFlowGtOne A₀ A₁ ζ ε t))) := by
      intro t
      have hsum_t := summable_particularFlowGtOne_cumulation hr hsub hζ hε t
      have hnat_lim : Tendsto (fun k : ℕ => ((k : ℤ) + t).toNat) atTop atTop :=
        Filter.tendsto_atTop.mpr fun N =>
          Filter.eventually_atTop.mpr ⟨N + t.natAbs, fun k hk => by omega⟩
      have hpart_lim : Tendsto
          (fun k : ℕ => -∑ l ∈ Finset.range ((k : ℤ) + t).toNat,
            ((Ring.inverse Hζ) ^ (l + 1)) (laurentCoeff A₀ A₁ ζ (-1) (εζ (t - l))))
          atTop (𝓝 (particularFlowGtOne A₀ A₁ ζ ε t)) := by
        rw [particularFlowGtOne_eq_particularCumulation hr hsub hζ hε t]
        exact (hsum_t.hasSum.tendsto_sum_nat.comp hnat_lim).neg
      have hdiff_lim : Tendsto
          (fun k : ℕ => clmZpow Hζ (-(t - t₀)) (clmZpow Hζ (-(k : ℤ) - t₀) (xζ (-(k : ℤ)))))
          atTop (𝓝 (xζ t - particularFlowGtOne A₀ A₁ ζ ε t)) := by
        refine (tendsto_const_nhds (x := xζ t).sub hpart_lim).congr' ?_
        filter_upwards [eventually_ge_atTop t.natAbs] with k hk
        have hit := fwd_recursion_iterate hrec t ((k : ℤ) + t).toNat
        have hidx : t - (((k : ℤ) + t).toNat : ℤ) = -(k : ℤ) := by omega
        have hexp : -(((k : ℤ) + t).toNat : ℤ) = -(t - t₀) + (-(k : ℤ) - t₀) := by omega
        have hpow_eq : ((Ring.inverse Hζ) ^ ((k : ℤ) + t).toNat) (xζ (-(k : ℤ))) =
            clmZpow Hζ (-(t - t₀)) (clmZpow Hζ (-(k : ℤ) - t₀) (xζ (-(k : ℤ)))) := by
          rw [← clmZpow_neg_natCast, hexp, clmZpow_add hunit]; rfl
        rw [hidx, hpow_eq] at hit; rw [hit]; abel
      refine ((clmZpow Hζ (t - t₀)).continuous.continuousAt.tendsto.comp hdiff_lim).congr
        fun k => ?_
      change (clmZpow Hζ (t - t₀) * clmZpow Hζ (-(t - t₀)))
        (clmZpow Hζ (-(k : ℤ) - t₀) (xζ (-(k : ℤ)))) = _
      rw [← clmZpow_add hunit, add_neg_cancel, clmZpow_zero, one_apply_eq_self]
    have hlim_t₀ :
        Tendsto (fun k : ℕ => clmZpow Hζ (-(k : ℤ) - t₀) (xζ (-(k : ℤ)))) atTop (𝓝 c) := by
      simpa [c] using hformula_t t₀
    refine ⟨hc_mem, hlim_t₀, fun t => ?_⟩
    have heq := tendsto_nhds_unique (hformula_t t) hlim_t₀
    have hmul := congrArg (clmZpow Hζ (-(t - t₀))) heq
    change (clmZpow Hζ (-(t - t₀)) * clmZpow Hζ (t - t₀))
      (xζ t - particularFlowGtOne A₀ A₁ ζ ε t) = clmZpow Hζ (-(t - t₀)) c at hmul
    rw [← clmZpow_add hunit, neg_add_cancel, clmZpow_zero, one_apply_eq_self] at hmul
    rw [← hmul]; abel
  refine ⟨?_, ?_, ?_⟩
  · intro c hc xζ
    have hxζ_mem : ∀ t : ℤ, xζ t ∈ Xζ := fun t =>
      Xζ.add_mem (particularFlowGtOne_mem_range hr hsub hζ hε t)
        (mapsTo_clmZpow_propagatorFinite_range_projX hr hsub hζ_ne _ hc)
    have hxζ_sol : IsAR1Solution A₀ A₁ xζ εζ := by
      have hadd := (isAR1Solution_particularFlowGtOne hr hsub hζ hε).add
        (isAR1Solution_clmZpow_propagatorFinite hr hsub hζ_ne t₀ hc)
      intro t
      simpa only [Pi.add_apply, Pi.zero_apply, add_zero] using hadd t
    obtain ⟨_, hlim, _⟩ := hgeneral xζ hxζ_mem hxζ_sol
    have hxt₀ : xζ t₀ - particularFlowGtOne A₀ A₁ ζ ε t₀ = c := by simp [xζ]
    rw [hxt₀] at hlim
    exact ⟨hxζ_mem, hxζ_sol, hlim⟩
  · intro xζ hxζ hsol
    obtain ⟨hc_mem, hlim, hrep⟩ := hgeneral xζ hxζ hsol
    refine ⟨xζ t₀ - particularFlowGtOne A₀ A₁ ζ ε t₀, ⟨hc_mem, hlim, hrep⟩, ?_⟩
    rintro c' ⟨_, _, hrep'⟩
    have ht₀ := hrep' t₀
    simp only [sub_self, neg_zero, clmZpow_zero, one_apply_eq_self] at ht₀
    rw [ht₀]; abel
  · intro c _
    refine ⟨fun hsub_x => ?_, fun hc0 => ?_⟩
    · let β : ℝ := (‖ζ‖⁻¹ + 1) / 2
      have hβ_gt : ‖ζ‖⁻¹ < β := by dsimp [β]; linarith [inv_lt_one_of_one_lt₀ hζ]
      obtain ⟨C, hC0, hC⟩ := exists_norm_ringInverse_propagatorFinite_pow_le hr hsub hζ_ne hβ_gt
      exact eq_zero_of_isSubexponentialSeries_clmZpow
        (N := fun n : ℕ => t₀ - (n : ℤ)) (expN := fun n : ℕ => (n : ℤ)) hC0
        ((inv_nonneg.mpr hζ_pos.le).trans hβ_gt.le)
        (by dsimp [β]; linarith [inv_lt_one_of_one_lt₀ hζ])
        (fun a b hab => Nat.cast_injective (sub_right_injective hab))
        (fun n => by have h := Int.natAbs_sub_le t₀ (n : ℤ); rw [Int.natAbs_natCast] at h; omega)
        (fun n => by ring) (fun n => clmZpow_natCast Hζ n)
        (ringInverse_pow_mul_pow hunit) hC
        ((hsub_x.sub (isSubexponentialSeries_particularFlowGtOne hr hsub hζ hε)).congr_eq
          fun t => by simp)
    · subst hc0
      exact (isSubexponentialSeries_particularFlowGtOne hr hsub hζ hε).congr_eq fun t => by simp

end FlowGtOne

/-! ### 4. Theorem 1 (`mr:thm1`), Part `(ii)`: Backward flow for `0 < ‖ζ‖ < 1` -/

section FlowLtOne

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Particular cumulation series (`mr:e2`) for $0 < |\zeta| < 1$, expressed in terms of inverse
powers of weighted forward differences. -/
noncomputable def particularFlowLtOne (A₀ A₁ : X →L[ℂ] Y) (ζ : ℂ) (ε : ℤ → Y) (t : ℤ) : X :=
  ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) •
    laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))
      (invFwdWeightedDiff ζ (k + 1) (fun s => projY A₀ A₁ ζ (ε s)) (t + (k + 1)))

/-- Equivalence between `particularFlowLtOne` and the power series in $H_\zeta$ when
$0 < |\zeta| < 1$. -/
theorem particularFlowLtOne_eq_particularCumulation [CompleteSpace Y]
    {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    (hζ0 : 0 < ‖ζ‖) (hζ1 : ‖ζ‖ < 1) {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) (t : ℤ) :
    particularFlowLtOne A₀ A₁ ζ ε t =
      ∑' m : ℕ,
        ((propagatorFinite A₀ A₁ ζ) ^ m)
          (laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε (t + (m + 1))))) :=
  (particularCumulation_eq_invFwdWeightedDiff_lt_one hr hsub hζ0 hζ1
    (hε.map_clm (projY A₀ A₁ ζ)) t).symm

private lemma summable_particularFlowLtOne_cumulation {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    (hζ1 : ‖ζ‖ < 1) {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) (t : ℤ) :
    Summable (fun m : ℕ =>
      ((propagatorFinite A₀ A₁ ζ) ^ m)
        (laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε (t + (m + 1)))))) := by
  let α : ℝ := (‖ζ‖ + 1) / 2
  have hα_gt : ‖ζ‖ < α := by dsimp [α]; linarith
  have hα0 : 0 ≤ α := (norm_nonneg ζ).trans hα_gt.le
  have hα1 : α < 1 := by dsimp [α]; linarith
  obtain ⟨C, _, hC⟩ := exists_norm_propagatorFinite_pow_le hr hsub hα_gt
  have hε_sub : Summable (fun m : ℕ => ‖projY A₀ A₁ ζ (ε (t + 1 + m))‖ * α ^ m) :=
    (hε.map_clm (projY A₀ A₁ ζ)).summable_norm_mul_pow_add (t + 1) ⟨hα0, hα1⟩
  refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
    (hε_sub.mul_left (C * ‖laurentCoeff A₀ A₁ ζ (-1)‖))).of_norm
  rw [show t + ((m : ℤ) + 1) = t + 1 + (m : ℤ) by ring]
  calc ‖((propagatorFinite A₀ A₁ ζ) ^ m)
          (laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε (t + 1 + m))))‖
      ≤ (C * α ^ m) * (‖laurentCoeff A₀ A₁ ζ (-1)‖ * ‖projY A₀ A₁ ζ (ε (t + 1 + m))‖) :=
        (((propagatorFinite A₀ A₁ ζ) ^ m).le_opNorm_of_le
          ((laurentCoeff A₀ A₁ ζ (-1)).le_opNorm _)).trans
          (mul_le_mul_of_nonneg_right (hC m) (by positivity))
    _ = (C * ‖laurentCoeff A₀ A₁ ζ (-1)‖) * (‖projY A₀ A₁ ζ (ε (t + 1 + m))‖ * α ^ m) := by ring

/-- Subexponentiality of the particular backward cumulation series for $0 < |\zeta| < 1$. -/
theorem isSubexponentialSeries_particularFlowLtOne [CompleteSpace Y]
    {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    (hζ0 : 0 < ‖ζ‖) (hζ1 : ‖ζ‖ < 1) {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) :
    IsSubexponentialSeries (particularFlowLtOne A₀ A₁ ζ ε) := by
  let α : ℝ := (‖ζ‖ + 1) / 2
  have hα_gt : ‖ζ‖ < α := by dsimp [α]; linarith
  have hα0 : 0 ≤ α := (norm_nonneg ζ).trans hα_gt.le
  have hα1 : α < 1 := by dsimp [α]; linarith
  obtain ⟨C, _, hC⟩ := exists_norm_propagatorFinite_pow_le hr hsub hα_gt
  refine (isSubexponentialSeries_tsum_pow_add
    (f := fun (t : ℤ) (m : ℕ) =>
      ((propagatorFinite A₀ A₁ ζ) ^ m)
        (laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε (t + (m + 1))))))
    (C₀ := C * ‖laurentCoeff A₀ A₁ ζ (-1)‖) (α := α)
    (by positivity) hα0 hα1 (hε.map_clm (projY A₀ A₁ ζ))
    (fun t m => ?_)).congr_eq fun t => ?_
  · calc ‖((propagatorFinite A₀ A₁ ζ) ^ m)
            (laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε (t + (m + 1)))))‖
        ≤ (C * α ^ m) * (‖laurentCoeff A₀ A₁ ζ (-1)‖ * ‖projY A₀ A₁ ζ (ε (t + (m + 1)))‖) :=
          (((propagatorFinite A₀ A₁ ζ) ^ m).le_opNorm_of_le
            ((laurentCoeff A₀ A₁ ζ (-1)).le_opNorm _)).trans
            (mul_le_mul_of_nonneg_right (hC m) (by positivity))
      _ = (C * ‖laurentCoeff A₀ A₁ ζ (-1)‖) * α ^ m * ‖projY A₀ A₁ ζ (ε (t + (m + 1)))‖ := by ring
  · exact particularFlowLtOne_eq_particularCumulation hr hsub hζ0 hζ1 hε t

private lemma particularFlowLtOne_mem_range [CompleteSpace Y]
    {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    (hζ0 : 0 < ‖ζ‖) (hζ1 : ‖ζ‖ < 1) {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) (t : ℤ) :
    particularFlowLtOne A₀ A₁ ζ ε t ∈ LinearMap.range (projX A₀ A₁ ζ).toLinearMap := by
  rw [mem_range_projX_iff hr hsub, particularFlowLtOne_eq_particularCumulation hr hsub hζ0 hζ1 hε t]
  have hsum := summable_particularFlowLtOne_cumulation hr hsub hζ1 hε t
  rw [(projX A₀ A₁ ζ).map_tsum hsum]
  refine tsum_congr fun m => ?_
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp hζ0.ne'
  have h1 : laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε (t + (m + 1)))) ∈
      LinearMap.range (projX A₀ A₁ ζ).toLinearMap := by
    rw [mem_range_projX_iff hr hsub]
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun
      (projX_comp_laurentCoeff_neg hr hsub 0) (projY A₀ A₁ ζ (ε (t + (m + 1))))
  exact (mem_range_projX_iff hr hsub).mp
    (mapsTo_clmZpow_propagatorFinite_range_projX hr hsub hζ_ne m h1)

private lemma isAR1Solution_particularFlowLtOne [CompleteSpace Y]
    {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    (hζ0 : 0 < ‖ζ‖) (hζ1 : ‖ζ‖ < 1) {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) :
    IsAR1Solution A₀ A₁ (particularFlowLtOne A₀ A₁ ζ ε) (fun s => projY A₀ A₁ ζ (ε s)) := by
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp hζ0.ne'
  rw [isAR1Solution_iff_projected_recursion_finite_bwd hr hsub hζ_ne
    (particularFlowLtOne_mem_range hr hsub hζ0 hζ1 hε)]
  intro t
  have hsum_tp1 := summable_particularFlowLtOne_cumulation hr hsub hζ1 hε (t + 1)
  have hsum_t := summable_particularFlowLtOne_cumulation hr hsub hζ1 hε t
  rw [particularFlowLtOne_eq_particularCumulation hr hsub hζ0 hζ1 hε t,
    particularFlowLtOne_eq_particularCumulation hr hsub hζ0 hζ1 hε (t + 1),
    hsum_t.tsum_eq_zero_add, (propagatorFinite A₀ A₁ ζ).map_tsum hsum_tp1]
  congr 1
  refine tsum_congr fun m => ?_
  have hidx : t + 1 + ((m : ℤ) + 1) = t + (((m + 1 : ℕ) : ℤ) + 1) := by push_cast; ring
  rw [hidx, pow_succ', mul_apply_eq_comp]

/-- Theorem 1 (`mr:thm1`, part `(ii)`): backward flow representation on $X_\zeta$ for
$0 < |\zeta| < 1$. -/
theorem flowRepresentation_lt_one [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    (hζ0 : 0 < ‖ζ‖) (hζ1 : ‖ζ‖ < 1) {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) (t₀ : ℤ) :
    let Hζ := propagatorFinite A₀ A₁ ζ
    let Xζ := LinearMap.range (projX A₀ A₁ ζ).toLinearMap
    let εζ := fun s => projY A₀ A₁ ζ (ε s)
    (∀ c ∈ Xζ,
      let xζ := fun t : ℤ => particularFlowLtOne A₀ A₁ ζ ε t + clmZpow Hζ (-(t - t₀)) c
      (∀ t : ℤ, xζ t ∈ Xζ) ∧
      IsAR1Solution A₀ A₁ xζ εζ ∧
      Tendsto (fun k : ℕ => clmZpow Hζ ((k : ℤ) - t₀) (xζ k)) atTop (𝓝 c)) ∧
    (∀ xζ : ℤ → X, (∀ t : ℤ, xζ t ∈ Xζ) → IsAR1Solution A₀ A₁ xζ εζ →
      ∃! c : X, c ∈ Xζ ∧
        Tendsto (fun k : ℕ => clmZpow Hζ ((k : ℤ) - t₀) (xζ k)) atTop (𝓝 c) ∧
        ∀ t : ℤ, xζ t = particularFlowLtOne A₀ A₁ ζ ε t + clmZpow Hζ (-(t - t₀)) c) ∧
    (∀ c ∈ Xζ,
      IsSubexponentialSeries
        (fun t : ℤ => particularFlowLtOne A₀ A₁ ζ ε t + clmZpow Hζ (-(t - t₀)) c) ↔ c = 0) := by
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp hζ0.ne'
  have hunit := isUnit_propagatorFinite hr hsub hζ_ne
  intro Hζ Xζ εζ
  have hgeneral : ∀ xζ : ℤ → X, (∀ t : ℤ, xζ t ∈ Xζ) → IsAR1Solution A₀ A₁ xζ εζ →
      let c := xζ t₀ - particularFlowLtOne A₀ A₁ ζ ε t₀
      c ∈ Xζ ∧
      Tendsto (fun k : ℕ => clmZpow Hζ ((k : ℤ) - t₀) (xζ k)) atTop (𝓝 c) ∧
      ∀ t : ℤ, xζ t = particularFlowLtOne A₀ A₁ ζ ε t + clmZpow Hζ (-(t - t₀)) c := by
    intro xζ hxζ hsol c
    have hc_mem : c ∈ Xζ := Xζ.sub_mem (hxζ t₀)
      (particularFlowLtOne_mem_range hr hsub hζ0 hζ1 hε t₀)
    have hrec := (isAR1Solution_iff_projected_recursion_finite_bwd hr hsub hζ_ne hxζ ε).mp hsol
    have hformula_t : ∀ t : ℤ,
        Tendsto (fun k : ℕ => clmZpow Hζ ((k : ℤ) - t₀) (xζ k)) atTop
          (𝓝 (clmZpow Hζ (t - t₀) (xζ t - particularFlowLtOne A₀ A₁ ζ ε t))) := by
      intro t
      have hsum_t := summable_particularFlowLtOne_cumulation hr hsub hζ1 hε t
      have hnat_lim : Tendsto (fun k : ℕ => ((k : ℤ) - t).toNat) atTop atTop :=
        Filter.tendsto_atTop.mpr fun N =>
          Filter.eventually_atTop.mpr ⟨N + t.natAbs, fun k hk => by omega⟩
      have hpart_lim : Tendsto
          (fun k : ℕ => ∑ m ∈ Finset.range ((k : ℤ) - t).toNat,
            (Hζ ^ m) (laurentCoeff A₀ A₁ ζ (-1) (εζ (t + (m + 1)))))
          atTop (𝓝 (particularFlowLtOne A₀ A₁ ζ ε t)) := by
        rw [particularFlowLtOne_eq_particularCumulation hr hsub hζ0 hζ1 hε t]
        exact hsum_t.hasSum.tendsto_sum_nat.comp hnat_lim
      have hdiff_lim : Tendsto
          (fun k : ℕ => clmZpow Hζ (-(t - t₀)) (clmZpow Hζ ((k : ℤ) - t₀) (xζ k)))
          atTop (𝓝 (xζ t - particularFlowLtOne A₀ A₁ ζ ε t)) := by
        refine (tendsto_const_nhds (x := xζ t).sub hpart_lim).congr' ?_
        filter_upwards [eventually_ge_atTop t.natAbs] with k hk
        have hit := bwd_recursion_iterate
          (b := fun s => laurentCoeff A₀ A₁ ζ (-1) (projY A₀ A₁ ζ (ε s))) hrec t ((k : ℤ) - t).toNat
        have hidx : t + (((k : ℤ) - t).toNat : ℤ) = (k : ℤ) := by omega
        have hexp : (((k : ℤ) - t).toNat : ℤ) = -(t - t₀) + ((k : ℤ) - t₀) := by omega
        have hpow_eq : (Hζ ^ ((k : ℤ) - t).toNat) (xζ k) =
            clmZpow Hζ (-(t - t₀)) (clmZpow Hζ ((k : ℤ) - t₀) (xζ k)) := by
          rw [← clmZpow_natCast, hexp, clmZpow_add hunit]; rfl
        rw [hidx, hpow_eq] at hit; rw [hit]; abel
      refine ((clmZpow Hζ (t - t₀)).continuous.continuousAt.tendsto.comp hdiff_lim).congr
        fun k => ?_
      change (clmZpow Hζ (t - t₀) * clmZpow Hζ (-(t - t₀)))
        (clmZpow Hζ ((k : ℤ) - t₀) (xζ k)) = _
      rw [← clmZpow_add hunit, add_neg_cancel, clmZpow_zero, one_apply_eq_self]
    have hlim_t₀ : Tendsto (fun k : ℕ => clmZpow Hζ ((k : ℤ) - t₀) (xζ k)) atTop (𝓝 c) := by
      simpa [c] using hformula_t t₀
    refine ⟨hc_mem, hlim_t₀, fun t => ?_⟩
    have heq := tendsto_nhds_unique (hformula_t t) hlim_t₀
    have hmul := congrArg (clmZpow Hζ (-(t - t₀))) heq
    change (clmZpow Hζ (-(t - t₀)) * clmZpow Hζ (t - t₀))
      (xζ t - particularFlowLtOne A₀ A₁ ζ ε t) = clmZpow Hζ (-(t - t₀)) c at hmul
    rw [← clmZpow_add hunit, neg_add_cancel, clmZpow_zero, one_apply_eq_self] at hmul
    rw [← hmul]; abel
  refine ⟨?_, ?_, ?_⟩
  · intro c hc xζ
    have hxζ_mem : ∀ t : ℤ, xζ t ∈ Xζ := fun t =>
      Xζ.add_mem (particularFlowLtOne_mem_range hr hsub hζ0 hζ1 hε t)
        (mapsTo_clmZpow_propagatorFinite_range_projX hr hsub hζ_ne _ hc)
    have hxζ_sol : IsAR1Solution A₀ A₁ xζ εζ := by
      have hadd := (isAR1Solution_particularFlowLtOne hr hsub hζ0 hζ1 hε).add
        (isAR1Solution_clmZpow_propagatorFinite hr hsub hζ_ne t₀ hc)
      intro t
      simpa only [Pi.add_apply, Pi.zero_apply, add_zero] using hadd t
    obtain ⟨_, hlim, _⟩ := hgeneral xζ hxζ_mem hxζ_sol
    have hxt₀ : xζ t₀ - particularFlowLtOne A₀ A₁ ζ ε t₀ = c := by simp [xζ]
    rw [hxt₀] at hlim
    exact ⟨hxζ_mem, hxζ_sol, hlim⟩
  · intro xζ hxζ hsol
    obtain ⟨hc_mem, hlim, hrep⟩ := hgeneral xζ hxζ hsol
    refine ⟨xζ t₀ - particularFlowLtOne A₀ A₁ ζ ε t₀, ⟨hc_mem, hlim, hrep⟩, ?_⟩
    rintro c' ⟨_, _, hrep'⟩
    have ht₀ := hrep' t₀
    simp only [sub_self, neg_zero, clmZpow_zero, one_apply_eq_self] at ht₀
    rw [ht₀]; abel
  · intro c _
    refine ⟨fun hsub_x => ?_, fun hc0 => ?_⟩
    · let α : ℝ := (‖ζ‖ + 1) / 2
      have hα_gt : ‖ζ‖ < α := by dsimp [α]; linarith
      obtain ⟨C, hC0, hC⟩ := exists_norm_propagatorFinite_pow_le hr hsub hα_gt
      exact eq_zero_of_isSubexponentialSeries_clmZpow
        (N := fun n : ℕ => t₀ + (n : ℤ)) (expN := fun n : ℕ => -(n : ℤ)) hC0
        ((norm_nonneg ζ).trans hα_gt.le) (by dsimp [α]; linarith)
        (fun a b hab => Nat.cast_injective (add_right_injective t₀ hab))
        (fun n => by simpa using Int.natAbs_add_le t₀ (n : ℤ))
        (fun n => by ring) (fun n => clmZpow_neg_natCast Hζ n)
        (pow_mul_ringInverse_pow hunit) hC
        ((hsub_x.sub (isSubexponentialSeries_particularFlowLtOne hr hsub hζ0 hζ1 hε)).congr_eq
          fun t => by simp)
    · subst hc0
      exact (isSubexponentialSeries_particularFlowLtOne hr hsub hζ0 hζ1 hε).congr_eq
        fun t => by simp

end FlowLtOne

end Papers.arxiv_2609_17960
