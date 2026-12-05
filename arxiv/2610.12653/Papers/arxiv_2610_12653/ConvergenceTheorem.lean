module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Jury Radkovski, Suriyah
   Rajalingam Kannagi, "Tropical QFT and the sine-Gordon model", arXiv:2610.12653 (v1),
   https://arxiv.org/abs/2610.12653. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2610_12653.ConvergenceBounds

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Convergence of the Renormalized Tropical Sine-Gordon Expansion and Galerkin Truncation

Formalization of Sections 3.8 and 3.9 (Theorem 1 `\label{thm:convergence}`, uniform/absolute
convergence, PDE/MS/boundary verification, dense resonance poles outside `[0, 2]`, Galerkin ODE
truncation, and zero-mode subtraction) of Borinsky, Radkovski, and Rajalingam Kannagi, "Tropical
QFT and the sine-Gordon model" (`arXiv:2610.12653v1`), under standard Lean axioms.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2610_12653

private def kroneckerPair (j₁ j₂ j : ℕ) : ℝ :=
  (if j₁ + j₂ = j then 1 else 0) + (if Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)) = j then 1 else 0)

/-! ### Section 3: Theorem 1 Convergence, PDE Verification, MS Condition, and `ħ → 0` Limit -/

/-- Renormalized tropical effective action series `\Gamma^\tr_\ren` from `\eqref{eq:ansatz}`. -/
noncomputable def renEffectiveActionSeries (g α φ : ℝ) : ℝ :=
  ∑' p : Σ k : ℕ, Fin (k + 1),
    renAnsatzCoeff g p.1 p.2 * α ^ p.1 * Real.cos ((p.2 : ℝ) * g * φ)

/-- Unfolding equality for `renEffectiveActionSeries`. -/
theorem renEffectiveActionSeries_def :
    renEffectiveActionSeries = fun g α φ ↦
      ∑' p : Σ k : ℕ, Fin (k + 1),
        renAnsatzCoeff g p.1 p.2 * α ^ p.1 * Real.cos ((p.2 : ℝ) * g * φ) := by
  unfold renEffectiveActionSeries; rfl

/-- Pointwise evaluation formula for `renEffectiveActionSeries`. -/
@[simp, grind =] theorem renEffectiveActionSeries_apply (g α φ : ℝ) :
    renEffectiveActionSeries g α φ =
      ∑' p : Σ k : ℕ, Fin (k + 1),
        renAnsatzCoeff g p.1 p.2 * α ^ p.1 * Real.cos ((p.2 : ℝ) * g * φ) := by
  unfold renEffectiveActionSeries; rfl

/-- Partial sums over `k < N` of `\eqref{eq:ansatz}` as a function of `φ`. -/
noncomputable def renEffectiveActionPartial (g α : ℝ) (N : ℕ) (φ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (k + 1),
    renAnsatzCoeff g k j * α ^ k * Real.cos ((j : ℝ) * g * φ)

/-- Unfolding equality for `renEffectiveActionPartial`. -/
theorem renEffectiveActionPartial_def :
    renEffectiveActionPartial = fun g α N φ ↦
      ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (k + 1),
        renAnsatzCoeff g k j * α ^ k * Real.cos ((j : ℝ) * g * φ) := by
  unfold renEffectiveActionPartial; rfl

/-- Pointwise evaluation formula for `renEffectiveActionPartial`. -/
@[simp, grind =] theorem renEffectiveActionPartial_apply (g α : ℝ) (N : ℕ) (φ : ℝ) :
    renEffectiveActionPartial g α N φ =
      ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (k + 1),
        renAnsatzCoeff g k j * α ^ k * Real.cos ((j : ℝ) * g * φ) := by
  unfold renEffectiveActionPartial; rfl

private lemma summable_sigma_fin_norm {f : ℕ → ℕ → ℝ} {M : ℕ → ℝ} (hM : Summable M)
    (h : ∀ k, ∑ j ∈ Finset.range (k + 1), ‖f k j‖ ≤ M k) :
    Summable (fun p : Σ k : ℕ, Fin (k + 1) ↦ ‖f p.1 p.2‖) := by
  rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
  refine ⟨fun _ ↦ Summable.of_finite, hM.of_nonneg_of_le
    (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)⟩
  rw [tsum_fintype]; dsimp only; rw [Fin.sum_univ_eq_sum_range (fun j ↦ ‖f k j‖) (k + 1)]
  exact h k

private lemma tsum_sigma_fin_eq {f : ℕ → ℕ → ℝ}
    (hf : Summable (fun p : Σ k : ℕ, Fin (k + 1) ↦ ‖f p.1 p.2‖)) :
    (∑' p : Σ k : ℕ, Fin (k + 1), f p.1 p.2) = ∑' k : ℕ, ∑ j ∈ Finset.range (k + 1), f k j := by
  rw [hf.of_norm.tsum_sigma' (fun _ ↦ Summable.of_finite)]
  exact tsum_congr fun k ↦ by rw [tsum_fintype]; dsimp only; exact Fin.sum_univ_eq_sum_range _ _

private lemma sum_abs_renAnsatzCoeff_le {g : ℝ} (hg : IsEvenNonResonantCoupling g)
    {k : ℕ} (hk : 3 / (2 - g ^ 2) ≤ (k : ℝ)) :
    ∑ j ∈ Finset.range (k + 1), |renAnsatzCoeff g k j| ≤
      (g ^ 2)⁻¹ * (convergenceRadius g)⁻¹ ^ (k - 1) := by
  have hB1 : ∀ j, 1 ≤ renModeB g k j := fun j ↦
    renModeB_ge_one_of_large hg.g_sq_pos hg.g_sq_lt_two j hk
  have hk2 : 2 ≤ k := by
    have h32 : (3 / 2 : ℝ) < 3 / (2 - g ^ 2) :=
      div_lt_div_of_pos_left (by norm_num) (sub_pos.mpr hg.g_sq_lt_two) (by linarith [hg.g_sq_pos])
    have hk_nat : 1 < k := by exact_mod_cast (show (1 : ℝ) < k by linarith)
    omega
  calc ∑ j ∈ Finset.range (k + 1), |renAnsatzCoeff g k j|
      ≤ ∑ j ∈ Finset.range (k + 1), |renModeB g k j * renAnsatzCoeff g k j| :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (zero_le_one.trans (hB1 j))]
          exact le_mul_of_one_le_left (abs_nonneg _) (hB1 j)
    _ = renModeWeight g k := (renModeWeight_of_two_le g hk2).symm
    _ ≤ (g ^ 2)⁻¹ * (convergenceRadius g)⁻¹ ^ (k - 1) := renModeWeight_le_pow hg (by omega)

private noncomputable def largeOrderThreshold (g : ℝ) : ℕ := max 2 (Nat.ceil (3 / (2 - g ^ 2)))

private noncomputable def majorantTerm (g r : ℝ) (k : ℕ) : ℝ :=
  if k < largeOrderThreshold g then r ^ k * ∑ j ∈ Finset.range (k + 1), |renAnsatzCoeff g k j|
  else (g ^ 2)⁻¹ * r * (r / convergenceRadius g) ^ (k - 1)

private lemma summable_pow_mul_majorantTerm {g r : ℝ} (hg : IsEvenNonResonantCoupling g)
    (hr0 : 0 ≤ r) (hr : r < convergenceRadius g) (d : ℕ) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ d * majorantTerm g r k) := by
  have hR := convergenceRadius_pos hg.g_sq_pos hg.g_sq_lt_two
  let K := largeOrderThreshold g; rw [← summable_nat_add_iff K]
  have hq : ‖r / convergenceRadius g‖ < 1 := by
    rw [Real.norm_of_nonneg (div_nonneg hr0 hR.le), div_lt_one hR]; exact hr
  have hpow := (summable_pow_mul_geometric_of_norm_lt_one d hq).mul_left
    ((g ^ 2)⁻¹ * convergenceRadius g)
  rw [← summable_nat_add_iff K] at hpow
  refine hpow.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_)
  · rw [majorantTerm, ite_eq_right_iff.mpr (by omega)]; positivity
  · have hK1 : 1 ≤ K := le_trans (by norm_num) (le_max_left _ _)
    rw [majorantTerm, ite_eq_right_iff.mpr (by omega)]
    have hpow' : (r / convergenceRadius g) ^ (m + K) =
        (r / convergenceRadius g) ^ (m + K - 1) * (r / convergenceRadius g) := by
      conv_lhs => rw [show m + K = (m + K - 1) + 1 by omega, pow_succ]
    have heq : (g ^ 2)⁻¹ * r * (r / convergenceRadius g) ^ (m + K - 1) =
        (g ^ 2)⁻¹ * convergenceRadius g * (r / convergenceRadius g) ^ (m + K) := by
      rw [hpow']; field_simp [hR.ne']
    rw [heq]; push_cast; ring_nf; rfl

private lemma sum_norm_mode_le_majorantTerm {g α r : ℝ} (hg : IsEvenNonResonantCoupling g)
    (hαr : |α| ≤ r) (k : ℕ) (φ : ℝ) :
    ∑ j ∈ Finset.range (k + 1), ‖renAnsatzCoeff g k j * α ^ k * Real.cos ((j : ℝ) * g * φ)‖ ≤
      majorantTerm g r k := by
  have hr0 : 0 ≤ r := (abs_nonneg α).trans hαr
  have hpt : ∑ j ∈ Finset.range (k + 1),
      ‖renAnsatzCoeff g k j * α ^ k * Real.cos ((j : ℝ) * g * φ)‖ ≤
      r ^ k * ∑ j ∈ Finset.range (k + 1), |renAnsatzCoeff g k j| := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hαr k)
      (abs_nonneg _)) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  refine hpt.trans ?_; rw [majorantTerm]; split_ifs with hk
  · exact le_rfl
  · have hK : largeOrderThreshold g ≤ k := le_of_not_gt hk
    have hK1 : 1 ≤ k := le_trans (by norm_num) (le_trans (le_max_left _ _) hK)
    have hK2 : 3 / (2 - g ^ 2) ≤ (k : ℝ) := Nat.le_of_ceil_le (le_trans (le_max_right _ _) hK)
    refine (mul_le_mul_of_nonneg_left (sum_abs_renAnsatzCoeff_le hg hK2)
      (pow_nonneg hr0 k)).trans_eq ?_
    conv_lhs => arg 1; rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
    rw [div_eq_mul_inv, mul_pow]; ring

private lemma sum_abs_mul_pow_le_majorantTerm {g α r : ℝ} (hg : IsEvenNonResonantCoupling g)
    (hαr : |α| ≤ r) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), |renAnsatzCoeff g k j|) * |α| ^ k ≤ majorantTerm g r k := by
  simpa only [Real.norm_eq_abs, abs_mul, abs_pow, mul_zero, Real.cos_zero, abs_one, mul_one,
    Finset.sum_mul] using sum_norm_mode_le_majorantTerm hg hαr k 0

/-- Absolute convergence of `\eqref{eq:ansatz}` over `(k, j)` for `|α| < convergenceRadius g`. -/
theorem renEffectiveActionSeries_summable_norm {g α : ℝ} (hg : IsEvenNonResonantCoupling g)
    (hα : |α| < convergenceRadius g) (φ : ℝ) :
    Summable (fun p : Σ k : ℕ, Fin (k + 1) ↦
      ‖renAnsatzCoeff g p.1 p.2 * α ^ p.1 * Real.cos ((p.2 : ℝ) * g * φ)‖) :=
  summable_sigma_fin_norm (by simpa using summable_pow_mul_majorantTerm hg (abs_nonneg α) hα 0)
    (fun k ↦ sum_norm_mode_le_majorantTerm hg le_rfl k φ)

/-- Iterated `ℕ`-sum representation of `renEffectiveActionSeries` inside the convergence radius. -/
theorem renEffectiveActionSeries_eq_tsum_nat {g α : ℝ} (hg : IsEvenNonResonantCoupling g)
    (hα : |α| < convergenceRadius g) (φ : ℝ) :
    renEffectiveActionSeries g α φ =
      ∑' k : ℕ, ∑ j ∈ Finset.range (k + 1),
        renAnsatzCoeff g k j * α ^ k * Real.cos ((j : ℝ) * g * φ) := by
  rw [renEffectiveActionSeries_apply]
  exact @tsum_sigma_fin_eq
    (fun k j ↦ renAnsatzCoeff g k j * α ^ k * Real.cos ((j : ℝ) * g * φ))
    (renEffectiveActionSeries_summable_norm hg hα φ)

/-- Uniform convergence of the partial sums of `\eqref{eq:ansatz}` over `φ ∈ ℝ`. -/
theorem tendstoUniformly_renEffectiveActionPartial {g α : ℝ} (hg : IsEvenNonResonantCoupling g)
    (hα : |α| < convergenceRadius g) :
    TendstoUniformly (renEffectiveActionPartial g α) (renEffectiveActionSeries g α) atTop := by
  have hmaj : Summable (majorantTerm g |α|) := by
    simpa using summable_pow_mul_majorantTerm hg (abs_nonneg α) hα 0
  have hu := tendstoUniformly_tsum_nat hmaj fun k φ ↦
    (norm_sum_le _ _).trans (sum_norm_mode_le_majorantTerm hg le_rfl k φ)
  have hlim : (fun φ ↦ ∑' k : ℕ, ∑ j ∈ Finset.range (k + 1),
      renAnsatzCoeff g k j * α ^ k * Real.cos ((j : ℝ) * g * φ)) =
      renEffectiveActionSeries g α :=
    funext fun φ ↦ (renEffectiveActionSeries_eq_tsum_nat hg hα φ).symm
  rw [hlim] at hu; exact hu

private lemma sum_pow_mul_abs_le {g α : ℝ} (hg : IsEvenNonResonantCoupling g) (k p : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (j : ℝ) ^ p * |renAnsatzCoeff g k j| * |α| ^ k ≤
      (k : ℝ) ^ p * majorantTerm g |α| k := by
  calc ∑ j ∈ Finset.range (k + 1), (j : ℝ) ^ p * |renAnsatzCoeff g k j| * |α| ^ k
      ≤ ∑ j ∈ Finset.range (k + 1), (k : ℝ) ^ p * (|renAnsatzCoeff g k j| * |α| ^ k) :=
        Finset.sum_le_sum fun j hj ↦ by
          have hj' : (j : ℝ) ^ p ≤ (k : ℝ) ^ p := pow_le_pow_left₀ (Nat.cast_nonneg j)
            (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) p
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hj' (by positivity)
    _ = (k : ℝ) ^ p * ((∑ j ∈ Finset.range (k + 1), |renAnsatzCoeff g k j|) * |α| ^ k) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ (k : ℝ) ^ p * majorantTerm g |α| k :=
        mul_le_mul_of_nonneg_left (sum_abs_mul_pow_le_majorantTerm hg le_rfl k) (by positivity)

private lemma norm_dphi1_mode_le {g α : ℝ} (hg : IsEvenNonResonantCoupling g) (k : ℕ) (t : ℝ) :
    ‖∑ j ∈ Finset.range (k + 1),
      -((j : ℝ) * g) * renAnsatzCoeff g k j * α ^ k * Real.sin ((j : ℝ) * g * t)‖ ≤
      |g| * ((k : ℝ) * majorantTerm g |α| k) := by
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ |g| * ∑ j ∈ Finset.range (k + 1), (j : ℝ) ^ 1 * |renAnsatzCoeff g k j| * |α| ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_mul,
            abs_of_nonneg (Nat.cast_nonneg j), abs_pow, pow_one]
          exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)).trans_eq
            (by ring)
    _ ≤ _ := by simpa only [pow_one] using
        mul_le_mul_of_nonneg_left (sum_pow_mul_abs_le hg k 1) (abs_nonneg g)

private lemma norm_dphi2_mode_le {g α : ℝ} (hg : IsEvenNonResonantCoupling g) (k : ℕ) (t : ℝ) :
    ‖∑ j ∈ Finset.range (k + 1),
      -((j : ℝ) ^ 2 * g ^ 2) * renAnsatzCoeff g k j * α ^ k * Real.cos ((j : ℝ) * g * t)‖ ≤
      g ^ 2 * ((k : ℝ) ^ 2 * majorantTerm g |α| k) := by
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ g ^ 2 * ∑ j ∈ Finset.range (k + 1), (j : ℝ) ^ 2 * |renAnsatzCoeff g k j| * |α| ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_mul,
            abs_of_nonneg (sq_nonneg (j : ℝ)), abs_of_pos hg.g_sq_pos, abs_pow]
          exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans_eq
            (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_pow_mul_abs_le hg k 2) hg.g_sq_pos.le

private lemma hasDerivAt_cosSum (S : Finset ℕ) (a : ℕ → ℝ) (g φ : ℝ) :
    HasDerivAt (fun t ↦ ∑ j ∈ S, a j * Real.cos ((j : ℝ) * g * t))
      (∑ j ∈ S, -((j : ℝ) * g) * a j * Real.sin ((j : ℝ) * g * φ)) φ :=
  HasDerivAt.fun_sum fun j _ ↦ (((Real.hasDerivAt_cos ((j : ℝ) * g * φ)).comp φ
    (by simpa using (hasDerivAt_id φ).const_mul ((j : ℝ) * g))).const_mul (a j)).congr_deriv
    (by ring)

private lemma hasDerivAt_sinSum (S : Finset ℕ) (a : ℕ → ℝ) (g φ : ℝ) :
    HasDerivAt (fun t ↦ ∑ j ∈ S, -((j : ℝ) * g) * a j * Real.sin ((j : ℝ) * g * t))
      (∑ j ∈ S, -((j : ℝ) ^ 2 * g ^ 2) * a j * Real.cos ((j : ℝ) * g * φ)) φ :=
  HasDerivAt.fun_sum fun j _ ↦ (((Real.hasDerivAt_sin ((j : ℝ) * g * φ)).comp φ
    (by simpa using (hasDerivAt_id φ).const_mul ((j : ℝ) * g))).const_mul
    (-((j : ℝ) * g) * a j)).congr_deriv (by ring)

/-- Termwise first derivative of `renEffectiveActionSeries` with respect to `φ`. -/
theorem hasDerivAt_renEffectiveActionSeries_phi {g α : ℝ} (hg : IsEvenNonResonantCoupling g)
    (hα : |α| < convergenceRadius g) (φ : ℝ) :
    HasDerivAt (renEffectiveActionSeries g α)
      (∑' k : ℕ, ∑ j ∈ Finset.range (k + 1),
        -((j : ℝ) * g) * renAnsatzCoeff g k j * α ^ k * Real.sin ((j : ℝ) * g * φ)) φ := by
  have hu := (summable_pow_mul_majorantTerm hg (abs_nonneg α) hα 1).mul_left |g|
  have hderiv : ∀ k t, HasDerivAt (fun s ↦ ∑ j ∈ Finset.range (k + 1),
      renAnsatzCoeff g k j * α ^ k * Real.cos ((j : ℝ) * g * s))
      (∑ j ∈ Finset.range (k + 1),
        -((j : ℝ) * g) * renAnsatzCoeff g k j * α ^ k * Real.sin ((j : ℝ) * g * t)) t :=
    fun k t ↦ (hasDerivAt_cosSum (Finset.range (k + 1)) (fun j ↦ renAnsatzCoeff g k j * α ^ k)
      g t).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ Finset.sum_congr rfl fun _ _ ↦
        by ring) |>.congr_deriv (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have h0 : Summable (majorantTerm g |α|) := by
    simpa using summable_pow_mul_majorantTerm hg (abs_nonneg α) hα 0
  have hsum0 : Summable (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
      renAnsatzCoeff g k j * α ^ k * Real.cos ((j : ℝ) * g * 0)) :=
    h0.of_norm_bounded fun k ↦ (norm_sum_le _ _).trans (sum_norm_mode_le_majorantTerm hg le_rfl k 0)
  exact (hasDerivAt_tsum hu hderiv (fun k t ↦ by
    simpa only [pow_one] using norm_dphi1_mode_le hg k t) hsum0 φ).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ renEffectiveActionSeries_eq_tsum_nat hg hα t)

/-- Termwise second derivative of `renEffectiveActionSeries` with respect to `φ`. -/
theorem hasDerivAt_renEffectiveActionSeries_phi_deriv {g α : ℝ}
    (hg : IsEvenNonResonantCoupling g) (hα : |α| < convergenceRadius g) (φ : ℝ) :
    HasDerivAt (fun t ↦ ∑' k : ℕ, ∑ j ∈ Finset.range (k + 1),
        -((j : ℝ) * g) * renAnsatzCoeff g k j * α ^ k * Real.sin ((j : ℝ) * g * t))
      (∑' k : ℕ, ∑ j ∈ Finset.range (k + 1),
        -((j : ℝ) ^ 2 * g ^ 2) * renAnsatzCoeff g k j * α ^ k * Real.cos ((j : ℝ) * g * φ)) φ := by
  have hu := (summable_pow_mul_majorantTerm hg (abs_nonneg α) hα 2).mul_left (g ^ 2)
  have hderiv : ∀ k t, HasDerivAt (fun s ↦ ∑ j ∈ Finset.range (k + 1),
      -((j : ℝ) * g) * renAnsatzCoeff g k j * α ^ k * Real.sin ((j : ℝ) * g * s))
      (∑ j ∈ Finset.range (k + 1),
        -((j : ℝ) ^ 2 * g ^ 2) * renAnsatzCoeff g k j * α ^ k * Real.cos ((j : ℝ) * g * t)) t :=
    fun k t ↦ (hasDerivAt_sinSum (Finset.range (k + 1)) (fun j ↦ renAnsatzCoeff g k j * α ^ k)
      g t).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ Finset.sum_congr rfl fun _ _ ↦
        by ring) |>.congr_deriv (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hsum0 : Summable (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
      -((j : ℝ) * g) * renAnsatzCoeff g k j * α ^ k * Real.sin ((j : ℝ) * g * 0)) := by simp
  exact hasDerivAt_tsum hu hderiv (fun k t ↦ norm_dphi2_mode_le hg k t) hsum0 φ

private lemma deriv2_renEffectiveActionSeries_phi {g α : ℝ} (hg : IsEvenNonResonantCoupling g)
    (hα : |α| < convergenceRadius g) (φ : ℝ) :
    deriv (deriv (renEffectiveActionSeries g α)) φ =
      ∑' k : ℕ, ∑ j ∈ Finset.range (k + 1),
        -((j : ℝ) ^ 2 * g ^ 2) * renAnsatzCoeff g k j * α ^ k * Real.cos ((j : ℝ) * g * φ) := by
  rw [show deriv (renEffectiveActionSeries g α) = fun t ↦ ∑' k : ℕ, ∑ j ∈ Finset.range (k + 1),
      -((j : ℝ) * g) * renAnsatzCoeff g k j * α ^ k * Real.sin ((j : ℝ) * g * t) from
      funext fun t ↦ (hasDerivAt_renEffectiveActionSeries_phi hg hα t).deriv,
    (hasDerivAt_renEffectiveActionSeries_phi_deriv hg hα φ).deriv]

/-- Termwise derivative of `renEffectiveActionSeries` with respect to `α`. -/
theorem hasDerivAt_renEffectiveActionSeries_alpha {g α : ℝ} (hg : IsEvenNonResonantCoupling g)
    (hα : |α| < convergenceRadius g) (φ : ℝ) :
    HasDerivAt (fun a ↦ renEffectiveActionSeries g a φ)
      (∑' k : ℕ, ∑ j ∈ Finset.range (k + 1),
        (k : ℝ) * renAnsatzCoeff g k j * α ^ (k - 1) * Real.cos ((j : ℝ) * g * φ)) α := by
  let r := (|α| + convergenceRadius g) / 2
  have hR := convergenceRadius_pos hg.g_sq_pos hg.g_sq_lt_two
  have hαr : |α| < r := by dsimp [r]; linarith
  have hrR : r < convergenceRadius g := by dsimp [r]; linarith
  have hr0 : 0 < r := lt_of_le_of_lt (abs_nonneg α) hαr
  let u : ℕ → ℝ := fun k ↦ r⁻¹ * ((k : ℝ) ^ 1 * majorantTerm g r k)
  have hu : Summable u := (summable_pow_mul_majorantTerm hg hr0.le hrR 1).mul_left r⁻¹
  have hderiv : ∀ k a, a ∈ Metric.ball (0 : ℝ) r →
      HasDerivAt (fun s ↦ ∑ j ∈ Finset.range (k + 1),
        renAnsatzCoeff g k j * s ^ k * Real.cos ((j : ℝ) * g * φ))
        (∑ j ∈ Finset.range (k + 1),
          (k : ℝ) * renAnsatzCoeff g k j * a ^ (k - 1) * Real.cos ((j : ℝ) * g * φ)) a :=
    fun k a _ ↦ HasDerivAt.fun_sum fun j _ ↦ ((ansatzMode_pren_eigenvector g φ k j a).1.const_mul
      (renAnsatzCoeff g k j)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp; ring) |>.congr_deriv (by ring)
  have hbound : ∀ k a, a ∈ Metric.ball (0 : ℝ) r →
      ‖∑ j ∈ Finset.range (k + 1),
        (k : ℝ) * renAnsatzCoeff g k j * a ^ (k - 1) * Real.cos ((j : ℝ) * g * φ)‖ ≤ u k := by
    intro k a ha
    have har : |a| ≤ r := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ha; exact ha.le
    rcases k with _ | k
    · simp [u]
    · refine (norm_sum_le _ _).trans ?_
      have h1 : ∑ j ∈ Finset.range (k + 2),
          ‖((k + 1 : ℕ) : ℝ) * renAnsatzCoeff g (k + 1) j * a ^ k *
            Real.cos ((j : ℝ) * g * φ)‖ ≤
          ((k + 1 : ℕ) : ℝ) * r ^ k *
            ∑ j ∈ Finset.range (k + 2), |renAnsatzCoeff g (k + 1) j| := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) har _)
          (by positivity)) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq
          (by ring)
      have h2 := mul_le_mul_of_nonneg_left
        (sum_abs_mul_pow_le_majorantTerm hg (abs_of_pos hr0).le (k + 1))
        (by positivity : 0 ≤ r⁻¹ * ((k + 1 : ℕ) : ℝ))
      have heq : r⁻¹ * ((k + 1 : ℕ) : ℝ) * ((∑ j ∈ Finset.range (k + 2),
          |renAnsatzCoeff g (k + 1) j|) * |r| ^ (k + 1)) = ((k + 1 : ℕ) : ℝ) * r ^ k *
          ∑ j ∈ Finset.range (k + 2), |renAnsatzCoeff g (k + 1) j| := by
        rw [abs_of_pos hr0, pow_succ']; field_simp [hr0.ne']
      exact h1.trans (heq ▸ h2.trans_eq (by simp only [u, pow_one]; ring))
  have hsum0 : Summable (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
      renAnsatzCoeff g k j * (0 : ℝ) ^ k * Real.cos ((j : ℝ) * g * φ)) := by
    have hz : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1),
        renAnsatzCoeff g k j * (0 : ℝ) ^ k * Real.cos ((j : ℝ) * g * φ) = 0 :=
      fun k ↦ by rcases k with _ | k <;> simp
    simp [hz]
  have hmem : α ∈ Metric.ball (0 : ℝ) r := by
    simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hαr
  exact (hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) r).isPreconnected hderiv hbound (Metric.mem_ball_self hr0) hsum0
    hmem).congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hmem)
      fun a ha ↦ by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ha
        exact renEffectiveActionSeries_eq_tsum_nat hg (ha.trans hrR) φ)

/-- Trigonometric product identity
`cos(j₁ * x) * cos(j₂ * x) = 1/2 * (cos((j₁+j₂)x) + cos(|j₁-j₂|x))`. -/
theorem cos_mul_cos_eq_half_add (j₁ j₂ : ℕ) (x : ℝ) :
    Real.cos ((j₁ : ℝ) * x) * Real.cos ((j₂ : ℝ) * x) =
      (1 / 2 : ℝ) * (Real.cos (((j₁ + j₂ : ℕ) : ℝ) * x) +
        Real.cos ((Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)) : ℝ) * x)) := by
  have hdiff : Real.cos ((Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)) : ℝ) * x) =
      Real.cos (((j₁ : ℝ) - (j₂ : ℝ)) * x) := by
    rcases le_total j₁ j₂ with hle | hle
    · rw [show Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)) = j₂ - j₁ by omega, Nat.cast_sub hle,
        show ((j₂ : ℝ) - j₁) * x = -(((j₁ : ℝ) - j₂) * x) by ring, Real.cos_neg]
    · rw [show Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)) = j₁ - j₂ by omega, Nat.cast_sub hle]
  rw [hdiff, Nat.cast_add, add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring

private lemma cos_double_sum_proj (K k₁ k₂ : ℕ) (hk : k₁ + k₂ ≤ K) (g φ : ℝ) (p q : ℕ → ℝ) :
    (∑ j₁ ∈ Finset.range (k₁ + 1), p j₁ * Real.cos ((j₁ : ℝ) * g * φ)) *
      (∑ j₂ ∈ Finset.range (k₂ + 1), -((j₂ : ℝ) ^ 2 * g ^ 2) * q j₂ * Real.cos ((j₂ : ℝ) * g * φ)) =
      ∑ j ∈ Finset.range (K + 1),
        (-(g ^ 2) / 2 * ∑ j₁ ∈ Finset.range (k₁ + 1), ∑ j₂ ∈ Finset.range (k₂ + 1),
          p j₁ * ((j₂ : ℝ) ^ 2 * q j₂) * kroneckerPair j₁ j₂ j) *
          Real.cos ((j : ℝ) * g * φ) := by
  have hproj : ∀ j₁ ∈ Finset.range (k₁ + 1), ∀ j₂ ∈ Finset.range (k₂ + 1),
      Real.cos ((j₁ : ℝ) * g * φ) * Real.cos ((j₂ : ℝ) * g * φ) =
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range (K + 1), kroneckerPair j₁ j₂ j *
          Real.cos ((j : ℝ) * g * φ) := fun j₁ hj₁ j₂ hj₂ ↦ by
    have hj₁' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
    have hj₂' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
    have h1 := cos_mul_cos_eq_half_add j₁ j₂ (g * φ)
    simp_rw [mul_assoc] at h1 ⊢; rw [h1]; congr 1
    simp_rw [kroneckerPair, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_range]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lt_succ_of_le (by omega)) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lt_succ_of_le (by omega)) h)]
  rw [Finset.sum_mul]
  calc _ = ∑ j₁ ∈ Finset.range (k₁ + 1), ∑ j₂ ∈ Finset.range (k₂ + 1),
        ∑ j ∈ Finset.range (K + 1),
          (-(g ^ 2) / 2 * (p j₁ * ((j₂ : ℝ) ^ 2 * q j₂) * kroneckerPair j₁ j₂ j)) *
            Real.cos ((j : ℝ) * g * φ) := by
        refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
        rw [show p j₁ * Real.cos ((j₁ : ℝ) * g * φ) *
              (-((j₂ : ℝ) ^ 2 * g ^ 2) * q j₂ * Real.cos ((j₂ : ℝ) * g * φ)) =
            -(g ^ 2) * (p j₁ * ((j₂ : ℝ) ^ 2 * q j₂)) *
              (Real.cos ((j₁ : ℝ) * g * φ) * Real.cos ((j₂ : ℝ) * g * φ)) by ring,
          hproj j₁ hj₁ j₂ hj₂, ← mul_assoc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = _ := by
        simp_rw [Finset.sum_comm (s := Finset.range (k₂ + 1)) (t := Finset.range (K + 1))]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [← Finset.sum_mul]; refine congrArg (· * Real.cos ((j : ℝ) * g * φ)) ?_
        simp_rw [← Finset.mul_sum]

private lemma pde_coeff_identity {g : ℝ} (hg : IsEvenNonResonantCoupling g) (k : ℕ) (φ : ℝ) :
    let A : ℕ → ℝ → ℝ := fun m t ↦ ∑ j ∈ Finset.range (m + 1),
      renAnsatzCoeff g m j * Real.cos ((j : ℝ) * g * t)
    let P : ℕ → ℝ → ℝ := fun m t ↦ ((2 - g ^ 2) * (m : ℝ) - 2) * A m t
    let D2 : ℕ → ℝ → ℝ := fun m t ↦ ∑ j ∈ Finset.range (m + 1),
      -((j : ℝ) ^ 2 * g ^ 2) * renAnsatzCoeff g m j * Real.cos ((j : ℝ) * g * t)
    P k φ - D2 k φ = ∑ k₁₂ ∈ Finset.antidiagonal k, P k₁₂.1 φ * D2 k₁₂.2 φ := by
  intro A P D2
  have hP_sub : P k φ - D2 k φ = ∑ j ∈ Finset.range (k + 1),
      renModeB g k j * renAnsatzCoeff g k j * Real.cos ((j : ℝ) * g * φ) := by
    dsimp only [P, A, D2]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [renModeB_apply]; ring
  rcases lt_trichotomy k 1 with hk0 | rfl | hk2
  · obtain rfl : k = 0 := by omega
    simp [P, A, D2]
  · simp [P, A, D2, Finset.Nat.antidiagonal_succ, Finset.sum_range_succ]; ring
  · have hanti : ∑ k₁₂ ∈ Finset.antidiagonal k, P k₁₂.1 φ * D2 k₁₂.2 φ =
        ∑ k₁ ∈ Finset.Ico 1 k, P k₁ φ * D2 (k - k₁) φ := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ P a φ * D2 b φ) k,
        Finset.sum_range_succ]
      simp only [Nat.sub_self, show D2 0 φ = 0 by simp [D2], mul_zero, add_zero]
      rw [show Finset.range k = insert 0 (Finset.Ico 1 k) by
          ext x; simp [Finset.mem_Ico]; omega,
        Finset.sum_insert (by simp), show P 0 φ = 0 by simp [P, A], zero_mul, zero_add]
    rw [hP_sub, hanti]
    have hterm : ∀ k₁ ∈ Finset.Ico 1 k, P k₁ φ * D2 (k - k₁) φ =
        ∑ j ∈ Finset.range (k + 1),
          (-(g ^ 2) / 2 * ((2 - g ^ 2) * (k₁ : ℝ) - 2) *
            ∑ j₁ ∈ Finset.range (k₁ + 1), ∑ j₂ ∈ Finset.range (k - k₁ + 1),
              (j₂ : ℝ) ^ 2 * renAnsatzCoeff g k₁ j₁ * renAnsatzCoeff g (k - k₁) j₂ *
                kroneckerPair j₁ j₂ j) * Real.cos ((j : ℝ) * g * φ) := fun k₁ hk₁ ↦ by
      have hk₁m := Finset.mem_Ico.mp hk₁; dsimp only [P, A, D2]
      rw [mul_assoc ((2 - g ^ 2) * (k₁ : ℝ) - 2),
        cos_double_sum_proj k k₁ (k - k₁) (by omega) g φ
          (renAnsatzCoeff g k₁) (renAnsatzCoeff g (k - k₁)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc]; refine congrArg (· * Real.cos ((j : ℝ) * g * φ)) ?_
      have hs : ∀ j₁ j₂ : ℕ,
          renAnsatzCoeff g k₁ j₁ * ((j₂ : ℝ) ^ 2 * renAnsatzCoeff g (k - k₁) j₂) *
            kroneckerPair j₁ j₂ j =
          (j₂ : ℝ) ^ 2 * renAnsatzCoeff g k₁ j₁ * renAnsatzCoeff g (k - k₁) j₂ *
            kroneckerPair j₁ j₂ j := fun _ _ ↦ by ring
      simp_rw [hs]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.sum_mul,
      renAnsatzCoeff_solves_recursion hg hk2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
      renRecursionRHS_apply, Finset.mul_sum]
    exact congrArg (· * Real.cos ((j : ℝ) * g * φ)) (Finset.sum_congr rfl fun _ _ ↦ by
      dsimp only [kroneckerPair]; ring)

/-- Cleared-denominator PDE verification: for all `|α| < convergenceRadius g` and all `φ : ℝ`,
`(-2 Γ + (2 - g^2) α ∂_α Γ) * (1 - ∂_φ^2 Γ) = ∂_φ^2 Γ`. -/
theorem renEffectiveActionSeries_pde_cleared {g α : ℝ} (hg : IsEvenNonResonantCoupling g)
    (hα : |α| < convergenceRadius g) (φ : ℝ) :
    (-2 * renEffectiveActionSeries g α φ +
        (2 - g ^ 2) * α * deriv (fun a ↦ renEffectiveActionSeries g a φ) α) *
      (1 - deriv (deriv (renEffectiveActionSeries g α)) φ) =
      deriv (deriv (renEffectiveActionSeries g α)) φ := by
  let A : ℕ → ℝ → ℝ := fun k t ↦ ∑ j ∈ Finset.range (k + 1),
    renAnsatzCoeff g k j * Real.cos ((j : ℝ) * g * t)
  let P : ℕ → ℝ → ℝ := fun k t ↦ ((2 - g ^ 2) * (k : ℝ) - 2) * A k t
  let D2 : ℕ → ℝ → ℝ := fun k t ↦ ∑ j ∈ Finset.range (k + 1),
    -((j : ℝ) ^ 2 * g ^ 2) * renAnsatzCoeff g k j * Real.cos ((j : ℝ) * g * t)
  have hA_bound : ∀ k : ℕ, |A k φ| * |α| ^ k ≤ majorantTerm g |α| k := fun k ↦
    (mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)))
      (by positivity)).trans (sum_abs_mul_pow_le_majorantTerm hg le_rfl k)
  have hM0 : Summable (majorantTerm g |α|) := by
    simpa using summable_pow_mul_majorantTerm hg (abs_nonneg α) hα 0
  have hS0_norm : Summable (fun k : ℕ ↦ ‖A k φ * α ^ k‖) :=
    hM0.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by rw [Real.norm_eq_abs, abs_mul, abs_pow]; exact hA_bound k)
  have hSP_norm : Summable (fun k : ℕ ↦ ‖P k φ * α ^ k‖) := by
    have h1 := (summable_pow_mul_majorantTerm hg (abs_nonneg α) hα 1).mul_left |2 - g ^ 2|
    refine (h1.add (hM0.mul_left 2)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, mul_assoc]
    have habs : |(2 - g ^ 2) * (k : ℝ) - 2| ≤ |2 - g ^ 2| * (k : ℝ) + 2 :=
      (abs_sub _ _).trans (by
        rw [abs_mul, show |(k : ℝ)| = k from abs_of_nonneg (Nat.cast_nonneg k),
          abs_of_pos (two_pos : (0 : ℝ) < 2)])
    exact (mul_le_mul habs (hA_bound k) (by positivity) (by positivity)).trans_eq
      (by rw [pow_one]; ring)
  have hSD2_norm : Summable (fun k : ℕ ↦ ‖D2 k φ * α ^ k‖) := by
    refine ((summable_pow_mul_majorantTerm hg (abs_nonneg α) hα 2).mul_left
      (g ^ 2)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    have heq : D2 k φ * α ^ k = ∑ j ∈ Finset.range (k + 1),
        -((j : ℝ) ^ 2 * g ^ 2) * renAnsatzCoeff g k j * α ^ k * Real.cos ((j : ℝ) * g * φ) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]; exact norm_dphi2_mode_le hg k φ
  have hΓ_eq : renEffectiveActionSeries g α φ = ∑' k : ℕ, A k φ * α ^ k := by
    rw [renEffectiveActionSeries_eq_tsum_nat hg hα φ]
    exact tsum_congr fun k ↦ by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hd_alpha_fun : deriv (fun a ↦ renEffectiveActionSeries g a φ) α =
      ∑' k : ℕ, (k : ℝ) * A k φ * α ^ (k - 1) := by
    rw [(hasDerivAt_renEffectiveActionSeries_alpha hg hα φ).deriv]
    exact tsum_congr fun k ↦ by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hSα_deriv : Summable (fun k : ℕ ↦ (k : ℝ) * A k φ * α ^ (k - 1)) := by
    by_cases hα0 : α = 0
    · subst hα0; exact summable_of_ne_finset_zero (s := Finset.range 2) fun k hk ↦ by
        rw [zero_pow (by simp only [Finset.mem_range, not_lt] at hk; omega), mul_zero]
    · rw [show (fun k : ℕ ↦ (k : ℝ) * A k φ * α ^ (k - 1)) =
          fun k : ℕ ↦ (α⁻¹ * ((k : ℝ) * A k φ * α ^ k)) from funext fun k ↦ by
        rcases k with _ | k <;> [simp; (rw [Nat.add_sub_cancel, pow_succ']; field_simp [hα0])]]
      exact ((summable_pow_mul_majorantTerm hg (abs_nonneg α) hα 1).of_norm_bounded fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_pow,
          pow_one, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hA_bound k) (Nat.cast_nonneg k)).mul_left α⁻¹
  have hPren_eq : -2 * renEffectiveActionSeries g α φ +
      (2 - g ^ 2) * α * deriv (fun a ↦ renEffectiveActionSeries g a φ) α =
      ∑' k : ℕ, P k φ * α ^ k := by
    rw [hΓ_eq, hd_alpha_fun, ← hS0_norm.of_norm.tsum_mul_left (-2),
      ← hSα_deriv.tsum_mul_left ((2 - g ^ 2) * α),
      ← (hS0_norm.of_norm.mul_left (-2)).tsum_add (hSα_deriv.mul_left ((2 - g ^ 2) * α))]
    refine tsum_congr fun k ↦ ?_; dsimp only [P]
    rcases k with _ | k <;> [simp; (simp [pow_succ]; ring)]
  have hd_phi2 : deriv (deriv (renEffectiveActionSeries g α)) φ = ∑' k : ℕ, D2 k φ * α ^ k := by
    rw [deriv2_renEffectiveActionSeries_phi hg hα φ]
    exact tsum_congr fun k ↦ by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hPren_eq, hd_phi2]
  have hprod : (∑' k₁ : ℕ, P k₁ φ * α ^ k₁) * (∑' k₂ : ℕ, D2 k₂ φ * α ^ k₂) =
      ∑' k : ℕ, (∑ k₁₂ ∈ Finset.antidiagonal k, P k₁₂.1 φ * D2 k₁₂.2 φ) * α ^ k := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hSP_norm hSD2_norm]
    exact tsum_congr fun k ↦ by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [← Finset.mem_antidiagonal.mp hx, pow_add]; ring
  suffices hsub : (∑' k : ℕ, P k φ * α ^ k) - (∑' k : ℕ, D2 k φ * α ^ k) =
      (∑' k : ℕ, P k φ * α ^ k) * (∑' k : ℕ, D2 k φ * α ^ k) by linarith
  rw [← hSP_norm.of_norm.tsum_sub hSD2_norm.of_norm, hprod]
  exact tsum_congr fun k ↦ by rw [← sub_mul, pde_coeff_identity hg k φ]

/-- Renormalized tropical loop PDE `\eqref{eq:PDEren}` wherever `1 - ∂_φ^2 Γ ≠ 0`. -/
theorem renEffectiveActionSeries_solves_pde {g α : ℝ} (hg : IsEvenNonResonantCoupling g)
    (hα : |α| < convergenceRadius g) (φ : ℝ)
    (hne : 1 - deriv (deriv (renEffectiveActionSeries g α)) φ ≠ 0) :
    -2 * renEffectiveActionSeries g α φ +
        (2 - g ^ 2) * α * deriv (fun a ↦ renEffectiveActionSeries g a φ) α =
      (1 - deriv (deriv (renEffectiveActionSeries g α)) φ)⁻¹ - 1 := by
  have hcl := renEffectiveActionSeries_pde_cleared hg hα φ; field_simp [hne]; linarith

private lemma abs_lt_radius_of_small {g α : ℝ} (hg : IsEvenNonResonantCoupling g)
    (hα : |α| < (convergenceBoundD g + (convergenceRadius g)⁻¹)⁻¹) :
    |α| < convergenceRadius g :=
  hα.trans (by
    have := one_le_convergenceBoundD hg.g_sq_pos hg.g_sq_lt_two
    have hR := convergenceRadius_pos hg.g_sq_pos hg.g_sq_lt_two
    conv_rhs => rw [← inv_inv (convergenceRadius g)]
    exact inv_strictAnti₀ (inv_pos.mpr hR) (by linarith))

/-- On `|α| < (D(g) + convergenceRadius(g)⁻¹)⁻¹`, `0 < 1 - ∂_φ^2 Γ` globally in `φ`. -/
theorem renEffectiveActionSeries_one_sub_dphi2_pos {g α : ℝ} (hg : IsEvenNonResonantCoupling g)
    (hα : |α| < (convergenceBoundD g + (convergenceRadius g)⁻¹)⁻¹) (φ : ℝ) :
    0 < 1 - deriv (deriv (renEffectiveActionSeries g α)) φ := by
  have hD := one_le_convergenceBoundD hg.g_sq_pos hg.g_sq_lt_two
  have hR := convergenceRadius_pos hg.g_sq_pos hg.g_sq_lt_two
  have hαR := abs_lt_radius_of_small hg hα
  let D2 : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range (k + 1),
    -((j : ℝ) ^ 2 * g ^ 2) * renAnsatzCoeff g k j * α ^ k * Real.cos ((j : ℝ) * g * φ)
  have hD2_le : ∀ m : ℕ, ‖D2 (m + 1)‖ ≤
      convergenceBoundD g * |α| * (|α| / convergenceRadius g) ^ m := fun m ↦ by
    have hg_ne : g ≠ 0 := fun h ↦ by have h0 := hg.g_sq_pos; simp [h] at h0
    have hsum1 : ‖D2 (m + 1)‖ ≤ g ^ 2 * |α| ^ (m + 1) *
        ∑ j ∈ Finset.range (m + 2), (j : ℝ) ^ 2 * |renAnsatzCoeff g (m + 1) j| := by
      refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_mul,
        abs_of_nonneg (sq_nonneg (j : ℝ)), abs_of_pos hg.g_sq_pos, abs_pow]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans_eq (by ring)
    refine hsum1.trans ((mul_le_mul_of_nonneg_left
      ((sum_sq_mul_abs_renAnsatzCoeff_le hg.g_sq_pos hg.g_sq_lt_two
      (by omega)).trans (mul_le_mul_of_nonneg_left (renModeWeight_le_pow hg (by omega))
        (by positivity))) (by positivity)).trans_eq ?_)
    simp only [Nat.add_sub_cancel, pow_succ', div_eq_mul_inv, mul_pow]; field_simp [hg_ne]
  have hgeo := (summable_geometric_of_lt_one (div_nonneg (abs_nonneg α) hR.le)
    ((div_lt_one hR).mpr hαR)).mul_left (convergenceBoundD g * |α|)
  have htail := hgeo.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hD2_le
  have htsum_le : ∑' m : ℕ, ‖D2 (m + 1)‖ ≤
      convergenceBoundD g * |α| * (1 - |α| / convergenceRadius g)⁻¹ :=
    (htail.tsum_le_tsum hD2_le hgeo).trans_eq (by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (div_nonneg (abs_nonneg α) hR.le)
        ((div_lt_one hR).mpr hαR)])
  have hlt1 : convergenceBoundD g * |α| * (1 - |α| / convergenceRadius g)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (sub_pos.mpr ((div_lt_one hR).mpr hαR))]
    have : |α| * (convergenceBoundD g + (convergenceRadius g)⁻¹) < 1 :=
      (lt_div_iff₀ (by positivity)).mp (by simpa [one_div] using hα)
    nlinarith [div_eq_mul_inv |α| (convergenceRadius g)]
  have hd2 : deriv (deriv (renEffectiveActionSeries g α)) φ = ∑' k : ℕ, D2 k :=
    deriv2_renEffectiveActionSeries_phi hg hαR φ
  have hD2_summ : Summable D2 := ((summable_nat_add_iff 1 (f := fun k ↦ ‖D2 k‖)).mp htail).of_norm
  have htsum_split : ∑' k : ℕ, D2 k = D2 0 + ∑' m : ℕ, D2 (m + 1) :=
    hD2_summ.tsum_eq_zero_add
  have hD2_0 : D2 0 = 0 := by simp [D2]
  have hbound_d2 : |∑' m : ℕ, D2 (m + 1)| ≤
      convergenceBoundD g * |α| * (1 - |α| / convergenceRadius g)⁻¹ :=
    (Real.norm_eq_abs _).symm.trans_le ((norm_tsum_le_tsum_norm htail).trans htsum_le)
  have hd2_lt : deriv (deriv (renEffectiveActionSeries g α)) φ < 1 := by
    rw [hd2, htsum_split, hD2_0, zero_add]
    exact lt_of_le_of_lt (le_abs_self _) (hbound_d2.trans_lt hlt1)
  exact sub_pos.mpr hd2_lt

/-- Global PDE verification `\eqref{eq:PDEren}` for all `φ : ℝ` on the disk
`|α| < (D(g) + convergenceRadius(g)⁻¹)⁻¹`. -/
theorem renEffectiveActionSeries_solves_pde_of_small {g α : ℝ} (hg : IsEvenNonResonantCoupling g)
    (hα : |α| < (convergenceBoundD g + (convergenceRadius g)⁻¹)⁻¹) (φ : ℝ) :
    -2 * renEffectiveActionSeries g α φ +
        (2 - g ^ 2) * α * deriv (fun a ↦ renEffectiveActionSeries g a φ) α =
      (1 - deriv (deriv (renEffectiveActionSeries g α)) φ)⁻¹ - 1 :=
  renEffectiveActionSeries_solves_pde hg (abs_lt_radius_of_small hg hα) φ
    (renEffectiveActionSeries_one_sub_dphi2_pos hg hα φ).ne'

private lemma series_tail_of_bound {u α ψ : ℝ} {M : ℕ → ℝ} (hM : Summable M)
    (hnorm : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1),
      ‖renAnsatzCoeff u k j * α ^ k * Real.cos ((j : ℝ) * u * ψ)‖ ≤ M k) :
    |renEffectiveActionSeries u α ψ - (α / u ^ 2) * Real.cos (u * ψ)| ≤
      ∑' m : ℕ, M (m + 2) := by
  have hseries : renEffectiveActionSeries u α ψ = ∑' k : ℕ, ∑ j ∈ Finset.range (k + 1),
      renAnsatzCoeff u k j * α ^ k * Real.cos ((j : ℝ) * u * ψ) := by
    rw [renEffectiveActionSeries_apply]
    exact @tsum_sigma_fin_eq
      (fun k j ↦ renAnsatzCoeff u k j * α ^ k * Real.cos ((j : ℝ) * u * ψ))
      (summable_sigma_fin_norm hM hnorm)
  have hS_norm : Summable (fun k : ℕ ↦ ‖∑ j ∈ Finset.range (k + 1),
      renAnsatzCoeff u k j * α ^ k * Real.cos ((j : ℝ) * u * ψ)‖) :=
    hM.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ (norm_sum_le _ _).trans (hnorm k)
  have hhead : ∑ k ∈ Finset.range 2, ∑ j ∈ Finset.range (k + 1),
      renAnsatzCoeff u k j * α ^ k * Real.cos ((j : ℝ) * u * ψ) =
      (α / u ^ 2) * Real.cos (u * ψ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, renAnsatzCoeff_zero, renAnsatzCoeff_one,
      zero_ne_one, ↓reduceIte, Nat.cast_one, one_mul, pow_zero, pow_one,
      div_eq_mul_inv]
    ring
  rw [hseries, ← hS_norm.of_norm.sum_add_tsum_nat_add 2, hhead, add_sub_cancel_left]
  have hinj : Function.Injective (· + 2) := fun a b h ↦ Nat.add_right_cancel h
  have htail_norm := hS_norm.comp_injective hinj
  exact (norm_tsum_le_tsum_norm htail_norm).trans (htail_norm.tsum_le_tsum
    (fun m ↦ (norm_sum_le _ _).trans (hnorm (m + 2))) (hM.comp_injective hinj))

/-- Uniform quadratic remainder bound on `|α| ≤ convergenceRadius g / 2` for
`\eqref{eq:minimalsubstraction}`. -/
theorem renEffectiveActionSeries_minimal_subtraction_bound {g : ℝ}
    (hg : IsEvenNonResonantCoupling g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α : ℝ, |α| ≤ convergenceRadius g / 2 → ∀ φ : ℝ,
      |renEffectiveActionSeries g α φ - (α / g ^ 2) * Real.cos (g * φ)| ≤ C * α ^ 2 := by
  have hR := convergenceRadius_pos hg.g_sq_pos hg.g_sq_lt_two
  let r := convergenceRadius g / 2
  have hr0 : 0 < r := by positivity
  have hsum : Summable (fun m : ℕ ↦ majorantTerm g r (m + 2)) := by
    have h0 : Summable (majorantTerm g r) := by
      simpa using summable_pow_mul_majorantTerm hg hr0.le (by dsimp [r]; linarith) 0
    exact h0.comp_injective (fun a b h ↦ Nat.add_right_cancel h)
  refine ⟨(∑' m : ℕ, majorantTerm g r (m + 2)) / r ^ 2,
    div_nonneg (tsum_nonneg fun m ↦ by rw [majorantTerm]; split_ifs <;> positivity) (sq_nonneg _),
    fun α hαr φ ↦ ?_⟩
  let M : ℕ → ℝ := fun k ↦
    if k < 2 then majorantTerm g |α| k else (α ^ 2 / r ^ 2) * majorantTerm g r k
  have hM_sum : Summable M := (summable_nat_add_iff 2).mp
    ((hsum.mul_left (α ^ 2 / r ^ 2)).congr fun m ↦ by
      dsimp only [M]; rw [ite_eq_right_iff.mpr (by omega)])
  have hnorm : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1),
      ‖renAnsatzCoeff g k j * α ^ k * Real.cos ((j : ℝ) * g * φ)‖ ≤ M k := fun k ↦ by
    dsimp only [M]; split_ifs with hk
    · exact sum_norm_mode_le_majorantTerm hg le_rfl k φ
    · have hpow : |α| ^ k ≤ (α ^ 2 / r ^ 2) * r ^ k := by
        rw [show k = 2 + (k - 2) by omega, pow_add, pow_add, sq_abs]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hαr _)
          (sq_nonneg _)).trans_eq (by dsimp [r]; field_simp [hR.ne'])
      have h1 : ∑ j ∈ Finset.range (k + 1),
          ‖renAnsatzCoeff g k j * α ^ k * Real.cos ((j : ℝ) * g * φ)‖ ≤
          (α ^ 2 / r ^ 2) * (r ^ k * ∑ j ∈ Finset.range (k + 1), |renAnsatzCoeff g k j|) := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hpow (abs_nonneg _))
          (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hmr : r ^ k * ∑ j ∈ Finset.range (k + 1), |renAnsatzCoeff g k j| ≤
          majorantTerm g r k := by
        simpa [abs_of_pos hr0, mul_comm] using
          sum_abs_mul_pow_le_majorantTerm hg (abs_of_pos hr0).le k
      exact h1.trans (mul_le_mul_of_nonneg_left hmr (by positivity))
  refine (series_tail_of_bound hM_sum hnorm).trans_eq ?_
  rw [show (fun m : ℕ ↦ M (m + 2)) = fun m : ℕ ↦ (α ^ 2 / r ^ 2) * majorantTerm g r (m + 2) from
    funext fun m ↦ by dsimp only [M]; rw [ite_eq_right_iff.mpr (by omega)], tsum_mul_left]; ring

/-- Minimal subtraction condition `\eqref{eq:minimalsubstraction}`:
`Γ^tr_ren(φ, α, g) = (α / g^2) * cos(g * φ) + O(α^2)` as `α → 0`. -/
theorem renEffectiveActionSeries_minimal_subtraction {g : ℝ}
    (hg : IsEvenNonResonantCoupling g) (φ : ℝ) :
    (fun α ↦ renEffectiveActionSeries g α φ - (α / g ^ 2) * Real.cos (g * φ)) =O[𝓝 (0 : ℝ)]
      fun α ↦ α ^ 2 := by
  have hR := convergenceRadius_pos hg.g_sq_pos hg.g_sq_lt_two
  obtain ⟨C, _, hC⟩ := renEffectiveActionSeries_minimal_subtraction_bound hg
  refine Asymptotics.isBigO_iff.mpr ⟨C, Filter.eventually_of_mem
    (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < convergenceRadius g / 2)) fun α hα ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hα
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg α)]; exact hC α hα.le φ

private lemma smallCoupling_nonResonant {u : ℝ} (hu0 : 0 < u ^ 2) (hu2 : u ^ 2 ≤ 1 / 2) :
    IsNonResonantCoupling u := by
  rw [IsNonResonantCoupling_iff]
  refine ⟨hu0, by linarith, fun k hk heq ↦ ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [Nat.cast_one, div_one, sub_self] at heq; linarith
  · have : 2 / (k : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk2); linarith

private noncomputable def smallWeight (u : ℝ) (k : ℕ) : ℝ :=
  match k with
  | 0 => 0
  | 1 => 1
  | k' + 2 => ∑ j ∈ Finset.range (k' + 3), |renModeB u (k' + 2) j * renAnsatzCoeff u (k' + 2) j|

private lemma smallWeight_le_pow {u : ℝ} (hu0 : 0 < u ^ 2) (hu2 : u ^ 2 ≤ 1 / 2)
    {k : ℕ} (hk : 1 ≤ k) : smallWeight u k ≤ 8 ^ (k - 1) := by
  have hsw_nn : ∀ m, 0 ≤ smallWeight u m := fun m ↦ by
    rcases m with _ | _ | m <;> [norm_num [smallWeight]; norm_num [smallWeight];
      exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _]
  have h1 : ∀ m, 1 ≤ m → ∑ j ∈ Finset.range (m + 1), (j : ℝ) ^ 2 * |renAnsatzCoeff u m j| ≤
      (u ^ 2)⁻¹ * smallWeight u m := fun m hm ↦ by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · simp [Finset.sum_range_succ, smallWeight, abs_of_pos (inv_pos.mpr hu0)]
    · rcases Nat.exists_eq_add_of_le' hm2 with ⟨m', rfl⟩
      dsimp only [smallWeight]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have hB : 1 + (j : ℝ) ^ 2 * u ^ 2 ≤ renModeB u (m' + 2) j := by
        have : (2 : ℝ) ≤ (m' + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ m' + 2)
        rw [renModeB_apply]; nlinarith
      have hBpos : 0 < renModeB u (m' + 2) j := by nlinarith [sq_nonneg (j : ℝ)]
      rw [abs_mul, abs_of_pos hBpos, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ hu0).mpr (by nlinarith)) (abs_nonneg _)
  have h2 : ∀ m, 1 ≤ m → ∑ j ∈ Finset.range (m + 1),
      |((2 - u ^ 2) * (m : ℝ) - 2) * renAnsatzCoeff u m j| ≤ 2 * smallWeight u m := fun m hm ↦ by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.cast_one, mul_one, renAnsatzCoeff_one, zero_ne_one, ↓reduceIte, mul_zero, abs_zero,
        smallWeight]
      rw [show 2 - u ^ 2 - 2 = -(u ^ 2) by ring, abs_mul, abs_neg, abs_of_pos hu0,
        abs_of_pos (inv_pos.mpr hu0), mul_inv_cancel₀ hu0.ne']; norm_num
    · have hle : ∑ j ∈ Finset.range (m + 1), |((2 - u ^ 2) * (m : ℝ) - 2) * renAnsatzCoeff u m j| ≤
          smallWeight u m + u ^ 2 * ∑ j ∈ Finset.range (m + 1),
            (j : ℝ) ^ 2 * |renAnsatzCoeff u m j| := by
        rcases Nat.exists_eq_add_of_le' hm2 with ⟨m', rfl⟩
        dsimp only [smallWeight]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ ↦ abs_prenEig_mul_le hu0 (m' + 2) j
      have hu_mul := mul_le_mul_of_nonneg_left (h1 m hm) hu0.le
      rw [← mul_assoc, mul_inv_cancel₀ hu0.ne', one_mul] at hu_mul; linarith
  have hrec : ∀ m, 2 ≤ m → smallWeight u m ≤
      2 * ∑ k₁ ∈ Finset.Ico 1 m, smallWeight u k₁ * smallWeight u (m - k₁) := fun m hm ↦ by
    rcases Nat.exists_eq_add_of_le' hm with ⟨m', rfl⟩
    conv_lhs => dsimp only [smallWeight]
    exact (abs_sum_recursion_bound (smallCoupling_nonResonant hu0 hu2).to_even
      (by norm_num) hsw_nn h1 h2 hm).trans_eq (by rw [mul_inv_cancel₀ hu0.ne', one_mul])
  have hcat_bd := catalan_induction_bound zero_le_one (by norm_num : (0 : ℝ) ≤ 2) hsw_nn
    (by simp [smallWeight]) hrec k hk
  have hcat : (catalan (k - 1) : ℝ) ≤ 4 ^ (k - 1) := by exact_mod_cast catalan_le_four_pow (k - 1)
  rw [one_pow, one_mul] at hcat_bd
  exact hcat_bd.trans ((mul_le_mul_of_nonneg_left hcat (by positivity)).trans_eq
    (by rw [← mul_pow]; norm_num))

/-- Classical `ħ → 0⁺` boundary condition `\eqref{eq:Boundary_Cond_ren}`:
`lim_{ħ→0⁺} ħ Γ(ħ⁻¹/² φ, α, ħ¹/² g) = (α / g^2) cos(g φ)` for `g ≠ 0` and `|α| < 1 / 8`. -/
theorem renEffectiveActionSeries_boundary_cond {g α : ℝ} (hg : g ≠ 0) (hα : |α| < 1 / 8)
    (φ : ℝ) :
    Tendsto (fun ħ : ℝ ↦ ħ * renEffectiveActionSeries (Real.sqrt ħ * g) α ((Real.sqrt ħ)⁻¹ * φ))
      (𝓝[>] (0 : ℝ)) (𝓝 ((α / g ^ 2) * Real.cos (g * φ))) := by
  have hsmall : ∀ u : ℝ, 0 < u ^ 2 → u ^ 2 ≤ 1 / 2 → ∀ ψ : ℝ,
      |renEffectiveActionSeries u α ψ - (α / u ^ 2) * Real.cos (u * ψ)| ≤
        8 * α ^ 2 / (1 - 8 * |α|) := fun u hu0 hu2 ψ ↦ by
    have hcoeff : ∀ k : ℕ, 2 ≤ k → ∑ j ∈ Finset.range (k + 1), |renAnsatzCoeff u k j| ≤
        8 ^ (k - 1) := fun k hk ↦ by
      rcases Nat.exists_eq_add_of_le' hk with ⟨k', rfl⟩
      refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_)
        (smallWeight_le_pow hu0 hu2 (Nat.le_add_left 1 (k' + 1)))
      have hB : 1 ≤ renModeB u (k' + 2) j := by
        have : (2 : ℝ) ≤ (k' + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ k' + 2)
        rw [renModeB_apply]; nlinarith [sq_nonneg (j : ℝ), sq_nonneg u]
      rw [abs_mul, abs_of_nonneg (zero_le_one.trans hB)]
      exact le_mul_of_one_le_left (abs_nonneg _) hB
    let M : ℕ → ℝ := fun k ↦
      if k = 0 then 0 else if k = 1 then (u ^ 2)⁻¹ * |α| else 8 ^ (k - 1) * |α| ^ k
    have hm_eq : ∀ m : ℕ, M (m + 2) = 8 * α ^ 2 * (8 * |α|) ^ m := fun m ↦ by
      dsimp only [M]
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        show m + 2 - 1 = m + 1 by omega, pow_succ' 8 m, pow_succ' |α| (m + 1),
        pow_succ' |α| m, mul_pow]
      have hsq : |α| * |α| = α ^ 2 := by rw [← sq, sq_abs]
      linear_combination (8 * 8 ^ m * |α| ^ m) * hsq
    have hM_sum : Summable M := (summable_nat_add_iff 2 (f := M)).mp
      (((summable_geometric_of_lt_one (by positivity : 0 ≤ 8 * |α|) (by linarith)).mul_left
        (8 * α ^ 2)).congr fun m ↦ (hm_eq m).symm)
    have hnorm : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1),
        ‖renAnsatzCoeff u k j * α ^ k * Real.cos ((j : ℝ) * u * ψ)‖ ≤ M k := fun k ↦ by
      have h1 : ∑ j ∈ Finset.range (k + 1),
          ‖renAnsatzCoeff u k j * α ^ k * Real.cos ((j : ℝ) * u * ψ)‖ ≤
          |α| ^ k * ∑ j ∈ Finset.range (k + 1), |renAnsatzCoeff u k j| := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
        exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans_eq (by ring)
      refine h1.trans ?_; rcases lt_trichotomy k 1 with hk0 | rfl | hk2
      · rcases (by omega : k = 0) with rfl; simp [M]
      · simp only [M, one_ne_zero, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
          Finset.sum_empty, zero_add, renAnsatzCoeff_one, zero_ne_one, abs_zero,
          abs_of_pos (inv_pos.mpr hu0), add_zero]
        exact le_of_eq (by ring)
      · dsimp only [M]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
        exact (mul_le_mul_of_nonneg_left (hcoeff k hk2) (pow_nonneg (abs_nonneg α) k)).trans_eq
          (by ring)
    refine (series_tail_of_bound hM_sum hnorm).trans_eq ?_
    rw [funext hm_eq, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith),
      div_eq_mul_inv]
  let C : ℝ := 8 * α ^ 2 / (1 - 8 * |α|)
  have hbound : ∀ᶠ ħ in 𝓝[>] (0 : ℝ),
      ‖ħ * renEffectiveActionSeries (Real.sqrt ħ * g) α ((Real.sqrt ħ)⁻¹ * φ) -
        (α / g ^ 2) * Real.cos (g * φ)‖ ≤ ħ * C := by
    have hg2 : 0 < g ^ 2 := sq_pos_of_ne_zero hg
    refine Filter.eventually_of_mem (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
      (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * g ^ 2))))) fun ħ ⟨hħ0, hħu⟩ ↦ ?_
    have hu0 : 0 < (Real.sqrt ħ * g) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hħ0.le]; exact mul_pos hħ0 hg2
    have hu2 : (Real.sqrt ħ * g) ^ 2 ≤ 1 / 2 := by
      rw [mul_pow, Real.sq_sqrt hħ0.le]
      exact (mul_le_mul_of_nonneg_right hħu.le (sq_nonneg g)).trans_eq (by field_simp [hg])
    have hlead : ħ * (α / (Real.sqrt ħ * g) ^ 2 *
        Real.cos (Real.sqrt ħ * g * ((Real.sqrt ħ)⁻¹ * φ))) = (α / g ^ 2) * Real.cos (g * φ) := by
      have hsq : Real.sqrt ħ ≠ 0 := (Real.sqrt_pos.mpr hħ0).ne'
      rw [show (Real.sqrt ħ * g) * ((Real.sqrt ħ)⁻¹ * φ) = g * φ by field_simp [hsq],
        mul_pow, Real.sq_sqrt hħ0.le]; field_simp [hħ0.ne', hg]
    calc _ = |ħ| * |renEffectiveActionSeries (Real.sqrt ħ * g) α ((Real.sqrt ħ)⁻¹ * φ) -
              (α / (Real.sqrt ħ * g) ^ 2) *
                Real.cos (Real.sqrt ħ * g * ((Real.sqrt ħ)⁻¹ * φ))| := by
            rw [← hlead, ← mul_sub, Real.norm_eq_abs, abs_mul]
      _ ≤ ħ * C := by
            rw [abs_of_pos hħ0]
            exact mul_le_mul_of_nonneg_left (hsmall (Real.sqrt ħ * g) hu0 hu2
              ((Real.sqrt ħ)⁻¹ * φ)) hħ0.le
  have ht0 : Tendsto (fun ħ : ℝ ↦ ħ * C) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((continuousAt_id (x := (0 : ℝ))).tendsto.mul_const C).mono_left nhdsWithin_le_nhds
  have hlim0 : Tendsto (fun ħ : ℝ ↦ ħ * renEffectiveActionSeries (Real.sqrt ħ * g) α
      ((Real.sqrt ħ)⁻¹ * φ) - (α / g ^ 2) * Real.cos (g * φ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound ht0)
  exact ((hlim0.add_const ((α / g ^ 2) * Real.cos (g * φ))).congr fun _ ↦
    sub_add_cancel _ _).trans_eq (by rw [zero_add])

/-- Sharpened Theorem 1 (`\label{thm:convergence}` with odd-`k` resonance cancellation):
under `IsEvenNonResonantCoupling g` and `|α| < convergenceRadius g`, `renAnsatzCoeff g` solves
`\eqref{eq:recursion}`, `\eqref{eq:ansatz}` converges absolutely and uniformly on `ℝ`, satisfies
`\eqref{eq:PDEren}`, `\eqref{eq:minimalsubstraction}`, and `\eqref{eq:Boundary_Cond_ren}`. -/
theorem thm_convergence_of_even_nonResonant {g α : ℝ} (hg : IsEvenNonResonantCoupling g)
    (hα : |α| < convergenceRadius g) :
    (∀ k j : ℕ, 2 ≤ k → j ≤ k →
        renModeB g k j * renAnsatzCoeff g k j = renRecursionRHS g (renAnsatzCoeff g) k j) ∧
      (∀ φ : ℝ, Summable (fun p : Σ k : ℕ, Fin (k + 1) ↦
        ‖renAnsatzCoeff g p.1 p.2 * α ^ p.1 * Real.cos ((p.2 : ℝ) * g * φ)‖)) ∧
      TendstoUniformly (renEffectiveActionPartial g α) (renEffectiveActionSeries g α) atTop ∧
      (∀ φ : ℝ, (-2 * renEffectiveActionSeries g α φ +
          (2 - g ^ 2) * α * deriv (fun a ↦ renEffectiveActionSeries g a φ) α) *
          (1 - deriv (deriv (renEffectiveActionSeries g α)) φ) =
          deriv (deriv (renEffectiveActionSeries g α)) φ) ∧
      (∀ φ : ℝ, 1 - deriv (deriv (renEffectiveActionSeries g α)) φ ≠ 0 →
        -2 * renEffectiveActionSeries g α φ +
          (2 - g ^ 2) * α * deriv (fun a ↦ renEffectiveActionSeries g a φ) α =
          (1 - deriv (deriv (renEffectiveActionSeries g α)) φ)⁻¹ - 1) ∧
      (∀ φ : ℝ, (fun a ↦ renEffectiveActionSeries g a φ - (a / g ^ 2) * Real.cos (g * φ)) =O[𝓝 0]
        fun a ↦ a ^ 2) ∧
      (∀ φ : ℝ, Tendsto (fun ħ : ℝ ↦
        ħ * renEffectiveActionSeries (Real.sqrt ħ * g) α ((Real.sqrt ħ)⁻¹ * φ))
        (𝓝[>] (0 : ℝ)) (𝓝 ((α / g ^ 2) * Real.cos (g * φ)))) :=
  ⟨fun _ _ hk hj ↦ renAnsatzCoeff_solves_recursion hg hk hj,
   fun φ ↦ renEffectiveActionSeries_summable_norm hg hα φ,
   tendstoUniformly_renEffectiveActionPartial hg hα,
   fun φ ↦ renEffectiveActionSeries_pde_cleared hg hα φ,
   fun φ hne ↦ renEffectiveActionSeries_solves_pde hg hα φ hne,
   fun φ ↦ renEffectiveActionSeries_minimal_subtraction hg φ,
   fun φ ↦ renEffectiveActionSeries_boundary_cond
     (fun h ↦ by have h0 := hg.g_sq_pos; simp [h] at h0)
     (hα.trans (convergenceRadius_lt_one_eighth hg.g_sq_pos hg.g_sq_lt_two)) φ⟩

/-- Theorem 1 (`\label{thm:convergence}`): under `IsNonResonantCoupling g` and
`|α| < convergenceRadius g`, `renAnsatzCoeff g` solves `\eqref{eq:recursion}` and
`\eqref{eq:ansatz}` converges absolutely and uniformly, solving `\eqref{eq:PDEren}`,
`\eqref{eq:minimalsubstraction}`, and `\eqref{eq:Boundary_Cond_ren}`. -/
theorem thm_convergence {g α : ℝ} (hg : IsNonResonantCoupling g)
    (hα : |α| < convergenceRadius g) :
    (∀ k j : ℕ, 2 ≤ k → j ≤ k →
        renModeB g k j * renAnsatzCoeff g k j = renRecursionRHS g (renAnsatzCoeff g) k j) ∧
      (∀ φ : ℝ, Summable (fun p : Σ k : ℕ, Fin (k + 1) ↦
        ‖renAnsatzCoeff g p.1 p.2 * α ^ p.1 * Real.cos ((p.2 : ℝ) * g * φ)‖)) ∧
      TendstoUniformly (renEffectiveActionPartial g α) (renEffectiveActionSeries g α) atTop ∧
      (∀ φ : ℝ, (-2 * renEffectiveActionSeries g α φ +
          (2 - g ^ 2) * α * deriv (fun a ↦ renEffectiveActionSeries g a φ) α) *
          (1 - deriv (deriv (renEffectiveActionSeries g α)) φ) =
          deriv (deriv (renEffectiveActionSeries g α)) φ) ∧
      (∀ φ : ℝ, 1 - deriv (deriv (renEffectiveActionSeries g α)) φ ≠ 0 →
        -2 * renEffectiveActionSeries g α φ +
          (2 - g ^ 2) * α * deriv (fun a ↦ renEffectiveActionSeries g a φ) α =
          (1 - deriv (deriv (renEffectiveActionSeries g α)) φ)⁻¹ - 1) ∧
      (∀ φ : ℝ, (fun a ↦ renEffectiveActionSeries g a φ - (a / g ^ 2) * Real.cos (g * φ)) =O[𝓝 0]
        fun a ↦ a ^ 2) ∧
      (∀ φ : ℝ, Tendsto (fun ħ : ℝ ↦
        ħ * renEffectiveActionSeries (Real.sqrt ħ * g) α ((Real.sqrt ħ)⁻¹ * φ))
        (𝓝[>] (0 : ℝ)) (𝓝 ((α / g ^ 2) * Real.cos (g * φ)))) :=
  thm_convergence_of_even_nonResonant hg.to_even hα

/-! ### Section 4: Density of Resonance Poles Outside `[0, 2]` -/

/-- Outside `[0, 2]`, the roots `u = (2k - 2) / (k - j^2)` of `B_{k,j}(u) = 0` with `2 ≤ k`,
`j ≤ k`, `Even (k + j)` are dense in `(-∞, 0) ∪ (2, ∞)`. -/
theorem renModeB_poles_dense {x ε : ℝ} (hx : x ∈ Set.Iio 0 ∪ Set.Ioi 2) (hε : 0 < ε) :
    ∃ (k j : ℕ) (u : ℝ), 2 ≤ k ∧ j ≤ k ∧ Even (k + j) ∧ |u - x| < ε ∧
      (2 - u) * (k : ℝ) - 2 + (j : ℝ) ^ 2 * u = 0 := by
  simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi] at hx
  have hx2 : x - 2 ≠ 0 := by rcases hx with h | h <;> linarith
  have hx2p : 0 < |x - 2| := abs_pos.mpr hx2
  let t : ℝ := x / (x - 2)
  have ht : 0 < t := by
    rcases hx with h | h
    · exact div_pos_of_neg_of_neg h (by linarith)
    · exact div_pos (by linarith) (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt
    (max (max 2 |x - 2|) (max (1 / (2 * t)) ((2 * |x - 2| + 2) * |x - 2| / (4 * ε))))
  simp only [max_lt_iff] at hn; rcases hn with ⟨⟨hn2, hnd⟩, hnt, hnε⟩
  let m : ℕ := Nat.floor (2 * t * (n : ℝ) ^ 2); let k : ℕ := 2 * m; let j : ℕ := 2 * n
  have hn_le_m : n ≤ m := Nat.le_floor (by
    have := (div_lt_iff₀ (by positivity : 0 < 2 * t)).mp hnt; nlinarith)
  have hj2 : (j : ℝ) ^ 2 = 4 * (n : ℝ) ^ 2 := by dsimp [j]; push_cast; ring
  have hk_eq : (k : ℝ) = 2 * (m : ℝ) := by dsimp [k]; push_cast; ring
  have hkt : |(k : ℝ) - t * (j : ℝ) ^ 2| ≤ 2 := by
    have := Nat.lt_floor_add_one (2 * t * (n : ℝ) ^ 2)
    have := Nat.floor_le (by positivity : 0 ≤ 2 * t * (n : ℝ) ^ 2)
    rw [hk_eq, hj2]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff_eq :
      (k : ℝ) - (j : ℝ) ^ 2 = ((k : ℝ) - t * (j : ℝ) ^ 2) + 8 * (n : ℝ) ^ 2 / (x - 2) := by
    dsimp [t]; rw [hj2]; field_simp [hx2]; ring
  have hden_lower : 4 * (n : ℝ) ^ 2 / |x - 2| ≤ |(k : ℝ) - (j : ℝ) ^ 2| := by
    have h8 : 8 * (n : ℝ) ^ 2 / |x - 2| =
        |((k : ℝ) - (j : ℝ) ^ 2) - ((k : ℝ) - t * (j : ℝ) ^ 2)| := by
      rw [show ((k : ℝ) - (j : ℝ) ^ 2) - ((k : ℝ) - t * (j : ℝ) ^ 2) = 8 * (n : ℝ) ^ 2 / (x - 2) by
        linarith, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * (n : ℝ) ^ 2)]
    have htri : 8 * (n : ℝ) ^ 2 / |x - 2| ≤ |(k : ℝ) - (j : ℝ) ^ 2| + |(k : ℝ) - t * (j : ℝ) ^ 2| :=
      h8.symm ▸ abs_sub _ _
    have hstep2 : 2 < 4 * (n : ℝ) ^ 2 / |x - 2| := by rw [lt_div_iff₀ hx2p]; nlinarith
    linarith [show 8 * (n : ℝ) ^ 2 / |x - 2| = 2 * (4 * (n : ℝ) ^ 2 / |x - 2|) by ring]
  have hden_ne : (k : ℝ) - (j : ℝ) ^ 2 ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hden_lower)
  let u : ℝ := (2 * (k : ℝ) - 2) / ((k : ℝ) - (j : ℝ) ^ 2)
  have hn_ge2 : 2 ≤ n := by exact_mod_cast hn2.le
  refine ⟨k, j, u, by dsimp [k]; omega, by dsimp [j, k]; omega, ⟨m + n, by dsimp [k, j]; ring⟩, ?_,
    by dsimp [u]; field_simp [hden_ne]; ring⟩
  have hnum_eq : u - x = ((2 - x) * ((k : ℝ) - t * (j : ℝ) ^ 2) - 2) / ((k : ℝ) - (j : ℝ) ^ 2) := by
    dsimp [u, t]; field_simp [hden_ne, hx2]; ring
  have hnum_bd : |(2 - x) * ((k : ℝ) - t * (j : ℝ) ^ 2) - 2| ≤ 2 * |x - 2| + 2 :=
    calc |(2 - x) * ((k : ℝ) - t * (j : ℝ) ^ 2) - 2|
        ≤ |(2 - x) * ((k : ℝ) - t * (j : ℝ) ^ 2)| + |(2 : ℝ)| := abs_sub _ _
      _ = |x - 2| * |(k : ℝ) - t * (j : ℝ) ^ 2| + 2 := by
          rw [abs_mul, abs_sub_comm 2 x, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      _ ≤ |x - 2| * 2 + 2 := by gcongr
      _ = 2 * |x - 2| + 2 := by ring
  rw [hnum_eq, abs_div]
  calc _ ≤ (2 * |x - 2| + 2) / (4 * (n : ℝ) ^ 2 / |x - 2|) :=
          div_le_div₀ (by positivity) hnum_bd (by positivity) hden_lower
    _ = (2 * |x - 2| + 2) * |x - 2| / (4 * (n : ℝ) ^ 2) := div_div_eq_mul_div _ _ _
    _ ≤ (2 * |x - 2| + 2) * |x - 2| / (4 * (n : ℝ)) := by gcongr; nlinarith
    _ < ε := (div_lt_iff₀ (by positivity)).mpr
          (by rw [div_lt_iff₀ (by positivity)] at hnε; linarith)

/-! ### Section 5: Galerkin Finite-Mode ODE Truncation and Zero-Mode Subtraction -/

/-- Galerkin finite-mode trigonometric Ansatz `\eqref{eq:ansatz_numerical}` truncated at order `J`.
-/
noncomputable def galerkinApprox (J : ℕ) (c : ℕ → ℝ → ℝ) (α g φ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (J + 1), c j α * Real.cos ((j : ℝ) * g * φ)

/-- Unfolding equality for `galerkinApprox`. -/
theorem galerkinApprox_def : galerkinApprox = fun J c α g φ ↦
    ∑ j ∈ Finset.range (J + 1), c j α * Real.cos ((j : ℝ) * g * φ) := by unfold galerkinApprox; rfl

/-- Pointwise evaluation formula for `galerkinApprox`. -/
@[simp, grind =] theorem galerkinApprox_apply (J : ℕ) (c : ℕ → ℝ → ℝ) (α g φ : ℝ) :
    galerkinApprox J c α g φ =
      ∑ j ∈ Finset.range (J + 1), c j α * Real.cos ((j : ℝ) * g * φ) := by
  unfold galerkinApprox; rfl

/-- Mode-`j` residual of `(P^ren Γ_J)(1 - ∂_φ^2 Γ_J) - ∂_φ^2 Γ_J` projected onto `cos(j g φ)`. -/
noncomputable def galerkinModeResidual (J : ℕ) (c : ℕ → ℝ → ℝ) (g α : ℝ) (j : ℕ) : ℝ :=
  (-2 + (j : ℝ) ^ 2 * g ^ 2) * c j α + (2 - g ^ 2) * α * deriv (c j) α +
    g ^ 2 / 2 * ∑ j₁ ∈ Finset.range (J + 1), ∑ j₂ ∈ Finset.range (J + 1),
      (-2 * c j₁ α + (2 - g ^ 2) * α * deriv (c j₁) α) * ((j₂ : ℝ) ^ 2 * c j₂ α) *
        ((if j₁ + j₂ = j then 1 else 0) +
          (if Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)) = j then 1 else 0))

/-- Unfolding equality for `galerkinModeResidual`. -/
theorem galerkinModeResidual_def :
    galerkinModeResidual = fun (J : ℕ) (c : ℕ → ℝ → ℝ) (g α : ℝ) (j : ℕ) ↦
      (-2 + (j : ℝ) ^ 2 * g ^ 2) * c j α + (2 - g ^ 2) * α * deriv (c j) α +
        g ^ 2 / 2 * ∑ j₁ ∈ Finset.range (J + 1), ∑ j₂ ∈ Finset.range (J + 1),
          (-2 * c j₁ α + (2 - g ^ 2) * α * deriv (c j₁) α) * ((j₂ : ℝ) ^ 2 * c j₂ α) *
            ((if j₁ + j₂ = j then 1 else 0) +
              (if Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)) = j then 1 else 0)) := by
  unfold galerkinModeResidual; rfl

/-- Pointwise evaluation formula for `galerkinModeResidual`. -/
@[simp, grind =] theorem galerkinModeResidual_apply (J : ℕ) (c : ℕ → ℝ → ℝ) (g α : ℝ) (j : ℕ) :
    galerkinModeResidual J c g α j =
      (-2 + (j : ℝ) ^ 2 * g ^ 2) * c j α + (2 - g ^ 2) * α * deriv (c j) α +
        g ^ 2 / 2 * ∑ j₁ ∈ Finset.range (J + 1), ∑ j₂ ∈ Finset.range (J + 1),
          (-2 * c j₁ α + (2 - g ^ 2) * α * deriv (c j₁) α) * ((j₂ : ℝ) ^ 2 * c j₂ α) *
            ((if j₁ + j₂ = j then 1 else 0) +
              (if Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)) = j then 1 else 0)) := by
  unfold galerkinModeResidual; rfl

/-- Finite-dimensional Galerkin ODE system on `I : Set ℝ` for modes `0 ≤ j ≤ J`. -/
def SolvesGalerkinODE (J : ℕ) (c : ℕ → ℝ → ℝ) (g : ℝ) (I : Set ℝ) : Prop :=
  ∀ α ∈ I, (∀ j ≤ J, DifferentiableAt ℝ (c j) α) ∧ ∀ j ≤ J, galerkinModeResidual J c g α j = 0

/-- Unfolding characterization of `SolvesGalerkinODE`. -/
theorem SolvesGalerkinODE_def (J : ℕ) (c : ℕ → ℝ → ℝ) (g : ℝ) (I : Set ℝ) :
    SolvesGalerkinODE J c g I ↔ ∀ α ∈ I, (∀ j ≤ J, DifferentiableAt ℝ (c j) α) ∧
      ∀ j ≤ J, galerkinModeResidual J c g α j = 0 := Iff.rfl

/-- `@[simp]` characterization of `SolvesGalerkinODE`. -/
@[simp, grind =] theorem SolvesGalerkinODE_iff (J : ℕ) (c : ℕ → ℝ → ℝ) (g : ℝ) (I : Set ℝ) :
    SolvesGalerkinODE J c g I ↔ ∀ α ∈ I, (∀ j ≤ J, DifferentiableAt ℝ (c j) α) ∧
      ∀ j ≤ J, galerkinModeResidual J c g α j = 0 := Iff.rfl

/-- Zero-mode subtracted Galerkin profile `Γ_J(α, g, φ) - c_0(α)` from Section 3.9. -/
noncomputable def galerkinZeroModeShifted (J : ℕ) (c : ℕ → ℝ → ℝ) (α g φ : ℝ) : ℝ :=
  galerkinApprox J c α g φ - c 0 α

/-- Unfolding equality for `galerkinZeroModeShifted`. -/
theorem galerkinZeroModeShifted_def :
    galerkinZeroModeShifted = fun J c α g φ ↦ galerkinApprox J c α g φ - c 0 α := by
  unfold galerkinZeroModeShifted; rfl

/-- Pointwise evaluation formula for `galerkinZeroModeShifted`. -/
@[simp, grind =] theorem galerkinZeroModeShifted_apply (J : ℕ) (c : ℕ → ℝ → ℝ) (α g φ : ℝ) :
    galerkinZeroModeShifted J c α g φ = galerkinApprox J c α g φ - c 0 α := by
  unfold galerkinZeroModeShifted; rfl

/-- Linear independence of the cosine modes `{cos(m * g * φ)}` over `ℝ` for `g ≠ 0`. -/
theorem cosSum_eq_zero_imp {g : ℝ} (hg : g ≠ 0) :
    ∀ n : ℕ, ∀ S : Finset ℕ, S.card = n → ∀ a : ℕ → ℝ,
      (∀ φ : ℝ, ∑ m ∈ S, a m * Real.cos ((m : ℝ) * g * φ) = 0) → ∀ m ∈ S, a m = 0 := by
  intro n; induction n with
  | zero =>
    intro S hc _ _ m hm; exact absurd (Finset.card_eq_zero.mp hc ▸ hm) (Finset.notMem_empty m)
  | succ n ih =>
    intro S hcard a hzero
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let M := S.max' hne; have hM : M ∈ S := Finset.max'_mem S hne
    have hd1 : deriv (fun φ ↦ ∑ m ∈ S, a m * Real.cos ((m : ℝ) * g * φ)) =
        fun t ↦ ∑ m ∈ S, -((m : ℝ) * g) * a m * Real.sin ((m : ℝ) * g * t) :=
      funext fun t ↦ (hasDerivAt_cosSum S a g t).deriv
    have hd2 : ∀ φ : ℝ, ∑ m ∈ S, -((m : ℝ) ^ 2 * g ^ 2) * a m * Real.cos ((m : ℝ) * g * φ) = 0 :=
      fun φ ↦ by rw [← (hasDerivAt_sinSum S a g φ).deriv, ← hd1, show (fun φ ↦ ∑ m ∈ S,
        a m * Real.cos ((m : ℝ) * g * φ)) = fun _ ↦ 0 from funext hzero]; simp
    have her : ∀ φ : ℝ, ∑ m ∈ S.erase M,
        (((M : ℝ) ^ 2 - (m : ℝ) ^ 2) * g ^ 2 * a m) * Real.cos ((m : ℝ) * g * φ) = 0 := fun φ ↦ by
      have hc : ∑ m ∈ S, (((M : ℝ) ^ 2 - (m : ℝ) ^ 2) * g ^ 2 * a m) * Real.cos ((m : ℝ) * g * φ) =
          (M : ℝ) ^ 2 * g ^ 2 * (∑ m ∈ S, a m * Real.cos ((m : ℝ) * g * φ)) +
            ∑ m ∈ S, -((m : ℝ) ^ 2 * g ^ 2) * a m * Real.cos ((m : ℝ) * g * φ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hzero φ, mul_zero, zero_add, hd2 φ, ← Finset.add_sum_erase S _ hM] at hc; simpa using hc
    have ha_er : ∀ m ∈ S.erase M, a m = 0 := fun m hm ↦ by
      have hm' := Finset.mem_erase.mp hm
      have hlt : (m : ℝ) < M := by
        exact_mod_cast lt_of_le_of_ne (Finset.le_max' S m hm'.2) hm'.1
      exact (mul_eq_zero.mp (ih (S.erase M) (by rw [Finset.card_erase_of_mem hM, hcard]; omega)
        _ her m hm)).resolve_left (mul_ne_zero (by nlinarith) (pow_ne_zero 2 hg))
    intro m hm; rcases eq_or_ne m M with rfl | hneM
    · have h0 := hzero 0
      rw [← Finset.add_sum_erase S _ hM,
        Finset.sum_eq_zero fun x hx ↦ by rw [ha_er x hx, zero_mul]] at h0
      simpa using h0
    · exact ha_er m (Finset.mem_erase.mpr ⟨hneM, hm⟩)

/-- Exact Fourier expansion of the cleared-denominator PDE residual for `galerkinApprox`. -/
theorem galerkinApprox_pde_residual_eq {J : ℕ} {c : ℕ → ℝ → ℝ} {g α : ℝ}
    (hdiff : ∀ j ≤ J, DifferentiableAt ℝ (c j) α) (φ : ℝ) :
    (-2 * galerkinApprox J c α g φ +
        (2 - g ^ 2) * α * deriv (fun a ↦ galerkinApprox J c a g φ) α) *
        (1 - deriv (deriv (galerkinApprox J c α g)) φ) -
        deriv (deriv (galerkinApprox J c α g)) φ =
      ∑ j ∈ Finset.range (J + 1), galerkinModeResidual J c g α j * Real.cos ((j : ℝ) * g * φ) +
        ∑ j ∈ Finset.Ico (J + 1) (2 * J + 1),
          (g ^ 2 / 2 * ∑ j₁ ∈ Finset.range (J + 1), ∑ j₂ ∈ Finset.range (J + 1),
            (-2 * c j₁ α + (2 - g ^ 2) * α * deriv (c j₁) α) * ((j₂ : ℝ) ^ 2 * c j₂ α) *
              ((if j₁ + j₂ = j then 1 else 0) +
                (if Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)) = j then 1 else 0))) *
            Real.cos ((j : ℝ) * g * φ) := by
  let p : ℕ → ℝ := fun j ↦ -2 * c j α + (2 - g ^ 2) * α * deriv (c j) α
  have hd_alpha : deriv (fun a ↦ galerkinApprox J c a g φ) α =
      ∑ j ∈ Finset.range (J + 1), deriv (c j) α * Real.cos ((j : ℝ) * g * φ) :=
    ((HasDerivAt.fun_sum (A := fun j a ↦ c j a * Real.cos ((j : ℝ) * g * φ)) fun j hj ↦
      (hdiff j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).hasDerivAt.mul_const
        _).congr_of_eventuallyEq
      (Eventually.of_forall fun a ↦ (galerkinApprox_apply J c a g φ).symm)).deriv
  have hPren : -2 * galerkinApprox J c α g φ +
      (2 - g ^ 2) * α * deriv (fun a ↦ galerkinApprox J c a g φ) α =
      ∑ j ∈ Finset.range (J + 1), p j * Real.cos ((j : ℝ) * g * φ) := by
    rw [hd_alpha, galerkinApprox_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [p]; ring
  have hd_phi2 : deriv (deriv (galerkinApprox J c α g)) φ =
      ∑ j ∈ Finset.range (J + 1), -((j : ℝ) ^ 2 * g ^ 2) * c j α * Real.cos ((j : ℝ) * g * φ) := by
    rw [show deriv (galerkinApprox J c α g) = fun t ↦ ∑ j ∈ Finset.range (J + 1),
        -((j : ℝ) * g) * c j α * Real.sin ((j : ℝ) * g * t) from funext fun t ↦ by
      rw [show galerkinApprox J c α g = fun s ↦ ∑ j ∈ Finset.range (J + 1),
        c j α * Real.cos ((j : ℝ) * g * s) from funext fun s ↦ galerkinApprox_apply J c α g s]
      exact (hasDerivAt_cosSum (Finset.range (J + 1)) (fun j ↦ c j α) g t).deriv]
    exact (hasDerivAt_sinSum (Finset.range (J + 1)) (fun j ↦ c j α) g φ).deriv
  rw [hPren, hd_phi2]
  have hlin : (∑ j ∈ Finset.range (J + 1), p j * Real.cos ((j : ℝ) * g * φ)) -
      (∑ j ∈ Finset.range (J + 1), -((j : ℝ) ^ 2 * g ^ 2) * c j α * Real.cos ((j : ℝ) * g * φ)) =
      ∑ j ∈ Finset.range (J + 1),
        ((-2 + (j : ℝ) ^ 2 * g ^ 2) * c j α + (2 - g ^ 2) * α * deriv (c j) α) *
          Real.cos ((j : ℝ) * g * φ) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [p]; ring
  have hquad : -(∑ j₁ ∈ Finset.range (J + 1), p j₁ * Real.cos ((j₁ : ℝ) * g * φ)) *
      (∑ j₂ ∈ Finset.range (J + 1), -((j₂ : ℝ) ^ 2 * g ^ 2) * c j₂ α *
        Real.cos ((j₂ : ℝ) * g * φ)) =
      ∑ j ∈ Finset.range (2 * J + 1), (g ^ 2 / 2 * ∑ j₁ ∈ Finset.range (J + 1),
        ∑ j₂ ∈ Finset.range (J + 1), p j₁ * ((j₂ : ℝ) ^ 2 * c j₂ α) * kroneckerPair j₁ j₂ j) *
          Real.cos ((j : ℝ) * g * φ) := by
    rw [neg_mul, cos_double_sum_proj (2 * J) J J (by omega) g φ p (fun j ↦ c j α),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsplit : Finset.range (2 * J + 1) =
      Finset.range (J + 1) ∪ Finset.Ico (J + 1) (2 * J + 1) := by
    ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  trans ((∑ j ∈ Finset.range (J + 1), p j * Real.cos ((j : ℝ) * g * φ)) -
      (∑ j ∈ Finset.range (J + 1), -((j : ℝ) ^ 2 * g ^ 2) * c j α * Real.cos ((j : ℝ) * g * φ))) +
      (-(∑ j₁ ∈ Finset.range (J + 1), p j₁ * Real.cos ((j₁ : ℝ) * g * φ)) *
        (∑ j₂ ∈ Finset.range (J + 1), -((j₂ : ℝ) ^ 2 * g ^ 2) * c j₂ α *
          Real.cos ((j₂ : ℝ) * g * φ)))
  · ring
  · rw [hlin, hquad, hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega),
      ← add_assoc, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← add_mul, galerkinModeResidual_apply]; dsimp only [kroneckerPair]

/-- Equivalence between vanishing of the projected Fourier residual up to mode `J` and
`SolvesGalerkinODE J c g I`. -/
theorem solvesGalerkinODE_iff_mode_projection {J : ℕ} {c : ℕ → ℝ → ℝ} {g : ℝ} (hg : g ≠ 0)
    {I : Set ℝ} (hdiff : ∀ α ∈ I, ∀ j ≤ J, DifferentiableAt ℝ (c j) α) :
    (∀ α ∈ I, ∀ φ : ℝ, ∑ j ∈ Finset.range (J + 1),
        galerkinModeResidual J c g α j * Real.cos ((j : ℝ) * g * φ) = 0) ↔
      SolvesGalerkinODE J c g I :=
  ⟨fun hproj α hα ↦ ⟨hdiff α hα, fun j hj ↦ cosSum_eq_zero_imp hg (J + 1) (Finset.range (J + 1))
      (Finset.card_range (J + 1)) (galerkinModeResidual J c g α) (hproj α hα) j
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))⟩,
   fun hsol α hα _ ↦ Finset.sum_eq_zero fun j hj ↦ by
      rw [(hsol α hα).2 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), zero_mul]⟩

/-- Subtracting `c_0(α)` literally removes the `j = 0` mode from `galerkinApprox`. -/
theorem galerkinApprox_sub_zero_mode_eq (J : ℕ) (c : ℕ → ℝ → ℝ) (α g φ : ℝ) :
    galerkinZeroModeShifted J c α g φ =
      ∑ j ∈ Finset.Ico 1 (J + 1), c j α * Real.cos ((j : ℝ) * g * φ) := by
  rw [galerkinZeroModeShifted_apply, galerkinApprox_apply,
    show Finset.range (J + 1) = insert 0 (Finset.Ico 1 (J + 1)) by
      ext x; simp [Finset.mem_Ico]; omega, Finset.sum_insert (by simp)]
  simp

/-- Zero-mode subtraction leaves the first `φ`-derivative invariant. -/
theorem galerkinApprox_sub_zero_mode_deriv (J : ℕ) (c : ℕ → ℝ → ℝ) (α g : ℝ) :
    deriv (galerkinZeroModeShifted J c α g) = deriv (galerkinApprox J c α g) := by
  ext φ; rw [show galerkinZeroModeShifted J c α g = fun t ↦ galerkinApprox J c α g t - c 0 α from
    funext fun t ↦ galerkinZeroModeShifted_apply J c α g t]; exact deriv_sub_const (c 0 α)

/-- Zero-mode subtraction leaves the second `φ`-derivative invariant. -/
theorem galerkinApprox_sub_zero_mode_deriv2 (J : ℕ) (c : ℕ → ℝ → ℝ) (α g : ℝ) :
    deriv (deriv (galerkinZeroModeShifted J c α g)) =
      deriv (deriv (galerkinApprox J c α g)) := by
  rw [galerkinApprox_sub_zero_mode_deriv]

/-- Zero-mode subtraction leaves every higher `φ`-derivative (`n ≥ 1`) invariant. -/
theorem galerkinApprox_sub_zero_mode_iteratedDeriv (J : ℕ) (c : ℕ → ℝ → ℝ) (α g : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (φ : ℝ) :
    iteratedDeriv n (galerkinZeroModeShifted J c α g) φ =
      iteratedDeriv n (galerkinApprox J c α g) φ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [iteratedDeriv_succ', iteratedDeriv_succ', galerkinApprox_sub_zero_mode_deriv]

/-- Concrete non-zero witness for `SolvesGalerkinODE J` on `Ioi 0`: for `g ^ 2 < 2`,
`c 0 α = α ^ (2 / (2 - g ^ 2))` and `c (j + 1) α = 0` solves the truncated Galerkin ODE. -/
theorem solvesGalerkinODE_nonempty_witness (J : ℕ) {g : ℝ} (hg : g ^ 2 < 2) :
    let c : ℕ → ℝ → ℝ := fun j α ↦ if j = 0 then α ^ (2 / (2 - g ^ 2)) else 0
    SolvesGalerkinODE J c g (Ioi 0) ∧ ∀ α ∈ Ioi (0 : ℝ), c 0 α ≠ 0 := by
  intro c
  have h2g : 2 - g ^ 2 ≠ 0 := sub_ne_zero.mpr (by linarith)
  refine ⟨fun α (hα : 0 < α) ↦ ⟨fun j _ ↦ ?_, fun j _ ↦ ?_⟩,
    fun α (hα : 0 < α) ↦ by simpa [c] using (Real.rpow_pos_of_pos hα (2 / (2 - g ^ 2))).ne'⟩
  · cases j with
    | zero =>
      exact ((Real.hasDerivAt_rpow_const (Or.inl hα.ne') (p :=
        2 / (2 - g ^ 2))).congr_of_eventuallyEq
        (Eventually.of_forall fun a ↦ by simp [c])).differentiableAt
    | succ k =>
      exact (hasDerivAt_const α (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun a ↦ by simp [c]) |>.differentiableAt
  · have hsum0 : ∑ j₁ ∈ Finset.range (J + 1), ∑ j₂ ∈ Finset.range (J + 1),
        (-2 * c j₁ α + (2 - g ^ 2) * α * deriv (c j₁) α) * ((j₂ : ℝ) ^ 2 * c j₂ α) *
          ((if j₁ + j₂ = j then 1 else 0) +
            (if Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)) = j then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ ?_
      cases j₂ with
      | zero => simp
      | succ k => simp [c]
    rw [galerkinModeResidual_apply, hsum0, mul_zero, add_zero]
    cases j with
    | zero =>
      have hd0 : HasDerivAt (c 0) ((2 / (2 - g ^ 2)) * α ^ (2 / (2 - g ^ 2) - 1)) α :=
        (Real.hasDerivAt_rpow_const (Or.inl hα.ne') (p := 2 / (2 - g ^ 2))).congr_of_eventuallyEq
          (Eventually.of_forall fun a ↦ by simp [c])
      have hc0 : c 0 α = α ^ (2 / (2 - g ^ 2)) := by simp [c]
      have hpow : α * α ^ (2 / (2 - g ^ 2) - 1) = α ^ (2 / (2 - g ^ 2)) := by
        calc α * α ^ (2 / (2 - g ^ 2) - 1)
            = α ^ (1 : ℝ) * α ^ (2 / (2 - g ^ 2) - 1) := by rw [Real.rpow_one]
          _ = α ^ (1 + (2 / (2 - g ^ 2) - 1)) := (Real.rpow_add hα 1 _).symm
          _ = α ^ (2 / (2 - g ^ 2)) := by ring_nf
      rw [hd0.deriv, hc0]
      calc (-2 + ((0 : ℕ) : ℝ) ^ 2 * g ^ 2) * α ^ (2 / (2 - g ^ 2)) +
            (2 - g ^ 2) * α * (2 / (2 - g ^ 2) * α ^ (2 / (2 - g ^ 2) - 1))
          = -2 * α ^ (2 / (2 - g ^ 2)) +
              ((2 - g ^ 2) * (2 / (2 - g ^ 2))) * (α * α ^ (2 / (2 - g ^ 2) - 1)) := by
            simp; ring
        _ = -2 * α ^ (2 / (2 - g ^ 2)) + 2 * α ^ (2 / (2 - g ^ 2)) := by
            rw [hpow, mul_div_cancel₀ 2 h2g]
        _ = 0 := by ring
    | succ k =>
      have hd : HasDerivAt (c (k + 1)) 0 α :=
        (hasDerivAt_const α (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun a ↦ by simp [c])
      rw [hd.deriv]; simp [c]

end Papers.arxiv_2610_12653
