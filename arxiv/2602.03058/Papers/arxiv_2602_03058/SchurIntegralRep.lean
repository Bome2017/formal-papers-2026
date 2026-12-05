module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silouanos Brazitikos, Colin Tang, Tomasz
   Tkocz, "Moments of sums of exponentials, beyond CHS", arXiv:2602.03058,
   https://arxiv.org/abs/2602.03058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2602_03058.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Integral Representations and Explicit Kernel Formulas (`arXiv:2602.03058`)

This module formalizes Sections 3.1, 3.2, and the analytic setup of Section 3.3 of:

* Silouanos Brazitikos, Colin Tang, and Tomasz Tkocz,
  *"Moments of sums of exponentials, beyond CHS"*, `arXiv:2602.03058`.

All proofs use only standard Lean axioms.

## Main results

* **Lemma 12**: positivity, polynomial upper bounds, integrability of
  `Q_k(t) t^(-p-1)` on `(0, ∞)` for `k < p < k + 1`, positivity of `C_p`, and the pointwise
  integral identity `x^p = C_p⁻¹ ∫_0^∞ Q_k(tx) t^(-p-1) dt`.
* **Lemma 13**: the averaged integral representation
  `M_p(x) = C_p⁻¹ ∫_0^∞ F_k(t^2 x) t^(-p-1) dt` for `k < p < k + 1` and `x ≥ 0`.
* **Negative-exponent Laplace representation**: the Gamma integral formula for `x^(-q)`, the
  Laplace transform `𝔼[exp(-∑ √(x_j) ℰ_j)] = P(x)`, and
  `M_p(x) = Γ(-p)⁻¹ ∫_0^∞ t^(-p-1) P(t^2 x) dt` for `-1 < p < 0`.
* **Explicit low moments, remainder kernels, continuity, and coordinate derivatives**: closed
  expressions for `M_1, M_2, M_3` and `F_0, F_1, F_2, F_3`, continuity of `F_ℓ` (`ℓ ≤ 3`) and of
  `p ↦ M_p(x)`, and both single-coordinate and two-coordinate pinch derivatives of
  `P, M_1, M_2, M_3`.
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Real Set Finset

namespace Papers.arxiv_2602_03058

/-! ### 0. Private helpers for linear combinations of exponential coordinates -/

private theorem continuous_sqrt_sum {n : ℕ} (x : Fin n → ℝ) :
    Continuous (fun ω : Fin n → ℝ ↦ ∑ j : Fin n, Real.sqrt (x j) * ω j) := by
  simpa only [expLinearComb_def] using continuous_expLinearComb (fun j ↦ Real.sqrt (x j))

private theorem measurable_sqrt_sum {n : ℕ} (x : Fin n → ℝ) :
    Measurable (fun ω : Fin n → ℝ ↦ ∑ j : Fin n, Real.sqrt (x j) * ω j) :=
  (continuous_sqrt_sum x).measurable

private theorem ae_sqrt_sum_nonneg {n : ℕ} (x : Fin n → ℝ) :
    ∀ᵐ ω ∂iidExpMeasure n, 0 ≤ ∑ j : Fin n, Real.sqrt (x j) * ω j := by
  filter_upwards [ae_forall_pos_iidExpMeasure n] with ω hω
  exact Finset.sum_nonneg (fun j _ ↦ mul_nonneg (Real.sqrt_nonneg _) (le_of_lt (hω j)))

private theorem ae_sqrt_sum_pos {n : ℕ} {x : Fin n → ℝ} (hne : ∃ j, 0 < x j) :
    ∀ᵐ ω ∂iidExpMeasure n, 0 < ∑ j : Fin n, Real.sqrt (x j) * ω j := by
  rcases hne with ⟨j₀, hj₀⟩
  filter_upwards [ae_forall_pos_iidExpMeasure n] with ω hω
  have hterm : 0 < Real.sqrt (x j₀) * ω j₀ := mul_pos (Real.sqrt_pos.mpr hj₀) (hω j₀)
  exact lt_of_lt_of_le hterm (Finset.single_le_sum
    (fun j _ ↦ mul_nonneg (Real.sqrt_nonneg _) (le_of_lt (hω j))) (Finset.mem_univ j₀))

private theorem integrable_pow_sqrt_sum {n : ℕ} (x : Fin n → ℝ) (m : ℕ) :
    Integrable (fun ω : Fin n → ℝ ↦ (∑ j : Fin n, Real.sqrt (x j) * ω j) ^ m)
      (iidExpMeasure n) := by
  simpa only [expLinearComb_apply] using
    integrable_pow_expLinearComb (fun j ↦ Real.sqrt (x j)) m

private theorem integrable_exp_neg_sqrt_sum {n : ℕ} (x : Fin n → ℝ) :
    Integrable (fun ω : Fin n → ℝ ↦ Real.exp (-(∑ j : Fin n, Real.sqrt (x j) * ω j)))
      (iidExpMeasure n) := by
  refine (integrable_const (1 : ℝ)).mono'
    (Real.continuous_exp.comp (continuous_sqrt_sum x).neg).aestronglyMeasurable ?_
  filter_upwards [ae_sqrt_sum_nonneg x] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (by linarith)

/-! ### 1. Exponential Taylor remainder `Q_k` and normalizing constant `C_p` -/

/-- Continuity of the sign-adjusted exponential Taylor remainder `Q_k`. -/
@[fun_prop]
theorem continuous_taylorRemainderQk (k : ℕ) :
    Continuous (taylorRemainderQk k) := by
  have h : taylorRemainderQk k = fun t : ℝ ↦
      (-1 : ℝ) ^ (k + 1) *
        (Real.exp (-t) - ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ j / (j.factorial : ℝ) * t ^ j) := funext (taylorRemainderQk_def k)
  rw [h]
  fun_prop

/-- Measurability of the sign-adjusted exponential Taylor remainder `Q_k`. -/
@[fun_prop]
theorem measurable_taylorRemainderQk (k : ℕ) :
    Measurable (taylorRemainderQk k) :=
  (continuous_taylorRemainderQk k).measurable

/-- Derivative recurrence `Q_{k+1}'(t) = Q_k(t)` for every nonnegative integer `k` and real `t`. -/
theorem hasDerivAt_taylorRemainderQk_succ (k : ℕ) (t : ℝ) :
    HasDerivAt (taylorRemainderQk (k + 1)) (taylorRemainderQk k t) t := by
  have hfun : taylorRemainderQk (k + 1) = fun u : ℝ ↦
      (-1 : ℝ) ^ (k + 2) *
        (Real.exp (-u) -
          ((∑ j ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ) * u ^ (j + 1)) + 1)) := by
    ext u
    rw [taylorRemainderQk_def, Finset.sum_range_succ']
    simp
  rw [hfun]
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have hterm : ∀ j ∈ Finset.range (k + 1),
      HasDerivAt (fun u : ℝ ↦ (-1 : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ) * u ^ (j + 1))
        (-((-1 : ℝ) ^ j / (j.factorial : ℝ) * t ^ j)) t := by
    intro j _
    refine ((hasDerivAt_pow (j + 1) t).const_mul
      ((-1 : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ))).congr_deriv ?_
    have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp [hne]
  have hsum : HasDerivAt
      (fun u : ℝ ↦
        (∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ) * u ^ (j + 1)) + 1)
      (∑ j ∈ Finset.range (k + 1), -((-1 : ℝ) ^ j / (j.factorial : ℝ) * t ^ j)) t :=
    (HasDerivAt.fun_sum hterm).add_const (1 : ℝ)
  refine ((hexp.fun_sub hsum).const_mul ((-1 : ℝ) ^ (k + 2))).congr_deriv ?_
  rw [taylorRemainderQk_def, Finset.sum_neg_distrib, pow_succ]
  ring

/-- Strict positivity `Q_k(t) > 0` for all `k : ℕ` and `t > 0`. -/
theorem taylorRemainderQk_pos (k : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < taylorRemainderQk k t := by
  induction k generalizing t with
  | zero =>
    rw [taylorRemainderQk_zero_left]
    have hlt : Real.exp (-t) < 1 := by
      simpa [Real.exp_zero] using Real.exp_lt_exp.mpr (neg_lt_zero.mpr ht)
    linarith
  | succ k ih =>
    have hmono : StrictMonoOn (taylorRemainderQk (k + 1)) (Set.Ici (0 : ℝ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0)
        (continuous_taylorRemainderQk (k + 1)).continuousOn (fun u hu ↦ ?_)
      rw [interior_Ici] at hu
      rw [(hasDerivAt_taylorRemainderQk_succ k u).deriv]
      exact ih hu
    simpa [taylorRemainderQk_zero_right] using
      hmono (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl) ht.le ht

/-- Nonnegativity `Q_k(t) ≥ 0` for all `k : ℕ` and `t ≥ 0`. -/
theorem taylorRemainderQk_nonneg (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ taylorRemainderQk k t := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp
  · exact (taylorRemainderQk_pos k hpos).le

/-- Small-argument upper bound `Q_k(t) ≤ t^(k+1) / (k+1)!` for all `k : ℕ` and `t ≥ 0`. -/
theorem taylorRemainderQk_le_pow_div_factorial (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    taylorRemainderQk k t ≤ t ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  induction k generalizing t with
  | zero =>
    rw [taylorRemainderQk_zero_left]
    simp only [Nat.zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    linarith [Real.add_one_le_exp (-t)]
  | succ k ih =>
    let g : ℝ → ℝ := fun u ↦
      u ^ (k + 2) / ((k + 2).factorial : ℝ) - taylorRemainderQk (k + 1) u
    have hderiv : ∀ u : ℝ,
        HasDerivAt g (u ^ (k + 1) / ((k + 1).factorial : ℝ) - taylorRemainderQk k u) u := by
      intro u
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ (k + 2) / ((k + 2).factorial : ℝ))
          (u ^ (k + 1) / ((k + 1).factorial : ℝ)) u := by
        refine ((hasDerivAt_pow (k + 2) u).div_const _).congr_deriv ?_
        have hne : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k + 1))
        rw [show k + 2 - 1 = k + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
        field_simp [hne]
      exact hp.fun_sub (hasDerivAt_taylorRemainderQk_succ k u)
    have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (((continuous_pow (k + 2)).div_const _).sub
          (continuous_taylorRemainderQk (k + 1))).continuousOn
        (fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt) (fun u hu ↦ ?_)
      rw [interior_Ici] at hu
      rw [(hderiv u).deriv]
      exact sub_nonneg.mpr (ih hu.le)
    have hle : g 0 ≤ g t := hmono (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl) ht ht
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0] at hle
    exact sub_nonneg.mp hle

/-- Large-argument polynomial upper bound `Q_k(t) ≤ (k + 2) * t^k` for `t ≥ 1`. -/
theorem taylorRemainderQk_le_const_mul_pow (k : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    taylorRemainderQk k t ≤ ((k : ℝ) + 2) * t ^ k := by
  have ht0 : 0 ≤ t := by linarith
  have htk : 1 ≤ t ^ k := one_le_pow₀ ht
  rw [← abs_of_nonneg (taylorRemainderQk_nonneg k ht0), taylorRemainderQk_def, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul]
  have h1 := abs_sub (Real.exp (-t))
    (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j / (j.factorial : ℝ) * t ^ j)
  have hexp : |Real.exp (-t)| ≤ t ^ k := by
    rw [abs_of_pos (Real.exp_pos (-t))]
    linarith [Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith)]
  have hsum : |∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j / (j.factorial : ℝ) * t ^ j| ≤
      ((k : ℝ) + 1) * t ^ k := by
    calc
      |∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j / (j.factorial : ℝ) * t ^ j|
        ≤ ∑ j ∈ Finset.range (k + 1), |(-1 : ℝ) ^ j / (j.factorial : ℝ) * t ^ j| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (k + 1), t ^ k := by
            refine Finset.sum_le_sum (fun j hj ↦ ?_)
            have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
              abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg ht0 j)]
            have hfac : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
            calc
              1 / (j.factorial : ℝ) * t ^ j ≤ 1 * t ^ k :=
                mul_le_mul (div_le_one_of_le₀ hfac (by positivity))
                  (pow_le_pow_right₀ ht hjk) (pow_nonneg ht0 j) zero_le_one
              _ = t ^ k := one_mul _
      _ = ((k : ℝ) + 1) * t ^ k := by simp [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- Integrability of `t ↦ Q_k(t) t^(-p-1)` on `(0, ∞)` whenever `k < p < k + 1`. -/
theorem integrableOn_taylorRemainderQk_mul_rpow {k : ℕ} {p : ℝ}
    (hkp : (k : ℝ) < p) (hpk : p < (k : ℝ) + 1) :
    IntegrableOn (fun t : ℝ ↦ taylorRemainderQk k t * t ^ (-p - 1)) (Ioi (0 : ℝ)) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hint : IntegrableOn
        (fun t : ℝ ↦ (1 / ((k + 1).factorial : ℝ)) * t ^ ((k : ℝ) - p)) (Ioc (0 : ℝ) 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).1).const_mul _
    refine hint.mono' ((continuous_taylorRemainderQk k).aestronglyMeasurable.mul
      ((ContinuousOn.rpow_const (s := Ioc (0 : ℝ) 1) continuousOn_id
        (fun t ht ↦ Or.inl (ne_of_gt ht.1))).aestronglyMeasurable measurableSet_Ioc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hnn : 0 ≤ taylorRemainderQk k t * t ^ (-p - 1) :=
      mul_nonneg (taylorRemainderQk_nonneg k ht.1.le) (rpow_nonneg ht.1.le _)
    rw [Real.norm_of_nonneg hnn]
    have hpow : t ^ (k + 1) * t ^ (-p - 1) = t ^ ((k : ℝ) - p) := by
      rw [← rpow_natCast t (k + 1), ← rpow_add ht.1]; congr 1; push_cast; ring
    calc
      taylorRemainderQk k t * t ^ (-p - 1)
        ≤ (t ^ (k + 1) / ((k + 1).factorial : ℝ)) * t ^ (-p - 1) :=
            mul_le_mul_of_nonneg_right (taylorRemainderQk_le_pow_div_factorial k ht.1.le)
              (rpow_nonneg ht.1.le _)
      _ = (1 / ((k + 1).factorial : ℝ)) * t ^ ((k : ℝ) - p) := by rw [← hpow]; ring
  · have hint : IntegrableOn
        (fun t : ℝ ↦ ((k : ℝ) + 2) * t ^ ((k : ℝ) - p - 1)) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
    refine hint.mono' ((continuous_taylorRemainderQk k).aestronglyMeasurable.mul
      ((ContinuousOn.rpow_const (s := Ioi (1 : ℝ)) continuousOn_id
        (fun t ht ↦ Or.inl (ne_of_gt (lt_trans zero_lt_one ht)))).aestronglyMeasurable
          measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := lt_trans zero_lt_one ht
    have hnn : 0 ≤ taylorRemainderQk k t * t ^ (-p - 1) :=
      mul_nonneg (taylorRemainderQk_nonneg k htpos.le) (rpow_nonneg htpos.le _)
    rw [Real.norm_of_nonneg hnn]
    have hpow : t ^ k * t ^ (-p - 1) = t ^ ((k : ℝ) - p - 1) := by
      rw [← rpow_natCast t k, ← rpow_add htpos]; congr 1; ring
    calc
      taylorRemainderQk k t * t ^ (-p - 1)
        ≤ (((k : ℝ) + 2) * t ^ k) * t ^ (-p - 1) :=
            mul_le_mul_of_nonneg_right (taylorRemainderQk_le_const_mul_pow k (le_of_lt ht))
              (rpow_nonneg htpos.le _)
      _ = ((k : ℝ) + 2) * t ^ ((k : ℝ) - p - 1) := by rw [← hpow]; ring

/-- Strict positivity `C_p > 0` of the normalizing integral constant for `k < p < k + 1`. -/
theorem integralConstCp_pos {k : ℕ} {p : ℝ}
    (hkp : (k : ℝ) < p) (hpk : p < (k : ℝ) + 1) :
    0 < integralConstCp k p := by
  rw [integralConstCp_def]
  have hae : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ taylorRemainderQk k t * t ^ (-p - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (taylorRemainderQk_nonneg k (le_of_lt ht)) (rpow_nonneg (le_of_lt ht) _)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hae
    (integrableOn_taylorRemainderQk_mul_rpow hkp hpk)]
  have hsub : Ioi (0 : ℝ) ⊆
      Function.support (fun t : ℝ ↦ taylorRemainderQk k t * t ^ (-p - 1)) ∩ Ioi (0 : ℝ) :=
    fun t ht ↦ ⟨ne_of_gt (mul_pos (taylorRemainderQk_pos k ht) (rpow_pos_of_pos ht _)), ht⟩
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

/-- Pointwise integral representation `x^p = C_p⁻¹ ∫_0^∞ Q_k(tx) t^(-p-1) dt` for `x > 0`
and `k < p < k + 1`. -/
theorem rpow_eq_integralConstCp_inv_mul_integral {k : ℕ} {p : ℝ}
    (hkp : (k : ℝ) < p) (hpk : p < (k : ℝ) + 1) {x : ℝ} (hx : 0 < x) :
    x ^ p = (integralConstCp k p)⁻¹ *
      ∫ t in Ioi (0 : ℝ), taylorRemainderQk k (t * x) * t ^ (-p - 1) := by
  have hchg := MeasureTheory.integral_comp_mul_right_Ioi
    (fun u : ℝ ↦ taylorRemainderQk k u * u ^ (-p - 1)) (0 : ℝ) hx
  simp only [zero_mul, smul_eq_mul] at hchg
  have hcongr : (∫ t in Ioi (0 : ℝ), taylorRemainderQk k (t * x) * (t * x) ^ (-p - 1)) =
      x ^ (-p - 1) * ∫ t in Ioi (0 : ℝ), taylorRemainderQk k (t * x) * t ^ (-p - 1) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ ?_)
    rw [mul_rpow (le_of_lt ht) hx.le]; ring
  rw [hcongr, ← integralConstCp_def] at hchg
  have hcp_ne : integralConstCp k p ≠ 0 := (integralConstCp_pos hkp hpk).ne'
  have hx_mul : x * x ^ (-p - 1) = x ^ (-p) := by
    calc
      x * x ^ (-p - 1) = x ^ (1 : ℝ) * x ^ (-p - 1) := by rw [rpow_one]
      _ = x ^ (1 + (-p - 1)) := (rpow_add hx _ _).symm
      _ = x ^ (-p) := by congr 1; ring
  have hxp_mul : x ^ p * x ^ (-p) = 1 := by
    rw [← rpow_add hx, add_neg_cancel, rpow_zero]
  have hEq : x ^ (-p) * ∫ t in Ioi (0 : ℝ), taylorRemainderQk k (t * x) * t ^ (-p - 1) =
      integralConstCp k p := by
    have h1 := congr_arg (fun z : ℝ ↦ x * z) hchg
    rw [← mul_assoc x (x⁻¹), mul_inv_cancel₀ hx.ne', one_mul, ← mul_assoc, hx_mul] at h1
    exact h1
  calc
    x ^ p = (integralConstCp k p)⁻¹ * (x ^ p * integralConstCp k p) := by
        field_simp [hcp_ne]
    _ = (integralConstCp k p)⁻¹ *
          ((x ^ p * x ^ (-p)) *
            ∫ t in Ioi (0 : ℝ), taylorRemainderQk k (t * x) * t ^ (-p - 1)) := by
        rw [← hEq]; ring
    _ = (integralConstCp k p)⁻¹ *
          ∫ t in Ioi (0 : ℝ), taylorRemainderQk k (t * x) * t ^ (-p - 1) := by
        rw [hxp_mul, one_mul]

/-- Pointwise integral representation `x^p = C_p⁻¹ ∫_0^∞ Q_k(tx) t^(-p-1) dt` extended to `x ≥ 0`
for `k < p < k + 1`. -/
theorem rpow_eq_integralConstCp_inv_mul_integral_nonneg {k : ℕ} {p : ℝ}
    (hkp : (k : ℝ) < p) (hpk : p < (k : ℝ) + 1) {x : ℝ} (hx : 0 ≤ x) :
    x ^ p = (integralConstCp k p)⁻¹ *
      ∫ t in Ioi (0 : ℝ), taylorRemainderQk k (t * x) * t ^ (-p - 1) := by
  rcases hx.eq_or_lt with rfl | hpos
  · have hp_pos : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg k) hkp
    simp [Real.zero_rpow hp_pos.ne']
  · exact rpow_eq_integralConstCp_inv_mul_integral hkp hpk hpos

private theorem integrableOn_taylorRemainderQk_mul_rpow_scaled {k : ℕ} {p : ℝ}
    (hkp : (k : ℝ) < p) (hpk : p < (k : ℝ) + 1) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun t : ℝ ↦ taylorRemainderQk k (t * x) * t ^ (-p - 1)) (Ioi (0 : ℝ)) := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp only [mul_zero, taylorRemainderQk_zero_right, zero_mul]
    exact integrableOn_zero
  · have hcomp : IntegrableOn (fun t : ℝ ↦ taylorRemainderQk k (t * x) * (t * x) ^ (-p - 1))
        (Ioi (0 : ℝ)) :=
      (MeasureTheory.integrableOn_Ioi_comp_mul_right_iff
        (fun u : ℝ ↦ taylorRemainderQk k u * u ^ (-p - 1)) 0 hpos).mpr
        (by simpa [zero_mul] using integrableOn_taylorRemainderQk_mul_rpow hkp hpk)
    have hconst : IntegrableOn
        (fun t : ℝ ↦ x ^ (p + 1) * (taylorRemainderQk k (t * x) * (t * x) ^ (-p - 1)))
        (Ioi (0 : ℝ)) := hcomp.const_mul (x ^ (p + 1))
    refine hconst.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [mul_rpow (le_of_lt ht) hpos.le]
    have hxpow : x ^ (p + 1) * x ^ (-p - 1) = 1 := by
      rw [← rpow_add hpos, show p + 1 + (-p - 1) = 0 by ring, rpow_zero]
    calc
      x ^ (p + 1) * (taylorRemainderQk k (t * x) * (t ^ (-p - 1) * x ^ (-p - 1)))
        = (x ^ (p + 1) * x ^ (-p - 1)) * (taylorRemainderQk k (t * x) * t ^ (-p - 1)) := by ring
      _ = taylorRemainderQk k (t * x) * t ^ (-p - 1) := by rw [hxpow, one_mul]

/-! ### 2. Averaged integral representation for `M_p` when `k < p < k + 1` -/

private theorem integrable_rpow_sqrt_sum_nonneg {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (x : Fin n → ℝ) :
    Integrable (fun ω : Fin n → ℝ ↦ (∑ j : Fin n, Real.sqrt (x j) * ω j) ^ p)
      (iidExpMeasure n) := by
  let m : ℕ := ⌈p⌉₊
  have hdom : Integrable (fun ω : Fin n → ℝ ↦ 1 + (∑ j : Fin n, Real.sqrt (x j) * ω j) ^ m)
      (iidExpMeasure n) := (integrable_const (1 : ℝ)).add (integrable_pow_sqrt_sum x m)
  refine hdom.mono' ((continuous_sqrt_sum x).rpow_const (fun _ ↦ Or.inr hp)).aestronglyMeasurable ?_
  filter_upwards [ae_sqrt_sum_nonneg x] with ω hy
  rw [Real.norm_of_nonneg (rpow_nonneg hy p)]
  by_cases h1 : ∑ j : Fin n, Real.sqrt (x j) * ω j ≤ 1
  · linarith [rpow_le_one hy h1 hp, pow_nonneg hy m]
  · push Not at h1
    have hle2 : (∑ j : Fin n, Real.sqrt (x j) * ω j) ^ p ≤
        (∑ j : Fin n, Real.sqrt (x j) * ω j) ^ m := by
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le (le_of_lt h1) (Nat.le_ceil p)
    linarith

private theorem integrable_taylorRemainderQk_sqrt_sum {n : ℕ} (k : ℕ) (y : Fin n → ℝ) :
    Integrable (fun ω : Fin n → ℝ ↦ taylorRemainderQk k (∑ j : Fin n, Real.sqrt (y j) * ω j))
      (iidExpMeasure n) := by
  have hdom : Integrable
      (fun ω : Fin n → ℝ ↦
        (1 / ((k + 1).factorial : ℝ)) * (∑ j : Fin n, Real.sqrt (y j) * ω j) ^ (k + 1))
      (iidExpMeasure n) := (integrable_pow_sqrt_sum y (k + 1)).const_mul _
  refine hdom.mono' ((continuous_taylorRemainderQk k).comp
      (continuous_sqrt_sum y)).aestronglyMeasurable ?_
  filter_upwards [ae_sqrt_sum_nonneg y] with ω hy
  rw [Real.norm_of_nonneg (taylorRemainderQk_nonneg k hy)]
  have hle := taylorRemainderQk_le_pow_div_factorial k hy
  linarith [show (∑ j : Fin n, Real.sqrt (y j) * ω j) ^ (k + 1) / ((k + 1).factorial : ℝ) =
    1 / ((k + 1).factorial : ℝ) * (∑ j : Fin n, Real.sqrt (y j) * ω j) ^ (k + 1) by ring]

/-- Nonnegativity of `F_k(x)` for all `k : ℕ` and `x : Fin n → ℝ`. -/
theorem expRemainderFk_nonneg {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    0 ≤ expRemainderFk k x := by
  rw [expRemainderFk_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_sqrt_sum_nonneg x] with ω hy
  exact taylorRemainderQk_nonneg k hy

private theorem lintegral_expRemainderFk_mul_rpow_eq {n k : ℕ} {p : ℝ}
    (hkp : (k : ℝ) < p) (hpk : p < (k : ℝ) + 1) {x : Fin n → ℝ} :
    (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (expRemainderFk k (fun j ↦ t ^ 2 * x j) * t ^ (-p - 1))) =
      ENNReal.ofReal (integralConstCp k p * lowMomentMp p x) := by
  let μ : Measure (Fin n → ℝ) := iidExpMeasure n
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let Y : (Fin n → ℝ) → ℝ := fun ω ↦ max 0 (∑ j : Fin n, Real.sqrt (x j) * ω j)
  let h : (Fin n → ℝ) → ℝ → ℝ≥0∞ :=
    fun ω t ↦ ENNReal.ofReal (taylorRemainderQk k (t * Y ω) * t ^ (-p - 1))
  have hmeas : Measurable (Function.uncurry h) := by
    have hY : Measurable Y := measurable_const.max (measurable_sqrt_sum x)
    exact (((measurable_taylorRemainderQk k).comp (measurable_snd.mul (hY.comp measurable_fst))).mul
      (measurable_snd.pow_const (-p - 1))).ennreal_ofReal
  have hswap := MeasureTheory.lintegral_lintegral_swap (μ := μ) (ν := ν) hmeas.aemeasurable
  have hlhs : (∫⁻ ω, ∫⁻ t, h ω t ∂ν ∂μ) =
      ENNReal.ofReal (integralConstCp k p * lowMomentMp p x) := by
    have hinner : ∀ ω : Fin n → ℝ,
        (∫⁻ t, h ω t ∂ν) = ENNReal.ofReal (integralConstCp k p * (Y ω) ^ p) := by
      intro ω
      have hYnn : 0 ≤ Y ω := le_max_left 0 _
      have hae : 0 ≤ᵐ[ν] fun t : ℝ ↦ taylorRemainderQk k (t * Y ω) * t ^ (-p - 1) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (taylorRemainderQk_nonneg k (mul_nonneg (le_of_lt ht) hYnn))
          (rpow_nonneg (le_of_lt ht) _)
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_taylorRemainderQk_mul_rpow_scaled hkp hpk hYnn) hae]
      congr 1
      have h1 := congr_arg (fun z : ℝ ↦ integralConstCp k p * z)
        (rpow_eq_integralConstCp_inv_mul_integral_nonneg hkp hpk hYnn)
      rw [← mul_assoc, mul_inv_cancel₀ (integralConstCp_pos hkp hpk).ne', one_mul] at h1
      exact h1.symm
    simp_rw [hinner]
    have hp_nn : 0 ≤ p := le_trans (Nat.cast_nonneg k) hkp.le
    have hint_Y : Integrable (fun ω : Fin n → ℝ ↦ integralConstCp k p * (Y ω) ^ p) μ := by
      refine ((integrable_rpow_sqrt_sum_nonneg hp_nn x).const_mul (integralConstCp k p)).congr ?_
      filter_upwards [ae_sqrt_sum_nonneg x] with ω hnn
      simp [Y, max_eq_right hnn]
    have hae_Y : 0 ≤ᵐ[μ] fun ω : Fin n → ℝ ↦ integralConstCp k p * (Y ω) ^ p :=
      Filter.Eventually.of_forall (fun ω ↦
        mul_nonneg (integralConstCp_pos hkp hpk).le (rpow_nonneg (le_max_left 0 _) p))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_Y hae_Y, integral_const_mul, lowMomentMp_def]
    congr 2
    refine integral_congr_ae ?_
    filter_upwards [ae_sqrt_sum_nonneg x] with ω hnn
    simp [Y, max_eq_right hnn]
  have hrhs : (∫⁻ t, ∫⁻ ω, h ω t ∂μ ∂ν) =
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (expRemainderFk k (fun j ↦ t ^ 2 * x j) * t ^ (-p - 1)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hscale : ∀ ω : Fin n → ℝ,
        t * (∑ j : Fin n, Real.sqrt (x j) * ω j) =
          ∑ j : Fin n, Real.sqrt (t ^ 2 * x j) * ω j := by
      intro ω
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      rw [Real.sqrt_mul (sq_nonneg t) (x j), Real.sqrt_sq ht.le, mul_assoc]
    have hae_eq : (fun ω : Fin n → ℝ ↦ h ω t) =ᵐ[μ]
        fun ω : Fin n → ℝ ↦ ENNReal.ofReal
          (taylorRemainderQk k (∑ j : Fin n, Real.sqrt (t ^ 2 * x j) * ω j) * t ^ (-p - 1)) := by
      filter_upwards [ae_sqrt_sum_nonneg x] with ω hnn
      simp only [h, Y, max_eq_right hnn, hscale ω]
    have hae_nn : 0 ≤ᵐ[μ] fun ω : Fin n → ℝ ↦
        taylorRemainderQk k (∑ j : Fin n, Real.sqrt (t ^ 2 * x j) * ω j) * t ^ (-p - 1) := by
      filter_upwards [ae_sqrt_sum_nonneg (fun j ↦ t ^ 2 * x j)] with ω hnn
      exact mul_nonneg (taylorRemainderQk_nonneg k hnn) (rpow_nonneg ht.le _)
    rw [lintegral_congr_ae hae_eq, ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_taylorRemainderQk_sqrt_sum k (fun j ↦ t ^ 2 * x j)).mul_const _) hae_nn,
      integral_mul_const, expRemainderFk_def]
  rw [← hrhs, ← hswap, hlhs]

/-- Integrability of `t ↦ F_k(t^2 x) t^(-p-1)` on `(0, ∞)` for `k < p < k + 1`. -/
theorem integrableOn_expRemainderFk_mul_rpow {n k : ℕ} {p : ℝ}
    (hkp : (k : ℝ) < p) (hpk : p < (k : ℝ) + 1) (x : Fin n → ℝ) :
    IntegrableOn (fun t : ℝ ↦ expRemainderFk k (fun j ↦ t ^ 2 * x j) * t ^ (-p - 1))
      (Ioi (0 : ℝ)) := by
  have hsm_joint : StronglyMeasurable
      (Function.uncurry (fun (t : ℝ) (ω : Fin n → ℝ) ↦
        taylorRemainderQk k (∑ j : Fin n, Real.sqrt (t ^ 2 * x j) * ω j))) := by
    have hcont : Continuous (fun z : ℝ × (Fin n → ℝ) ↦
        taylorRemainderQk k (∑ j : Fin n, Real.sqrt (z.1 ^ 2 * x j) * z.2 j)) := by
      fun_prop
    exact hcont.stronglyMeasurable
  have hsm_Fk : StronglyMeasurable (fun t : ℝ ↦ expRemainderFk k (fun j ↦ t ^ 2 * x j)) := by
    simpa only [expRemainderFk_def] using hsm_joint.integral_prod_right (ν := iidExpMeasure n)
  refine ⟨hsm_Fk.aestronglyMeasurable.mul
    ((ContinuousOn.rpow_const (s := Ioi (0 : ℝ)) continuousOn_id
      (fun t ht ↦ Or.inl (ne_of_gt ht))).aestronglyMeasurable measurableSet_Ioi), ?_⟩
  rw [HasFiniteIntegral]
  have heq : (∫⁻ t in Ioi (0 : ℝ),
        ‖expRemainderFk k (fun j ↦ t ^ 2 * x j) * t ^ (-p - 1)‖ₑ) =
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (expRemainderFk k (fun j ↦ t ^ 2 * x j) * t ^ (-p - 1)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.eNorm_eq_ofReal (mul_nonneg (expRemainderFk_nonneg k _) (rpow_nonneg ht.le _))
  rw [heq, lintegral_expRemainderFk_mul_rpow_eq hkp hpk]
  exact ENNReal.ofReal_lt_top

/-- Integral representation `M_p(x) = C_p⁻¹ ∫_0^∞ F_k(t^2 x) t^(-p-1) dt` for `k < p < k + 1`. -/
theorem lowMomentMp_eq_integral_expRemainderFk {n k : ℕ} {p : ℝ}
    (hkp : (k : ℝ) < p) (hpk : p < (k : ℝ) + 1) (x : Fin n → ℝ) :
    lowMomentMp p x = (integralConstCp k p)⁻¹ *
      ∫ t in Ioi (0 : ℝ), expRemainderFk k (fun j ↦ t ^ 2 * x j) * t ^ (-p - 1) := by
  have hae : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ expRemainderFk k (fun j ↦ t ^ 2 * x j) * t ^ (-p - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (expRemainderFk_nonneg k _) (rpow_nonneg ht.le _)
  have hofReal : ENNReal.ofReal
      (∫ t in Ioi (0 : ℝ), expRemainderFk k (fun j ↦ t ^ 2 * x j) * t ^ (-p - 1)) =
      ENNReal.ofReal (integralConstCp k p * lowMomentMp p x) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_expRemainderFk_mul_rpow hkp hpk x) hae]
    exact lintegral_expRemainderFk_mul_rpow_eq hkp hpk
  have heq := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hae)
    (mul_nonneg (integralConstCp_pos hkp hpk).le (lowMomentMp_nonneg p x))).mp hofReal
  rw [heq, ← mul_assoc, inv_mul_cancel₀ (integralConstCp_pos hkp hpk).ne', one_mul]

/-! ### 3. Negative-exponent Laplace integral representation (`-1 < p < 0`) -/

/-- Integrability of `t ↦ t^(q-1) exp(-t x)` on `(0, ∞)` for `q > 0` and `x > 0`. -/
theorem integrableOn_rpow_mul_exp_neg {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ t ^ (q - 1) * Real.exp (-t * x)) (Ioi (0 : ℝ)) := by
  have hcomp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(t * x)) * (t * x) ^ (q - 1))
      (Ioi (0 : ℝ)) :=
    (MeasureTheory.integrableOn_Ioi_comp_mul_right_iff
      (fun u : ℝ ↦ Real.exp (-u) * u ^ (q - 1)) 0 hx).mpr
      (by simpa [zero_mul] using Real.GammaIntegral_convergent hq)
  have hconst : IntegrableOn
      (fun t : ℝ ↦ x ^ (1 - q) * (Real.exp (-(t * x)) * (t * x) ^ (q - 1))) (Ioi (0 : ℝ)) :=
    hcomp.const_mul (x ^ (1 - q))
  refine hconst.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [mul_rpow (le_of_lt ht) hx.le]
  have hxpow : x ^ (1 - q) * x ^ (q - 1) = 1 := by
    rw [← rpow_add hx, show 1 - q + (q - 1) = 0 by ring, rpow_zero]
  calc
    x ^ (1 - q) * (Real.exp (-(t * x)) * (t ^ (q - 1) * x ^ (q - 1)))
      = (x ^ (1 - q) * x ^ (q - 1)) * (t ^ (q - 1) * Real.exp (-t * x)) := by
          rw [show -(t * x) = -t * x by ring]; ring
    _ = t ^ (q - 1) * Real.exp (-t * x) := by rw [hxpow, one_mul]

/-- Gamma integral identity `x^(-q) = Γ(q)⁻¹ ∫_0^∞ t^(q-1) exp(-t x) dt` for `q > 0`, `x > 0`. -/
theorem rpow_neg_eq_inv_gamma_mul_integral {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    x ^ (-q) = (Real.Gamma q)⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-t * x) := by
  have hchg := MeasureTheory.integral_comp_mul_right_Ioi
    (fun u : ℝ ↦ Real.exp (-u) * u ^ (q - 1)) (0 : ℝ) hx
  simp only [zero_mul, smul_eq_mul] at hchg
  rw [← Real.Gamma_eq_integral hq] at hchg
  have hcongr : (∫ t in Ioi (0 : ℝ), Real.exp (-(t * x)) * (t * x) ^ (q - 1)) =
      x ^ (q - 1) * ∫ t in Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-t * x) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ ?_)
    rw [mul_rpow (le_of_lt ht) hx.le, show -(t * x) = -t * x by ring]; ring
  rw [hcongr] at hchg
  have h1 := congr_arg (fun z : ℝ ↦ x * z) hchg
  have hxq : x * x ^ (q - 1) = x ^ q := by
    calc
      x * x ^ (q - 1) = x ^ (1 : ℝ) * x ^ (q - 1) := by rw [rpow_one]
      _ = x ^ (1 + (q - 1)) := (rpow_add hx _ _).symm
      _ = x ^ q := by congr 1; ring
  rw [← mul_assoc x (x⁻¹), mul_inv_cancel₀ hx.ne', one_mul, ← mul_assoc, hxq] at h1
  have hG_ne : Real.Gamma q ≠ 0 := (Real.Gamma_pos_of_pos hq).ne'
  have hxq_ne : x ^ q ≠ 0 := (rpow_pos_of_pos hx q).ne'
  rw [rpow_neg hx.le]
  calc
    (x ^ q)⁻¹ = (Real.Gamma q)⁻¹ * ((x ^ q)⁻¹ * Real.Gamma q) := by field_simp [hG_ne, hxq_ne]
    _ = (Real.Gamma q)⁻¹ *
          ((x ^ q)⁻¹ * (x ^ q * ∫ t in Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-t * x))) := by
        rw [← h1]
    _ = (Real.Gamma q)⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-t * x) := by
        rw [← mul_assoc (x ^ q)⁻¹, inv_mul_cancel₀ hxq_ne, one_mul]

/-- Laplace transform of a nonnegative linear combination of independent standard exponentials:
`𝔼[exp(-∑ √(x_j) ℰ_j)] = P(x)`. -/
theorem integral_exp_neg_sqrt_sum {n : ℕ} (x : Fin n → ℝ) :
    (∫ ω, Real.exp (-(∑ j : Fin n, Real.sqrt (x j) * ω j)) ∂iidExpMeasure n) =
      laplaceProdP x := by
  have hprod : (fun ω : Fin n → ℝ ↦ Real.exp (-(∑ j : Fin n, Real.sqrt (x j) * ω j))) =
      fun ω : Fin n → ℝ ↦ ∏ j : Fin n, Real.exp ((-Real.sqrt (x j)) * ω j) := by
    ext ω
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_congr rfl (fun j _ ↦ by ring_nf)
  rw [hprod, iidExpMeasure_def,
    integral_fintype_prod_eq_prod (μ := fun _ : Fin n ↦ expMeasure 1)
      (f := fun j u ↦ Real.exp ((-Real.sqrt (x j)) * u)), laplaceProdP_def]
  refine Finset.prod_congr rfl (fun j _ ↦ ?_)
  have ht : -Real.sqrt (x j) < 1 := by linarith [Real.sqrt_nonneg (x j)]
  have hmgf := TauCeti.Probability.mgf_id_expMeasure (r := 1) zero_lt_one ht
  rw [mgf] at hmgf
  simp only [id_eq] at hmgf
  rw [hmgf]
  ring_nf

/-- Integrability of `t ↦ t^(-p-1) P(t^2 x)` on `(0, ∞)` when `-1 < p < 0` and `x` has a positive
coordinate. -/
theorem integrableOn_rpow_mul_laplaceProdP {n : ℕ} {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0)
    {x : Fin n → ℝ} (hne : ∃ j, 0 < x j) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-p - 1) * laplaceProdP (fun j ↦ t ^ 2 * x j))
      (Ioi (0 : ℝ)) := by
  rcases hne with ⟨j₀, hj₀⟩
  have hc : 0 < Real.sqrt (x j₀) := Real.sqrt_pos.mpr hj₀
  have hcont_P : Continuous (fun t : ℝ ↦ laplaceProdP (fun j ↦ t ^ 2 * x j)) := by
    have hP : (fun t : ℝ ↦ laplaceProdP (fun j ↦ t ^ 2 * x j)) =
        fun t : ℝ ↦ ∏ j : Fin n, (1 + Real.sqrt (t ^ 2 * x j))⁻¹ :=
      funext (fun _ ↦ laplaceProdP_def _)
    rw [hP]
    fun_prop (disch := intro t; positivity)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine ((intervalIntegral.intervalIntegrable_rpow' (r := -p - 1) (by linarith)).1).mono'
      (((ContinuousOn.rpow_const (s := Ioc (0 : ℝ) 1) continuousOn_id
        (fun t ht ↦ Or.inl (ne_of_gt ht.1))).aestronglyMeasurable measurableSet_Ioc).mul
          hcont_P.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg ht.1.le _) (laplaceProdP_pos _).le)]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (laplaceProdP_le_one (fun j ↦ t ^ 2 * x j)) (rpow_nonneg ht.1.le _)
  · refine ((integrableOn_Ioi_rpow_of_lt (a := -p - 2) (by linarith) zero_lt_one).const_mul
        (Real.sqrt (x j₀))⁻¹).mono'
      (((ContinuousOn.rpow_const (s := Ioi (1 : ℝ)) continuousOn_id
        (fun t ht ↦ Or.inl (ne_of_gt (lt_trans zero_lt_one ht)))).aestronglyMeasurable
          measurableSet_Ioi).mul hcont_P.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg htpos.le _) (laplaceProdP_pos _).le)]
    have hP_le : laplaceProdP (fun j ↦ t ^ 2 * x j) ≤ (Real.sqrt (x j₀))⁻¹ * t⁻¹ := by
      rw [laplaceProdP_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
      have hrest : (∏ j ∈ Finset.univ.erase j₀, (1 + Real.sqrt (t ^ 2 * x j))⁻¹) ≤ 1 :=
        Finset.prod_le_one₀ (fun j _ ↦ by positivity) (fun j _ ↦
          inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
      have hj₀_bound : (1 + Real.sqrt (t ^ 2 * x j₀))⁻¹ ≤ (Real.sqrt (x j₀))⁻¹ * t⁻¹ := by
        rw [Real.sqrt_mul (sq_nonneg t) (x j₀), Real.sqrt_sq htpos.le, ← mul_inv]
        exact inv_anti₀ (mul_pos hc htpos) (by linarith)
      calc
        (1 + Real.sqrt (t ^ 2 * x j₀))⁻¹ *
            ∏ j ∈ Finset.univ.erase j₀, (1 + Real.sqrt (t ^ 2 * x j))⁻¹
          ≤ (1 + Real.sqrt (t ^ 2 * x j₀))⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hrest (by positivity)
        _ ≤ (Real.sqrt (x j₀))⁻¹ * t⁻¹ := by simpa only [mul_one] using hj₀_bound
    have hpow : t ^ (-p - 1) * t⁻¹ = t ^ (-p - 2) := by
      rw [← rpow_neg_one t, ← rpow_add htpos]; congr 1; ring
    calc
      t ^ (-p - 1) * laplaceProdP (fun j ↦ t ^ 2 * x j)
        ≤ t ^ (-p - 1) * ((Real.sqrt (x j₀))⁻¹ * t⁻¹) :=
            mul_le_mul_of_nonneg_left hP_le (rpow_nonneg htpos.le _)
      _ = (Real.sqrt (x j₀))⁻¹ * t ^ (-p - 2) := by rw [← hpow]; ring

/-- Negative-exponent Laplace integral representation
`M_p(x) = Γ(-p)⁻¹ ∫_0^∞ t^(-p-1) P(t^2 x) dt` for `-1 < p < 0` when `x` has a positive
coordinate. -/
theorem lowMomentMp_neg_eq_integral_laplaceProdP {n : ℕ} {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0)
    {x : Fin n → ℝ} (hne : ∃ j, 0 < x j) :
    lowMomentMp p x = (Real.Gamma (-p))⁻¹ *
      ∫ t in Ioi (0 : ℝ), t ^ (-p - 1) * laplaceProdP (fun j ↦ t ^ 2 * x j) := by
  have hq : 0 < -p := neg_pos.mpr hp0
  have hG_pos : 0 < Real.Gamma (-p) := Real.Gamma_pos_of_pos hq
  let μ : Measure (Fin n → ℝ) := iidExpMeasure n
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let Y : (Fin n → ℝ) → ℝ := fun ω ↦ ∑ j : Fin n, Real.sqrt (x j) * ω j
  let h : (Fin n → ℝ) → ℝ → ℝ≥0∞ :=
    fun ω t ↦ ENNReal.ofReal (t ^ (-p - 1) * Real.exp (-t * Y ω))
  have hY_pos_ae : ∀ᵐ ω ∂μ, 0 < Y ω := ae_sqrt_sum_pos hne
  have hmeas : Measurable (Function.uncurry h) :=
    ((measurable_snd.pow_const (-p - 1)).mul
      (Real.measurable_exp.comp
        (measurable_snd.neg.mul ((measurable_sqrt_sum x).comp measurable_fst)))).ennreal_ofReal
  have hswap := MeasureTheory.lintegral_lintegral_swap (μ := μ) (ν := ν) hmeas.aemeasurable
  have hrhs : (∫⁻ t, ∫⁻ ω, h ω t ∂μ ∂ν) =
      ENNReal.ofReal (∫ t in Ioi (0 : ℝ), t ^ (-p - 1) * laplaceProdP (fun j ↦ t ^ 2 * x j)) := by
    have hinner : ∀ᵐ t ∂ν,
        (∫⁻ ω, h ω t ∂μ) =
          ENNReal.ofReal (t ^ (-p - 1) * laplaceProdP (fun j ↦ t ^ 2 * x j)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hscale : ∀ ω : Fin n → ℝ,
          -t * Y ω = -(∑ j : Fin n, Real.sqrt (t ^ 2 * x j) * ω j) := by
        intro ω
        rw [neg_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun j _ ↦ ?_)
        rw [Real.sqrt_mul (sq_nonneg t) (x j), Real.sqrt_sq ht.le, mul_assoc]
      have hint_exp : Integrable (fun ω : Fin n → ℝ ↦ t ^ (-p - 1) * Real.exp (-t * Y ω)) μ := by
        simpa only [hscale] using
          (integrable_exp_neg_sqrt_sum (fun j ↦ t ^ 2 * x j)).const_mul (t ^ (-p - 1))
      have hae_nn : 0 ≤ᵐ[μ] fun ω : Fin n → ℝ ↦ t ^ (-p - 1) * Real.exp (-t * Y ω) :=
        Filter.Eventually.of_forall (fun _ ↦ mul_nonneg (rpow_nonneg ht.le _) (Real.exp_pos _).le)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_exp hae_nn, integral_const_mul]
      congr 2
      simpa only [hscale] using integral_exp_neg_sqrt_sum (fun j ↦ t ^ 2 * x j)
    rw [lintegral_congr_ae hinner]
    have hae_P : 0 ≤ᵐ[ν] fun t : ℝ ↦ t ^ (-p - 1) * laplaceProdP (fun j ↦ t ^ 2 * x j) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (rpow_nonneg ht.le _) (laplaceProdP_pos _).le
    exact (ofReal_integral_eq_lintegral_ofReal
      (integrableOn_rpow_mul_laplaceProdP hp1 hp0 hne) hae_P).symm
  have hlhs_inner : ∀ᵐ ω ∂μ,
      (∫⁻ t, h ω t ∂ν) = ENNReal.ofReal (Real.Gamma (-p) * (Y ω) ^ p) := by
    filter_upwards [hY_pos_ae] with ω hω
    have hae_t : 0 ≤ᵐ[ν] fun t : ℝ ↦ t ^ (-p - 1) * Real.exp (-t * Y ω) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (rpow_nonneg ht.le _) (Real.exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_mul_exp_neg hq hω) hae_t]
    congr 1
    have hgamma := rpow_neg_eq_inv_gamma_mul_integral hq hω
    rw [neg_neg] at hgamma
    have h1 := congr_arg (fun z : ℝ ↦ Real.Gamma (-p) * z) hgamma
    rw [← mul_assoc, mul_inv_cancel₀ hG_pos.ne', one_mul] at h1
    exact h1.symm
  have hlin_eq : (∫⁻ ω, ENNReal.ofReal (Real.Gamma (-p) * (Y ω) ^ p) ∂μ) =
      ENNReal.ofReal (∫ t in Ioi (0 : ℝ), t ^ (-p - 1) * laplaceProdP (fun j ↦ t ^ 2 * x j)) := by
    rw [← lintegral_congr_ae hlhs_inner, hswap, hrhs]
  have hint_Yp : Integrable (fun ω : Fin n → ℝ ↦ Real.Gamma (-p) * (Y ω) ^ p) μ := by
    refine ⟨(measurable_const.mul ((measurable_sqrt_sum x).pow_const p)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ ω, ‖Real.Gamma (-p) * (Y ω) ^ p‖ₑ ∂μ) =
        ∫⁻ ω, ENNReal.ofReal (Real.Gamma (-p) * (Y ω) ^ p) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hY_pos_ae] with ω hω
      exact Real.eNorm_eq_ofReal (mul_nonneg hG_pos.le (rpow_nonneg hω.le p))
    rw [heq, hlin_eq]
    exact ENNReal.ofReal_lt_top
  have hae_Yp : 0 ≤ᵐ[μ] fun ω : Fin n → ℝ ↦ Real.Gamma (-p) * (Y ω) ^ p := by
    filter_upwards [hY_pos_ae] with ω hω
    exact mul_nonneg hG_pos.le (rpow_nonneg hω.le p)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Yp hae_Yp] at hlin_eq
  have hnn2 : 0 ≤ ∫ t in Ioi (0 : ℝ), t ^ (-p - 1) * laplaceProdP (fun j ↦ t ^ 2 * x j) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (rpow_nonneg ht.le _) (laplaceProdP_pos _).le
  have heq := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hae_Yp) hnn2).mp hlin_eq
  rw [integral_const_mul] at heq
  rw [lowMomentMp_def]
  change ∫ ω, (Y ω) ^ p ∂μ = _
  rw [← heq, ← mul_assoc, inv_mul_cancel₀ hG_pos.ne', one_mul]

/-! ### 4. Explicit low moments `M_1, M_2, M_3`, remainder kernels `F_0..F_3`, and continuity -/

/-- Closed formula `M_1(x) = ∑ j, √(x_j)`. -/
theorem lowMomentMp_one {n : ℕ} (x : Fin n → ℝ) :
    lowMomentMp 1 x = ∑ j : Fin n, Real.sqrt (x j) := by
  rw [lowMomentMp_def]
  simp_rw [rpow_one]
  simpa only [expLinearComb_apply] using integral_expLinearComb_eq_sum (fun j ↦ Real.sqrt (x j))

/-- Factored polynomial formula `M_2(x) = (∑ √(x_j))^2 + ∑ x_j` for `x ≥ 0`. -/
theorem lowMomentMp_two_eq_poly {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) :
    lowMomentMp 2 x = (∑ j : Fin n, Real.sqrt (x j)) ^ 2 + ∑ j : Fin n, x j := by
  let b : Fin n → ℝ := fun j ↦ Real.sqrt (x j)
  have hmem : MemLp (expLinearComb b) 2 (iidExpMeasure n) := by
    have hsum : expLinearComb b = ∑ j ∈ Finset.univ, fun ω : Fin n → ℝ ↦ b j * ω j := by
      ext ω; simp [expLinearComb_apply]
    rw [hsum]
    refine Finset.sum_induction (fun j ω ↦ b j * ω j) (fun f ↦ MemLp f 2 (iidExpMeasure n))
      (fun _ _ hf hg ↦ hf.add hg) MemLp.zero (fun j _ ↦ ?_)
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) j
    have hj : MemLp (fun ω : Fin n → ℝ ↦ ω j) 2 (iidExpMeasure n) := by
      rw [iidExpMeasure_def]
      exact (TauCeti.Probability.memLp_id_expMeasure (r := 1) zero_lt_one).comp_measurePreserving
        hmp
    exact hj.const_mul (b j)
  have hvar := variance_eq_sub hmem
  rw [variance_expLinearComb b, integral_expLinearComb_eq_sum b] at hvar
  have hsq : lowMomentMp 2 x = ∫ ω, (expLinearComb b ^ 2) ω ∂iidExpMeasure n := by
    rw [lowMomentMp_def]
    congr 1; ext ω
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, Pi.pow_apply, expLinearComb_apply]
  have hsq_b : ∑ j : Fin n, (b j) ^ 2 = ∑ j : Fin n, x j :=
    Finset.sum_congr rfl (fun j _ ↦ Real.sq_sqrt (hx j))
  rw [hsq]
  linarith

/-- Expanded formula `M_2(x) = 2 ∑ x_j + ∑_{j ≠ k} √(x_j x_k)` for `x ≥ 0`. -/
theorem lowMomentMp_two {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) :
    lowMomentMp 2 x = 2 * (∑ j : Fin n, x j) +
      ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, Real.sqrt (x j * x k) := by
  rw [lowMomentMp_two_eq_poly hx]
  have hsq : (∑ j : Fin n, Real.sqrt (x j)) ^ 2 =
      (∑ j : Fin n, x j) +
        ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, Real.sqrt (x j * x k) := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hsplit : ∀ j : Fin n,
        (∑ k : Fin n, Real.sqrt (x j) * Real.sqrt (x k)) =
          x j + ∑ k ∈ Finset.univ.erase j, Real.sqrt (x j * x k) := by
      intro j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Real.mul_self_sqrt (hx j)]
      exact congr_arg (x j + ·)
        (Finset.sum_congr rfl (fun k _ ↦ (Real.sqrt_mul (hx j) (x k)).symm))
    simp_rw [hsplit, Finset.sum_add_distrib]
  rw [hsq]
  ring

private theorem triple_coord_eq_prod_pow {n : ℕ} (i j k : Fin n) (ω : Fin n → ℝ) :
    ω i * ω j * ω k = ∏ m : Fin n, ω m ^
      ((if m = i then 1 else 0) + (if m = j then 1 else 0) + (if m = k then 1 else 0)) := by
  simp only [pow_add, Finset.prod_mul_distrib]
  have h1 : ∀ a : Fin n, (∏ m : Fin n, ω m ^ (if m = a then 1 else 0)) = ω a := by
    intro a
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    have hrest : (∏ m ∈ Finset.univ.erase a, ω m ^ (if m = a then 1 else 0)) = 1 :=
      Finset.prod_eq_one (fun m hm ↦ by simp [(Finset.mem_erase.mp hm).1])
    rw [hrest, mul_one]; simp
  rw [h1 i, h1 j, h1 k]

private theorem integrable_triple_coord_iidExpMeasure {n : ℕ} (i j k : Fin n) :
    Integrable (fun ω : Fin n → ℝ ↦ ω i * ω j * ω k) (iidExpMeasure n) := by
  have hprod := funext (triple_coord_eq_prod_pow i j k)
  rw [hprod]
  exact integrable_prod_pow_iidExpMeasure _

private theorem integral_triple_coord_iidExpMeasure {n : ℕ} (i j k : Fin n) :
    (∫ ω, ω i * ω j * ω k ∂iidExpMeasure n) =
      1 + (if i = j then 1 else 0) + (if i = k then 1 else 0) +
        (if j = k then 1 else 0) + (if i = j ∧ j = k then 2 else 0) := by
  let γ : Fin n → ℕ := fun m ↦
    (if m = i then 1 else 0) + (if m = j then 1 else 0) + (if m = k then 1 else 0)
  rw [show (fun ω : Fin n → ℝ ↦ ω i * ω j * ω k) = fun ω ↦ ∏ m, ω m ^ γ m from
    funext (triple_coord_eq_prod_pow i j k), integral_prod_pow_iidExpMeasure γ]
  have hsupp : (∏ m : Fin n, ((γ m).factorial : ℝ)) =
      ∏ m ∈ ({i, j, k} : Finset (Fin n)), ((γ m).factorial : ℝ) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) (fun m _ hm ↦ ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [γ, hm.1, hm.2.1, hm.2.2]
  rw [hsupp]
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k
    · subst hik
      simp [γ, Nat.factorial]; norm_num
    · have : ({i, i, k} : Finset (Fin n)) = {i, k} := by ext m; simp
      rw [this, Finset.prod_pair hik]
      simp [γ, hik, Ne.symm hik]; norm_num
  · by_cases hik : i = k
    · subst hik
      have : ({i, j, i} : Finset (Fin n)) = {i, j} := by ext m; simp; tauto
      rw [this, Finset.prod_pair hij]
      simp [γ, hij, Ne.symm hij]; norm_num
    · by_cases hjk : j = k
      · subst hjk
        have : ({i, j, j} : Finset (Fin n)) = {i, j} := by ext m; simp
        rw [this, Finset.prod_pair hij]
        simp [γ, hij, Ne.symm hij]; norm_num
      · have hi_not : i ∉ ({j, k} : Finset (Fin n)) := by simp [hij, hik]
        rw [Finset.prod_insert hi_not, Finset.prod_pair hjk]
        simp [γ, hij, hik, hjk, Ne.symm hij, Ne.symm hik, Ne.symm hjk]

/-- Factored polynomial formula
`M_3(x) = (∑ √(x_j))^3 + 3 (∑ √(x_j)) (∑ x_j) + 2 ∑ (√(x_j))^3` for `x ≥ 0`. -/
theorem lowMomentMp_three_eq_poly {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) :
    lowMomentMp 3 x =
      (∑ j : Fin n, Real.sqrt (x j)) ^ 3 +
        3 * (∑ j : Fin n, Real.sqrt (x j)) * (∑ j : Fin n, x j) +
        2 * ∑ j : Fin n, (Real.sqrt (x j)) ^ 3 := by
  let b : Fin n → ℝ := fun j ↦ Real.sqrt (x j)
  have hpow : (fun ω : Fin n → ℝ ↦ (∑ j : Fin n, b j * ω j) ^ (3 : ℝ)) =
      fun ω : Fin n → ℝ ↦
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (b i * b j * b k) * (ω i * ω j * ω k) := by
    ext ω
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast, pow_three]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦
      Finset.sum_congr rfl (fun k _ ↦ by ring)))
  rw [lowMomentMp_def, hpow]
  have hint : ∀ i j k : Fin n,
      Integrable (fun ω : Fin n → ℝ ↦ (b i * b j * b k) * (ω i * ω j * ω k)) (iidExpMeasure n) :=
    fun i j k ↦ (integrable_triple_coord_iidExpMeasure i j k).const_mul _
  rw [integral_finsetSum _ (fun i _ ↦
    integrable_finsetSum _ (fun j _ ↦ integrable_finsetSum _ (fun k _ ↦ hint i j k)))]
  have hstep : ∀ i : Fin n,
      (∫ ω, ∑ j : Fin n, ∑ k : Fin n, (b i * b j * b k) * (ω i * ω j * ω k) ∂iidExpMeasure n) =
        ∑ j : Fin n, ∑ k : Fin n, (b i * b j * b k) *
          (1 + (if i = j then 1 else 0) + (if i = k then 1 else 0) +
            (if j = k then 1 else 0) + (if i = j ∧ j = k then 2 else 0)) := by
    intro i
    rw [integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ (fun k _ ↦ hint i j k))]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [integral_finsetSum _ (fun k _ ↦ hint i j k)]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    rw [integral_const_mul, integral_triple_coord_iidExpMeasure i j k]
  simp_rw [hstep, mul_add, Finset.sum_add_distrib]
  have hb2 : ∀ j : Fin n, b j * b j = x j := fun j ↦ Real.mul_self_sqrt (hx j)
  have hT1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, b i * b j * b k * 1) =
      (∑ j : Fin n, b j) ^ 3 := by
    rw [pow_three]; simp_rw [mul_one, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦
      Finset.sum_congr rfl (fun k _ ↦ by ring)))
  have hT2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        b i * b j * b k * (if i = j then (1 : ℝ) else 0)) =
      (∑ j : Fin n, b j) * (∑ j : Fin n, x j) := by
    have h1 : ∀ i j : Fin n, (∑ k : Fin n, b i * b j * b k * (if i = j then (1 : ℝ) else 0)) =
        if i = j then x i * ∑ k : Fin n, b k else 0 := fun i j ↦ by
      split_ifs with hij
      · subst hij; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ ↦ by rw [mul_one, hb2 i])
      · simp
    simp_rw [h1, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_mul, mul_comm]
  have hT3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        b i * b j * b k * (if i = k then (1 : ℝ) else 0)) =
      (∑ j : Fin n, b j) * (∑ j : Fin n, x j) := by
    have h1 : ∀ i j : Fin n, (∑ k : Fin n, b i * b j * b k * (if i = k then (1 : ℝ) else 0)) =
        x i * b j := fun i j ↦ by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [← hb2 i]; ring
    simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul, mul_comm]
  have hT4 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        b i * b j * b k * (if j = k then (1 : ℝ) else 0)) =
      (∑ j : Fin n, b j) * (∑ j : Fin n, x j) := by
    have h1 : ∀ i j : Fin n, (∑ k : Fin n, b i * b j * b k * (if j = k then (1 : ℝ) else 0)) =
        b i * x j := fun i j ↦ by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [← hb2 j]; ring
    simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul]
  have hT5 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        b i * b j * b k * (if i = j ∧ j = k then (2 : ℝ) else 0)) =
      2 * ∑ j : Fin n, (b j) ^ 3 := by
    have h1 : ∀ i j : Fin n,
        (∑ k : Fin n, b i * b j * b k * (if i = j ∧ j = k then (2 : ℝ) else 0)) =
          if i = j then 2 * (b i) ^ 3 else 0 := fun i j ↦ by
      split_ifs with hij
      · subst hij
        simp only [true_and, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]; ring
      · simp [hij]
    simp_rw [h1, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
  rw [hT1, hT2, hT3, hT4, hT5]; ring

/-- Expanded formula
`M_3(x) = 6 ∑ (√(x_j))^3 + 6 ∑_{j ≠ k} x_j √(x_k) + ∑_{i ≠ j ≠ k} √(x_i) √(x_j) √(x_k)`
for `x ≥ 0`. -/
theorem lowMomentMp_three {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) :
    lowMomentMp 3 x =
      6 * (∑ j : Fin n, (Real.sqrt (x j)) ^ 3) +
        6 * (∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, x j * Real.sqrt (x k)) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          ∑ k ∈ (Finset.univ.erase i).erase j,
            Real.sqrt (x i) * Real.sqrt (x j) * Real.sqrt (x k) := by
  rw [lowMomentMp_three_eq_poly hx]
  let b : Fin n → ℝ := fun j ↦ Real.sqrt (x j)
  have hb2 : ∀ j : Fin n, b j * b j = x j := fun j ↦ Real.mul_self_sqrt (hx j)
  have hS12 : (∑ j : Fin n, b j) * (∑ j : Fin n, x j) =
      (∑ j : Fin n, (b j) ^ 3) + ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, x j * b k := by
    rw [mul_comm, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hsplit : ∀ j : Fin n,
        (∑ k : Fin n, x j * b k) = (b j) ^ 3 + ∑ k ∈ Finset.univ.erase j, x j * b k := by
      intro j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← hb2 j]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
  have hS1_cubed : (∑ j : Fin n, b j) ^ 3 =
      (∑ j : Fin n, (b j) ^ 3) +
        3 * (∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, x j * b k) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          ∑ k ∈ (Finset.univ.erase i).erase j, b i * b j * b k := by
    have hstep1 : (∑ j : Fin n, b j) ^ 3 =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, b i * b j * b k := by
      rw [pow_three]; simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦
        Finset.sum_congr rfl (fun k _ ↦ by ring)))
    rw [hstep1]
    have hsplit_i : ∀ i : Fin n,
        (∑ j : Fin n, ∑ k : Fin n, b i * b j * b k) =
          (b i) ^ 3 + (∑ k ∈ Finset.univ.erase i, x i * b k) +
            (∑ j ∈ Finset.univ.erase i, x i * b j) + (∑ j ∈ Finset.univ.erase i, x j * b i) +
            ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j, b i * b j * b k := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag : (∑ k : Fin n, b i * b i * b k) =
          (b i) ^ 3 + ∑ k ∈ Finset.univ.erase i, x i * b k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          show b i * b i * b i = (b i) ^ 3 by ring]
        exact congr_arg ((b i) ^ 3 + ·) (Finset.sum_congr rfl (fun k _ ↦ by rw [hb2 i]))
      have hoff : ∀ j ∈ Finset.univ.erase i,
          (∑ k : Fin n, b i * b j * b k) =
            x i * b j + x j * b i + ∑ k ∈ (Finset.univ.erase i).erase j, b i * b j * b k := by
        intro j hj
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj]
        have h1 : b i * b j * b i = x i * b j := by rw [← hb2 i]; ring
        have h2 : b i * b j * b j = x j * b i := by rw [← hb2 j]; ring
        rw [h1, h2]; ring
      rw [hdiag, Finset.sum_congr rfl hoff]
      simp_rw [Finset.sum_add_distrib]; ring
    simp_rw [hsplit_i, Finset.sum_add_distrib]
    have hswap : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, x j * b i) =
        ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, x j * b k := by
      have h1 : ∀ i : Fin n,
          (∑ j ∈ Finset.univ.erase i, x j * b i) =
            ∑ j : Fin n, if j = i then 0 else x j * b i := fun i ↦ by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [ite_true, zero_add]
        exact Finset.sum_congr rfl (fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1])
      have h2 : ∀ j : Fin n,
          (∑ k ∈ Finset.univ.erase j, x j * b k) =
            ∑ k : Fin n, if j = k then 0 else x j * b k := fun j ↦ by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp only [ite_true, zero_add]
        exact Finset.sum_congr rfl (fun k hk ↦ by simp [Ne.symm (Finset.mem_erase.mp hk).1])
      simp_rw [h1, h2]; rw [Finset.sum_comm]
    rw [hswap]; ring
  change (∑ j : Fin n, b j) ^ 3 + 3 * (∑ j : Fin n, b j) * (∑ j : Fin n, x j) +
      2 * ∑ j : Fin n, (b j) ^ 3 = _
  rw [hS1_cubed, mul_assoc, hS12]; ring

/-- General expansion of `F_k(x)` in terms of `P(x)` and integer low moments `M_0(x), …, M_k(x)`. -/
theorem expRemainderFk_eq_sum {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    expRemainderFk k x = (-1 : ℝ) ^ (k + 1) * (laplaceProdP x -
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j / (j.factorial : ℝ) * lowMomentMp (j : ℝ) x) := by
  rw [expRemainderFk_def]
  simp_rw [taylorRemainderQk_def]
  have hterm : ∀ j : ℕ, Integrable
      (fun ω : Fin n → ℝ ↦
        (-1 : ℝ) ^ j / (j.factorial : ℝ) * (∑ m : Fin n, Real.sqrt (x m) * ω m) ^ j)
      (iidExpMeasure n) := fun j ↦ (integrable_pow_sqrt_sum x j).const_mul _
  rw [integral_const_mul,
    integral_sub (integrable_exp_neg_sqrt_sum x) (integrable_finsetSum _ (fun j _ ↦ hterm j)),
    integral_exp_neg_sqrt_sum x, integral_finsetSum _ (fun j _ ↦ hterm j)]
  congr 2
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [integral_const_mul, lowMomentMp_def]
  congr 2; ext ω
  exact (rpow_natCast _ j).symm

/-- Explicit formula `F_0(x) = 1 - P(x)`. -/
theorem expRemainderFk_zero_eq {n : ℕ} (x : Fin n → ℝ) :
    expRemainderFk 0 x = 1 - laplaceProdP x := by
  rw [expRemainderFk_eq_sum 0 x, Finset.sum_range_one]
  norm_num

/-- Explicit formula `F_1(x) = P(x) - 1 + M_1(x)`. -/
theorem expRemainderFk_one_eq {n : ℕ} (x : Fin n → ℝ) :
    expRemainderFk 1 x = laplaceProdP x - 1 + lowMomentMp 1 x := by
  rw [expRemainderFk_eq_sum 1 x, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num; ring

/-- Explicit formula `F_2(x) = -P(x) + 1 - M_1(x) + (1/2) M_2(x)`. -/
theorem expRemainderFk_two_eq {n : ℕ} (x : Fin n → ℝ) :
    expRemainderFk 2 x =
      -laplaceProdP x + 1 - lowMomentMp 1 x + (1 / 2) * lowMomentMp 2 x := by
  rw [expRemainderFk_eq_sum 2 x, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  norm_num [Nat.factorial]; ring

/-- Explicit formula `F_3(x) = P(x) - 1 + M_1(x) - (1/2) M_2(x) + (1/6) M_3(x)`. -/
theorem expRemainderFk_three_eq {n : ℕ} (x : Fin n → ℝ) :
    expRemainderFk 3 x =
      laplaceProdP x - 1 + lowMomentMp 1 x - (1 / 2) * lowMomentMp 2 x +
        (1 / 6) * lowMomentMp 3 x := by
  rw [expRemainderFk_eq_sum 3 x, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.factorial]; ring

/-- Continuity of `P` on `Fin n → ℝ`. -/
@[fun_prop]
theorem continuous_laplaceProdP {n : ℕ} :
    Continuous (laplaceProdP (n := n)) := by
  have hP : laplaceProdP (n := n) = fun x : Fin n → ℝ ↦ ∏ j : Fin n, (1 + Real.sqrt (x j))⁻¹ :=
    funext laplaceProdP_def
  rw [hP]
  fun_prop (disch := intro x; positivity)

/-- Continuity of `F_ℓ` on the nonnegative orthant `{x | ∀ j, 0 ≤ x j}` for `ℓ ≤ 3`. -/
theorem continuousOn_expRemainderFk_of_le_three {n ℓ : ℕ} (hℓ : ℓ ≤ 3) :
    ContinuousOn (expRemainderFk (n := n) ℓ) {x : Fin n → ℝ | ∀ j, 0 ≤ x j} := by
  interval_cases ℓ
  · refine (show Continuous (fun x : Fin n → ℝ ↦ 1 - laplaceProdP x) by fun_prop).continuousOn.congr
      (fun x _ ↦ expRemainderFk_zero_eq x)
  · refine (show Continuous (fun x : Fin n → ℝ ↦
        laplaceProdP x - 1 + ∑ j : Fin n, Real.sqrt (x j)) by fun_prop).continuousOn.congr
      (fun x _ ↦ by rw [expRemainderFk_one_eq x, lowMomentMp_one x])
  · refine (show Continuous (fun x : Fin n → ℝ ↦
        -laplaceProdP x + 1 - (∑ j : Fin n, Real.sqrt (x j)) +
          (1 / 2) * ((∑ j : Fin n, Real.sqrt (x j)) ^ 2 + ∑ j : Fin n, x j))
        by fun_prop).continuousOn.congr
      (fun x hx ↦ by rw [expRemainderFk_two_eq x, lowMomentMp_one x, lowMomentMp_two_eq_poly hx])
  · refine (show Continuous (fun x : Fin n → ℝ ↦
        laplaceProdP x - 1 + (∑ j : Fin n, Real.sqrt (x j)) -
          (1 / 2) * ((∑ j : Fin n, Real.sqrt (x j)) ^ 2 + ∑ j : Fin n, x j) +
          (1 / 6) * ((∑ j : Fin n, Real.sqrt (x j)) ^ 3 +
            3 * (∑ j : Fin n, Real.sqrt (x j)) * (∑ j : Fin n, x j) +
            2 * ∑ j : Fin n, (Real.sqrt (x j)) ^ 3))
        by fun_prop).continuousOn.congr
      (fun x hx ↦ by
        rw [expRemainderFk_three_eq x, lowMomentMp_one x, lowMomentMp_two_eq_poly hx,
          lowMomentMp_three_eq_poly hx])

/-- Continuity of `p ↦ M_p(x)` on `(-1, ∞)` when `x` has a positive coordinate. -/
theorem continuousOn_lowMomentMp_exponent_Ioi_neg_one {n : ℕ} {x : Fin n → ℝ}
    (hne : ∃ j, 0 < x j) :
    ContinuousOn (fun p : ℝ ↦ lowMomentMp p x) (Ioi (-1 : ℝ)) := by
  rcases hne with ⟨j₀, hj₀⟩
  let Y : (Fin n → ℝ) → ℝ := fun ω ↦ ∑ j : Fin n, Real.sqrt (x j) * ω j
  have hY_pos_ae : ∀ᵐ ω ∂iidExpMeasure n, 0 < Y ω := ae_sqrt_sum_pos ⟨j₀, hj₀⟩
  intro p₀ hp₀
  have hp₀' : -1 < p₀ := hp₀
  let a : ℝ := (-1 + p₀) / 2
  have ha1 : -1 < a := by dsimp [a]; linarith
  have hap : a < p₀ := by dsimp [a]; linarith
  let b : ℝ := max 0 (p₀ + 1)
  have hpb : p₀ < b := lt_of_lt_of_le (by linarith) (le_max_right 0 (p₀ + 1))
  let m : ℕ := ⌈b⌉₊
  have hint_a : Integrable
      (fun ω : Fin n → ℝ ↦
        if a < 0 then (Real.sqrt (x j₀)) ^ a * (ω j₀) ^ a else 1) (iidExpMeasure n) := by
    by_cases ha0 : a < 0
    · simp only [ha0, ite_true]
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) j₀
      have hj : Integrable (fun ω : Fin n → ℝ ↦ (ω j₀) ^ a) (iidExpMeasure n) := by
        rw [iidExpMeasure_def]
        exact hmp.integrable_comp_of_integrable
          ((TauCeti.Probability.integrable_rpow_expMeasure_iff zero_lt_one a).mpr ha1)
      exact hj.const_mul _
    · simp only [ha0, ite_false]
      exact integrable_const 1
  let bound : (Fin n → ℝ) → ℝ := fun ω ↦
    (if a < 0 then (Real.sqrt (x j₀)) ^ a * (ω j₀) ^ a else 1) + (Y ω) ^ m
  have hbound_int : Integrable bound (iidExpMeasure n) := hint_a.add (integrable_pow_sqrt_sum x m)
  have hcontAt : ContinuousAt (fun p : ℝ ↦ lowMomentMp p x) p₀ := by
    have hEq : (fun p : ℝ ↦ lowMomentMp p x) = fun p : ℝ ↦ ∫ ω, (Y ω) ^ p ∂iidExpMeasure n :=
      funext (fun p ↦ lowMomentMp_def p x)
    rw [hEq]
    refine MeasureTheory.continuousAt_of_dominated
      (Filter.Eventually.of_forall (fun p ↦
        ((measurable_sqrt_sum x).pow_const p).aestronglyMeasurable))
      ?_ hbound_int ?_
    · filter_upwards [Ioo_mem_nhds hap hpb] with p hp
      filter_upwards [ae_forall_pos_iidExpMeasure n, hY_pos_ae] with ω hω hYpos
      rw [Real.norm_of_nonneg (rpow_nonneg hYpos.le p)]
      dsimp only [bound]
      have hpow_nn : 0 ≤ (Y ω) ^ m := pow_nonneg hYpos.le m
      have hfst_nn : 0 ≤ (if a < 0 then (Real.sqrt (x j₀)) ^ a * (ω j₀) ^ a else 1) := by
        split_ifs
        · exact mul_nonneg (rpow_nonneg (Real.sqrt_nonneg _) a) (rpow_nonneg (le_of_lt (hω j₀)) a)
        · exact zero_le_one
      by_cases hY1 : Y ω ≤ 1
      · have hle_a : (Y ω) ^ p ≤ (Y ω) ^ a :=
          rpow_le_rpow_of_exponent_ge hYpos hY1 (le_of_lt hp.1)
        by_cases ha0 : a < 0
        · simp only [ha0, ite_true]
          have hlower : Real.sqrt (x j₀) * ω j₀ ≤ Y ω :=
            Finset.single_le_sum (fun j _ ↦ mul_nonneg (Real.sqrt_nonneg _) (le_of_lt (hω j)))
              (Finset.mem_univ j₀)
          have hle_j₀ := rpow_le_rpow_of_nonpos
            (mul_pos (Real.sqrt_pos.mpr hj₀) (hω j₀)) hlower ha0.le
          rw [mul_rpow (Real.sqrt_nonneg _) (le_of_lt (hω j₀))] at hle_j₀
          linarith
        · simp only [ha0, ite_false]
          linarith [rpow_le_one hYpos.le hY1 (not_lt.mp ha0)]
      · push Not at hY1
        have hle_m : (Y ω) ^ p ≤ (Y ω) ^ m := by
          rw [← rpow_natCast]
          exact rpow_le_rpow_of_exponent_le (le_of_lt hY1)
            (le_trans (le_of_lt hp.2) (Nat.le_ceil b))
        linarith
    · filter_upwards [hY_pos_ae] with ω hYpos
      exact continuousAt_const.rpow continuousAt_id (Or.inl hYpos.ne')
  exact hcontAt.continuousWithinAt

/-- Continuity of `p ↦ M_p(x)` on `[0, ∞)` when `x` has a positive coordinate. -/
theorem continuousOn_lowMomentMp_exponent {n : ℕ} {x : Fin n → ℝ}
    (hne : ∃ j, 0 < x j) :
    ContinuousOn (fun p : ℝ ↦ lowMomentMp p x) (Ici (0 : ℝ)) :=
  (continuousOn_lowMomentMp_exponent_Ioi_neg_one hne).mono
    (fun _ hp ↦ show -1 < _ by linarith [Set.mem_Ici.mp hp])

/-- Continuity of `p ↦ M_p(x)` on `(0, ∞)` for every nonnegative `x` (including `x = 0`). -/
theorem continuousOn_lowMomentMp_exponent_Ioi {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) :
    ContinuousOn (fun p : ℝ ↦ lowMomentMp p x) (Ioi (0 : ℝ)) := by
  by_cases hne : ∃ j, 0 < x j
  · exact (continuousOn_lowMomentMp_exponent_Ioi_neg_one hne).mono
      (fun _ hp ↦ show -1 < _ by linarith [Set.mem_Ioi.mp hp])
  · push Not at hne
    have hx0 : ∀ j : Fin n, x j = 0 := fun j ↦ le_antisymm (hne j) (hx j)
    refine (continuousOn_const (c := (0 : ℝ))).congr (fun p hp ↦ ?_)
    rw [lowMomentMp_def]
    simp [hx0, Real.zero_rpow (ne_of_gt hp)]

/-! ### 5. Single-coordinate and two-coordinate pinch derivatives of `P, M_1, M_2, M_3` -/

private theorem hasDerivAt_inv_one_add_sqrt {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u : ℝ ↦ (1 + Real.sqrt u)⁻¹)
      (-(1 / (2 * Real.sqrt s * (1 + Real.sqrt s))) * (1 + Real.sqrt s)⁻¹) s := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 + Real.sqrt u) (1 / (2 * Real.sqrt s)) s := by
    simpa [one_div] using (Real.hasDerivAt_sqrt hs.ne').const_add (1 : ℝ)
  have hne : 1 + Real.sqrt s ≠ 0 := by positivity
  refine (h1.inv hne).congr_deriv ?_
  have hsq_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  field_simp [hne, hsq_ne]

private theorem sum_update_pinch_map {n : ℕ} (f : ℝ → ℝ) (x : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) (s : ℝ) :
    (∑ k : Fin n, f (Function.update (Function.update x i (x i - s)) j (x j + s) k)) =
      f (x i - s) + f (x j + s) + ∑ k ∈ (Finset.univ.erase i).erase j, f (x k) := by
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem,
    Function.update_of_ne hij, Function.update_self, Function.update_self, add_assoc]
  congr 2
  refine Finset.sum_congr rfl (fun k hk ↦ ?_)
  rw [Function.update_of_ne (Finset.mem_erase.mp hk).1,
    Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]

private theorem sum_update_pinch {n : ℕ} (x : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (s : ℝ) :
    (∑ k : Fin n, Function.update (Function.update x i (x i - s)) j (x j + s) k) =
      ∑ k : Fin n, x k := by
  have hm := sum_update_pinch_map id x hij s
  simp only [id_eq] at hm
  rw [hm]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have horig : (∑ k : Fin n, x k) =
      x i + (x j + ∑ k ∈ (Finset.univ.erase i).erase j, x k) := by
    rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) x hj_mem]
  rw [horig]; ring

private theorem nonneg_update_pinch {n : ℕ} {x : Fin n → ℝ} (hx : ∀ k, 0 ≤ x k)
    {i j : Fin n} {s : ℝ} (hsi : 0 < x i - s) (hsj : 0 < x j + s) :
    ∀ k : Fin n, 0 ≤ Function.update (Function.update x i (x i - s)) j (x j + s) k := by
  intro k
  by_cases hkj : k = j
  · subst hkj; simpa using le_of_lt hsj
  · rw [Function.update_of_ne hkj]
    by_cases hki : k = i
    · subst hki; simpa using le_of_lt hsi
    · rw [Function.update_of_ne hki]; exact hx k

private theorem pinch_mem_nhds {a b t : ℝ} (ha : 0 < a - t) (hb : 0 < b + t) :
    {s : ℝ | 0 < a - s ∧ 0 < b + s} ∈ 𝓝 t :=
  Filter.inter_mem
    ((isOpen_lt continuous_const (continuous_const.sub continuous_id)).mem_nhds ha)
    ((isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds hb)

/-- Partial derivative of `P` with respect to coordinate `i` when `0 < x i`. -/
theorem hasDerivAt_laplaceProdP_update {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (hi : 0 < x i) :
    HasDerivAt (fun u : ℝ ↦ laplaceProdP (Function.update x i u))
      (-(1 / (2 * Real.sqrt (x i) * (1 + Real.sqrt (x i)))) * laplaceProdP x) (x i) := by
  let C : ℝ := ∏ j ∈ Finset.univ.erase i, (1 + Real.sqrt (x j))⁻¹
  have hfun : (fun u : ℝ ↦ laplaceProdP (Function.update x i u)) =
      fun u : ℝ ↦ (1 + Real.sqrt u)⁻¹ * C := by
    ext u
    rw [laplaceProdP_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self]
    exact congr_arg ((1 + Real.sqrt u)⁻¹ * ·)
      (Finset.prod_congr rfl (fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]))
  rw [hfun]
  refine ((hasDerivAt_inv_one_add_sqrt hi).mul_const C).congr_deriv ?_
  rw [laplaceProdP_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  ring

/-- Partial derivative of `M_1` with respect to coordinate `i` when `0 < x i`. -/
theorem hasDerivAt_lowMomentMp_one_update {n : ℕ} (x : Fin n → ℝ)
    (i : Fin n) (hi : 0 < x i) :
    HasDerivAt (fun u : ℝ ↦ lowMomentMp 1 (Function.update x i u))
      (1 / (2 * Real.sqrt (x i))) (x i) := by
  let C : ℝ := ∑ j ∈ Finset.univ.erase i, Real.sqrt (x j)
  have hEq : (fun u : ℝ ↦ lowMomentMp 1 (Function.update x i u)) =ᶠ[𝓝 (x i)]
      fun u : ℝ ↦ Real.sqrt u + C := by
    filter_upwards [Ioi_mem_nhds hi] with u _
    rw [lowMomentMp_one, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self]
    exact congr_arg (Real.sqrt u + ·)
      (Finset.sum_congr rfl (fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]))
  exact ((Real.hasDerivAt_sqrt hi.ne').add_const C).congr_of_eventuallyEq hEq

/-- Partial derivative of `M_2` with respect to coordinate `i` when `0 < x i`. -/
theorem hasDerivAt_lowMomentMp_two_update {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j)
    (i : Fin n) (hi : 0 < x i) :
    HasDerivAt (fun u : ℝ ↦ lowMomentMp 2 (Function.update x i u))
      (1 + lowMomentMp 1 x / Real.sqrt (x i)) (x i) := by
  let D : ℝ := ∑ j ∈ Finset.univ.erase i, x j
  have hEq : (fun u : ℝ ↦ lowMomentMp 2 (Function.update x i u)) =ᶠ[𝓝 (x i)]
      fun u : ℝ ↦ (lowMomentMp 1 (Function.update x i u)) ^ 2 + (u + D) := by
    filter_upwards [Ioi_mem_nhds hi] with u hu
    have hxu : ∀ j : Fin n, 0 ≤ Function.update x i u j := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa using le_of_lt hu
      · simpa [Function.update_of_ne hji] using hx j
    rw [lowMomentMp_two_eq_poly hxu, lowMomentMp_one,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ Function.update x i u j) (Finset.mem_univ i),
      Function.update_self]
    congr 2
    exact Finset.sum_congr rfl (fun j hj ↦ Function.update_of_ne (Finset.mem_erase.mp hj).1 u x)
  have hd := (((hasDerivAt_lowMomentMp_one_update x i hi).pow 2).fun_add
    ((hasDerivAt_id (x i)).add_const D)).congr_of_eventuallyEq hEq
  refine hd.congr_deriv ?_
  rw [Function.update_eq_self]
  have hsq_ne : Real.sqrt (x i) ≠ 0 := (Real.sqrt_pos.mpr hi).ne'
  field_simp [hsq_ne]; ring

/-- Partial derivative of `M_3` with respect to coordinate `i` when `0 < x i`. -/
theorem hasDerivAt_lowMomentMp_three_update {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j)
    (i : Fin n) (hi : 0 < x i) :
    HasDerivAt (fun u : ℝ ↦ lowMomentMp 3 (Function.update x i u))
      (3 * Real.sqrt (x i) + 3 * lowMomentMp 1 x +
        (3 / (2 * Real.sqrt (x i))) * lowMomentMp 2 x) (x i) := by
  let D : ℝ := ∑ j ∈ Finset.univ.erase i, x j
  let E : ℝ := ∑ j ∈ Finset.univ.erase i, (Real.sqrt (x j)) ^ 3
  have hEq : (fun u : ℝ ↦ lowMomentMp 3 (Function.update x i u)) =ᶠ[𝓝 (x i)]
      fun u : ℝ ↦
        (lowMomentMp 1 (Function.update x i u)) ^ 3 +
          3 * lowMomentMp 1 (Function.update x i u) * (u + D) +
          2 * ((Real.sqrt u) ^ 3 + E) := by
    filter_upwards [Ioi_mem_nhds hi] with u hu
    have hxu : ∀ j : Fin n, 0 ≤ Function.update x i u j := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa using le_of_lt hu
      · simpa [Function.update_of_ne hji] using hx j
    rw [lowMomentMp_three_eq_poly hxu, lowMomentMp_one]
    have hsum_x : (∑ j : Fin n, Function.update x i u j) = u + D := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ Function.update x i u j) (Finset.mem_univ i),
        Function.update_self]
      exact congr_arg (u + ·)
        (Finset.sum_congr rfl (fun j hj ↦ Function.update_of_ne (Finset.mem_erase.mp hj).1 u x))
    have hsum_b3 : (∑ j : Fin n, (Real.sqrt (Function.update x i u j)) ^ 3) =
        (Real.sqrt u) ^ 3 + E := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      exact congr_arg ((Real.sqrt u) ^ 3 + ·)
        (Finset.sum_congr rfl (fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]))
    rw [hsum_x, hsum_b3]
  have hM1 := hasDerivAt_lowMomentMp_one_update x i hi
  have hd2 := (hM1.const_mul 3).fun_mul ((hasDerivAt_id (x i)).add_const D)
  have hsqrt3 : HasDerivAt (fun u : ℝ ↦ (Real.sqrt u) ^ 3) ((3 / 2) * Real.sqrt (x i)) (x i) := by
    refine ((Real.hasDerivAt_sqrt hi.ne').pow 3).congr_deriv ?_
    have hsq_ne : Real.sqrt (x i) ≠ 0 := (Real.sqrt_pos.mpr hi).ne'
    field_simp [hsq_ne]; ring
  have hd := (((hM1.pow 3).fun_add hd2).fun_add
    ((hsqrt3.add_const E).const_mul 2)).congr_of_eventuallyEq hEq
  refine hd.congr_deriv ?_
  simp only [id_eq, Function.update_eq_self]
  have hsum_D : x i + D = ∑ j : Fin n, x j := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
  rw [hsum_D, lowMomentMp_two_eq_poly hx, ← lowMomentMp_one x]
  have hsq_ne : Real.sqrt (x i) ≠ 0 := (Real.sqrt_pos.mpr hi).ne'
  field_simp [hsq_ne]; ring

/-- Two-coordinate pinch derivative of `P` along
`t ↦ Function.update (Function.update x i (x i - t)) j (x j + t)` at `t`
when `i ≠ j`, `0 < x i - t`, and `0 < x j + t`. -/
theorem hasDerivAt_laplaceProdP_pinch {n : ℕ} (x : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j)
    {t : ℝ} (hi : 0 < x i - t) (hj : 0 < x j + t) :
    let y := Function.update (Function.update x i (x i - t)) j (x j + t)
    HasDerivAt
      (fun s : ℝ ↦ laplaceProdP (Function.update (Function.update x i (x i - s)) j (x j + s)))
      (((1 / (2 * Real.sqrt (x i - t) * (1 + Real.sqrt (x i - t)))) -
        (1 / (2 * Real.sqrt (x j + t) * (1 + Real.sqrt (x j + t))))) * laplaceProdP y) t := by
  intro y
  let C : ℝ := ∏ k ∈ (Finset.univ.erase i).erase j, (1 + Real.sqrt (x k))⁻¹
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hfun : ∀ s : ℝ,
      laplaceProdP (Function.update (Function.update x i (x i - s)) j (x j + s)) =
        ((1 + Real.sqrt (x i - s))⁻¹ * (1 + Real.sqrt (x j + s))⁻¹) * C := by
    intro s
    rw [laplaceProdP_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem,
      Function.update_of_ne hij, Function.update_self, Function.update_self, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl (fun k hk ↦ ?_)
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1,
      Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
  rw [show (fun s : ℝ ↦ laplaceProdP
      (Function.update (Function.update x i (x i - s)) j (x j + s))) =
      fun s : ℝ ↦ ((1 + Real.sqrt (x i - s))⁻¹ * (1 + Real.sqrt (x j + s))⁻¹) * C from
      funext hfun]
  have hd_i := (hasDerivAt_inv_one_add_sqrt hi).comp t ((hasDerivAt_id t).const_sub (x i))
  have hd_j := (hasDerivAt_inv_one_add_sqrt hj).comp t ((hasDerivAt_id t).const_add (x j))
  refine ((hd_i.fun_mul hd_j).mul_const C).congr_deriv ?_
  dsimp only [Function.comp_apply]
  rw [show laplaceProdP y =
    ((1 + Real.sqrt (x i - t))⁻¹ * (1 + Real.sqrt (x j + t))⁻¹) * C from hfun t]
  ring

/-- Two-coordinate pinch derivative of `M_1` along
`t ↦ Function.update (Function.update x i (x i - t)) j (x j + t)` at `t`
when `i ≠ j`, `0 < x i - t`, and `0 < x j + t`. -/
theorem hasDerivAt_lowMomentMp_one_pinch {n : ℕ} (x : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) {t : ℝ} (hi : 0 < x i - t) (hj : 0 < x j + t) :
    HasDerivAt
      (fun s : ℝ ↦ lowMomentMp 1 (Function.update (Function.update x i (x i - s)) j (x j + s)))
      (1 / (2 * Real.sqrt (x j + t)) - 1 / (2 * Real.sqrt (x i - t))) t := by
  let C : ℝ := ∑ k ∈ (Finset.univ.erase i).erase j, Real.sqrt (x k)
  have hEq : (fun s : ℝ ↦
        lowMomentMp 1 (Function.update (Function.update x i (x i - s)) j (x j + s))) =ᶠ[𝓝 t]
      fun s : ℝ ↦ Real.sqrt (x i - s) + Real.sqrt (x j + s) + C := by
    filter_upwards [pinch_mem_nhds hi hj] with s _
    rw [lowMomentMp_one, sum_update_pinch_map Real.sqrt x hij s]
  have hd_i := (Real.hasDerivAt_sqrt hi.ne').comp t ((hasDerivAt_id t).const_sub (x i))
  have hd_j := (Real.hasDerivAt_sqrt hj.ne').comp t ((hasDerivAt_id t).const_add (x j))
  refine (((hd_i.fun_add hd_j).add_const C).congr_of_eventuallyEq hEq).congr_deriv ?_
  ring

/-- Two-coordinate pinch derivative of `M_2` along
`t ↦ Function.update (Function.update x i (x i - t)) j (x j + t)` at `t`
when `i ≠ j`, `0 < x i - t`, and `0 < x j + t`. -/
theorem hasDerivAt_lowMomentMp_two_pinch {n : ℕ} {x : Fin n → ℝ} (hx : ∀ k, 0 ≤ x k)
    {i j : Fin n} (hij : i ≠ j) {t : ℝ} (hi : 0 < x i - t) (hj : 0 < x j + t) :
    let y := Function.update (Function.update x i (x i - t)) j (x j + t)
    HasDerivAt
      (fun s : ℝ ↦ lowMomentMp 2 (Function.update (Function.update x i (x i - s)) j (x j + s)))
      (lowMomentMp 1 y * (1 / Real.sqrt (x j + t) - 1 / Real.sqrt (x i - t))) t := by
  intro y
  have hEq : (fun s : ℝ ↦
        lowMomentMp 2 (Function.update (Function.update x i (x i - s)) j (x j + s))) =ᶠ[𝓝 t]
      fun s : ℝ ↦
        (lowMomentMp 1 (Function.update (Function.update x i (x i - s)) j (x j + s))) ^ 2 +
          ∑ k : Fin n, x k := by
    filter_upwards [pinch_mem_nhds hi hj] with s ⟨hsi, hsj⟩
    have hxs := nonneg_update_pinch hx hsi hsj
    rw [lowMomentMp_two_eq_poly hxs, lowMomentMp_one, sum_update_pinch x hij s]
  refine ((((hasDerivAt_lowMomentMp_one_pinch x hij hi hj).pow 2).add_const
    (∑ k : Fin n, x k)).congr_of_eventuallyEq hEq).congr_deriv ?_
  change 2 * lowMomentMp 1 y ^ (2 - 1) *
      (1 / (2 * Real.sqrt (x j + t)) - 1 / (2 * Real.sqrt (x i - t))) = _
  ring

/-- Two-coordinate pinch derivative of `M_3` along
`t ↦ Function.update (Function.update x i (x i - t)) j (x j + t)` at `t`
when `i ≠ j`, `0 < x i - t`, and `0 < x j + t`. -/
theorem hasDerivAt_lowMomentMp_three_pinch {n : ℕ} {x : Fin n → ℝ} (hx : ∀ k, 0 ≤ x k)
    {i j : Fin n} (hij : i ≠ j) {t : ℝ} (hi : 0 < x i - t) (hj : 0 < x j + t) :
    let y := Function.update (Function.update x i (x i - t)) j (x j + t)
    HasDerivAt
      (fun s : ℝ ↦ lowMomentMp 3 (Function.update (Function.update x i (x i - s)) j (x j + s)))
      (3 * (Real.sqrt (x j + t) - Real.sqrt (x i - t)) +
        (3 / 2) * lowMomentMp 2 y *
          (1 / Real.sqrt (x j + t) - 1 / Real.sqrt (x i - t))) t := by
  intro y
  let E : ℝ := ∑ k ∈ (Finset.univ.erase i).erase j, (Real.sqrt (x k)) ^ 3
  have hEq : (fun s : ℝ ↦
        lowMomentMp 3 (Function.update (Function.update x i (x i - s)) j (x j + s))) =ᶠ[𝓝 t]
      fun s : ℝ ↦
        (lowMomentMp 1 (Function.update (Function.update x i (x i - s)) j (x j + s))) ^ 3 +
          3 * lowMomentMp 1 (Function.update (Function.update x i (x i - s)) j (x j + s)) *
            (∑ k : Fin n, x k) +
          2 * ((Real.sqrt (x i - s)) ^ 3 + (Real.sqrt (x j + s)) ^ 3 + E) := by
    filter_upwards [pinch_mem_nhds hi hj] with s ⟨hsi, hsj⟩
    have hxs := nonneg_update_pinch hx hsi hsj
    rw [lowMomentMp_three_eq_poly hxs, lowMomentMp_one, sum_update_pinch x hij s,
      sum_update_pinch_map (fun u ↦ (Real.sqrt u) ^ 3) x hij s]
  have hM1 := hasDerivAt_lowMomentMp_one_pinch x hij hi hj
  have hd_bi3 : HasDerivAt (fun s : ℝ ↦ (Real.sqrt (x i - s)) ^ 3)
      (-(3 / 2) * Real.sqrt (x i - t)) t := by
    have h0 := ((Real.hasDerivAt_sqrt hi.ne').comp t ((hasDerivAt_id t).const_sub (x i))).pow 3
    refine h0.congr_deriv ?_
    dsimp only [Function.comp_apply]
    have hsq_ne : Real.sqrt (x i - t) ≠ 0 := (Real.sqrt_pos.mpr hi).ne'
    field_simp [hsq_ne]; ring
  have hd_bj3 : HasDerivAt (fun s : ℝ ↦ (Real.sqrt (x j + s)) ^ 3)
      ((3 / 2) * Real.sqrt (x j + t)) t := by
    have h0 := ((Real.hasDerivAt_sqrt hj.ne').comp t ((hasDerivAt_id t).const_add (x j))).pow 3
    refine h0.congr_deriv ?_
    dsimp only [Function.comp_apply]
    have hsq_ne : Real.sqrt (x j + t) ≠ 0 := (Real.sqrt_pos.mpr hj).ne'
    field_simp [hsq_ne]; ring
  have hd := ((((hM1.pow 3).fun_add ((hM1.const_mul 3).mul_const (∑ k : Fin n, x k))).fun_add
    (((hd_bi3.fun_add hd_bj3).add_const E).const_mul 2))).congr_of_eventuallyEq hEq
  refine hd.congr_deriv ?_
  have hM2y : lowMomentMp 2 y = (lowMomentMp 1 y) ^ 2 + ∑ k : Fin n, x k := by
    have hy_nn := nonneg_update_pinch hx hi hj
    rw [lowMomentMp_two_eq_poly hy_nn, lowMomentMp_one, sum_update_pinch x hij t]
  rw [hM2y]; ring

end Papers.arxiv_2602_03058

end
