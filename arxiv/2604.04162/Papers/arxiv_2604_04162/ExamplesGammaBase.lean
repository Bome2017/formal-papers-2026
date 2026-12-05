module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Fontinha, Jorge Buescu, Jaouen
   Ramalho, "Laplace measure transitions and ghosts for meromorphic functions",
   arXiv:2604.04162, https://arxiv.org/abs/2604.04162. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04162.Defs
public import Papers.arxiv_2604_04162.ExamplesGammaDefs

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Gamma Quotient Example (`ex:gamma`, Part 2): Tail Bounds & Central Laplace Rep

Tail bounds and bilateral Laplace representation of `gammaBaseFn a b` for `gammaQuotient a b` on
the central strip $\Omega_{0, \mathrm{Re}\,a}$ (Section 5, `ex:gamma`, L792–835) of
Fontinha–Buescu–Ramalho (`arXiv:2604.04162`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_04162

open Filter MeasureTheory Set
open scoped Interval Topology Nat Polynomial

private lemma add_nat_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) (n : ℕ) : z + n ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma re_pos_ne_zero {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := fun h ↦ by simp [h] at hz

private lemma re_pos_Gamma_ne_zero {z : ℂ} (hz : 0 < z.re) : Complex.Gamma z ≠ 0 :=
  Complex.Gamma_ne_zero fun k hk ↦ add_nat_ne_zero_of_re_pos hz k (by linear_combination hk)

private lemma tendsto_sum_zero {ι : Type*} {f : ι → ℝ → ℂ} {s : Finset ι}
    (hf : ∀ i ∈ s, Tendsto (f i) atBot (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ ∑ i ∈ s, f i x) atBot (𝓝 0) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma norm_cexp_mul_ofReal (z : ℂ) (t : ℝ) :
    ‖Complex.exp (z * t)‖ = Real.exp (z.re * t) := by rw [Complex.norm_exp]; simp

/-- Improper integral of `exp (-w * t)` over `(0, ∞)` for `0 < w.re`. -/
theorem integral_Ioi_cexp_neg_mul {w : ℂ} (hw : 0 < w.re) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-w * t) = w⁻¹ := by
  simpa [mul_comm (-w)] using
    integral_exp_mul_complex_Ioi (a := -w) (by simpa using neg_lt_zero.2 hw) 0

private lemma integral_Iic_cexp_mul {w : ℂ} (hw : 0 < w.re) :
    ∫ t in Iic (0 : ℝ), Complex.exp (w * t) = w⁻¹ := by
  simpa [mul_comm w] using integral_exp_mul_complex_Iic (a := w) hw 0

/-- Integrability on `(-∞, 0]` against `exp (-s * t)` under exponential growth `exp (R * t)`. -/
theorem integrableOn_cexp_neg_mul_Iic {f : ℝ → ℂ} (hf : Continuous f) {C R : ℝ}
    (hbd : ∀ t ≤ 0, ‖f t‖ ≤ C * Real.exp (R * t)) {s : ℂ} (hs : s.re < R) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * f t) (Iic 0) := by
  refine ((integrableOn_exp_mul_Iic (sub_pos.mpr hs) 0).const_mul C).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)).restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  rw [norm_mul, norm_cexp_mul_ofReal (-s), Complex.neg_re, show C * Real.exp ((R - s.re) * t) =
    Real.exp (-s.re * t) * (C * Real.exp (R * t)) by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring]
  exact mul_le_mul_of_nonneg_left (hbd t ht) (Real.exp_pos _).le

/-- Integrability on `(0, ∞)` against `exp (-s * t)` under exponential growth `exp (L * t)`. -/
theorem integrableOn_cexp_neg_mul_Ioi {f : ℝ → ℂ} (hf : Continuous f) {C L : ℝ}
    (hbd : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ C * Real.exp (L * t)) {s : ℂ} (hs : L < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * f t) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (sub_neg.mpr hs) 0).const_mul C).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)).restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, norm_cexp_mul_ofReal (-s), Complex.neg_re, show C * Real.exp ((L - s.re) * t) =
    Real.exp (-s.re * t) * (C * Real.exp (L * t)) by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring]
  exact mul_le_mul_of_nonneg_left (hbd t ht.le) (Real.exp_pos _).le

/-- Bilateral Laplace integrability on `ℝ` from `Iic 0` and `Ioi 0` exponential bounds. -/
theorem integrable_cexp_neg_mul_of_bounds {f : ℝ → ℂ} (hf : Continuous f) {C₁ R C₂ L : ℝ}
    (h1 : ∀ t ≤ 0, ‖f t‖ ≤ C₁ * Real.exp (R * t))
    (h2 : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ C₂ * Real.exp (L * t)) {s : ℂ} (hsL : L < s.re)
    (hsR : s.re < R) : Integrable (fun t : ℝ ↦ Complex.exp (-s * t) * f t) volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact (integrableOn_cexp_neg_mul_Iic hf h1 hsR).union (integrableOn_cexp_neg_mul_Ioi hf h2 hsL)

/-- Construct `HasBilateralLaplaceOnStrip` for `absContPrimitive` from integral convergence. -/
theorem hasBilateralLaplaceOnStrip_of_integral {f : ℝ → ℂ} (hf : LocallyIntegrable f volume)
    {L R : EReal} {F : ℂ → ℂ}
    (hint : ∀ s : ℂ, L < (s.re : EReal) → (s.re : EReal) < R →
      Integrable (fun t : ℝ ↦ Complex.exp (-s * t) * f t) volume)
    (heq : ∀ s : ℂ, L < (s.re : EReal) → (s.re : EReal) < R →
      ∫ t : ℝ, Complex.exp (-s * t) * f t = F s) :
    BilateralLaplace.HasBilateralLaplaceOnStrip (absContPrimitive f) L R F :=
  (BilateralLaplace.hasBilateralLaplaceOnStrip_iff _ _ _ _).2 fun s hsL hsR ↦ by
    rw [← heq s hsL hsR]
    exact hasBilateralLaplace_absContPrimitive_of_integrable hf (hint s hsL hsR)

private lemma analyticOnNhd_laplace_set {f : ℝ → ℂ} (hf : Continuous f) {S : Set ℝ}
    (hS : MeasurableSet S) {L R : EReal}
    (hint : ∀ s : ℂ, L < (s.re : EReal) → (s.re : EReal) < R →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * f t) S) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ ∫ t in S, Complex.exp (-s * t) * f t) (verticalStrip L R) := by
  have hg : LocallyIntegrable (S.indicator f) volume := hf.locallyIntegrable.indicator hS
  have hrep : BilateralLaplace.HasBilateralLaplaceOnStrip (absContPrimitive (S.indicator f)) L R
      (fun s : ℂ ↦ ∫ t in S, Complex.exp (-s * t) * f t) :=
    (BilateralLaplace.hasBilateralLaplaceOnStrip_iff _ _ _ _).2 fun s hsL hsR ↦ by
      have heq : (fun t : ℝ ↦ Complex.exp (-s * t) * S.indicator f t) =
          S.indicator (fun t : ℝ ↦ Complex.exp (-s * t) * f t) := by
        ext t; by_cases ht : t ∈ S <;> simp [ht]
      rw [← integral_indicator hS, ← heq]
      exact hasBilateralLaplace_absContPrimitive_of_integrable hg
        (by rw [heq, integrable_indicator_iff hS]; exact hint s hsL hsR)
  exact (verticalStrip_def L R ▸ BilateralLaplace.differentiableOn_strip
    (locallyBoundedVariationOn_absContPrimitive hg) hrep).analyticOnNhd (isOpen_verticalStrip L R)

/-- Analyticity on `verticalStrip ⊥ R` of a left-ray Laplace integral. -/
theorem analyticOnNhd_laplace_Iic {f : ℝ → ℂ} (hf : Continuous f) {C R : ℝ}
    (hbd : ∀ t ≤ 0, ‖f t‖ ≤ C * Real.exp (R * t)) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ ∫ t in Iic (0 : ℝ), Complex.exp (-s * t) * f t)
      (verticalStrip ⊥ (R : EReal)) :=
  analyticOnNhd_laplace_set hf measurableSet_Iic fun _ _ hsR ↦
    integrableOn_cexp_neg_mul_Iic hf hbd (EReal.coe_lt_coe_iff.1 hsR)

/-- Analyticity on `verticalStrip L ⊤` of a right-ray Laplace integral. -/
theorem analyticOnNhd_laplace_Ioi {f : ℝ → ℂ} (hf : Continuous f) {C L : ℝ}
    (hbd : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ C * Real.exp (L * t)) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * f t)
      (verticalStrip (L : EReal) ⊤) :=
  analyticOnNhd_laplace_set hf measurableSet_Ioi fun _ hsL _ ↦
    integrableOn_cexp_neg_mul_Ioi hf hbd (EReal.coe_lt_coe_iff.1 hsL)

/-- Analyticity on `verticalStrip L R` of a bilateral Laplace integral. -/
theorem analyticOnNhd_laplace_strip {f : ℝ → ℂ} (hf : Continuous f) {C₁ R C₂ L : ℝ}
    (h1 : ∀ t ≤ 0, ‖f t‖ ≤ C₁ * Real.exp (R * t))
    (h2 : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ C₂ * Real.exp (L * t)) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ ∫ t : ℝ, Complex.exp (-s * t) * f t)
      (verticalStrip (L : EReal) (R : EReal)) := by
  simpa only [setIntegral_univ] using analyticOnNhd_laplace_set hf MeasurableSet.univ
    fun _ hsL hsR ↦ (integrable_cexp_neg_mul_of_bounds hf h1 h2
      (EReal.coe_lt_coe_iff.1 hsL) (EReal.coe_lt_coe_iff.1 hsR)).integrableOn


private lemma exists_nat_re_lt_add (x y : ℝ) : ∃ k : ℕ, x < y + k :=
  ⟨Nat.ceil (max (x - y) 0) + 1, by
    have := (le_max_left (x - y) 0).trans (Nat.le_ceil _)
    push_cast; linarith⟩

private lemma rpow_mul_exp_neg_mul_le (α : ℝ) {c : ℝ} (hc : 0 < c) {X : ℝ} (hX : 1 ≤ X) :
    X ^ α * Real.exp (-c * X) ≤ c⁻¹ ^ (Nat.ceil α) * ((Nat.ceil α).factorial : ℝ) := by
  set N : ℕ := Nat.ceil α
  have h1 : X ^ α ≤ X ^ N :=
    (Real.rpow_natCast X N).symm ▸ Real.rpow_le_rpow_of_exponent_le hX (Nat.le_ceil α)
  have h2 := Real.pow_div_factorial_le_exp (c * X) (mul_nonneg hc.le (by linarith)) N
  have hfac : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr N.factorial_pos
  have h3 : X ^ N * Real.exp (-c * X) ≤ c⁻¹ ^ N * (N.factorial : ℝ) := by
    rw [show -c * X = -(c * X) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
    calc X ^ N = c⁻¹ ^ N * (N.factorial : ℝ) * ((c * X) ^ N / (N.factorial : ℝ)) := by
          rw [mul_pow, inv_pow]; field_simp [hc.ne', hfac.ne']
      _ ≤ c⁻¹ ^ N * (N.factorial : ℝ) * Real.exp (c * X) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h3

private lemma exp_neg_mul_le_mul_rpow_neg (α : ℝ) {c : ℝ} (hc : 0 < c) {X : ℝ} (hX : 1 ≤ X) :
    Real.exp (-c * X) ≤ (c⁻¹ ^ (Nat.ceil α) * ((Nat.ceil α).factorial : ℝ)) * X ^ (-α) := by
  have hXp : 0 < X := lt_of_lt_of_le one_pos hX
  rw [Real.rpow_neg hXp.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hXp α), mul_comm]
  exact rpow_mul_exp_neg_mul_le α hc hX

private lemma gammaBaseFn_nonpos_base {a b : ℂ} (ha : 0 < a.re) (hab : a.re < b.re) :
    (∃ C > 0, ∀ t ≤ 0, ‖gammaBaseFn a b t‖ ≤ C * Real.exp (a.re * t)) ∧
      Tendsto (fun t : ℝ ↦ Complex.exp (-a * t) * gammaBaseFn a b t)
        atBot (𝓝 (-gammaRightCoeff a b 0)) := by
  have hba : 0 < (b - a).re := sub_pos.mpr hab
  have hGa := re_pos_Gamma_ne_zero ha; have hGb := re_pos_Gamma_ne_zero (ha.trans hab)
  have hGba := re_pos_Gamma_ne_zero hba
  let M : ℝ := max 1 ((1 / 2 : ℝ) ^ ((b - a).re - 1))
  have hM_bd : ∀ u : ℝ, 0 < u → u < 1 / 2 → ‖(1 - (u : ℂ)) ^ (b - a - 1)‖ ≤ M := fun u _ hu ↦ by
    rw [show 1 - (u : ℂ) = ((1 - u : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp only [Complex.sub_re, Complex.one_re]
    rcases le_total ((b - a).re - 1) 0 with hle | hge
    · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) hle).trans (le_max_right _ _)
    · exact (Real.rpow_le_one (by linarith) (by linarith) hge).trans (le_max_left _ _)
  let w : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (b - a - 1)
  have hw_int : IntervalIntegrable w volume 0 1 := Complex.betaIntegral_convergent ha hba
  let I₂ : ℝ := ∫ u in (1 / 2 : ℝ)..1, ‖w u‖
  have hI₂ : 0 ≤ I₂ := intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ norm_nonneg _
  let F : ℝ → ℝ → ℂ := fun t v ↦
    Complex.exp (-v) * (v : ℂ) ^ (a - 1) * (1 - ((v / Real.exp (-t) : ℝ) : ℂ)) ^ (b - a - 1)
  let B : ℝ → ℝ := fun v ↦ M * (Real.exp (-v) * v ^ (a.re - 1))
  have hB_int : IntegrableOn B (Ioi 0) := (Real.GammaIntegral_convergent ha).const_mul M
  have hF_bd : ∀ t v : ℝ, v ∈ Ioo 0 (Real.exp (-t) / 2) → ‖F t v‖ ≤ B v := fun t v hv ↦ by
    have hX := Real.exp_pos (-t); dsimp only [F, B]
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
      Complex.norm_cpow_eq_rpow_re_of_pos hv.1, Complex.sub_re, Complex.one_re]
    have hM' := hM_bd (v / Real.exp (-t)) (div_pos hv.1 hX)
      ((div_lt_iff₀ hX).2 (by linarith [hv.2]))
    exact (mul_le_mul_of_nonneg_left hM'
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hv.1.le _))).trans_eq (by ring)
  have hF_int : ∀ t : ℝ, IntegrableOn (F t) (Ioo 0 (Real.exp (-t) / 2)) := fun t ↦ by
    have hX := Real.exp_pos (-t)
    have hF_cont : ContinuousOn (F t) (Ioo 0 (Real.exp (-t) / 2)) := by
      refine ((Continuous.continuousOn (by fun_prop : Continuous fun v : ℝ ↦
          Complex.exp (-v))).mul
        (ContinuousOn.cpow (Continuous.continuousOn Complex.continuous_ofReal) continuousOn_const
          fun v hv ↦ Complex.mem_slitPlane_iff.2 (Or.inl (by simp [hv.1])))).mul
        (ContinuousOn.cpow
          (Continuous.continuousOn (by fun_prop : Continuous fun v : ℝ ↦
            (1 : ℂ) - ((v / Real.exp (-t) : ℝ) : ℂ)))
          continuousOn_const fun v hv ↦ Complex.mem_slitPlane_iff.2 (Or.inl ?_))
      rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re, sub_pos, div_lt_iff₀ hX]
      linarith [hv.2]
    refine (hB_int.mono_set Ioo_subset_Ioi_self).mono'
      (hF_cont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact hF_bd t v hv
  have hsplit : ∀ t : ℝ, Complex.exp (-a * t) * gammaBaseFn a b t = (Complex.Gamma (b - a))⁻¹ *
      ((∫ v in (0 : ℝ)..(Real.exp (-t) / 2), F t v) +
      (Real.exp (-t) : ℂ) ^ a * ∫ u in (1 / 2 : ℝ)..1,
        Complex.exp (-(Real.exp (-t) : ℂ) * u) * w u) := fun t ↦ by
    set X : ℝ := Real.exp (-t); have hX : 0 < X := Real.exp_pos _
    have hXC : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
    have hXa : Complex.exp (-a * t) = (X : ℂ) ^ a := by
      rw [Complex.cpow_def_of_ne_zero hXC, ← Complex.ofReal_log hX.le, Real.log_exp]
      congr 1; push_cast; ring
    have hg_int : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (-(X : ℂ) * u) * w u) volume 0 1 :=
      hw_int.continuousOn_mul (by fun_prop)
    have hcov : (X : ℂ) ^ a * ∫ u in (0 : ℝ)..(1 / 2), Complex.exp (-(X : ℂ) * u) * w u =
        ∫ v in (0 : ℝ)..(X / 2), F t v := by
      rw [← intervalIntegral.integral_const_mul]
      have hcongr : ∫ u in (0 : ℝ)..(1 / 2), (X : ℂ) ^ a * (Complex.exp (-(X : ℂ) * u) * w u) =
          ∫ u in (0 : ℝ)..(1 / 2), (X : ℂ) * F t (X * u) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_iff.mpr (show volume {u : ℝ | ¬ u ≠ 0} = 0 by simp)] with u hu0 hu
        rw [Set.uIoc_of_le (by norm_num)] at hu
        have hu_pos : 0 < u := lt_of_le_of_ne hu.1.le (Ne.symm (by simpa using hu0))
        have ha_pow : (X : ℂ) ^ a = (X : ℂ) * (X : ℂ) ^ (a - 1) := by
          conv_lhs => rw [show a = 1 + (a - 1) by ring, Complex.cpow_add _ _ hXC, Complex.cpow_one]
        have hdiv : (X * u) / Real.exp (-t) = u := by
          rw [show Real.exp (-t) = X from rfl]; field_simp [hX.ne']
        dsimp only [F, w]; rw [ha_pow, hdiv, Complex.ofReal_mul]
        calc (X : ℂ) * (X : ℂ) ^ (a - 1) * (Complex.exp (-(X : ℂ) * u) *
              ((u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (b - a - 1)))
            = (X : ℂ) * (Complex.exp (-((X : ℂ) * u)) *
                ((X : ℂ) ^ (a - 1) * (u : ℂ) ^ (a - 1)) * (1 - (u : ℂ)) ^ (b - a - 1)) := by ring
          _ = _ := by rw [← Complex.mul_cpow_ofReal_nonneg hX.le hu_pos.le]
      rw [hcongr, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (F t) hX.ne', mul_zero,
        show X * (1 / 2 : ℝ) = X / 2 by ring, Complex.real_smul, Complex.ofReal_inv]
      ring_nf; simp [hXC]
    have hg0 : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (-(X : ℂ) * u) * w u) volume 0 (1 / 2) :=
      hg_int.mono_set (by rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le zero_le_one]
                          exact Icc_subset_Icc_right (by norm_num))
    have hg1 : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (-(X : ℂ) * u) * w u) volume (1 / 2) 1 :=
      hg_int.mono_set (by rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le zero_le_one]
                          exact Icc_subset_Icc_left (by norm_num))
    have hw_eq : (∫ u in (0 : ℝ)..1, Complex.exp (-(X : ℂ) * u) * (u : ℂ) ^ (a - 1) *
        (1 - (u : ℂ)) ^ (b - a - 1)) = ∫ u in (0 : ℝ)..1, Complex.exp (-(X : ℂ) * u) * w u := by
      simp_rw [w, mul_assoc]
    have hgam : (Complex.Gamma a / Complex.Gamma b) *
        (Complex.Gamma b / (Complex.Gamma a * Complex.Gamma (b - a))) =
        (Complex.Gamma (b - a))⁻¹ := by field_simp [hGa, hGb, hGba]
    have hgam_eq : Complex.Gamma a / Complex.Gamma b *
        (Complex.Gamma b / (Complex.Gamma a * Complex.Gamma (b - a)) *
          ((∫ u in (0 : ℝ)..(1 / 2), Complex.exp (-(X : ℂ) * u) * w u) +
           ∫ u in (1 / 2 : ℝ)..1, Complex.exp (-(X : ℂ) * u) * w u)) =
        (Complex.Gamma (b - a))⁻¹ *
          ((∫ u in (0 : ℝ)..(1 / 2), Complex.exp (-(X : ℂ) * u) * w u) +
           ∫ u in (1 / 2 : ℝ)..1, Complex.exp (-(X : ℂ) * u) * w u) := by
      rw [← mul_assoc, hgam]
    rw [hXa, gammaBaseFn_apply, kummerM_eq_euler_integral_complex ha hab (-(X : ℂ)), hw_eq,
      ← intervalIntegral.integral_add_adjacent_intervals hg0 hg1, hgam_eq, mul_left_comm, mul_add,
      hcov]
  have h1_bd : ∀ t : ℝ, ‖∫ v in (0 : ℝ)..(Real.exp (-t) / 2), F t v‖ ≤ M * Real.Gamma a.re :=
    fun t ↦ by
      rw [intervalIntegral.integral_of_le (by positivity),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have h1 := setIntegral_mono_on (hF_int t).norm (hB_int.mono_set Ioo_subset_Ioi_self)
        measurableSet_Ioo fun v hv ↦ hF_bd t v hv
      have h2 : ∫ v in Ioo (0 : ℝ) (Real.exp (-t) / 2), B v ≤ ∫ v in Ioi (0 : ℝ), B v :=
        setIntegral_mono_set hB_int (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦
          mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hv.le _)))
          Ioo_subset_Ioi_self.eventuallySubset
      conv_rhs at h2 => rw [integral_const_mul, ← Real.Gamma_eq_integral ha]
      exact (MeasureTheory.norm_integral_le_integral_norm _).trans (h1.trans h2)
  have h2_bd : ∀ t : ℝ, ‖(Real.exp (-t) : ℂ) ^ a * ∫ u in (1 / 2 : ℝ)..1,
      Complex.exp (-(Real.exp (-t) : ℂ) * u) * w u‖ ≤
      (Real.exp (-t)) ^ a.re * Real.exp (-(1 / 2 : ℝ) * Real.exp (-t)) * I₂ := fun t ↦ by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (Real.exp_pos _)]
    have hw1 : IntervalIntegrable w volume (1 / 2) 1 := hw_int.mono_set
      (by rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le zero_le_one]
          exact Icc_subset_Icc_left (by norm_num))
    have hnorm : ∫ u in (1 / 2 : ℝ)..1, ‖Complex.exp (-(Real.exp (-t) : ℂ) * u) * w u‖ ≤
        Real.exp (-(1 / 2 : ℝ) * Real.exp (-t)) * I₂ := by
      dsimp only [I₂]; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num)
        (hw1.continuousOn_mul (by fun_prop)).norm
        (hw1.norm.const_mul _) fun u ⟨hu12, _⟩ ↦ ?_
      rw [norm_mul, norm_cexp_mul_ofReal (-(Real.exp (-t) : ℂ)) u,
        Complex.neg_re, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [Real.exp_pos (-t)])) (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left ((intervalIntegral.norm_integral_le_integral_norm
      (by norm_num)).trans hnorm) (by positivity)).trans_eq (by ring)
  let K : ℝ := (1 / 2 : ℝ)⁻¹ ^ Nat.ceil a.re * ((Nat.ceil a.re).factorial : ℝ)
  let K' : ℝ := (1 / 2 : ℝ)⁻¹ ^ Nat.ceil (a.re + 1) * ((Nat.ceil (a.re + 1)).factorial : ℝ)
  refine ⟨⟨‖(Complex.Gamma (b - a))⁻¹‖ * (M * Real.Gamma a.re + K * I₂) + 1, by positivity,
    fun t ht ↦ ?_⟩, ?_⟩
  · have h_mul : ‖Complex.exp (-a * t) * gammaBaseFn a b t‖ ≤
        ‖(Complex.Gamma (b - a))⁻¹‖ * (M * Real.Gamma a.re + K * I₂) := by
      rw [hsplit t, norm_mul]; refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_)
        (norm_nonneg _)
      exact add_le_add (h1_bd t) ((h2_bd t).trans (mul_le_mul_of_nonneg_right
        (rpow_mul_exp_neg_mul_le a.re (by norm_num) (Real.one_le_exp (neg_nonneg.mpr ht))) hI₂))
    have heq : gammaBaseFn a b t =
        Complex.exp (a * t) * (Complex.exp (-a * t) * gammaBaseFn a b t) := by
      rw [← mul_assoc, ← Complex.exp_add, show a * (t : ℂ) + -a * t = 0 by ring, Complex.exp_zero,
        one_mul]
    rw [heq, norm_mul, norm_cexp_mul_ofReal, mul_comm (Real.exp (a.re * t))]
    exact mul_le_mul_of_nonneg_right (h_mul.trans (by linarith)) (Real.exp_pos _).le
  · have hX_top : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atBot atTop :=
      Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
    have ht1 : Tendsto (fun t : ℝ ↦ ∫ v in (0 : ℝ)..(Real.exp (-t) / 2), F t v)
        atBot (𝓝 (Complex.Gamma a)) := by
      have h_eq : (fun t : ℝ ↦ ∫ v in (0 : ℝ)..(Real.exp (-t) / 2), F t v) =
          fun t : ℝ ↦ ∫ v in Ioi (0 : ℝ), (Ioo 0 (Real.exp (-t) / 2)).indicator (F t) v := by
        ext t; rw [intervalIntegral.integral_of_le (by positivity),
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.setIntegral_indicator
            measurableSet_Ioo, inter_eq_right.2 Ioo_subset_Ioi_self]
      rw [h_eq, Complex.Gamma_eq_integral ha]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence B
        (Eventually.of_forall fun t ↦ (aestronglyMeasurable_indicator_iff measurableSet_Ioo).2 (by
          rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 Ioo_subset_Ioi_self]
          exact (hF_int t).aestronglyMeasurable))
        (Eventually.of_forall fun t ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
          by_cases hm : v ∈ Ioo (0 : ℝ) (Real.exp (-t) / 2)
          · rw [indicator_of_mem hm]; exact hF_bd t v hm
          · rw [indicator_of_notMem hm, norm_zero]
            exact mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le
              (Real.rpow_nonneg (le_of_lt hv) _))) hB_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      have hev : ∀ᶠ t : ℝ in atBot, v ∈ Ioo (0 : ℝ) (Real.exp (-t) / 2) := by
        filter_upwards [hX_top.eventually_gt_atTop (2 * v)] with t ht; exact ⟨hv, by linarith⟩
      have hcpow : Tendsto (fun t : ℝ ↦ (1 - ((v / Real.exp (-t) : ℝ) : ℂ)) ^ (b - a - 1))
          atBot (𝓝 (1 : ℂ)) := by
        have hc : ContinuousAt (fun z : ℂ ↦ z ^ (b - a - 1)) 1 :=
          (Complex.hasStrictDerivAt_cpow_const Complex.one_mem_slitPlane).hasDerivAt.continuousAt
        have hsub : Tendsto (fun t : ℝ ↦ 1 - ((v / Real.exp (-t) : ℝ) : ℂ)) atBot (𝓝 1) := by
          simpa using tendsto_const_nhds.sub (Complex.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_const_nhds.div_atTop hX_top))
        conv_rhs => rw [← Complex.one_cpow (b - a - 1)]
        exact hc.tendsto.comp hsub
      have hF_lim :
          Tendsto (fun t : ℝ ↦ F t v) atBot (𝓝 (↑(Real.exp (-v)) * (v : ℂ) ^ (a - 1))) := by
        simpa only [F, mul_one, Complex.ofReal_exp, Complex.ofReal_neg] using
          tendsto_const_nhds.mul hcpow
      exact hF_lim.congr' (hev.mono fun t ht ↦ (indicator_of_mem ht _).symm)
    have ht2 : Tendsto (fun t : ℝ ↦ (Real.exp (-t) : ℂ) ^ a * ∫ u in (1 / 2 : ℝ)..1,
        Complex.exp (-(Real.exp (-t) : ℂ) * u) * w u) atBot (𝓝 0) := by
      have ht2_lim : Tendsto (fun t : ℝ ↦ K' * I₂ * (Real.exp (-t))⁻¹) atBot (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := K' * I₂)).mul (tendsto_inv_atTop_zero.comp hX_top)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds ht2_lim (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
      filter_upwards [hX_top.eventually_ge_atTop 1] with t (hX : 1 ≤ Real.exp (-t))
      refine (h2_bd t).trans ?_
      have hK' := rpow_mul_exp_neg_mul_le (a.re + 1) (by norm_num : (0 : ℝ) < 1 / 2) hX
      have hrw : (Real.exp (-t)) ^ a.re = (Real.exp (-t)) ^ (a.re + 1) * (Real.exp (-t))⁻¹ := by
        rw [Real.rpow_add (Real.exp_pos (-t)), Real.rpow_one]; field_simp [(Real.exp_pos (-t)).ne']
      rw [hrw]
      calc ((Real.exp (-t)) ^ (a.re + 1) * (Real.exp (-t))⁻¹) *
            Real.exp (-(1 / 2 : ℝ) * Real.exp (-t)) * I₂
          = ((Real.exp (-t)) ^ (a.re + 1) * Real.exp (-(1 / 2 : ℝ) * Real.exp (-t))) * I₂ *
              (Real.exp (-t))⁻¹ := by ring
        _ ≤ K' * I₂ * (Real.exp (-t))⁻¹ := by gcongr
    have heq_r : (Complex.Gamma (b - a))⁻¹ * (Complex.Gamma a + 0) = -gammaRightCoeff a b 0 := by
      simp [gammaRightCoeff_apply]; ring
    exact heq_r ▸ (by simpa only [hsplit] using
      (tendsto_const_nhds.mul (ht1.add ht2)) : Tendsto _ atBot _)

private lemma gammaBaseFn_nonpos_and_tendsto :
    ∀ k : ℕ, ∀ a b : ℂ, 0 < a.re → 0 < b.re → a.re < b.re + k →
      (∃ C > 0, ∀ t ≤ 0, ‖gammaBaseFn a b t‖ ≤ C * Real.exp (a.re * t)) ∧
        Tendsto (fun t : ℝ ↦ Complex.exp (-a * t) * gammaBaseFn a b t)
          atBot (𝓝 (-gammaRightCoeff a b 0))
  | 0, _, _, ha, _, hab => gammaBaseFn_nonpos_base ha (by simpa using hab)
  | k + 1, a, b, ha, hb, hab => by
    obtain ⟨⟨C₁, _, hbd₁⟩, ht₁⟩ := gammaBaseFn_nonpos_and_tendsto k a (b + 1) ha
      (by simp; linarith) (by simp at hab ⊢; linarith)
    obtain ⟨⟨C₂, _, hbd₂⟩, ht₂⟩ := gammaBaseFn_nonpos_and_tendsto k (a + 1) (b + 2)
      (by simp; linarith) (by simp; linarith) (by simp at hab ⊢; linarith)
    refine ⟨⟨‖b‖ * C₁ + C₂ + 1, by positivity, fun t ht ↦ ?_⟩, ?_⟩
    · rw [gammaBaseFn_contiguous ha hb t]
      have h1 := hbd₁ t ht; have h2 := hbd₂ t ht; simp only [Complex.add_re, Complex.one_re] at h2
      have hne : ‖(Real.exp (-t) : ℂ)‖ = Real.exp (-t) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp : Real.exp (-t) * Real.exp ((a.re + 1) * t) = Real.exp (a.re * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hsub := norm_sub_le (b * gammaBaseFn a (b + 1) t)
        ((Real.exp (-t) : ℂ) * gammaBaseFn (a + 1) (b + 2) t)
      simp only [norm_mul, hne] at hsub
      refine hsub.trans ((add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
        (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)).trans ?_)
      rw [mul_left_comm (Real.exp (-t)), hexp, ← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    · have heq : (fun t : ℝ ↦ Complex.exp (-a * t) * gammaBaseFn a b t) = fun t : ℝ ↦
          b * (Complex.exp (-a * t) * gammaBaseFn a (b + 1) t) -
            Complex.exp (-(a + 1) * t) * gammaBaseFn (a + 1) (b + 2) t := by
        ext t; rw [gammaBaseFn_contiguous ha hb t]
        have hexp : Complex.exp (-a * t) * (Real.exp (-t) : ℂ) = Complex.exp (-(a + 1) * t) := by
          rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
        rw [mul_sub, ← mul_assoc (Complex.exp (-a * t)) b, mul_comm (Complex.exp (-a * t)) b,
          mul_assoc b, ← mul_assoc (Complex.exp (-a * t)), hexp]
      have hlim : b * (-gammaRightCoeff a (b + 1) 0) - (-gammaRightCoeff (a + 1) (b + 2) 0) =
          -gammaRightCoeff a b 0 := by
        rw [gammaRightCoeff_apply, gammaRightCoeff_apply, gammaRightCoeff_apply]
        simp only [Nat.cast_zero, add_zero, sub_zero, Nat.factorial_zero, Nat.cast_one, div_one]
        rw [show b + 1 - a = b - a + 1 by ring, show b + 2 - (a + 1) = b - a + 1 by ring,
          Complex.Gamma_add_one a (re_pos_ne_zero ha), div_eq_mul_inv, div_eq_mul_inv,
          div_eq_mul_inv, Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (b - a)]; ring
      rw [heq, ← hlim]; exact (tendsto_const_nhds.mul ht₁).sub ht₂

/-- Exponential decay bound for `gammaBaseFn a b t` as $t \to -\infty$ (`t ≤ 0`) for all
`0 < a.re`, `0 < b.re`. -/
theorem exists_bound_gammaBaseFn_nonpos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    ∃ C > 0, ∀ t ≤ 0, ‖gammaBaseFn a b t‖ ≤ C * Real.exp (a.re * t) := by
  obtain ⟨k, hk⟩ := exists_nat_re_lt_add a.re b.re
  exact (gammaBaseFn_nonpos_and_tendsto k a b ha hb hk).1

private lemma tendsto_cexp_neg_mul_gammaBaseFn {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    Tendsto (fun t : ℝ ↦ Complex.exp (-a * t) * gammaBaseFn a b t)
      atBot (𝓝 (-gammaRightCoeff a b 0)) := by
  obtain ⟨k, hk⟩ := exists_nat_re_lt_add a.re b.re
  exact (gammaBaseFn_nonpos_and_tendsto k a b ha hb hk).2

private lemma hasDerivAt_gammaBaseFn {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (t : ℝ) :
    HasDerivAt (gammaBaseFn a b) ((Real.exp (-t) : ℂ) * gammaBaseFn (a + 1) (b + 1) t) t := by
  have hb0 : ∀ n : ℕ, b + n ≠ 0 := add_nat_ne_zero_of_re_pos hb
  have hb1 : ∀ n : ℕ, b + 1 + n ≠ 0 := add_nat_ne_zero_of_re_pos (by simp; linarith)
  rw [funext (gammaBaseFn_eq_Gamma_mul_regularizedHGFun a hb0)]
  have hexp : HasDerivAt (fun x : ℝ ↦ -(Real.exp (-x) : ℂ)) (Real.exp (-t) : ℂ) t :=
    (((hasDerivAt_neg t).exp.congr_deriv
      (by ring : Real.exp (-t) * (-1) = -Real.exp (-t))).ofReal_comp.fun_neg).congr_deriv
      (by simp)
  refine (((Complex.hasDerivAt_regularizedHGFun_singleton a b (-(Real.exp (-t) : ℂ))).comp t
    hexp).const_mul (Complex.Gamma a)).congr_deriv ?_
  rw [gammaBaseFn_eq_Gamma_mul_regularizedHGFun (a + 1) hb1 t,
    Complex.Gamma_add_one a (re_pos_ne_zero ha)]; ring

private lemma hasDerivAt_cexp_neg_mul_gammaRightFn {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (n : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp (-a * x) * gammaRightFn a b (n + 1) x)
      (-Complex.exp (-a * t) * gammaRightFn (a + 1) b n t) t := by
  have hb0 : ∀ k : ℕ, b + k ≠ 0 := add_nat_ne_zero_of_re_pos hb
  have hb1 : ∀ k : ℕ, b + 1 + k ≠ 0 := add_nat_ne_zero_of_re_pos (by simp; linarith)
  have he : HasDerivAt (fun x : ℝ ↦ Complex.exp (-a * x)) (Complex.exp (-a * t) * (-a)) t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt).const_mul (-a)).cexp
  have hsum_d : HasDerivAt (fun x : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
      gammaRightCoeff a b j * Complex.exp ((a + j) * x))
      (∑ j ∈ Finset.range (n + 1),
        gammaRightCoeff a b j * (Complex.exp ((a + j) * t) * (a + j))) t :=
    HasDerivAt.fun_sum fun j _ ↦
      ((((Complex.ofRealCLM.hasDerivAt).const_mul (a + j)).cexp).const_mul _).congr_deriv
        (by simp)
  have hR_d : HasDerivAt (gammaRightFn a b (n + 1))
      ((Real.exp (-t) : ℂ) * gammaBaseFn (a + 1) (b + 1) t +
        ∑ j ∈ Finset.range (n + 1), gammaRightCoeff a b j * (Complex.exp ((a + j) * t) * (a + j)))
      t := by
    rw [gammaRightFn_def]; exact (hasDerivAt_gammaBaseFn ha hb t).fun_add hsum_d
  refine (he.mul hR_d).congr_deriv ?_
  have hode : a * gammaBaseFn a b t - (Real.exp (-t) : ℂ) * gammaBaseFn (a + 1) (b + 1) t =
      gammaBaseFn (a + 1) b t := by
    rw [gammaBaseFn_eq_Gamma_mul_regularizedHGFun a hb0 t,
      gammaBaseFn_eq_Gamma_mul_regularizedHGFun (a + 1) hb1 t,
      gammaBaseFn_eq_Gamma_mul_regularizedHGFun (a + 1) hb0 t,
      Complex.Gamma_add_one a (re_pos_ne_zero ha)]
    calc a * (Complex.Gamma a * Complex.regularizedHGFun {a} {b} (-(Real.exp (-t) : ℂ))) -
          (Real.exp (-t) : ℂ) * (a * Complex.Gamma a *
            Complex.regularizedHGFun {a + 1} {b + 1} (-(Real.exp (-t) : ℂ)))
        = (a * Complex.Gamma a) * (Complex.regularizedHGFun {a} {b} (-(Real.exp (-t) : ℂ)) +
            (-(Real.exp (-t) : ℂ)) *
              Complex.regularizedHGFun {a + 1} {b + 1} (-(Real.exp (-t) : ℂ))) := by ring
      _ = _ := by rw [regularizedHGFun_singleton_add_mul]
  have hsum_eq : ∑ j ∈ Finset.range (n + 1),
      (a - (a + j)) * gammaRightCoeff a b j * Complex.exp ((a + j) * t) =
      ∑ k ∈ Finset.range n, gammaRightCoeff (a + 1) b k * Complex.exp (((a + 1) + k) * t) := by
    rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, add_zero, sub_self, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : ((k : ℂ) + 1) ≠ 0 := by norm_cast
    simp only [gammaRightCoeff_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      pow_succ, show a + ((k : ℂ) + 1) = (a + 1) + k by ring,
      show b - a - ((k : ℂ) + 1) = b - (a + 1) - k by ring]; field_simp [hk1]; ring
  have hdiff_sum : (Complex.exp (-a * t) * (-a) * ∑ j ∈ Finset.range (n + 1),
      gammaRightCoeff a b j * Complex.exp ((a + j) * t)) +
      Complex.exp (-a * t) * ∑ j ∈ Finset.range (n + 1),
        gammaRightCoeff a b j * (Complex.exp ((a + j) * t) * (a + j)) =
      -Complex.exp (-a * t) *
        ∑ k ∈ Finset.range n, gammaRightCoeff (a + 1) b k * Complex.exp (((a + 1) + k) * t) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← hsum_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [gammaRightFn_apply, gammaRightFn_apply]
  linear_combination hdiff_sum + (-Complex.exp (-a * t)) * hode

private lemma exists_bound_gammaRightFn_nonpos_ind :
    ∀ n : ℕ, ∀ a b : ℂ, 0 < a.re → 0 < b.re →
      ∃ C > 0, ∀ t ≤ 0, ‖gammaRightFn a b n t‖ ≤ C * Real.exp ((a.re + n) * t)
  | 0, a, b, ha, hb => by simpa using exists_bound_gammaBaseFn_nonpos ha hb
  | n + 1, a, b, ha, hb => by
    obtain ⟨C, hC, hbd⟩ := exists_bound_gammaRightFn_nonpos_ind n (a + 1) b (by simp; linarith) hb
    let G : ℝ → ℂ := fun t ↦ Complex.exp (-a * t) * gammaRightFn a b (n + 1) t
    let G' : ℝ → ℂ := fun t ↦ -Complex.exp (-a * t) * gammaRightFn (a + 1) b n t
    have hderiv : ∀ x : ℝ, HasDerivAt G (G' x) x :=
      fun x ↦ hasDerivAt_cexp_neg_mul_gammaRightFn ha hb n x
    have hG'_cont : Continuous G' :=
      ((by fun_prop : Continuous fun t : ℝ ↦ -Complex.exp (-a * t))).mul
        (continuous_gammaRightFn (a + 1) b n)
    have hG_lim : Tendsto G atBot (𝓝 0) := by
      have heq : G = fun s : ℝ ↦ Complex.exp (-a * s) * gammaBaseFn a b s + gammaRightCoeff a b 0 +
          ∑ j ∈ Finset.range n, gammaRightCoeff a b (j + 1) *
            Complex.exp (((j + 1 : ℕ) : ℂ) * s) := by
        ext s; dsimp only [G]
        rw [gammaRightFn_apply, Finset.sum_range_succ', mul_add, mul_add, Finset.mul_sum]
        have h0 : Complex.exp (-a * s) * (gammaRightCoeff a b 0 * Complex.exp ((a + 0) * s)) =
            gammaRightCoeff a b 0 := by
          rw [mul_left_comm, ← Complex.exp_add]; simp
        have htail : ∑ x ∈ Finset.range n, Complex.exp (-a * s) *
            (gammaRightCoeff a b (x + 1) * Complex.exp ((a + ((x + 1 : ℕ) : ℂ)) * s)) =
            ∑ x ∈ Finset.range n, gammaRightCoeff a b (x + 1) *
              Complex.exp (((x + 1 : ℕ) : ℂ) * s) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
        rw [htail, Nat.cast_zero, h0]; ring
      have hsum_lim : Tendsto (fun s : ℝ ↦ ∑ j ∈ Finset.range n,
          gammaRightCoeff a b (j + 1) * Complex.exp (((j + 1 : ℕ) : ℂ) * s)) atBot (𝓝 0) :=
        tendsto_sum_zero fun j _ ↦ by
          have hexp : Tendsto (fun s : ℝ ↦ Complex.exp (((j + 1 : ℕ) : ℂ) * s)) atBot (𝓝 0) :=
            tendsto_zero_iff_norm_tendsto_zero.mpr (by
              simp only [norm_cexp_mul_ofReal, Complex.natCast_re]
              exact Real.tendsto_exp_atBot.comp
                (tendsto_id.const_mul_atBot (by positivity)))
          simpa using (tendsto_const_nhds (x := gammaRightCoeff a b (j + 1))).mul hexp
      rw [heq]
      simpa [neg_add_cancel] using
        ((tendsto_cexp_neg_mul_gammaBaseFn ha hb).add_const (gammaRightCoeff a b 0)).add hsum_lim
    refine ⟨C / (n + 1 : ℝ), by positivity, fun t ht ↦ ?_⟩
    have hbd_st : ∀ s ≤ t, ‖G t - G s‖ ≤ (C / (n + 1 : ℝ)) * Real.exp ((n + 1 : ℝ) * t) :=
      fun s hst ↦ by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ ↦ hderiv x) (hG'_cont.intervalIntegrable s t)
        have hbd_u : ∀ u ∈ Icc s t, ‖G' u‖ ≤ C * Real.exp ((n + 1 : ℝ) * u) := fun u hu ↦ by
          dsimp only [G']; rw [norm_mul, norm_neg, norm_cexp_mul_ofReal (-a), Complex.neg_re]
          have h1 := hbd u (hu.2.trans ht); simp only [Complex.add_re, Complex.one_re] at h1
          calc Real.exp (-a.re * u) * ‖gammaRightFn (a + 1) b n u‖
              ≤ Real.exp (-a.re * u) * (C * Real.exp ((a.re + 1 + ↑n) * u)) :=
                mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
            _ = C * (Real.exp (-a.re * u) * Real.exp ((a.re + 1 + ↑n) * u)) := by ring
            _ = C * Real.exp ((↑n + 1) * u) := by rw [← Real.exp_add]; congr 2; ring
        have hcexp_c : Continuous fun u : ℝ ↦ C * Real.exp ((n + 1 : ℝ) * u) := by fun_prop
        have hmono := intervalIntegral.integral_mono_on (μ := volume) hst
          (hG'_cont.norm.intervalIntegrable s t) (hcexp_c.intervalIntegrable s t) hbd_u
        have hint : ∫ u in s..t, C * Real.exp ((n + 1 : ℝ) * u) =
            (C / (n + 1 : ℝ)) * (Real.exp ((n + 1 : ℝ) * t) - Real.exp ((n + 1 : ℝ) * s)) := by
          have hd : ∀ u ∈ uIcc s t, HasDerivAt
              (fun x : ℝ ↦ (C / (n + 1 : ℝ)) * Real.exp ((n + 1 : ℝ) * x))
              (C * Real.exp ((n + 1 : ℝ) * u)) u := fun u _ ↦ by
            have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
            refine (((hasDerivAt_id u).const_mul (n + 1 : ℝ)).exp.const_mul
              (C / (n + 1 : ℝ))).congr_deriv ?_
            simp only [id_eq, mul_one]; field_simp [hn1]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcexp_c.intervalIntegrable s t)]
          ring
        rw [← hftc]; refine (intervalIntegral.norm_integral_le_integral_norm hst).trans
          (hmono.trans (hint.le.trans ?_))
        have hsub : Real.exp ((n + 1 : ℝ) * t) - Real.exp ((n + 1 : ℝ) * s) ≤
            Real.exp ((n + 1 : ℝ) * t) := by linarith [Real.exp_pos ((n + 1 : ℝ) * s)]
        gcongr
    have hG_bd : ‖G t‖ ≤ (C / (n + 1 : ℝ)) * Real.exp ((n + 1 : ℝ) * t) :=
      le_of_tendsto (by simpa using (tendsto_const_nhds.sub hG_lim).norm)
        (eventually_atBot.2 ⟨t, hbd_st⟩)
    have hR : gammaRightFn a b (n + 1) t = Complex.exp (a * t) * G t := by
      dsimp only [G]
      rw [← mul_assoc, ← Complex.exp_add, show a * (t : ℂ) + -a * t = 0 by ring, Complex.exp_zero,
        one_mul]
    rw [hR, norm_mul, norm_cexp_mul_ofReal]
    calc Real.exp (a.re * t) * ‖G t‖
        ≤ Real.exp (a.re * t) * ((C / (n + 1 : ℝ)) * Real.exp ((n + 1 : ℝ) * t)) :=
          mul_le_mul_of_nonneg_left hG_bd (Real.exp_pos _).le
      _ = (C / (n + 1 : ℝ)) * Real.exp ((a.re + (n + 1 : ℕ)) * t) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; push_cast; ring

/-- Exponential decay bound for `gammaRightFn a b n t` as $t \to -\infty$ (`t ≤ 0`) for all
`0 < a.re`, `0 < b.re`, and `n : ℕ`. -/
theorem exists_bound_gammaRightFn_nonpos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (n : ℕ) :
    ∃ C > 0, ∀ t ≤ 0, ‖gammaRightFn a b n t‖ ≤ C * Real.exp ((a.re + n) * t) :=
  exists_bound_gammaRightFn_nonpos_ind n a b ha hb

/-- Uniform boundedness of `gammaBaseFn a b t` on `[0, ∞)` for arbitrary `a, b : ℂ`. -/
theorem exists_bound_gammaBaseFn_nonneg (a b : ℂ) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ‖gammaBaseFn a b t‖ ≤ C := by
  by_cases hb : ∀ n : ℕ, b + n ≠ 0
  · obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      ((Complex.analyticOnNhd_regularizedHGFun_singleton a b).continuousOn.mono
        (subset_univ _)).norm
    refine ⟨‖Complex.Gamma a‖ * max ‖Complex.regularizedHGFun {a} {b} z₀‖ 1 + 1,
      by positivity, fun t ht ↦ ?_⟩
    rw [gammaBaseFn_eq_Gamma_mul_regularizedHGFun a hb t, norm_mul]
    have hmem : -(Real.exp (-t) : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    exact (mul_le_mul_of_nonneg_left ((hz₀ hmem).trans (le_max_left _ 1)) (norm_nonneg _)).trans
      (by linarith)
  · push Not at hb; obtain ⟨n, hn⟩ := hb
    have hGb := (Complex.Gamma_eq_zero_iff b).mpr ⟨n, by linear_combination hn⟩
    exact ⟨1, one_pos, fun t _ ↦ by simp [gammaBaseFn_apply, hGb]⟩

/-- Integrability of `t ↦ exp (-s * t) * exp (-Real.exp (-t))` on `ℝ` for `0 < s.re`. -/
theorem integrable_cexp_neg_mul_cexp_neg_exp {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun t : ℝ ↦ Complex.exp (-s * t) * Complex.exp (-Real.exp (-t))) volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  have hmeas : Continuous fun t : ℝ ↦ Complex.exp (-s * t) * Complex.exp (-Real.exp (-t)) := by
    fun_prop
  refine IntegrableOn.union ?_ ?_
  · let N : ℕ := Nat.ceil (s.re + 1)
    refine ((integrableOn_exp_mul_Iic one_pos 0).const_mul (N.factorial : ℝ)).mono'
      hmeas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    have hcomb := exp_neg_mul_le_mul_rpow_neg (s.re + 1) one_pos
      (Real.one_le_exp (neg_nonneg.mpr ht))
    simp only [inv_one, one_pow, one_mul, neg_one_mul] at hcomb
    rw [show (Real.exp (-t)) ^ (-(s.re + 1)) = Real.exp ((s.re + 1) * t) by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring_nf] at hcomb
    rw [norm_mul, norm_cexp_mul_ofReal (-s), Complex.neg_re, Complex.norm_exp, Complex.neg_re,
      Complex.ofReal_re, one_mul]
    exact (mul_le_mul_of_nonneg_left hcomb (Real.exp_pos _).le).trans_eq
      (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mono'
      hmeas.aestronglyMeasurable.restrict ?_
    filter_upwards with t
    rw [norm_mul, norm_cexp_mul_ofReal (-s), Complex.neg_re, Complex.norm_exp, Complex.neg_re,
      Complex.ofReal_re]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos _).le))

/-- Bilateral Laplace representation of `Complex.Gamma s` on `0 < s.re`. -/
theorem integral_cexp_neg_mul_cexp_neg_exp {s : ℂ} (hs : 0 < s.re) :
    ∫ t : ℝ, Complex.exp (-s * t) * Complex.exp (-Real.exp (-t)) = Complex.Gamma s := by
  have himg : (fun t : ℝ ↦ Real.exp (-t)) '' univ = Ioi 0 := by
    ext x; simp only [mem_image, mem_univ, true_and, mem_Ioi]
    exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ Real.exp_pos _, fun hx ↦ ⟨-Real.log x, by simp [Real.exp_log hx]⟩⟩
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ ↦ ((hasDerivAt_neg t).exp.congr_deriv
      (by ring : Real.exp (-t) * (-1) = -Real.exp (-t))).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ neg_inj.1 (Real.exp_injective h))
    (fun x : ℝ ↦ (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1))
  rw [himg, setIntegral_univ] at hcov
  have heq : (fun t : ℝ ↦ |-Real.exp (-t)| • ((Real.exp (-(Real.exp (-t))) : ℂ) *
      ((Real.exp (-t) : ℝ) : ℂ) ^ (s - 1))) =
      fun t : ℝ ↦ Complex.exp (-s * t) * Complex.exp (-Real.exp (-t)) := by
    ext t; rw [abs_neg, abs_of_pos (Real.exp_pos _), Complex.real_smul]
    have hre : (Real.exp (-t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have hpow : (Real.exp (-t) : ℂ) * (Real.exp (-t) : ℂ) ^ (s - 1) = Complex.exp (-s * t) := by
      nth_rw 1 [← Complex.cpow_one (Real.exp (-t) : ℂ)]
      rw [← Complex.cpow_add _ _ hre, add_sub_cancel, Complex.cpow_def_of_ne_zero hre,
        ← Complex.ofReal_log (Real.exp_pos (-t)).le, Real.log_exp]; congr 1; push_cast; ring
    rw [mul_left_comm, hpow, mul_comm, Complex.ofReal_exp, Complex.ofReal_neg]
  rw [← heq, ← hcov, Complex.Gamma_eq_integral hs]; rfl

/-- Integrability of `t ↦ exp (-s * t) * gammaBaseFn a b t` on `ℝ` for `0 < s.re < a.re`. -/
theorem integrable_cexp_neg_mul_gammaBaseFn {a b s : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hs0 : 0 < s.re) (hsa : s.re < a.re) :
    Integrable (fun t : ℝ ↦ Complex.exp (-s * t) * gammaBaseFn a b t) volume := by
  obtain ⟨_, _, hbd₁⟩ := exists_bound_gammaBaseFn_nonpos ha hb
  obtain ⟨_, _, hbd₂⟩ := exists_bound_gammaBaseFn_nonneg a b
  exact integrable_cexp_neg_mul_of_bounds (continuous_gammaBaseFn a b) hbd₁
    (fun t ht ↦ by simpa using hbd₂ t ht) hs0 hsa

private lemma integral_cexp_neg_mul_gammaBaseFn_base {a b s : ℂ} (ha : 0 < a.re)
    (hab : a.re < b.re) (hs0 : 0 < s.re) (hsa : s.re < a.re) :
    ∫ t : ℝ, Complex.exp (-s * t) * gammaBaseFn a b t = gammaQuotient a b s := by
  have hba : 0 < (b - a).re := sub_pos.mpr hab
  have hGa := re_pos_Gamma_ne_zero ha; have hGb := re_pos_Gamma_ne_zero (ha.trans hab)
  have hGba := re_pos_Gamma_ne_zero hba
  have hGbs := re_pos_Gamma_ne_zero (z := b - s) (by simp; linarith)
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let Φ : ℝ → ℝ → ℂ := fun t u ↦ Complex.exp (-s * t) *
    (Complex.exp (-(Real.exp (-t) : ℂ) * u) * (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (b - a - 1))
  have hμ_prod : (volume : Measure ℝ).prod μ =
      ((volume : Measure ℝ).prod volume).restrict ((univ : Set ℝ) ×ˢ Ioo 0 1) := by
    dsimp [μ]; rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hΦ_meas : AEStronglyMeasurable (Function.uncurry Φ) (volume.prod μ) := by
    rw [hμ_prod]
    refine ContinuousOn.aestronglyMeasurable ?_ (MeasurableSet.univ.prod measurableSet_Ioo)
    exact ContinuousOn.mul (by fun_prop) (ContinuousOn.mul (ContinuousOn.mul (by fun_prop)
      (ContinuousOn.cpow (Continuous.continuousOn (by fun_prop)) continuousOn_const
        fun _ hp ↦ Or.inl (by simp [hp.2.1])))
      (ContinuousOn.cpow (Continuous.continuousOn (by fun_prop)) continuousOn_const
        fun _ hp ↦ Or.inl (by simp [sub_pos.mpr hp.2.2])))
  have hΦ_eq : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, Φ t u =
      ((u : ℂ) ^ (a - s - 1) * (1 - (u : ℂ)) ^ (b - a - 1)) *
        (Complex.exp (-s * ((t - Real.log u : ℝ) : ℂ)) *
          Complex.exp (-Real.exp (-(t - Real.log u)))) := fun u hu t ↦ by
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1.ne'
    have hexp_u : Real.exp (-(t - Real.log u)) = Real.exp (-t) * u := by
      rw [show -(t - Real.log u) = -t + Real.log u by ring, Real.exp_add, Real.exp_log hu.1]
    have hpow_s : (u : ℂ) ^ (-s) = Complex.exp (-s * Real.log u) := by
      rw [Complex.cpow_def_of_ne_zero huC, ← Complex.ofReal_log hu.1.le]; congr 1; ring
    have hexp_s : Complex.exp (-s * t) =
        Complex.exp (-s * Real.log u) * Complex.exp (-s * ((t - Real.log u : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    dsimp only [Φ]; rw [hexp_u, Complex.ofReal_mul, hexp_s, ← hpow_s, neg_mul (Real.exp (-t) : ℂ)]
    calc _ = ((u : ℂ) ^ (-s) * (u : ℂ) ^ (a - 1)) * (1 - (u : ℂ)) ^ (b - a - 1) *
          (Complex.exp (-s * ((t - Real.log u : ℝ) : ℂ)) *
            Complex.exp (-((Real.exp (-t) : ℂ) * (u : ℂ)))) := by ring
      _ = _ := by rw [← Complex.cpow_add _ _ huC, show -s + (a - 1) = a - s - 1 by ring]
  have h_inner_int : ∀ u ∈ Ioo (0 : ℝ) 1, Integrable (fun t : ℝ ↦ Φ t u) volume := fun u hu ↦ by
    rw [show (fun t : ℝ ↦ Φ t u) = _ from funext (hΦ_eq u hu)]
    exact ((integrable_cexp_neg_mul_cexp_neg_exp hs0).comp_sub_right (Real.log u)).const_mul _
  have h_norm_int : Integrable (fun u : ℝ ↦ ∫ t : ℝ, ‖Φ t u‖) μ := by
    let f₀ : ℝ → ℝ := fun v ↦ ‖Complex.exp (-(s.re : ℂ) * v) * Complex.exp (-Real.exp (-v))‖
    have hbeta := ((Complex.betaIntegral_convergent (by simp [hsa] : 0 < (a - s).re)
      hba).1.mono_set Ioo_subset_Ioc_self).norm.const_mul (∫ v : ℝ, f₀ v)
    refine IntegrableOn.congr_fun hbeta (fun u hu ↦ ?_) measurableSet_Ioo
    have hnorm_t : ∀ t : ℝ, ‖Φ t u‖ =
        ‖(u : ℂ) ^ (a - s - 1) * (1 - (u : ℂ)) ^ (b - a - 1)‖ * f₀ (t - Real.log u) := fun t ↦ by
      rw [hΦ_eq u hu t, norm_mul]; congr 1
      simp only [f₀, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    simp_rw [hnorm_t, integral_const_mul, integral_sub_right_eq_self f₀ (Real.log u), mul_comm]
  have hΦ_int : Integrable (Function.uncurry Φ) (volume.prod μ) :=
    (MeasureTheory.integrable_prod_iff' hΦ_meas).mpr
      ⟨ae_restrict_of_forall_mem measurableSet_Ioo h_inner_int, h_norm_int⟩
  have h_lhs : ∫ t : ℝ, Complex.exp (-s * t) * gammaBaseFn a b t =
      (Complex.Gamma (b - a))⁻¹ * ∫ t : ℝ, ∫ u in Ioo (0 : ℝ) 1, Φ t u := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [gammaBaseFn_apply, kummerM_eq_euler_integral_complex ha hab,
      intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    simp_rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    have hconst : (Complex.Gamma a / Complex.Gamma b) * (Complex.Gamma b /
        (Complex.Gamma a * Complex.Gamma (b - a))) = (Complex.Gamma (b - a))⁻¹ := by
      field_simp [hGa, hGb, hGba]
    dsimp only [Φ]; rw [← hconst]; ring
  have h_rhs : ∫ u in Ioo (0 : ℝ) 1, ∫ t : ℝ, Φ t u =
      Complex.betaIntegral (a - s) (b - a) * Complex.Gamma s := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    simp_rw [hΦ_eq u hu]; rw [integral_const_mul, integral_sub_right_eq_self
      (fun v : ℝ ↦ Complex.exp (-s * v) * Complex.exp (-Real.exp (-v))) (Real.log u),
      integral_cexp_neg_mul_cexp_neg_exp hs0]
  have hbg := Complex.Gamma_mul_Gamma_eq_betaIntegral (by simp [hsa] : 0 < (a - s).re) hba
  rw [show a - s + (b - a) = b - s by ring] at hbg
  rw [h_lhs, MeasureTheory.integral_integral_swap hΦ_int, h_rhs,
    eq_div_of_mul_eq hGbs ((mul_comm _ _).trans hbg.symm), gammaQuotient_apply]
  field_simp [hGba, hGbs]

private lemma integral_cexp_neg_mul_gammaBaseFn_aux :
    ∀ k : ℕ, ∀ a b s : ℂ, 0 < a.re → 0 < b.re → a.re < b.re + k →
      0 < s.re → s.re < a.re →
      ∫ t : ℝ, Complex.exp (-s * t) * gammaBaseFn a b t = gammaQuotient a b s
  | 0, _, _, _, ha, _, hab, hs0, hsa =>
    integral_cexp_neg_mul_gammaBaseFn_base ha (by simpa using hab) hs0 hsa
  | k + 1, a, b, s, ha, hb, hab, hs0, hsa => by
    have hb1 : 0 < (b + 1).re := by simp; linarith
    have ha1 : 0 < (a + 1).re := by simp; linarith
    have hb2 : 0 < (b + 2).re := by simp; linarith
    have hs1 : 0 < (s + 1).re := by simp; linarith
    have hsa1 : (s + 1).re < (a + 1).re := by simp; linarith
    have ih1 := integral_cexp_neg_mul_gammaBaseFn_aux k a (b + 1) s ha hb1
      (by simp at hab ⊢; linarith) hs0 hsa
    have ih2 := integral_cexp_neg_mul_gammaBaseFn_aux k (a + 1) (b + 2) (s + 1) ha1 hb2
      (by simp at hab ⊢; linarith) hs1 hsa1
    have heq : (fun t : ℝ ↦ Complex.exp (-s * t) * gammaBaseFn a b t) =
        fun t : ℝ ↦ b * (Complex.exp (-s * t) * gammaBaseFn a (b + 1) t) -
          Complex.exp (-(s + 1) * t) * gammaBaseFn (a + 1) (b + 2) t := by
      ext t; rw [gammaBaseFn_contiguous ha hb t]
      have hexp : Complex.exp (-s * t) * (Real.exp (-t) : ℂ) = Complex.exp (-(s + 1) * t) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [mul_sub, ← mul_assoc (Complex.exp (-s * t)) b, mul_comm (Complex.exp (-s * t)) b,
        mul_assoc b, ← mul_assoc (Complex.exp (-s * t)), hexp]
    rw [heq, integral_sub ((integrable_cexp_neg_mul_gammaBaseFn ha hb1 hs0 hsa).const_mul b)
        (integrable_cexp_neg_mul_gammaBaseFn ha1 hb2 hs1 hsa1), integral_const_mul, ih1, ih2]
    have hsne : s ≠ 0 := fun h ↦ by simp [h] at hs0
    have hinv := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (b - s)
    simp only [gammaQuotient_apply, show b + 1 - s = b - s + 1 by ring,
      show a + 1 - (s + 1) = a - s by ring, show b + 2 - (s + 1) = b - s + 1 by ring,
      Complex.Gamma_add_one s hsne, div_eq_mul_inv]
    calc _ = Complex.Gamma s * Complex.Gamma (a - s) *
          ((b - s) * (Complex.Gamma (b - s + 1))⁻¹) := by ring
      _ = _ := by rw [← hinv]

/-- Central-strip bilateral Laplace integral of `gammaBaseFn a b` for `0 < s.re < a.re`. -/
theorem integral_cexp_neg_mul_gammaBaseFn {a b s : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hs0 : 0 < s.re) (hsa : s.re < a.re) :
    ∫ t : ℝ, Complex.exp (-s * t) * gammaBaseFn a b t = gammaQuotient a b s := by
  let k : ℕ := Nat.ceil (max (a.re - b.re) 0) + 1
  have hk : a.re < b.re + k := by
    have hk' : (Nat.ceil (max (a.re - b.re) 0) : ℝ) + 1 = (k : ℝ) := by push_cast [k]; rfl
    linarith [(le_max_left (a.re - b.re) 0).trans (Nat.le_ceil _)]
  exact integral_cexp_neg_mul_gammaBaseFn_aux k a b s ha hb hk hs0 hsa

/-- Central-strip bilateral Laplace representation of `gammaQuotient a b` on
$\Omega_{0, \mathrm{Re}\,a}$. -/
theorem hasBilateralLaplaceOnStrip_gammaBaseFn {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    BilateralLaplace.HasBilateralLaplaceOnStrip
      (absContPrimitive (gammaBaseFn a b)) 0 (a.re : EReal) (gammaQuotient a b) :=
  hasBilateralLaplaceOnStrip_of_integral (locallyIntegrable_gammaBaseFn a b)
    (fun _ hs0 hsa ↦ integrable_cexp_neg_mul_gammaBaseFn ha hb (by simpa using hs0)
      (EReal.coe_lt_coe_iff.1 hsa))
    (fun _ hs0 hsa ↦ integral_cexp_neg_mul_gammaBaseFn ha hb (by simpa using hs0)
      (EReal.coe_lt_coe_iff.1 hsa))


end Papers.arxiv_2604_04162
