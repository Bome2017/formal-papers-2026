module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Dent, Jared Tanner, "How Controlling
   the Variance can Improve Training Stability of Sparsely Activated DNNs and CNNs",
   arXiv:2602.05779 (v2), https://arxiv.org/abs/2602.05779. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05779.EdgeOfChaos
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Closed-Form Variance Maps, Susceptibility Derivatives, and Doubling Identities

This module formalizes Sections 2.1, 2.3, Appendix B, and Appendix C of Emily Dent and
Jared Tanner, *"How Controlling the Variance can Improve Training Stability of Sparsely Activated
DNNs and CNNs"* (`arXiv:2602.05779v2`) under standard Lean axioms:

1. **Variance map and first derivative (`crelu`)**: `integrable_crelu_sq_mul_gaussianPDFReal`,
   `integral_crelu_sq_mul_gaussianPDFReal`, `varianceMap_crelu_eq`,
   `hasDerivAt_varianceMap_crelu`, `deriv_varianceMap_crelu`,
   `deriv_varianceMap_crelu_eq_intervalIntegral`, and `deriv_varianceMap_crelu_pos`.
2. **Appendix B decomposition and second derivative**: `creluTermA1`–`creluTermA3`,
   `deriv_creluTermA1`–`deriv_creluTermA3`, `deriv_deriv_varianceMap_crelu`, and
   `deriv_deriv_varianceMap_crelu_factored`.
3. **Susceptibility $\chi_1$ and sensitivity (`crelu`)**: `diagJacobianMoment_crelu_eq`,
   `diagJacobianMoment_crelu_pos`, `chiOne_crelu_eq`, `chiOne_crelu_pos`, `deriv_chiOne_crelu`,
   and `deriv_chiOne_crelu_factored`.
4. **$\mathrm{CST}_{\tau,m}$ doubling identities**: `varianceMap_cst_eq`, `deriv_varianceMap_cst`,
   `deriv_deriv_varianceMap_cst`, `diagJacobianMoment_cst_eq`, `chiOne_cst_eq`, and
   `deriv_chiOne_cst`.

## Main declarations

* `Papers.arxiv_2602_05779.varianceMap_crelu_eq`,
  `Papers.arxiv_2602_05779.deriv_varianceMap_crelu`,
  `Papers.arxiv_2602_05779.deriv_varianceMap_crelu_pos`
* `Papers.arxiv_2602_05779.deriv_deriv_varianceMap_crelu`,
  `Papers.arxiv_2602_05779.deriv_deriv_varianceMap_crelu_factored`
* `Papers.arxiv_2602_05779.chiOne_crelu_eq`, `Papers.arxiv_2602_05779.deriv_chiOne_crelu`,
  `Papers.arxiv_2602_05779.deriv_chiOne_crelu_factored`
* `Papers.arxiv_2602_05779.varianceMap_cst_eq`, `Papers.arxiv_2602_05779.deriv_varianceMap_cst`,
  `Papers.arxiv_2602_05779.deriv_deriv_varianceMap_cst`,
  `Papers.arxiv_2602_05779.chiOne_cst_eq`, `Papers.arxiv_2602_05779.deriv_chiOne_cst`

## Source correspondence

* Section 2.1 (`eq:vprime_crelu`, `main.tex:370–374`): `varianceMap_crelu_eq`,
  `deriv_varianceMap_crelu`, `deriv_varianceMap_crelu_pos`,
  `deriv_deriv_varianceMap_crelu_factored`.
* Section 2.3 (`eq:chi_crelu`, `main.tex:450–454`): `diagJacobianMoment_crelu_eq`,
  `chiOne_crelu_eq`, `deriv_chiOne_crelu_factored`.
* Appendix B & C (`appendix_further_deriv_derivations`, `app:var_map_cst`):
  `creluTermA1`–`creluTermA3`, `deriv_deriv_varianceMap_crelu`, `deriv_chiOne_crelu`,
  `varianceMap_cst_eq`, `deriv_varianceMap_cst`, `deriv_deriv_varianceMap_cst`,
  `diagJacobianMoment_cst_eq`, `chiOne_cst_eq`, `deriv_chiOne_cst`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped Topology NNReal

namespace Papers.arxiv_2602_05779

private lemma sqrt_eight_pi_cube {q : ℝ} (hq : 0 < q) :
    √(8 * Real.pi * q ^ 3) = 2 * q * √(2 * Real.pi * q) := by
  rw [show 8 * Real.pi * q ^ 3 = (2 * q) ^ 2 * (2 * Real.pi * q) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

private lemma sqrt_eight_pi_pow_five {q : ℝ} (hq : 0 < q) :
    √(8 * Real.pi * q ^ 5) = q * √(8 * Real.pi * q ^ 3) := by
  rw [show 8 * Real.pi * q ^ 5 = q ^ 2 * (8 * Real.pi * q ^ 3) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq.le]

private lemma div_sqrt_q_div_sqrt_two {q : ℝ} (hq : 0 < q) (c : ℝ) :
    c / √q / √2 = c / √(2 * q) := by
  rw [div_div, ← Real.sqrt_mul hq.le, mul_comm q 2]

private lemma gaussianPDFReal_div_sqrt {q : ℝ} (hq : 0 < q) (c : ℝ) :
    gaussianPDFReal 0 1 (c / √q) = Real.exp (-c ^ 2 / (2 * q)) / √(2 * Real.pi) := by
  rw [gaussianPDFReal_zero_one_apply, div_pow, Real.sq_sqrt hq.le]; congr 2; ring

private lemma integral_Ioi_gaussianPDFReal_zero_one (b : ℝ) :
    (∫ z in Set.Ioi b, gaussianPDFReal 0 1 z) = (1 - TauCeti.Real.erf (b / √2)) / 2 := by
  rw [TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero b,
    NNReal.coe_one, Real.sqrt_one, div_one, zero_sub,
    TauCeti.Probability.cdf_gaussianReal_zero_one, neg_div, TauCeti.Real.erf_neg]; ring

private lemma integral_comp_neg_real {f : ℝ → ℝ} (hf : Integrable f) :
    (∫ z : ℝ, f (-z)) = ∫ z : ℝ, f z := by
  have h1 : (∫ z : ℝ, f (-z)) =
      (∫ z in Set.Iic (0 : ℝ), f (-z)) + (∫ z in Set.Ioi (0 : ℝ), f (-z)) := by
    rw [← compl_Iic]; exact (MeasureTheory.integral_add_compl measurableSet_Iic hf.comp_neg).symm
  have h2 : (∫ z : ℝ, f z) = (∫ z in Set.Iic (0 : ℝ), f z) + (∫ z in Set.Ioi (0 : ℝ), f z) := by
    rw [← compl_Iic]; exact (MeasureTheory.integral_add_compl measurableSet_Iic hf).symm
  rw [h1, h2, integral_comp_neg_Iic, integral_comp_neg_Ioi, neg_zero, add_comm]

private lemma hasDerivAt_const_div_sqrt_two_mul {q : ℝ} (hq : 0 < q) (c : ℝ) :
    HasDerivAt (fun t ↦ c / √(2 * t)) (-c / (2 * q * √(2 * q))) q := by
  have h2q : 2 * q ≠ 0 := by positivity
  have hsqrt_ne : √(2 * q) ≠ 0 := by positivity
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 q := by simpa using (hasDerivAt_id q).const_mul 2
  have hsqrt : HasDerivAt (fun t : ℝ ↦ √(2 * t)) (1 / √(2 * q)) q :=
    ((Real.hasDerivAt_sqrt h2q).scomp q hlin).congr_deriv
      (by rw [smul_eq_mul]; field_simp [hsqrt_ne])
  refine ((hasDerivAt_const q c).div hsqrt hsqrt_ne).congr_deriv ?_
  field_simp [hsqrt_ne]; rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * q)]; ring

private lemma hasDerivAt_erf_const_div_sqrt_two_mul {q : ℝ} (hq : 0 < q) (c : ℝ) :
    HasDerivAt (fun t ↦ TauCeti.Real.erf (c / √(2 * t)))
      (-(c / (q * √(2 * Real.pi * q))) * Real.exp (-c ^ 2 / (2 * q))) q := by
  refine ((TauCeti.Real.hasDerivAt_erf (c / √(2 * q))).scomp q
    (hasDerivAt_const_div_sqrt_two_mul hq c)).congr_deriv ?_
  rw [smul_eq_mul, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * q), ← neg_div]
  have hpi : √Real.pi ≠ 0 := by positivity
  have h2q : √(2 * q) ≠ 0 := by positivity
  rw [show 2 * Real.pi * q = Real.pi * (2 * q) by ring, Real.sqrt_mul Real.pi_pos.le]
  field_simp [hq.ne', hpi, h2q]

private lemma hasDerivAt_neg_sq_div_two_mul {q : ℝ} (hq : 0 < q) (c : ℝ) :
    HasDerivAt (fun t ↦ -c ^ 2 / (2 * t)) (c ^ 2 / (2 * q ^ 2)) q := by
  have h2q : 2 * q ≠ 0 := by positivity
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 q := by simpa using (hasDerivAt_id q).const_mul 2
  exact ((hasDerivAt_const q (-c ^ 2)).div hlin h2q).congr_deriv (by field_simp [hq.ne']; ring)

private lemma hasDerivAt_sqrt_mul_exp {q : ℝ} (hq : 0 < q) (a c : ℝ) :
    HasDerivAt (fun t ↦ (√t * a / √(2 * Real.pi)) * Real.exp (-c ^ 2 / (2 * t)))
      ((a * (q + c ^ 2) / (2 * q * √(2 * Real.pi * q))) * Real.exp (-c ^ 2 / (2 * q))) q := by
  have hpi : √(2 * Real.pi) ≠ 0 := by positivity
  have hsq : √q ≠ 0 := by positivity
  have hsqrt : HasDerivAt (fun t ↦ √t * a / √(2 * Real.pi)) (a / (2 * √q * √(2 * Real.pi))) q :=
    (((Real.hasDerivAt_sqrt hq.ne').mul_const a).div_const √(2 * Real.pi)).congr_deriv
      (by field_simp [hpi, hsq])
  have hexp : HasDerivAt (fun t ↦ Real.exp (-c ^ 2 / (2 * t)))
      (Real.exp (-c ^ 2 / (2 * q)) * (c ^ 2 / (2 * q ^ 2))) q :=
    ((Real.hasDerivAt_exp _).scomp q (hasDerivAt_neg_sq_div_two_mul hq c)).congr_deriv
      (by rw [smul_eq_mul, mul_comm])
  refine (hsqrt.mul hexp).congr_deriv ?_
  rw [show 2 * Real.pi * q = q * (2 * Real.pi) by ring, Real.sqrt_mul hq.le]
  field_simp [hq.ne', hpi, hsq]; rw [Real.sq_sqrt hq.le]; ring

private lemma hasDerivAt_quad_erf_aux {q : ℝ} (hq : 0 < q) (c : ℝ) :
    HasDerivAt
      (fun t ↦ ((t + c ^ 2) / 2) * TauCeti.Real.erf (c / √(2 * t)) +
        (√t * c / √(2 * Real.pi)) * Real.exp (-c ^ 2 / (2 * t)))
      ((1 / 2) * TauCeti.Real.erf (c / √(2 * q))) q := by
  have hpoly : HasDerivAt (fun t ↦ (t + c ^ 2) / 2) (1 / 2) q :=
    (((hasDerivAt_id q).add_const (c ^ 2)).div_const 2).congr_deriv (by ring)
  have hden : q * √(2 * Real.pi * q) ≠ 0 := by positivity
  exact ((hpoly.mul (hasDerivAt_erf_const_div_sqrt_two_mul hq c)).add
    (hasDerivAt_sqrt_mul_exp hq c c)).congr_deriv (by field_simp [hden]; ring)

/-! ### Closed-form Gaussian integral and first derivative for $\mathrm{CReLU}_{\tau,m}$ -/

/-- Integrability of $[\mathrm{CReLU}_{\tau,m}(\sqrt{q}\,z)]^2 \gamma(z)$ for $m \ge 0$. -/
theorem integrable_crelu_sq_mul_gaussianPDFReal {τ m : ℝ} (hm : 0 ≤ m) (q : ℝ) :
    Integrable (fun z ↦ (crelu τ m (√q * z)) ^ 2 * gaussianPDFReal 0 1 z) := by
  have hcont : Continuous (fun z ↦ (crelu τ m (√q * z)) ^ 2 * gaussianPDFReal 0 1 z) :=
    (((continuous_crelu hm).comp (continuous_const.mul continuous_id)).pow 2).mul
      continuous_gaussianPDFReal_zero_one
  refine ((integrable_gaussianPDFReal 0 1).const_mul (m ^ 2)).mono' hcont.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun z ↦ ?_)
  have hg0 : 0 ≤ gaussianPDFReal 0 1 z := gaussianPDFReal_nonneg 0 1 z
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hg0)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (crelu_nonneg hm _) (crelu_le hm _) 2) hg0

/-- Closed-form standard Gaussian integral of $[\mathrm{CReLU}_{\tau,m}(\sqrt{q}\,z)]^2$ ($q > 0$,
$m \ge 0$). -/
theorem integral_crelu_sq_mul_gaussianPDFReal {τ m q : ℝ} (hq : 0 < q) (hm : 0 ≤ m) :
    (∫ z : ℝ, (crelu τ m (√q * z)) ^ 2 * gaussianPDFReal 0 1 z) =
      ((q + τ ^ 2 - m ^ 2) / 2) * TauCeti.Real.erf ((τ + m) / √(2 * q)) -
        ((q + τ ^ 2) / 2) * TauCeti.Real.erf (τ / √(2 * q)) + m ^ 2 / 2 +
        (√q * (τ - m) / √(2 * Real.pi)) * Real.exp (-(τ + m) ^ 2 / (2 * q)) -
        (√q * τ / √(2 * Real.pi)) * Real.exp (-τ ^ 2 / (2 * q)) := by
  have hsq_pos : 0 < √q := Real.sqrt_pos.mpr hq
  set a := τ / √q
  set b := (τ + m) / √q
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hsq_pos.le
  set f : ℝ → ℝ := fun z ↦ (crelu τ m (√q * z)) ^ 2 * gaussianPDFReal 0 1 z
  have hf_int : Integrable f := integrable_crelu_sq_mul_gaussianPDFReal hm q
  have hIic_zero : (∫ z in Set.Iic a, f z) = 0 := by
    have hzero : EqOn f 0 (Set.Iic a) := fun z hz ↦ by
      simp only [f, Pi.zero_apply]
      rw [crelu_of_le hm (by rw [mul_comm, ← le_div_iff₀ hsq_pos]; exact hz)]; ring
    rw [setIntegral_congr_fun measurableSet_Iic hzero]; simp
  have hIoi_eq : (∫ z in Set.Ioi b, f z) =
      m ^ 2 * ((1 - TauCeti.Real.erf ((τ + m) / √(2 * q))) / 2) := by
    have hsat : EqOn f (fun z ↦ m ^ 2 * gaussianPDFReal 0 1 z) (Set.Ioi b) := fun z hz ↦ by
      simp only [f]; rw [crelu_of_gt hm (by rw [mul_comm, ← div_lt_iff₀ hsq_pos]; exact hz)]
    rw [setIntegral_congr_fun measurableSet_Ioi hsat, MeasureTheory.integral_const_mul,
      integral_Ioi_gaussianPDFReal_zero_one, div_sqrt_q_div_sqrt_two hq]
  have hIoc_eq : (∫ z in Set.Ioc a b, f z) =
      ∫ z in a..b, (√q * z - τ) ^ 2 * gaussianPDFReal 0 1 z := by
    have hact : EqOn f (fun z ↦ (√q * z - τ) ^ 2 * gaussianPDFReal 0 1 z) (Set.Ioc a b) :=
      fun z hz ↦ by
        simp only [f]
        rw [crelu_of_mem_Icc (by rw [mul_comm, ← div_le_iff₀ hsq_pos]; exact hz.1.le)
          (by rw [mul_comm, ← le_div_iff₀ hsq_pos]; exact hz.2)]
    rw [setIntegral_congr_fun measurableSet_Ioc hact, ← intervalIntegral.integral_of_le hab]
  set F1 : ℝ → ℝ := fun z ↦
    √q * (2 * τ - √q * z) * gaussianPDFReal 0 1 z + (q + τ ^ 2) * (TauCeti.Real.erf (z / √2) / 2)
  have hF1_deriv : ∀ z : ℝ, HasDerivAt F1 ((√q * z - τ) ^ 2 * gaussianPDFReal 0 1 z) z :=
      fun z ↦ by
    have hsub : HasDerivAt (fun t : ℝ ↦ 2 * τ - √q * t) (-√q) z := by
      simpa using ((hasDerivAt_id z).const_mul √q).const_sub (2 * τ)
    have hlin : HasDerivAt (fun t ↦ √q * (2 * τ - √q * t)) (-q) z :=
      (hsub.const_mul √q).congr_deriv (by linear_combination -(Real.mul_self_sqrt hq.le))
    exact ((hlin.mul (hasDerivAt_gaussianPDFReal_zero_one z)).add
      ((hasDerivAt_erf_div_sqrt_two z).const_mul (q + τ ^ 2))).congr_deriv (by ring)
  have hcont_quad : Continuous (fun z ↦ (√q * z - τ) ^ 2 * gaussianPDFReal 0 1 z) :=
    (by fun_prop : Continuous (fun z : ℝ ↦ (√q * z - τ) ^ 2)).mul
      continuous_gaussianPDFReal_zero_one
  rw [← MeasureTheory.integral_add_compl (s := Set.Iic b) measurableSet_Iic hf_int, compl_Iic,
    ← Iic_union_Ioc_eq_Iic hab, setIntegral_union (Iic_disjoint_Ioc (le_refl a)) measurableSet_Ioc
      hf_int.integrableOn hf_int.integrableOn, hIic_zero, zero_add, hIoc_eq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hF1_deriv z)
      (hcont_quad.intervalIntegrable a b), hIoi_eq]
  simp only [F1, a, b, mul_div_cancel₀ _ hsq_pos.ne', div_sqrt_q_div_sqrt_two hq,
    gaussianPDFReal_div_sqrt hq]; ring

/-- Closed-form evaluation of `varianceMap (crelu τ m) σwSq σbSq q` for $q > 0$ and $m \ge 0$. -/
theorem varianceMap_crelu_eq {τ m q : ℝ} (hq : 0 < q) (hm : 0 ≤ m) (σwSq σbSq : ℝ) :
    varianceMap (crelu τ m) σwSq σbSq q =
      σwSq * (((q + τ ^ 2 - m ^ 2) / 2) * TauCeti.Real.erf ((τ + m) / √(2 * q)) -
        ((q + τ ^ 2) / 2) * TauCeti.Real.erf (τ / √(2 * q)) + m ^ 2 / 2 +
        (√q * (τ - m) / √(2 * Real.pi)) * Real.exp (-(τ + m) ^ 2 / (2 * q)) -
        (√q * τ / √(2 * Real.pi)) * Real.exp (-τ ^ 2 / (2 * q))) + σbSq := by
  rw [varianceMap_apply, integral_crelu_sq_mul_gaussianPDFReal hq hm]

/-- Exact `HasDerivAt` formula for `varianceMap (crelu τ m) σwSq σbSq` at $q > 0$ ($m \ge 0$). -/
theorem hasDerivAt_varianceMap_crelu {τ m q : ℝ} (hq : 0 < q) (hm : 0 ≤ m) (σwSq σbSq : ℝ) :
    HasDerivAt (varianceMap (crelu τ m) σwSq σbSq)
      (σwSq * ((1 / 2) * TauCeti.Real.erf ((τ + m) / √(2 * q)) -
        (1 / 2) * TauCeti.Real.erf (τ / √(2 * q)) -
        (m / √(2 * Real.pi * q)) * Real.exp (-(τ + m) ^ 2 / (2 * q)))) q := by
  set c := τ + m
  have hden : √(2 * Real.pi * q) ≠ 0 := by positivity
  have hH : HasDerivAt
      (fun t ↦ -(m * c) * TauCeti.Real.erf (c / √(2 * t)) +
        (√t * (-2 * m) / √(2 * Real.pi)) * Real.exp (-c ^ 2 / (2 * t)))
      (-(m / √(2 * Real.pi * q)) * Real.exp (-c ^ 2 / (2 * q))) q :=
    (((hasDerivAt_erf_const_div_sqrt_two_mul hq c).const_mul (-(m * c))).add
      (hasDerivAt_sqrt_mul_exp hq (-2 * m) c)).congr_deriv (by field_simp [hq.ne', hden]; ring)
  have hI :=
    (((hasDerivAt_quad_erf_aux hq c).sub (hasDerivAt_quad_erf_aux hq τ)).add hH).add_const
      (m ^ 2 / 2)
  refine (((hI.const_mul σwSq).add_const σbSq).congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hq] with t ht
  rw [varianceMap_crelu_eq ht hm]; simp only [c, Pi.add_apply, Pi.sub_apply]; ring

/-- Closed-form first derivative $V'_{\mathrm{CReLU}_{\tau,m}}(q)$ for $q > 0$ and $m \ge 0$. -/
theorem deriv_varianceMap_crelu {τ m q : ℝ} (hq : 0 < q) (hm : 0 ≤ m) (σwSq σbSq : ℝ) :
    deriv (varianceMap (crelu τ m) σwSq σbSq) q =
      σwSq * ((1 / 2) * TauCeti.Real.erf ((τ + m) / √(2 * q)) -
        (1 / 2) * TauCeti.Real.erf (τ / √(2 * q)) -
        (m / √(2 * Real.pi * q)) * Real.exp (-(τ + m) ^ 2 / (2 * q))) :=
  (hasDerivAt_varianceMap_crelu hq hm σwSq σbSq).deriv

/-- Interval-integral representation of $V'_{\mathrm{CReLU}_{\tau,m}}(q)$ ($q > 0$, $m \ge 0$). -/
theorem deriv_varianceMap_crelu_eq_intervalIntegral {τ m q : ℝ} (hq : 0 < q) (hm : 0 ≤ m)
    (σwSq σbSq : ℝ) :
    deriv (varianceMap (crelu τ m) σwSq σbSq) q =
      σwSq * ∫ z in (τ / √q)..((τ + m) / √q), z * (z - τ / √q) * gaussianPDFReal 0 1 z := by
  set a := τ / √q
  set b := (τ + m) / √q
  set K : ℝ → ℝ := fun z ↦ (a - z) * gaussianPDFReal 0 1 z + TauCeti.Real.erf (z / √2) / 2
  have hK_deriv : ∀ z : ℝ, HasDerivAt K (z * (z - a) * gaussianPDFReal 0 1 z) z := fun z ↦
    ((((hasDerivAt_id z).const_sub a).mul (hasDerivAt_gaussianPDFReal_zero_one z)).add
      (hasDerivAt_erf_div_sqrt_two z)).congr_deriv (by simp only [id]; ring)
  have hcont : Continuous (fun z : ℝ ↦ z * (z - a) * gaussianPDFReal 0 1 z) :=
    (by fun_prop : Continuous (fun z : ℝ ↦ z * (z - a))).mul continuous_gaussianPDFReal_zero_one
  rw [deriv_varianceMap_crelu hq hm, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ ↦ hK_deriv z) (hcont.intervalIntegrable a b)]
  simp only [K, a, b, sub_self, zero_mul, zero_add, div_sqrt_q_div_sqrt_two hq,
    gaussianPDFReal_div_sqrt hq]
  have hsq : √q ≠ 0 := by positivity
  have hpi : √(2 * Real.pi) ≠ 0 := by positivity
  rw [show 2 * Real.pi * q = q * (2 * Real.pi) by ring, Real.sqrt_mul hq.le]
  field_simp [hsq, hpi]; ring

/-- Strict positivity $V'_{\mathrm{CReLU}_{\tau,m}}(q) > 0$ for $\tau \ge 0$ and
$m, q, \sigma_w^2 > 0$. -/
theorem deriv_varianceMap_crelu_pos {τ m q σwSq : ℝ} (hτ : 0 ≤ τ) (hm : 0 < m)
    (hq : 0 < q) (hσw : 0 < σwSq) (σbSq : ℝ) :
    0 < deriv (varianceMap (crelu τ m) σwSq σbSq) q := by
  rw [deriv_varianceMap_crelu_eq_intervalIntegral hq hm.le]
  have hsq_pos : 0 < √q := Real.sqrt_pos.mpr hq
  set a := τ / √q
  set b := (τ + m) / √q
  have ha_nonneg : 0 ≤ a := div_nonneg hτ hsq_pos.le
  have hab : a < b := div_lt_div_of_pos_right (by linarith) hsq_pos
  have hcont : ContinuousOn (fun z : ℝ ↦ z * (z - a) * gaussianPDFReal 0 1 z) (Set.Icc a b) :=
    ((by fun_prop : Continuous (fun z : ℝ ↦ z * (z - a))).mul
      continuous_gaussianPDFReal_zero_one).continuousOn
  refine mul_pos hσw (intervalIntegral.integral_pos hab hcont (fun z hz ↦ ?_)
    ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩)
  · exact mul_nonneg (mul_pos (ha_nonneg.trans_lt hz.1) (sub_pos.mpr hz.1)).le
      (gaussianPDFReal_nonneg 0 1 z)
  · have hg_pos : 0 < gaussianPDFReal 0 1 ((a + b) / 2) := by
      rw [gaussianPDFReal_zero_one_apply]; positivity
    exact mul_pos (mul_pos (by linarith) (by linarith)) hg_pos

/-! ### Appendix B decomposition and second derivative of $V_{\mathrm{CReLU}_{\tau,m}}$ -/

/-- First summand $a_1(q) = \frac{1}{2}\mathrm{erf}\bigl(\frac{\tau+m}{\sqrt{2q}}\bigr)$. -/
def creluTermA1 (τ m q : ℝ) : ℝ := (1 / 2) * TauCeti.Real.erf ((τ + m) / √(2 * q))

/-- Unapplied defining equation for `creluTermA1`. -/
theorem creluTermA1_def (τ m : ℝ) :
    creluTermA1 τ m = fun q ↦ (1 / 2) * TauCeti.Real.erf ((τ + m) / √(2 * q)) := by rfl

/-- Pointwise evaluation formula for `creluTermA1`. -/
@[simp] theorem creluTermA1_apply (τ m q : ℝ) :
    creluTermA1 τ m q = (1 / 2) * TauCeti.Real.erf ((τ + m) / √(2 * q)) := by rfl

/-- Second summand $a_2(q) = -\frac{1}{2}\mathrm{erf}\bigl(\frac{\tau}{\sqrt{2q}}\bigr)$. -/
def creluTermA2 (τ q : ℝ) : ℝ := -(1 / 2) * TauCeti.Real.erf (τ / √(2 * q))

/-- Unapplied defining equation for `creluTermA2`. -/
theorem creluTermA2_def (τ : ℝ) :
    creluTermA2 τ = fun q ↦ -(1 / 2) * TauCeti.Real.erf (τ / √(2 * q)) := by rfl

/-- Pointwise evaluation formula for `creluTermA2`. -/
@[simp] theorem creluTermA2_apply (τ q : ℝ) :
    creluTermA2 τ q = -(1 / 2) * TauCeti.Real.erf (τ / √(2 * q)) := by rfl

/-- Third summand $a_3(q) = -\frac{m}{\sqrt{2\pi q}}\exp\bigl(-\frac{(\tau+m)^2}{2q}\bigr)$. -/
def creluTermA3 (τ m q : ℝ) : ℝ :=
  -(m / √(2 * Real.pi * q)) * Real.exp (-(τ + m) ^ 2 / (2 * q))

/-- Unapplied defining equation for `creluTermA3`. -/
theorem creluTermA3_def (τ m : ℝ) :
    creluTermA3 τ m = fun q ↦ -(m / √(2 * Real.pi * q)) * Real.exp (-(τ + m) ^ 2 / (2 * q)) := by
  rfl

/-- Pointwise evaluation formula for `creluTermA3`. -/
@[simp] theorem creluTermA3_apply (τ m q : ℝ) :
    creluTermA3 τ m q = -(m / √(2 * Real.pi * q)) * Real.exp (-(τ + m) ^ 2 / (2 * q)) := by rfl

/-- Decomposition $V'_{\mathrm{CReLU}_{\tau,m}}(q) = \sigma_w^2 (a_1 + a_2 + a_3)$ ($q > 0$). -/
theorem deriv_varianceMap_crelu_eq_sum_terms {τ m q : ℝ} (hq : 0 < q) (hm : 0 ≤ m)
    (σwSq σbSq : ℝ) :
    deriv (varianceMap (crelu τ m) σwSq σbSq) q =
      σwSq * (creluTermA1 τ m q + creluTermA2 τ q + creluTermA3 τ m q) := by
  rw [deriv_varianceMap_crelu hq hm, creluTermA1_apply, creluTermA2_apply, creluTermA3_apply]
  ring

private lemma hasDerivAt_creluTermA1 {τ m q : ℝ} (hq : 0 < q) :
    HasDerivAt (creluTermA1 τ m)
      (-((τ + m) / √(8 * Real.pi * q ^ 3)) * Real.exp (-(τ + m) ^ 2 / (2 * q))) q := by
  rw [creluTermA1_def]
  have hden : √(2 * Real.pi * q) ≠ 0 := by positivity
  refine ((hasDerivAt_erf_const_div_sqrt_two_mul hq (τ + m)).const_mul (1 / 2)).congr_deriv ?_
  rw [sqrt_eight_pi_cube hq]; field_simp [hq.ne', hden]

/-- Pointwise derivative formula $da_1 / dq$ for $q > 0$. -/
theorem deriv_creluTermA1 {τ m q : ℝ} (hq : 0 < q) :
    deriv (creluTermA1 τ m) q =
      -((τ + m) / √(8 * Real.pi * q ^ 3)) * Real.exp (-(τ + m) ^ 2 / (2 * q)) :=
  (hasDerivAt_creluTermA1 hq).deriv

private lemma hasDerivAt_creluTermA2 {τ q : ℝ} (hq : 0 < q) :
    HasDerivAt (creluTermA2 τ)
      ((τ / √(8 * Real.pi * q ^ 3)) * Real.exp (-τ ^ 2 / (2 * q))) q := by
  rw [creluTermA2_def]
  have hden : √(2 * Real.pi * q) ≠ 0 := by positivity
  refine ((hasDerivAt_erf_const_div_sqrt_two_mul hq τ).const_mul (-(1 / 2))).congr_deriv ?_
  rw [sqrt_eight_pi_cube hq]; field_simp [hq.ne', hden]

/-- Pointwise derivative formula $da_2 / dq$ for $q > 0$. -/
theorem deriv_creluTermA2 {τ q : ℝ} (hq : 0 < q) :
    deriv (creluTermA2 τ) q = (τ / √(8 * Real.pi * q ^ 3)) * Real.exp (-τ ^ 2 / (2 * q)) :=
  (hasDerivAt_creluTermA2 hq).deriv

private lemma hasDerivAt_creluTermA3 {τ m q : ℝ} (hq : 0 < q) :
    HasDerivAt (creluTermA3 τ m)
      ((m / √(8 * Real.pi * q ^ 3)) * (1 - (τ + m) ^ 2 / q) *
        Real.exp (-(τ + m) ^ 2 / (2 * q))) q := by
  rw [creluTermA3_def]
  set c := τ + m
  have hden_ne : √(2 * Real.pi * q) ≠ 0 := by positivity
  have hpi : √Real.pi ≠ 0 := by positivity
  have h2q : √(2 * q) ≠ 0 := by positivity
  have hfn : (fun t : ℝ ↦ -(m / √(2 * Real.pi * t))) = fun t ↦ (-m / √Real.pi) * (1 / √(2 * t)) :=
    funext fun t ↦ by
      rw [show 2 * Real.pi * t = Real.pi * (2 * t) by ring, Real.sqrt_mul Real.pi_pos.le]
      field_simp [hpi]
  have hpref : HasDerivAt (fun t ↦ -(m / √(2 * Real.pi * t)))
      (m / (2 * q * √(2 * Real.pi * q))) q := by
    rw [hfn, show 2 * Real.pi * q = Real.pi * (2 * q) by ring, Real.sqrt_mul Real.pi_pos.le]
    exact ((hasDerivAt_const_div_sqrt_two_mul hq 1).const_mul (-m / √Real.pi)).congr_deriv
      (by field_simp [hq.ne', hpi, h2q])
  have hexp : HasDerivAt (fun t ↦ Real.exp (-c ^ 2 / (2 * t)))
      (Real.exp (-c ^ 2 / (2 * q)) * (c ^ 2 / (2 * q ^ 2))) q :=
    ((Real.hasDerivAt_exp _).scomp q (hasDerivAt_neg_sq_div_two_mul hq c)).congr_deriv
      (by rw [smul_eq_mul, mul_comm])
  refine (hpref.mul hexp).congr_deriv ?_
  rw [sqrt_eight_pi_cube hq]; field_simp [hq.ne', hden_ne]; ring

/-- Pointwise derivative formula $da_3 / dq$ for $q > 0$. -/
theorem deriv_creluTermA3 {τ m q : ℝ} (hq : 0 < q) :
    deriv (creluTermA3 τ m) q =
      (m / √(8 * Real.pi * q ^ 3)) * (1 - (τ + m) ^ 2 / q) *
        Real.exp (-(τ + m) ^ 2 / (2 * q)) :=
  (hasDerivAt_creluTermA3 hq).deriv

/-- Exact unfactored second derivative $V''_{\mathrm{CReLU}_{\tau,m}}(q)$ ($q > 0$, $m \ge 0$). -/
theorem deriv_deriv_varianceMap_crelu {τ m q : ℝ} (hq : 0 < q) (hm : 0 ≤ m) (σwSq σbSq : ℝ) :
    deriv (deriv (varianceMap (crelu τ m) σwSq σbSq)) q =
      (σwSq / √(8 * Real.pi * q ^ 3)) *
        (τ * Real.exp (-τ ^ 2 / (2 * q)) - (τ + m) * Real.exp (-(τ + m) ^ 2 / (2 * q)) +
          m * (1 - (τ + m) ^ 2 / q) * Real.exp (-(τ + m) ^ 2 / (2 * q))) := by
  have hsum := (((hasDerivAt_creluTermA1 (τ := τ) (m := m) hq).add
    (hasDerivAt_creluTermA2 (τ := τ) hq)).add
    (hasDerivAt_creluTermA3 (τ := τ) (m := m) hq)).const_mul σwSq
  have hden : √(8 * Real.pi * q ^ 3) ≠ 0 := by positivity
  refine ((hsum.congr_deriv (by field_simp [hden]; ring)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioi_mem_nhds hq] with t ht
  simp only [Pi.add_apply]; exact deriv_varianceMap_crelu_eq_sum_terms ht hm σwSq σbSq

/-- Factored second derivative $V''_{\mathrm{CReLU}_{\tau,m}}(q)$ ($q > 0$, $m \ge 0$), with inner
exponent $(2m\tau + m^2) / (2q)$. -/
theorem deriv_deriv_varianceMap_crelu_factored {τ m q : ℝ} (hq : 0 < q) (hm : 0 ≤ m)
    (σwSq σbSq : ℝ) :
    deriv (deriv (varianceMap (crelu τ m) σwSq σbSq)) q =
      (σwSq / √(8 * Real.pi * q ^ 5)) * Real.exp (-(τ + m) ^ 2 / (2 * q)) *
        (q * τ * Real.exp ((2 * m * τ + m ^ 2) / (2 * q)) - q * τ - m * (τ + m) ^ 2) := by
  rw [deriv_deriv_varianceMap_crelu hq hm, sqrt_eight_pi_pow_five hq]
  have hexp : Real.exp (-τ ^ 2 / (2 * q)) =
      Real.exp (-(τ + m) ^ 2 / (2 * q)) * Real.exp ((2 * m * τ + m ^ 2) / (2 * q)) := by
    rw [← Real.exp_add]; congr 1; field_simp [hq.ne']; ring
  rw [hexp]
  set E1 := Real.exp (-(τ + m) ^ 2 / (2 * q))
  set E2 := Real.exp ((2 * m * τ + m ^ 2) / (2 * q))
  have hden : √(8 * Real.pi * q ^ 3) ≠ 0 := by positivity
  field_simp [hq.ne', hden]; ring

/-! ### Closed-form susceptibility $\chi_{1,\mathrm{CReLU}_{\tau,m}}$ and its derivative -/

private lemma deriv_crelu_pow_ae_eq_indicator {τ m q : ℝ} {k : ℕ} (hk : 1 ≤ k) (hq : 0 < q)
    (hm : 0 ≤ m) :
    (fun z ↦ (deriv (crelu τ m) (√q * z)) ^ (2 * k) * gaussianPDFReal 0 1 z) =ᵐ[volume]
      (Set.Ioo (τ / √q) ((τ + m) / √q)).indicator (gaussianPDFReal 0 1) := by
  have hsq_pos : 0 < √q := Real.sqrt_pos.mpr hq
  set a := τ / √q
  set b := (τ + m) / √q
  have ha : √q * a = τ := mul_div_cancel₀ _ hsq_pos.ne'
  have hb : √q * b = τ + m := mul_div_cancel₀ _ hsq_pos.ne'
  have h2k : 2 * k ≠ 0 := by omega
  have hnull : volume ({a, b} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
  refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨({a, b} : Set ℝ)ᶜ,
    mem_ae_iff.mpr (by simpa using hnull), fun z hz ↦ ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
  by_cases hmem : z ∈ Set.Ioo a b
  · have h1 : τ < √q * z := by linarith [mul_lt_mul_of_pos_left hmem.1 hsq_pos]
    have h2 : √q * z < τ + m := by linarith [mul_lt_mul_of_pos_left hmem.2 hsq_pos]
    simp [Set.indicator_of_mem hmem, deriv_crelu_of_mem_Ioo h1 h2]
  · rw [Set.indicator_of_notMem hmem]; dsimp only
    rcases lt_or_gt_of_ne hz.1 with hza | hza
    · rw [deriv_crelu_of_lt (by linarith [mul_lt_mul_of_pos_left hza hsq_pos]), zero_pow h2k,
        zero_mul]
    · have hzb : b ≤ z := by by_contra hlt; push Not at hlt; exact hmem ⟨hza, hlt⟩
      have hzb' : b < z := lt_of_le_of_ne hzb (Ne.symm hz.2)
      rw [deriv_crelu_of_gt hm (by linarith [mul_lt_mul_of_pos_left hzb' hsq_pos]), zero_pow h2k,
        zero_mul]

/-- Integrability of `(deriv (crelu τ m) (√q * z)) ^ (2 * k) * gaussianPDFReal 0 1 z`
for $k \ge 1$. -/
theorem integrable_deriv_crelu_pow_mul_gaussianPDFReal {τ m q : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hq : 0 < q) (hm : 0 ≤ m) :
    Integrable (fun z ↦ (deriv (crelu τ m) (√q * z)) ^ (2 * k) * gaussianPDFReal 0 1 z) :=
  ((integrable_gaussianPDFReal 0 1).indicator measurableSet_Ioo).congr
    (deriv_crelu_pow_ae_eq_indicator hk hq hm).symm

/-- Closed-form diagonal Jacobian moments $\mu_k$ of $\mathrm{CReLU}_{\tau,m}$ ($k \ge 1$). -/
theorem diagJacobianMoment_crelu_eq {τ m q : ℝ} {k : ℕ} (hk : 1 ≤ k) (hq : 0 < q) (hm : 0 ≤ m) :
    diagJacobianMoment (crelu τ m) q k =
      (TauCeti.Real.erf ((τ + m) / √(2 * q)) - TauCeti.Real.erf (τ / √(2 * q))) / 2 := by
  have hab : τ / √q ≤ (τ + m) / √q :=
    div_le_div_of_nonneg_right (by linarith) (Real.sqrt_pos.mpr hq).le
  rw [diagJacobianMoment_def, integral_congr_ae (deriv_crelu_pow_ae_eq_indicator hk hq hm),
    integral_indicator measurableSet_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab, intervalIntegral_gaussianPDFReal_zero_one,
    div_sqrt_q_div_sqrt_two hq, div_sqrt_q_div_sqrt_two hq]

/-- Strict positivity of `diagJacobianMoment (crelu τ m) q k` for $k \ge 1$, $q > 0$, $m > 0$. -/
theorem diagJacobianMoment_crelu_pos {τ m q : ℝ} {k : ℕ} (hk : 1 ≤ k) (hq : 0 < q) (hm : 0 < m) :
    0 < diagJacobianMoment (crelu τ m) q k := by
  rw [diagJacobianMoment_crelu_eq hk hq hm.le]
  have h2q : 0 < √(2 * q) := by positivity
  linarith [TauCeti.Real.strictMono_erf (div_lt_div_of_pos_right (by linarith : τ < τ + m) h2q)]

/-- Closed-form susceptibility $\chi_{1,\mathrm{CReLU}_{\tau,m}}(q)$ for $q > 0$ and $m \ge 0$. -/
theorem chiOne_crelu_eq {τ m q : ℝ} (hq : 0 < q) (hm : 0 ≤ m) (σwSq : ℝ) :
    chiOne (crelu τ m) σwSq q =
      (σwSq / 2) * (TauCeti.Real.erf ((τ + m) / √(2 * q)) - TauCeti.Real.erf (τ / √(2 * q))) := by
  rw [chiOne_eq_mul_diagJacobianMoment_one, diagJacobianMoment_crelu_eq le_rfl hq hm]; ring

/-- Strict positivity $\chi_{1,\mathrm{CReLU}_{\tau,m}}(q) > 0$ ($q, m, \sigma_w^2 > 0$). -/
theorem chiOne_crelu_pos {τ m q σwSq : ℝ} (hq : 0 < q) (hm : 0 < m) (hσw : 0 < σwSq) :
    0 < chiOne (crelu τ m) σwSq q := by
  rw [chiOne_eq_mul_diagJacobianMoment_one]
  exact mul_pos hσw (diagJacobianMoment_crelu_pos le_rfl hq hm)

/-- Exact unfactored derivative $\chi'_{1,\mathrm{CReLU}_{\tau,m}}(q)$ for $q > 0$, $m \ge 0$. -/
theorem deriv_chiOne_crelu {τ m q : ℝ} (hq : 0 < q) (hm : 0 ≤ m) (σwSq : ℝ) :
    deriv (chiOne (crelu τ m) σwSq) q =
      (σwSq / √(8 * Real.pi * q ^ 3)) *
        (τ * Real.exp (-τ ^ 2 / (2 * q)) - (τ + m) * Real.exp (-(τ + m) ^ 2 / (2 * q))) := by
  have hsum := ((hasDerivAt_creluTermA1 (τ := τ) (m := m) hq).add
    (hasDerivAt_creluTermA2 (τ := τ) hq)).const_mul σwSq
  have hden : √(8 * Real.pi * q ^ 3) ≠ 0 := by positivity
  refine ((hsum.congr_deriv (by field_simp [hden]; ring)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioi_mem_nhds hq] with t ht
  simp only [Pi.add_apply]; rw [chiOne_crelu_eq ht hm, creluTermA1_apply, creluTermA2_apply]; ring

/-- Factored derivative $\chi'_{1,\mathrm{CReLU}_{\tau,m}}(q)$ ($q > 0$, $m \ge 0$). -/
theorem deriv_chiOne_crelu_factored {τ m q : ℝ} (hq : 0 < q) (hm : 0 ≤ m) (σwSq : ℝ) :
    deriv (chiOne (crelu τ m) σwSq) q =
      (σwSq / √(8 * Real.pi * q ^ 3)) * Real.exp (-(τ + m) ^ 2 / (2 * q)) *
        (τ * Real.exp ((2 * m * τ + m ^ 2) / (2 * q)) - (τ + m)) := by
  rw [deriv_chiOne_crelu hq hm]
  have hexp : Real.exp (-τ ^ 2 / (2 * q)) =
      Real.exp (-(τ + m) ^ 2 / (2 * q)) * Real.exp ((2 * m * τ + m ^ 2) / (2 * q)) := by
    rw [← Real.exp_add]; congr 1; field_simp [hq.ne']; ring
  rw [hexp]; ring

/-! ### Doubling identities for $\mathrm{CST}_{\tau,m}$ -/

/-- For $\tau \ge 0$ and $m \ge 0$, $V_{\mathrm{CST}_{\tau,m}}(q) =
2 V_{\mathrm{CReLU}_{\tau,m}}(q) - \sigma_b^2$. -/
theorem varianceMap_cst_eq {τ m : ℝ} (hτ : 0 ≤ τ) (hm : 0 ≤ m) (σwSq σbSq q : ℝ) :
    varianceMap (cst τ m) σwSq σbSq q = 2 * varianceMap (crelu τ m) σwSq σbSq q - σbSq := by
  rw [varianceMap_apply, varianceMap_apply]
  set g : ℝ → ℝ := fun z ↦ (crelu τ m (√q * z)) ^ 2 * gaussianPDFReal 0 1 z
  have hg_int : Integrable g := integrable_crelu_sq_mul_gaussianPDFReal hm q
  have hdecomp : (fun z ↦ (cst τ m (√q * z)) ^ 2 * gaussianPDFReal 0 1 z) =
      fun z ↦ g z + g (-z) := by
    ext z; simp only [g]
    rw [cst_sq_eq_crelu_sq_add_crelu_neg_sq hτ hm, ← mul_neg, gaussianPDFReal_zero_one_neg]; ring
  rw [hdecomp, MeasureTheory.integral_add hg_int hg_int.comp_neg, integral_comp_neg_real hg_int]
  ring

/-- First-derivative doubling identity $V'_{\mathrm{CST}_{\tau,m}}(q) =
2 V'_{\mathrm{CReLU}_{\tau,m}}(q)$ ($\tau, m \ge 0$). -/
theorem deriv_varianceMap_cst {τ m : ℝ} (hτ : 0 ≤ τ) (hm : 0 ≤ m) (σwSq σbSq q : ℝ) :
    deriv (varianceMap (cst τ m) σwSq σbSq) q =
      2 * deriv (varianceMap (crelu τ m) σwSq σbSq) q := by
  rw [funext (varianceMap_cst_eq hτ hm σwSq σbSq), deriv_sub_const, deriv_const_mul_field]

/-- Second-derivative doubling identity $V''_{\mathrm{CST}_{\tau,m}}(q) =
2 V''_{\mathrm{CReLU}_{\tau,m}}(q)$ ($\tau, m \ge 0$). -/
theorem deriv_deriv_varianceMap_cst {τ m : ℝ} (hτ : 0 ≤ τ) (hm : 0 ≤ m) (σwSq σbSq q : ℝ) :
    deriv (deriv (varianceMap (cst τ m) σwSq σbSq)) q =
      2 * deriv (deriv (varianceMap (crelu τ m) σwSq σbSq)) q := by
  rw [funext (deriv_varianceMap_cst hτ hm σwSq σbSq), deriv_const_mul_field]

private lemma deriv_cst_pow_ae_eq_indicator {τ m q : ℝ} {k : ℕ} (hk : 1 ≤ k) (hτ : 0 ≤ τ)
    (hm : 0 ≤ m) (hq : 0 < q) :
    (fun z ↦ (deriv (cst τ m) (√q * z)) ^ (2 * k) * gaussianPDFReal 0 1 z) =ᵐ[volume]
      (Set.Ioo (-((τ + m) / √q)) (-(τ / √q)) ∪
        Set.Ioo (τ / √q) ((τ + m) / √q)).indicator (gaussianPDFReal 0 1) := by
  have hsq_pos : 0 < √q := Real.sqrt_pos.mpr hq
  set a := τ / √q
  set b := (τ + m) / √q
  have ha : √q * a = τ := mul_div_cancel₀ _ hsq_pos.ne'
  have hb : √q * b = τ + m := mul_div_cancel₀ _ hsq_pos.ne'
  have h2k : 2 * k ≠ 0 := by omega
  have hnull : volume ({-b, -a, a, b} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
  refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨({-b, -a, a, b} : Set ℝ)ᶜ,
    mem_ae_iff.mpr (by simpa using hnull), fun z hz ↦ ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
  rcases hz with ⟨hz_nb, hz_na, hz_a, hz_b⟩
  by_cases hmem : z ∈ Set.Ioo (-b) (-a) ∪ Set.Ioo a b
  · rw [Set.indicator_of_mem hmem]; dsimp only
    rcases hmem with hneg | hpos
    · rw [deriv_cst_of_mem_Ioo_neg (m := m) (x := √q * z) hτ
        (by linarith [mul_lt_mul_of_pos_left hneg.1 hsq_pos])
        (by linarith [mul_lt_mul_of_pos_left hneg.2 hsq_pos]), one_pow, one_mul]
    · rw [deriv_cst_of_mem_Ioo_pos (m := m) (x := √q * z) hτ
        (by linarith [mul_lt_mul_of_pos_left hpos.1 hsq_pos])
        (by linarith [mul_lt_mul_of_pos_left hpos.2 hsq_pos]), one_pow, one_mul]
  · rw [Set.indicator_of_notMem hmem]; dsimp only
    simp only [Set.mem_union, not_or] at hmem
    rcases lt_or_gt_of_ne hz_nb with hlt_nb | hgt_nb
    · rw [deriv_cst_of_abs_gt (x := √q * z) hτ hm (lt_abs.mpr (Or.inr
        (by linarith [mul_lt_mul_of_pos_left hlt_nb hsq_pos]))), zero_pow h2k, zero_mul]
    · have hgt_na : -a < z := lt_of_le_of_ne
        (by by_contra hlt; push Not at hlt; exact hmem.1 ⟨hgt_nb, hlt⟩) (Ne.symm hz_na)
      rcases lt_or_gt_of_ne hz_a with hlt_a | hgt_a
      · rw [deriv_cst_of_abs_lt (m := m) (x := √q * z)
          (abs_lt.mpr ⟨by linarith [mul_lt_mul_of_pos_left hgt_na hsq_pos],
            by linarith [mul_lt_mul_of_pos_left hlt_a hsq_pos]⟩), zero_pow h2k, zero_mul]
      · have hgt_b : b < z := lt_of_le_of_ne
          (by by_contra hlt; push Not at hlt; exact hmem.2 ⟨hgt_a, hlt⟩) (Ne.symm hz_b)
        rw [deriv_cst_of_abs_gt (x := √q * z) hτ hm (lt_abs.mpr (Or.inl
          (by linarith [mul_lt_mul_of_pos_left hgt_b hsq_pos]))), zero_pow h2k, zero_mul]

/-- Doubling identity for the diagonal Jacobian moments of $\mathrm{CST}_{\tau,m}$ ($k \ge 1$,
$\tau, m \ge 0$, $q > 0$). -/
theorem diagJacobianMoment_cst_eq {τ m q : ℝ} {k : ℕ} (hk : 1 ≤ k) (hτ : 0 ≤ τ) (hm : 0 ≤ m)
    (hq : 0 < q) :
    diagJacobianMoment (cst τ m) q k = 2 * diagJacobianMoment (crelu τ m) q k := by
  have hsq_pos : 0 < √q := Real.sqrt_pos.mpr hq
  set a := τ / √q
  set b := (τ + m) / √q
  have ha_nonneg : 0 ≤ a := div_nonneg hτ hsq_pos.le
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hsq_pos.le
  have hdisj : Disjoint (Set.Ioo (-b) (-a)) (Set.Ioo a b) :=
    Set.disjoint_left.mpr (fun z hz1 hz2 ↦ by linarith [hz1.2, hz2.1])
  rw [diagJacobianMoment_def, integral_congr_ae (deriv_cst_pow_ae_eq_indicator hk hτ hm hq),
    integral_indicator (measurableSet_Ioo.union measurableSet_Ioo),
    setIntegral_union hdisj measurableSet_Ioo (integrable_gaussianPDFReal 0 1).integrableOn
      (integrable_gaussianPDFReal 0 1).integrableOn,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -b ≤ -a),
    ← intervalIntegral.integral_of_le hab,
    intervalIntegral_gaussianPDFReal_zero_one, intervalIntegral_gaussianPDFReal_zero_one, neg_div,
    neg_div, TauCeti.Real.erf_neg, TauCeti.Real.erf_neg, div_sqrt_q_div_sqrt_two hq,
    div_sqrt_q_div_sqrt_two hq, diagJacobianMoment_crelu_eq hk hq hm]; ring

/-- Susceptibility doubling identity $\chi_{1,\mathrm{CST}_{\tau,m}}(q) =
2 \chi_{1,\mathrm{CReLU}_{\tau,m}}(q)$ ($\tau, m \ge 0$, $q > 0$). -/
theorem chiOne_cst_eq {τ m q : ℝ} (hτ : 0 ≤ τ) (hm : 0 ≤ m) (hq : 0 < q) (σwSq : ℝ) :
    chiOne (cst τ m) σwSq q = 2 * chiOne (crelu τ m) σwSq q := by
  rw [chiOne_eq_mul_diagJacobianMoment_one, chiOne_eq_mul_diagJacobianMoment_one,
    diagJacobianMoment_cst_eq le_rfl hτ hm hq]; ring

/-- Susceptibility-derivative doubling identity $\chi'_{1,\mathrm{CST}_{\tau,m}}(q) =
2 \chi'_{1,\mathrm{CReLU}_{\tau,m}}(q)$ ($\tau, m \ge 0$, $q > 0$). -/
theorem deriv_chiOne_cst {τ m q : ℝ} (hτ : 0 ≤ τ) (hm : 0 ≤ m) (hq : 0 < q) (σwSq : ℝ) :
    deriv (chiOne (cst τ m) σwSq) q = 2 * deriv (chiOne (crelu τ m) σwSq) q := by
  have hev : chiOne (cst τ m) σwSq =ᶠ[𝓝 q] fun t ↦ 2 * chiOne (crelu τ m) σwSq t := by
    filter_upwards [Ioi_mem_nhds hq] with t ht; exact chiOne_cst_eq hτ hm ht σwSq
  rw [hev.deriv_eq, deriv_const_mul_field]

end Papers.arxiv_2602_05779

end

end
