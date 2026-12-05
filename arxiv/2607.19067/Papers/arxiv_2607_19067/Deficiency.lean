module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kejun Liu, "Metric completion of the
   Bender--Brody--Müller Hamiltonian: dilation spectrum and missing eigenstates",
   arXiv:2607.19067 (v1), https://arxiv.org/abs/2607.19067. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.SelfAdjointExtensions
public import Papers.arxiv_2607_19067.DeficiencyCriterion

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Deficiency Indices `(∞, ∞)` and Non-Uniqueness of Completed Realizations

This module constructs linearly independent infinite families in `ker(T† - i)` and `ker(T† + i)`
for `T = D̄|_{Δ 𝓓₀}`, proves that `T` and `formalBbmCoreOp` have deficiency indices `(∞, ∞)`,
and deduces infinitely many distinct self-adjoint realizations of the formal Bender--Brody--Müller
core in `H̃_{η₀}` (`arXiv:2607.19067v1`).

## Main declarations

* `Papers.«arxiv-2607.19067».deficiencyPlusFun`, `Papers.«arxiv-2607.19067».deficiencyPlusMode`,
  `Papers.«arxiv-2607.19067».deficiencyMinusFun`, `Papers.«arxiv-2607.19067».deficiencyMinusMode`:
  explicit `L²(ℝ₊)` deficiency families indexed by `ℤ \ {0}`.
* `Papers.«arxiv-2607.19067».aleph0_le_deficiencyIndices_transportedMinimalOp`,
  `Papers.«arxiv-2607.19067».aleph0_le_deficiencyIndices_formalBbmCoreOp`,
  `Papers.«arxiv-2607.19067».infinite_selfAdjointRealizations_formalBbmCoreOp`: deficiency indices
  `(∞, ∞)` and infinitely many self-adjoint realizations in `H̃_{η₀}`.

## Source correspondence

* Theorem S11 (`supp.tex` `thm:S-deficiency`; `main.tex` L236): `deficiencyPlusFun`,
  `deficiencyPlusMode`, `linearIndependent_deficiencyPlusMode`, `deficiencyMinusFun`,
  `tendsto_neg_intervalIntegral_deficiencyMinusFun`, `deficiencyMinusMode`,
  `linearIndependent_deficiencyMinusMode`, `aleph0_le_deficiencyIndices_transportedMinimalOp`,
  `aleph0_le_deficiencyIndices_formalBbmCoreOp`.
* Corollary S12 (`supp.tex` `cor:S-nonunique`; `main.tex` L236, L251):
  `infinite_selfAdjointExtensions_transportedMinimalOp`,
  `infinite_selfAdjointRealizations_formalBbmCoreOp`,
  `freeBbmRealization_mem_selfAdjointRealizations`,
  `not_hasUniqueSelfAdjointExtension_formalBbmCoreOp`,
  `not_isEssentiallySelfAdjoint_formalBbmCoreOp`.
-/

public section
noncomputable section
namespace Papers.arxiv_2607_19067

open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace Distributions ENNReal Topology ContDiff LinearPMap

/-! ### 1. Plus and minus deficiency families and indices `(∞, ∞)` -/

private theorem continuous_cexp_mul_ofReal (w : ℂ) :
    Continuous (fun x : ℝ ↦ Complex.exp (w * (x : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
private theorem norm_cexp_two_pi_I_int_mul (k : ℤ) (t : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t : ℂ) =
    ((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Fourier orthogonality integral on `[0, 1]` for integer harmonic modes `e^{2π i k x}`. -/
theorem integral_zero_one_exp_two_pi_I_int_mul (k : ℤ) :
    (∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) =
      if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp
  · let w : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hw : w ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.2 hk)
    let F : ℝ → ℂ := fun x ↦ Complex.exp (w * (x : ℂ)) / w
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Complex.exp (w * (x : ℂ))) x :=
      fun x _ ↦ (((hasDerivAt_id x).ofReal_comp.const_mul w).cexp.div_const w).congr_deriv
        (by simp [hw])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_cexp_mul_ofReal w).intervalIntegrable 0 1)]
    have hexp1 : Complex.exp w = 1 := by
      rw [show w = (k : ℂ) * (2 * Real.pi * Complex.I) by dsimp [w]; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [F, hexp1]

private theorem coeFn_sum_smul_toLp {ι : Type*} (f : ι → ℝ → ℂ)
    (hf_lp : ∀ i, MemLp (f i) 2 halfLineMeasure) (c : ι → ℂ) (F : Finset ι) :
    (∑ i ∈ F, c i • (hf_lp i).toLp (f i) : HalfLineL2) =ᵐ[halfLineMeasure]
      fun x : ℝ ↦ ∑ i ∈ F, c i * f i x := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact (Lp.coeFn_zero ℂ 2 halfLineMeasure).trans (Eventually.of_forall fun _ ↦ by simp)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • (hf_lp a).toLp (f a))
      (∑ i ∈ s, c i • (hf_lp i).toLp (f i)), Lp.coeFn_smul (c a) ((hf_lp a).toLp (f a)),
      MemLp.coeFn_toLp (hf_lp a), ih] with x hadd hsm hto hs
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, hto, hs, Finset.sum_insert ha, smul_eq_mul]
private theorem continuous_finset_sum_fun {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ)
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun x : ℝ ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun x : ℝ ↦ ∑ i ∈ (∅ : Finset ι), g i x) = fun _ ↦ 0 by ext; simp]
    exact continuous_const
  | @insert a t ha ih =>
    rw [show (fun x : ℝ ↦ ∑ i ∈ insert a t, g i x) =
      fun x ↦ g a x + ∑ i ∈ t, g i x by ext x; exact Finset.sum_insert ha]
    exact Continuous.add (hg a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
private theorem eqOn_zero_of_sum_toLp_eq_zero {ι : Type*} {f : ι → ℝ → ℂ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Set.Ioi (0 : ℝ)))
    (hf_lp : ∀ i, MemLp (f i) 2 halfLineMeasure) {F : Finset ι} {c : ι → ℂ}
    (hsum : ∑ i ∈ F, c i • (hf_lp i).toLp (f i) = 0) :
    EqOn (fun x : ℝ ↦ ∑ i ∈ F, c i * f i x) 0 (Set.Ioi (0 : ℝ)) := by
  have hae0 : (fun x : ℝ ↦ ∑ i ∈ F, c i * f i x) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] 0 := by
    rw [← halfLineMeasure_def]
    exact (coeFn_sum_smul_toLp f hf_lp c F).symm.trans (hsum ▸ Lp.coeFn_zero ℂ 2 halfLineMeasure)
  have hcont : ContinuousOn (fun x : ℝ ↦ ∑ i ∈ F, c i * f i x) (Set.Ioi (0 : ℝ)) := by
    clear hsum hae0; classical
    induction F using Finset.induction_on with
    | empty =>
      rw [show (fun x : ℝ ↦ ∑ i ∈ (∅ : Finset ι), c i * f i x) = fun _ ↦ 0 by ext; simp]
      exact continuousOn_const
    | @insert a s ha ih =>
      rw [show (fun x : ℝ ↦ ∑ i ∈ insert a s, c i * f i x) =
        fun x ↦ c a * f a x + ∑ i ∈ s, c i * f i x by ext x; exact Finset.sum_insert ha]
      exact ContinuousOn.add (ContinuousOn.mul continuousOn_const (hf_cont a)) ih
  exact Measure.eqOn_open_of_ae_eq hae0 isOpen_Ioi hcont continuousOn_const
private theorem intervalIntegral_zero_one_finset_sum {ι : Type*} (F : Finset ι) (g : ι → ℝ → ℂ)
    (hg : ∀ i ∈ F, Continuous (g i)) :
    (∫ x in (0 : ℝ)..1, ∑ i ∈ F, g i x) = ∑ i ∈ F, ∫ x in (0 : ℝ)..1, g i x := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hgs := continuous_finset_sum_fun s g fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [intervalIntegral.integral_add ((hg a (Finset.mem_insert_self a s)).intervalIntegrable 0 1)
      (hgs.intervalIntegrable 0 1), ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]
private theorem coeff_eq_zero_of_sum_exp_eq_const {F : Finset {n : ℤ // n ≠ 0}}
    {d : {n : ℤ // n ≠ 0} → ℂ} {d₀ : ℂ} (h : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      d₀ + ∑ n ∈ F, d n * Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (x : ℂ)) = 0)
    {m : {n : ℤ // n ≠ 0}} (hm : m ∈ F) : d m = 0 := by
  let E : ℤ → ℝ → ℂ := fun k x ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))
  have hE_cont (k : ℤ) : Continuous (E k) := continuous_cexp_mul_ofReal _
  have hint0 : (∫ x in (0 : ℝ)..1, (d₀ + ∑ n ∈ F, d n * E n.1 x) * E (-m.1) x) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [h x hx, zero_mul]
  have hconst : (∫ x in (0 : ℝ)..1, d₀ * E (-m.1) x) = 0 := by
    rw [intervalIntegral.integral_const_mul]; dsimp only [E]
    rw [integral_zero_one_exp_two_pi_I_int_mul (-m.1)]; simp [neg_ne_zero.2 m.2]
  have h1 : (fun x : ℝ ↦ (d₀ + ∑ n ∈ F, d n * E n.1 x) * E (-m.1) x) =
      fun x : ℝ ↦ d₀ * E (-m.1) x + ∑ n ∈ F, d n * E (n.1 - m.1) x := by
    ext x; rw [add_mul, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [E]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hc1 := ((hE_cont (-m.1)).const_mul d₀).intervalIntegrable (μ := volume) 0 1
  have hc2 := (continuous_finset_sum_fun F (fun n x ↦ d n * E (n.1 - m.1) x) fun n _ ↦
    (hE_cont (n.1 - m.1)).const_mul (d n)).intervalIntegrable (μ := volume) 0 1
  rw [h1, intervalIntegral.integral_add hc1 hc2, hconst, zero_add,
    intervalIntegral_zero_one_finset_sum F (fun n x ↦ d n * E (n.1 - m.1) x)
      (fun n _ ↦ (hE_cont (n.1 - m.1)).const_mul (d n))] at hint0
  have hterm : ∀ n ∈ F, (∫ x in (0 : ℝ)..1, d n * E (n.1 - m.1) x) =
      if n = m then d m else 0 := fun n _ ↦ by
    rw [intervalIntegral.integral_const_mul]; dsimp only [E]
    rw [integral_zero_one_exp_two_pi_I_int_mul (n.1 - m.1)]
    by_cases hnm : n = m
    · subst hnm; simp
    · simp [hnm, sub_ne_zero.2 (Subtype.coe_ne_coe.2 hnm)]
  rw [Finset.sum_congr rfl hterm] at hint0; simpa [hm] using hint0

/-- Plus-deficiency mode profile `g_n(x) = (1 - e^{2π i n x}) / x` (`n ∈ ℤ \ {0}`). -/
def deficiencyPlusFun (n : {n : ℤ // n ≠ 0}) (x : ℝ) : ℂ :=
  (1 - Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (x : ℂ))) / (x : ℂ)
/-- Explicit formula for `deficiencyPlusFun`. -/
theorem deficiencyPlusFun_def (n : {n : ℤ // n ≠ 0}) (x : ℝ) : deficiencyPlusFun n x =
    (1 - Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (x : ℂ))) / (x : ℂ) := (rfl)
/-- Pointwise evaluation of `deficiencyPlusFun`. -/
@[simp] theorem deficiencyPlusFun_apply (n : {n : ℤ // n ≠ 0}) (x : ℝ) : deficiencyPlusFun n x =
    (1 - Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (x : ℂ))) / (x : ℂ) := (rfl)

private theorem hasDerivAt_deficiencyPlusFun (n : {n : ℤ // n ≠ 0}) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deficiencyPlusFun n)
      ((-(Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (x : ℂ)) *
          (2 * Real.pi * Complex.I * (n.1 : ℂ))) * (x : ℂ) -
        (1 - Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (x : ℂ)))) / (x : ℂ) ^ 2) x := by
  let w : ℂ := 2 * Real.pi * Complex.I * (n.1 : ℂ)
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  have hd_num : HasDerivAt (fun y : ℝ ↦ 1 - Complex.exp (w * (y : ℂ)))
      (-(Complex.exp (w * (x : ℂ)) * w)) x :=
    ((hasDerivAt_const x (1 : ℂ)).sub
      (((hasDerivAt_id x).ofReal_comp.const_mul w).cexp)).congr_deriv (by simp)
  exact (hd_num.div (by simpa using (hasDerivAt_id x).ofReal_comp) hx0).congr_deriv
    (by dsimp only [w]; ring)

/-- `deficiencyPlusFun n` is `C¹` on `(0, ∞)`. -/
theorem contDiffOn_deficiencyPlusFun (n : {n : ℤ // n ≠ 0}) :
    ContDiffOn ℝ 1 (deficiencyPlusFun n) (Set.Ioi (0 : ℝ)) := by
  change ContDiffOn ℝ ((0 : ℕ) + 1) (deficiencyPlusFun n) (Set.Ioi (0 : ℝ))
  rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ioi (0 : ℝ))]
  refine ⟨fun x hx ↦ (hasDerivAt_deficiencyPlusFun n hx).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  have he := continuous_cexp_mul_ofReal (2 * Real.pi * Complex.I * (n.1 : ℂ))
  have hcont : ContinuousOn (fun x : ℝ ↦
      (-(Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (x : ℂ)) *
          (2 * Real.pi * Complex.I * (n.1 : ℂ))) * (x : ℂ) -
        (1 - Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (x : ℂ)))) / (x : ℂ) ^ 2)
      (Set.Ioi (0 : ℝ)) :=
    ((((he.mul continuous_const).neg.mul Complex.continuous_ofReal).sub
      (continuous_const.sub he)).continuousOn).div (Complex.continuous_ofReal.pow 2).continuousOn
      fun x (hx : 0 < x) ↦ pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hx.ne')
  refine (contDiffOn_zero.2 hcont).congr fun x hx ↦ ?_
  rw [derivWithin_of_isOpen isOpen_Ioi hx, (hasDerivAt_deficiencyPlusFun n hx).deriv]

/-- Differential identity `(D - i) g_n(x) = -4 π n e^{2π i n x}` on `(0, ∞)`. -/
theorem dilationDiffFun_sub_I_deficiencyPlusFun (n : {n : ℤ // n ≠ 0}) {x : ℝ} (hx : 0 < x) :
    dilationDiffFun (deficiencyPlusFun n) x - Complex.I * deficiencyPlusFun n x =
      -4 * (Real.pi : ℂ) * (n.1 : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (x : ℂ)) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  rw [dilationDiffFun_apply, (hasDerivAt_deficiencyPlusFun n hx).deriv, deficiencyPlusFun_apply]
  generalize Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) * (x : ℂ)) = E
  field_simp [hx0]; ring_nf; rw [Complex.I_sq]; ring

private theorem norm_one_sub_exp_mul_I_le (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ |θ| := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) θ,
      HasDerivAt (fun s : ℝ ↦ (1 : ℂ) - Complex.exp ((s : ℂ) * Complex.I))
        (-Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := fun t _ ↦
    ((hasDerivAt_const t (1 : ℂ)).sub
      (((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp)).congr_deriv (by simp)
  have hcont : Continuous (fun t : ℝ ↦ -Complex.exp ((t : ℂ) * Complex.I) * Complex.I) :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).neg.mul
      continuous_const
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable 0 θ)
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_self, sub_zero] at hint
  rw [← hint]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun t _ ↦ ?_).trans
    (by simp)
  rw [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I]

/-- `deficiencyPlusFun n` belongs to `L²(ℝ₊)`. -/
theorem memLp_deficiencyPlusFun (n : {n : ℤ // n ≠ 0}) :
    MemLp (deficiencyPlusFun n) 2 halfLineMeasure := by
  have hcont := (contDiffOn_deficiencyPlusFun n).continuousOn
  have hmeas : AEStronglyMeasurable (deficiencyPlusFun n) halfLineMeasure :=
    halfLineMeasure_def ▸ hcont.aestronglyMeasurable measurableSet_Ioi
  rw [memLp_two_iff_integrable_sq_norm hmeas, halfLineMeasure_def,
    ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]; refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := (2 * Real.pi * |(n.1 : ℝ)|) ^ 2) (hs := by simp)).mono'
      (((continuous_norm.comp_continuousOn
        (hcont.mono Set.Ioc_subset_Ioi_self)).pow 2).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x (hx : x ∈ Set.Ioc (0 : ℝ) 1)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hb : ‖deficiencyPlusFun n x‖ ≤ 2 * Real.pi * |(n.1 : ℝ)| := by
      rw [deficiencyPlusFun_apply, norm_div, Complex.norm_real, Real.norm_of_nonneg hx.1.le,
        show 2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) * (x : ℂ) =
          ((2 * Real.pi * (n.1 : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        div_le_iff₀ hx.1]
      exact (norm_one_sub_exp_mul_I_le _).trans (by
        rw [abs_mul, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos), abs_of_pos hx.1])
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  · refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
      4).mono' (((continuous_norm.comp_continuousOn
        (hcont.mono (Set.Ioi_subset_Ioi zero_le_one))).pow 2).aestronglyMeasurable
          measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hx0 : 0 < x := lt_trans zero_lt_one hx; rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hb : ‖deficiencyPlusFun n x‖ ≤ 2 / x := by
      rw [deficiencyPlusFun_apply, norm_div, Complex.norm_real, Real.norm_of_nonneg hx0.le]
      exact div_le_div_of_nonneg_right
        ((norm_sub_le _ _).trans (by rw [norm_one, norm_cexp_two_pi_I_int_mul]; norm_num)) hx0.le
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq
      (by rw [div_pow, Real.rpow_neg hx0.le, Real.rpow_two]; ring)

/-- `L²(ℝ₊)` class of the plus-deficiency mode `g_n(x) = (1 - e^{2π i n x}) / x`. -/
def deficiencyPlusMode (n : {n : ℤ // n ≠ 0}) : HalfLineL2 :=
  (memLp_deficiencyPlusFun n).toLp (deficiencyPlusFun n)
/-- Explicit formula for `deficiencyPlusMode`. -/
theorem deficiencyPlusMode_def (n : {n : ℤ // n ≠ 0}) :
    deficiencyPlusMode n = (memLp_deficiencyPlusFun n).toLp (deficiencyPlusFun n) := (rfl)
/-- Every `deficiencyPlusMode n` (`n ≠ 0`) lies in `ker(T† - i)`. -/
theorem deficiencyPlusMode_mem_deficiencyPlus (n : {n : ℤ // n ≠ 0}) :
    deficiencyPlusMode n ∈ transportedMinimalOp.deficiencyPlus := by
  rw [LinearPMap.deficiencyPlus_def, deficiencyPlusMode_def]
  refine mem_deficiencySubspace_of_contDiffOn_period_one (contDiffOn_deficiencyPlusFun n)
    (memLp_deficiencyPlusFun n) fun x hx ↦ ?_
  rw [dilationDiffFun_sub_I_deficiencyPlusFun n (by linarith : 0 < x + 1),
    dilationDiffFun_sub_I_deficiencyPlusFun n hx,
    show 2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) * ((x + 1 : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) * (x : ℂ) +
        (n.1 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I n.1, mul_one]

/-- Linear independence of `(deficiencyPlusMode n)_{n ∈ ℤ \ {0}}` in `L²(ℝ₊)`. -/
theorem linearIndependent_deficiencyPlusMode : LinearIndependent ℂ deficiencyPlusMode := by
  rw [linearIndependent_iff']; intro F c hsum m hm
  have heq_pos := eqOn_zero_of_sum_toLp_eq_zero
    (fun n ↦ (contDiffOn_deficiencyPlusFun n).continuousOn) memLp_deficiencyPlusFun hsum
  refine neg_eq_zero.1 (coeff_eq_zero_of_sum_exp_eq_const (d := fun n ↦ -c n)
    (d₀ := ∑ n ∈ F, c n) (fun x hx ↦ ?_) hm)
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.1.ne'
  have h0 := congrArg (fun z : ℂ ↦ z * (x : ℂ)) (heq_pos hx.1)
  simp only [Pi.zero_apply, zero_mul, Finset.sum_mul] at h0; rw [← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans h0
  rw [deficiencyPlusFun_apply]; field_simp [hx0]; ring

/-- Minus-deficiency mode profile `g̃_n(x)` (`n ∈ ℤ \ {0}`), representing
`-∫_x^∞ e^{2π i n t}/t dt` on `(0, ∞)` via its convergent integration-by-parts form. -/
def deficiencyMinusFun (n : {n : ℤ // n ≠ 0}) (x : ℝ) : ℂ :=
  if 0 < x then
    Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (x : ℂ)) /
        (2 * Real.pi * Complex.I * (n.1 : ℂ) * (x : ℂ)) -
      (2 * Real.pi * Complex.I * (n.1 : ℂ))⁻¹ * ∫ t in Set.Ioi x,
        Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (t : ℂ)) / ((t : ℂ) ^ 2)
  else 0
/-- Explicit formula for `deficiencyMinusFun`. -/
theorem deficiencyMinusFun_def (n : {n : ℤ // n ≠ 0}) (x : ℝ) : deficiencyMinusFun n x =
    if 0 < x then
      Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (x : ℂ)) /
          (2 * Real.pi * Complex.I * (n.1 : ℂ) * (x : ℂ)) -
        (2 * Real.pi * Complex.I * (n.1 : ℂ))⁻¹ * ∫ t in Set.Ioi x,
          Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (t : ℂ)) / ((t : ℂ) ^ 2)
    else 0 := (rfl)
/-- Evaluation of `deficiencyMinusFun` on `(0, ∞)`. -/
theorem deficiencyMinusFun_of_pos (n : {n : ℤ // n ≠ 0}) {x : ℝ} (hx : 0 < x) :
    deficiencyMinusFun n x =
      Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (x : ℂ)) /
          (2 * Real.pi * Complex.I * (n.1 : ℂ) * (x : ℂ)) -
        (2 * Real.pi * Complex.I * (n.1 : ℂ))⁻¹ * ∫ t in Set.Ioi x,
          Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (t : ℂ)) / ((t : ℂ) ^ 2) := by
  simp [deficiencyMinusFun_def, hx]

private theorem two_pi_I_int_ne_zero (n : {n : ℤ // n ≠ 0}) :
    (2 * Real.pi * Complex.I * (n.1 : ℂ)) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.2 n.2)
private theorem continuousOn_cexp_div_pow (w : ℂ) (m : ℕ) :
    ContinuousOn (fun t : ℝ ↦ Complex.exp (w * (t : ℂ)) / ((t : ℂ) ^ m)) (Set.Ioi (0 : ℝ)) :=
  (continuous_cexp_mul_ofReal w).continuousOn.div (Complex.continuous_ofReal.pow m).continuousOn
    fun _ (ht : 0 < _) ↦ pow_ne_zero m (Complex.ofReal_ne_zero.2 ht.ne')
private theorem continuousOn_cexp_div_ofReal (w : ℂ) :
    ContinuousOn (fun t : ℝ ↦ Complex.exp (w * (t : ℂ)) / (t : ℂ)) (Set.Ioi (0 : ℝ)) := by
  simpa using continuousOn_cexp_div_pow w 1
private theorem integrableOn_exp_div_sq_Ioi (n : {n : ℤ // n ≠ 0}) {x : ℝ} (hx : 0 < x) :
    IntegrableOn
      (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (t : ℂ)) / ((t : ℂ) ^ 2))
      (Set.Ioi x) volume := by
  refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hx).mono'
    (((continuousOn_cexp_div_pow _ 2).mono (Set.Ioi_subset_Ioi hx.le)).aestronglyMeasurable
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x < t)
  have ht0 : 0 < t := lt_trans hx ht
  rw [norm_div, norm_cexp_two_pi_I_int_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg ht0.le, Real.rpow_neg ht0.le, Real.rpow_two, one_div]

/-- Conditional improper-integral identity `g̃_n(x) = -lim_{R → ∞} ∫_x^R (e^{2π i n t} / t) dt`
for `x > 0`. -/
theorem tendsto_neg_intervalIntegral_deficiencyMinusFun (n : {n : ℤ // n ≠ 0}) {x : ℝ}
    (hx : 0 < x) :
    Tendsto (fun R : ℝ ↦ -∫ t in x..R,
      Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (t : ℂ)) / (t : ℂ))
      atTop (𝓝 (deficiencyMinusFun n x)) := by
  let w : ℂ := 2 * Real.pi * Complex.I * (n.1 : ℂ); have hw : w ≠ 0 := two_pi_I_int_ne_zero n
  let F : ℝ → ℂ := fun t ↦ Complex.exp (w * (t : ℂ)) / (w * (t : ℂ))
  have hibp : ∀ᶠ R : ℝ in atTop, (-∫ t in x..R, Complex.exp (w * (t : ℂ)) / (t : ℂ)) =
      F x - F R - w⁻¹ * ∫ t in x..R, Complex.exp (w * (t : ℂ)) / ((t : ℂ) ^ 2) := by
    filter_upwards [eventually_ge_atTop x] with R hR
    have hsub : Set.uIcc x R ⊆ Set.Ioi (0 : ℝ) := by
      rw [Set.uIcc_of_le hR]; exact fun _ ht ↦ lt_of_lt_of_le hx ht.1
    have hderiv : ∀ t ∈ Set.uIcc x R, HasDerivAt F
        (Complex.exp (w * (t : ℂ)) / (t : ℂ) -
          w⁻¹ * (Complex.exp (w * (t : ℂ)) / ((t : ℂ) ^ 2))) t := fun t ht ↦ by
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hsub ht).ne'
      have hd1 : HasDerivAt (fun s : ℝ ↦ w * (s : ℂ)) w t := by
        simpa using (hasDerivAt_id t).ofReal_comp.const_mul w
      exact (hd1.cexp.div hd1 (mul_ne_zero hw ht0)).congr_deriv (by field_simp [hw, ht0])
    have hc1 := ((continuousOn_cexp_div_ofReal w).mono hsub).intervalIntegrable (μ := volume)
    have hc2 : IntervalIntegrable
        (fun t : ℝ ↦ w⁻¹ * (Complex.exp (w * (t : ℂ)) / ((t : ℂ) ^ 2))) volume x R :=
      (continuousOn_const.mul ((continuousOn_cexp_div_pow w 2).mono hsub)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc1.sub hc2)
    rw [intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_const_mul] at hftc
    linear_combination -hftc
  have hFR : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ ↦ ‖w‖⁻¹ * R⁻¹) ?_
      (by simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul ‖w‖⁻¹)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; dsimp only [F, w]
    rw [norm_div, norm_mul, norm_cexp_two_pi_I_int_mul, Complex.norm_real,
      Real.norm_of_nonneg hR.le, one_div, mul_inv_rev, mul_comm]
  have htail := intervalIntegral_tendsto_integral_Ioi x (integrableOn_exp_div_sq_Ioi n hx)
    tendsto_id
  dsimp only [id] at htail; rw [deficiencyMinusFun_of_pos n hx]
  refine Tendsto.congr' (EventuallyEq.symm hibp) ?_
  simpa only [sub_zero, F, w] using
    ((tendsto_const_nhds (x := F x)).sub hFR).sub (htail.const_mul w⁻¹)

private theorem deficiencyMinusFun_eq_add_intervalIntegral (n : {n : ℤ // n ≠ 0}) {x : ℝ}
    (hx : 0 < x) : deficiencyMinusFun n x = deficiencyMinusFun n 1 + ∫ t in (1 : ℝ)..x,
      Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (t : ℂ)) / (t : ℂ) := by
  let h : ℝ → ℂ := fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (t : ℂ)) / (t : ℂ)
  have hcont : ContinuousOn h (Set.Ioi (0 : ℝ)) := continuousOn_cexp_div_ofReal _
  have hdiff := (tendsto_neg_intervalIntegral_deficiencyMinusFun n hx).sub
    (tendsto_neg_intervalIntegral_deficiencyMinusFun n zero_lt_one)
  have hev : ∀ᶠ R : ℝ in atTop, (-∫ t in x..R, h t) - (-∫ t in (1 : ℝ)..R, h t) =
      ∫ t in (1 : ℝ)..x, h t := by
    filter_upwards [eventually_ge_atTop (max x 1)] with R hR
    have hint_1x : IntervalIntegrable h volume 1 x :=
      (hcont.mono fun t (ht : t ∈ Set.uIcc 1 x) ↦
        lt_of_lt_of_le (lt_min zero_lt_one hx) ht.1).intervalIntegrable
    have hint_xR : IntervalIntegrable h volume x R :=
      (hcont.mono fun t (ht : t ∈ Set.uIcc x R) ↦ by
        rw [Set.uIcc_of_le ((le_max_left x 1).trans hR)] at ht
        exact lt_of_lt_of_le hx ht.1).intervalIntegrable
    linear_combination -(intervalIntegral.integral_add_adjacent_intervals hint_1x hint_xR)
  linear_combination tendsto_nhds_unique (Tendsto.congr' hev hdiff) tendsto_const_nhds

/-- Pointwise derivative `(g̃_n)'(x) = e^{2π i n x} / x` on `(0, ∞)`. -/
theorem hasDerivAt_deficiencyMinusFun (n : {n : ℤ // n ≠ 0}) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deficiencyMinusFun n)
      (Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (x : ℂ)) / (x : ℂ)) x := by
  let h : ℝ → ℂ := fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (t : ℂ)) / (t : ℂ)
  have hh_cont : ContinuousOn h (Set.Ioi (0 : ℝ)) := continuousOn_cexp_div_ofReal _
  have hint : IntervalIntegrable h volume 1 x := (hh_cont.mono fun t (ht : t ∈ Set.uIcc 1 x) ↦
    lt_of_lt_of_le (lt_min zero_lt_one hx) ht.1).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter h (𝓝 x) volume :=
    _root_.AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
      (hh_cont.aestronglyMeasurable (μ := volume) measurableSet_Ioi) (isOpen_Ioi.mem_nhds hx)
  have hd_int := intervalIntegral.integral_hasDerivAt_right hint hmeas
    (hh_cont.continuousAt (isOpen_Ioi.mem_nhds hx))
  refine (hd_int.const_add (deficiencyMinusFun n 1)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
  exact deficiencyMinusFun_eq_add_intervalIntegral n hy

/-- `deficiencyMinusFun n` is `C¹` on `(0, ∞)`. -/
theorem contDiffOn_deficiencyMinusFun (n : {n : ℤ // n ≠ 0}) :
    ContDiffOn ℝ 1 (deficiencyMinusFun n) (Set.Ioi (0 : ℝ)) := by
  change ContDiffOn ℝ ((0 : ℕ) + 1) (deficiencyMinusFun n) (Set.Ioi (0 : ℝ))
  rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ioi (0 : ℝ))]
  refine ⟨fun x hx ↦ (hasDerivAt_deficiencyMinusFun n hx).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  refine (contDiffOn_zero.2
    (continuousOn_cexp_div_ofReal (2 * Real.pi * Complex.I * (n.1 : ℂ)))).congr fun x hx ↦ ?_
  rw [derivWithin_of_isOpen isOpen_Ioi hx, (hasDerivAt_deficiencyMinusFun n hx).deriv]

/-- Differential identity `(D + i) g̃_n(x) = -2 i e^{2π i n x}` on `(0, ∞)`. -/
theorem dilationDiffFun_add_I_deficiencyMinusFun (n : {n : ℤ // n ≠ 0}) {x : ℝ} (hx : 0 < x) :
    dilationDiffFun (deficiencyMinusFun n) x + Complex.I * deficiencyMinusFun n x =
      -2 * Complex.I * Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (x : ℂ)) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  rw [dilationDiffFun_apply, (hasDerivAt_deficiencyMinusFun n hx).deriv]; field_simp [hx0]; ring

/-- `deficiencyMinusFun n` belongs to `L²(ℝ₊)`. -/
theorem memLp_deficiencyMinusFun (n : {n : ℤ // n ≠ 0}) :
    MemLp (deficiencyMinusFun n) 2 halfLineMeasure := by
  have hcont := (contDiffOn_deficiencyMinusFun n).continuousOn
  have hmeas : AEStronglyMeasurable (deficiencyMinusFun n) halfLineMeasure :=
    halfLineMeasure_def ▸ hcont.aestronglyMeasurable measurableSet_Ioi
  rw [memLp_two_iff_integrable_sq_norm hmeas, halfLineMeasure_def,
    ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]; refine IntegrableOn.union ?_ ?_
  · let A : ℝ := ‖deficiencyMinusFun n 1‖
    have hint_dom : IntegrableOn (fun x : ℝ ↦ 2 * A ^ 2 + 32 * x ^ (-1 / 2 : ℝ))
        (Set.Ioc (0 : ℝ) 1) volume :=
      (integrableOn_const (hs := by simp)).add
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
          ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 / 2 : ℝ) > -1)).const_mul
            32))
    refine hint_dom.mono' (((continuous_norm.comp_continuousOn
      (hcont.mono Set.Ioc_subset_Ioi_self)).pow 2).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x (hx : x ∈ Set.Ioc (0 : ℝ) 1)
    rw [Real.norm_of_nonneg (sq_nonneg _), deficiencyMinusFun_eq_add_intervalIntegral n hx.1]
    have hint_inv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume x 1 :=
      (continuousOn_inv₀.mono fun t (ht : t ∈ Set.uIcc x 1) ↦ by
        rw [Set.uIcc_of_le hx.2] at ht; exact (lt_of_lt_of_le hx.1 ht.1).ne').intervalIntegrable
    have hle_log : ‖∫ t in (1 : ℝ)..x,
        Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (t : ℂ)) / (t : ℂ)‖ ≤
        4 * x ^ (-1 / 4 : ℝ) := by
      rw [intervalIntegral.integral_symm, norm_neg]
      have h1 : ‖∫ t in x..1,
          Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (t : ℂ)) / (t : ℂ)‖ ≤
          -Real.log x := by
        refine (intervalIntegral.norm_integral_le_of_norm_le hx.2 ?_ hint_inv).trans_eq
          (by rw [integral_inv_of_pos hx.1 zero_lt_one, one_div, Real.log_inv])
        filter_upwards with t (ht : t ∈ Set.Ioc x 1)
        rw [norm_div, norm_cexp_two_pi_I_int_mul, Complex.norm_real,
          Real.norm_of_nonneg (lt_trans hx.1 ht.1).le, one_div]
      have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx.1 (-1 / 4 : ℝ))
      rw [Real.log_rpow hx.1] at h2; exact h1.trans (by linarith)
    have hnorm_le : ‖deficiencyMinusFun n 1 + ∫ t in (1 : ℝ)..x,
        Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (t : ℂ)) / (t : ℂ)‖ ≤
        A + 4 * x ^ (-1 / 4 : ℝ) := (norm_add_le _ _).trans (by dsimp [A]; linarith)
    have hsq_rpow : (x ^ (-1 / 4 : ℝ)) ^ 2 = x ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]; norm_num
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans
      (by rw [← hsq_rpow]; nlinarith [sq_nonneg (A - 4 * x ^ (-1 / 4 : ℝ))])
  · let w : ℂ := 2 * Real.pi * Complex.I * (n.1 : ℂ)
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
      ((2 / ‖w‖) ^ 2)).mono' (((continuous_norm.comp_continuousOn
        (hcont.mono (Set.Ioi_subset_Ioi zero_le_one))).pow 2).aestronglyMeasurable
          measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    rw [Real.norm_of_nonneg (sq_nonneg _), deficiencyMinusFun_of_pos n hx0]
    have h1_le : ‖Complex.exp (w * (x : ℂ)) / (w * (x : ℂ))‖ ≤ (1 / ‖w‖) * x⁻¹ := by
      dsimp only [w]; rw [norm_div, norm_mul, norm_cexp_two_pi_I_int_mul, Complex.norm_real,
        Real.norm_of_nonneg hx0.le, one_div, mul_inv_rev, mul_comm, one_div]
    have h2_le : ‖w⁻¹ * ∫ t in Set.Ioi x, Complex.exp (w * (t : ℂ)) / ((t : ℂ) ^ 2)‖ ≤
        (1 / ‖w‖) * x⁻¹ := by
      rw [norm_mul, norm_inv, ← one_div]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
        (integrableOn_exp_div_sq_Ioi n hx0).norm
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hx0) ?_).trans_eq ?_)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x < t)
        have ht0 : 0 < t := lt_trans hx0 ht
        rw [norm_div, norm_cexp_two_pi_I_int_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg ht0.le, Real.rpow_neg ht0.le, Real.rpow_two, one_div]
      · rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hx0,
          show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; ring
    have htot : ‖Complex.exp (w * (x : ℂ)) / (w * (x : ℂ)) -
        w⁻¹ * ∫ t in Set.Ioi x, Complex.exp (w * (t : ℂ)) / ((t : ℂ) ^ 2)‖ ≤
        (2 / ‖w‖) * x⁻¹ := (norm_sub_le _ _).trans ((add_le_add h1_le h2_le).trans_eq (by ring))
    exact (pow_le_pow_left₀ (norm_nonneg _) htot 2).trans_eq
      (by rw [mul_pow, Real.rpow_neg hx0.le, Real.rpow_two, inv_pow])

/-- `L²(ℝ₊)` class of the minus-deficiency mode `g̃_n(x)`. -/
def deficiencyMinusMode (n : {n : ℤ // n ≠ 0}) : HalfLineL2 :=
  (memLp_deficiencyMinusFun n).toLp (deficiencyMinusFun n)
/-- Explicit formula for `deficiencyMinusMode`. -/
theorem deficiencyMinusMode_def (n : {n : ℤ // n ≠ 0}) :
    deficiencyMinusMode n = (memLp_deficiencyMinusFun n).toLp (deficiencyMinusFun n) := (rfl)
/-- Every `deficiencyMinusMode n` (`n ≠ 0`) lies in `ker(T† + i)`. -/
theorem deficiencyMinusMode_mem_deficiencyMinus (n : {n : ℤ // n ≠ 0}) :
    deficiencyMinusMode n ∈ transportedMinimalOp.deficiencyMinus := by
  rw [LinearPMap.deficiencyMinus_def, deficiencyMinusMode_def]
  refine mem_deficiencySubspace_of_contDiffOn_period_one (contDiffOn_deficiencyMinusFun n)
    (memLp_deficiencyMinusFun n) fun x hx ↦ ?_
  rw [neg_mul, sub_neg_eq_add, neg_mul, sub_neg_eq_add,
    dilationDiffFun_add_I_deficiencyMinusFun n (by linarith : 0 < x + 1),
    dilationDiffFun_add_I_deficiencyMinusFun n hx,
    show 2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) * ((x + 1 : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (n.1 : ℂ) * (x : ℂ) +
        (n.1 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I n.1, mul_one]

/-- Linear independence of `(deficiencyMinusMode n)_{n ∈ ℤ \ {0}}` in `L²(ℝ₊)`. -/
theorem linearIndependent_deficiencyMinusMode : LinearIndependent ℂ deficiencyMinusMode := by
  rw [linearIndependent_iff']; intro F c hsum m hm
  have heq_pos := eqOn_zero_of_sum_toLp_eq_zero
    (fun n ↦ (contDiffOn_deficiencyMinusFun n).continuousOn) memLp_deficiencyMinusFun hsum
  refine coeff_eq_zero_of_sum_exp_eq_const (d := c) (d₀ := 0) (fun x hx ↦ ?_) hm
  rw [zero_add]
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.1.ne'
  have hd_sum : HasDerivAt (fun y : ℝ ↦ ∑ n ∈ F, c n * deficiencyMinusFun n y)
      (∑ n ∈ F, c n *
        (Complex.exp (2 * Real.pi * Complex.I * (n.1 : ℂ) * (x : ℂ)) / (x : ℂ))) x :=
    HasDerivAt.fun_sum fun n _ ↦ (hasDerivAt_deficiencyMinusFun n hx.1).const_mul (c n)
  have hd_zero : HasDerivAt (fun y : ℝ ↦ ∑ n ∈ F, c n * deficiencyMinusFun n y) 0 x :=
    (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx.1) fun _ hy ↦ heq_pos hy)
  have h0 := congrArg (fun z : ℂ ↦ z * (x : ℂ)) (hd_sum.unique hd_zero)
  simp only [zero_mul, Finset.sum_mul] at h0
  exact (Finset.sum_congr rfl fun n _ ↦ by field_simp [hx0]).trans h0

private instance instInfiniteNonzeroInt : Infinite {n : ℤ // n ≠ 0} :=
  Infinite.of_injective (fun k : ℕ ↦ ⟨((k + 1 : ℕ) : ℤ), by positivity⟩) fun _ _ h ↦ by
    have h1 := congrArg Subtype.val h; dsimp at h1; omega
private theorem linearIndependent_submodule_mk {ι M : Type*} [AddCommGroup M] [Module ℂ M]
    (S : Submodule ℂ M) {f : ι → M} (hf : LinearIndependent ℂ f) (hmem : ∀ i, f i ∈ S) :
    LinearIndependent ℂ (fun i ↦ (⟨f i, hmem i⟩ : S)) := by
  rw [linearIndependent_iff'] at hf ⊢; intro s c hc i hi
  exact hf s c (by
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] using
      congrArg Subtype.val hc) i hi

/-- Both deficiency indices of `transportedMinimalOp` are infinite (`≥ ℵ₀`). -/
theorem aleph0_le_deficiencyIndices_transportedMinimalOp :
    Cardinal.aleph0 ≤ transportedMinimalOp.deficiencyIndexPlus ∧
      Cardinal.aleph0 ≤ transportedMinimalOp.deficiencyIndexMinus := by
  rw [LinearPMap.deficiencyIndexPlus_def transportedMinimalOp,
    LinearPMap.deficiencyIndexMinus_def transportedMinimalOp]
  exact ⟨(linearIndependent_submodule_mk transportedMinimalOp.deficiencyPlus
      linearIndependent_deficiencyPlusMode deficiencyPlusMode_mem_deficiencyPlus).aleph0_le_rank,
    (linearIndependent_submodule_mk transportedMinimalOp.deficiencyMinus
      linearIndependent_deficiencyMinusMode
        deficiencyMinusMode_mem_deficiencyMinus).aleph0_le_rank⟩
/-- `ker(T† - i)` is infinite-dimensional in `L²(ℝ₊)`. -/
theorem not_finiteDimensional_deficiencyPlus_transportedMinimalOp :
    ¬ FiniteDimensional ℂ transportedMinimalOp.deficiencyPlus := fun _ ↦
  not_lt_of_ge aleph0_le_deficiencyIndices_transportedMinimalOp.1
    (LinearPMap.deficiencyIndexPlus_def transportedMinimalOp ▸
      Module.rank_lt_aleph0 ℂ transportedMinimalOp.deficiencyPlus)
/-- `ker(T† + i)` is infinite-dimensional in `L²(ℝ₊)`. -/
theorem not_finiteDimensional_deficiencyMinus_transportedMinimalOp :
    ¬ FiniteDimensional ℂ transportedMinimalOp.deficiencyMinus := fun _ ↦
  not_lt_of_ge aleph0_le_deficiencyIndices_transportedMinimalOp.2
    (LinearPMap.deficiencyIndexMinus_def transportedMinimalOp ▸
      Module.rank_lt_aleph0 ℂ transportedMinimalOp.deficiencyMinus)
/-- Both deficiency indices of `formalBbmCoreOp` on `H̃_{η₀}` are infinite (`≥ ℵ₀`). -/
theorem aleph0_le_deficiencyIndices_formalBbmCoreOp :
    Cardinal.aleph0 ≤ formalBbmCoreOp.deficiencyIndexPlus ∧
      Cardinal.aleph0 ≤ formalBbmCoreOp.deficiencyIndexMinus := by
  obtain ⟨hplus, hminus⟩ := aleph0_le_deficiencyIndices_transportedMinimalOp
  rw [LinearPMap.deficiencyIndexPlus_def transportedMinimalOp,
    LinearPMap.deficiencyPlus_def transportedMinimalOp] at hplus
  rw [LinearPMap.deficiencyIndexMinus_def transportedMinimalOp,
    LinearPMap.deficiencyMinus_def transportedMinimalOp] at hminus
  rw [LinearPMap.deficiencyIndexPlus_def formalBbmCoreOp,
    LinearPMap.deficiencyIndexMinus_def formalBbmCoreOp,
    LinearPMap.deficiencyPlus_def formalBbmCoreOp, LinearPMap.deficiencyMinus_def formalBbmCoreOp,
    ← (formalBbmCoreOpDeficiencyEquiv Complex.I).rank_eq,
    ← (formalBbmCoreOpDeficiencyEquiv (-Complex.I)).rank_eq]; exact ⟨hplus, hminus⟩
/-- The positive deficiency subspace of `formalBbmCoreOp` on `H̃_{η₀}` is infinite-dimensional. -/
theorem not_finiteDimensional_deficiencyPlus_formalBbmCoreOp :
    ¬ FiniteDimensional ℂ formalBbmCoreOp.deficiencyPlus := fun _ ↦
  not_lt_of_ge aleph0_le_deficiencyIndices_formalBbmCoreOp.1
    (LinearPMap.deficiencyIndexPlus_def formalBbmCoreOp ▸
      Module.rank_lt_aleph0 ℂ formalBbmCoreOp.deficiencyPlus)
/-- The negative deficiency subspace of `formalBbmCoreOp` on `H̃_{η₀}` is infinite-dimensional. -/
theorem not_finiteDimensional_deficiencyMinus_formalBbmCoreOp :
    ¬ FiniteDimensional ℂ formalBbmCoreOp.deficiencyMinus := fun _ ↦
  not_lt_of_ge aleph0_le_deficiencyIndices_formalBbmCoreOp.2
    (LinearPMap.deficiencyIndexMinus_def formalBbmCoreOp ▸
      Module.rank_lt_aleph0 ℂ formalBbmCoreOp.deficiencyMinus)

/-! ### 2. Infinitely many self-adjoint realizations in `H̃_{η₀}` -/

/-- `transportedMinimalOp` admits infinitely many distinct self-adjoint extensions in `L²(ℝ₊)`. -/
theorem infinite_selfAdjointExtensions_transportedMinimalOp :
    {A : HalfLineL2 →ₗ.[ℂ] HalfLineL2 | transportedMinimalOp ≤ A ∧ IsSelfAdjoint A}.Infinite :=
  LinearPMap.infinite_selfAdjointExtensions_of_deficiencyIndexPlus_pos
    dense_transportedMinimalOp_domain transportedMinimalOp_le_dilationClosure
    isSelfAdjoint_dilationClosure
    (lt_of_lt_of_le Cardinal.aleph0_pos aleph0_le_deficiencyIndices_transportedMinimalOp.1)
/-- `freeBbmRealization` is a self-adjoint realization of `formalBbmCoreOp` in `H̃_{η₀}`. -/
theorem freeBbmRealization_mem_selfAdjointRealizations : freeBbmRealization ∈
    {H : BbmCompletion →ₗ.[ℂ] BbmCompletion | formalBbmCoreOp ≤ H ∧ IsSelfAdjoint H} :=
  ⟨formalBbmCoreOp_le_freeBbmRealization, isSelfAdjoint_freeBbmRealization⟩
/-- `formalBbmCoreOp` admits infinitely many distinct self-adjoint realizations in `H̃_{η₀}`. -/
theorem infinite_selfAdjointRealizations_formalBbmCoreOp :
    {H : BbmCompletion →ₗ.[ℂ] BbmCompletion | formalBbmCoreOp ≤ H ∧ IsSelfAdjoint H}.Infinite :=
  LinearPMap.infinite_selfAdjointExtensions_of_deficiencyIndexPlus_pos
    dense_formalBbmCoreOp_domain formalBbmCoreOp_le_freeBbmRealization
    isSelfAdjoint_freeBbmRealization
    (lt_of_lt_of_le Cardinal.aleph0_pos aleph0_le_deficiencyIndices_formalBbmCoreOp.1)
/-- `transportedMinimalOp` does not have a unique self-adjoint extension in `L²(ℝ₊)`. -/
theorem not_hasUniqueSelfAdjointExtension_transportedMinimalOp :
    ¬ transportedMinimalOp.HasUniqueSelfAdjointExtension :=
  LinearPMap.not_hasUniqueSelfAdjointExtension_of_deficiencyIndexPlus_pos
    dense_transportedMinimalOp_domain
    (lt_of_lt_of_le Cardinal.aleph0_pos aleph0_le_deficiencyIndices_transportedMinimalOp.1)
/-- `transportedMinimalOp` is not essentially self-adjoint on `L²(ℝ₊)`. -/
theorem not_isEssentiallySelfAdjoint_transportedMinimalOp :
    ¬ transportedMinimalOp.IsEssentiallySelfAdjoint :=
  LinearPMap.not_isEssentiallySelfAdjoint_of_deficiencyIndexPlus_pos
    (lt_of_lt_of_le Cardinal.aleph0_pos aleph0_le_deficiencyIndices_transportedMinimalOp.1)
/-- `formalBbmCoreOp` does not select a unique self-adjoint realization in `H̃_{η₀}`. -/
theorem not_hasUniqueSelfAdjointExtension_formalBbmCoreOp :
    ¬ formalBbmCoreOp.HasUniqueSelfAdjointExtension :=
  LinearPMap.not_hasUniqueSelfAdjointExtension_of_deficiencyIndexPlus_pos
    dense_formalBbmCoreOp_domain
    (lt_of_lt_of_le Cardinal.aleph0_pos aleph0_le_deficiencyIndices_formalBbmCoreOp.1)
/-- `formalBbmCoreOp` is not essentially self-adjoint on `H̃_{η₀}`. -/
theorem not_isEssentiallySelfAdjoint_formalBbmCoreOp :
    ¬ formalBbmCoreOp.IsEssentiallySelfAdjoint :=
  LinearPMap.not_isEssentiallySelfAdjoint_of_deficiencyIndexPlus_pos
    (lt_of_lt_of_le Cardinal.aleph0_pos aleph0_le_deficiencyIndices_formalBbmCoreOp.1)

end Papers.arxiv_2607_19067
