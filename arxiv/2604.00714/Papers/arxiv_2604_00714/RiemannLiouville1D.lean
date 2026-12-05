module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Marc Jornet,
   "Characterizations of fractional operators via integral transforms", arXiv:2604.00714,
   https://arxiv.org/abs/2604.00714. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# One-Dimensional Real and Complex Riemann–Liouville $L^1$ Operators

Constructs the one-dimensional real and complex left-sided Riemann–Liouville fractional integral
operator families on $L^1(a, T)$ in Lean with standard axioms, together with the analytic
foundations used in the Cartwright–McMullen and Laplace characterizations:

- constant-$1$ elements `l1ConstOne` and `l1ComplexConstOne` in $L^1(a, T)$ and $L^1((a, T),
  \mathbb{C})$;
- the bounded unital real Riemann–Liouville operator family `unitalRLOp1D` on $L^1(a, T)$ for
  $\alpha \ge 0$ (identity at $\alpha = 0$, $I_{a^+}^\alpha$ for $\alpha > 0$, totalized by $0$
  for $\alpha < 0$), its sharp operator-norm bound $(T - a)^\alpha / \Gamma(\alpha + 1)$, exact
  action and norm on the constant function $1$, fractional semigroup law on $[0, \infty)$,
  operator-norm continuity on $(0, \infty)$, positivity preservation, injectivity in the fractional
  order $\alpha \ge 0$, injectivity of the first-order integral $I_a^1$, and isometric shift
  conjugation between $(0, T - a)$ and $(a, T)$;
- continuous $\mathbb{R}$-linear real/imaginary projections and real-to-complex embedding on
  $L^1(\mu, \mathbb{C})$, the complex Riemann–Liouville operator family `complexRLOp1D` on
  $L^1((a, T), \mathbb{C})$, its fractional semigroup law, operator-norm continuity, a.e.
  nonnegativity preservation (`IsL1ComplexNonneg`), and real-part restriction reconstruction for
  positivity-preserving or real-preserving $\mathbb{C}$-linear operators.

## Main declarations

- `Papers.arxiv_2604_00714.l1ConstOne`, `Papers.arxiv_2604_00714.l1ComplexConstOne`
- `Papers.arxiv_2604_00714.unitalRLOp1D`, `Papers.arxiv_2604_00714.norm_unitalRLOp1D_eq`,
  `Papers.arxiv_2604_00714.coeFn_unitalRLOp1D_l1ConstOne`,
  `Papers.arxiv_2604_00714.norm_unitalRLOp1D_l1ConstOne`
- `Papers.arxiv_2604_00714.unitalRLOp1D_add`,
  `Papers.arxiv_2604_00714.continuousOn_unitalRLOp1D`,
  `Papers.arxiv_2604_00714.unitalRLOp1D_nonneg_ae`,
  `Papers.arxiv_2604_00714.unitalRLOp1D_injective_nonneg`,
  `Papers.arxiv_2604_00714.unitalRLOp1D_one_injective`
- `Papers.arxiv_2604_00714.shiftL1Equiv`, `Papers.arxiv_2604_00714.shiftL1Equiv_unitalRLOp1D`
- `Papers.arxiv_2604_00714.l1ComplexRe`, `Papers.arxiv_2604_00714.l1ComplexIm`,
  `Papers.arxiv_2604_00714.l1RealToComplex`, `Papers.arxiv_2604_00714.complexRLOp1D`,
  `Papers.arxiv_2604_00714.IsL1ComplexNonneg`, `Papers.arxiv_2604_00714.l1RealRestriction`

## Source correspondence

* `main.tex` (Sections 2 and 4):
  1D real and complex Riemann–Liouville operators $I_a^\alpha$ on $\mathrm{L}^1(a, T)$ and
  $\mathrm{L}^1((a, T), \mathbb{C})$, operator norms $\|I_a^\alpha\|$ and $\|I_a^\alpha 1\|$,
  semigroup index law, parameter continuity, injectivity of $I_a^1$ and order injectivity, shift
  operator $\mathcal{S} f(x) = f(x - a)$, and complex positivity condition D / real invariance D'.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2604_00714

/-! ### Constant-`1` Elements on $L^1(a, T)$ -/

/-- The constant-$1$ element in $L^1(a, T)$ with respect to restricted Lebesgue measure on
`(a, T)`. -/
noncomputable def l1ConstOne (a T : ℝ) : Lp ℝ 1 (volume.restrict (Ioo a T)) :=
  (memLp_const (1 : ℝ)).toLp (fun _ : ℝ ↦ (1 : ℝ))

/-- Definitional unfolding of `l1ConstOne`. -/
theorem l1ConstOne_def (a T : ℝ) :
    l1ConstOne a T = (memLp_const (1 : ℝ)).toLp (fun _ : ℝ ↦ (1 : ℝ)) := by rfl

/-- `l1ConstOne a T` is almost everywhere equal to `fun _ ↦ 1` on `(a, T)`. -/
theorem coeFn_l1ConstOne (a T : ℝ) :
    (l1ConstOne a T : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a T)] fun _ ↦ (1 : ℝ) :=
  (memLp_const (1 : ℝ)).coeFn_toLp

/-- The $L^1(a, T)$ norm of `l1ConstOne a T` equals `T - a` whenever `a ≤ T`. -/
@[simp] theorem norm_l1ConstOne {a T : ℝ} (haT : a ≤ T) :
    ‖l1ConstOne a T‖ = T - a := by
  rw [L1.norm_eq_integral_norm]
  have hcongr : (∫ t, ‖(l1ConstOne a T : ℝ → ℝ) t‖ ∂volume.restrict (Ioo a T)) =
      ∫ _ in Ioo a T, (1 : ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_l1ConstOne a T] with t ht
    simp [ht]
  rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo,
    max_eq_left (sub_nonneg.mpr haT)]

/-- For `a < T`, `l1ConstOne a T` is nonzero in $L^1(a, T)$. -/
theorem l1ConstOne_ne_zero {a T : ℝ} (haT : a < T) : l1ConstOne a T ≠ 0 := by
  intro h
  have hnorm := norm_l1ConstOne haT.le
  rw [h, norm_zero] at hnorm
  linarith

/-- The constant-$1$ element in complex $L^1((a, T), \mathbb{C})$. -/
noncomputable def l1ComplexConstOne (a T : ℝ) : Lp ℂ 1 (volume.restrict (Ioo a T)) :=
  (memLp_const (1 : ℂ)).toLp (fun _ : ℝ ↦ (1 : ℂ))

/-- Definitional unfolding of `l1ComplexConstOne`. -/
theorem l1ComplexConstOne_def (a T : ℝ) :
    l1ComplexConstOne a T = (memLp_const (1 : ℂ)).toLp (fun _ : ℝ ↦ (1 : ℂ)) := by rfl

/-- `l1ComplexConstOne a T` is almost everywhere equal to `fun _ ↦ 1` on `(a, T)`. -/
theorem coeFn_l1ComplexConstOne (a T : ℝ) :
    (l1ComplexConstOne a T : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a T)] fun _ ↦ (1 : ℂ) :=
  (memLp_const (1 : ℂ)).coeFn_toLp

/-- The $L^1((a, T), \mathbb{C})$ norm of `l1ComplexConstOne a T` equals `T - a` for `a ≤ T`. -/
@[simp] theorem norm_l1ComplexConstOne {a T : ℝ} (haT : a ≤ T) :
    ‖l1ComplexConstOne a T‖ = T - a := by
  rw [L1.norm_eq_integral_norm]
  have hcongr : (∫ t, ‖(l1ComplexConstOne a T : ℝ → ℂ) t‖ ∂volume.restrict (Ioo a T)) =
      ∫ _ in Ioo a T, (1 : ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_l1ComplexConstOne a T] with t ht
    simp [ht]
  rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo,
    max_eq_left (sub_nonneg.mpr haT)]

/-! ### Real 1D Unital Riemann–Liouville Operator Family `unitalRLOp1D` -/

private lemma integrableOn_rpow_sub_Ioo {α s T : ℝ} (hα : 0 < α) (hsT : s ≤ T) :
    IntegrableOn (fun t : ℝ ↦ (t - s) ^ (α - 1)) (Ioo s T) := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (t - s) ^ (α - 1)) volume s T := by
    simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
      (a := 0) (b := T - s) (by linarith)).comp_sub_right s
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hsT).mp h1

private lemma integral_rpow_sub_Ioo {α s T : ℝ} (hα : 0 < α) (hsT : s ≤ T) :
    (∫ t in Ioo s T, (t - s) ^ (α - 1)) = (T - s) ^ α / α := by
  rcases eq_or_lt_of_le hsT with rfl | hlt
  · simp [Real.zero_rpow hα.ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsT,
      intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ (α - 1)) s, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]

private noncomputable def rlKernel2D (k : ℝ → ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.2 < p.1 then k (p.1 - p.2) * f p.2 else 0

private lemma rlKernel2D_aestronglyMeasurable {a T : ℝ} {k f : ℝ → ℝ}
    (hk : Measurable k) (hf : AEStronglyMeasurable f (volume.restrict (Ioo a T))) :
    AEStronglyMeasurable (rlKernel2D k f)
      ((volume.restrict (Ioo a T)).prod (volume.restrict (Ioo a T))) := by
  have heq : rlKernel2D k f =
      {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p : ℝ × ℝ ↦ k (p.1 - p.2) * f p.2) := by
    ext p; simp [rlKernel2D, Set.indicator_apply]
  rw [heq]
  exact ((hk.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
    hf.comp_snd).indicator (isOpen_lt continuous_snd continuous_fst).measurableSet

private lemma rlKernel2D_integrable_and_bound {a T : ℝ} {k f : ℝ → ℝ}
    (hk_meas : Measurable k) (hk_int : IntegrableOn k (Ioo 0 (T - a)))
    (hf : Integrable f (volume.restrict (Ioo a T))) :
    Integrable (rlKernel2D k f)
        ((volume.restrict (Ioo a T)).prod (volume.restrict (Ioo a T))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a T),
        IntegrableOn (fun s ↦ k (t - s) * f s) (Ioo a t)) ∧
      Integrable (fun t ↦ ∫ s in Ioo a t, k (t - s) * f s)
        (volume.restrict (Ioo a T)) ∧
      (∫ t in Ioo a T, ‖∫ s in Ioo a t, k (t - s) * f s‖) ≤
        (∫ u in Ioo 0 (T - a), ‖k u‖) * ∫ s in Ioo a T, ‖f s‖ := by
  let μ := volume.restrict (Ioo a T)
  let M := ∫ u in Ioo 0 (T - a), ‖k u‖
  have hmeas := rlKernel2D_aestronglyMeasurable hk_meas hf.aestronglyMeasurable
  have hslice_s : ∀ s ∈ Ioo a T, Integrable (fun t ↦ rlKernel2D k f (t, s)) μ ∧
      (∫ t, ‖rlKernel2D k f (t, s)‖ ∂μ) ≤ M * ‖f s‖ := by
    intro s hs
    have hsub : Ioo s T ⊆ Ioo a T := Ioo_subset_Ioo_left hs.1.le
    have hshift : IntervalIntegrable (fun t ↦ k (t - s)) volume s T := by
      have h0 : IntervalIntegrable k volume 0 (T - s) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [hs.2])).mpr
          (hk_int.mono_set (Ioo_subset_Ioo_right (by linarith [hs.1])))
      simpa [sub_self] using h0.comp_sub_right s
    have hint_ind : Integrable ((Ioo s T).indicator fun t ↦ k (t - s) * f s) μ := by
      rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
        Measure.restrict_restrict_of_subset hsub]
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).mp hshift).mul_const (f s)
    have hcongr : (fun t ↦ rlKernel2D k f (t, s)) =ᵐ[μ]
        (Ioo s T).indicator (fun t ↦ k (t - s) * f s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      by_cases hst : s < t
      · have hm : t ∈ Ioo s T := ⟨hst, ht.2⟩
        simp [rlKernel2D, hst, indicator_of_mem hm]
      · simp [rlKernel2D, hst]
    refine ⟨hint_ind.congr hcongr.symm, ?_⟩
    have hnorm_eq : (∫ t, ‖rlKernel2D k f (t, s)‖ ∂μ) =
        (∫ t in Ioo s T, ‖k (t - s)‖) * ‖f s‖ := by
      calc (∫ t, ‖rlKernel2D k f (t, s)‖ ∂μ)
          = ∫ t, ‖(Ioo s T).indicator (fun t ↦ k (t - s) * f s) t‖ ∂μ :=
            integral_congr_ae (hcongr.fun_comp norm)
        _ = ∫ t, (Ioo s T).indicator (fun t ↦ ‖k (t - s)‖ * ‖f s‖) t ∂μ :=
            integral_congr_ae (Eventually.of_forall fun t ↦ by
              by_cases hmem : t ∈ Ioo s T <;> simp [hmem, norm_mul])
        _ = (∫ t in Ioo s T, ‖k (t - s)‖) * ‖f s‖ := by
            rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
              integral_mul_const]
    have hcomp : ∫ t in Ioo s T, ‖k (t - s)‖ = ∫ u in Ioo 0 (T - s), ‖k u‖ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hs.2.le,
        ← intervalIntegral.integral_of_le (sub_pos.mpr hs.2).le,
        intervalIntegral.integral_comp_sub_right (fun u ↦ ‖k u‖) s, sub_self]
    rw [hnorm_eq, hcomp]
    exact mul_le_mul_of_nonneg_right
      (setIntegral_mono_set hk_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun u (hu : u ∈ Ioo 0 (T - s)) ↦ ⟨hu.1, by linarith [hu.2, hs.1]⟩))
      (norm_nonneg _)
  have hint_prod : Integrable (rlKernel2D k f) (μ.prod μ) := by
    rw [integrable_prod_iff' hmeas]
    refine ⟨(ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ (hslice_s s hs).1, ?_⟩
    refine (hf.norm.const_mul M).mono' hmeas.prod_swap.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact (hslice_s s hs).2
  have hslice_t_eq : ∀ t ∈ Ioo a T,
      (fun s ↦ rlKernel2D k f (t, s)) =ᵐ[μ] (Ioo a t).indicator (fun s ↦ k (t - s) * f s) := by
    intro t _
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    by_cases hst : s < t
    · have hm : s ∈ Ioo a t := ⟨hs.1, hst⟩
      simp [rlKernel2D, hst, indicator_of_mem hm]
    · simp [rlKernel2D, hst]
  have hint_t : ∀ᵐ t ∂μ, IntegrableOn (fun s ↦ k (t - s) * f s) (Ioo a t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ((integrable_prod_iff hmeas).mp hint_prod).1] with t ht hint_slice
    have hind := hint_slice.congr (hslice_t_eq t ht)
    rwa [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le)] at hind
  have hint_fun_eq : (fun t ↦ ∫ s in Ioo a t, k (t - s) * f s) =ᵐ[μ]
      fun t ↦ ∫ s, rlKernel2D k f (t, s) ∂μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [integral_congr_ae (hslice_t_eq t ht), integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le)]
  refine ⟨hint_prod, hint_t, hint_prod.integral_prod_left.congr hint_fun_eq.symm, ?_⟩
  calc (∫ t in Ioo a T, ‖∫ s in Ioo a t, k (t - s) * f s‖)
      = ∫ t, ‖∫ s, rlKernel2D k f (t, s) ∂μ‖ ∂μ := integral_congr_ae (hint_fun_eq.fun_comp norm)
    _ ≤ ∫ t, (∫ s, ‖rlKernel2D k f (t, s)‖ ∂μ) ∂μ :=
        integral_mono_ae hint_prod.integral_prod_left.norm hint_prod.norm.integral_prod_left
          (((integrable_prod_iff hmeas).mp hint_prod).1.mono fun _ _ ↦
            norm_integral_le_integral_norm _)
    _ = ∫ p, ‖rlKernel2D k f p‖ ∂(μ.prod μ) := (integral_prod _ hint_prod.norm).symm
    _ = ∫ s, (∫ t, ‖rlKernel2D k f (t, s)‖ ∂μ) ∂μ := by
        rw [← integral_prod_swap]; exact integral_prod _ hint_prod.norm.swap
    _ ≤ ∫ s, M * ‖f s‖ ∂μ :=
        integral_mono_ae hint_prod.norm.swap.integral_prod_left (hf.norm.const_mul M)
          ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ (hslice_s s hs).2)
    _ = M * ∫ s in Ioo a T, ‖f s‖ := integral_const_mul M _

private noncomputable def rlKernelFun (α : ℝ) (u : ℝ) : ℝ :=
  u ^ (α - 1) / Real.Gamma α

private lemma measurable_rlKernelFun (α : ℝ) : Measurable (rlKernelFun α) :=
  (measurable_id.pow_const (α - 1)).div_const (Real.Gamma α)

private lemma integrableOn_rlKernelFun {α L : ℝ} (hα : 0 < α) (hL : 0 ≤ L) :
    IntegrableOn (rlKernelFun α) (Ioo 0 L) := by
  have h1 : Integrable (fun u : ℝ ↦ (u - 0) ^ (α - 1)) (volume.restrict (Ioo 0 L)) :=
    integrableOn_rpow_sub_Ioo hα hL
  have heq : rlKernelFun α = fun u : ℝ ↦ (u - 0) ^ (α - 1) / Real.Gamma α := by
    ext u; simp [rlKernelFun]
  rw [IntegrableOn, heq]; exact h1.div_const (Real.Gamma α)

private lemma integral_norm_rlKernelFun {α L : ℝ} (hα : 0 < α) (hL : 0 ≤ L) :
    (∫ u in Ioo 0 L, ‖rlKernelFun α u‖) = L ^ α / Real.Gamma (α + 1) := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hcongr : (∫ u in Ioo 0 L, ‖rlKernelFun α u‖) =
      (Real.Gamma α)⁻¹ * ∫ u in Ioo 0 L, (u - 0) ^ (α - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    simp only [rlKernelFun, sub_zero, Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hu.1 _), abs_of_pos hG]; ring
  rw [hcongr, integral_rpow_sub_Ioo hα hL, sub_zero, Real.Gamma_add_one hα.ne']
  field_simp [hα.ne', hG.ne']

private lemma riemannLiouvilleIntegral_memLp_and_bound {a T α : ℝ} (haT : a < T) (hα : 0 < α)
    {f : ℝ → ℝ} (hf : Integrable f (volume.restrict (Ioo a T))) :
    (∀ᵐ t ∂volume.restrict (Ioo a T), RiemannLiouvilleIntegrable α a f t) ∧
      MemLp (riemannLiouvilleIntegral α a f) 1 (volume.restrict (Ioo a T)) ∧
      (∫ t in Ioo a T, ‖riemannLiouvilleIntegral α a f t‖) ≤
        ((T - a) ^ α / Real.Gamma (α + 1)) * ∫ s in Ioo a T, ‖f s‖ := by
  obtain ⟨_, hint_t, hint_out, hbound⟩ := rlKernel2D_integrable_and_bound
    (measurable_rlKernelFun α) (integrableOn_rlKernelFun hα (sub_pos.mpr haT).le) hf
  have heq : riemannLiouvilleIntegral α a f =
      fun t ↦ ∫ s in Ioo a t, rlKernelFun α (t - s) * f s := by
    ext t; simp [riemannLiouvilleIntegral_def, rlKernelFun, smul_eq_mul]
  rw [integral_norm_rlKernelFun hα (sub_pos.mpr haT).le] at hbound
  rw [heq]
  exact ⟨hint_t.mono fun t ht ↦ by simpa [riemannLiouvilleIntegrable_iff, rlKernelFun, smul_eq_mul]
    using ht, memLp_one_iff_integrable.mpr hint_out, hbound⟩

private lemma riemannLiouvilleIntegral_ae_congr {a T α : ℝ} (haT : a < T) (hα : 0 < α)
    {f g : ℝ → ℝ} (hf : Integrable f (volume.restrict (Ioo a T)))
    (hfg : f =ᵐ[volume.restrict (Ioo a T)] g) :
    riemannLiouvilleIntegral α a f =ᵐ[volume.restrict (Ioo a T)]
      riemannLiouvilleIntegral α a g := by
  obtain ⟨hf_rl, -⟩ := riemannLiouvilleIntegral_memLp_and_bound haT hα hf
  obtain ⟨hg_rl, -⟩ := riemannLiouvilleIntegral_memLp_and_bound haT hα (hf.congr hfg)
  obtain ⟨_, hmem_diff, hbd_diff⟩ := riemannLiouvilleIntegral_memLp_and_bound haT hα
    (hf.sub (hf.congr hfg))
  have hint_zero : (∫ s in Ioo a T, ‖(f - g) s‖) = 0 :=
    integral_eq_zero_of_ae (hfg.mono fun _ hs ↦ by simp [hs])
  rw [hint_zero, mul_zero] at hbd_diff
  have hnorm_ae_zero := (integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _)
    (memLp_one_iff_integrable.mp hmem_diff).norm).mp
    (le_antisymm hbd_diff (integral_nonneg fun _ ↦ norm_nonneg _))
  filter_upwards [hf_rl, hg_rl, hnorm_ae_zero] with t hft hgt hz
  have h0 : riemannLiouvilleIntegral α a (f - g) t = 0 := norm_eq_zero.mp hz
  rw [riemannLiouvilleIntegral_sub hft hgt] at h0
  exact sub_eq_zero.mp h0

private noncomputable def posRLOp1DLinear (a T : ℝ) (haT : a < T) {α : ℝ} (hα : 0 < α) :
    Lp ℝ 1 (volume.restrict (Ioo a T)) →ₗ[ℝ] Lp ℝ 1 (volume.restrict (Ioo a T)) where
  toFun f := (riemannLiouvilleIntegral_memLp_and_bound haT hα (L1.integrable_coeFn f)).2.1.toLp
    (riemannLiouvilleIntegral α a (f : ℝ → ℝ))
  map_add' f g := by
    rw [Lp.ext_iff]
    have hf_rl := riemannLiouvilleIntegral_memLp_and_bound haT hα (L1.integrable_coeFn f)
    have hg_rl := riemannLiouvilleIntegral_memLp_and_bound haT hα (L1.integrable_coeFn g)
    have hfg_rl := riemannLiouvilleIntegral_memLp_and_bound haT hα (L1.integrable_coeFn (f + g))
    filter_upwards [hfg_rl.2.1.coeFn_toLp,
      riemannLiouvilleIntegral_ae_congr haT hα (L1.integrable_coeFn (f + g)) (Lp.coeFn_add f g),
      hf_rl.1, hg_rl.1, Lp.coeFn_add (hf_rl.2.1.toLp _) (hg_rl.2.1.toLp _),
      hf_rl.2.1.coeFn_toLp, hg_rl.2.1.coeFn_toLp] with t h1 h2 hft hgt hadd hfto hgto
    rw [h1, h2, riemannLiouvilleIntegral_add hft hgt, hadd, Pi.add_apply, hfto, hgto]
  map_smul' c f := by
    rw [Lp.ext_iff]
    have hf_rl := riemannLiouvilleIntegral_memLp_and_bound haT hα (L1.integrable_coeFn f)
    have hcf_rl := riemannLiouvilleIntegral_memLp_and_bound haT hα (L1.integrable_coeFn (c • f))
    filter_upwards [hcf_rl.2.1.coeFn_toLp,
      riemannLiouvilleIntegral_ae_congr haT hα (L1.integrable_coeFn (c • f)) (Lp.coeFn_smul c f),
      Lp.coeFn_smul c (hf_rl.2.1.toLp _), hf_rl.2.1.coeFn_toLp] with t h1 h2 hsmul hfto
    rw [h1, h2, riemannLiouvilleIntegral_const_smul, RingHom.id_apply, hsmul, Pi.smul_apply, hfto]

private noncomputable def posRLOp1D (a T : ℝ) (haT : a < T) {α : ℝ} (hα : 0 < α) :
    Lp ℝ 1 (volume.restrict (Ioo a T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo a T)) :=
  LinearMap.mkContinuous (posRLOp1DLinear a T haT hα) ((T - a) ^ α / Real.Gamma (α + 1)) fun f ↦ by
    have hf_rl := riemannLiouvilleIntegral_memLp_and_bound haT hα (L1.integrable_coeFn f)
    rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
    have heq : (∫ t, ‖(posRLOp1DLinear a T haT hα f : ℝ → ℝ) t‖ ∂volume.restrict (Ioo a T)) =
        ∫ t in Ioo a T, ‖riemannLiouvilleIntegral α a (f : ℝ → ℝ) t‖ := by
      refine integral_congr_ae ?_
      filter_upwards [hf_rl.2.1.coeFn_toLp] with t ht
      change ‖(hf_rl.2.1.toLp (riemannLiouvilleIntegral α a (f : ℝ → ℝ)) : ℝ → ℝ) t‖ = _
      rw [ht]
    rw [heq]; exact hf_rl.2.2

/-- Real 1D unital Riemann–Liouville fractional integral operator family on $L^1(a, T)$:
the identity operator at $\alpha = 0$, the bounded Riemann–Liouville fractional integral
$I_{a^+}^\alpha$ on $L^1(a, T)$ for $\alpha > 0$, and $0$ for $\alpha < 0$. -/
noncomputable def unitalRLOp1D (a T : ℝ) (haT : a < T) (α : ℝ) :
    Lp ℝ 1 (volume.restrict (Ioo a T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo a T)) :=
  if _ : α = 0 then ContinuousLinearMap.id ℝ (Lp ℝ 1 (volume.restrict (Ioo a T)))
  else if hpos : 0 < α then posRLOp1D a T haT hpos
  else 0

/-- At fractional order $\alpha = 0$, `unitalRLOp1D` is the identity operator on $L^1(a, T)$. -/
@[simp, grind =] theorem unitalRLOp1D_zero (a T : ℝ) (haT : a < T) :
    unitalRLOp1D a T haT 0 = ContinuousLinearMap.id ℝ (Lp ℝ 1 (volume.restrict (Ioo a T))) := by
  unfold unitalRLOp1D; simp

/-- For negative orders $\alpha < 0$, `unitalRLOp1D` vanishes by totalization. -/
@[simp] theorem unitalRLOp1D_of_neg (a T : ℝ) (haT : a < T) {α : ℝ} (hα : α < 0) :
    unitalRLOp1D a T haT α = 0 := by
  unfold unitalRLOp1D; split_ifs <;> first | linarith | rfl

/-- For $\alpha > 0$, `unitalRLOp1D a T haT α f` agrees almost everywhere on `(a, T)` with
`MeasureTheory.riemannLiouvilleIntegral α a (f : ℝ → ℝ)`. -/
theorem coeFn_unitalRLOp1D_of_pos {a T : ℝ} (haT : a < T) {α : ℝ} (hα : 0 < α)
    (f : Lp ℝ 1 (volume.restrict (Ioo a T))) :
    (unitalRLOp1D a T haT α f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a T)]
      riemannLiouvilleIntegral α a (f : ℝ → ℝ) := by
  have heq : unitalRLOp1D a T haT α = posRLOp1D a T haT hα := by
    unfold unitalRLOp1D; split_ifs <;> first | linarith | rfl
  rw [heq]
  exact (riemannLiouvilleIntegral_memLp_and_bound haT hα (L1.integrable_coeFn f)).2.1.coeFn_toLp

/-- Operator norm bound $\|I_a^\alpha\|_{\mathcal{B}(L^1(a, T))} \le (T - a)^\alpha /
\Gamma(\alpha + 1)$ for all $\alpha \ge 0$. -/
theorem norm_unitalRLOp1D_le {a T : ℝ} (haT : a < T) {α : ℝ} (hα : 0 ≤ α) :
    ‖unitalRLOp1D a T haT α‖ ≤ (T - a) ^ α / Real.Gamma (α + 1) := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · simp [ContinuousLinearMap.norm_id_le]
  · have heq : unitalRLOp1D a T haT α = posRLOp1D a T haT hpos := by
      unfold unitalRLOp1D
      split_ifs with h0
      · linarith
      · rfl
    rw [heq]
    refine LinearMap.mkContinuous_norm_le _ ?_ _
    exact div_nonneg (Real.rpow_nonneg (sub_pos.mpr haT).le _)
      (Real.Gamma_pos_of_pos (by linarith)).le

/-- Action of `unitalRLOp1D` on the constant function `1` in $L^1(a, T)$: for $\alpha \ge 0$,
$(I_a^\alpha 1)(t) = (t - a)^\alpha / \Gamma(\alpha + 1)$ almost everywhere on $(a, T)$. -/
theorem coeFn_unitalRLOp1D_l1ConstOne {a T : ℝ} (haT : a < T) {α : ℝ} (hα : 0 ≤ α) :
    (unitalRLOp1D a T haT α (l1ConstOne a T) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a T)]
      fun t ↦ (t - a) ^ α / Real.Gamma (α + 1) := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · filter_upwards [coeFn_l1ConstOne a T] with t ht
    simp [ht]
  · have hcongr := riemannLiouvilleIntegral_ae_congr haT hpos
      (L1.integrable_coeFn (l1ConstOne a T)) (coeFn_l1ConstOne a T)
    filter_upwards [coeFn_unitalRLOp1D_of_pos haT hpos (l1ConstOne a T), hcongr,
      ae_restrict_mem measurableSet_Ioo] with t h1 h2 ht
    rw [h1, h2, riemannLiouvilleIntegral_const hpos ht.1.le (1 : ℝ), smul_eq_mul, mul_one]

/-- Exact $L^1(a, T)$ norm of `unitalRLOp1D a T haT α (l1ConstOne a T)` for $\alpha \ge 0$:
$\|I_a^\alpha 1\|_{L^1(a, T)} = (T - a)^{\alpha + 1} / \Gamma(\alpha + 2)$. -/
theorem norm_unitalRLOp1D_l1ConstOne {a T : ℝ} (haT : a < T) {α : ℝ} (hα : 0 ≤ α) :
    ‖unitalRLOp1D a T haT α (l1ConstOne a T)‖ =
      (T - a) ^ (α + 1) / Real.Gamma (α + 2) := by
  rw [L1.norm_eq_integral_norm]
  have hα1 : 0 < α + 1 := by linarith
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos hα1
  have hcongr :
      (∫ t, ‖(unitalRLOp1D a T haT α (l1ConstOne a T) : ℝ → ℝ) t‖ ∂volume.restrict (Ioo a T)) =
        (Real.Gamma (α + 1))⁻¹ * ∫ t in Ioo a T, (t - a) ^ ((α + 1) - 1) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_unitalRLOp1D_l1ConstOne haT hα, ae_restrict_mem measurableSet_Ioo]
      with t ht hmem
    have hta : 0 < t - a := sub_pos.mpr hmem.1
    rw [ht, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hta _),
      abs_of_pos hG1, add_sub_cancel_right]
    ring
  rw [hcongr, integral_rpow_sub_Ioo hα1 haT.le,
    show α + 2 = (α + 1) + 1 by ring, Real.Gamma_add_one hα1.ne']
  field_simp [hG1.ne', hα1.ne']

/-- For $\alpha \ge 0$ and $a < T$, `unitalRLOp1D a T haT α (l1ConstOne a T)` has strictly positive
norm and is therefore nonzero in $L^1(a, T)$. -/
theorem norm_unitalRLOp1D_l1ConstOne_pos {a T : ℝ} (haT : a < T) {α : ℝ} (hα : 0 ≤ α) :
    0 < ‖unitalRLOp1D a T haT α (l1ConstOne a T)‖ := by
  rw [norm_unitalRLOp1D_l1ConstOne haT hα]
  exact div_pos (Real.rpow_pos_of_pos (sub_pos.mpr haT) _) (Real.Gamma_pos_of_pos (by linarith))

/-- For $\alpha \ge 0$ and $a < T$, `unitalRLOp1D a T haT α (l1ConstOne a T) ≠ 0`. -/
theorem unitalRLOp1D_l1ConstOne_ne_zero {a T : ℝ} (haT : a < T) {α : ℝ} (hα : 0 ≤ α) :
    unitalRLOp1D a T haT α (l1ConstOne a T) ≠ 0 :=
  norm_pos_iff.mp (norm_unitalRLOp1D_l1ConstOne_pos haT hα)

/-- Exact operator norm $\|I_a^\alpha\|_{\mathcal{B}(L^1(a, T))} = (T - a)^\alpha /
\Gamma(\alpha + 1)$ for all $\alpha \ge 0$, attained on decreasing indicator functions near the
left endpoint $a$. -/
theorem norm_unitalRLOp1D_eq {a T : ℝ} (haT : a < T) {α : ℝ} (hα : 0 ≤ α) :
    ‖unitalRLOp1D a T haT α‖ = (T - a) ^ α / Real.Gamma (α + 1) := by
  refine le_antisymm (norm_unitalRLOp1D_le haT hα) ?_
  rcases eq_or_lt_of_le hα with rfl | hpos
  · have hle := (unitalRLOp1D a T haT 0).le_opNorm (l1ConstOne a T)
    rw [unitalRLOp1D_zero, ContinuousLinearMap.id_apply, norm_l1ConstOne haT.le] at hle
    rw [unitalRLOp1D_zero]
    simp only [Real.rpow_zero, zero_add, Real.Gamma_one, div_one]
    exact (le_mul_iff_one_le_left (sub_pos.mpr haT)).mp hle
  · by_contra! hlt
    set C := ‖unitalRLOp1D a T haT α‖
    have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hL : 0 < T - a := sub_pos.mpr haT
    have hcont : ContinuousAt (fun δ : ℝ ↦ (T - a - δ) ^ α / Real.Gamma (α + 1)) 0 :=
      (((continuousAt_const.sub continuousAt_id).rpow continuousAt_const
        (Or.inl (by simpa using hL.ne'))).div_const _)
    have htend0 : Tendsto (fun δ : ℝ ↦ (T - a - δ) ^ α / Real.Gamma (α + 1))
        (𝓝 0) (𝓝 ((T - a) ^ α / Real.Gamma (α + 1))) := by simpa using hcont.tendsto
    obtain ⟨δ, hC_lt, hδ_pos, hδ_lt⟩ := (((tendsto_nhdsWithin_of_tendsto_nhds htend0).eventually
      (Ioi_mem_nhds hlt)).and (Ioo_mem_nhdsGT hL)).exists
    let μ := volume.restrict (Ioo a T)
    let g_fun : ℝ → ℝ := (Ioo a (a + δ)).indicator fun _ ↦ (1 : ℝ)
    have hg_mem : MemLp g_fun 1 μ :=
      memLp_one_iff_integrable.mpr ((integrable_const (1 : ℝ)).indicator measurableSet_Ioo)
    let g : Lp ℝ 1 μ := hg_mem.toLp g_fun
    have hsub_δ : Ioo a (a + δ) ⊆ Ioo a T := Ioo_subset_Ioo_right (by linarith)
    have hg_norm : ‖g‖ = δ := by
      rw [L1.norm_eq_integral_norm]
      have hc1 : (∫ t, ‖(g : ℝ → ℝ) t‖ ∂μ) = ∫ t, g_fun t ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hg_mem.coeFn_toLp] with t ht
        change ‖(hg_mem.toLp g_fun : ℝ → ℝ) t‖ = g_fun t
        rw [ht]; by_cases hm : t ∈ Ioo a (a + δ) <;> simp [g_fun, hm]
      rw [hc1, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub_δ,
        setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo]
      simp [max_eq_left hδ_pos.le]
    have hupper : ‖unitalRLOp1D a T haT α g‖ ≤ C * δ := by
      simpa [hg_norm] using (unitalRLOp1D a T haT α).le_opNorm g
    have hlower : ((T - a - δ) ^ α / Real.Gamma (α + 1)) * δ ≤ ‖unitalRLOp1D a T haT α g‖ := by
      rw [L1.norm_eq_integral_norm]
      have hc_rl := riemannLiouvilleIntegral_ae_congr haT hpos (L1.integrable_coeFn g)
        hg_mem.coeFn_toLp
      have heq_norm : (∫ t, ‖(unitalRLOp1D a T haT α g : ℝ → ℝ) t‖ ∂μ) =
          ∫ t in Ioo a T, riemannLiouvilleIntegral α a g_fun t := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_unitalRLOp1D_of_pos haT hpos g, hc_rl] with t h1 h2
        have hnn : 0 ≤ riemannLiouvilleIntegral α a g_fun t :=
          riemannLiouvilleIntegral_nonneg hpos fun s _ ↦ by
            by_cases hm : s ∈ Ioo a (a + δ) <;> simp [g_fun, hm]
        rw [h1, h2, Real.norm_eq_abs, abs_of_nonneg hnn]
      have hFub := rlKernel2D_integrable_and_bound (measurable_rlKernelFun α)
        (integrableOn_rlKernelFun hpos hL.le) (memLp_one_iff_integrable.mp hg_mem)
      have hlhs : (∫ t in Ioo a T, riemannLiouvilleIntegral α a g_fun t) =
          ∫ p, rlKernel2D (rlKernelFun α) g_fun p ∂(μ.prod μ) := by
        rw [integral_prod _ hFub.1]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have hsub : Ioo a t ⊆ Ioo a T := Ioo_subset_Ioo_right ht.2.le
        have hs_eq : (∫ s, rlKernel2D (rlKernelFun α) g_fun (t, s) ∂μ) =
            ∫ s, (Ioo a t).indicator (fun s ↦ rlKernelFun α (t - s) * g_fun s) s ∂μ := by
          refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          by_cases hst : s < t
          · have hm : s ∈ Ioo a t := ⟨hs.1, hst⟩
            simp [rlKernel2D, hst, indicator_of_mem hm]
          · simp [rlKernel2D, hst]
        rw [hs_eq, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict_of_subset hsub, riemannLiouvilleIntegral_def]
        exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by simp [rlKernelFun, smul_eq_mul]
      have hrhs : (∫ p, rlKernel2D (rlKernelFun α) g_fun p ∂(μ.prod μ)) =
          ∫ s in Ioo a (a + δ), ((T - s) ^ α / Real.Gamma (α + 1)) := by
        rw [← integral_prod_swap,
          integral_prod (fun z : ℝ × ℝ ↦ rlKernel2D (rlKernelFun α) g_fun z.swap) hFub.1.swap,
          ← Measure.restrict_restrict_of_subset hsub_δ,
          ← integral_indicator measurableSet_Ioo (f := fun s ↦ (T - s) ^ α / Real.Gamma (α + 1))]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        by_cases hsd : s ∈ Ioo a (a + δ)
        · have hsub : Ioo s T ⊆ Ioo a T := Ioo_subset_Ioo_left hs.1.le
          have ht_eq : (∫ t, rlKernel2D (rlKernelFun α) g_fun (t, s) ∂μ) =
              ∫ t, (Ioo s T).indicator (fun t ↦ rlKernelFun α (t - s)) t ∂μ := by
            refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
            by_cases hst : s < t
            · have hm : t ∈ Ioo s T := ⟨hst, ht.2⟩
              simp [rlKernel2D, g_fun, hsd, hst, indicator_of_mem hm]
            · simp [rlKernel2D, hst]
          have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hpos
          change (∫ t, rlKernel2D (rlKernelFun α) g_fun (t, s) ∂μ) = _
          rw [ht_eq, integral_indicator measurableSet_Ioo,
            Measure.restrict_restrict_of_subset hsub, indicator_of_mem hsd]
          have hk_eq : (∫ t in Ioo s T, rlKernelFun α (t - s)) =
              (Real.Gamma α)⁻¹ * ∫ t in Ioo s T, (t - s) ^ (α - 1) := by
            rw [← integral_const_mul]
            exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
              simp [rlKernelFun, div_eq_inv_mul]
          rw [hk_eq, integral_rpow_sub_Ioo hpos hs.2.le, Real.Gamma_add_one hpos.ne']
          field_simp [hpos.ne', hG.ne']
        · simp [rlKernel2D, g_fun, hsd]
      rw [heq_norm, hlhs, hrhs]
      have hconst_int : ∫ _ in Ioo a (a + δ), ((T - a - δ) ^ α / Real.Gamma (α + 1)) =
          ((T - a - δ) ^ α / Real.Gamma (α + 1)) * δ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, Real.volume_real_Ioo]
        simp [max_eq_left hδ_pos.le]
      rw [← hconst_int]
      refine setIntegral_mono_on (integrableOn_const (by simp)) ?_ measurableSet_Ioo fun s hs ↦ ?_
      · have hcont_on : ContinuousOn (fun s ↦ (T - s) ^ α / Real.Gamma (α + 1))
            (Icc a (a + δ)) :=
          (((continuousOn_const (s := Icc a (a + δ))).sub continuousOn_id).rpow_const fun s hs ↦
            Or.inl (by change T - s ≠ 0; linarith [hs.2])).div_const _
        exact hcont_on.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      · exact div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (by linarith) (by linarith [hs.2]) hpos.le) hG1.le
    exact (not_lt_of_ge (hlower.trans hupper)) (mul_lt_mul_of_pos_right hC_lt hδ_pos)

/-! ### Semigroup Law, Continuity, Positivity, Injectivity, and Shift Conjugation -/

/-- **Fractional semigroup / index law** for `unitalRLOp1D` on `[0, ∞)`:
for all $\alpha \ge 0$ and $\beta \ge 0$,
$I_a^{\alpha + \beta} = I_a^\alpha \circ I_a^\beta$ in $\mathcal{B}(L^1(a, T))$. -/
theorem unitalRLOp1D_add {a T : ℝ} (haT : a < T) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    unitalRLOp1D a T haT (α + β) =
      (unitalRLOp1D a T haT α).comp (unitalRLOp1D a T haT β) := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simp
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simp
  have hαβ_pos : 0 < α + β := add_pos hα_pos hβ_pos
  let μ := volume.restrict (Ioo a T)
  have hdense := BoundedContinuousFunction.toLp_denseRange (E := ℝ) (p := 1) μ ℝ ENNReal.one_ne_top
  refine ContinuousLinearMap.ext fun f ↦ ?_
  refine hdense.induction_on f (isClosed_eq
    (unitalRLOp1D a T haT (α + β)).continuous
    ((unitalRLOp1D a T haT α).comp (unitalRLOp1D a T haT β)).continuous) fun g ↦ ?_
  rw [Lp.ext_iff]
  have htoLp := BoundedContinuousFunction.coeFn_toLp 1 μ ℝ g
  have hc_ab := riemannLiouvilleIntegral_ae_congr haT hαβ_pos
    (L1.integrable_coeFn (BoundedContinuousFunction.toLp 1 μ ℝ g)) htoLp
  have hc_b := riemannLiouvilleIntegral_ae_congr haT hβ_pos
    (L1.integrable_coeFn (BoundedContinuousFunction.toLp 1 μ ℝ g)) htoLp
  have hb_coe := coeFn_unitalRLOp1D_of_pos haT hβ_pos (BoundedContinuousFunction.toLp 1 μ ℝ g)
  have hc_a := riemannLiouvilleIntegral_ae_congr haT hα_pos
    (L1.integrable_coeFn (unitalRLOp1D a T haT β (BoundedContinuousFunction.toLp 1 μ ℝ g)))
    (hb_coe.trans hc_b)
  filter_upwards [coeFn_unitalRLOp1D_of_pos haT hαβ_pos (BoundedContinuousFunction.toLp 1 μ ℝ g),
    hc_ab,
    coeFn_unitalRLOp1D_of_pos haT hα_pos
      (unitalRLOp1D a T haT β (BoundedContinuousFunction.toLp 1 μ ℝ g)),
    hc_a, ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3 h4 ht
  rw [ContinuousLinearMap.comp_apply, h1, h2, h3, h4,
    riemannLiouvilleIntegral_riemannLiouvilleIntegral hα_pos hβ_pos g.continuous.continuousOn
      (Ioo_subset_Icc_self ht)]

/-- Commutativity of `unitalRLOp1D` across nonnegative fractional orders $\alpha, \beta \ge 0$. -/
theorem unitalRLOp1D_comm {a T : ℝ} (haT : a < T) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (unitalRLOp1D a T haT α).comp (unitalRLOp1D a T haT β) =
      (unitalRLOp1D a T haT β).comp (unitalRLOp1D a T haT α) := by
  rw [← unitalRLOp1D_add haT hα hβ, add_comm, unitalRLOp1D_add haT hβ hα]

/-- **Operator-norm continuity** of `α ↦ unitalRLOp1D a T haT α` on `(0, ∞)`. -/
theorem continuousOn_unitalRLOp1D (a T : ℝ) (haT : a < T) :
    ContinuousOn (unitalRLOp1D a T haT) (Ioi 0) := by
  refine continuousOn_of_forall_continuousAt fun α₀ hα₀ ↦ ?_
  replace hα₀ : 0 < α₀ := mem_Ioi.mp hα₀
  let L := T - a
  have hL : 0 < L := sub_pos.mpr haT
  have hGamma_cont : ContinuousOn (fun α : ℝ ↦ (Real.Gamma α)⁻¹) (Icc (α₀ / 2) (2 * α₀)) := by
    refine ContinuousOn.inv₀ (fun α hα ↦ ?_)
      (fun α hα ↦ (Real.Gamma_pos_of_pos (by linarith [hα.1])).ne')
    exact (Real.differentiableAt_Gamma fun m _ ↦ by
      linarith [hα.1, neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) m)]
      ).continuousAt.continuousWithinAt
  obtain ⟨C, hC_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hGamma_cont
  have hC_pos : 0 ≤ C := (norm_nonneg _).trans (hC_bd α₀ ⟨by linarith, by linarith⟩)
  let dom : ℝ → ℝ := fun u ↦ 2 * C * (u ^ (α₀ / 2 - 1) + u ^ (2 * α₀ - 1))
  have hdom_int : Integrable dom (volume.restrict (Ioo 0 L)) := by
    have h1 : Integrable (fun u : ℝ ↦ (u - 0) ^ (α₀ / 2 - 1)) (volume.restrict (Ioo 0 L)) :=
      integrableOn_rpow_sub_Ioo (by linarith) hL.le
    have h2 : Integrable (fun u : ℝ ↦ (u - 0) ^ (2 * α₀ - 1)) (volume.restrict (Ioo 0 L)) :=
      integrableOn_rpow_sub_Ioo (by linarith) hL.le
    exact ((by simpa using h1 : Integrable (fun u : ℝ ↦ u ^ (α₀ / 2 - 1)) _).add
      (by simpa using h2 : Integrable (fun u : ℝ ↦ u ^ (2 * α₀ - 1)) _)).const_mul (2 * C)
  have hkey_tendsto : Tendsto
      (fun α ↦ ∫ u in Ioo 0 L, ‖rlKernelFun α u - rlKernelFun α₀ u‖) (𝓝 α₀) (𝓝 0) := by
    have hcont : ContinuousAt
        (fun α ↦ ∫ u in Ioo 0 L, ‖rlKernelFun α u - rlKernelFun α₀ u‖) α₀ := by
      refine continuousAt_of_dominated (F := fun α u ↦ ‖rlKernelFun α u - rlKernelFun α₀ u‖)
        (bound := dom) ?_ ?_ hdom_int ?_
      · exact Eventually.of_forall fun α ↦
          ((measurable_rlKernelFun α).sub (measurable_rlKernelFun α₀)).norm.aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhds (by linarith : α₀ / 2 < α₀) (by linarith : α₀ < 2 * α₀)]
          with α hα
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hterm : ∀ β ∈ Icc (α₀ / 2) (2 * α₀),
            ‖rlKernelFun β u‖ ≤ C * (u ^ (α₀ / 2 - 1) + u ^ (2 * α₀ - 1)) := by
          intro β hβ
          have hrpow_le : u ^ (β - 1) ≤ u ^ (α₀ / 2 - 1) + u ^ (2 * α₀ - 1) := by
            rcases le_or_gt u 1 with hu1 | hu1
            · have hle : u ^ (β - 1) ≤ u ^ (α₀ / 2 - 1) :=
                Real.rpow_le_rpow_of_exponent_ge hu.1 hu1 (by linarith [hβ.1])
              linarith [Real.rpow_pos_of_pos hu.1 (2 * α₀ - 1)]
            · have hle : u ^ (β - 1) ≤ u ^ (2 * α₀ - 1) :=
                Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith [hβ.2])
              linarith [Real.rpow_pos_of_pos hu.1 (α₀ / 2 - 1)]
          rw [rlKernelFun, div_eq_mul_inv, norm_mul,
            Real.norm_eq_abs (u ^ _), abs_of_pos (Real.rpow_pos_of_pos hu.1 _), mul_comm]
          exact mul_le_mul (hC_bd β hβ) hrpow_le (Real.rpow_pos_of_pos hu.1 _).le hC_pos
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        calc ‖rlKernelFun α u - rlKernelFun α₀ u‖
            ≤ ‖rlKernelFun α u‖ + ‖rlKernelFun α₀ u‖ := norm_sub_le _ _
          _ ≤ C * (u ^ (α₀ / 2 - 1) + u ^ (2 * α₀ - 1)) +
                C * (u ^ (α₀ / 2 - 1) + u ^ (2 * α₀ - 1)) :=
              add_le_add (hterm α (Ioo_subset_Icc_self hα)) (hterm α₀ ⟨by linarith, by linarith⟩)
          _ = dom u := by dsimp only [dom]; ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        refine ContinuousAt.norm (ContinuousAt.sub ?_ continuousAt_const)
        refine ContinuousAt.div
          (continuousAt_const.rpow (continuousAt_id.sub continuousAt_const) (Or.inl hu.1.ne'))
          ((Real.differentiableAt_Gamma fun m _ ↦ by
            linarith [neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) m)]).continuousAt)
          (Real.Gamma_pos_of_pos hα₀).ne'
    simpa using hcont.tendsto
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    ((hkey_tendsto.eventually (gt_mem_nhds hε)).and (Ioi_mem_nhds hα₀))
  refine ⟨δ, hδ_pos, fun {α} hα_dist ↦ ?_⟩
  obtain ⟨h_int_lt, hα_pos⟩ := hδ hα_dist
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _
    (integral_nonneg fun _ ↦ norm_nonneg _) fun f ↦ ?_) h_int_lt
  have hFub_diff := rlKernel2D_integrable_and_bound
    ((measurable_rlKernelFun α).sub (measurable_rlKernelFun α₀))
    ((integrableOn_rlKernelFun hα_pos hL.le).sub (integrableOn_rlKernelFun hα₀ hL.le))
    (L1.integrable_coeFn f)
  have hf_α := riemannLiouvilleIntegral_memLp_and_bound haT hα_pos (L1.integrable_coeFn f)
  have hf_α₀ := riemannLiouvilleIntegral_memLp_and_bound haT hα₀ (L1.integrable_coeFn f)
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  have hcongr : (∫ t, ‖((unitalRLOp1D a T haT α - unitalRLOp1D a T haT α₀) f : ℝ → ℝ) t‖
      ∂volume.restrict (Ioo a T)) =
      ∫ t in Ioo a T, ‖∫ s in Ioo a t,
        (rlKernelFun α (t - s) - rlKernelFun α₀ (t - s)) * (f : ℝ → ℝ) s‖ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (unitalRLOp1D a T haT α f) (unitalRLOp1D a T haT α₀ f),
      coeFn_unitalRLOp1D_of_pos haT hα_pos f, coeFn_unitalRLOp1D_of_pos haT hα₀ f,
      hf_α.1, hf_α₀.1] with t hsub h1 h2 hint1 hint2
    rw [sub_apply, hsub, Pi.sub_apply, h1, h2,
      riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_sub hint1 hint2]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
      simp only [rlKernelFun, smul_eq_mul, sub_mul]
  rw [hcongr]; exact hFub_diff.2.2.2

/-- **Positivity preservation** for `unitalRLOp1D`: if $f \ge 0$ almost everywhere on $(a, T)$ and
$\alpha \ge 0$, then $I_a^\alpha f \ge 0$ almost everywhere on $(a, T)$. -/
theorem unitalRLOp1D_nonneg_ae {a T : ℝ} (haT : a < T) {α : ℝ} (hα : 0 ≤ α)
    {f : Lp ℝ 1 (volume.restrict (Ioo a T))}
    (hf : ∀ᵐ t ∂volume.restrict (Ioo a T), 0 ≤ (f : ℝ → ℝ) t) :
    ∀ᵐ t ∂volume.restrict (Ioo a T), 0 ≤ (unitalRLOp1D a T haT α f : ℝ → ℝ) t := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · simpa using hf
  · have hcongr := riemannLiouvilleIntegral_ae_congr haT hpos (L1.integrable_coeFn f)
      (hf.mono fun _ hs ↦ (max_eq_right hs).symm)
    filter_upwards [coeFn_unitalRLOp1D_of_pos haT hpos f, hcongr] with t h1 h2
    rw [h1, h2]
    exact riemannLiouvilleIntegral_nonneg hpos fun _ _ ↦ le_max_left 0 _

/-- **Injectivity of `unitalRLOp1D` in the fractional order $\alpha$ on `[0, ∞)`**:
if $I_a^\alpha = I_a^\beta$ as operators on $L^1(a, T)$ for $\alpha, \beta \ge 0$, then
$\alpha = \beta$. -/
theorem unitalRLOp1D_injective_nonneg {a T : ℝ} (haT : a < T) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : unitalRLOp1D a T haT α = unitalRLOp1D a T haT β) : α = β := by
  have hae : (fun t ↦ (t - a) ^ α / Real.Gamma (α + 1)) =ᵐ[volume.restrict (Ioo a T)]
      fun t ↦ (t - a) ^ β / Real.Gamma (β + 1) := by
    have hc1 := coeFn_unitalRLOp1D_l1ConstOne haT hα
    rw [congrArg (· (l1ConstOne a T)) h] at hc1
    exact hc1.symm.trans (coeFn_unitalRLOp1D_l1ConstOne haT hβ)
  have hcont : ∀ γ : ℝ, ContinuousOn (fun t : ℝ ↦ (t - a) ^ γ / Real.Gamma (γ + 1)) (Ioo a T) :=
    fun γ ↦ (((continuousOn_id (s := Ioo a T)).sub continuousOn_const).rpow_const fun _ ht ↦
      Or.inl (sub_pos.mpr ht.1).ne').div_const _
  have heqOn := Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (hcont α) (hcont β)
  let L := T - a
  have hL : 0 < L := sub_pos.mpr haT
  have heq1 : (L / 2) ^ α / Real.Gamma (α + 1) = (L / 2) ^ β / Real.Gamma (β + 1) := by
    simpa [show a + L / 2 - a = L / 2 by ring] using
      heqOn (x := a + L / 2) ⟨by linarith, by dsimp [L]; linarith⟩
  have heq2 : (L / 4) ^ α / Real.Gamma (α + 1) = (L / 4) ^ β / Real.Gamma (β + 1) := by
    simpa [show a + L / 4 - a = L / 4 by ring] using
      heqOn (x := a + L / 4) ⟨by linarith, by dsimp [L]; linarith⟩
  have hratio : ∀ {γ : ℝ}, Real.Gamma (γ + 1) ≠ 0 →
      ((L / 2) ^ γ / Real.Gamma (γ + 1)) / ((L / 4) ^ γ / Real.Gamma (γ + 1)) = (2 : ℝ) ^ γ := by
    intro γ hGγ
    have htwo : (L / 2) / (L / 4) = 2 := by field_simp [hL.ne']; norm_num
    rw [div_div_div_cancel_right₀ hGγ, ← Real.div_rpow (by positivity) (by positivity), htwo]
  have hdiv : ((L / 2) ^ α / Real.Gamma (α + 1)) / ((L / 4) ^ α / Real.Gamma (α + 1)) =
      ((L / 2) ^ β / Real.Gamma (β + 1)) / ((L / 4) ^ β / Real.Gamma (β + 1)) := by
    rw [heq1, heq2]
  rw [hratio (Real.Gamma_pos_of_pos (by linarith)).ne',
    hratio (Real.Gamma_pos_of_pos (by linarith)).ne'] at hdiv
  exact (Real.rpow_right_inj zero_lt_two (by norm_num)).mp hdiv

/-- **Injectivity of the first-order Riemann–Liouville integral $I_a^1$** on $L^1(a, T)$. -/
theorem unitalRLOp1D_one_injective (a T : ℝ) (haT : a < T) :
    Function.Injective (unitalRLOp1D a T haT 1) := by
  let μ := volume.restrict (Ioo a T)
  change Function.Injective (unitalRLOp1D a T haT 1).toLinearMap
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro f hf_ker
  replace hf_ker : unitalRLOp1D a T haT 1 f = 0 := LinearMap.mem_ker.mp hf_ker
  rw [Lp.eq_zero_iff_ae_eq_zero]
  let g : ℝ → ℝ := (Ioo a T).indicator (f : ℝ → ℝ)
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (L1.integrable_coeFn f)
  have hrl_eq : ∀ t ∈ Icc a T,
      ∫ s in Ioo a t, g s = riemannLiouvilleIntegral 1 a (f : ℝ → ℝ) t := fun t ht ↦ by
    rw [riemannLiouvilleIntegral_one]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ hs ↦
      indicator_of_mem (Ioo_subset_Ioo_right ht.2 hs) _
  have hcont_prim : ContinuousOn (fun t ↦ ∫ s in Ioo a t, g s) (Icc a T) :=
    (intervalIntegral.continuous_primitive (fun _ _ ↦ hg_int.intervalIntegrable) a
      ).continuousOn.congr fun t ht ↦ by
        change ∫ s in Ioo a t, g s = ∫ x in a..t, g x
        rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
  have hf_zero_ae : (unitalRLOp1D a T haT 1 f : ℝ → ℝ) =ᵐ[μ] 0 := by
    rw [hf_ker]; exact Lp.coeFn_zero ℝ 1 μ
  have hae_zero : (fun t ↦ ∫ s in Ioo a t, g s) =ᵐ[μ] 0 := by
    filter_upwards [coeFn_unitalRLOp1D_of_pos haT zero_lt_one f,
      hf_zero_ae, ae_restrict_mem measurableSet_Ioo] with t h1 h2 ht
    change ∫ s in Ioo a t, g s = 0
    rw [hrl_eq t (Ioo_subset_Icc_self ht), ← h1, h2, Pi.zero_apply]
  have heqOn_open : EqOn (fun t ↦ ∫ s in Ioo a t, g s) 0 (Ioo a T) :=
    Measure.eqOn_open_of_ae_eq hae_zero isOpen_Ioo (hcont_prim.mono Ioo_subset_Icc_self)
      continuousOn_const
  have hIic : ∀ c : ℝ, ∫ s in Iic c, (f : ℝ → ℝ) s ∂μ = 0 := by
    intro c
    rw [Measure.restrict_restrict measurableSet_Iic]
    rcases le_or_gt c a with hca | hac
    · have hemp : Iic c ∩ Ioo a T = ∅ := by
        ext s; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false]
        intro ⟨h1, h2, _⟩; linarith
      rw [hemp, setIntegral_empty]
    · let t := min c T
      have ht_Icc : t ∈ Icc a T := ⟨le_min hac.le haT.le, min_le_right c T⟩
      have hinter : Iic c ∩ Ioo a T = Ioc a t \ {T} := by
        ext s; simp only [mem_inter_iff, mem_Iic, mem_Ioo, Set.mem_sdiff, mem_Ioc,
          mem_singleton_iff, t, le_min_iff]
        exact ⟨fun ⟨hsc, has, hsT⟩ ↦ ⟨⟨has, hsc, hsT.le⟩, hsT.ne⟩,
          fun ⟨⟨has, hsc, hsT⟩, hne⟩ ↦ ⟨hsc, has, lt_of_le_of_ne hsT hne⟩⟩
      have hae_set : (Iic c ∩ Ioo a T : Set ℝ) =ᵐ[volume] Ioo a t := by
        rw [hinter]
        exact (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (by simp))).trans
          Ioo_ae_eq_Ioc.symm
      rw [setIntegral_congr_set hae_set,
        setIntegral_congr_fun measurableSet_Ioo fun _ hs ↦
          (indicator_of_mem (Ioo_subset_Ioo_right ht_Icc.2 hs) _).symm]
      rcases eq_or_lt_of_le ht_Icc.1 with hta | hat
      · rw [← hta, Ioo_self, setIntegral_empty]
      · rcases eq_or_lt_of_le ht_Icc.2 with htT | htT
        · rw [htT]
          have hcl_pt : T ∈ closure (Ioo a T) := by
            rw [closure_Ioo haT.ne]; exact ⟨haT.le, le_rfl⟩
          have : (𝓝[Ioo a T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl_pt
          exact tendsto_nhds_unique ((hcont_prim T ⟨haT.le, le_rfl⟩).mono Ioo_subset_Icc_self)
            (tendsto_const_nhds.congr'
              (eventually_nhdsWithin_of_forall fun _ hy ↦ (heqOn_open hy).symm))
        · exact heqOn_open ⟨hat, htT⟩
  have h_all : ∀ s, MeasurableSet s → ∫ x in s, (f : ℝ → ℝ) x ∂μ = 0 := by
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter
      (borel_eq_generateFrom_Iic ℝ) isPiSystem_Iic with
    | empty => simp
    | basic u hu => rcases mem_range.mp hu with ⟨c, rfl⟩; exact hIic c
    | compl u hu ih =>
        have huniv : ∫ x, (f : ℝ → ℝ) x ∂μ = 0 := by
          have heq_univ : μ.restrict (Iic T) = μ := by
            ext s hs'
            rw [Measure.restrict_apply hs', Measure.restrict_apply hs',
              Measure.restrict_apply (hs'.inter measurableSet_Iic)]
            congr 1; ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo]
            exact ⟨fun ⟨⟨hxs, _⟩, hxa, hxT⟩ ↦ ⟨hxs, hxa, hxT⟩,
              fun ⟨hxs, hxa, hxT⟩ ↦ ⟨⟨hxs, hxT.le⟩, hxa, hxT⟩⟩
          simpa [heq_univ] using hIic T
        have hadd := integral_add_compl hu (L1.integrable_coeFn f)
        linarith
    | iUnion g_seq hdisj hmeas ih =>
        rw [integral_iUnion hmeas hdisj (L1.integrable_coeFn f).integrableOn,
          show (fun n ↦ ∫ x in g_seq n, (f : ℝ → ℝ) x ∂μ) = fun _ ↦ 0 from funext ih, tsum_zero]
  exact Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero (L1.integrable_coeFn f)
    fun s hs _ ↦ h_all s hs

private lemma measurePreserving_sub_const_Ioo (a T : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ x - a)
      (volume.restrict (Ioo a T)) (volume.restrict (Ioo 0 (T - a))) := by
  have hfn : (fun x : ℝ ↦ x - a) = fun x : ℝ ↦ x + (-a) := by ext x; exact sub_eq_add_neg x a
  have hpre : (fun x : ℝ ↦ x + (-a)) ⁻¹' Ioo 0 (T - a) = Ioo a T := by
    ext x; simp only [mem_preimage, mem_Ioo, ← sub_eq_add_neg]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [hfn, ← hpre]
  exact (measurePreserving_add_right volume (-a)).restrict_preimage_emb
    (Homeomorph.addRight (-a)).isClosedEmbedding.measurableEmbedding (Ioo 0 (T - a))

private lemma measurePreserving_add_const_Ioo (a T : ℝ) :
    MeasurePreserving (fun y : ℝ ↦ y + a)
      (volume.restrict (Ioo 0 (T - a))) (volume.restrict (Ioo a T)) := by
  have hpre : (fun y : ℝ ↦ y + a) ⁻¹' Ioo a T = Ioo 0 (T - a) := by
    ext y; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [← hpre]
  exact (measurePreserving_add_right volume a).restrict_preimage_emb
    (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding (Ioo a T)

/-- Isometric linear equivalence $\mathcal{S} : L^1(0, T - a) \simeq_{1} L^1(a, T)$ induced by
right-translation $(\mathcal{S} g)(x) = g(x - a)$ with inverse $(\mathcal{S}^{-1} h)(y) =
h(y + a)$. -/
noncomputable def shiftL1Equiv (a T : ℝ) (_haT : a < T) :
    Lp ℝ 1 (volume.restrict (Ioo 0 (T - a))) ≃ₗᵢ[ℝ]
      Lp ℝ 1 (volume.restrict (Ioo a T)) where
  toLinearMap := Lp.compMeasurePreservingₗ ℝ (fun x : ℝ ↦ x - a)
    (measurePreserving_sub_const_Ioo a T)
  invFun := Lp.compMeasurePreservingₗ ℝ (fun y : ℝ ↦ y + a)
    (measurePreserving_add_const_Ioo a T)
  left_inv g := by
    rw [Lp.ext_iff]
    have h1 := Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving (fun x : ℝ ↦ x - a) (measurePreserving_sub_const_Ioo a T) g)
      (measurePreserving_add_const_Ioo a T)
    have h2 : (fun y : ℝ ↦
        (Lp.compMeasurePreserving (fun x : ℝ ↦ x - a) (measurePreserving_sub_const_Ioo a T) g :
          ℝ → ℝ) (y + a)) =ᵐ[volume.restrict (Ioo 0 (T - a))]
        fun y ↦ (g : ℝ → ℝ) (y + a - a) :=
      (measurePreserving_add_const_Ioo a T).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving g (measurePreserving_sub_const_Ioo a T))
    filter_upwards [h1, h2] with y hy1 hy2
    change (Lp.compMeasurePreserving (fun y : ℝ ↦ y + a) (measurePreserving_add_const_Ioo a T)
      (Lp.compMeasurePreserving (fun x : ℝ ↦ x - a) (measurePreserving_sub_const_Ioo a T) g) :
        ℝ → ℝ) y = (g : ℝ → ℝ) y
    rw [hy1, Function.comp_apply, hy2, add_sub_cancel_right]
  right_inv h := by
    rw [Lp.ext_iff]
    have h1 := Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving (fun y : ℝ ↦ y + a) (measurePreserving_add_const_Ioo a T) h)
      (measurePreserving_sub_const_Ioo a T)
    have h2 : (fun x : ℝ ↦
        (Lp.compMeasurePreserving (fun y : ℝ ↦ y + a) (measurePreserving_add_const_Ioo a T) h :
          ℝ → ℝ) (x - a)) =ᵐ[volume.restrict (Ioo a T)]
        fun x ↦ (h : ℝ → ℝ) (x - a + a) :=
      (measurePreserving_sub_const_Ioo a T).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving h (measurePreserving_add_const_Ioo a T))
    filter_upwards [h1, h2] with x hx1 hx2
    change (Lp.compMeasurePreserving (fun x : ℝ ↦ x - a) (measurePreserving_sub_const_Ioo a T)
      (Lp.compMeasurePreserving (fun y : ℝ ↦ y + a) (measurePreserving_add_const_Ioo a T) h) :
        ℝ → ℝ) x = (h : ℝ → ℝ) x
    rw [hx1, Function.comp_apply, hx2, sub_add_cancel]
  norm_map' g := Lp.norm_compMeasurePreserving g (measurePreserving_sub_const_Ioo a T)

/-- Almost-everywhere evaluation formula for `shiftL1Equiv`:
$(\mathcal{S} g)(x) = g(x - a)$ for a.e. $x \in (a, T)$. -/
theorem coeFn_shiftL1Equiv (a T : ℝ) (haT : a < T)
    (g : Lp ℝ 1 (volume.restrict (Ioo 0 (T - a)))) :
    (shiftL1Equiv a T haT g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a T)] fun x ↦ (g : ℝ → ℝ) (x - a) :=
  Lp.coeFn_compMeasurePreserving g (measurePreserving_sub_const_Ioo a T)

/-- Almost-everywhere evaluation formula for `(shiftL1Equiv a T haT).symm`:
$(\mathcal{S}^{-1} h)(y) = h(y + a)$ for a.e. $y \in (0, T - a)$. -/
theorem coeFn_shiftL1Equiv_symm (a T : ℝ) (haT : a < T)
    (h : Lp ℝ 1 (volume.restrict (Ioo a T))) :
    ((shiftL1Equiv a T haT).symm h : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 (T - a))]
      fun y ↦ (h : ℝ → ℝ) (y + a) :=
  Lp.coeFn_compMeasurePreserving h (measurePreserving_add_const_Ioo a T)

/-- `shiftL1Equiv` maps `l1ConstOne 0 (T - a)` to `l1ConstOne a T`. -/
@[simp] theorem shiftL1Equiv_l1ConstOne (a T : ℝ) (haT : a < T) :
    shiftL1Equiv a T haT (l1ConstOne 0 (T - a)) = l1ConstOne a T := by
  rw [Lp.ext_iff]
  have hae : (fun x : ℝ ↦ (l1ConstOne 0 (T - a) : ℝ → ℝ) (x - a)) =ᵐ[volume.restrict (Ioo a T)]
      fun _ ↦ (1 : ℝ) :=
    (measurePreserving_sub_const_Ioo a T).quasiMeasurePreserving.ae_eq_comp
      (coeFn_l1ConstOne 0 (T - a))
  exact (coeFn_shiftL1Equiv a T haT (l1ConstOne 0 (T - a))).trans
    (hae.trans (coeFn_l1ConstOne a T).symm)

/-- `(shiftL1Equiv a T haT).symm` maps `l1ConstOne a T` to `l1ConstOne 0 (T - a)`. -/
@[simp] theorem shiftL1Equiv_symm_l1ConstOne (a T : ℝ) (haT : a < T) :
    (shiftL1Equiv a T haT).symm (l1ConstOne a T) = l1ConstOne 0 (T - a) := by
  apply (shiftL1Equiv a T haT).injective
  simp

/-- Translation intertwining for `unitalRLOp1D`:
$\mathcal{S} (I_0^\alpha g) = I_a^\alpha (\mathcal{S} g)$ for every $g \in L^1(0, T - a)$ and
$\alpha \in \mathbb{R}$. -/
theorem shiftL1Equiv_unitalRLOp1D (a T : ℝ) (haT : a < T) (α : ℝ)
    (g : Lp ℝ 1 (volume.restrict (Ioo 0 (T - a)))) :
    shiftL1Equiv a T haT (unitalRLOp1D 0 (T - a) (sub_pos.mpr haT) α g) =
      unitalRLOp1D a T haT α (shiftL1Equiv a T haT g) := by
  rcases lt_trichotomy α 0 with hneg | rfl | hpos
  · simp [unitalRLOp1D_of_neg _ _ _ hneg]
  · simp
  · rw [Lp.ext_iff]
    have hL : 0 < T - a := sub_pos.mpr haT
    have h1 := coeFn_shiftL1Equiv a T haT (unitalRLOp1D 0 (T - a) hL α g)
    have h2 : (fun x : ℝ ↦ (unitalRLOp1D 0 (T - a) hL α g : ℝ → ℝ) (x - a))
        =ᵐ[volume.restrict (Ioo a T)]
        fun x ↦ riemannLiouvilleIntegral α 0 (g : ℝ → ℝ) (x - a) :=
      (measurePreserving_sub_const_Ioo a T).quasiMeasurePreserving.ae_eq_comp
        (coeFn_unitalRLOp1D_of_pos hL hpos g)
    have h3 := coeFn_unitalRLOp1D_of_pos haT hpos (shiftL1Equiv a T haT g)
    have h4 := riemannLiouvilleIntegral_ae_congr haT hpos
      (L1.integrable_coeFn (shiftL1Equiv a T haT g))
      (coeFn_shiftL1Equiv a T haT g)
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
    rw [hx1, hx2, hx3, hx4]
    have htr := riemannLiouvilleIntegral_comp_sub_right α 0 a (g : ℝ → ℝ) (x - a)
    simpa [zero_add, sub_add_cancel] using htr.symm

/-- Conjugation formula $I_a^\alpha = \mathcal{S} \circ I_0^\alpha \circ \mathcal{S}^{-1}$ on
$L^1(a, T)$. -/
theorem unitalRLOp1D_eq_conj_shiftL1Equiv (a T : ℝ) (haT : a < T) (α : ℝ)
    (h : Lp ℝ 1 (volume.restrict (Ioo a T))) :
    unitalRLOp1D a T haT α h =
      shiftL1Equiv a T haT
        (unitalRLOp1D 0 (T - a) (sub_pos.mpr haT) α ((shiftL1Equiv a T haT).symm h)) := by
  rw [shiftL1Equiv_unitalRLOp1D, LinearIsometryEquiv.apply_symm_apply]

/-! ### Complex 1D Riemann–Liouville Operator Family and Positivity / Real-Part Splitting -/

/-- Continuous $\mathbb{R}$-linear real-part projection $f \mapsto \mathrm{Re}(f)$ from
$L^1(\mu, \mathbb{C})$ to $L^1(\mu, \mathbb{R})$. -/
noncomputable def l1ComplexRe {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    Lp ℂ 1 μ →L[ℝ] Lp ℝ 1 μ :=
  Complex.reCLM.compLpL 1 μ

/-- Definitional unfolding of `l1ComplexRe`. -/
theorem l1ComplexRe_def {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    l1ComplexRe μ = Complex.reCLM.compLpL 1 μ := by rfl

/-- Almost-everywhere evaluation of `l1ComplexRe`: $(\mathrm{Re}\,f)(x) = (f(x)).\mathrm{re}$. -/
theorem coeFn_l1ComplexRe {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : Lp ℂ 1 μ) :
    (l1ComplexRe μ f : X → ℝ) =ᵐ[μ] fun x ↦ (f x).re :=
  Complex.reCLM.coeFn_compLpL f

/-- Continuous $\mathbb{R}$-linear imaginary-part projection $f \mapsto \mathrm{Im}(f)$ from
$L^1(\mu, \mathbb{C})$ to $L^1(\mu, \mathbb{R})$. -/
noncomputable def l1ComplexIm {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    Lp ℂ 1 μ →L[ℝ] Lp ℝ 1 μ :=
  Complex.imCLM.compLpL 1 μ

/-- Definitional unfolding of `l1ComplexIm`. -/
theorem l1ComplexIm_def {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    l1ComplexIm μ = Complex.imCLM.compLpL 1 μ := by rfl

/-- Almost-everywhere evaluation of `l1ComplexIm`: $(\mathrm{Im}\,f)(x) = (f(x)).\mathrm{im}$. -/
theorem coeFn_l1ComplexIm {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : Lp ℂ 1 μ) :
    (l1ComplexIm μ f : X → ℝ) =ᵐ[μ] fun x ↦ (f x).im :=
  Complex.imCLM.coeFn_compLpL f

/-- Continuous $\mathbb{R}$-linear real-to-complex embedding
$g \mapsto (x \mapsto (g(x) : \mathbb{C}))$ from $L^1(\mu, \mathbb{R})$ into $L^1(\mu,
\mathbb{C})$. -/
noncomputable def l1RealToComplex {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    Lp ℝ 1 μ →L[ℝ] Lp ℂ 1 μ :=
  Complex.ofRealCLM.compLpL 1 μ

/-- Definitional unfolding of `l1RealToComplex`. -/
theorem l1RealToComplex_def {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    l1RealToComplex μ = Complex.ofRealCLM.compLpL 1 μ := by rfl

/-- Almost-everywhere evaluation of `l1RealToComplex`:
$(\iota(g))(x) = (g(x) : \mathbb{C})$. -/
theorem coeFn_l1RealToComplex {X : Type*} [MeasurableSpace X] (μ : Measure X) (g : Lp ℝ 1 μ) :
    (l1RealToComplex μ g : X → ℂ) =ᵐ[μ] fun x ↦ ((g x : ℝ) : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL g

/-- `l1ComplexRe` is a left inverse to `l1RealToComplex`. -/
@[simp, grind =] theorem l1ComplexRe_l1RealToComplex {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (g : Lp ℝ 1 μ) :
    l1ComplexRe μ (l1RealToComplex μ g) = g := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_l1ComplexRe μ (l1RealToComplex μ g), coeFn_l1RealToComplex μ g]
    with x hx1 hx2
  rw [hx1, hx2, Complex.ofReal_re]

/-- `l1ComplexIm` vanishes on `l1RealToComplex`. -/
@[simp, grind =] theorem l1ComplexIm_l1RealToComplex {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (g : Lp ℝ 1 μ) :
    l1ComplexIm μ (l1RealToComplex μ g) = 0 := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_l1ComplexIm μ (l1RealToComplex μ g), coeFn_l1RealToComplex μ g,
    Lp.coeFn_zero ℝ 1 μ] with x hx1 hx2 hx0
  rw [hx1, hx2, Complex.ofReal_im, hx0, Pi.zero_apply]

/-- `l1ComplexRe` vanishes on $\mathrm{i} \cdot \iota(g)$. -/
@[simp] theorem l1ComplexRe_I_smul_l1RealToComplex {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (g : Lp ℝ 1 μ) :
    l1ComplexRe μ (Complex.I • l1RealToComplex μ g) = 0 := by
  rw [Lp.ext_iff]
  let w := l1RealToComplex μ g
  filter_upwards [coeFn_l1ComplexRe μ (Complex.I • w), Lp.coeFn_smul Complex.I w,
    coeFn_l1RealToComplex μ g, Lp.coeFn_zero ℝ 1 μ] with x h1 h2 h3 h0
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, show (w : X → ℂ) x = _ from h3, h0, Pi.zero_apply]
  simp

/-- `l1ComplexIm` recovers $g$ from $\mathrm{i} \cdot \iota(g)$. -/
@[simp] theorem l1ComplexIm_I_smul_l1RealToComplex {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (g : Lp ℝ 1 μ) :
    l1ComplexIm μ (Complex.I • l1RealToComplex μ g) = g := by
  rw [Lp.ext_iff]
  let w := l1RealToComplex μ g
  filter_upwards [coeFn_l1ComplexIm μ (Complex.I • w), Lp.coeFn_smul Complex.I w,
    coeFn_l1RealToComplex μ g] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, show (w : X → ℂ) x = _ from h3]
  simp

/-- `l1RealToComplex` maps `l1ConstOne a T` to `l1ComplexConstOne a T`. -/
@[simp] theorem l1RealToComplex_l1ConstOne (a T : ℝ) :
    l1RealToComplex (volume.restrict (Ioo a T)) (l1ConstOne a T) = l1ComplexConstOne a T := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_l1RealToComplex (volume.restrict (Ioo a T)) (l1ConstOne a T),
    coeFn_l1ConstOne a T, coeFn_l1ComplexConstOne a T] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3, Complex.ofReal_one]

/-- Decomposition of any $f \in L^1(\mu, \mathbb{C})$ into its real and imaginary parts:
$f = \iota(\mathrm{Re}\,f) + \mathrm{i} \cdot \iota(\mathrm{Im}\,f)$. -/
theorem l1RealToComplex_re_add_I_smul_im {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : Lp ℂ 1 μ) :
    l1RealToComplex μ (l1ComplexRe μ f) + Complex.I • l1RealToComplex μ (l1ComplexIm μ f) = f := by
  rw [Lp.ext_iff]
  let u := l1RealToComplex μ (l1ComplexRe μ f)
  let v := l1RealToComplex μ (l1ComplexIm μ f)
  filter_upwards [Lp.coeFn_add u (Complex.I • v), Lp.coeFn_smul Complex.I v,
    coeFn_l1RealToComplex μ (l1ComplexRe μ f), coeFn_l1ComplexRe μ f,
    coeFn_l1RealToComplex μ (l1ComplexIm μ f), coeFn_l1ComplexIm μ f]
    with x hadd hsmul hre1 hre2 him1 him2
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul,
    show (u : X → ℂ) x = _ from hre1, show (v : X → ℂ) x = _ from him1,
    hre2, him2, mul_comm Complex.I, Complex.re_add_im]

/-- Norm identity $\|\iota(g)\|_{L^1(\mu, \mathbb{C})} = \|g\|_{L^1(\mu, \mathbb{R})}$. -/
@[simp] theorem norm_l1RealToComplex {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (g : Lp ℝ 1 μ) :
    ‖l1RealToComplex μ g‖ = ‖g‖ := by
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_l1RealToComplex μ g] with x hx
  change ‖(l1RealToComplex μ g : X → ℂ) x‖ = ‖(g : X → ℝ) x‖
  rw [hx, Complex.norm_real]

/-- Norm bound $\|\mathrm{Re}\,f\|_{L^1(\mu, \mathbb{R})} \le \|f\|_{L^1(\mu, \mathbb{C})}$. -/
theorem norm_l1ComplexRe_le {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : Lp ℂ 1 μ) :
    ‖l1ComplexRe μ f‖ ≤ ‖f‖ := by
  have h1 : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa using Complex.abs_re_le_norm z
  calc ‖l1ComplexRe μ f‖ ≤ ‖Complex.reCLM‖ * ‖f‖ := Complex.reCLM.norm_compLp_le f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg f)
    _ = ‖f‖ := one_mul _

/-- Norm bound $\|\mathrm{Im}\,f\|_{L^1(\mu, \mathbb{R})} \le \|f\|_{L^1(\mu, \mathbb{C})}$. -/
theorem norm_l1ComplexIm_le {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : Lp ℂ 1 μ) :
    ‖l1ComplexIm μ f‖ ≤ ‖f‖ := by
  have h1 : ‖Complex.imCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa using Complex.abs_im_le_norm z
  calc ‖l1ComplexIm μ f‖ ≤ ‖Complex.imCLM‖ * ‖f‖ := Complex.imCLM.norm_compLp_le f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg f)
    _ = ‖f‖ := one_mul _

private noncomputable def complexifyL1Op {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (R : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        l1RealToComplex μ (R (l1ComplexRe μ f)) +
          Complex.I • l1RealToComplex μ (R (l1ComplexIm μ f))
      map_add' := fun f g ↦ by simp only [map_add, smul_add]; abel
      map_smul' := fun c f ↦ by
        have hre : l1ComplexRe μ (c • f) = c.re • l1ComplexRe μ f - c.im • l1ComplexIm μ f := by
          rw [Lp.ext_iff]
          filter_upwards [coeFn_l1ComplexRe μ (c • f), Lp.coeFn_smul c f,
            Lp.coeFn_sub (c.re • l1ComplexRe μ f) (c.im • l1ComplexIm μ f),
            Lp.coeFn_smul c.re (l1ComplexRe μ f), Lp.coeFn_smul c.im (l1ComplexIm μ f),
            coeFn_l1ComplexRe μ f, coeFn_l1ComplexIm μ f] with x h1 h2 h3 h4 h5 h6 h7
          rw [h1, h2, Pi.smul_apply, smul_eq_mul, Complex.mul_re, h3, Pi.sub_apply,
            h4, h5, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h6, h7]
        have him : l1ComplexIm μ (c • f) = c.im • l1ComplexRe μ f + c.re • l1ComplexIm μ f := by
          rw [Lp.ext_iff]
          filter_upwards [coeFn_l1ComplexIm μ (c • f), Lp.coeFn_smul c f,
            Lp.coeFn_add (c.im • l1ComplexRe μ f) (c.re • l1ComplexIm μ f),
            Lp.coeFn_smul c.im (l1ComplexRe μ f), Lp.coeFn_smul c.re (l1ComplexIm μ f),
            coeFn_l1ComplexRe μ f, coeFn_l1ComplexIm μ f] with x h1 h2 h3 h4 h5 h6 h7
          rw [h1, h2, Pi.smul_apply, smul_eq_mul, Complex.mul_im, h3, Pi.add_apply,
            h4, h5, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h6, h7, add_comm]
        let u := l1RealToComplex μ (R (l1ComplexRe μ f))
        let v := l1RealToComplex μ (R (l1ComplexIm μ f))
        have hr : ∀ (r : ℝ) (w : Lp ℂ 1 μ), r • w = (r : ℂ) • w :=
          fun r w ↦ (Complex.coe_smul r w).symm
        simp only [RingHom.id_apply, hre, him, map_sub, map_add, map_smul]
        change (c.re • u - c.im • v) + Complex.I • (c.im • u + c.re • v) = c • (u + Complex.I • v)
        rw [hr c.re u, hr c.im v, hr c.im u, hr c.re v,
          smul_add, smul_add, smul_smul, smul_smul, smul_smul]
        have hcu : c • u = ((c.re : ℂ) + Complex.I * (c.im : ℂ)) • u := by
          congr 1; rw [mul_comm Complex.I, Complex.re_add_im]
        have hcv : (c * Complex.I) • v = (-(c.im : ℂ) + Complex.I * (c.re : ℂ)) • v := by
          congr 1; rw [← Complex.re_add_im c]; ring_nf; simp; ring
        rw [hcu, hcv, add_smul, add_smul, neg_smul]
        abel }
    (2 * ‖R‖)
    (fun f ↦ by
      have hu : ‖l1RealToComplex μ (R (l1ComplexRe μ f))‖ ≤ ‖R‖ * ‖f‖ := by
        rw [norm_l1RealToComplex]
        exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_l1ComplexRe_le μ f)
          (norm_nonneg R))
      have hv : ‖Complex.I • l1RealToComplex μ (R (l1ComplexIm μ f))‖ ≤ ‖R‖ * ‖f‖ := by
        rw [norm_smul, Complex.norm_I, one_mul, norm_l1RealToComplex]
        exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_l1ComplexIm_le μ f)
          (norm_nonneg R))
      calc ‖l1RealToComplex μ (R (l1ComplexRe μ f)) +
              Complex.I • l1RealToComplex μ (R (l1ComplexIm μ f))‖
          ≤ ‖l1RealToComplex μ (R (l1ComplexRe μ f))‖ +
              ‖Complex.I • l1RealToComplex μ (R (l1ComplexIm μ f))‖ := norm_add_le _ _
        _ ≤ ‖R‖ * ‖f‖ + ‖R‖ * ‖f‖ := add_le_add hu hv
        _ = 2 * ‖R‖ * ‖f‖ := by ring)

private lemma complexifyL1Op_apply {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (R : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (f : Lp ℂ 1 μ) :
    complexifyL1Op μ R f =
      l1RealToComplex μ (R (l1ComplexRe μ f)) +
        Complex.I • l1RealToComplex μ (R (l1ComplexIm μ f)) := rfl

private lemma norm_complexifyL1Op_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (R : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) :
    ‖complexifyL1Op μ R‖ ≤ 2 * ‖R‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

private noncomputable def complexifyL1CLM {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    (Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) →L[ℝ] (Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ) :=
  LinearMap.mkContinuous
    { toFun := complexifyL1Op μ
      map_add' := fun R S ↦ by
        refine ContinuousLinearMap.ext fun f ↦ ?_
        simp only [add_apply, complexifyL1Op_apply, map_add, smul_add]
        abel
      map_smul' := fun c R ↦ by
        refine ContinuousLinearMap.ext fun f ↦ ?_
        simp only [RingHom.id_apply, smul_apply, complexifyL1Op_apply, map_smul, smul_add]
        rw [smul_comm c Complex.I] }
    2
    (fun R ↦ norm_complexifyL1Op_le μ R)

/-- Complex 1D unital Riemann–Liouville fractional integral operator family on
$L^1((a, T), \mathbb{C})$, obtained by $\mathbb{C}$-linearly extending `unitalRLOp1D` via real and
imaginary parts: $I_a^\alpha(u + \mathrm{i} v) = I_a^\alpha u + \mathrm{i} I_a^\alpha v$. -/
noncomputable def complexRLOp1D (a T : ℝ) (haT : a < T) (α : ℝ) :
    Lp ℂ 1 (volume.restrict (Ioo a T)) →L[ℂ] Lp ℂ 1 (volume.restrict (Ioo a T)) :=
  complexifyL1CLM (volume.restrict (Ioo a T)) (unitalRLOp1D a T haT α)

/-- Decomposition formula for `complexRLOp1D` into real and imaginary parts. -/
theorem complexRLOp1D_apply (a T : ℝ) (haT : a < T) (α : ℝ)
    (f : Lp ℂ 1 (volume.restrict (Ioo a T))) :
    complexRLOp1D a T haT α f =
      l1RealToComplex (volume.restrict (Ioo a T))
        (unitalRLOp1D a T haT α (l1ComplexRe (volume.restrict (Ioo a T)) f)) +
      Complex.I • l1RealToComplex (volume.restrict (Ioo a T))
        (unitalRLOp1D a T haT α (l1ComplexIm (volume.restrict (Ioo a T)) f)) := by
  unfold complexRLOp1D complexifyL1CLM complexifyL1Op
  rfl

/-- `complexRLOp1D` commutes with the real-to-complex embedding `l1RealToComplex`. -/
@[simp, grind =] theorem complexRLOp1D_l1RealToComplex (a T : ℝ) (haT : a < T) (α : ℝ)
    (g : Lp ℝ 1 (volume.restrict (Ioo a T))) :
    complexRLOp1D a T haT α (l1RealToComplex (volume.restrict (Ioo a T)) g) =
      l1RealToComplex (volume.restrict (Ioo a T)) (unitalRLOp1D a T haT α g) := by
  simp [complexRLOp1D_apply]

/-- At order $\alpha = 0$, `complexRLOp1D` is the identity operator on $L^1((a, T), \mathbb{C})$. -/
@[simp, grind =] theorem complexRLOp1D_zero (a T : ℝ) (haT : a < T) :
    complexRLOp1D a T haT 0 = ContinuousLinearMap.id ℂ (Lp ℂ 1 (volume.restrict (Ioo a T))) := by
  ext f
  simp [complexRLOp1D_apply, l1RealToComplex_re_add_I_smul_im]

/-- For $\alpha > 0$, `complexRLOp1D a T haT α f` agrees almost everywhere on `(a, T)` with the
Bochner Riemann–Liouville fractional integral `riemannLiouvilleIntegral α a (f : ℝ → ℂ)`. -/
theorem coeFn_complexRLOp1D_of_pos {a T : ℝ} (haT : a < T) {α : ℝ} (hα : 0 < α)
    (f : Lp ℂ 1 (volume.restrict (Ioo a T))) :
    (complexRLOp1D a T haT α f : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a T)]
      riemannLiouvilleIntegral α a (f : ℝ → ℂ) := by
  let μ := volume.restrict (Ioo a T)
  let u := l1ComplexRe μ f
  let v := l1ComplexIm μ f
  have hu_re := riemannLiouvilleIntegral_ae_congr haT hα (L1.integrable_coeFn u)
    (coeFn_l1ComplexRe μ f)
  have hv_im := riemannLiouvilleIntegral_ae_congr haT hα (L1.integrable_coeFn v)
    (coeFn_l1ComplexIm μ f)
  have hf_re_rl := riemannLiouvilleIntegral_memLp_and_bound haT hα (L1.integrable_coeFn f).re
  have hf_im_rl := riemannLiouvilleIntegral_memLp_and_bound haT hα (L1.integrable_coeFn f).im
  let Ru := l1RealToComplex μ (unitalRLOp1D a T haT α u)
  let Rv := l1RealToComplex μ (unitalRLOp1D a T haT α v)
  rw [complexRLOp1D_apply]
  filter_upwards [Lp.coeFn_add Ru (Complex.I • Rv), Lp.coeFn_smul Complex.I Rv,
    coeFn_l1RealToComplex μ (unitalRLOp1D a T haT α u), coeFn_unitalRLOp1D_of_pos haT hα u, hu_re,
    coeFn_l1RealToComplex μ (unitalRLOp1D a T haT α v), coeFn_unitalRLOp1D_of_pos haT hα v, hv_im,
    hf_re_rl.1, hf_im_rl.1]
    with t hadd hsmul hRu1 hRu2 hRu3 hRv1 hRv2 hRv3 hint_re hint_im
  change ((Ru + Complex.I • Rv : Lp ℂ 1 μ) : ℝ → ℂ) t = _
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul,
    show (Ru : ℝ → ℂ) t = _ from hRu1, hRu2, hRu3,
    show (Rv : ℝ → ℂ) t = _ from hRv1, hRv2, hRv3,
    riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
  rw [riemannLiouvilleIntegrable_iff] at hint_re hint_im
  have hint_c_re : IntegrableOn
      (fun s : ℝ ↦ ((t - s) ^ (α - 1) / Real.Gamma α) • (((f : ℝ → ℂ) s).re : ℂ)) (Ioo a t) := by
    refine (Complex.ofRealCLM.integrable_comp hint_re).congr (Eventually.of_forall fun s ↦ ?_)
    simp [Complex.real_smul]
  have hint_c_im : IntegrableOn
      (fun s : ℝ ↦ ((t - s) ^ (α - 1) / Real.Gamma α) • (Complex.I * (((f : ℝ → ℂ) s).im : ℂ)))
      (Ioo a t) := by
    refine ((Complex.ofRealCLM.integrable_comp hint_im).const_mul Complex.I).congr
      (Eventually.of_forall fun s ↦ ?_)
    simp only [Complex.ofRealCLM_apply, RCLike.im_eq_complex_im,
      Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
    ring
  have hre_int :
      (((∫ s in Ioo a t, ((t - s) ^ (α - 1) / Real.Gamma α) • ((f : ℝ → ℂ) s).re) : ℝ) : ℂ) =
        ∫ s in Ioo a t, ((t - s) ^ (α - 1) / Real.Gamma α) • (((f : ℝ → ℂ) s).re : ℂ) := by
    simpa [Function.comp_def, Complex.real_smul] using
      (Complex.ofRealCLM.integral_comp_comm hint_re).symm
  have him_int : Complex.I *
      (((∫ s in Ioo a t, ((t - s) ^ (α - 1) / Real.Gamma α) • ((f : ℝ → ℂ) s).im) : ℝ) : ℂ) =
      ∫ s in Ioo a t, ((t - s) ^ (α - 1) / Real.Gamma α) •
        (Complex.I * (((f : ℝ → ℂ) s).im : ℂ)) := by
    have h1 :
        (((∫ s in Ioo a t, ((t - s) ^ (α - 1) / Real.Gamma α) • ((f : ℝ → ℂ) s).im) : ℝ) : ℂ) =
          ∫ s in Ioo a t, ((t - s) ^ (α - 1) / Real.Gamma α) • (((f : ℝ → ℂ) s).im : ℂ) := by
      simpa [Function.comp_def, Complex.real_smul] using
        (Complex.ofRealCLM.integral_comp_comm hint_im).symm
    rw [h1, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
      simp only [Complex.real_smul]; ring
  rw [hre_int, him_int, ← integral_add hint_c_re hint_c_im]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
    rw [← smul_add, mul_comm Complex.I, Complex.re_add_im]

/-- **Fractional semigroup / index law** for `complexRLOp1D` on `[0, ∞)`:
$I_a^{\alpha + \beta} = I_a^\alpha \circ I_a^\beta$ in $\mathcal{B}(L^1((a, T), \mathbb{C}))$. -/
theorem complexRLOp1D_add {a T : ℝ} (haT : a < T) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    complexRLOp1D a T haT (α + β) =
      (complexRLOp1D a T haT α).comp (complexRLOp1D a T haT β) := by
  ext f
  simp [complexRLOp1D_apply, map_add, unitalRLOp1D_add haT hα hβ]

/-- **Operator-norm continuity** of `α ↦ complexRLOp1D a T haT α` on `(0, ∞)`. -/
theorem continuousOn_complexRLOp1D (a T : ℝ) (haT : a < T) :
    ContinuousOn (complexRLOp1D a T haT) (Ioi 0) :=
  (complexifyL1CLM (volume.restrict (Ioo a T))).continuous.comp_continuousOn
    (continuousOn_unitalRLOp1D a T haT)

/-- Action of `complexRLOp1D` on `l1ComplexConstOne a T` for $\alpha \ge 0$. -/
theorem coeFn_complexRLOp1D_l1ComplexConstOne {a T : ℝ} (haT : a < T) {α : ℝ} (hα : 0 ≤ α) :
    (complexRLOp1D a T haT α (l1ComplexConstOne a T) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a T)]
      fun t ↦ (((t - a) ^ α / Real.Gamma (α + 1) : ℝ) : ℂ) := by
  rw [← l1RealToComplex_l1ConstOne, complexRLOp1D_l1RealToComplex]
  filter_upwards [coeFn_l1RealToComplex (volume.restrict (Ioo a T))
      (unitalRLOp1D a T haT α (l1ConstOne a T)),
    coeFn_unitalRLOp1D_l1ConstOne haT hα] with t h1 h2
  rw [h1, h2]

/-- Exact $L^1((a, T), \mathbb{C})$ norm of `complexRLOp1D a T haT α (l1ComplexConstOne a T)` for
$\alpha \ge 0$. -/
theorem norm_complexRLOp1D_l1ComplexConstOne {a T : ℝ} (haT : a < T) {α : ℝ} (hα : 0 ≤ α) :
    ‖complexRLOp1D a T haT α (l1ComplexConstOne a T)‖ =
      (T - a) ^ (α + 1) / Real.Gamma (α + 2) := by
  rw [← l1RealToComplex_l1ConstOne, complexRLOp1D_l1RealToComplex, norm_l1RealToComplex,
    norm_unitalRLOp1D_l1ConstOne haT hα]

/-- Almost-everywhere real nonnegativity predicate on $L^1(\mu, \mathbb{C})$ corresponding to
condition D ($y \ge 0$) in the complex Cartwright–McMullen theorem: $f(x)$ has nonnegative real
part and zero imaginary part for $\mu$-almost every $x$. -/
def IsL1ComplexNonneg {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : Lp ℂ 1 μ) : Prop :=
  ∀ᵐ x ∂μ, 0 ≤ (f x).re ∧ (f x).im = 0

/-- Definitional unfolding of `IsL1ComplexNonneg`. -/
@[simp, grind =] theorem isL1ComplexNonneg_iff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℂ 1 μ) :
    IsL1ComplexNonneg f ↔ ∀ᵐ x ∂μ, 0 ≤ (f x).re ∧ (f x).im = 0 := by rfl

/-- Almost-everywhere real-valuedness predicate on $L^1(\mu, \mathbb{C})$ corresponding to
condition D' ($y((a, T)) \subseteq \mathbb{R}$): $(f(x)).\mathrm{im} = 0$ $\mu$-a.e. -/
def IsL1ComplexReal {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : Lp ℂ 1 μ) : Prop :=
  ∀ᵐ x ∂μ, (f x).im = 0

/-- Definitional unfolding of `IsL1ComplexReal`. -/
@[simp, grind =] theorem isL1ComplexReal_iff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℂ 1 μ) :
    IsL1ComplexReal f ↔ ∀ᵐ x ∂μ, (f x).im = 0 := by rfl

/-- `l1RealToComplex μ g` is a.e. real-valued for every $g \in L^1(\mu, \mathbb{R})$. -/
theorem isL1ComplexReal_l1RealToComplex {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (g : Lp ℝ 1 μ) :
    IsL1ComplexReal (l1RealToComplex μ g) := by
  filter_upwards [coeFn_l1RealToComplex μ g] with x hx
  rw [hx, Complex.ofReal_im]

/-- `l1RealToComplex μ g` satisfies `IsL1ComplexNonneg` iff $g \ge 0$ $\mu$-a.e. -/
theorem isL1ComplexNonneg_l1RealToComplex_iff {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (g : Lp ℝ 1 μ) :
    IsL1ComplexNonneg (l1RealToComplex μ g) ↔ ∀ᵐ x ∂μ, 0 ≤ (g : X → ℝ) x := by
  constructor
  · intro h
    filter_upwards [h, coeFn_l1RealToComplex μ g] with x hx hcoe
    rw [hcoe, Complex.ofReal_re] at hx; exact hx.1
  · intro h
    filter_upwards [h, coeFn_l1RealToComplex μ g] with x hx hcoe
    rw [hcoe, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨hx, rfl⟩

/-- **Positivity preservation (condition D)** for `complexRLOp1D`: for $\alpha \ge 0$, if
`IsL1ComplexNonneg f`, then `IsL1ComplexNonneg (complexRLOp1D a T haT α f)`. -/
theorem complexRLOp1D_preserves_nonneg {a T : ℝ} (haT : a < T) {α : ℝ} (hα : 0 ≤ α)
    {f : Lp ℂ 1 (volume.restrict (Ioo a T))} (hf : IsL1ComplexNonneg f) :
    IsL1ComplexNonneg (complexRLOp1D a T haT α f) := by
  let μ := volume.restrict (Ioo a T)
  have him_zero : l1ComplexIm μ f = 0 := by
    rw [Lp.ext_iff]
    filter_upwards [coeFn_l1ComplexIm μ f, hf, Lp.coeFn_zero ℝ 1 μ] with x h1 h2 h0
    rw [h1, h2.2, h0, Pi.zero_apply]
  have hre_nn : ∀ᵐ x ∂μ, 0 ≤ (l1ComplexRe μ f : ℝ → ℝ) x := by
    filter_upwards [coeFn_l1ComplexRe μ f, hf] with x h1 h2
    rw [h1]; exact h2.1
  rw [complexRLOp1D_apply]
  change IsL1ComplexNonneg (l1RealToComplex μ (unitalRLOp1D a T haT α (l1ComplexRe μ f)) +
    Complex.I • l1RealToComplex μ (unitalRLOp1D a T haT α (l1ComplexIm μ f)))
  rw [him_zero, map_zero, map_zero, smul_zero, add_zero, isL1ComplexNonneg_l1RealToComplex_iff]
  exact unitalRLOp1D_nonneg_ae haT hα hre_nn

/-- Real-part restriction $R_J := \mathrm{Re} \circ J \circ \iota \in \mathcal{B}(L^1(\mu,
\mathbb{R}))$ associated with a continuous $\mathbb{C}$-linear operator $J \in
\mathcal{B}(L^1(\mu, \mathbb{C}))$. -/
noncomputable def l1RealRestriction {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (J : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ) : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ :=
  (l1ComplexRe μ).comp ((J.restrictScalars ℝ).comp (l1RealToComplex μ))

/-- Application formula for `l1RealRestriction`. -/
@[simp, grind =] theorem l1RealRestriction_apply {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (J : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ) (g : Lp ℝ 1 μ) :
    l1RealRestriction μ J g = l1ComplexRe μ (J (l1RealToComplex μ g)) := by rfl

/-- If a $\mathbb{C}$-linear operator $J \in \mathcal{B}(L^1(\mu, \mathbb{C}))$ preserves
`IsL1ComplexNonneg` (condition D), then it preserves `IsL1ComplexReal` (condition D'), via Jordan
splitting $g = g^+ - g^-$ of real $L^1$ functions. -/
theorem preserves_real_of_preserves_nonneg {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (J : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ)
    (hD : ∀ f : Lp ℂ 1 μ, IsL1ComplexNonneg f → IsL1ComplexNonneg (J f))
    {f : Lp ℂ 1 μ} (hf : IsL1ComplexReal f) :
    IsL1ComplexReal (J f) := by
  have him_zero : l1ComplexIm μ f = 0 := by
    rw [Lp.ext_iff]
    filter_upwards [coeFn_l1ComplexIm μ f, hf, Lp.coeFn_zero ℝ 1 μ] with x h1 h2 h0
    rw [h1, h2, h0, Pi.zero_apply]
  have hf_eq : f = l1RealToComplex μ (l1ComplexRe μ f) := by
    simpa [him_zero] using (l1RealToComplex_re_add_I_smul_im μ f).symm
  let g := l1ComplexRe μ f
  let g_pos_fun : X → ℝ := fun x ↦ max ((g : X → ℝ) x) 0
  let g_neg_fun : X → ℝ := fun x ↦ max (-(g : X → ℝ) x) 0
  have hg_int := L1.integrable_coeFn g
  have hpos_mem : MemLp g_pos_fun 1 μ :=
    memLp_one_iff_integrable.mpr (hg_int.sup (integrable_zero X ℝ μ))
  have hneg_mem : MemLp g_neg_fun 1 μ :=
    memLp_one_iff_integrable.mpr (hg_int.neg.sup (integrable_zero X ℝ μ))
  let g_pos : Lp ℝ 1 μ := hpos_mem.toLp g_pos_fun
  let g_neg : Lp ℝ 1 μ := hneg_mem.toLp g_neg_fun
  have hg_decomp : g = g_pos - g_neg := by
    rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_sub g_pos g_neg, hpos_mem.coeFn_toLp, hneg_mem.coeFn_toLp]
      with x hsub hp hn
    rw [hsub, Pi.sub_apply, hp, hn]
    rcases le_total 0 ((g : X → ℝ) x) with hgx | hgx
    · simp [g_pos_fun, g_neg_fun, max_eq_left hgx, max_eq_right (neg_nonpos.mpr hgx)]
    · simp [g_pos_fun, g_neg_fun, max_eq_right hgx, max_eq_left (neg_nonneg.mpr hgx)]
  have hp_nn : IsL1ComplexNonneg (J (l1RealToComplex μ g_pos)) :=
    hD _ ((isL1ComplexNonneg_l1RealToComplex_iff μ g_pos).mpr
      (hpos_mem.coeFn_toLp.mono fun _ hx ↦ hx ▸ le_max_right _ 0))
  have hn_nn : IsL1ComplexNonneg (J (l1RealToComplex μ g_neg)) :=
    hD _ ((isL1ComplexNonneg_l1RealToComplex_iff μ g_neg).mpr
      (hneg_mem.coeFn_toLp.mono fun _ hx ↦ hx ▸ le_max_right _ 0))
  have hJf : J f = J (l1RealToComplex μ g_pos) - J (l1RealToComplex μ g_neg) := by
    rw [hf_eq, show l1ComplexRe μ f = g from rfl, hg_decomp, map_sub, map_sub]
  rw [hJf, isL1ComplexReal_iff]
  filter_upwards [Lp.coeFn_sub (J (l1RealToComplex μ g_pos)) (J (l1RealToComplex μ g_neg)),
    hp_nn, hn_nn] with x hsub hp hn
  rw [hsub, Pi.sub_apply, Complex.sub_im, hp.2, hn.2, sub_zero]

/-- If $J \in \mathcal{B}(L^1(\mu, \mathbb{C}))$ preserves `IsL1ComplexReal` (condition D'), then
$J$ commutes with `l1RealToComplex` via `l1RealRestriction` and is uniquely reconstructed from
its real restriction:
$J f = \iota(R_J(\mathrm{Re}\,f)) + \mathrm{i}\,\iota(R_J(\mathrm{Im}\,f))$. -/
theorem eq_complexify_of_preserves_real {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (J : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ)
    (hD' : ∀ f : Lp ℂ 1 μ, IsL1ComplexReal f → IsL1ComplexReal (J f)) :
    (∀ g : Lp ℝ 1 μ, J (l1RealToComplex μ g) = l1RealToComplex μ (l1RealRestriction μ J g)) ∧
      ∀ f : Lp ℂ 1 μ,
        J f = l1RealToComplex μ (l1RealRestriction μ J (l1ComplexRe μ f)) +
          Complex.I • l1RealToComplex μ (l1RealRestriction μ J (l1ComplexIm μ f)) := by
  have hintertwine : ∀ g : Lp ℝ 1 μ,
      J (l1RealToComplex μ g) = l1RealToComplex μ (l1RealRestriction μ J g) := by
    intro g
    have hreal : IsL1ComplexReal (J (l1RealToComplex μ g)) :=
      hD' _ (isL1ComplexReal_l1RealToComplex μ g)
    have him_zero : l1ComplexIm μ (J (l1RealToComplex μ g)) = 0 := by
      rw [Lp.ext_iff]
      filter_upwards [coeFn_l1ComplexIm μ (J (l1RealToComplex μ g)), hreal,
        Lp.coeFn_zero ℝ 1 μ] with x h1 h2 h0
      rw [h1, h2, h0, Pi.zero_apply]
    simpa [him_zero, l1RealRestriction_apply] using
      (l1RealToComplex_re_add_I_smul_im μ (J (l1RealToComplex μ g))).symm
  refine ⟨hintertwine, fun f ↦ ?_⟩
  nth_rw 1 [← l1RealToComplex_re_add_I_smul_im μ f]
  rw [map_add, map_smul, hintertwine, hintertwine]

/-- The real restriction of `complexRLOp1D a T haT α` is `unitalRLOp1D a T haT α`. -/
@[simp, grind =] theorem l1RealRestriction_complexRLOp1D (a T : ℝ) (haT : a < T) (α : ℝ) :
    l1RealRestriction (volume.restrict (Ioo a T)) (complexRLOp1D a T haT α) =
      unitalRLOp1D a T haT α := by
  ext g
  simp [l1RealRestriction_apply]

end Papers.arxiv_2604_00714
