module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, "Concavity of Tsallis Entropy
   and Tsallis Entropy Power along Heat Flow", arXiv:2601.12944 (v3),
   https://arxiv.org/abs/2601.12944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12944.DeBruijn
public import Papers.arxiv_2601_12944.MeasureHeatFlow

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# One-Dimensional Sub-Unit Counterexamples ($q \in (0, 1)$, $\delta > 1$)

Two explicit one-dimensional counterexamples explaining why the sub-unit statements ($q \in (0, 1)$,
corresponding to $\delta = 2/q - 1 > 1$) in Proposition 1, Theorem 1, and Corollary 2 of Lukang
Sun, *Concavity of Tsallis Entropy and Tsallis
Entropy Power along Heat Flow* (`arXiv:2601.12944v3`) require an extra finite-$L^q$/moment
integrability hypothesis beyond `InformationTheory.IsProbabilityDensity`:

- Heavy-tail density `heavyTailDensity1D`: for every $q \in (0, 1)$ and $t > 0$,
  $\phi_t^q \notin L^1(\mathbb{R})$, $S_q(\phi_t) = 1 / (q - 1)$, while $0 < I_q(\phi_t)$
  (`subUnit_heavyTail_counterexample`);
- Disjoint-bump density `oneDim_bump_dirichlet_not_integrable`: for every $\delta > 1$ and
  $t > 0$, there exists a 1D probability density $\phi_0$ with $\|\nabla u_t\|^2 \notin L^1$ and
  $u_t^2 \notin L^1$.

## Main declarations

- `heavyTailDensity1D`, `isProbabilityDensity_heavyTailDensity1D`,
  `heavyTailDensity1D_heatFlow_lower`, `subUnit_heavyTail_counterexample`.
- `oneDim_bump_dirichlet_not_integrable`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Module Real Set TauCeti
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2601_12944

section OneDimHeatKernelHelpers

private lemma heatKernel_neg (t z : ℝ) : heatKernel t (-z) = heatKernel t z := by
  rw [heatKernel_apply, heatKernel_apply, norm_neg]

private lemma clm_real_norm_eq_abs_one (L : ℝ →L[ℝ] ℝ) : ‖L‖ = |L 1| := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_)
    (by simpa [Real.norm_eq_abs] using L.le_opNorm (1 : ℝ))
  have hv : L v = v * L 1 := by simpa [smul_eq_mul] using L.map_smul v (1 : ℝ)
  rw [hv, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]

private def heatKernelDeriv1D (t z : ℝ) : ℝ := heatKernel t z * (-z / (2 * t))

private lemma hasDerivAt_heatKernel_oneDim {t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (heatKernel t : ℝ → ℝ) (heatKernelDeriv1D t z) z := by
  set c : ℝ := (4 * π * t) ^ (-(finrank ℝ ℝ : ℝ) / 2)
  have hpow : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
  have hquad : HasDerivAt (fun w : ℝ ↦ -w ^ 2 / (4 * t)) (-z / (2 * t)) z :=
    (hpow.neg.div_const (4 * t)).congr_deriv (by field_simp [ht.ne']; ring)
  rw [show (heatKernel t : ℝ → ℝ) = fun w ↦ c * Real.exp (-w ^ 2 / (4 * t)) from
    funext fun w ↦ by rw [heatKernel_apply, Real.norm_eq_abs, sq_abs]]
  refine (hquad.exp.const_mul c).congr_deriv ?_
  rw [heatKernelDeriv1D, heatKernel_apply, Real.norm_eq_abs, sq_abs]; dsimp only [c]; ring

private lemma fderiv_heatKernel_oneDim_one {t : ℝ} (ht : 0 < t) (z : ℝ) :
    fderiv ℝ (heatKernel t : ℝ → ℝ) z 1 = heatKernelDeriv1D t z := by
  rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul, (hasDerivAt_heatKernel_oneDim ht z).deriv]

private lemma integrable_heatKernel_mul {φ : ℝ → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y : ℝ ↦ heatKernel t (x - y) * φ y) volume := by
  refine (hφ.integrable.const_mul ((4 * π * t) ^ (-(finrank ℝ ℝ : ℝ) / 2))).mono'
    (((contDiff_heatKernel t (k := 0)).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hφ.integrable.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_pos ht _).le (hφ.nonneg y))]
  exact mul_le_mul_of_nonneg_right (heatKernel_le ht _) (hφ.nonneg y)

private lemma fderiv_heatFlow_oneDim_eq {φ : ℝ → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    fderiv ℝ (heatFlow φ t) x 1 = ∫ y : ℝ, heatKernelDeriv1D t (x - y) * φ y := by
  obtain ⟨C₁, _, hC₁⟩ := exists_norm_iteratedFDeriv_heatKernel_le_const (E := ℝ) ht 1
  have hint : Integrable (fun y : ℝ ↦ φ y • fderiv ℝ (heatKernel t : ℝ → ℝ) (x - y)) volume := by
    refine (hφ.integrable.const_mul C₁).mono' (hφ.integrable.aestronglyMeasurable.smul
      (((contDiff_heatKernel t (k := 1)).continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun y ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ.nonneg y), mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa [norm_iteratedFDeriv_fderiv] using hC₁ (x - y))
      (hφ.nonneg y)
  rw [fderiv_heatFlow hφ.integrable ht x, ContinuousLinearMap.integral_apply hint 1]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by
    dsimp only; rw [smul_apply, smul_eq_mul, fderiv_heatKernel_oneDim_one ht, mul_comm])

private lemma abs_setIntegral_compl_le {g φ : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hg : Integrable g volume) (hφ : Integrable φ volume) (hφ_nn : ∀ y : ℝ, 0 ≤ φ y)
    (hφ_int : ∫ y : ℝ, φ y = 1) {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ y ∈ sᶜ, |g y| ≤ C * φ y) :
    |∫ y in sᶜ, g y| ≤ C :=
  (abs_integral_le_integral_abs).trans ((setIntegral_mono_on hg.abs.integrableOn
    (hφ.const_mul C).integrableOn hs.compl hbd).trans
    ((setIntegral_le_integral (hφ.const_mul C)
      (Eventually.of_forall fun y ↦ mul_nonneg hC (hφ_nn y))).trans_eq
      (by rw [integral_const_mul, hφ_int, mul_one])))

private lemma log_sq_le_rpow {u ε : ℝ} (hu : 1 ≤ u) (hε : 0 < ε) :
    (Real.log u) ^ 2 ≤ ε⁻¹ ^ 2 * u ^ (2 * ε) := by
  have hu_pos : 0 < u := by linarith
  calc (Real.log u) ^ 2 ≤ (u ^ ε / ε) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg hu) (Real.log_le_rpow_div hu_pos.le hε) 2
    _ = ε⁻¹ ^ 2 * u ^ (2 * ε) := by
        rw [div_pow, div_eq_mul_inv, ← inv_pow, mul_comm _ (ε⁻¹ ^ 2),
          ← Real.rpow_natCast (u ^ ε) 2, ← Real.rpow_mul hu_pos.le]
        push_cast; rw [mul_comm ε 2]

end OneDimHeatKernelHelpers

section HeavyTailCounterexample

/-- The heavy-tailed 1D probability density
$$\phi_h(x) = \bigl(2(|x| + e)(\log(|x| + e))^2\bigr)^{-1}.$$ -/
@[expose] def heavyTailDensity1D (x : ℝ) : ℝ :=
  (2 * (|x| + Real.exp 1) * (Real.log (|x| + Real.exp 1)) ^ 2)⁻¹

private lemma log_abs_add_exp_ge_one (x : ℝ) : 1 ≤ Real.log (|x| + Real.exp 1) := by
  conv_lhs => rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith [abs_nonneg x])

/-- Strict positivity of `heavyTailDensity1D`. -/
theorem heavyTailDensity1D_pos (x : ℝ) : 0 < heavyTailDensity1D x := by
  rw [heavyTailDensity1D]; have := log_abs_add_exp_ge_one x; positivity

/-- Symmetry (evenness) of `heavyTailDensity1D`. -/
theorem heavyTailDensity1D_even (x : ℝ) : heavyTailDensity1D (-x) = heavyTailDensity1D x := by
  simp only [heavyTailDensity1D, abs_neg]

/-- `heavyTailDensity1D` is a Lebesgue probability density on `ℝ`. -/
theorem isProbabilityDensity_heavyTailDensity1D :
    InformationTheory.IsProbabilityDensity heavyTailDensity1D := by
  let g : ℝ → ℝ := fun x ↦ -(2 * Real.log (x + Real.exp 1))⁻¹
  have hg_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt g (heavyTailDensity1D x) x := fun x hx ↦ by
    have harg : 0 < x + Real.exp 1 := by linarith [Real.exp_pos 1, hx.out]
    have hlog : 0 < Real.log (x + Real.exp 1) := by
      have hge := log_abs_add_exp_ge_one x; rw [abs_of_nonneg hx] at hge; linarith
    have hinner : HasDerivAt (fun y : ℝ ↦ 2 * Real.log (y + Real.exp 1))
        (2 * (x + Real.exp 1)⁻¹) x := by
      simpa [mul_one] using ((Real.hasDerivAt_log harg.ne').comp x
        ((hasDerivAt_id x).add_const (Real.exp 1))).const_mul 2
    refine (hinner.inv (mul_ne_zero two_ne_zero hlog.ne')).neg.congr_deriv ?_
    rw [heavyTailDensity1D, abs_of_nonneg hx]
    field_simp [harg.ne', hlog.ne']
  have hg_cont : ContinuousWithinAt g (Set.Ici 0) 0 :=
    (hg_deriv 0 (le_refl 0)).continuousAt.continuousWithinAt
  have hg_lim : Tendsto g atTop (𝓝 (0 : ℝ)) := by
    have hlg := (Real.tendsto_log_atTop.comp (Filter.tendsto_atTop_add_const_right atTop
      (Real.exp 1) (tendsto_id : Tendsto (fun x : ℝ ↦ x) atTop atTop))).const_mul_atTop
      zero_lt_two
    simpa [g] using (tendsto_inv_atTop_zero.comp hlg).neg
  have hIoi_int := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hg_cont
    (fun x hx ↦ hg_deriv x hx.le) (fun x _ ↦ (heavyTailDensity1D_pos x).le) hg_lim
  have hIoi_val : ∫ x in Set.Ioi (0 : ℝ), heavyTailDensity1D x = 1 / 2 := by
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hg_cont
      (fun x hx ↦ hg_deriv x hx.le) (fun x _ ↦ (heavyTailDensity1D_pos x).le) hg_lim]
    dsimp only [g]; rw [zero_add, Real.log_exp]; norm_num
  have hIci_int := hIoi_int.congr_set_ae MeasureTheory.Ioi_ae_eq_Ici.symm
  have hIic_int : IntegrableOn heavyTailDensity1D (Set.Iic 0) volume := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := heavyTailDensity1D) (s := Set.Ici 0)
    rw [show ((Neg.neg : ℝ → ℝ) ⁻¹' Set.Ici 0) = Set.Iic 0 by ext x; simp,
      show heavyTailDensity1D ∘ (Neg.neg : ℝ → ℝ) = heavyTailDensity1D from
        funext heavyTailDensity1D_even] at hmp
    exact hmp.mpr hIci_int
  have hIic_val : ∫ x in Set.Iic (0 : ℝ), heavyTailDensity1D x = 1 / 2 := by
    rw [setIntegral_congr_fun measurableSet_Iic (fun x _ ↦ (heavyTailDensity1D_even x).symm),
      integral_comp_neg_Iic 0 heavyTailDensity1D, neg_zero, hIoi_val]
  refine ⟨fun x ↦ (heavyTailDensity1D_pos x).le, ?_, ?_⟩
  · rw [← integrableOn_univ, ← Set.Iic_union_Ici]; exact hIic_int.union hIci_int
  · rw [← setIntegral_univ, ← Set.Iic_union_Ioi,
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIic_int hIoi_int,
      hIic_val, hIoi_val]; norm_num

private lemma heatFlow_heavyTailDensity1D_even (t x : ℝ) :
    heatFlow heavyTailDensity1D t (-x) = heatFlow heavyTailDensity1D t x := by
  rw [heatFlow_apply, heatFlow_apply,
    ← integral_neg_eq_self (fun y : ℝ ↦ heatKernel t (x - y) * heavyTailDensity1D y) volume]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [heavyTailDensity1D_even, ← heatKernel_neg t (-x - y)]; congr 2; ring

/-- Pointwise lower bound along the heat flow starting from `heavyTailDensity1D`: for every
$t > 0$, there exists $c_0 > 0$ such that $c_0 \phi_h(x) \le \phi_t(x)$ for all
$x \in \mathbb{R}$. -/
theorem heavyTailDensity1D_heatFlow_lower {t : ℝ} (ht : 0 < t) :
    ∃ c₀ > 0, ∀ x : ℝ, c₀ * heavyTailDensity1D x ≤ heatFlow heavyTailDensity1D t x := by
  have hpd := isProbabilityDensity_heavyTailDensity1D
  set c_k : ℝ := (4 * π * t) ^ (-(finrank ℝ ℝ : ℝ) / 2) * Real.exp (-1 / (4 * t))
  set c₀ : ℝ := c_k / 4
  have hnonneg : ∀ x : ℝ, 0 ≤ x → c₀ * heavyTailDensity1D x ≤ heatFlow heavyTailDensity1D t x := by
    intro x hx
    have hpt_bd : ∀ y ∈ Set.Icc (x - 1) (x + 1), c_k * ((1 / 8 : ℝ) * heavyTailDensity1D x) ≤
        heatKernel t (x - y) * heavyTailDensity1D y := fun y hy ↦ by
      have hk_ge : c_k ≤ heatKernel t (x - y) := by
        rw [heatKernel_apply]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
          (by positivity)
        rw [neg_div, neg_div, neg_le_neg_iff]
        have hxy_abs : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
        have hxy : ‖x - y‖ ^ 2 ≤ 1 := by
          rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (x - y)]
        exact div_le_div_of_nonneg_right hxy (by positivity)
      have hy_abs : |y| ≤ x + 1 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
      have hy_le : |y| + Real.exp 1 ≤ 2 * (x + Real.exp 1) := by
        linarith [hy_abs, hx, Real.one_le_exp zero_le_one]
      have hlog_le : Real.log (|y| + Real.exp 1) ≤ 2 * Real.log (x + Real.exp 1) := by
        have h1 := Real.log_le_log (by positivity) hy_le
        have h2 := Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : x + Real.exp 1 ≠ 0)
        have h3 := Real.log_le_log (by norm_num)
          (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ x + Real.exp 1)
        linarith
      have hden_le : 2 * (|y| + Real.exp 1) * (Real.log (|y| + Real.exp 1)) ^ 2 ≤
          8 * (2 * (x + Real.exp 1) * (Real.log (x + Real.exp 1)) ^ 2) := by
        have hsq := pow_le_pow_left₀ (by linarith [log_abs_add_exp_ge_one y]) hlog_le 2
        calc 2 * (|y| + Real.exp 1) * (Real.log (|y| + Real.exp 1)) ^ 2
            ≤ 2 * (2 * (x + Real.exp 1)) * (2 * Real.log (x + Real.exp 1)) ^ 2 := by gcongr
          _ = 8 * (2 * (x + Real.exp 1) * (Real.log (x + Real.exp 1)) ^ 2) := by ring
      have hφ_ge : (1 / 8 : ℝ) * heavyTailDensity1D x ≤ heavyTailDensity1D y := by
        rw [heavyTailDensity1D, heavyTailDensity1D, abs_of_nonneg hx, one_div, ← mul_inv]
        exact inv_anti₀ (by have := log_abs_add_exp_ge_one y; positivity) hden_le
      exact mul_le_mul hk_ge hφ_ge (mul_nonneg (by positivity) (heavyTailDensity1D_pos x).le)
        (heatKernel_pos ht _).le
    have hint_y := integrable_heatKernel_mul hpd ht x
    have hconst_val : ∫ _y in Set.Icc (x - 1) (x + 1),
        c_k * ((1 / 8 : ℝ) * heavyTailDensity1D x) = c₀ * heavyTailDensity1D x := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
      dsimp only [c₀]; ring
    have hle := setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      hint_y.integrableOn measurableSet_Icc hpt_bd
    rw [hconst_val] at hle; rw [heatFlow_apply]
    exact hle.trans (MeasureTheory.setIntegral_le_integral hint_y
      (Eventually.of_forall fun y ↦ mul_nonneg (heatKernel_pos ht _).le (hpd.nonneg y)))
  refine ⟨c₀, by positivity, fun x ↦ ?_⟩
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · rw [← heavyTailDensity1D_even x, ← heatFlow_heavyTailDensity1D_even t x]
    exact hnonneg (-x) (neg_nonneg.mpr hx)

private lemma not_integrable_heatFlow_heavyTailDensity1D_rpow {q t : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (ht : 0 < t) :
    ¬ Integrable (fun x : ℝ ↦ (heatFlow heavyTailDensity1D t x) ^ q) volume := by
  intro hint; have hpd := isProbabilityDensity_heavyTailDensity1D
  obtain ⟨c₀, hc₀_pos, hlow⟩ := heavyTailDensity1D_heatFlow_lower ht
  set ε : ℝ := (1 - q) / (4 * q); set δ₀ : ℝ := (1 - q) / (2 * q)
  set C₁ : ℝ := 2 * ε⁻¹ ^ 2 / c₀; set R₀ : ℝ := max 0 (C₁ ^ (1 / δ₀))
  have hε_pos : 0 < ε := by positivity
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hC₁_pos : 0 < C₁ := by positivity
  have hR₀_nn : 0 ≤ R₀ := le_max_left _ _
  have hpt_bd : ∀ x : ℝ, R₀ ≤ x →
      (x + Real.exp 1)⁻¹ ≤ (heatFlow heavyTailDensity1D t x) ^ q := fun x hx ↦ by
    have hx0 : 0 ≤ x := hR₀_nn.trans hx; set u : ℝ := x + Real.exp 1
    have hu_ge1 : 1 ≤ u := le_trans (Real.one_le_exp zero_le_one) (by linarith)
    have hu_pos : 0 < u := by positivity
    have hu_rpow : C₁ ≤ u ^ δ₀ := by
      have hR_le : C₁ ^ (1 / δ₀) ≤ u := by
        linarith [(le_max_right (0 : ℝ) (C₁ ^ (1 / δ₀))).trans hx, Real.exp_pos 1]
      exact (by rw [← Real.rpow_mul hC₁_pos.le, one_div_mul_cancel hδ₀_pos.ne', Real.rpow_one] :
        C₁ = (C₁ ^ (1 / δ₀)) ^ δ₀).symm ▸ Real.rpow_le_rpow (by positivity) hR_le hδ₀_pos.le
    have hden_le : 2 * u * (Real.log u) ^ 2 ≤ c₀ * u ^ (1 / q) := by
      calc 2 * u * (Real.log u) ^ 2 ≤ 2 * u * (ε⁻¹ ^ 2 * u ^ (2 * ε)) :=
            mul_le_mul_of_nonneg_left (log_sq_le_rpow hu_ge1 hε_pos) (by positivity)
        _ = c₀ * (C₁ * (u ^ (1 : ℝ) * u ^ (2 * ε))) := by
            dsimp only [C₁]; rw [Real.rpow_one]; field_simp [hc₀_pos.ne']
        _ ≤ c₀ * (u ^ δ₀ * u ^ (1 + 2 * ε)) := by rw [← Real.rpow_add hu_pos]; gcongr
        _ = c₀ * u ^ (1 / q) := by
            rw [← Real.rpow_add hu_pos]; congr 2; dsimp only [δ₀, ε]; field_simp [hq0.ne']; ring
    have hd_pos : 0 < 2 * u * (Real.log u) ^ 2 := by
      have h1 := log_abs_add_exp_ge_one x; rw [abs_of_nonneg hx0] at h1; positivity
    have hinv_le : u ^ (-(1 / q)) ≤ c₀ * heavyTailDensity1D x := by
      rw [heavyTailDensity1D, abs_of_nonneg hx0, Real.rpow_neg hu_pos.le, ← one_div,
        ← div_eq_mul_inv, div_le_div_iff₀ (Real.rpow_pos_of_pos hu_pos _) hd_pos, one_mul]
      exact hden_le
    calc u⁻¹ = (u ^ (-(1 / q))) ^ q := by
          rw [← Real.rpow_neg_one, ← Real.rpow_mul hu_pos.le]; congr 1; field_simp [hq0.ne']
      _ ≤ (heatFlow heavyTailDensity1D t x) ^ q :=
          Real.rpow_le_rpow (Real.rpow_nonneg hu_pos.le _) (hinv_le.trans (hlow x)) hq0.le
  set M_int : ℝ := ∫ x : ℝ, (heatFlow heavyTailDensity1D t x) ^ q
  have hlog_tend := Filter.tendsto_atTop_add_const_right atTop (-Real.log (R₀ + Real.exp 1))
    (Real.tendsto_log_atTop.comp (Filter.tendsto_atTop_add_const_right atTop
      (Real.exp 1) (tendsto_id : Tendsto (fun x : ℝ ↦ x) atTop atTop)))
  obtain ⟨B₁, hB₁⟩ := eventually_atTop.mp (hlog_tend.eventually_ge_atTop (M_int + 1))
  set B : ℝ := max R₀ B₁; have hRB : R₀ ≤ B := le_max_left _ _
  have hderiv : ∀ x ∈ Set.uIcc R₀ B,
      HasDerivAt (fun z : ℝ ↦ Real.log (z + Real.exp 1)) ((x + Real.exp 1)⁻¹) x := fun x hx ↦ by
    rw [Set.uIcc_of_le hRB] at hx
    exact ((Real.hasDerivAt_log
      (by linarith [Real.exp_pos 1, hR₀_nn, hx.1] : x + Real.exp 1 ≠ 0)).comp x
      ((hasDerivAt_id x).add_const (Real.exp 1))).congr_deriv (mul_one _)
  have hcont : ContinuousOn (fun x : ℝ ↦ (x + Real.exp 1)⁻¹) (Set.uIcc R₀ B) :=
    ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const) fun x hx ↦ by
      rw [Set.uIcc_of_le hRB] at hx; linarith [Real.exp_pos 1, hR₀_nn, hx.1]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hmono := setIntegral_mono_on
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hRB).mp hcont.intervalIntegrable)
    hint.integrableOn measurableSet_Ioc fun x hx ↦ hpt_bd x hx.1.le
  have hfull := MeasureTheory.setIntegral_le_integral hint
    (Eventually.of_forall fun x ↦ Real.rpow_nonneg (heatFlow_nonneg hpd ht x) q) (s := Set.Ioc R₀ B)
  have hval : ∫ x in Set.Ioc R₀ B, (x + Real.exp 1)⁻¹ =
      Real.log (B + Real.exp 1) - Real.log (R₀ + Real.exp 1) := by
    rw [← intervalIntegral.integral_of_le hRB, hftc]
  have hB := hB₁ B (le_max_right R₀ B₁)
  dsimp only [Function.comp_def, id_eq] at hB
  linarith

private lemma heavyTailDensity1D_ge_inv_rpow (x : ℝ) :
    (128 * (Real.exp 1) ^ (5 / 4 : ℝ))⁻¹ * (1 + |x|) ^ (-(5 / 4 : ℝ)) ≤
      heavyTailDensity1D x := by
  set u : ℝ := |x| + Real.exp 1
  have hu_ge1 : 1 ≤ u := le_trans (Real.one_le_exp zero_le_one) (by linarith [abs_nonneg x])
  have hu_pos : 0 < u := by positivity
  have hu_pow : u ^ (5 / 4 : ℝ) ≤ (Real.exp 1) ^ (5 / 4 : ℝ) * (1 + |x|) ^ (5 / 4 : ℝ) :=
    (Real.rpow_le_rpow hu_pos.le (by nlinarith [abs_nonneg x, Real.one_le_exp zero_le_one])
      (by norm_num)).trans_eq (Real.mul_rpow (Real.exp_pos 1).le (by positivity))
  have hden_le : 2 * u * (Real.log u) ^ 2 ≤
      128 * (Real.exp 1) ^ (5 / 4 : ℝ) * (1 + |x|) ^ (5 / 4 : ℝ) := by
    calc 2 * u * (Real.log u) ^ 2 ≤ 2 * u * ((1 / 8 : ℝ)⁻¹ ^ 2 * u ^ (2 * (1 / 8 : ℝ))) :=
          mul_le_mul_of_nonneg_left (log_sq_le_rpow hu_ge1 (by norm_num)) (by positivity)
      _ = 128 * (u ^ (1 : ℝ) * u ^ (1 / 4 : ℝ)) := by rw [Real.rpow_one]; norm_num; ring
      _ = 128 * u ^ (5 / 4 : ℝ) := by rw [← Real.rpow_add hu_pos]; norm_num
      _ ≤ 128 * (Real.exp 1) ^ (5 / 4 : ℝ) * (1 + |x|) ^ (5 / 4 : ℝ) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu_pow (by norm_num)
  rw [heavyTailDensity1D, Real.rpow_neg (by positivity), ← mul_inv, mul_assoc]
  exact inv_anti₀ (by have := log_abs_add_exp_ge_one x; positivity)
    (by dsimp only [u] at hden_le; rw [mul_assoc (128 : ℝ)] at hden_le; exact hden_le)

private lemma heavyTailDensity1D_sub_abs_le {x z : ℝ} (hx : 4 ≤ x) (hz : |z| ≤ x / 2) :
    |heavyTailDensity1D (x - z) - heavyTailDensity1D x| ≤ (12 / (1 + x) ^ 2) * |z| := by
  have hxz : x / 2 ≤ x - z := by linarith [(abs_le.mp hz).2]
  set u₁ : ℝ := x - z + Real.exp 1; set u₂ : ℝ := x + Real.exp 1
  have hu1_pos : 0 < u₁ := by linarith [Real.exp_pos 1]
  have hu2_pos : 0 < u₂ := by linarith [Real.exp_pos 1]
  set L₁ := Real.log u₁; set L₂ := Real.log u₂
  have hl1 : 1 ≤ L₁ := by
    simpa [abs_of_nonneg (by linarith : 0 ≤ x - z)] using log_abs_add_exp_ge_one (x - z)
  have hl2 : 1 ≤ L₂ := by simpa [abs_of_nonneg (by linarith : 0 ≤ x)] using log_abs_add_exp_ge_one x
  have hlog_diff : |L₂ - L₁| ≤ |z| / (x / 2) := by
    rw [abs_sub_le_iff]; refine ⟨?_, ?_⟩
    · rw [← Real.log_div hu2_pos.ne' hu1_pos.ne']
      exact (Real.log_le_sub_one_of_pos (div_pos hu2_pos hu1_pos)).trans (by
        rw [div_sub_one hu1_pos.ne', show u₂ - u₁ = z by dsimp only [u₁, u₂]; ring]
        exact div_le_div₀ (abs_nonneg z) (le_abs_self z) (by positivity)
          (by linarith [Real.exp_pos 1]))
    · rw [← Real.log_div hu1_pos.ne' hu2_pos.ne']
      exact (Real.log_le_sub_one_of_pos (div_pos hu1_pos hu2_pos)).trans (by
        rw [div_sub_one hu2_pos.ne', show u₁ - u₂ = -z by dsimp only [u₁, u₂]; ring]
        exact div_le_div₀ (abs_nonneg z) (by rw [← abs_neg]; exact le_abs_self _) (by positivity)
          (by linarith [Real.exp_pos 1]))
  set a := 2 * u₁ * L₁ ^ 2; set b := 2 * u₂ * L₂ ^ 2
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hinv_eq : heavyTailDensity1D (x - z) - heavyTailDensity1D x = (b - a) / (a * b) := by
    rw [heavyTailDensity1D, heavyTailDensity1D, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    change a⁻¹ - b⁻¹ = _; field_simp [ha_pos.ne', hb_pos.ne']
  have hnum_eq : b - a = 2 * z * L₂ ^ 2 + 2 * u₁ * (L₂ - L₁) * (L₂ + L₁) := by
    dsimp only [a, b]; have : u₂ - u₁ = z := by dsimp only [u₁, u₂]; ring
    nlinarith
  have h1_u1 : x / 2 ≤ u₁ := by linarith [Real.exp_pos 1]
  have ht1 : 2 * |z| * L₂ ^ 2 ≤ (4 * u₁ / x) * |z| * L₁ ^ 2 * L₂ ^ 2 := by
    have h1 : 1 ≤ (2 * u₁ / x) * L₁ ^ 2 := by
      have : 1 ≤ 2 * u₁ / x := by rw [one_le_div (by positivity)]; linarith
      nlinarith [show 1 ≤ L₁ ^ 2 by nlinarith]
    calc 2 * |z| * L₂ ^ 2 = 2 * |z| * 1 * L₂ ^ 2 := by ring
      _ ≤ 2 * |z| * ((2 * u₁ / x) * L₁ ^ 2) * L₂ ^ 2 := by gcongr
      _ = (4 * u₁ / x) * |z| * L₁ ^ 2 * L₂ ^ 2 := by ring
  have ht2 : 2 * u₁ * |L₂ - L₁| * (L₂ + L₁) ≤ (8 * u₁ / x) * |z| * L₁ ^ 2 * L₂ ^ 2 := by
    have hsum : L₂ + L₁ ≤ 2 * L₁ ^ 2 * L₂ ^ 2 := by
      nlinarith [sq_nonneg (L₁ - 1), sq_nonneg (L₂ - 1)]
    calc 2 * u₁ * |L₂ - L₁| * (L₂ + L₁)
        ≤ 2 * u₁ * (|z| / (x / 2)) * (2 * L₁ ^ 2 * L₂ ^ 2) := by gcongr
      _ = (8 * u₁ / x) * |z| * L₁ ^ 2 * L₂ ^ 2 := by ring
  have hnum_bd : |b - a| ≤ (12 * u₁ / x) * |z| * L₁ ^ 2 * L₂ ^ 2 := by
    rw [hnum_eq]; refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hu1_pos,
      abs_of_pos (sq_pos_of_pos (by linarith : 0 < L₂)), abs_of_pos (by linarith : 0 < L₂ + L₁)]
    calc 2 * |z| * L₂ ^ 2 + 2 * u₁ * |L₂ - L₁| * (L₂ + L₁)
        ≤ (4 * u₁ / x) * |z| * L₁ ^ 2 * L₂ ^ 2 + (8 * u₁ / x) * |z| * L₁ ^ 2 * L₂ ^ 2 :=
          add_le_add ht1 ht2
      _ = (12 * u₁ / x) * |z| * L₁ ^ 2 * L₂ ^ 2 := by ring
  have h3 : 3 / (x * u₂) ≤ 12 / (1 + x) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show x ≤ u₂ by linarith [Real.exp_pos 1]]
  rw [hinv_eq, abs_div, abs_of_pos (mul_pos ha_pos hb_pos)]
  calc |b - a| / (a * b) ≤
    ((12 * u₁ / x) * |z| * L₁ ^ 2 * L₂ ^ 2) / (4 * u₁ * u₂ * L₁ ^ 2 * L₂ ^ 2) := by
        refine div_le_div_of_nonneg_right hnum_bd (mul_pos ha_pos hb_pos).le |>.trans_eq ?_
        dsimp only [a, b]; ring
    _ = (3 / (x * u₂)) * |z| := by
        field_simp [hu1_pos.ne', hu2_pos.ne', (by linarith : L₁ ≠ 0), (by linarith : L₂ ≠ 0)]
        ring
    _ ≤ (12 / (1 + x) ^ 2) * |z| := mul_le_mul_of_nonneg_right h3 (abs_nonneg z)

private lemma abs_fderiv_heatFlow_heavyTailDensity1D_le {t : ℝ} (ht : 0 < t) :
    ∃ C > 0, ∀ x : ℝ, ‖fderiv ℝ (heatFlow heavyTailDensity1D t) x‖ ≤ C / (1 + |x|) ^ 2 := by
  have hpd := isProbabilityDensity_heavyTailDensity1D; let K' := heatKernelDeriv1D t
  have hK'_odd : ∀ z : ℝ, K' (-z) = -K' z := fun z ↦ by
    dsimp only [K', heatKernelDeriv1D]; rw [heatKernel_neg]; ring
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_norm_iteratedFDeriv_heatKernel_le_const (E := ℝ) ht 1
  have hK'_bd : ∀ z : ℝ, |K' z| ≤ C₁ := fun z ↦ by
    dsimp only [K']
    rw [← fderiv_heatKernel_oneDim_one ht z, ← clm_real_norm_eq_abs_one]
    simpa [norm_iteratedFDeriv_fderiv] using hC₁ z
  have hK'_cont : Continuous K' :=
    (contDiff_heatKernel t (k := 0)).continuous.mul ((continuous_id.neg).div_const (2 * t))
  have hfd_repr : ∀ x : ℝ, fderiv ℝ (heatFlow heavyTailDensity1D t) x 1 =
      ∫ z : ℝ, heavyTailDensity1D (x - z) * K' z := fun x ↦ by
    rw [fderiv_heatFlow_oneDim_eq hpd ht x,
      ← integral_sub_left_eq_self (fun y : ℝ ↦ K' (x - y) * heavyTailDensity1D y) volume x]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [sub_sub_cancel, mul_comm])
  have hnorm_even : ∀ x : ℝ,
      ‖fderiv ℝ (heatFlow heavyTailDensity1D t) (-x)‖ =
        ‖fderiv ℝ (heatFlow heavyTailDensity1D t) x‖ := fun x ↦ by
    rw [clm_real_norm_eq_abs_one, clm_real_norm_eq_abs_one]
    have hcd := (contDiff_heatFlow hpd.integrable ht).differentiable (by norm_num)
    have hsub : HasDerivAt (fun y : ℝ ↦ heatFlow heavyTailDensity1D t (-y))
        (-fderiv ℝ (heatFlow heavyTailDensity1D t) (-x) 1) x := by
      refine (((hcd (-x)).hasFDerivAt.comp x
        (hasFDerivAt_id (𝕜 := ℝ) x).neg).hasDerivAt).congr_deriv ?_
      simp
    have hfun_even : (fun y : ℝ ↦ heatFlow heavyTailDensity1D t (-y)) =
        heatFlow heavyTailDensity1D t := funext (heatFlow_heavyTailDensity1D_even t)
    rw [hfun_even] at hsub
    have heq := hsub.unique (hcd x).hasFDerivAt.hasDerivAt
    rw [show fderiv ℝ (heatFlow heavyTailDensity1D t) (-x) 1 =
      -(fderiv ℝ (heatFlow heavyTailDensity1D t) x 1) by linarith, abs_neg]
  obtain ⟨C₃, _, hC₃⟩ := TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := ℝ) ht 3
  have h2t : 0 < 2 * t := by positivity
  set M₂ : ℝ := (4 * π * (2 * t)) ^ (-(finrank ℝ ℝ : ℝ) / 2)
  have hK'_pow2 : ∀ z : ℝ, (1 + |z|) ^ 2 * |K' z| ≤ (C₃ / (2 * t)) * heatKernel (2 * t) z :=
    fun z ↦ by
    have h1 : |K' z| ≤ ((1 + |z|) / (2 * t)) * heatKernel t z := by
      dsimp only [K', heatKernelDeriv1D]
      rw [abs_mul, abs_of_pos (heatKernel_pos ht z), abs_div, abs_neg,
        abs_of_pos (by positivity : 0 < 2 * t), mul_comm (heatKernel t z)]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity))
        (heatKernel_pos ht z).le
    calc (1 + |z|) ^ 2 * |K' z|
        ≤ (1 + |z|) ^ 2 * (((1 + |z|) / (2 * t)) * heatKernel t z) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((1 + ‖z‖) ^ 3 * heatKernel t z) / (2 * t) := by
          rw [Real.norm_eq_abs]; ring
      _ ≤ (C₃ * heatKernel (2 * t) z) / (2 * t) :=
          div_le_div_of_nonneg_right (hC₃ z) (by positivity)
      _ = (C₃ / (2 * t)) * heatKernel (2 * t) z := by ring
  have hint_prod_K' : Integrable (fun z : ℝ ↦ (1 + |z|) * |K' z|) volume :=
    ((integrable_heatKernel h2t).const_mul (C₃ / (2 * t))).mono'
      ((continuous_const.add continuous_abs).mul hK'_cont.abs).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
        have h1 : (1 + |z|) * |K' z| ≤ (1 + |z|) ^ 2 * |K' z| :=
          calc (1 + |z|) * |K' z| = 1 * ((1 + |z|) * |K' z|) := (one_mul _).symm
            _ ≤ (1 + |z|) * ((1 + |z|) * |K' z|) :=
                mul_le_mul_of_nonneg_right (by linarith [abs_nonneg z]) (by positivity)
            _ = (1 + |z|) ^ 2 * |K' z| := by ring
        exact h1.trans (hK'_pow2 z))
  have hint_zK' : Integrable (fun z : ℝ ↦ |z| * |K' z|) volume :=
    hint_prod_K'.mono' (continuous_abs.mul hK'_cont.abs).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg z) (abs_nonneg (K' z)))]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have hint_K' : Integrable K' volume :=
    hint_prod_K'.mono' hK'_cont.aestronglyMeasurable (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [abs_nonneg z]))
  set I₁ : ℝ := ∫ z : ℝ, |z| * |K' z|
  have _hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ by positivity
  set C_tail : ℝ := 2 * C₃ * M₂ / t; set C_all : ℝ := max (25 * C₁) (C_tail + 12 * I₁) + 1
  have hnonneg : ∀ x : ℝ, 0 ≤ x →
      ‖fderiv ℝ (heatFlow heavyTailDensity1D t) x‖ ≤ C_all / (1 + x) ^ 2 := fun x hx ↦ by
    rw [clm_real_norm_eq_abs_one, hfd_repr x]
    have hint_prod : Integrable (fun z : ℝ ↦ heavyTailDensity1D (x - z) * K' z) volume :=
      ((hpd.integrable.comp_sub_left x).const_mul C₁).mono'
        ((hpd.integrable.aestronglyMeasurable.comp_quasiMeasurePreserving
          (volume.measurePreserving_sub_left x).quasiMeasurePreserving).mul
          hK'_cont.aestronglyMeasurable) (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heavyTailDensity1D_pos _), mul_comm]
          exact mul_le_mul_of_nonneg_right (hK'_bd z) (hpd.nonneg _))
    rcases lt_or_ge x 4 with hx4 | hx4
    · calc |∫ z : ℝ, heavyTailDensity1D (x - z) * K' z|
          ≤ ∫ z : ℝ, C₁ * heavyTailDensity1D (x - z) := (abs_integral_le_integral_abs).trans
            (integral_mono hint_prod.abs ((hpd.integrable.comp_sub_left x).const_mul C₁) fun z ↦ by
              rw [abs_mul, abs_of_pos (heavyTailDensity1D_pos _), mul_comm]
              exact mul_le_mul_of_nonneg_right (hK'_bd z) (hpd.nonneg _))
        _ = C₁ := by
            rw [integral_const_mul, integral_sub_left_eq_self heavyTailDensity1D volume x,
              hpd.integral_eq_one, mul_one]
        _ ≤ (25 * C₁) / (1 + x) ^ 2 := by
            rw [le_div_iff₀ (by positivity), mul_comm (25 : ℝ) C₁]
            exact mul_le_mul_of_nonneg_left (by nlinarith) hC₁_pos.le
        _ ≤ C_all / (1 + x) ^ 2 := by
            gcongr; exact le_trans (le_max_left _ _) (by linarith)
    · set s : Set ℝ := Set.Icc (-x / 2) (x / 2)
      have h_out : |∫ z in sᶜ, heavyTailDensity1D (x - z) * K' z| ≤ C_tail / (1 + x) ^ 2 := by
        refine abs_setIntegral_compl_le measurableSet_Icc hint_prod (hpd.integrable.comp_sub_left x)
          (fun z ↦ hpd.nonneg (x - z))
          (by rw [integral_sub_left_eq_self heavyTailDensity1D volume x, hpd.integral_eq_one])
          (by positivity) fun z hz ↦ ?_
        have hz_abs : x / 2 < |z| := by
          rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hz
          rcases hz with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hK_le :=
          (hK'_pow2 z).trans (mul_le_mul_of_nonneg_left (heatKernel_le h2t z) (by positivity))
        have hbd : |K' z| ≤ C_tail / (1 + x) ^ 2 := by
          calc |K' z| ≤ ((C₃ / (2 * t)) * M₂) / (1 + |z|) ^ 2 := by
                rw [le_div_iff₀ (by positivity), mul_comm]; exact hK_le
            _ ≤ ((C₃ / (2 * t)) * M₂) / ((1 + x) ^ 2 / 4) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
            _ = C_tail / (1 + x) ^ 2 := by dsimp only [C_tail]; field_simp; ring
        rw [abs_mul, abs_of_pos (heavyTailDensity1D_pos _), mul_comm]
        exact mul_le_mul_of_nonneg_right hbd (hpd.nonneg _)
      have hK'_s_zero : ∫ z in s, K' z = 0 := by
        have hIoc : ∫ z in s, K' z = ∫ z in (-(x / 2))..(x / 2), K' z := by
          rw [show s = Set.Icc (-(x / 2)) (x / 2) by simp [s, neg_div],
            MeasureTheory.integral_Icc_eq_integral_Ioc,
              ← intervalIntegral.integral_of_le (by linarith)]
        have hcomp := intervalIntegral.integral_comp_neg (f := K') (a := -(x / 2)) (b := x / 2)
        rw [neg_neg] at hcomp
        have hneg : ∫ z in (-(x / 2))..(x / 2), K' (-z) = -(∫ z in (-(x / 2))..(x / 2), K' z) := by
          simp_rw [hK'_odd]; exact intervalIntegral.integral_neg
        rw [hIoc]; linarith
      have h_in : |∫ z in s, heavyTailDensity1D (x - z) * K' z| ≤ (12 * I₁) / (1 + x) ^ 2 := by
        have hint_diff : IntegrableOn
            (fun z : ℝ ↦ (heavyTailDensity1D (x - z) - heavyTailDensity1D x) * K' z) s volume :=
          (hint_prod.integrableOn.sub
            (hint_K'.const_mul (heavyTailDensity1D x)).integrableOn).congr_fun
            (fun z _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Icc
        have h_eq : ∫ z in s, heavyTailDensity1D (x - z) * K' z =
            ∫ z in s, (heavyTailDensity1D (x - z) - heavyTailDensity1D x) * K' z := by
          have hsub : ∫ z in s, (heavyTailDensity1D (x - z) - heavyTailDensity1D x) * K' z =
              (∫ z in s, heavyTailDensity1D (x - z) * K' z) -
                (∫ z in s, heavyTailDensity1D x * K' z) := by
            simp_rw [sub_mul]
            exact integral_sub hint_prod.integrableOn
              (hint_K'.const_mul (heavyTailDensity1D x)).integrableOn
          rw [hsub, integral_const_mul, hK'_s_zero, mul_zero, sub_zero]
        rw [h_eq]
        exact (abs_integral_le_integral_abs).trans ((setIntegral_mono_on hint_diff.abs
          (hint_zK'.const_mul _).integrableOn measurableSet_Icc fun z hz ↦ by
            rw [abs_mul, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (heavyTailDensity1D_sub_abs_le hx4 (abs_le.mpr ⟨by linarith [hz.1],
                by linarith [hz.2]⟩))
              (abs_nonneg _)).trans
          ((setIntegral_le_integral (hint_zK'.const_mul _) (Eventually.of_forall fun z ↦
            mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))).trans_eq
            (by rw [integral_const_mul]; dsimp only [I₁]; ring)))
      calc |∫ z : ℝ, heavyTailDensity1D (x - z) * K' z|
          ≤ |∫ z in s, heavyTailDensity1D (x - z) * K' z| +
              |∫ z in sᶜ, heavyTailDensity1D (x - z) * K' z| := by
            rw [← integral_add_compl measurableSet_Icc hint_prod]; exact abs_add_le _ _
        _ ≤ C_all / (1 + x) ^ 2 :=
            (add_le_add h_in h_out).trans (by
              rw [← add_div, add_comm]; gcongr; exact le_trans (le_max_right _ _) (by linarith))
  refine ⟨C_all, by positivity, fun x ↦ ?_⟩
  rcases le_total 0 x with hx | hx
  · simpa [abs_of_nonneg hx] using hnonneg x hx
  · rw [← hnorm_even x, abs_of_nonpos hx]
    exact hnonneg (-x) (neg_nonneg.mpr hx)

/-- **One-dimensional sub-unit ($q \in (0, 1)$) counterexample**: for every $q \in (0, 1)$,
`heavyTailDensity1D` is a probability density on $\mathbb{R}$, yet for every $t > 0$:
1. $\phi_t^q \notin L^1(\mathbb{R})$;
2. Lean's totalized Tsallis entropy gives $S_q(\phi_t) = 1 / (q - 1)$ identically;
3. $0 < I_q(\phi_t)$;
4. the generalized de Bruijn identity $\frac{d}{dt} S_q(\phi_t) = I_q(\phi_t)$ fails without an
   integrability assumption. -/
theorem subUnit_heavyTail_counterexample {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    InformationTheory.IsProbabilityDensity heavyTailDensity1D ∧
    (∀ t : ℝ, 0 < t →
      ¬ Integrable (fun x : ℝ ↦ (heatFlow heavyTailDensity1D t x) ^ q) volume) ∧
    (∀ t : ℝ, 0 < t →
      tsallisEntropyReal q (heatFlow heavyTailDensity1D t) = 1 / (q - 1)) ∧
    (∀ t : ℝ, 0 < t →
      0 < qFisherInfo q (heatFlow heavyTailDensity1D t)) ∧
    (∀ t : ℝ, 0 < t →
      deriv (fun s : ℝ ↦ tsallisEntropyReal q (heatFlow heavyTailDensity1D s)) t ≠
        qFisherInfo q (heatFlow heavyTailDensity1D t)) := by
  have hpd := isProbabilityDensity_heavyTailDensity1D
  have hnot_int : ∀ t : ℝ, 0 < t →
      ¬ Integrable (fun x : ℝ ↦ (heatFlow heavyTailDensity1D t x) ^ q) volume :=
    fun t ht ↦ not_integrable_heatFlow_heavyTailDensity1D_rpow hq0 hq1 ht
  have htsallis : ∀ t : ℝ, 0 < t →
      tsallisEntropyReal q (heatFlow heavyTailDensity1D t) = 1 / (q - 1) := fun t ht ↦ by
    rw [tsallisEntropyReal_of_ne_one hq1.ne, integral_undef (hnot_int t ht), sub_zero]
  have hfish_pos : ∀ t : ℝ, 0 < t → 0 < qFisherInfo q (heatFlow heavyTailDensity1D t) := by
    intro t ht; rw [qFisherInfo_def]
    set φt := heatFlow heavyTailDensity1D t; set u := fun y : ℝ ↦ (φt y) ^ (q / 2)
    have hφ_cd : ContDiff ℝ 1 φt := (contDiff_heatFlow hpd.integrable ht).of_le (by norm_num)
    have hu_cd : ContDiff ℝ 1 u := hφ_cd.rpow_const_of_ne fun x ↦ (heatFlow_pos hpd ht x).ne'
    have hgrad_cont : Continuous (fun x : ℝ ↦ ‖∇ u x‖ ^ 2) :=
      ((InnerProductSpace.toDual ℝ ℝ).symm.continuous.comp
        (hu_cd.continuous_fderiv one_ne_zero)).norm.pow 2
    obtain ⟨c₀, hc₀_pos, hlow⟩ := heavyTailDensity1D_heatFlow_lower ht
    obtain ⟨C_d, _, hderiv_le⟩ := abs_fderiv_heatFlow_heavyTailDensity1D_le ht
    set c_lo : ℝ := c₀ * (128 * (Real.exp 1) ^ (5 / 4 : ℝ))⁻¹
    have hc_lo_pos : 0 < c_lo := by positivity
    set r : ℝ := 4 - (2 - q) * (5 / 4 : ℝ); set K_bd : ℝ := (q / 2) ^ 2 * c_lo ^ (q - 2) * C_d ^ 2
    have hr : (finrank ℝ ℝ : ℝ) < r := by
      rw [finrank_self, Nat.cast_one]; dsimp only [r]; linarith
    have hgrad_int : Integrable (fun x : ℝ ↦ ‖∇ u x‖ ^ 2) volume := by
      refine ((integrable_one_add_norm hr).const_mul K_bd).mono' hgrad_cont.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hφ_pos : 0 < φt x := heatFlow_pos hpd ht x
      have hfd_eq : fderiv ℝ u x = ((q / 2) * (φt x) ^ (q / 2 - 1)) • fderiv ℝ φt x :=
        ContinuousLinearMap.ext fun v ↦ fderiv_rpow_apply hφ_cd hφ_pos (q / 2) v
      have hnorm_eq : ‖∇ u x‖ ^ 2 = (q / 2) ^ 2 * (φt x) ^ (q - 2) * ‖fderiv ℝ φt x‖ ^ 2 := by
        change ‖(InnerProductSpace.toDual ℝ ℝ).symm (fderiv ℝ u x)‖ ^ 2 = _
        rw [LinearIsometryEquiv.norm_map, hfd_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          mul_pow, ← Real.rpow_natCast ((φt x) ^ (q / 2 - 1)) 2, ← Real.rpow_mul hφ_pos.le]
        congr 2; push_cast; ring
      have hφ_lo : c_lo * (1 + |x|) ^ (-(5 / 4 : ℝ)) ≤ φt x :=
        ((show c_lo * (1 + |x|) ^ (-(5 / 4 : ℝ)) =
            c₀ * ((128 * (Real.exp 1) ^ (5 / 4 : ℝ))⁻¹ * (1 + |x|) ^ (-(5 / 4 : ℝ))) by
            dsimp only [c_lo]; ring).trans_le
          (mul_le_mul_of_nonneg_left (heavyTailDensity1D_ge_inv_rpow x) hc₀_pos.le)).trans
          (hlow x)
      have hrpow_lo : (φt x) ^ (q - 2) ≤
          c_lo ^ (q - 2) * (1 + |x|) ^ ((2 - q) * (5 / 4 : ℝ)) :=
        (Real.rpow_le_rpow_of_nonpos (by positivity) hφ_lo (by linarith)).trans_eq (by
          rw [Real.mul_rpow hc_lo_pos.le (Real.rpow_nonneg (by positivity) _),
            ← Real.rpow_mul (by positivity)]; congr 2; ring)
      have hfd_sq : ‖fderiv ℝ φt x‖ ^ 2 ≤ C_d ^ 2 * (1 + |x|) ^ (-(4 : ℝ)) :=
        (pow_le_pow_left₀ (norm_nonneg _) (hderiv_le x) 2).trans_eq (by
          rw [div_pow, Real.rpow_neg (by positivity), ← Real.rpow_natCast,
            div_eq_mul_inv, ← pow_mul]; norm_num)
      calc ‖∇ u x‖ ^ 2 = (q / 2) ^ 2 * (φt x) ^ (q - 2) * ‖fderiv ℝ φt x‖ ^ 2 := hnorm_eq
        _ ≤ K_bd * (1 + ‖x‖) ^ (-r) :=
            (mul_le_mul (mul_le_mul_of_nonneg_left hrpow_lo (by positivity)) hfd_sq (sq_nonneg _)
              (by positivity)).trans_eq (by
              rw [Real.norm_eq_abs]
              calc (q / 2) ^ 2 * (c_lo ^ (q - 2) * (1 + |x|) ^ ((2 - q) * (5 / 4 : ℝ))) *
                    (C_d ^ 2 * (1 + |x|) ^ (-(4 : ℝ)))
                  = ((q / 2) ^ 2 * c_lo ^ (q - 2) * C_d ^ 2) *
                      ((1 + |x|) ^ ((2 - q) * (5 / 4 : ℝ)) * (1 + |x|) ^ (-(4 : ℝ))) := by ring
                _ = K_bd * (1 + |x|) ^ (-r) := by
                    rw [← Real.rpow_add (by positivity : 0 < 1 + |x|)]
                    dsimp only [K_bd, r]; ring_nf)
    rcases lt_or_eq_of_le (integral_nonneg fun _ ↦ sq_nonneg _ : 0 ≤ ∫ x : ℝ, ‖∇ u x‖ ^ 2) with
      hlt | heq0
    · exact mul_pos (div_pos (by norm_num) hq0) hlt
    · exfalso
      have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hgrad_int).mp heq0.symm
      have hfd0 : ∀ x : ℝ, fderiv ℝ u x = 0 := fun x ↦ by
        have hgrad0 : ‖∇ u x‖ = 0 := sq_eq_zero_iff.mp
          (congrFun (Measure.eq_of_ae_eq hae0 hgrad_cont continuous_zero) x)
        change ‖(InnerProductSpace.toDual ℝ ℝ).symm (fderiv ℝ u x)‖ = 0 at hgrad0
        rw [LinearIsometryEquiv.norm_map] at hgrad0; exact norm_eq_zero.mp hgrad0
      have hφ_const : ∀ x : ℝ, φt x = φt 0 := fun x ↦ by
        have hx := congrArg (fun a : ℝ ↦ a ^ (2 / q))
          (is_const_of_fderiv_eq_zero (hu_cd.differentiable one_ne_zero) hfd0 x 0)
        dsimp only [u] at hx
        rw [← Real.rpow_mul (heatFlow_nonneg hpd ht x),
          ← Real.rpow_mul (heatFlow_nonneg hpd ht 0),
          show q / 2 * (2 / q) = 1 by field_simp [hq0.ne'], Real.rpow_one, Real.rpow_one] at hx
        exact hx
      set c := φt 0; have hc_pos : 0 < c := heatFlow_pos hpd ht 0
      have hset_le := MeasureTheory.setIntegral_le_integral (integrable_heatFlow hpd ht)
        (Eventually.of_forall (heatFlow_nonneg hpd ht)) (s := Set.Icc 0 (2 / c))
      have hlhs : ∫ x in Set.Icc (0 : ℝ) (2 / c), φt x = 2 := by
        rw [setIntegral_congr_fun measurableSet_Icc (fun x _ ↦ hφ_const x), setIntegral_const,
          smul_eq_mul, Real.volume_real_Icc_of_le (by positivity : (0 : ℝ) ≤ 2 / c), sub_zero]
        field_simp [hc_pos.ne']
      rw [hlhs, integral_heatFlow hpd ht] at hset_le; linarith
  have hderiv_ne : ∀ t : ℝ, 0 < t →
      deriv (fun s : ℝ ↦ tsallisEntropyReal q (heatFlow heavyTailDensity1D s)) t ≠
        qFisherInfo q (heatFlow heavyTailDensity1D t) := fun t ht ↦ by
    have hev : (fun s : ℝ ↦ tsallisEntropyReal q (heatFlow heavyTailDensity1D s)) =ᶠ[𝓝 t]
        fun _ : ℝ ↦ 1 / (q - 1) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs; exact htsallis s hs
    rw [hev.deriv_eq, deriv_const]; exact (hfish_pos t ht).ne
  exact ⟨hpd, hnot_int, htsallis, hfish_pos, hderiv_ne⟩

end HeavyTailCounterexample

section BumpCounterexample

private def bumpCenter (n : ℕ) : ℝ := 10 * ((n + 1 : ℝ) ^ 2)
private def bumpInterval (n : ℕ) : Set ℝ := Set.Icc (bumpCenter n) (bumpCenter n + 1)
private def bumpTestInterval (n : ℕ) : Set ℝ := Set.Icc (bumpCenter n + 2) (bumpCenter n + 3)
private def bumpWeight (α : ℝ) (n : ℕ) : ℝ := ((n + 1 : ℝ)) ^ (-α)
private def bumpTotal (α : ℝ) : ℝ := ∑' n : ℕ, bumpWeight α n
private def bumpProb (α : ℝ) (n : ℕ) : ℝ := bumpWeight α n / bumpTotal α
private def bumpDensity (α : ℝ) (y : ℝ) : ℝ :=
  ∑' n : ℕ, (bumpInterval n).indicator (fun _ ↦ bumpProb α n) y

private lemma bumpCenter_step (n : ℕ) : bumpCenter n + 3 < bumpCenter (n + 1) := by
  simp only [bumpCenter, Nat.cast_add, Nat.cast_one]
  nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]

private lemma bumpCenter_mono : Monotone bumpCenter :=
  monotone_nat_of_le_succ fun n ↦ by linarith [bumpCenter_step n]

private lemma pairwise_disjoint_bumpInterval :
    Pairwise (fun m n ↦ Disjoint (bumpInterval m) (bumpInterval n)) := by
  intro m n hne; wlog hmn : m < n with H
  · exact (H hne.symm (lt_of_le_of_ne (not_lt.mp hmn) hne.symm)).symm
  rw [Set.disjoint_iff]; intro y hy; linarith [hy.1.2, hy.2.1, bumpCenter_step m,
    bumpCenter_mono hmn]

private lemma pairwise_disjoint_bumpTestInterval :
    Pairwise (fun m n ↦ Disjoint (bumpTestInterval m) (bumpTestInterval n)) := by
  intro m n hne; wlog hmn : m < n with H
  · exact (H hne.symm (lt_of_le_of_ne (not_lt.mp hmn) hne.symm)).symm
  rw [Set.disjoint_iff]; intro x hx; linarith [hx.1.2, hx.2.1, bumpCenter_step m,
    bumpCenter_mono hmn]

private lemma summable_bumpWeight {α : ℝ} (hα : 1 < α) : Summable (bumpWeight α) := by
  refine ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hα)).congr fun n ↦ ?_
  dsimp only [bumpWeight]
  rw [Real.rpow_neg (by positivity), ← one_div]
  push_cast; rfl

private lemma bumpTotal_pos {α : ℝ} (hα : 1 < α) : 0 < bumpTotal α := by
  have h0 : bumpWeight α 0 = 1 := by simp [bumpWeight]
  have hle := (summable_bumpWeight hα).le_tsum 0 fun _ _ ↦ Real.rpow_nonneg (by positivity) _
  change bumpWeight α 0 ≤ bumpTotal α at hle
  linarith

private lemma bumpProb_pos {α : ℝ} (hα : 1 < α) (n : ℕ) : 0 < bumpProb α n :=
  div_pos (Real.rpow_pos_of_pos (by positivity) _) (bumpTotal_pos hα)

private lemma summable_bumpProb {α : ℝ} (hα : 1 < α) : Summable (bumpProb α) :=
  (summable_bumpWeight hα).div_const (bumpTotal α)

private lemma tsum_bumpProb {α : ℝ} (hα : 1 < α) : ∑' n : ℕ, bumpProb α n = 1 := by
  simp_rw [bumpProb, tsum_div_const, bumpTotal]; exact div_self (bumpTotal_pos hα).ne'

private lemma bumpDensity_eq_on_bumpInterval {α : ℝ} {n : ℕ} {y : ℝ}
    (hy : y ∈ bumpInterval n) : bumpDensity α y = bumpProb α n := by
  rw [bumpDensity, tsum_eq_single n]; · simp [hy]
  · intro k hkn
    have hnot : y ∉ bumpInterval k :=
      fun hk ↦ Set.disjoint_left.mp (pairwise_disjoint_bumpInterval hkn) hk hy
    simp [hnot]

private lemma isProbabilityDensity_bumpDensity {α : ℝ} (hα : 1 < α) :
    InformationTheory.IsProbabilityDensity (bumpDensity α) := by
  have hsumm : ∀ y : ℝ,
    Summable (fun n : ℕ ↦ (bumpInterval n).indicator (fun _ ↦ bumpProb α n) y) :=
    fun y ↦ (summable_bumpProb hα).of_nonneg_of_le
      (fun n ↦ Set.indicator_nonneg (fun _ _ ↦ (bumpProb_pos hα n).le) _)
      (fun n ↦ by by_cases hy : y ∈ bumpInterval n <;> simp [hy, (bumpProb_pos hα n).le])
  have hnn : ∀ y : ℝ, 0 ≤ bumpDensity α y := fun y ↦
    tsum_nonneg fun n ↦ Set.indicator_nonneg (fun _ _ ↦ (bumpProb_pos hα n).le) _
  have hmeas_term : ∀ n : ℕ,
      Measurable (fun y : ℝ ↦ (bumpInterval n).indicator (fun _ ↦ bumpProb α n) y) := fun _ ↦
    measurable_const.indicator measurableSet_Icc
  have hmeas : Measurable (bumpDensity α) := measurable_of_tendsto_metrizable
    (f := fun N y ↦ ∑ n ∈ Finset.range N, (bumpInterval n).indicator (fun _ ↦ bumpProb α n) y)
    (fun _ ↦ Finset.measurable_sum _ fun n _ ↦ hmeas_term n)
    (tendsto_pi_nhds.mpr fun y ↦ (hsumm y).hasSum.tendsto_sum_nat)
  have hlint : ∫⁻ y : ℝ, ENNReal.ofReal (bumpDensity α y) = 1 := by
    rw [show (fun y : ℝ ↦ ENNReal.ofReal (bumpDensity α y)) = fun y : ℝ ↦
      ∑' n : ℕ, ENNReal.ofReal ((bumpInterval n).indicator (fun _ ↦ bumpProb α n) y) from
      funext fun y ↦ ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ Set.indicator_nonneg (fun _ _ ↦ (bumpProb_pos hα n).le) _) (hsumm y),
      lintegral_tsum fun n ↦ (hmeas_term n).ennreal_ofReal.aemeasurable]
    have hterm : ∀ n : ℕ,
        ∫⁻ y : ℝ, ENNReal.ofReal ((bumpInterval n).indicator (fun _ ↦ bumpProb α n) y) =
          ENNReal.ofReal (bumpProb α n) := fun n ↦ by
      rw [show (fun y : ℝ ↦ ENNReal.ofReal ((bumpInterval n).indicator (fun _ ↦ bumpProb α n) y)) =
          (Set.Icc (bumpCenter n) (bumpCenter n + 1)).indicator
            (fun _ ↦ ENNReal.ofReal (bumpProb α n)) by
          ext y
          by_cases hy : y ∈ Set.Icc (bumpCenter n) (bumpCenter n + 1) <;>
            simp [bumpInterval, hy],
        lintegral_indicator measurableSet_Icc, setLIntegral_const,
        Real.volume_Icc, show bumpCenter n + 1 - bumpCenter n = 1 by ring,
        ENNReal.ofReal_one, mul_one]
    simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ (bumpProb_pos hα n).le) (summable_bumpProb hα), tsum_bumpProb hα, ENNReal.ofReal_one]
  refine ⟨hnn, ⟨hmeas.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_norm, show (fun y : ℝ ↦ ENNReal.ofReal ‖bumpDensity α y‖) =
      fun y : ℝ ↦ ENNReal.ofReal (bumpDensity α y) from
      funext fun y ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hnn y)], hlint]
    exact ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hmeas.aestronglyMeasurable,
      hlint, ENNReal.toReal_one]

private lemma heatKernel_bump_tail_le {α t : ℝ} (hα : 1 < α) (ht : 0 < t) :
    ∃ C_t > 0, ∀ (n : ℕ) (x y : ℝ), x ∈ bumpTestInterval n → y ∉ bumpInterval n →
      bumpDensity α y ≠ 0 →
      heatKernel t (x - y) ≤ (C_t / (n + 1 : ℝ)) * bumpProb α n ∧
      |heatKernelDeriv1D t (x - y)| ≤ (C_t / (2 * t) / (n + 1 : ℝ)) * bumpProb α n := by
  set K₀ : ℕ := ⌈α⌉₊ + 2
  obtain ⟨C, hC_pos, hC⟩ := TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := ℝ) ht K₀
  have h2t : 0 < 2 * t := by positivity
  set M₂ : ℝ := (4 * π * (2 * t)) ^ (-(finrank ℝ ℝ : ℝ) / 2); set S : ℝ := bumpTotal α
  have hS_pos : 0 < S := bumpTotal_pos hα
  refine ⟨C * M₂ * S, by positivity, fun n x y hx hy_out hy_nz ↦ ?_⟩
  have h_ex : ∃ k : ℕ, y ∈ bumpInterval k := by
    by_contra hnone; push Not at hnone; exact hy_nz (by simp [bumpDensity, fun k ↦ hnone k])
  obtain ⟨k, hy_k⟩ := h_ex
  have hkn : k ≠ n := fun h ↦ hy_out (h ▸ hy_k)
  have hdist : (n + 1 : ℝ) ≤ |x - y| := by
    rcases lt_or_gt_of_ne hkn with hkn' | hnk'
    · have hk_le : (k + 1 : ℝ) ≤ n := by exact_mod_cast hkn'
      have _hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have _hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hbc : bumpCenter k + 1 ≤ bumpCenter n := by simp only [bumpCenter]; nlinarith
      rw [abs_of_nonneg (by linarith [hx.1, hy_k.2, hbc])]
      linarith [hx.1, hy_k.2, show (n + 1 : ℝ) ≤ bumpCenter n + 2 - (bumpCenter k + 1) by
        simp only [bumpCenter]; nlinarith]
    · have hmono := bumpCenter_mono hnk'; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [abs_of_nonpos (by linarith [hx.2, hy_k.1, hmono, bumpCenter_step n])]
      linarith [hx.2, hy_k.1, hmono, show (n + 1 : ℝ) ≤ bumpCenter (n + 1) - (bumpCenter n + 3) by
        simp only [bumpCenter, Nat.cast_add, Nat.cast_one]; nlinarith]
  have hpow1 : (n + 1 : ℝ) ^ (α + 1) ≤ (1 + ‖x - y‖) ^ (⌈α⌉₊ + 1) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
      (by have := Nat.le_ceil α; push_cast; linarith)).trans_eq (Real.rpow_natCast _ _) |>.trans
      (pow_le_pow_left₀ (by positivity) (by rw [Real.norm_eq_abs]; linarith) _)
  have hC_xy := (hC (x - y)).trans (mul_le_mul_of_nonneg_left (heatKernel_le h2t _) hC_pos.le)
  have hadd : (n + 1 : ℝ) ^ (α + 1) = (n + 1 : ℝ) ^ α * (n + 1 : ℝ) := by
    rw [Real.rpow_add (by positivity), Real.rpow_one]
  refine ⟨?_, ?_⟩
  · have hpow2 :=
      hpow1.trans (pow_le_pow_right₀
        (by rw [Real.norm_eq_abs]; linarith [abs_nonneg (x - y)]) (Nat.le_succ _))
    have h1 : heatKernel t (x - y) ≤ C * M₂ / (n + 1 : ℝ) ^ (α + 1) := by
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left hpow2 (heatKernel_pos ht _).le).trans_eq
        (mul_comm _ _) |>.trans hC_xy
    exact h1.trans_eq (by
      rw [hadd, bumpProb, bumpWeight, Real.rpow_neg (by positivity)]
      dsimp only [S]
      field_simp [(bumpTotal_pos hα).ne'])
  · have hK_abs : |heatKernelDeriv1D t (x - y)| ≤
        ((1 + ‖x - y‖) / (2 * t)) * heatKernel t (x - y) := by
      rw [heatKernelDeriv1D, abs_mul, abs_of_pos (heatKernel_pos ht _), abs_div, abs_neg,
        abs_of_pos (by positivity : 0 < 2 * t), Real.norm_eq_abs, mul_comm (heatKernel t (x - y))]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity))
        (heatKernel_pos ht _).le
    have h1 : |heatKernelDeriv1D t (x - y)| ≤ (C * M₂ / (2 * t)) / (n + 1 : ℝ) ^ (α + 1) := by
      rw [le_div_iff₀ (by positivity)]
      calc |heatKernelDeriv1D t (x - y)| * (n + 1 : ℝ) ^ (α + 1)
          ≤ (((1 + ‖x - y‖) / (2 * t)) * heatKernel t (x - y)) *
              (1 + ‖x - y‖) ^ (⌈α⌉₊ + 1) :=
            mul_le_mul hK_abs hpow1 (by positivity)
              (mul_nonneg (by positivity) (heatKernel_pos ht _).le)
        _ = ((1 + ‖x - y‖) ^ K₀ * heatKernel t (x - y)) / (2 * t) := by
            rw [show K₀ = ⌈α⌉₊ + 1 + 1 from rfl, pow_succ]; ring
        _ ≤ (C * M₂) / (2 * t) := div_le_div_of_nonneg_right hC_xy (by positivity)
    exact h1.trans_eq (by
      rw [hadd, bumpProb, bumpWeight, Real.rpow_neg (by positivity)]
      dsimp only [S]
      field_simp [(bumpTotal_pos hα).ne', ht.ne'])

private lemma bumpDensity_heatFlow_test_bounds {α t : ℝ} (hα : 1 < α) (ht : 0 < t) :
    ∃ N₀ : ℕ, ∃ c₀ M₀ c_d : ℝ, 0 < c₀ ∧ 0 < M₀ ∧ 0 < c_d ∧
      (∀ (n : ℕ) (x : ℝ), x ∈ bumpTestInterval n →
        c₀ * bumpProb α n ≤ heatFlow (bumpDensity α) t x) ∧
      (∀ (n : ℕ), N₀ ≤ n → ∀ x : ℝ, x ∈ bumpTestInterval n →
        heatFlow (bumpDensity α) t x ≤ M₀ * bumpProb α n ∧
        c_d * bumpProb α n ≤ ‖fderiv ℝ (heatFlow (bumpDensity α) t) x‖) := by
  have hpd := isProbabilityDensity_bumpDensity hα
  obtain ⟨C_t, _, hker_tail⟩ := heatKernel_bump_tail_le hα ht
  set M : ℝ := (4 * π * t) ^ (-(finrank ℝ ℝ : ℝ) / 2)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  set c_main : ℝ := (1 / (2 * t)) * heatKernel t (3 : ℝ)
  have hc_main_pos : 0 < c_main := mul_pos (by positivity) (heatKernel_pos ht (3 : ℝ))
  let K' := heatKernelDeriv1D t
  obtain ⟨C₁, _, hC₁⟩ := exists_norm_iteratedFDeriv_heatKernel_le_const (E := ℝ) ht 1
  have hK'_cont : Continuous K' :=
    (contDiff_heatKernel t (k := 0)).continuous.mul ((continuous_id.neg).div_const (2 * t))
  have hK'_bd : ∀ z : ℝ, |K' z| ≤ C₁ := fun z ↦ by
    dsimp only [K']
    rw [← fderiv_heatKernel_oneDim_one ht z, ← clm_real_norm_eq_abs_one]
    simpa [norm_iteratedFDeriv_fderiv] using hC₁ z
  have hvol1 : ∀ (n : ℕ) (c : ℝ), ∫ _y in bumpInterval n, c = c := fun n c ↦ by
    rw [setIntegral_const, smul_eq_mul, bumpInterval, Real.volume_real_Icc_of_le (by linarith),
      add_sub_cancel_left, one_mul]
  have hconst_i : ∀ (n : ℕ) (c : ℝ), IntegrableOn (fun _y : ℝ ↦ c) (bumpInterval n) volume :=
    fun _ _ ↦ integrableOn_const (by
      rw [bumpInterval, Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hker_lo_on : ∀ (n : ℕ) {x y : ℝ}, x ∈ bumpTestInterval n → y ∈ bumpInterval n →
      heatKernel t (3 : ℝ) ≤ heatKernel t (x - y) := fun n x y hx hy ↦ by
    rw [heatKernel_apply, heatKernel_apply]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1, hy.2]),
        abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      nlinarith [hx.1, hx.2, hy.1, hy.2]) (by positivity)
  set N₀ : ℕ := ⌈max (C_t / M) (C_t / (t * c_main))⌉₊
  refine ⟨N₀, heatKernel t (3 : ℝ), 2 * M, c_main / 2, heatKernel_pos ht (3 : ℝ), by positivity,
    by positivity, ?_, ?_⟩
  · intro n x hx; have hint_k := integrable_heatKernel_mul hpd ht x
    calc heatKernel t (3 : ℝ) * bumpProb α n
        = ∫ _y in bumpInterval n, heatKernel t (3 : ℝ) * bumpProb α n := (hvol1 n _).symm
      _ ≤ ∫ y in bumpInterval n, heatKernel t (x - y) * bumpDensity α y :=
          setIntegral_mono_on (hconst_i n _) hint_k.integrableOn measurableSet_Icc fun y hy ↦ by
            rw [bumpDensity_eq_on_bumpInterval hy]
            exact mul_le_mul_of_nonneg_right (hker_lo_on n hx hy) (bumpProb_pos hα n).le
      _ ≤ heatFlow (bumpDensity α) t x := by
          rw [heatFlow_apply]; exact setIntegral_le_integral hint_k
            (Eventually.of_forall fun y ↦ mul_nonneg (heatKernel_pos ht _).le (hpd.nonneg y))
  · intro n hn x hx
    have hn_ge : max (C_t / M) (C_t / (t * c_main)) ≤ (n + 1 : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ_of_le hn)
    have hn_ker : C_t / (n + 1 : ℝ) ≤ M := by
      have h1 := (le_max_left _ _).trans hn_ge; rw [div_le_iff₀ (by positivity)] at h1 ⊢; linarith
    have hn_der : C_t / (2 * t) / (n + 1 : ℝ) ≤ c_main / 2 := by
      have h1 := (le_max_right _ _).trans hn_ge; rw [div_le_iff₀ (by positivity)] at h1
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      calc C_t / (2 * t) * 2 = C_t / t := by field_simp [ht.ne']
        _ ≤ c_main * (n + 1 : ℝ) := by rw [div_le_iff₀ ht]; nlinarith
    have hint_k := integrable_heatKernel_mul hpd ht x
    have hs_meas : MeasurableSet (bumpInterval n) := measurableSet_Icc
    have hφ_hi : heatFlow (bumpDensity α) t x ≤ 2 * M * bumpProb α n := by
      rw [heatFlow_apply, ← integral_add_compl hs_meas hint_k]
      have h_in := (setIntegral_mono_on hint_k.integrableOn (hconst_i n _) hs_meas
        fun y hy ↦ by
          rw [bumpDensity_eq_on_bumpInterval hy]
          exact mul_le_mul_of_nonneg_right (heatKernel_le ht _) (bumpProb_pos hα n).le).trans_eq
        (hvol1 n (M * bumpProb α n))
      have h_out := abs_setIntegral_compl_le hs_meas hint_k hpd.integrable hpd.nonneg
        hpd.integral_eq_one (mul_nonneg hM_pos.le (bumpProb_pos hα n).le) fun y hy_out ↦ by
        rw [abs_of_nonneg (mul_nonneg (heatKernel_pos ht _).le (hpd.nonneg y))]
        by_cases hy0 : bumpDensity α y = 0
        · simp [hy0]
        · exact mul_le_mul_of_nonneg_right ((hker_tail n x y hx hy_out hy0).1.trans
            (mul_le_mul_of_nonneg_right hn_ker (bumpProb_pos hα n).le)) (hpd.nonneg y)
      linarith [(abs_le.mp h_out).2]
    have hint_d : Integrable (fun y : ℝ ↦ K' (x - y) * bumpDensity α y) volume :=
      (hpd.integrable.const_mul C₁).mono'
        ((hK'_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hpd.integrable.aestronglyMeasurable) (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpd.nonneg y)]
          exact mul_le_mul_of_nonneg_right (hK'_bd _) (hpd.nonneg y))
    have h_in_d : c_main * bumpProb α n ≤
        -(∫ y in bumpInterval n, K' (x - y) * bumpDensity α y) := by
      rw [← integral_neg]
      refine (hvol1 n _).symm.trans_le (setIntegral_mono_on (hconst_i n _) hint_d.neg.integrableOn
        hs_meas fun y hy ↦ ?_)
      rw [bumpDensity_eq_on_bumpInterval hy,
        show -(K' (x - y) * bumpProb α n) =
          (((x - y) / (2 * t)) * heatKernel t (x - y)) * bumpProb α n by
          dsimp only [K', heatKernelDeriv1D]; ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (div_le_div_of_nonneg_right (by linarith [hx.1, hy.2]) (by positivity))
        (hker_lo_on n hx hy) (heatKernel_pos ht (3 : ℝ)).le
        (div_nonneg (by linarith [hx.1, hy.2]) (by positivity))) (bumpProb_pos hα n).le
    have h_out_d : |∫ y in (bumpInterval n)ᶜ, K' (x - y) * bumpDensity α y| ≤
        (c_main / 2) * bumpProb α n :=
      abs_setIntegral_compl_le hs_meas hint_d hpd.integrable hpd.nonneg
        hpd.integral_eq_one (mul_nonneg (half_pos hc_main_pos).le (bumpProb_pos hα n).le)
        fun y hy_out ↦ by
        by_cases hy0 : bumpDensity α y = 0
        · simp [hy0]
        · rw [abs_mul, abs_of_nonneg (hpd.nonneg y)]
          exact mul_le_mul_of_nonneg_right ((hker_tail n x y hx hy_out hy0).2.trans
            (mul_le_mul_of_nonneg_right hn_der (bumpProb_pos hα n).le)) (hpd.nonneg y)
    refine ⟨hφ_hi, ?_⟩
    rw [clm_real_norm_eq_abs_one, fderiv_heatFlow_oneDim_eq hpd ht x,
      ← integral_add_compl hs_meas hint_d]
    have hneg_ge : c_main / 2 * bumpProb α n ≤
        -((∫ y in bumpInterval n, K' (x - y) * bumpDensity α y) +
          (∫ y in (bumpInterval n)ᶜ, K' (x - y) * bumpDensity α y)) := by
      linarith [h_in_d, (abs_le.mp h_out_d).2]
    exact hneg_ge.trans (by rw [← abs_neg]; exact le_abs_self _)

private lemma sum_setIntegral_bumpTestInterval {F : ℝ → ℝ} (hF_int : Integrable F volume)
    (s : Finset ℕ) :
    ∑ n ∈ s, ∫ x in bumpTestInterval n, F x = ∫ x in ⋃ n ∈ s, bumpTestInterval n, F x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.set_biUnion_insert, ih]
    refine (setIntegral_union ?_
      (Finset.measurableSet_biUnion _ fun k _ ↦
        (measurableSet_Icc : MeasurableSet (bumpTestInterval k)))
      hF_int.integrableOn hF_int.integrableOn).symm
    rw [Set.disjoint_iUnion₂_right]
    exact fun b hbs ↦ pairwise_disjoint_bumpTestInterval (ne_of_mem_of_not_mem hbs has).symm

private lemma not_summable_bumpProb_rpow {α β : ℝ} (hα : 1 < α) (hαβ : α * β ≤ 1) :
    ¬ Summable (fun n : ℕ ↦ (bumpProb α n) ^ β) := fun hsum ↦ by
  have hS_pos : 0 < bumpTotal α := bumpTotal_pos hα
  have h1 : Summable (fun n : ℕ ↦ (bumpWeight α n) ^ β) := by
    rw [show (fun n : ℕ ↦ (bumpWeight α n) ^ β) =
        fun n : ℕ ↦ (bumpTotal α) ^ β * (bumpProb α n) ^ β from funext fun n ↦ by
      rw [bumpProb, Real.div_rpow (by dsimp only [bumpWeight]; positivity) hS_pos.le]
      field_simp [(Real.rpow_pos_of_pos hS_pos β).ne']]
    exact hsum.mul_left _
  have hnat : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (α * β)) :=
    (summable_nat_add_iff 1).mp (h1.congr fun n ↦ by
      dsimp only [bumpWeight]
      rw [← Real.rpow_mul (by positivity), show -α * β = -(α * β) by ring,
        Real.rpow_neg (by positivity), ← one_div]
      push_cast; rfl)
  linarith [Real.summable_one_div_nat_rpow.mp hnat]

private lemma bumpProb_rpow_le_setIntegral_bumpTestInterval {α β c : ℝ} {F : ℝ → ℝ}
    (hF_int : Integrable F volume) (n : ℕ)
    (hF_lo : ∀ x ∈ bumpTestInterval n, c * (bumpProb α n) ^ β ≤ F x) :
    c * (bumpProb α n) ^ β ≤ ∫ x in bumpTestInterval n, F x := by
  have hconst : ∫ _x in bumpTestInterval n, c * (bumpProb α n) ^ β =
      c * (bumpProb α n) ^ β := by
    rw [setIntegral_const, smul_eq_mul,
      show bumpTestInterval n = Set.Icc (bumpCenter n + 2) (bumpCenter n + 3) from rfl,
      Real.volume_real_Icc_of_le (by linarith),
      show bumpCenter n + 3 - (bumpCenter n + 2) = 1 by ring, one_mul]
  exact hconst.symm.trans_le (setIntegral_mono_on
    (integrableOn_const (by
      rw [show bumpTestInterval n = Set.Icc (bumpCenter n + 2) (bumpCenter n + 3) from rfl,
        Real.volume_Icc]
      exact ENNReal.ofReal_ne_top))
    hF_int.integrableOn (measurableSet_Icc : MeasurableSet (bumpTestInterval n)) hF_lo)

private lemma not_integrable_of_bumpTestInterval_lower {α β c : ℝ}
    (hα : 1 < α) (_hβ0 : 0 < β) (hαβ : α * β ≤ 1) (hc : 0 < c) (N₀ : ℕ)
    {F : ℝ → ℝ} (hF_nn : ∀ x : ℝ, 0 ≤ F x)
    (hF_lo : ∀ n : ℕ, N₀ ≤ n → ∀ x ∈ bumpTestInterval n, c * (bumpProb α n) ^ β ≤ F x) :
    ¬ Integrable F volume := by
  intro hF_int
  have hbound : ∀ K : ℕ, ∑ i ∈ Finset.range K, c * (bumpProb α (i + N₀)) ^ β ≤ ∫ x : ℝ, F x := by
    intro K
    let s : Finset ℕ := (Finset.range K).map (addRightEmbedding N₀)
    have h1 : ∑ i ∈ Finset.range K, c * (bumpProb α (i + N₀)) ^ β ≤
        ∑ n ∈ s, ∫ x in bumpTestInterval n, F x := by
      dsimp only [s]; rw [Finset.sum_map]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change c * (bumpProb α (i + N₀)) ^ β ≤ ∫ x in bumpTestInterval (i + N₀), F x
      exact bumpProb_rpow_le_setIntegral_bumpTestInterval
        hF_int (i + N₀) (hF_lo (i + N₀) (Nat.le_add_left N₀ i))
    have h2 : ∑ n ∈ s, ∫ x in bumpTestInterval n, F x =
        ∫ x in ⋃ n ∈ s, bumpTestInterval n, F x := sum_setIntegral_bumpTestInterval hF_int s
    have h3 : ∫ x in ⋃ n ∈ s, bumpTestInterval n, F x ≤ ∫ x : ℝ, F x :=
      setIntegral_le_integral hF_int (Eventually.of_forall hF_nn)
    exact h1.trans (h2.trans_le h3)
  have hsum_shift : Summable (fun i : ℕ ↦ c * (bumpProb α (i + N₀)) ^ β) :=
    summable_of_sum_range_le
      (fun i ↦ mul_nonneg hc.le (Real.rpow_nonneg (bumpProb_pos hα _).le _)) hbound
  have hsum_base : Summable (fun n : ℕ ↦ c * (bumpProb α n) ^ β) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ c * (bumpProb α n) ^ β) N₀).mp hsum_shift
  exact not_summable_bumpProb_rpow hα hαβ
    ((hsum_base.mul_left c⁻¹).congr fun n ↦ by field_simp [hc.ne'])

/-- **One-dimensional bump-sum counterexample for Proposition 1 in the
sub-unit regime ($\delta > 1$)**: for every $\delta > 1$ and $t > 0$, there exists a 1D
probability density $\phi_0$ such that both the Dirichlet integrand $\|\nabla u_t\|^2$ and
$u_t^2$ fail to be Lebesgue-integrable on $\mathbb{R}$. -/
theorem oneDim_bump_dirichlet_not_integrable {δ : ℝ} (hδ : 1 < δ) {t : ℝ} (ht : 0 < t) :
    ∃ φ₀ : ℝ → ℝ, InformationTheory.IsProbabilityDensity φ₀ ∧
      ¬ Integrable (fun x : ℝ ↦ ‖∇ (transformedDensity δ φ₀ t) x‖ ^ 2) volume ∧
      ¬ Integrable (fun x : ℝ ↦ (transformedDensity δ φ₀ t x) ^ 2) volume := by
  set α : ℝ := (3 + δ) / 4; set β : ℝ := 2 / (1 + δ)
  have hα : 1 < α := by dsimp only [α]; linarith
  have hβ_pos : 0 < β := by positivity
  have hαβ : α * β ≤ 1 := by
    dsimp only [α, β]
    rw [div_mul_div_comm, div_le_one (by linarith)]
    linarith
  have hpd := isProbabilityDensity_bumpDensity hα
  obtain ⟨N₀, c₀, M₀, c_d, hc₀_pos, hM₀_pos, hc_d_pos, hlow_all, hup_der⟩ :=
    bumpDensity_heatFlow_test_bounds hα ht
  refine ⟨bumpDensity α, hpd, ?_, ?_⟩
  · set c_grad : ℝ := (1 / (1 + δ)) * M₀ ^ (-δ / (1 + δ)) * c_d
    have hc_grad_pos : 0 < c_grad := by dsimp only [c_grad]; positivity
    refine not_integrable_of_bumpTestInterval_lower hα hβ_pos hαβ
      (sq_pos_of_pos hc_grad_pos) N₀ (fun _ ↦ sq_nonneg _) fun n hn x hx ↦ ?_
    obtain ⟨hφ_hi, hfd_lo⟩ := hup_der n hn x hx
    have hφ_cd : ContDiff ℝ 1 (heatFlow (bumpDensity α) t) :=
      (contDiff_heatFlow hpd.integrable ht).of_le (by norm_num)
    have hφ_pos : 0 < heatFlow (bumpDensity α) t x := heatFlow_pos hpd ht x
    have hfun : transformedDensity δ (bumpDensity α) t =
        fun y : ℝ ↦ (heatFlow (bumpDensity α) t y) ^ (1 / (1 + δ)) :=
      funext fun y ↦ transformedDensity_apply δ (bumpDensity α) t y
    have hfd_eq : fderiv ℝ (transformedDensity δ (bumpDensity α) t) x =
        ((1 / (1 + δ)) * (heatFlow (bumpDensity α) t x) ^ (1 / (1 + δ) - 1)) •
          fderiv ℝ (heatFlow (bumpDensity α) t) x := by
      rw [hfun]
      exact ContinuousLinearMap.ext fun v ↦ fderiv_rpow_apply hφ_cd hφ_pos (1 / (1 + δ)) v
    have hnorm_eq : ‖∇ (transformedDensity δ (bumpDensity α) t) x‖ =
        (1 / (1 + δ)) * (heatFlow (bumpDensity α) t x) ^ (-δ / (1 + δ)) *
          ‖fderiv ℝ (heatFlow (bumpDensity α) t) x‖ := by
      change ‖(InnerProductSpace.toDual ℝ ℝ).symm
        (fderiv ℝ (transformedDensity δ (bumpDensity α) t) x)‖ = _
      rw [LinearIsometryEquiv.norm_map, hfd_eq, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity),
        show (1 : ℝ) / (1 + δ) - 1 = -δ / (1 + δ) by
          field_simp [show (1 : ℝ) + δ ≠ 0 by linarith]; ring]
    have hrpow_lo : M₀ ^ (-δ / (1 + δ)) * (bumpProb α n) ^ (-δ / (1 + δ)) ≤
        (heatFlow (bumpDensity α) t x) ^ (-δ / (1 + δ)) := by
      rw [← Real.mul_rpow hM₀_pos.le (bumpProb_pos hα n).le]
      exact Real.rpow_le_rpow_of_nonpos hφ_pos hφ_hi
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    have hgrad_lo : c_grad * (bumpProb α n) ^ (1 / (1 + δ)) ≤
        ‖∇ (transformedDensity δ (bumpDensity α) t) x‖ := by
      rw [hnorm_eq]
      calc c_grad * (bumpProb α n) ^ (1 / (1 + δ))
          = (1 / (1 + δ)) * (M₀ ^ (-δ / (1 + δ)) * (bumpProb α n) ^ (-δ / (1 + δ))) *
              (c_d * bumpProb α n) := by
            have he : (bumpProb α n) ^ (1 / (1 + δ)) =
                (bumpProb α n) ^ (-δ / (1 + δ)) * bumpProb α n := by
              conv_rhs => rhs; rw [← Real.rpow_one (bumpProb α n)]
              rw [← Real.rpow_add (bumpProb_pos hα n),
                show -δ / (1 + δ) + 1 = 1 / (1 + δ) by
                  field_simp [show (1 : ℝ) + δ ≠ 0 by linarith]; ring]
            rw [he]; dsimp only [c_grad]; ring
        _ ≤ (1 / (1 + δ)) * (heatFlow (bumpDensity α) t x) ^ (-δ / (1 + δ)) *
              ‖fderiv ℝ (heatFlow (bumpDensity α) t) x‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrpow_lo (by positivity)) hfd_lo
              (mul_nonneg hc_d_pos.le (bumpProb_pos hα n).le) (by positivity)
    calc c_grad ^ 2 * (bumpProb α n) ^ β
        = c_grad ^ 2 * ((bumpProb α n) ^ (1 / (1 + δ))) ^ 2 := by
          rw [← Real.rpow_natCast ((bumpProb α n) ^ (1 / (1 + δ))) 2,
            ← Real.rpow_mul (bumpProb_pos hα n).le]
          congr 2; dsimp only [β]; push_cast; ring
      _ = (c_grad * (bumpProb α n) ^ (1 / (1 + δ))) ^ 2 := (mul_pow _ _ _).symm
      _ ≤ ‖∇ (transformedDensity δ (bumpDensity α) t) x‖ ^ 2 :=
          pow_le_pow_left₀
            (mul_nonneg hc_grad_pos.le (Real.rpow_nonneg (bumpProb_pos hα n).le _)) hgrad_lo 2
  · refine not_integrable_of_bumpTestInterval_lower hα hβ_pos hαβ
      (Real.rpow_pos_of_pos hc₀_pos β) 0 (fun _ ↦ sq_nonneg _) fun n _ x hx ↦ ?_
    have hsq : (transformedDensity δ (bumpDensity α) t x) ^ 2 =
        (heatFlow (bumpDensity α) t x) ^ β := by
      rw [transformedDensity_apply, ← Real.rpow_natCast ((heatFlow _ t x) ^ _),
        ← Real.rpow_mul (heatFlow_nonneg hpd ht x)]
      congr 1; dsimp only [β]; push_cast; ring
    rw [hsq, ← Real.mul_rpow hc₀_pos.le (bumpProb_pos hα n).le]
    exact Real.rpow_le_rpow (mul_nonneg hc₀_pos.le (bumpProb_pos hα n).le) (hlow_all n x hx)
      hβ_pos.le

end BumpCounterexample

end Papers.arxiv_2601_12944
