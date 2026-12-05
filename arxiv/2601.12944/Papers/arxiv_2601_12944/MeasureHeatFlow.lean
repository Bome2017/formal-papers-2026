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

public import Papers.arxiv_2601_12944.HeatFlowPDE

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.PDE.HeatKernel.Bounds

/-!
# Quantitative Heat-Kernel Bounds, Measure Heat Flow, and Sub-Unit Power Integrability

Quantitative $L^q$ estimates for the Euclidean heat kernel, the heat flow starting from a
probability density or an arbitrary probability measure, and polynomial-moment integrability
criteria for $\phi_t^q$ with $q \in (0, 1)$, following Lukang Sun, *Concavity of Tsallis Entropy
and Tsallis Entropy Power along Heat Flow* (`arXiv:2601.12944v3`):
- Exact $L^q$ norm of the heat kernel (`integral_heatKernel_rpow_eq`,
  `integrable_heatKernel_rpow`);
- Jensen contraction $\int_E \phi_t^q\,dx \le \int_E \phi_0^q\,dx$
  (`integral_heatFlow_rpow_le_initial`) and quantitative $L^q$ decay (`integral_heatFlow_rpow_le`,
  Lemma 3 `\label{lem:10}`);
- Polynomial-moment sufficiency for $\phi_t^q \in L^1(E)$ when $0 < q < 1$
  (`integrable_heatFlow_rpow_of_moment`,
  `integrable_heatFlow_rpow_of_hasFiniteSecondMoment_oneDim`);
- Positivity, $L^\infty$ bound, integrability, unit mass, semigroup law, and quantitative $L^q$
  decay for `measureHeatFlow ν t` starting from an arbitrary probability measure $\nu$.

## Main declarations

- `integral_heatKernel_rpow_eq`, `integrable_heatKernel_rpow`.
- `integral_heatFlow_rpow_le_initial`, `integral_heatFlow_rpow_le`,
  `lemma3_initial_rpow_not_integrable`.
- `integrable_heatFlow_rpow_of_moment`,
  `integrable_heatFlow_rpow_of_hasFiniteSecondMoment_oneDim`.
- `measureHeatFlow_pos`, `measureHeatFlow_nonneg`, `measureHeatFlow_le`,
  `integrable_measureHeatFlow`, `integral_measureHeatFlow`,
  `isProbabilityDensity_measureHeatFlow`, `measureHeatFlow_add`,
  `integral_measureHeatFlow_rpow_le`.

## Source correspondence

- `mm.tex`:
  - Section 2: Theorem 4 (`\label{thm:asymptotic-power}`, lines 299–305).
  - Section 3: Lemma 3 (`\label{lem:10}`, lines 523–551).
  - Section 5: heat-kernel $L^q$--$L^1$ bound (`\eqref{eq:heat-Lq-bound}`,
    lines 1558–1564).
-/

public section

open Filter InnerProductSpace MeasureTheory Module Real Set TauCeti
open scoped Convolution ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2601_12944

section HeatKernelAndDensityLq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma heatKernel_rpow_eq {t : ℝ} (ht : 0 < t) {q : ℝ} (hq : 0 < q) (x : E) :
    (TauCeti.heatKernel t x) ^ q =
      heatKernelLqConst (finrank ℝ E) q * t ^ (-(finrank ℝ E : ℝ) * (q - 1) / 2) *
        TauCeti.heatKernel (t / q) x := by
  set d := (finrank ℝ E : ℝ)
  rw [heatKernel_apply, heatKernel_apply,
    Real.mul_rpow (by positivity) (Real.exp_pos _).le,
    ← Real.rpow_mul (by positivity), ← Real.exp_mul]
  have hexp : -‖x‖ ^ 2 / (4 * t) * q = -‖x‖ ^ 2 / (4 * (t / q)) := by
    field_simp [ht.ne', hq.ne']
  have h4pit : (4 * π * t) ^ (-d / 2 * q) =
      (4 * π * t) ^ (-d * (q - 1) / 2) * (4 * π * t) ^ (-d / 2) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1
    ring
  have h4pit_split : (4 * π * t) ^ (-d * (q - 1) / 2) =
      (4 * π) ^ (-d * (q - 1) / 2) * t ^ (-d * (q - 1) / 2) :=
    Real.mul_rpow (by positivity) ht.le
  have htq_split : (4 * π * (t / q)) ^ (-d / 2) =
      (4 * π * t) ^ (-d / 2) * q ^ (d / 2) := by
    rw [show 4 * π * (t / q) = (4 * π * t) * q⁻¹ by ring,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_neg_one, ← Real.rpow_mul hq.le]
    congr 2
    ring
  have hq_cancel : q ^ (-d / 2) * q ^ (d / 2) = 1 := by
    rw [← Real.rpow_add hq]
    have h0 : -d / 2 + d / 2 = 0 := by ring
    rw [h0, Real.rpow_zero]
  have hK : heatKernelLqConst (finrank ℝ E) q =
      q ^ (-d / 2) * (4 * π) ^ (-d * (q - 1) / 2) := rfl
  rw [hexp, h4pit, h4pit_split, htq_split, hK]
  calc (4 * π) ^ (-d * (q - 1) / 2) * t ^ (-d * (q - 1) / 2) * (4 * π * t) ^ (-d / 2) *
        Real.exp (-‖x‖ ^ 2 / (4 * (t / q)))
      = (q ^ (-d / 2) * q ^ (d / 2)) * ((4 * π) ^ (-d * (q - 1) / 2) *
          t ^ (-d * (q - 1) / 2) * (4 * π * t) ^ (-d / 2) *
          Real.exp (-‖x‖ ^ 2 / (4 * (t / q)))) := by rw [hq_cancel, one_mul]
    _ = q ^ (-d / 2) * (4 * π) ^ (-d * (q - 1) / 2) * t ^ (-d * (q - 1) / 2) *
          ((4 * π * t) ^ (-d / 2) * q ^ (d / 2) * Real.exp (-‖x‖ ^ 2 / (4 * (t / q)))) := by
        ring

/-- Exact $L^q$ integral of the heat kernel for $t > 0$ and $q > 0$:
$$\int_E p_t(x)^q\,dx = K_{d,q} t^{-d(q-1)/2}.$$ -/
theorem integral_heatKernel_rpow_eq {t : ℝ} (ht : 0 < t) {q : ℝ} (hq : 0 < q) :
    ∫ x : E, (TauCeti.heatKernel t x) ^ q =
      heatKernelLqConst (finrank ℝ E) q * t ^ (-(finrank ℝ E : ℝ) * (q - 1) / 2) := by
  simp_rw [heatKernel_rpow_eq ht hq, integral_const_mul,
    TauCeti.integral_heatKernel (div_pos ht hq), mul_one]

/-- Integrability of $p_t^q$ on $E$ for all $t > 0$ and $q > 0$. -/
theorem integrable_heatKernel_rpow {t : ℝ} (ht : 0 < t) {q : ℝ} (hq : 0 < q) :
    Integrable (fun x : E ↦ (TauCeti.heatKernel t x) ^ q) volume := by
  simp_rw [heatKernel_rpow_eq ht hq]
  exact (TauCeti.integrable_heatKernel (div_pos ht hq)).const_mul _

private lemma integrable_comp_sub_left_withDensity_heatKernel {f : E → ℝ}
    (hf : Integrable f volume) (hf_nn : ∀ x : E, 0 ≤ f x) {t : ℝ} (ht : 0 < t) (x : E) :
    Integrable (fun z : E ↦ f (x - z))
      (volume.withDensity fun z : E ↦ ENNReal.ofReal (heatKernel t z)) := by
  have hkt_meas : Measurable (fun z : E ↦ ENNReal.ofReal (heatKernel t z)) :=
    (contDiff_heatKernel t (k := 0)).continuous.measurable.ennreal_ofReal
  have hkt_lt : ∀ᵐ z ∂(volume : Measure E), ENNReal.ofReal (heatKernel t z) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff hkt_meas hkt_lt]
  set M := (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2)
  have hf_sub : Integrable (fun z : E ↦ f (x - z)) volume := hf.comp_sub_left x
  have hkt_aem : AEStronglyMeasurable
      (fun z : E ↦ (ENNReal.ofReal (heatKernel t z)).toReal) volume :=
    hkt_meas.ennreal_toReal.aestronglyMeasurable
  refine (hf_sub.const_mul M).mono' (hf_sub.aestronglyMeasurable.mul hkt_aem)
    (Eventually.of_forall fun z ↦ ?_)
  rw [ENNReal.toReal_ofReal (heatKernel_pos ht z).le, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (hf_nn (x - z)), abs_of_pos (heatKernel_pos ht z), mul_comm M _]
  exact mul_le_mul_of_nonneg_left (heatKernel_le ht z) (hf_nn (x - z))

/-- **Jensen contraction along the heat flow**: for $q \ge 1$, $t > 0$, and $\phi_0 \in L^q(E)$,
$$\int_E \phi_t(x)^q\,dx \le \int_E \phi_0(x)^q\,dx.$$ -/
theorem integral_heatFlow_rpow_le_initial {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {q : ℝ} (hq : 1 ≤ q)
    (hφq : Integrable (fun x : E ↦ (φ₀ x) ^ q) volume) {t : ℝ} (ht : 0 < t) :
    ∫ x : E, (heatFlow φ₀ t x) ^ q ≤ ∫ x : E, (φ₀ x) ^ q := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let μt : Measure E := volume.withDensity fun z : E ↦ ENNReal.ofReal (heatKernel t z)
  have hkt_pd : InformationTheory.IsProbabilityDensity (heatKernel t : E → ℝ) :=
    ⟨fun z ↦ (heatKernel_pos ht z).le, integrable_heatKernel ht, integral_heatKernel ht⟩
  have : IsProbabilityMeasure μt := hkt_pd.isProbabilityMeasure_withDensity
  have hkt_meas : AEMeasurable (fun z : E ↦ ENNReal.ofReal (heatKernel t z)) volume :=
    (contDiff_heatKernel t (k := 0)).continuous.measurable.ennreal_ofReal.aemeasurable
  have hkt_lt : ∀ᵐ z ∂(volume : Measure E), ENNReal.ofReal (heatKernel t z) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hpt : ∀ x : E,
      (heatFlow φ₀ t x) ^ q ≤
        InformationTheory.densityConv (heatKernel t) (fun y : E ↦ (φ₀ y) ^ q) x := by
    intro x
    have hf1_int : Integrable (fun z : E ↦ φ₀ (x - z)) μt :=
      integrable_comp_sub_left_withDensity_heatKernel hφ.integrable hφ.nonneg ht x
    have hf2_int : Integrable ((fun r : ℝ ↦ r ^ q) ∘ fun z : E ↦ φ₀ (x - z)) μt :=
      integrable_comp_sub_left_withDensity_heatKernel hφq (fun y ↦ rpow_nonneg (hφ.nonneg y) q) ht x
    have hjen := (convexOn_rpow hq).map_integral_le
      (Real.continuous_rpow_const hq_pos.le).continuousOn isClosed_Ici
      (Eventually.of_forall fun z ↦ hφ.nonneg (x - z)) hf1_int hf2_int
    have hid1 : ∫ z : E, φ₀ (x - z) ∂μt = heatFlow φ₀ t x := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hkt_meas hkt_lt, heatFlow_eq_densityConv,
        InformationTheory.densityConv_apply]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp [ENNReal.toReal_ofReal (heatKernel_pos ht z).le]
    have hid2 : ∫ z : E, (φ₀ (x - z)) ^ q ∂μt =
        InformationTheory.densityConv (heatKernel t) (fun y : E ↦ (φ₀ y) ^ q) x := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hkt_meas hkt_lt,
        InformationTheory.densityConv_apply]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp [ENNReal.toReal_ofReal (heatKernel_pos ht z).le]
    rwa [hid1, hid2] at hjen
  have hint_lhs : Integrable (fun x : E ↦ (heatFlow φ₀ t x) ^ q) volume :=
    integrable_heatFlow_rpow hφ ht hq
  have hint_rhs : Integrable (InformationTheory.densityConv (heatKernel t) fun y ↦ (φ₀ y) ^ q)
      volume :=
    InformationTheory.integrable_densityConv (integrable_heatKernel ht) hφq
  calc ∫ x : E, (heatFlow φ₀ t x) ^ q
      ≤ ∫ x : E, InformationTheory.densityConv (heatKernel t) (fun y : E ↦ (φ₀ y) ^ q) x :=
        integral_mono hint_lhs hint_rhs hpt
    _ = ∫ x : E, (φ₀ x) ^ q := by
        rw [InformationTheory.integral_densityConv (integrable_heatKernel ht) hφq,
          integral_heatKernel ht, one_mul]

end HeatKernelAndDensityLq

section SubUnitMomentIntegrability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- **Polynomial-moment sufficiency for sub-unit powers $0 < q < 1$**: if
$\int_E (1 + \|x\|)^k \phi_0(x)\,dx < \infty$ with $k > d(1 - q)/q$, then $\phi_t^q \in L^1(E)$
for every $t > 0$. -/
theorem integrable_heatFlow_rpow_of_moment {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {k : ℝ} (hk : ((finrank ℝ E : ℝ) * (1 - q)) / q < k)
    (hmom : Integrable (fun x : E ↦ (1 + ‖x‖) ^ k * φ₀ x) volume) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : E ↦ (heatFlow φ₀ t x) ^ q) volume := by
  have hk_pos : 0 < k := by
    have h0 : 0 ≤ (finrank ℝ E : ℝ) * (1 - q) / q := by
      have : 0 ≤ 1 - q := by linarith
      positivity
    linarith
  let K : E → ℝ := fun z ↦ (1 + ‖z‖) ^ k * heatKernel t z
  let G : E → ℝ := fun y ↦ (1 + ‖y‖) ^ k * φ₀ y
  have h2t : 0 < 2 * t := by positivity
  obtain ⟨C, hC_pos, hC⟩ := TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := E) ht ⌈k⌉₊
  have hK_le : ∀ z : E, K z ≤ C * heatKernel (2 * t) z := fun z ↦ by
    have hz1 : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
    have hrpow : (1 + ‖z‖) ^ k ≤ (1 + ‖z‖) ^ ⌈k⌉₊ := by
      rw [← Real.rpow_natCast (1 + ‖z‖) ⌈k⌉₊]
      exact Real.rpow_le_rpow_of_exponent_le hz1 (Nat.le_ceil k)
    calc K z = (1 + ‖z‖) ^ k * heatKernel t z := rfl
      _ ≤ (1 + ‖z‖) ^ ⌈k⌉₊ * heatKernel t z :=
          mul_le_mul_of_nonneg_right hrpow (heatKernel_pos ht z).le
      _ ≤ C * heatKernel (2 * t) z := hC z
  have hK_cont : Continuous K :=
    ((continuous_const.add continuous_norm).rpow_const fun _ ↦ Or.inr hk_pos.le).mul
      (contDiff_heatKernel t (k := 0)).continuous
  have hK_int : Integrable K volume := by
    refine ((integrable_heatKernel h2t).const_mul C).mono' hK_cont.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (heatKernel_pos ht z).le)]
    exact hK_le z
  have hconv_int : Integrable (K ⋆ G) volume :=
    hK_int.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hmom
  have hmom_t : Integrable (fun x : E ↦ (1 + ‖x‖) ^ k * heatFlow φ₀ t x) volume := by
    set M := (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2)
    set M₂ := (4 * π * (2 * t)) ^ (-(finrank ℝ E : ℝ) / 2)
    have hmeas : AEStronglyMeasurable (fun x : E ↦ (1 + ‖x‖) ^ k * heatFlow φ₀ t x) volume :=
      (((continuous_const.add continuous_norm).rpow_const fun _ ↦ Or.inr hk_pos.le).mul
        (contDiff_heatFlow hφ.integrable ht).continuous).aestronglyMeasurable
    refine hconv_int.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
    have hnn_lhs : 0 ≤ (1 + ‖x‖) ^ k * heatFlow φ₀ t x :=
      mul_nonneg (by positivity) (heatFlow_nonneg hφ ht x)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn_lhs]
    have hint_y1 : Integrable (fun y : E ↦ heatKernel t (x - y) * φ₀ y) volume := by
      refine (hφ.integrable.const_mul M).mono'
        (((contDiff_heatKernel t (k := 0)).continuous.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hφ.integrable.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatKernel_pos ht _),
        abs_of_nonneg (hφ.nonneg y)]
      exact mul_le_mul_of_nonneg_right (heatKernel_le ht _) (hφ.nonneg y)
    have hint_y2 : Integrable (fun y : E ↦ K (x - y) * G y) volume := by
      refine (hmom.const_mul (C * M₂)).mono'
        ((hK_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hmom.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      have hG_nn : 0 ≤ G y := mul_nonneg (by positivity) (hφ.nonneg y)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (heatKernel_pos ht _).le) hG_nn)]
      have hK_bd : K (x - y) ≤ C * M₂ :=
        (hK_le (x - y)).trans (mul_le_mul_of_nonneg_left (heatKernel_le h2t _) hC_pos.le)
      exact mul_le_mul_of_nonneg_right hK_bd hG_nn
    have hpt_y : ∀ y : E,
        (1 + ‖x‖) ^ k * (heatKernel t (x - y) * φ₀ y) ≤ K (x - y) * G y := fun y ↦ by
      have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_add_le (x - y) y
      have h1x : 1 + ‖x‖ ≤ (1 + ‖x - y‖) * (1 + ‖y‖) := by
        nlinarith [norm_nonneg (x - y), norm_nonneg y]
      have hrpow_x : (1 + ‖x‖) ^ k ≤ (1 + ‖x - y‖) ^ k * (1 + ‖y‖) ^ k := by
        calc (1 + ‖x‖) ^ k
            ≤ ((1 + ‖x - y‖) * (1 + ‖y‖)) ^ k :=
              Real.rpow_le_rpow (by positivity) h1x hk_pos.le
          _ = (1 + ‖x - y‖) ^ k * (1 + ‖y‖) ^ k :=
              Real.mul_rpow (by positivity) (by positivity)
      have h_eq : K (x - y) * G y =
          ((1 + ‖x - y‖) ^ k * (1 + ‖y‖) ^ k) * (heatKernel t (x - y) * φ₀ y) := by
        dsimp only [K, G]
        ring
      rw [h_eq]
      exact mul_le_mul_of_nonneg_right hrpow_x
        (mul_nonneg (heatKernel_pos ht _).le (hφ.nonneg y))
    have hconv_eq : (K ⋆ G) x = ∫ y : E, K (x - y) * G y := by
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← integral_sub_left_eq_self (fun y : E ↦ K (x - y) * G y) volume x]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp [sub_sub_cancel, mul_comm]
    rw [heatFlow_apply, ← integral_const_mul, hconv_eq]
    exact integral_mono (hint_y1.const_mul _) hint_y2 hpt_y
  set p' : ℝ := 1 / q
  set q' : ℝ := 1 / (1 - q)
  have hpq : Real.HolderConjugate p' q' := by
    simpa [p', q', one_div] using Real.HolderConjugate.inv_one_sub_inv hq0 hq1
  set r : ℝ := k * q / (1 - q)
  have hr_gt : (finrank ℝ E : ℝ) < r := by
    have hq1_pos : 0 < 1 - q := sub_pos.mpr hq1
    calc (finrank ℝ E : ℝ)
        = ((finrank ℝ E : ℝ) * (1 - q) / q) * (q / (1 - q)) := by
          field_simp [hq0.ne', hq1_pos.ne']
      _ < k * (q / (1 - q)) := mul_lt_mul_of_pos_right hk (div_pos hq0 hq1_pos)
      _ = r := by dsimp only [r]; ring
  have hr_int : Integrable (fun x : E ↦ (1 + ‖x‖) ^ (-r)) volume :=
    integrable_one_add_norm hr_gt
  have hdom_int : Integrable
      (fun x : E ↦ ((1 + ‖x‖) ^ k * heatFlow φ₀ t x) / p' + (1 + ‖x‖) ^ (-r) / q') volume :=
    (hmom_t.div_const p').add (hr_int.div_const q')
  have hmeas_q : AEStronglyMeasurable (fun x : E ↦ (heatFlow φ₀ t x) ^ q) volume :=
    (Real.continuous_rpow_const hq0.le).comp_aestronglyMeasurable
      (contDiff_heatFlow hφ.integrable ht).continuous.aestronglyMeasurable
  refine hdom_int.mono' hmeas_q (Eventually.of_forall fun x ↦ ?_)
  have hφt_nn : 0 ≤ heatFlow φ₀ t x := heatFlow_nonneg hφ ht x
  have h1x_pos : 0 < 1 + ‖x‖ := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hφt_nn q)]
  set a : ℝ := ((1 + ‖x‖) ^ k * heatFlow φ₀ t x) ^ q
  set b : ℝ := (1 + ‖x‖) ^ (-k * q)
  have ha_nn : 0 ≤ a := Real.rpow_nonneg (mul_nonneg (by positivity) hφt_nn) q
  have hb_nn : 0 ≤ b := Real.rpow_nonneg h1x_pos.le _
  have hyoung := Real.young_inequality_of_nonneg ha_nn hb_nn hpq
  have hab : a * b = (heatFlow φ₀ t x) ^ q := by
    dsimp only [a, b]
    rw [Real.mul_rpow (by positivity) hφt_nn, ← Real.rpow_mul h1x_pos.le,
      mul_comm ((1 + ‖x‖) ^ (k * q)) _, mul_assoc, ← Real.rpow_add h1x_pos,
      show k * q + -k * q = 0 by ring, Real.rpow_zero, mul_one]
  have hap : a ^ p' = (1 + ‖x‖) ^ k * heatFlow φ₀ t x := by
    dsimp only [a, p']
    rw [← Real.rpow_mul (mul_nonneg (by positivity) hφt_nn), mul_one_div_cancel hq0.ne',
      Real.rpow_one]
  have hbq : b ^ q' = (1 + ‖x‖) ^ (-r) := by
    dsimp only [b, q', r]
    rw [← Real.rpow_mul h1x_pos.le]
    congr 1
    ring
  rwa [hab, hap, hbq] at hyoung

/-- **1D finite-second-moment sufficiency for $1/3 < q < 1$**: when $\dim E = 1$ and $\phi_0$ has
finite second moment, $\phi_t^q \in L^1(E)$ for every $q \in (1/3, 1)$ and $t > 0$. -/
theorem integrable_heatFlow_rpow_of_hasFiniteSecondMoment_oneDim
    (hd : finrank ℝ E = 1) {φ₀ : E → ℝ} (hφ : InformationTheory.HasFiniteSecondMoment φ₀)
    {q : ℝ} (hq_lo : 1 / 3 < q) (hq_hi : q < 1) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : E ↦ (heatFlow φ₀ t x) ^ q) volume := by
  have hq0 : 0 < q := by linarith
  have hk : ((finrank ℝ E : ℝ) * (1 - q)) / q < 2 := by
    rw [hd, Nat.cast_one, one_mul, div_lt_iff₀ hq0]
    linarith
  have hmom : Integrable (fun x : E ↦ (1 + ‖x‖) ^ (2 : ℝ) * φ₀ x) volume := by
    have hmeas : AEStronglyMeasurable (fun x : E ↦ (1 + ‖x‖) ^ (2 : ℝ) * φ₀ x) volume :=
      (((continuous_const.add continuous_norm).rpow_const fun _ ↦
        Or.inr (by norm_num)).aestronglyMeasurable).mul hφ.1.integrable.aestronglyMeasurable
    refine ((hφ.1.integrable.add hφ.2).const_mul 2).mono' hmeas (Eventually.of_forall fun x ↦ ?_)
    have hφ_nn := hφ.1.nonneg x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hφ_nn)]
    have hsq_le : (1 + ‖x‖) ^ (2 : ℝ) ≤ 2 * (1 + ‖x‖ ^ 2) := by
      rw [Real.rpow_two]
      nlinarith [sq_nonneg (1 - ‖x‖)]
    calc (1 + ‖x‖) ^ (2 : ℝ) * φ₀ x
        ≤ 2 * (1 + ‖x‖ ^ 2) * φ₀ x := mul_le_mul_of_nonneg_right hsq_le hφ_nn
      _ = 2 * (φ₀ x + ‖x‖ ^ 2 * φ₀ x) := by ring
  exact integrable_heatFlow_rpow_of_moment hφ.1 hq0 hq_hi hk hmom ht

end SubUnitMomentIntegrability

section MeasureHeatFlowProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma integrable_heatKernel_sub_measure (ν : Measure E) [IsProbabilityMeasure ν]
    {t : ℝ} (ht : 0 < t) (x : E) :
    Integrable (fun y : E ↦ heatKernel t (x - y)) ν := by
  set M := (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2)
  refine (integrable_const M).mono'
    ((contDiff_heatKernel t (k := 0)).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (heatKernel_pos ht (x - y))]
  exact heatKernel_le ht (x - y)

omit [FiniteDimensional ℝ E] in
/-- Strict positivity of `measureHeatFlow ν t x` for any probability measure $\nu$ and $t > 0$. -/
theorem measureHeatFlow_pos (ν : Measure E) [IsProbabilityMeasure ν]
    {t : ℝ} (ht : 0 < t) (x : E) : 0 < measureHeatFlow ν t x := by
  rw [measureHeatFlow_def]
  have hint := integrable_heatKernel_sub_measure ν ht x
  have hnn : 0 ≤ᵐ[ν] fun y : E ↦ heatKernel t (x - y) :=
    Eventually.of_forall fun y ↦ (heatKernel_pos ht (x - y)).le
  by_contra hle
  push Not at hle
  have heq0 : ∫ y : E, heatKernel t (x - y) ∂ν = 0 :=
    le_antisymm hle (integral_nonneg_of_ae hnn)
  have hae0 : (fun y : E ↦ heatKernel t (x - y)) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp heq0
  have hnull : ν {y : E | heatKernel t (x - y) ≠ 0} = 0 := ae_iff.mp hae0
  have huniv : {y : E | heatKernel t (x - y) ≠ 0} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun y ↦ (heatKernel_pos ht (x - y)).ne'
  rw [huniv, measure_univ] at hnull
  exact one_ne_zero hnull

omit [FiniteDimensional ℝ E] in
/-- Nonnegativity of `measureHeatFlow ν t x` for any probability measure $\nu$ and $t > 0$. -/
theorem measureHeatFlow_nonneg (ν : Measure E) [IsProbabilityMeasure ν]
    {t : ℝ} (ht : 0 < t) (x : E) : 0 ≤ measureHeatFlow ν t x :=
  (measureHeatFlow_pos ν ht x).le

omit [FiniteDimensional ℝ E] in
/-- Uniform $L^\infty$ upper bound on `measureHeatFlow ν t` for $t > 0$:
$(\nu * p_t)(x) \le (4\pi t)^{-d/2}$. -/
theorem measureHeatFlow_le (ν : Measure E) [IsProbabilityMeasure ν]
    {t : ℝ} (ht : 0 < t) (x : E) :
    measureHeatFlow ν t x ≤ (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2) := by
  rw [measureHeatFlow_def]
  set M := (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2)
  calc ∫ y : E, heatKernel t (x - y) ∂ν
      ≤ ∫ _y : E, M ∂ν :=
        integral_mono (integrable_heatKernel_sub_measure ν ht x) (integrable_const M)
          fun y ↦ heatKernel_le ht (x - y)
    _ = M := by simp

private lemma integrable_prod_heatKernel_rpow (ν : Measure E) [IsProbabilityMeasure ν]
    {t : ℝ} (ht : 0 < t) {q : ℝ} (hq : 0 < q) :
    Integrable (fun p : E × E ↦ (heatKernel t (p.1 - p.2)) ^ q) (volume.prod ν) := by
  have hcont : Continuous (fun p : E × E ↦ (heatKernel t (p.1 - p.2)) ^ q) :=
    (Real.continuous_rpow_const hq.le).comp
      ((contDiff_heatKernel t (k := 0)).continuous.comp (continuous_fst.sub continuous_snd))
  rw [integrable_prod_iff' hcont.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun y ↦ (integrable_heatKernel_rpow ht hq).comp_sub_right y, ?_⟩
  have hconst : (fun y : E ↦ ∫ x : E, ‖(heatKernel t (x - y)) ^ q‖ ∂volume) =
      fun _ ↦ ∫ z : E, (heatKernel t z) ^ q := by
    ext y
    have hrew : (fun x : E ↦ ‖(heatKernel t (x - y)) ^ q‖) =
        fun x : E ↦ (heatKernel t (x - y)) ^ q :=
      funext fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (heatKernel_pos ht _).le q)]
    rw [hrew, integral_sub_right_eq_self (fun z : E ↦ (heatKernel t z) ^ q) y]
  rw [hconst]
  exact integrable_const _

/-- Integrability of `measureHeatFlow ν t` on $E$ for any probability measure $\nu$ and $t > 0$. -/
theorem integrable_measureHeatFlow (ν : Measure E) [IsProbabilityMeasure ν]
    {t : ℝ} (ht : 0 < t) : Integrable (measureHeatFlow ν t) volume := by
  have hprod : Integrable (fun p : E × E ↦ heatKernel t (p.1 - p.2)) (volume.prod ν) := by
    simpa [Real.rpow_one] using integrable_prod_heatKernel_rpow ν ht zero_lt_one
  change Integrable (fun x : E ↦ measureHeatFlow ν t x) volume
  simp_rw [measureHeatFlow_def]
  exact hprod.integral_prod_left

/-- Unit total mass of `measureHeatFlow ν t` for any probability measure $\nu$ and $t > 0$. -/
theorem integral_measureHeatFlow (ν : Measure E) [IsProbabilityMeasure ν]
    {t : ℝ} (ht : 0 < t) : ∫ x : E, measureHeatFlow ν t x = 1 := by
  have hprod : Integrable (fun p : E × E ↦ heatKernel t (p.1 - p.2)) (volume.prod ν) := by
    simpa [Real.rpow_one] using integrable_prod_heatKernel_rpow ν ht zero_lt_one
  simp_rw [measureHeatFlow_def]
  rw [integral_integral_swap hprod]
  have hinner : (fun y : E ↦ ∫ x : E, heatKernel t (x - y) ∂volume) = fun _ ↦ (1 : ℝ) := by
    ext y
    rw [integral_sub_right_eq_self (heatKernel t : E → ℝ) y, integral_heatKernel ht]
  simp [hinner]

/-- For any probability measure $\nu$ and $t > 0$, `measureHeatFlow ν t` is a Lebesgue probability
density on $E$. -/
theorem isProbabilityDensity_measureHeatFlow (ν : Measure E) [IsProbabilityMeasure ν]
    {t : ℝ} (ht : 0 < t) : InformationTheory.IsProbabilityDensity (measureHeatFlow ν t) :=
  ⟨measureHeatFlow_nonneg ν ht, integrable_measureHeatFlow ν ht, integral_measureHeatFlow ν ht⟩

/-- **Measure heat-flow semigroup identity**: for any probability measure $\nu$ and
$t_1, t_2 > 0$, $(\nu * p_{t_1 + t_2})(x) = (p_{t_1} * (\nu * p_{t_2}))(x)$. -/
theorem measureHeatFlow_add (ν : Measure E) [IsProbabilityMeasure ν]
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (x : E) :
    measureHeatFlow ν (t₁ + t₂) x = heatFlow (measureHeatFlow ν t₂) t₁ x := by
  rw [heatFlow_apply]
  simp_rw [measureHeatFlow_def]
  set M₂ := (4 * π * t₂) ^ (-(finrank ℝ E : ℝ) / 2)
  have hprod : Integrable (fun p : E × E ↦ heatKernel t₁ (x - p.1) * heatKernel t₂ (p.1 - p.2))
      (volume.prod ν) := by
    have hcont : Continuous (fun p : E × E ↦ heatKernel t₁ (x - p.1) * heatKernel t₂ (p.1 - p.2)) :=
      ((contDiff_heatKernel t₁ (k := 0)).continuous.comp (continuous_const.sub continuous_fst)).mul
        ((contDiff_heatKernel t₂ (k := 0)).continuous.comp (continuous_fst.sub continuous_snd))
    have hdom : Integrable (fun p : E × E ↦ M₂ * heatKernel t₁ (x - p.1)) (volume.prod ν) :=
      (((integrable_heatKernel ht₁).comp_sub_left x).const_mul M₂).comp_fst ν
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (heatKernel_pos ht₁ _).le (heatKernel_pos ht₂ _).le), mul_comm]
    exact mul_le_mul_of_nonneg_right (heatKernel_le ht₂ _) (heatKernel_pos ht₁ _).le
  have hpull : (∫ z : E, heatKernel t₁ (x - z) * ∫ y : E, heatKernel t₂ (z - y) ∂ν) =
      ∫ z : E, ∫ y : E, heatKernel t₁ (x - z) * heatKernel t₂ (z - y) ∂ν := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
  rw [hpull, integral_integral_swap hprod]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← integral_sub_left_eq_self
    (fun z : E ↦ heatKernel t₁ (x - z) * heatKernel t₂ (z - y)) volume x]
  have hconv : (fun u : E ↦ heatKernel t₁ (x - (x - u)) * heatKernel t₂ (x - u - y)) =
      fun u : E ↦ heatKernel t₁ u * heatKernel t₂ ((x - y) - u) := by
    ext u
    simp [sub_sub_cancel, sub_right_comm]
  rw [hconv]
  change heatKernel (t₁ + t₂) (x - y) = (heatKernel t₁ ⋆ heatKernel t₂) (x - y)
  rw [TauCeti.heatKernel_convolution_heatKernel ht₁ ht₂]

/-- **Quantitative $L^q$ decay for arbitrary probability measures**: for any probability measure
$\nu$, $t > 0$, and $q \ge 1$,
$$\int_E (\nu * p_t)(x)^q\,dx \le K_{d,q} t^{-d(q-1)/2}.$$ -/
theorem integral_measureHeatFlow_rpow_le (ν : Measure E) [IsProbabilityMeasure ν]
    {t : ℝ} (ht : 0 < t) {q : ℝ} (hq : 1 ≤ q) :
    ∫ x : E, (measureHeatFlow ν t x) ^ q ≤
      heatKernelLqConst (finrank ℝ E) q * t ^ (-(finrank ℝ E : ℝ) * (q - 1) / 2) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hjensen : ∀ x : E,
      (measureHeatFlow ν t x) ^ q ≤ ∫ y : E, (heatKernel t (x - y)) ^ q ∂ν := by
    intro x
    have hf1 : Integrable (fun y : E ↦ heatKernel t (x - y)) ν :=
      integrable_heatKernel_sub_measure ν ht x
    have hf2 : Integrable ((fun r : ℝ ↦ r ^ q) ∘ fun y : E ↦ heatKernel t (x - y)) ν := by
      set M := (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2)
      refine (integrable_const (M ^ q)).mono'
        (((Real.continuous_rpow_const hq_pos.le).comp
          ((contDiff_heatKernel t (k := 0)).continuous.comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (heatKernel_pos ht _).le q)]
      exact rpow_le_rpow (heatKernel_pos ht _).le (heatKernel_le ht _) hq_pos.le
    rw [measureHeatFlow_def]
    exact (convexOn_rpow hq).map_integral_le
      (Real.continuous_rpow_const hq_pos.le).continuousOn isClosed_Ici
      (Eventually.of_forall fun y ↦ (heatKernel_pos ht (x - y)).le) hf1 hf2
  have hprod : Integrable (fun p : E × E ↦ (heatKernel t (p.1 - p.2)) ^ q) (volume.prod ν) :=
    integrable_prod_heatKernel_rpow ν ht hq_pos
  have hrhs_int : Integrable (fun x : E ↦ ∫ y : E, (heatKernel t (x - y)) ^ q ∂ν) volume :=
    hprod.integral_prod_left
  have hlhs_int : Integrable (fun x : E ↦ (measureHeatFlow ν t x) ^ q) volume := by
    refine hrhs_int.mono'
      ((Real.continuous_rpow_const hq_pos.le).comp_aestronglyMeasurable
        (integrable_measureHeatFlow ν ht).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (measureHeatFlow_nonneg ν ht x) q)]
    exact hjensen x
  calc ∫ x : E, (measureHeatFlow ν t x) ^ q
      ≤ ∫ x : E, ∫ y : E, (heatKernel t (x - y)) ^ q ∂ν :=
        integral_mono hlhs_int hrhs_int hjensen
    _ = ∫ y : E, ∫ x : E, (heatKernel t (x - y)) ^ q ∂volume ∂ν :=
        integral_integral_swap hprod
    _ = ∫ _y : E, (∫ z : E, (heatKernel t z) ^ q) ∂ν := by
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        exact integral_sub_right_eq_self (fun z : E ↦ (heatKernel t z) ^ q) y
    _ = ∫ z : E, (heatKernel t z) ^ q := by simp
    _ = heatKernelLqConst (finrank ℝ E) q * t ^ (-(finrank ℝ E : ℝ) * (q - 1) / 2) :=
        integral_heatKernel_rpow_eq ht hq_pos

end MeasureHeatFlowProps

section DensityLqCorollary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- **Quantitative Lemma 3 (`\label{lem:10}`, `\eqref{eq:heat-Lq-bound}`)**: for any probability
density $\phi_0$, $t > 0$, and $q \ge 1$,
$$\int_E \phi_t(x)^q\,dx \le K_{d,q} t^{-d(q-1)/2}.$$ -/
theorem integral_heatFlow_rpow_le {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {t : ℝ} (ht : 0 < t) {q : ℝ} (hq : 1 ≤ q) :
    ∫ x : E, (heatFlow φ₀ t x) ^ q ≤
      heatKernelLqConst (finrank ℝ E) q * t ^ (-(finrank ℝ E : ℝ) * (q - 1) / 2) := by
  let ν : Measure E := volume.withDensity fun y : E ↦ ENNReal.ofReal (φ₀ y)
  have : IsProbabilityMeasure ν := hφ.isProbabilityMeasure_withDensity
  have hrew : (fun x : E ↦ (heatFlow φ₀ t x) ^ q) = fun x : E ↦ (measureHeatFlow ν t x) ^ q := by
    ext x
    rw [measureHeatFlow_withDensity_ofReal hφ.nonneg hφ.integrable t x]
  rw [hrew]
  exact integral_measureHeatFlow_rpow_le ν ht hq

end DensityLqCorollary

section LemmaThreeInitialCounterexample

/-- Counterexample to the $t = 0$ case of Lemma 3 (`\label{lem:10}`, `mm.tex:528`): for every
$q > 1$, there exists a probability density $\phi_0$ on $\mathbb{R}$ such that
$\phi_0^q \notin L^1(\mathbb{R})$. -/
theorem lemma3_initial_rpow_not_integrable {q : ℝ} (hq : 1 < q) :
    ∃ φ₀ : ℝ → ℝ, InformationTheory.IsProbabilityDensity φ₀ ∧
      ¬ Integrable (fun x : ℝ ↦ (φ₀ x) ^ q) volume := by
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  let α : ℝ := (1 + q⁻¹) / 2
  have hq_inv_pos : 0 < q⁻¹ := inv_pos.mpr hq_pos
  have hq_inv_lt_one : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have _hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_lt_one : α < 1 := by dsimp [α]; linarith
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt_one
  have hαq_gt_one : 1 < α * q := by
    have hmul : α * q = (q + 1) / 2 := by
      dsimp [α]
      field_simp [hq_pos.ne']
    linarith
  let φ₀ : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator fun x ↦ (1 - α) * x ^ (-α)
  refine ⟨φ₀, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    refine indicator_nonneg (fun y hy ↦ ?_) x
    exact mul_nonneg h1α_pos.le (Real.rpow_nonneg hy.1.le _)
  · rw [show Integrable φ₀ volume ↔ IntegrableOn (fun x : ℝ ↦ (1 - α) * x ^ (-α)) (Ioc 0 1) volume
      from integrable_indicator_iff measurableSet_Ioc]
    have hrpow_int : IntegrableOn (fun x : ℝ ↦ x ^ (-α)) (Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < -α))
    exact hrpow_int.const_mul (1 - α)
  · rw [integral_indicator measurableSet_Ioc, integral_const_mul,
      ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -α)),
      Real.one_rpow, Real.zero_rpow (by linarith : -α + 1 ≠ 0), sub_zero]
    have hne : -α + 1 ≠ 0 := by linarith
    field_simp [hne]
    ring
  · intro h_int
    have h_on : IntegrableOn (fun x : ℝ ↦ (φ₀ x) ^ q) (Ioc 0 1) volume := h_int.integrableOn
    have h_eq :
        EqOn (fun x : ℝ ↦ (φ₀ x) ^ q) (fun x : ℝ ↦ (1 - α) ^ q * x ^ (-α * q)) (Ioc 0 1) := by
      intro x hx
      dsimp only [φ₀]
      rw [indicator_of_mem hx, Real.mul_rpow h1α_pos.le (Real.rpow_nonneg hx.1.le _),
        ← Real.rpow_mul hx.1.le]
    have h_scaled : IntegrableOn (fun x : ℝ ↦ (1 - α) ^ q * x ^ (-α * q)) (Ioc 0 1) volume :=
      h_on.congr_fun h_eq measurableSet_Ioc
    have hc_pos : 0 < (1 - α) ^ q := Real.rpow_pos_of_pos h1α_pos q
    have h_rpow_on : IntegrableOn (fun x : ℝ ↦ x ^ (-α * q)) (Ioc 0 1) volume := by
      have h_mul : IntegrableOn (fun x : ℝ ↦ ((1 - α) ^ q)⁻¹ * ((1 - α) ^ q * x ^ (-α * q)))
          (Ioc 0 1) volume :=
        h_scaled.const_mul ((1 - α) ^ q)⁻¹
      refine h_mul.congr_fun (fun x _ ↦ ?_) measurableSet_Ioc
      field_simp [hc_pos.ne']
    let I : ℝ := ∫ x in Ioc (0 : ℝ) 1, x ^ (-α * q)
    have hI_nn : 0 ≤ I :=
      setIntegral_nonneg measurableSet_Ioc fun x hx ↦ Real.rpow_nonneg hx.1.le _
    let β : ℝ := α * q - 1
    have hβ_pos : 0 < β := sub_pos.mpr hαq_gt_one
    let M : ℝ := 1 + β * (I + 1)
    have hM_gt_one : 1 < M := by
      have : 0 < β * (I + 1) := mul_pos hβ_pos (by linarith)
      dsimp [M]
      linarith
    have hM_pos : 0 < M := lt_trans zero_lt_one hM_gt_one
    let a : ℝ := M ^ (-β⁻¹)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hM_pos _
    have ha_lt_one : a < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hM_gt_one (neg_lt_zero.mpr (inv_pos.mpr hβ_pos))
    have ha_rpow : a ^ (-β) = M := by
      dsimp [a]
      rw [← Real.rpow_mul hM_pos.le, neg_mul_neg, inv_mul_cancel₀ hβ_pos.ne', Real.rpow_one]
    have hsub : Ioc a 1 ⊆ Ioc 0 1 := fun x hx ↦ ⟨lt_trans ha_pos hx.1, hx.2⟩
    have h_le : ∫ x in Ioc a 1, x ^ (-α * q) ≤ I :=
      setIntegral_mono_set h_rpow_on
        (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ Real.rpow_nonneg hx.1.le _)
        (Eventually.of_forall hsub)
    have h0_not_mem : (0 : ℝ) ∉ uIcc a 1 := by
      rw [uIcc_of_le ha_lt_one.le]
      exact fun h0 ↦ absurd h0.1 (not_le.mpr ha_pos)
    have h_eval : ∫ x in Ioc a 1, x ^ (-α * q) = I + 1 := by
      rw [← intervalIntegral.integral_of_le ha_lt_one.le,
        integral_rpow (Or.inr ⟨by dsimp [β] at hβ_pos; linarith, h0_not_mem⟩),
        Real.one_rpow]
      have hexp : -α * q + 1 = -β := by dsimp [β]; ring
      rw [hexp, ha_rpow]
      dsimp [M]
      field_simp [hβ_pos.ne']
      ring
    linarith

end LemmaThreeInitialCounterexample

end Papers.arxiv_2601_12944
