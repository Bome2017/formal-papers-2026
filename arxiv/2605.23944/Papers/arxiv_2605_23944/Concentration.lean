module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Dong, Prakirt Raj Jhunjhunwala, Yash
   Kanoria, "Right-Sizing Communication and Recommendation Set Size in AI-Assisted Search",
   arXiv:2605.23944 (v1), https://arxiv.org/abs/2605.23944v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23944.FidelityKL
public import Mathlib.Probability.Moments.SubGaussian
import PaperLib.Probability.LogSobolev.Herbst
import PaperLib.Probability.LogSobolev.Tensorization
import PaperLib.Probability.RandomMatrixUniversality.BGG.BakryEmeryLSI
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import TauCeti.Probability.Concentration.SubgaussianTail
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Concentration of Message Fidelity, Kullback--Leibler Asymptotics, and Orthogonal Maxima

Formalizes Bakry--Émery sub-Gaussian concentration and two-sided Laplace bounds for message
fidelity $W$ (Lemma 11), the communication KL approximation (Proposition 3) with monotonicity,
coercivity, and quadratic lower bounds, and dimension-free concentration of
$M_n = \max_{i \in [n]} X_i$ (for Theorem 7) from Dong, Jhunjhunwala, and Kanoria,
*Right-Sizing Communication and Recommendation Set Size in AI-Assisted Search*
(`arXiv:2605.23944v1`), under standard Lean axioms.

## Main declarations

* `kappaOfRho`, `hasSubgaussianMGF_fidelity`, `fidelity_mgf_le`, `fidelity_tail_le`.
* `laplace_integral_bounds`, `fidelity_laplace_bounds`, `fidelity_abs_sub_rho_le`,
  `fidelity_abs_sub_mean_le`.
* `expectedCommKL_approx`, `monotoneOn_expectedCommKL`, `exists_expectedCommKL_lower_bound`,
  `tendsto_expectedCommKL_atTop`, `tendsto_fidelity_mean_one`.
* `orthTupleMeasure`, `orthMax`, `orthMax_mgf_le`, `orthMax_abs_sub_mean_le`.

## Source correspondence

Section 3.1 (Proposition 3), Appendix A.2 (Lemma 11), Appendix B.2, and Section 4 (Theorem 7).

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_23944

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

/-- Precision parameter $\kappa = \frac{\rho}{1 - \rho^2}(d - 3)$ for mode $\rho \in [0, 1)$. -/
def kappaOfRho (d : ℕ) (ρ : ℝ) : ℝ := ρ / (1 - ρ ^ 2) * ((d : ℝ) - 3)
theorem kappaOfRho_def : kappaOfRho = fun (d : ℕ) (ρ : ℝ) ↦ ρ / (1 - ρ ^ 2) * ((d : ℝ) - 3) := by
  rfl
@[simp] theorem kappaOfRho_apply (d : ℕ) (ρ : ℝ) :
    kappaOfRho d ρ = ρ / (1 - ρ ^ 2) * ((d : ℝ) - 3) := by rfl
/-- For `3 ≤ d` and `ρ ∈ [0, 1)`, the scaled precision `kappaOfRho d ρ` is nonnegative. -/
theorem kappaOfRho_nonneg {d : ℕ} (hd : 3 ≤ d) {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) :
    0 ≤ kappaOfRho d ρ :=
  mul_nonneg (div_nonneg hρ.1 (by nlinarith [hρ.1, hρ.2])) (sub_nonneg.mpr (by exact_mod_cast hd))

/-! ### Bakry--Émery logarithmic Sobolev inequality and sub-Gaussian concentration -/

private lemma integral_fidelityMeasure {d : ℕ} {κ : ℝ} (g : ℝ → ℝ) :
    ∫ w, g w ∂fidelityMeasure d κ = ∫ w, g w * fidelityPDF d κ w := by
  rw [fidelityMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_fidelityPDF d κ).ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun w ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (fidelityPDF_nonneg d κ w), smul_eq_mul, mul_comm])
private lemma ae_mem_Ioo_fidelityMeasure {d : ℕ} (κ : ℝ) :
    ∀ᵐ w ∂fidelityMeasure d κ, w ∈ Ioo (-1 : ℝ) 1 := by
  rw [ae_iff, fidelityMeasure_def, show {w : ℝ | w ∉ Ioo (-1 : ℝ) 1} = (Ioo (-1) 1)ᶜ from rfl,
    withDensity_apply _ measurableSet_Ioo.compl, setLIntegral_congr_fun measurableSet_Ioo.compl
      (fun w hw ↦ by rw [fidelityPDF_of_notMem_Ioo hw, ENNReal.ofReal_zero])]; simp
private lemma integrable_fidelity {d : ℕ} (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) {g : ℝ → ℝ}
    (hg : Continuous g) : Integrable g (fidelityMeasure d κ) := by
  have := isProbabilityMeasure_fidelityMeasure hd hκ
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_Ioo_fidelityMeasure κ] with w hw using hC w (Ioo_subset_Icc_self hw)
private lemma abs_fidelity_mean_le_one {d : ℕ} (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) :
    |∫ u, u ∂fidelityMeasure d κ| ≤ 1 := by
  have := isProbabilityMeasure_fidelityMeasure hd hκ
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae
    (integrable_fidelity hd hκ continuous_abs) (integrable_const 1) ?_).trans_eq (by simp))
  filter_upwards [ae_mem_Ioo_fidelityMeasure κ] with w hw using le_of_lt (abs_lt.mpr hw)
private lemma integral_abs_le_of_integral_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {Z : α → ℝ} (hZ_abs : Integrable (fun z ↦ |Z z|) μ)
    (hZ_sq : Integrable (fun z ↦ Z z ^ 2) μ) {B : ℝ} (hB : 0 < B)
    (hle : ∫ z, Z z ^ 2 ∂μ ≤ B ^ 2) : ∫ z, |Z z| ∂μ ≤ B := by
  have hpt (z : α) : |Z z| ≤ Z z ^ 2 / (2 * B) + B / 2 := by
    have : 0 ≤ (|Z z| - B) ^ 2 / (2 * B) := div_nonneg (sq_nonneg _) (by positivity)
    linarith [show (|Z z| - B) ^ 2 / (2 * B) = Z z ^ 2 / (2 * B) + B / 2 - |Z z| by
      rw [← sq_abs (Z z)]; field_simp [hB.ne']; ring]
  calc ∫ z, |Z z| ∂μ ≤ ∫ z, (Z z ^ 2 / (2 * B) + B / 2) ∂μ :=
        integral_mono hZ_abs ((hZ_sq.div_const _).add (integrable_const _)) hpt
    _ = (∫ z, Z z ^ 2 ∂μ) / (2 * B) + B / 2 := by
        rw [integral_add (hZ_sq.div_const _) (integrable_const _), integral_div, integral_const,
          probReal_univ, one_smul]
    _ ≤ B ^ 2 / (2 * B) + B / 2 := by gcongr
    _ = B := by field_simp [hB.ne']; ring
private lemma log_one_sub_sq_sub_le (u v : ℝ) (hu : 0 < 1 - u ^ 2) (hv : 0 < 1 - v ^ 2) :
    log (1 - u ^ 2) - log (1 - v ^ 2) ≤ (v ^ 2 - u ^ 2) / (1 - v ^ 2) :=
  (log_div hu.ne' hv.ne').symm.trans_le
    ((log_le_sub_one_of_pos (div_pos hu hv)).trans_eq (by field_simp [hv.ne']; ring))
private lemma isStronglyConvexOn_one_fidelityPotential (κ c a : ℝ) (hc : 0 ≤ c) :
    IsStronglyConvexOn (univ.pi fun _ : Fin 1 ↦ Ioo (-1 : ℝ) 1)
      (fun x : Fin 1 → ℝ ↦ -κ * x 0 - (c / 2) * log (1 - (x 0) ^ 2) - a) c := by
  rw [isStronglyConvexOn_def]; intro x hx y hy θ hθ
  have hx0 : x 0 ∈ Ioo (-1 : ℝ) 1 := hx 0 (mem_univ 0)
  have hy0 : y 0 ∈ Ioo (-1 : ℝ) 1 := hy 0 (mem_univ 0)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_one]
  set s := x 0; set t := y 0; set m := (1 - θ) * s + θ * t
  have hm1 : m ∈ Ioo (-1 : ℝ) 1 :=
    convex_Ioo (-1 : ℝ) 1 hx0 hy0 (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ)
  have hm : 0 < 1 - m ^ 2 := by nlinarith [hm1.1, hm1.2]
  have h1 := add_le_add
    (mul_le_mul_of_nonneg_left (log_one_sub_sq_sub_le s m (by nlinarith [hx0.1, hx0.2]) hm)
      (sub_nonneg.mpr hθ.2))
    (mul_le_mul_of_nonneg_left (log_one_sub_sq_sub_le t m (by nlinarith [hy0.1, hy0.2]) hm) hθ.1)
  rw [show (1 - θ) * (log (1 - s ^ 2) - log (1 - m ^ 2)) +
        θ * (log (1 - t ^ 2) - log (1 - m ^ 2)) =
        (1 - θ) * log (1 - s ^ 2) + θ * log (1 - t ^ 2) - log (1 - m ^ 2) by ring,
      show (1 - θ) * ((m ^ 2 - s ^ 2) / (1 - m ^ 2)) + θ * ((m ^ 2 - t ^ 2) / (1 - m ^ 2)) =
        -(θ * (1 - θ) * (s - t) ^ 2 / (1 - m ^ 2)) by dsimp only [m]; field_simp [hm.ne']; ring]
    at h1
  have hq : θ * (1 - θ) * (s - t) ^ 2 ≤ θ * (1 - θ) * (s - t) ^ 2 / (1 - m ^ 2) :=
    (le_div_iff₀ hm).mpr (mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2)) (sq_nonneg _))
      (by nlinarith [sq_nonneg m]))
  have hmul := mul_le_mul_of_nonneg_left (by linarith : θ * (1 - θ) * (s - t) ^ 2 ≤
    log (1 - m ^ 2) - (1 - θ) * log (1 - s ^ 2) - θ * log (1 - t ^ 2)) (by positivity : 0 ≤ c / 2)
  have hlin : -κ * m - a = (1 - θ) * (-κ * s - a) + θ * (-κ * t - a) := by dsimp only [m]; ring
  linarith [show (c / 2) * (log (1 - m ^ 2) - (1 - θ) * log (1 - s ^ 2) - θ * log (1 - t ^ 2)) =
    (c / 2) * log (1 - m ^ 2) - (1 - θ) * ((c / 2) * log (1 - s ^ 2)) -
      θ * ((c / 2) * log (1 - t ^ 2)) by ring]
private lemma logSobolevInequality_fidelityMeasure {d : ℕ} (hd : 4 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) :
    (fidelityMeasure d κ).LogSobolevInequality (1 / ((d : ℝ) - 3)).toNNReal := by
  let p := fidelityMeasure d κ; let c : ℝ := (d : ℝ) - 3; have hd2 : 2 ≤ d := by omega
  have := isProbabilityMeasure_fidelityMeasure hd2 hκ
  have hc : 0 < c := by dsimp only [c]; linarith [show (4 : ℝ) ≤ d by exact_mod_cast hd]
  obtain ⟨hC_pos, hpdf_mem⟩ := fidelityPDF_eq_normConst_mul hd2 hκ
  set e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  let μ₁ : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ p
  have hmp : MeasurePreserving e μ₁ p := measurePreserving_funUnique p (Fin 1)
  let Ω : Set (Fin 1 → ℝ) := univ.pi fun _ : Fin 1 ↦ Ioo (-1 : ℝ) 1
  let V : (Fin 1 → ℝ) → ℝ := fun x ↦
    -κ * x 0 - (c / 2) * log (1 - (x 0) ^ 2) - log (fidelityNormConst d κ)
  have hμ₁_eq : μ₁ = (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (exp (-V x))) := by
    rw [← withDensity_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)]
    have hpt (x : Fin 1 → ℝ) : Ω.indicator (fun y ↦ ENNReal.ofReal (exp (-V y))) x =
        ENNReal.ofReal (fidelityPDF d κ (e x)) := by
      by_cases hx : x ∈ Ω
      · rw [indicator_of_mem hx]; have hx0 : x 0 ∈ Ioo (-1 : ℝ) 1 := hx 0 (mem_univ 0)
        change _ = ENNReal.ofReal (fidelityPDF d κ (x 0))
        rw [hpdf_mem (x 0) hx0, rpow_def_of_pos (by nlinarith [hx0.1, hx0.2]),
          show -V x = log (fidelityNormConst d κ) + κ * x 0 + log (1 - (x 0) ^ 2) * (c / 2) by
            dsimp only [V]; ring, exp_add, exp_add, exp_log hC_pos]
      · rw [indicator_of_notMem hx]
        have hx0 : x 0 ∉ Ioo (-1 : ℝ) 1 := fun h0 ↦ hx fun i _ ↦ by fin_cases i; exact h0
        change 0 = ENNReal.ofReal (fidelityPDF d κ (x 0))
        rw [fidelityPDF_of_notMem_Ioo hx0, ENNReal.ofReal_zero]
    rw [funext hpt]; refine Measure.ext fun A hA ↦ ?_
    have hs : MeasurableSet (e.symm ⁻¹' A) := hA.preimage e.symm.measurable
    have hpre : e ⁻¹' (e.symm ⁻¹' A) = A := by ext x; simp
    have hvol : (volume : Measure (Fin 1 → ℝ)).map e = volume :=
      (volume_preserving_funUnique (Fin 1) ℝ).map_eq
    calc μ₁ A = (μ₁.map e) (e.symm ⁻¹' A) := by rw [Measure.map_apply e.measurable hs, hpre]
      _ = ∫⁻ w in e.symm ⁻¹' A, ENNReal.ofReal (fidelityPDF d κ w)
            ∂((volume : Measure (Fin 1 → ℝ)).map e) := by
          rw [hmp.map_eq]; dsimp only [p]; rw [fidelityMeasure_def, withDensity_apply _ hs, hvol]
      _ = _ := by rw [setLIntegral_map hs (measurable_fidelityPDF d κ).ennreal_ofReal
            e.measurable, hpre, withDensity_apply _ hA]
  rw [Measure.LogSobolevInequality_def]; intro f hf hdf hf2 hf2log
  let F : (Fin 1 → ℝ) → ℝ := f ∘ e
  have hF_c1 : ContDiff ℝ 1 F := (hf.of_le (by simp)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff
  have hgrad_eq : sqGradNorm F = (fun w ↦ ‖fderiv ℝ f w‖ ^ 2) ∘ e := by
    ext x
    have hfd : HasFDerivAt F ((fderiv ℝ f (x 0)).comp (ContinuousLinearMap.proj (R := ℝ) 0)) x :=
      (hf.differentiable (by simp) (x 0)).hasFDerivAt.comp x
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
    rw [sqGradNorm_def, hfd.fderiv, Fin.sum_univ_one]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
      Function.comp_apply]
    let L : ℝ →L[ℝ] ℝ := fderiv ℝ f (e x)
    have hnorm : |L 1| = ‖L‖ := le_antisymm (by simpa [Real.norm_eq_abs] using L.le_opNorm 1)
      (L.opNorm_le_bound (abs_nonneg _) fun u ↦ by
        rw [show L u = u * L 1 by simpa using L.map_smul u 1, Real.norm_eq_abs, abs_mul,
          Real.norm_eq_abs, mul_comm])
    change (L 1) ^ 2 = ‖L‖ ^ 2; rw [← sq_abs, hnorm]
  have hlsi := bakry_emery_lsi_contDiff (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo)
    (convex_pi fun _ _ ↦ convex_Ioo (-1) 1) (by fun_prop : Measurable V) hc
    (isStronglyConvexOn_one_fidelityPotential κ c _ hc.le) hμ₁_eq hF_c1
    (hmp.integrable_comp_of_integrable (g := fun w ↦ f w ^ 2) hf2)
    (hmp.integrable_comp_of_integrable (g := fun w ↦ f w ^ 2 * log (f w ^ 2)) hf2log)
    (hgrad_eq ▸ hmp.integrable_comp_of_integrable hdf.integrable_sq)
  rw [hgrad_eq] at hlsi; dsimp only [F, Function.comp_apply] at hlsi
  rw [hmp.integral_comp' (fun w ↦ f w ^ 2), hmp.integral_comp' (fun w ↦ f w ^ 2 * log (f w ^ 2)),
    hmp.integral_comp' (fun w ↦ ‖fderiv ℝ f w‖ ^ 2)] at hlsi
  rw [Measure.entropy_def, Real.coe_toNNReal _ (by positivity)]; exact hlsi.trans_eq (by ring)

/-- Centered message fidelity has sub-Gaussian MGF with variance proxy `(1 / (d - 3))`. -/
theorem hasSubgaussianMGF_fidelity {d : ℕ} (hd : 4 ≤ d) (κ : ℝ) (hκ : 0 ≤ κ) :
    HasSubgaussianMGF (fun w ↦ w - ∫ u, u ∂fidelityMeasure d κ)
      (1 / ((d : ℝ) - 3)).toNNReal (fidelityMeasure d κ) := by
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d) hκ
  simpa using (logSobolevInequality_fidelityMeasure hd hκ
    |>.hasSubgaussianMGF_sub_integral_of_lipschitzWith LipschitzWith.id)
/-- Centered MGF bound for `fidelityMeasure d κ` when `4 ≤ d` and `0 ≤ κ`. -/
theorem fidelity_mgf_le_of_nonneg {d : ℕ} (hd : 4 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) (t : ℝ) :
    ∫ w, exp (t * (w - ∫ u, u ∂fidelityMeasure d κ)) ∂fidelityMeasure d κ ≤
      exp (t ^ 2 / (2 * ((d : ℝ) - 3))) := by
  have hc : (0 : ℝ) < (d : ℝ) - 3 := by linarith [show (4 : ℝ) ≤ d by exact_mod_cast hd]
  have h := (hasSubgaussianMGF_fidelity hd κ hκ).mgf_le t
  rw [Real.coe_toNNReal _ (by positivity)] at h
  exact h.trans_eq (by congr 1; field_simp [hc.ne'])
/-- Centered MGF bound for message fidelity under `kappaOfRho d ρ`. -/
theorem fidelity_mgf_le {d : ℕ} (hd : 4 ≤ d) {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) (t : ℝ) :
    let κ := kappaOfRho d ρ
    ∫ w, exp (t * (w - ∫ u, u ∂fidelityMeasure d κ)) ∂fidelityMeasure d κ ≤
      exp (t ^ 2 / (2 * ((d : ℝ) - 3))) :=
  fidelity_mgf_le_of_nonneg hd (kappaOfRho_nonneg (by omega) hρ) t
/-- Non-strict two-sided Chernoff tail bound for centered message fidelity under `0 ≤ κ`. -/
theorem fidelity_tail_ge_le_of_nonneg {d : ℕ} (hd : 4 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (fidelityMeasure d κ).real {w | ε ≤ |w - ∫ u, u ∂fidelityMeasure d κ|} ≤
      2 * exp (-(((d : ℝ) - 3) * ε ^ 2 / 2)) := by
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d) hκ
  have hc : (0 : ℝ) < (d : ℝ) - 3 := by linarith [show (4 : ℝ) ≤ d by exact_mod_cast hd]
  have h := (logSobolevInequality_fidelityMeasure hd hκ
    |>.measureReal_abs_sub_integral_ge_le_of_lipschitzWith LipschitzWith.id hε)
  rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_one, one_pow, mul_one] at h
  exact h.trans_eq (by congr 2; field_simp [hc.ne'])
/-- Non-strict two-sided Chernoff tail bound for message fidelity under `kappaOfRho d ρ`. -/
theorem fidelity_tail_ge_le {d : ℕ} (hd : 4 ≤ d) {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) {ε : ℝ}
    (hε : 0 ≤ ε) :
    let κ := kappaOfRho d ρ
    (fidelityMeasure d κ).real {w | ε ≤ |w - ∫ u, u ∂fidelityMeasure d κ|} ≤
      2 * exp (-(((d : ℝ) - 3) * ε ^ 2 / 2)) :=
  fidelity_tail_ge_le_of_nonneg hd (kappaOfRho_nonneg (by omega) hρ) hε
/-- Strict two-sided Chernoff tail bound for centered message fidelity under `kappaOfRho d ρ`. -/
theorem fidelity_tail_le {d : ℕ} (hd : 4 ≤ d) {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) {ε : ℝ} (hε : 0 ≤ ε) :
    let κ := kappaOfRho d ρ
    (fidelityMeasure d κ).real {w | ε < |w - ∫ u, u ∂fidelityMeasure d κ|} ≤
      2 * exp (-(((d : ℝ) - 3) * ε ^ 2 / 2)) := by
  have := isProbabilityMeasure_fidelityMeasure (d := d) (by omega)
    (kappaOfRho_nonneg (d := d) (by omega) hρ)
  refine (measureReal_mono fun w hw ↦ ?_).trans (fidelity_tail_ge_le hd hρ hε)
  simp only [mem_ofPred_eq] at hw ⊢; exact le_of_lt hw
/-- $L^1$ deviation of message fidelity around its mean for `4 ≤ d` and `0 ≤ κ`. -/
theorem fidelity_abs_sub_mean_le {d : ℕ} (hd : 4 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ w, |w - ∫ u, u ∂fidelityMeasure d κ| ∂fidelityMeasure d κ ≤ 2 / √((d : ℝ) - 3) := by
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d) hκ
  have hc : (0 : ℝ) < (d : ℝ) - 3 := by linarith [show (4 : ℝ) ≤ d by exact_mod_cast hd]
  have hsub := hasSubgaussianMGF_fidelity hd κ hκ
  refine integral_abs_le_of_integral_sq_le (((hsub.memLp 1).integrable le_rfl).abs)
    (hsub.memLp 2).integrable_sq (by positivity) (hsub.integral_sq_le.trans ?_)
  rw [Real.coe_toNNReal _ (by positivity), div_pow, sq_sqrt hc.le]; gcongr; norm_num

/-! ### Two-sided Laplace integral bounds and deviation around the mode `ρ` -/

/-- Universal positive constant $1 / (2 e)$ appearing in the lower Laplace bound. -/
def laplaceLowerConst : ℝ := 1 / (2 * exp 1)
theorem laplaceLowerConst_def : laplaceLowerConst = 1 / (2 * exp 1) := by rfl
/-- The constant `laplaceLowerConst` is strictly positive. -/
theorem laplaceLowerConst_pos : 0 < laplaceLowerConst := by rw [laplaceLowerConst_def]; positivity
private lemma exp_laplace_le_gauss {dStar ρ w : ℝ} (hd : 0 ≤ dStar) (hρ : ρ ∈ Ico 0 1)
    (hw : w ∈ Ioo (-1 : ℝ) 1) :
    exp (dStar * ρ * w / (1 - ρ ^ 2) + (dStar / 2) * log (1 - w ^ 2)) ≤
      exp (dStar * ρ ^ 2 / (1 - ρ ^ 2) + (dStar / 2) * log (1 - ρ ^ 2)) *
        exp (-(dStar / 2) * (w - ρ) ^ 2) := by
  rw [← exp_add]; refine exp_le_exp.mpr ?_; have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hm := mul_le_mul_of_nonneg_left
    (log_one_sub_sq_sub_le w ρ (by nlinarith [hw.1, hw.2]) h1ρ) (by positivity : 0 ≤ dStar / 2)
  have hid : (dStar * ρ ^ 2 / (1 - ρ ^ 2) - dStar * ρ * w / (1 - ρ ^ 2) -
      (dStar / 2) * (w - ρ) ^ 2) - (dStar / 2) * ((ρ ^ 2 - w ^ 2) / (1 - ρ ^ 2)) =
      (dStar / 2) * (ρ ^ 2 * (w - ρ) ^ 2 / (1 - ρ ^ 2)) := by field_simp [h1ρ.ne']; ring
  linarith [show 0 ≤ (dStar / 2) * (ρ ^ 2 * (w - ρ) ^ 2 / (1 - ρ ^ 2)) by positivity]

/-- Two-sided Laplace integral bounds on `(-1, 1)` for `1 ≤ dStar` and `ρ ∈ [0, 1)`. -/
theorem laplace_integral_bounds {dStar : ℝ} (hd : 1 ≤ dStar) {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) :
    laplaceLowerConst * (1 - ρ ^ 2) / √dStar *
        exp (dStar * ρ ^ 2 / (1 - ρ ^ 2) + (dStar / 2) * log (1 - ρ ^ 2)) ≤
      ∫ w in Ioo (-1 : ℝ) 1, exp (dStar * ρ * w / (1 - ρ ^ 2) + (dStar / 2) * log (1 - w ^ 2)) ∧
    ∫ w in Ioo (-1 : ℝ) 1, exp (dStar * ρ * w / (1 - ρ ^ 2) + (dStar / 2) * log (1 - w ^ 2)) ≤
      √(2 * π / dStar) *
        exp (dStar * ρ ^ 2 / (1 - ρ ^ 2) + (dStar / 2) * log (1 - ρ ^ 2)) := by
  have hd_pos : 0 < dStar := by linarith
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  set u : ℝ := 1 - ρ ^ 2 with hu_def
  let Eρ : ℝ := dStar * ρ ^ 2 / u + (dStar / 2) * log u
  let h : ℝ → ℝ := fun w ↦ exp (dStar * ρ * w / u + (dStar / 2) * log (1 - w ^ 2))
  let g : ℝ → ℝ := fun w ↦ exp Eρ * exp (-(dStar / 2) * (w - ρ) ^ 2)
  have hg_int : Integrable g volume :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < dStar / 2)).comp_sub_right ρ).const_mul _
  have h_le_g (w : ℝ) (hw : w ∈ Ioo (-1 : ℝ) 1) : h w ≤ g w := by
    simpa only [h, g, Eρ, hu_def] using exp_laplace_le_gauss hd_pos.le hρ hw
  have hh_int : IntegrableOn h (Ioo (-1 : ℝ) 1) :=
    hg_int.integrableOn.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      rw [Real.norm_of_nonneg (exp_pos _).le]; exact h_le_g w hw)
  have hupper : ∫ w in Ioo (-1 : ℝ) 1, h w ≤ √(2 * π / dStar) * exp Eρ :=
    calc ∫ w in Ioo (-1 : ℝ) 1, h w ≤ ∫ w : ℝ, g w :=
          (setIntegral_mono_on hh_int hg_int.integrableOn measurableSet_Ioo h_le_g).trans
            (setIntegral_le_integral hg_int (.of_forall fun _ ↦ by positivity))
      _ = exp Eρ * ∫ z : ℝ, exp (-(dStar / 2) * z ^ 2) := by
          rw [integral_const_mul, integral_sub_right_eq_self (fun z ↦ exp (-(dStar / 2) * z ^ 2)) ρ]
      _ = √(2 * π / dStar) * exp Eρ := by
          rw [integral_gaussian (dStar / 2),
            show π / (dStar / 2) = 2 * π / dStar by field_simp [hd_pos.ne'], mul_comm]
  let δ : ℝ := u / (2 * √dStar); have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ u / 2 :=
    div_le_div_of_nonneg_left h1ρ.le zero_lt_two (by linarith [one_le_sqrt.mpr hd])
  have hsub_Ioo : Icc (ρ - δ) ρ ⊆ Ioo (-1 : ℝ) 1 := fun w hw ↦
    ⟨by linarith [hw.1, hδ_le, show -1 < ρ - u / 2 by rw [hu_def]; nlinarith [sq_nonneg (1 + ρ)]],
     lt_of_le_of_lt hw.2 hρ.2⟩
  have h_ge_const (w : ℝ) (hw : w ∈ Icc (ρ - δ) ρ) : exp (Eρ - 1) ≤ h w := by
    have hw_ioo := hsub_Ioo hw
    have h1w : u / 2 ≤ 1 - w ^ 2 := by
      have hm := mul_le_mul (by linarith [hw.2] : 1 - ρ ≤ 1 - w)
        (by rw [hu_def] at hδ_le; nlinarith [hw.1, hδ_le, hρ.1, sq_nonneg ρ] : (1 + ρ) / 2 ≤ 1 + w)
        (by linarith [hρ.1]) (by linarith [hw_ioo.2])
      linarith [show (1 - ρ) * ((1 + ρ) / 2) = u / 2 by rw [hu_def]; ring,
        show (1 - w) * (1 + w) = 1 - w ^ 2 by ring]
    have h1w_pos : 0 < 1 - w ^ 2 := by linarith
    have hm := mul_le_mul_of_nonneg_left (log_one_sub_sq_sub_le ρ w h1ρ h1w_pos)
      (by positivity : 0 ≤ dStar / 2)
    have hid : dStar * ρ * (ρ - w) / u + (dStar / 2) * ((w ^ 2 - ρ ^ 2) / (1 - w ^ 2)) =
        dStar * (ρ - w) ^ 2 * (1 + ρ ^ 2 + 2 * ρ * w) / (2 * u * (1 - w ^ 2)) := by
      have h1ρ' : 1 - ρ ^ 2 ≠ 0 := by rw [← hu_def]; exact h1ρ.ne'
      rw [hu_def]; field_simp [h1ρ', h1w_pos.ne']; ring
    have hq_le : dStar * (ρ - w) ^ 2 * (1 + ρ ^ 2 + 2 * ρ * w) / (2 * u * (1 - w ^ 2)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hp := mul_le_mul (pow_le_pow_left₀ (by linarith [hw.2]) (by linarith [hw.1]) 2 :
          (ρ - w) ^ 2 ≤ δ ^ 2)
        (by nlinarith [hρ.1, hρ.2, hw_ioo.1, hw_ioo.2] : 1 + ρ ^ 2 + 2 * ρ * w ≤ 4)
        (by nlinarith [hρ.1, hρ.2, hw_ioo.1, hw_ioo.2]) (sq_nonneg δ)
      have hδ2 : 4 * dStar * δ ^ 2 = u ^ 2 := by
        dsimp only [δ]; field_simp [(sqrt_pos.mpr hd_pos).ne']; rw [sq_sqrt hd_pos.le]; ring
      nlinarith [mul_le_mul_of_nonneg_left h1w (by positivity : 0 ≤ 2 * u)]
    refine exp_le_exp.mpr ?_; dsimp only [Eρ]; rw [← hu_def] at hm
    linarith [show dStar * ρ ^ 2 / u - dStar * ρ * w / u = dStar * ρ * (ρ - w) / u by ring]
  refine ⟨?_, hupper⟩
  have hlhs : laplaceLowerConst * u / √dStar * exp Eρ = δ * exp (Eρ - 1) := by
    rw [laplaceLowerConst_def, exp_sub]; dsimp only [δ]
    field_simp [(exp_pos 1).ne', (sqrt_pos.mpr hd_pos).ne']
  change laplaceLowerConst * u / √dStar * exp Eρ ≤ _; rw [hlhs]
  calc δ * exp (Eρ - 1) = ∫ _w in Icc (ρ - δ) ρ, exp (Eρ - 1) := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring_nf
    _ ≤ ∫ w in Ioo (-1 : ℝ) 1, h w :=
        (setIntegral_mono_on (integrableOn_const (by simp)) (hh_int.mono_set hsub_Ioo)
          measurableSet_Icc h_ge_const).trans
          (setIntegral_mono_set hh_int (.of_forall fun _ ↦ (exp_pos _).le) (.of_forall hsub_Ioo))
/-- Two-sided Laplace bounds for the message-fidelity integral in dimension `4 ≤ d`. -/
theorem fidelity_laplace_bounds {d : ℕ} (hd : 4 ≤ d) {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) :
    let dStar : ℝ := (d : ℝ) - 3
    laplaceLowerConst * (1 - ρ ^ 2) / √dStar *
        exp (dStar * ρ ^ 2 / (1 - ρ ^ 2) + (dStar / 2) * log (1 - ρ ^ 2)) ≤
      ∫ w in Ioo (-1 : ℝ) 1, exp (dStar * ρ * w / (1 - ρ ^ 2) + (dStar / 2) * log (1 - w ^ 2)) ∧
    ∫ w in Ioo (-1 : ℝ) 1, exp (dStar * ρ * w / (1 - ρ ^ 2) + (dStar / 2) * log (1 - w ^ 2)) ≤
      √(2 * π / dStar) *
        exp (dStar * ρ ^ 2 / (1 - ρ ^ 2) + (dStar / 2) * log (1 - ρ ^ 2)) :=
  laplace_integral_bounds (by linarith [show (4 : ℝ) ≤ d by exact_mod_cast hd]) hρ
private lemma inv_fidelityNormConst_eq_laplace {d : ℕ} (ρ : ℝ) :
    (fidelityNormConst d (kappaOfRho d ρ))⁻¹ =
      ∫ w in Ioo (-1 : ℝ) 1, exp (((d : ℝ) - 3) * ρ * w / (1 - ρ ^ 2) +
        (((d : ℝ) - 3) / 2) * log (1 - w ^ 2)) := by
  rw [fidelityNormConst_def, inv_inv]
  refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
  rw [rpow_def_of_pos (by nlinarith [hw.1, hw.2]), ← exp_add, kappaOfRho_apply]; congr 1; ring
private lemma integral_sq_mul_gaussian {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * exp (-b * x ^ 2) = √(π / b) / (2 * b) := by
  let v : ℝ≥0 := ⟨(2 * b)⁻¹, by positivity⟩
  have hv : v ≠ 0 :=
    fun h ↦ (inv_pos.mpr (by positivity : 0 < 2 * b)).ne' (congrArg NNReal.toReal h)
  have hvar : Var[fun x ↦ x; gaussianReal 0 v] = (2 * b)⁻¹ := by
    rw [variance_fun_id_gaussianReal]; rfl
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal,
    integral_gaussianReal_eq_integral_smul hv] at hvar
  have hrew : ∫ x : ℝ, gaussianPDFReal 0 v x • (x - 0) ^ 2 =
      (√(π / b))⁻¹ * ∫ x : ℝ, x ^ 2 * exp (-b * x ^ 2) := by
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, gaussianPDFReal, sub_zero, show (v : ℝ) = (2 * b)⁻¹ from rfl]
    rw [show 2 * π * (2 * b)⁻¹ = π / b by field_simp [hb.ne'],
      show -x ^ 2 / (2 * (2 * b)⁻¹) = -b * x ^ 2 by field_simp [hb.ne']]; ring
  rw [hrew] at hvar; have hs : √(π / b) ≠ 0 := (sqrt_pos.mpr (div_pos pi_pos hb)).ne'
  have hm := congrArg (√(π / b) * ·) hvar; field_simp [hs, hb.ne'] at hm ⊢; linarith

/-- Universal positive constant $\sqrt{\sqrt{2\pi} / K}$ bounding $\mathbb{E}[|W - \rho|]$. -/
def wDevConst : ℝ := √(√(2 * π) / laplaceLowerConst)
theorem wDevConst_def : wDevConst = √(√(2 * π) / laplaceLowerConst) := by rfl
/-- The constant `wDevConst` is strictly positive. -/
theorem wDevConst_pos : 0 < wDevConst :=
  sqrt_pos.mpr (div_pos (sqrt_pos.mpr (by positivity)) laplaceLowerConst_pos)

/-- $L^1$ concentration of message fidelity around the mode `ρ` for `4 ≤ d` and `ρ ∈ [0, 1)`. -/
theorem fidelity_abs_sub_rho_le {d : ℕ} (hd : 4 ≤ d) {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) :
    ∫ w, |w - ρ| ∂fidelityMeasure d (kappaOfRho d ρ) ≤
      wDevConst / √(((d : ℝ) - 3) * (1 - ρ ^ 2)) := by
  let κ := kappaOfRho d ρ; let dStar : ℝ := (d : ℝ) - 3; let C := fidelityNormConst d κ
  have hd_pos : 0 < dStar := by
    dsimp only [dStar]; linarith [show (4 : ℝ) ≤ d by exact_mod_cast hd]
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hκ : 0 ≤ κ := kappaOfRho_nonneg (by omega) hρ
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d) hκ
  obtain ⟨_, hpdf_mem⟩ := fidelityPDF_eq_normConst_mul (by omega : 2 ≤ d) hκ
  have hlap_lo := (fidelity_laplace_bounds hd hρ).1
  rw [← inv_fidelityNormConst_eq_laplace ρ] at hlap_lo
  set u : ℝ := 1 - ρ ^ 2 with hu_def
  let Eρ : ℝ := dStar * ρ ^ 2 / u + (dStar / 2) * log u
  have hC_le : C ≤ √dStar / (laplaceLowerConst * u) * exp (-Eρ) := by
    have hinv := inv_anti₀ (mul_pos (div_pos (mul_pos laplaceLowerConst_pos h1ρ)
      (sqrt_pos.mpr hd_pos)) (exp_pos Eρ)) hlap_lo
    rw [inv_inv] at hinv; refine hinv.trans_eq ?_; rw [exp_neg]
    field_simp [laplaceLowerConst_pos.ne', h1ρ.ne', (sqrt_pos.mpr hd_pos).ne', (exp_pos Eρ).ne']
  have hpt_all (w : ℝ) : (w - ρ) ^ 2 * fidelityPDF d κ w ≤
      C * exp Eρ * ((w - ρ) ^ 2 * exp (-(dStar / 2) * (w - ρ) ^ 2)) := by
    by_cases hw : w ∈ Ioo (-1 : ℝ) 1
    · rw [hpdf_mem w hw, rpow_def_of_pos (by nlinarith [hw.1, hw.2] : 0 < 1 - w ^ 2)]
      have hexp : exp (κ * w) * exp (log (1 - w ^ 2) * (dStar / 2)) ≤
          exp Eρ * exp (-(dStar / 2) * (w - ρ) ^ 2) := by
        rw [← exp_add, show κ * w + log (1 - w ^ 2) * (dStar / 2) =
          dStar * ρ * w / (1 - ρ ^ 2) + (dStar / 2) * log (1 - w ^ 2) by
          dsimp only [κ, dStar]; rw [kappaOfRho_apply]; ring]
        simpa only [Eρ, hu_def] using exp_laplace_le_gauss hd_pos.le hρ hw
      convert mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ C * (w - ρ) ^ 2) using 1 <;> ring
    · rw [fidelityPDF_of_notMem_Ioo hw, mul_zero]; positivity
  have hgauss_int : Integrable (fun w ↦ C * exp Eρ *
      ((w - ρ) ^ 2 * exp (-(dStar / 2) * (w - ρ) ^ 2))) volume := by
    have h0 : Integrable (fun z : ℝ ↦ z ^ 2 * exp (-(dStar / 2) * z ^ 2)) volume := by
      simpa using integrable_rpow_mul_exp_neg_mul_sq (b := dStar / 2) (by positivity)
        (s := 2) (by norm_num)
    exact (h0.comp_sub_right ρ).const_mul _
  have hlhs_int : Integrable (fun w ↦ (w - ρ) ^ 2 * fidelityPDF d κ w) volume :=
    hgauss_int.mono' (((measurable_id.sub measurable_const).pow_const 2).mul
      (measurable_fidelityPDF d κ)).aestronglyMeasurable (.of_forall fun w ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (fidelityPDF_nonneg d κ w))]
      exact hpt_all w)
  refine integral_abs_le_of_integral_sq_le (integrable_fidelity (by omega) hκ (by fun_prop))
    (integrable_fidelity (by omega) hκ (by fun_prop))
    (div_pos wDevConst_pos (sqrt_pos.mpr (mul_pos hd_pos h1ρ))) ?_
  calc ∫ w, (w - ρ) ^ 2 ∂fidelityMeasure d κ
      ≤ ∫ w : ℝ, C * exp Eρ * ((w - ρ) ^ 2 * exp (-(dStar / 2) * (w - ρ) ^ 2)) := by
        rw [integral_fidelityMeasure]; exact integral_mono hlhs_int hgauss_int hpt_all
    _ = C * (exp Eρ * (√(2 * π / dStar) / dStar)) := by
        rw [integral_const_mul,
          integral_sub_right_eq_self (fun z : ℝ ↦ z ^ 2 * exp (-(dStar / 2) * z ^ 2)) ρ,
          integral_sq_mul_gaussian (by positivity : 0 < dStar / 2),
          show π / (dStar / 2) = 2 * π / dStar by field_simp [hd_pos.ne'],
          show 2 * (dStar / 2) = dStar by ring, mul_assoc]
    _ ≤ (√dStar / (laplaceLowerConst * u) * exp (-Eρ)) *
          (exp Eρ * (√(2 * π / dStar) / dStar)) :=
        mul_le_mul_of_nonneg_right hC_le (by positivity)
    _ = (wDevConst / √(dStar * u)) ^ 2 := by
        rw [wDevConst_def, div_pow, sq_sqrt (div_nonneg (sqrt_nonneg _) laplaceLowerConst_pos.le),
          sq_sqrt (mul_pos hd_pos h1ρ).le, sqrt_div (by positivity), exp_neg]
        field_simp [laplaceLowerConst_pos.ne', h1ρ.ne', hd_pos.ne',
          (sqrt_pos.mpr hd_pos).ne', (exp_pos Eρ).ne']

/-! ### Communication KL approximation and qualitative KL properties -/

/-- Universal positive constant bounding the communication KL approximation residual. -/
def klApproxConst : ℝ := log (√(2 * π) / laplaceLowerConst) + 1 / 2 + wDevConst
theorem klApproxConst_def :
    klApproxConst = log (√(2 * π) / laplaceLowerConst) + 1 / 2 + wDevConst := by rfl
private lemma log_sqrt_two_pi_div_laplaceLowerConst_pos :
    0 < log (√(2 * π) / laplaceLowerConst) := by
  refine log_pos ((one_lt_div laplaceLowerConst_pos).mpr ?_)
  have h1 : laplaceLowerConst < 1 := by
    rw [laplaceLowerConst_def, div_lt_one (by positivity)]; linarith [add_one_le_exp (1 : ℝ)]
  have hs1 : 1 < √(2 * π) := by
    rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one (by linarith [two_le_pi])
  linarith [hs1]
/-- The constant `klApproxConst` is strictly positive. -/
theorem klApproxConst_pos : 0 < klApproxConst := by
  rw [klApproxConst_def]; linarith [log_sqrt_two_pi_div_laplaceLowerConst_pos, wDevConst_pos]

/-- High-dimensional communication KL divergence approximation for `4 ≤ d` and `ρ ∈ [0, 1)`. -/
theorem expectedCommKL_approx {d : ℕ} (hd : 4 ≤ d) {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) :
    |expectedCommKL d (kappaOfRho d ρ) - ((d : ℝ) - 2) / 2 * log (1 / (1 - ρ ^ 2))| ≤
      klApproxConst * √((d : ℝ) / (1 - ρ ^ 2) ^ 3) := by
  let κ := kappaOfRho d ρ; let C₀ := fidelityNormConst d 0; let Cκ := fidelityNormConst d κ
  let p := fidelityMeasure d κ
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 3 := by linarith [show (4 : ℝ) ≤ d by exact_mod_cast hd]
  have hd_pos : (0 : ℝ) < (d : ℝ) - 3 := by linarith
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have h1ρ_le : 1 - ρ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ρ]
  have hκ : 0 ≤ κ := kappaOfRho_nonneg (by omega) hρ
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d) hκ
  rw [expectedCommKL_eq (by omega : 2 ≤ d) hκ,
    vmfNormalizer_zero_div_eq_fidelityNormConst_div (by omega : 2 ≤ d) κ,
    ← integral_fidelityMeasure (fun w ↦ w)]
  obtain ⟨hC0_pos, _⟩ := fidelityPDF_eq_normConst_mul (by omega : 2 ≤ d) (κ := 0) le_rfl
  obtain ⟨hCκ_pos, _⟩ := fidelityPDF_eq_normConst_mul (by omega : 2 ≤ d) hκ
  have hK₁_pos : 0 < laplaceLowerConst := laplaceLowerConst_pos
  obtain ⟨hlapρ_lo, hlapρ_hi⟩ := laplace_integral_bounds hd1 hρ
  obtain ⟨hlap0_lo, hlap0_hi⟩ := laplace_integral_bounds hd1 (ρ := (0 : ℝ)) ⟨le_rfl, zero_lt_one⟩
  rw [← inv_fidelityNormConst_eq_laplace ρ] at hlapρ_lo hlapρ_hi
  rw [← inv_fidelityNormConst_eq_laplace 0, show kappaOfRho d 0 = 0 by simp] at hlap0_lo hlap0_hi
  simp only [mul_zero, zero_pow two_ne_zero, sub_zero, div_one, log_one,
    add_zero, exp_zero, mul_one] at hlap0_lo hlap0_hi
  set u : ℝ := 1 - ρ ^ 2 with hu_def
  set Eρ : ℝ := ((d : ℝ) - 3) * ρ ^ 2 / u + (((d : ℝ) - 3) / 2) * log u
  let K₀ : ℝ := log (√(2 * π) / laplaceLowerConst)
  have hrat_eq : C₀ / Cκ = Cκ⁻¹ / C₀⁻¹ := by field_simp [hC0_pos.ne', hCκ_pos.ne']
  have hrat_hi : C₀ / Cκ ≤ (√(2 * π) / laplaceLowerConst) * exp Eρ := by
    rw [hrat_eq]
    refine ((div_le_div_of_nonneg_right hlapρ_hi (inv_pos.mpr hC0_pos).le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hlap0_lo)).trans_eq ?_
    rw [sqrt_div (by positivity)]; field_simp [hK₁_pos.ne', (sqrt_pos.mpr hd_pos).ne']
  have hrat_lo : (laplaceLowerConst / √(2 * π)) * u * exp Eρ ≤ C₀ / Cκ := by
    rw [hrat_eq]
    refine ((div_le_div_of_nonneg_left (by positivity) (by positivity) hlap0_hi).trans
      (div_le_div_of_nonneg_right hlapρ_lo (by positivity))).trans_eq' ?_
    rw [sqrt_div (by positivity)]
    field_simp [(sqrt_pos.mpr hd_pos).ne', (sqrt_pos.mpr (by positivity : 0 < 2 * π)).ne']
  have hl_hi : log (C₀ / Cκ) ≤ K₀ + Eρ := by
    have h1 := log_le_log (div_pos hC0_pos hCκ_pos) hrat_hi
    rwa [log_mul (by positivity) (exp_pos Eρ).ne', log_exp] at h1
  have hl_lo : -K₀ + log u + Eρ ≤ log (C₀ / Cκ) := by
    have h1 := log_le_log (by positivity) hrat_lo
    rw [log_mul (by positivity) (exp_pos Eρ).ne', log_mul (by positivity) h1ρ.ne', log_exp,
      log_div hK₁_pos.ne' (by positivity)] at h1
    linarith [show K₀ = log (sqrt (2 * π)) - log laplaceLowerConst from
      log_div (by positivity) hK₁_pos.ne']
  change |κ * (∫ w, w ∂p) - log (C₀ / Cκ) - ((d : ℝ) - 2) / 2 * log (1 / u)| ≤ _
  rw [show κ * (∫ w, w ∂p) - log (C₀ / Cκ) - ((d : ℝ) - 2) / 2 * log (1 / u) =
      κ * ((∫ w, w ∂p) - ρ) + (Eρ - log (C₀ / Cκ) + (1 / 2 : ℝ) * log u) by
    have hκρ : κ * ρ = ((d : ℝ) - 3) * ρ ^ 2 / u := by
      dsimp only [κ]; rw [kappaOfRho_apply, ← hu_def]; ring
    rw [one_div, log_inv]; dsimp only [Eρ]; linarith]
  let S : ℝ := √((d : ℝ) / u ^ 3)
  have h1_le_S : 1 ≤ S := one_le_sqrt.mpr ((one_le_div (pow_pos h1ρ 3)).mpr
    ((pow_le_one₀ h1ρ.le h1ρ_le).trans (by exact_mod_cast (by omega : 1 ≤ d))))
  have hlog_le_S : |(1 / 2 : ℝ) * log u| ≤ (1 / 2 : ℝ) * S := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_nonpos (log_nonpos h1ρ.le h1ρ_le)]
    refine mul_le_mul_of_nonneg_left ((show -log u ≤ 1 / u by
      rw [← log_inv]; exact (log_le_sub_one_of_pos (inv_pos.mpr h1ρ)).trans
        (by rw [one_div]; linarith)).trans ?_) (by positivity)
    rw [← sqrt_sq (by positivity : 0 ≤ 1 / u)]; refine sqrt_le_sqrt ?_
    rw [div_pow, one_pow, div_le_div_iff₀ (pow_pos h1ρ 2) (pow_pos h1ρ 3)]
    nlinarith [sq_nonneg u, show u ^ 3 = u ^ 2 * u by ring]
  have hbr2 : |Eρ - log (C₀ / Cκ) + (1 / 2 : ℝ) * log u| ≤ (K₀ + 1 / 2) * S := by
    have := abs_le.mp hlog_le_S; have := log_sqrt_two_pi_div_laplaceLowerConst_pos
    rw [abs_le]; refine ⟨?_, ?_⟩ <;> nlinarith
  have hbr1 : |κ * ((∫ w, w ∂p) - ρ)| ≤ wDevConst * S := by
    have hint_w := integrable_fidelity (by omega : 2 ≤ d) hκ continuous_id'
    rw [show (∫ w, w ∂p) - ρ = ∫ w, (w - ρ) ∂p by
      rw [integral_sub hint_w (integrable_const ρ), integral_const, probReal_univ, one_smul],
      abs_mul, abs_of_nonneg hκ]
    calc κ * |∫ w, (w - ρ) ∂p| ≤ κ * (wDevConst / √(((d : ℝ) - 3) * u)) :=
          mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
            (by rw [hu_def]; exact fidelity_abs_sub_rho_le hd hρ)) hκ
      _ = wDevConst * (ρ * (√((d : ℝ) - 3) / √(u ^ 3))) := by
          dsimp only [κ]; rw [kappaOfRho_apply, ← hu_def, sqrt_mul hd_pos.le,
            show u ^ 3 = u ^ 2 * u by ring, sqrt_mul (sq_nonneg _), sqrt_sq h1ρ.le]
          field_simp [h1ρ.ne', (sqrt_pos.mpr h1ρ).ne', (sqrt_pos.mpr hd_pos).ne']
          rw [sq_sqrt hd_pos.le]; ring
      _ ≤ wDevConst * S := mul_le_mul_of_nonneg_left (by
          dsimp only [S]; rw [sqrt_div (Nat.cast_nonneg d)]
          exact (mul_le_of_le_one_left (by positivity) hρ.2.le).trans
            (div_le_div_of_nonneg_right (sqrt_le_sqrt (by linarith)) (by positivity)))
          wDevConst_pos.le
  exact (abs_add_le _ _).trans ((add_le_add hbr1 hbr2).trans_eq (by rw [klApproxConst_def]; ring))

private abbrev zRatio (d : ℕ) (κ : ℝ) : ℝ := vmfNormalizer d 0 / vmfNormalizer d κ
private lemma zRatio_pos {d : ℕ} (hd : 2 ≤ d) (κ : ℝ) : 0 < zRatio d κ :=
  div_pos (vmfNormalizer_pos (by omega) 0) (vmfNormalizer_pos (by omega) κ)
private lemma fidelityPDF_eq_exp_div_mul_zero {d : ℕ} (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) (w : ℝ) :
    fidelityPDF d κ w = exp (κ * w) / zRatio d κ * fidelityPDF d 0 w := by
  by_cases hw : w ∈ Ioo (-1 : ℝ) 1
  · obtain ⟨hC0, hm0⟩ := fidelityPDF_eq_normConst_mul hd (κ := 0) le_rfl
    obtain ⟨hCκ, hmκ⟩ := fidelityPDF_eq_normConst_mul hd hκ
    rw [zRatio, vmfNormalizer_zero_div_eq_fidelityNormConst_div hd κ, hmκ w hw, hm0 w hw]
    simp only [zero_mul, exp_zero, mul_one]; field_simp [hC0.ne', hCκ.ne']
  · simp [fidelityPDF_of_notMem_Ioo hw]
private lemma integral_exp_sub_log_div_eq_one {d : ℕ} (hd : 2 ≤ d) {κ₁ κ₂ : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) :
    ∫ w, exp ((κ₁ - κ₂) * w - (log (zRatio d κ₁) - log (zRatio d κ₂)))
      ∂fidelityMeasure d κ₂ = 1 := by
  have hZ₁ := zRatio_pos hd κ₁; have hZ₂ := zRatio_pos hd κ₂; rw [integral_fidelityMeasure]
  refine (integral_congr_ae (.of_forall fun w ↦ ?_)).trans (integral_fidelityPDF_eq_one hd hκ₁)
  rw [fidelityPDF_eq_exp_div_mul_zero hd hκ₂ w, fidelityPDF_eq_exp_div_mul_zero hd hκ₁ w,
    sub_eq_add_neg, exp_add, neg_sub, ← log_div hZ₂.ne' hZ₁.ne', exp_log (div_pos hZ₂ hZ₁)]
  have hexp : exp ((κ₁ - κ₂) * w) * exp (κ₂ * w) = exp (κ₁ * w) := by
    rw [← exp_add]; congr 1; ring
  have h0 := (vmfNormalizer_pos (by omega : 1 ≤ d) 0).ne'
  have h1 := (vmfNormalizer_pos (by omega : 1 ≤ d) κ₁).ne'
  have h2 := (vmfNormalizer_pos (by omega : 1 ≤ d) κ₂).ne'
  calc exp ((κ₁ - κ₂) * w) * (zRatio d κ₂ / zRatio d κ₁) *
        (exp (κ₂ * w) / zRatio d κ₂ * fidelityPDF d 0 w)
      = (exp ((κ₁ - κ₂) * w) * exp (κ₂ * w)) *
          ((zRatio d κ₂ / zRatio d κ₁) / zRatio d κ₂ * fidelityPDF d 0 w) := by ring
    _ = exp (κ₁ * w) / zRatio d κ₁ * fidelityPDF d 0 w := by
        rw [hexp]; dsimp only [zRatio]; field_simp [h0, h1, h2]
private lemma sub_mul_fidelity_mean_le_log_div {d : ℕ} (hd : 2 ≤ d) {κ₁ κ₂ : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) :
    (κ₁ - κ₂) * (∫ w, w ∂fidelityMeasure d κ₂) ≤ log (zRatio d κ₁) - log (zRatio d κ₂) := by
  have := isProbabilityMeasure_fidelityMeasure hd hκ₂
  let c₀ : ℝ := log (zRatio d κ₁) - log (zRatio d κ₂)
  have hint_w := integrable_fidelity hd hκ₂ continuous_id'
  have hle : ∫ w, (1 + ((κ₁ - κ₂) * w - c₀)) ∂fidelityMeasure d κ₂ ≤
      ∫ w, exp ((κ₁ - κ₂) * w - c₀) ∂fidelityMeasure d κ₂ :=
    integral_mono (integrable_fidelity hd hκ₂ (by fun_prop))
      (integrable_fidelity hd hκ₂ (by fun_prop)) fun w ↦ by
        simpa [add_comm] using add_one_le_exp ((κ₁ - κ₂) * w - c₀)
  rw [integral_add (integrable_const 1) (integrable_fidelity hd hκ₂ (by fun_prop)),
    integral_sub (hint_w.const_mul (κ₁ - κ₂)) (integrable_const c₀), integral_const_mul,
    integral_const, integral_const, probReal_univ, one_smul, one_smul,
    integral_exp_sub_log_div_eq_one hd hκ₁ hκ₂] at hle
  linarith

/-- Expected communication KL divergence is monotone nondecreasing on `[0, ∞)` for `2 ≤ d`. -/
theorem monotoneOn_expectedCommKL {d : ℕ} (hd : 2 ≤ d) :
    MonotoneOn (expectedCommKL d) (Ici 0) := by
  intro κ₁ hκ₁ κ₂ hκ₂ hle; simp only [mem_Ici] at hκ₁ hκ₂
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · rw [expectedCommKL_eq hd hκ₁, expectedCommKL_eq hd hκ₂,
      ← integral_fidelityMeasure (fun w ↦ w), ← integral_fidelityMeasure (fun w ↦ w)]
    have h12 := sub_mul_fidelity_mean_le_log_div hd hκ₁ hκ₂
    have h21 := sub_mul_fidelity_mean_le_log_div hd hκ₂ hκ₁
    have hμ_le : ∫ w, w ∂fidelityMeasure d κ₁ ≤ ∫ w, w ∂fidelityMeasure d κ₂ := by
      nlinarith [sub_pos.mpr hlt]
    dsimp only [zRatio] at h12 h21; nlinarith

private lemma fidelityMeasure_zero_Icc_pos {d : ℕ} (hd : 2 ≤ d) {a b : ℝ}
    (ha : -1 < a) (hab : a < b) (hb : b < 1) : 0 < (fidelityMeasure d 0).real (Icc a b) := by
  have := isProbabilityMeasure_fidelityMeasure hd (κ := 0) le_rfl
  have hd' : 2 ≤ Module.finrank ℝ (FeatureSpace d) := by rw [finrank_featureSpace]; exact hd
  let m := canonicalPole (by omega : 1 ≤ d)
  have hmap : (TauCeti.Probability.vonMisesFisherMeasure m 0).map
      (fun y : FeatureSphere d ↦ ⟪(m : FeatureSpace d), (y : FeatureSpace d)⟫) =
      fidelityMeasure d 0 := by
    rw [← posteriorMeasure_def, show (fun y : FeatureSphere d ↦
        ⟪(m : FeatureSpace d), (y : FeatureSpace d)⟫) = msgFidelity m from
      funext fun y ↦ (msgFidelity_eq_inner m y).symm]
    exact map_msgFidelity_posteriorMeasure hd m 0
  have hlt : cdf (fidelityMeasure d 0) a < cdf (fidelityMeasure d 0) b := by
    rw [← hmap]
    exact TauCeti.Probability.strictMonoOn_cdf_map_inner_vonMisesFisherMeasure hd' m le_rfl
      ⟨ha.le, (hab.trans hb).le⟩ ⟨(ha.trans hab).le, hb.le⟩ hab
  rw [cdf_eq_real, cdf_eq_real] at hlt
  have hsub : Iic b ⊆ Iic a ∪ Icc a b := fun x (hx : x ≤ b) ↦
    le_or_gt x a |>.imp id fun h ↦ ⟨h.le, hx⟩
  linarith [(measureReal_mono hsub).trans
    (measureReal_union_le (μ := fidelityMeasure d 0) (Iic a) (Icc a b))]

/-- Expected communication KL divergence satisfies a positive quadratic lower bound on `[0, 1]`
and a uniform positive lower bound on `[1, ∞)` for `2 ≤ d`. -/
theorem exists_expectedCommKL_lower_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ c > 0, (∀ κ ∈ Icc (0 : ℝ) 1, c * κ ^ 2 ≤ expectedCommKL d κ) ∧
      (∀ κ : ℝ, 1 ≤ κ → c ≤ expectedCommKL d κ) := by
  let p₀ := fidelityMeasure d 0; have := isProbabilityMeasure_fidelityMeasure hd (κ := 0) le_rfl
  have hneg (g : ℝ → ℝ) : ∫ w, g (-w) ∂p₀ = ∫ w, g w ∂p₀ := by
    rw [integral_fidelityMeasure, integral_fidelityMeasure,
      ← MeasureTheory.integral_neg_eq_self (fun w ↦ g w * fidelityPDF d 0 w)]
    refine integral_congr_ae (.of_forall fun w ↦ ?_); dsimp only; congr 1
    by_cases hw : w ∈ Ioo (-1 : ℝ) 1
    · obtain ⟨_, hm0⟩ := fidelityPDF_eq_normConst_mul hd (κ := 0) le_rfl
      rw [hm0 w hw, hm0 (-w) ⟨by linarith [hw.2], by linarith [hw.1]⟩]; ring_nf
    · rw [fidelityPDF_of_notMem_Ioo hw,
        fidelityPDF_of_notMem_Ioo (fun h ↦ hw ⟨by linarith [h.2], by linarith [h.1]⟩)]
  have hmean0 : ∫ w, w ∂p₀ = 0 := by
    have h := hneg id; dsimp only [id_eq] at h; rw [integral_neg] at h; linarith
  have hsub0 : HasSubgaussianMGF (fun w : ℝ ↦ w) 1 p₀ :=
    hasSubgaussianMGF_of_abs_le_one_of_integral_eq_zero measurable_id.aemeasurable
      (by filter_upwards [ae_mem_Ioo_fidelityMeasure 0] with w hw using le_of_lt (abs_lt.mpr hw))
      hmean0
  have hlogZ_le (t : ℝ) : log (zRatio d t) ≤ t ^ 2 / 2 := by
    refine (log_le_log (zRatio_pos hd t) ?_).trans_eq (log_exp _)
    rw [zRatio, vmfNormalizer_zero_div_eq_integral_fidelityPDF_zero hd t,
      ← integral_fidelityMeasure]; simpa [mgf] using hsub0.mgf_le t
  let σ₂ : ℝ := ∫ w, w ^ 2 ∂p₀; have hsq0 := integrable_fidelity hd le_rfl (continuous_pow 2)
  have hσ₂_pos : 0 < σ₂ := lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 1 / 16)
    (fidelityMeasure_zero_Icc_pos hd (by norm_num) (by norm_num) (by norm_num)))
    ((by rw [setIntegral_const, smul_eq_mul, mul_comm] :
      (1 / 16 : ℝ) * p₀.real (Icc (1 / 4) (3 / 4)) =
        ∫ _w in Icc (1 / 4) (3 / 4), (1 / 16 : ℝ) ∂p₀).trans_le
      ((setIntegral_mono_on (integrableOn_const (by simp)) hsq0.integrableOn
        measurableSet_Icc fun w hw ↦ by nlinarith [hw.1]).trans
        (setIntegral_le_integral hsq0 (.of_forall fun _ ↦ sq_nonneg _))))
  let c : ℝ := (σ₂ / (2 * exp 1)) ^ 2 / 2
  have hquad (κ : ℝ) (hκ : κ ∈ Icc (0 : ℝ) 1) : c * κ ^ 2 ≤ expectedCommKL d κ := by
    let Z := zRatio d κ; have hZ_pos : 0 < Z := zRatio_pos hd κ
    have hZ_le : Z ≤ exp 1 := by
      rw [← exp_log hZ_pos]; exact exp_le_exp.mpr ((hlogZ_le κ).trans (by nlinarith [hκ.1, hκ.2]))
    let μ : ℝ := ∫ w, w ∂fidelityMeasure d κ
    have hZμ : Z * μ = ∫ w, w * exp (κ * w) ∂p₀ := by
      dsimp only [μ, p₀]; rw [integral_fidelityMeasure, integral_fidelityMeasure]
      have hc (w : ℝ) : w * fidelityPDF d κ w = Z⁻¹ * (w * exp (κ * w) * fidelityPDF d 0 w) := by
        rw [fidelityPDF_eq_exp_div_mul_zero hd hκ.1 w]; dsimp only [Z]; ring
      rw [integral_congr_ae (.of_forall hc), integral_const_mul, mul_inv_cancel_left₀ hZ_pos.ne']
    have hZμ_neg : ∫ w, w * exp (-(κ * w)) ∂p₀ = -(Z * μ) := by
      have h1 := hneg (fun w ↦ w * exp (κ * w))
      simp_rw [mul_neg, neg_mul, integral_neg] at h1; linarith
    have h2Zμ : κ * σ₂ ≤ 2 * (Z * μ) := by
      have hi1 := integrable_fidelity hd le_rfl (by fun_prop : Continuous fun w ↦ w * exp (κ * w))
      have hi2 :=
        integrable_fidelity hd le_rfl (by fun_prop : Continuous fun w ↦ w * exp (-(κ * w)))
      have hm : ∫ w, (κ * w ^ 2) ∂p₀ ≤ ∫ w, (w * exp (κ * w) - w * exp (-(κ * w))) ∂p₀ :=
        integral_mono (hsq0.const_mul κ) (hi1.sub hi2) fun w ↦ by
          dsimp only [Pi.sub_apply]
          rcases le_total 0 w with hw | hw
          · nlinarith [add_one_le_exp (κ * w),
              show exp (-(κ * w)) ≤ 1 from exp_le_one_iff.mpr (by nlinarith [hκ.1])]
          · nlinarith [add_one_le_exp (-(κ * w)),
              show exp (κ * w) ≤ 1 from exp_le_one_iff.mpr (by nlinarith [hκ.1])]
      rw [integral_const_mul, integral_sub hi1 hi2, ← hZμ, hZμ_neg] at hm; dsimp only [σ₂]; linarith
    have hμ_nn : 0 ≤ μ :=
      nonneg_of_mul_nonneg_right (by linarith [mul_nonneg hκ.1 hσ₂_pos.le]) hZ_pos
    have hμ_lo : (σ₂ / (2 * exp 1)) * κ ≤ μ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right hZ_le hμ_nn]
    have hdv := (sub_mul_fidelity_mean_le_log_div hd hμ_nn hκ.1).trans
      (sub_le_sub_right (hlogZ_le μ) _)
    rw [expectedCommKL_eq hd hκ.1, ← integral_fidelityMeasure (fun w ↦ w)]
    have hsq_le :=
      pow_le_pow_left₀ (mul_nonneg (div_nonneg hσ₂_pos.le (by positivity)) hκ.1) hμ_lo 2
    dsimp only [c, μ, Z, zRatio] at *; linarith
  refine ⟨c, by positivity, hquad, fun κ hκ1 ↦ ?_⟩
  exact (show c = c * 1 ^ 2 by ring).trans_le ((hquad 1 ⟨zero_le_one, le_rfl⟩).trans
    (monotoneOn_expectedCommKL hd zero_le_one (zero_le_one.trans hκ1) hκ1))

/-- As precision `κ → ∞`, `∫ w ∂fidelityMeasure d κ` converges to `1` for `2 ≤ d`. -/
theorem tendsto_fidelity_mean_one {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun κ ↦ ∫ w, w ∂fidelityMeasure d κ) atTop (nhds 1) := by
  let p₀ := fidelityMeasure d 0; have := isProbabilityMeasure_fidelityMeasure hd (κ := 0) le_rfl
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := min (1 / 4) (ε / 3); have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  let S : Set ℝ := Icc (1 - δ) (1 - δ / 2); let m_δ : ℝ := p₀.real S
  have hm_pos : 0 < m_δ := fidelityMeasure_zero_Icc_pos hd (by linarith) (by linarith) (by linarith)
  refine ⟨max 1 (|log m_δ| / δ + 1), fun κ hκ_max ↦ ?_⟩
  have hκ_pos : 0 < κ := zero_lt_one.trans_le ((le_max_left _ _).trans hκ_max)
  have hlog_gt : -δ * κ < log m_δ := by
    have hlt : |log m_δ| / δ < κ := by linarith [(le_max_right 1 _).trans hκ_max]
    linarith [(abs_lt.mp ((div_lt_iff₀ hδ_pos).mp hlt)).1]
  have hexp_int := integrable_fidelity hd le_rfl (by fun_prop : Continuous fun w ↦ exp (κ * w))
  have hZ_lo : m_δ * exp (κ * (1 - δ)) ≤ zRatio d κ := by
    rw [zRatio, vmfNormalizer_zero_div_eq_integral_fidelityPDF_zero hd κ,
      ← integral_fidelityMeasure]
    exact (by rw [setIntegral_const, smul_eq_mul] :
      m_δ * exp (κ * (1 - δ)) = ∫ _w in S, exp (κ * (1 - δ)) ∂p₀).trans_le
      ((setIntegral_mono_on (integrableOn_const (by simp)) hexp_int.integrableOn
        measurableSet_Icc fun w hw ↦ exp_le_exp.mpr (by nlinarith [hw.1])).trans
        (setIntegral_le_integral hexp_int (.of_forall fun _ ↦ (exp_pos _).le)))
  have hlogZ : log m_δ + κ * (1 - δ) ≤ log (zRatio d κ) := by
    have h1 := log_le_log (by positivity) hZ_lo
    rwa [log_mul hm_pos.ne' (exp_pos _).ne', log_exp] at h1
  have hkl0 := sub_mul_fidelity_mean_le_log_div hd le_rfl hκ_pos.le
  rw [zRatio, div_self (vmfNormalizer_pos (by omega) 0).ne', log_one, zero_sub, zero_sub] at hkl0
  have hmean_gt : 1 - 2 * δ < ∫ w, w ∂fidelityMeasure d κ := by
    nlinarith [show κ * (1 - 2 * δ) < κ * ∫ w, w ∂fidelityMeasure d κ by linarith]
  rw [Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr ((le_abs_self _).trans (abs_fidelity_mean_le_one hd hκ_pos.le)))]
  linarith [min_le_right (1 / 4) (ε / 3)]

/-- Expected communication KL divergence diverges to `+∞` as `κ → ∞` for `2 ≤ d`. -/
theorem tendsto_expectedCommKL_atTop {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (expectedCommKL d) atTop atTop := by
  let p₀ := fidelityMeasure d 0; have := isProbabilityMeasure_fidelityMeasure hd (κ := 0) le_rfl
  rw [tendsto_atTop]; intro M; let M₀ : ℝ := max M 0
  have hdct : Tendsto (fun n : ℕ ↦ ∫ w, exp (-((n + 1 : ℝ) * (1 - w))) ∂p₀) atTop (nhds 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (μ := p₀)
      (F := fun n w ↦ exp (-((n + 1 : ℝ) * (1 - w)))) (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
      (fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop)) (integrable_const 1)
      (fun _ ↦ by filter_upwards [ae_mem_Ioo_fidelityMeasure 0] with w hw
                  rw [Real.norm_of_nonneg (exp_pos _).le]
                  exact exp_le_one_iff.mpr (by nlinarith [hw.2]))
      (by filter_upwards [ae_mem_Ioo_fidelityMeasure 0] with w hw
          exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
            (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
              (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const (sub_pos.mpr hw.2))))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdct (exp (-(M₀ + 1))) (exp_pos _)
  let B : ℝ := (N + 1 : ℝ); have hB_pos : 0 < B := by positivity
  have hZB_pos : 0 < zRatio d B := zRatio_pos hd B
  have hZB_mul : zRatio d B * exp (-B) < exp (-(M₀ + 1)) := by
    have h0 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ (exp_pos _).le)] at h0
    refine lt_of_eq_of_lt ?_ h0; dsimp only [B, p₀]
    rw [zRatio, vmfNormalizer_zero_div_eq_integral_fidelityPDF_zero hd (N + 1 : ℝ),
      ← integral_fidelityMeasure, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun w ↦ by dsimp only; rw [← exp_add]; congr 1; ring)
  have hB_log : M₀ + 1 < B - log (zRatio d B) := by
    have hlog := log_lt_log (mul_pos hZB_pos (exp_pos _)) hZB_mul
    rw [log_mul hZB_pos.ne' (exp_pos _).ne', log_exp, log_exp] at hlog; linarith
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (tendsto_fidelity_mean_one hd) (1 / B) (by positivity)
  refine eventually_atTop.mpr ⟨max 0 K, fun κ hκ_max ↦ ?_⟩
  have hκ : 0 ≤ κ := (le_max_left 0 K).trans hκ_max
  have hk_dist := hK κ ((le_max_right 0 K).trans hκ_max); rw [Real.dist_eq] at hk_dist
  have hB_mu : B - 1 < B * ∫ w, w ∂fidelityMeasure d κ := by
    have := mul_lt_mul_of_pos_left (by linarith [(abs_lt.mp hk_dist).1] :
      1 - 1 / B < ∫ w, w ∂fidelityMeasure d κ) hB_pos
    field_simp [hB_pos.ne'] at this; linarith
  rw [expectedCommKL_eq hd hκ, ← integral_fidelityMeasure (fun w ↦ w)]
  have hsub := sub_mul_fidelity_mean_le_log_div hd hB_pos.le hκ
  dsimp only [zRatio] at hsub hB_log; linarith [le_max_left M 0]

/-! ### Dimension-free concentration of orthogonal maxima -/

/-- Product measure of $n$ independent coordinates distributed as `fidelityMeasure (d - 1) 0`. -/
def orthTupleMeasure (d n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ fidelityMeasure (d - 1) 0)
theorem orthTupleMeasure_def :
    orthTupleMeasure =
      fun (d n : ℕ) ↦ Measure.pi (fun _ : Fin n ↦ fidelityMeasure (d - 1) 0) := by rfl
/-- For `3 ≤ d`, `orthTupleMeasure d n` is a probability measure on `Fin n → ℝ`. -/
theorem isProbabilityMeasure_orthTupleMeasure {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    IsProbabilityMeasure (orthTupleMeasure d n) := by
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d - 1) (κ := 0) le_rfl
  rw [orthTupleMeasure]; infer_instance

/-- Maximum coordinate $\max_{i \in [n]} x_i$ of an $n$-tuple (returning `0` when `n = 0`). -/
def orthMax (n : ℕ) (xs : Fin n → ℝ) : ℝ :=
  if hn : 0 < n then Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) xs else 0
theorem orthMax_def : orthMax = fun (n : ℕ) (xs : Fin n → ℝ) ↦
    if hn : 0 < n then Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) xs else 0 := by
  rfl
/-- For `0 < n`, `orthMax n xs` equals `Finset.univ.sup'` over coordinates. -/
theorem orthMax_of_pos {n : ℕ} (hn : 0 < n) (xs : Fin n → ℝ) :
    orthMax n xs = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) xs := by
  simp [orthMax, hn]
@[simp] theorem orthMax_zero (xs : Fin 0 → ℝ) : orthMax 0 xs = 0 := by simp [orthMax]
/-- If every coordinate of `xs` lies in `[-1, 1]`, then `|orthMax n xs| ≤ 1`. -/
theorem abs_orthMax_le_one {n : ℕ} {xs : Fin n → ℝ} (hxs : ∀ i, |xs i| ≤ 1) :
    |orthMax n xs| ≤ 1 := by
  by_cases hn : 0 < n
  · rw [orthMax_of_pos hn, abs_le]
    exact ⟨(abs_le.mp (hxs ⟨0, hn⟩)).1.trans (Finset.le_sup' xs (Finset.mem_univ ⟨0, hn⟩)),
      Finset.sup'_le _ _ fun i _ ↦ (abs_le.mp (hxs i)).2⟩
  · simp [orthMax, hn]
/-- Coordinate maximum `orthMax n` is Borel measurable on `Fin n → ℝ`. -/
@[fun_prop] theorem measurable_orthMax (n : ℕ) : Measurable (orthMax n) := by
  by_cases hn : 0 < n
  · rw [funext fun xs ↦ orthMax_of_pos hn xs]
    have hsup : ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
        Measurable (fun xs : Fin n → ℝ ↦ s.sup' hs xs) := fun s hs ↦ by
      induction hs using Finset.Nonempty.cons_induction with
      | singleton i => simpa using measurable_pi_apply i
      | cons i _ _ htn ih => simp_rw [Finset.sup'_cons htn]; exact (measurable_pi_apply i).max ih
    exact hsup _ _
  · rw [show orthMax n = fun _ ↦ 0 from funext fun _ ↦ by simp [orthMax, hn]]
    exact measurable_const
private lemma lipschitzWith_orthMax_piLp (n : ℕ) :
    LipschitzWith 1 (fun x : PiLp 2 (fun _ : Fin n ↦ ℝ) ↦ orthMax n x.ofLp) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  by_cases hn : 0 < n
  · have hsub (u v : PiLp 2 (fun _ : Fin n ↦ ℝ)) :
        orthMax n u.ofLp - orthMax n v.ofLp ≤ ‖u - v‖ := by
      rw [orthMax_of_pos hn, orthMax_of_pos hn, sub_le_iff_le_add]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hi : u.ofLp i - v.ofLp i ≤ ‖u - v‖ := (le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) i)
      linarith [Finset.le_sup' v.ofLp (Finset.mem_univ i)]
    exact abs_sub_le_iff.mpr ⟨hsub x y, (hsub y x).trans_eq (norm_sub_rev y x)⟩
  · simp [orthMax, hn]
private lemma hasSubgaussianMGF_orthMax {d : ℕ} (hd : 5 ≤ d) (n : ℕ) :
    HasSubgaussianMGF (fun xs ↦ orthMax n xs - ∫ ys, orthMax n ys ∂orthTupleMeasure d n)
      (1 / ((d : ℝ) - 4)).toNNReal (orthTupleMeasure d n) := by
  let μ := orthTupleMeasure d n
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d - 1) (κ := 0) le_rfl
  have hd_sub : ((d - 1 : ℕ) : ℝ) - 3 = (d : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]; ring
  let C : ℝ≥0 := (1 / ((d : ℝ) - 4)).toNNReal
  have hlsi₀ : (fidelityMeasure (d - 1) 0).LogSobolevInequality C := by
    simpa [hd_sub, C] using logSobolevInequality_fidelityMeasure (d := d - 1) (by omega) le_rfl
  let ν : Measure (PiLp 2 (fun _ : Fin n ↦ ℝ)) := μ.map (WithLp.toLp 2)
  have hm : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → PiLp 2 (fun _ : Fin n ↦ ℝ)) :=
    WithLp.measurable_toLp 2 _
  have := isProbabilityMeasure_orthTupleMeasure (by omega : 3 ≤ d) n
  have : IsProbabilityMeasure ν := ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; simp⟩
  have hlsi_pi : ν.LogSobolevInequality C :=
    Measure.LogSobolevInequality.piLp (fun _ : Fin n ↦ fidelityMeasure (d - 1) 0) C fun _ ↦ hlsi₀
  have hlip := lipschitzWith_orthMax_piLp n
  have hsub := hlsi_pi.hasSubgaussianMGF_sub_integral_of_lipschitzWith hlip
  rw [one_pow, mul_one, integral_map hm.aemeasurable hlip.continuous.aestronglyMeasurable] at hsub
  have haesm (t : ℝ) : AEStronglyMeasurable (fun y : PiLp 2 (fun _ : Fin n ↦ ℝ) ↦
      exp (t * (orthMax n y.ofLp - ∫ ys, orthMax n ys ∂μ))) ν :=
    (continuous_exp.comp
      ((hlip.continuous.sub continuous_const).const_mul t)).aestronglyMeasurable
  exact ⟨fun t ↦
      (integrable_map_measure (haesm t) hm.aemeasurable).mp (hsub.integrable_exp_mul t),
    fun t ↦ (integral_map (μ := μ) hm.aemeasurable (haesm t)).symm.trans_le (hsub.mgf_le t)⟩

/-- Centered MGF bound for `orthMax n` under `orthTupleMeasure d n` when `5 ≤ d`. -/
theorem orthMax_mgf_le {d : ℕ} (hd : 5 ≤ d) (n : ℕ) (t : ℝ) :
    ∫ xs, exp (t * (orthMax n xs - ∫ ys, orthMax n ys ∂orthTupleMeasure d n))
      ∂orthTupleMeasure d n ≤ exp (t ^ 2 / (2 * ((d : ℝ) - 4))) := by
  have hc : (0 : ℝ) < (d : ℝ) - 4 := by linarith [show (5 : ℝ) ≤ d by exact_mod_cast hd]
  have h := (hasSubgaussianMGF_orthMax hd n).mgf_le t
  rw [Real.coe_toNNReal _ (by positivity)] at h
  exact h.trans_eq (by congr 1; field_simp [hc.ne'])
/-- Universal constant `2` bounding the $L^1$ deviation of `orthMax n` around its mean. -/
def orthMaxDevConst : ℝ := 2
theorem orthMaxDevConst_def : orthMaxDevConst = 2 := by rfl
/-- The constant `orthMaxDevConst` is strictly positive. -/
theorem orthMaxDevConst_pos : 0 < orthMaxDevConst := by rw [orthMaxDevConst_def]; norm_num
/-- Dimension-free $L^1$ deviation bound for `orthMax n` around its mean for `4 ≤ d`. -/
theorem orthMax_abs_sub_mean_le {d : ℕ} (hd : 4 ≤ d) (n : ℕ) :
    ∫ xs, |orthMax n xs - ∫ ys, orthMax n ys ∂orthTupleMeasure d n| ∂orthTupleMeasure d n ≤
      orthMaxDevConst / √((d : ℝ) - 3) := by
  let μ := orthTupleMeasure d n; have := isProbabilityMeasure_orthTupleMeasure (by omega : 3 ≤ d) n
  by_cases hd5 : 5 ≤ d
  · have hd5' : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd5
    have hc4 : (0 : ℝ) < (d : ℝ) - 4 := by linarith
    have hc3 : (0 : ℝ) < (d : ℝ) - 3 := by linarith
    have hsub := hasSubgaussianMGF_orthMax hd5 n
    refine integral_abs_le_of_integral_sq_le (((hsub.memLp 1).integrable le_rfl).abs)
      (hsub.memLp 2).integrable_sq (by rw [orthMaxDevConst_def]; positivity)
      (hsub.integral_sq_le.trans ?_)
    rw [Real.coe_toNNReal _ (by positivity), orthMaxDevConst_def, div_pow, sq_sqrt hc3.le,
      div_le_div_iff₀ hc4 hc3]; linarith
  · obtain rfl : d = 4 := by omega
    have := isProbabilityMeasure_fidelityMeasure (d := 3) (by omega) (κ := 0) le_rfl
    have hae_bd : ∀ᵐ xs ∂μ, |orthMax n xs| ≤ 1 := by
      have hae_ioo : ∀ᵐ xs ∂μ, ∀ i, xs i ∈ Ioo (-1 : ℝ) 1 := by
        rw [show μ = orthTupleMeasure 4 n from rfl, orthTupleMeasure, eventually_all]
        exact fun _ ↦ Measure.tendsto_eval_ae_ae.eventually (ae_mem_Ioo_fidelityMeasure 0)
      filter_upwards [hae_ioo] with xs hxs
      exact abs_orthMax_le_one fun i ↦ le_of_lt (abs_lt.mpr (hxs i))
    have hint_max : Integrable (orthMax n) μ :=
      Integrable.of_bound (measurable_orthMax n).aestronglyMeasurable 1
        (by filter_upwards [hae_bd] with xs hxs; rwa [Real.norm_eq_abs])
    have hmean_bd : |∫ ys, orthMax n ys ∂μ| ≤ 1 :=
      abs_integral_le_integral_abs.trans
        ((integral_mono_ae hint_max.abs (integrable_const 1) hae_bd).trans_eq (by simp))
    refine (integral_mono_ae ((hint_max.sub (integrable_const _)).norm) (integrable_const 2) ?_
      ).trans_eq ?_
    · filter_upwards [hae_bd] with xs hxs using (abs_sub _ _).trans (by linarith)
    · rw [integral_const, probReal_univ, one_smul, orthMaxDevConst_def]; norm_num

end Papers.arxiv_2605_23944

end
end
