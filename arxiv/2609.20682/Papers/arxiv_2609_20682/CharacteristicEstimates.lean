module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Chen, In-Jee Jeong, Quoc-Hung Nguyen,
   Sangwook Tae, "Discontinuity of the Vlasov--Poisson Flow in $L_x^pL_v^\infty$",
   arXiv:2609.20682, https://arxiv.org/abs/2609.20682. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20682/README.md.
-/

public import Papers.arxiv_2609_20682.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Coulomb Field Interpolation and Nonlinear Characteristic Deviation Estimates

Formalizes Section 2 of Ke Chen, In-Jee Jeong, Quoc-Hung Nguyen,
and Sangwook Tae, *Discontinuity of the Vlasov--Poisson Flow in $L_x^pL_v^\infty$*
(`arXiv:2609.20682`):

1. **Coulomb/Newtonian field $L^1 \cap L^\infty \to L^\infty$ interpolation**
   (`field_bound_L1_Linfty`, Lemma 4): for all $d \ge 1$ and
   $\rho \in L^1(\mathbb{R}^d) \cap L^\infty(\mathbb{R}^d)$,
   $$\|K_d * \rho\|_{L^\infty} \le C_d \|\rho\|_{L^1}^{1/d} \|\rho\|_{L^\infty}^{1 - 1/d}.$$
2. **Velocity-support bootstrap and backward characteristic error estimates**
   (`characteristics_estimates`, Lemma 5): under the smallness
   condition $T M^{1/d} \le c_0(d, R_0)$, the velocity support stays inside $B_{R_0 + 1}$,
   the field obeys $\|E_f(s)\|_{L^\infty} \le C_0 M^{1/d}$, and backward characteristics
   deviate from free transport by at most $C_0 (t - s) M^{1/d}$ in velocity and
   $\frac{C_0}{2} t^2 M^{1/d}$ in position.

## Main declarations

* `Papers.arxiv_2609_20682.coulombInterpConst`,
  `Papers.arxiv_2609_20682.field_bound_L1_Linfty`
* `Papers.arxiv_2609_20682.charFieldConst`,
  `Papers.arxiv_2609_20682.charSmallnessConst`,
  `Papers.arxiv_2609_20682.characteristics_estimates`

## Source correspondence

Corresponds to `vp_norm_inflation_0918.tex`
(Section 2, equations (12)--(18)):

* Lemma 4 (eq. (12)): `field_bound_L1_Linfty`
* Lemma 5 (eqs. (15)--(18)):
  `characteristics_estimates`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_20682

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

/-! ### 1. Coulomb/Newtonian Field $L^1 \cap L^\infty$ Interpolation (Lemma 4) -/

section FieldEstimate

/-- Explicit dimension-dependent constant $C_d = 1 + (d\,\omega_d)^{-1}$ in the $L^1 \cap L^\infty$
field interpolation estimate (eq. (12)). -/
def coulombInterpConst (d : ℕ) : ℝ :=
  1 + ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹

theorem coulombInterpConst_pos (d : ℕ) : 0 < coulombInterpConst d := by
  dsimp [coulombInterpConst]
  have h1 : 0 ≤ ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg d) measureReal_nonneg)
  linarith

/-- **Lemma 4**: for every $d \ge 1$ and every
$\rho \in L^1(\mathbb{R}^d) \cap L^\infty(\mathbb{R}^d)$,
$$\|(K_d * \rho)(x)\| \le C_d \|\rho\|_{L^1}^{1/d} \|\rho\|_{L^\infty}^{1 - 1/d}.$$ -/
theorem field_bound_L1_Linfty {d : ℕ} (hd : 1 ≤ d) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h1 : MemLp ρ 1 volume) (hinf : MemLp ρ ⊤ volume) (x : EuclideanSpace ℝ (Fin d)) :
    ‖KineticTransport.newtonianField d ρ x‖ ≤
      coulombInterpConst d *
        (eLpNorm ρ 1 volume).toReal ^ ((1 : ℝ) / d) *
        (eLpNorm ρ ⊤ volume).toReal ^ (((d : ℝ) - 1) / d) := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · simp only [Nat.cast_one, div_one, Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
    have hint : Integrable ρ := memLp_one_iff_integrable.mp h1
    have hker : ∀ z : EuclideanSpace ℝ (Fin 1),
        ‖KineticTransport.newtonianForceKernel 1 z‖ ≤ coulombInterpConst 1 := by
      intro z
      rw [KineticTransport.newtonianForceKernel_def, norm_smul, norm_smul,
        Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
      have hc : ((1 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin 1)) 1))⁻¹ ≤
          coulombInterpConst 1 := by
        dsimp [coulombInterpConst]; linarith
      rcases eq_or_ne z 0 with rfl | hz
      · simp only [norm_zero, mul_zero]; exact (coulombInterpConst_pos 1).le
      · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
        simp only [Nat.cast_one]
        have hmul1 : ‖z‖ ^ (-(1 : ℝ)) * ‖z‖ = 1 := by
          rw [Real.rpow_neg hzn.le, Real.rpow_one, inv_mul_cancel₀ hzn.ne']
        rw [hmul1, mul_one]
        exact hc
    rw [KineticTransport.newtonianField_def, eLpNorm_one_eq_lintegral_eNorm h1.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm h1.aestronglyMeasurable, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hint.norm.const_mul _) (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hker (x - y)) (abs_nonneg _)
  · exact KineticTransport.norm_newtonianField_le_L1_mul_Linfty hd2 h1 hinf x

end FieldEstimate

/-! ### 2. Characteristic Error Bounds via Velocity-Support Bootstrap -/

section CharacteristicBootstrap

/-- Explicit constant $C_0(d, R_0) > 0$ in the field and characteristic estimates of Lemma 5
(eqs. (16)--(18)). -/
def charFieldConst (d : ℕ) (R₀ : ℝ) : ℝ :=
  coulombInterpConst d *
    max 1 (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) *
    (R₀ + 1) ^ (d - 1)

theorem charFieldConst_pos (d : ℕ) {R₀ : ℝ} (hR₀ : 0 < R₀) : 0 < charFieldConst d R₀ := by
  dsimp [charFieldConst]
  have h1 : 0 < coulombInterpConst d := coulombInterpConst_pos d
  have h2 : 0 < max 1 (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h3 : 0 < (R₀ + 1) ^ (d - 1) := pow_pos (by linarith) _
  positivity

/-- Explicit smallness threshold $c_0(d, R_0) = (2 C_0(d, R_0))^{-1} > 0$
(eq. (15)). -/
def charSmallnessConst (d : ℕ) (R₀ : ℝ) : ℝ :=
  (2 * charFieldConst d R₀)⁻¹

theorem charSmallnessConst_pos (d : ℕ) {R₀ : ℝ} (hR₀ : 0 < R₀) : 0 < charSmallnessConst d R₀ := by
  dsimp [charSmallnessConst]
  have hC := charFieldConst_pos d hR₀
  positivity

private lemma integrable_of_classicalSol_zero {d : ℕ} {σ : ℝ} {f₀ : PhaseSpace d → ℝ}
    {f : ℝ → PhaseSpace d → ℝ} (hf : IsVlasovPoissonClassicalSol d σ f₀ f) :
    Integrable f₀ (volume.prod volume) := by
  have hcont : Continuous f₀ := by
    rw [← hf.1]
    exact hf.2.1.comp (continuous_const.prodMk continuous_id)
  obtain ⟨K, hK, hsupp⟩ := hf.2.2.1 0 le_rfl
  have hcs : HasCompactSupport f₀ :=
    HasCompactSupport.of_support_subset_isCompact hK fun z hz ↦ by
      by_contra hzK
      apply hz
      rw [← hf.1]
      exact hsupp 0 ⟨le_rfl, le_rfl⟩ z hzK
  exact hcont.integrable_of_hasCompactSupport hcs

private lemma field_bound_of_vel_support {d : ℕ} (hd : 1 ≤ d) {σ R₀ : ℝ} (hR₀ : 0 < R₀)
    {f₀ : PhaseSpace d → ℝ} {f : ℝ → PhaseSpace d → ℝ}
    (hf : IsVlasovPoissonClassicalSol d σ f₀ f)
    (h01 : ∀ z, 0 ≤ f₀ z ∧ f₀ z ≤ 1)
    {s : ℝ} (hs : 0 ≤ s)
    (hvel : ∀ x v, f s (x, v) ≠ 0 → ‖v‖ ≤ R₀ + 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖KineticTransport.newtonianField d (spatialDensity (f s)) x‖ ≤
      charFieldConst d R₀ * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d) := by
  let ω : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  let B : ℝ := max 1 ω * (R₀ + 1) ^ d
  have hR1 : 0 < R₀ + 1 := by linarith
  have hB_pos : 0 < B := by
    have : 0 < max 1 ω := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  have hρ_nonneg : ∀ y : EuclideanSpace ℝ (Fin d), 0 ≤ spatialDensity (f s) y := fun y ↦
    spatialDensity_nonneg (fun z ↦ (range_Icc_of_classicalSol hf h01 hs z).1) y
  have hρ_le_B : ∀ y : EuclideanSpace ℝ (Fin d), spatialDensity (f s) y ≤ B := by
    intro y
    have hdom : ∀ v : EuclideanSpace ℝ (Fin d),
        f s (y, v) ≤
          (closedBall (0 : EuclideanSpace ℝ (Fin d)) (R₀ + 1)).indicator (fun _ ↦ (1 : ℝ)) v := by
      intro v
      by_cases hv : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R₀ + 1)
      · rw [Set.indicator_of_mem hv]
        exact (range_Icc_of_classicalSol hf h01 hs (y, v)).2
      · rw [Set.indicator_of_notMem hv]
        by_contra hne
        have hne' : f s (y, v) ≠ 0 := by intro h0; linarith
        apply hv
        rw [mem_closedBall_zero_iff]
        exact hvel y v hne'
    have hint_ind :
        Integrable
          ((closedBall (0 : EuclideanSpace ℝ (Fin d)) (R₀ + 1)).indicator (fun _ ↦ (1 : ℝ)))
          volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    have hcont_v : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ f s (y, v)) :=
      hf.2.1.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    obtain ⟨K, hK, hsupp⟩ := hf.2.2.1 s hs
    have hcs_v : HasCompactSupport (fun v : EuclideanSpace ℝ (Fin d) ↦ f s (y, v)) := by
      refine HasCompactSupport.of_support_subset_isCompact (hK.image continuous_snd) fun v hv ↦ ?_
      by_contra hvK
      apply hv
      refine hsupp s ⟨hs, le_rfl⟩ (y, v) fun hyK ↦ hvK ⟨(y, v), hyK, rfl⟩
    have hint_v : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ f s (y, v)) volume :=
      hcont_v.integrable_of_hasCompactSupport hcs_v
    calc
      spatialDensity (f s) y = ∫ v, f s (y, v) := rfl
      _ ≤ ∫ v, (closedBall (0 : EuclideanSpace ℝ (Fin d)) (R₀ + 1)).indicator
          (fun _ ↦ (1 : ℝ)) v :=
        integral_mono hint_v hint_ind hdom
      _ = volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) (R₀ + 1)) := by
        rw [integral_indicator measurableSet_closedBall]
        simp [Measure.real]
      _ = (R₀ + 1) ^ d * ω := by
        rw [Measure.real, Measure.addHaar_closedBall volume (0 : EuclideanSpace ℝ (Fin d)) hR1.le,
          finrank_euclideanSpace_fin, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity)]
        rfl
      _ ≤ B := by
        dsimp [B]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  obtain ⟨hρ_int, hρ_mass⟩ := spatialDensity_integrable_and_integral_eq hf hs
  have h1 : MemLp (spatialDensity (f s)) 1 volume := memLp_one_iff_integrable.mpr hρ_int
  have hinf : MemLp (spatialDensity (f s)) ⊤ volume :=
    memLp_top_of_bound hρ_int.aestronglyMeasurable B (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (hρ_nonneg y)]
      exact hρ_le_B y)
  have hL1_eq : (eLpNorm (spatialDensity (f s)) 1 volume).toReal = ∫ z : PhaseSpace d, f₀ z := by
    rw [eLpNorm_one_eq_lintegral_eNorm hρ_int.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hρ_int.aestronglyMeasurable]
    have hnorm_eq : (fun y ↦ ‖spatialDensity (f s) y‖) = spatialDensity (f s) :=
      funext fun y ↦ Real.norm_of_nonneg (hρ_nonneg y)
    rw [hnorm_eq, hρ_mass]
  have hLinf_le : (eLpNorm (spatialDensity (f s)) ⊤ volume).toReal ≤ B := by
    have he : eLpNorm (spatialDensity (f s)) ⊤ volume ≤ ENNReal.ofReal B := by
      rw [eLpNorm_exponent_top hρ_int.aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (hρ_nonneg y)]
      exact hρ_le_B y
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hB_pos.le)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp_nonneg : 0 ≤ ((d : ℝ) - 1) / d := div_nonneg (by linarith) hd_pos.le
  have hexp_le_one : ((d : ℝ) - 1) / d ≤ 1 := by
    rw [div_le_one hd_pos]
    linarith
  have hmax_rpow : (max 1 ω) ^ (((d : ℝ) - 1) / d) ≤ max 1 ω :=
    Real.rpow_le_self_of_one_le (le_max_left _ _) hexp_le_one
  have hR_rpow : ((R₀ + 1) ^ d) ^ (((d : ℝ) - 1) / d) = (R₀ + 1) ^ (d - 1) := by
    rw [← Real.rpow_natCast (R₀ + 1) d, ← Real.rpow_mul hR1.le,
      mul_div_cancel₀ _ hd_pos.ne', ← Nat.cast_one, ← Nat.cast_sub hd, Real.rpow_natCast]
  have hB_rpow : B ^ (((d : ℝ) - 1) / d) ≤ max 1 ω * (R₀ + 1) ^ (d - 1) := by
    dsimp [B]
    rw [Real.mul_rpow (by positivity) (by positivity), hR_rpow]
    exact mul_le_mul_of_nonneg_right hmax_rpow (by positivity)
  have hC_pos : 0 < coulombInterpConst d := coulombInterpConst_pos d
  have hM_nonneg : 0 ≤ ∫ z : PhaseSpace d, f₀ z :=
    integral_nonneg fun z ↦ (h01 z).1
  calc
    ‖KineticTransport.newtonianField d (spatialDensity (f s)) x‖
      ≤ coulombInterpConst d *
          (eLpNorm (spatialDensity (f s)) 1 volume).toReal ^ ((1 : ℝ) / d) *
          (eLpNorm (spatialDensity (f s)) ⊤ volume).toReal ^ (((d : ℝ) - 1) / d) :=
        field_bound_L1_Linfty hd h1 hinf x
    _ = coulombInterpConst d * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d) *
          (eLpNorm (spatialDensity (f s)) ⊤ volume).toReal ^ (((d : ℝ) - 1) / d) := by
        rw [hL1_eq]
    _ ≤ coulombInterpConst d * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d) *
          B ^ (((d : ℝ) - 1) / d) := by
        gcongr
    _ ≤ coulombInterpConst d * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d) *
          (max 1 ω * (R₀ + 1) ^ (d - 1)) := by
        gcongr
    _ = charFieldConst d R₀ * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d) := by
        dsimp [charFieldConst, ω]
        ring

private lemma vel_bootstrap_step {d : ℕ} (hd : 1 ≤ d) {σ T R₀ : ℝ} (hσ : |σ| ≤ 1)
    (hR₀ : 0 < R₀) {f₀ : PhaseSpace d → ℝ} {f : ℝ → PhaseSpace d → ℝ}
    (hf : IsVlasovPoissonClassicalSol d σ f₀ f)
    (h01 : ∀ z, 0 ≤ f₀ z ∧ f₀ z ≤ 1)
    (hsupp_v : ∀ x v, f₀ (x, v) ≠ 0 → ‖v‖ < R₀)
    (hsmall : T * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d) ≤ charSmallnessConst d R₀)
    {τ : ℝ} (hτT : τ ≤ T)
    (hτ_vel : ∀ σ' ∈ Set.Icc 0 τ, ∀ x' v', f σ' (x', v') ≠ 0 → ‖v'‖ ≤ R₀ + 1)
    {s : ℝ} (hs : s ∈ Set.Icc 0 τ) {x v : EuclideanSpace ℝ (Fin d)} (hne : f s (x, v) ≠ 0) :
    ‖v‖ ≤ R₀ + 1 / 2 := by
  have hf' := hf
  obtain ⟨_, _, _, X, V, _, _, _, _, hVt, _, hdV, htrans, _, _, _, _, _, _, _⟩ := hf'
  have hC₀ : 0 < charFieldConst d R₀ := charFieldConst_pos d hR₀
  have hM_nonneg : 0 ≤ ∫ z : PhaseSpace d, f₀ z := integral_nonneg fun z ↦ (h01 z).1
  have hV_lip : ∀ σ' ∈ Set.Icc 0 s,
      ‖σ • KineticTransport.newtonianField d (spatialDensity (f σ')) (X σ' s x v)‖ ≤
        charFieldConst d R₀ * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d) := by
    intro σ' hσ'
    rw [norm_smul, Real.norm_eq_abs]
    have hE := field_bound_of_vel_support hd hR₀ hf h01 hσ'.1
      (fun x' v' hne' ↦ hτ_vel σ' ⟨hσ'.1, hσ'.2.trans hs.2⟩ x' v' hne') (X σ' s x v)
    calc
      |σ| * ‖KineticTransport.newtonianField d (spatialDensity (f σ')) (X σ' s x v)‖
        ≤ 1 * (charFieldConst d R₀ * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d)) :=
          mul_le_mul hσ hE (norm_nonneg _) zero_le_one
      _ = charFieldConst d R₀ * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d) := one_mul _
  have hV_diff :
      ‖V s s x v - V 0 s x v‖ ≤
        charFieldConst d R₀ * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d) * ‖s - 0‖ :=
    (convex_Icc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun σ' hσ' ↦ (hdV s x v σ' hσ').hasDerivWithinAt)
      hV_lip
      ⟨le_rfl, hs.1⟩
      ⟨hs.1, le_rfl⟩
  rw [hVt s x v, sub_zero, Real.norm_of_nonneg hs.1] at hV_diff
  have hC₀c₀ : charFieldConst d R₀ * charSmallnessConst d R₀ = 1 / 2 := by
    dsimp [charSmallnessConst]
    field_simp [hC₀.ne']
  have hV0 : ‖V 0 s x v‖ < R₀ := by
    apply hsupp_v
    rw [← htrans s hs.1 x v]
    exact hne
  have hV_step : ‖v - V 0 s x v‖ ≤ 1 / 2 := by
    calc
      ‖v - V 0 s x v‖ ≤ charFieldConst d R₀ * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d) * s :=
        hV_diff
      _ ≤ charFieldConst d R₀ * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d) * T :=
        mul_le_mul_of_nonneg_left (hs.2.trans hτT) (by positivity)
      _ = charFieldConst d R₀ * (T * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d)) := by ring
      _ ≤ charFieldConst d R₀ * charSmallnessConst d R₀ :=
        mul_le_mul_of_nonneg_left hsmall hC₀.le
      _ = 1 / 2 := hC₀c₀
  calc
    ‖v‖ = ‖V 0 s x v + (v - V 0 s x v)‖ := by abel_nf
    _ ≤ ‖V 0 s x v‖ + ‖v - V 0 s x v‖ := norm_add_le _ _
    _ ≤ R₀ + 1 / 2 := by linarith

private lemma exists_vel_tube {d : ℕ} {T₁ T R₀ : ℝ} (hT₁_nonneg : 0 ≤ T₁) (hT₁_lt : T₁ < T)
    {K : Set (PhaseSpace d)} (hK : IsCompact K)
    {V_fwd : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcont_V : Continuous (fun q : ℝ × PhaseSpace d ↦ V_fwd q.1 q.2.1 q.2.2))
    (hV_K : ∀ z ∈ K, ‖V_fwd T₁ z.1 z.2‖ ≤ R₀ + 1 / 2) :
    ∃ δ > 0, T₁ + δ ≤ T ∧
      ∀ s ∈ Set.Icc T₁ (T₁ + δ), ∀ z ∈ K, ‖V_fwd s z.1 z.2‖ < R₀ + 1 := by
  have huc : UniformContinuousOn (fun q : ℝ × PhaseSpace d ↦ ‖V_fwd q.1 q.2.1 q.2.2‖)
      (Set.Icc 0 T ×ˢ K) :=
    (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous
      (continuous_norm.comp hcont_V).continuousOn
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp huc (1 / 4) (by norm_num)
  refine ⟨min (δ₀ / 2) (T - T₁), lt_min (half_pos hδ₀_pos) (sub_pos.mpr hT₁_lt),
    by linarith [min_le_right (δ₀ / 2) (T - T₁)], ?_⟩
  intro s hs z hz
  have hs_mem : (s, z) ∈ Set.Icc 0 T ×ˢ K :=
    ⟨⟨hT₁_nonneg.trans hs.1, hs.2.trans (by linarith [min_le_right (δ₀ / 2) (T - T₁)])⟩, hz⟩
  have hT₁_mem : (T₁, z) ∈ Set.Icc 0 T ×ˢ K := ⟨⟨hT₁_nonneg, hT₁_lt.le⟩, hz⟩
  have hdist : dist (s, z) (T₁, z) < δ₀ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith [hs.2, min_le_left (δ₀ / 2) (T - T₁)]
  have hclose := hδ₀ (s, z) hs_mem (T₁, z) hT₁_mem hdist
  rw [Real.dist_eq, abs_lt] at hclose
  linarith [hV_K z hz, hclose.2]

private lemma vel_bootstrap_all {d : ℕ} (hd : 1 ≤ d) {σ T R₀ : ℝ} (hσ : |σ| ≤ 1)
    (hT : 0 < T) (hR₀ : 0 < R₀) {f₀ : PhaseSpace d → ℝ} {f : ℝ → PhaseSpace d → ℝ}
    (hf : IsVlasovPoissonClassicalSol d σ f₀ f)
    (h01 : ∀ z, 0 ≤ f₀ z ∧ f₀ z ≤ 1)
    (hsupp_v : ∀ x v, f₀ (x, v) ≠ 0 → ‖v‖ < R₀)
    (hsmall : T * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d) ≤ charSmallnessConst d R₀) :
    ∀ s ∈ Set.Icc 0 T, ∀ x v, f s (x, v) ≠ 0 → ‖v‖ < R₀ + 1 := by
  have hf' := hf
  obtain ⟨hf0, hfcont, hfcomp, _, _, X_fwd, V_fwd, _,
    _, _, _, _, _, _, _, _, _, _, hcont_fwd, hsupp_fwd⟩ := hf'
  let S : Set ℝ :=
    {τ ∈ Set.Icc 0 T | ∀ s ∈ Set.Icc 0 τ, ∀ x v, f s (x, v) ≠ 0 → ‖v‖ ≤ R₀ + 1}
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, hT.le⟩, fun s hs x v hne ↦ ?_⟩
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    subst hs0
    rw [hf0] at hne
    exact (hsupp_v x v hne).le.trans (by linarith)
  have hS_bdd : BddAbove S := ⟨T, fun _ hτ ↦ hτ.1.2⟩
  let T₁ : ℝ := sSup S
  have hT₁_nonneg : 0 ≤ T₁ := le_csSup hS_bdd h0S
  have hT₁_le : T₁ ≤ T := csSup_le ⟨0, h0S⟩ fun _ hτ ↦ hτ.1.2
  have hT₁_half : ∀ s ∈ Set.Icc 0 T₁, ∀ x v, f s (x, v) ≠ 0 → ‖v‖ ≤ R₀ + 1 / 2 := by
    intro s hs x v hne
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · rcases eq_or_lt_of_le hT₁_nonneg with h0 | hpos
      · rw [← h0, hf0] at hne
        exact (hsupp_v x v hne).le.trans (by linarith)
      · have hcont_t : Continuous (fun u : ℝ ↦ f u (x, v)) :=
          hfcont.comp (continuous_id.prodMk continuous_const)
        have hnhds : {u : ℝ | f u (x, v) ≠ 0} ∈ 𝓝 T₁ :=
          (isOpen_ne.preimage hcont_t).mem_nhds hne
        have hinter : {u : ℝ | f u (x, v) ≠ 0} ∩ Set.Ioo 0 T₁ ∈ 𝓝[Set.Iio T₁] T₁ :=
          Filter.inter_mem (nhdsWithin_le_nhds hnhds) (Ioo_mem_nhdsLT hpos)
        obtain ⟨u, hu⟩ := Filter.Eventually.exists hinter
        obtain ⟨τ, hτS, hu_lt_τ⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hu.2.2
        exact vel_bootstrap_step hd hσ hR₀ hf h01 hsupp_v hsmall hτS.1.2 hτS.2
          ⟨hu.2.1.le, hu_lt_τ.le⟩ hu.1
    · obtain ⟨τ, hτS, hs_lt_τ⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hs_lt
      exact vel_bootstrap_step hd hσ hR₀ hf h01 hsupp_v hsmall hτS.1.2 hτS.2
        ⟨hs.1, hs_lt_τ.le⟩ hne
  have hT₁_eq : T₁ = T := by
    by_contra hne_T
    have hT₁_lt : T₁ < T := lt_of_le_of_ne hT₁_le hne_T
    obtain ⟨K₀, hK₀, hsupp₀⟩ := hfcomp 0 le_rfl
    have hcs₀ : HasCompactSupport f₀ :=
      HasCompactSupport.of_support_subset_isCompact hK₀ fun z hz ↦ by
        by_contra hzK; apply hz; rw [← hf0]; exact hsupp₀ 0 ⟨le_rfl, le_rfl⟩ z hzK
    have hV_tsupp : ∀ z ∈ tsupport f₀, ‖V_fwd T₁ z.1 z.2‖ ≤ R₀ + 1 / 2 := by
      have hclosed : IsClosed {z : PhaseSpace d | ‖V_fwd T₁ z.1 z.2‖ ≤ R₀ + 1 / 2} :=
        isClosed_le (continuous_norm.comp (continuous_snd.comp
          (hcont_fwd.comp (continuous_const.prodMk continuous_id)))) continuous_const
      refine closure_minimal (fun z hz ↦ ?_) hclosed
      have hfwd_ne : f T₁ (X_fwd T₁ z.1 z.2, V_fwd T₁ z.1 z.2) ≠ 0 :=
        (hsupp_fwd T₁ hT₁_nonneg (X_fwd T₁ z.1 z.2) (V_fwd T₁ z.1 z.2)).mpr
          ⟨z.1, z.2, hz, rfl, rfl⟩
      exact hT₁_half T₁ ⟨hT₁_nonneg, le_rfl⟩ _ _ hfwd_ne
    obtain ⟨δ, hδ_pos, hT₁δ_le, htube⟩ :=
      exists_vel_tube hT₁_nonneg hT₁_lt hcs₀ (continuous_snd.comp hcont_fwd) hV_tsupp
    have hT₁δ_in : T₁ + δ ∈ S := by
      refine ⟨⟨by linarith, hT₁δ_le⟩, fun s hs x v hne ↦ ?_⟩
      by_cases hsT₁ : s ≤ T₁
      · exact (hT₁_half s ⟨hs.1, hsT₁⟩ x v hne).trans (by linarith)
      · push Not at hsT₁
        obtain ⟨x₀, v₀, hf₀_ne, rfl, rfl⟩ := (hsupp_fwd s hs.1 x v).mp hne
        exact (htube s ⟨hsT₁.le, hs.2⟩ (x₀, v₀) (subset_tsupport f₀ hf₀_ne)).le
    have hle := le_csSup hS_bdd hT₁δ_in
    linarith
  intro s hs x v hne
  have hs' : s ∈ Set.Icc 0 T₁ := by rwa [hT₁_eq]
  linarith [hT₁_half s hs' x v hne]

/-- **Lemma 5**: mass and initial velocity-support bounds control
velocity support growth, the Newtonian field, and the deviation of backward characteristics
from free transport on $[0, T]$ whenever $T M^{1/d} \le c_0(d, R_0)$. -/
theorem characteristics_estimates {d : ℕ} (hd : 1 ≤ d) {σ T R₀ : ℝ} (hσ : |σ| ≤ 1)
    (hT : 0 < T) (hR₀ : 0 < R₀) {f₀ : PhaseSpace d → ℝ} {f : ℝ → PhaseSpace d → ℝ}
    (hf : IsVlasovPoissonClassicalSol d σ f₀ f)
    (h01 : ∀ z, 0 ≤ f₀ z ∧ f₀ z ≤ 1)
    (hsupp_v : ∀ x v, f₀ (x, v) ≠ 0 → ‖v‖ < R₀)
    (hsmall : T * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d) ≤ charSmallnessConst d R₀) :
    (∀ s ∈ Set.Icc 0 T, ∀ x v, f s (x, v) ≠ 0 → ‖v‖ < R₀ + 1) ∧
    (∀ s ∈ Set.Icc 0 T, ∀ x,
      ‖KineticTransport.newtonianField d (spatialDensity (f s)) x‖ ≤
        charFieldConst d R₀ * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d)) ∧
    ∃ (X V : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d)),
      (∀ t : ℝ, 0 ≤ t → ∀ x v, f t (x, v) = f₀ (X 0 t x v, V 0 t x v)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x v, ∀ s ∈ Set.Icc 0 t,
        ‖V s t x v - v‖ ≤
          charFieldConst d R₀ * (t - s) * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x v,
        ‖X 0 t x v - (x - t • v)‖ ≤
          (charFieldConst d R₀ / 2) * t ^ 2 * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d)) := by
  have hvel_strict := vel_bootstrap_all hd hσ hT hR₀ hf h01 hsupp_v hsmall
  have hE_all : ∀ s ∈ Set.Icc 0 T, ∀ x,
      ‖KineticTransport.newtonianField d (spatialDensity (f s)) x‖ ≤
        charFieldConst d R₀ * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d) := fun s hs x ↦
    field_bound_of_vel_support hd hR₀ hf h01 hs.1
      (fun x' v' hne' ↦ (hvel_strict s hs x' v' hne').le) x
  obtain ⟨_, _, _, X, V, _, _, _, hXt, hVt, hdX, hdV, htrans, _, _, _, _, _, _, _⟩ := hf
  have hV_est : ∀ t ∈ Set.Icc 0 T, ∀ x v, ∀ s ∈ Set.Icc 0 t,
      ‖V s t x v - v‖ ≤
        charFieldConst d R₀ * (t - s) * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d) := by
    intro t ht x v s hs
    have hV_lip : ∀ σ' ∈ Set.Icc s t,
        ‖σ • KineticTransport.newtonianField d (spatialDensity (f σ')) (X σ' t x v)‖ ≤
          charFieldConst d R₀ * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d) := by
      intro σ' hσ'
      have hσ'_mem := Set.mem_Icc.mp hσ'
      rw [norm_smul, Real.norm_eq_abs]
      calc
        |σ| * ‖KineticTransport.newtonianField d (spatialDensity (f σ')) (X σ' t x v)‖
          ≤ 1 * (charFieldConst d R₀ * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d)) :=
            mul_le_mul hσ (hE_all σ' ⟨hs.1.trans hσ'_mem.1, hσ'_mem.2.trans ht.2⟩ _)
              (norm_nonneg _) zero_le_one
        _ = charFieldConst d R₀ * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d) := one_mul _
    have hdiff := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun σ' hσ' ↦ (hdV t x v σ' ⟨hs.1.trans (Set.mem_Icc.mp hσ').1,
        (Set.mem_Icc.mp hσ').2⟩).hasDerivWithinAt)
      hV_lip
      ⟨le_rfl, hs.2⟩
      ⟨hs.2, le_rfl⟩
    rw [hVt t x v, Real.norm_of_nonneg (sub_nonneg.mpr hs.2), norm_sub_rev] at hdiff
    calc
      ‖V s t x v - v‖ ≤
          charFieldConst d R₀ * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d) * (t - s) :=
        hdiff
      _ = charFieldConst d R₀ * (t - s) * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d) := by ring
  refine ⟨hvel_strict, hE_all, X, V, htrans, hV_est, ?_⟩
  intro t ht x v
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ X s t x v - (x - (t - s) • v)
  have hdg : ∀ s ∈ Set.Icc 0 t, HasDerivAt g (V s t x v - v) s := by
    intro s hs
    have h1 : HasDerivAt (fun τ : ℝ ↦ (t - τ) • v) ((-1 : ℝ) • v) s := by
      simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).smul_const v
    have h2 : HasDerivAt (fun τ : ℝ ↦ x - (t - τ) • v) v s := by
      convert (hasDerivAt_const s x).sub h1 using 1
      simp
    exact (hdX t x v s hs).sub h2
  have hV_cont : ContinuousOn (fun s : ℝ ↦ V s t x v - v) (Set.Icc 0 t) := by
    intro s hs
    exact ((hdV t x v s hs).continuousAt.sub continuousAt_const).continuousWithinAt
  have hint_V : IntervalIntegrable (fun s : ℝ ↦ V s t x v - v) volume 0 t :=
    hV_cont.intervalIntegrable_of_Icc ht.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hdg s (by rwa [Set.uIcc_of_le ht.1] at hs)) hint_V
  have hgt : g t = 0 := by simp [g, hXt t x v]
  have hg0 : g 0 = X 0 t x v - (x - t • v) := by simp [g]
  rw [hgt, hg0, zero_sub] at hftc
  have hnorm_g0 : ‖X 0 t x v - (x - t • v)‖ = ‖∫ s in (0 : ℝ)..t, (V s t x v - v)‖ := by
    rw [← norm_neg, ← hftc]
  have hint_rhs : IntervalIntegrable
      (fun s : ℝ ↦ charFieldConst d R₀ * (t - s) * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d))
      volume 0 t :=
    (by fun_prop : Continuous fun s : ℝ ↦
      charFieldConst d R₀ * (t - s) * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d)).intervalIntegrable
      0 t
  have hnorm_int_le :
      ‖∫ s in (0 : ℝ)..t, (V s t x v - v)‖ ≤
        ∫ s in (0 : ℝ)..t,
          charFieldConst d R₀ * (t - s) * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d) := by
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    refine intervalIntegral.integral_mono_on ht.1 hint_V.norm hint_rhs fun s hs ↦ ?_
    exact hV_est t ht x v s hs
  have heval :
      (∫ s in (0 : ℝ)..t,
        charFieldConst d R₀ * (t - s) * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d)) =
      (charFieldConst d R₀ / 2) * t ^ 2 * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d) := by
    have hderiv_anti : ∀ s ∈ Set.uIcc 0 t,
        HasDerivAt
          (fun u : ℝ ↦
            -(charFieldConst d R₀ / 2) * (t - u) ^ 2 * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d))
          (charFieldConst d R₀ * (t - s) * (∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d)) s := by
      intro s _
      have h1 : HasDerivAt (fun u : ℝ ↦ t - u) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub t
      have h2 := (h1.pow 2).const_mul (-(charFieldConst d R₀ / 2))
      have h3 := h2.mul_const ((∫ z : PhaseSpace d, f₀ z) ^ ((1 : ℝ) / d))
      convert h3 using 1
      simp only [Nat.cast_ofNat]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_anti hint_rhs]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, sub_zero, zero_sub, neg_mul, neg_neg]
  rw [hnorm_g0]
  exact hnorm_int_le.trans_eq heval

end CharacteristicBootstrap

end Papers.arxiv_2609_20682
