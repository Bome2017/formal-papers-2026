module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.WeakEulerHelpers

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Theorem 1.1 Weak Compressible Euler Conservation Equations

Derivation of the weak compressible Euler conservation equations for mass, momentum, and total
energy on `[t₁, t₂] × ℝ³` from `IsLocalEquilibrium` (`arXiv:2608.10612v1`, Section 1.2, Theorem
1.1, `(1.10)`–`(1.13c)`, lines 280–378) under standard Lean axioms. Strong `C¹` closure, the
`(1.13c)` erratum counterexample, and the monatomic ideal-gas witness follow in
`EulerClosureWitness.lean` and `IdealGasWitness.lean`.

## Main declarations

* `Papers.«arxiv-2608.10612».localEquilibrium_weak_euler`:
  Every compactly supported `C¹` spatial test function `φ` satisfies the weak mass, momentum, and
  total-energy balance laws on every time interval `[t₁, t₂]` (`0 ≤ t₁ ≤ t₂`).
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

private lemma int_fun_sub {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x - g x) μ := by
  simpa only [sub_eq_add_neg] using hf.fun_add hg.fun_neg

private lemma scaled_1b_int {μ : ℝ → Measure PhaseConfig}
    {T : ℝ → ℝ → PhaseConfig → PhaseConfig}
    {L : ℝ → (PhaseConfig → ℝ) → (PhaseConfig → ℝ)}
    {ν_eq : ℝ → Space3 → ℝ → Measure PhaseConfig}
    {ρ : ℝ → Space3 → ℝ} {u : ℝ → Space3 → Space3} {e : ℝ → Space3 → ℝ}
    (hLE : IsLocalEquilibrium μ T L (fun _ ↦ phaseConfigShift) ν_eq IsSmoothLocalObservable
      ballParticleCount ballKineticEnergy ρ u e)
    (hT_meas : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ ≥ 0, AEMeasurable (T ε τ) (μ ε))
    (hT_locFin : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ ≥ 0, ∀ᵐ ω ∂(μ ε), IsSpatiallyLocallyFinite (T ε τ ω))
    (hL2_int : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ ≥ 0, ∀ z : Fin 3 → ℤ, Integrable (fun ω ↦
      (ballParticleCount (latticePt3 z) (T ε τ ω)).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 z) (T ε τ ω)).toReal ^ 2) (μ ε))
    {t₂ : ℝ} {C_T : ℝ}
    (hC_T : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ z : Fin 3 → ℤ, ∀ τ ∈ Icc (0 : ℝ) (ε⁻¹ * t₂),
      ∫ ω, ((ballParticleCount (latticePt3 z) (T ε τ ω)).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 z) (T ε τ ω)).toReal ^ 2) ∂(μ ε) ≤ C_T)
    (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t₂)
    {b : Space3 → ℝ} (hb_c : Continuous b) {Rb Cb : ℝ} (hRb : 0 < Rb) (hCb : 0 ≤ Cb)
    (hb_s : ∀ y, Rb ≤ ‖y‖ → b y = 0) (hb_bd : ∀ y, |b y| ≤ Cb)
    {ψ : Space3 → ℝ} (hψ_c : Continuous ψ) {Cψ : ℝ} (hCψ : 0 ≤ Cψ)
    (hψ_bd : ∀ v, |ψ v| ≤ Cψ * (1 + ‖v‖ ^ 3)) :
    Integrable (fun ω ↦ oneBodyObs (fun p ↦ ε ^ 3 * b (ε • p.1) * ψ p.2)
      (T ε (ε⁻¹ * s) ω)) (μ ε) := by
  have : IsProbabilityMeasure (μ ε) := hLE.1 ε hε
  let τ := ε⁻¹ * s
  have hτ : τ ∈ Icc (0 : ℝ) (ε⁻¹ * t₂) :=
    ⟨mul_nonneg (inv_nonneg.mpr hε.1.le) hs.1,
     mul_le_mul_of_nonneg_left hs.2 (inv_nonneg.mpr hε.1.le)⟩
  have hε3 : |ε ^ 3| ≤ 1 := by rw [abs_of_pos (pow_pos hε.1 3)]; exact pow_le_one₀ hε.1.le hε.2
  exact oneBody_unif_y0_int (hT_meas ε hε τ hτ.1) (hT_locFin ε hε τ hτ.1)
    (hL2_int ε hε τ hτ.1) (fun z ↦ hC_T ε hε z τ hτ)
    (R := Rb / ε + 1) (C := Cb * Cψ) (add_pos (div_pos hRb hε.1) zero_lt_one) (by positivity)
    ((continuous_const.fun_mul (hb_c.comp (continuous_const.fun_smul continuous_fst))).fun_mul
      (hψ_c.comp continuous_snd)).measurable
    (fun q _ hq ↦ by
      rw [hb_s (ε • q) (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
        exact (div_le_iff₀' hε.1).mp (by linarith)), mul_zero, zero_mul])
    (fun q v ↦ by
      rw [abs_mul, abs_mul, mul_assoc]
      calc |ε ^ 3| * (|b (ε • q)| * |ψ v|)
          ≤ 1 * (Cb * (Cψ * (1 + ‖v‖ ^ 3))) :=
            mul_le_mul hε3 (mul_le_mul (hb_bd _) (hψ_bd v) (abs_nonneg _) hCb)
              (by positivity) zero_le_one
        _ = Cb * Cψ * (1 + ‖v‖ ^ 3) := by ring)

private lemma rescaled_deriv_localEq {Φ' : ℝ → ℝ}
    {μ : ℝ → Measure PhaseConfig} {T : ℝ → ℝ → PhaseConfig → PhaseConfig}
    {ν_eq : ℝ → Space3 → ℝ → Measure PhaseConfig}
    {ρ : ℝ → Space3 → ℝ} {u : ℝ → Space3 → Space3} {e : ℝ → Space3 → ℝ}
    (hLE : IsLocalEquilibrium μ T (fun _ ↦ phaseConfigLiouville Φ') (fun _ ↦ phaseConfigShift)
      ν_eq IsSmoothLocalObservable ballParticleCount ballKineticEnergy ρ u e)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂_pos : 0 < t₂)
    (g : ℝ → PhaseConfig → ℝ) (hg : ∀ ε ∈ Ioc (0 : ℝ) 1, IsSmoothLocalObservable (g ε))
    (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) (s : ℝ) (hs : s ∈ Icc t₁ t₂) :
    HasDerivAt (fun s' ↦ ∫ ω, g ε (T ε (ε⁻¹ * s') ω) ∂(μ ε))
      (ε⁻¹ * ∫ ω, (-phaseConfigLiouville Φ' (g ε)) (T ε (ε⁻¹ * s) ω) ∂(μ ε)) s := by
  let τ := ε⁻¹ * s
  have hτ : τ ∈ Icc (0 : ℝ) (ε⁻¹ * t₂) :=
    ⟨mul_nonneg (inv_nonneg.mpr hε.1.le) (ht₁.trans hs.1),
     mul_le_mul_of_nonneg_left hs.2 (inv_nonneg.mpr hε.1.le)⟩
  have hcomp := (hLE.2.1 ε hε t₂ ht₂_pos (g ε) (hg ε hε) τ hτ).2.2.comp s
    ((hasDerivAt_id s).const_mul ε⁻¹)
  refine hcomp.congr_deriv ?_
  dsimp only [Function.comp_apply, id_eq, mul_one, τ]
  simp only [Pi.neg_apply, integral_neg]; ring

private lemma coord_mul_bd (α β : Fin 3) (v : Space3) : |v α * v β| ≤ 1 * (1 + ‖v‖ ^ 3) := by
  rw [one_mul, abs_mul]
  exact (mul_le_mul (abs_coord3_ecw v α) (abs_coord3_ecw v β) (abs_nonneg _)
    (norm_nonneg _)).trans (by simpa [sq] using norm_sq_le_one_add_cube_ecw v)

private lemma fderiv_coord_mul_bd (α β : Fin 3) (v : Space3) :
    ‖fderiv ℝ (fun w : Space3 ↦ w α * w β) v‖ ≤ 1 * (1 + ‖v‖ ^ 2) := by
  have hα : HasFDerivAt (fun w : Space3 ↦ w α)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) α) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) α).hasFDerivAt
  have hβ : HasFDerivAt (fun w : Space3 ↦ w β)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) β) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) β).hasFDerivAt
  have hd : HasFDerivAt (fun w : Space3 ↦ w α * w β)
      ((v β) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) α) +
        (v α) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) β)) v := by
    simpa only [add_comm] using hα.fun_mul hβ
  rw [hd.fderiv, one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Real.norm_eq_abs]
  change |v β * w α + v α * w β| ≤ (1 + ‖v‖ ^ 2) * ‖w‖
  have h1 := abs_add_le (v β * w α) (v α * w β)
  have ha1 : |v β * w α| ≤ ‖v‖ * ‖w‖ := by
    rw [abs_mul]; exact mul_le_mul (abs_coord3_ecw v β) (abs_coord3_ecw w α)
      (abs_nonneg _) (norm_nonneg _)
  have ha2 : |v α * w β| ≤ ‖v‖ * ‖w‖ := by
    rw [abs_mul]; exact mul_le_mul (abs_coord3_ecw v α) (abs_coord3_ecw w β)
      (abs_nonneg _) (norm_nonneg _)
  nlinarith [sq_nonneg (‖v‖ - 1), norm_nonneg w]

private lemma half_norm_sq_mul_coord_bd (α : Fin 3) (v : Space3) :
    |(1 / 2 : ℝ) * (‖v‖ ^ 2 * v α)| ≤ (3 / 2 : ℝ) * (1 + ‖v‖ ^ 3) := by
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (sq_nonneg _)]
  have hc := mul_le_mul_of_nonneg_left (abs_coord3_ecw v α) (sq_nonneg ‖v‖)
  nlinarith [show ‖v‖ ^ 2 * ‖v‖ = ‖v‖ ^ 3 by ring, pow_nonneg (norm_nonneg v) 3]

private lemma fderiv_half_norm_sq_mul_coord_bd (α : Fin 3) (v : Space3) :
    ‖fderiv ℝ (fun w : Space3 ↦ (1 / 2 : ℝ) * (‖w‖ ^ 2 * w α)) v‖ ≤
      (3 / 2 : ℝ) * (1 + ‖v‖ ^ 2) := by
  have hn : HasFDerivAt (fun w : Space3 ↦ ‖w‖ ^ 2) (2 • innerSL ℝ v) v :=
    (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have hα : HasFDerivAt (fun w : Space3 ↦ w α)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) α) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) α).hasFDerivAt
  have hd : HasFDerivAt (fun w : Space3 ↦ (1 / 2 : ℝ) * (‖w‖ ^ 2 * w α))
      ((1 / 2 : ℝ) • ((‖v‖ ^ 2) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) α) +
        (v α) • (2 • innerSL ℝ v))) v := by
    simpa only [add_comm] using (hn.fun_mul hα).const_mul (1 / 2 : ℝ)
  rw [hd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, two_smul,
    innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs]
  change |(1 / 2 : ℝ) * (‖v‖ ^ 2 * w α + v α * (⟪v, w⟫_ℝ + ⟪v, w⟫_ℝ))| ≤
    (3 / 2 : ℝ) * (1 + ‖v‖ ^ 2) * ‖w‖
  have h1 := abs_add_le (‖v‖ ^ 2 * w α) (v α * (⟪v, w⟫_ℝ + ⟪v, w⟫_ℝ))
  have ha1 : |‖v‖ ^ 2 * w α| ≤ ‖v‖ ^ 2 * ‖w‖ := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (abs_coord3_ecw w α) (sq_nonneg _)
  have ha2 : |v α * (⟪v, w⟫_ℝ + ⟪v, w⟫_ℝ)| ≤ 2 * ‖v‖ ^ 2 * ‖w‖ := by
    rw [abs_mul, show ⟪v, w⟫_ℝ + ⟪v, w⟫_ℝ = 2 * ⟪v, w⟫_ℝ by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |v α| * (2 * |⟪v, w⟫_ℝ|) ≤ ‖v‖ * (2 * (‖v‖ * ‖w‖)) :=
          mul_le_mul (abs_coord3_ecw v α) (mul_le_mul_of_nonneg_left
            (abs_real_inner_le_norm v w) (by norm_num)) (by positivity) (norm_nonneg _)
      _ = 2 * ‖v‖ ^ 2 * ‖w‖ := by ring
  calc |(1 / 2 : ℝ) * (‖v‖ ^ 2 * w α + v α * (⟪v, w⟫_ℝ + ⟪v, w⟫_ℝ))|
      = (1 / 2 : ℝ) * |‖v‖ ^ 2 * w α + v α * (⟪v, w⟫_ℝ + ⟪v, w⟫_ℝ)| := by
        rw [abs_mul, abs_of_pos (by norm_num)]
    _ ≤ (1 / 2 : ℝ) * (3 * ‖v‖ ^ 2 * ‖w‖) := by linarith
    _ = (3 / 2 : ℝ) * ‖v‖ ^ 2 * ‖w‖ := by ring
    _ ≤ (3 / 2 : ℝ) * (1 + ‖v‖ ^ 2) * ‖w‖ := by gcongr; linarith

private lemma exists_fderiv_sup_bound_wb {φ : Space3 → ℝ} {R_φ : ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ_supp : ∀ x, R_φ ≤ ‖x‖ → φ x = 0) :
    ∃ C ≥ 0, ∀ y, ‖fderiv ℝ φ y‖ ≤ C :=
  exists_sup_bound_cpt (hφ.continuous_fderiv (by norm_num))
    fun y (hy : R_φ + 1 ≤ ‖y‖) ↦ by
      have hev : φ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show R_φ < ‖y‖ by linarith)] with z hz using hφ_supp z hz.le
      rw [hev.fderiv_eq, fderiv_const_apply]

private lemma abs_fderiv_single_le_wb {φ : Space3 → ℝ} {C : ℝ}
    (hbd : ∀ y, ‖fderiv ℝ φ y‖ ≤ C) (α : Fin 3) (y : Space3) :
    |fderiv ℝ φ y (EuclideanSpace.single α (1 : ℝ))| ≤ C := by
  have h1 : ‖fderiv ℝ φ y (EuclideanSpace.single α (1 : ℝ))‖ ≤
      ‖fderiv ℝ φ y‖ * ‖EuclideanSpace.single α (1 : ℝ)‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have h2 : ‖EuclideanSpace.single α (1 : ℝ)‖ = 1 := by simp
  rw [h2, mul_one, Real.norm_eq_abs] at h1
  exact h1.trans (hbd y)

private lemma testGrad_props_wb {φ : Space3 → ℝ} {R_φ C_dφ : ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ_supp : ∀ y, R_φ ≤ ‖y‖ → φ y = 0) (hdφ_bd : ∀ y, ‖fderiv ℝ φ y‖ ≤ C_dφ)
    {a : Fin 3 → Space3 → ℝ}
    (ha : ∀ α y, a α y = fderiv ℝ φ y (EuclideanSpace.single α (1 : ℝ))) :
    (∀ α : Fin 3, Continuous (a α)) ∧
    (∀ (α : Fin 3) y, R_φ + 1 ≤ ‖y‖ → a α y = 0) ∧
    (∀ (α : Fin 3) y, |a α y| ≤ C_dφ) := by
  have hae : a = fun α y ↦ fderiv ℝ φ y (EuclideanSpace.single α (1 : ℝ)) :=
    funext fun α ↦ funext (ha α)
  subst hae
  exact ⟨fun α ↦ contDiff_fderiv_single hφ α, fun α _ hy ↦ fderiv_single_zero_outside hφ_supp α hy,
    fun α ↦ abs_fderiv_single_le_wb hdφ_bd α⟩

private lemma localEquilibrium_weak_euler_mass {Φ Φ' : ℝ → ℝ} {R₀ : ℝ}
    (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀) {P_eq : ℝ → Space3 → ℝ → ℝ}
    {ν_eq : ℝ → Space3 → ℝ → Measure PhaseConfig} {Ω_dom : ℝ × Space3 × ℝ → Prop}
    (hGibbs : IsGibbsPhaseMeasure Φ Φ' P_eq ν_eq Ω_dom)
    {μ : ℝ → Measure PhaseConfig} {T : ℝ → ℝ → PhaseConfig → PhaseConfig}
    {ρ : ℝ → Space3 → ℝ} {u : ℝ → Space3 → Space3} {e : ℝ → Space3 → ℝ}
    (hΩ : ∀ s x, 0 ≤ s → Ω_dom (ρ s x, u s x, e s x))
    (hLE : IsLocalEquilibrium μ T (fun _ ↦ phaseConfigLiouville Φ') (fun _ ↦ phaseConfigShift)
      ν_eq IsSmoothLocalObservable ballParticleCount ballKineticEnergy ρ u e)
    (hT_meas : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ ≥ 0, AEMeasurable (T ε τ) (μ ε))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂_lt : t₁ < t₂)
    {φ : Space3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ((∫ x : Space3, φ x * ρ t₂ x) - ∫ x : Space3, φ x * ρ t₁ x =
      ∫ s in t₁..t₂, ∫ x : Space3, ∑ α : Fin 3,
        fderiv ℝ φ x (EuclideanSpace.single α 1) * (ρ s x * u s x α)) := by
  have ht₁₂ := ht₁₂_lt.le
  have ht₂_pos : 0 < t₂ := lt_of_le_of_lt ht₁ ht₁₂_lt
  obtain ⟨R_φ, hRφ, hφ_supp⟩ := exists_radius_zero_out hφc
  obtain ⟨C_dφ, hCdφ, hdφ_bd⟩ := exists_fderiv_sup_bound_wb hφ hφ_supp
  obtain ⟨hT_locFin, hL2_int, hC_T_fam⟩ := isLocalEquilibrium_L2_locFin hLE hT_meas
  obtain ⟨C_T, hC_T⟩ := hC_T_fam t₂ ht₂_pos
  let a (α : Fin 3) : Space3 → ℝ := fun y ↦ fderiv ℝ φ y (EuclideanSpace.single α (1 : ℝ))
  obtain ⟨ha_c, ha_s, ha_bd⟩ := testGrad_props_wb hφ hφ_supp hdφ_bd (a := a) fun _ _ ↦ rfl
  have h_l := smeared_oneBody_bound_and_tendsto hLE hT_meas ht₂_pos
    hφ.continuous hRφ hφ_supp contDiff_const zero_le_one
    (fun v ↦ by rw [abs_one, one_mul]; linarith [pow_nonneg (norm_nonneg v) 3])
    (fun v ↦ by rw [fderiv_const_apply, norm_zero, one_mul]; positivity)
  have h_r (α : Fin 3) := smeared_oneBody_bound_and_tendsto hLE hT_meas ht₂_pos
    (ha_c α) (by linarith) (ha_s α) (contDiff_coord3_ecw α) zero_le_one
    (fun v ↦ by rw [one_mul]; exact (abs_coord3_ecw v α).trans (norm_le_one_add_cube_ecw v))
    fun v ↦ by
      change ‖fderiv ℝ (fun w : Space3 ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) α) w) v‖ ≤ _
      rw [(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) α).hasFDerivAt.fderiv, one_mul]
      exact (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
        simpa using abs_coord3_ecw w α).trans (by linarith [sq_nonneg ‖v‖])
  choose M_m hMm_nn hMm_bd using fun α ↦ (h_r α).1
  have hrhs_eq : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Icc t₁ t₂,
      ε⁻¹ * ∫ ω, (-phaseConfigLiouville Φ' (smearedMassObs ε φ)) (T ε (ε⁻¹ * s) ω) ∂(μ ε) =
      ∑ α : Fin 3, ∫ ω, oneBodyObs (fun p ↦ ε ^ 3 * a α (ε • p.1) * p.2 α)
        (T ε (ε⁻¹ * s) ω) ∂(μ ε) := fun ε hε s hs ↦ by
    have : IsProbabilityMeasure (μ ε) := hLE.1 ε hε
    have hi : ∀ α : Fin 3, Integrable (fun ω ↦ oneBodyObs
        (fun p ↦ ε ^ 3 * a α (ε • p.1) * p.2 α) (T ε (ε⁻¹ * s) ω)) (μ ε) := fun α ↦
      scaled_1b_int hLE hT_meas hT_locFin hL2_int hC_T ε hε s ⟨ht₁.trans hs.1, hs.2⟩ (ha_c α)
        (by linarith) hCdφ (ha_s α) (ha_bd α) (contDiff_coord3_ecw α).continuous zero_le_one
        fun v ↦ by rw [one_mul]; exact (abs_coord3_ecw v α).trans (norm_le_one_add_cube_ecw v)
    have hae : (fun ω ↦ (-phaseConfigLiouville Φ' (smearedMassObs ε φ)) (T ε (ε⁻¹ * s) ω)) =ᵐ[μ ε]
        fun ω ↦ ε * ∑ α : Fin 3, oneBodyObs (fun p ↦ ε ^ 3 * a α (ε • p.1) * p.2 α)
          (T ε (ε⁻¹ * s) ω) := by
      filter_upwards [hT_locFin ε hε (ε⁻¹ * s)
        (mul_nonneg (inv_nonneg.mpr hε.1.le) (ht₁.trans hs.1))] with ω hω
      dsimp only [Pi.neg_apply]
      rw [irving_kirkwood_mass hΦ hω hε.1 hφ hφc]; congr 1
      let Λ := Metric.ball (0 : Space3) ((R_φ + 1) / ε + 1)
      have hss : ∀ α : Fin 3, Summable fun p : (T ε (ε⁻¹ * s) ω).pts ↦
          ε ^ 3 * a α (ε • p.1.1) * p.1.2 α := fun α ↦ by
        have hfin : {p : (T ε (ε⁻¹ * s) ω).pts | p.1.1 ∈ Λ}.Finite :=
          Set.Finite.of_finite_image (f := Subtype.val)
            ((isSpatiallyLocallyFinite_iff.mp hω Metric.isBounded_ball).subset
              (by rintro _ ⟨p, hp, rfl⟩; exact ⟨p.2, hp, trivial⟩)) Subtype.val_injective.injOn
        refine summable_of_ne_finset_zero (s := hfin.toFinset) fun p hp ↦ ?_
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
        dsimp only [Λ] at hp
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hp
        rw [ha_s α (ε • p.1.1) (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
          exact (div_le_iff₀' hε.1).mp (by linarith)), mul_zero, zero_mul]
      simp only [oneBodyObs_def, Fin.sum_univ_three]
      rw [← (((hss 0).hasSum.add (hss 1).hasSum).add (hss 2).hasSum).tsum_eq]
      refine tsum_congr fun p ↦ ?_; simp only [a]; ring
    rw [integral_congr_ae hae, integral_const_mul,
      integral_finsetSum Finset.univ (fun α _ ↦ hi α)]
    field_simp [hε.1.ne']
  have hweak := weak_euler_of_ftc_dct ht₁₂
    (lhs := fun ε s ↦ ∫ ω, smearedMassObs ε φ (T ε (ε⁻¹ * s) ω) ∂(μ ε))
    (rhs := fun ε s ↦ ε⁻¹ * ∫ ω, (-phaseConfigLiouville Φ' (smearedMassObs ε φ))
      (T ε (ε⁻¹ * s) ω) ∂(μ ε))
    (lhs_lim := fun s ↦ ∫ x : Space3, φ x * ρ s x)
    (rhs_lim := fun s ↦ ∑ α : Fin 3, ∫ x : Space3, a α x * (ρ s x * u s x α))
    (M := ∑ α : Fin 3, M_m α)
    (fun ε hε s hs ↦ rescaled_deriv_localEq hLE ht₁ ht₂_pos (fun ε' ↦ smearedMassObs ε' φ)
      (fun ε' hε' ↦ isSmoothLocalObservable_smearedMassObs hε'.1 hφ hφc) ε hε s hs)
    (fun ε hε s hs ↦ by
      rw [hrhs_eq ε hε s hs]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦
        hMm_bd α ε hε s ⟨ht₁.trans hs.1, hs.2⟩))
    (by
      have hlim : (∫ x : Space3, φ x * ∫ ω, oneBodyObs (fun p' ↦ chi3 (-p'.1) * 1) ω
          ∂(ν_eq (ρ t₁ x) (u t₁ x) (e t₁ x))) = ∫ x : Space3, φ x * ρ t₁ x := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only; simp only [mul_one]
        rw [gibbs_mass_expectation hGibbs (hΩ t₁ x ht₁)
          chi3_contDiff chi3_hasCompactSupport chi3_integral]
      rw [← hlim]
      refine (h_l.2 t₁ ⟨ht₁, ht₁₂⟩).congr' (Eventually.of_forall fun ε ↦ ?_)
      simp only [smearedMassObs_def, pairLocalObs_def, twoBodyObs_def, Pi.zero_apply, tsum_zero,
        mul_zero, add_zero, mul_one])
    (by
      have hlim : (∫ x : Space3, φ x * ∫ ω, oneBodyObs (fun p' ↦ chi3 (-p'.1) * 1) ω
          ∂(ν_eq (ρ t₂ x) (u t₂ x) (e t₂ x))) = ∫ x : Space3, φ x * ρ t₂ x := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only; simp only [mul_one]
        rw [gibbs_mass_expectation hGibbs (hΩ t₂ x ht₂_pos.le)
          chi3_contDiff chi3_hasCompactSupport chi3_integral]
      rw [← hlim]
      refine (h_l.2 t₂ ⟨ht₁.trans ht₁₂, le_rfl⟩).congr' (Eventually.of_forall fun ε ↦ ?_)
      simp only [smearedMassObs_def, pairLocalObs_def, twoBodyObs_def, Pi.zero_apply, tsum_zero,
        mul_zero, add_zero, mul_one])
    (fun s hs ↦ by
      have h012 : ∀ α : Fin 3, Tendsto (fun ε ↦ ∫ ω, oneBodyObs
          (fun p ↦ ε ^ 3 * a α (ε • p.1) * p.2 α) (T ε (ε⁻¹ * s) ω) ∂(μ ε)) (𝓝[>] 0)
          (𝓝 (∫ x : Space3, a α x * (ρ s x * u s x α))) := fun α ↦ by
        have hlim : (∫ x : Space3, a α x * ∫ ω, oneBodyObs (fun p' ↦ chi3 (-p'.1) * p'.2 α) ω
            ∂(ν_eq (ρ s x) (u s x) (e s x))) = ∫ x : Space3, a α x * (ρ s x * u s x α) := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [gibbs_momentum_expectation hGibbs (hΩ s x (ht₁.trans hs.1))
            chi3_contDiff chi3_hasCompactSupport chi3_integral α]
        rw [← hlim]
        exact (h_r α).2 s ⟨ht₁.trans hs.1, hs.2⟩
      have hsum : Tendsto (fun ε ↦ ∑ α : Fin 3, ∫ ω, oneBodyObs
          (fun p ↦ ε ^ 3 * a α (ε • p.1) * p.2 α) (T ε (ε⁻¹ * s) ω) ∂(μ ε)) (𝓝[>] 0)
          (𝓝 (∑ α : Fin 3, ∫ x : Space3, a α x * (ρ s x * u s x α))) := by
        simpa only [Fin.sum_univ_three] using (((h012 0).add (h012 1)).add (h012 2))
      exact hsum.congr' (Filter.mem_of_superset (Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))
        fun ε hε ↦ (hrhs_eq ε hε s hs).symm))
  rw [hweak]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht₁₂] at hs
  have hi_sum : ∀ α : Fin 3, Integrable (fun x : Space3 ↦ a α x * (ρ s x * u s x α)) volume :=
    fun α ↦ by
      have hc_s : Continuous fun x : Space3 ↦ a α x * (ρ s x * u s x α) := by
        have hρu : Continuous fun x : Space3 ↦ (ρ s x, u s x, e s x) :=
          hLE.2.2.1.comp_continuous (continuous_const.prodMk continuous_id)
            fun x ↦ ⟨ht₁.trans hs.1, mem_univ x⟩
        exact (ha_c α).fun_mul ((continuous_fst.comp hρu).fun_mul
          ((contDiff_coord3_ecw α).continuous.comp
            (continuous_fst.comp (continuous_snd.comp hρu))))
      refine hc_s.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Space3) (R_φ + 1)) fun x hx ↦ ?_)
      by_contra hxb; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxb
      exact hx (by dsimp only; rw [ha_s α x hxb.le, zero_mul])
  exact (integral_finsetSum Finset.univ fun α _ ↦ hi_sum α).symm

private lemma localEquilibrium_weak_euler_momentum {Φ Φ' : ℝ → ℝ} {R₀ : ℝ}
    (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀) {P_eq : ℝ → Space3 → ℝ → ℝ}
    {ν_eq : ℝ → Space3 → ℝ → Measure PhaseConfig} {Ω_dom : ℝ × Space3 × ℝ → Prop}
    (hGibbs : IsGibbsPhaseMeasure Φ Φ' P_eq ν_eq Ω_dom)
    {μ : ℝ → Measure PhaseConfig} {T : ℝ → ℝ → PhaseConfig → PhaseConfig}
    {ρ : ℝ → Space3 → ℝ} {u : ℝ → Space3 → Space3} {e : ℝ → Space3 → ℝ}
    (hΩ : ∀ s x, 0 ≤ s → Ω_dom (ρ s x, u s x, e s x))
    (hLE : IsLocalEquilibrium μ T (fun _ ↦ phaseConfigLiouville Φ') (fun _ ↦ phaseConfigShift)
      ν_eq IsSmoothLocalObservable ballParticleCount ballKineticEnergy ρ u e)
    (hT_meas : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ ≥ 0, AEMeasurable (T ε τ) (μ ε))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂_lt : t₁ < t₂)
    {φ : Space3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (β : Fin 3) :
    ((∫ x : Space3, φ x * (ρ t₂ x * u t₂ x β)) - ∫ x : Space3, φ x * (ρ t₁ x * u t₁ x β) =
      ∫ s in t₁..t₂, ∫ x : Space3, ∑ α : Fin 3,
        fderiv ℝ φ x (EuclideanSpace.single α 1) *
          (ρ s x * u s x α * u s x β + (if α = β then P_eq (ρ s x) (u s x) (e s x) else 0))) := by
  have ht₁₂ := ht₁₂_lt.le
  have ht₂_pos : 0 < t₂ := lt_of_le_of_lt ht₁ ht₁₂_lt
  obtain ⟨R_φ, hRφ, hφ_supp⟩ := exists_radius_zero_out hφc
  obtain ⟨C_dφ, hCdφ, hdφ_bd⟩ := exists_fderiv_sup_bound_wb hφ hφ_supp
  have hR₀ := (isFiniteRangeSmoothPotential_iff.mp hΦ).1
  have hK_c := contDiff_pairForceKernel_ecw hΦ
  obtain ⟨C_K, hCK, hK_bd⟩ := exists_sup_bound_cpt hK_c.continuous fun ξ hξ ↦ by
    rw [pairForceKernel_def, ((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.1 _ hξ).2,
      zero_div, zero_smul]
  obtain ⟨hT_locFin, hL2_int, hC_T_fam⟩ := isLocalEquilibrium_L2_locFin hLE hT_meas
  obtain ⟨C_T, hC_T⟩ := hC_T_fam t₂ ht₂_pos
  let a (α : Fin 3) : Space3 → ℝ := fun y ↦ fderiv ℝ φ y (EuclideanSpace.single α (1 : ℝ))
  obtain ⟨ha_c, ha_s, ha_bd⟩ := testGrad_props_wb hφ hφ_supp hdφ_bd (a := a) fun _ _ ↦ rfl
  have h_l := smeared_oneBody_bound_and_tendsto hLE hT_meas ht₂_pos
    hφ.continuous hRφ hφ_supp (contDiff_coord3_ecw β) zero_le_one
    (fun v ↦ by rw [one_mul]; exact (abs_coord3_ecw v β).trans (norm_le_one_add_cube_ecw v))
    fun v ↦ by
      change ‖fderiv ℝ (fun w : Space3 ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) β) w) v‖ ≤ _
      rw [(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) β).hasFDerivAt.fderiv, one_mul]
      exact (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
        simpa using abs_coord3_ecw w β).trans (by linarith [sq_nonneg ‖v‖])
  have h_r1 (α : Fin 3) := smeared_oneBody_bound_and_tendsto hLE hT_meas ht₂_pos
    (ha_c α) (by linarith) (ha_s α) ((contDiff_coord3_ecw α).mul (contDiff_coord3_ecw β))
    zero_le_one (coord_mul_bd α β) (fderiv_coord_mul_bd α β)
  let W_mom (α : Fin 3) (u' : Fin 2 → Space3 × Space3) : ℝ :=
    ((u' 0).1 α - (u' 1).1 α) * pairForceKernel Φ' ((u' 0).1 - (u' 1).1) β
  have hW_c_mom (α : Fin 3) : Continuous (W_mom α) :=
    (((contDiff_coord3_ecw α).continuous.comp (continuous_fst.comp (continuous_apply 0))).fun_sub
      ((contDiff_coord3_ecw α).continuous.comp
        (continuous_fst.comp (continuous_apply 1)))).fun_mul
      ((contDiff_coord3_ecw β).continuous.comp (hK_c.continuous.comp
        ((continuous_fst.comp (continuous_apply 0)).fun_sub
          (continuous_fst.comp (continuous_apply 1)))))
  have hW_meas (α : Fin 3) : Measurable (W_mom α) := (hW_c_mom α).measurable
  have hW_supp (α : Fin 3) : ∀ u', R₀ ≤ ‖(u' 0).1 - (u' 1).1‖ → W_mom α u' = 0 := fun u' hd ↦ by
    dsimp only [W_mom]; rw [pairForceKernel_def,
      ((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.1 _ hd).2,
      zero_div, zero_smul, PiLp.zero_apply, mul_zero]
  have hW_bd (α : Fin 3) : ∀ u', |W_mom α u'| ≤ (R₀ * C_K) * (1 + ‖(u' 0).2‖ + ‖(u' 1).2‖) :=
    fun u' ↦ by
      dsimp only [W_mom]; by_cases hd : R₀ ≤ ‖(u' 0).1 - (u' 1).1‖
      · rw [pairForceKernel_def, ((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.1 _ hd).2,
          zero_div, zero_smul, PiLp.zero_apply, mul_zero, abs_zero]
        positivity
      · push Not at hd; rw [abs_mul]
        have hc1 : |(u' 0).1 α - (u' 1).1 α| ≤ R₀ := by
          simpa [PiLp.sub_apply] using (abs_coord3_ecw ((u' 0).1 - (u' 1).1) α).trans hd.le
        have hc2 : |pairForceKernel Φ' ((u' 0).1 - (u' 1).1) β| ≤ C_K :=
          (abs_coord3_ecw _ β).trans (by simpa [Real.norm_eq_abs] using hK_bd _)
        calc |(u' 0).1 α - (u' 1).1 α| * |pairForceKernel Φ' ((u' 0).1 - (u' 1).1) β|
            ≤ R₀ * C_K := mul_le_mul hc1 hc2 (abs_nonneg _) hR₀.le
          _ ≤ (R₀ * C_K) * (1 + ‖(u' 0).2‖ + ‖(u' 1).2‖) :=
            le_mul_of_one_le_right (by positivity)
              (by linarith [norm_nonneg (u' 0).2, norm_nonneg (u' 1).2])
  have h_r2 (α : Fin 3) := smeared_twoBody_seg_bound_and_tendsto hLE hT_meas
    ht₂_pos hφ (R_φ := R_φ) hRφ hφ_supp α hR₀ (hW_meas α)
    (by positivity) (fun _ _ _ _ _ ↦ by simp [W_mom, pairTuple_zero, pairTuple_one])
    (hW_supp α) (hW_bd α) (integral_chi3_pairForce_obs hΦ α β)
  choose M1 hM1_nn hM1_bd using fun α ↦ (h_r1 α).1
  choose M2 hM2_nn hM2_bd using fun α ↦ (h_r2 α).1
  have hrhs_eq : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Icc t₁ t₂,
      ε⁻¹ * ∫ ω, (-phaseConfigLiouville Φ' (smearedMomentumObs ε φ β))
        (T ε (ε⁻¹ * s) ω) ∂(μ ε) =
      ∑ α : Fin 3, ((∫ ω, oneBodyObs (fun p ↦ ε ^ 3 * a α (ε • p.1) * (p.2 α * p.2 β))
          (T ε (ε⁻¹ * s) ω) ∂(μ ε)) -
        ∫ ω, twoBodyObs (fun u' ↦ ε ^ 3 * segmentAvgPartial ε φ α (u' 0).1 (u' 1).1 *
          W_mom α u') (T ε (ε⁻¹ * s) ω) ∂(μ ε)) := fun ε hε s hs ↦ by
    have : IsProbabilityMeasure (μ ε) := hLE.1 ε hε
    let τ := ε⁻¹ * s
    have hτ : τ ∈ Icc (0 : ℝ) (ε⁻¹ * t₂) :=
      ⟨mul_nonneg (inv_nonneg.mpr hε.1.le) (ht₁.trans hs.1),
       mul_le_mul_of_nonneg_left hs.2 (inv_nonneg.mpr hε.1.le)⟩
    have hi1 (α : Fin 3) : Integrable (fun ω ↦ oneBodyObs
        (fun p ↦ ε ^ 3 * a α (ε • p.1) * (p.2 α * p.2 β)) (T ε τ ω)) (μ ε) :=
      scaled_1b_int hLE hT_meas hT_locFin hL2_int hC_T ε hε s ⟨ht₁.trans hs.1, hs.2⟩ (ha_c α)
        (by linarith) hCdφ (ha_s α) (ha_bd α)
        (((contDiff_coord3_ecw α).mul (contDiff_coord3_ecw β)).continuous) zero_le_one
        (coord_mul_bd α β)
    have hi2 (α : Fin 3) : Integrable (fun ω ↦ twoBodyObs
        (fun u' ↦ ε ^ 3 * segmentAvgPartial ε φ α (u' 0).1 (u' 1).1 * W_mom α u')
        (T ε τ ω)) (μ ε) := by
      have hm_seg : Continuous fun q : Space3 × Space3 ↦ segmentAvgPartial ε φ α q.1 q.2 := by
        simp only [segmentAvgPartial_def]
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
          (f := fun (q : Space3 × Space3) (t : ℝ) ↦ a α (ε • q.2 + (t * ε) • (q.1 - q.2)))
          ((ha_c α).comp ((continuous_const.fun_smul (continuous_snd.comp continuous_fst)).fun_add
            ((continuous_snd.fun_mul continuous_const).fun_smul
              ((continuous_fst.comp continuous_fst).fun_sub
                (continuous_snd.comp continuous_fst))))) 0 1
      have hε3 : |ε ^ 3| ≤ 1 := by rw [abs_of_pos (pow_pos hε.1 3)]; exact pow_le_one₀ hε.1.le hε.2
      exact twoBody_unif_y0_int (hT_meas ε hε τ hτ.1) (hT_locFin ε hε τ hτ.1)
        (hL2_int ε hε τ hτ.1) (fun z ↦ hC_T ε hε z τ hτ)
        (R := (R_φ + 1) / ε + R₀ + 1) (add_pos (add_pos (div_pos (by positivity) hε.1) hR₀)
          zero_lt_one) hR₀ (C := C_dφ * (R₀ * C_K)) (by positivity)
        ((continuous_const.fun_mul (hm_seg.comp
          ((continuous_fst.comp (continuous_apply 0)).prodMk
            (continuous_fst.comp (continuous_apply 1))))).fun_mul (hW_c_mom α)).measurable
        (fun u' hu' ↦ by
          by_cases hd : R₀ ≤ ‖(u' 0).1 - (u' 1).1‖
          · rw [hW_supp α u' hd, mul_zero]
          · push Not at hd
            have hseg0 : segmentAvgPartial ε φ α (u' 0).1 (u' 1).1 = 0 := by
              rw [segmentAvgPartial_def]
              refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans
                intervalIntegral.integral_zero
              rw [uIcc_of_le zero_le_one] at ht
              refine fderiv_single_zero_outside hφ_supp α ?_
              rcases hu' with h0 | h1
              · rw [show ε • (u' 1).1 + (t * ε) • ((u' 0).1 - (u' 1).1) =
                    ε • ((u' 0).1 - (1 - t) • ((u' 0).1 - (u' 1).1)) by
                  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
                  ring, norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
                have htri := norm_add_le ((u' 0).1 - (1 - t) • ((u' 0).1 - (u' 1).1))
                  ((1 - t) • ((u' 0).1 - (u' 1).1))
                rw [sub_add_cancel] at htri
                have hsm : ‖(1 - t) • ((u' 0).1 - (u' 1).1)‖ ≤ R₀ := by
                  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
                  nlinarith [ht.1, norm_nonneg ((u' 0).1 - (u' 1).1)]
                exact (div_le_iff₀' hε.1).mp (by linarith)
              · rw [show ε • (u' 1).1 + (t * ε) • ((u' 0).1 - (u' 1).1) =
                    ε • ((u' 1).1 + t • ((u' 0).1 - (u' 1).1)) by
                  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
                  ring, norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
                have htri := norm_add_le ((u' 1).1 + t • ((u' 0).1 - (u' 1).1))
                  (-(t • ((u' 0).1 - (u' 1).1)))
                rw [add_neg_cancel_right, norm_neg] at htri
                have hsm : ‖t • ((u' 0).1 - (u' 1).1)‖ ≤ R₀ := by
                  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
                  nlinarith [ht.2, norm_nonneg ((u' 0).1 - (u' 1).1)]
                exact (div_le_iff₀' hε.1).mp (by linarith)
            rw [hseg0, mul_zero, zero_mul])
        (fun u' ↦ by
          have hseg_bd : |segmentAvgPartial ε φ α (u' 0).1 (u' 1).1| ≤ C_dφ := by
            rw [segmentAvgPartial_def]
            have hc : Continuous fun t : ℝ ↦
                a α (ε • (u' 1).1 + (t * ε) • ((u' 0).1 - (u' 1).1)) :=
              (ha_c α).comp (by fun_prop)
            calc |∫ t in (0 : ℝ)..1, a α (ε • (u' 1).1 + (t * ε) • ((u' 0).1 - (u' 1).1))|
                ≤ ∫ t in (0 : ℝ)..1, ‖a α (ε • (u' 1).1 + (t * ε) • ((u' 0).1 - (u' 1).1))‖ := by
                  rw [← Real.norm_eq_abs]
                  exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
              _ ≤ ∫ _t in (0 : ℝ)..1, C_dφ := intervalIntegral.integral_mono_on zero_le_one
                  (hc.norm.intervalIntegrable 0 1) intervalIntegrable_const fun t _ ↦ ha_bd α _
              _ = C_dφ := by simp
          rw [abs_mul, abs_mul, mul_assoc]
          calc |ε ^ 3| * (|segmentAvgPartial ε φ α (u' 0).1 (u' 1).1| * |W_mom α u'|)
              ≤ 1 * (C_dφ * ((R₀ * C_K) * (1 + ‖(u' 0).2‖ + ‖(u' 1).2‖))) :=
                mul_le_mul hε3 (mul_le_mul hseg_bd (hW_bd α u') (abs_nonneg _) hCdφ)
                  (by positivity) zero_le_one
            _ = C_dφ * (R₀ * C_K) * (1 + ‖(u' 0).2‖ + ‖(u' 1).2‖) := by ring)
    have hae : (fun ω ↦ (-phaseConfigLiouville Φ' (smearedMomentumObs ε φ β)) (T ε τ ω)) =ᵐ[μ ε]
        fun ω ↦ ε * ∑ α : Fin 3, (oneBodyObs (fun p ↦ ε ^ 3 * a α (ε • p.1) *
            (p.2 α * p.2 β)) (T ε τ ω) -
          twoBodyObs (fun u' ↦ ε ^ 3 * segmentAvgPartial ε φ α (u' 0).1 (u' 1).1 *
            W_mom α u') (T ε τ ω)) := by
      filter_upwards [hT_locFin ε hε τ hτ.1] with ω hω
      dsimp only [Pi.neg_apply]
      rw [irving_kirkwood_momentum hΦ hω hε.1 hφ hφc β]; congr 1
      refine Finset.sum_congr rfl fun α _ ↦ ?_; congr 1
      simp only [twoBodyObs_def, W_mom]; congr 1; exact tsum_congr fun u ↦ by ring
    have hs012 : ∀ α : Fin 3,
        Integrable (fun ω ↦ oneBodyObs (fun p ↦ ε ^ 3 * a α (ε • p.1) * (p.2 α * p.2 β))
          (T ε τ ω) - twoBodyObs (fun u' ↦ ε ^ 3 * segmentAvgPartial ε φ α (u' 0).1 (u' 1).1 *
          W_mom α u') (T ε τ ω)) (μ ε) := fun α ↦ int_fun_sub (hi1 α) (hi2 α)
    rw [integral_congr_ae hae, integral_const_mul]
    simp_rw [Fin.sum_univ_three]
    rw [integral_add ((hs012 0).fun_add (hs012 1)) (hs012 2), integral_add (hs012 0) (hs012 1),
      integral_sub (hi1 0) (hi2 0), integral_sub (hi1 1) (hi2 1), integral_sub (hi1 2) (hi2 2),
      ← mul_assoc, inv_mul_cancel₀ hε.1.ne', one_mul]
  have hflux_int : ∀ s ∈ Icc t₁ t₂, ∀ α : Fin 3,
      Integrable (fun x : Space3 ↦ a α x *
        (ρ s x * u s x α * u s x β + (if α = β then P_eq (ρ s x) (u s x) (e s x) else 0)))
        volume := fun s hs α ↦ by
    have hi1 := integrable_nuEq_lim_oneBody hLE hT_meas
      (ht₁.trans hs.1) (ha_c α) (by linarith) (ha_s α)
      ((contDiff_coord3_ecw α).mul (contDiff_coord3_ecw β)) zero_le_one
      (coord_mul_bd α β) (fderiv_coord_mul_bd α β)
    have hi2 := integrable_nuEq_lim_twoBody hLE hT_meas
      (ht₁.trans hs.1) (ha_c α) (by linarith) (ha_s α) hR₀ (hW_meas α)
      (by positivity) (hW_supp α) (hW_bd α) (integral_chi3_pairForce_obs hΦ α β)
    refine (int_fun_sub hi1 hi2).congr (Eventually.of_forall fun x ↦ ?_)
    have h1i := chi3_1b_int hGibbs (hΩ s x (ht₁.trans hs.1))
      ((contDiff_coord3_ecw α).mul (contDiff_coord3_ecw β)) zero_le_one (coord_mul_bd α β)
    have hW_c : ContDiff ℝ 1 (W_mom α) :=
      (((contDiff_coord3_ecw α).comp (contDiff_pair_q_ecw 0)).sub
        ((contDiff_coord3_ecw α).comp (contDiff_pair_q_ecw 1))).mul
        ((contDiff_coord3_ecw β).comp ((contDiff_pairForceKernel_ecw hΦ).comp
          ((contDiff_pair_q_ecw 0).sub (contDiff_pair_q_ecw 1))))
    have h2i := chi3_2b_int hΦ hGibbs (hΩ s x (ht₁.trans hs.1)) hW_c
      (by positivity) (hW_supp α) (hW_bd α)
    dsimp only; rw [← mul_sub, ← integral_sub h1i h2i]
    have hst := gibbs_stress_expectation hΦ hGibbs (hΩ s x (ht₁.trans hs.1))
      chi3_contDiff chi3_hasCompactSupport chi3_integral α β
    have h2_eq : twoBodyObs (fun u ↦ chi3 (-(u 0).1) * W_mom α u) =
        twoBodyObs (fun u ↦ chi3 (-(u 0).1) * ((u 0).1 α - (u 1).1 α) *
          pairForceKernel Φ' ((u 0).1 - (u 1).1) β) := by
      ext ω; simp only [twoBodyObs_def, W_mom]; congr 1; exact tsum_congr fun _ ↦ by ring
    rw [h2_eq, hst]
  have hweak := weak_euler_of_ftc_dct ht₁₂
    (lhs := fun ε s ↦ ∫ ω, smearedMomentumObs ε φ β (T ε (ε⁻¹ * s) ω) ∂(μ ε))
    (rhs := fun ε s ↦ ε⁻¹ * ∫ ω, (-phaseConfigLiouville Φ' (smearedMomentumObs ε φ β))
      (T ε (ε⁻¹ * s) ω) ∂(μ ε))
    (lhs_lim := fun s ↦ ∫ x : Space3, φ x * (ρ s x * u s x β))
    (rhs_lim := fun s ↦ ∑ α : Fin 3, ∫ x : Space3, a α x * (ρ s x * u s x α * u s x β +
      (if α = β then P_eq (ρ s x) (u s x) (e s x) else 0)))
    (M := ∑ α : Fin 3, (M1 α + M2 α))
    (fun ε hε s hs ↦ rescaled_deriv_localEq hLE ht₁ ht₂_pos
      (fun ε' ↦ smearedMomentumObs ε' φ β)
      (fun ε' hε' ↦ isSmoothLocalObservable_smearedMomentumObs hε'.1 hφ hφc β) ε hε s hs)
    (fun ε hε s hs ↦ by
      rw [hrhs_eq ε hε s hs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
      exact (abs_sub _ _).trans (add_le_add (hM1_bd α ε hε s ⟨ht₁.trans hs.1, hs.2⟩)
        (hM2_bd α ε hε s ⟨ht₁.trans hs.1, hs.2⟩)))
    (by
      have hlim : (∫ x : Space3, φ x * ∫ ω, oneBodyObs (fun p' ↦ chi3 (-p'.1) * p'.2 β) ω
          ∂(ν_eq (ρ t₁ x) (u t₁ x) (e t₁ x))) =
          ∫ x : Space3, φ x * (ρ t₁ x * u t₁ x β) := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [gibbs_momentum_expectation hGibbs (hΩ t₁ x ht₁)
          chi3_contDiff chi3_hasCompactSupport chi3_integral β]
      rw [← hlim]
      refine (h_l.2 t₁ ⟨ht₁, ht₁₂⟩).congr' (Eventually.of_forall fun ε ↦ ?_)
      simp only [smearedMomentumObs_def, pairLocalObs_def, twoBodyObs_def, Pi.zero_apply,
        tsum_zero, mul_zero, add_zero])
    (by
      have hlim : (∫ x : Space3, φ x * ∫ ω, oneBodyObs (fun p' ↦ chi3 (-p'.1) * p'.2 β) ω
          ∂(ν_eq (ρ t₂ x) (u t₂ x) (e t₂ x))) =
          ∫ x : Space3, φ x * (ρ t₂ x * u t₂ x β) := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [gibbs_momentum_expectation hGibbs (hΩ t₂ x ht₂_pos.le)
          chi3_contDiff chi3_hasCompactSupport chi3_integral β]
      rw [← hlim]
      refine (h_l.2 t₂ ⟨ht₁.trans ht₁₂, le_rfl⟩).congr' (Eventually.of_forall fun ε ↦ ?_)
      simp only [smearedMomentumObs_def, pairLocalObs_def, twoBodyObs_def, Pi.zero_apply,
        tsum_zero, mul_zero, add_zero])
    (fun s hs ↦ by
      have hlim_α : ∀ α : Fin 3,
          Tendsto (fun ε ↦ (∫ ω, oneBodyObs (fun p ↦ ε ^ 3 * a α (ε • p.1) *
              (p.2 α * p.2 β)) (T ε (ε⁻¹ * s) ω) ∂(μ ε)) -
            ∫ ω, twoBodyObs (fun u' ↦ ε ^ 3 * segmentAvgPartial ε φ α (u' 0).1 (u' 1).1 *
              W_mom α u') (T ε (ε⁻¹ * s) ω) ∂(μ ε)) (𝓝[>] 0)
            (𝓝 (∫ x : Space3, a α x * (ρ s x * u s x α * u s x β +
              (if α = β then P_eq (ρ s x) (u s x) (e s x) else 0)))) := fun α ↦ by
        have ht := ((h_r1 α).2 s ⟨ht₁.trans hs.1, hs.2⟩).sub
          ((h_r2 α).2 s ⟨ht₁.trans hs.1, hs.2⟩)
        have hi_x1 := integrable_nuEq_lim_oneBody hLE hT_meas
          (ht₁.trans hs.1) (ha_c α) (by linarith) (ha_s α)
          ((contDiff_coord3_ecw α).mul (contDiff_coord3_ecw β)) zero_le_one
          (coord_mul_bd α β) (fderiv_coord_mul_bd α β)
        have hi_x2 := integrable_nuEq_lim_twoBody hLE hT_meas
          (ht₁.trans hs.1) (ha_c α) (by linarith) (ha_s α) hR₀ (hW_meas α)
          (by positivity) (hW_supp α) (hW_bd α) (integral_chi3_pairForce_obs hΦ α β)
        have hlim :
            (∫ x : Space3, a α x * ∫ ω, oneBodyObs (fun p' ↦ chi3 (-p'.1) *
                (p'.2 α * p'.2 β)) ω ∂(ν_eq (ρ s x) (u s x) (e s x))) -
              ∫ x : Space3, a α x * ∫ ω, twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * W_mom α u')
                ω ∂(ν_eq (ρ s x) (u s x) (e s x)) =
            ∫ x : Space3, a α x * (ρ s x * u s x α * u s x β +
              (if α = β then P_eq (ρ s x) (u s x) (e s x) else 0)) := by
          have hi_x2' : Integrable (fun x ↦ a α x * ∫ ω, twoBodyObs
              (fun u' ↦ chi3 (-(u' 0).1) * W_mom α u') ω ∂(ν_eq (ρ s x) (u s x) (e s x)))
              volume := hi_x2
          rw [← integral_sub hi_x1 hi_x2']
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          have h1i := chi3_1b_int hGibbs (hΩ s x (ht₁.trans hs.1))
            ((contDiff_coord3_ecw α).mul (contDiff_coord3_ecw β)) zero_le_one (coord_mul_bd α β)
          have hW_c : ContDiff ℝ 1 (W_mom α) :=
            (((contDiff_coord3_ecw α).comp (contDiff_pair_q_ecw 0)).sub
              ((contDiff_coord3_ecw α).comp (contDiff_pair_q_ecw 1))).mul
              ((contDiff_coord3_ecw β).comp ((contDiff_pairForceKernel_ecw hΦ).comp
                ((contDiff_pair_q_ecw 0).sub (contDiff_pair_q_ecw 1))))
          have h2i := chi3_2b_int hΦ hGibbs (hΩ s x (ht₁.trans hs.1)) hW_c
            (by positivity) (hW_supp α) (hW_bd α)
          dsimp only
          rw [← mul_sub, ← integral_sub h1i h2i]
          have hst := gibbs_stress_expectation hΦ hGibbs (hΩ s x (ht₁.trans hs.1))
            chi3_contDiff chi3_hasCompactSupport chi3_integral α β
          have h2_eq : twoBodyObs (fun u ↦ chi3 (-(u 0).1) * W_mom α u) =
              twoBodyObs (fun u ↦ chi3 (-(u 0).1) * ((u 0).1 α - (u 1).1 α) *
                pairForceKernel Φ' ((u 0).1 - (u 1).1) β) := by
            ext ω; simp only [twoBodyObs_def, W_mom]; congr 1; exact tsum_congr fun _ ↦ by ring
          rw [h2_eq, hst]
        rw [← hlim]; exact ht
      have hsum : Tendsto (fun ε ↦ ∑ α : Fin 3, ((∫ ω, oneBodyObs (fun p ↦ ε ^ 3 * a α (ε • p.1) *
            (p.2 α * p.2 β)) (T ε (ε⁻¹ * s) ω) ∂(μ ε)) -
          ∫ ω, twoBodyObs (fun u' ↦ ε ^ 3 * segmentAvgPartial ε φ α (u' 0).1 (u' 1).1 *
            W_mom α u') (T ε (ε⁻¹ * s) ω) ∂(μ ε))) (𝓝[>] 0)
          (𝓝 (∑ α : Fin 3, ∫ x : Space3, a α x * (ρ s x * u s x α * u s x β +
            (if α = β then P_eq (ρ s x) (u s x) (e s x) else 0)))) := by
        simpa only [Fin.sum_univ_three] using (((hlim_α 0).add (hlim_α 1)).add (hlim_α 2))
      exact hsum.congr' (Filter.mem_of_superset (Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))
        fun ε hε ↦ (hrhs_eq ε hε s hs).symm))
  rw [hweak]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht₁₂] at hs
  exact (integral_finsetSum Finset.univ fun α _ ↦ hflux_int s hs α).symm

private lemma localEquilibrium_weak_euler_energy {Φ Φ' : ℝ → ℝ} {R₀ : ℝ}
    (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀) {P_eq : ℝ → Space3 → ℝ → ℝ}
    {ν_eq : ℝ → Space3 → ℝ → Measure PhaseConfig} {Ω_dom : ℝ × Space3 × ℝ → Prop}
    (hGibbs : IsGibbsPhaseMeasure Φ Φ' P_eq ν_eq Ω_dom)
    {μ : ℝ → Measure PhaseConfig} {T : ℝ → ℝ → PhaseConfig → PhaseConfig}
    {ρ : ℝ → Space3 → ℝ} {u : ℝ → Space3 → Space3} {e : ℝ → Space3 → ℝ}
    (hΩ : ∀ s x, 0 ≤ s → Ω_dom (ρ s x, u s x, e s x))
    (hLE : IsLocalEquilibrium μ T (fun _ ↦ phaseConfigLiouville Φ') (fun _ ↦ phaseConfigShift)
      ν_eq IsSmoothLocalObservable ballParticleCount ballKineticEnergy ρ u e)
    (hT_meas : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ ≥ 0, AEMeasurable (T ε τ) (μ ε))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂_lt : t₁ < t₂)
    {φ : Space3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ((∫ x : Space3, φ x * e t₂ x) - ∫ x : Space3, φ x * e t₁ x =
      ∫ s in t₁..t₂, ∫ x : Space3, ∑ α : Fin 3,
        fderiv ℝ φ x (EuclideanSpace.single α 1) *
          ((e s x + P_eq (ρ s x) (u s x) (e s x)) * u s x α)) := by
  have ht₁₂ := ht₁₂_lt.le
  have ht₂_pos : 0 < t₂ := lt_of_le_of_lt ht₁ ht₁₂_lt
  obtain ⟨R_φ, hRφ, hφ_supp⟩ := exists_radius_zero_out hφc
  obtain ⟨C_φ, hCφ, hφ_bd⟩ := exists_sup_bound_cpt hφ.continuous hφ_supp
  obtain ⟨C_dφ, hCdφ, hdφ_bd⟩ := exists_fderiv_sup_bound_wb hφ hφ_supp
  have hR₀ := (isFiniteRangeSmoothPotential_iff.mp hΦ).1
  have hΦ_c := (isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.2
  have hK_c := contDiff_pairForceKernel_ecw hΦ
  obtain ⟨C_Φ, hCΦ, hΦ_bd⟩ := exists_sup_bound_cpt hΦ_c.continuous
    fun ξ hξ ↦ ((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.1 _ hξ).1
  obtain ⟨C_K, hCK, hK_bd⟩ := exists_sup_bound_cpt hK_c.continuous fun ξ hξ ↦ by
    rw [pairForceKernel_def, ((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.1 _ hξ).2,
      zero_div, zero_smul]
  obtain ⟨hT_locFin, hL2_int, hC_T_fam⟩ := isLocalEquilibrium_L2_locFin hLE hT_meas
  obtain ⟨C_T, hC_T⟩ := hC_T_fam t₂ ht₂_pos
  let a (α : Fin 3) : Space3 → ℝ := fun y ↦ fderiv ℝ φ y (EuclideanSpace.single α (1 : ℝ))
  obtain ⟨ha_c, ha_s, ha_bd⟩ := testGrad_props_wb hφ hφ_supp hdφ_bd (a := a) fun _ _ ↦ rfl
  have h_l1 := smeared_oneBody_bound_and_tendsto hLE hT_meas ht₂_pos
    hφ.continuous hRφ hφ_supp (contDiff_const.mul (contDiff_norm_sq ℝ)) (C_ψ := 1 / 2)
    (by norm_num)
    (fun v ↦ by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (norm_sq_le_one_add_cube_ecw v) (by norm_num))
    fun v ↦ by
      have hd : HasFDerivAt (fun w : Space3 ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)
          ((1 / 2 : ℝ) • (2 • innerSL ℝ v)) v :=
        (hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (1 / 2 : ℝ)
      rw [hd.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      simp only [FunLike.coe_smul, Pi.smul_apply, two_smul, FunLike.coe_add, Pi.add_apply,
        innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs]
      have hi := abs_real_inner_le_norm v w
      rw [show (1 / 2 : ℝ) * (⟪v, w⟫_ℝ + ⟪v, w⟫_ℝ) = ⟪v, w⟫_ℝ by ring]
      exact hi.trans (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (‖v‖ - 1)])
        (norm_nonneg w))
  have h_l2 := smeared_twoBody_energy_bound_and_tendsto hLE hT_meas ht₂_pos
    hΦ hφ hRφ hφ_supp
  have h_l_tend : ∀ s ∈ Icc (0 : ℝ) t₂,
      Tendsto (fun ε ↦ ∫ ω, smearedEnergyObs Φ ε φ (T ε (ε⁻¹ * s) ω) ∂(μ ε)) (𝓝[>] 0)
        (𝓝 (∫ x : Space3, φ x * e s x)) := fun s hs ↦ by
    have h1i (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) : Integrable (fun ω ↦ oneBodyObs
        (fun p ↦ ε ^ 3 * φ (ε • p.1) * ((1 / 2 : ℝ) * ‖p.2‖ ^ 2))
        (T ε (ε⁻¹ * s) ω)) (μ ε) := by
      exact scaled_1b_int hLE hT_meas hT_locFin hL2_int hC_T ε hε s
        hs hφ.continuous hRφ hCφ hφ_supp hφ_bd
        (continuous_const.fun_mul (continuous_norm.pow 2)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        fun v ↦ by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left (norm_sq_le_one_add_cube_ecw v) (by norm_num)
    have h2i (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) : Integrable (fun ω ↦ twoBodyObs
        (fun u ↦ ε ^ 3 * ((φ (ε • (u 0).1) + φ (ε • (u 1).1)) / 2) * Φ ‖(u 0).1 - (u 1).1‖)
        (T ε (ε⁻¹ * s) ω)) (μ ε) := by
      have : IsProbabilityMeasure (μ ε) := hLE.1 ε hε
      let τ := ε⁻¹ * s
      have hτ : τ ∈ Icc (0 : ℝ) (ε⁻¹ * t₂) :=
        ⟨mul_nonneg (inv_nonneg.mpr hε.1.le) hs.1,
         mul_le_mul_of_nonneg_left hs.2 (inv_nonneg.mpr hε.1.le)⟩
      have hε3 : |ε ^ 3| ≤ 1 := by rw [abs_of_pos (pow_pos hε.1 3)]; exact pow_le_one₀ hε.1.le hε.2
      exact twoBody_unif_y0_int (hT_meas ε hε τ hτ.1) (hT_locFin ε hε τ hτ.1)
        (hL2_int ε hε τ hτ.1) (fun z ↦ hC_T ε hε z τ hτ)
        (R := R_φ / ε + R₀ + 1) (add_pos (add_pos (div_pos hRφ hε.1) hR₀) zero_lt_one)
        hR₀ (C := C_φ * C_Φ) (by positivity)
        ((continuous_const.fun_mul (((hφ.continuous.comp (continuous_const.fun_smul
          (continuous_fst.comp (continuous_apply 0)))).fun_add (hφ.continuous.comp
            (continuous_const.fun_smul
              (continuous_fst.comp (continuous_apply 1))))).div_const 2)).fun_mul
          (hΦ_c.continuous.comp ((continuous_fst.comp (continuous_apply 0)).fun_sub
            (continuous_fst.comp (continuous_apply 1))))).measurable
        (fun u' hu' ↦ by
          by_cases hd : R₀ ≤ ‖(u' 0).1 - (u' 1).1‖
          · rw [((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.1 _ hd).1, mul_zero]
          · push Not at hd
            rcases hu' with h0_le | hd_le
            · have htri := norm_add_le ((u' 0).1 - (u' 1).1) (u' 1).1
              rw [sub_add_cancel] at htri
              have h0 : R_φ ≤ ‖ε • (u' 0).1‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
                exact (div_le_iff₀' hε.1).mp (by linarith)
              have h1' : R_φ ≤ ‖ε • (u' 1).1‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
                exact (div_le_iff₀' hε.1).mp (by linarith)
              rw [hφ_supp _ h0, hφ_supp _ h1']; ring
            · exact absurd hd_le (not_le.mpr hd))
        (fun u' ↦ by
          rw [abs_mul, abs_mul, mul_assoc]
          have havg : |(φ (ε • (u' 0).1) + φ (ε • (u' 1).1)) / 2| ≤ C_φ := by
            have h0 : |φ (ε • (u' 0).1)| ≤ C_φ := by
              simpa [Real.norm_eq_abs] using hφ_bd (ε • (u' 0).1)
            have h1 : |φ (ε • (u' 1).1)| ≤ C_φ := by
              simpa [Real.norm_eq_abs] using hφ_bd (ε • (u' 1).1)
            calc |(φ (ε • (u' 0).1) + φ (ε • (u' 1).1)) / 2|
                = |φ (ε • (u' 0).1) + φ (ε • (u' 1).1)| / 2 := by
                  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              _ ≤ (|φ (ε • (u' 0).1)| + |φ (ε • (u' 1).1)|) / 2 :=
                  div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
              _ ≤ (C_φ + C_φ) / 2 := by linarith
              _ = C_φ := by ring
          have hp : |Φ ‖(u' 0).1 - (u' 1).1‖| ≤ C_Φ := by
            simpa [Real.norm_eq_abs] using hΦ_bd ((u' 0).1 - (u' 1).1)
          calc |ε ^ 3| * (|(φ (ε • (u' 0).1) + φ (ε • (u' 1).1)) / 2| *
                  |Φ ‖(u' 0).1 - (u' 1).1‖|)
              ≤ 1 * (C_φ * C_Φ) := mul_le_mul hε3 (mul_le_mul havg hp (abs_nonneg _) hCφ)
                (by positivity) zero_le_one
            _ ≤ C_φ * C_Φ * (1 + ‖(u' 0).2‖ + ‖(u' 1).2‖) := by
                rw [one_mul]; exact le_mul_of_one_le_right (by positivity)
                  (by linarith [norm_nonneg (u' 0).2, norm_nonneg (u' 1).2]))
    have ht : Tendsto (fun ε ↦ ∫ ω, smearedEnergyObs Φ ε φ (T ε (ε⁻¹ * s) ω) ∂(μ ε)) (𝓝[>] 0)
        (𝓝 ((∫ x : Space3, φ x * ∫ ω, oneBodyObs (fun p' ↦ chi3 (-p'.1) *
            ((1 / 2 : ℝ) * ‖p'.2‖ ^ 2)) ω ∂(ν_eq (ρ s x) (u s x) (e s x))) +
          ∫ x : Space3, φ x * ∫ ω, twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) *
            Φ ‖(u' 0).1 - (u' 1).1‖) ω ∂(ν_eq (ρ s x) (u s x) (e s x)))) := by
      refine ((h_l1.2 s hs).add (h_l2.2 s hs)).congr' ?_
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
      have h1i' := h1i ε hε
      have h2i' := h2i ε hε
      rw [← integral_add h1i' h2i']
      congr 1; ext ω
      simp only [smearedEnergyObs_def, pairLocalObs_def, oneBodyObs_def, twoBodyObs_def]
      congr 1; congr 1; ext p; ring
    have hi_x1 := integrable_nuEq_lim_oneBody hLE hT_meas hs.1 hφ.continuous
      hRφ hφ_supp (contDiff_const.mul (contDiff_norm_sq ℝ)) (Cψ := 1 / 2) (by norm_num)
      (fun v ↦ by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (norm_sq_le_one_add_cube_ecw v) (by norm_num))
      fun v ↦ by
        have hd : HasFDerivAt (fun w : Space3 ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)
            ((1 / 2 : ℝ) • (2 • innerSL ℝ v)) v :=
          (hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (1 / 2 : ℝ)
        rw [hd.fderiv]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
        simp only [FunLike.coe_smul, Pi.smul_apply, two_smul, FunLike.coe_add, Pi.add_apply,
          innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs]
        have hi := abs_real_inner_le_norm v w
        rw [show (1 / 2 : ℝ) * (⟪v, w⟫_ℝ + ⟪v, w⟫_ℝ) = ⟪v, w⟫_ℝ by ring]
        exact hi.trans (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (‖v‖ - 1)])
          (norm_nonneg w))
    have hi_x2 := integrable_nuEq_lim_twoBody hLE hT_meas hs.1 hφ.continuous
      hRφ hφ_supp hR₀
      ((hΦ_c.continuous.comp ((continuous_fst.comp (continuous_apply 0)).fun_sub
        (continuous_fst.comp (continuous_apply 1)))).measurable)
      hCΦ (fun u hd ↦ ((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.1 _ hd).1)
      (fun u ↦ (show |Φ ‖(u 0).1 - (u 1).1‖| ≤ C_Φ by
        simpa [Real.norm_eq_abs] using hΦ_bd ((u 0).1 - (u 1).1)).trans
        (le_mul_of_one_le_right hCΦ (by linarith [norm_nonneg (u 0).2, norm_nonneg (u 1).2])))
      (by
        have hK₀_c : ContDiff ℝ 1 (fun q : Space3 × Space3 ↦ chi3 (-q.1) * Φ ‖q.1 - q.2‖) :=
          (chi3_contDiff.comp contDiff_fst.neg).mul
            ((hΦ_c.of_le (by norm_num)).comp (contDiff_fst.sub contDiff_snd))
        have h := chi3_velAff_isSmoothLocalObservable hΦ hK₀_c contDiff_const contDiff_const
          (fun q₀ q₁ hq ↦ by
            rcases hq with hd | h0
            · rw [((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.1 _ hd).1, mul_zero]
            · rw [chi3_zero_outside (by simpa [norm_neg] using h0), zero_mul])
          (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
        refine Eq.mp (congrArg IsSmoothLocalObservable ?_) h
        ext ω
        simp only [twoBodyObs_def, inner_zero_right, add_zero, Function.comp_apply])
    have hlim :
        ((∫ x : Space3, φ x * ∫ ω, oneBodyObs (fun p' ↦ chi3 (-p'.1) *
            ((1 / 2 : ℝ) * ‖p'.2‖ ^ 2)) ω ∂(ν_eq (ρ s x) (u s x) (e s x))) +
          ∫ x : Space3, φ x * ∫ ω, twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) *
            Φ ‖(u' 0).1 - (u' 1).1‖) ω ∂(ν_eq (ρ s x) (u s x) (e s x))) =
        ∫ x : Space3, φ x * e s x := by
      have hi_x2' : Integrable (fun x ↦ φ x * ∫ ω, twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) *
          Φ ‖(u' 0).1 - (u' 1).1‖) ω ∂(ν_eq (ρ s x) (u s x) (e s x))) volume := hi_x2
      rw [← integral_add hi_x1 hi_x2']
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have h1i := chi3_1b_int hGibbs (hΩ s x hs.1) (contDiff_const.mul (contDiff_norm_sq ℝ))
        (Cv := 1 / 2) (by norm_num) fun v ↦ by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left (norm_sq_le_one_add_cube_ecw v) (by norm_num)
      have h2i : Integrable (twoBodyObs (fun u ↦ chi3 (-(u 0).1) * Φ ‖(u 0).1 - (u 1).1‖))
          (ν_eq (ρ s x) (u s x) (e s x)) :=
        chi3_2b_int hΦ hGibbs (hΩ s x hs.1)
          ((hΦ_c.of_le (by norm_num)).comp ((contDiff_pair_q_ecw 0).sub (contDiff_pair_q_ecw 1)))
          hCΦ (fun u hd ↦ ((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.1 _ hd).1)
          fun u ↦ (show |Φ ‖(u 0).1 - (u 1).1‖| ≤ C_Φ by
            simpa [Real.norm_eq_abs] using hΦ_bd ((u 0).1 - (u 1).1)).trans
            (le_mul_of_one_le_right hCΦ (by linarith [norm_nonneg (u 0).2, norm_nonneg (u 1).2]))
      dsimp only; rw [← mul_add, ← integral_add h1i h2i]
      have hge := gibbs_energy_expectation hΦ hGibbs (hΩ s x hs.1)
        chi3_contDiff chi3_hasCompactSupport chi3_integral
      rw [show oneBodyObs (fun p ↦ chi3 (-p.1) * ((1 / 2 : ℝ) * ‖p.2‖ ^ 2)) =
          oneBodyObs (fun p ↦ (1 / 2 : ℝ) * chi3 (-p.1) * ‖p.2‖ ^ 2) from by
        ext ω; simp only [oneBodyObs_def]; congr 1; ext p; ring, hge]
    rw [← hlim]; exact ht
  have h_e1 (α : Fin 3) := smeared_oneBody_bound_and_tendsto hLE hT_meas ht₂_pos
    (ha_c α) (by linarith) (ha_s α)
    (contDiff_const.mul ((contDiff_norm_sq ℝ).mul (contDiff_coord3_ecw α))) (by norm_num)
    (half_norm_sq_mul_coord_bd α) (fderiv_half_norm_sq_mul_coord_bd α)
  let W_adv (α : Fin 3) (u' : Fin 2 → Space3 × Space3) : ℝ :=
    (u' 0).2 α * Φ ‖(u' 0).1 - (u' 1).1‖
  have hW_adv_c (α : Fin 3) : Continuous (W_adv α) :=
    ((contDiff_coord3_ecw α).continuous.comp (continuous_snd.comp (continuous_apply 0))).fun_mul
      (hΦ_c.continuous.comp ((continuous_fst.comp (continuous_apply 0)).fun_sub
        (continuous_fst.comp (continuous_apply 1))))
  have hW_adv_m (α : Fin 3) : Measurable (W_adv α) := (hW_adv_c α).measurable
  have hW_adv_s (α : Fin 3) : ∀ u', R₀ ≤ ‖(u' 0).1 - (u' 1).1‖ → W_adv α u' = 0 := fun u' hd ↦ by
    dsimp only [W_adv]; rw [((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.1 _ hd).1, mul_zero]
  have hW_adv_bd (α : Fin 3) : ∀ u', |W_adv α u'| ≤ C_Φ * (1 + ‖(u' 0).2‖ + ‖(u' 1).2‖) :=
    fun u' ↦ by
      dsimp only [W_adv]; rw [abs_mul]
      calc |(u' 0).2 α| * |Φ ‖(u' 0).1 - (u' 1).1‖|
          ≤ ‖(u' 0).2‖ * C_Φ := mul_le_mul (abs_coord3_ecw _ α)
            (by simpa [Real.norm_eq_abs] using hΦ_bd ((u' 0).1 - (u' 1).1))
            (abs_nonneg _) (norm_nonneg _)
        _ ≤ C_Φ * (1 + ‖(u' 0).2‖ + ‖(u' 1).2‖) := by
            nlinarith [norm_nonneg (u' 0).2, norm_nonneg (u' 1).2]
  have h_e2 (α : Fin 3) := smeared_twoBody_pt_bound_and_tendsto hLE hT_meas
    ht₂_pos (ha_c α) (by linarith) (ha_s α) hR₀ (hW_adv_m α) hCΦ
    (fun _ _ _ _ _ ↦ by simp [W_adv, pairTuple_zero, pairTuple_one]) (hW_adv_s α)
    (hW_adv_bd α) (integral_chi3_advPotential_obs hΦ α)
  let W_vir (α : Fin 3) (u' : Fin 2 → Space3 × Space3) : ℝ :=
    ((u' 0).1 α - (u' 1).1 α) * ⟪(u' 0).2 + (u' 1).2, pairForceKernel Φ' ((u' 0).1 - (u' 1).1)⟫_ℝ
  have hW_vir_c (α : Fin 3) : Continuous (W_vir α) :=
    (((contDiff_coord3_ecw α).continuous.comp (continuous_fst.comp (continuous_apply 0))).fun_sub
      ((contDiff_coord3_ecw α).continuous.comp
        (continuous_fst.comp (continuous_apply 1)))).fun_mul
      (((continuous_snd.comp (continuous_apply 0)).fun_add
        (continuous_snd.comp (continuous_apply 1))).inner (hK_c.continuous.comp
          ((continuous_fst.comp (continuous_apply 0)).fun_sub
            (continuous_fst.comp (continuous_apply 1)))))
  have hW_vir_m (α : Fin 3) : Measurable (W_vir α) := (hW_vir_c α).measurable
  have hW_vir_s (α : Fin 3) : ∀ u', R₀ ≤ ‖(u' 0).1 - (u' 1).1‖ → W_vir α u' = 0 := fun u' hd ↦ by
    dsimp only [W_vir]; rw [pairForceKernel_def,
      ((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.1 _ hd).2,
      zero_div, zero_smul, inner_zero_right, mul_zero]
  have hW_vir_bd (α : Fin 3) :
      ∀ u', |W_vir α u'| ≤ (R₀ * C_K) * (1 + ‖(u' 0).2‖ + ‖(u' 1).2‖) := fun u' ↦ by
    dsimp only [W_vir]; by_cases hd : R₀ ≤ ‖(u' 0).1 - (u' 1).1‖
    · rw [pairForceKernel_def, ((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.1 _ hd).2,
        zero_div, zero_smul, inner_zero_right, mul_zero, abs_zero]
      positivity
    · push Not at hd; rw [abs_mul]
      have hc1 : |(u' 0).1 α - (u' 1).1 α| ≤ R₀ := by
        simpa [PiLp.sub_apply] using (abs_coord3_ecw ((u' 0).1 - (u' 1).1) α).trans hd.le
      have hc2 : |⟪(u' 0).2 + (u' 1).2, pairForceKernel Φ' ((u' 0).1 - (u' 1).1)⟫_ℝ| ≤
          C_K * (1 + ‖(u' 0).2‖ + ‖(u' 1).2‖) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul ((norm_add_le _ _).trans
          (by linarith : _ ≤ 1 + ‖(u' 0).2‖ + ‖(u' 1).2‖))
          (by simpa [Real.norm_eq_abs] using hK_bd _) (norm_nonneg _)
          (by positivity)) |>.trans_eq (by ring)
      calc |(u' 0).1 α - (u' 1).1 α| * |⟪(u' 0).2 + (u' 1).2, _⟫_ℝ|
          ≤ R₀ * (C_K * (1 + ‖(u' 0).2‖ + ‖(u' 1).2‖)) :=
            mul_le_mul hc1 hc2 (abs_nonneg _) hR₀.le
        _ = (R₀ * C_K) * (1 + ‖(u' 0).2‖ + ‖(u' 1).2‖) := by ring
  have h_e3 (α : Fin 3) := smeared_twoBody_seg_bound_and_tendsto hLE hT_meas
    ht₂_pos hφ (R_φ := R_φ) hRφ hφ_supp α hR₀ (hW_vir_m α)
    (by positivity) (fun _ _ _ _ _ ↦ by simp [W_vir, pairTuple_zero, pairTuple_one])
    (hW_vir_s α) (hW_vir_bd α) (integral_chi3_virialWork_obs hΦ α)
  choose Me1 hMe1_nn hMe1_bd using fun α ↦ (h_e1 α).1
  choose Me2 hMe2_nn hMe2_bd using fun α ↦ (h_e2 α).1
  choose Me3 hMe3_nn hMe3_bd using fun α ↦ (h_e3 α).1
  have hrhs_eq : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Icc t₁ t₂,
      ε⁻¹ * ∫ ω, (-phaseConfigLiouville Φ' (smearedEnergyObs Φ ε φ))
        (T ε (ε⁻¹ * s) ω) ∂(μ ε) =
      ∑ α : Fin 3, ((∫ ω, oneBodyObs (fun p ↦ ε ^ 3 * a α (ε • p.1) *
          ((1 / 2 : ℝ) * (‖p.2‖ ^ 2 * p.2 α))) (T ε (ε⁻¹ * s) ω) ∂(μ ε)) +
        (∫ ω, twoBodyObs (fun u' ↦ ε ^ 3 * a α (ε • (u' 0).1) * W_adv α u')
          (T ε (ε⁻¹ * s) ω) ∂(μ ε)) -
        (1 / 2 : ℝ) * ∫ ω, twoBodyObs (fun u' ↦ ε ^ 3 *
          segmentAvgPartial ε φ α (u' 0).1 (u' 1).1 * W_vir α u')
          (T ε (ε⁻¹ * s) ω) ∂(μ ε)) := fun ε hε s hs ↦ by
    have : IsProbabilityMeasure (μ ε) := hLE.1 ε hε
    let τ := ε⁻¹ * s
    have hτ : τ ∈ Icc (0 : ℝ) (ε⁻¹ * t₂) :=
      ⟨mul_nonneg (inv_nonneg.mpr hε.1.le) (ht₁.trans hs.1),
       mul_le_mul_of_nonneg_left hs.2 (inv_nonneg.mpr hε.1.le)⟩
    have hi1 (α : Fin 3) : Integrable (fun ω ↦ oneBodyObs (fun p ↦
        ε ^ 3 * a α (ε • p.1) * ((1 / 2 : ℝ) * (‖p.2‖ ^ 2 * p.2 α))) (T ε τ ω)) (μ ε) :=
      scaled_1b_int hLE hT_meas hT_locFin hL2_int hC_T ε hε s ⟨ht₁.trans hs.1, hs.2⟩ (ha_c α)
        (by linarith) hCdφ (ha_s α) (ha_bd α)
        (continuous_const.fun_mul
          ((continuous_norm.pow 2).fun_mul (contDiff_coord3_ecw α).continuous))
        (by norm_num : (0 : ℝ) ≤ 3 / 2) (half_norm_sq_mul_coord_bd α)
    have hε3 : |ε ^ 3| ≤ 1 := by rw [abs_of_pos (pow_pos hε.1 3)]; exact pow_le_one₀ hε.1.le hε.2
    have hi2 (α : Fin 3) : Integrable (fun ω ↦ twoBodyObs
        (fun u' ↦ ε ^ 3 * a α (ε • (u' 0).1) * W_adv α u') (T ε τ ω)) (μ ε) :=
      twoBody_unif_y0_int (hT_meas ε hε τ hτ.1) (hT_locFin ε hε τ hτ.1)
        (hL2_int ε hε τ hτ.1) (fun z ↦ hC_T ε hε z τ hτ)
        (R := (R_φ + 1) / ε + R₀ + 1) (add_pos (add_pos (div_pos (by positivity) hε.1) hR₀)
          zero_lt_one) hR₀ (C := C_dφ * C_Φ) (by positivity)
        ((continuous_const.fun_mul ((ha_c α).comp (continuous_const.fun_smul
          (continuous_fst.comp (continuous_apply 0))))).fun_mul (hW_adv_c α)).measurable
        (fun u' hu' ↦ by
          by_cases hd : R₀ ≤ ‖(u' 0).1 - (u' 1).1‖
          · rw [hW_adv_s α u' hd, mul_zero]
          · push Not at hd
            have h0 : R_φ + 1 ≤ ‖ε • (u' 0).1‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
              rcases hu' with h0 | h1
              · exact (div_le_iff₀' hε.1).mp (by linarith)
              · exact absurd h1 (not_le.mpr hd)
            rw [ha_s α _ h0, mul_zero, zero_mul])
        (fun u' ↦ by
          rw [abs_mul, abs_mul, mul_assoc]
          calc |ε ^ 3| * (|a α (ε • (u' 0).1)| * |W_adv α u'|)
              ≤ 1 * (C_dφ * (C_Φ * (1 + ‖(u' 0).2‖ + ‖(u' 1).2‖))) :=
                mul_le_mul hε3 (mul_le_mul (ha_bd α _) (hW_adv_bd α u') (abs_nonneg _) hCdφ)
                  (by positivity) zero_le_one
            _ = C_dφ * C_Φ * (1 + ‖(u' 0).2‖ + ‖(u' 1).2‖) := by ring)
    have hi3 (α : Fin 3) : Integrable (fun ω ↦ twoBodyObs
        (fun u' ↦ ε ^ 3 * segmentAvgPartial ε φ α (u' 0).1 (u' 1).1 * W_vir α u')
        (T ε τ ω)) (μ ε) := by
      have hm_seg : Continuous fun q : Space3 × Space3 ↦ segmentAvgPartial ε φ α q.1 q.2 := by
        simp only [segmentAvgPartial_def]
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
          (f := fun (q : Space3 × Space3) (t : ℝ) ↦ a α (ε • q.2 + (t * ε) • (q.1 - q.2)))
          ((ha_c α).comp ((continuous_const.fun_smul (continuous_snd.comp continuous_fst)).fun_add
            ((continuous_snd.fun_mul continuous_const).fun_smul
              ((continuous_fst.comp continuous_fst).fun_sub
                (continuous_snd.comp continuous_fst))))) 0 1
      exact twoBody_unif_y0_int (hT_meas ε hε τ hτ.1) (hT_locFin ε hε τ hτ.1)
        (hL2_int ε hε τ hτ.1) (fun z ↦ hC_T ε hε z τ hτ)
        (R := (R_φ + 1) / ε + R₀ + 1) (add_pos (add_pos (div_pos (by positivity) hε.1) hR₀)
          zero_lt_one) hR₀ (C := C_dφ * (R₀ * C_K)) (by positivity)
        ((continuous_const.fun_mul (hm_seg.comp
          ((continuous_fst.comp (continuous_apply 0)).prodMk
            (continuous_fst.comp (continuous_apply 1))))).fun_mul (hW_vir_c α)).measurable
        (fun u' hu' ↦ by
          by_cases hd : R₀ ≤ ‖(u' 0).1 - (u' 1).1‖
          · rw [hW_vir_s α u' hd, mul_zero]
          · push Not at hd
            have hseg0 : segmentAvgPartial ε φ α (u' 0).1 (u' 1).1 = 0 := by
              rw [segmentAvgPartial_def]
              refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans
                intervalIntegral.integral_zero
              rw [uIcc_of_le zero_le_one] at ht
              refine fderiv_single_zero_outside hφ_supp α ?_
              rcases hu' with h0 | h1
              · rw [show ε • (u' 1).1 + (t * ε) • ((u' 0).1 - (u' 1).1) =
                    ε • ((u' 0).1 - (1 - t) • ((u' 0).1 - (u' 1).1)) by
                  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
                  ring, norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
                have htri := norm_add_le ((u' 0).1 - (1 - t) • ((u' 0).1 - (u' 1).1))
                  ((1 - t) • ((u' 0).1 - (u' 1).1))
                rw [sub_add_cancel] at htri
                have hsm : ‖(1 - t) • ((u' 0).1 - (u' 1).1)‖ ≤ R₀ := by
                  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
                  nlinarith [ht.1, norm_nonneg ((u' 0).1 - (u' 1).1)]
                exact (div_le_iff₀' hε.1).mp (by linarith)
              · exact absurd h1 (not_le.mpr hd)
            rw [hseg0, mul_zero, zero_mul])
        (fun u' ↦ by
          have hseg_bd : |segmentAvgPartial ε φ α (u' 0).1 (u' 1).1| ≤ C_dφ := by
            rw [segmentAvgPartial_def]
            have hc : Continuous fun t : ℝ ↦
                a α (ε • (u' 1).1 + (t * ε) • ((u' 0).1 - (u' 1).1)) :=
              (ha_c α).comp (by fun_prop)
            calc |∫ t in (0 : ℝ)..1, a α (ε • (u' 1).1 + (t * ε) • ((u' 0).1 - (u' 1).1))|
                ≤ ∫ t in (0 : ℝ)..1, ‖a α (ε • (u' 1).1 + (t * ε) • ((u' 0).1 - (u' 1).1))‖ := by
                  rw [← Real.norm_eq_abs]
                  exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
              _ ≤ ∫ _t in (0 : ℝ)..1, C_dφ := intervalIntegral.integral_mono_on zero_le_one
                  (hc.norm.intervalIntegrable 0 1) intervalIntegrable_const fun t _ ↦ ha_bd α _
              _ = C_dφ := by simp
          rw [abs_mul, abs_mul, mul_assoc]
          calc |ε ^ 3| * (|segmentAvgPartial ε φ α (u' 0).1 (u' 1).1| * |W_vir α u'|)
              ≤ 1 * (C_dφ * ((R₀ * C_K) * (1 + ‖(u' 0).2‖ + ‖(u' 1).2‖))) :=
                mul_le_mul hε3 (mul_le_mul hseg_bd (hW_vir_bd α u') (abs_nonneg _) hCdφ)
                  (by positivity) zero_le_one
            _ = C_dφ * (R₀ * C_K) * (1 + ‖(u' 0).2‖ + ‖(u' 1).2‖) := by ring)
    have hae : (fun ω ↦ (-phaseConfigLiouville Φ' (smearedEnergyObs Φ ε φ)) (T ε τ ω)) =ᵐ[μ ε]
        fun ω ↦ ε * ∑ α : Fin 3, (oneBodyObs (fun p ↦ ε ^ 3 * a α (ε • p.1) *
            ((1 / 2 : ℝ) * (‖p.2‖ ^ 2 * p.2 α))) (T ε τ ω) +
          twoBodyObs (fun u' ↦ ε ^ 3 * a α (ε • (u' 0).1) * W_adv α u') (T ε τ ω) -
          (1 / 2 : ℝ) * twoBodyObs (fun u' ↦ ε ^ 3 *
            segmentAvgPartial ε φ α (u' 0).1 (u' 1).1 * W_vir α u') (T ε τ ω)) := by
      filter_upwards [hT_locFin ε hε τ hτ.1] with ω hω
      dsimp only [Pi.neg_apply]
      rw [irving_kirkwood_energy hΦ hω hε.1 hφ hφc]; congr 1
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      congr 1
      · congr 1
        · simp only [oneBodyObs_def]; congr 1; ext p; simp only [a]; ring
        · simp only [twoBodyObs_def, W_adv]; congr 1
          exact tsum_congr fun _ ↦ by simp only [a]; ring
      · simp only [twoBodyObs_def, W_vir]; congr 2; exact tsum_congr fun _ ↦ by ring
    have hs012 : ∀ α : Fin 3, Integrable (fun ω ↦
        oneBodyObs (fun p ↦ ε ^ 3 * a α (ε • p.1) *
          ((1 / 2 : ℝ) * (‖p.2‖ ^ 2 * p.2 α))) (T ε τ ω) +
        twoBodyObs (fun u' ↦ ε ^ 3 * a α (ε • (u' 0).1) * W_adv α u') (T ε τ ω) -
        (1 / 2 : ℝ) * twoBodyObs (fun u' ↦ ε ^ 3 *
          segmentAvgPartial ε φ α (u' 0).1 (u' 1).1 * W_vir α u') (T ε τ ω)) (μ ε) :=
      fun α ↦ int_fun_sub ((hi1 α).fun_add (hi2 α)) ((hi3 α).const_mul (1 / 2 : ℝ))
    rw [integral_congr_ae hae, integral_const_mul]
    simp_rw [Fin.sum_univ_three]
    rw [integral_add ((hs012 0).fun_add (hs012 1)) (hs012 2), integral_add (hs012 0) (hs012 1)]
    have hsub : ∀ α : Fin 3, ∫ ω, (oneBodyObs (fun p ↦ ε ^ 3 * a α (ε • p.1) *
          ((1 / 2 : ℝ) * (‖p.2‖ ^ 2 * p.2 α))) (T ε τ ω) +
        twoBodyObs (fun u' ↦ ε ^ 3 * a α (ε • (u' 0).1) * W_adv α u') (T ε τ ω) -
        (1 / 2 : ℝ) * twoBodyObs (fun u' ↦ ε ^ 3 *
          segmentAvgPartial ε φ α (u' 0).1 (u' 1).1 * W_vir α u') (T ε τ ω)) ∂(μ ε) =
        (∫ ω, oneBodyObs (fun p ↦ ε ^ 3 * a α (ε • p.1) *
          ((1 / 2 : ℝ) * (‖p.2‖ ^ 2 * p.2 α))) (T ε τ ω) ∂(μ ε)) +
        (∫ ω, twoBodyObs (fun u' ↦ ε ^ 3 * a α (ε • (u' 0).1) * W_adv α u')
          (T ε τ ω) ∂(μ ε)) -
        (1 / 2 : ℝ) * ∫ ω, twoBodyObs (fun u' ↦ ε ^ 3 *
          segmentAvgPartial ε φ α (u' 0).1 (u' 1).1 * W_vir α u') (T ε τ ω) ∂(μ ε) := fun α ↦ by
      rw [integral_sub ((hi1 α).fun_add (hi2 α)) ((hi3 α).const_mul _),
        integral_add (hi1 α) (hi2 α), integral_const_mul]
    rw [hsub 0, hsub 1, hsub 2, ← mul_assoc, inv_mul_cancel₀ hε.1.ne', one_mul]
  have hflux_int : ∀ s ∈ Icc t₁ t₂, ∀ α : Fin 3,
      Integrable (fun x : Space3 ↦
        a α x * ((e s x + P_eq (ρ s x) (u s x) (e s x)) * u s x α)) volume := fun s hs α ↦ by
    have hi_x1 := integrable_nuEq_lim_oneBody hLE hT_meas
      (ht₁.trans hs.1) (ha_c α) (by linarith) (ha_s α)
      (contDiff_const.mul ((contDiff_norm_sq ℝ).mul (contDiff_coord3_ecw α))) (Cψ := 3 / 2)
      (by norm_num) (half_norm_sq_mul_coord_bd α) (fderiv_half_norm_sq_mul_coord_bd α)
    have hi_x2 := integrable_nuEq_lim_twoBody hLE hT_meas
      (ht₁.trans hs.1) (ha_c α) (by linarith) (ha_s α) hR₀ (hW_adv_m α) hCΦ
      (hW_adv_s α) (hW_adv_bd α) (integral_chi3_advPotential_obs hΦ α)
    have hi_x3 := integrable_nuEq_lim_twoBody hLE hT_meas
      (ht₁.trans hs.1) (ha_c α) (by linarith) (ha_s α) hR₀ (hW_vir_m α) (by positivity)
      (hW_vir_s α) (hW_vir_bd α) (integral_chi3_virialWork_obs hΦ α)
    refine (int_fun_sub (hi_x1.fun_add hi_x2) (hi_x3.const_mul (1 / 2 : ℝ))).congr
      (Eventually.of_forall fun x ↦ ?_)
    have h1i := chi3_1b_int hGibbs (hΩ s x (ht₁.trans hs.1))
      (contDiff_const.mul ((contDiff_norm_sq ℝ).mul (contDiff_coord3_ecw α))) (Cv := 3 / 2)
      (by norm_num) (half_norm_sq_mul_coord_bd α)
    have h2i : Integrable (twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * W_adv α u'))
        (ν_eq (ρ s x) (u s x) (e s x)) :=
      chi3_2b_int hΦ hGibbs (hΩ s x (ht₁.trans hs.1))
        ((((contDiff_coord3_ecw α).comp (contDiff_pair_v_ecw 0))).mul
          ((hΦ_c.of_le (by norm_num)).comp
            ((contDiff_pair_q_ecw 0).sub (contDiff_pair_q_ecw 1))))
        hCΦ (hW_adv_s α) (hW_adv_bd α)
    have h3i : Integrable (twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * W_vir α u'))
        (ν_eq (ρ s x) (u s x) (e s x)) :=
      chi3_2b_int hΦ hGibbs (hΩ s x (ht₁.trans hs.1))
        ((((contDiff_coord3_ecw α).comp (contDiff_pair_q_ecw 0)).sub
          ((contDiff_coord3_ecw α).comp (contDiff_pair_q_ecw 1))).mul
          (ContDiff.inner ℝ ((contDiff_pair_v_ecw 0).add (contDiff_pair_v_ecw 1))
            ((contDiff_pairForceKernel_ecw hΦ).comp
              ((contDiff_pair_q_ecw 0).sub (contDiff_pair_q_ecw 1)))))
        (by positivity) (hW_vir_s α) (hW_vir_bd α)
    dsimp only
    rw [show (1 / 2 : ℝ) * (a α x * ∫ ω, twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * W_vir α u')
        ω ∂(ν_eq (ρ s x) (u s x) (e s x))) =
        a α x * ((1 / 2 : ℝ) * ∫ ω, twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * W_vir α u') ω
          ∂(ν_eq (ρ s x) (u s x) (e s x))) from by ring,
      ← mul_add, ← mul_sub, ← integral_const_mul (1 / 2 : ℝ) _, ← integral_add h1i h2i,
      ← integral_sub (h1i.fun_add h2i) (h3i.const_mul (1 / 2 : ℝ))]
    have hgef := gibbs_energyFlux_expectation hΦ hGibbs (hΩ s x (ht₁.trans hs.1))
      chi3_contDiff chi3_hasCompactSupport chi3_integral α
    have h_eq :
        (fun ω ↦ oneBodyObs (fun p ↦ chi3 (-p.1) * ((1 / 2 : ℝ) *
            (‖p.2‖ ^ 2 * p.2 α))) ω +
          twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * W_adv α u') ω -
          (1 / 2 : ℝ) * twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * W_vir α u') ω) =
        fun ω ↦ oneBodyObs (fun p ↦ (1 / 2 : ℝ) * chi3 (-p.1) * (‖p.2‖ ^ 2 * p.2 α)) ω +
          twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * (u' 0).2 α * Φ ‖(u' 0).1 - (u' 1).1‖) ω -
          (1 / 2 : ℝ) * twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * ((u' 0).1 α - (u' 1).1 α) *
            ⟪(u' 0).2 + (u' 1).2, pairForceKernel Φ' ((u' 0).1 - (u' 1).1)⟫_ℝ) ω := by
      ext ω; simp only [oneBodyObs_def, twoBodyObs_def, W_adv, W_vir]
      congr 1
      · congr 1
        · congr 1; ext p; ring
        · congr 1; exact tsum_congr fun _ ↦ by ring
      · congr 2; exact tsum_congr fun _ ↦ by ring
    rw [h_eq, hgef]
  have hweak := weak_euler_of_ftc_dct ht₁₂
    (lhs := fun ε s ↦ ∫ ω, smearedEnergyObs Φ ε φ (T ε (ε⁻¹ * s) ω) ∂(μ ε))
    (rhs := fun ε s ↦ ε⁻¹ * ∫ ω, (-phaseConfigLiouville Φ' (smearedEnergyObs Φ ε φ))
      (T ε (ε⁻¹ * s) ω) ∂(μ ε))
    (lhs_lim := fun s ↦ ∫ x : Space3, φ x * e s x)
    (rhs_lim := fun s ↦ ∑ α : Fin 3, ∫ x : Space3, a α x *
      ((e s x + P_eq (ρ s x) (u s x) (e s x)) * u s x α))
    (M := ∑ α : Fin 3, (Me1 α + Me2 α + (1 / 2 : ℝ) * Me3 α))
    (fun ε hε s hs ↦ rescaled_deriv_localEq hLE ht₁ ht₂_pos
      (fun ε' ↦ smearedEnergyObs Φ ε' φ)
      (fun ε' hε' ↦ isSmoothLocalObservable_smearedEnergyObs hΦ hε'.1 hφ hφc) ε hε s hs)
    (fun ε hε s hs ↦ by
      rw [hrhs_eq ε hε s hs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
      have ha1 := hMe1_bd α ε hε s ⟨ht₁.trans hs.1, hs.2⟩
      have ha2 := hMe2_bd α ε hε s ⟨ht₁.trans hs.1, hs.2⟩
      have ha3 := hMe3_bd α ε hε s ⟨ht₁.trans hs.1, hs.2⟩
      have hs12 : |∫ ω, oneBodyObs _ _ ∂(μ ε) + ∫ ω, twoBodyObs _ _ ∂(μ ε)| ≤
          Me1 α + Me2 α := (abs_add_le _ _).trans (add_le_add ha1 ha2)
      calc |∫ ω, oneBodyObs _ _ ∂(μ ε) + ∫ ω, twoBodyObs _ _ ∂(μ ε) -
              (1 / 2 : ℝ) * ∫ ω, twoBodyObs _ _ ∂(μ ε)|
          ≤ |∫ ω, oneBodyObs _ _ ∂(μ ε) + ∫ ω, twoBodyObs _ _ ∂(μ ε)| +
              |(1 / 2 : ℝ) * ∫ ω, twoBodyObs _ _ ∂(μ ε)| := abs_sub _ _
        _ ≤ (Me1 α + Me2 α) + (1 / 2 : ℝ) * Me3 α := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            exact add_le_add hs12 (mul_le_mul_of_nonneg_left ha3 (by norm_num))
        _ = Me1 α + Me2 α + (1 / 2 : ℝ) * Me3 α := by ring)
    (h_l_tend t₁ ⟨ht₁, ht₁₂⟩)
    (h_l_tend t₂ ⟨ht₁.trans ht₁₂, le_rfl⟩)
    (fun s hs ↦ by
      have hlim_α : ∀ α : Fin 3,
          Tendsto (fun ε ↦ (∫ ω, oneBodyObs (fun p ↦ ε ^ 3 * a α (ε • p.1) *
              ((1 / 2 : ℝ) * (‖p.2‖ ^ 2 * p.2 α))) (T ε (ε⁻¹ * s) ω) ∂(μ ε)) +
            (∫ ω, twoBodyObs (fun u' ↦ ε ^ 3 * a α (ε • (u' 0).1) * W_adv α u')
              (T ε (ε⁻¹ * s) ω) ∂(μ ε)) -
            (1 / 2 : ℝ) * ∫ ω, twoBodyObs (fun u' ↦ ε ^ 3 *
              segmentAvgPartial ε φ α (u' 0).1 (u' 1).1 * W_vir α u')
              (T ε (ε⁻¹ * s) ω) ∂(μ ε)) (𝓝[>] 0)
            (𝓝 (∫ x : Space3, a α x *
              ((e s x + P_eq (ρ s x) (u s x) (e s x)) * u s x α))) := fun α ↦ by
        have ht := (((h_e1 α).2 s ⟨ht₁.trans hs.1, hs.2⟩).add
          ((h_e2 α).2 s ⟨ht₁.trans hs.1, hs.2⟩)).sub
          ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
            ((h_e3 α).2 s ⟨ht₁.trans hs.1, hs.2⟩))
        have hi_x1 := integrable_nuEq_lim_oneBody hLE hT_meas
          (ht₁.trans hs.1) (ha_c α) (by linarith) (ha_s α)
          (contDiff_const.mul ((contDiff_norm_sq ℝ).mul (contDiff_coord3_ecw α))) (Cψ := 3 / 2)
          (by norm_num) (half_norm_sq_mul_coord_bd α) (fderiv_half_norm_sq_mul_coord_bd α)
        have hi_x2 := integrable_nuEq_lim_twoBody hLE hT_meas
          (ht₁.trans hs.1) (ha_c α) (by linarith) (ha_s α) hR₀ (hW_adv_m α) hCΦ
          (hW_adv_s α) (hW_adv_bd α) (integral_chi3_advPotential_obs hΦ α)
        have hi_x3 := integrable_nuEq_lim_twoBody hLE hT_meas
          (ht₁.trans hs.1) (ha_c α) (by linarith) (ha_s α) hR₀ (hW_vir_m α) (by positivity)
          (hW_vir_s α) (hW_vir_bd α) (integral_chi3_virialWork_obs hΦ α)
        have hlim :
            ((∫ x : Space3, a α x * ∫ ω, oneBodyObs (fun p' ↦ chi3 (-p'.1) *
                ((1 / 2 : ℝ) * (‖p'.2‖ ^ 2 * p'.2 α))) ω ∂(ν_eq (ρ s x) (u s x) (e s x))) +
              ∫ x : Space3, a α x * ∫ ω, twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * W_adv α u')
                ω ∂(ν_eq (ρ s x) (u s x) (e s x))) -
              (1 / 2 : ℝ) * ∫ x : Space3, a α x * ∫ ω, twoBodyObs (fun u' ↦
                chi3 (-(u' 0).1) * W_vir α u') ω ∂(ν_eq (ρ s x) (u s x) (e s x)) =
            ∫ x : Space3, a α x * ((e s x + P_eq (ρ s x) (u s x) (e s x)) * u s x α) := by
          have hi_x2' : Integrable (fun x ↦ a α x * ∫ ω, twoBodyObs
              (fun u' ↦ chi3 (-(u' 0).1) * W_adv α u') ω ∂(ν_eq (ρ s x) (u s x) (e s x)))
              volume := hi_x2
          have hi_x3' : Integrable (fun x ↦ a α x * ∫ ω, twoBodyObs
              (fun u' ↦ chi3 (-(u' 0).1) * W_vir α u') ω ∂(ν_eq (ρ s x) (u s x) (e s x)))
              volume := hi_x3
          rw [← integral_const_mul (1 / 2 : ℝ) (fun x ↦ a α x * ∫ ω, twoBodyObs
                (fun u' ↦ chi3 (-(u' 0).1) * W_vir α u') ω ∂(ν_eq (ρ s x) (u s x) (e s x))),
            ← integral_add hi_x1 hi_x2',
            ← integral_sub (hi_x1.fun_add hi_x2') (hi_x3'.const_mul _)]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          have h1i := chi3_1b_int hGibbs (hΩ s x (ht₁.trans hs.1))
            (contDiff_const.mul ((contDiff_norm_sq ℝ).mul (contDiff_coord3_ecw α))) (Cv := 3 / 2)
            (by norm_num) (half_norm_sq_mul_coord_bd α)
          have h2i : Integrable (twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * W_adv α u'))
              (ν_eq (ρ s x) (u s x) (e s x)) :=
            chi3_2b_int hΦ hGibbs (hΩ s x (ht₁.trans hs.1))
              ((((contDiff_coord3_ecw α).comp (contDiff_pair_v_ecw 0))).mul
                ((hΦ_c.of_le (by norm_num)).comp
                  ((contDiff_pair_q_ecw 0).sub (contDiff_pair_q_ecw 1))))
              hCΦ (hW_adv_s α) (hW_adv_bd α)
          have h3i : Integrable (twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * W_vir α u'))
              (ν_eq (ρ s x) (u s x) (e s x)) :=
            chi3_2b_int hΦ hGibbs (hΩ s x (ht₁.trans hs.1))
              ((((contDiff_coord3_ecw α).comp (contDiff_pair_q_ecw 0)).sub
                ((contDiff_coord3_ecw α).comp (contDiff_pair_q_ecw 1))).mul
                (ContDiff.inner ℝ ((contDiff_pair_v_ecw 0).add (contDiff_pair_v_ecw 1))
                  ((contDiff_pairForceKernel_ecw hΦ).comp
                    ((contDiff_pair_q_ecw 0).sub (contDiff_pair_q_ecw 1)))))
              (by positivity) (hW_vir_s α) (hW_vir_bd α)
          dsimp only
          rw [show (1 / 2 : ℝ) * (a α x * ∫ ω, twoBodyObs
                (fun u' ↦ chi3 (-(u' 0).1) * W_vir α u') ω ∂(ν_eq (ρ s x) (u s x) (e s x))) =
              a α x * ((1 / 2 : ℝ) * ∫ ω, twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * W_vir α u') ω
                ∂(ν_eq (ρ s x) (u s x) (e s x))) from by ring,
            ← mul_add, ← mul_sub, ← integral_const_mul (1 / 2 : ℝ) _, ← integral_add h1i h2i,
            ← integral_sub (h1i.fun_add h2i) (h3i.const_mul (1 / 2 : ℝ))]
          have hgef := gibbs_energyFlux_expectation hΦ hGibbs (hΩ s x (ht₁.trans hs.1))
            chi3_contDiff chi3_hasCompactSupport chi3_integral α
          have h_eq :
              (fun ω ↦ oneBodyObs (fun p ↦ chi3 (-p.1) * ((1 / 2 : ℝ) *
                  (‖p.2‖ ^ 2 * p.2 α))) ω +
                twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * W_adv α u') ω -
                (1 / 2 : ℝ) * twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * W_vir α u') ω) =
              fun ω ↦ oneBodyObs (fun p ↦ (1 / 2 : ℝ) * chi3 (-p.1) * (‖p.2‖ ^ 2 * p.2 α)) ω +
                twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * (u' 0).2 α *
                  Φ ‖(u' 0).1 - (u' 1).1‖) ω -
                (1 / 2 : ℝ) * twoBodyObs (fun u' ↦ chi3 (-(u' 0).1) * ((u' 0).1 α - (u' 1).1 α) *
                  ⟪(u' 0).2 + (u' 1).2, pairForceKernel Φ' ((u' 0).1 - (u' 1).1)⟫_ℝ) ω := by
            ext ω; simp only [oneBodyObs_def, twoBodyObs_def, W_adv, W_vir]
            congr 1
            · congr 1
              · congr 1; ext p; ring
              · congr 1; exact tsum_congr fun _ ↦ by ring
            · congr 2; exact tsum_congr fun _ ↦ by ring
          rw [h_eq, hgef]
        rw [← hlim]; exact ht
      have hsum : Tendsto (fun ε ↦ ∑ α : Fin 3, ((∫ ω, oneBodyObs (fun p ↦ ε ^ 3 * a α (ε • p.1) *
            ((1 / 2 : ℝ) * (‖p.2‖ ^ 2 * p.2 α))) (T ε (ε⁻¹ * s) ω) ∂(μ ε)) +
          (∫ ω, twoBodyObs (fun u' ↦ ε ^ 3 * a α (ε • (u' 0).1) * W_adv α u')
            (T ε (ε⁻¹ * s) ω) ∂(μ ε)) -
          (1 / 2 : ℝ) * ∫ ω, twoBodyObs (fun u' ↦ ε ^ 3 *
            segmentAvgPartial ε φ α (u' 0).1 (u' 1).1 * W_vir α u')
            (T ε (ε⁻¹ * s) ω) ∂(μ ε))) (𝓝[>] 0)
          (𝓝 (∑ α : Fin 3, ∫ x : Space3, a α x *
            ((e s x + P_eq (ρ s x) (u s x) (e s x)) * u s x α))) := by
        simpa only [Fin.sum_univ_three] using (((hlim_α 0).add (hlim_α 1)).add (hlim_α 2))
      exact hsum.congr' (Filter.mem_of_superset (Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))
        fun ε hε ↦ (hrhs_eq ε hε s hs).symm))
  rw [hweak]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht₁₂] at hs
  exact (integral_finsetSum Finset.univ fun α _ ↦ hflux_int s hs α).symm

/-- **Theorem 1.1 (Weak Compressible Euler Equations)** under `IsLocalEquilibrium`:
every compactly supported `C¹` spatial test function `φ` satisfies the weak mass, momentum,
and total-energy conservation equations on every time interval `[t₁, t₂]` (`0 ≤ t₁ ≤ t₂`). -/
theorem localEquilibrium_weak_euler {Φ Φ' : ℝ → ℝ} {R₀ : ℝ}
    (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀) {P_eq : ℝ → Space3 → ℝ → ℝ}
    {ν_eq : ℝ → Space3 → ℝ → Measure PhaseConfig} {Ω_dom : ℝ × Space3 × ℝ → Prop}
    (hGibbs : IsGibbsPhaseMeasure Φ Φ' P_eq ν_eq Ω_dom)
    {μ : ℝ → Measure PhaseConfig} {T : ℝ → ℝ → PhaseConfig → PhaseConfig}
    {ρ : ℝ → Space3 → ℝ} {u : ℝ → Space3 → Space3} {e : ℝ → Space3 → ℝ}
    (hΩ : ∀ s x, 0 ≤ s → Ω_dom (ρ s x, u s x, e s x))
    (hLE : IsLocalEquilibrium μ T (fun _ ↦ phaseConfigLiouville Φ') (fun _ ↦ phaseConfigShift)
      ν_eq IsSmoothLocalObservable ballParticleCount ballKineticEnergy ρ u e)
    (hT_meas : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ ≥ 0, AEMeasurable (T ε τ) (μ ε))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    {φ : Space3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ((∫ x : Space3, φ x * ρ t₂ x) - ∫ x : Space3, φ x * ρ t₁ x =
      ∫ s in t₁..t₂, ∫ x : Space3, ∑ α : Fin 3,
        fderiv ℝ φ x (EuclideanSpace.single α 1) * (ρ s x * u s x α)) ∧
    (∀ β : Fin 3,
      (∫ x : Space3, φ x * (ρ t₂ x * u t₂ x β)) - ∫ x : Space3, φ x * (ρ t₁ x * u t₁ x β) =
        ∫ s in t₁..t₂, ∫ x : Space3, ∑ α : Fin 3,
          fderiv ℝ φ x (EuclideanSpace.single α 1) *
            (ρ s x * u s x α * u s x β +
              (if α = β then P_eq (ρ s x) (u s x) (e s x) else 0))) ∧
    ((∫ x : Space3, φ x * e t₂ x) - ∫ x : Space3, φ x * e t₁ x =
      ∫ s in t₁..t₂, ∫ x : Space3, ∑ α : Fin 3,
        fderiv ℝ φ x (EuclideanSpace.single α 1) *
          ((e s x + P_eq (ρ s x) (u s x) (e s x)) * u s x α)) := by
  rcases eq_or_lt_of_le ht₁₂ with rfl | ht₁₂_lt
  · simp [intervalIntegral.integral_same]
  exact ⟨localEquilibrium_weak_euler_mass hΦ hGibbs hΩ hLE hT_meas ht₁ ht₁₂_lt hφ hφc,
    fun β ↦ localEquilibrium_weak_euler_momentum hΦ hGibbs hΩ hLE hT_meas ht₁ ht₁₂_lt hφ hφc β,
    localEquilibrium_weak_euler_energy hΦ hGibbs hΩ hLE hT_meas ht₁ ht₁₂_lt hφ hφc⟩

end Papers.arxiv_2608_10612
