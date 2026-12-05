module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Mas, Fatma Terzioglu, Ilse C. F.
   Ipsen, "THE ROLE OF FOURIER ANALYSIS IN TWO DIMENSIONAL TOMOGRAPHY", arXiv:2604.18541 (v1),
   https://arxiv.org/abs/2604.18541. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18541.Appendix
public import Papers.arxiv_2604_18541.Defs
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Fourier Analysis and Distributional Inversion of the Divergent Beam Transform

This module formalizes Section 2 (`\label{ftsec}` and `\label{fidbt}`, including the
Fourier-analytic proof of `\label{ftoc1}`) of Mas, Terzioglu, and Ipsen, *The Role
of Fourier Analysis in Two Dimensional Tomography* (`arXiv:2604.18541v1`):

* Explicit inner-product integral formulas for the 2D Fourier transform `\label{ftdef}` and
  inverse Fourier transform `\label{ftinvdef}`, together with the directional derivative multiplier
  identity `\label{ftderiv}` in coordinate and distributional forms.
* Exponentially regularized divergent beam tempered distributions `regDbtDist`, their Fourier
  transform evaluation `fourier_regDbtDist_apply`, and their distributional limit as `ε → 0⁺`.
* Orthogonal 2D slicing `orthoRotEquiv`, the hyperplane Dirac distribution `hyperplaneDelta`, the
  directional Cauchy principal-value distribution `dirPVInvTwoPiI`, and the distributional Fourier
  transform `fourier_dbtDist` (`\label{ftdbt}`).
* Annihilation of the Dirac hyperplane term by `⟪u, ξ⟫` (`\label{deltavanish}`), the Fourier-domain
  multiplier equation `\label{ft_inv_dbt}`, and the Fourier-analytic recovery of `-∂_u 𝒳_u f = f`
  (`\label{ftoc1}`).

## Main declarations

* `Papers.arxiv_2604_18541.fourier_eq_integral_inner`,
  `Papers.arxiv_2604_18541.fourierInv_eq_integral_inner`
* `Papers.arxiv_2604_18541.fourier_lineDerivOp_apply`,
  `Papers.arxiv_2604_18541.fourier_lineDerivOp_coord_2d`,
  `Papers.arxiv_2604_18541.fourier_lineDerivOp_dist`
* `Papers.arxiv_2604_18541.regDbtDist`, `Papers.arxiv_2604_18541.fourier_regDbtDist_apply`,
  `Papers.arxiv_2604_18541.tendsto_fourier_regDbtDist_apply`
* `Papers.arxiv_2604_18541.perpVec`, `Papers.arxiv_2604_18541.orthoRotEquiv`,
  `Papers.arxiv_2604_18541.hyperplaneDelta`, `Papers.arxiv_2604_18541.dirPVInvTwoPiI`,
  `Papers.arxiv_2604_18541.fourier_dbtDist`
* `Papers.arxiv_2604_18541.smulLeftCLM_inner_hyperplaneDelta`,
  `Papers.arxiv_2604_18541.smulLeftCLM_neg_two_pi_I_inner_dirPVInvTwoPiI`,
  `Papers.arxiv_2604_18541.fourier_neg_lineDeriv_dbtDist`,
  `Papers.arxiv_2604_18541.neg_lineDeriv_dbtFixed_eq_of_fourier`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2604.18541v1`):
* `\label{ftdef}` and `\label{ftinvdef}`: `fourier_eq_integral_inner`,
  `fourierInv_eq_integral_inner`.
* `\label{ftderiv}`: `fourier_lineDerivOp_apply`, `fourier_lineDerivOp_coord_2d`,
  `fourier_lineDerivOp_dist`.
* `\label{fidbt}` and `\label{ftdbt}`: `regDbtDist`, `fourier_regDbtDist_apply`,
  `tendsto_fourier_regDbtDist_apply`, `hyperplaneDelta`, `dirPVInvTwoPiI`, `fourier_dbtDist`.
* `\label{ft_inv_dbt}`, `\label{deltavanish}`, and `\label{ftoc1}`:
  `smulLeftCLM_inner_hyperplaneDelta`, `smulLeftCLM_neg_two_pi_I_inner_dirPVInvTwoPiI`,
  `fourier_neg_lineDeriv_dbtDist`, `neg_lineDeriv_dbtFixed_eq_of_fourier`.
-/

public section

namespace Papers.arxiv_2604_18541

open Filter MeasureTheory SchwartzMap Set Topology
open scoped ContDiff FourierTransform RealInnerProductSpace SchwartzMap TemperedDistribution

noncomputable section

section FourierBasics

/-- **2D Fourier transform (`\label{ftdef}`)**:
`𝓕 f ξ = ∫ y, f y * exp (-i 2π ⟪y, ξ⟫)` for Schwartz `f` on `ℝ²`. -/
theorem fourier_eq_integral_inner (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 f ξ =
      ∫ y : EuclideanSpace ℝ (Fin 2), f y * Complex.exp (-Complex.I * (2 * Real.pi * ⟪y, ξ⟫)) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  refine congrArg (f y * ·) (congrArg Complex.exp ?_)
  push_cast
  ring

/-- **2D inverse Fourier transform (`\label{ftinvdef}`)**:
`𝓕⁻ g y = ∫ ξ, g ξ * exp (i 2π ⟪ξ, y⟫)` for Schwartz `g` on `ℝ²`. -/
theorem fourierInv_eq_integral_inner (g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (y : EuclideanSpace ℝ (Fin 2)) :
    𝓕⁻ g y =
      ∫ ξ : EuclideanSpace ℝ (Fin 2), g ξ * Complex.exp (Complex.I * (2 * Real.pi * ⟪ξ, y⟫)) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  refine congrArg (g ξ * ·) (congrArg Complex.exp ?_)
  push_cast
  ring

/-- **Directional derivative in the Fourier domain (`\label{ftderiv}`)**:
`𝓕 (∂_u f) ξ = i 2π ⟪u, ξ⟫ * 𝓕 f ξ` for `f : 𝓢(ℝ², ℂ)`. -/
theorem fourier_lineDerivOp_apply (u : EuclideanSpace ℝ (Fin 2))
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (LineDeriv.lineDerivOp u f) ξ =
      Complex.I * 2 * Real.pi * (⟪u, ξ⟫ : ℂ) * 𝓕 f ξ := by
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  have hg : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, u⟫).HasTemperateGrowth := by fun_prop
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply hg]
  dsimp only
  rw [Complex.real_smul, smul_eq_mul, real_inner_comm]
  ring

/-- **2D coordinate expansion of `\label{ftderiv}`**:
`𝓕 (∂_u f) ξ = u₀ * 𝓕 (∂_{e₀} f) ξ + u₁ * 𝓕 (∂_{e₁} f) ξ`. -/
theorem fourier_lineDerivOp_coord_2d (u : EuclideanSpace ℝ (Fin 2))
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (LineDeriv.lineDerivOp u f) ξ =
      (u 0 : ℂ) * 𝓕 (LineDeriv.lineDerivOp (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) f) ξ +
        (u 1 : ℂ) * 𝓕 (LineDeriv.lineDerivOp (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) f) ξ := by
  rw [fourier_lineDerivOp_apply, fourier_lineDerivOp_apply, fourier_lineDerivOp_apply]
  have hinner : ⟪u, ξ⟫ = u 0 * ξ 0 + u 1 * ξ 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  have h0 : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), ξ⟫ = ξ 0 := by
    simp
  have h1 : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), ξ⟫ = ξ 1 := by
    simp
  rw [hinner, h0, h1]
  push_cast
  ring

/-- **Distributional directional derivative in the Fourier domain (`\label{ftderiv}`)**:
`𝓕 (∂_u T) = (ξ ↦ i 2π ⟪u, ξ⟫) • 𝓕 T` in `𝓢'(ℝ², ℂ)`. -/
theorem fourier_lineDerivOp_dist (u : EuclideanSpace ℝ (Fin 2))
    (T : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) :
    𝓕 (LineDeriv.lineDerivOp u T) =
      TemperedDistribution.smulLeftCLM ℂ
        (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ Complex.I * 2 * Real.pi * (⟪u, ξ⟫ : ℂ)) (𝓕 T) := by
  ext φ
  rw [TemperedDistribution.fourier_lineDerivOp_eq, smul_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.smulLeftCLM_apply_apply]
  rw [← map_smul]
  refine DFunLike.congr_arg (𝓕 T) ?_
  ext ξ
  have hg1 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (⟪x, u⟫ : ℂ)).HasTemperateGrowth := by fun_prop
  have hg2 : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.I * 2 * Real.pi * (⟪u, x⟫ : ℂ)).HasTemperateGrowth := by fun_prop
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply hg1, SchwartzMap.smulLeftCLM_apply hg2]
  dsimp only
  rw [smul_eq_mul, real_inner_comm]
  ring

end FourierBasics

section RegularizedDBT

section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform ray-tail majorant on `ball x₀ 1` for a Schwartz function. -/
private lemma schwartz_ray_ball_majorant (g : 𝓢(E, F)) {u : E} (hu : u ≠ 0) (x₀ : E) :
    ∃ (B : ℝ → ℝ), IntegrableOn B (Ioi 0) ∧
      ∀ x ∈ Metric.ball x₀ 1, ∀ t ∈ Ioi (0 : ℝ), ‖g (x + t • u)‖ ≤ B t := by
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set T₀ : ℝ := max 1 (2 * (‖x₀‖ + 1) / ‖u‖)
  have hT₀_ge : 1 ≤ T₀ := le_max_left _ _
  set M₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 g
  set M₂ : ℝ := 8 / ‖u‖ ^ 2 * SchwartzMap.seminorm ℝ 2 0 g
  let B : ℝ → ℝ := fun t ↦ (Ioc 0 T₀).indicator (fun _ ↦ M₀) t + M₂ * (1 + t ^ 2)⁻¹
  refine ⟨B, ?_, fun x hx t ht ↦ ?_⟩
  · have h1 : IntegrableOn ((Ioc 0 T₀).indicator (fun _ ↦ M₀)) (Ioi 0) :=
      (integrableOn_const (C := M₀) (hs := measure_Ioc_lt_top.ne)).integrable_indicator
        measurableSet_Ioc |>.integrableOn
    have h2 : IntegrableOn (fun t : ℝ ↦ M₂ * (1 + t ^ 2)⁻¹) (Ioi 0) :=
      (integrable_inv_one_add_sq.const_mul M₂).integrableOn
    exact h1.add h2
  · have ht_pos : 0 < t := ht
    have hnorm_x : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have hdist : ‖x - x₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx
      calc ‖x‖ = ‖(x - x₀) + x₀‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖x₀‖ := by linarith
        _ = ‖x₀‖ + 1 := add_comm _ _
    by_cases ht_le : t ≤ T₀
    · have hmem : t ∈ Ioc 0 T₀ := ⟨ht_pos, ht_le⟩
      have hnonneg : 0 ≤ M₂ * (1 + t ^ 2)⁻¹ := by positivity
      calc ‖g (x + t • u)‖ ≤ M₀ := SchwartzMap.norm_le_seminorm ℝ g _
        _ = (Ioc 0 T₀).indicator (fun _ ↦ M₀) t := (indicator_of_mem hmem (fun _ ↦ M₀)).symm
        _ ≤ B t := le_add_of_nonneg_right hnonneg
    · push Not at ht_le
      have hT : 2 * (‖x₀‖ + 1) / ‖u‖ < t := lt_of_le_of_lt (le_max_right _ _) ht_le
      have htu : 2 * (‖x₀‖ + 1) < t * ‖u‖ := (div_lt_iff₀ hun).mp hT
      have hnorm_xtu : t * ‖u‖ / 2 ≤ ‖x + t • u‖ := by
        have h0 : ‖t • u‖ ≤ ‖x + t • u‖ + ‖x‖ := by
          calc ‖t • u‖ = ‖(x + t • u) - x‖ := by congr 1; abel
            _ ≤ ‖x + t • u‖ + ‖x‖ := norm_sub_le _ _
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at h0
        linarith
      have h2_norm := SchwartzMap.norm_pow_mul_le_seminorm ℝ g 2 (x + t • u)
      have hsq : (t * ‖u‖ / 2) ^ 2 * ‖g (x + t • u)‖ ≤ SchwartzMap.seminorm ℝ 2 0 g := by
        calc (t * ‖u‖ / 2) ^ 2 * ‖g (x + t • u)‖
          _ ≤ ‖x + t • u‖ ^ 2 * ‖g (x + t • u)‖ := by gcongr
          _ ≤ SchwartzMap.seminorm ℝ 2 0 g := h2_norm
      have hge1 : 1 ≤ t := le_trans hT₀_ge ht_le.le
      have htu_pos : 0 < (t * ‖u‖ / 2) ^ 2 := by positivity
      have hle_t2 : (1 + t ^ 2) * (‖u‖ ^ 2 / 8) ≤ (t * ‖u‖ / 2) ^ 2 := by
        have h1 : 1 + t ^ 2 ≤ 2 * t ^ 2 := by linarith [one_le_pow₀ (n := 2) hge1]
        calc (1 + t ^ 2) * (‖u‖ ^ 2 / 8)
          _ ≤ (2 * t ^ 2) * (‖u‖ ^ 2 / 8) := by gcongr
          _ = (t * ‖u‖ / 2) ^ 2 := by ring
      have hbound2 : ‖g (x + t • u)‖ ≤ M₂ * (1 + t ^ 2)⁻¹ := by
        have hpos_m : 0 < (1 + t ^ 2) * (‖u‖ ^ 2 / 8) := by positivity
        calc ‖g (x + t • u)‖
          _ ≤ SchwartzMap.seminorm ℝ 2 0 g / (t * ‖u‖ / 2) ^ 2 :=
              (le_div_iff₀ htu_pos).mpr (by linarith)
          _ ≤ SchwartzMap.seminorm ℝ 2 0 g / ((1 + t ^ 2) * (‖u‖ ^ 2 / 8)) := by gcongr
          _ = M₂ * (1 + t ^ 2)⁻¹ := by simp only [M₂, div_eq_mul_inv, mul_inv]; ring
      have hnonneg : 0 ≤ (Ioc 0 T₀).indicator (fun _ ↦ M₀) t := by
        rw [indicator_of_notMem (s := Ioc 0 T₀) (fun h ↦ ht_le.not_ge h.2)]
      exact hbound2.trans (le_add_of_nonneg_left hnonneg)

/-- Fréchet differentiability of `regDbtFixed u ε f` for Schwartz `f`, `u ≠ 0`, and `0 < ε`. -/
private lemma hasFDerivAt_regDbtFixed (f : 𝓢(E, F)) {u : E} (hu : u ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (x₀ : E) :
    HasFDerivAt (regDbtFixed u ε f) (regDbtFixed u ε (SchwartzMap.fderivCLM ℝ E F f) x₀) x₀ := by
  let g := SchwartzMap.fderivCLM ℝ E F f
  obtain ⟨B, hB_int, hB⟩ := schwartz_ray_ball_majorant g hu x₀
  have hF_meas : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-ε * t) • f (x + t • u))
        (volume.restrict (Ioi 0)) :=
    .of_forall fun _ ↦ (by fun_prop : Continuous _).aestronglyMeasurable
  have hF_int : Integrable (fun t : ℝ ↦ Real.exp (-ε * t) • f (x₀ + t • u))
      (volume.restrict (Ioi 0)) :=
    integrableOn_exp_ray_of_schwartz f u hε x₀
  have hF'_meas : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-ε * t) • g (x₀ + t • u))
      (volume.restrict (Ioi 0)) :=
    (by fun_prop : Continuous _).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ x ∈ Metric.ball x₀ 1,
      ‖Real.exp (-ε * t) • g (x + t • u)‖ ≤ B t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) x hx
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hexp : Real.exp (-ε * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith
    exact (mul_le_of_le_one_left (norm_nonneg _) hexp).trans (hB x hx t ht)
  have h_diff : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ x ∈ Metric.ball x₀ 1,
      HasFDerivAt (fun y : E ↦ Real.exp (-ε * t) • f (y + t • u))
        (Real.exp (-ε * t) • g (x + t • u)) x := by
    filter_upwards with t x _
    have hadd : HasFDerivAt (fun y : E ↦ y + t • u) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).add_const (t • u)
    have hcomp := ((f.hasFDerivAt (x + t • u)).comp x hadd).const_smul (Real.exp (-ε * t))
    exact hcomp.congr_fderiv (by simp [g, ContinuousLinearMap.comp_id])
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ one_pos)
    hF_meas hF_int hF'_meas h_bound hB_int h_diff

/-- Fréchet derivative of `regDbtFixed u ε f` equals `regDbtFixed u ε (fderivCLM ℝ E F f)`. -/
private lemma fderiv_regDbtFixed (f : 𝓢(E, F)) {u : E} (hu : u ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    fderiv ℝ (regDbtFixed u ε f) = regDbtFixed u ε (SchwartzMap.fderivCLM ℝ E F f) := by
  ext x₀ : 1
  exact (hasFDerivAt_regDbtFixed f hu hε x₀).fderiv

end

/-- `regDbtFixed u ε f` is `C^n` with stabilized codomain universe `max u₁ u₂`. -/
private lemma regDbtFixed_contDiff_nat_aux.{u₁, u₂} {E : Type u₁} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    ∀ (n : ℕ) {G : Type (max u₁ u₂)} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      (f : 𝓢(E, G)) {u : E}, u ≠ 0 → ∀ {ε : ℝ}, 0 < ε →
      ContDiff ℝ (n : ℕ) (regDbtFixed u ε f) := by
  intro n
  induction n with
  | zero =>
    intro G _ _ _ f u hu ε hε
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x ↦
      (hasFDerivAt_regDbtFixed f hu hε x).differentiableAt.continuousAt
  | succ n ih =>
    intro G _ _ _ f u hu ε hε
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (hasFDerivAt_regDbtFixed f hu hε x).differentiableAt, by simp, ?_⟩
    rw [fderiv_regDbtFixed f hu hε]
    exact ih (SchwartzMap.fderivCLM ℝ E G f) hu hε

/-- Uniform bound on `iteratedFDeriv ℝ n (regDbtFixed u ε g)` with stabilized codomain universe. -/
private lemma regDbtFixed_iteratedFDeriv_bound.{u₁, u₂} {E : Type u₁} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    ∀ (n : ℕ) {G : Type (max u₁ u₂)} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      (g : 𝓢(E, G)) {u : E}, u ≠ 0 → ∀ {ε : ℝ}, 0 < ε →
      ∃ k : ℕ, ∃ C : ℝ,
        ∀ x : E, ‖iteratedFDeriv ℝ n (regDbtFixed u ε g) x‖ ≤ C * (1 + ‖x‖) ^ k := by
  intro n
  induction n with
  | zero =>
    intro G _ _ _ g u hu ε hε
    refine ⟨0, (SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ 2 0 g) * (Real.pi / ‖u‖),
      fun x ↦ ?_⟩
    simpa [norm_iteratedFDeriv_zero] using norm_regDbtFixed_le_of_schwartz g hu hε x
  | succ n ih =>
    intro G _ _ _ g u hu ε hε
    obtain ⟨k, C, hC⟩ := ih (SchwartzMap.fderivCLM ℝ E G g) hu hε
    refine ⟨k, C, fun x ↦ ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, fderiv_regDbtFixed g hu hε]
    exact hC x

/-- `regDbtFixed u ε f` has temperate growth for `u ≠ 0` and `0 < ε`. -/
theorem regDbtFixed_hasTemperateGrowth {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : 𝓢(E, F)) {u : E} (hu : u ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    (regDbtFixed u ε f).HasTemperateGrowth := by
  have hsmooth : ContDiff ℝ ∞ (regDbtFixed u ε f) := by
    rw [contDiff_infty]
    intro n
    cases n with
    | zero =>
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun x ↦
        (hasFDerivAt_regDbtFixed f hu hε x).differentiableAt.continuousAt
    | succ n =>
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨fun x ↦ (hasFDerivAt_regDbtFixed f hu hε x).differentiableAt, by simp, ?_⟩
      rw [fderiv_regDbtFixed f hu hε]
      exact regDbtFixed_contDiff_nat_aux n (SchwartzMap.fderivCLM ℝ E F f) hu hε
  refine ⟨hsmooth, ?_⟩
  intro n
  cases n with
  | zero =>
    refine ⟨0, (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 2 0 f) * (Real.pi / ‖u‖),
      fun x ↦ ?_⟩
    simpa [norm_iteratedFDeriv_zero] using norm_regDbtFixed_le_of_schwartz f hu hε x
  | succ n =>
    obtain ⟨k, C, hC⟩ := regDbtFixed_iteratedFDeriv_bound n (SchwartzMap.fderivCLM ℝ E F f) hu hε
    refine ⟨k, C, fun x ↦ ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, fderiv_regDbtFixed f hu hε]
    exact hC x

/-- The exponentially regularized fixed-direction divergent beam transform `𝒳_u^ε f` viewed as a
tempered distribution in `𝓢'(ℝ², ℂ)` for `0 < ε` (and `0` otherwise). -/
@[expose]
def regDbtDist (u : EuclideanSpace ℝ (Fin 2)) (hu : u ≠ 0) (ε : ℝ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ) :=
  if hε : 0 < ε then
    (regDbtFixed_hasTemperateGrowth f hu hε).toTemperedDistribution volume
  else
    0

/-- Definitional formula for `regDbtDist`. -/
theorem regDbtDist_def (u : EuclideanSpace ℝ (Fin 2)) (hu : u ≠ 0) (ε : ℝ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    regDbtDist u hu ε f =
      if hε : 0 < ε then
        (regDbtFixed_hasTemperateGrowth f hu hε).toTemperedDistribution volume
      else
        0 := rfl

/-- Evaluation of `regDbtDist u hu ε f` on a Schwartz test function `φ` for `0 < ε`. -/
@[simp]
theorem regDbtDist_apply (u : EuclideanSpace ℝ (Fin 2)) (hu : u ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (f φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    regDbtDist u hu ε f φ =
      ∫ x : EuclideanSpace ℝ (Fin 2), φ x * regDbtFixed u ε f x := by
  rw [regDbtDist_def]
  split_ifs
  simp [Function.HasTemperateGrowth.toTemperedDistribution_apply]

/-- **Fourier transform of the regularized DBT distribution**:
`𝓕 (regDbtDist u hu ε f) φ = ∫ ξ, φ ξ * 𝓕 f ξ * (ε - i 2π ⟪u, ξ⟫)⁻¹` for `0 < ε`. -/
theorem fourier_regDbtDist_apply (u : EuclideanSpace ℝ (Fin 2)) (hu : u ≠ 0) {ε : ℝ}
    (hε : 0 < ε) (f φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    𝓕 (regDbtDist u hu ε f) φ =
      ∫ ξ : EuclideanSpace ℝ (Fin 2),
        φ ξ * 𝓕 f ξ * ((ε : ℂ) - Complex.I * (2 * Real.pi * ⟪u, ξ⟫))⁻¹ := by
  rw [TemperedDistribution.fourier_apply, regDbtDist_apply u hu hε]
  let E2 := EuclideanSpace ℝ (Fin 2)
  have hint_yt : Integrable
      (Function.uncurry fun (y : E2) (t : ℝ) ↦
        (𝓕 φ) y * (Real.exp (-ε * t) • f (y + t • u)))
      ((volume : Measure E2).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hcont : Continuous fun p : E2 × ℝ ↦
        (𝓕 φ) p.1 * (Real.exp (-ε * p.2) • f (p.1 + p.2 • u)) := by fun_prop
    have hi1 : Integrable (fun y : E2 ↦ ‖(𝓕 φ) y‖) volume := (𝓕 φ).integrable.norm
    have hi2 : Integrable (fun t : ℝ ↦ Real.exp (-ε * t) * SchwartzMap.seminorm ℝ 0 0 f)
        (volume.restrict (Ioi (0 : ℝ))) :=
      (exp_neg_integrableOn_Ioi 0 (b := ε) hε).mul_const _
    refine (hi1.mul_prod hi2).mono' hcont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Function.uncurry_apply_pair, norm_mul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
      ← mul_assoc]
    have hnn : 0 ≤ ‖(𝓕 φ) p.1‖ * Real.exp (-ε * p.2) := by positivity
    calc ‖(𝓕 φ) p.1‖ * Real.exp (-ε * p.2) * ‖f (p.1 + p.2 • u)‖
      _ ≤ ‖(𝓕 φ) p.1‖ * Real.exp (-ε * p.2) * SchwartzMap.seminorm ℝ 0 0 f :=
          mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ f _) hnn
      _ = ‖(𝓕 φ) p.1‖ * (Real.exp (-ε * p.2) * SchwartzMap.seminorm ℝ 0 0 f) := mul_assoc _ _ _
  have hstep1 :
      (∫ y : E2, (𝓕 φ) y * regDbtFixed u ε f y) =
        ∫ t in Ioi (0 : ℝ), ∫ y : E2, (𝓕 φ) y * (Real.exp (-ε * t) • f (y + t • u)) := by
    have heq : (fun y : E2 ↦ (𝓕 φ) y * regDbtFixed u ε f y) =
        fun y : E2 ↦ ∫ t in Ioi (0 : ℝ), (𝓕 φ) y * (Real.exp (-ε * t) • f (y + t • u)) := by
      ext y
      rw [regDbtFixed_apply, integral_const_mul]
    rw [heq, integral_integral_swap hint_yt]
  have hstep2 : ∀ t : ℝ,
      (∫ y : E2, (𝓕 φ) y * (Real.exp (-ε * t) • f (y + t • u))) =
        ∫ ξ : E2, φ ξ * 𝓕 f ξ *
          (Complex.exp (-((ε : ℂ) * (t : ℂ))) *
            Complex.exp (Complex.I * (2 * Real.pi * ⟪u, ξ⟫ * t))) := by
    intro t
    have hshift :
        (∫ y : E2, (𝓕 φ) y * (Real.exp (-ε * t) • f (y + t • u))) =
          ∫ w : E2, (𝓕 φ) (w - t • u) * (Real.exp (-ε * t) • f w) := by
      have h0 := integral_add_right_eq_self (μ := (volume : Measure E2))
        (fun w : E2 ↦ (𝓕 φ) (w - t • u) * (Real.exp (-ε * t) • f w)) (t • u)
      simpa only [add_sub_cancel_right] using h0
    rw [hshift]
    have hint_wξ : Integrable
        (Function.uncurry fun (w ξ : E2) ↦
          (φ ξ * Complex.exp (-Complex.I * (2 * Real.pi * ⟪w - t • u, ξ⟫))) *
            (Real.exp (-ε * t) • f w))
        ((volume : Measure E2).prod volume) := by
      have hcont : Continuous fun p : E2 × E2 ↦
          (φ p.2 * Complex.exp (-Complex.I * (2 * Real.pi * ⟪p.1 - t • u, p.2⟫))) *
            (Real.exp (-ε * t) • f p.1) := by fun_prop
      have hi1 : Integrable (fun w : E2 ↦ Real.exp (-ε * t) * ‖f w‖) volume :=
        f.integrable.norm.const_mul _
      have hi2 : Integrable (fun ξ : E2 ↦ ‖φ ξ‖) volume := φ.integrable.norm
      refine (hi1.mul_prod hi2).mono' hcont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
      have hosc : ‖Complex.exp (-Complex.I * (2 * Real.pi * ⟪p.1 - t • u, p.2⟫))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      rw [Function.uncurry_apply_pair, norm_mul, norm_mul, hosc, mul_one, norm_smul,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      ring_nf
      exact le_rfl
    have hinner :
        (∫ w : E2, (𝓕 φ) (w - t • u) * (Real.exp (-ε * t) • f w)) =
          ∫ w : E2, ∫ ξ : E2,
            (φ ξ * Complex.exp (-Complex.I * (2 * Real.pi * ⟪w - t • u, ξ⟫))) *
              (Real.exp (-ε * t) • f w) := by
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      dsimp only
      rw [fourier_eq_integral_inner, integral_mul_const]
      congr 1
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [real_inner_comm]
    rw [hinner, integral_integral_swap hint_wξ]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    have hsplit : (fun w : E2 ↦
          (φ ξ * Complex.exp (-Complex.I * (2 * Real.pi * ⟪w - t • u, ξ⟫))) *
            (Real.exp (-ε * t) • f w)) =
        fun w : E2 ↦
          (φ ξ *
            (Complex.exp (-((ε : ℂ) * (t : ℂ))) *
              Complex.exp (Complex.I * (2 * Real.pi * ⟪u, ξ⟫ * t)))) *
            (f w * Complex.exp (-Complex.I * (2 * Real.pi * ⟪w, ξ⟫))) := by
      ext w
      have hsub : ⟪w - t • u, ξ⟫ = ⟪w, ξ⟫ - t * ⟪u, ξ⟫ := by
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      have hexp0 : (Complex.ofReal (Real.exp (-ε * t))) =
          Complex.exp (-((ε : ℂ) * (t : ℂ))) := by
        rw [Complex.ofReal_exp]
        congr 1
        push_cast
        ring
      have hexp :
          Complex.exp (-Complex.I * (2 * Real.pi * ((⟪w, ξ⟫ - t * ⟪u, ξ⟫ : ℝ) : ℂ))) =
            Complex.exp (Complex.I * (2 * Real.pi * ⟪u, ξ⟫ * t)) *
              Complex.exp (-Complex.I * (2 * Real.pi * ⟪w, ξ⟫)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hsub, Complex.real_smul, hexp0, hexp]
      ring
    rw [hsplit, integral_const_mul, ← fourier_eq_integral_inner]
    ring
  have hint_tξ : Integrable
      (Function.uncurry fun (t : ℝ) (ξ : E2) ↦
        φ ξ * 𝓕 f ξ *
          (Complex.exp (-((ε : ℂ) * (t : ℂ))) *
            Complex.exp (Complex.I * (2 * Real.pi * ⟪u, ξ⟫ * t))))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hcont : Continuous fun p : ℝ × E2 ↦
        φ p.2 * 𝓕 f p.2 *
          (Complex.exp (-((ε : ℂ) * (p.1 : ℂ))) *
            Complex.exp (Complex.I * (2 * Real.pi * ⟪u, p.2⟫ * p.1))) := by fun_prop
    have hi1 : Integrable (fun t : ℝ ↦ Real.exp (-ε * t)) (volume.restrict (Ioi (0 : ℝ))) :=
      exp_neg_integrableOn_Ioi 0 (b := ε) hε
    have hi2 : Integrable (fun ξ : E2 ↦ ‖φ ξ‖ * SchwartzMap.seminorm ℝ 0 0 (𝓕 f)) volume :=
      φ.integrable.norm.mul_const _
    refine (hi1.mul_prod hi2).mono' hcont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have hn1 : ‖Complex.exp (-((ε : ℂ) * (p.1 : ℂ)))‖ = Real.exp (-ε * p.1) := by
      rw [Complex.norm_exp]; simp
    have hn2 : ‖Complex.exp (Complex.I * (2 * Real.pi * ⟪u, p.2⟫ * p.1))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [Function.uncurry_apply_pair, norm_mul, norm_mul, norm_mul, hn1, hn2, mul_one]
    calc (‖φ p.2‖ * ‖𝓕 f p.2‖) * Real.exp (-ε * p.1)
      _ = Real.exp (-ε * p.1) * (‖φ p.2‖ * ‖𝓕 f p.2‖) := mul_comm _ _
      _ ≤ Real.exp (-ε * p.1) * (‖φ p.2‖ * SchwartzMap.seminorm ℝ 0 0 (𝓕 f)) := by
          gcongr
          exact SchwartzMap.norm_le_seminorm ℝ (𝓕 f) p.2
  rw [hstep1, setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hstep2 t,
    integral_integral_swap hint_tξ]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [integral_const_mul, integral_cexp_reg_Ioi hε ⟪u, ξ⟫]

/-- **Distributional limit of `𝓕 (regDbtDist u hu ε f)` as `ε → 0⁺`**:
`𝓕 (regDbtDist u hu ε f) φ → 𝓕 (dbtDist u hu f) φ`. -/
theorem tendsto_fourier_regDbtDist_apply (u : EuclideanSpace ℝ (Fin 2)) (hu : u ≠ 0)
    (f φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    Tendsto (fun ε : ℝ ↦ 𝓕 (regDbtDist u hu ε f) φ) (𝓝[>] 0) (𝓝 (𝓕 (dbtDist u hu f) φ)) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  set C : ℝ := (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 2 0 f) * (Real.pi / ‖u‖)
  have hlim : Tendsto
      (fun ε : ℝ ↦ ∫ y : E2, (𝓕 φ) y * regDbtFixed u ε f y)
      (𝓝[>] 0) (𝓝 (∫ y : E2, (𝓕 φ) y * dbtFixed u f y)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y : E2 ↦ ‖(𝓕 φ) y‖ * C) ?_ ?_ ((𝓕 φ).integrable.norm.mul_const C) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact ((𝓕 φ).continuous.mul
        (regDbtFixed_hasTemperateGrowth f hu hε).1.continuous).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards with y
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_regDbtFixed_le_of_schwartz f hu hε y) (norm_nonneg _)
    · filter_upwards with y
      have hray : Tendsto (fun ε : ℝ ↦ regDbtFixed u ε f y)
          (𝓝[>] 0) (𝓝 (dbtFixed u f y)) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun t : ℝ ↦ ‖f (y + t • u)‖) ?_ ?_
          (integrableOn_ray_of_schwartz f hu y).norm ?_
        · filter_upwards [self_mem_nhdsWithin] with ε _
          exact (by fun_prop : Continuous _).aestronglyMeasurable
        · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
          have hexp : Real.exp (-ε * t) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            nlinarith
          exact mul_le_of_le_one_left (norm_nonneg _) hexp
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
          have h0 : Tendsto (fun ε : ℝ ↦ Real.exp (-ε * t) • f (y + t • u))
              (𝓝[>] 0) (𝓝 (Real.exp (-0 * t) • f (y + t • u))) :=
            Tendsto.mono_left (by fun_prop : Continuous _).continuousAt nhdsWithin_le_nhds
          simpa using h0
      exact tendsto_const_nhds.mul hray
  rw [TemperedDistribution.fourier_apply, dbtDist_apply]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [TemperedDistribution.fourier_apply, regDbtDist_apply u hu hε]

end RegularizedDBT

section OrthogonalSlicing

/-- Counter-clockwise 90-degree rotation `(-u₁, u₀)` of `u = (u₀, u₁)` in `ℝ²`. -/
@[expose]
def perpVec (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(u 1), u 0]

/-- Definitional formula for `perpVec`. -/
theorem perpVec_def (u : EuclideanSpace ℝ (Fin 2)) :
    perpVec u = WithLp.toLp 2 ![-(u 1), u 0] := rfl

/-- `perpVec u` has the same Euclidean norm as `u`. -/
theorem norm_perpVec (u : EuclideanSpace ℝ (Fin 2)) :
    ‖perpVec u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [perpVec_def]
  ring

/-- `u` and `perpVec u` are orthogonal in `ℝ²`. -/
theorem inner_self_perpVec (u : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, perpVec u⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [perpVec_def]
  ring

/-- Inner product of `u` with `s • u + r • perpVec u` when `‖u‖ = 1`. -/
private lemma inner_u_slice {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (s r : ℝ) :
    ⟪u, s • u + r • perpVec u⟫ = s := by
  rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
    inner_self_perpVec, hu]
  ring

/-- Norm preservation for `p ↦ p 0 • u + p 1 • perpVec u` when `‖u‖ = 1`. -/
theorem norm_smul_add_smul_perpVec (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p 0 • u + p 1 • perpVec u‖ = ‖p‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, inner_self_perpVec, norm_perpVec, hu,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Orthogonal rotation `p ↦ p 0 • u + p 1 • perpVec u` on `ℝ²` for a unit vector `u`. -/
@[expose]
def orthoRotEquiv (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometry.toLinearIsometryEquiv
    { toLinearMap :=
        { toFun := fun p ↦ p 0 • u + p 1 • perpVec u
          map_add' := fun p q ↦ by simp [add_smul]; abel
          map_smul' := fun c p ↦ by simp [mul_smul, smul_add] }
      norm_map' := norm_smul_add_smul_perpVec u hu } rfl

/-- Evaluation formula for `orthoRotEquiv`. -/
@[simp]
theorem orthoRotEquiv_apply (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1)
    (p : EuclideanSpace ℝ (Fin 2)) :
    orthoRotEquiv u hu p = p 0 • u + p 1 • perpVec u := rfl

/-- Orthogonal Fubini slicing `∫ ξ, F ξ = ∫ s, ∫ r, F (s • u + r • perpVec u)` for `‖u‖ = 1`. -/
private lemma integral_orthoRot_slice {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {F : EuclideanSpace ℝ (Fin 2) → ℂ} (hF : Integrable F) :
    (∫ ξ : EuclideanSpace ℝ (Fin 2), F ξ) =
      ∫ s : ℝ, ∫ r : ℝ, F (s • u + r • perpVec u) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  have hrot : (∫ ξ : E2, F ξ) = ∫ p : E2, F (p 0 • u + p 1 • perpVec u) := by
    rw [← (orthoRotEquiv u hu).measurePreserving.integral_comp
      (orthoRotEquiv u hu).toHomeomorph.measurableEmbedding F]
    rfl
  have hmp_cons := EuclideanSpace.measurePreserving_consEquivL 1
  have hmp_prod : MeasurePreserving
      (fun sr : ℝ × ℝ ↦ (sr.1, EuclideanSpace.finOneEquivReal.symm sr.2))
      ((volume : Measure ℝ).prod volume)
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :=
    (MeasurePreserving.id volume).prod EuclideanSpace.finOneEquivReal.symm.measurePreserving
  have hmp_tot : MeasurePreserving
      (fun sr : ℝ × ℝ ↦
        (EuclideanSpace.consEquivL ℝ 1) (sr.1, EuclideanSpace.finOneEquivReal.symm sr.2))
      ((volume : Measure ℝ).prod volume) (volume : Measure E2) :=
    hmp_cons.comp hmp_prod
  have hemb : MeasurableEmbedding
      (fun sr : ℝ × ℝ ↦
        (EuclideanSpace.consEquivL ℝ 1) (sr.1, EuclideanSpace.finOneEquivReal.symm sr.2)) :=
    (((Homeomorph.refl ℝ).prodCongr
        EuclideanSpace.finOneEquivReal.symm.toHomeomorph).trans
      (EuclideanSpace.consEquivL ℝ 1).toHomeomorph).measurableEmbedding
  have hF_rot : Integrable (fun p : E2 ↦ F (p 0 • u + p 1 • perpVec u)) volume := by
    have hcomp := ((orthoRotEquiv u hu).measurePreserving.integrable_comp_emb
      (orthoRotEquiv u hu).toHomeomorph.measurableEmbedding).mpr hF
    simpa [Function.comp_def] using hcomp
  have hF_sr : Integrable
      (fun sr : ℝ × ℝ ↦ F (sr.1 • u + sr.2 • perpVec u))
      ((volume : Measure ℝ).prod volume) := by
    have hcomp := (hmp_tot.integrable_comp_emb hemb).mpr hF_rot
    refine hcomp.congr (.of_forall fun sr ↦ ?_)
    dsimp only [Function.comp_apply]
    simp [EuclideanSpace.consEquivL_apply]
  rw [hrot, ← hmp_tot.integral_comp hemb (fun p : E2 ↦ F (p 0 • u + p 1 • perpVec u))]
  have hprod_eq :
      (∫ sr : ℝ × ℝ,
        F (((EuclideanSpace.consEquivL ℝ 1)
            (sr.1, EuclideanSpace.finOneEquivReal.symm sr.2)) 0 • u +
          ((EuclideanSpace.consEquivL ℝ 1)
            (sr.1, EuclideanSpace.finOneEquivReal.symm sr.2)) 1 • perpVec u)
          ∂((volume : Measure ℝ).prod volume)) =
        ∫ sr : ℝ × ℝ, F (sr.1 • u + sr.2 • perpVec u)
          ∂((volume : Measure ℝ).prod volume) := by
    refine integral_congr_ae (.of_forall fun sr ↦ ?_)
    simp [EuclideanSpace.consEquivL_apply]
  rw [hprod_eq, MeasureTheory.integral_prod _ hF_sr]

/-- Pointwise rapid decay in both `(s, r)` along orthogonal coordinates `s • u + r • perpVec u`. -/
private lemma slice_pointwise_bound {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (k : ℕ) (s r : ℝ) :
    ‖ψ (s • u + r • perpVec u)‖ ≤
      (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ k 0 ψ +
        SchwartzMap.seminorm ℂ 2 0 ψ + SchwartzMap.seminorm ℂ (k + 2) 0 ψ) *
        (1 + |s| ^ k)⁻¹ * (1 + r ^ 2)⁻¹ := by
  set x : EuclideanSpace ℝ (Fin 2) := s • u + r • perpVec u
  have hx_norm : ‖x‖ = ‖(WithLp.toLp 2 ![s, r] : EuclideanSpace ℝ (Fin 2))‖ :=
    norm_smul_add_smul_perpVec u hu (WithLp.toLp 2 ![s, r])
  have hx_sq : ‖x‖ ^ 2 = s ^ 2 + r ^ 2 := by
    rw [hx_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hs_le : |s| ≤ ‖x‖ := by
    refine (sq_le_sq₀ (abs_nonneg s) (norm_nonneg x)).mp ?_
    rw [sq_abs]
    linarith [sq_nonneg r]
  have hr_le : |r| ≤ ‖x‖ := by
    refine (sq_le_sq₀ (abs_nonneg r) (norm_nonneg x)).mp ?_
    rw [sq_abs]
    linarith [sq_nonneg s]
  have hb0 : 1 * ‖ψ x‖ ≤ SchwartzMap.seminorm ℂ 0 0 ψ := by
    simpa using SchwartzMap.norm_le_seminorm ℂ ψ x
  have hbk : |s| ^ k * ‖ψ x‖ ≤ SchwartzMap.seminorm ℂ k 0 ψ := by
    calc |s| ^ k * ‖ψ x‖ ≤ ‖x‖ ^ k * ‖ψ x‖ := by gcongr
      _ ≤ SchwartzMap.seminorm ℂ k 0 ψ := SchwartzMap.norm_pow_mul_le_seminorm ℂ ψ k x
  have hb2 : r ^ 2 * ‖ψ x‖ ≤ SchwartzMap.seminorm ℂ 2 0 ψ := by
    have hr2 : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
    rw [hr2]
    calc |r| ^ 2 * ‖ψ x‖ ≤ ‖x‖ ^ 2 * ‖ψ x‖ := by gcongr
      _ ≤ SchwartzMap.seminorm ℂ 2 0 ψ := SchwartzMap.norm_pow_mul_le_seminorm ℂ ψ 2 x
  have hbk2 : |s| ^ k * r ^ 2 * ‖ψ x‖ ≤ SchwartzMap.seminorm ℂ (k + 2) 0 ψ := by
    have hr2 : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
    rw [hr2]
    calc |s| ^ k * |r| ^ 2 * ‖ψ x‖
      _ ≤ ‖x‖ ^ k * ‖x‖ ^ 2 * ‖ψ x‖ := by gcongr
      _ = ‖x‖ ^ (k + 2) * ‖ψ x‖ := by ring
      _ ≤ SchwartzMap.seminorm ℂ (k + 2) 0 ψ :=
          SchwartzMap.norm_pow_mul_le_seminorm ℂ ψ (k + 2) x
  have hprod_pos : 0 < (1 + |s| ^ k) * (1 + r ^ 2) := by positivity
  rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ hprod_pos]
  calc ‖ψ x‖ * ((1 + |s| ^ k) * (1 + r ^ 2))
    _ = 1 * ‖ψ x‖ + |s| ^ k * ‖ψ x‖ + r ^ 2 * ‖ψ x‖ + |s| ^ k * r ^ 2 * ‖ψ x‖ := by ring
    _ ≤ SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ k 0 ψ +
          SchwartzMap.seminorm ℂ 2 0 ψ + SchwartzMap.seminorm ℂ (k + 2) 0 ψ := by linarith

/-- Integrability of `r ↦ ψ (s • u + r • perpVec u)` along the orthogonal line. -/
private lemma integrable_slice {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (s : ℝ) :
    Integrable (fun r : ℝ ↦ ψ (s • u + r • perpVec u)) := by
  set M : ℝ := SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ 0 0 ψ +
    SchwartzMap.seminorm ℂ 2 0 ψ + SchwartzMap.seminorm ℂ 2 0 ψ
  refine (integrable_inv_one_add_sq.const_mul (M * (1 + |s| ^ 0)⁻¹)).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (.of_forall fun r ↦ ?_)
  simpa [M, mul_assoc] using slice_pointwise_bound hu ψ 0 s r

/-- Derivative under the integral sign for `s ↦ ∫ r, ψ (s • u + r • perpVec u)`. -/
private lemma hasDerivAt_slice {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ r : ℝ, ψ (s • u + r • perpVec u))
      (∫ r : ℝ, (LineDeriv.lineDerivOp u ψ) (s₀ • u + r • perpVec u)) s₀ := by
  let dψ := LineDeriv.lineDerivOp u ψ
  set M : ℝ := SchwartzMap.seminorm ℂ 0 0 dψ + SchwartzMap.seminorm ℂ 0 0 dψ +
    SchwartzMap.seminorm ℂ 2 0 dψ + SchwartzMap.seminorm ℂ 2 0 dψ
  have hM_nn : 0 ≤ M := by
    dsimp only [M]
    have := apply_nonneg (SchwartzMap.seminorm ℂ 0 0) dψ
    have := apply_nonneg (SchwartzMap.seminorm ℂ 2 0) dψ
    linarith
  have h_bound : ∀ᵐ r : ℝ, ∀ s ∈ Metric.ball s₀ 1,
      ‖dψ (s • u + r • perpVec u)‖ ≤ M * (1 + r ^ 2)⁻¹ := by
    filter_upwards with r s _
    have hb := slice_pointwise_bound hu dψ 0 s r
    have hinv : (1 + |(s : ℝ)| ^ 0)⁻¹ ≤ 1 := by simp; norm_num
    calc ‖dψ (s • u + r • perpVec u)‖
      _ ≤ M * (1 + |s| ^ 0)⁻¹ * (1 + r ^ 2)⁻¹ := hb
      _ ≤ M * 1 * (1 + r ^ 2)⁻¹ := by gcongr
      _ = M * (1 + r ^ 2)⁻¹ := by ring
  have h_diff : ∀ᵐ r : ℝ, ∀ s ∈ Metric.ball s₀ 1,
      HasDerivAt (fun t : ℝ ↦ ψ (t • u + r • perpVec u)) (dψ (s • u + r • perpVec u)) s := by
    filter_upwards with r s _
    have hline : HasDerivAt (fun t : ℝ ↦ t • u + r • perpVec u) u s := by
      simpa using ((hasDerivAt_id s).smul_const u).add_const (r • perpVec u)
    have hcomp := (ψ.hasFDerivAt (s • u + r • perpVec u)).comp_hasDerivAt s hline
    dsimp only [Function.comp_def] at hcomp
    simpa [dψ, SchwartzMap.lineDerivOp_apply_eq_fderiv] using hcomp
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ one_pos)
    (.of_forall fun _ ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    (integrable_slice hu ψ s₀)
    (by fun_prop : Continuous _).aestronglyMeasurable
    h_bound (integrable_inv_one_add_sq.const_mul M) h_diff).2

/-- Smoothness and iterated derivatives of `s ↦ ∫ r, ψ (s • u + r • perpVec u)` for all `n : ℕ`. -/
private lemma slice_contDiff_and_iteratedDeriv {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    ∀ (n : ℕ) (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)),
      ContDiff ℝ (n : ℕ) (fun s : ℝ ↦ ∫ r : ℝ, ψ (s • u + r • perpVec u)) ∧
        ∀ s : ℝ, iteratedDeriv n (fun t : ℝ ↦ ∫ r : ℝ, ψ (t • u + r • perpVec u)) s =
          ∫ r : ℝ, ((LineDeriv.lineDerivOpCLM ℂ
            𝓢(EuclideanSpace ℝ (Fin 2), ℂ) u ^ n) ψ) (s • u + r • perpVec u) := by
  intro n
  induction n with
  | zero =>
    intro ψ
    refine ⟨?_, fun s ↦ by simp⟩
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_slice hu ψ s).differentiableAt.continuousAt
  | succ n ih =>
    intro ψ
    obtain ⟨hcd, hiter⟩ := ih (LineDeriv.lineDerivOp u ψ)
    have hderiv_eq : deriv (fun t : ℝ ↦ ∫ r : ℝ, ψ (t • u + r • perpVec u)) =
        fun t : ℝ ↦ ∫ r : ℝ, (LineDeriv.lineDerivOp u ψ) (t • u + r • perpVec u) := by
      ext t
      exact (hasDerivAt_slice hu ψ t).deriv
    refine ⟨?_, fun s ↦ ?_⟩
    · rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun s ↦ (hasDerivAt_slice hu ψ s).differentiableAt, by simp, ?_⟩
      rw [hderiv_eq]
      exact hcd
    · rw [iteratedDeriv_succ', hderiv_eq, hiter s]
      simp [pow_succ]

/-- Continuous linear slicing operator `φ ↦ (s ↦ ∫ r, φ (s • u + r • perpVec u))` on `𝓢(ℝ², ℂ)`. -/
@[expose]
def sliceSchwartzCLM (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    𝓢(EuclideanSpace ℝ (Fin 2), ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.mkCLM
    (fun φ s ↦ ∫ r : ℝ, φ (s • u + r • perpVec u))
    (fun φ₁ φ₂ s ↦ by
      simp only [add_apply]
      exact integral_add (integrable_slice hu φ₁ s) (integrable_slice hu φ₂ s))
    (fun a φ s ↦ by
      simp only [smul_apply, RingHom.id_apply]
      exact integral_smul a (fun r : ℝ ↦ φ (s • u + r • perpVec u)))
    (fun φ ↦ by
      rw [contDiff_infty]
      intro n
      exact (slice_contDiff_and_iteratedDeriv hu n φ).1)
    (fun ⟨k, n⟩ ↦ by
      let E2 := EuclideanSpace ℝ (Fin 2)
      let D : 𝓢(E2, ℂ) →L[ℂ] 𝓢(E2, ℂ) := LineDeriv.lineDerivOpCLM ℂ 𝓢(E2, ℂ) u ^ n
      have hb (m : ℕ) : ∃ s_m : Finset (ℕ × ℕ), ∃ C_m : NNReal, C_m ≠ 0 ∧
          (SchwartzMap.seminorm ℂ m 0).comp D.toLinearMap ≤
            C_m • s_m.sup (schwartzSeminormFamily ℂ E2 ℂ) :=
        Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E2 ℂ) _
          (((schwartz_withSeminorms ℂ E2 ℂ).continuous_seminorm (m, 0)).comp D.continuous)
      obtain ⟨s₀, C₀, _, hC₀⟩ := hb 0
      obtain ⟨sk, Ck, _, hCk⟩ := hb k
      obtain ⟨s₂, C₂, _, hC₂⟩ := hb 2
      obtain ⟨sk2, Ck2, _, hCk2⟩ := hb (k + 2)
      let S : Finset (ℕ × ℕ) := s₀ ∪ sk ∪ s₂ ∪ sk2
      let C : ℝ := ((C₀ : ℝ) + (Ck : ℝ) + (C₂ : ℝ) + (Ck2 : ℝ)) * Real.pi
      have hC_nn : 0 ≤ C := by positivity
      refine ⟨S, C, hC_nn, fun φ s ↦ ?_⟩
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        (slice_contDiff_and_iteratedDeriv hu n φ).2 s]
      let ψ : 𝓢(E2, ℂ) := D φ
      set M : ℝ := SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ k 0 ψ +
        SchwartzMap.seminorm ℂ 2 0 ψ + SchwartzMap.seminorm ℂ (k + 2) 0 ψ
      have hM_nn : 0 ≤ M := by
        dsimp only [M]
        have := apply_nonneg (SchwartzMap.seminorm ℂ 0 0) ψ
        have := apply_nonneg (SchwartzMap.seminorm ℂ k 0) ψ
        have := apply_nonneg (SchwartzMap.seminorm ℂ 2 0) ψ
        have := apply_nonneg (SchwartzMap.seminorm ℂ (k + 2) 0) ψ
        linarith
      have h_int_bound : ‖s‖ ^ k * ‖∫ r : ℝ, ψ (s • u + r • perpVec u)‖ ≤ M * Real.pi := by
        have h1 : ‖∫ r : ℝ, ψ (s • u + r • perpVec u)‖ ≤
            M * (1 + |s| ^ k)⁻¹ * Real.pi := by
          calc ‖∫ r : ℝ, ψ (s • u + r • perpVec u)‖
            _ ≤ ∫ r : ℝ, ‖ψ (s • u + r • perpVec u)‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ r : ℝ, M * (1 + |s| ^ k)⁻¹ * (1 + r ^ 2)⁻¹ :=
                integral_mono (integrable_slice hu ψ s).norm
                  (integrable_inv_one_add_sq.const_mul _)
                  (slice_pointwise_bound hu ψ k s)
            _ = M * (1 + |s| ^ k)⁻¹ * Real.pi := by
                rw [integral_const_mul, integral_univ_inv_one_add_sq]
        have hs_le : ‖s‖ ^ k ≤ 1 + |s| ^ k := by
          rw [Real.norm_eq_abs]
          linarith
        have hpos : 0 < 1 + |s| ^ k := by positivity
        calc ‖s‖ ^ k * ‖∫ r : ℝ, ψ (s • u + r • perpVec u)‖
          _ ≤ (1 + |s| ^ k) * (M * (1 + |s| ^ k)⁻¹ * Real.pi) :=
              mul_le_mul hs_le h1 (norm_nonneg _) (by positivity)
          _ = M * Real.pi := by
              field_simp [hpos.ne']
      have hbound_sem (m : ℕ) {sm : Finset (ℕ × ℕ)} {Cm : NNReal}
          (hsm : sm ⊆ S)
          (hCm : (SchwartzMap.seminorm ℂ m 0).comp D.toLinearMap ≤
            Cm • sm.sup (schwartzSeminormFamily ℂ E2 ℂ)) :
          SchwartzMap.seminorm ℂ m 0 ψ ≤
            (Cm : ℝ) * (S.sup (schwartzSeminormFamily ℂ E2 ℂ)) φ := by
        have h1 : SchwartzMap.seminorm ℂ m 0 ψ ≤
            (Cm : ℝ) * (sm.sup (schwartzSeminormFamily ℂ E2 ℂ)) φ := hCm φ
        have h2 : (sm.sup (schwartzSeminormFamily ℂ E2 ℂ)) φ ≤
            (S.sup (schwartzSeminormFamily ℂ E2 ℂ)) φ :=
          Seminorm.le_def.mp (Finset.sup_mono hsm) φ
        exact h1.trans (mul_le_mul_of_nonneg_left h2 Cm.coe_nonneg)
      have hM_le : M ≤ ((C₀ : ℝ) + (Ck : ℝ) + (C₂ : ℝ) + (Ck2 : ℝ)) *
          (S.sup (schwartzSeminormFamily ℂ E2 ℂ)) φ := by
        have h0 := hbound_sem 0 (by intro x hx; simp [S, hx]) hC₀
        have hk := hbound_sem k (by intro x hx; simp [S, hx]) hCk
        have h2 := hbound_sem 2 (by intro x hx; simp [S, hx]) hC₂
        have hk2 := hbound_sem (k + 2) (by intro x hx; simp [S, hx]) hCk2
        dsimp only [M]
        linarith
      calc ‖s‖ ^ k * ‖∫ r : ℝ, ψ (s • u + r • perpVec u)‖
        _ ≤ M * Real.pi := h_int_bound
        _ ≤ (((C₀ : ℝ) + (Ck : ℝ) + (C₂ : ℝ) + (Ck2 : ℝ)) *
              (S.sup (schwartzSeminormFamily ℂ E2 ℂ)) φ) * Real.pi :=
            mul_le_mul_of_nonneg_right hM_le Real.pi_pos.le
        _ = C * (S.sup (schwartzSeminormFamily ℂ E2 ℂ)) φ := by dsimp only [C]; ring)

/-- Orthogonal slice `s ↦ ∫ r, φ (s • u + r • perpVec u)` as a 1D Schwartz function. -/
@[expose]
def sliceSchwartz (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) : 𝓢(ℝ, ℂ) :=
  sliceSchwartzCLM u hu φ

/-- Definitional formula for `sliceSchwartz`. -/
theorem sliceSchwartz_def (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    sliceSchwartz u hu φ = sliceSchwartzCLM u hu φ := rfl

/-- Evaluation of `sliceSchwartz u hu φ` at `s : ℝ`. -/
@[simp]
theorem sliceSchwartz_apply (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (s : ℝ) :
    sliceSchwartz u hu φ s = ∫ r : ℝ, φ (s • u + r • perpVec u) := rfl

/-- The hyperplane Dirac distribution `δ(⟪u, ξ⟫)` in `𝓢'(ℝ², ℂ)` acting by
`φ ↦ ∫ r, φ (r • perpVec u)`. -/
@[expose]
def hyperplaneDelta (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    𝓢'(EuclideanSpace ℝ (Fin 2), ℂ) :=
  (TemperedDistribution.delta (0 : ℝ)).comp (sliceSchwartzCLM u hu)

/-- Evaluation of `hyperplaneDelta u hu` on a Schwartz test function `φ`. -/
@[simp]
theorem hyperplaneDelta_apply (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    hyperplaneDelta u hu φ = ∫ r : ℝ, φ (r • perpVec u) := by
  change (TemperedDistribution.delta (0 : ℝ)) (sliceSchwartz u hu φ) = _
  simp [TemperedDistribution.delta_apply, sliceSchwartz_apply]

/-- The directional Cauchy principal-value distribution `p.v. (-1 / (i 2π ⟪u, ξ⟫))` in `𝓢'(ℝ², ℂ)`
acting by `φ ↦ pvInvTwoPiIDist (sliceSchwartz u hu φ)`. -/
@[expose]
def dirPVInvTwoPiI (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    𝓢'(EuclideanSpace ℝ (Fin 2), ℂ) :=
  pvInvTwoPiIDist.comp (sliceSchwartzCLM u hu)

/-- Evaluation of `dirPVInvTwoPiI u hu` on a Schwartz test function `φ`. -/
@[simp]
theorem dirPVInvTwoPiI_apply (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    dirPVInvTwoPiI u hu φ = pvInvTwoPiIDist (sliceSchwartz u hu φ) := rfl

/-- **Distributional Fourier transform of the divergent beam transform (`\label{ftdbt}`)**:
`𝓕 (dbtDist u hu' f) = (ξ ↦ 𝓕 f ξ) • (dirPVInvTwoPiI u hu + (1 / 2) • hyperplaneDelta u hu)`. -/
theorem fourier_dbtDist (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1)
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    𝓕 (dbtDist u (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)) f) =
      TemperedDistribution.smulLeftCLM ℂ (fun ξ ↦ 𝓕 f ξ)
        (dirPVInvTwoPiI u hu + (1 / 2 : ℂ) • hyperplaneDelta u hu) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  ext φ
  let ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ 𝓕 f ξ) φ
  have hlim1 := tendsto_fourier_regDbtDist_apply u hu0 f φ
  have hlim2 := tendsto_integral_reg_exp_kernel (sliceSchwartz u hu ψ)
  have hbridge : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      𝓕 (regDbtDist u hu0 ε f) φ =
        ∫ s : ℝ, ((ε : ℂ) - Complex.I * (2 * Real.pi * s))⁻¹ * sliceSchwartz u hu ψ s := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [fourier_regDbtDist_apply u hu0 hε]
    have hint : Integrable
        (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
          φ ξ * 𝓕 f ξ * ((ε : ℂ) - Complex.I * (2 * Real.pi * ⟪u, ξ⟫))⁻¹) := by
      have hcont : Continuous
          (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
            φ ξ * 𝓕 f ξ * ((ε : ℂ) - Complex.I * (2 * Real.pi * ⟪u, ξ⟫))⁻¹) := by
        refine Continuous.mul (φ.continuous.mul (𝓕 f).continuous) ?_
        refine Continuous.inv₀ (by fun_prop) fun ξ h0 ↦ ?_
        have hre := congrArg Complex.re h0
        simp at hre
        linarith
      have hden_ge : ∀ ξ : EuclideanSpace ℝ (Fin 2),
          ε ≤ ‖(ε : ℂ) - Complex.I * (2 * Real.pi * ⟪u, ξ⟫)‖ := fun ξ ↦ by
        calc ε = |((ε : ℂ) - Complex.I * (2 * Real.pi * ⟪u, ξ⟫)).re| := by
              simp [abs_of_pos hε]
          _ ≤ ‖(ε : ℂ) - Complex.I * (2 * Real.pi * ⟪u, ξ⟫)‖ := Complex.abs_re_le_norm _
      refine (φ.integrable.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 (𝓕 f) * ε⁻¹)).mono'
        hcont.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
      rw [norm_mul, norm_mul, norm_inv]
      have hinv : ‖(ε : ℂ) - Complex.I * (2 * Real.pi * ⟪u, ξ⟫)‖⁻¹ ≤ ε⁻¹ :=
        inv_anti₀ hε (hden_ge ξ)
      calc ‖φ ξ‖ * ‖𝓕 f ξ‖ * ‖(ε : ℂ) - Complex.I * (2 * Real.pi * ⟪u, ξ⟫)‖⁻¹
        _ ≤ ‖φ ξ‖ * SchwartzMap.seminorm ℝ 0 0 (𝓕 f) * ε⁻¹ := by
            gcongr
            exact SchwartzMap.norm_le_seminorm ℝ (𝓕 f) ξ
        _ = ‖φ ξ‖ * (SchwartzMap.seminorm ℝ 0 0 (𝓕 f) * ε⁻¹) := mul_assoc _ _ _
    rw [integral_orthoRot_slice hu hint]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only
    rw [sliceSchwartz_apply, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    dsimp only
    have hψ : ψ (s • u + r • perpVec u) =
        𝓕 f (s • u + r • perpVec u) * φ (s • u + r • perpVec u) := by
      simp [ψ, SchwartzMap.smulLeftCLM_apply (𝓕 f).hasTemperateGrowth]
    rw [inner_u_slice hu s r, hψ]
    ring
  have heq := tendsto_nhds_unique (hlim1.congr' hbridge) hlim2
  rw [heq, TemperedDistribution.smulLeftCLM_apply_apply]
  simp [ψ, dirPVInvTwoPiI_apply, hyperplaneDelta_apply, sliceSchwartz_apply]

end OrthogonalSlicing

section InversionAndAnnihilation

/-- **Hyperplane Dirac annihilation (`\label{deltavanish}`)**:
multiplying `hyperplaneDelta u hu` by `⟪u, ξ⟫` annihilates the distribution, because
`⟪u, r • perpVec u⟫ = 0` for all `r : ℝ`. -/
theorem smulLeftCLM_inner_hyperplaneDelta (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    TemperedDistribution.smulLeftCLM ℂ (fun ξ ↦ (⟪u, ξ⟫ : ℂ)) (hyperplaneDelta u hu) = 0 := by
  ext φ
  have htg : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (⟪u, ξ⟫ : ℂ)).HasTemperateGrowth := by
    fun_prop
  simp [TemperedDistribution.smulLeftCLM_apply_apply, hyperplaneDelta_apply,
    SchwartzMap.smulLeftCLM_apply htg, inner_smul_right, inner_self_perpVec]

/-- **Directional Cauchy principal-value multiplier identity**:
multiplying `dirPVInvTwoPiI u hu` by `-i 2π ⟪u, ξ⟫` yields the constant distribution `1`
(`volume.toTemperedDistribution`). -/
theorem smulLeftCLM_neg_two_pi_I_inner_dirPVInvTwoPiI (u : EuclideanSpace ℝ (Fin 2))
    (hu : ‖u‖ = 1) :
    TemperedDistribution.smulLeftCLM ℂ (fun ξ ↦ -Complex.I * 2 * Real.pi * (⟪u, ξ⟫ : ℂ))
        (dirPVInvTwoPiI u hu) =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toTemperedDistribution := by
  ext φ
  have htg : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      -Complex.I * 2 * Real.pi * (⟪u, ξ⟫ : ℂ)).HasTemperateGrowth := by fun_prop
  have hs_tg : (fun s : ℝ ↦ (s : ℂ)).HasTemperateGrowth := by fun_prop
  let ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ -Complex.I * 2 * Real.pi * (⟪u, ξ⟫ : ℂ)) φ
  have hslice : sliceSchwartz u hu ψ =
      -(2 * Real.pi * Complex.I) •
        SchwartzMap.smulLeftCLM ℂ (fun s : ℝ ↦ (s : ℂ)) (sliceSchwartz u hu φ) := by
    ext s
    simp only [smul_apply, smul_eq_mul, sliceSchwartz_apply,
      SchwartzMap.smulLeftCLM_apply hs_tg]
    simp_rw [← mul_assoc]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply htg]
    dsimp only
    rw [inner_u_slice hu s r]
    ring
  rw [TemperedDistribution.smulLeftCLM_apply_apply]
  change dirPVInvTwoPiI u hu ψ = _
  rw [dirPVInvTwoPiI_apply, hslice, map_smul, smul_eq_mul]
  have h1 := DFunLike.congr_fun fourierInv_heavisideReal
    (SchwartzMap.smulLeftCLM ℂ (fun s : ℝ ↦ (s : ℂ)) (sliceSchwartz u hu φ))
  have h2 := DFunLike.congr_fun smulLeftCLM_neg_two_pi_I_mul_fourierInv_heavisideReal
    (sliceSchwartz u hu φ)
  have hdelta :
      TemperedDistribution.delta (0 : ℝ)
        (SchwartzMap.smulLeftCLM ℂ (fun s : ℝ ↦ (s : ℂ)) (sliceSchwartz u hu φ)) = 0 := by
    simp [TemperedDistribution.delta_apply, SchwartzMap.smulLeftCLM_apply hs_tg]
  simp only [add_apply, smul_apply, smul_eq_mul, hdelta, mul_zero, add_zero] at h1
  simp only [smul_apply, smul_eq_mul, TemperedDistribution.smulLeftCLM_apply_apply] at h2
  rw [h1] at h2
  rw [h2]
  simp only [Measure.toTemperedDistribution_apply, sliceSchwartz_apply]
  exact (integral_orthoRot_slice hu φ.integrable).symm

/-- **Fourier-domain inversion equation (`\label{ft_inv_dbt}`)**:
`(-i 2π ⟪u, ξ⟫) • 𝓕 (dbtDist u hu' f) = 𝓕 f` in `𝓢'(ℝ², ℂ)`. -/
theorem fourier_neg_lineDeriv_dbtDist (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1)
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ (fun ξ ↦ -Complex.I * 2 * Real.pi * (⟪u, ξ⟫ : ℂ))
        (𝓕 (dbtDist u (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)) f)) =
      ((𝓕 f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) := by
  rw [fourier_dbtDist u hu f]
  have htg_mul : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      -Complex.I * 2 * Real.pi * (⟪u, ξ⟫ : ℂ)).HasTemperateGrowth := by fun_prop
  have htg_f : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ 𝓕 f ξ).HasTemperateGrowth :=
    (𝓕 f).hasTemperateGrowth
  have htg_u : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (⟪u, ξ⟫ : ℂ)).HasTemperateGrowth := by
    fun_prop
  have hcomm :
      TemperedDistribution.smulLeftCLM ℂ (fun ξ ↦ -Complex.I * 2 * Real.pi * (⟪u, ξ⟫ : ℂ))
          (TemperedDistribution.smulLeftCLM ℂ (fun ξ ↦ 𝓕 f ξ)
            (dirPVInvTwoPiI u hu + (1 / 2 : ℂ) • hyperplaneDelta u hu)) =
        TemperedDistribution.smulLeftCLM ℂ (fun ξ ↦ 𝓕 f ξ)
          (TemperedDistribution.smulLeftCLM ℂ (fun ξ ↦ -Complex.I * 2 * Real.pi * (⟪u, ξ⟫ : ℂ))
            (dirPVInvTwoPiI u hu + (1 / 2 : ℂ) • hyperplaneDelta u hu)) := by
    rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply htg_f htg_mul,
      TemperedDistribution.smulLeftCLM_smulLeftCLM_apply htg_mul htg_f]
    congr 1
    ext ξ
    simp [mul_comm]
  rw [hcomm, map_add, map_smul, smulLeftCLM_neg_two_pi_I_inner_dirPVInvTwoPiI u hu]
  have hvanish :
      TemperedDistribution.smulLeftCLM ℂ (fun ξ ↦ -Complex.I * 2 * Real.pi * (⟪u, ξ⟫ : ℂ))
          (hyperplaneDelta u hu) = 0 := by
    have hfactor :
        (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ -Complex.I * 2 * Real.pi * (⟪u, ξ⟫ : ℂ)) =
          (-Complex.I * 2 * Real.pi) • (fun ξ ↦ (⟪u, ξ⟫ : ℂ)) := by
      ext ξ
      simp [smul_eq_mul]
    rw [hfactor, TemperedDistribution.smulLeftCLM_smul htg_u, smul_apply,
      smulLeftCLM_inner_hyperplaneDelta u hu, smul_zero]
  rw [hvanish, smul_zero, add_zero]
  ext φ
  simp only [TemperedDistribution.smulLeftCLM_apply_apply,
    Measure.toTemperedDistribution_apply, SchwartzMap.smulLeftCLM_apply htg_f,
    SchwartzMap.coe_apply, smul_eq_mul, mul_comm]

/-- **Fourier-analytic proof of `\label{ftoc1}`**:
applying `𝓕⁻` to `fourier_neg_lineDeriv_dbtDist` gives `-∂_u (dbtDist u hu' f) = f` as
tempered distributions, and by continuity and smoothness of `dbtFixed u f` and `f`,
`-lineDeriv ℝ (dbtFixed u f) x u = f x` for all `x : ℝ²`. -/
theorem neg_lineDeriv_dbtFixed_eq_of_fourier (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1)
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (x : EuclideanSpace ℝ (Fin 2)) :
    -lineDeriv ℝ (dbtFixed u f) x u = f x := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hfourier_deriv :
      𝓕 (-LineDeriv.lineDerivOp u (dbtDist u hu0 f)) =
        TemperedDistribution.smulLeftCLM ℂ (fun ξ ↦ -Complex.I * 2 * Real.pi * (⟪u, ξ⟫ : ℂ))
          (𝓕 (dbtDist u hu0 f)) := by
    rw [FourierTransform.fourier_neg, fourier_lineDerivOp_dist]
    have htg : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        Complex.I * 2 * Real.pi * (⟪u, ξ⟫ : ℂ)).HasTemperateGrowth := by fun_prop
    have hneg_fn : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ -Complex.I * 2 * Real.pi * (⟪u, ξ⟫ : ℂ)) =
        -(fun ξ : EuclideanSpace ℝ (Fin 2) ↦ Complex.I * 2 * Real.pi * (⟪u, ξ⟫ : ℂ)) := by
      ext ξ; simp
    rw [hneg_fn, TemperedDistribution.smulLeftCLM_neg htg, neg_apply]
  have hdist_fourier :
      𝓕 (-LineDeriv.lineDerivOp u (dbtDist u hu0 f)) =
        𝓕 (f : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) := by
    rw [hfourier_deriv, fourier_neg_lineDeriv_dbtDist u hu f,
      TemperedDistribution.fourier_toTemperedDistributionCLM_eq]
  have hdist_eq :
      -LineDeriv.lineDerivOp u (dbtDist u hu0 f) = (f : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) := by
    have hinv := congrArg (FourierTransform.fourierInv :
      𝓢'(EuclideanSpace ℝ (Fin 2), ℂ) → 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) hdist_fourier
    simpa [FourierTransform.fourierInv_fourier_eq] using hinv
  have hdiff_dbt : ∀ y : EuclideanSpace ℝ (Fin 2), DifferentiableAt ℝ (dbtFixed u f) y :=
    ((dbtFixed_hasTemperateGrowth f hu0).1.differentiable (by simp))
  have hae : (fun y : EuclideanSpace ℝ (Fin 2) ↦ -lineDeriv ℝ (dbtFixed u f) y u) =ᵐ[volume]
      (f : EuclideanSpace ℝ (Fin 2) → ℂ) := by
    refine ae_eq_of_integral_contDiff_smul_eq ?_ f.integrable.locallyIntegrable fun g hcd hg ↦ ?_
    · have hcont :
          Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ -lineDeriv ℝ (dbtFixed u f) y u) := by
        have hderiv_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ -lineDeriv ℝ (dbtFixed u f) y u) =
            fun y ↦ -(fderiv ℝ (dbtFixed u f) y u) := by
          ext y
          rw [(hdiff_dbt y).lineDeriv_eq_fderiv]
        rw [hderiv_eq]
        exact (((dbtFixed_hasTemperateGrowth f hu0).1.continuous_fderiv (by simp)).clm_apply
          continuous_const).neg
      exact hcont.locallyIntegrable
    · have hg_supp : HasCompactSupport (fun y : EuclideanSpace ℝ (Fin 2) ↦ (g y : ℂ)) :=
        hg.comp_left Complex.ofReal_zero
      let φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
        hg_supp.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hcd)
      have hφ : ∀ y : EuclideanSpace ℝ (Fin 2), φ y = (g y : ℂ) := fun _ ↦ rfl
      have hφ_supp : HasCompactSupport (φ : EuclideanSpace ℝ (Fin 2) → ℂ) := hg_supp
      have hpairing := DFunLike.congr_fun hdist_eq φ
      rw [neg_apply, TemperedDistribution.lineDerivOp_apply_apply, dbtDist_apply,
        SchwartzMap.coe_apply] at hpairing
      have hmul_neg : (∫ y : EuclideanSpace ℝ (Fin 2), (-LineDeriv.lineDerivOp u φ) y *
            dbtFixed u f y) =
          -(∫ y : EuclideanSpace ℝ (Fin 2), LineDeriv.lineDerivOp u φ y * dbtFixed u f y) := by
        simp_rw [neg_apply, neg_mul, integral_neg]
      rw [hmul_neg, neg_neg] at hpairing
      have hibp : (∫ y : EuclideanSpace ℝ (Fin 2), LineDeriv.lineDerivOp u φ y * dbtFixed u f y) =
          -∫ y : EuclideanSpace ℝ (Fin 2), φ y * fderiv ℝ (dbtFixed u f) y u := by
        have h1 : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
            fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) y u * dbtFixed u f y) := by
          set C : ℝ :=
            (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 2 0 f) * (Real.pi / ‖u‖)
          have hC : ∀ y, ‖dbtFixed u f y‖ ≤ C := norm_dbtFixed_le_of_schwartz f hu0
          have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦
                fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) y u * dbtFixed u f y) =
              fun y ↦ (LineDeriv.lineDerivOp u φ) y * dbtFixed u f y := by
            ext y
            rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
          rw [heq]
          exact ((LineDeriv.lineDerivOp u φ).integrable.norm.mul_const C).mono'
            ((LineDeriv.lineDerivOp u φ).continuous.mul
              (dbtFixed_hasTemperateGrowth f hu0).1.continuous).aestronglyMeasurable
            (.of_forall fun y ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _))
        have h2 : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
            φ y * fderiv ℝ (dbtFixed u f) y u) := by
          have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
              φ y * fderiv ℝ (dbtFixed u f) y u) :=
            φ.continuous.mul
              (((dbtFixed_hasTemperateGrowth f hu0).1.continuous_fderiv (by simp)).clm_apply
                continuous_const)
          exact hcont.integrable_of_hasCompactSupport hφ_supp.mul_right
        have h3 : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ y * dbtFixed u f y) := by
          have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ y * dbtFixed u f y) :=
            φ.continuous.mul (dbtFixed_hasTemperateGrowth f hu0).1.continuous
          exact hcont.integrable_of_hasCompactSupport hφ_supp.mul_right
        have hraw := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
          (fun y _ ↦ φ.differentiableAt) (fun y _ ↦ hdiff_dbt y)
        have hlhs : (∫ y : EuclideanSpace ℝ (Fin 2), LineDeriv.lineDerivOp u φ y * dbtFixed u f y) =
            ∫ y : EuclideanSpace ℝ (Fin 2),
              fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) y u * dbtFixed u f y := by
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          dsimp only
          rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
        rw [hlhs]
        linear_combination hraw
      have hderiv_eq : (∫ y : EuclideanSpace ℝ (Fin 2), φ y * (-lineDeriv ℝ (dbtFixed u f) y u)) =
          -∫ y : EuclideanSpace ℝ (Fin 2), φ y * fderiv ℝ (dbtFixed u f) y u := by
        rw [← integral_neg]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only
        rw [(hdiff_dbt y).lineDeriv_eq_fderiv]
        ring
      have hLHS : (∫ y : EuclideanSpace ℝ (Fin 2), g y • (-lineDeriv ℝ (dbtFixed u f) y u)) =
          (∫ y : EuclideanSpace ℝ (Fin 2), φ y * (-lineDeriv ℝ (dbtFixed u f) y u)) := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        simp [hφ y, Complex.real_smul]
      have hRHS : (∫ y : EuclideanSpace ℝ (Fin 2), g y • f y) =
          ∫ y : EuclideanSpace ℝ (Fin 2), φ y • f y := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        simp [hφ y, Complex.real_smul]
      rw [hLHS, hderiv_eq, ← hibp, hpairing, ← hRHS]
  have hcont_lhs :
      Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ -lineDeriv ℝ (dbtFixed u f) y u) := by
    have hderiv_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ -lineDeriv ℝ (dbtFixed u f) y u) =
        fun y ↦ -(fderiv ℝ (dbtFixed u f) y u) := by
      ext y
      rw [(hdiff_dbt y).lineDeriv_eq_fderiv]
    rw [hderiv_eq]
    exact (((dbtFixed_hasTemperateGrowth f hu0).1.continuous_fderiv (by simp)).clm_apply
      continuous_const).neg
  exact congrFun (MeasureTheory.Measure.eq_of_ae_eq hae hcont_lhs f.continuous) x

end InversionAndAnnihilation

end

end Papers.arxiv_2604_18541
