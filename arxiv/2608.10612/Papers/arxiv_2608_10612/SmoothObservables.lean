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

public import Papers.arxiv_2608_10612.Defs
public import Papers.arxiv_2608_10612.LocalEquilibriumEuler
public import Papers.arxiv_2608_10612.MicroscopicObservables

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth Local Observables and Parametric Segment-Derivative Regularity

Smooth local observable membership (`IsSmoothLocalObservable`) for 1-body and 2-body kernels,
smeared empirical densities (`smearedMassObs`, `smearedMomentumObs`, `smearedEnergyObs`), and
regularity of segment-averaged spatial partial derivatives (`segmentAvgPartial`), preparing
`SmearedObservables.lean` and `EulerClosureWitness.lean` (`arXiv:2608.10612v1`, Section 1.2)
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.10612».IsSmoothOneBodyKernel`,
  `Papers.«arxiv-2608.10612».IsSmoothTwoBodyKernel`,
  `Papers.«arxiv-2608.10612».isSmoothLocalObservable_pairLocal`,
  `Papers.«arxiv-2608.10612».isSmoothLocalObservable_oneBody`,
  `Papers.«arxiv-2608.10612».isSmoothLocalObservable_twoBody`:
  1-body and 2-body kernel predicates and `IsSmoothLocalObservable` bridges.
* `Papers.«arxiv-2608.10612».isSmoothOneBodyKernel_scaledSpatial`,
  `Papers.«arxiv-2608.10612».isSmoothTwoBodyKernel_velAff`,
  `Papers.«arxiv-2608.10612».contDiff_segmentAvgPartial`:
  kernel constructors for rescaled spatial fields, velocity-affine pair interactions, and `C¹`
  segment averages.
* `Papers.«arxiv-2608.10612».isSmoothLocalObservable_smearedMassObs`,
  `Papers.«arxiv-2608.10612».isSmoothLocalObservable_smearedMomentumObs`,
  `Papers.«arxiv-2608.10612».isSmoothLocalObservable_smearedEnergyObs`:
  smooth local observable membership of the smeared empirical conserved densities.

## Source correspondence

* `main.tex` (`arXiv:2608.10612v1`, Section 1.2, lines 284–354):
  smeared empirical observables and cylindrical local observable structure for `(1.10)`.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Real Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

private lemma abs_coord3_le_norm (v : Space3) (α : Fin 3) : |v α| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v α

private lemma norm_le_one_add_cube3 (v : Space3) : ‖v‖ ≤ 1 + ‖v‖ ^ 3 := by
  rcases le_total ‖v‖ 1 with hv | hv
  · linarith [pow_nonneg (norm_nonneg v) 3]
  · nlinarith [pow_nonneg (norm_nonneg v) 2]

private lemma norm_sq_le_one_add_cube3 (v : Space3) : ‖v‖ ^ 2 ≤ 1 + ‖v‖ ^ 3 := by
  rcases le_total ‖v‖ 1 with hv | hv
  · linarith [pow_le_one₀ (norm_nonneg v) hv (n := 2), pow_nonneg (norm_nonneg v) 3]
  · nlinarith [pow_nonneg (norm_nonneg v) 2]

lemma exists_radius_zero_out {E F : Type*} [NormedAddCommGroup E] [Zero F]
    {φ : E → F} (hφc : HasCompactSupport φ) : ∃ R > 0, ∀ x : E, R ≤ ‖x‖ → φ x = 0 := by
  obtain ⟨R₀, hR₀⟩ := hφc.isBounded.subset_ball (0 : E)
  refine ⟨max 1 R₀, by positivity, fun x hx ↦ ?_⟩
  by_contra hne
  have hmem := hR₀ (subset_tsupport φ hne)
  rw [Metric.mem_ball, dist_zero_right] at hmem; linarith [le_max_right (1 : ℝ) R₀]

lemma exists_sup_bound_cpt {E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F] {f : E → F} (hf : Continuous f) {R : ℝ}
    (hsupp : ∀ x : E, R ≤ ‖x‖ → f x = 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖f x‖ ≤ C := by
  rcases le_total R 0 with hR | hR
  · exact ⟨0, le_rfl, fun x ↦ by rw [hsupp x (hR.trans (norm_nonneg x)), norm_zero]⟩
  · obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self hR⟩ hf.norm.continuousOn
    refine ⟨‖f x₀‖, norm_nonneg _, fun x ↦ ?_⟩
    by_cases hx : ‖x‖ ≤ R
    · exact hx₀ (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx))
    · push Not at hx; rw [hsupp x hx.le, norm_zero]; exact norm_nonneg _

private lemma exists_sup_abs_cpt {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {f : E → ℝ} (hf : Continuous f) {R : ℝ} (hsupp : ∀ x : E, R ≤ ‖x‖ → f x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, |f x| ≤ C := by
  simpa only [Real.norm_eq_abs] using exists_sup_bound_cpt hf hsupp

private lemma fderiv_zero_outside_norm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {R : ℝ}
    (hsupp : ∀ x : E, R ≤ ‖x‖ → f x = 0) {x : E} (hx : R + 1 ≤ ‖x‖) : fderiv ℝ f x = 0 := by
  have hev : f =ᶠ[𝓝 x] fun _ ↦ (0 : F) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show R < ‖x‖ by linarith)] with z hz using hsupp z hz.le
  rw [hev.fderiv_eq, fderiv_const_apply]

private lemma prod_norm_ge_iff {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {R : ℝ} {p : E × F} : R ≤ ‖p‖ ↔ R ≤ ‖p.1‖ ∨ R ≤ ‖p.2‖ := by
  rw [Prod.norm_def, le_max_iff]

private lemma contDiff_coord3 (α : Fin 3) : ContDiff ℝ 1 (fun v : Space3 ↦ v α) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) α).contDiff

private lemma contDiff_pair_q (i : Fin 2) :
    ContDiff ℝ 1 (fun u : Fin 2 → Space3 × Space3 ↦ (u i).1) :=
  (ContinuousLinearMap.fst ℝ Space3 Space3).contDiff.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Space3 × Space3) i).contDiff)

private lemma contDiff_pair_v (i : Fin 2) :
    ContDiff ℝ 1 (fun u : Fin 2 → Space3 × Space3 ↦ (u i).2) :=
  (ContinuousLinearMap.snd ℝ Space3 Space3).contDiff.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Space3 × Space3) i).contDiff)

lemma contDiff_pairForceKernel_ecw {Φ Φ' : ℝ → ℝ} {R₀ : ℝ}
    (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀) : ContDiff ℝ 1 (pairForceKernel Φ') := by
  have heq : pairForceKernel Φ' = fun ξ : Space3 ↦ WithLp.toLp 2 fun α : Fin 3 ↦
      fderiv ℝ (fun y : Space3 ↦ Φ ‖y‖) ξ (EuclideanSpace.single α 1) := by
    ext ξ α; dsimp only
    rw [(hasFDerivAt_radialPairPotential hΦ ξ).fderiv, innerSL_apply_apply,
      EuclideanSpace.inner_single_right]; simp
  rw [heq]
  refine (PiLp.contDiff_toLp (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 ↦ ℝ) (n := 1)).comp
    (contDiff_pi.mpr fun α ↦ ?_)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single α (1 : ℝ))).contDiff.comp
    ((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.2.fderiv_right (m := 1) (by norm_num))

/-- Smooth bounded-polynomial 1-body kernel conditions matching `IsSmoothLocalObservable`. -/
def IsSmoothOneBodyKernel (f₁ : Space3 × Space3 → ℝ) (R C : ℝ) : Prop :=
  0 < R ∧ 0 ≤ C ∧ ContDiff ℝ 1 f₁ ∧
  (∀ q v, R ≤ ‖q‖ → f₁ (q, v) = 0) ∧
  (∀ q v, |f₁ (q, v)| ≤ C * (1 + ‖v‖ ^ 3)) ∧
  (∀ q v, ‖fderiv ℝ (fun q' ↦ f₁ (q', v)) q‖ ≤ C * (1 + ‖v‖ ^ 3)) ∧
  (∀ q v, ‖fderiv ℝ (fun v' ↦ f₁ (q, v')) v‖ ≤ C * (1 + ‖v‖ ^ 2))

theorem isSmoothOneBodyKernel_def (f₁ : Space3 × Space3 → ℝ) (R C : ℝ) :
    IsSmoothOneBodyKernel f₁ R C = (0 < R ∧ 0 ≤ C ∧ ContDiff ℝ 1 f₁ ∧
      (∀ q v, R ≤ ‖q‖ → f₁ (q, v) = 0) ∧ (∀ q v, |f₁ (q, v)| ≤ C * (1 + ‖v‖ ^ 3)) ∧
      (∀ q v, ‖fderiv ℝ (fun q' ↦ f₁ (q', v)) q‖ ≤ C * (1 + ‖v‖ ^ 3)) ∧
      (∀ q v, ‖fderiv ℝ (fun v' ↦ f₁ (q, v')) v‖ ≤ C * (1 + ‖v‖ ^ 2))) := by
  unfold IsSmoothOneBodyKernel; rfl

@[simp, grind =]
theorem isSmoothOneBodyKernel_iff {f₁ : Space3 × Space3 → ℝ} {R C : ℝ} :
    IsSmoothOneBodyKernel f₁ R C ↔ (0 < R ∧ 0 ≤ C ∧ ContDiff ℝ 1 f₁ ∧
      (∀ q v, R ≤ ‖q‖ → f₁ (q, v) = 0) ∧ (∀ q v, |f₁ (q, v)| ≤ C * (1 + ‖v‖ ^ 3)) ∧
      (∀ q v, ‖fderiv ℝ (fun q' ↦ f₁ (q', v)) q‖ ≤ C * (1 + ‖v‖ ^ 3)) ∧
      (∀ q v, ‖fderiv ℝ (fun v' ↦ f₁ (q, v')) v‖ ≤ C * (1 + ‖v‖ ^ 2))) := by
  unfold IsSmoothOneBodyKernel; exact Iff.rfl

/-- Smooth bounded-polynomial 2-body kernel conditions matching `IsSmoothLocalObservable`. -/
def IsSmoothTwoBodyKernel (f₂ : (Fin 2 → Space3 × Space3) → ℝ) (R C : ℝ) : Prop :=
  0 < R ∧ 0 ≤ C ∧ ContDiff ℝ 1 f₂ ∧
  (∀ u : Fin 2 → Space3 × Space3, R ≤ ‖(u 0).1‖ ∨ R ≤ ‖(u 1).1‖ → f₂ u = 0) ∧
  (∀ u : Fin 2 → Space3 × Space3, |f₂ u| ≤ C * (1 + ‖(u 0).2‖ + ‖(u 1).2‖)) ∧
  (∀ u : Fin 2 → Space3 × Space3, ‖fderiv ℝ f₂ u‖ ≤ C * (1 + ‖(u 0).2‖ + ‖(u 1).2‖))

theorem isSmoothTwoBodyKernel_def (f₂ : (Fin 2 → Space3 × Space3) → ℝ) (R C : ℝ) :
    IsSmoothTwoBodyKernel f₂ R C = (0 < R ∧ 0 ≤ C ∧ ContDiff ℝ 1 f₂ ∧
      (∀ u : Fin 2 → Space3 × Space3, R ≤ ‖(u 0).1‖ ∨ R ≤ ‖(u 1).1‖ → f₂ u = 0) ∧
      (∀ u : Fin 2 → Space3 × Space3, |f₂ u| ≤ C * (1 + ‖(u 0).2‖ + ‖(u 1).2‖)) ∧
      (∀ u : Fin 2 → Space3 × Space3, ‖fderiv ℝ f₂ u‖ ≤ C * (1 + ‖(u 0).2‖ + ‖(u 1).2‖))) := by
  unfold IsSmoothTwoBodyKernel; rfl

@[simp, grind =]
theorem isSmoothTwoBodyKernel_iff {f₂ : (Fin 2 → Space3 × Space3) → ℝ} {R C : ℝ} :
    IsSmoothTwoBodyKernel f₂ R C ↔ (0 < R ∧ 0 ≤ C ∧ ContDiff ℝ 1 f₂ ∧
      (∀ u : Fin 2 → Space3 × Space3, R ≤ ‖(u 0).1‖ ∨ R ≤ ‖(u 1).1‖ → f₂ u = 0) ∧
      (∀ u : Fin 2 → Space3 × Space3, |f₂ u| ≤ C * (1 + ‖(u 0).2‖ + ‖(u 1).2‖)) ∧
      (∀ u : Fin 2 → Space3 × Space3, ‖fderiv ℝ f₂ u‖ ≤ C * (1 + ‖(u 0).2‖ + ‖(u 1).2‖))) := by
  unfold IsSmoothTwoBodyKernel; exact Iff.rfl

private lemma isSmoothOneBodyKernel_zero : IsSmoothOneBodyKernel 0 1 0 :=
  isSmoothOneBodyKernel_iff.mpr ⟨zero_lt_one, le_rfl, contDiff_const, fun _ _ _ ↦ rfl,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

private lemma isSmoothTwoBodyKernel_zero : IsSmoothTwoBodyKernel 0 1 0 :=
  isSmoothTwoBodyKernel_iff.mpr ⟨zero_lt_one, le_rfl, contDiff_const, fun _ _ ↦ rfl,
    fun _ ↦ by simp, fun _ ↦ by simp⟩

theorem isSmoothLocalObservable_pairLocal {f₁ : Space3 × Space3 → ℝ}
    {f₂ : (Fin 2 → Space3 × Space3) → ℝ} {R₁ C₁ R₂ C₂ : ℝ}
    (h1 : IsSmoothOneBodyKernel f₁ R₁ C₁) (h2 : IsSmoothTwoBodyKernel f₂ R₂ C₂) :
    IsSmoothLocalObservable (pairLocalObs f₁ f₂) := by
  rcases isSmoothOneBodyKernel_iff.mp h1 with ⟨hR₁, hC₁, h1c, h1s, h1a, h1q, h1v⟩
  rcases isSmoothTwoBodyKernel_iff.mp h2 with ⟨hR₂, hC₂, h2c, h2s, h2a, h2d⟩
  exact isSmoothLocalObservable_iff.mpr
    ⟨f₁, f₂, max R₁ R₂, max C₁ C₂, rfl, lt_of_lt_of_le hR₁ (le_max_left _ _),
      le_trans hC₁ (le_max_left _ _), h1c, h2c,
      fun q v hq ↦ h1s q v ((le_max_left R₁ R₂).trans hq),
      fun u hu ↦ h2s u (hu.imp (fun h ↦ (le_max_right R₁ R₂).trans h)
        fun h ↦ (le_max_right R₁ R₂).trans h),
      fun q v ↦ (h1a q v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      fun q v ↦ (h1q q v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      fun q v ↦ (h1v q v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      fun u ↦ (h2a u).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
      fun u ↦ (h2d u).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

theorem isSmoothLocalObservable_oneBody {f₁ : Space3 × Space3 → ℝ} {R C : ℝ}
    (h1 : IsSmoothOneBodyKernel f₁ R C) : IsSmoothLocalObservable (oneBodyObs f₁) := by
  have h := isSmoothLocalObservable_pairLocal h1 isSmoothTwoBodyKernel_zero
  rwa [show pairLocalObs f₁ 0 = oneBodyObs f₁ from by
    ext ω; simp only [pairLocalObs_def, twoBodyObs_def, Pi.zero_apply, tsum_zero, mul_zero,
      add_zero]] at h

theorem isSmoothLocalObservable_twoBody {f₂ : (Fin 2 → Space3 × Space3) → ℝ} {R C : ℝ}
    (h2 : IsSmoothTwoBodyKernel f₂ R C) : IsSmoothLocalObservable (twoBodyObs f₂) := by
  have h := isSmoothLocalObservable_pairLocal isSmoothOneBodyKernel_zero h2
  rwa [show pairLocalObs 0 f₂ = twoBodyObs f₂ from by
    ext ω; simp only [pairLocalObs_def, oneBodyObs_def, Pi.zero_apply, tsum_zero, zero_add]] at h

private lemma isSmoothOneBodyKernel_of_poly {a ψ : Space3 → ℝ} {R Ca Cψ : ℝ}
    (hR : 0 < R) (hCa : 0 ≤ Ca) (hCψ : 0 ≤ Cψ) (ha_c : ContDiff ℝ 1 a)
    (ha_supp : ∀ q : Space3, R ≤ ‖q‖ → a q = 0)
    (ha_bd : ∀ q : Space3, |a q| ≤ Ca) (hda_bd : ∀ q : Space3, ‖fderiv ℝ a q‖ ≤ Ca)
    (hψ_c : ContDiff ℝ 1 ψ) (hψ_bd : ∀ v : Space3, |ψ v| ≤ Cψ * (1 + ‖v‖ ^ 3))
    (hdψ_bd : ∀ v : Space3, ‖fderiv ℝ ψ v‖ ≤ Cψ * (1 + ‖v‖ ^ 2)) :
    IsSmoothOneBodyKernel (fun p ↦ a p.1 * ψ p.2) R (Ca * Cψ) := by
  refine isSmoothOneBodyKernel_iff.mpr ⟨hR, mul_nonneg hCa hCψ,
    (ha_c.comp contDiff_fst).mul (hψ_c.comp contDiff_snd),
    fun q v hq ↦ by dsimp only; rw [ha_supp q hq, zero_mul], ?_, ?_, ?_⟩
  · intro q v; rw [abs_mul, mul_assoc]; exact mul_le_mul (ha_bd q) (hψ_bd v) (abs_nonneg _) hCa
  · intro q v
    have hd : HasFDerivAt (fun q' ↦ a q' * ψ v) ((ψ v) • fderiv ℝ a q) q :=
      ((ha_c.differentiable (by norm_num)).differentiableAt.hasFDerivAt.mul_const (ψ v)
        ).congr_fderiv (by ext w; simp [smul_eq_mul])
    rw [hd.fderiv, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (hψ_bd v) (hda_bd q) (norm_nonneg _)
      (mul_nonneg hCψ (by positivity))).trans_eq (by ring)
  · intro q v
    have hd : HasFDerivAt (fun v' ↦ a q * ψ v') ((a q) • fderiv ℝ ψ v) v :=
      (hψ_c.differentiable (by norm_num)).differentiableAt.hasFDerivAt.const_mul (a q)
    rw [hd.fderiv, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (ha_bd q) (hdψ_bd v) (norm_nonneg _) hCa).trans_eq (by ring)

theorem isSmoothOneBodyKernel_scaledSpatial {ε : ℝ} (hε : 0 < ε) {a : Space3 → ℝ}
    (ha_c : ContDiff ℝ 1 a) {R : ℝ} (hR : 0 < R) (ha_s : ∀ y : Space3, R ≤ ‖y‖ → a y = 0)
    (c : ℝ) {ψ : Space3 → ℝ} {Cψ : ℝ} (hCψ : 0 ≤ Cψ) (hψ_c : ContDiff ℝ 1 ψ)
    (hψ_bd : ∀ v : Space3, |ψ v| ≤ Cψ * (1 + ‖v‖ ^ 3))
    (hdψ_bd : ∀ v : Space3, ‖fderiv ℝ ψ v‖ ≤ Cψ * (1 + ‖v‖ ^ 2)) :
    ∃ C : ℝ, IsSmoothOneBodyKernel (fun p ↦ c * ε ^ 3 * a (ε • p.1) * ψ p.2)
      (R / ε + 1) C := by
  let b : Space3 → ℝ := fun q ↦ c * ε ^ 3 * a (ε • q)
  have hb_c : ContDiff ℝ 1 b := contDiff_const.mul (ha_c.comp (by fun_prop))
  have hb_s : ∀ q : Space3, R / ε + 1 ≤ ‖q‖ → b q = 0 := fun q hq ↦ by
    dsimp only [b]; rw [ha_s (ε • q) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      exact (div_le_iff₀' hε).mp (by linarith)), mul_zero]
  obtain ⟨C0, hC0, hC0_bd⟩ := exists_sup_abs_cpt hb_c.continuous hb_s
  obtain ⟨C1, hC1, hC1_bd⟩ := exists_sup_bound_cpt (hb_c.continuous_fderiv (by norm_num))
    fun q hq ↦ fderiv_zero_outside_norm hb_s hq
  exact ⟨max C0 C1 * Cψ, isSmoothOneBodyKernel_of_poly (by positivity)
    (le_trans hC0 (le_max_left _ _)) hCψ hb_c hb_s
    (fun q ↦ (hC0_bd q).trans (le_max_left _ _)) (fun q ↦ (hC1_bd q).trans (le_max_right _ _))
    hψ_c hψ_bd hdψ_bd⟩

theorem isSmoothTwoBodyKernel_velAff {K₀ : Space3 × Space3 → ℝ}
    {L₀ L₁ : Space3 × Space3 → Space3} {R : ℝ} (hR : 0 < R)
    (hK₀_c : ContDiff ℝ 1 K₀) (hL₀_c : ContDiff ℝ 1 L₀) (hL₁_c : ContDiff ℝ 1 L₁)
    (hK₀_s : ∀ q₀ q₁ : Space3, R ≤ ‖q₀‖ ∨ R ≤ ‖q₁‖ → K₀ (q₀, q₁) = 0)
    (hL₀_s : ∀ q₀ q₁ : Space3, R ≤ ‖q₀‖ ∨ R ≤ ‖q₁‖ → L₀ (q₀, q₁) = 0)
    (hL₁_s : ∀ q₀ q₁ : Space3, R ≤ ‖q₀‖ ∨ R ≤ ‖q₁‖ → L₁ (q₀, q₁) = 0) :
    ∃ C : ℝ, IsSmoothTwoBodyKernel (fun u ↦ K₀ ((u 0).1, (u 1).1) +
      ⟪(u 0).2, L₀ ((u 0).1, (u 1).1)⟫_ℝ + ⟪(u 1).2, L₁ ((u 0).1, (u 1).1)⟫_ℝ) R C := by
  let f₂ : (Fin 2 → Space3 × Space3) → ℝ := fun u ↦
    K₀ ((u 0).1, (u 1).1) + ⟪(u 0).2, L₀ ((u 0).1, (u 1).1)⟫_ℝ +
      ⟪(u 1).2, L₁ ((u 0).1, (u 1).1)⟫_ℝ
  let qPair : (Fin 2 → Space3 × Space3) → Space3 × Space3 := fun u ↦ ((u 0).1, (u 1).1)
  have hqPair_c : ContDiff ℝ 1 qPair := (contDiff_pair_q 0).prodMk (contDiff_pair_q 1)
  have hf₂_c : ContDiff ℝ 1 f₂ :=
    ((hK₀_c.comp hqPair_c).add (ContDiff.inner ℝ (contDiff_pair_v 0) (hL₀_c.comp hqPair_c))).add
      (ContDiff.inner ℝ (contDiff_pair_v 1) (hL₁_c.comp hqPair_c))
  have hf₂_supp : ∀ u : Fin 2 → Space3 × Space3, R ≤ ‖(u 0).1‖ ∨ R ≤ ‖(u 1).1‖ → f₂ u = 0 :=
    fun u hu ↦ by dsimp only [f₂]; rw [hK₀_s _ _ hu, hL₀_s _ _ hu, hL₁_s _ _ hu]; simp
  obtain ⟨CK₀, hCK₀, hCK₀_bd⟩ := exists_sup_abs_cpt hK₀_c.continuous
    fun p hp ↦ hK₀_s p.1 p.2 (prod_norm_ge_iff.mp hp)
  obtain ⟨CL₀, hCL₀, hCL₀_bd⟩ := exists_sup_bound_cpt hL₀_c.continuous
    fun p hp ↦ hL₀_s p.1 p.2 (prod_norm_ge_iff.mp hp)
  obtain ⟨CL₁, hCL₁, hCL₁_bd⟩ := exists_sup_bound_cpt hL₁_c.continuous
    fun p hp ↦ hL₁_s p.1 p.2 (prod_norm_ge_iff.mp hp)
  obtain ⟨CdK₀, hCdK₀, hCdK₀_bd⟩ := exists_sup_bound_cpt (hK₀_c.continuous_fderiv (by norm_num))
    fun p hp ↦ fderiv_zero_outside_norm (fun q hq ↦ hK₀_s q.1 q.2 (prod_norm_ge_iff.mp hq)) hp
  obtain ⟨CdL₀, hCdL₀, hCdL₀_bd⟩ := exists_sup_bound_cpt (hL₀_c.continuous_fderiv (by norm_num))
    fun p hp ↦ fderiv_zero_outside_norm (fun q hq ↦ hL₀_s q.1 q.2 (prod_norm_ge_iff.mp hq)) hp
  obtain ⟨CdL₁, hCdL₁, hCdL₁_bd⟩ := exists_sup_bound_cpt (hL₁_c.continuous_fderiv (by norm_num))
    fun p hp ↦ fderiv_zero_outside_norm (fun q hq ↦ hL₁_s q.1 q.2 (prod_norm_ge_iff.mp hq)) hp
  let C : ℝ := max (CK₀ + CL₀ + CL₁) (CdK₀ + CL₀ + CL₁ + CdL₀ + CdL₁)
  have hC : 0 ≤ C := by positivity
  refine ⟨C, isSmoothTwoBodyKernel_iff.mpr ⟨hR, hC, hf₂_c, hf₂_supp, ?_, ?_⟩⟩
  · intro u
    have h0 := abs_add_le (K₀ ((u 0).1, (u 1).1) + ⟪(u 0).2, L₀ ((u 0).1, (u 1).1)⟫_ℝ)
      ⟪(u 1).2, L₁ ((u 0).1, (u 1).1)⟫_ℝ
    have h1 := abs_add_le (K₀ ((u 0).1, (u 1).1)) ⟪(u 0).2, L₀ ((u 0).1, (u 1).1)⟫_ℝ
    have hi0 := (abs_real_inner_le_norm (u 0).2 (L₀ ((u 0).1, (u 1).1))).trans
      (mul_le_mul_of_nonneg_left (hCL₀_bd _) (norm_nonneg _))
    have hi1 := (abs_real_inner_le_norm (u 1).2 (L₁ ((u 0).1, (u 1).1))).trans
      (mul_le_mul_of_nonneg_left (hCL₁_bd _) (norm_nonneg _))
    have hK := hCK₀_bd ((u 0).1, (u 1).1)
    have hCK_le : CK₀ ≤ C := (by linarith : CK₀ ≤ CK₀ + CL₀ + CL₁).trans (le_max_left _ _)
    have hCL0_le : CL₀ ≤ C := (by linarith : CL₀ ≤ CK₀ + CL₀ + CL₁).trans (le_max_left _ _)
    have hCL1_le : CL₁ ≤ C := (by linarith : CL₁ ≤ CK₀ + CL₀ + CL₁).trans (le_max_left _ _)
    nlinarith [norm_nonneg (u 0).2, norm_nonneg (u 1).2]
  · intro u
    let qProj : (Fin 2 → Space3 × Space3) →L[ℝ] Space3 × Space3 :=
      ((ContinuousLinearMap.fst ℝ Space3 Space3).comp (ContinuousLinearMap.proj 0)).prod
        ((ContinuousLinearMap.fst ℝ Space3 Space3).comp (ContinuousLinearMap.proj 1))
    let v0Proj : (Fin 2 → Space3 × Space3) →L[ℝ] Space3 :=
      (ContinuousLinearMap.snd ℝ Space3 Space3).comp (ContinuousLinearMap.proj 0)
    let v1Proj : (Fin 2 → Space3 × Space3) →L[ℝ] Space3 :=
      (ContinuousLinearMap.snd ℝ Space3 Space3).comp (ContinuousLinearMap.proj 1)
    have hq_norm (h : Fin 2 → Space3 × Space3) : ‖qProj h‖ ≤ ‖h‖ := by
      dsimp only [qProj]; rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
      exact max_le ((norm_fst_le (h 0)).trans (norm_le_pi_norm h 0))
        ((norm_fst_le (h 1)).trans (norm_le_pi_norm h 1))
    have hv0_norm (h : Fin 2 → Space3 × Space3) : ‖v0Proj h‖ ≤ ‖h‖ :=
      (norm_snd_le (h 0)).trans (norm_le_pi_norm h 0)
    have hv1_norm (h : Fin 2 → Space3 × Space3) : ‖v1Proj h‖ ≤ ‖h‖ :=
      (norm_snd_le (h 1)).trans (norm_le_pi_norm h 1)
    have hdK := (hK₀_c.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp u
      qProj.hasFDerivAt
    have hdL0 := (hL₀_c.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp u
      qProj.hasFDerivAt
    have hdL1 := (hL₁_c.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp u
      qProj.hasFDerivAt
    have hfd := ((hdK.add (v0Proj.hasFDerivAt.inner ℝ hdL0)).add
      (v1Proj.hasFDerivAt.inner ℝ hdL1)).fderiv
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (by positivity)) fun h ↦ ?_
    change ‖fderiv ℝ f₂ u h‖ ≤ _
    rw [show f₂ = (K₀ ∘ qProj + fun s ↦ ⟪v0Proj s, (L₀ ∘ qProj) s⟫_ℝ) +
      fun s ↦ ⟪v1Proj s, (L₁ ∘ qProj) s⟫_ℝ from rfl, hfd]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, Real.norm_eq_abs,
      Function.comp_apply, v0Proj, v1Proj, qProj]
    have h0 := abs_add_le
      (fderiv ℝ K₀ (qProj u) (qProj h) + (⟪(u 0).2, fderiv ℝ L₀ (qProj u) (qProj h)⟫_ℝ +
        ⟪v0Proj h, L₀ (qProj u)⟫_ℝ))
      (⟪(u 1).2, fderiv ℝ L₁ (qProj u) (qProj h)⟫_ℝ + ⟪v1Proj h, L₁ (qProj u)⟫_ℝ)
    have h1 := abs_add_le (fderiv ℝ K₀ (qProj u) (qProj h))
      (⟪(u 0).2, fderiv ℝ L₀ (qProj u) (qProj h)⟫_ℝ + ⟪v0Proj h, L₀ (qProj u)⟫_ℝ)
    have h2 := abs_add_le ⟪(u 0).2, fderiv ℝ L₀ (qProj u) (qProj h)⟫_ℝ ⟪v0Proj h, L₀ (qProj u)⟫_ℝ
    have h3 := abs_add_le ⟪(u 1).2, fderiv ℝ L₁ (qProj u) (qProj h)⟫_ℝ ⟪v1Proj h, L₁ (qProj u)⟫_ℝ
    have hk := (ContinuousLinearMap.le_opNorm _ (qProj h)).trans
      (mul_le_mul (hCdK₀_bd (qProj u)) (hq_norm h) (norm_nonneg _) hCdK₀)
    rw [Real.norm_eq_abs] at hk
    have hl0a := (abs_real_inner_le_norm (u 0).2 _).trans (mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm _ (qProj h)).trans
        (mul_le_mul (hCdL₀_bd (qProj u)) (hq_norm h) (norm_nonneg _) hCdL₀)) (norm_nonneg _))
    have hl0b := (abs_real_inner_le_norm (v0Proj h) _).trans
      (mul_le_mul (hv0_norm h) (hCL₀_bd (qProj u)) (norm_nonneg _) (norm_nonneg _))
    have hl1a := (abs_real_inner_le_norm (u 1).2 _).trans (mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm _ (qProj h)).trans
        (mul_le_mul (hCdL₁_bd (qProj u)) (hq_norm h) (norm_nonneg _) hCdL₁)) (norm_nonneg _))
    have hl1b := (abs_real_inner_le_norm (v1Proj h) _).trans
      (mul_le_mul (hv1_norm h) (hCL₁_bd (qProj u)) (norm_nonneg _) (norm_nonneg _))
    have ha : CdK₀ + CL₀ + CL₁ ≤ C := (by linarith : CdK₀ + CL₀ + CL₁ ≤
      CdK₀ + CL₀ + CL₁ + CdL₀ + CdL₁).trans (le_max_right _ _)
    have hb0 : CdL₀ ≤ C := (by linarith : CdL₀ ≤
      CdK₀ + CL₀ + CL₁ + CdL₀ + CdL₁).trans (le_max_right _ _)
    have hb1 : CdL₁ ≤ C := (by linarith : CdL₁ ≤
      CdK₀ + CL₀ + CL₁ + CdL₀ + CdL₁).trans (le_max_right _ _)
    have hl0a' : |⟪(u 0).2, fderiv ℝ L₀ (qProj u) (qProj h)⟫_ℝ| ≤ C * ‖(u 0).2‖ * ‖h‖ :=
      hl0a.trans (by
        calc ‖(u 0).2‖ * (CdL₀ * ‖h‖) = CdL₀ * ‖(u 0).2‖ * ‖h‖ := by ring
          _ ≤ C * ‖(u 0).2‖ * ‖h‖ := by gcongr)
    have hl1a' : |⟪(u 1).2, fderiv ℝ L₁ (qProj u) (qProj h)⟫_ℝ| ≤ C * ‖(u 1).2‖ * ‖h‖ :=
      hl1a.trans (by
        calc ‖(u 1).2‖ * (CdL₁ * ‖h‖) = CdL₁ * ‖(u 1).2‖ * ‖h‖ := by ring
          _ ≤ C * ‖(u 1).2‖ * ‖h‖ := by gcongr)
    have ha' : (CdK₀ + CL₀ + CL₁) * ‖h‖ ≤ C * ‖h‖ :=
      mul_le_mul_of_nonneg_right ha (norm_nonneg h)
    change |fderiv ℝ K₀ (qProj u) (qProj h) + (⟪(u 0).2, fderiv ℝ L₀ (qProj u) (qProj h)⟫_ℝ +
        ⟪v0Proj h, L₀ (qProj u)⟫_ℝ) +
      (⟪(u 1).2, fderiv ℝ L₁ (qProj u) (qProj h)⟫_ℝ + ⟪v1Proj h, L₁ (qProj u)⟫_ℝ)| ≤
      C * (1 + ‖(u 0).2‖ + ‖(u 1).2‖) * ‖h‖
    linarith [h0, h1, h2, h3, hk, hl0a', hl0b, hl1a', hl1b, ha']

/-- For `φ ∈ C²(ℝ³)`, `segmentAvgPartial ε φ α` is `C¹` on `Space3 × Space3`. -/
theorem contDiff_segmentAvgPartial {ε : ℝ} {φ : Space3 → ℝ} (hφ : ContDiff ℝ 2 φ) (α : Fin 3) :
    ContDiff ℝ 1 (fun q : Space3 × Space3 ↦ segmentAvgPartial ε φ α q.1 q.2) := by
  let ψ : Space3 → ℝ := fun y ↦ fderiv ℝ φ y (EuclideanSpace.single α 1)
  have hψ : ContDiff ℝ (1 : ℕ∞) ψ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single α (1 : ℝ))).contDiff.comp
      (hφ.fderiv_right (m := 1) (by norm_num))
  let F : (Space3 × Space3) → ℝ → ℝ :=
    fun q s ↦ ψ (ε • q.2 + (s * ε) • (q.1 - q.2))
  have hF : ContDiff ℝ (1 : ℕ∞) F.uncurry := by
    refine hψ.comp (((contDiff_snd.comp contDiff_fst).const_smul ε).add
      (((contDiff_snd.mul contDiff_const).smul
        ((contDiff_fst.comp contDiff_fst).sub (contDiff_snd.comp contDiff_fst)))))
  have h_int : ContDiff ℝ 1 (fun q : Space3 × Space3 ↦ ∫ s in Icc (0 : ℝ) 1, F q s) :=
    ContDiff.parametric_integral (𝕜 := ℝ) (μ := volume)
      isCompact_Icc Subset.rfl measure_Icc_lt_top.ne hF
  have heq : (fun q : Space3 × Space3 ↦ segmentAvgPartial ε φ α q.1 q.2) =
      fun q ↦ ∫ s in Icc (0 : ℝ) 1, F q s := funext fun q ↦ by
    rw [segmentAvgPartial_def, intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_set Ioc_ae_eq_Icc]
  rw [heq]; exact h_int

/-- For `ε > 0` and `φ ∈ C¹_c(ℝ³)`, `smearedMassObs ε φ` is a smooth local observable. -/
theorem isSmoothLocalObservable_smearedMassObs {ε : ℝ} (hε : 0 < ε) {φ : Space3 → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    IsSmoothLocalObservable (smearedMassObs ε φ) := by
  obtain ⟨R, hR, hsupp⟩ := exists_radius_zero_out hφc
  obtain ⟨C, h1⟩ := isSmoothOneBodyKernel_scaledSpatial hε hφ hR hsupp 1 zero_le_one contDiff_const
    (fun v ↦ by rw [abs_one, one_mul]; linarith [pow_nonneg (norm_nonneg v) 3])
    fun v ↦ by rw [fderiv_const_apply, norm_zero, one_mul]; positivity
  have heq : oneBodyObs (fun p ↦ 1 * ε ^ 3 * φ (ε • p.1) * 1) = smearedMassObs ε φ := by
    ext ω; simp only [smearedMassObs_def, pairLocalObs_def, twoBodyObs_def, Pi.zero_apply,
      tsum_zero, mul_zero, add_zero, oneBodyObs_def]
    congr 1; ext p; ring
  exact heq ▸ isSmoothLocalObservable_oneBody h1

/-- For `ε > 0`, `φ ∈ C¹_c(ℝ³)`, and `β : Fin 3`, `smearedMomentumObs ε φ β` is a smooth local
observable. -/
theorem isSmoothLocalObservable_smearedMomentumObs {ε : ℝ} (hε : 0 < ε) {φ : Space3 → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (β : Fin 3) :
    IsSmoothLocalObservable (smearedMomentumObs ε φ β) := by
  obtain ⟨R, hR, hsupp⟩ := exists_radius_zero_out hφc
  obtain ⟨C, h1⟩ := isSmoothOneBodyKernel_scaledSpatial hε hφ hR hsupp 1 zero_le_one
    (contDiff_coord3 β)
    (fun v ↦ by rw [one_mul]; exact (abs_coord3_le_norm v β).trans (norm_le_one_add_cube3 v))
    fun v ↦ by
      change ‖fderiv ℝ (fun w : Space3 ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) β) w) v‖ ≤ _
      rw [(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) β).hasFDerivAt.fderiv, one_mul]
      exact (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
        simpa using abs_coord3_le_norm w β).trans (by linarith [sq_nonneg ‖v‖])
  have heq : oneBodyObs (fun p ↦ 1 * ε ^ 3 * φ (ε • p.1) * p.2 β) =
      smearedMomentumObs ε φ β := by
    ext ω; simp only [smearedMomentumObs_def, pairLocalObs_def, twoBodyObs_def, Pi.zero_apply,
      tsum_zero, mul_zero, add_zero, oneBodyObs_def]
    congr 1; ext p; ring
  exact heq ▸ isSmoothLocalObservable_oneBody h1

/-- For `ε > 0`, `φ ∈ C¹_c(ℝ³)`, and finite-range smooth potential `Φ`, `smearedEnergyObs Φ ε φ`
is a smooth local observable. -/
theorem isSmoothLocalObservable_smearedEnergyObs {Φ Φ' : ℝ → ℝ} {R₀ ε : ℝ}
    (hΦ : IsFiniteRangeSmoothPotential Φ Φ' R₀) (hε : 0 < ε) {φ : Space3 → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    IsSmoothLocalObservable (smearedEnergyObs Φ ε φ) := by
  obtain ⟨Rφ, hRφ, hsupp⟩ := exists_radius_zero_out hφc
  have hR₀ := (isFiniteRangeSmoothPotential_iff.mp hΦ).1
  obtain ⟨C₁, h1⟩ := isSmoothOneBodyKernel_scaledSpatial hε hφ hRφ hsupp (1 / 2 : ℝ) zero_le_one
    (contDiff_norm_sq ℝ)
    (fun v ↦ by rw [one_mul, abs_of_nonneg (sq_nonneg _)]; exact norm_sq_le_one_add_cube3 v)
    fun v ↦ by
      rw [fderiv_norm_sq_apply v, one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      rw [two_smul, add_apply, innerSL_apply_apply, Real.norm_eq_abs]
      calc |⟪v, w⟫_ℝ + ⟪v, w⟫_ℝ| = 2 * |⟪v, w⟫_ℝ| := by rw [← two_mul, abs_mul]; norm_num
        _ ≤ 2 * (‖v‖ * ‖w‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v w) (by norm_num)
        _ ≤ (1 + ‖v‖ ^ 2) * ‖w‖ := by nlinarith [sq_nonneg (‖v‖ - 1), norm_nonneg w]
  let K₀ : Space3 × Space3 → ℝ := fun q ↦
    ε ^ 3 * ((φ (ε • q.1) + φ (ε • q.2)) / 2) * Φ ‖q.1 - q.2‖
  have hK₀_c : ContDiff ℝ 1 K₀ :=
    (contDiff_const.mul (((hφ.comp (by fun_prop)).add (hφ.comp (by fun_prop))).div_const 2)).mul
      (((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.2.of_le (by norm_num)).comp
        (contDiff_fst.sub contDiff_snd))
  have hK₀_s : ∀ q₀ q₁ : Space3, Rφ / ε + R₀ + 1 ≤ ‖q₀‖ ∨ Rφ / ε + R₀ + 1 ≤ ‖q₁‖ →
      K₀ (q₀, q₁) = 0 := fun q₀ q₁ hq ↦ by
    dsimp only [K₀]
    by_cases hd : R₀ ≤ ‖q₀ - q₁‖
    · rw [((isFiniteRangeSmoothPotential_iff.mp hΦ).2.2.2.1 _ hd).1, mul_zero]
    · push Not at hd
      have htri1 := norm_add_le q₀ (q₁ - q₀); rw [add_sub_cancel, norm_sub_rev] at htri1
      have htri2 := norm_add_le (q₀ - q₁) q₁; rw [sub_add_cancel] at htri2
      have h0 : Rφ ≤ ‖ε • q₀‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        exact (div_le_iff₀' hε).mp (by rcases hq with h | h <;> linarith)
      have h1' : Rφ ≤ ‖ε • q₁‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        exact (div_le_iff₀' hε).mp (by rcases hq with h | h <;> linarith)
      rw [hsupp _ h0, hsupp _ h1']; ring
  obtain ⟨C₂, h2⟩ := isSmoothTwoBodyKernel_velAff (R := Rφ / ε + R₀ + 1) (K₀ := K₀)
    (L₀ := fun _ ↦ 0) (L₁ := fun _ ↦ 0) (by positivity) hK₀_c contDiff_const contDiff_const
    hK₀_s (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have h2' : IsSmoothTwoBodyKernel (fun u : Fin 2 → Space3 × Space3 ↦ K₀ ((u 0).1, (u 1).1))
      (Rφ / ε + R₀ + 1) C₂ := by convert h2 using 1; ext u; simp
  have heq : pairLocalObs (fun p ↦ 1 / 2 * ε ^ 3 * φ (ε • p.1) * ‖p.2‖ ^ 2)
      (fun u ↦ K₀ ((u 0).1, (u 1).1)) = smearedEnergyObs Φ ε φ := by
    ext ω; rw [smearedEnergyObs_def]
  exact heq ▸ isSmoothLocalObservable_pairLocal h1 h2'

end Papers.arxiv_2608_10612
