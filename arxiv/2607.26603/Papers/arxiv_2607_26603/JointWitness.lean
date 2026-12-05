module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiao Tang, "Holder regularity of Hartman-Grobman theorem on vector bundle", arXiv:2607.26603,
https://arxiv.org/abs/2607.26603. Original paper copyright (c) 2026 Xiao Tang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Papers.arxiv_2607_26603.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Intended-Domain Joint Non-Vacuity Witness and Trivial-Bundle Helpers for `arXiv:2607.26603`

This module constructs shared trivial-bundle concrete models on `EuclideanSpace ℝ (Fin 2)` and
proves the intended-domain joint non-vacuity witness `nontrivial_hyperbolic_bundle_joint_witness`
on `AddCircle (1 : ℝ)` and `Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2))`.

All declarations live in `namespace Papers.arxiv_2607_26603`.

## Main declarations

- `vec2`, `diag2CLM`, `diag2CLE`, `projSecondCLM`, `maxCoordNorm`, `clampUnit`,
  `trivSingleCover`, `trivSingleCover_apply`, `scale1DCLE`, `jointWitnessA`, `jointWitnessPhi`
- `norm_eucl2`, `coord0_le_norm`, `coord1_le_norm`, `clampUnit_abs_le_one`, `clampUnit_abs_le`,
  `clampUnit_lipschitz`
- `nontrivial_hyperbolic_bundle_joint_witness`

## Source correspondence

- Section 1 (`arXiv:2607.26603`, lines 164–258): joint satisfiability of hyperbolicity, adapted
  splitting norm, two-sided bounds, admissible perturbation `C^{0,1}_b(E; \delta)`,
  bi-Lipschitz base map, and basewise Hölder assumptions `(1.7)`–`(1.8)` with nontrivial base,
  fiber, splitting projections, and perturbation vanishing on the zero section.
-/

@[expose] public section

open Bundle Function Set Topology
open scoped Topology

namespace Papers.arxiv_2607_26603

noncomputable section

section WitnessDefs

/-- Construct an element of `EuclideanSpace ℝ (Fin 2)` from two coordinates via
`WithLp.equiv 2 (Fin 2 → ℝ)`. -/
def vec2 (u s : ℝ) : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u, s]

@[simp] lemma vec2_zero (u s : ℝ) : vec2 u s 0 = u := rfl
@[simp] lemma vec2_one (u s : ℝ) : vec2 u s 1 = s := rfl

lemma eq_vec2 (v : EuclideanSpace ℝ (Fin 2)) : v = vec2 (v 0) (v 1) := by ext i; fin_cases i <;> rfl
@[simp] lemma vec2_add (u₁ s₁ u₂ s₂ : ℝ) :
    vec2 u₁ s₁ + vec2 u₂ s₂ = vec2 (u₁ + u₂) (s₁ + s₂) := by ext i; fin_cases i <;> simp
@[simp] lemma vec2_sub (u₁ s₁ u₂ s₂ : ℝ) :
    vec2 u₁ s₁ - vec2 u₂ s₂ = vec2 (u₁ - u₂) (s₁ - s₂) := by ext i; fin_cases i <;> simp
@[simp] lemma vec2_smul (c u s : ℝ) : c • vec2 u s = vec2 (c * u) (c * s) := by
  ext i; fin_cases i <;> simp
@[simp] lemma vec2_zero_zero : vec2 0 0 = (0 : EuclideanSpace ℝ (Fin 2)) := by
  ext i; fin_cases i <;> simp
lemma norm_vec2 (u s : ℝ) : ‖vec2 u s‖ = √(u ^ 2 + s ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

lemma continuous_vec2 : Continuous (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
  rw [continuous_pi_iff]; intro i; fin_cases i <;> [exact continuous_fst; exact continuous_snd]

/-- Diagonal continuous linear map `(u, s) ↦ (a * u, b * s)` on `EuclideanSpace ℝ (Fin 2)`. -/
def diag2CLM (a b : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := vec2 (a * v 0) (b * v 1)
  map_add' _ _ := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' _ _ := by ext i; fin_cases i <;> simp [mul_left_comm]
  cont := continuous_vec2.comp
    ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).prodMk
      (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)))

@[simp] lemma diag2CLM_apply (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    diag2CLM a b v = vec2 (a * v 0) (b * v 1) := rfl

/-- Diagonal continuous linear equivalence `(u, s) ↦ (a * u, b * s)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def diag2CLE (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  __ := diag2CLM a b
  invFun := diag2CLM a⁻¹ b⁻¹
  left_inv v := by ext i; fin_cases i <;> simp [inv_mul_cancel_left₀, ha, hb]
  right_inv v := by ext i; fin_cases i <;> simp [mul_inv_cancel_left₀, ha, hb]
  continuous_toFun := (diag2CLM a b).continuous
  continuous_invFun := (diag2CLM a⁻¹ b⁻¹).continuous

@[simp] lemma diag2CLE_apply (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) : diag2CLE a b ha hb v = vec2 (a * v 0) (b * v 1) := rfl

@[simp] lemma diag2CLE_symm_apply (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (diag2CLE a b ha hb).symm v = vec2 (a⁻¹ * v 0) (b⁻¹ * v 1) := rfl

/-- Coordinate projection `(u, s) ↦ (0, s)` on `EuclideanSpace ℝ (Fin 2)`. -/
def projSecondCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := diag2CLM 0 1
@[simp] lemma projSecondCLM_apply (v : EuclideanSpace ℝ (Fin 2)) :
    projSecondCLM v = vec2 0 (v 1) := by simp [projSecondCLM]

/-- Max-coordinate fiber norm `max |v 0| |v 1|` on `EuclideanSpace ℝ (Fin 2)`. -/
def maxCoordNorm (v : EuclideanSpace ℝ (Fin 2)) : ℝ := max |v 0| |v 1|

lemma maxCoordNorm_def (v : EuclideanSpace ℝ (Fin 2)) : maxCoordNorm v = max |v 0| |v 1| := rfl

/-- Unit clamping function `s ↦ max (-1) (min 1 s)`. -/
def clampUnit (s : ℝ) : ℝ := max (-1) (min 1 s)

lemma clampUnit_def (s : ℝ) : clampUnit s = max (-1) (min 1 s) := rfl

/-- Single-chart linear trivialization cover for `Bundle.Trivial X F`. -/
def trivSingleCover (X F : Type*) [TopologicalSpace X] [NormedAddCommGroup F] :
    Fin 1 → Trivialization F (π F (Bundle.Trivial X F)) :=
  fun _ ↦ Bundle.Trivial.trivialization X F

@[simp] lemma trivSingleCover_apply (X F : Type*) [TopologicalSpace X] [NormedAddCommGroup F]
    (i : Fin 1) : trivSingleCover X F i = Bundle.Trivial.trivialization X F := rfl

instance instIsLinearTrivSingleCover (X F : Type*) [TopologicalSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (i : Fin 1) : (trivSingleCover X F i).IsLinear ℝ :=
  Bundle.Trivial.trivialization.isLinear ℝ X F

/-- Continuous linear scaling `v ↦ c * v` on `ℝ` for `c ≠ 0`. -/
def scale1DCLE (c : ℝ) (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ where
  toFun v := c * v
  invFun v := c⁻¹ * v
  left_inv v := inv_mul_cancel_left₀ hc v
  right_inv v := mul_inv_cancel_left₀ hc v
  map_add' := mul_add c
  map_smul' _ _ := by simp [mul_left_comm]
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

@[simp] lemma scale1DCLE_apply (c : ℝ) (hc : c ≠ 0) (v : ℝ) : scale1DCLE c hc v = c * v := rfl
@[simp] lemma scale1DCLE_symm_apply (c : ℝ) (hc : c ≠ 0) (v : ℝ) :
    (scale1DCLE c hc).symm v = c⁻¹ * v := rfl

/-- Hyperbolic bundle automorphism `(u, s) ↦ (2u, s/4)` for the joint witness. -/
def jointWitnessA (x : AddCircle (1 : ℝ)) :
    Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)) x ≃L[ℝ]
      Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)) x :=
  diag2CLE 2 (1 / 4) two_ne_zero (by norm_num)

/-- Perturbation `(u, s) ↦ (0, (1/16) * Real.sin s)` for the joint non-vacuity witness. -/
def jointWitnessPhi (x : AddCircle (1 : ℝ))
    (v : Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)) x) :
    Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)) x :=
  vec2 0 ((1 / 16 : ℝ) * Real.sin (v 1))

end WitnessDefs

section SharedHelpers

lemma norm_eucl2 (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ = √(v 0 ^ 2 + v 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

lemma coord0_le_norm (v : EuclideanSpace ℝ (Fin 2)) : |v 0| ≤ ‖v‖ := by
  rw [norm_eucl2, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

lemma coord1_le_norm (v : EuclideanSpace ℝ (Fin 2)) : |v 1| ≤ ‖v‖ := by
  rw [norm_eucl2, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

lemma clampUnit_abs_le_one (s : ℝ) : |clampUnit s| ≤ 1 := by
  rw [clampUnit_def, abs_le]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma clampUnit_abs_le (s : ℝ) : |clampUnit s| ≤ |s| := by
  rw [clampUnit_def]; rcases le_total s (-1) with hs₁ | hs₁
  · rw [min_eq_right (hs₁.trans (by norm_num)), max_eq_left hs₁,
      abs_of_neg (by norm_num), abs_of_nonpos (hs₁.trans (by norm_num))]; linarith
  · rcases le_total s 1 with hs₂ | hs₂
    · rw [min_eq_right hs₂, max_eq_right hs₁]
    · rw [min_eq_left hs₂, max_eq_right (by norm_num), abs_one, abs_of_nonneg (by linarith)]
      exact hs₂

private lemma clampUnit_sub_le (x y : ℝ) : clampUnit x - clampUnit y ≤ |x - y| := by
  rw [clampUnit_def, clampUnit_def]; have hxy := le_abs_self (x - y)
  rcases le_total x (-1) with hx | hx
  · rw [min_eq_right (hx.trans (by norm_num)), max_eq_left hx]
    linarith [le_max_left (-1) (min 1 y), abs_nonneg (x - y)]
  · rcases le_total x 1 with hx1 | hx1
    · rw [min_eq_right hx1, max_eq_right hx]; rcases le_total y (-1) with hy | hy
      · rw [min_eq_right (hy.trans (by norm_num)), max_eq_left hy]; linarith
      · rcases le_total y 1 with hy1 | hy1
        · rw [min_eq_right hy1, max_eq_right hy]; exact hxy
        · rw [min_eq_left hy1, max_eq_right (by norm_num)]; linarith [abs_nonneg (x - y)]
    · rw [min_eq_left hx1, max_eq_right (by norm_num)]; rcases le_total y (-1) with hy | hy
      · rw [min_eq_right (hy.trans (by norm_num)), max_eq_left hy]; linarith
      · rcases le_total y 1 with hy1 | hy1
        · rw [min_eq_right hy1, max_eq_right hy]; linarith
        · rw [min_eq_left hy1, max_eq_right (by norm_num)]; linarith [abs_nonneg (x - y)]

lemma clampUnit_lipschitz (s₁ s₂ : ℝ) : |clampUnit s₁ - clampUnit s₂| ≤ |s₁ - s₂| :=
  abs_sub_le_iff.mpr ⟨clampUnit_sub_le s₁ s₂, by rw [abs_sub_comm]; exact clampUnit_sub_le s₂ s₁⟩

lemma projSecondCLM_idempotent : IsIdempotentElem projSecondCLM := by
  ext v i; fin_cases i <;> simp

lemma diag2CLE_comm_projSecond (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (diag2CLE a b ha hb).toContinuousLinearMap.comp projSecondCLM =
      projSecondCLM.comp (diag2CLE a b ha hb).toContinuousLinearMap := by
  ext v i; fin_cases i <;> simp

lemma mem_range_projSecond_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ LinearMap.range (projSecondCLM : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)) ↔ v 0 = 0 := by
  constructor
  · rintro ⟨w, hw⟩
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hw
    simpa using h0.symm
  · intro hv0; refine ⟨v, ?_⟩; ext i; fin_cases i <;> simp [hv0]

lemma mem_ker_projSecond_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ LinearMap.ker (projSecondCLM : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)) ↔ v 1 = 0 := by
  constructor
  · intro hv; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hv
  · intro hv1; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    ext i; fin_cases i <;> simp [hv1]

lemma trivial_continuousBundleMap_iff {X : Type*} [TopologicalSpace X]
    {g : X → X} {Φ : ∀ x : X, Bundle.Trivial X (EuclideanSpace ℝ (Fin 2)) x →
      Bundle.Trivial X (EuclideanSpace ℝ (Fin 2)) (g x)} :
    IsContinuousBundleMap (EuclideanSpace ℝ (Fin 2)) (Bundle.Trivial X (EuclideanSpace ℝ (Fin 2)))
      g Φ ↔ Continuous (fun p : TotalSpace (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial X (EuclideanSpace ℝ (Fin 2))) ↦ (g p.proj, Φ p.proj p.2)) := by
  rw [isContinuousBundleMap_iff]
  exact (Bundle.Trivial.homeomorphProd X (EuclideanSpace ℝ (Fin 2))).comp_continuous_iff.symm

lemma continuous_trivial_proj {X : Type*} [TopologicalSpace X] :
    Continuous (fun p : TotalSpace (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial X (EuclideanSpace ℝ (Fin 2))) ↦ p.proj) :=
  continuous_fst.comp (Bundle.Trivial.homeomorphProd X (EuclideanSpace ℝ (Fin 2))).continuous

lemma continuous_trivial_snd {X : Type*} [TopologicalSpace X] :
    Continuous (fun p : TotalSpace (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial X (EuclideanSpace ℝ (Fin 2))) ↦ p.2) :=
  continuous_snd.comp (Bundle.Trivial.homeomorphProd X (EuclideanSpace ℝ (Fin 2))).continuous

lemma continuous_trivial_coord {X : Type*} [TopologicalSpace X] (i : Fin 2) :
    Continuous (fun p : TotalSpace (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial X (EuclideanSpace ℝ (Fin 2))) ↦ p.2 i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp continuous_trivial_snd

lemma isContinuousBundleNorm_maxCoord {X : Type*} [TopologicalSpace X] :
    IsContinuousBundleNorm (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial X (EuclideanSpace ℝ (Fin 2))) (fun _ ↦ maxCoordNorm) := by
  rw [isContinuousBundleNorm_iff]
  refine ⟨?_, ((continuous_trivial_coord 0).abs).max ((continuous_trivial_coord 1).abs)⟩
  rw [isBundleNorm_iff]; refine ⟨fun _ _ ↦ le_max_of_le_left (abs_nonneg _), ?_, ?_, ?_⟩
  · intro _ v hv; ext i; fin_cases i
    · exact abs_nonpos_iff.mp ((le_max_left _ _).trans hv.le)
    · exact abs_nonpos_iff.mp ((le_max_right _ _).trans hv.le)
  · intro _ c v; simp only [maxCoordNorm_def, PiLp.smul_apply, smul_eq_mul, abs_mul,
      mul_max_of_nonneg _ _ (abs_nonneg c)]
  · intro _ u v; simp only [maxCoordNorm_def, PiLp.add_apply]
    exact max_le ((abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

lemma maxCoordNorm_equiv_riemannian {X : Type*} :
    IsUniformlyEquivBundleNorms (Bundle.Trivial X (EuclideanSpace ℝ (Fin 2)))
      (riemannianBundleNorm (Bundle.Trivial X (EuclideanSpace ℝ (Fin 2))))
      (fun _ ↦ maxCoordNorm) := by
  rw [isUniformlyEquivBundleNorms_iff]; refine ⟨1 / 2, 1, by norm_num, one_pos, fun _ v ↦ ?_⟩
  simp only [riemannianBundleNorm_apply, maxCoordNorm_def]
  have hle_norm : max |v 0| |v 1| ≤ ‖v‖ := max_le (coord0_le_norm v) (coord1_le_norm v)
  have hnorm_le : ‖v‖ ≤ 2 * max |v 0| |v 1| := by
    rw [norm_eucl2]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h0 : v 0 ^ 2 ≤ (max |v 0| |v 1|) ^ 2 := by
      rw [← sq_abs (v 0)]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
    have h1 : v 1 ^ 2 ≤ (max |v 0| |v 1|) ^ 2 := by
      rw [← sq_abs (v 1)]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    linarith [sq_nonneg (max |v 0| |v 1|)]
  exact ⟨by linarith, by linarith⟩

lemma isMaxSplittingNorm_maxCoord {X : Type*} :
    IsMaxSplittingNorm (fun _ : X ↦ projSecondCLM) (fun _ ↦ maxCoordNorm) := by
  rw [isMaxSplittingNorm_iff]; intro _ v
  simp only [maxCoordNorm_def, projSecondCLM_apply, PiLp.sub_apply, vec2_zero, vec2_one,
    abs_zero, sub_self, sub_zero]
  rw [max_eq_right (abs_nonneg (v 1)), max_eq_left (abs_nonneg (v 0)), max_comm]

lemma isLinearTrivCover_single {X : Type*} [TopologicalSpace X] :
    IsLinearTrivCover (EuclideanSpace ℝ (Fin 2)) (Bundle.Trivial X (EuclideanSpace ℝ (Fin 2)))
      (trivSingleCover X (EuclideanSpace ℝ (Fin 2))) := by
  rw [isLinearTrivCover_iff]; refine ⟨fun _ ↦ inferInstance, ?_⟩; ext x; simp [trivSingleCover]

lemma bundleFiberTransport_trivial {X F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {a b : X} (h : a = b) (v : F) :
    bundleFiberTransport (Bundle.Trivial X F) h v = v := by
  subst h; exact bundleFiberTransport_rfl _ _ _

private lemma bundleFwdIter_const_diag {X : Type*} [TopologicalSpace X]
    (f : X ≃ₜ X) (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) (x : X)
    (v : EuclideanSpace ℝ (Fin 2)) :
    bundleFwdIter f (fun _ ↦ diag2CLE a b ha hb) n x v = vec2 (a ^ n * v 0) (b ^ n * v 1) := by
  induction n generalizing x v with
  | zero => rw [bundleFwdIter_zero, pow_zero, pow_zero, one_mul, one_mul]; exact eq_vec2 v
  | succ n ih =>
    rw [bundleFwdIter_succ, diag2CLE_apply, ih]; ext i; fin_cases i <;> simp <;> ring

private lemma bundleInvStep_const_diag {X : Type*} [TopologicalSpace X]
    (f : X ≃ₜ X) (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (x : X)
    (v : EuclideanSpace ℝ (Fin 2)) :
    bundleInvStep f (fun _ ↦ diag2CLE a b ha hb) x v = vec2 (a⁻¹ * v 0) (b⁻¹ * v 1) := by
  apply (diag2CLE a b ha hb).injective
  have hA := A_apply_bundleInvStep f (fun _ : X ↦ diag2CLE a b ha hb) x v
  rw [bundleFiberTransport_trivial] at hA; rw [hA]
  ext i; fin_cases i <;> simp [ha, hb, mul_inv_cancel_left₀]

private lemma bundleBwdIter_const_diag {X : Type*} [TopologicalSpace X]
    (f : X ≃ₜ X) (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) (x : X)
    (v : EuclideanSpace ℝ (Fin 2)) :
    bundleBwdIter f (fun _ ↦ diag2CLE a b ha hb) n x v =
      vec2 (a⁻¹ ^ n * v 0) (b⁻¹ ^ n * v 1) := by
  induction n generalizing x v with
  | zero => rw [bundleBwdIter_zero, pow_zero, pow_zero, one_mul, one_mul]; exact eq_vec2 v
  | succ n ih =>
    rw [bundleBwdIter_succ, bundleInvStep_const_diag, ih]; ext i; fin_cases i <;> simp <;> ring

lemma isHyperbolic_const_diag {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (ha_le : |a⁻¹| ≤ lam) (hb_le : |b| ≤ lam) :
    IsHyperbolicBundleAutoWith (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial X (EuclideanSpace ℝ (Fin 2))) f (fun _ ↦ diag2CLE a b ha hb)
      (fun _ ↦ projSecondCLM) 1 lam := by
  rw [isHyperbolicBundleAutoWith_iff]
  refine ⟨one_pos, hlam0, hlam1, ?_, fun _ ↦ projSecondCLM_idempotent,
    fun _ ↦ diag2CLE_comm_projSecond a b ha hb, ?_, ?_, ?_⟩
  · rw [trivial_continuousBundleMap_iff]
    exact (f.continuous.comp continuous_trivial_proj).prodMk
      ((diag2CLE a b ha hb).continuous.comp continuous_trivial_snd)
  · rw [trivial_continuousBundleMap_iff]
    exact continuous_trivial_proj.prodMk (projSecondCLM.continuous.comp continuous_trivial_snd)
  · intro x n v hv; rw [mem_range_projSecond_iff] at hv; rw [bundleFwdIter_const_diag]
    have hvec : vec2 (a ^ n * v 0) (b ^ n * v 1) = b ^ n • v := by
      ext i; fin_cases i <;> simp [hv]
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_pow, one_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hb_le n) (norm_nonneg _)
  · intro x n v hv; rw [mem_ker_projSecond_iff] at hv; rw [bundleBwdIter_const_diag]
    have hvec : vec2 (a⁻¹ ^ n * v 0) (b⁻¹ ^ n * v 1) = a⁻¹ ^ n • v := by
      ext i; fin_cases i <;> simp [hv]
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_pow, one_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ha_le n) (norm_nonneg _)

lemma isAdapted_const_diag {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (ha_le : |a⁻¹| ≤ τ) (hb_le : |b| ≤ τ) :
    IsAdaptedBundleNorm f (fun _ ↦ diag2CLE a b ha hb) (fun _ ↦ projSecondCLM)
      (fun _ ↦ maxCoordNorm) τ := by
  rw [isAdaptedBundleNorm_iff]; refine ⟨hτ0, hτ1, ?_, ?_⟩
  · intro x v hv; rw [mem_range_projSecond_iff] at hv
    simp only [diag2CLE_apply, hv, mul_zero, maxCoordNorm_def, vec2_zero, vec2_one, abs_zero,
      abs_mul]
    rw [max_eq_right (by positivity)]
    exact (mul_le_mul_of_nonneg_right hb_le (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hτ0.le)
  · intro x v hv; rw [mem_ker_projSecond_iff] at hv; rw [bundleInvStep_const_diag]
    simp only [hv, mul_zero, maxCoordNorm_def, vec2_zero, vec2_one, abs_zero, abs_mul]
    rw [max_eq_left (by positivity)]
    exact (mul_le_mul_of_nonneg_right ha_le (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hτ0.le)

lemma hasTwoSided_const_diag {X : Type*} (f : X → X) (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (ℓ L : ℝ) (hℓ : 0 < ℓ) (hℓL : ℓ ≤ L) (hℓa : ℓ ≤ |a|) (hℓb : ℓ ≤ |b|)
    (haL : |a| ≤ L) (hbL : |b| ≤ L) :
    HasTwoSidedBundleBounds f (fun _ ↦ diag2CLE a b ha hb) (fun _ ↦ maxCoordNorm) ℓ L := by
  rw [hasTwoSidedBundleBounds_iff]; refine ⟨hℓ, hℓL, fun _ v ↦ ?_⟩
  simp only [diag2CLE_apply, maxCoordNorm_def, vec2_zero, vec2_one, abs_mul]
  constructor
  · rw [mul_max_of_nonneg _ _ hℓ.le]
    exact max_le_max (mul_le_mul_of_nonneg_right hℓa (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hℓb (abs_nonneg _))
  · rw [mul_max_of_nonneg _ _ (hℓ.le.trans hℓL)]
    exact max_le_max (mul_le_mul_of_nonneg_right haL (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hbL (abs_nonneg _))

private def diagPerturbHomeo (a b : ℝ) (ha : a ≠ 0) (hb : 0 < b) (q : ℝ → ℝ)
    (hq_cont : Continuous q) (B : ℝ) (hB : ∀ s, |q s| ≤ B) (δ : ℝ) (hδb : δ < b)
    (hq_lip : ∀ s₁ s₂, |q s₁ - q s₂| ≤ δ * |s₁ - s₂|) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) := by
  let g₂ : ℝ → ℝ := fun s ↦ b * s + q s
  have hg₂_cont : Continuous g₂ := (continuous_const.mul continuous_id).add hq_cont
  have hg₂_mono : StrictMono g₂ := fun s₁ s₂ hs ↦ by
    have hdiff := (le_abs_self (q s₁ - q s₂)).trans (hq_lip s₁ s₂)
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hs)] at hdiff
    have hlt : δ * (s₂ - s₁) < b * (s₂ - s₁) := mul_lt_mul_of_pos_right hδb (sub_pos.mpr hs)
    dsimp [g₂]; linarith
  have hg₂_surj : Function.Surjective g₂ := fun y ↦ by
    have ha' : g₂ ((y - B) / b) ≤ y := by
      have hqs : q ((y - B) / b) ≤ B := (le_abs_self _).trans (hB _)
      dsimp [g₂]; rw [mul_div_cancel₀ _ hb.ne']; linarith
    have hb' : y ≤ g₂ ((y + B) / b) := by
      have hqs : -B ≤ q ((y + B) / b) := neg_le_of_abs_le (hB _)
      dsimp [g₂]; rw [mul_div_cancel₀ _ hb.ne']; linarith
    exact (intermediate_value_Icc
      (le_of_not_gt fun hba ↦ (hg₂_mono hba).not_ge (ha'.trans hb')) hg₂_cont.continuousOn
      ⟨ha', hb'⟩).imp fun _ hx ↦ hx.2
  let h₁ : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ a ha
  let h₂ : ℝ ≃ₜ ℝ := (hg₂_mono.orderIsoOfSurjective g₂ hg₂_surj).toHomeomorph
  let hProd : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) :=
    Homeomorph.piCongrRight fun i ↦ if i = 0 then h₁ else h₂
  let hLp := PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)
  exact hLp.trans (hProd.trans hLp.symm)

private lemma diagPerturbHomeo_apply (a b : ℝ) (ha : a ≠ 0) (hb : 0 < b) (q : ℝ → ℝ)
    (hq_cont : Continuous q) (B : ℝ) (hB : ∀ s, |q s| ≤ B) (δ : ℝ) (hδb : δ < b)
    (hq_lip : ∀ s₁ s₂, |q s₁ - q s₂| ≤ δ * |s₁ - s₂|) (v : EuclideanSpace ℝ (Fin 2)) :
    diagPerturbHomeo a b ha hb q hq_cont B hB δ hδb hq_lip v =
      vec2 (a * v 0) (b * v 1 + q (v 1)) := by
  ext i; fin_cases i <;> rfl

lemma isAdmissible_const_diag_second {X : Type*} [TopologicalSpace X] (f : X → X)
    (hf_cont : Continuous f) (a b : ℝ) (ha : a ≠ 0) (hb : 0 < b) (τ ℓ δ δlip B : ℝ)
    (hδ0 : 0 ≤ δ) (hδ_min : δ < min (1 - τ) ℓ) (hδlip_le : δlip ≤ δ) (hδb : δlip < b)
    (q : X → ℝ → ℝ)
    (hq_cont : Continuous (fun p : TotalSpace (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial X (EuclideanSpace ℝ (Fin 2))) ↦ q p.proj (p.2 1)))
    (hq_fiber_cont : ∀ x : X, Continuous (q x)) (hq_bd : ∀ x s, |q x s| ≤ B)
    (hq_lip : ∀ x s₁ s₂, |q x s₁ - q x s₂| ≤ δlip * |s₁ - s₂|) :
    IsAdmissiblePerturbation (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial X (EuclideanSpace ℝ (Fin 2))) f (fun _ ↦ diag2CLE a b ha hb.ne')
      (fun _ ↦ maxCoordNorm) τ ℓ δ (fun x v ↦ vec2 0 (q x (v 1))) := by
  rw [isAdmissiblePerturbation_iff]; refine ⟨hδ0, hδ_min, ?_, ?_, ?_, ?_⟩
  · rw [trivial_continuousBundleMap_iff]
    exact (hf_cont.comp continuous_trivial_proj).prodMk
      (continuous_vec2.comp (continuous_const.prodMk hq_cont))
  · intro x v₁ v₂; simp only [vec2_sub, sub_self, maxCoordNorm_def, vec2_zero, vec2_one, abs_zero]
    rw [max_eq_right (abs_nonneg _)]
    calc |q x (v₁ 1) - q x (v₂ 1)| ≤ δlip * |v₁ 1 - v₂ 1| := hq_lip x (v₁ 1) (v₂ 1)
      _ ≤ δ * max |v₁ 0 - v₂ 0| |v₁ 1 - v₂ 1| :=
          mul_le_mul hδlip_le (le_max_right _ _) (abs_nonneg _) hδ0
  · intro x
    refine ⟨diagPerturbHomeo a b ha hb (q x) (hq_fiber_cont x) B (hq_bd x) δlip hδb (hq_lip x), ?_⟩
    ext v i; rw [diagPerturbHomeo_apply]; fin_cases i <;> simp
  · refine ⟨B, fun x v ↦ ?_⟩; simp only [maxCoordNorm_def, vec2_zero, vec2_one, abs_zero]
    rw [max_eq_right (abs_nonneg _)]; exact hq_bd x (v 1)

lemma isBaseHolderAuto_const {X : Type*} [PseudoMetricSpace X]
    (f : X → X) (A₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsBaseHolderAuto f (fun _ ↦ A₀) (trivSingleCover X (EuclideanSpace ℝ (Fin 2))) 1 (1 / 2) := by
  rw [isBaseHolderAuto_iff]; refine ⟨one_pos, by norm_num, by norm_num, fun _ _ _ _ _ _ _ _ ↦ ?_⟩
  simp only [trivSingleCover, Bundle.Trivial.continuousLinearMapAt_trivialization,
    Bundle.Trivial.symmL_trivialization, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
    sub_self, norm_zero]
  positivity

lemma isBaseHolderFiberMap_const {X : Type*} [PseudoMetricSpace X]
    (f : X → X) (φ₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsBaseHolderFiberMap f (fun _ ↦ φ₀)
      (trivSingleCover X (EuclideanSpace ℝ (Fin 2))) 1 (1 / 2) := by
  rw [isBaseHolderFiberMap_iff]
  refine ⟨one_pos, by norm_num, by norm_num, fun _ _ _ _ _ _ _ _ _ ↦ ?_⟩
  simp only [trivSingleCover, Bundle.Trivial.continuousLinearMapAt_trivialization,
    Bundle.Trivial.symmL_trivialization, ContinuousLinearMap.coe_id', id_eq, sub_self, norm_zero]
  positivity

lemma icc_dist_le_rpow_half (x x' : Set.Icc (0 : ℝ) 1) :
    |x.1 - x'.1| ≤ dist x x' ^ (1 / 2 : ℝ) := by
  have hd1 : dist x x' ≤ 1 := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith [x.2.1, x'.2.2], by linarith [x.2.2, x'.2.1]⟩
  have hr : dist x x' ≤ dist x x' ^ (1 / 2 : ℝ) := by
    rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x x') with h0 | hpos
    · simp [← h0]
    · calc dist x x' = dist x x' ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ dist x x' ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos hd1 (by norm_num)
  simpa [Subtype.dist_eq, Real.dist_eq] using hr

lemma addCircle_one_nontrivial : Nontrivial (AddCircle (1 : ℝ)) := by
  refine ⟨⟨0, ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), ?_⟩⟩
  intro h; have h0 : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := h.symm
  rw [AddCircle.coe_eq_zero_iff] at h0; rcases h0 with ⟨n, hn⟩; rw [zsmul_eq_mul, mul_one] at hn
  have h2 : (2 * n : ℤ) = 1 := by exact_mod_cast (by push_cast; linarith : ((2 * n : ℤ) : ℝ) = 1)
  omega

lemma pow_bounded_implies_zero {a c B : ℝ} (ha : 1 < a)
    (hbd : ∀ n : ℕ, a ^ n * |c| ≤ B) : c = 0 := by
  by_contra hc; obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B / |c|) ha
  have h1 : B < a ^ n * |c| := by rwa [div_lt_iff₀ (abs_pos.mpr hc)] at hn
  linarith [hbd n]

end SharedHelpers

section JointWitness

/-- **Intended-domain joint non-vacuity witness**: on `AddCircle (1 : ℝ)` and
`Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2))`, the hyperbolic bundle
automorphism, continuous adapted max-splitting norm, two-sided fiber bounds, admissible sinusoidal
perturbation, bi-Lipschitz base homeomorphism, and basewise Hölder conditions hold jointly
(`τ = 1/2`, `ℓ = 1/4`, `L = 2`, `δ = 1/16`) with nontrivial compact base, nontrivial fiber,
nonzero splitting projections, and nonzero perturbation vanishing on the zero section. -/
theorem nontrivial_hyperbolic_bundle_joint_witness :
    IsHyperbolicBundleAutoWith (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)))
        (Homeomorph.refl (AddCircle (1 : ℝ))) jointWitnessA (fun _ ↦ projSecondCLM) 1 (1 / 2) ∧
      IsContinuousBundleNorm (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2))) (fun _ ↦ maxCoordNorm) ∧
      IsUniformlyEquivBundleNorms (Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)))
        (riemannianBundleNorm (Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2))))
        (fun _ ↦ maxCoordNorm) ∧
      IsAdaptedBundleNorm (Homeomorph.refl (AddCircle (1 : ℝ))) jointWitnessA
        (fun _ ↦ projSecondCLM) (fun _ ↦ maxCoordNorm) (1 / 2) ∧
      IsMaxSplittingNorm
        (E := Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)))
        (fun _ ↦ projSecondCLM) (fun _ ↦ maxCoordNorm) ∧
      HasTwoSidedBundleBounds (Homeomorph.refl (AddCircle (1 : ℝ))) jointWitnessA
        (fun _ ↦ maxCoordNorm) (1 / 4) 2 ∧
      IsAdmissiblePerturbation (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)))
        (Homeomorph.refl (AddCircle (1 : ℝ))) jointWitnessA (fun _ ↦ maxCoordNorm)
        (1 / 2) (1 / 4) (1 / 16) jointWitnessPhi ∧
      IsLinearTrivCover (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)))
        (trivSingleCover (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2))) ∧
      IsBiLipschitzHomeomorph (Homeomorph.refl (AddCircle (1 : ℝ))) 1 1 ∧
      IsBaseHolderAuto (Homeomorph.refl (AddCircle (1 : ℝ)))
        (fun x ↦ (jointWitnessA x).toContinuousLinearMap)
        (trivSingleCover (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2))) 1 (1 / 2) ∧
      IsBaseHolderFiberMap (Homeomorph.refl (AddCircle (1 : ℝ))) jointWitnessPhi
        (trivSingleCover (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2))) 1 (1 / 2) ∧
      (∀ x, jointWitnessPhi x 0 = 0) ∧
      Nontrivial (AddCircle (1 : ℝ)) ∧
      CompactSpace (AddCircle (1 : ℝ)) ∧
      IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2))) ∧
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      (∀ x : AddCircle (1 : ℝ),
        (projSecondCLM : Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)) x →L[ℝ]
          Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)) x) ≠ 0) ∧
      (∀ x : AddCircle (1 : ℝ),
        ContinuousLinearMap.id ℝ
          (Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)) x) - projSecondCLM ≠
            0) ∧
      jointWitnessPhi ≠ 0 := by
  have hAdm : IsAdmissiblePerturbation (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)))
      (Homeomorph.refl (AddCircle (1 : ℝ))) jointWitnessA (fun _ ↦ maxCoordNorm)
      (1 / 2) (1 / 4) (1 / 16) jointWitnessPhi := by
    refine isAdmissible_const_diag_second _ continuous_id 2 (1 / 4) two_ne_zero (by norm_num)
      (1 / 2) (1 / 4) (1 / 16) (1 / 16) (1 / 16) (by norm_num) (by norm_num) le_rfl (by norm_num)
      (fun _ s ↦ (1 / 16 : ℝ) * Real.sin s)
      (continuous_const.mul (Real.continuous_sin.comp (continuous_trivial_coord 1)))
      (fun _ ↦ continuous_const.mul Real.continuous_sin) ?_ ?_
    · intro _ s; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
      linarith [Real.abs_sin_le_one s]
    · intro _ s₁ s₂; rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
      exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le s₁ s₂) (by norm_num)
  refine ⟨isHyperbolic_const_diag _ 2 (1 / 4) two_ne_zero (by norm_num) (1 / 2) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    isContinuousBundleNorm_maxCoord, maxCoordNorm_equiv_riemannian,
    isAdapted_const_diag _ 2 (1 / 4) two_ne_zero (by norm_num) (1 / 2) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    isMaxSplittingNorm_maxCoord,
    hasTwoSided_const_diag _ 2 (1 / 4) two_ne_zero (by norm_num) (1 / 4) 2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hAdm, isLinearTrivCover_single, ?_,
    isBaseHolderAuto_const (Homeomorph.refl (AddCircle (1 : ℝ)))
      (diag2CLE 2 (1 / 4) two_ne_zero (by norm_num)).toContinuousLinearMap,
    isBaseHolderFiberMap_const (Homeomorph.refl (AddCircle (1 : ℝ)))
      (fun v ↦ vec2 0 ((1 / 16 : ℝ) * Real.sin (v 1))),
    fun _ ↦ by simp [jointWitnessPhi], addCircle_one_nontrivial, ?_, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [isBiLipschitzHomeomorph_iff]; exact ⟨one_pos, one_pos, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  · let _ : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩; exact AddCircle.compactSpace 1
  · exact ⟨⟨0, vec2 1 0, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at h0⟩⟩
  · intro _ hP
    have h0 := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      (T (vec2 0 1)) 1) hP; simp at h0
  · intro _ hQ
    have h0 := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      (T (vec2 1 0)) 0) hQ; simp at h0
  · intro hφ
    have h0 := congrArg (fun Φ : ∀ x : AddCircle (1 : ℝ),
        Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)) x →
          Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)) x ↦
      (Φ 0 (vec2 0 (Real.pi / 2))) 1) hφ; simp [jointWitnessPhi] at h0

end JointWitness

end

end Papers.arxiv_2607_26603
