module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratyay Datta, Aniruddha Deshmukh, Ashisha
   Kumar, "On certain mapping properties of a weighted totally geodesic $k$-plane transform on
   the real hyperbolic space", arXiv:2610.39502, https://arxiv.org/abs/2610.39502v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.SphereSlice
public import Papers.arxiv_2610_39502.TransformOperators

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Canonical Sphere Embedding and Orbit Spherical-Cap Formula for `eWeightedKPlaneTransform`

This module formalizes the canonical `(k + 1)`-sphere embedding `S^k ↪ S^m`, `O(m + 1)`-equivariance
of `hypPolarOrigin`, and the extended nonnegative (`ℝ≥0∞`) orbit spherical-cap representation of
`R_α` (Theorem 7.2, Eq. `(7.4)` on `Q • stdXiKAt`) from Section 7 of Datta, Deshmukh, and Kumar
(`arXiv:2610.39502v1`), under standard Lean axioms (the Bochner-valued, subspace-coordinate, and
`ℍ^2` geodesic X-ray representations together with Erratum 4 live in `SphericalCapXRay`):

1. **Canonical `(k + 1)`-sphere embedding `S^k ↪ S^m`**: `stdCapEmbed`, `stdCapSphereEmbed`,
   and `ofOrthogonal_smul_hypPolarOrigin`.
2. **Extended-nonnegative orbit spherical-cap representation** (Theorem 7.2, Eq. `(7.4)`):
   `eWeightedKPlaneTransform_orthAct_stdXiKAt_eq_cap`.

## Main declarations

* `Papers.arxiv_2610_39502.stdCapEmbed`, `Papers.arxiv_2610_39502.stdCapSphereEmbed`.
* `Papers.arxiv_2610_39502.ofOrthogonal_smul_hypPolarOrigin`.
* `Papers.arxiv_2610_39502.eWeightedKPlaneTransform_orthAct_stdXiKAt_eq_cap`.

## Source correspondence

* Section 7 (`\label{LPLPBoundednessSection}`, lines 1379–1419):
  * Theorem 7.2 (`\label{FormulaGeneralFunctions}`, Eq. `(7.4)`):
    `eWeightedKPlaneTransform_orthAct_stdXiKAt_eq_cap`.
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Metric Set Filter Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow
open scoped ENNReal InnerProductSpace Manifold Matrix Real

namespace Papers.arxiv_2610_39502

/-! ### 1. Canonical `(k + 1)`-Sphere Embedding `S^k ↪ S^m` -/

private def stdSliceLin (m k : ℕ) (hk : k ≤ m) :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  (splitEquiv m k hk).symm.toLinearIsometry.toLinearMap.comp
    ((WithLp.linearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m + 1 - k)))).symm.comp
      (LinearMap.inl ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin (m + 1 - k)))))

private lemma stdSliceLin_apply {m k : ℕ} (hk : k ≤ m) (v : EuclideanSpace ℝ (Fin k)) :
    stdSliceLin m k hk v = (splitEquiv m k hk).symm (WithLp.toLp 2 (v, 0)) :=
  rfl

private lemma stdSliceLin_mem {m k : ℕ} (hk : k ≤ m) (v : EuclideanSpace ℝ (Fin k)) :
    stdSliceLin m k hk v ∈ stdSubspace m k hk := by
  rw [← splitEquiv_snd_eq_zero_iff hk, stdSliceLin_apply, (splitEquiv m k hk).apply_symm_apply]
  rfl

private lemma inner_stdSliceLin {m k : ℕ} (hk : k ≤ m)
    (u v : EuclideanSpace ℝ (Fin k)) :
    ⟪stdSliceLin m k hk u, stdSliceLin m k hk v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [stdSliceLin_apply, stdSliceLin_apply, (splitEquiv m k hk).symm.inner_map_map,
    WithLp.prod_inner_apply]
  change ⟪u, v⟫_ℝ + ⟪(0 : EuclideanSpace ℝ (Fin (m + 1 - k))), 0⟫_ℝ = ⟪u, v⟫_ℝ
  simp

private lemma norm_stdSliceLin {m k : ℕ} (hk : k ≤ m) (v : EuclideanSpace ℝ (Fin k)) :
    ‖stdSliceLin m k hk v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    inner_stdSliceLin hk, real_inner_self_eq_norm_sq]

private lemma inner_stdSliceLin_stdNormalDir {m k : ℕ} (hk : k ≤ m)
    (v : EuclideanSpace ℝ (Fin k)) :
    ⟪stdSliceLin m k hk v, stdNormalDir m k hk⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal' (stdSubspace m k hk) _).mp
    (stdNormalDir_mem_orth m k hk) _ (stdSliceLin_mem hk v)

private def stdCapLin (m k : ℕ) (hk : k ≤ m) :
    EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun v := stdSliceLin m k hk (euclideanDropLast k v) +
    v (Fin.last k) • stdNormalDir m k hk
  map_add' x y := by
    have hdrop : euclideanDropLast k (x + y) = euclideanDropLast k x + euclideanDropLast k y := by
      change (euclideanSpaceSuccEquiv k (x + y)).fst =
        (euclideanSpaceSuccEquiv k x).fst + (euclideanSpaceSuccEquiv k y).fst
      rw [map_add]; rfl
    rw [hdrop, map_add, PiLp.add_apply, add_smul]
    abel
  map_smul' c x := by
    simp only [euclideanDropLast_smul, map_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
      smul_add, mul_smul]

private lemma norm_stdCapLin (m k : ℕ) (hk : k ≤ m) (v : EuclideanSpace ℝ (Fin (k + 1))) :
    ‖stdCapLin m k hk v‖ = ‖v‖ := by
  change ‖stdSliceLin m k hk (euclideanDropLast k v) +
    v (Fin.last k) • stdNormalDir m k hk‖ = ‖v‖
  have hcomm : ⟪stdNormalDir m k hk, stdSliceLin m k hk (euclideanDropLast k v)⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_stdSliceLin_stdNormalDir hk]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, conj_trivial,
    inner_stdSliceLin_stdNormalDir hk, hcomm,
    mul_zero, add_zero, zero_add, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, norm_stdSliceLin hk, stdNormalDir_norm, one_pow, mul_one, ← sq,
    ← (euclideanSpaceSuccEquiv k).norm_map v, WithLp.prod_norm_sq_eq_of_L2]
  change ‖euclideanDropLast k v‖ ^ 2 + (v (Fin.last k)) ^ 2 =
    ‖(euclideanSpaceSuccEquiv k v).fst‖ ^ 2 + ‖(euclideanSpaceSuccEquiv k v).snd‖ ^ 2
  rw [euclideanDropLast_def, euclideanSpaceSuccEquiv_apply_snd, Real.norm_eq_abs, sq_abs]

/-- Canonical linear isometric embedding of `ℝ^{k+1}` into `ℝ^{m+1}` (`k ≤ m`) mapping the first
`k` coordinates into `stdSubspace m k hk` and coordinate `Fin.last k` to `stdNormalDir m k hk`. -/
def stdCapEmbed (m k : ℕ) (hk : k ≤ m) :
    EuclideanSpace ℝ (Fin (k + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  { toLinearMap := stdCapLin m k hk
    norm_map' := norm_stdCapLin m k hk }

theorem stdCapEmbed_mem_sup (m k : ℕ) (hk : k ≤ m) (v : EuclideanSpace ℝ (Fin (k + 1))) :
    stdCapEmbed m k hk v ∈ stdSubspace m k hk ⊔ (ℝ ∙ stdNormalDir m k hk) :=
  Submodule.add_mem _ (Submodule.mem_sup_left (stdSliceLin_mem hk _))
    (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))

@[simp]
theorem inner_stdCapEmbed_stdNormalDir (m k : ℕ) (hk : k ≤ m)
    (v : EuclideanSpace ℝ (Fin (k + 1))) :
    ⟪stdCapEmbed m k hk v, stdNormalDir m k hk⟫_ℝ = v (Fin.last k) := by
  change ⟪stdSliceLin m k hk (euclideanDropLast k v) + v (Fin.last k) • stdNormalDir m k hk,
    stdNormalDir m k hk⟫_ℝ = v (Fin.last k)
  rw [inner_add_left, inner_stdSliceLin_stdNormalDir hk, zero_add, inner_smul_left,
    conj_trivial, real_inner_self_eq_norm_sq, stdNormalDir_norm, one_pow, mul_one]

@[simp]
theorem stdCapEmbed_single_last (m k : ℕ) (hk : k ≤ m) :
    stdCapEmbed m k hk (EuclideanSpace.single (Fin.last k) (1 : ℝ)) = stdNormalDir m k hk := by
  change stdSliceLin m k hk (euclideanDropLast k (EuclideanSpace.single (Fin.last k) (1 : ℝ))) +
    (EuclideanSpace.single (Fin.last k) (1 : ℝ)) (Fin.last k) • stdNormalDir m k hk = _
  have hdrop : euclideanDropLast k (EuclideanSpace.single (Fin.last k) (1 : ℝ)) = 0 := by
    ext i; simp [EuclideanSpace.single]
  rw [hdrop, map_zero, zero_add]
  simp [EuclideanSpace.single]

private lemma stdCapEmbed_sphereSlice {m d : ℕ} (hk : d + 1 ≤ m)
    (η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (θ : ℝ) :
    stdCapEmbed m (d + 1) hk (sphereSlice η θ) =
      Real.cos θ • stdSliceLin m (d + 1) hk η + Real.sin θ • stdNormalDir m (d + 1) hk := by
  change stdSliceLin m (d + 1) hk (euclideanDropLast (d + 1) (sphereSlice η θ)) +
    (sphereSlice η θ : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1)) •
      stdNormalDir m (d + 1) hk = _
  rw [euclideanDropLast_sphereSlice, map_smul, sphereSlice_last]

/-- Canonical isometric sphere embedding `S^k ↪ S^m` (`k ≤ m`) induced by `stdCapEmbed`. -/
def stdCapSphereEmbed (m k : ℕ) (hk : k ≤ m)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  ⟨stdCapEmbed m k hk ω, by
    rw [mem_sphere_zero_iff_norm, (stdCapEmbed m k hk).norm_map]
    exact mem_sphere_zero_iff_norm.mp ω.2⟩

@[simp]
theorem coe_stdCapSphereEmbed (m k : ℕ) (hk : k ≤ m)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    (stdCapSphereEmbed m k hk ω : EuclideanSpace ℝ (Fin (m + 1))) = stdCapEmbed m k hk ω := by
  rfl

theorem inner_stdCapSphereEmbed_stdNormalDir (m k : ℕ) (hk : k ≤ m)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    ⟪(stdCapSphereEmbed m k hk ω : EuclideanSpace ℝ (Fin (m + 1))), stdNormalDir m k hk⟫_ℝ =
      (ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) := by
  rw [coe_stdCapSphereEmbed, inner_stdCapEmbed_stdNormalDir]

@[continuity, fun_prop]
theorem continuous_stdCapSphereEmbed (m k : ℕ) (hk : k ≤ m) :
    Continuous (stdCapSphereEmbed m k hk) :=
  ((stdCapEmbed m k hk).continuous.comp continuous_subtype_val).subtype_mk _

@[fun_prop]
theorem measurable_stdCapSphereEmbed (m k : ℕ) (hk : k ≤ m) :
    Measurable (stdCapSphereEmbed m k hk) :=
  (continuous_stdCapSphereEmbed m k hk).measurable

/-- Equivariance of hyperbolic geodesic polar coordinates at the origin under orthogonal Lorentz
transformations. -/
@[simp]
theorem ofOrthogonal_smul_hypPolarOrigin {m : ℕ}
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (r : ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    LorentzGroup.ofOrthogonal (MeasureTheory.orthToLinearIsometryEquiv Q) • hypPolarOrigin r ω =
      hypPolarOrigin r (orthSphereAct Q ω) := by
  apply WithMetric.ofWithMetric_injective
  rw [LorentzGroup.ofOrthogonal_smul, ofWithMetric_hypPolarOrigin, map_smul,
    ofWithMetric_hypPolarOrigin, coe_orthSphereAct]

/-! ### 2. Spherical-Cap Representation on `Q • stdXiKAt` (Theorem 7.2, Eq. `(7.4)`) -/

private lemma hypTime_smul_stdNormalDir (m k : ℕ) (hk : k ≤ m) (h : ℝ) :
    hypTime (Real.sinh h • stdNormalDir m k hk) = Real.cosh h := by
  rw [hypTime_def, norm_smul, stdNormalDir_norm, mul_one, Real.norm_eq_abs, sq_abs]
  have hid : 1 + Real.sinh h ^ 2 = Real.cosh h ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq h]
  rw [hid, Real.sqrt_sq (Real.cosh_pos h).le]

private lemma hypLift_originFoot_stdXiKAt (m k : ℕ) (hk : k ≤ m) (h : ℝ) :
    hypLift (originFoot (stdXiKAt m k hk h)).ofWithMetric =
      (Real.cosh h, Real.sinh h • stdNormalDir m k hk) := by
  apply Prod.ext
  · rw [hypLift_fst, originFoot_stdXiKAt_ofWithMetric, hypTime_smul_stdNormalDir]
  · rw [hypLift_snd, originFoot_stdXiKAt_ofWithMetric]

private def stdXiKAtLiftCLM {m d : ℕ} (hk : d + 1 ≤ m) (h : ℝ) :
    (ℝ × EuclideanSpace ℝ (Fin (d + 1))) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin (m + 1))) :=
  let p₀ := hypLift (originFoot (stdXiKAt m (d + 1) hk h)).ofWithMetric
  let lin : (ℝ × EuclideanSpace ℝ (Fin (d + 1))) →ₗ[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin (m + 1))) :=
    { toFun := fun a ↦ a.1 • p₀ + ((0 : ℝ), stdSliceLin m (d + 1) hk a.2)
      map_add' := fun a b ↦ by
        apply Prod.ext
        · simp [add_smul]
        · simp [add_smul]; abel
      map_smul' := fun c a ↦ by
        apply Prod.ext <;> simp [smul_smul] }
  { toLinearMap := lin, cont := LinearMap.continuous_of_finiteDimensional lin }

private def stdXiKAtLiftInvCLM {m d : ℕ} (hk : d + 1 ≤ m) (h : ℝ) :
    (ℝ × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin (d + 1))) :=
  let p₀ := hypLift (originFoot (stdXiKAt m (d + 1) hk h)).ofWithMetric
  let lin : (ℝ × EuclideanSpace ℝ (Fin (m + 1))) →ₗ[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin (d + 1))) :=
    { toFun := fun w ↦ (-lorentzForm p₀ w, (splitEquiv m (d + 1) hk w.2).fst)
      map_add' := fun a b ↦ Prod.ext (by simp [map_add]; ring)
        (by change (splitEquiv m (d + 1) hk (a.2 + b.2)).fst = _; rw [map_add]; rfl)
      map_smul' := fun c a ↦ Prod.ext (by simp [map_smul]; ring)
        (by change (splitEquiv m (d + 1) hk (c • a.2)).fst = _; rw [map_smul]; rfl) }
  { toLinearMap := lin, cont := LinearMap.continuous_of_finiteDimensional lin }

private lemma stdXiKAtLiftCLM_lorentzForm {m d : ℕ} (hk : d + 1 ≤ m) (h : ℝ)
    (a b : ℝ × EuclideanSpace ℝ (Fin (d + 1))) :
    lorentzForm (stdXiKAtLiftCLM hk h a) (stdXiKAtLiftCLM hk h b) = lorentzForm a b := by
  let p₀ := hypLift (originFoot (stdXiKAt m (d + 1) hk h)).ofWithMetric
  have horth : ∀ v : EuclideanSpace ℝ (Fin (d + 1)),
      ⟪(originFoot (stdXiKAt m (d + 1) hk h)).ofWithMetric,
        stdSliceLin m (d + 1) hk v⟫_ℝ = 0 := fun v ↦ by
    rw [originFoot_stdXiKAt_ofWithMetric, inner_smul_left, conj_trivial,
      real_inner_comm, inner_stdSliceLin_stdNormalDir hk, mul_zero]
  change lorentzForm (a.1 • p₀ + ((0 : ℝ), stdSliceLin m (d + 1) hk a.2))
    (b.1 • p₀ + ((0 : ℝ), stdSliceLin m (d + 1) hk b.2)) = _
  rw [lorentzForm_apply, lorentzForm_apply]
  dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, p₀]
  rw [hypLift_fst, hypLift_snd, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
  have ho1 : ⟪(originFoot (stdXiKAt m (d + 1) hk h)).ofWithMetric,
      stdSliceLin m (d + 1) hk b.2⟫_ℝ = 0 := horth b.2
  have ho2 : ⟪stdSliceLin m (d + 1) hk a.2,
      (originFoot (stdXiKAt m (d + 1) hk h)).ofWithMetric⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact horth a.2
  rw [ho1, ho2, real_inner_self_eq_norm_sq, inner_stdSliceLin hk]
  have htsq := hypTime_sq (originFoot (stdXiKAt m (d + 1) hk h)).ofWithMetric
  linear_combination -a.1 * b.1 * htsq

private lemma stdXiKAtIsoParam_exists {m d : ℕ} (hk : d + 1 ≤ m) (h : ℝ) :
    ∃ φ : HypSpace d ≃ₜ {x : HypSpace m // x ∈ xiKSet (stdXiKAt m (d + 1) hk h)},
      (∀ x y : HypSpace d, hypDist (φ x).1 (φ y).1 = hypDist x y) ∧
      (φ (hypOrigin d)).1 = originFoot (stdXiKAt m (d + 1) hk h) ∧
      ∀ x : HypSpace d, (φ x).1.ofWithMetric =
        stdSliceLin m (d + 1) hk x.ofWithMetric +
          (hypTime x.ofWithMetric * Real.sinh h) • stdNormalDir m (d + 1) hk := by
  set ξ := stdXiKAt m (d + 1) hk h
  let p₀ := hypLift (originFoot ξ).ofWithMetric
  let L := stdXiKAtLiftCLM hk h
  let L_inv := stdXiKAtLiftInvCLM hk h
  have hL_mem : ∀ x : HypSpace d,
      L (hypLift x.ofWithMetric) ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (m + 1))) :=
    fun x ↦ by
      rw [mem_hyperboloid]
      have hsq : lorentzForm (L (hypLift x.ofWithMetric)) (L (hypLift x.ofWithMetric)) = -1 := by
        rw [stdXiKAtLiftCLM_lorentzForm, lorentzForm_hypLift_self]
      have hmink : minkowskiNormSq (L (hypLift x.ofWithMetric)) = 1 := by
        linarith [lorentzForm_self (L (hypLift x.ofWithMetric))]
      have hpos : 0 < (L (hypLift x.ofWithMetric)).1 := by
        change 0 < (hypLift x.ofWithMetric).1 * p₀.1 + 0
        rw [add_zero, hypLift_fst, hypLift_fst]
        exact mul_pos (hypTime_pos _) (hypTime_pos _)
      exact ⟨hpos, hmink⟩
  have hL_xi : ∀ x : HypSpace d, L (hypLift x.ofWithMetric) ∈ ξ.1 := fun x ↦ by
    change (hypLift x.ofWithMetric).1 • p₀ +
      ((0 : ℝ), stdSliceLin m (d + 1) hk (hypLift x.ofWithMetric).2) ∈ ξ.1
    refine ξ.1.add_mem (ξ.1.smul_mem _ (mem_xiKSet_iff.mp (originFoot_mem_xiKSet ξ))) ?_
    rw [← mem_xiKSlice_iff, xiKSlice_stdXiKAt]
    exact stdSliceLin_mem hk _
  have hL_Linv : ∀ w ∈ ξ.1, L (L_inv w) = w := fun w hw ↦ by
    rw [xiK_eq_span_originFoot_sup_slice] at hw
    obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ := Submodule.mem_sup.mp hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
    obtain ⟨z, hz, rfl⟩ := hw₂
    dsimp only [LinearMap.inr_apply] at hsum
    change a • p₀ + ((0 : ℝ), z) = w at hsum
    subst hsum
    have hz_std : z ∈ stdSubspace m (d + 1) hk := by
      rwa [xiKSlice_stdXiKAt] at hz
    have hzp : lorentzForm p₀ ((0 : ℝ), z) = 0 := by
      rw [lorentzForm_apply, hypLift_fst, hypLift_snd, mul_zero, sub_zero]
      exact (Submodule.mem_orthogonal' (xiKSlice ξ) _).mp
        (originFoot_ofWithMetric_mem_slice_orth ξ) z hz
    have h1 : -lorentzForm p₀ (a • p₀ + ((0 : ℝ), z)) = a := by
      have hp0_sq : lorentzForm p₀ p₀ = -1 := lorentzForm_hypLift_self _
      rw [map_add, map_smul, smul_eq_mul, hp0_sq, hzp]; ring
    have hp0_fst : (splitEquiv m (d + 1) hk p₀.2).fst = 0 := by
      dsimp only [p₀]
      rw [hypLift_snd, originFoot_stdXiKAt_ofWithMetric, splitEquiv_fst_eq_zero_iff hk]
      exact (stdSubspace m (d + 1) hk)ᗮ.smul_mem _ (stdNormalDir_mem_orth m (d + 1) hk)
    have hz_snd : (splitEquiv m (d + 1) hk z).snd = 0 :=
      (splitEquiv_snd_eq_zero_iff hk z).mpr hz_std
    have h2 : stdSliceLin m (d + 1) hk ((splitEquiv m (d + 1) hk (a • p₀.2 + z)).fst) = z := by
      have hfst_add : (splitEquiv m (d + 1) hk (a • p₀.2 + z)).fst =
          (splitEquiv m (d + 1) hk z).fst := by
        rw [map_add, map_smul]
        change a • (splitEquiv m (d + 1) hk p₀.2).fst + (splitEquiv m (d + 1) hk z).fst = _
        rw [hp0_fst, smul_zero, zero_add]
      rw [hfst_add, stdSliceLin_apply]
      have hpair : WithLp.toLp 2 ((splitEquiv m (d + 1) hk z).fst,
          (0 : EuclideanSpace ℝ (Fin (m + 1 - (d + 1))))) = splitEquiv m (d + 1) hk z := by
        apply WithLp.ofLp_injective 2
        exact Prod.ext rfl hz_snd.symm
      rw [hpair, (splitEquiv m (d + 1) hk).symm_apply_apply]
    change (-lorentzForm p₀ (a • p₀ + ((0 : ℝ), z))) • p₀ +
      ((0 : ℝ), stdSliceLin m (d + 1) hk
        ((splitEquiv m (d + 1) hk (a • p₀ + ((0 : ℝ), z)).2).fst)) = _
    rw [h1]; dsimp only [Prod.snd_add, Prod.smul_snd]; rw [h2]
  have hy_mem : ∀ y : {x : HypSpace m // x ∈ xiKSet ξ},
      L_inv (hypLift y.1.ofWithMetric) ∈
        TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (d + 1))) := fun y ↦ by
    have hd := hL_Linv _ (mem_xiKSet_iff.mp y.2)
    have hsq : lorentzForm (L_inv (hypLift y.1.ofWithMetric))
        (L_inv (hypLift y.1.ofWithMetric)) = -1 := by
      rw [← stdXiKAtLiftCLM_lorentzForm hk h, hd, lorentzForm_hypLift_self]
    have hmink : minkowskiNormSq (L_inv (hypLift y.1.ofWithMetric)) = 1 := by
      linarith [lorentzForm_self (L_inv (hypLift y.1.ofWithMetric))]
    have hpos : 0 < (L_inv (hypLift y.1.ofWithMetric)).1 := by
      change 0 < -lorentzForm p₀ (hypLift y.1.ofWithMetric)
      have hcs := TauCeti.Hyperboloid.lorentzForm_le_neg_one
        (hypSpaceToHyperboloid m (originFoot ξ)) (hypSpaceToHyperboloid m y.1)
      rw [coe_hypSpaceToHyperboloid_apply, coe_hypSpaceToHyperboloid_apply] at hcs
      linarith
    exact mem_hyperboloid.mpr ⟨hpos, hmink⟩
  let φ : HypSpace d ≃ₜ {x : HypSpace m // x ∈ xiKSet ξ} :=
    { toFun := fun x ↦ ⟨(hypSpaceToHyperboloid m).symm ⟨L (hypLift x.ofWithMetric), hL_mem x⟩, by
        rw [mem_xiKSet_iff, ← coe_hypSpaceToHyperboloid_apply,
          (hypSpaceToHyperboloid m).apply_symm_apply]
        exact hL_xi x⟩
      invFun := fun y ↦ (hypSpaceToHyperboloid d).symm
        ⟨L_inv (hypLift y.1.ofWithMetric), hy_mem y⟩
      left_inv := fun x ↦ by
        apply (hypSpaceToHyperboloid d).injective; apply Subtype.ext
        dsimp only
        rw [(hypSpaceToHyperboloid d).apply_symm_apply]
        dsimp only
        have hsymm : hypLift ((hypSpaceToHyperboloid m).symm
            ⟨L (hypLift x.ofWithMetric), hL_mem x⟩).ofWithMetric = L (hypLift x.ofWithMetric) := by
          rw [← coe_hypSpaceToHyperboloid_apply, (hypSpaceToHyperboloid m).apply_symm_apply]
        rw [coe_hypSpaceToHyperboloid_apply, hsymm]
        apply Prod.ext
        · have hlor := stdXiKAtLiftCLM_lorentzForm hk h (1, 0) (hypLift x.ofWithMetric)
          have h10 : L (1, 0) = p₀ := by
            change (1 : ℝ) • p₀ + ((0 : ℝ), stdSliceLin m (d + 1) hk 0) = p₀
            simp
          rw [h10] at hlor
          change -lorentzForm p₀ (L (hypLift x.ofWithMetric)) = _
          rw [hlor, lorentzForm_apply, hypLift_fst, hypLift_snd, one_mul, inner_zero_left,
            zero_sub, neg_neg]
        · change (splitEquiv m (d + 1) hk
            ((hypLift x.ofWithMetric).1 • p₀.2 +
              stdSliceLin m (d + 1) hk (hypLift x.ofWithMetric).2)).fst = _
          have hp0_fst : (splitEquiv m (d + 1) hk p₀.2).fst = 0 := by
            dsimp only [p₀]
            rw [hypLift_snd, originFoot_stdXiKAt_ofWithMetric, splitEquiv_fst_eq_zero_iff hk]
            exact (stdSubspace m (d + 1) hk)ᗮ.smul_mem _ (stdNormalDir_mem_orth m (d + 1) hk)
          rw [map_add, map_smul]
          change (hypLift x.ofWithMetric).1 • (splitEquiv m (d + 1) hk p₀.2).fst +
            (splitEquiv m (d + 1) hk (stdSliceLin m (d + 1) hk (hypLift x.ofWithMetric).2)).fst = _
          rw [hp0_fst, smul_zero, zero_add, stdSliceLin_apply,
            (splitEquiv m (d + 1) hk).apply_symm_apply]
          rfl
      right_inv := fun y ↦ by
        apply Subtype.ext; apply (hypSpaceToHyperboloid m).injective; apply Subtype.ext
        dsimp only
        rw [(hypSpaceToHyperboloid m).apply_symm_apply]
        dsimp only
        have hsymm : hypLift ((hypSpaceToHyperboloid d).symm
            ⟨L_inv (hypLift y.1.ofWithMetric), hy_mem y⟩).ofWithMetric =
            L_inv (hypLift y.1.ofWithMetric) := by
          rw [← coe_hypSpaceToHyperboloid_apply, (hypSpaceToHyperboloid d).apply_symm_apply]
        rw [coe_hypSpaceToHyperboloid_apply, hsymm]
        exact hL_Linv _ (mem_xiKSet_iff.mp y.2)
      continuous_toFun := by
        refine Continuous.subtype_mk ((hypSpaceToHyperboloid m).symm.continuous.comp
          (Continuous.subtype_mk (L.continuous.comp ?_) _)) _
        have heq : (fun x : HypSpace d ↦ hypLift x.ofWithMetric) =
            fun x ↦ (hypTime x.ofWithMetric, x.ofWithMetric) :=
          funext fun _ ↦ Prod.ext (hypLift_fst _) (hypLift_snd _)
        rw [heq]
        exact (contDiff_hypTime.continuous.comp WithMetric.continuous_ofWithMetric).prodMk
          WithMetric.continuous_ofWithMetric
      continuous_invFun := by
        refine (hypSpaceToHyperboloid d).symm.continuous.comp
          (Continuous.subtype_mk (L_inv.continuous.comp ?_) _)
        have heq : (fun y : {x : HypSpace m // x ∈ xiKSet ξ} ↦ hypLift y.1.ofWithMetric) =
            fun y ↦ (hypTime y.1.ofWithMetric, y.1.ofWithMetric) :=
          funext fun _ ↦ Prod.ext (hypLift_fst _) (hypLift_snd _)
        rw [heq]
        exact (contDiff_hypTime.continuous.comp
          (WithMetric.continuous_ofWithMetric.comp continuous_subtype_val)).prodMk
          (WithMetric.continuous_ofWithMetric.comp continuous_subtype_val) }
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro x y
    refine Real.cosh_injOn (hypDist_nonneg _ _) (hypDist_nonneg _ _) ?_
    rw [cosh_hypDist, cosh_hypDist, ← coe_hypSpaceToHyperboloid_apply,
      ← coe_hypSpaceToHyperboloid_apply]
    change -lorentzForm
      ((hypSpaceToHyperboloid m ((hypSpaceToHyperboloid m).symm _)).1)
      ((hypSpaceToHyperboloid m ((hypSpaceToHyperboloid m).symm _)).1) = _
    rw [(hypSpaceToHyperboloid m).apply_symm_apply, (hypSpaceToHyperboloid m).apply_symm_apply,
      stdXiKAtLiftCLM_lorentzForm]
  · apply (hypSpaceToHyperboloid m).injective; apply Subtype.ext
    change (hypSpaceToHyperboloid m ((hypSpaceToHyperboloid m).symm _)).1 = _
    rw [(hypSpaceToHyperboloid m).apply_symm_apply, coe_hypSpaceToHyperboloid_apply]
    dsimp only
    rw [ofWithMetric_hypOrigin, hypLift_zero]
    change (1 : ℝ) • p₀ + ((0 : ℝ), stdSliceLin m (d + 1) hk 0) = p₀
    simp
  · intro x
    change ((hypSpaceToHyperboloid m).symm ⟨L (hypLift x.ofWithMetric), hL_mem x⟩).ofWithMetric = _
    rw [hypSpaceToHyperboloid_symm_apply, WithMetric.ofWithMetric_toWithMetric]
    dsimp only
    change ((hypLift x.ofWithMetric).1 • p₀ +
      ((0 : ℝ), stdSliceLin m (d + 1) hk (hypLift x.ofWithMetric).2)).2 = _
    dsimp only [Prod.snd_add, Prod.smul_snd, p₀]
    rw [hypLift_fst, hypLift_snd, hypLift_snd, originFoot_stdXiKAt_ofWithMetric, smul_smul,
      add_comm (_ • stdNormalDir m (d + 1) hk)]

private def capHypRad (h s : ℝ) : ℝ :=
  Real.sqrt ((Real.cosh h * Real.cosh s) ^ 2 - 1)

private def capAngle (h s : ℝ) : ℝ :=
  Real.arctan (Real.sinh h * (Real.cosh s / Real.sinh s))

private lemma capHypRad_sq_sub {h s : ℝ} (hh : 0 < h) (hs : 0 < s) :
    0 < (Real.cosh h * Real.cosh s) ^ 2 - 1 := by
  have hc1 : 1 < Real.cosh h := Real.one_lt_cosh.mpr hh.ne'
  have hc2 : 1 < Real.cosh s := Real.one_lt_cosh.mpr hs.ne'
  have hp : 0 < (Real.cosh h - 1) * (Real.cosh s - 1) := mul_pos (by linarith) (by linarith)
  have hm : 1 < Real.cosh h * Real.cosh s := by linarith
  nlinarith

private lemma capHypRad_pos {h s : ℝ} (hh : 0 < h) (hs : 0 < s) :
    0 < capHypRad h s :=
  Real.sqrt_pos.mpr (capHypRad_sq_sub hh hs)

private lemma capHypRad_sq {h s : ℝ} (hh : 0 < h) (hs : 0 < s) :
    capHypRad h s ^ 2 = (Real.cosh h * Real.cosh s) ^ 2 - 1 :=
  Real.sq_sqrt (capHypRad_sq_sub hh hs).le

private lemma capHypRad_sq_eq_add {h s : ℝ} (hh : 0 < h) (hs : 0 < s) :
    capHypRad h s ^ 2 = Real.sinh s ^ 2 + (Real.sinh h * Real.cosh s) ^ 2 := by
  rw [capHypRad_sq hh hs]
  have h1 := Real.cosh_sq_sub_sinh_sq h
  have h2 := Real.cosh_sq_sub_sinh_sq s
  linear_combination Real.cosh s ^ 2 * h1 + h2

private lemma cos_capAngle {h s : ℝ} (hh : 0 < h) (hs : 0 < s) :
    Real.cos (capAngle h s) = Real.sinh s / capHypRad h s := by
  have hsh : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
  have hrad : 0 < capHypRad h s := capHypRad_pos hh hs
  have hsq : 1 + (Real.sinh h * (Real.cosh s / Real.sinh s)) ^ 2 =
      (capHypRad h s / Real.sinh s) ^ 2 := by
    rw [div_pow, capHypRad_sq_eq_add hh hs]
    field_simp [hsh.ne']
  rw [capAngle, Real.cos_arctan, hsq, Real.sqrt_sq (div_pos hrad hsh).le]
  field_simp [hsh.ne', hrad.ne']

private lemma sin_capAngle {h s : ℝ} (hh : 0 < h) (hs : 0 < s) :
    Real.sin (capAngle h s) = Real.sinh h * Real.cosh s / capHypRad h s := by
  have hsh : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
  have hrad : 0 < capHypRad h s := capHypRad_pos hh hs
  have hsq : 1 + (Real.sinh h * (Real.cosh s / Real.sinh s)) ^ 2 =
      (capHypRad h s / Real.sinh s) ^ 2 := by
    rw [div_pow, capHypRad_sq_eq_add hh hs]
    field_simp [hsh.ne']
  rw [capAngle, Real.sin_arctan, hsq, Real.sqrt_sq (div_pos hrad hsh).le]
  field_simp [hsh.ne', hrad.ne']

private lemma hasDerivAt_capAngle {h s : ℝ} (hh : 0 < h) (hs : 0 < s) :
    HasDerivAt (capAngle h) (-Real.sinh h / capHypRad h s ^ 2) s := by
  have hsh : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
  have hrad : 0 < capHypRad h s := capHypRad_pos hh hs
  have hquot : HasDerivAt (fun t ↦ Real.cosh t / Real.sinh t) (-1 / Real.sinh s ^ 2) s := by
    have hd := (Real.hasDerivAt_cosh s).div (Real.hasDerivAt_sinh s) hsh.ne'
    have hnum : Real.sinh s * Real.sinh s - Real.cosh s * Real.cosh s = -1 := by
      linarith [Real.cosh_sq_sub_sinh_sq s]
    rwa [hnum] at hd
  have hmul : HasDerivAt (fun t ↦ Real.sinh h * (Real.cosh t / Real.sinh t))
      (Real.sinh h * (-1 / Real.sinh s ^ 2)) s :=
    hquot.const_mul (Real.sinh h)
  have harc := hmul.arctan
  have hval : 1 / (1 + (Real.sinh h * (Real.cosh s / Real.sinh s)) ^ 2) *
      (Real.sinh h * (-1 / Real.sinh s ^ 2)) = -Real.sinh h / capHypRad h s ^ 2 := by
    have hsq : 1 + (Real.sinh h * (Real.cosh s / Real.sinh s)) ^ 2 =
        capHypRad h s ^ 2 / Real.sinh s ^ 2 := by
      rw [capHypRad_sq_eq_add hh hs]; field_simp [hsh.ne']
    rw [hsq]
    field_simp [hsh.ne', hrad.ne']
  rwa [hval] at harc

private lemma injOn_capAngle {h : ℝ} (hh : 0 < h) : InjOn (capAngle h) (Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ heq
  have hsh : Real.sinh h ≠ 0 := (Real.sinh_pos_iff.mpr hh).ne'
  have htan := congrArg Real.tan heq
  rw [capAngle, capAngle, Real.tan_arctan, Real.tan_arctan] at htan
  have hdiv : Real.cosh s₁ / Real.sinh s₁ = Real.cosh s₂ / Real.sinh s₂ :=
    mul_left_cancel₀ hsh htan
  have htanh : Real.tanh s₁ = Real.tanh s₂ := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
    have hinv := congrArg Inv.inv hdiv
    simpa [inv_div] using hinv
  have key := congrArg Real.artanh htanh
  rwa [Real.artanh_tanh, Real.artanh_tanh] at key

private lemma arcsin_tanh_eq_arctan_sinh (h : ℝ) :
    Real.arcsin (Real.tanh h) = Real.arctan (Real.sinh h) := by
  have hsin : Real.sin (Real.arctan (Real.sinh h)) = Real.tanh h := by
    rw [Real.sin_arctan]
    have hsq : 1 + Real.sinh h ^ 2 = Real.cosh h ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq h]
    rw [hsq, Real.sqrt_sq (Real.cosh_pos h).le, Real.tanh_eq_sinh_div_cosh]
  rw [← hsin]
  exact Real.arcsin_sin
    (le_of_lt (Real.neg_pi_div_two_lt_arctan _))
    (le_of_lt (Real.arctan_lt_pi_div_two _))

private lemma image_capAngle_Ioi {h : ℝ} (hh : 0 < h) :
    capAngle h '' Ioi (0 : ℝ) = Ioo (Real.arcsin (Real.tanh h)) (Real.pi / 2) := by
  rw [arcsin_tanh_eq_arctan_sinh]
  have hsh : 0 < Real.sinh h := Real.sinh_pos_iff.mpr hh
  ext θ
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨Real.arctan_strictMono ?_, Real.arctan_lt_pi_div_two _⟩
    have hsh_s : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
    have hgt : Real.sinh s < Real.cosh s := by
      have hcs := Real.cosh_sq_sub_sinh_sq s
      have hpos : 0 < Real.cosh s + Real.sinh s := by linarith [Real.cosh_pos s]
      nlinarith
    have hq : 1 < Real.cosh s / Real.sinh s := (one_lt_div hsh_s).mpr hgt
    nlinarith
  · rintro ⟨hθ1, hθ2⟩
    have htan_gt : Real.sinh h < Real.tan θ := by
      have hmono := Real.strictMonoOn_tan
        ⟨by linarith [Real.neg_pi_div_two_lt_arctan (Real.sinh h)],
          Real.arctan_lt_pi_div_two _⟩
        ⟨by linarith [Real.neg_pi_div_two_lt_arctan (Real.sinh h)], hθ2⟩ hθ1
      rwa [Real.tan_arctan] at hmono
    have htan_pos : 0 < Real.tan θ := lt_trans hsh htan_gt
    let z := Real.sinh h / Real.tan θ
    have hz0 : 0 < z := div_pos hsh htan_pos
    have hz1 : z < 1 := (div_lt_one htan_pos).mpr htan_gt
    let s := Real.artanh z
    have htanh_s : Real.tanh s = z := Real.tanh_artanh ⟨by linarith, hz1⟩
    have hs_pos : 0 < s := Real.artanh_pos ⟨hz0, hz1⟩
    refine ⟨s, hs_pos, ?_⟩
    rw [capAngle]
    have hratio : Real.cosh s / Real.sinh s = Real.tan θ / Real.sinh h := by
      have h1 : Real.sinh s / Real.cosh s = Real.sinh h / Real.tan θ := by
        rwa [← Real.tanh_eq_sinh_div_cosh]
      have hinv := congrArg Inv.inv h1
      simpa [inv_div] using hinv
    rw [hratio, mul_div_cancel₀ _ hsh.ne']
    exact Real.arctan_tan (by linarith [Real.neg_pi_div_two_lt_arctan (Real.sinh h)]) hθ2

private lemma artanh_tanh_div_sin_capAngle_sinh {h s : ℝ} (hh : 0 < h) (hs : 0 < s) :
    Real.sinh (Real.artanh (Real.tanh h / Real.sin (capAngle h s))) = capHypRad h s := by
  set C := Real.cosh h * Real.cosh s
  set S := capHypRad h s
  have hC1 : 1 < C := by
    have hc1 : 1 < Real.cosh h := Real.one_lt_cosh.mpr hh.ne'
    have hc2 : 1 < Real.cosh s := Real.one_lt_cosh.mpr hs.ne'
    have hp : 0 < (Real.cosh h - 1) * (Real.cosh s - 1) := mul_pos (by linarith) (by linarith)
    dsimp only [C]; linarith
  have hC_pos : 0 < C := by linarith
  have hS_pos : 0 < S := capHypRad_pos hh hs
  have hS_sq : S ^ 2 = C ^ 2 - 1 := capHypRad_sq hh hs
  have hsh : Real.sinh h ≠ 0 := (Real.sinh_pos_iff.mpr hh).ne'
  have hch : Real.cosh h ≠ 0 := (Real.cosh_pos h).ne'
  have hcs : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  have hquot : Real.tanh h / Real.sin (capAngle h s) = S / C := by
    rw [Real.tanh_eq_sinh_div_cosh, sin_capAngle hh hs]
    dsimp only [C, S]
    field_simp [hsh, hch, hcs, hS_pos.ne']
  rw [hquot]
  have hz_lt1 : S / C < 1 := by
    rw [div_lt_one hC_pos]
    have : S ^ 2 < C ^ 2 := by linarith
    nlinarith
  have hz_mem : S / C ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [div_pos hS_pos hC_pos], hz_lt1⟩
  set t := Real.artanh (S / C)
  have htanh : Real.tanh t = S / C := Real.tanh_artanh hz_mem
  have hct_pos : 0 < Real.cosh t := Real.cosh_pos t
  have hrel : Real.sinh t * C = S * Real.cosh t := by
    rw [Real.tanh_eq_sinh_div_cosh] at htanh
    exact (div_eq_div_iff hct_pos.ne' hC_pos.ne').mp htanh
  have hsq_t := Real.cosh_sq_sub_sinh_sq t
  have hct_sq : Real.cosh t ^ 2 = C ^ 2 := by
    have hmul : (Real.cosh t ^ 2 - Real.sinh t ^ 2) * C ^ 2 = C ^ 2 := by rw [hsq_t, one_mul]
    have hsub : (Real.sinh t * C) ^ 2 = S ^ 2 * Real.cosh t ^ 2 := by
      rw [hrel]; ring
    nlinarith
  have hct_eq : Real.cosh t = C := by nlinarith
  rw [hct_eq] at hrel
  exact mul_right_cancel₀ hC_pos.ne' hrel

private lemma kernel_mul_jacobian_at_capAngle (d : ℕ) (α : ℝ) {h s : ℝ}
    (hh : 0 < h) (hs : 0 < s) :
    (|(-Real.sinh h / capHypRad h s ^ 2)| * Real.cos (capAngle h s) ^ d) *
      ((((Real.tanh h)⁻¹ ^ 2 * Real.sin (capAngle h s) ^ 2 - 1) ^ (-((α + 1) / 2)) *
        (1 - Real.sin (capAngle h s) ^ 2) ^ ((α - ((d + 1 : ℕ) : ℝ)) / 2)) /
        Real.sinh h) =
      Real.sinh s ^ (α - 1) := by
  set S := capHypRad h s
  have hS_pos : 0 < S := capHypRad_pos hh hs
  have hsh_h : 0 < Real.sinh h := Real.sinh_pos_iff.mpr hh
  have hsh_s : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
  have hS_sq : S ^ 2 = (Real.cosh h * Real.cosh s) ^ 2 - 1 := capHypRad_sq hh hs
  have habs : |(-Real.sinh h / S ^ 2)| = Real.sinh h / S ^ 2 := by
    rw [neg_div, abs_neg, abs_of_pos (div_pos hsh_h (sq_pos_of_pos hS_pos))]
  have hterm1 : (Real.tanh h)⁻¹ ^ 2 * Real.sin (capAngle h s) ^ 2 - 1 = (S ^ 2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh, inv_div, sin_capAngle hh hs, ← show S = capHypRad h s from rfl]
    field_simp [hsh_h.ne', hS_pos.ne']
    linarith
  have hpow1 : ((S ^ 2)⁻¹) ^ (-((α + 1) / 2)) = S ^ (α + 1) := by
    rw [← Real.rpow_natCast S 2, ← Real.rpow_neg hS_pos.le, ← Real.rpow_mul hS_pos.le]
    congr 1; push_cast; ring
  have hterm2 : 1 - Real.sin (capAngle h s) ^ 2 = (Real.sinh s / S) ^ 2 := by
    have hcos : Real.cos (capAngle h s) = Real.sinh s / S := cos_capAngle hh hs
    rw [← hcos]
    linarith [Real.sin_sq_add_cos_sq (capAngle h s)]
  have hq_pos : 0 < Real.sinh s / S := div_pos hsh_s hS_pos
  have hpow2 : ((Real.sinh s / S) ^ 2) ^ ((α - ((d + 1 : ℕ) : ℝ)) / 2) =
      (Real.sinh s / S) ^ (α - ((d + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_pos.le]
    congr 1; push_cast; ring
  rw [habs, cos_capAngle hh hs, ← show S = capHypRad h s from rfl, hterm1, hpow1, hterm2, hpow2,
    Real.div_rpow hsh_s.le hS_pos.le, div_pow]
  have hs_comb : Real.sinh s ^ d * Real.sinh s ^ (α - ((d + 1 : ℕ) : ℝ)) =
      Real.sinh s ^ (α - 1) := by
    rw [← Real.rpow_natCast (Real.sinh s) d, ← Real.rpow_add hsh_s]
    congr 1; push_cast; ring
  have hS_comb : S ^ (α + 1) / (S ^ 2 * S ^ d * S ^ (α - ((d + 1 : ℕ) : ℝ))) = 1 := by
    rw [← Real.rpow_natCast S 2, ← Real.rpow_natCast S d, ← Real.rpow_add hS_pos,
      ← Real.rpow_add hS_pos]
    have hexp : ((2 : ℕ) : ℝ) + (d : ℝ) + (α - ((d + 1 : ℕ) : ℝ)) = α + 1 := by
      push_cast; ring
    rw [hexp]
    exact div_self (Real.rpow_pos_of_pos hS_pos _).ne'
  calc (Real.sinh h / S ^ 2 * (Real.sinh s ^ d / S ^ d)) *
        (S ^ (α + 1) * (Real.sinh s ^ (α - ((d + 1 : ℕ) : ℝ)) /
          S ^ (α - ((d + 1 : ℕ) : ℝ))) / Real.sinh h)
      = (Real.sinh s ^ d * Real.sinh s ^ (α - ((d + 1 : ℕ) : ℝ))) *
          (S ^ (α + 1) / (S ^ 2 * S ^ d * S ^ (α - ((d + 1 : ℕ) : ℝ)))) *
          (Real.sinh h / Real.sinh h) := by ring
    _ = Real.sinh s ^ (α - 1) := by rw [hs_comb, hS_comb, div_self hsh_h.ne', mul_one, mul_one]

private lemma capKernel_nonneg {k : ℕ} (α : ℝ) {h c : ℝ} (hh : 0 < h)
    (hc1 : Real.tanh h < c) (hc2 : c ^ 2 ≤ 1) :
    0 ≤ (((Real.tanh h)⁻¹ ^ 2 * c ^ 2 - 1) ^ (-((α + 1) / 2)) *
      (1 - c ^ 2) ^ ((α - (k : ℝ)) / 2)) / Real.sinh h := by
  have hth_pos : 0 < Real.tanh h := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hh) (Real.cosh_pos h)
  have hgt1 : 1 < (Real.tanh h)⁻¹ * c := by
    rw [inv_mul_eq_div, one_lt_div hth_pos]; exact hc1
  have hpos1 : 0 ≤ (Real.tanh h)⁻¹ ^ 2 * c ^ 2 - 1 := by
    have : 1 < ((Real.tanh h)⁻¹ * c) ^ 2 := by nlinarith
    linarith [mul_pow (Real.tanh h)⁻¹ c 2]
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg hpos1 _)
    (Real.rpow_nonneg (by linarith) _)) (Real.sinh_pos_iff.mpr hh).le

private lemma measurable_artanh : Measurable Real.artanh := by
  change Measurable (fun x : ℝ ↦ Real.log (Real.sqrt ((1 + x) / (1 - x))))
  exact Real.measurable_log.comp
    (Real.continuous_sqrt.measurable.comp
      ((measurable_const.add measurable_id).div (measurable_const.sub measurable_id)))

private lemma measurable_stdCapPoint {m k : ℕ} (hk : k ≤ m)
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (h : ℝ) :
    Measurable (fun ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
      hypPolarOrigin
        (Real.artanh (Real.tanh h / (ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)))
        (orthSphereAct Q (stdCapSphereEmbed m k hk ω))) := by
  have hc_last : Continuous (fun ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
      (ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) :=
    (EuclideanSpace.proj (Fin.last k)).continuous.comp continuous_subtype_val
  have hm_r : Measurable (fun ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
      Real.artanh (Real.tanh h / (ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k))) :=
    measurable_artanh.comp (measurable_const.div hc_last.measurable)
  have hc_dir : Continuous (fun ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
      orthSphereAct Q (stdCapSphereEmbed m k hk ω)) :=
    ((continuous_orthSphereAct (m + 1)).comp (continuous_const.prodMk continuous_id)).comp
      (continuous_stdCapSphereEmbed m k hk)
  have hm_pol : Measurable (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
      hypPolarOrigin p.1 p.2) := by
    simpa only [hypPolarAt_hypOrigin] using
      (contMDiff_hypPolarAt (hypOrigin m)).continuous.measurable
  exact hm_pol.comp (hm_r.prodMk hc_dir.measurable)

private lemma measurable_stdCapKernel {k : ℕ} (α h : ℝ) :
    Measurable (fun ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
      ((((Real.tanh h)⁻¹ ^ 2 * ((ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) ^ 2 - 1) ^
        (-((α + 1) / 2)) *
        (1 - ((ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) ^ 2) ^
          ((α - (k : ℝ)) / 2)) / Real.sinh h)) := by
  have hm_c : Measurable (fun ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
      (ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) :=
    ((EuclideanSpace.proj (Fin.last k)).continuous.comp continuous_subtype_val).measurable
  exact ((((measurable_const.mul (hm_c.pow_const 2)).sub measurable_const).pow_const _).mul
    ((measurable_const.sub (hm_c.pow_const 2)).pow_const _)).div measurable_const

private lemma measurableSet_stdCapSet (k : ℕ) (h : ℝ) :
    MeasurableSet {ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 |
      Real.tanh h < (ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)} :=
  (isOpen_lt continuous_const
    ((EuclideanSpace.proj (Fin.last k)).continuous.comp continuous_subtype_val)).measurableSet

/-- Extended nonnegative spherical-cap representation of `R_α F` on any standard `O(m + 1)`-orbit
plane `orthActXiK Q (stdXiKAt m k hk h)` at distance `h > 0` from the hyperbolic origin. -/
theorem eWeightedKPlaneTransform_orthAct_stdXiKAt_eq_cap {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    (α : ℝ) {F : HypSpace m → ℝ≥0∞} (hF : Measurable F)
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) {h : ℝ} (hh : 0 < h) :
    eWeightedKPlaneTransform hk1 α F (orthActXiK Q (stdXiKAt m k hk h)) =
      ∫⁻ ω in {ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 |
          Real.tanh h < (ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)},
        F (hypPolarOrigin
            (Real.artanh (Real.tanh h / (ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)))
            (orthSphereAct Q (stdCapSphereEmbed m k hk ω))) *
          ENNReal.ofReal
            ((((Real.tanh h)⁻¹ ^ 2 *
                ((ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) ^ 2 - 1) ^
              (-((α + 1) / 2)) *
              (1 - ((ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) ^ 2) ^
                ((α - (k : ℝ)) / 2)) / Real.sinh h)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
  let KQ := LorentzGroup.ofOrthogonal (MeasureTheory.orthToLinearIsometryEquiv Q)
  let FQ : HypSpace m → ℝ≥0∞ := fun x ↦ F (KQ • x)
  have hFQ : Measurable FQ := by
    have hsm : Continuous (fun x : HypSpace m ↦ KQ • x) := by
      have heq : (fun x : HypSpace m ↦ KQ • x) = ⇑KQ.toIsom :=
        funext fun x ↦ (LorentzGroup.toIsom_apply KQ x).symm
      rw [heq]; exact KQ.toIsom.continuous
    exact hF.comp hsm.measurable
  rw [eWeightedKPlaneTransform_orthActXiK_comp]
  obtain ⟨φ_iso, hφ_dist, hφ_orig, hφ_coord⟩ := stdXiKAtIsoParam_exists hk h
  have hm_φ : Measurable (fun y : HypSpace d ↦ (φ_iso y).1) :=
    (continuous_subtype_val.comp φ_iso.continuous).measurable
  let F_int : HypSpace m → ℝ≥0∞ := fun x ↦
    FQ x * ENNReal.ofReal
      (Real.sinh (hypDist x (originFoot (stdXiKAt m (d + 1) hk h))) ^
        (α - ((d + 1 : ℕ) : ℝ)))
  have hmeas_int : Measurable F_int := by
    have hc_dist : Continuous (fun x : HypSpace m ↦
        hypDist x (originFoot (stdXiKAt m (d + 1) hk h))) := by
      simpa only [hypDist_comm _ (originFoot _)] using
        continuous_hypDist_right (originFoot (stdXiKAt m (d + 1) hk h))
    exact hFQ.mul (((Real.continuous_sinh.measurable.comp hc_dist.measurable).pow_const
      (α - ((d + 1 : ℕ) : ℝ))).ennreal_ofReal)
  have hLHS : eWeightedKPlaneTransform hk1 α FQ (stdXiKAt m (d + 1) hk h) =
      ∫⁻ s in Ioi (0 : ℝ),
        (∫⁻ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          FQ ((φ_iso (hypPolarOrigin s η)).1)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) *
          ENNReal.ofReal (Real.sinh s ^ (α - 1)) := by
    rw [eWeightedKPlaneTransform_def,
      ← xiKSubmanifoldMeasure_eq_map_of_isometry hk1 _ φ_iso hφ_dist]
    change ∫⁻ x, F_int x ∂(riemannianVolume (𝓡 (d + 1)) (HypSpace d)).map
      (fun y ↦ (φ_iso y).1) = _
    rw [lintegral_map hmeas_int hm_φ,
      lintegral_hypSpace_eq_polar (hypOrigin d) (F := fun y ↦ F_int (φ_iso y).1)
        (hmeas_int.comp hm_φ)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have hsh_s : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
    have hin : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        F_int (φ_iso (hypPolarAt (hypOrigin d) s η)).1 =
          FQ ((φ_iso (hypPolarOrigin s η)).1) *
            ENNReal.ofReal (Real.sinh s ^ (α - ((d + 1 : ℕ) : ℝ))) := fun η ↦ by
      dsimp only [F_int]
      rw [hypPolarAt_hypOrigin]
      have hd_eq : hypDist (φ_iso (hypPolarOrigin s η)).1
          (originFoot (stdXiKAt m (d + 1) hk h)) = s := by
        rw [← hφ_orig, hφ_dist, hypDist_comm, hypDist_hypOrigin_hypPolarOrigin hs.le]
      rw [hd_eq]
    simp_rw [hin]
    have hm_pol_d : Measurable (fun η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        hypPolarOrigin s η) := by
      have heq : (fun η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ hypPolarOrigin s η) =
          fun η ↦ hypPolarAt (hypOrigin d) s η :=
        funext fun η ↦ (hypPolarAt_hypOrigin s η).symm
      rw [heq]
      exact ((contMDiff_hypPolarAt (hypOrigin d)).continuous.comp
        (continuous_const.prodMk continuous_id)).measurable
    rw [lintegral_mul_const _ (f := fun η ↦ FQ ((φ_iso (hypPolarOrigin s η)).1))
        (hFQ.comp (hm_φ.comp hm_pol_d)),
      mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hsh_s.le _),
      ← Real.rpow_natCast (Real.sinh s) d, ← Real.rpow_add hsh_s]
    congr 3; push_cast; ring
  change eWeightedKPlaneTransform hk1 α FQ (stdXiKAt m (d + 1) hk h) = _
  rw [hLHS]
  set cap := {ω : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 |
    Real.tanh h < (ω : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))}
  let G : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → ℝ≥0∞ := fun ω ↦
    F (hypPolarOrigin
        (Real.artanh (Real.tanh h / (ω : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))))
        (orthSphereAct Q (stdCapSphereEmbed m (d + 1) hk ω))) *
      ENNReal.ofReal
        ((((Real.tanh h)⁻¹ ^ 2 *
            ((ω : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))) ^ 2 - 1) ^
          (-((α + 1) / 2)) *
          (1 - ((ω : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))) ^ 2) ^
            ((α - ((d + 1 : ℕ) : ℝ)) / 2)) / Real.sinh h)
  have hG_meas : Measurable G :=
    (hF.comp (measurable_stdCapPoint hk Q h)).mul
      (measurable_stdCapKernel α h).ennreal_ofReal
  have hcap_meas : MeasurableSet cap := measurableSet_stdCapSet (d + 1) h
  symm
  rw [← lintegral_indicator hcap_meas,
    MeasureTheory.lintegral_toSphere_fin_succ d (hG_meas.indicator hcap_meas)]
  have hth_lt1 : Real.tanh h < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos h)]
    have hcs := Real.cosh_sq_sub_sinh_sq h
    nlinarith [Real.cosh_pos h, Real.sinh_pos_iff.mpr hh]
  have hth_gt_neg1 : -1 < Real.tanh h := by
    have hpos : 0 < Real.tanh h :=
      div_pos (Real.sinh_pos_iff.mpr hh) (Real.cosh_pos h) |>.trans_eq
        (Real.tanh_eq_sinh_div_cosh h).symm
    linarith
  have harcsin_lt : Real.arcsin (Real.tanh h) < Real.pi / 2 :=
    Real.arcsin_lt_pi_div_two.mpr hth_lt1
  have harcsin_gt : -Real.pi / 2 < Real.arcsin (Real.tanh h) := by
    linarith [Real.neg_pi_div_two_lt_arcsin.mpr hth_gt_neg1]
  have hsub_ioo : Ioo (Real.arcsin (Real.tanh h)) (Real.pi / 2) ⊆
      Ioo (-Real.pi / 2) (Real.pi / 2) :=
    fun θ hθ ↦ ⟨lt_trans harcsin_gt hθ.1, hθ.2⟩
  have hslice_mem : ∀ (η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
      {θ : ℝ}, θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) →
      (sphereSlice η θ ∈ cap ↔ θ ∈ Ioo (Real.arcsin (Real.tanh h)) (Real.pi / 2)) :=
    fun η θ hθ ↦ by
      change Real.tanh h <
          (sphereSlice η θ : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1)) ↔
        θ ∈ Ioo (Real.arcsin (Real.tanh h)) (Real.pi / 2)
      rw [sphereSlice_last, mem_Ioo]
      refine ⟨fun hlt ↦ ⟨?_, hθ.2⟩, fun ⟨hlt, _⟩ ↦ ?_⟩
      · have hsin_eq : Real.sin (Real.arcsin (Real.tanh h)) = Real.tanh h :=
          Real.sin_arcsin (by linarith) (by linarith)
        rw [← hsin_eq] at hlt
        by_contra hge; push Not at hge
        have hle := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.1])
          (by linarith [harcsin_lt]) hge
        linarith
      · have hsin_eq : Real.sin (Real.arcsin (Real.tanh h)) = Real.tanh h :=
          Real.sin_arcsin (by linarith) (by linarith)
        rw [← hsin_eq]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [harcsin_gt])
          (by linarith [hθ.2]) hlt
  have hrestrict :
      (∫⁻ θ in Ioo (-Real.pi / 2) (Real.pi / 2),
        ENNReal.ofReal (Real.cos θ ^ d) *
          ∫⁻ η, cap.indicator G (sphereSlice η θ)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) =
      ∫⁻ θ in Ioo (Real.arcsin (Real.tanh h)) (Real.pi / 2),
        ENNReal.ofReal (Real.cos θ ^ d) *
          ∫⁻ η, G (sphereSlice η θ)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun θ ↦ ?_
    by_cases hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)
    · rw [indicator_of_mem hθ]
      by_cases hθ' : θ ∈ Ioo (Real.arcsin (Real.tanh h)) (Real.pi / 2)
      · rw [indicator_of_mem hθ']
        congr 1
        refine lintegral_congr fun η ↦ indicator_of_mem ((hslice_mem η hθ).mpr hθ') G
      · rw [indicator_of_notMem hθ']
        have h0 : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
            cap.indicator G (sphereSlice η θ) = 0 := fun η ↦
          indicator_of_notMem (fun hm ↦ hθ' ((hslice_mem η hθ).mp hm)) G
        simp [h0]
    · have hθ' : θ ∉ Ioo (Real.arcsin (Real.tanh h)) (Real.pi / 2) :=
        fun hm ↦ hθ (hsub_ioo hm)
      rw [indicator_of_notMem hθ, indicator_of_notMem hθ']
  rw [hrestrict, ← image_capAngle_Ioi hh,
    MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun s hs ↦ (hasDerivAt_capAngle hh hs).hasDerivWithinAt) (injOn_capAngle hh)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  have hpt : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      hypPolarOrigin
        (Real.artanh (Real.tanh h /
          (sphereSlice η (capAngle h s) : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))))
        (orthSphereAct Q (stdCapSphereEmbed m (d + 1) hk (sphereSlice η (capAngle h s)))) =
      KQ • (φ_iso (hypPolarOrigin s η)).1 := fun η ↦ by
    rw [← ofOrthogonal_smul_hypPolarOrigin]
    congr 1
    apply WithMetric.ofWithMetric_injective
    rw [ofWithMetric_hypPolarOrigin, sphereSlice_last,
      artanh_tanh_div_sin_capAngle_sinh hh hs, coe_stdCapSphereEmbed,
      stdCapEmbed_sphereSlice hk, cos_capAngle hh hs, sin_capAngle hh hs,
      hφ_coord (hypPolarOrigin s η), hypTime_hypPolarOrigin, ofWithMetric_hypPolarOrigin,
      map_smul, smul_add, smul_smul, smul_smul]
    have hrad : capHypRad h s ≠ 0 := (capHypRad_pos hh hs).ne'
    have h1 : capHypRad h s * (Real.sinh s / capHypRad h s) = Real.sinh s :=
      mul_div_cancel₀ _ hrad
    have h2 : capHypRad h s * (Real.sinh h * Real.cosh s / capHypRad h s) =
        Real.cosh s * Real.sinh h := by
      rw [mul_div_cancel₀ _ hrad, mul_comm]
    rw [h1, h2]
  have hG_eval : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      G (sphereSlice η (capAngle h s)) =
        FQ ((φ_iso (hypPolarOrigin s η)).1) *
          ENNReal.ofReal
            ((((Real.tanh h)⁻¹ ^ 2 * Real.sin (capAngle h s) ^ 2 - 1) ^ (-((α + 1) / 2)) *
              (1 - Real.sin (capAngle h s) ^ 2) ^ ((α - ((d + 1 : ℕ) : ℝ)) / 2)) /
              Real.sinh h) := fun η ↦ by
    dsimp only [G, FQ]
    rw [hpt η, sphereSlice_last]
  simp_rw [hG_eval]
  have hm_fq : Measurable (fun η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      FQ ((φ_iso (hypPolarOrigin s η)).1)) := by
    have hm_pol_d : Measurable (fun η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        hypPolarOrigin s η) := by
      have heq : (fun η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ hypPolarOrigin s η) =
          fun η ↦ hypPolarAt (hypOrigin d) s η :=
        funext fun η ↦ (hypPolarAt_hypOrigin s η).symm
      rw [heq]
      exact ((contMDiff_hypPolarAt (hypOrigin d)).continuous.comp
        (continuous_const.prodMk continuous_id)).measurable
    exact hFQ.comp (hm_φ.comp hm_pol_d)
  rw [lintegral_mul_const _ hm_fq]
  have hcos_nn : 0 ≤ Real.cos (capAngle h s) ^ d := by
    rw [cos_capAngle hh hs]
    exact pow_nonneg (div_nonneg (Real.sinh_pos_iff.mpr hs).le (capHypRad_pos hh hs).le) d
  set J1 := |(-Real.sinh h / capHypRad h s ^ 2)|
  set J2 := Real.cos (capAngle h s) ^ d
  set K := ((((Real.tanh h)⁻¹ ^ 2 * Real.sin (capAngle h s) ^ 2 - 1) ^ (-((α + 1) / 2)) *
    (1 - Real.sin (capAngle h s) ^ 2) ^ ((α - ((d + 1 : ℕ) : ℝ)) / 2)) / Real.sinh h)
  set Iη := ∫⁻ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
    FQ ((φ_iso (hypPolarOrigin s η)).1)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
  calc ENNReal.ofReal J1 * (ENNReal.ofReal J2 * (Iη * ENNReal.ofReal K))
      = Iη * ((ENNReal.ofReal J1 * ENNReal.ofReal J2) * ENNReal.ofReal K) := by ring
    _ = Iη * ENNReal.ofReal ((J1 * J2) * K) := by
        rw [← ENNReal.ofReal_mul (abs_nonneg _),
          ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) hcos_nn)]
    _ = Iη * ENNReal.ofReal (Real.sinh s ^ (α - 1)) := by
        rw [kernel_mul_jacobian_at_capAngle d α hh hs]

end Papers.arxiv_2610_39502

end
