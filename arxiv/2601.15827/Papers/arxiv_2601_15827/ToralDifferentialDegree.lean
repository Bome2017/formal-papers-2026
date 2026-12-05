module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuntal Banerjee, Anubrato Bhattacharyya,
   Krishnendu Gongopadhyay, Subhamoy Mondal, "Reversibility and symmetry of affine toral
   automorphisms", arXiv:2601.15827 (v2), https://arxiv.org/abs/2601.15827. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15827.Preliminaries
public import Papers.arxiv_2601_15827.ToralCovering
public import TauCeti.Geometry.Manifold.Degree.Basic
public import TauCeti.Geometry.Manifold.Orientation.Torus

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Manifold.Instances.AddCircle
import TauCeti.Geometry.Manifold.MFDeriv.Pi
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Differential Degree of Linear Toral Endomorphisms

This module formalizes the smooth differential degree part of Lemma 4.1 of *Reversibility and
symmetry of affine toral automorphisms*
(`arXiv:2601.15827v2`):

- Every integer matrix `M : Matrix (Fin 2) (Fin 2) ℤ` induces a `C¹` map `matAct M` on `Torus2`
  whose manifold derivative is the real linear map `Matrix.toLin' (M.map Int.cast)`.
- When `M.det ≠ 0`, its orientation sign relative to `TauCeti.torusOrientation` equals
  `SignType.sign M.det` everywhere, its regular-value differential degree
  `TauCeti.degreeAtRegularValue` equals `M.det`, and its absolute differential degree equals
  `|M.det|`.

## Main declarations

* `Papers.arxiv_2601_15827.matAct_orientationSign`
* `Papers.arxiv_2601_15827.matAct_degreeAtRegularValue`
* `Papers.arxiv_2601_15827.abs_matAct_degreeAtRegularValue`

## Source correspondence

* `main.tex` (Section 4, Lemma 4.1):
  `matAct_orientationSign`, `matAct_degreeAtRegularValue`, `abs_matAct_degreeAtRegularValue`.
-/

public section

noncomputable section

open scoped Manifold

namespace Papers.arxiv_2601_15827

/-! ### Smooth Derivative and Regular-Value Differential Degree of `matAct` -/

private lemma hasMFDerivAt_matAct (M : Matrix (Fin 2) (Fin 2) ℤ) (x : Torus2) :
    HasMFDerivAt (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (matAct M) x
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (M.map (Int.cast : ℤ → ℝ)))) := by
  let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (M.map (Int.cast : ℤ → ℝ)))
  obtain ⟨t, rfl⟩ := toTorus2_surjective x
  let π : (Fin 2 → ℝ) → Torus2 := fun v i ↦ (v i : UnitAddCircle)
  have hπ_mfderiv : ∀ v : Fin 2 → ℝ,
      HasMFDerivAt 𝓘(ℝ, Fin 2 → ℝ) I₂ π v (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) :=
    AddCircle.hasMFDerivAt_coe_pi (1 : ℝ)
  have hcomp : HasMFDerivAt 𝓘(ℝ, Fin 2 → ℝ) I₂ (matAct M ∘ π) t L := by
    have hfun : (matAct M ∘ π) = π ∘ L := by
      ext v i
      exact congrFun (matAct_toTorus2 M v) i
    rw [hfun]
    exact ((hπ_mfderiv (L t)).comp t L.hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.id_comp L)
  have hcont : ContMDiff I₂ I₂ 1 (matAct M) := contMDiff_pi_iff.2 fun i ↦ by
    have hcoord : (fun y : Torus2 ↦ matAct M y i) = fun y : Torus2 ↦ ∑ j : Fin 2, M i j • y j := by
      ext y
      exact matAct_apply M y i
    rw [hcoord]
    exact ContMDiff.sum fun j _ ↦ (TauCeti.contMDiff_zsmul (I := 𝓘(ℝ)) _).comp contMDiff_apply
  have hd : MDifferentiableAt I₂ I₂ (matAct M) (toTorus2 t) :=
    hcont.mdifferentiableAt one_ne_zero
  have h : mfderiv 𝓘(ℝ, Fin 2 → ℝ) I₂ (matAct M ∘ π) t =
      (mfderiv I₂ I₂ (matAct M) (π t)).comp (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I₂ π t) :=
    mfderiv_comp t hd (hπ_mfderiv t).mdifferentiableAt
  rw [hcomp.mfderiv, (hπ_mfderiv t).mfderiv] at h
  have h' : mfderiv I₂ I₂ (matAct M) (toTorus2 t) = L := by
    ext v
    exact DFunLike.congr_fun h.symm v
  exact hd.hasMFDerivAt.congr_mfderiv h'

/-- Orientation sign of `matAct M` with respect to the standard torus orientation equals
`SignType.sign M.det` at every point `x : Torus2` when `M.det ≠ 0`. -/
theorem matAct_orientationSign {M : Matrix (Fin 2) (Fin 2) ℤ} (hdet : M.det ≠ 0) (x : Torus2) :
    TauCeti.Manifold.Orientation.orientationSign
        (TauCeti.torusOrientation (fun _ : Fin 2 ↦ (1 : ℝ)))
        (TauCeti.torusOrientation (fun _ : Fin 2 ↦ (1 : ℝ))) (matAct M) x =
      SignType.sign M.det := by
  let o := TauCeti.torusOrientation (fun _ : Fin 2 ↦ (1 : ℝ))
  let MR : Matrix (Fin 2) (Fin 2) ℝ := M.map Int.cast
  have hunit : IsUnit MR.det := isUnit_iff_ne_zero.mpr (det_map_intCast_ne_zero hdet)
  let eLin : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' MR) (Matrix.toLin' MR⁻¹)
      (by
        rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv MR hunit, Matrix.toLin'_one])
      (by
        rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul MR hunit, Matrix.toLin'_one])
  let eL : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
    { toLinearEquiv := eLin
      continuous_toFun := (LinearMap.toContinuousLinearMap (Matrix.toLin' MR)).continuous
      continuous_invFun := (LinearMap.toContinuousLinearMap (Matrix.toLin' MR⁻¹)).continuous }
  have heL_coe : (eL : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) =
      mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (matAct M) x := by
    rw [(hasMFDerivAt_matAct M x).mfderiv]
    rfl
  have hdet_e : (eL.toLinearEquiv : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).det = (M.det : ℝ) := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2))]
    have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        (eL.toLinearEquiv : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = MR := by
      ext i j
      simp [eL, eLin, Matrix.toLin'_apply]
    rw [hmat]
    have hmap : MR = (Int.castRingHom ℝ).mapMatrix M := rfl
    rw [hmap, ← RingHom.map_det, Int.coe_castRingHom]
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (Fin 2 → ℝ) := by simp
  rcases Int.lt_trichotomy M.det 0 with hneg | h0 | hpos
  · have hdet_neg : (eL.toLinearEquiv : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).det < 0 := by
      rw [hdet_e]; exact_mod_cast hneg
    have hrev : TauCeti.Manifold.Orientation.IsOrientationReversingAt o o (matAct M) x := by
      rw [TauCeti.Manifold.Orientation.isOrientationReversingAt_iff_of_coe_eq o o (matAct M) x
        eL heL_coe,
        TauCeti.orientationAt_torusOrientation, TauCeti.orientationAt_torusOrientation]
      exact (_root_.Orientation.map_eq_neg_iff_det_neg _ _ hcard).2 hdet_neg
    rw [TauCeti.Manifold.Orientation.orientationSign_of_isOrientationReversingAt hrev,
      sign_neg hneg]
    rfl
  · exact absurd h0 hdet
  · have hdet_pos : 0 < (eL.toLinearEquiv : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).det := by
      rw [hdet_e]; exact_mod_cast hpos
    have hpres : TauCeti.Manifold.Orientation.IsOrientationPreservingAt o o (matAct M) x := by
      rw [TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq o o (matAct M) x
        eL heL_coe,
        TauCeti.orientationAt_torusOrientation, TauCeti.orientationAt_torusOrientation]
      exact (_root_.Orientation.map_eq_iff_det_pos _ _ hcard).2 hdet_pos
    rw [TauCeti.Manifold.Orientation.orientationSign_of_isOrientationPreservingAt hpres,
      sign_pos hpos]
    rfl

/-- Regular-value differential degree of `matAct M` with respect to `TauCeti.torusOrientation`
equals `M.det` at every point `y : Torus2`. -/
theorem matAct_degreeAtRegularValue {M : Matrix (Fin 2) (Fin 2) ℤ} (hdet : M.det ≠ 0) (y : Torus2) :
    TauCeti.degreeAtRegularValue
        (TauCeti.torusOrientation (fun _ : Fin 2 ↦ (1 : ℝ)))
        (TauCeti.torusOrientation (fun _ : Fin 2 ↦ (1 : ℝ))) (matAct M) y = M.det := by
  have hfin : (matAct M ⁻¹' {y}).Finite := (matAct_isFiniteCover hdet).finite_fiber y
  rw [TauCeti.degreeAtRegularValue_eq_sum_of_finite hfin]
  have hsum : ∑ x ∈ hfin.toFinset,
      TauCeti.Manifold.Orientation.orientationSign
        (TauCeti.torusOrientation (fun _ : Fin 2 ↦ (1 : ℝ)))
        (TauCeti.torusOrientation (fun _ : Fin 2 ↦ (1 : ℝ))) (matAct M) x =
      ∑ _x ∈ hfin.toFinset, (SignType.sign M.det : ℤ) :=
    Finset.sum_congr rfl fun x _ ↦ matAct_orientationSign hdet x
  rw [hsum, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin,
    matAct_fiber_ncard hdet y]
  rcases Int.lt_trichotomy M.det 0 with hneg | h0 | hpos
  · rw [sign_neg hneg, SignType.coe_neg_one, mul_neg_one, Int.ofNat_natAbs_of_nonpos hneg.le,
      neg_neg]
  · exact absurd h0 hdet
  · rw [sign_pos hpos, SignType.coe_one, mul_one, Int.natAbs_of_nonneg hpos.le]

/-- Absolute regular-value differential degree of `matAct M` equals `|M.det|`. -/
theorem abs_matAct_degreeAtRegularValue {M : Matrix (Fin 2) (Fin 2) ℤ} (hdet : M.det ≠ 0)
    (y : Torus2) :
    |TauCeti.degreeAtRegularValue
        (TauCeti.torusOrientation (fun _ : Fin 2 ↦ (1 : ℝ)))
        (TauCeti.torusOrientation (fun _ : Fin 2 ↦ (1 : ℝ))) (matAct M) y| = |M.det| := by
  rw [matAct_degreeAtRegularValue hdet y]

end Papers.arxiv_2601_15827
