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
public import TauCeti.Topology.Covering.Degree
public import TauCeti.Topology.Covering.IsFiniteCover

import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import TauCeti.Topology.Algebra.Group.Covering
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Covering Maps and Covering Degree of Toral Endomorphisms

This module formalizes the covering-theoretic part of Lemma 4.1 of
*Reversibility and symmetry of affine toral automorphisms* (`arXiv:2601.15827v2`):

- Every integer matrix `M : Matrix (Fin 2) (Fin 2) ℤ` with `M.det ≠ 0` induces a surjective open
  quotient group endomorphism `matActHom M : Torus2 →+ Torus2` (`matAct M : Torus2 → Torus2`).
- The kernel of `matActHom M` is finite of cardinality `M.det.natAbs`, every fibre of `matAct M`
  has cardinality `M.det.natAbs`, and `matAct M` is a finite covering map (`TauCeti.IsFiniteCover`)
  whose covering degree equals `|det M|` (`M.det.natAbs`) at every point.

## Main declarations

* `Papers.arxiv_2601_15827.matActHom`, `Papers.arxiv_2601_15827.matActHom_def`,
  `Papers.arxiv_2601_15827.matActHom_apply`
* `Papers.arxiv_2601_15827.matAct_surjective`, `Papers.arxiv_2601_15827.matAct_isOpenMap`,
  `Papers.arxiv_2601_15827.matAct_isOpenQuotientMap`
* `Papers.arxiv_2601_15827.matAct_ker_card`, `Papers.arxiv_2601_15827.matAct_ker_finite`,
  `Papers.arxiv_2601_15827.matAct_fiber_ncard`
* `Papers.arxiv_2601_15827.matAct_isCoveringMap`,
  `Papers.arxiv_2601_15827.matAct_isFiniteCover`,
  `Papers.arxiv_2601_15827.matAct_coveringDegree`

## Source correspondence

* `main.tex` (Section 4, Lemma 4.1):
  `matAct_surjective`, `matAct_fiber_ncard`, `matAct_isCoveringMap`, `matAct_isFiniteCover`,
  `matAct_coveringDegree`.
-/

public section

noncomputable section

open Matrix Topology
open scoped Matrix

namespace Papers.arxiv_2601_15827

/-! ### Covering Maps, Kernel Cardinality, and Covering Degree of `matAct` -/

/-- The additive group endomorphism of `Torus2` induced by `M : Matrix (Fin 2) (Fin 2) ℤ`. -/
@[expose]
def matActHom (M : Matrix (Fin 2) (Fin 2) ℤ) : Torus2 →+ Torus2 :=
  (Matrix.smulVecHom M UnitAddCircle).toAddMonoidHom

/-- Definitional unfolding of `matActHom`. -/
theorem matActHom_def (M : Matrix (Fin 2) (Fin 2) ℤ) :
    matActHom M = (Matrix.smulVecHom M UnitAddCircle).toAddMonoidHom :=
  rfl

/-- Pointwise evaluation of `matActHom`. -/
@[simp]
theorem matActHom_apply (M : Matrix (Fin 2) (Fin 2) ℤ) (x : Torus2) :
    matActHom M x = matAct M x :=
  rfl

/-- Every integer matrix `M` with `M.det ≠ 0` induces a surjective self-map `matAct M` on
`Torus2`. -/
theorem matAct_surjective {M : Matrix (Fin 2) (Fin 2) ℤ} (hdet : M.det ≠ 0) :
    Function.Surjective (matAct M) := by
  intro y
  obtain ⟨v, rfl⟩ := toTorus2_surjective y
  let MR : Matrix (Fin 2) (Fin 2) ℝ := M.map Int.cast
  have hunit : IsUnit MR.det := isUnit_iff_ne_zero.mpr (det_map_intCast_ne_zero hdet)
  refine ⟨toTorus2 (MR⁻¹ *ᵥ v), ?_⟩
  rw [matAct_toTorus2, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv MR hunit, Matrix.one_mulVec]

/-- For `M.det ≠ 0`, `matAct M : Torus2 → Torus2` is an open map. -/
theorem matAct_isOpenMap {M : Matrix (Fin 2) (Fin 2) ℤ} (hdet : M.det ≠ 0) :
    IsOpenMap (matAct M) := by
  intro U hU
  let MR : Matrix (Fin 2) (Fin 2) ℝ := M.map Int.cast
  have hunit : IsUnit MR.det := isUnit_iff_ne_zero.mpr (det_map_intCast_ne_zero hdet)
  let L : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) :=
    { toFun := fun v ↦ MR *ᵥ v
      invFun := fun v ↦ MR⁻¹ *ᵥ v
      left_inv := fun v ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul MR hunit, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv MR hunit, Matrix.one_mulVec]
      continuous_toFun := continuous_pi fun i ↦ by
        simp only [Matrix.mulVec, dotProduct]
        fun_prop
      continuous_invFun := continuous_pi fun i ↦ by
        simp only [Matrix.mulVec, dotProduct]
        fun_prop }
  have himg : matAct M '' U = toTorus2 '' (L '' (toTorus2 ⁻¹' U)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨v, rfl⟩ := toTorus2_surjective x
      exact ⟨L v, ⟨v, hx, rfl⟩, (matAct_toTorus2 M v).symm⟩
    · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨toTorus2 v, hv, matAct_toTorus2 M v⟩
  rw [himg]
  exact toTorus2_isOpenQuotientMap.isOpenMap _
    (L.isOpenMap _ (toTorus2_isOpenQuotientMap.continuous.isOpen_preimage U hU))

/-- For `M.det ≠ 0`, `matAct M : Torus2 → Torus2` is an open quotient map. -/
theorem matAct_isOpenQuotientMap {M : Matrix (Fin 2) (Fin 2) ℤ} (hdet : M.det ≠ 0) :
    IsOpenQuotientMap (matAct M) :=
  ⟨matAct_surjective hdet, matAct_continuous M, matAct_isOpenMap hdet⟩

/-- Kernel cardinality of `matActHom M` equals `M.det.natAbs` when `M.det ≠ 0`. -/
theorem matAct_ker_card {M : Matrix (Fin 2) (Fin 2) ℤ} (hdet : M.det ≠ 0) :
    Nat.card (matActHom M).ker = M.det.natAbs := by
  let f : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) := Matrix.mulVecLin M
  have hinj : Function.Injective f := fun u v huv ↦ by
    have h0 : M *ᵥ (u - v) = 0 := (map_sub f u v).trans (sub_eq_zero.mpr huv)
    have hadj : M.adjugate *ᵥ (M *ᵥ (u - v)) = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, smul_mulVec, one_mulVec] at hadj
    ext i
    simpa [hdet, sub_eq_zero] using congrFun hadj i
  let N := LinearMap.range f
  let b := Pi.basisFun ℤ (Fin 2)
  have hquot : Nat.card ((Fin 2 → ℤ) ⧸ N) = M.det.natAbs := by
    rw [← Submodule.natAbs_det_basis_change b N (b.map (LinearEquiv.ofInjective f hinj)),
      Module.Basis.det_apply]
    congr 2
    ext i j
    simp [Module.Basis.toMatrix_apply, b, show ((LinearEquiv.ofInjective f hinj) (Pi.single j 1) :
      Fin 2 → ℤ) = M *ᵥ Pi.single j 1 from rfl, Matrix.mulVec_single]
  let MR : Matrix (Fin 2) (Fin 2) ℝ := M.map Int.cast
  have hunit : IsUnit MR.det := isUnit_iff_ne_zero.mpr (det_map_intCast_ne_zero hdet)
  let fwd : (Fin 2 → ℤ) →+ (matActHom M).ker :=
    { toFun := fun k ↦
        ⟨toTorus2 (MR⁻¹ *ᵥ fun i ↦ (k i : ℝ)), by
          change matAct M (toTorus2 (MR⁻¹ *ᵥ fun i ↦ (k i : ℝ))) = 0
          rw [matAct_toTorus2, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv MR hunit,
            Matrix.one_mulVec, toTorus2_int]⟩
      map_zero' := Subtype.ext (by
        have h0 : (fun i : Fin 2 ↦ ((0 : Fin 2 → ℤ) i : ℝ)) = 0 := by ext i; simp
        change toTorus2 (MR⁻¹ *ᵥ fun i ↦ ((0 : Fin 2 → ℤ) i : ℝ)) = 0
        rw [h0, Matrix.mulVec_zero, map_zero])
      map_add' := fun k₁ k₂ ↦ Subtype.ext (by
        have hadd : (fun i ↦ ((k₁ i + k₂ i : ℤ) : ℝ)) =
            (fun i ↦ (k₁ i : ℝ)) + fun i ↦ (k₂ i : ℝ) := by
          ext i; simp
        simp only [Pi.add_apply, hadd, Matrix.mulVec_add, map_add]
        rfl) }
  have hker : ∀ k₁ k₂ : Fin 2 → ℤ,
      fwd k₁ = fwd k₂ ↔ Submodule.Quotient.mk (p := N) k₁ = Submodule.Quotient.mk k₂ := by
    intro k₁ k₂
    rw [Subtype.ext_iff, Submodule.Quotient.eq]
    change toTorus2 (MR⁻¹ *ᵥ fun i ↦ (k₁ i : ℝ)) =
        toTorus2 (MR⁻¹ *ᵥ fun i ↦ (k₂ i : ℝ)) ↔
      k₁ - k₂ ∈ N
    rw [← sub_eq_zero, ← map_sub, ← Matrix.mulVec_sub, toTorus2_eq_zero_iff]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hmul := congrArg (MR *ᵥ ·) hm
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv MR hunit, Matrix.one_mulVec] at hmul
      ext i
      have hi := congrFun hmul i
      have hi' : (k₁ i : ℝ) - (k₂ i : ℝ) = ((M *ᵥ m) i : ℝ) := by
        simpa [MR, Matrix.mulVec, dotProduct, Matrix.map_apply] using hi
      exact_mod_cast hi'.symm
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hmR : (fun i ↦ (k₁ i : ℝ)) - (fun i ↦ (k₂ i : ℝ)) = MR *ᵥ fun i ↦ (m i : ℝ) := by
        ext i
        have hi := congrArg (fun u : Fin 2 → ℤ ↦ (u i : ℝ)) hm
        simpa [f, MR, Matrix.mulVec, dotProduct, Matrix.map_apply] using hi.symm
      rw [hmR, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul MR hunit, Matrix.one_mulVec]
  have hsurj : Function.Surjective fwd := by
    rintro ⟨x, hx⟩
    obtain ⟨v, rfl⟩ := toTorus2_surjective x
    change matAct M (toTorus2 v) = 0 at hx
    rw [matAct_toTorus2, toTorus2_eq_zero_iff] at hx
    obtain ⟨k, hk⟩ := hx
    refine ⟨k, Subtype.ext ?_⟩
    have hv : v = MR⁻¹ *ᵥ fun i ↦ (k i : ℝ) := by
      have hmul := congrArg (MR⁻¹ *ᵥ ·) hk
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul MR hunit, Matrix.one_mulVec] at hmul
    change toTorus2 (MR⁻¹ *ᵥ fun i ↦ (k i : ℝ)) = toTorus2 v
    rw [← hv]
  have heq : Nat.card ((Fin 2 → ℤ) ⧸ N) = Nat.card (matActHom M).ker :=
    Nat.card_congr (Equiv.ofBijective
      (Quotient.lift fwd fun k₁ k₂ h ↦ (hker k₁ k₂).mpr (Quotient.sound h))
      ⟨Quotient.ind₂ fun k₁ k₂ h ↦ (hker k₁ k₂).mp h,
       fun y ↦ ⟨Submodule.Quotient.mk (hsurj y).choose, (hsurj y).choose_spec⟩⟩)
  rw [← heq, hquot]

/-- Finiteness of the kernel of `matActHom M` when `M.det ≠ 0`. -/
theorem matAct_ker_finite {M : Matrix (Fin 2) (Fin 2) ℤ} (hdet : M.det ≠ 0) :
    ((matActHom M).ker : Set Torus2).Finite := by
  have hpos : 0 < Nat.card (matActHom M).ker := by
    rw [matAct_ker_card hdet]
    exact Int.natAbs_pos.mpr hdet
  exact Set.finite_coe_iff.mp ((Nat.card_pos_iff.mp hpos).2)

/-- Every fibre of `matAct M` has cardinality `M.det.natAbs` when `M.det ≠ 0`. -/
theorem matAct_fiber_ncard {M : Matrix (Fin 2) (Fin 2) ℤ} (hdet : M.det ≠ 0) (y : Torus2) :
    (matAct M ⁻¹' {y}).ncard = M.det.natAbs := by
  obtain ⟨x₀, hx₀⟩ := matAct_surjective hdet y
  let e : ↥(matAct M ⁻¹' {y}) ≃ (matActHom M).ker :=
    { toFun := fun x ↦ ⟨x.1 - x₀, by
        change matAct M (x.1 - x₀) = 0
        rw [matAct_sub, show matAct M x.1 = y from x.2, hx₀, sub_self]⟩
      invFun := fun k ↦ ⟨k.1 + x₀, by
        change matAct M (k.1 + x₀) = y
        have hk : matAct M k.1 = 0 := k.2
        rw [matAct_add, hk, zero_add, hx₀]⟩
      left_inv := fun x ↦ Subtype.ext (sub_add_cancel x.1 x₀)
      right_inv := fun k ↦ Subtype.ext (add_sub_cancel_right k.1 x₀) }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, matAct_ker_card hdet]

/-- Every integer matrix `M` with `M.det ≠ 0` induces a covering map `matAct M : Torus2 → Torus2`.
-/
theorem matAct_isCoveringMap {M : Matrix (Fin 2) (Fin 2) ℤ} (hdet : M.det ≠ 0) :
    IsCoveringMap (matAct M) := by
  have hq : IsQuotientMap (matActHom M) := (matAct_isOpenQuotientMap hdet).isQuotientMap
  have hdisc : IsDiscrete ((matActHom M).ker : Set Torus2) :=
    (matAct_ker_finite hdet).isDiscrete
  exact (hq.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom (f := matActHom M)
    hdisc).isCoveringMap

/-- Every integer matrix `M` with `M.det ≠ 0` induces a finite covering `matAct M` of `Torus2`. -/
theorem matAct_isFiniteCover {M : Matrix (Fin 2) (Fin 2) ℤ} (hdet : M.det ≠ 0) :
    TauCeti.IsFiniteCover (matAct M) where
  isCoveringMap := matAct_isCoveringMap hdet
  surjective := matAct_surjective hdet
  finite_fiber y := by
    have hpos : 0 < (matAct M ⁻¹' {y}).ncard := by
      rw [matAct_fiber_ncard hdet y]
      exact Int.natAbs_pos.mpr hdet
    exact Set.finite_of_ncard_pos hpos

/-- The covering degree of `matAct M` at every point `y : Torus2` equals `|det M|`
(`M.det.natAbs`). -/
theorem matAct_coveringDegree {M : Matrix (Fin 2) (Fin 2) ℤ} (hdet : M.det ≠ 0) (y : Torus2) :
    (matAct_isCoveringMap hdet).degree y = M.det.natAbs := by
  rw [IsCoveringMap.degree_apply, Nat.card_coe_set_eq, matAct_fiber_ncard hdet y]

end Papers.arxiv_2601_15827
