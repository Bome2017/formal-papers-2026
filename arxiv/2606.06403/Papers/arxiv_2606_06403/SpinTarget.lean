module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanchita Sharma, "Second-Jet Equivariant
   $\eta$ Separations on Lens Spaces", arXiv:2606.06403, https://arxiv.org/abs/2606.06403.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.LensSpace.Basic
public import TauCeti.Geometry.Manifold.Instances.LensSpace
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Kernel
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Basic
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.Two

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.PNat.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Spin Double-Cover Target and Lens-Space Geometry (`arXiv:2606.06403`, Section 2.1)

This module formalizes the geometric setup of three-dimensional lens spaces `L(p, q) = S³ / ℤ_p`
with the coordinate torus `T² = S¹ × S¹` action, the spin double cover `Spin(2) → SO(2)`,
spin-Fourier characters of finite-dimensional `Spin(2)`-representations, and the reduced
spin-Fourier target `R̃_spin = R(Spin(2))^{ℤ/2} / ℤ·1`.

## Main definitions

* `Papers.arxiv_2606_06403.LensSpace3`: the three-dimensional lens space `L(p, q) = S³ / ℤ_p`
  realized via `TauCeti.LensSpace p ![1, q]`.
* `Papers.arxiv_2606_06403.t2LensAct`, `Papers.arxiv_2606_06403.coordCircleAct`: the
  coordinate `T²` and first-coordinate `S¹` actions on `L(p, q)`.
* `Papers.arxiv_2606_06403.Spin2`, `Papers.arxiv_2606_06403.spin2FundChar`: `Spin(2)` and
  its fundamental character `u : Spin(2) →* Circle`.
* `Papers.arxiv_2606_06403.spinWeightSpace`, `Papers.arxiv_2606_06403.spinFourierChar`:
  weight spaces and spin-Fourier character `χ_Spin(E; u) ∈ ℤ[u; u⁻¹]`.
* `Papers.arxiv_2606_06403.RSpinInvariant`, `Papers.arxiv_2606_06403.RSpinReduced`,
  `Papers.arxiv_2606_06403.symMode`, `Papers.arxiv_2606_06403.rspinReducedEquiv`: the
  reflection-invariant character ring, reduced spin-Fourier target `R̃_spin`, and its
  isomorphism `R̃_spin ≃+ (ℕ+ →₀ ℤ)` onto the free abelian group on `A_n(u) = u^n + u^{-n}`.

## Main results

* `Papers.arxiv_2606_06403.example_L52_reduced_residue`: `A_1(u) - A_3(u)` vanishes at `u = 1`
  yet is nonzero in `R̃_spin`.
* `Papers.arxiv_2606_06403.spin_cover_target_character`: odd-weight `Spin(2)`-representations
  send `-1 ∈ Spin(2)` to `-Id`, have odd-exponent spin-Fourier characters, and descend faithfully
  modulo scalar dimension to `R̃_spin`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_06403

open Complex Metric Module LaurentPolynomial CliffordAlgebra TauCeti
open scoped Manifold ContDiff

private theorem finsupp_finset_sum_apply {α M : Type*} [AddCommMonoid M] {ι : Type*}
    (s : Finset ι) (f : ι → (α →₀ M)) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp [Finset.sum_insert hx]

/-! ### Three-dimensional lens spaces and coordinate torus actions -/

/-- The three-dimensional lens space `L(p, q) = S³ / ℤ_p` where the generator acts on
`(z₁, z₂) ∈ S³ ⊂ ℂ²` by `(ω z₁, ω^q z₂)` with `ω = exp(2πi / p)`. -/
abbrev LensSpace3 (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) : Type :=
  TauCeti.LensSpace p ![1, q]

/-- The three-dimensional lens space `L(p, q)` is an analytic `3`-manifold. -/
theorem lensSpace3_isManifold (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) :
    IsManifold (𝓡 3) ω (LensSpace3 p q) :=
  inferInstance

/-- The coordinate two-torus `T² = S¹ × S¹`. -/
abbrev CoordTorus2 : Type := Circle × Circle

private def t2SphereFun (g : CoordTorus2) (x : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![((g.1 : ℂ) * x.ofLp 0), ((g.2 : ℂ) * x.ofLp 1)]

private theorem t2SphereFun_apply (g : CoordTorus2) (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    t2SphereFun g x i = (if i = 0 then (g.1 : ℂ) else (g.2 : ℂ)) * x i := by
  fin_cases i <;> rfl

/-- Linear isometry on `ℂ²` rotating the two coordinates by `(u, v) ∈ T²`. -/
def t2SphereIso (g : CoordTorus2) :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toLinearEquiv :=
    { toFun := t2SphereFun g
      invFun := t2SphereFun (g.1⁻¹, g.2⁻¹)
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp [t2SphereFun_apply, mul_add]
      map_smul' := fun r x ↦ by
        ext i; fin_cases i <;> simp [t2SphereFun_apply, Complex.real_smul, mul_left_comm]
      left_inv := fun x ↦ by
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, t2SphereFun_apply, ↓reduceIte, ← mul_assoc,
            ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
        · simp only [Fin.mk_one, t2SphereFun_apply, one_ne_zero, ↓reduceIte, ← mul_assoc,
            ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
      right_inv := fun x ↦ by
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, t2SphereFun_apply, ↓reduceIte, ← mul_assoc,
            ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
        · simp only [Fin.mk_one, t2SphereFun_apply, one_ne_zero, ↓reduceIte, ← mul_assoc,
            ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul] }
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_two, t2SphereFun_apply]

@[simp]
theorem t2SphereIso_apply (g : CoordTorus2) (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    t2SphereIso g x i = (if i = 0 then (g.1 : ℂ) else (g.2 : ℂ)) * x i :=
  t2SphereFun_apply g x i

private theorem t2SphereIso_comm_lensRotation (p : ℕ) [NeZero p] (q : (ZMod p)ˣ)
    (g : CoordTorus2) (a : Multiplicative (ZMod p)) (x : EuclideanSpace ℂ (Fin 2)) :
    t2SphereIso g (lensRotation p ![1, q] a x) =
      lensRotation p ![1, q] a (t2SphereIso g x) := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, t2SphereIso_apply, ↓reduceIte, lensRotation_apply,
      Matrix.cons_val_zero]
    ring
  · simp only [Fin.mk_one, t2SphereIso_apply, one_ne_zero, ↓reduceIte, lensRotation_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- The coordinate `T² = S¹ × S¹` action on `L(p, q)` induced by
`(u, v) · [z₁, z₂] = [u z₁, v z₂]`. -/
def t2LensAct (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (g : CoordTorus2) :
    LensSpace3 p q → LensSpace3 p q :=
  LensSpace.lift p ![1, q] (fun x ↦ LensSpace.mk p ![1, q] (t2SphereIso g • x)) (fun a x ↦ by
    rw [LensSpace.mk_eq_mk_iff]
    refine ⟨a, ?_⟩
    rw [LinearIsometryEquiv.coe_smul_unitSphere, LinearIsometryEquiv.coe_smul_unitSphere,
      LinearIsometryEquiv.coe_smul_unitSphere]
    exact (t2SphereIso_comm_lensRotation p q g a x.1).symm)

@[simp]
theorem t2LensAct_mk (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (g : CoordTorus2)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    t2LensAct p q g (LensSpace.mk p ![1, q] x) =
      LensSpace.mk p ![1, q] (t2SphereIso g • x) :=
  LensSpace.lift_mk p ![1, q] _ _ x

theorem t2LensAct_one (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (y : LensSpace3 p q) :
    t2LensAct p q 1 y = y := by
  induction y using LensSpace.inductionOn with
  | h x =>
    rw [t2LensAct_mk]
    congr 1
    apply Subtype.ext
    rw [LinearIsometryEquiv.coe_smul_unitSphere]
    ext i
    fin_cases i <;> simp [t2SphereIso_apply]

theorem t2LensAct_mul (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (g h : CoordTorus2)
    (y : LensSpace3 p q) :
    t2LensAct p q (g * h) y = t2LensAct p q g (t2LensAct p q h y) := by
  induction y using LensSpace.inductionOn with
  | h x =>
    rw [t2LensAct_mk, t2LensAct_mk, t2LensAct_mk]
    congr 1
    apply Subtype.ext
    simp only [LinearIsometryEquiv.coe_smul_unitSphere]
    ext i
    fin_cases i <;> simp [t2SphereIso_apply, mul_assoc]

/-- The first-coordinate circle action `u · [z₁, z₂] = [u z₁, z₂]` on `L(p, q)`. -/
def coordCircleAct (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (u : Circle) :
    LensSpace3 p q → LensSpace3 p q :=
  t2LensAct p q (u, 1)

theorem coordCircleAct_def (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (u : Circle) :
    coordCircleAct p q u = t2LensAct p q (u, 1) := (rfl)

private def conjSecondFun (x : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![x.ofLp 0, star (x.ofLp 1)]

private theorem conjSecondFun_apply (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    conjSecondFun x i = if i = 0 then x 0 else star (x 1) := by
  fin_cases i <;> rfl

/-- Real linear isometry on `ℂ²` conjugating the second coordinate: `(z₁, z₂) ↦ (z₁, z̄₂)`. -/
def conjSecondIso :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toLinearEquiv :=
    { toFun := conjSecondFun
      invFun := conjSecondFun
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [conjSecondFun_apply]
      map_smul' := fun r x ↦ by
        ext i; fin_cases i <;> simp [conjSecondFun_apply, Complex.real_smul]
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp [conjSecondFun_apply]
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp [conjSecondFun_apply] }
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_two, conjSecondFun_apply]

@[simp]
theorem conjSecondIso_apply (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    conjSecondIso x i = if i = 0 then x 0 else star (x 1) :=
  conjSecondFun_apply x i

private theorem circle_coe_inv_eq_star (z : Circle) : ((z⁻¹ : Circle) : ℂ) = star (z : ℂ) := by
  have h1 : (z : ℂ) * star (z : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe,
      one_pow, Complex.ofReal_one]
  have h2 : (z : ℂ) * ((z⁻¹ : Circle) : ℂ) = 1 := by
    rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  have hz0 : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
  exact mul_left_cancel₀ hz0 (h2.trans h1.symm)

private theorem conjSecondIso_lensRotation (p : ℕ) [NeZero p] (q : (ZMod p)ˣ)
    (a : Multiplicative (ZMod p)) (x : EuclideanSpace ℂ (Fin 2)) :
    conjSecondIso (lensRotation p ![1, q] a x) =
      lensRotation p ![1, -q] a (conjSecondIso x) := by
  ext i
  fin_cases i
  · simp [conjSecondIso_apply, lensRotation_apply]
  · simp only [Fin.mk_one, conjSecondIso_apply, one_ne_zero, ↓reduceIte,
      lensRotation_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_mul]
    rw [Units.val_neg, neg_mul, AddChar.map_neg_eq_inv, circle_coe_inv_eq_star, mul_comm]

/-- Orientation-reversing analytic diffeomorphism `L(p, q) ≃ₘ^ω⟮𝓡 3, 𝓡 3⟯ L(p, -q)` induced by
`(z₁, z₂) ↦ (z₁, z̄₂)` on `S³`. -/
def lensNegDiffeomorph (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) :
    LensSpace3 p q ≃ₘ^ω⟮𝓡 3, 𝓡 3⟯ LensSpace3 p (-q) where
  toFun := LensSpace.lift p ![1, q]
    (fun x ↦ LensSpace.mk p ![1, -q] (conjSecondIso.unitSphereEquiv x))
    (fun a x ↦ by
      rw [LensSpace.mk_eq_mk_iff]
      refine ⟨a, ?_⟩
      rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
        LinearIsometryEquiv.coe_unitSphereEquiv_apply,
        LinearIsometryEquiv.coe_smul_unitSphere]
      exact (conjSecondIso_lensRotation p q a x.1).symm)
  invFun := LensSpace.lift p ![1, -q]
    (fun x ↦ LensSpace.mk p ![1, q] (conjSecondIso.unitSphereEquiv x))
    (fun a x ↦ by
      rw [LensSpace.mk_eq_mk_iff]
      refine ⟨a, ?_⟩
      rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
        LinearIsometryEquiv.coe_unitSphereEquiv_apply,
        LinearIsometryEquiv.coe_smul_unitSphere]
      have h := conjSecondIso_lensRotation p (-q) a x.1
      rw [neg_neg] at h
      exact h.symm)
  left_inv y := by
    induction y using LensSpace.inductionOn with
    | h x =>
      simp only [LensSpace.lift_mk]
      congr 1
      apply Subtype.ext
      simp only [LinearIsometryEquiv.coe_unitSphereEquiv_apply]
      ext i; fin_cases i <;> simp [conjSecondIso_apply]
  right_inv y := by
    induction y using LensSpace.inductionOn with
    | h x =>
      simp only [LensSpace.lift_mk]
      congr 1
      apply Subtype.ext
      simp only [LinearIsometryEquiv.coe_unitSphereEquiv_apply]
      ext i; fin_cases i <;> simp [conjSecondIso_apply]
  contMDiff_toFun := by
    rw [← (TauCeti.LensSpace.isLocalDiffeomorph_mk p ![1, q] (n := 3)).contMDiff_comp_iff
      (TauCeti.LensSpace.mk_surjective p ![1, q]) le_rfl]
    exact ((TauCeti.LensSpace.isLocalDiffeomorph_mk p ![1, -q] (n := 3)).contMDiff.comp
      (conjSecondIso.contMDiff_unitSphereEquiv (n := 3) (k := 3))).congr
      fun x ↦ LensSpace.lift_mk p ![1, q] _ _ x
  contMDiff_invFun := by
    rw [← (TauCeti.LensSpace.isLocalDiffeomorph_mk p ![1, -q] (n := 3)).contMDiff_comp_iff
      (TauCeti.LensSpace.mk_surjective p ![1, -q]) le_rfl]
    exact ((TauCeti.LensSpace.isLocalDiffeomorph_mk p ![1, q] (n := 3)).contMDiff.comp
      (conjSecondIso.contMDiff_unitSphereEquiv (n := 3) (k := 3))).congr
      fun x ↦ LensSpace.lift_mk p ![1, -q] _ _ x

@[simp]
theorem lensNegDiffeomorph_mk (p : ℕ) [NeZero p] (q : (ZMod p)ˣ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    lensNegDiffeomorph p q (LensSpace.mk p ![1, q] x) =
      LensSpace.mk p ![1, -q] (conjSecondIso.unitSphereEquiv x) :=
  LensSpace.lift_mk p ![1, q] _ _ x

/-- Orientation-reversing homeomorphism `L(p, q) ≃ₜ L(p, -q)` induced by
`(z₁, z₂) ↦ (z₁, z̄₂)` on `S³`. -/
def lensNegHomeomorph (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) :
    LensSpace3 p q ≃ₜ LensSpace3 p (-q) :=
  (lensNegDiffeomorph p q).toHomeomorph

theorem lensNegHomeomorph_def (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) :
    lensNegHomeomorph p q = (lensNegDiffeomorph p q).toHomeomorph :=
  (rfl)

private def swapCoordFun (x : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![x.ofLp 1, x.ofLp 0]

private theorem swapCoordFun_apply (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    swapCoordFun x i = if i = 0 then x 1 else x 0 := by
  fin_cases i <;> rfl

/-- Real linear isometry on `ℂ²` exchanging the two coordinates: `(z₁, z₂) ↦ (z₂, z₁)`. -/
def swapCoordIso :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toLinearEquiv :=
    { toFun := swapCoordFun
      invFun := swapCoordFun
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [swapCoordFun_apply]
      map_smul' := fun r x ↦ by
        ext i; fin_cases i <;> simp [swapCoordFun_apply, Complex.real_smul]
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp [swapCoordFun_apply]
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp [swapCoordFun_apply] }
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_two, swapCoordFun_apply, add_comm]

@[simp]
theorem swapCoordIso_apply (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    swapCoordIso x i = if i = 0 then x 1 else x 0 :=
  swapCoordFun_apply x i

private theorem swapCoordIso_lensRotation (p : ℕ) [NeZero p] (q : (ZMod p)ˣ)
    (a : Multiplicative (ZMod p)) (x : EuclideanSpace ℂ (Fin 2)) :
    swapCoordIso (lensRotation p ![1, q] a x) =
      lensRotation p ![1, q⁻¹] (Multiplicative.ofAdd ((q : ZMod p) * a.toAdd))
        (swapCoordIso x) := by
  ext i
  fin_cases i
  · simp [swapCoordIso_apply, lensRotation_apply]
  · simp only [Fin.mk_one, swapCoordIso_apply, one_ne_zero, ↓reduceIte,
      lensRotation_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      toAdd_ofAdd, Units.val_one, one_mul]
    rw [← mul_assoc, Units.inv_mul, one_mul]

/-- Coordinate-exchange analytic diffeomorphism `L(p, q) ≃ₘ^ω⟮𝓡 3, 𝓡 3⟯ L(p, q⁻¹)` induced by
`(z₁, z₂) ↦ (z₂, z₁)` on `S³`. -/
def lensInvDiffeomorph (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) :
    LensSpace3 p q ≃ₘ^ω⟮𝓡 3, 𝓡 3⟯ LensSpace3 p q⁻¹ where
  toFun := LensSpace.lift p ![1, q]
    (fun x ↦ LensSpace.mk p ![1, q⁻¹] (swapCoordIso.unitSphereEquiv x))
    (fun a x ↦ by
      rw [LensSpace.mk_eq_mk_iff]
      refine ⟨Multiplicative.ofAdd ((q : ZMod p) * a.toAdd), ?_⟩
      rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
        LinearIsometryEquiv.coe_unitSphereEquiv_apply,
        LinearIsometryEquiv.coe_smul_unitSphere]
      exact (swapCoordIso_lensRotation p q a x.1).symm)
  invFun := LensSpace.lift p ![1, q⁻¹]
    (fun x ↦ LensSpace.mk p ![1, q] (swapCoordIso.unitSphereEquiv x))
    (fun a x ↦ by
      rw [LensSpace.mk_eq_mk_iff]
      refine ⟨Multiplicative.ofAdd (((q⁻¹ : (ZMod p)ˣ) : ZMod p) * a.toAdd), ?_⟩
      rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
        LinearIsometryEquiv.coe_unitSphereEquiv_apply,
        LinearIsometryEquiv.coe_smul_unitSphere]
      have h := swapCoordIso_lensRotation p q⁻¹ a x.1
      rw [inv_inv] at h
      exact h.symm)
  left_inv y := by
    induction y using LensSpace.inductionOn with
    | h x =>
      simp only [LensSpace.lift_mk]
      congr 1
      apply Subtype.ext
      simp only [LinearIsometryEquiv.coe_unitSphereEquiv_apply]
      ext i; fin_cases i <;> simp [swapCoordIso_apply]
  right_inv y := by
    induction y using LensSpace.inductionOn with
    | h x =>
      simp only [LensSpace.lift_mk]
      congr 1
      apply Subtype.ext
      simp only [LinearIsometryEquiv.coe_unitSphereEquiv_apply]
      ext i; fin_cases i <;> simp [swapCoordIso_apply]
  contMDiff_toFun := by
    rw [← (TauCeti.LensSpace.isLocalDiffeomorph_mk p ![1, q] (n := 3)).contMDiff_comp_iff
      (TauCeti.LensSpace.mk_surjective p ![1, q]) le_rfl]
    exact ((TauCeti.LensSpace.isLocalDiffeomorph_mk p ![1, q⁻¹] (n := 3)).contMDiff.comp
      (swapCoordIso.contMDiff_unitSphereEquiv (n := 3) (k := 3))).congr
      fun x ↦ LensSpace.lift_mk p ![1, q] _ _ x
  contMDiff_invFun := by
    rw [← (TauCeti.LensSpace.isLocalDiffeomorph_mk p ![1, q⁻¹] (n := 3)).contMDiff_comp_iff
      (TauCeti.LensSpace.mk_surjective p ![1, q⁻¹]) le_rfl]
    exact ((TauCeti.LensSpace.isLocalDiffeomorph_mk p ![1, q] (n := 3)).contMDiff.comp
      (swapCoordIso.contMDiff_unitSphereEquiv (n := 3) (k := 3))).congr
      fun x ↦ LensSpace.lift_mk p ![1, q⁻¹] _ _ x

@[simp]
theorem lensInvDiffeomorph_mk (p : ℕ) [NeZero p] (q : (ZMod p)ˣ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    lensInvDiffeomorph p q (LensSpace.mk p ![1, q] x) =
      LensSpace.mk p ![1, q⁻¹] (swapCoordIso.unitSphereEquiv x) :=
  LensSpace.lift_mk p ![1, q] _ _ x

/-- Coordinate-exchange homeomorphism `L(p, q) ≃ₜ L(p, q⁻¹)` induced by `(z₁, z₂) ↦ (z₂, z₁)`. -/
def lensInvHomeomorph (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) :
    LensSpace3 p q ≃ₜ LensSpace3 p q⁻¹ :=
  (lensInvDiffeomorph p q).toHomeomorph

theorem lensInvHomeomorph_def (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) :
    lensInvHomeomorph p q = (lensInvDiffeomorph p q).toHomeomorph :=
  (rfl)

theorem lensInvDiffeomorph_t2LensAct (p : ℕ) [NeZero p] (q : (ZMod p)ˣ)
    (g : CoordTorus2) (y : LensSpace3 p q) :
    lensInvDiffeomorph p q (t2LensAct p q g y) =
      t2LensAct p q⁻¹ (g.2, g.1) (lensInvDiffeomorph p q y) := by
  induction y using LensSpace.inductionOn with
  | h x =>
    rw [t2LensAct_mk, lensInvDiffeomorph_mk, lensInvDiffeomorph_mk, t2LensAct_mk]
    congr 1
    apply Subtype.ext
    simp only [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
      LinearIsometryEquiv.coe_smul_unitSphere]
    ext i; fin_cases i <;> simp [swapCoordIso_apply, t2SphereIso_apply]

theorem lensInvHomeomorph_t2LensAct (p : ℕ) [NeZero p] (q : (ZMod p)ˣ)
    (g : CoordTorus2) (y : LensSpace3 p q) :
    lensInvHomeomorph p q (t2LensAct p q g y) =
      t2LensAct p q⁻¹ (g.2, g.1) (lensInvHomeomorph p q y) :=
  lensInvDiffeomorph_t2LensAct p q g y

/-! ### The spin group `Spin(2)`, double cover `Spin(2) → SO(2)`, and spin-Fourier characters -/

/-- The compact spin group `Spin(2) = Spin(realCliffordForm 2 0)`. -/
abbrev Spin2 : Type :=
  CliffordAlgebra.realCliffordSpinGroupZero 2

/-- The nontrivial central element `-1 ∈ Spin(2)` generating the double-cover kernel. -/
def spin2NegOne : Spin2 :=
  spinGroup.negOne (realCliffordForm 2 0) (nondegenerate_realCliffordForm 2 0).ne_zero

theorem spin2NegOne_def : spin2NegOne =
    spinGroup.negOne (realCliffordForm 2 0) (nondegenerate_realCliffordForm 2 0).ne_zero :=
  (rfl)

/-- Topological group isomorphism `Spin(2) ≃ₜ* Circle`. -/
def spin2EquivCircle : Spin2 ≃ₜ* Circle :=
  CliffordAlgebra.realCliffordSpinTwoContinuousMulEquivCircle

theorem spin2EquivCircle_def :
    spin2EquivCircle = CliffordAlgebra.realCliffordSpinTwoContinuousMulEquivCircle :=
  (rfl)

/-- The fundamental character `u : Spin(2) →* Circle` of `Spin(2)`. -/
def spin2FundChar : Spin2 →* Circle :=
  spin2EquivCircle.toMonoidHom

theorem spin2FundChar_def : spin2FundChar = spin2EquivCircle.toMonoidHom := (rfl)

@[simp]
theorem spin2FundChar_symm (z : Circle) : spin2FundChar (spin2EquivCircle.symm z) = z :=
  spin2EquivCircle.apply_symm_apply z

/-- The spin double-cover projection `Spin(2) →* SO(2)`. -/
def spin2DoubleCover :
    Spin2 →* QuadraticMap.specialOrthogonalGroup (realCliffordForm 2 0) :=
  (CliffordAlgebra.realCliffordSpinDoubleCoverZero 2).rightHom

theorem spin2DoubleCover_def :
    spin2DoubleCover = (CliffordAlgebra.realCliffordSpinDoubleCoverZero 2).rightHom :=
  (rfl)

@[simp]
theorem spin2FundChar_negOne : spin2FundChar spin2NegOne = -1 := by
  have hker : spin2DoubleCover spin2NegOne = 1 := by
    rw [spin2DoubleCover, realCliffordSpinDoubleCoverZero_rightHom 2]
    exact MonoidHom.mem_ker.mp
      (spinGroup.negOne_mem_ker_spinToSpecialOrthogonal (realCliffordForm 2 0)
        (nondegenerate_realCliffordForm 2 0).ne_zero)
  have hsq : spin2FundChar spin2NegOne ^ 2 = 1 := by
    have h := realCliffordSpecialOrthogonalTwoContinuousMulEquivCircle_spinToSpecialOrthogonal
      spin2NegOne
    rw [← realCliffordSpinDoubleCoverZero_rightHom 2] at h
    change realCliffordSpecialOrthogonalTwoContinuousMulEquivCircle (spin2DoubleCover spin2NegOne) =
      spin2FundChar spin2NegOne ^ 2 at h
    rw [hker, map_one] at h
    exact h.symm
  have hne : spin2FundChar spin2NegOne ≠ 1 := by
    intro h1
    have hinj : spin2EquivCircle spin2NegOne = spin2EquivCircle 1 := by
      simpa [spin2FundChar] using h1
    exact spinGroup.negOne_ne_one _ _ (spin2EquivCircle.injective hinj)
  apply Circle.ext
  have hc : ((spin2FundChar spin2NegOne : ℂ) - 1) * ((spin2FundChar spin2NegOne : ℂ) + 1) = 0 := by
    have hsqc : (spin2FundChar spin2NegOne : ℂ) ^ 2 = 1 := by
      exact_mod_cast congrArg Subtype.val hsq
    linear_combination hsqc
  rcases mul_eq_zero.mp hc with h0 | h0
  · exfalso; apply hne; apply Circle.ext; exact sub_eq_zero.mp h0
  · simpa using eq_neg_of_add_eq_zero_left h0

theorem spin2DoubleCover_eq_sq (g : Spin2) :
    realCliffordSpecialOrthogonalTwoContinuousMulEquivCircle (spin2DoubleCover g) =
      spin2FundChar g ^ 2 := by
  have h := realCliffordSpecialOrthogonalTwoContinuousMulEquivCircle_spinToSpecialOrthogonal g
  rw [← realCliffordSpinDoubleCoverZero_rightHom 2] at h
  exact h

/-- The `n`-th spin weight space `E_n = { v ∈ E | ∀ g ∈ Spin(2), ρ(g) v = u(g)^n v }`
of a complex `Spin(2)`-representation `ρ`. -/
def spinWeightSpace {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ Spin2 E) (n : ℤ) : Submodule ℂ E where
  carrier := { v : E | ∀ g : Spin2, ρ g v = (spin2FundChar g : ℂ) ^ n • v }
  zero_mem' g := by simp
  add_mem' {x y} hx hy g := by simp [map_add, hx g, hy g, smul_add]
  smul_mem' c {x} hx g := by rw [map_smul, hx g, smul_comm]

theorem mem_spinWeightSpace_iff {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ Spin2 E) (n : ℤ) (v : E) :
    v ∈ spinWeightSpace ρ n ↔ ∀ g : Spin2, ρ g v = (spin2FundChar g : ℂ) ^ n • v :=
  Iff.rfl

private def spinRootOfUnity (N : ℕ) : Spin2 :=
  spin2EquivCircle.symm (Circle.exp (2 * Real.pi / N))

private theorem spin2FundChar_spinRootOfUnity (N : ℕ) :
    (spin2FundChar (spinRootOfUnity N) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / N) := by
  change (spin2EquivCircle (spin2EquivCircle.symm (Circle.exp (2 * Real.pi / N))) : ℂ) = _
  rw [spin2EquivCircle.apply_symm_apply, Circle.coe_exp]
  congr 1
  push_cast
  ring

private theorem weightVectors_linearIndependent {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ Spin2 E) {ι : Type*} [Finite ι]
    (w : ι → ℤ) (hw : Function.Injective w) (v : ι → E)
    (hv_mem : ∀ i, v i ∈ spinWeightSpace ρ (w i)) (hv_ne : ∀ i, v i ≠ 0) :
    LinearIndependent ℂ v := by
  classical
  cases nonempty_fintype ι
  rw [Fintype.linearIndependent_iff]
  intro c hc i₀
  let M : ℕ := Finset.univ.sup (fun i ↦ (w i).natAbs)
  let N : ℕ := 2 * M + 2
  let ζ : Spin2 := spinRootOfUnity N
  let zetaC : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hzeta_ne : zetaC ≠ 0 := Complex.exp_ne_zero _
  have hpow : ∀ (k : ℕ) (i : ι), ρ (ζ ^ k) (v i) = (zetaC ^ w i) ^ k • v i := by
    intro k i
    rw [map_pow, pow_apply_eq_iterate]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, hv_mem i ζ,
        spin2FundChar_spinRootOfUnity N, smul_smul, pow_succ]
  have hsum : ∀ k : ℕ, ∑ i : ι, (c i * (zetaC ^ w i) ^ k) • v i = 0 := by
    intro k
    have h0 := congrArg (ρ (ζ ^ k)) hc
    rw [map_zero, map_sum] at h0
    simpa only [map_smul, hpow k, smul_smul] using h0
  have havg : ∑ k ∈ Finset.range N,
      (zetaC ^ (-w i₀)) ^ k • (∑ i : ι, (c i * (zetaC ^ w i) ^ k) • v i) = 0 := by
    simp [hsum]
  simp_rw [Finset.smul_sum] at havg
  rw [Finset.sum_comm] at havg
  have hterm : ∀ i : ι,
      ∑ k ∈ Finset.range N, (zetaC ^ (-w i₀)) ^ k • ((c i * (zetaC ^ w i) ^ k) • v i) =
        if i = i₀ then ((N : ℂ) * c i₀) • v i₀ else 0 := by
    intro i
    have hrew : ∀ k : ℕ,
        (zetaC ^ (-w i₀)) ^ k • ((c i * (zetaC ^ w i) ^ k) • v i) =
          (c i * (zetaC ^ (w i - w i₀)) ^ k) • v i := by
      intro k
      rw [smul_smul]
      congr 1
      calc (zetaC ^ (-w i₀)) ^ k * (c i * (zetaC ^ w i) ^ k)
          = c i * ((zetaC ^ (-w i₀)) ^ k * (zetaC ^ w i) ^ k) := by ring
        _ = c i * (zetaC ^ (-w i₀) * zetaC ^ w i) ^ k := by rw [← mul_pow]
        _ = c i * (zetaC ^ (w i - w i₀)) ^ k := by
          rw [← zpow_add₀ hzeta_ne, neg_add_eq_sub]
    simp_rw [hrew, ← Finset.sum_smul, ← Finset.mul_sum]
    split_ifs with hi
    · subst hi
      simp [nsmul_eq_mul, mul_comm]
    · have hdiff_ne : w i - w i₀ ≠ 0 := sub_ne_zero.mpr (hw.ne hi)
      have hdiff_lt : (w i - w i₀).natAbs < N := by
        have h1 : (w i).natAbs ≤ M := Finset.le_sup (f := fun j ↦ (w j).natAbs) (Finset.mem_univ i)
        have h2 : (w i₀).natAbs ≤ M :=
          Finset.le_sup (f := fun j ↦ (w j).natAbs) (Finset.mem_univ i₀)
        have h3 : (w i - w i₀).natAbs ≤ (w i).natAbs + (w i₀).natAbs :=
          Int.natAbs_sub_le _ _
        omega
      have hbase_ne : zetaC ^ (w i - w i₀) ≠ 1 := by
        intro h1
        rw [← Complex.exp_int_mul, Complex.exp_eq_one_iff] at h1
        obtain ⟨m, hm⟩ := h1
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hdiv : ((w i - w i₀ : ℤ) : ℂ) / N = (m : ℂ) := by
          apply mul_right_cancel₀ hpi
          calc ((w i - w i₀ : ℤ) : ℂ) / N * (2 * Real.pi * Complex.I)
              = ((w i - w i₀ : ℤ) : ℂ) * (2 * Real.pi * Complex.I / N) := by ring
            _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
        have hint : (w i - w i₀ : ℤ) = m * (N : ℤ) := by
          have hc' : ((w i - w i₀ : ℤ) : ℂ) = ((m * (N : ℤ) : ℤ) : ℂ) := by
            have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            calc ((w i - w i₀ : ℤ) : ℂ)
                = (((w i - w i₀ : ℤ) : ℂ) / N) * N := by field_simp
              _ = (m : ℂ) * N := by rw [hdiv]
              _ = ((m * (N : ℤ) : ℤ) : ℂ) := by push_cast; ring
          exact Int.cast_injective hc'
        have hdvd : (N : ℤ) ∣ (w i - w i₀) := ⟨m, by rw [mul_comm]; exact hint⟩
        have hle : N ≤ (w i - w i₀).natAbs :=
          Nat.le_of_dvd (Int.natAbs_pos.mpr hdiff_ne) (Int.natCast_dvd.mp hdvd)
        omega
      have hpowN : (zetaC ^ (w i - w i₀)) ^ N = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
          ← Complex.exp_nat_mul]
        have harg : (N : ℂ) * (2 * Real.pi * Complex.I / N) = 2 * Real.pi * Complex.I := by
          have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp
        rw [harg, Complex.exp_two_pi_mul_I, one_zpow]
      have hgeom : ∑ k ∈ Finset.range N, (zetaC ^ (w i - w i₀)) ^ k = 0 := by
        rw [geom_sum_eq hbase_ne, hpowN, sub_self, zero_div]
      rw [hgeom, mul_zero, zero_smul]
  have hite : ∀ i : ι, (if i = i₀ then ((N : ℂ) * c i₀) • v i₀ else 0) =
      (if i = i₀ then ((N : ℂ) * c i₀) • v i else 0) := by
    intro i; split_ifs with h <;> simp [h]
  simp_rw [hterm, hite, Finset.sum_ite_eq', Finset.mem_univ] at havg
  rcases smul_eq_zero.mp havg with hzero | hv0
  · have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp hzero).resolve_left hN0
  · exact absurd hv0 (hv_ne i₀)

/-- Finiteness of the set of nonzero spin weights of any finite-dimensional
`Spin(2)`-representation. -/
theorem finite_spinWeightSupport {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (ρ : Representation ℂ Spin2 E) :
    { n : ℤ | spinWeightSpace ρ n ≠ ⊥ }.Finite := by
  classical
  by_contra hinf
  have hinf' : { n : ℤ | spinWeightSpace ρ n ≠ ⊥ }.Infinite := hinf
  obtain ⟨s, hs_sub, hs_card⟩ :=
    hinf'.exists_subset_card_eq (Module.finrank ℂ E + 1)
  have hex : ∀ x : s, ∃ v : E, v ∈ spinWeightSpace ρ x.1 ∧ v ≠ 0 := by
    intro x
    have hne : spinWeightSpace ρ x.1 ≠ ⊥ := hs_sub x.2
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨v, hv_mem, hv_ne⟩
  choose v hv_mem hv_ne using hex
  have hli := weightVectors_linearIndependent ρ (fun x : s ↦ x.1) Subtype.val_injective
    v hv_mem hv_ne
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_coe, hs_card] at hle
  omega

/-- The finite set of integer weights appearing in a finite-dimensional
`Spin(2)`-representation `ρ`. -/
def spinWeightSupport {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ρ : Representation ℂ Spin2 E) : Finset ℤ :=
  (finite_spinWeightSupport ρ).toFinset

@[simp]
theorem mem_spinWeightSupport {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (ρ : Representation ℂ Spin2 E) (n : ℤ) :
    n ∈ spinWeightSupport ρ ↔ spinWeightSpace ρ n ≠ ⊥ :=
  Set.Finite.mem_toFinset _

/-- **Definition (Spin-Fourier character).** For a finite-dimensional complex
`Spin(2)`-representation `E`, its spin-Fourier character is
`χ_Spin(E; u) = ∑_{a ∈ ℤ} dim(E_a) u^a ∈ ℤ[u; u⁻¹]`. -/
def spinFourierChar {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ρ : Representation ℂ Spin2 E) : LaurentPolynomial ℤ :=
  ∑ n ∈ spinWeightSupport ρ,
    (Module.finrank ℂ (spinWeightSpace ρ n) : ℤ) • (LaurentPolynomial.T n : LaurentPolynomial ℤ)

theorem spinFourierChar_def {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ρ : Representation ℂ Spin2 E) :
    spinFourierChar ρ =
      ∑ n ∈ spinWeightSupport ρ,
        (Module.finrank ℂ (spinWeightSpace ρ n) : ℤ) •
          (LaurentPolynomial.T n : LaurentPolynomial ℤ) := (rfl)

@[simp]
theorem spinFourierChar_coeff {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ρ : Representation ℂ Spin2 E) (n : ℤ) :
    (spinFourierChar ρ).coeff n = (Module.finrank ℂ (spinWeightSpace ρ n) : ℤ) := by
  classical
  rw [spinFourierChar_def, AddMonoidAlgebra.coeff_sum, finsupp_finset_sum_apply]
  by_cases hn : n ∈ spinWeightSupport ρ
  · rw [Finset.sum_eq_single n]
    · rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, LaurentPolynomial.T_apply]
      split_ifs with h
      · simp
      · exact absurd rfl h
    · intro b _ hb
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, LaurentPolynomial.T_apply]
      split_ifs with h
      · exact absurd h hb
      · simp
    · intro hna; exact absurd hn hna
  · have hbot : spinWeightSpace ρ n = ⊥ := by
      simpa [mem_spinWeightSupport] using hn
    have hzero : ∀ b ∈ spinWeightSupport ρ,
        ((Module.finrank ℂ (spinWeightSpace ρ b) : ℤ) •
          (LaurentPolynomial.T b : LaurentPolynomial ℤ)).coeff n = 0 := by
      intro b hb
      have hbn : b ≠ n := fun h ↦ hn (h ▸ hb)
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, LaurentPolynomial.T_apply]
      split_ifs with h
      · exact absurd h hbn
      · simp
    rw [Finset.sum_eq_zero hzero, hbot, finrank_bot, Nat.cast_zero]

/-! ### Reflection-invariant ring and reduced spin-Fourier target `R̃_spin` -/

/-- The `Spin(2)` representation ring `R(Spin(2)) ≅ ℤ[u; u⁻¹]`. -/
abbrev RSpin : Type := LaurentPolynomial ℤ

/-- The reflection-invariant subring `R(Spin(2))^{ℤ/2} ⊂ ℤ[u; u⁻¹]`. -/
def RSpinInvariant : Subring RSpin where
  carrier := { f : RSpin | LaurentPolynomial.invert f = f }
  mul_mem' {a b} ha hb := by
    change LaurentPolynomial.invert (a * b) = a * b
    rw [map_mul]
    exact congrArg₂ (· * ·) ha hb
  one_mem' := map_one _
  add_mem' {a b} ha hb := by
    change LaurentPolynomial.invert (a + b) = a + b
    rw [map_add]
    exact congrArg₂ (· + ·) ha hb
  zero_mem' := map_zero _
  neg_mem' {a} ha := by
    change LaurentPolynomial.invert (-a) = -a
    rw [map_neg]
    exact congrArg Neg.neg ha

theorem mem_RSpinInvariant_iff (f : RSpin) :
    f ∈ RSpinInvariant ↔ ∀ n : ℤ, f.coeff (-n) = f.coeff n := by
  change LaurentPolynomial.invert f = f ↔ _
  rw [LaurentPolynomial.ext_iff]
  simp only [LaurentPolynomial.invert_apply]

/-- **Definition (Reduced spin-Fourier target).** The quotient
`R̃_spin = R(Spin(2))^{ℤ/2} / ℤ·1` of the reflection-invariant spin-character ring by the
trivial character. -/
abbrev RSpinReduced : Type :=
  RSpinInvariant ⧸ AddSubgroup.zmultiples (1 : RSpinInvariant)

/-- Quotient projection `R(Spin(2))^{ℤ/2} →+ R̃_spin`. -/
def toRSpinReduced : RSpinInvariant →+ RSpinReduced :=
  QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : RSpinInvariant))

theorem toRSpinReduced_def :
    toRSpinReduced = QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : RSpinInvariant)) :=
  (rfl)

theorem toRSpinReduced_eq_zero_iff (f : RSpinInvariant) :
    toRSpinReduced f = 0 ↔ ∃ c : ℤ, (f : RSpin) = C c := by
  rw [toRSpinReduced_def, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hc' := congrArg Subtype.val hc
    have hval : ((c • (1 : RSpinInvariant) : RSpinInvariant) : RSpin) = C c := by
      rw [zsmul_eq_mul, mul_one, Subring.coe_intCast]
      have hmap : C (c : ℤ) = ((c : ℤ) : RSpin) := map_intCast (C : ℤ →+* RSpin) c
      exact hmap.symm
    rw [hval] at hc'
    exact hc'.symm
  · rintro ⟨c, hc⟩
    refine ⟨c, Subtype.ext ?_⟩
    have hval : ((c • (1 : RSpinInvariant) : RSpinInvariant) : RSpin) = C c := by
      rw [zsmul_eq_mul, mul_one, Subring.coe_intCast]
      have hmap : C (c : ℤ) = ((c : ℤ) : RSpin) := map_intCast (C : ℤ →+* RSpin) c
      exact hmap.symm
    rw [hval]
    exact hc.symm

/-- The symmetric Laurent mode `A_n(u) = u^n + u^{-n}` for `n ≥ 1`. -/
def symMode (n : ℕ+) : RSpin :=
  T (n : ℤ) + T (-(n : ℤ))

theorem symMode_def (n : ℕ+) : symMode n = T (n : ℤ) + T (-(n : ℤ)) := (rfl)

@[simp]
theorem symMode_eval_one (n : ℕ+) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (symMode n) = 2 := by
  simp [symMode_def]

theorem symMode_mem_invariant (n : ℕ+) : symMode n ∈ RSpinInvariant := by
  rw [mem_RSpinInvariant_iff]
  intro m
  have h1 : (symMode n).coeff (-m) =
      (if (n : ℤ) = -m then 1 else 0) + (if -(n : ℤ) = -m then 1 else 0) := by
    rw [symMode_def, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
  have h2 : (symMode n).coeff m =
      (if (n : ℤ) = m then 1 else 0) + (if -(n : ℤ) = m then 1 else 0) := by
    rw [symMode_def, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
  rw [h1, h2, add_comm]
  congr 1
  · split_ifs with ha hb hc <;> first | rfl | omega
  · split_ifs with ha hb hc <;> first | rfl | omega

/-- The symmetric mode `A_n(u)` in `R(Spin(2))^{ℤ/2}`. -/
def symModeInv (n : ℕ+) : RSpinInvariant :=
  ⟨symMode n, symMode_mem_invariant n⟩

@[simp]
theorem symModeInv_coe (n : ℕ+) : (symModeInv n : RSpin) = symMode n := (rfl)

/-- The symmetric mode `A_n(u)` in the reduced spin-Fourier target `R̃_spin`. -/
def symModeRed (n : ℕ+) : RSpinReduced :=
  toRSpinReduced (symModeInv n)

theorem symModeRed_def (n : ℕ+) : symModeRed n = toRSpinReduced (symModeInv n) := (rfl)

private def intToPNat (z : ℤ) : ℕ+ := Nat.toPNat' z.toNat

private theorem coe_intToPNat {z : ℤ} (hz : 0 < z) : (intToPNat z : ℤ) = z := by
  have hpos : 0 < z.toNat := Int.lt_toNat.mpr hz
  have h1 : (intToPNat z : ℕ) = z.toNat := by
    change (Nat.toPNat' z.toNat : ℕ) = z.toNat
    rw [Nat.toPNat'_coe z.toNat]
    split_ifs
    rfl
  rw [h1, Int.toNat_of_nonneg (le_of_lt hz)]

private theorem intToPNat_natCast (n : ℕ+) : intToPNat (n : ℤ) = n := by
  apply PNat.eq
  exact Nat.cast_injective (coe_intToPNat (Nat.cast_pos.mpr n.2))

private def rspinCoeffPos (f : RSpinInvariant) : ℕ+ →₀ ℤ where
  support := (f.1.coeff.support.filter (fun z : ℤ ↦ 0 < z)).attach.image
    (fun z ↦ intToPNat z.1)
  toFun n := f.1.coeff (n : ℤ)
  mem_support_toFun n := by
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_filter, Finsupp.mem_support_iff]
    constructor
    · rintro ⟨z, ⟨hz, hpos⟩, hzn⟩
      rw [← hzn, coe_intToPNat hpos]
      exact hz
    · intro hne
      exact ⟨(n : ℤ), ⟨hne, Nat.cast_pos.mpr n.2⟩, intToPNat_natCast n⟩

private theorem rspinCoeffPos_apply (f : RSpinInvariant) (n : ℕ+) :
    rspinCoeffPos f n = f.1.coeff (n : ℤ) := (rfl)

private def rspinReducedToFinsupp : RSpinReduced →+ (ℕ+ →₀ ℤ) :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : RSpinInvariant))
    { toFun := rspinCoeffPos
      map_zero' := by ext n; simp [rspinCoeffPos_apply]
      map_add' := fun f g ↦ by
        ext n
        rw [rspinCoeffPos_apply, Finsupp.add_apply, rspinCoeffPos_apply, rspinCoeffPos_apply]
        change (f.1 + g.1).coeff (n : ℤ) = f.1.coeff (n : ℤ) + g.1.coeff (n : ℤ)
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] }
    (fun x hx ↦ by
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      ext n
      have hn : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr n.2.ne'
      have hval : ((k • (1 : RSpinInvariant) : RSpinInvariant) : RSpin) = C k := by
        rw [zsmul_eq_mul, mul_one, Subring.coe_intCast]
        have hmap : C (k : ℤ) = ((k : ℤ) : RSpin) := map_intCast (C : ℤ →+* RSpin) k
        exact hmap.symm
      change rspinCoeffPos (k • (1 : RSpinInvariant)) n = 0
      rw [rspinCoeffPos_apply, hval, LaurentPolynomial.C_apply]
      split_ifs with h
      · exact absurd h hn
      · rfl)

private def finsuppToRSpinInv (g : ℕ+ →₀ ℤ) : RSpinInvariant :=
  ∑ n ∈ g.support, g n • symModeInv n

private theorem finsuppToRSpinInv_coeff (g : ℕ+ →₀ ℤ) (m : ℤ) :
    (finsuppToRSpinInv g).1.coeff m =
      if 0 < m then g (intToPNat m)
      else if m < 0 then g (intToPNat (-m))
      else 0 := by
  classical
  have hval : (finsuppToRSpinInv g).1 = ∑ n ∈ g.support, g n • symMode n := by
    change ((∑ n ∈ g.support, g n • symModeInv n : RSpinInvariant) : RSpin) = _
    induction g.support using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change ((g a • symModeInv a : RSpinInvariant) : RSpin) +
        ((∑ x ∈ s, g x • symModeInv x : RSpinInvariant) : RSpin) = _
      rw [ih]
      rfl
  rw [hval, AddMonoidAlgebra.coeff_sum, finsupp_finset_sum_apply]
  have hterm : ∀ n ∈ g.support,
      (g n • symMode n).coeff m =
        (if (n : ℤ) = m then g n else 0) + (if -(n : ℤ) = m then g n else 0) := by
    intro n _
    rw [symMode_def, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      LaurentPolynomial.T_apply, LaurentPolynomial.T_apply, smul_eq_mul, mul_add]
    congr 1 <;> split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · let n₀ : ℕ+ := intToPNat (-m)
    have hn₀ : -(n₀ : ℤ) = m := by
      have : (n₀ : ℤ) = -m := coe_intToPNat (neg_pos.mpr hm)
      omega
    have h1 : ∑ n ∈ g.support, (if (n : ℤ) = m then g n else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      have hb : (0 : ℤ) < (b : ℕ) := Int.natCast_pos.mpr b.2
      have hne : (b : ℤ) ≠ m := by omega
      simp [hne]
    have h2 : ∑ n ∈ g.support, (if -(n : ℤ) = m then g n else 0) = g n₀ := by
      by_cases hmem : n₀ ∈ g.support
      · rw [Finset.sum_eq_single n₀]
        · simp [hn₀]
        · intro b _ hb
          have hne : -(b : ℤ) ≠ m := fun h ↦
            hb (PNat.eq (Nat.cast_injective (neg_inj.mp (h.trans hn₀.symm))))
          simp [hne]
        · intro hna; exact absurd hmem hna
      · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hmem]
        intro b hb
        have hne : -(b : ℤ) ≠ m := fun h ↦
          hmem (by
            convert hb
            exact PNat.eq (Nat.cast_injective (neg_inj.mp (hn₀.trans h.symm))))
        simp [hne]
    rw [h1, h2, zero_add]
    split_ifs <;> first | rfl | omega
  · have h1 : ∑ n ∈ g.support, (if (n : ℤ) = 0 then g n else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp
    have h2 : ∑ n ∈ g.support, (if -(n : ℤ) = 0 then g n else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp
    rw [h1, h2]
    simp
  · let n₀ : ℕ+ := intToPNat m
    have hn₀ : (n₀ : ℤ) = m := coe_intToPNat hm
    have h1 : ∑ n ∈ g.support, (if (n : ℤ) = m then g n else 0) = g n₀ := by
      by_cases hmem : n₀ ∈ g.support
      · rw [Finset.sum_eq_single n₀]
        · simp [hn₀]
        · intro b _ hb
          have hne : (b : ℤ) ≠ m := fun h ↦
            hb (PNat.eq (Nat.cast_injective (h.trans hn₀.symm)))
          simp [hne]
        · intro hna; exact absurd hmem hna
      · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hmem]
        intro b hb
        have hne : (b : ℤ) ≠ m := fun h ↦
          hmem (by convert hb; exact PNat.eq (Nat.cast_injective (hn₀.trans h.symm)))
        simp [hne]
    have h2 : ∑ n ∈ g.support, (if -(n : ℤ) = m then g n else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      have hb : (0 : ℤ) < (b : ℕ) := Int.natCast_pos.mpr b.2
      have hne : -(b : ℤ) ≠ m := by omega
      simp [hne]
    rw [h1, h2, add_zero]
    simp only [hm, ↓reduceIte]
    rfl

private def finsuppToRSpinReduced : (ℕ+ →₀ ℤ) →+ RSpinReduced where
  toFun g := toRSpinReduced (finsuppToRSpinInv g)
  map_zero' := by simp [finsuppToRSpinInv]
  map_add' g₁ g₂ := by
    rw [← map_add]
    congr 1
    apply Subtype.ext
    ext m
    change (finsuppToRSpinInv (g₁ + g₂)).1.coeff m =
      ((finsuppToRSpinInv g₁).1 + (finsuppToRSpinInv g₂).1).coeff m
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      finsuppToRSpinInv_coeff, finsuppToRSpinInv_coeff, finsuppToRSpinInv_coeff]
    split_ifs <;> simp

/-- **Free-abelian decomposition of `R̃_spin`.** The reduced spin-Fourier target `R̃_spin`
is canonically isomorphic to `ℕ+ →₀ ℤ` with basis `{A_n(u) : n ≥ 1}`. -/
def rspinReducedEquiv : RSpinReduced ≃+ (ℕ+ →₀ ℤ) where
  toFun := rspinReducedToFinsupp
  invFun := finsuppToRSpinReduced
  map_add' := rspinReducedToFinsupp.map_add
  left_inv x := by
    induction x using QuotientAddGroup.induction_on with
    | H f =>
      change toRSpinReduced (finsuppToRSpinInv (rspinCoeffPos f)) = toRSpinReduced f
      rw [← sub_eq_zero, ← map_sub]
      rw [toRSpinReduced, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_zmultiples_iff]
      refine ⟨-f.1.coeff 0, ?_⟩
      apply Subtype.ext
      ext m
      have hsym : f.1.coeff (-m) = f.1.coeff m := (mem_RSpinInvariant_iff f.1).mp f.2 m
      have hval : ((-f.1.coeff 0 • (1 : RSpinInvariant) : RSpinInvariant) : RSpin) =
          C (-f.1.coeff 0) := by
        rw [zsmul_eq_mul, mul_one, Subring.coe_intCast]
        have hmap : C (-f.1.coeff 0) = ((-f.1.coeff 0 : ℤ) : RSpin) :=
          map_intCast (C : ℤ →+* RSpin) (-f.1.coeff 0)
        exact hmap.symm
      have hsub : ((finsuppToRSpinInv (rspinCoeffPos f) - f : RSpinInvariant) : RSpin) =
          (finsuppToRSpinInv (rspinCoeffPos f)).1 - f.1 := (rfl)
      rw [hval, hsub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        finsuppToRSpinInv_coeff, LaurentPolynomial.C_apply]
      simp only [rspinCoeffPos_apply]
      rcases lt_trichotomy m 0 with hm | rfl | hm
      · have hcast : (intToPNat (-m) : ℤ) = -m := coe_intToPNat (neg_pos.mpr hm)
        have hm0 : m ≠ 0 := ne_of_lt hm
        have hnotpos : ¬ (0 < m) := not_lt.mpr (le_of_lt hm)
        rw [hcast, hsym]
        simp [hm0, hnotpos, hm]
      · simp
      · have hcast : (intToPNat m : ℤ) = m := coe_intToPNat hm
        have hm0 : m ≠ 0 := ne_of_gt hm
        rw [hcast]
        simp [hm0, hm]
  right_inv g := by
    ext n
    change rspinCoeffPos (finsuppToRSpinInv g) n = g n
    rw [rspinCoeffPos_apply, finsuppToRSpinInv_coeff, intToPNat_natCast]
    simp

@[simp]
theorem rspinReducedEquiv_symModeRed (n : ℕ+) :
    rspinReducedEquiv (symModeRed n) = Finsupp.single n 1 := by
  ext m
  change rspinCoeffPos (symModeInv n) m = Finsupp.single n 1 m
  rw [rspinCoeffPos_apply]
  have hcoeff : (symModeInv n).1.coeff (m : ℤ) =
      (if (n : ℤ) = m then 1 else 0) + (if -(n : ℤ) = m then 1 else 0) := by
    change (symMode n).coeff (m : ℤ) = _
    rw [symMode_def, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
  rw [hcoeff, Finsupp.single_apply]
  have hneg : -(n : ℤ) ≠ m := by
    intro h
    have hsum : ((n : ℕ) : ℤ) + ((m : ℕ) : ℤ) = 0 := by omega
    have hsumN : (n : ℕ) + (m : ℕ) = 0 := by exact_mod_cast hsum
    exact Nat.ne_of_gt (Nat.add_pos_left n.2 m) hsumN
  by_cases h : n = m
  · subst h
    simp [hneg]
  · have h' : (n : ℤ) ≠ m := fun hc ↦ h (PNat.eq (Nat.cast_injective hc))
    simp [h, h', hneg]

@[simp]
theorem rspinReducedEquiv_toRSpinReduced (f : RSpinInvariant) (n : ℕ+) :
    rspinReducedEquiv (toRSpinReduced f) n = (f : RSpin).coeff (n : ℤ) :=
  (rfl)

theorem symModeRed_injective : Function.Injective symModeRed := by
  intro m n h
  have h' := congrArg rspinReducedEquiv h
  rw [rspinReducedEquiv_symModeRed, rspinReducedEquiv_symModeRed] at h'
  exact Finsupp.single_left_injective one_ne_zero h'

theorem symModeRed_ne {m n : ℕ+} (h : m ≠ n) : symModeRed m ≠ symModeRed n :=
  symModeRed_injective.ne h

/-! ### Example and spin-cover target proposition (Section 2.1) -/

/-- **Example (The form of the first lens-space residues).**
The difference `A_1(u) - A_3(u)` evaluates to `0` at `u = 1` (ordinary dimension zero),
yet is nonzero in the reduced spin-Fourier target `R̃_spin`. -/
theorem example_L52_reduced_residue :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (symMode 1 - symMode 3) = 0 ∧
      symModeRed 1 - symModeRed 3 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · simp [map_sub]
  · exact sub_ne_zero.mpr (symModeRed_ne (by decide))

/-- Predicate asserting that every nonzero spin weight of a `Spin(2)`-representation `ρ` is odd. -/
def HasOddSpinWeights {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ρ : Representation ℂ Spin2 E) : Prop :=
  ∀ n : ℤ, n ∈ spinWeightSupport ρ → Odd n

theorem HasOddSpinWeights_def {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ρ : Representation ℂ Spin2 E) :
    HasOddSpinWeights ρ = ∀ n : ℤ, n ∈ spinWeightSupport ρ → Odd n := (rfl)

theorem HasOddSpinWeights_iff {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ρ : Representation ℂ Spin2 E) :
    HasOddSpinWeights ρ ↔ ∀ n : ℤ, n ∈ spinWeightSupport ρ → Odd n := Iff.rfl

/-- **Proposition (Spin-cover target for the lens-space Dirac computation).**
If a finite-dimensional complex `Spin(2)`-representation `E` decomposes as a direct sum of odd
spin weight spaces `E = ⨁_{a ∈ 2ℤ+1} E_a`, then:
1. `-1 ∈ Spin(2)` acts by `-Id` on `E` (so the action does not factor through `SO(2)` unless
   `E = 0`);
2. Every exponent in `χ_Spin(E; u)` is odd;
3. If `χ_Spin(E; u) ∈ R(Spin(2))^{ℤ/2}`, its reduced class `[χ_Spin(E; u)]_red ∈ R̃_spin`
   depends only on `χ_Spin(E; u)` modulo `ℤ·1`, and distinct symmetric mode combinations
   `A_m(u) - A_n(u)` remain distinct in `R̃_spin`. -/
theorem spin_cover_target_character {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (ρ : Representation ℂ Spin2 E)
    (hdecomp : DirectSum.IsInternal (fun n : spinWeightSupport ρ ↦ spinWeightSpace ρ n.1))
    (hodd : HasOddSpinWeights ρ) :
    (∀ v : E, ρ spin2NegOne v = -v) ∧
      (∀ n : ℤ, (spinFourierChar ρ).coeff n ≠ 0 → Odd n) ∧
      (∀ (hinv : spinFourierChar ρ ∈ RSpinInvariant),
        toRSpinReduced ⟨spinFourierChar ρ, hinv⟩ = 0 ↔
          ∃ c : ℤ, spinFourierChar ρ = C c) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro v
    obtain ⟨_, hsurj⟩ := hdecomp
    obtain ⟨f, rfl⟩ := hsurj v
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum, map_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hmem : (f n : E) ∈ spinWeightSpace ρ n.1 := (f n).2
    rw [(mem_spinWeightSpace_iff ρ n.1 (f n).1).mp hmem spin2NegOne, spin2FundChar_negOne]
    simp [(hodd n.1 n.2).neg_one_zpow]
  · intro n hn
    rw [spinFourierChar_coeff] at hn
    have hbot : spinWeightSpace ρ n ≠ ⊥ := by
      intro h0
      rw [h0, finrank_bot] at hn
      exact hn rfl
    exact hodd n ((mem_spinWeightSupport ρ n).mpr hbot)
  · intro hinv
    rw [toRSpinReduced, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have hc' := congrArg Subtype.val hc
      have hval : ((c • (1 : RSpinInvariant) : RSpinInvariant) : RSpin) = C c := by
        rw [zsmul_eq_mul, mul_one, Subring.coe_intCast]
        have hmap : C (c : ℤ) = ((c : ℤ) : RSpin) := map_intCast (C : ℤ →+* RSpin) c
        exact hmap.symm
      rw [hval] at hc'
      exact hc'.symm
    · rintro ⟨c, hc⟩
      refine ⟨c, Subtype.ext ?_⟩
      have hval : ((c • (1 : RSpinInvariant) : RSpinInvariant) : RSpin) = C c := by
        rw [zsmul_eq_mul, mul_one, Subring.coe_intCast]
        have hmap : C (c : ℤ) = ((c : ℤ) : RSpin) := map_intCast (C : ℤ →+* RSpin) c
        exact hmap.symm
      rw [hval]
      exact hc.symm

end Papers.arxiv_2606_06403
