module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Trybus, "Three-Dimensional Affine
   Spatial Logics", arXiv:2603.16308, https://arxiv.org/abs/2603.16308. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2603_16308.Language

import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Affine Transformations, Affine Equivalence, and Rational Affine Automorphisms

Formalizes the affine geometry definitions from Section 2 (`main.tex:195-204`) of Adam Trybus,
*"Three-Dimensional Affine Spatial Logics"* (`arXiv:2603.16308`), and constructs the group of
rational affine automorphisms of the spatial logic structure `Mⁿ = ⟨ROQ(ℝⁿ), conv, ≤⟩`.

## Main definitions
* `AffineEquivalent` / `AffineEquivalentTuple`: Affine equivalence of regions and `k`-tuples in
  `ROQ(ℝⁿ)` under real `AffineEquiv ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))`.
* `RatAffineEquiv n`: Invertible rational affine transformations `x ↦ A x + b` with
  `A ∈ GL_n(ℚ)` and `b ∈ ℚⁿ`.
* `RatAffineEquiv.toAffineEquiv` / `toHomeomorph` / `mapROQ` / `toSpatialEquiv`: Induced real
  affine equivalence, homeomorphism, Boolean algebra automorphism of `ROQ n`, and
  `FirstOrder.Language.Equiv` automorphism of `Mⁿ`.

## Main results
* `affineEquiv_iff_matrix_add`: Equivalence between Mathlib's
  `AffineEquiv ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))` and invertible matrix
  transformations `x ↦ A x + b` (`main.tex:197-201`).
* `RatAffineEquiv.realize_formula`: Every rational affine equivalence preserves satisfaction of
  all `L_{conv, ≤}`-formulas in `Mⁿ`.
-/

public section

namespace Papers.arxiv_2603_16308

open FirstOrder FirstOrder.Language Set Matrix

section RealAffine

variable {n : ℕ}

/-- Embed a rational point `p : Fin n → ℚ` into `EuclideanSpace ℝ (Fin n)`. -/
def ratPoint (p : Fin n → ℚ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => (p i : ℝ))

@[simp]
theorem ratPoint_apply (p : Fin n → ℚ) (i : Fin n) :
    ratPoint p i = (p i : ℝ) := by
  rfl

theorem ratDot_ratPoint (a p : Fin n → ℚ) :
    ratDot a (ratPoint p) = ((∑ i : Fin n, a i * p i : ℚ) : ℝ) := by
  rw [ratDot_eq_sum]
  push_cast
  rfl

/-- An `n`-dimensional affine transformation (`main.tex:197-201`) in Mathlib's canonical
`AffineEquiv` form corresponds precisely to `x ↦ A x + b` with an invertible real `n × n`
matrix `A` and translation vector `b ∈ ℝⁿ`. -/
theorem affineEquiv_iff_matrix_add
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    (∃ τ : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n), ∀ x, τ x = f x) ↔
      ∃ (A B : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)),
        A * B = 1 ∧ B * A = 1 ∧
        ∀ x, f x = WithLp.toLp 2 (A.mulVec (WithLp.ofLp x)) + b := by
  constructor
  · rintro ⟨τ, hτ⟩
    let e := EuclideanSpace.equiv (Fin n) ℝ
    let L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
      e.symm.toLinearEquiv.trans (τ.linear.trans e.toLinearEquiv)
    let A : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' L.toLinearMap
    let B : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' L.symm.toLinearMap
    refine ⟨A, B, τ 0, ?_, ?_, ?_⟩
    · have hcomp : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id := by
        ext v; simp
      rw [← LinearMap.toMatrix'_comp, hcomp, LinearMap.toMatrix'_id]
    · have hcomp : L.symm.toLinearMap.comp L.toLinearMap = LinearMap.id := by
        ext v; simp
      rw [← LinearMap.toMatrix'_comp, hcomp, LinearMap.toMatrix'_id]
    · intro x
      rw [← hτ x]
      have haff : τ x = τ.linear x + τ 0 := by
        have h := AffineEquiv.map_vadd τ (0 : EuclideanSpace ℝ (Fin n)) x
        rw [vadd_eq_add, add_zero, vadd_eq_add] at h
        exact h
      rw [haff]
      congr 1
      ext i
      have hmul : (A.mulVec (WithLp.ofLp x)) i = (L (WithLp.ofLp x)) i := by
        have hlin := congrArg (fun g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) => g (WithLp.ofLp x) i)
          (Matrix.toLin'_toMatrix' L.toLinearMap)
        exact hlin
      simpa [L, e] using hmul.symm
  · rintro ⟨A, B, b, hAB, hBA, hf⟩
    let e := EuclideanSpace.equiv (Fin n) ℝ
    let L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := A.mulVec
        map_add' := A.mulVec_add
        map_smul' := fun r v => by simp [A.mulVec_smul]
        invFun := B.mulVec
        left_inv := fun v => by simp [Matrix.mulVec_mulVec, hBA]
        right_inv := fun v => by simp [Matrix.mulVec_mulVec, hAB] }
    let Le : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      e.toLinearEquiv.trans (L.trans e.symm.toLinearEquiv)
    let τ : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
      Le.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin n)) b)
    refine ⟨τ, fun x => ?_⟩
    rw [hf x, add_comm]
    rfl

/-- Two regions in `ROQ(ℝⁿ)` are affine-equivalent if an `n`-dimensional real affine
transformation maps one onto the other (`main.tex:203`). -/
def AffineEquivalent {n : ℕ} (r r' : ROQ n) : Prop :=
  ∃ τ : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
    τ '' (r : Set (EuclideanSpace ℝ (Fin n))) = (r' : Set (EuclideanSpace ℝ (Fin n)))

/-- Two `k`-tuples of regions in `ROQ(ℝⁿ)` are affine-equivalent if a single `n`-dimensional real
affine transformation maps each component of the first tuple onto the corresponding component of
the second (`main.tex:203, 231`). -/
def AffineEquivalentTuple {n k : ℕ} (r r' : Fin k → ROQ n) : Prop :=
  ∃ τ : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
    ∀ i, τ '' (r i : Set (EuclideanSpace ℝ (Fin n))) = (r' i : Set (EuclideanSpace ℝ (Fin n)))

theorem affineEquivalent_refl (r : ROQ n) : AffineEquivalent r r :=
  ⟨AffineEquiv.refl ℝ _, by simp⟩

theorem affineEquivalent_symm {r r' : ROQ n} (h : AffineEquivalent r r') :
    AffineEquivalent r' r := by
  rcases h with ⟨τ, hτ⟩
  refine ⟨τ.symm, ?_⟩
  rw [← hτ, ← Set.image_comp]
  have hcomp : (⇑τ.symm ∘ ⇑τ) = id := funext (fun x => τ.symm_apply_apply x)
  rw [hcomp, Set.image_id]

theorem affineEquivalent_trans {r₁ r₂ r₃ : ROQ n}
    (h₁ : AffineEquivalent r₁ r₂) (h₂ : AffineEquivalent r₂ r₃) :
    AffineEquivalent r₁ r₃ := by
  rcases h₁ with ⟨τ₁, hτ₁⟩
  rcases h₂ with ⟨τ₂, hτ₂⟩
  refine ⟨τ₁.trans τ₂, ?_⟩
  change (⇑τ₂ ∘ ⇑τ₁) '' (r₁ : Set _) = (r₃ : Set _)
  rw [Set.image_comp, hτ₁, hτ₂]

theorem affineEquivalentTuple_refl {k : ℕ} (r : Fin k → ROQ n) : AffineEquivalentTuple r r :=
  ⟨AffineEquiv.refl ℝ _, fun _ => by simp⟩

theorem affineEquivalentTuple_symm {k : ℕ} {r r' : Fin k → ROQ n}
    (h : AffineEquivalentTuple r r') : AffineEquivalentTuple r' r := by
  rcases h with ⟨τ, hτ⟩
  refine ⟨τ.symm, fun i => ?_⟩
  rw [← hτ i, ← Set.image_comp]
  have hcomp : (⇑τ.symm ∘ ⇑τ) = id := funext (fun x => τ.symm_apply_apply x)
  rw [hcomp, Set.image_id]

theorem affineEquivalentTuple_trans {k : ℕ} {r₁ r₂ r₃ : Fin k → ROQ n}
    (h₁ : AffineEquivalentTuple r₁ r₂) (h₂ : AffineEquivalentTuple r₂ r₃) :
    AffineEquivalentTuple r₁ r₃ := by
  rcases h₁ with ⟨τ₁, hτ₁⟩
  rcases h₂ with ⟨τ₂, hτ₂⟩
  refine ⟨τ₁.trans τ₂, fun i => ?_⟩
  change (⇑τ₂ ∘ ⇑τ₁) '' (r₁ i : Set _) = (r₃ i : Set _)
  rw [Set.image_comp, hτ₁ i, hτ₂ i]

/-- `AffineEquivalentTuple` on `1`-tuples implies `AffineEquivalent` of the entries. -/
theorem affineEquivalent_of_tuple_fin1 {r₁ r₂ : ROQ n}
    (h : AffineEquivalentTuple ![r₁] ![r₂]) : AffineEquivalent r₁ r₂ := by
  rcases h with ⟨τ, hτ⟩
  exact ⟨τ, hτ 0⟩

end RealAffine

section RationalAffine

/-- An invertible rational affine transformation `x ↦ A x + b` on `ℝⁿ`. -/
@[ext]
structure RatAffineEquiv (n : ℕ) where
  /-- Invertible rational `n × n` matrix `A`. -/
  mat : Matrix (Fin n) (Fin n) ℚ
  /-- Rational inverse matrix `A⁻¹`. -/
  invMat : Matrix (Fin n) (Fin n) ℚ
  /-- Left-inverse identity `A⁻¹ A = I`. -/
  inv_mul : invMat * mat = 1
  /-- Right-inverse identity `A A⁻¹ = I`. -/
  mul_inv : mat * invMat = 1
  /-- Rational translation vector `b`. -/
  trans : Fin n → ℚ

namespace RatAffineEquiv

variable {n : ℕ}

/-- Identity rational affine transformation. -/
def refl (n : ℕ) : RatAffineEquiv n where
  mat := 1
  invMat := 1
  inv_mul := Matrix.mul_one 1
  mul_inv := Matrix.mul_one 1
  trans := 0

/-- Inverse of a rational affine transformation. -/
def symm (τ : RatAffineEquiv n) : RatAffineEquiv n where
  mat := τ.invMat
  invMat := τ.mat
  inv_mul := τ.mul_inv
  mul_inv := τ.inv_mul
  trans := -(τ.invMat.mulVec τ.trans)

/-- Composition `τ₂ ∘ τ₁` (in diagrammatic order `τ₁.comp τ₂` applies `τ₁` then `τ₂`). -/
def comp (τ₁ τ₂ : RatAffineEquiv n) : RatAffineEquiv n where
  mat := τ₂.mat * τ₁.mat
  invMat := τ₁.invMat * τ₂.invMat
  inv_mul := by
    calc (τ₁.invMat * τ₂.invMat) * (τ₂.mat * τ₁.mat)
        = τ₁.invMat * (τ₂.invMat * τ₂.mat) * τ₁.mat := by simp [Matrix.mul_assoc]
      _ = τ₁.invMat * 1 * τ₁.mat := by rw [τ₂.inv_mul]
      _ = 1 := by simp [τ₁.inv_mul]
  mul_inv := by
    calc (τ₂.mat * τ₁.mat) * (τ₁.invMat * τ₂.invMat)
        = τ₂.mat * (τ₁.mat * τ₁.invMat) * τ₂.invMat := by simp [Matrix.mul_assoc]
      _ = τ₂.mat * 1 * τ₂.invMat := by rw [τ₁.mul_inv]
      _ = 1 := by simp [τ₂.mul_inv]
  trans := τ₂.mat.mulVec τ₁.trans + τ₂.trans

/-- Action of a rational affine transformation on rational points `ℚⁿ`. -/
def applyRat (τ : RatAffineEquiv n) (p : Fin n → ℚ) : Fin n → ℚ :=
  τ.mat.mulVec p + τ.trans

/-- The real matrix obtained by casting entries of `τ.mat` from `ℚ` to `ℝ`. -/
def realMat (τ : RatAffineEquiv n) : Matrix (Fin n) (Fin n) ℝ :=
  τ.mat.map ((↑) : ℚ → ℝ)

/-- The real inverse matrix obtained by casting entries of `τ.invMat` from `ℚ` to `ℝ`. -/
def realInvMat (τ : RatAffineEquiv n) : Matrix (Fin n) (Fin n) ℝ :=
  τ.invMat.map ((↑) : ℚ → ℝ)

theorem realInvMat_mul_realMat (τ : RatAffineEquiv n) :
    τ.realInvMat * τ.realMat = 1 := by
  ext i j
  have hij := congrFun (congrFun τ.inv_mul i) j
  have hcast := congrArg ((↑) : ℚ → ℝ) hij
  by_cases h : i = j
  · subst h; simpa [realInvMat, realMat, Matrix.mul_apply, Matrix.one_apply] using hcast
  · simpa [realInvMat, realMat, Matrix.mul_apply, Matrix.one_apply, h] using hcast

theorem realMat_mul_realInvMat (τ : RatAffineEquiv n) :
    τ.realMat * τ.realInvMat = 1 := by
  ext i j
  have hij := congrFun (congrFun τ.mul_inv i) j
  have hcast := congrArg ((↑) : ℚ → ℝ) hij
  by_cases h : i = j
  · subst h; simpa [realInvMat, realMat, Matrix.mul_apply, Matrix.one_apply] using hcast
  · simpa [realInvMat, realMat, Matrix.mul_apply, Matrix.one_apply, h] using hcast

/-- The underlying real `AffineEquiv` induced by a rational affine transformation. -/
noncomputable def toAffineEquiv (τ : RatAffineEquiv n) :
    EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := τ.realMat.mulVec
      map_add' := τ.realMat.mulVec_add
      map_smul' := fun r v => by simp [τ.realMat.mulVec_smul]
      invFun := τ.realInvMat.mulVec
      left_inv := fun v => by simp [Matrix.mulVec_mulVec, τ.realInvMat_mul_realMat]
      right_inv := fun v => by simp [Matrix.mulVec_mulVec, τ.realMat_mul_realInvMat] }
  let Le : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    e.toLinearEquiv.trans (L.trans e.symm.toLinearEquiv)
  Le.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin n)) (ratPoint τ.trans))

theorem toAffineEquiv_apply (τ : RatAffineEquiv n) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    τ.toAffineEquiv x i = (∑ j : Fin n, (τ.mat i j : ℝ) * x j) + (τ.trans i : ℝ) := by
  change (ratPoint τ.trans + WithLp.toLp 2 (τ.realMat.mulVec (WithLp.ofLp x))) i = _
  rw [PiLp.add_apply, ratPoint_apply, add_comm]
  simp [realMat, Matrix.mulVec, dotProduct]

theorem toAffineEquiv_symm_eq (τ : RatAffineEquiv n) :
    τ.toAffineEquiv.symm = τ.symm.toAffineEquiv := by
  apply AffineEquiv.ext
  intro x
  apply τ.toAffineEquiv.injective
  rw [AffineEquiv.apply_symm_apply]
  ext j
  rw [toAffineEquiv_apply]
  have hsym : ∀ k, τ.symm.toAffineEquiv x k =
      (∑ l : Fin n, (τ.invMat k l : ℝ) * x l) -
        ∑ l : Fin n, (τ.invMat k l : ℝ) * (τ.trans l : ℝ) := by
    intro k
    rw [toAffineEquiv_apply]
    simp only [symm, Pi.neg_apply, Rat.cast_neg, sub_eq_add_neg]
    congr 2
    simp [Matrix.mulVec, dotProduct]
  simp_rw [hsym, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have h1 : (∑ k : Fin n, ∑ l : Fin n, (τ.mat j k : ℝ) * ((τ.invMat k l : ℝ) * x l)) = x j := by
    rw [Finset.sum_comm]
    have hmul : ∀ l, ∑ k : Fin n, (τ.mat j k : ℝ) * (τ.invMat k l : ℝ) =
        if j = l then 1 else 0 := by
      intro l
      have hij := congrFun (congrFun τ.realMat_mul_realInvMat j) l
      simpa [realMat, realInvMat, Matrix.mul_apply, Matrix.one_apply] using hij
    calc ∑ l : Fin n, ∑ k : Fin n, (τ.mat j k : ℝ) * ((τ.invMat k l : ℝ) * x l)
        = ∑ l : Fin n, (∑ k : Fin n, (τ.mat j k : ℝ) * (τ.invMat k l : ℝ)) * x l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ l : Fin n, (if j = l then (1 : ℝ) else 0) * x l := by
          refine Finset.sum_congr rfl fun l _ => by rw [hmul l]
      _ = x j := by simp
  have h2 :
      (∑ k : Fin n, ∑ l : Fin n, (τ.mat j k : ℝ) * ((τ.invMat k l : ℝ) * (τ.trans l : ℝ))) =
      (τ.trans j : ℝ) := by
    rw [Finset.sum_comm]
    have hmul : ∀ l, ∑ k : Fin n, (τ.mat j k : ℝ) * (τ.invMat k l : ℝ) =
        if j = l then 1 else 0 := by
      intro l
      have hij := congrFun (congrFun τ.realMat_mul_realInvMat j) l
      simpa [realMat, realInvMat, Matrix.mul_apply, Matrix.one_apply] using hij
    calc ∑ l : Fin n, ∑ k : Fin n, (τ.mat j k : ℝ) * ((τ.invMat k l : ℝ) * (τ.trans l : ℝ))
        = ∑ l : Fin n, (∑ k : Fin n, (τ.mat j k : ℝ) * (τ.invMat k l : ℝ)) * (τ.trans l : ℝ) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ l : Fin n, (if j = l then (1 : ℝ) else 0) * (τ.trans l : ℝ) := by
          refine Finset.sum_congr rfl fun l _ => by rw [hmul l]
      _ = (τ.trans j : ℝ) := by simp
  rw [h1, h2]
  ring

theorem toAffineEquiv_ratPoint (τ : RatAffineEquiv n) (p : Fin n → ℚ) :
    τ.toAffineEquiv (ratPoint p) = ratPoint (τ.applyRat p) := by
  ext i
  rw [toAffineEquiv_apply, ratPoint_apply]
  simp only [applyRat, Pi.add_apply, ratPoint_apply, Rat.cast_add, Matrix.mulVec, dotProduct,
    Rat.cast_sum, Rat.cast_mul]

/-- The homeomorphism on `ℝⁿ` induced by a rational affine transformation. -/
noncomputable def toHomeomorph (τ : RatAffineEquiv n) :
    EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) where
  toEquiv := τ.toAffineEquiv.toEquiv
  continuous_toFun := by
    have hlin : Continuous τ.toAffineEquiv.linear :=
      τ.toAffineEquiv.linear.toLinearMap.continuous_of_finiteDimensional
    have heq : τ.toAffineEquiv.toEquiv.toFun =
        fun x => τ.toAffineEquiv.linear x + τ.toAffineEquiv 0 := by
      funext x
      have h := AffineEquiv.map_vadd τ.toAffineEquiv (0 : EuclideanSpace ℝ (Fin n)) x
      rw [vadd_eq_add, add_zero, vadd_eq_add] at h
      exact h
    change Continuous τ.toAffineEquiv.toEquiv.toFun
    rw [heq]
    exact hlin.add continuous_const
  continuous_invFun := by
    have hlin : Continuous τ.toAffineEquiv.symm.linear :=
      τ.toAffineEquiv.symm.linear.toLinearMap.continuous_of_finiteDimensional
    have heq : τ.toAffineEquiv.toEquiv.invFun =
        fun x => τ.toAffineEquiv.symm.linear x + τ.toAffineEquiv.symm 0 := by
      funext x
      have h := AffineEquiv.map_vadd τ.toAffineEquiv.symm (0 : EuclideanSpace ℝ (Fin n)) x
      rw [vadd_eq_add, add_zero, vadd_eq_add] at h
      exact h
    change Continuous τ.toAffineEquiv.toEquiv.invFun
    rw [heq]
    exact hlin.add continuous_const

@[simp]
theorem coe_toHomeomorph (τ : RatAffineEquiv n) :
    (τ.toHomeomorph : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = τ.toAffineEquiv := by
  rfl

/-- Image of a rational open half-space under `τ : RatAffineEquiv n` is a rational open
half-space. -/
theorem mapHomeomorph_rationalHalfSpaceRO (τ : RatAffineEquiv n)
    (a : Fin n → ℚ) (ha : a ≠ 0) (c : ℚ) :
    ∃ (a' : Fin n → ℚ) (ha' : a' ≠ 0) (c' : ℚ),
      RegularOpen.mapHomeomorph τ.toHomeomorph (rationalHalfSpaceRO a ha c) =
        rationalHalfSpaceRO a' ha' c' := by
  let a' : Fin n → ℚ := τ.invMat.transpose.mulVec a
  let c' : ℚ := c + ∑ i : Fin n, a i * (τ.invMat.mulVec τ.trans) i
  have ha' : a' ≠ 0 := by
    intro hzero
    apply ha
    have hmul : τ.mat.transpose.mulVec a' = 0 := by rw [hzero, Matrix.mulVec_zero]
    have hid : τ.mat.transpose * τ.invMat.transpose = 1 := by
      rw [← Matrix.transpose_mul, τ.inv_mul, Matrix.transpose_one]
    rw [show a' = τ.invMat.transpose.mulVec a from rfl, Matrix.mulVec_mulVec, hid,
      Matrix.one_mulVec] at hmul
    exact hmul
  refine ⟨a', ha', c', ?_⟩
  apply SetLike.coe_injective
  rw [RegularOpen.coe_mapHomeomorph, coe_toHomeomorph, coe_rationalHalfSpaceRO,
    coe_rationalHalfSpaceRO]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_rationalHalfSpaceSet_iff]
    rw [mem_rationalHalfSpaceSet_iff] at hx
    have hdot : ratDot a' (τ.toAffineEquiv x) = ratDot a x +
        ((∑ i : Fin n, a i * (τ.invMat.mulVec τ.trans) i : ℚ) : ℝ) := by
      rw [ratDot_eq_sum, ratDot_eq_sum]
      simp_rw [toAffineEquiv_apply, mul_add, Finset.sum_add_distrib]
      congr 1
      · simp only [a', Matrix.mulVec, dotProduct, Matrix.transpose_apply, Rat.cast_sum,
          Rat.cast_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hstep : ∀ k : Fin n,
            (∑ j : Fin n, ∑ l : Fin n,
                (τ.invMat l j : ℝ) * (a l : ℝ) * ((τ.mat j k : ℝ) * x k)) =
              (a k : ℝ) * x k := by
          intro k
          rw [Finset.sum_comm]
          have hmul : ∀ l, ∑ j : Fin n, (τ.invMat l j : ℝ) * (τ.mat j k : ℝ) =
              if l = k then 1 else 0 := by
            intro l
            have hij := congrFun (congrFun τ.realInvMat_mul_realMat l) k
            simpa [realInvMat, realMat, Matrix.mul_apply, Matrix.one_apply] using hij
          calc ∑ l : Fin n, ∑ j : Fin n,
                  (τ.invMat l j : ℝ) * (a l : ℝ) * ((τ.mat j k : ℝ) * x k)
              = ∑ l : Fin n, (∑ j : Fin n, (τ.invMat l j : ℝ) * (τ.mat j k : ℝ)) *
                  ((a l : ℝ) * x k) := by
                refine Finset.sum_congr rfl fun l _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ l : Fin n, (if l = k then (1 : ℝ) else 0) * ((a l : ℝ) * x k) := by
                refine Finset.sum_congr rfl fun l _ => by rw [hmul l]
            _ = (a k : ℝ) * x k := by simp
        exact Finset.sum_congr rfl fun k _ => hstep k
      · simp only [a', Matrix.mulVec, dotProduct, Matrix.transpose_apply, Rat.cast_sum,
          Rat.cast_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => by ring
    rw [hdot]
    simp only [c', Rat.cast_add]
    linarith
  · intro hy
    rw [mem_rationalHalfSpaceSet_iff] at hy
    refine ⟨τ.toAffineEquiv.symm y, ?_, AffineEquiv.apply_symm_apply _ y⟩
    rw [mem_rationalHalfSpaceSet_iff, toAffineEquiv_symm_eq]
    have hdot : ratDot a (τ.symm.toAffineEquiv y) = ratDot a' y -
        ((∑ i : Fin n, a i * (τ.invMat.mulVec τ.trans) i : ℚ) : ℝ) := by
      rw [ratDot_eq_sum, ratDot_eq_sum]
      simp_rw [toAffineEquiv_apply, mul_add, Finset.sum_add_distrib]
      simp only [symm, Pi.neg_apply, Rat.cast_neg, mul_neg, Finset.sum_neg_distrib,
        ← sub_eq_add_neg]
      congr 1
      · simp only [a', Matrix.mulVec, dotProduct, Matrix.transpose_apply, Rat.cast_sum,
          Rat.cast_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => by ring
      · push_cast
        rfl
    rw [hdot]
    simp only [c', Rat.cast_add] at hy
    linarith

theorem mapHomeomorph_isROQ (τ : RatAffineEquiv n) {u : RegularOpen (EuclideanSpace ℝ (Fin n))}
    (hu : IsROQ u) : IsROQ (RegularOpen.mapHomeomorph τ.toHomeomorph u) := by
  induction hu with
  | halfSpace a ha c =>
    obtain ⟨a', ha', c', heq⟩ := τ.mapHomeomorph_rationalHalfSpaceRO a ha c
    rw [heq]
    exact .halfSpace a' ha' c'
  | bot =>
    rw [RegularOpen.mapHomeomorph_bot]
    exact .bot
  | top =>
    rw [RegularOpen.mapHomeomorph_top]
    exact .top
  | inf _ _ ih₁ ih₂ =>
    rw [RegularOpen.mapHomeomorph_inf]
    exact .inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ =>
    rw [RegularOpen.mapHomeomorph_sup]
    exact .sup ih₁ ih₂
  | compl _ ih =>
    rw [RegularOpen.mapHomeomorph_compl]
    exact .compl ih

/-- Action of a rational affine transformation on `ROQ n`. -/
noncomputable def mapROQ (τ : RatAffineEquiv n) (r : ROQ n) : ROQ n :=
  ⟨RegularOpen.mapHomeomorph τ.toHomeomorph r.toRegularOpen, τ.mapHomeomorph_isROQ r.isROQ'⟩

@[simp]
theorem coe_mapROQ (τ : RatAffineEquiv n) (r : ROQ n) :
    ((τ.mapROQ r : ROQ n) : Set (EuclideanSpace ℝ (Fin n))) =
      τ.toAffineEquiv '' (r : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [mapROQ, ROQ.coe_mk, RegularOpen.coe_mapHomeomorph, coe_toHomeomorph]
  rfl

theorem mapROQ_symm_apply (τ : RatAffineEquiv n) (r : ROQ n) :
    τ.symm.mapROQ (τ.mapROQ r) = r := by
  apply SetLike.coe_injective
  rw [coe_mapROQ, coe_mapROQ, ← toAffineEquiv_symm_eq, ← Set.image_comp]
  have hcomp : (⇑τ.toAffineEquiv.symm ∘ ⇑τ.toAffineEquiv) = id :=
    funext (fun x => τ.toAffineEquiv.symm_apply_apply x)
  rw [hcomp, Set.image_id]

theorem mapROQ_apply_symm (τ : RatAffineEquiv n) (r : ROQ n) :
    τ.mapROQ (τ.symm.mapROQ r) = r := by
  apply SetLike.coe_injective
  rw [coe_mapROQ, coe_mapROQ, ← toAffineEquiv_symm_eq, ← Set.image_comp]
  have hcomp : (⇑τ.toAffineEquiv ∘ ⇑τ.toAffineEquiv.symm) = id :=
    funext (fun x => τ.toAffineEquiv.apply_symm_apply x)
  rw [hcomp, Set.image_id]

theorem mapROQ_le_iff (τ : RatAffineEquiv n) (a b : ROQ n) :
    τ.mapROQ a ≤ τ.mapROQ b ↔ a ≤ b :=
  RegularOpen.mapHomeomorph_le_iff τ.toHomeomorph a.toRegularOpen b.toRegularOpen

theorem mapROQ_convex_iff (τ : RatAffineEquiv n) (r : ROQ n) :
    Convex ℝ ((τ.mapROQ r : ROQ n) : Set (EuclideanSpace ℝ (Fin n))) ↔
      Convex ℝ (r : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [coe_mapROQ]
  constructor
  · intro h
    have himg := h.affine_image τ.toAffineEquiv.symm.toAffineMap
    have heq : (τ.toAffineEquiv.symm.toAffineMap :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ''
        (τ.toAffineEquiv '' (r : Set _)) = (r : Set _) := by
      rw [← Set.image_comp]
      have hcomp : (⇑τ.toAffineEquiv.symm.toAffineMap ∘ ⇑τ.toAffineEquiv) = id :=
        funext (fun x => τ.toAffineEquiv.symm_apply_apply x)
      rw [hcomp, Set.image_id]
    simpa only [heq] using himg
  · intro h
    exact h.affine_image τ.toAffineEquiv.toAffineMap

theorem mapROQ_bot (τ : RatAffineEquiv n) : τ.mapROQ ⊥ = ⊥ :=
  ROQ.ext (RegularOpen.mapHomeomorph_bot τ.toHomeomorph)

theorem mapROQ_top (τ : RatAffineEquiv n) : τ.mapROQ ⊤ = ⊤ :=
  ROQ.ext (RegularOpen.mapHomeomorph_top τ.toHomeomorph)

theorem mapROQ_inf (τ : RatAffineEquiv n) (a b : ROQ n) :
    τ.mapROQ (a ⊓ b) = τ.mapROQ a ⊓ τ.mapROQ b :=
  ROQ.ext (RegularOpen.mapHomeomorph_inf τ.toHomeomorph a.toRegularOpen b.toRegularOpen)

theorem mapROQ_sup (τ : RatAffineEquiv n) (a b : ROQ n) :
    τ.mapROQ (a ⊔ b) = τ.mapROQ a ⊔ τ.mapROQ b :=
  ROQ.ext (RegularOpen.mapHomeomorph_sup τ.toHomeomorph a.toRegularOpen b.toRegularOpen)

theorem mapROQ_compl (τ : RatAffineEquiv n) (a : ROQ n) :
    τ.mapROQ aᶜ = (τ.mapROQ a)ᶜ :=
  ROQ.ext (RegularOpen.mapHomeomorph_compl τ.toHomeomorph a.toRegularOpen)

theorem mapROQ_boolTerm {m : ℕ} (τ : RatAffineEquiv n) (v : Fin m → ROQ n) (t : BoolTerm m) :
    τ.mapROQ (t.eval v) = t.eval (fun i => τ.mapROQ (v i)) :=
  BoolTerm.map_eval τ.mapROQ τ.mapROQ_bot τ.mapROQ_top τ.mapROQ_inf τ.mapROQ_sup
    τ.mapROQ_compl v t

/-- Every rational affine transformation induces a first-order `spatialLang`-automorphism of
`Mⁿ = ⟨ROQ(ℝⁿ), conv, ≤⟩`. -/
noncomputable def toSpatialEquiv (τ : RatAffineEquiv n) : ROQ n ≃[spatialLang] ROQ n where
  toFun := τ.mapROQ
  invFun := τ.symm.mapROQ
  left_inv := τ.mapROQ_symm_apply
  right_inv := τ.mapROQ_apply_symm
  map_fun' f := Empty.elim f
  map_rel' {k} R v := by
    cases R with
    | conv =>
      simpa only [Structure.RelMap, Function.comp_apply] using τ.mapROQ_convex_iff (v 0)
    | le =>
      simpa only [Structure.RelMap, Function.comp_apply] using τ.mapROQ_le_iff (v 0) (v 1)

/-- Rational affine transformations preserve satisfaction of all `L_{conv, ≤}`-formulas in `Mⁿ`. -/
theorem realize_formula {α : Type*} (τ : RatAffineEquiv n)
    (φ : spatialLang.Formula α) (v : α → ROQ n) :
    φ.Realize (fun i => τ.mapROQ (v i)) ↔ φ.Realize v :=
  StrongHomClass.realize_formula τ.toSpatialEquiv φ

/-- Two regions related by a `RatAffineEquiv` are affine-equivalent. -/
theorem affineEquivalent_mapROQ (τ : RatAffineEquiv n) (r : ROQ n) :
    AffineEquivalent r (τ.mapROQ r) :=
  ⟨τ.toAffineEquiv, (τ.coe_mapROQ r).symm⟩

/-- Pointwise application of `toHomeomorph` agrees with `toAffineEquiv`. -/
theorem toHomeomorph_apply (τ : RatAffineEquiv n) (x : EuclideanSpace ℝ (Fin n)) :
    τ.toHomeomorph x = τ.toAffineEquiv x := by
  rfl

/-- Matrix of the composition `τ₁.comp τ₂`. -/
theorem comp_mat (τ₁ τ₂ : RatAffineEquiv n) : (τ₁.comp τ₂).mat = τ₂.mat * τ₁.mat := by
  rfl

/-- Inverse matrix of the composition `τ₁.comp τ₂`. -/
theorem comp_invMat (τ₁ τ₂ : RatAffineEquiv n) : (τ₁.comp τ₂).invMat = τ₁.invMat * τ₂.invMat := by
  rfl

/-- Translation vector of the composition `τ₁.comp τ₂`. -/
theorem comp_trans (τ₁ τ₂ : RatAffineEquiv n) :
    (τ₁.comp τ₂).trans = τ₂.mat.mulVec τ₁.trans + τ₂.trans := by
  rfl

/-- Matrix of the inverse `τ.symm`. -/
theorem symm_mat (τ : RatAffineEquiv n) : τ.symm.mat = τ.invMat := by
  rfl

/-- Inverse matrix of the inverse `τ.symm`. -/
theorem symm_invMat (τ : RatAffineEquiv n) : τ.symm.invMat = τ.mat := by
  rfl

/-- Translation vector of the inverse `τ.symm`. -/
theorem symm_trans (τ : RatAffineEquiv n) : τ.symm.trans = -(τ.invMat.mulVec τ.trans) := by
  rfl

/-- Composition of rational affine equivalences acts by composition on `ROQ n`. -/
theorem comp_mapROQ (τ₁ τ₂ : RatAffineEquiv n) (r : ROQ n) :
    (τ₁.comp τ₂).mapROQ r = τ₂.mapROQ (τ₁.mapROQ r) := by
  apply SetLike.coe_injective
  rw [coe_mapROQ, coe_mapROQ, coe_mapROQ, ← Set.image_comp]
  congr 1
  funext x
  ext j
  simp only [Function.comp_apply, toAffineEquiv_apply, comp_mat, comp_trans, Pi.add_apply,
    Rat.cast_add]
  simp only [Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul, Finset.mul_sum,
    Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  rw [add_assoc]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- Two `k`-tuples related by a `RatAffineEquiv` are affine-equivalent. -/
theorem affineEquivalentTuple_mapROQ {k : ℕ} (τ : RatAffineEquiv n) (r : Fin k → ROQ n) :
    AffineEquivalentTuple r (fun i => τ.mapROQ (r i)) :=
  ⟨τ.toAffineEquiv, fun i => (τ.coe_mapROQ (r i)).symm⟩

end RatAffineEquiv

end RationalAffine

end Papers.arxiv_2603_16308
