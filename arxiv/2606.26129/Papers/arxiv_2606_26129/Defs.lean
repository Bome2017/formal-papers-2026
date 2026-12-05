module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl J. Kreder III, "Universal Hermitian
   Projective Calculus for CH2", arXiv:2606.26129, https://arxiv.org/abs/2606.26129. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26129/README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.StdBasis

/-!
# Core Definitions for the Universal Hermitian Projective Calculus for `CH^2`

This module defines the shared algebraic and geometric carriers for the Hermitian projective
calculus of complex hyperbolic two-space:

- Hermitian sesquilinear forms over fields with involution (`IsHermitianForm`) and scalar norm
  `scalarNorm`.
- Projective algebraic primitives (`pairNum`, `pairDen`, `gramDet2`, `pairInv`, `quadrance`,
  `polarSpread`, `tripleProduct`, `gramMatrix3`, `gramDet3`, `crossRatioNum`, `crossRatioDen`,
  `crossRatio`, `bisectorPoly`), Hermitian orthogonality (`hermOrth`, `hermOrthSubmodule`),
  and Hermitian-unitary transformations (`IsHermitianUnitary`).
- Signature `(2, 1)` complex Hermitian spaces (`HasSignature21`), projective strata (`VNeg`,
  `VNull`, `VPos`, `CH2`, `boundaryCH2`, `positivePoles`), complex geodesics (`complexGeodesic`),
  and boundary chains (`boundaryChain`).
- Concrete ball (`ballForm`) and Siegel (`siegelForm`) models together with Siegel null lifts
  (`siegelNullLift`, `siegelInfLift`).

## Main declarations

- `Papers.arxiv_2606_26129.IsHermitianForm`
- `Papers.arxiv_2606_26129.HasSignature21`
- `Papers.arxiv_2606_26129.pairInv`, `quadrance`, `polarSpread`, `tripleProduct`, `crossRatio`
- `Papers.arxiv_2606_26129.CH2`, `boundaryCH2`, `positivePoles`, `complexGeodesic`,
  `boundaryChain`
- `Papers.arxiv_2606_26129.ballForm`, `siegelForm`, `siegelNullLift`, `siegelInfLift`
-/

namespace Papers.arxiv_2606_26129

public section

section ProjectivizationAction

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Projectivized action of a linear equivalence `g : V ≃ₗ[K] V` on `ℙ K V`. -/
def projEquiv (g : V ≃ₗ[K] V) : Projectivization K V ≃ Projectivization K V where
  toFun := Projectivization.map g.toLinearMap g.injective
  invFun := Projectivization.map g.symm.toLinearMap g.symm.injective
  left_inv x := by
    induction x using Projectivization.ind with
    | h v hv =>
      change Projectivization.mk K (g.symm (g v)) _ = Projectivization.mk K v hv
      simp
  right_inv x := by
    induction x using Projectivization.ind with
    | h v hv =>
      change Projectivization.mk K (g (g.symm v)) _ = Projectivization.mk K v hv
      simp

@[simp]
theorem projEquiv_mk (g : V ≃ₗ[K] V) (v : V) (hv : v ≠ 0) :
    projEquiv g (Projectivization.mk K v hv) =
      Projectivization.mk K (g v) (g.map_ne_zero_iff.mpr hv) := by
  rfl

end ProjectivizationAction

section StarredField

variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]

/-- A sesquilinear form `h : V →ₗ[K] V →ₗ⋆[K] K` (linear in the first slot and conjugate-linear
in the second slot) is Hermitian if `star (h z w) = h w z` for all `z, w : V`. -/
def IsHermitianForm (h : V →ₗ[K] V →ₗ⋆[K] K) : Prop :=
  ∀ z w : V, star (h z w) = h w z

theorem isHermitianForm_iff (h : V →ₗ[K] V →ₗ⋆[K] K) :
    IsHermitianForm h ↔ ∀ z w : V, star (h z w) = h w z := by
  rfl

theorem IsHermitianForm.star_apply {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h) (z w : V) :
    star (h z w) = h w z :=
  hh z w

theorem IsHermitianForm.self_star {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h) (z : V) :
    star (h z z) = h z z :=
  hh z z

theorem IsHermitianForm.eq_zero_comm {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h) {z w : V} :
    h z w = 0 ↔ h w z = 0 := by
  constructor <;> intro h0
  · rw [← hh z w, h0, star_zero]
  · rw [← hh w z, h0, star_zero]

/-- The algebraic scalar norm `N(a) = a * star a` in a field with involution. -/
def scalarNorm (a : K) : K :=
  a * star a

theorem scalarNorm_def (a : K) : scalarNorm a = a * star a := by
  rfl

@[simp]
theorem scalarNorm_zero : scalarNorm (0 : K) = 0 := by
  simp [scalarNorm]

@[simp]
theorem scalarNorm_one : scalarNorm (1 : K) = 1 := by
  simp [scalarNorm]

theorem scalarNorm_mul (a b : K) : scalarNorm (a * b) = scalarNorm a * scalarNorm b := by
  simp only [scalarNorm, star_mul]
  ring

theorem scalarNorm_star (a : K) : scalarNorm (star a) = scalarNorm a := by
  simp only [scalarNorm, star_star, mul_comm]

theorem scalarNorm_star_self (a : K) : star (scalarNorm a) = scalarNorm a := by
  simp only [scalarNorm, star_mul, star_star]

/-- Pair numerator `P(z, w) = h(z, w) * h(w, z)`. -/
def pairNum (h : V →ₗ[K] V →ₗ⋆[K] K) (z w : V) : K :=
  h z w * h w z

theorem pairNum_def (h : V →ₗ[K] V →ₗ⋆[K] K) (z w : V) :
    pairNum h z w = h z w * h w z := by
  rfl

/-- Pair denominator `D(z, w) = h(z, z) * h(w, w)`. -/
def pairDen (h : V →ₗ[K] V →ₗ⋆[K] K) (z w : V) : K :=
  h z z * h w w

theorem pairDen_def (h : V →ₗ[K] V →ₗ⋆[K] K) (z w : V) :
    pairDen h z w = h z z * h w w := by
  rfl

/-- Two-point Hermitian Gram determinant `Δ_H(z, w) = h(z, z) * h(w, w) - h(z, w) * h(w, z)`. -/
def gramDet2 (h : V →ₗ[K] V →ₗ⋆[K] K) (z w : V) : K :=
  pairDen h z w - pairNum h z w

theorem gramDet2_def (h : V →ₗ[K] V →ₗ⋆[K] K) (z w : V) :
    gramDet2 h z w = h z z * h w w - h z w * h w z := by
  rfl

/-- Hermitian pair invariant `η_H(z, w) = (h(z, w) * h(w, z)) / (h(z, z) * h(w, w))`. -/
def pairInv (h : V →ₗ[K] V →ₗ⋆[K] K) (z w : V) : K :=
  pairNum h z w / pairDen h z w

theorem pairInv_def (h : V →ₗ[K] V →ₗ⋆[K] K) (z w : V) :
    pairInv h z w = (h z w * h w z) / (h z z * h w w) := by
  rfl

/-- Hermitian quadrance `q_H(z, w) = 1 - η_H(z, w)`. -/
def quadrance (h : V →ₗ[K] V →ₗ⋆[K] K) (z w : V) : K :=
  1 - pairInv h z w

theorem quadrance_def (h : V →ₗ[K] V →ₗ⋆[K] K) (z w : V) :
    quadrance h z w = 1 - pairInv h z w := by
  rfl

/-- Hermitian polar spread `S_H(p, q) = 1 - η_H(p, q) = q_H(p, q)` on polar vectors. -/
def polarSpread (h : V →ₗ[K] V →ₗ⋆[K] K) (p q : V) : K :=
  quadrance h p q

theorem polarSpread_def (h : V →ₗ[K] V →ₗ⋆[K] K) (p q : V) :
    polarSpread h p q = quadrance h p q := by
  rfl

/-- Hermitian triple product `T_H(z₁, z₂, z₃) = -h(z₁, z₂) * h(z₂, z₃) * h(z₃, z₁)`. -/
def tripleProduct (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) : K :=
  -(h z₁ z₂ * h z₂ z₃ * h z₃ z₁)

theorem tripleProduct_def (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) :
    tripleProduct h z₁ z₂ z₃ = -(h z₁ z₂ * h z₂ z₃ * h z₃ z₁) := by
  rfl

/-- Three-by-three Hermitian Gram matrix `(h(z_i, z_j))_{1 ≤ i, j ≤ 3}`. -/
def gramMatrix3 (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => h (![z₁, z₂, z₃] i) (![z₁, z₂, z₃] j)

@[simp]
theorem gramMatrix3_apply (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) (i j : Fin 3) :
    gramMatrix3 h z₁ z₂ z₃ i j = h (![z₁, z₂, z₃] i) (![z₁, z₂, z₃] j) := by
  rfl

/-- Three-point Hermitian Gram determinant `D₁₂₃ = det(h(z_i, z_j))`. -/
def gramDet3 (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) : K :=
  (gramMatrix3 h z₁ z₂ z₃).det

theorem gramDet3_def (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) :
    gramDet3 h z₁ z₂ z₃ = (gramMatrix3 h z₁ z₂ z₃).det := by
  rfl

/-- Cross-ratio numerator `N(a, b; c, d) = h(c, a) * h(d, b)`. -/
def crossRatioNum (h : V →ₗ[K] V →ₗ⋆[K] K) (a b c d : V) : K :=
  h c a * h d b

theorem crossRatioNum_def (h : V →ₗ[K] V →ₗ⋆[K] K) (a b c d : V) :
    crossRatioNum h a b c d = h c a * h d b := by
  rfl

/-- Cross-ratio denominator `D(a, b; c, d) = h(d, a) * h(c, b)`. -/
def crossRatioDen (h : V →ₗ[K] V →ₗ⋆[K] K) (a b c d : V) : K :=
  h d a * h c b

theorem crossRatioDen_def (h : V →ₗ[K] V →ₗ⋆[K] K) (a b c d : V) :
    crossRatioDen h a b c d = h d a * h c b := by
  rfl

/-- Hermitian cross ratio `X(a, b; c, d) = (h(c, a) * h(d, b)) / (h(d, a) * h(c, b))`. -/
def crossRatio (h : V →ₗ[K] V →ₗ⋆[K] K) (a b c d : V) : K :=
  crossRatioNum h a b c d / crossRatioDen h a b c d

theorem crossRatio_def (h : V →ₗ[K] V →ₗ⋆[K] K) (a b c d : V) :
    crossRatio h a b c d = (h c a * h d b) / (h d a * h c b) := by
  rfl

/-- Hermitian bisector polynomial
`B_{a,b}(x) = h(x, a) * h(a, x) * h(b, b) - h(x, b) * h(b, x) * h(a, a)`. -/
def bisectorPoly (h : V →ₗ[K] V →ₗ⋆[K] K) (a b x : V) : K :=
  h x a * h a x * h b b - h x b * h b x * h a a

theorem bisectorPoly_def (h : V →ₗ[K] V →ₗ⋆[K] K) (a b x : V) :
    bisectorPoly h a b x = h x a * h a x * h b b - h x b * h b x * h a a := by
  rfl

/-- The Hermitian orthogonal complement `p⊥ = {z : h(z, p) = 0}` of a vector `p`. -/
def hermOrth (h : V →ₗ[K] V →ₗ⋆[K] K) (p : V) : Submodule K V where
  carrier := {z | h z p = 0}
  add_mem' {x y} hx hy := by
    change h (x + y) p = 0
    have hx' : h x p = 0 := hx
    have hy' : h y p = 0 := hy
    rw [map_add, LinearMap.add_apply, hx', hy', add_zero]
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    change h (c • x) p = 0
    have hx' : h x p = 0 := hx
    rw [map_smul, LinearMap.smul_apply, hx', smul_zero]

@[simp]
theorem mem_hermOrth_iff (h : V →ₗ[K] V →ₗ⋆[K] K) (p z : V) :
    z ∈ hermOrth h p ↔ h z p = 0 := by
  rfl

/-- The Hermitian orthogonal complement `W⊥ = {z : ∀ w ∈ W, h(z, w) = 0}` of a submodule `W`. -/
def hermOrthSubmodule (h : V →ₗ[K] V →ₗ⋆[K] K) (W : Submodule K V) : Submodule K V where
  carrier := {z | ∀ w ∈ W, h z w = 0}
  add_mem' {x y} hx hy w hw := by
    have hx' : h x w = 0 := hx w hw
    have hy' : h y w = 0 := hy w hw
    rw [map_add, LinearMap.add_apply, hx', hy', add_zero]
  zero_mem' w _ := by simp
  smul_mem' c {x} hx w hw := by
    have hx' : h x w = 0 := hx w hw
    rw [map_smul, LinearMap.smul_apply, hx', smul_zero]

@[simp]
theorem mem_hermOrthSubmodule_iff (h : V →ₗ[K] V →ₗ⋆[K] K) (W : Submodule K V) (z : V) :
    z ∈ hermOrthSubmodule h W ↔ ∀ w ∈ W, h z w = 0 := by
  rfl

/-- A Hermitian-unitary map is an invertible `K`-linear equivalence `g : V ≃ₗ[K] V` preserving `h`.
-/
def IsHermitianUnitary (h : V →ₗ[K] V →ₗ⋆[K] K) (g : V ≃ₗ[K] V) : Prop :=
  ∀ z w : V, h (g z) (g w) = h z w

theorem isHermitianUnitary_iff (h : V →ₗ[K] V →ₗ⋆[K] K) (g : V ≃ₗ[K] V) :
    IsHermitianUnitary h g ↔ ∀ z w : V, h (g z) (g w) = h z w := by
  rfl

theorem isHermitianUnitary_refl (h : V →ₗ[K] V →ₗ⋆[K] K) :
    IsHermitianUnitary h (LinearEquiv.refl K V) :=
  fun _ _ => rfl

theorem IsHermitianUnitary.symm {h : V →ₗ[K] V →ₗ⋆[K] K} {g : V ≃ₗ[K] V}
    (hg : IsHermitianUnitary h g) : IsHermitianUnitary h g.symm := fun z w => by
  have := hg (g.symm z) (g.symm w)
  simpa using this.symm

theorem IsHermitianUnitary.trans {h : V →ₗ[K] V →ₗ⋆[K] K} {g₁ g₂ : V ≃ₗ[K] V}
    (h₁ : IsHermitianUnitary h g₁) (h₂ : IsHermitianUnitary h g₂) :
    IsHermitianUnitary h (g₁.trans g₂) := fun z w => by
  change h (g₂ (g₁ z)) (g₂ (g₁ w)) = h z w
  rw [h₂, h₁]

end StarredField

section ComplexSignature21

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The diagonal signature `(2, 1)` weights `(1, 1, -1)`. -/
def sig21Diag : Fin 3 → ℝ :=
  ![1, 1, -1]

@[simp]
theorem sig21Diag_zero : sig21Diag 0 = 1 := by
  rfl

@[simp]
theorem sig21Diag_one : sig21Diag 1 = 1 := by
  rfl

@[simp]
theorem sig21Diag_two : sig21Diag 2 = -1 := by
  rfl

/-- A complex Hermitian form `h` on `V` has signature `(2, 1)` if `h` is Hermitian and admits an
`h`-orthonormal basis `b : Fin 3 → V` with diagonal values `(1, 1, -1)`. -/
def HasSignature21 (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : Prop :=
  IsHermitianForm h ∧
    ∃ b : Module.Basis (Fin 3) ℂ V,
      ∀ i j : Fin 3, h (b i) (b j) = if i = j then (sig21Diag i : ℂ) else 0

theorem HasSignature21.isHermitian {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) :
    IsHermitianForm h :=
  hh.1

theorem IsHermitianForm.self_im_eq_zero {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    (z : V) : (h z z).im = 0 := by
  have hconj : starRingEnd ℂ (h z z) = h z z := hh z z
  have him : -(h z z).im = (h z z).im := by
    simpa [Complex.conj_im] using congrArg Complex.im hconj
  linarith

theorem IsHermitianForm.self_eq_ofReal {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    (z : V) : h z z = ((h z z).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [hh.self_im_eq_zero z]

theorem IsHermitianForm.pairNum_eq_normSq {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    (z w : V) : pairNum h z w = ((‖h z w‖ ^ 2 : ℝ) : ℂ) := by
  rw [pairNum_def, ← hh z w]
  have h1 : h z w * starRingEnd ℂ (h z w) = (Complex.normSq (h z w) : ℂ) :=
    Complex.mul_conj (h z w)
  rw [show star (h z w) = starRingEnd ℂ (h z w) from rfl, h1, Complex.normSq_eq_norm_sq]

theorem scalarNorm_complex (a : ℂ) : scalarNorm a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  rw [scalarNorm_def]
  have h1 : a * starRingEnd ℂ a = (Complex.normSq a : ℂ) := Complex.mul_conj a
  rw [show star a = starRingEnd ℂ a from rfl, h1, Complex.normSq_eq_norm_sq]

theorem HasSignature21.finrank_eq_three {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) :
    Module.finrank ℂ V = 3 := by
  rcases hh.2 with ⟨b, _⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

theorem HasSignature21.finiteDimensional {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h) :
    FiniteDimensional ℂ V := by
  rcases hh.2 with ⟨b, _⟩
  exact Module.Finite.of_basis b

/-- Evaluation of `h` in an adapted `(2, 1)`-orthonormal basis. -/
theorem apply_in_sig21_basis {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {b : Module.Basis (Fin 3) ℂ V}
    (hb : ∀ i j : Fin 3, h (b i) (b j) = if i = j then (sig21Diag i : ℂ) else 0) (z w : V) :
    h z w =
      b.repr z 0 * star (b.repr w 0) + b.repr z 1 * star (b.repr w 1) -
        b.repr z 2 * star (b.repr w 2) := by
  conv_lhs => rw [← b.sum_repr z, ← b.sum_repr w]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, map_smulₛₗ,
    smul_eq_mul, hb]
  simp [Fin.sum_univ_three, sig21Diag, sub_eq_add_neg]
  ring

theorem self_re_in_sig21_basis {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {b : Module.Basis (Fin 3) ℂ V}
    (hb : ∀ i j : Fin 3, h (b i) (b j) = if i = j then (sig21Diag i : ℂ) else 0) (z : V) :
    (h z z).re = ‖b.repr z 0‖ ^ 2 + ‖b.repr z 1‖ ^ 2 - ‖b.repr z 2‖ ^ 2 := by
  rw [apply_in_sig21_basis hb z z]
  have hm (i : Fin 3) : (b.repr z i * star (b.repr z i)).re = ‖b.repr z i‖ ^ 2 := by
    have h1 : b.repr z i * starRingEnd ℂ (b.repr z i) = (Complex.normSq (b.repr z i) : ℂ) :=
      Complex.mul_conj (b.repr z i)
    rw [show star (b.repr z i) = starRingEnd ℂ (b.repr z i) from rfl, h1, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  rw [Complex.sub_re, Complex.add_re, hm 0, hm 1, hm 2]

theorem HasSignature21.nondegenerate_left {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {z : V} (hz : ∀ w : V, h z w = 0) : z = 0 := by
  rcases hh.2 with ⟨b, hb⟩
  apply b.repr.injective
  ext i
  have hi := hz (b i)
  rw [apply_in_sig21_basis hb] at hi
  fin_cases i
  · simpa [Module.Basis.repr_self] using hi
  · simpa [Module.Basis.repr_self] using hi
  · simpa [Module.Basis.repr_self] using hi

theorem HasSignature21.nondegenerate_right {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {w : V} (hw : ∀ z : V, h z w = 0) : w = 0 :=
  hh.nondegenerate_left fun z => (hh.isHermitian.eq_zero_comm).mp (hw z)

/-- Gram matrix factorization `G(z₁, z₂, z₃) = M * diag(1, 1, -1) * M*` in an adapted basis. -/
theorem gramMatrix3_eq_mul_diag_conjTranspose {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    {b : Module.Basis (Fin 3) ℂ V}
    (hb : ∀ i j : Fin 3, h (b i) (b j) = if i = j then (sig21Diag i : ℂ) else 0)
    (z₁ z₂ z₃ : V) :
    let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i k => b.repr (![z₁, z₂, z₃] i) k
    gramMatrix3 h z₁ z₂ z₃ =
      M * Matrix.diagonal (fun k => (sig21Diag k : ℂ)) * M.conjTranspose := by
  intro M
  ext i j
  simp only [gramMatrix3_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
  rw [apply_in_sig21_basis hb]
  simp [M, Fin.sum_univ_three, sig21Diag, sub_eq_add_neg]

/-- In signature `(2, 1)`, the `3 × 3` Gram determinant equals `-‖det M‖²` in any adapted basis. -/
theorem gramDet3_eq_neg_norm_det_sq {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    {b : Module.Basis (Fin 3) ℂ V}
    (hb : ∀ i j : Fin 3, h (b i) (b j) = if i = j then (sig21Diag i : ℂ) else 0)
    (z₁ z₂ z₃ : V) :
    let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i k => b.repr (![z₁, z₂, z₃] i) k
    gramDet3 h z₁ z₂ z₃ = -((‖M.det‖ ^ 2 : ℝ) : ℂ) := by
  intro M
  rw [gramDet3_def, gramMatrix3_eq_mul_diag_conjTranspose hb z₁ z₂ z₃]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_conjTranspose]
  have hdiag : (∏ i : Fin 3, (sig21Diag i : ℂ)) = -1 := by
    simp [Fin.prod_univ_three, sig21Diag]
  rw [hdiag]
  have hmul : M.det * star M.det = ((‖M.det‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : M.det * starRingEnd ℂ M.det = (Complex.normSq M.det : ℂ) := Complex.mul_conj M.det
    rw [show star M.det = starRingEnd ℂ M.det from rfl, h1, Complex.normSq_eq_norm_sq]
  calc M.det * (-1) * star M.det = -(M.det * star M.det) := by ring
    _ = -((‖M.det‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]

/-- In signature `(2, 1)`, `Re(D₁₂₃) ≤ 0` and `Im(D₁₂₃) = 0`. -/
theorem HasSignature21.gramDet3_re_nonpos {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    (z₁ z₂ z₃ : V) : (gramDet3 h z₁ z₂ z₃).re ≤ 0 := by
  rcases hh.2 with ⟨b, hb⟩
  rw [gramDet3_eq_neg_norm_det_sq hb z₁ z₂ z₃]
  simp only [Complex.neg_re, Complex.ofReal_re]
  linarith [sq_nonneg ‖(Matrix.of fun i k => b.repr (![z₁, z₂, z₃] i) k).det‖]

theorem HasSignature21.gramDet3_im_eq_zero {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    (z₁ z₂ z₃ : V) : (gramDet3 h z₁ z₂ z₃).im = 0 := by
  rcases hh.2 with ⟨b, hb⟩
  rw [gramDet3_eq_neg_norm_det_sq hb z₁ z₂ z₃]
  simp only [Complex.neg_im, Complex.ofReal_im, neg_zero]

/-- In signature `(2, 1)`, `D₁₂₃ = 0` if and only if `z₁, z₂, z₃` are linearly dependent. -/
theorem HasSignature21.gramDet3_eq_zero_iff {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    (z₁ z₂ z₃ : V) :
    gramDet3 h z₁ z₂ z₃ = 0 ↔ ¬ LinearIndependent ℂ ![z₁, z₂, z₃] := by
  rcases hh.2 with ⟨b, hb⟩
  rw [gramDet3_eq_neg_norm_det_sq hb z₁ z₂ z₃]
  set M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i k => b.repr (![z₁, z₂, z₃] i) k
  have hzero : (-((‖M.det‖ ^ 2 : ℝ) : ℂ) = 0) ↔ M.det = 0 := by
    simp [neg_eq_zero]
  rw [hzero]
  have hli : LinearIndependent ℂ ![z₁, z₂, z₃] ↔ LinearIndependent ℂ (fun i => M i) := by
    have heq : (fun i => M i) = fun i => b.equivFun (![z₁, z₂, z₃] i) := by
      ext i k
      simp [M]
    rw [heq]
    exact (b.equivFun.toLinearMap.linearIndependent_iff_of_injOn
      b.equivFun.injective.injOn).symm
  rw [hli]
  constructor
  · intro hdet hrow
    have hdetT : M.transpose.det = 0 := by simpa [Matrix.det_transpose] using hdet
    rcases (Matrix.exists_mulVec_eq_zero_iff (M := M.transpose)).mpr hdetT with ⟨v, hv0, hMv⟩
    have hsum : ∑ i : Fin 3, v i • M i = 0 := by
      ext j
      have hj := congrFun hMv j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hj
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hj
    have hv_zero : ∀ i, v i = 0 := Fintype.linearIndependent_iff.mp hrow v hsum
    exact hv0 (funext hv_zero)
  · exact Matrix.det_eq_zero_of_not_linearIndependent_rows

/-- The negative vector stratum `V_- = {z : Re h(z, z) < 0}`. -/
def VNeg (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : Set V :=
  {z | (h z z).re < 0}

/-- The null vector stratum `V_0 = {z : z ≠ 0 ∧ h(z, z) = 0}`. -/
def VNull (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : Set V :=
  {z | z ≠ 0 ∧ h z z = 0}

/-- The positive vector stratum `V_+ = {z : 0 < Re h(z, z)}`. -/
def VPos (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : Set V :=
  {z | 0 < (h z z).re}

@[simp]
theorem mem_VNeg_iff (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (z : V) : z ∈ VNeg h ↔ (h z z).re < 0 := by
  rfl

@[simp]
theorem mem_VNull_iff (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (z : V) :
    z ∈ VNull h ↔ z ≠ 0 ∧ h z z = 0 := by
  rfl

@[simp]
theorem mem_VPos_iff (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (z : V) : z ∈ VPos h ↔ 0 < (h z z).re := by
  rfl

theorem ne_zero_of_mem_VNeg {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {z : V} (hz : z ∈ VNeg h) : z ≠ 0 := by
  intro h0; subst h0; simp at hz

theorem ne_zero_of_mem_VNull {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {z : V} (hz : z ∈ VNull h) : z ≠ 0 :=
  ((mem_VNull_iff h z).mp hz).1

theorem self_eq_zero_of_mem_VNull {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {z : V} (hz : z ∈ VNull h) :
    h z z = 0 :=
  ((mem_VNull_iff h z).mp hz).2

theorem ne_zero_of_mem_VPos {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {z : V} (hz : z ∈ VPos h) : z ≠ 0 := by
  intro h0; subst h0; simp at hz

theorem self_ne_zero_of_mem_VNeg {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {z : V} (hz : z ∈ VNeg h) :
    h z z ≠ 0 := by
  intro h0; rw [mem_VNeg_iff, h0] at hz; simp at hz

theorem self_ne_zero_of_mem_VPos {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {z : V} (hz : z ∈ VPos h) :
    h z z ≠ 0 := by
  intro h0; rw [mem_VPos_iff, h0] at hz; simp at hz

theorem smul_mem_VNeg {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h) {z : V}
    (hz : z ∈ VNeg h) {c : ℂ} (hc : c ≠ 0) : c • z ∈ VNeg h := by
  rw [mem_VNeg_iff] at hz ⊢
  have hsm : h (c • z) (c • z) = (c * starRingEnd ℂ c) * h z z := by
    rw [LinearMap.map_smul h c z, LinearMap.smul_apply, map_smulₛₗ, smul_eq_mul, smul_eq_mul]
    ring
  rw [hsm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hh.self_eq_ofReal z, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  exact mul_neg_of_pos_of_neg (by positivity) hz

theorem smul_mem_VPos {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h) {z : V}
    (hz : z ∈ VPos h) {c : ℂ} (hc : c ≠ 0) : c • z ∈ VPos h := by
  rw [mem_VPos_iff] at hz ⊢
  have hsm : h (c • z) (c • z) = (c * starRingEnd ℂ c) * h z z := by
    rw [LinearMap.map_smul h c z, LinearMap.smul_apply, map_smulₛₗ, smul_eq_mul, smul_eq_mul]
    ring
  rw [hsm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hh.self_eq_ofReal z, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  exact mul_pos (by positivity) hz

theorem smul_mem_VNull {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {z : V} (hz : z ∈ VNull h)
    {c : ℂ} (hc : c ≠ 0) : c • z ∈ VNull h := by
  rw [mem_VNull_iff] at hz ⊢
  refine ⟨smul_ne_zero hc hz.1, ?_⟩
  rw [LinearMap.map_smul h c z, LinearMap.smul_apply, map_smulₛₗ, hz.2, smul_zero, smul_zero]

/-- Projective interior `CH² = P(V_-)`. -/
def CH2 (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : Set (Projectivization ℂ V) :=
  {x | ∃ (z : V) (hz : z ≠ 0), x = Projectivization.mk ℂ z hz ∧ z ∈ VNeg h}

/-- Projective null boundary `∂CH² = P(V_0)`. -/
def boundaryCH2 (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : Set (Projectivization ℂ V) :=
  {x | ∃ (z : V) (hz : z ≠ 0), x = Projectivization.mk ℂ z hz ∧ z ∈ VNull h}

/-- Projective positive poles `P(V_+)`. -/
def positivePoles (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : Set (Projectivization ℂ V) :=
  {x | ∃ (z : V) (hz : z ≠ 0), x = Projectivization.mk ℂ z hz ∧ z ∈ VPos h}

theorem mk_mem_CH2_iff {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    {z : V} (hz : z ≠ 0) :
    Projectivization.mk ℂ z hz ∈ CH2 h ↔ z ∈ VNeg h := by
  constructor
  · rintro ⟨w, hw, heq, hneg⟩
    rw [Projectivization.mk_eq_mk_iff] at heq
    rcases heq with ⟨a, ha⟩
    rw [← ha]
    exact smul_mem_VNeg hh hneg a.ne_zero
  · intro hneg
    exact ⟨z, hz, rfl, hneg⟩

theorem mk_mem_boundaryCH2_iff {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    {z : V} (hz : z ≠ 0) :
    Projectivization.mk ℂ z hz ∈ boundaryCH2 h ↔ z ∈ VNull h := by
  constructor
  · rintro ⟨w, hw, heq, hnull⟩
    rw [Projectivization.mk_eq_mk_iff] at heq
    rcases heq with ⟨a, ha⟩
    rw [← ha]
    exact smul_mem_VNull hnull a.ne_zero
  · intro hnull
    exact ⟨z, hz, rfl, hnull⟩

theorem mk_mem_positivePoles_iff {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    {z : V} (hz : z ≠ 0) :
    Projectivization.mk ℂ z hz ∈ positivePoles h ↔ z ∈ VPos h := by
  constructor
  · rintro ⟨w, hw, heq, hpos⟩
    rw [Projectivization.mk_eq_mk_iff] at heq
    rcases heq with ⟨a, ha⟩
    rw [← ha]
    exact smul_mem_VPos hh hpos a.ne_zero
  · intro hpos
    exact ⟨z, hz, rfl, hpos⟩

/-- The complex geodesic `L_p = P(p⊥ ∩ V_-)` associated to a pole `p`. -/
def complexGeodesic (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (p : V) : Set (Projectivization ℂ V) :=
  {x | ∃ (z : V) (hz : z ≠ 0), x = Projectivization.mk ℂ z hz ∧ z ∈ hermOrth h p ∧ z ∈ VNeg h}

/-- The boundary chain `C_p = P(p⊥ ∩ V_0)` associated to a pole `p`. -/
def boundaryChain (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (p : V) : Set (Projectivization ℂ V) :=
  {x | ∃ (z : V) (hz : z ≠ 0), x = Projectivization.mk ℂ z hz ∧ z ∈ hermOrth h p ∧ z ∈ VNull h}

theorem mk_mem_complexGeodesic_iff {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    {p z : V} (hz : z ≠ 0) :
    Projectivization.mk ℂ z hz ∈ complexGeodesic h p ↔ z ∈ hermOrth h p ∧ z ∈ VNeg h := by
  constructor
  · rintro ⟨w, hw, heq, horth, hneg⟩
    rw [Projectivization.mk_eq_mk_iff] at heq
    rcases heq with ⟨a, ha⟩
    rw [← ha]
    exact ⟨(hermOrth h p).smul_mem (a : ℂ) horth, smul_mem_VNeg hh hneg a.ne_zero⟩
  · rintro ⟨horth, hneg⟩
    exact ⟨z, hz, rfl, horth, hneg⟩

theorem mk_mem_boundaryChain_iff {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    {p z : V} (hz : z ≠ 0) :
    Projectivization.mk ℂ z hz ∈ boundaryChain h p ↔ z ∈ hermOrth h p ∧ z ∈ VNull h := by
  constructor
  · rintro ⟨w, hw, heq, horth, hnull⟩
    rw [Projectivization.mk_eq_mk_iff] at heq
    rcases heq with ⟨a, ha⟩
    rw [← ha]
    exact ⟨(hermOrth h p).smul_mem (a : ℂ) horth, smul_mem_VNull hnull a.ne_zero⟩
  · rintro ⟨horth, hnull⟩
    exact ⟨z, hz, rfl, horth, hnull⟩

/-- Witt index one in signature `(2, 1)`: two distinct null lines are never orthogonal. -/
theorem HasSignature21.null_not_orthogonal {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {ξ η : V} (hξ : ξ ∈ VNull h) (hη : η ∈ VNull h)
    (hne : Projectivization.mk ℂ ξ (ne_zero_of_mem_VNull hξ) ≠
      Projectivization.mk ℂ η (ne_zero_of_mem_VNull hη)) :
    h ξ η ≠ 0 := by
  intro horth
  have hξ_ne : ξ ≠ 0 := ne_zero_of_mem_VNull hξ
  have hξ_self : h ξ ξ = 0 := self_eq_zero_of_mem_VNull hξ
  have hη_ne : η ≠ 0 := ne_zero_of_mem_VNull hη
  have hη_self : h η η = 0 := self_eq_zero_of_mem_VNull hη
  rcases hh.2 with ⟨b, hb⟩
  have hηξ : h η ξ = 0 := (hh.isHermitian.eq_zero_comm).mp horth
  have hξ2 : b.repr ξ 2 ≠ 0 := by
    intro h0
    have hre := self_re_in_sig21_basis hb ξ
    rw [hξ_self, h0] at hre
    simp only [Complex.zero_re, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero] at hre
    have h0_nn : 0 ≤ ‖b.repr ξ 0‖ ^ 2 := sq_nonneg _
    have h1_nn : 0 ≤ ‖b.repr ξ 1‖ ^ 2 := sq_nonneg _
    have h0' : b.repr ξ 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have h1' : b.repr ξ 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    apply hξ_ne
    apply b.repr.injective
    ext i
    fin_cases i <;> simp [h0', h1', h0]
  set v : V := b.repr ξ 2 • η - b.repr η 2 • ξ
  have hv2 : b.repr v 2 = 0 := by
    simp [v, map_sub, map_smul, mul_comm]
  have hv0 : h v v = 0 := by
    simp [v, map_sub, map_smul, map_smulₛₗ, hξ_self, hη_self, horth, hηξ]
  have hv_zero : v = 0 := by
    have hre := self_re_in_sig21_basis hb v
    rw [hv0, hv2] at hre
    simp only [Complex.zero_re, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero] at hre
    have h0_nn : 0 ≤ ‖b.repr v 0‖ ^ 2 := sq_nonneg _
    have h1_nn : 0 ≤ ‖b.repr v 1‖ ^ 2 := sq_nonneg _
    have h0' : b.repr v 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have h1' : b.repr v 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    apply b.repr.injective
    ext i
    fin_cases i <;> simp [h0', h1', hv2]
  have hη2 : b.repr η 2 ≠ 0 := by
    intro h0
    have : b.repr ξ 2 • η = 0 := by
      simpa [v, h0] using hv_zero
    exact hη_ne ((smul_eq_zero.mp this).resolve_left hξ2)
  apply hne
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (b.repr ξ 2 / b.repr η 2) (div_ne_zero hξ2 hη2), ?_⟩
  have hlin : b.repr ξ 2 • η = b.repr η 2 • ξ := sub_eq_zero.mp hv_zero
  change (b.repr ξ 2 / b.repr η 2) • η = ξ
  rw [div_eq_inv_mul, mul_smul, hlin, inv_smul_smul₀ hη2]

/-- In signature `(2, 1)`, the orthogonal complement of a negative vector is positive definite. -/
theorem HasSignature21.pos_of_mem_hermOrth_neg {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {z w : V} (hz : z ∈ VNeg h) (hw : w ≠ 0) (horth : h w z = 0) : w ∈ VPos h := by
  rcases hh.2 with ⟨b, hb⟩
  rw [mem_VNeg_iff, self_re_in_sig21_basis hb] at hz
  rw [mem_VPos_iff, self_re_in_sig21_basis hb]
  have hzw : h w z = 0 := horth
  rw [apply_in_sig21_basis hb] at hzw
  have h2eq : b.repr w 2 * star (b.repr z 2) =
      b.repr w 0 * star (b.repr z 0) + b.repr w 1 * star (b.repr z 1) := by
    linear_combination -hzw
  have hcs :
      ‖b.repr w 0 * star (b.repr z 0) + b.repr w 1 * star (b.repr z 1)‖ ^ 2 ≤
        (‖b.repr w 0‖ ^ 2 + ‖b.repr w 1‖ ^ 2) * (‖b.repr z 0‖ ^ 2 + ‖b.repr z 1‖ ^ 2) := by
    have htri : ‖b.repr w 0 * star (b.repr z 0) + b.repr w 1 * star (b.repr z 1)‖ ≤
        ‖b.repr w 0‖ * ‖b.repr z 0‖ + ‖b.repr w 1‖ * ‖b.repr z 1‖ := by
      calc ‖b.repr w 0 * star (b.repr z 0) + b.repr w 1 * star (b.repr z 1)‖
          ≤ ‖b.repr w 0 * star (b.repr z 0)‖ + ‖b.repr w 1 * star (b.repr z 1)‖ :=
            norm_add_le _ _
        _ = ‖b.repr w 0‖ * ‖b.repr z 0‖ + ‖b.repr w 1‖ * ‖b.repr z 1‖ := by
            simp
    have hsq : (‖b.repr w 0‖ * ‖b.repr z 0‖ + ‖b.repr w 1‖ * ‖b.repr z 1‖) ^ 2 ≤
        (‖b.repr w 0‖ ^ 2 + ‖b.repr w 1‖ ^ 2) * (‖b.repr z 0‖ ^ 2 + ‖b.repr z 1‖ ^ 2) := by
      nlinarith [sq_nonneg (‖b.repr w 0‖ * ‖b.repr z 1‖ - ‖b.repr w 1‖ * ‖b.repr z 0‖)]
    nlinarith [norm_nonneg (b.repr w 0 * star (b.repr z 0) + b.repr w 1 * star (b.repr z 1))]
  have hnorm2 : ‖b.repr w 2 * star (b.repr z 2)‖ ^ 2 = ‖b.repr w 2‖ ^ 2 * ‖b.repr z 2‖ ^ 2 := by
    simp [mul_pow]
  rw [← h2eq, hnorm2] at hcs
  have hz2_pos : 0 < ‖b.repr z 2‖ ^ 2 := by
    nlinarith [sq_nonneg ‖b.repr z 0‖, sq_nonneg ‖b.repr z 1‖]
  have hw01_pos : 0 < ‖b.repr w 0‖ ^ 2 + ‖b.repr w 1‖ ^ 2 := by
    by_contra hle
    push Not at hle
    have h0_nn : 0 ≤ ‖b.repr w 0‖ ^ 2 := sq_nonneg _
    have h1_nn : 0 ≤ ‖b.repr w 1‖ ^ 2 := sq_nonneg _
    have h0' : b.repr w 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have h1' : b.repr w 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have h2' : b.repr w 2 = 0 := by
      have : ‖b.repr w 2‖ ^ 2 * ‖b.repr z 2‖ ^ 2 ≤ 0 := by
        simpa [h0', h1'] using hcs
      have : ‖b.repr w 2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖b.repr w 2‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    apply hw
    apply b.repr.injective
    ext i
    fin_cases i <;> simp [h0', h1', h2']
  have hlt : ‖b.repr w 2‖ ^ 2 * ‖b.repr z 2‖ ^ 2 <
      (‖b.repr w 0‖ ^ 2 + ‖b.repr w 1‖ ^ 2) * ‖b.repr z 2‖ ^ 2 := by
    calc ‖b.repr w 2‖ ^ 2 * ‖b.repr z 2‖ ^ 2
        ≤ (‖b.repr w 0‖ ^ 2 + ‖b.repr w 1‖ ^ 2) * (‖b.repr z 0‖ ^ 2 + ‖b.repr z 1‖ ^ 2) := hcs
      _ < (‖b.repr w 0‖ ^ 2 + ‖b.repr w 1‖ ^ 2) * ‖b.repr z 2‖ ^ 2 :=
          mul_lt_mul_of_pos_left (by linarith) hw01_pos
  have hlt2 : ‖b.repr w 2‖ ^ 2 < ‖b.repr w 0‖ ^ 2 + ‖b.repr w 1‖ ^ 2 :=
    lt_of_mul_lt_mul_right hlt (le_of_lt hz2_pos)
  linarith

/-- Reverse Cauchy–Schwarz in signature `(2, 1)`: for any negative vector `z ∈ V_-` and any
`w : V`, `Re(Δ_H(z, w)) ≤ 0`, i.e. `h(z, z) * h(w, w) ≤ |h(z, w)|²`. -/
theorem HasSignature21.gramDet2_re_nonpos_of_VNeg {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    (hh : HasSignature21 h) {z : V} (hz : z ∈ VNeg h) (w : V) :
    (gramDet2 h z w).re ≤ 0 := by
  set a := h z z
  set v : V := a • w - h w z • z
  have hv_orth : h v z = 0 := by
    simp [v, a, map_sub, map_smul, mul_comm]
  have hv_self : h v v = a * gramDet2 h z w := by
    have hza : star a = a := hh.isHermitian.self_star z
    have hzw : star (h w z) = h z w := hh.isHermitian w z
    simp only [v, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, map_smulₛₗ,
      smul_eq_mul, gramDet2_def, a]
    rw [show (starRingEnd ℂ) (h z z) = h z z from hza,
      show (starRingEnd ℂ) (h w z) = h z w from hzw]
    ring
  have hv_nonneg : 0 ≤ (h v v).re := by
    by_cases hv0 : v = 0
    · simp [hv0]
    · exact le_of_lt (hh.pos_of_mem_hermOrth_neg hz hv0 hv_orth)
  have hre : (h v v).re = (h z z).re * (gramDet2 h z w).re := by
    rw [hv_self, show a = ((h z z).re : ℂ) from hh.isHermitian.self_eq_ofReal z,
      Complex.re_ofReal_mul]
  rw [hre] at hv_nonneg
  nlinarith [(mem_VNeg_iff h z).mp hz]

theorem HasSignature21.one_le_pairInv_re_of_VNeg {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    (hh : HasSignature21 h) {z w : V} (hz : z ∈ VNeg h) (hw : w ∈ VNeg h) :
    1 ≤ (pairInv h z w).re := by
  have hle := hh.gramDet2_re_nonpos_of_VNeg hz w
  have hden_pos : 0 < (h z z).re * (h w w).re :=
    mul_pos_of_neg_of_neg hz hw
  have hnum : pairNum h z w = ((‖h z w‖ ^ 2 : ℝ) : ℂ) := hh.isHermitian.pairNum_eq_normSq z w
  have hden : pairDen h z w = (((h z z).re * (h w w).re : ℝ) : ℂ) := by
    rw [pairDen_def, Complex.ofReal_mul, ← hh.isHermitian.self_eq_ofReal z,
      ← hh.isHermitian.self_eq_ofReal w]
  have hdet_re : (gramDet2 h z w).re = (h z z).re * (h w w).re - ‖h z w‖ ^ 2 := by
    rw [gramDet2_def, ← pairDen_def, ← pairNum_def, hden, hnum, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_re]
  have hinv_re : (pairInv h z w).re = ‖h z w‖ ^ 2 / ((h z z).re * (h w w).re) := by
    rw [pairInv_def, ← pairNum_def, ← pairDen_def, hnum, hden, ← Complex.ofReal_div,
      Complex.ofReal_re]
  rw [hinv_re, one_le_div hden_pos]
  linarith

/-- Standard ball-model Hermitian form `h_B(Z, W) = Z₀ W₀* + Z₁ W₁* - Z₂ W₂*` on `ℂ³`. -/
def ballForm : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ⋆[ℂ] ℂ where
  toFun z :=
    { toFun := fun w => z 0 * star (w 0) + z 1 * star (w 1) - z 2 * star (w 2)
      map_add' := fun w₁ w₂ => by simp only [Pi.add_apply, star_add]; ring
      map_smul' := fun c w => by
        simp only [Pi.smul_apply, smul_eq_mul, star_mul,
          show starRingEnd ℂ c = star c from rfl]
        ring }
  map_add' z₁ z₂ := by
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply]
    ring
  map_smul' c z := by
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

@[simp]
theorem ballForm_apply (z w : Fin 3 → ℂ) :
    ballForm z w = z 0 * star (w 0) + z 1 * star (w 1) - z 2 * star (w 2) := by
  rfl

theorem ballForm_hasSignature21 : HasSignature21 ballForm := by
  refine ⟨fun z w => ?_, Pi.basisFun ℂ (Fin 3), fun i j => ?_⟩
  · simp only [ballForm_apply, star_sub, star_add, star_mul, star_star]
  · fin_cases i <;> fin_cases j <;> simp [ballForm_apply, sig21Diag]

/-- Standard Siegel-model Hermitian form `H(Z, W) = Z₀ W₂* + Z₁ W₁* + Z₂ W₀*` on `ℂ³`. -/
def siegelForm : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ⋆[ℂ] ℂ where
  toFun z :=
    { toFun := fun w => z 0 * star (w 2) + z 1 * star (w 1) + z 2 * star (w 0)
      map_add' := fun w₁ w₂ => by simp only [Pi.add_apply, star_add]; ring
      map_smul' := fun c w => by
        simp only [Pi.smul_apply, smul_eq_mul, star_mul,
          show starRingEnd ℂ c = star c from rfl]
        ring }
  map_add' z₁ z₂ := by
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply]
    ring
  map_smul' c z := by
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

@[simp]
theorem siegelForm_apply (z w : Fin 3 → ℂ) :
    siegelForm z w = z 0 * star (w 2) + z 1 * star (w 1) + z 2 * star (w 0) := by
  rfl

/-- Explicit Cayley linear equivalence from the ball model `(ℂ³, h_B)` to the Siegel model
`(ℂ³, H)`: `(z₀, z₁, z₂) ↦ ((z₀ - z₂) / √2, z₁, (z₀ + z₂) / √2)`. -/
noncomputable def cayleyEquiv : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun z i :=
    match i with
    | 0 => (z 0 - z 2) / ((Real.sqrt 2 : ℝ) : ℂ)
    | 1 => z 1
    | 2 => (z 0 + z 2) / ((Real.sqrt 2 : ℝ) : ℂ)
  invFun w i :=
    match i with
    | 0 => (w 0 + w 2) * ((Real.sqrt 2 : ℝ) : ℂ) / 2
    | 1 => w 1
    | 2 => (w 2 - w 0) * ((Real.sqrt 2 : ℝ) : ℂ) / 2
  map_add' x y := by
    ext i
    fin_cases i <;> simp only [Pi.add_apply] <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring
  left_inv z := by
    set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
    have hs : s ≠ 0 := by simp [s]
    have hs2 : s * s = 2 := by
      dsimp [s]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    ext i
    fin_cases i
    · change ((z 0 - z 2) / s + (z 0 + z 2) / s) * s / 2 = z 0
      field_simp [hs]; ring
    · rfl
    · change ((z 0 + z 2) / s - (z 0 - z 2) / s) * s / 2 = z 2
      field_simp [hs]; ring
  right_inv w := by
    set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
    have hs : s ≠ 0 := by simp [s]
    have hs2 : s * s = 2 := by
      dsimp [s]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    ext i
    fin_cases i
    · change ((w 0 + w 2) * s / 2 - (w 2 - w 0) * s / 2) / s = w 0
      field_simp [hs]; ring
    · rfl
    · change ((w 0 + w 2) * s / 2 + (w 2 - w 0) * s / 2) / s = w 2
      field_simp [hs]; ring

@[simp]
theorem cayleyEquiv_zero (z : Fin 3 → ℂ) :
    cayleyEquiv z 0 = (z 0 - z 2) / ((Real.sqrt 2 : ℝ) : ℂ) := by
  rfl

@[simp]
theorem cayleyEquiv_one (z : Fin 3 → ℂ) :
    cayleyEquiv z 1 = z 1 := by
  rfl

@[simp]
theorem cayleyEquiv_two (z : Fin 3 → ℂ) :
    cayleyEquiv z 2 = (z 0 + z 2) / ((Real.sqrt 2 : ℝ) : ℂ) := by
  rfl

theorem siegelForm_cayleyEquiv (z w : Fin 3 → ℂ) :
    siegelForm (cayleyEquiv z) (cayleyEquiv w) = ballForm z w := by
  set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hs : s ≠ 0 := by simp [s]
  have hs_star : star s = s := by simp [s]
  have hs2 : s * s = 2 := by
    dsimp [s]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [siegelForm_apply, cayleyEquiv_zero, cayleyEquiv_one, cayleyEquiv_two, ballForm_apply,
    star_div₀, star_add, star_sub]
  change (z 0 - z 2) / s * ((star (w 0) + star (w 2)) / star s) + z 1 * star (w 1) +
      (z 0 + z 2) / s * ((star (w 0) - star (w 2)) / star s) =
    z 0 * star (w 0) + z 1 * star (w 1) - z 2 * star (w 2)
  rw [hs_star]
  field_simp [hs]
  linear_combination -(z 0 * star (w 0) - z 2 * star (w 2)) * hs2

theorem siegelForm_hasSignature21 : HasSignature21 siegelForm := by
  refine ⟨fun z w => ?_, (Pi.basisFun ℂ (Fin 3)).map cayleyEquiv, fun i j => ?_⟩
  · simp only [siegelForm_apply, star_add, star_mul, star_star]
    ring
  · simp only [Module.Basis.map_apply, siegelForm_cayleyEquiv]
    fin_cases i <;> fin_cases j <;> simp [ballForm_apply, sig21Diag]

/-- Finite Heisenberg null lift `ξ̂(ζ, t) = ((-|ζ|² + i t) / 2, ζ, 1)` in the Siegel model. -/
noncomputable def siegelNullLift (ζ : ℂ) (t : ℝ) : Fin 3 → ℂ :=
  ![(-((‖ζ‖ ^ 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) / 2, ζ, 1]

theorem siegelNullLift_def (ζ : ℂ) (t : ℝ) :
    siegelNullLift ζ t = ![(-((‖ζ‖ ^ 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) / 2, ζ, 1] := by
  rfl

@[simp]
theorem siegelNullLift_zero (ζ : ℂ) (t : ℝ) :
    siegelNullLift ζ t 0 = (-((‖ζ‖ ^ 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) / 2 := by
  rfl

@[simp]
theorem siegelNullLift_one (ζ : ℂ) (t : ℝ) : siegelNullLift ζ t 1 = ζ := by
  rfl

@[simp]
theorem siegelNullLift_two (ζ : ℂ) (t : ℝ) : siegelNullLift ζ t 2 = 1 := by
  rfl

theorem siegelNullLift_mem_VNull (ζ : ℂ) (t : ℝ) :
    siegelNullLift ζ t ∈ VNull siegelForm := by
  refine ⟨fun h0 => by simpa using congrFun h0 2, ?_⟩
  simp only [siegelForm_apply, siegelNullLift_zero, siegelNullLift_one, siegelNullLift_two,
    star_one, mul_one, one_mul, star_div₀, star_add, star_neg, Complex.star_def,
    Complex.conj_ofReal, star_mul, Complex.conj_I, star_ofNat]
  have hζ : ζ * starRingEnd ℂ ζ = ((‖ζ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hζ]
  ring

/-- The Siegel null lift of the point at infinity `ξ̂(∞) = (1, 0, 0)`. -/
def siegelInfLift : Fin 3 → ℂ :=
  ![1, 0, 0]

theorem siegelInfLift_def : siegelInfLift = ![1, 0, 0] := by
  rfl

@[simp]
theorem siegelInfLift_zero : siegelInfLift 0 = 1 := by
  rfl

@[simp]
theorem siegelInfLift_one : siegelInfLift 1 = 0 := by
  rfl

@[simp]
theorem siegelInfLift_two : siegelInfLift 2 = 0 := by
  rfl

theorem siegelInfLift_mem_VNull : siegelInfLift ∈ VNull siegelForm := by
  refine ⟨fun h0 => by simpa using congrFun h0 0, ?_⟩
  simp [siegelForm_apply, siegelInfLift]

end ComplexSignature21

end

end Papers.arxiv_2606_26129
