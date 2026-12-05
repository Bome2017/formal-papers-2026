module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daisuke Tambara, "The space of
   two-dimensional vectors over a four-dimensional division algebra over $F_2$",
   arXiv:2607.20932, https://arxiv.org/abs/2607.20932. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20932.Defs
public import PaperLib.FieldTheory.Galois.TensorSpectrum

import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The Four-Dimensional Division Algebra of Type W

Structural theory and classification of left orbits $A(x, y) = A(x', y')$ for the
four-dimensional nonassociative division algebra $A$ of type W associated with a quadratic field
extension $E/F$, nontrivial automorphism $\sigma$, and $\omega \in E \setminus F$, following
Daisuke Tambara, *"The space of two-dimensional vectors over a four-dimensional division algebra
over $\mathbf{F}_2$"* (`arXiv:2607.20932`).

## Main declarations

- `TypeWAlgebra.subalgebraBase`, `TypeWAlgebra.subalgebraBaseEquiv`: the base subalgebra
  $A_0 = E \oplus 0 \cong E$.
- `TypeWAlgebra.nucleus_assoc`, `TypeWAlgebra.subalgebraBase_le_nucleus`: the nuclear associativity
  law $(xy)z = x(yz)$ whenever one factor lies in $A_0$, showing $A_0 \subseteq N(A)$.
- `TypeWAlgebra.isUnit_mulLeft`, `TypeWAlgebra.isUnit_mulRight`, `TypeWAlgebra.isDivisionRing`:
  invertibility of left and right multiplication by nonzero elements via
  $(N(a) - \omega N(b))(N(a) - \omega^\sigma N(b)) \ne 0$, proving $A$ is a division algebra.
- `TypeWAlgebra.basis`, `TypeWAlgebra.finrank_eq_four`: the four-dimensional $F$-basis
  $((1, 0), (\omega, 0), (0, 1), (0, \omega))$ of `TypeWAlgebra E σ ω`.
- `TypeWAlgebra.j_mul_j_assoc_iff`: characterization $(jx)j = j(xj) \iff x \in A_0$ (Lemma 6.1).
- `leftOrbitSubmodule_typeW_smul_left`: invariance $A(tx, ty) = A(x, y)$ for $t \in E^\times$
  (Proposition 6.2).
- `leftOrbitSubmodule_typeW_gl2_equiv`, `leftOrbitSubmodule_typeW_gl2_eq_iff`: $GL_2(E)$
  equivariance $A((x, y)T) \cong A(x, y)$ (Proposition 6.3).
- `leftOrbitSubmodule_typeW_eq_iff`, `leftOrbitSubmodule_typeW_f4_eq_iff`: necessary and sufficient
  conditions for $A(x, y) = A(x', y')$ over general $E/F$ and over $\mathbf{F}_4/\mathbf{F}_2$
  (Theorem 6.4, Theorem 2.2, and Introduction Theorem 2).

## Source correspondence

- `fddaf2.tex`: Introduction Theorem 2 (lines 101–115), Section 1
  (lines 206–226), Section 2 Theorem 2.2 (lines 267–289), and Section 6 (`The algebra of type W`,
  lines 1905–2055).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_20932

namespace TypeWAlgebra

section BaseAndNucleus

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {σ : E ≃ₐ[F] E} {ω : E}

/-- The distinguished element $j = (0, 1) \in \mathrm{TypeWAlgebra}(E, \sigma, \omega)$
(`fddaf2.tex:1916`). -/
@[expose] def j : TypeWAlgebra E σ ω := ⟨0, 1⟩

@[simp]
theorem j_fst : (j (E := E) (σ := σ) (ω := ω)).fst = 0 := rfl

@[simp]
theorem j_snd : (j (E := E) (σ := σ) (ω := ω)).snd = 1 := rfl

/-- The base subalgebra $A_0 = E \oplus 0 = \{(a, 0) \mid a \in E\}$ of `TypeWAlgebra E σ ω`
(`fddaf2.tex:224, 1918-1924`). -/
@[expose] def subalgebraBase : NonUnitalSubalgebra F (TypeWAlgebra E σ ω) where
  carrier := {x | x.snd = 0}
  mul_mem' {x y} hx hy := by
    change x.snd = 0 at hx
    change y.snd = 0 at hy
    change (x * y).snd = 0
    simp [hx, hy]
  add_mem' {x y} hx hy := show x.snd + y.snd = 0 by rw [hx, hy, add_zero]
  zero_mem' := rfl
  smul_mem' r {x} hx := show r • x.snd = 0 by rw [hx, smul_zero]

@[simp]
theorem mem_subalgebraBase_iff {x : TypeWAlgebra E σ ω} :
    x ∈ subalgebraBase ↔ x.snd = 0 := Iff.rfl

/-- Ring isomorphism $A_0 \simeq+* E$ identifying $(a, 0) \in A_0$ with $a \in E$
(`fddaf2.tex:1919`). -/
@[expose] def subalgebraBaseEquiv : (subalgebraBase (E := E) (σ := σ) (ω := ω)) ≃+* E where
  toFun x := x.1.fst
  invFun a := ⟨⟨a, 0⟩, rfl⟩
  left_inv x := Subtype.ext (TypeWAlgebra.ext rfl x.2.symm)
  right_inv _ := rfl
  map_mul' x y := by
    simp [mem_subalgebraBase_iff.mp x.2, mem_subalgebraBase_iff.mp y.2]
  map_add' _ _ := rfl

@[simp]
theorem subalgebraBaseEquiv_apply (x : subalgebraBase (E := E) (σ := σ) (ω := ω)) :
    subalgebraBaseEquiv x = x.1.fst := rfl

@[simp]
theorem subalgebraBaseEquiv_symm_apply (a : E) :
    (subalgebraBaseEquiv (E := E) (σ := σ) (ω := ω)).symm a = ⟨⟨a, 0⟩, rfl⟩ := rfl

/-- Decomposition $(a, b) = (a, 0) + j (b, 0)$ showing $A = A_0 + j A_0$
(`fddaf2.tex:1928-1929`). -/
theorem eq_base_add_j_mul (x : TypeWAlgebra E σ ω) :
    x = ⟨x.fst, 0⟩ + j * ⟨x.snd, 0⟩ := by
  ext <;> simp

/-- **Nuclear associativity** (`fddaf2.tex:224-226, 1931-1935`): $(xy)z = x(yz)$ whenever at least
one of $x, y, z$ belongs to $A_0 = E \oplus 0$. -/
theorem nucleus_assoc (hE : Module.finrank F E = 2) (hσ : σ ≠ 1)
    {x y z : TypeWAlgebra E σ ω} (h : x.snd = 0 ∨ y.snd = 0 ∨ z.snd = 0) :
    (x * y) * z = x * (y * z) := by
  rcases h with hx | hy | hz
  · ext
    · simp only [mul_fst, mul_snd, hx, map_zero, mul_zero, zero_mul, add_zero, zero_add, map_mul,
        quadAut_involutive hE σ hσ]
      ring
    · simp only [mul_snd, mul_fst, hx, zero_mul, zero_add, map_zero, mul_zero, add_zero, map_mul]
      ring
  · ext
    · simp only [mul_fst, mul_snd, hy, map_zero, mul_zero, add_zero, zero_mul, zero_add, map_mul]
      ring
    · simp only [mul_snd, mul_fst, hy, map_zero, zero_mul, zero_add, mul_zero, add_zero, map_mul]
      ring
  · ext
    · simp only [mul_fst, mul_snd, hz, mul_zero, add_zero]
      ring
    · simp only [mul_snd, mul_fst, hz, mul_zero, add_zero]
      ring

/-- $A_0 = E \oplus 0$ is contained in the nucleus $N(A)$ of `TypeWAlgebra E σ ω`
(`fddaf2.tex:225`). -/
theorem subalgebraBase_le_nucleus (hE : Module.finrank F E = 2) (hσ : σ ≠ 1) :
    (subalgebraBase (E := E) (σ := σ) (ω := ω)).toNonUnitalSubring ≤
      NonAssocRing.nucleus (TypeWAlgebra E σ ω) := by
  intro t ht
  rw [NonAssocRing.mem_nucleus_iff, NonAssocRing.mem_leftNucleus_iff_mul_assoc,
    NonAssocRing.mem_middleNucleus_iff_mul_assoc, NonAssocRing.mem_rightNucleus_iff_mul_assoc]
  exact ⟨fun x y ↦ nucleus_assoc hE hσ (Or.inl ht),
    fun x y ↦ nucleus_assoc hE hσ (Or.inr (Or.inl ht)),
    fun x y ↦ nucleus_assoc hE hσ (Or.inr (Or.inr ht))⟩

/-! ### Two-sided $E$-vector space structure -/

theorem leftScale_eq_mul (k : E) (x : TypeWAlgebra E σ ω) :
    leftScale k x = ⟨k, 0⟩ * x := by
  ext <;> simp

theorem rightScale_eq_mul (x : TypeWAlgebra E σ ω) (k : E) :
    rightScale x k = x * ⟨k, 0⟩ := by
  ext <;> simp

@[simp]
theorem one_leftScale (x : TypeWAlgebra E σ ω) : leftScale (1 : E) x = x := by
  ext <;> simp

theorem mul_leftScale (k l : E) (x : TypeWAlgebra E σ ω) :
    leftScale (k * l) x = leftScale k (leftScale l x) := by
  ext <;> simp [mul_assoc]

theorem leftScale_add (k : E) (x y : TypeWAlgebra E σ ω) :
    leftScale k (x + y) = leftScale k x + leftScale k y := by
  ext <;> simp [mul_add]

theorem add_leftScale (k l : E) (x : TypeWAlgebra E σ ω) :
    leftScale (k + l) x = leftScale k x + leftScale l x := by
  ext <;> simp [add_mul]

@[simp]
theorem zero_leftScale (x : TypeWAlgebra E σ ω) : leftScale (0 : E) x = 0 := by
  ext <;> simp

@[simp]
theorem leftScale_zero (k : E) : leftScale k (0 : TypeWAlgebra E σ ω) = 0 := by
  ext <;> simp

@[simp]
theorem rightScale_one (x : TypeWAlgebra E σ ω) : rightScale x (1 : E) = x := by
  ext <;> simp

theorem rightScale_mul (x : TypeWAlgebra E σ ω) (k l : E) :
    rightScale x (k * l) = rightScale (rightScale x k) l := by
  ext <;> simp [mul_assoc]

theorem rightScale_add (x y : TypeWAlgebra E σ ω) (k : E) :
    rightScale (x + y) k = rightScale x k + rightScale y k := by
  ext <;> simp [add_mul]

theorem add_rightScale (x : TypeWAlgebra E σ ω) (k l : E) :
    rightScale x (k + l) = rightScale x k + rightScale x l := by
  ext <;> simp [mul_add]

@[simp]
theorem rightScale_zero (x : TypeWAlgebra E σ ω) : rightScale x (0 : E) = 0 := by
  ext <;> simp

@[simp]
theorem zero_rightScale (k : E) : rightScale (0 : TypeWAlgebra E σ ω) k = 0 := by
  ext <;> simp

theorem leftScale_rightScale_comm (k l : E) (x : TypeWAlgebra E σ ω) :
    leftScale k (rightScale x l) = rightScale (leftScale k x) l := by
  ext <;> simp [mul_assoc]

theorem leftScale_mul_assoc (hE : Module.finrank F E = 2) (hσ : σ ≠ 1)
    (k : E) (x y : TypeWAlgebra E σ ω) :
    leftScale k (x * y) = leftScale k x * y := by
  rw [leftScale_eq_mul, leftScale_eq_mul, ← nucleus_assoc hE hσ (Or.inl rfl)]

theorem rightScale_mul_left_assoc (hE : Module.finrank F E = 2) (hσ : σ ≠ 1)
    (k : E) (x y : TypeWAlgebra E σ ω) :
    rightScale x k * y = x * leftScale k y := by
  rw [rightScale_eq_mul, leftScale_eq_mul, nucleus_assoc hE hσ (Or.inr (Or.inl rfl))]

theorem rightScale_mul_assoc (hE : Module.finrank F E = 2) (hσ : σ ≠ 1)
    (k : E) (x y : TypeWAlgebra E σ ω) :
    rightScale (x * y) k = x * rightScale y k := by
  rw [rightScale_eq_mul, rightScale_eq_mul, nucleus_assoc hE hσ (Or.inr (Or.inr rfl))]

theorem algebraMap_leftScale (r : F) (x : TypeWAlgebra E σ ω) :
    leftScale (algebraMap F E r) x = r • x := by
  ext <;> simp [Algebra.smul_def]

theorem rightScale_algebraMap (x : TypeWAlgebra E σ ω) (r : F) :
    rightScale x (algebraMap F E r) = r • x := by
  ext <;> simp [Algebra.smul_def, mul_comm]

end BaseAndNucleus

section DivisionAndBasis

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {σ : E ≃ₐ[F] E} {ω : E}

/-- Nonvanishing of $N(a) - \omega N(b)$ for $(a, b) \ne (0, 0)$ and $\omega \notin F$. -/
theorem quadNorm_sub_omega_mul_quadNorm_ne_zero (hE : Module.finrank F E = 2) (hσ : σ ≠ 1)
    (hω : ω ∉ Set.range (algebraMap F E)) {x : TypeWAlgebra E σ ω} (hx : x ≠ 0) :
    quadNorm σ x.fst - ω * quadNorm σ x.snd ≠ 0 := by
  intro hzero
  obtain ⟨na, hna⟩ := quadNorm_mem_range hE σ hσ x.fst
  obtain ⟨nb, hnb⟩ := quadNorm_mem_range hE σ hσ x.snd
  by_cases hb : x.snd = 0
  · have hna0 : quadNorm σ x.fst = 0 := by
      simpa [hb] using hzero
    have ha : x.fst = 0 := (quadNorm_eq_zero_iff σ).mp hna0
    exact hx (TypeWAlgebra.ext ha hb)
  · have hnb_ne : nb ≠ 0 := by
      intro h0
      apply hb
      apply (quadNorm_eq_zero_iff σ).mp
      rw [← hnb, h0, map_zero]
    apply hω
    refine ⟨na / nb, ?_⟩
    have hnb_map : algebraMap F E nb ≠ 0 :=
      (map_ne_zero_iff (algebraMap F E) (RingHom.injective _)).mpr hnb_ne
    have hmul : ω * algebraMap F E nb = algebraMap F E na := by
      rw [hnb, hna]
      exact (sub_eq_zero.mp hzero).symm
    rw [map_div₀, ← hmul, mul_div_cancel_right₀ _ hnb_map]

/-- Nonvanishing of the multiplication determinant
$(N(a) - \omega N(b))(N(a) - \omega^\sigma N(b))$ for every nonzero $x = (a, b)$
(`fddaf2.tex:218-220`). -/
theorem det_formula_ne_zero (hE : Module.finrank F E = 2) (hσ : σ ≠ 1)
    (hω : ω ∉ Set.range (algebraMap F E)) {x : TypeWAlgebra E σ ω} (hx : x ≠ 0) :
    (quadNorm σ x.fst - ω * quadNorm σ x.snd) *
      (quadNorm σ x.fst - σ ω * quadNorm σ x.snd) ≠ 0 := by
  have h1 := quadNorm_sub_omega_mul_quadNorm_ne_zero hE hσ hω hx
  refine mul_ne_zero h1 fun h2 ↦ h1 ?_
  have h2' := congrArg σ h2
  obtain ⟨na, hna⟩ := quadNorm_mem_range hE σ hσ x.fst
  obtain ⟨nb, hnb⟩ := quadNorm_mem_range hE σ hσ x.snd
  rw [← hna, ← hnb] at h2' ⊢
  simpa [AlgEquiv.commutes, quadAut_involutive hE σ hσ] using h2'

/-- Left multiplication by any nonzero $x \in \mathrm{TypeWAlgebra}(E, \sigma, \omega)$ is an
invertible $F$-linear operator (`fddaf2.tex:217-220`). -/
theorem isUnit_mulLeft (hE : Module.finrank F E = 2) (hσ : σ ≠ 1)
    (hω : ω ∉ Set.range (algebraMap F E)) {x : TypeWAlgebra E σ ω} (hx : x ≠ 0) :
    IsUnit (LinearMap.mulLeft F x) := by
  set Δ : E := quadNorm σ x.fst - ω * quadNorm σ x.snd
  have hΔ : Δ ≠ 0 := quadNorm_sub_omega_mul_quadNorm_ne_zero hE hσ hω hx
  let invMap : TypeWAlgebra E σ ω →ₗ[F] TypeWAlgebra E σ ω :=
    { toFun := fun u ↦
        ⟨Δ⁻¹ * (σ x.fst * u.fst - ω * σ x.snd * u.snd),
          Δ⁻¹ * (-x.snd * u.fst + x.fst * u.snd)⟩
      map_add' := fun u v ↦ by ext <;> simp <;> ring
      map_smul' := fun r u ↦ by
        ext
        · simp only [smul_fst, smul_snd, RingHom.id_apply, Algebra.smul_def]
          ring
        · simp only [smul_fst, smul_snd, RingHom.id_apply, Algebra.smul_def]
          ring }
  have hleft : LinearMap.mulLeft F x * invMap = 1 := by
    refine LinearMap.ext fun u ↦ ?_
    ext
    · simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply, mul_fst, invMap,
        LinearMap.coe_mk, AddHom.coe_mk, one_apply_eq_self]
      have hΔdef : Δ = x.fst * σ x.fst - ω * (x.snd * σ x.snd) := rfl
      field_simp [hΔ]
      rw [hΔdef]
      ring
    · simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply, mul_snd, invMap,
        LinearMap.coe_mk, AddHom.coe_mk, one_apply_eq_self]
      have hΔdef : Δ = x.fst * σ x.fst - ω * (x.snd * σ x.snd) := rfl
      field_simp [hΔ]
      rw [hΔdef]
      ring
  have hright : invMap * LinearMap.mulLeft F x = 1 := by
    refine LinearMap.ext fun u ↦ ?_
    ext
    · simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply, mul_fst, mul_snd, invMap,
        LinearMap.coe_mk, AddHom.coe_mk, one_apply_eq_self]
      have hΔdef : Δ = x.fst * σ x.fst - ω * (x.snd * σ x.snd) := rfl
      field_simp [hΔ]
      rw [hΔdef]
      ring
    · simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply, mul_fst, mul_snd, invMap,
        LinearMap.coe_mk, AddHom.coe_mk, one_apply_eq_self]
      have hΔdef : Δ = x.fst * σ x.fst - ω * (x.snd * σ x.snd) := rfl
      field_simp [hΔ]
      rw [hΔdef]
      ring
  exact ⟨⟨LinearMap.mulLeft F x, invMap, hleft, hright⟩, rfl⟩

/-- Right multiplication by any nonzero $y \in \mathrm{TypeWAlgebra}(E, \sigma, \omega)$ is an
invertible $F$-linear operator (`fddaf2.tex:217-220`). -/
theorem isUnit_mulRight (hE : Module.finrank F E = 2) (hσ : σ ≠ 1)
    (hω : ω ∉ Set.range (algebraMap F E)) {y : TypeWAlgebra E σ ω} (hy : y ≠ 0) :
    IsUnit (LinearMap.mulRight F y) := by
  set Δ : E := quadNorm σ y.fst - ω * quadNorm σ y.snd
  have hΔ : Δ ≠ 0 := quadNorm_sub_omega_mul_quadNorm_ne_zero hE hσ hω hy
  have hσΔ : σ Δ ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hΔ
  let invMap : TypeWAlgebra E σ ω →ₗ[F] TypeWAlgebra E σ ω :=
    { toFun := fun u ↦
        ⟨Δ⁻¹ * (σ y.fst * u.fst - ω * y.snd * σ u.snd),
          (σ Δ)⁻¹ * (-y.snd * σ u.fst + σ y.fst * u.snd)⟩
      map_add' := fun u v ↦ by
        ext
        · simp only [add_fst, add_snd, map_add]; ring
        · simp only [add_fst, add_snd, map_add]; ring
      map_smul' := fun r u ↦ by
        ext
        · simp only [smul_fst, smul_snd, RingHom.id_apply, Algebra.smul_def, map_mul,
            AlgEquiv.commutes]
          ring
        · simp only [smul_fst, smul_snd, RingHom.id_apply, Algebra.smul_def, map_mul,
            AlgEquiv.commutes]
          ring }
  have hleft : LinearMap.mulRight F y * invMap = 1 := by
    refine LinearMap.ext fun u ↦ ?_
    ext
    · simp only [mul_apply_eq_comp, LinearMap.mulRight_apply, mul_fst, invMap,
        LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_inv₀, map_add, map_neg,
        quadAut_involutive hE σ hσ, one_apply_eq_self]
      have hΔdef : Δ = y.fst * σ y.fst - ω * (y.snd * σ y.snd) := rfl
      field_simp [hΔ]
      rw [hΔdef]
      ring
    · apply σ.injective
      simp only [mul_apply_eq_comp, LinearMap.mulRight_apply, mul_snd, invMap,
        LinearMap.coe_mk, AddHom.coe_mk, map_add, map_mul, map_inv₀, map_neg,
        quadAut_involutive hE σ hσ, one_apply_eq_self]
      have hΔdef : Δ = y.fst * σ y.fst - ω * (y.snd * σ y.snd) := rfl
      field_simp [hΔ]
      rw [hΔdef]
      ring
  have hright : invMap * LinearMap.mulRight F y = 1 := by
    refine LinearMap.ext fun u ↦ ?_
    ext
    · simp only [mul_apply_eq_comp, LinearMap.mulRight_apply, mul_fst, mul_snd, invMap,
        LinearMap.coe_mk, AddHom.coe_mk, map_add, map_mul, quadAut_involutive hE σ hσ,
        one_apply_eq_self]
      have hΔdef : Δ = y.fst * σ y.fst - ω * (y.snd * σ y.snd) := rfl
      field_simp [hΔ]
      rw [hΔdef]
      ring
    · apply σ.injective
      simp only [mul_apply_eq_comp, LinearMap.mulRight_apply, mul_fst, mul_snd, invMap,
        LinearMap.coe_mk, AddHom.coe_mk, map_add, map_mul, map_inv₀, map_neg,
        quadAut_involutive hE σ hσ, one_apply_eq_self]
      have hΔdef : Δ = y.fst * σ y.fst - ω * (y.snd * σ y.snd) := rfl
      field_simp [hΔ]
      rw [hΔdef]
      ring
  exact ⟨⟨LinearMap.mulRight F y, invMap, hleft, hright⟩, rfl⟩

/-- `TypeWAlgebra E σ ω` is a nonassociative division algebra (`fddaf2.tex:220, 1914`). -/
theorem isDivisionRing (hE : Module.finrank F E = 2) (hσ : σ ≠ 1)
    (hω : ω ∉ Set.range (algebraMap F E)) :
    NonAssocRing.IsDivisionRing (TypeWAlgebra E σ ω) where
  toNontrivial := inferInstance
  bijective_mul_left a ha := by
    exact (Module.End.isUnit_iff (LinearMap.mulLeft F a)).mp (isUnit_mulLeft hE hσ hω ha)
  bijective_mul_right a ha := by
    exact (Module.End.isUnit_iff (LinearMap.mulRight F a)).mp (isUnit_mulRight hE hσ hω ha)

private lemma linearIndependent_one_omega (hω : ω ∉ Set.range (algebraMap F E)) :
    LinearIndependent F (![1, ω] : Fin 2 → E) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Algebra.smul_def, mul_one] at hg
  have hg1 : g 1 = 0 := by
    by_contra h1
    apply hω
    refine ⟨-(g 0 / g 1), ?_⟩
    have h1' : algebraMap F E (g 1) ≠ 0 :=
      (map_ne_zero_iff (algebraMap F E) (RingHom.injective _)).mpr h1
    have hmul : algebraMap F E (g 1) * ω = -algebraMap F E (g 0) :=
      eq_neg_of_add_eq_zero_right hg
    calc algebraMap F E (-(g 0 / g 1))
        = (-algebraMap F E (g 0)) / algebraMap F E (g 1) := by rw [map_neg, map_div₀, neg_div]
      _ = (algebraMap F E (g 1) * ω) / algebraMap F E (g 1) := by rw [hmul]
      _ = ω := mul_div_cancel_left₀ ω h1'
  have hg0 : g 0 = 0 := by
    rw [hg1, map_zero, zero_mul, add_zero] at hg
    exact (map_eq_zero_iff (algebraMap F E) (RingHom.injective _)).mp hg
  intro i
  fin_cases i <;> assumption

private lemma span_one_omega_eq_top (hE : Module.finrank F E = 2)
    (hω : ω ∉ Set.range (algebraMap F E)) :
    Submodule.span F (Set.range (![1, ω] : Fin 2 → E)) = ⊤ := by
  have : FiniteDimensional F E := Module.finite_of_finrank_eq_succ hE
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card (linearIndependent_one_omega hω), Fintype.card_fin, hE]

private noncomputable def basisOneOmega (hE : Module.finrank F E = 2)
    (hω : ω ∉ Set.range (algebraMap F E)) : Module.Basis (Fin 2) F E :=
  Module.Basis.mk (linearIndependent_one_omega hω)
    (le_of_eq (span_one_omega_eq_top hE hω).symm)

private lemma basisOneOmega_zero (hE : Module.finrank F E = 2)
    (hω : ω ∉ Set.range (algebraMap F E)) :
    basisOneOmega hE hω 0 = 1 := by
  simp [basisOneOmega]

private lemma basisOneOmega_one (hE : Module.finrank F E = 2)
    (hω : ω ∉ Set.range (algebraMap F E)) :
    basisOneOmega hE hω 1 = ω := by
  simp [basisOneOmega]

/-- The four-dimensional $F$-basis $((1, 0), (\omega, 0), (0, 1), (0, \omega))$ of
`TypeWAlgebra E σ ω` (`fddaf2.tex:1914-1915`). -/
noncomputable def basis (hE : Module.finrank F E = 2)
    (hω : ω ∉ Set.range (algebraMap F E)) :
    Module.Basis (Fin 4) F (TypeWAlgebra E σ ω) := by
  let b := basisOneOmega hE hω
  let coordEquiv : TypeWAlgebra E σ ω ≃ₗ[F] (Fin 4 → F) :=
    { toFun := fun x ↦ fun
        | 0 => b.repr x.fst 0
        | 1 => b.repr x.fst 1
        | 2 => b.repr x.snd 0
        | 3 => b.repr x.snd 1
      invFun := fun c ↦ ⟨c 0 • (1 : E) + c 1 • ω, c 2 • (1 : E) + c 3 • ω⟩
      left_inv := fun x ↦ by
        ext
        · have h := b.sum_repr x.fst
          rw [Fin.sum_univ_two, basisOneOmega_zero, basisOneOmega_one] at h
          exact h
        · have h := b.sum_repr x.snd
          rw [Fin.sum_univ_two, basisOneOmega_zero, basisOneOmega_one] at h
          exact h
      right_inv := fun c ↦ by
        have h1 : (1 : E) = b 0 := (basisOneOmega_zero hE hω).symm
        have hω' : ω = b 1 := (basisOneOmega_one hE hω).symm
        ext i
        fin_cases i <;> simp [map_add, map_smul, h1, hω']
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp [map_add]
      map_smul' := fun r x ↦ by
        ext i
        fin_cases i <;> simp [map_smul] }
  exact Module.Basis.ofEquivFun coordEquiv

@[simp]
theorem basis_zero (hE : Module.finrank F E = 2) (hω : ω ∉ Set.range (algebraMap F E)) :
    (basis (σ := σ) hE hω 0 : TypeWAlgebra E σ ω) = ⟨1, 0⟩ := by
  ext <;> simp [basis, Module.Basis.coe_ofEquivFun]

@[simp]
theorem basis_one (hE : Module.finrank F E = 2) (hω : ω ∉ Set.range (algebraMap F E)) :
    (basis (σ := σ) hE hω 1 : TypeWAlgebra E σ ω) = ⟨ω, 0⟩ := by
  ext <;> simp [basis, Module.Basis.coe_ofEquivFun]

@[simp]
theorem basis_two (hE : Module.finrank F E = 2) (hω : ω ∉ Set.range (algebraMap F E)) :
    (basis (σ := σ) hE hω 2 : TypeWAlgebra E σ ω) = ⟨0, 1⟩ := by
  ext <;> simp [basis, Module.Basis.coe_ofEquivFun]

@[simp]
theorem basis_three (hE : Module.finrank F E = 2) (hω : ω ∉ Set.range (algebraMap F E)) :
    (basis (σ := σ) hE hω 3 : TypeWAlgebra E σ ω) = ⟨0, ω⟩ := by
  ext <;> simp [basis, Module.Basis.coe_ofEquivFun]

/-- `TypeWAlgebra E σ ω` has $F$-dimension $4$ (`fddaf2.tex:1914`). -/
theorem finrank_eq_four (hE : Module.finrank F E = 2)
    (hω : ω ∉ Set.range (algebraMap F E)) :
    Module.finrank F (TypeWAlgebra E σ ω) = 4 := by
  rw [Module.finrank_eq_card_basis (basis (σ := σ) hE hω), Fintype.card_fin]

/-! ### Section 6: Lemma 6.1 and $GL_2(E)$ right-multiplication action -/

/-- **Lemma 6.1** (`fddaf2.tex:1940-1942`): for $j = (0, 1)$ and any $x \in A$,
$(jx)j = j(xj)$ if and only if $x \in A_0$ (i.e. $x_2 = 0$). -/
theorem j_mul_j_assoc_iff (hE : Module.finrank F E = 2) (hσ : σ ≠ 1)
    (hω : ω ∉ Set.range (algebraMap F E)) (x : TypeWAlgebra E σ ω) :
    (j * x) * j = j * (x * j) ↔ x.snd = 0 := by
  have hσω : σ ω - ω ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hω ((quadAut_fixed_iff hE σ hσ ω).mp h)
  rw [TypeWAlgebra.ext_iff]
  simp only [mul_fst, mul_snd, j_fst, j_snd]
  simp only [zero_mul, mul_zero, map_zero, map_one, mul_one, one_mul,
    zero_add, add_zero, map_mul, true_and]
  constructor
  · intro h
    have hmul : (σ ω - ω) * σ x.snd = 0 := by
      rw [sub_mul, sub_eq_zero]
      exact h
    have hsb : σ x.snd = 0 := (mul_eq_zero.mp hmul).resolve_left hσω
    exact (map_eq_zero_iff σ σ.injective).mp hsb
  · intro hx
    simp [hx]

/-- $A_0 = E \oplus 0$ is the full nucleus $N(A)$ of `TypeWAlgebra E σ ω`
(`fddaf2.tex:225, 1940-1942`). -/
theorem nucleus_eq_subalgebraBase (hE : Module.finrank F E = 2) (hσ : σ ≠ 1)
    (hω : ω ∉ Set.range (algebraMap F E)) :
    NonAssocRing.nucleus (TypeWAlgebra E σ ω) =
      (subalgebraBase (E := E) (σ := σ) (ω := ω)).toNonUnitalSubring := by
  refine le_antisymm (fun x hx ↦ ?_) (subalgebraBase_le_nucleus hE hσ)
  rw [NonAssocRing.mem_nucleus_iff, NonAssocRing.mem_middleNucleus_iff_mul_assoc] at hx
  exact (j_mul_j_assoc_iff hE hσ hω x).mp (hx.2.1 j j)

/-- Right multiplication of a pair $(x, y) \in A^2$ by $T \in M_2(E) \cong M_2(A_0)$,
sending $(x, y) \mapsto (x T_{00} + y T_{10}, x T_{01} + y T_{11})$ (`fddaf2.tex:1964`). -/
@[expose] def pairMulMat (p : TypeWAlgebra E σ ω × TypeWAlgebra E σ ω)
    (T : Matrix (Fin 2) (Fin 2) E) : TypeWAlgebra E σ ω × TypeWAlgebra E σ ω :=
  (rightScale p.1 (T 0 0) + rightScale p.2 (T 1 0),
    rightScale p.1 (T 0 1) + rightScale p.2 (T 1 1))

@[simp]
theorem pairMulMat_fst (p : TypeWAlgebra E σ ω × TypeWAlgebra E σ ω)
    (T : Matrix (Fin 2) (Fin 2) E) :
    (pairMulMat p T).1 = rightScale p.1 (T 0 0) + rightScale p.2 (T 1 0) := rfl

@[simp]
theorem pairMulMat_snd (p : TypeWAlgebra E σ ω × TypeWAlgebra E σ ω)
    (T : Matrix (Fin 2) (Fin 2) E) :
    (pairMulMat p T).2 = rightScale p.1 (T 0 1) + rightScale p.2 (T 1 1) := rfl

@[simp]
theorem pairMulMat_one (p : TypeWAlgebra E σ ω × TypeWAlgebra E σ ω) :
    pairMulMat p (1 : Matrix (Fin 2) (Fin 2) E) = p := by
  ext <;> simp

theorem pairMulMat_mul (p : TypeWAlgebra E σ ω × TypeWAlgebra E σ ω)
    (T U : Matrix (Fin 2) (Fin 2) E) :
    pairMulMat (pairMulMat p T) U = pairMulMat p (T * U) := by
  ext <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, rightScale_add, add_rightScale,
      rightScale_mul] <;>
    ring

theorem pairMulMat_left_mul (hE : Module.finrank F E = 2) (hσ : σ ≠ 1)
    (a : TypeWAlgebra E σ ω) (p : TypeWAlgebra E σ ω × TypeWAlgebra E σ ω)
    (T : Matrix (Fin 2) (Fin 2) E) :
    pairMulMat (a * p.1, a * p.2) T = (a * (pairMulMat p T).1, a * (pairMulMat p T).2) := by
  ext <;> simp [mul_add, rightScale_mul_assoc hE hσ]

theorem pairMulMat_leftScale (k : E) (p : TypeWAlgebra E σ ω × TypeWAlgebra E σ ω)
    (T : Matrix (Fin 2) (Fin 2) E) :
    pairMulMat (leftScale k p.1, leftScale k p.2) T =
      (leftScale k (pairMulMat p T).1, leftScale k (pairMulMat p T).2) := by
  ext <;> simp [leftScale_add, leftScale_rightScale_comm]

end DivisionAndBasis

end TypeWAlgebra

section OrbitClassification

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {σ : E ≃ₐ[F] E} {ω : E}

/-- **Proposition 6.2** (`fddaf2.tex:1946-1959`): for any $t \in E$ with $t \ne 0$ and any
$x, y \in A$, $A(t \cdot x, t \cdot y) = A(x, y)$. -/
theorem leftOrbitSubmodule_typeW_smul_left (hE : Module.finrank F E = 2) (hσ : σ ≠ 1)
    {t : E} (ht : t ≠ 0) (x y : TypeWAlgebra E σ ω) :
    leftOrbitSubmodule F (TypeWAlgebra.leftScale t x) (TypeWAlgebra.leftScale t y) =
      leftOrbitSubmodule F x y := by
  have hle : ∀ (s : E) (u v : TypeWAlgebra E σ ω),
      leftOrbitSubmodule F (TypeWAlgebra.leftScale s u) (TypeWAlgebra.leftScale s v) ≤
        leftOrbitSubmodule F u v := by
    intro s u v p hp
    rcases (mem_leftOrbitSubmodule_iff F).mp hp with ⟨a, ha1, ha2⟩
    refine (mem_leftOrbitSubmodule_iff F).mpr ⟨TypeWAlgebra.rightScale a s, ?_, ?_⟩
    · rw [TypeWAlgebra.rightScale_mul_left_assoc hE hσ, ha1]
    · rw [TypeWAlgebra.rightScale_mul_left_assoc hE hσ, ha2]
  refine le_antisymm (hle t x y) ?_
  have hinv : TypeWAlgebra.leftScale t⁻¹ (TypeWAlgebra.leftScale t x) = x ∧
      TypeWAlgebra.leftScale t⁻¹ (TypeWAlgebra.leftScale t y) = y := by
    refine ⟨?_, ?_⟩ <;>
      rw [← TypeWAlgebra.mul_leftScale, inv_mul_cancel₀ ht, TypeWAlgebra.one_leftScale]
  conv_lhs => rw [← hinv.1, ← hinv.2]
  exact hle t⁻¹ _ _

/-- **Proposition 6.3 (isomorphism)** (`fddaf2.tex:1962-1970`): for any $T \in GL_2(E)$,
$(x, y) \mapsto (x, y)T$ restricts to an $F$-linear isomorphism $A(x, y) \simeqₗ[F] A((x, y)T)$. -/
noncomputable def leftOrbitSubmodule_typeW_gl2_equiv (hE : Module.finrank F E = 2) (hσ : σ ≠ 1)
    {T : Matrix (Fin 2) (Fin 2) E} (hT : IsUnit T) (x y : TypeWAlgebra E σ ω) :
    leftOrbitSubmodule F x y ≃ₗ[F]
      leftOrbitSubmodule F (TypeWAlgebra.pairMulMat (x, y) T).1
        (TypeWAlgebra.pairMulMat (x, y) T).2 := by
  let Tinv : Matrix (Fin 2) (Fin 2) E := ↑hT.unit⁻¹
  have hTTinv : T * Tinv = 1 := Units.mul_inv hT.unit
  have hTinvT : Tinv * T = 1 := Units.inv_mul hT.unit
  refine
    { toFun := fun p ↦
        ⟨TypeWAlgebra.pairMulMat p.1 T, by
          rcases (mem_leftOrbitSubmodule_iff F).mp p.2 with ⟨a, ha1, ha2⟩
          have hp : p.1 = (a * x, a * y) := Prod.ext ha1.symm ha2.symm
          have h := TypeWAlgebra.pairMulMat_left_mul hE hσ a (x, y) T
          refine (mem_leftOrbitSubmodule_iff F).mpr ⟨a, ?_, ?_⟩
          · rw [hp, congrArg Prod.fst h]
          · rw [hp, congrArg Prod.snd h]⟩
      invFun := fun q ↦
        ⟨TypeWAlgebra.pairMulMat q.1 Tinv, by
          rcases (mem_leftOrbitSubmodule_iff F).mp q.2 with ⟨a, ha1, ha2⟩
          have hq : q.1 = (a * (TypeWAlgebra.pairMulMat (x, y) T).1,
              a * (TypeWAlgebra.pairMulMat (x, y) T).2) := Prod.ext ha1.symm ha2.symm
          have h := TypeWAlgebra.pairMulMat_left_mul hE hσ a (TypeWAlgebra.pairMulMat (x, y) T) Tinv
          rw [TypeWAlgebra.pairMulMat_mul, hTTinv, TypeWAlgebra.pairMulMat_one] at h
          refine (mem_leftOrbitSubmodule_iff F).mpr ⟨a, ?_, ?_⟩
          · rw [hq, congrArg Prod.fst h]
          · rw [hq, congrArg Prod.snd h]⟩
      left_inv := fun p ↦ Subtype.ext <| by
        dsimp only
        rw [TypeWAlgebra.pairMulMat_mul, hTTinv, TypeWAlgebra.pairMulMat_one]
      right_inv := fun q ↦ Subtype.ext <| by
        dsimp only
        rw [TypeWAlgebra.pairMulMat_mul, hTinvT, TypeWAlgebra.pairMulMat_one]
      map_add' := fun p q ↦ Subtype.ext <| by
        change TypeWAlgebra.pairMulMat (p.1 + q.1) T =
          TypeWAlgebra.pairMulMat p.1 T + TypeWAlgebra.pairMulMat q.1 T
        ext <;> simp [TypeWAlgebra.rightScale_add, add_add_add_comm]
      map_smul' := fun r p ↦ Subtype.ext <| by
        change TypeWAlgebra.pairMulMat (r • p.1) T =
          r • TypeWAlgebra.pairMulMat p.1 T
        ext <;> simp [Algebra.smul_def] <;> ring }

/-- **Proposition 6.3 (equality preservation)** (`fddaf2.tex:1962-1970`): for $T \in GL_2(E)$,
$A(x, y) = A(x', y')$ if and only if $A((x, y)T) = A((x', y')T)$. -/
theorem leftOrbitSubmodule_typeW_gl2_eq_iff (hE : Module.finrank F E = 2) (hσ : σ ≠ 1)
    {T : Matrix (Fin 2) (Fin 2) E} (hT : IsUnit T) (x y x' y' : TypeWAlgebra E σ ω) :
    leftOrbitSubmodule F x y = leftOrbitSubmodule F x' y' ↔
      leftOrbitSubmodule F (TypeWAlgebra.pairMulMat (x, y) T).1
        (TypeWAlgebra.pairMulMat (x, y) T).2 =
      leftOrbitSubmodule F (TypeWAlgebra.pairMulMat (x', y') T).1
        (TypeWAlgebra.pairMulMat (x', y') T).2 := by
  let Tinv : Matrix (Fin 2) (Fin 2) E := ↑hT.unit⁻¹
  have hTTinv : T * Tinv = 1 := Units.mul_inv hT.unit
  have hmap : ∀ (u v u' v' : TypeWAlgebra E σ ω) (M : Matrix (Fin 2) (Fin 2) E),
      leftOrbitSubmodule F u v = leftOrbitSubmodule F u' v' →
      leftOrbitSubmodule F (TypeWAlgebra.pairMulMat (u, v) M).1
        (TypeWAlgebra.pairMulMat (u, v) M).2 =
      leftOrbitSubmodule F (TypeWAlgebra.pairMulMat (u', v') M).1
        (TypeWAlgebra.pairMulMat (u', v') M).2 := by
    intro u v u' v' M heq
    ext q
    simp only [mem_leftOrbitSubmodule_iff]
    constructor
    · rintro ⟨a, ha1, ha2⟩
      have hmem : (a * u, a * v) ∈ leftOrbitSubmodule F u' v' :=
        heq ▸ pair_mul_mem_leftOrbitSubmodule F a u v
      rcases (mem_leftOrbitSubmodule_iff F).mp hmem with ⟨a', ha'1, ha'2⟩
      have hpair : TypeWAlgebra.pairMulMat (a * u, a * v) M =
          TypeWAlgebra.pairMulMat (a' * u', a' * v') M :=
        congrArg (fun p ↦ TypeWAlgebra.pairMulMat p M) (Prod.ext ha'1.symm ha'2.symm)
      rw [TypeWAlgebra.pairMulMat_left_mul hE hσ a (u, v) M,
        TypeWAlgebra.pairMulMat_left_mul hE hσ a' (u', v') M] at hpair
      exact ⟨a', (congrArg Prod.fst hpair).symm.trans ha1,
        (congrArg Prod.snd hpair).symm.trans ha2⟩
    · rintro ⟨a', ha'1, ha'2⟩
      have hmem : (a' * u', a' * v') ∈ leftOrbitSubmodule F u v :=
        heq.symm ▸ pair_mul_mem_leftOrbitSubmodule F a' u' v'
      rcases (mem_leftOrbitSubmodule_iff F).mp hmem with ⟨a, ha1, ha2⟩
      have hpair : TypeWAlgebra.pairMulMat (a' * u', a' * v') M =
          TypeWAlgebra.pairMulMat (a * u, a * v) M :=
        congrArg (fun p ↦ TypeWAlgebra.pairMulMat p M) (Prod.ext ha1.symm ha2.symm)
      rw [TypeWAlgebra.pairMulMat_left_mul hE hσ a' (u', v') M,
        TypeWAlgebra.pairMulMat_left_mul hE hσ a (u, v) M] at hpair
      exact ⟨a, (congrArg Prod.fst hpair).symm.trans ha'1,
        (congrArg Prod.snd hpair).symm.trans ha'2⟩
  refine ⟨hmap x y x' y' T, fun h ↦ ?_⟩
  have h' := hmap _ _ _ _ Tinv h
  rwa [TypeWAlgebra.pairMulMat_mul, TypeWAlgebra.pairMulMat_mul, hTTinv,
    TypeWAlgebra.pairMulMat_one, TypeWAlgebra.pairMulMat_one] at h'

private lemma leftOrbitSubmodule_zero_right_eq_zero_right (hE : Module.finrank F E = 2)
    (hσ : σ ≠ 1) (hω : ω ∉ Set.range (algebraMap F E))
    {y y' : TypeWAlgebra E σ ω} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    leftOrbitSubmodule F (0 : TypeWAlgebra E σ ω) y =
      leftOrbitSubmodule F (0 : TypeWAlgebra E σ ω) y' := by
  have hsurj : ∀ {z : TypeWAlgebra E σ ω}, z ≠ 0 →
      Function.Surjective (LinearMap.mulRight F z) := fun hz ↦
    ((Module.End.isUnit_iff _).mp (TypeWAlgebra.isUnit_mulRight hE hσ hω hz)).2
  ext ⟨p, q⟩
  simp only [mem_leftOrbitSubmodule_iff, mul_zero]
  constructor
  · rintro ⟨a, rfl, _⟩
    obtain ⟨a', ha'⟩ := hsurj hy' q
    exact ⟨a', rfl, ha'⟩
  · rintro ⟨a', rfl, _⟩
    obtain ⟨a, ha⟩ := hsurj hy q
    exact ⟨a, rfl, ha⟩

/-- **Theorem 2.2 / Theorem 6.4** (`fddaf2.tex:275-287, 1974-2055`): for nonzero elements
$x, y, x', y'$ in the type W division algebra $A$, $A(x, y) = A(x', y')$ if and only if either
(i) $x' = l \cdot x$ and $y' = l \cdot y$ for some $l \in E^\times$, or
(ii) $x = y \cdot m$ and $x' = y' \cdot m$ for some $m \in E^\times$. -/
theorem leftOrbitSubmodule_typeW_eq_iff (hE : Module.finrank F E = 2) (hσ : σ ≠ 1)
    (hω : ω ∉ Set.range (algebraMap F E)) {x y x' y' : TypeWAlgebra E σ ω}
    (hx : x ≠ 0) (hy : y ≠ 0) (hx' : x' ≠ 0) (hy' : y' ≠ 0) :
    leftOrbitSubmodule F x y = leftOrbitSubmodule F x' y' ↔
      (∃ l : Eˣ, x' = TypeWAlgebra.leftScale (l : E) x ∧
        y' = TypeWAlgebra.leftScale (l : E) y) ∨
      (∃ m : Eˣ, x = TypeWAlgebra.rightScale y (m : E) ∧
        x' = TypeWAlgebra.rightScale y' (m : E)) := by
  constructor
  · intro heq
    let T : Matrix (Fin 2) (Fin 2) E := !![x.fst, y.fst; x.snd, y.snd]
    have h1jT : TypeWAlgebra.pairMulMat (1, TypeWAlgebra.j) T = (x, y) := by
      ext <;> simp [T]
    by_cases hdet : T.det = 0
    · right
      have hrel : x.fst * y.snd = y.fst * x.snd := by
        have h := hdet
        simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, sub_eq_zero, T] at h
        exact h
      obtain ⟨t, ht0, hyt⟩ : ∃ t : E, t ≠ 0 ∧ y = TypeWAlgebra.rightScale x t := by
        by_cases ha : x.fst = 0
        · have hb : x.snd ≠ 0 := fun hb0 ↦ hx (TypeWAlgebra.ext ha hb0)
          have hc : y.fst = 0 := by
            rw [ha, zero_mul] at hrel
            exact (mul_eq_zero.mp hrel.symm).resolve_right hb
          have hd : y.snd ≠ 0 := fun hd0 ↦ hy (TypeWAlgebra.ext hc hd0)
          refine ⟨y.snd / x.snd, div_ne_zero hd hb, ?_⟩
          ext
          · simp [ha, hc]
          · simp [mul_div_cancel₀ _ hb]
        · refine ⟨y.fst / x.fst, ?_, ?_⟩
          · intro hdiv
            have hc : y.fst = 0 := (div_eq_zero_iff.mp hdiv).resolve_right ha
            have hd : y.snd = 0 := by
              rw [hc, zero_mul] at hrel
              exact (mul_eq_zero.mp hrel).resolve_left ha
            exact hy (TypeWAlgebra.ext hc hd)
          · ext
            · simp [mul_div_cancel₀ _ ha]
            · apply mul_left_cancel₀ ha
              simp only [TypeWAlgebra.rightScale_snd]
              calc x.fst * y.snd
                  = y.fst * x.snd := hrel
                _ = (x.fst * (y.fst / x.fst)) * x.snd := by rw [mul_div_cancel₀ _ ha]
                _ = x.fst * (x.snd * (y.fst / x.fst)) := by ring
      have hy't : y' = TypeWAlgebra.rightScale x' t := by
        have hmem : (1 * x', 1 * y') ∈ leftOrbitSubmodule F x y :=
          heq ▸ pair_mul_mem_leftOrbitSubmodule F 1 x' y'
        rcases (mem_leftOrbitSubmodule_iff F).mp hmem with ⟨u, hu1, hu2⟩
        simp only [one_mul] at hu1 hu2
        rw [← hu2, hyt, ← TypeWAlgebra.rightScale_mul_assoc hE hσ, hu1]
      refine ⟨(Units.mk0 t ht0)⁻¹, ?_, ?_⟩
      · simp [hyt, ← TypeWAlgebra.rightScale_mul, mul_inv_cancel₀ ht0]
      · simp [hy't, ← TypeWAlgebra.rightScale_mul, mul_inv_cancel₀ ht0]
    · left
      have hT : IsUnit T :=
        (Matrix.isUnit_iff_isUnit_det T).mpr (Ne.isUnit hdet)
      let Tinv : Matrix (Fin 2) (Fin 2) E := ↑hT.unit⁻¹
      have hTTinv : T * Tinv = 1 := Units.mul_inv hT.unit
      have hTinvT : Tinv * T = 1 := Units.inv_mul hT.unit
      have hTinv : IsUnit Tinv := ⟨hT.unit⁻¹, rfl⟩
      have hxyTinv : TypeWAlgebra.pairMulMat (x, y) Tinv = (1, TypeWAlgebra.j) := by
        rw [← h1jT, TypeWAlgebra.pairMulMat_mul, hTTinv, TypeWAlgebra.pairMulMat_one]
      set tx' := (TypeWAlgebra.pairMulMat (x', y') Tinv).1
      set ty' := (TypeWAlgebra.pairMulMat (x', y') Tinv).2
      have heq1j : leftOrbitSubmodule F (1 : TypeWAlgebra E σ ω) TypeWAlgebra.j =
          leftOrbitSubmodule F tx' ty' := by
        have h := (leftOrbitSubmodule_typeW_gl2_eq_iff hE hσ hTinv x y x' y').mp heq
        rwa [hxyTinv] at h
      have h_assoc : ∀ a : TypeWAlgebra E σ ω, (a * tx') * TypeWAlgebra.j = a * ty' := by
        intro a
        have hmem : (a * tx', a * ty') ∈ leftOrbitSubmodule F 1 TypeWAlgebra.j :=
          heq1j.symm ▸ pair_mul_mem_leftOrbitSubmodule F a tx' ty'
        rcases (mem_leftOrbitSubmodule_iff F).mp hmem with ⟨u, hu1, hu2⟩
        dsimp only at hu1 hu2
        rw [mul_one] at hu1
        rw [← hu1, hu2]
      have htxj : tx' * TypeWAlgebra.j = ty' := by
        simpa using h_assoc 1
      have hjtxj : (TypeWAlgebra.j * tx') * TypeWAlgebra.j =
          TypeWAlgebra.j * (tx' * TypeWAlgebra.j) := by
        rw [htxj]
        exact h_assoc TypeWAlgebra.j
      have htx_snd : tx'.snd = 0 :=
        (TypeWAlgebra.j_mul_j_assoc_iff hE hσ hω tx').mp hjtxj
      set l₀ : E := tx'.fst
      have htx_eq : tx' = TypeWAlgebra.leftScale l₀ 1 := by
        ext <;> simp [htx_snd, l₀]
      have hty_eq : ty' = TypeWAlgebra.leftScale l₀ TypeWAlgebra.j := by
        rw [← htxj, htx_eq, ← TypeWAlgebra.leftScale_mul_assoc hE hσ, one_mul]
      have hl0 : l₀ ≠ 0 := by
        intro h0
        have htx0 : tx' = 0 := TypeWAlgebra.ext h0 htx_snd
        have hty0 : ty' = 0 := by rw [← htxj, htx0, zero_mul]
        have hp0 : TypeWAlgebra.pairMulMat (tx', ty') T = (0, 0) := by
          ext <;> simp [htx0, hty0]
        have hp' : TypeWAlgebra.pairMulMat (tx', ty') T = (x', y') := by
          change TypeWAlgebra.pairMulMat (TypeWAlgebra.pairMulMat (x', y') Tinv) T = (x', y')
          rw [TypeWAlgebra.pairMulMat_mul, hTinvT, TypeWAlgebra.pairMulMat_one]
        exact hx' (congrArg Prod.fst (hp'.symm.trans hp0))
      have hp' : TypeWAlgebra.pairMulMat (tx', ty') T = (x', y') := by
        change TypeWAlgebra.pairMulMat (TypeWAlgebra.pairMulMat (x', y') Tinv) T = (x', y')
        rw [TypeWAlgebra.pairMulMat_mul, hTinvT, TypeWAlgebra.pairMulMat_one]
      have hsc : TypeWAlgebra.pairMulMat (tx', ty') T =
          (TypeWAlgebra.leftScale l₀ x, TypeWAlgebra.leftScale l₀ y) := by
        rw [htx_eq, hty_eq, TypeWAlgebra.pairMulMat_leftScale l₀ (1, TypeWAlgebra.j) T, h1jT]
      refine ⟨Units.mk0 l₀ hl0, ?_, ?_⟩
      · exact congrArg Prod.fst (hp'.symm.trans hsc)
      · exact congrArg Prod.snd (hp'.symm.trans hsc)
  · rintro (⟨l, rfl, rfl⟩ | ⟨m, rfl, rfl⟩)
    · exact (leftOrbitSubmodule_typeW_smul_left hE hσ l.ne_zero x y).symm
    · let T : Matrix (Fin 2) (Fin 2) E := !![1, 0; -(m : E), 1]
      have hT : IsUnit T := by
        rw [Matrix.isUnit_iff_isUnit_det]
        have hdet : T.det = 1 := by
          simp [Matrix.det_fin_two, T]
        rw [hdet]
        exact isUnit_one
      have hp1 : TypeWAlgebra.pairMulMat (TypeWAlgebra.rightScale y (m : E), y) T = (0, y) := by
        ext <;> simp [T, TypeWAlgebra.rightScale_fst, TypeWAlgebra.rightScale_snd]
      have hp2 : TypeWAlgebra.pairMulMat (TypeWAlgebra.rightScale y' (m : E), y') T = (0, y') := by
        ext <;> simp [T, TypeWAlgebra.rightScale_fst, TypeWAlgebra.rightScale_snd]
      rw [leftOrbitSubmodule_typeW_gl2_eq_iff hE hσ hT, hp1, hp2]
      exact leftOrbitSubmodule_zero_right_eq_zero_right hE hσ hω hy hy'

/-- **Introduction Theorem 2** (`fddaf2.tex:101-115`): specialization of Theorem 2.2 to
$F = \mathbf{F}_2$, $E = \mathbf{F}_4$, $\sigma(a) = a^2$, and
$\omega \in \mathbf{F}_4 \setminus \mathbf{F}_2$. -/
theorem leftOrbitSubmodule_typeW_f4_eq_iff
    {ω : GaloisField 2 2} (hω : ω ∉ Set.range (algebraMap (ZMod 2) (GaloisField 2 2)))
    {x y x' y' : TypeWAlgebra (GaloisField 2 2) (GaloisField.quadraticFrobeniusAlgEquiv 2) ω}
    (hx : x ≠ 0) (hy : y ≠ 0) (hx' : x' ≠ 0) (hy' : y' ≠ 0) :
    leftOrbitSubmodule (ZMod 2) x y = leftOrbitSubmodule (ZMod 2) x' y' ↔
      (∃ l : (GaloisField 2 2)ˣ, x' = TypeWAlgebra.leftScale (l : GaloisField 2 2) x ∧
        y' = TypeWAlgebra.leftScale (l : GaloisField 2 2) y) ∨
      (∃ m : (GaloisField 2 2)ˣ, x = TypeWAlgebra.rightScale y (m : GaloisField 2 2) ∧
        x' = TypeWAlgebra.rightScale y' (m : GaloisField 2 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact leftOrbitSubmodule_typeW_eq_iff (GaloisField.finrank 2 (by decide))
    (GaloisField.quadraticFrobeniusAlgEquiv_ne_one 2) hω hx hy hx' hy'

end OrbitClassification

end Papers.arxiv_2607_20932
