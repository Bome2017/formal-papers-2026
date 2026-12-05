module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyang Lu, Yanyong Hong, "Jacobi
   algebras and Jacobi Novikov-Poisson algebras", arXiv:2602.12516,
   https://arxiv.org/abs/2602.12516. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_12516/README.md.
-/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Study's Classification of 3-Dimensional Complex Commutative Associative Algebras

This module formalizes the four isomorphism classes of 3-dimensional complex unital commutative
associative algebras (Study 1890), used as the underlying associative algebras in Proposition 2.11
and Proposition 3.12 of `arXiv:2602.12516`.

## Main declarations
- `Alg3C1`, `Alg3C2`, `Alg3C3`, `Alg3C4`: the four canonical 3-dimensional complex unital
  commutative associative algebras (`ℂ[t]/(t³)`, `ℂ × ℂ[t]/(t²)`, `ℂ × ℂ × ℂ`, and
  `ℂ[s, t]/(s², st, t²)`), together with their `CommRing`, `Algebra ℂ`, basis, and automorphism
  APIs.
- `exists_algEquiv_alg3`: Study's (1890) classification theorem that every 3-dimensional complex
  unital commutative associative algebra is `ℂ`-algebra isomorphic to `Alg3C1`, `Alg3C2`, `Alg3C3`,
  or `Alg3C4`.

## Source correspondence
- Background classification cited in the proof of Proposition 2.11 (`\label{3-dim-classi}`, line
  945 of `arXiv:2602.12516`, citing Study 1890).
-/

public section

namespace Papers.arxiv_2602_12516

/-! ### 1. The Four 3-Dimensional Complex Commutative Associative Algebras -/

/-- Auxiliary `CommRing` builder for 3-dimensional complex coordinate algebras with multiplication
`(a₁, a₂, a₃) * (b₁, b₂, b₃) = (a₁ b₁, a₁ b₂ + a₂ b₁ + α a₂ b₂, a₁ b₃ + a₃ b₁ + β a₂ b₂ + γ a₃ b₃)`
satisfying `α * β = 0` and `β * γ = 0`. -/
@[instance_reducible]
def mkTripleCommRing {A : Type} (mk : ℂ → ℂ → ℂ → A) (fx fy fz : A → ℂ)
    (hext : ∀ a b, fx a = fx b → fy a = fy b → fz a = fz b → a = b)
    (hx : ∀ x y z, fx (mk x y z) = x) (hy : ∀ x y z, fy (mk x y z) = y)
    (hz : ∀ x y z, fz (mk x y z) = z)
    (α β γ : ℂ) (hαβ : α * β = 0) (hβγ : β * γ = 0) : CommRing A :=
  let zA : A := mk 0 0 0; let oA : A := mk 1 0 0
  let addA (a b : A) : A := mk (fx a + fx b) (fy a + fy b) (fz a + fz b)
  let negA (a : A) : A := mk (-fx a) (-fy a) (-fz a)
  let subA (a b : A) : A := mk (fx a - fx b) (fy a - fy b) (fz a - fz b)
  let nsA (n : ℕ) (a : A) : A := mk (n * fx a) (n * fy a) (n * fz a)
  let zsA (n : ℤ) (a : A) : A := mk (n * fx a) (n * fy a) (n * fz a)
  let mulA (a b : A) : A := mk (fx a * fx b)
    (fx a * fy b + fy a * fx b + α * fy a * fy b)
    (fx a * fz b + fz a * fx b + β * fy a * fy b + γ * fz a * fz b)
  have hmk : ∀ a, mk (fx a) (fy a) (fz a) = a := fun a ↦ hext _ _ (hx _ _ _) (hy _ _ _) (hz _ _ _)
  have mk3 : ∀ {x₁ y₁ z₁ x₂ y₂ z₂}, x₁ = x₂ → y₁ = y₂ → z₁ = z₂ → mk x₁ y₁ z₁ = mk x₂ y₂ z₂ :=
    fun h1 h2 h3 ↦ by rw [h1, h2, h3]
  { zero := zA, one := oA, add := addA, neg := negA, sub := subA, mul := mulA
    nsmul := nsA, zsmul := zsA
    add_assoc := fun a b c ↦ by
      change addA (addA a b) c = addA a (addA b c); simp only [addA, hx, hy, hz, add_assoc]
    zero_add := fun a ↦ by change addA zA a = a; simp only [addA, zA, hx, hy, hz, zero_add, hmk]
    add_zero := fun a ↦ by change addA a zA = a; simp only [addA, zA, hx, hy, hz, add_zero, hmk]
    neg_add_cancel := fun a ↦ by
      change addA (negA a) a = zA; simp only [addA, negA, zA, hx, hy, hz, neg_add_cancel]
    sub_eq_add_neg := fun a b ↦ by
      change subA a b = addA a (negA b); simp only [subA, addA, negA, hx, hy, hz, sub_eq_add_neg]
    add_comm := fun a b ↦ by change addA a b = addA b a; simp only [addA, add_comm]
    nsmul_zero := fun a ↦ by change nsA 0 a = zA; simp only [nsA, zA, Nat.cast_zero, zero_mul]
    nsmul_succ := fun n a ↦ by
      change nsA (n + 1) a = addA (nsA n a) a; simp only [nsA, addA, hx, hy, hz]
      exact mk3 (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    zsmul_zero' := fun a ↦ by change zsA 0 a = zA; simp only [zsA, zA, Int.cast_zero, zero_mul]
    zsmul_succ' := fun n a ↦ by
      change zsA (Int.ofNat n.succ) a = addA (zsA (Int.ofNat n) a) a
      simp only [zsA, addA, hx, hy, hz, Int.ofNat_eq_natCast, Int.cast_natCast]
      exact mk3 (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    zsmul_neg' := fun n a ↦ by
      change zsA (Int.negSucc n) a = negA (zsA ↑n.succ a); simp only [zsA, negA, hx, hy, hz]
      exact mk3 (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    left_distrib := fun a b c ↦ by
      change mulA a (addA b c) = addA (mulA a b) (mulA a c)
      simp only [mulA, addA, hx, hy, hz]; exact mk3 (by ring) (by ring) (by ring)
    right_distrib := fun a b c ↦ by
      change mulA (addA a b) c = addA (mulA a c) (mulA b c)
      simp only [mulA, addA, hx, hy, hz]; exact mk3 (by ring) (by ring) (by ring)
    zero_mul := fun a ↦ by
      change mulA zA a = zA; simp only [mulA, zA, hx, hy, hz]
      exact mk3 (by ring) (by ring) (by ring)
    mul_zero := fun a ↦ by
      change mulA a zA = zA; simp only [mulA, zA, hx, hy, hz]
      exact mk3 (by ring) (by ring) (by ring)
    mul_assoc := fun a b c ↦ by
      change mulA (mulA a b) c = mulA a (mulA b c); simp only [mulA, hx, hy, hz]
      exact mk3 (by ring) (by ring)
        (by linear_combination 0 * hαβ + (fy a * fy b * fz c - fz a * fy b * fy c) * hβγ)
    one_mul := fun a ↦ by
      change mulA oA a = a; simp only [mulA, oA, hx, hy, hz]
      exact (mk3 (by ring) (by ring) (by ring)).trans (hmk a)
    mul_one := fun a ↦ by
      change mulA a oA = a; simp only [mulA, oA, hx, hy, hz]
      exact (mk3 (by ring) (by ring) (by ring)).trans (hmk a)
    mul_comm := fun a b ↦ by
      change mulA a b = mulA b a; simp only [mulA]; exact mk3 (by ring) (by ring) (by ring) }

/-- Auxiliary `Algebra ℂ` builder for 3-dimensional complex coordinate algebras. -/
@[instance_reducible]
def mkTripleAlgebra {A : Type} [CommRing A] (mk : ℂ → ℂ → ℂ → A) (fx fy fz : A → ℂ)
    (hext : ∀ a b, fx a = fx b → fy a = fy b → fz a = fz b → a = b)
    (hx : ∀ x y z, fx (mk x y z) = x) (hy : ∀ x y z, fy (mk x y z) = y)
    (hz : ∀ x y z, fz (mk x y z) = z)
    (hone : fx 1 = 1 ∧ fy 1 = 0 ∧ fz 1 = 0) (hzero : fx 0 = 0 ∧ fy 0 = 0 ∧ fz 0 = 0)
    (hadd : ∀ a b, fx (a + b) = fx a + fx b ∧ fy (a + b) = fy a + fy b ∧ fz (a + b) = fz a + fz b)
    (hmul : ∀ a b, fx (a * b) = fx a * fx b ∧ fy (a * b) = fx a * fy b + fy a * fx b +
      (fy (mk 0 1 0 * mk 0 1 0)) * fy a * fy b ∧ fz (a * b) = fx a * fz b + fz a * fx b +
        (fz (mk 0 1 0 * mk 0 1 0)) * fy a * fy b + (fz (mk 0 0 1 * mk 0 0 1)) * fz a * fz b) :
    Algebra ℂ A where
  smul c a := mk (c * fx a) (c * fy a) (c * fz a)
  algebraMap :=
    { toFun := fun c ↦ mk c 0 0
      map_one' := hext _ _ (by rw [hx, hone.1]) (by rw [hy, hone.2.1]) (by rw [hz, hone.2.2])
      map_zero' := hext _ _ (by rw [hx, hzero.1]) (by rw [hy, hzero.2.1]) (by rw [hz, hzero.2.2])
      map_mul' := fun _ _ ↦ hext _ _ (by rw [(hmul _ _).1, hx, hx, hx])
        (by rw [(hmul _ _).2.1, hx, hx, hy, hy, hy]; ring)
        (by rw [(hmul _ _).2.2, hx, hx, hy, hy, hz, hz, hz]; ring)
      map_add' := fun _ _ ↦ hext _ _ (by rw [(hadd _ _).1, hx, hx, hx])
        (by rw [(hadd _ _).2.1, hy, hy, hy]; ring) (by rw [(hadd _ _).2.2, hz, hz, hz]; ring) }
  commutes' _ _ := mul_comm _ _
  smul_def' c a := hext _ _
    (by change fx (mk (c * fx a) _ _) = fx (mk c 0 0 * a); rw [(hmul _ _).1, hx, hx])
    (by change fy (mk _ (c * fy a) _) = fy (mk c 0 0 * a); rw [(hmul _ _).2.1, hx, hy, hy]; ring)
    (by change fz (mk _ _ (c * fz a)) = fz (mk c 0 0 * a)
        rw [(hmul _ _).2.2, hx, hy, hz, hz]; ring)

private def mkTripleLinearEquivProd {A : Type} [AddCommMonoid A] [Module ℂ A]
    (mk : ℂ → ℂ → ℂ → A) (fx fy fz : A → ℂ)
    (hadd : ∀ a b, (fx (a + b), fy (a + b), fz (a + b)) = (fx a + fx b, fy a + fy b, fz a + fz b))
    (hsmul : ∀ (c : ℂ) a,
      (fx (c • a), fy (c • a), fz (c • a)) = (c * fx a, c * fy a, c * fz a))
    (hl : ∀ a, mk (fx a) (fy a) (fz a) = a)
    (hr : ∀ x y z, (fx (mk x y z), fy (mk x y z), fz (mk x y z)) = (x, y, z)) :
    A ≃ₗ[ℂ] ℂ × ℂ × ℂ where
  toFun a := (fx a, fy a, fz a); invFun p := mk p.1 p.2.1 p.2.2
  map_add' := hadd; map_smul' := hsmul
  left_inv := hl; right_inv p := hr p.1 p.2.1 p.2.2

/-- Type `(C1)` (`ℂ[t]/(t³)`): basis `e₁ = 1`, `e₂`, `e₃` with `e₂² = e₃`, `e₂ e₃ = e₃² = 0`. -/
@[ext] structure Alg3C1 where
  /-- Coordinate along `e₁ = 1`. -/
  x : ℂ
  /-- Coordinate along `e₂`. -/
  y : ℂ
  /-- Coordinate along `e₃`. -/
  z : ℂ

namespace Alg3C1

/-- Commutative ring structure on `Alg3C1`. -/
instance instCommRingAlg3C1 : CommRing Alg3C1 := mkTripleCommRing Alg3C1.mk Alg3C1.x Alg3C1.y
  Alg3C1.z (fun _ _ ↦ Alg3C1.ext) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) 0 1 0
  (zero_mul 1) (mul_zero 1)

@[simp] theorem zero_x : (0 : Alg3C1).x = 0 := by rfl
@[simp] theorem zero_y : (0 : Alg3C1).y = 0 := by rfl
@[simp] theorem zero_z : (0 : Alg3C1).z = 0 := by rfl
@[simp] theorem one_x : (1 : Alg3C1).x = 1 := by rfl
@[simp] theorem one_y : (1 : Alg3C1).y = 0 := by rfl
@[simp] theorem one_z : (1 : Alg3C1).z = 0 := by rfl
@[simp] theorem add_x (a b : Alg3C1) : (a + b).x = a.x + b.x := by rfl
@[simp] theorem add_y (a b : Alg3C1) : (a + b).y = a.y + b.y := by rfl
@[simp] theorem add_z (a b : Alg3C1) : (a + b).z = a.z + b.z := by rfl
@[simp] theorem neg_x (a : Alg3C1) : (-a).x = -a.x := by rfl
@[simp] theorem neg_y (a : Alg3C1) : (-a).y = -a.y := by rfl
@[simp] theorem neg_z (a : Alg3C1) : (-a).z = -a.z := by rfl
@[simp] theorem sub_x (a b : Alg3C1) : (a - b).x = a.x - b.x := by rfl
@[simp] theorem sub_y (a b : Alg3C1) : (a - b).y = a.y - b.y := by rfl
@[simp] theorem sub_z (a b : Alg3C1) : (a - b).z = a.z - b.z := by rfl
@[simp] theorem mul_x (a b : Alg3C1) : (a * b).x = a.x * b.x := by rfl
@[simp] theorem mul_y (a b : Alg3C1) : (a * b).y = a.x * b.y + a.y * b.x := by
  change a.x * b.y + a.y * b.x + 0 * a.y * b.y = _; ring
@[simp] theorem mul_z (a b : Alg3C1) : (a * b).z = a.x * b.z + a.y * b.y + a.z * b.x := by
  change a.x * b.z + a.z * b.x + 1 * a.y * b.y + 0 * a.z * b.z = _; ring

/-- `ℂ`-algebra structure on `Alg3C1`. -/
instance instAlgebraComplexAlg3C1 : Algebra ℂ Alg3C1 := mkTripleAlgebra Alg3C1.mk Alg3C1.x
  Alg3C1.y Alg3C1.z (fun _ _ ↦ Alg3C1.ext) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  ⟨one_x, one_y, one_z⟩ ⟨zero_x, zero_y, zero_z⟩ (fun _ _ ↦ ⟨add_x .., add_y .., add_z ..⟩)
  (fun _ _ ↦ ⟨mul_x .., by simp [mul_y], by simp [mul_z]; ring⟩)

@[simp] theorem smul_x (c : ℂ) (a : Alg3C1) : (c • a).x = c * a.x := by rfl
@[simp] theorem smul_y (c : ℂ) (a : Alg3C1) : (c • a).y = c * a.y := by rfl
@[simp] theorem smul_z (c : ℂ) (a : Alg3C1) : (c • a).z = c * a.z := by rfl
@[simp] theorem algebraMap_x (c : ℂ) : (algebraMap ℂ Alg3C1 c).x = c := by rfl
@[simp] theorem algebraMap_y (c : ℂ) : (algebraMap ℂ Alg3C1 c).y = 0 := by rfl
@[simp] theorem algebraMap_z (c : ℂ) : (algebraMap ℂ Alg3C1 c).z = 0 := by rfl
/-- First basis element `e₁ = 1` of `Alg3C1`. -/
def e₁ : Alg3C1 := ⟨1, 0, 0⟩
/-- Second basis element `e₂` of `Alg3C1`. -/
def e₂ : Alg3C1 := ⟨0, 1, 0⟩
/-- Third basis element `e₃` of `Alg3C1`. -/
def e₃ : Alg3C1 := ⟨0, 0, 1⟩
@[simp] theorem e₁_x : e₁.x = 1 := by rfl
@[simp] theorem e₁_y : e₁.y = 0 := by rfl
@[simp] theorem e₁_z : e₁.z = 0 := by rfl
@[simp] theorem e₂_x : e₂.x = 0 := by rfl
@[simp] theorem e₂_y : e₂.y = 1 := by rfl
@[simp] theorem e₂_z : e₂.z = 0 := by rfl
@[simp] theorem e₃_x : e₃.x = 0 := by rfl
@[simp] theorem e₃_y : e₃.y = 0 := by rfl
@[simp] theorem e₃_z : e₃.z = 1 := by rfl
theorem e₁_eq_one : Alg3C1.e₁ = 1 := by rfl
@[simp] theorem e₂_mul_e₂ : e₂ * e₂ = e₃ := by ext <;> simp
@[simp] theorem e₂_mul_e₃ : e₂ * e₃ = 0 := by ext <;> simp
@[simp] theorem e₃_mul_e₂ : e₃ * e₂ = 0 := by ext <;> simp
@[simp] theorem e₃_mul_e₃ : e₃ * e₃ = 0 := by ext <;> simp
theorem eq_smul_e₁_add_smul_e₂_add_smul_e₃ (a : Alg3C1) :
    a = a.x • e₁ + a.y • e₂ + a.z • e₃ := by ext <;> simp
/-- Coordinate `ℂ`-linear equivalence `Alg3C1 ≃ₗ[ℂ] ℂ × ℂ × ℂ`. -/
def linearEquivProd : Alg3C1 ≃ₗ[ℂ] ℂ × ℂ × ℂ :=
  mkTripleLinearEquivProd Alg3C1.mk Alg3C1.x Alg3C1.y Alg3C1.z (fun _ _ ↦ rfl) (fun _ _ ↦ by simp)
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
theorem finrank : Module.finrank ℂ Alg3C1 = 3 := by rw [linearEquivProd.finrank_eq]; simp

/-- Automorphism `e₂ ↦ c e₂ + d e₃`, `e₃ ↦ c² e₃` (`c ≠ 0`) of `Alg3C1`. -/
noncomputable def autEquiv (c d : ℂ) (hc : c ≠ 0) : Alg3C1 ≃ₐ[ℂ] Alg3C1 where
  toFun a := ⟨a.x, c * a.y, d * a.y + c ^ 2 * a.z⟩
  invFun a := ⟨a.x, c⁻¹ * a.y, -(d * (c ^ 3)⁻¹) * a.y + (c ^ 2)⁻¹ * a.z⟩
  left_inv a := by
    have h1 := inv_mul_cancel₀ hc; have h2 := inv_mul_cancel₀ (pow_ne_zero 2 hc)
    have h3 := inv_mul_cancel₀ (pow_ne_zero 3 hc); ext <;> [rfl;
      (dsimp; linear_combination a.y * h1);
      (dsimp; linear_combination -d * a.y * ((c ^ 2)⁻¹ * h3 - (c ^ 3)⁻¹ * c * h2) + a.z * h2)]
  right_inv a := by
    have h1 := inv_mul_cancel₀ hc; have h2 := inv_mul_cancel₀ (pow_ne_zero 2 hc)
    have h3 := inv_mul_cancel₀ (pow_ne_zero 3 hc); ext <;> [rfl;
      (dsimp; linear_combination a.y * h1);
      (dsimp; linear_combination -d * a.y * (c⁻¹ * h3 - c ^ 2 * (c ^ 3)⁻¹ * h1) + a.z * h2)]
  map_mul' _ _ := by ext <;> simp <;> ring
  map_add' _ _ := by ext <;> simp <;> ring
  commutes' _ := by ext <;> simp

@[simp] theorem autEquiv_apply (c d : ℂ) (hc : c ≠ 0) (a : Alg3C1) :
    autEquiv c d hc a = ⟨a.x, c * a.y, d * a.y + c ^ 2 * a.z⟩ := by rfl

end Alg3C1

/-- Type `(C2)` (`ℂ × ℂ[t]/(t²)`): basis `e₁ = 1`, `e₂`, `e₃` with `e₂² = e₂`, `e₂ e₃ = e₃² = 0`. -/
@[ext] structure Alg3C2 where
  /-- Coordinate along `e₁ = 1`. -/
  x : ℂ
  /-- Coordinate along `e₂`. -/
  y : ℂ
  /-- Coordinate along `e₃`. -/
  z : ℂ

namespace Alg3C2

/-- Commutative ring structure on `Alg3C2`. -/
instance instCommRingAlg3C2 : CommRing Alg3C2 := mkTripleCommRing Alg3C2.mk Alg3C2.x Alg3C2.y
  Alg3C2.z (fun _ _ ↦ Alg3C2.ext) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) 1 0 0
  (mul_zero 1) (zero_mul 0)

@[simp] theorem zero_x : (0 : Alg3C2).x = 0 := by rfl
@[simp] theorem zero_y : (0 : Alg3C2).y = 0 := by rfl
@[simp] theorem zero_z : (0 : Alg3C2).z = 0 := by rfl
@[simp] theorem one_x : (1 : Alg3C2).x = 1 := by rfl
@[simp] theorem one_y : (1 : Alg3C2).y = 0 := by rfl
@[simp] theorem one_z : (1 : Alg3C2).z = 0 := by rfl
@[simp] theorem add_x (a b : Alg3C2) : (a + b).x = a.x + b.x := by rfl
@[simp] theorem add_y (a b : Alg3C2) : (a + b).y = a.y + b.y := by rfl
@[simp] theorem add_z (a b : Alg3C2) : (a + b).z = a.z + b.z := by rfl
@[simp] theorem neg_x (a : Alg3C2) : (-a).x = -a.x := by rfl
@[simp] theorem neg_y (a : Alg3C2) : (-a).y = -a.y := by rfl
@[simp] theorem neg_z (a : Alg3C2) : (-a).z = -a.z := by rfl
@[simp] theorem sub_x (a b : Alg3C2) : (a - b).x = a.x - b.x := by rfl
@[simp] theorem sub_y (a b : Alg3C2) : (a - b).y = a.y - b.y := by rfl
@[simp] theorem sub_z (a b : Alg3C2) : (a - b).z = a.z - b.z := by rfl
@[simp] theorem mul_x (a b : Alg3C2) : (a * b).x = a.x * b.x := by rfl
@[simp] theorem mul_y (a b : Alg3C2) : (a * b).y = a.x * b.y + a.y * b.x + a.y * b.y := by
  change a.x * b.y + a.y * b.x + 1 * a.y * b.y = _; ring
@[simp] theorem mul_z (a b : Alg3C2) : (a * b).z = a.x * b.z + a.z * b.x := by
  change a.x * b.z + a.z * b.x + 0 * a.y * b.y + 0 * a.z * b.z = _; ring

/-- `ℂ`-algebra structure on `Alg3C2`. -/
instance instAlgebraComplexAlg3C2 : Algebra ℂ Alg3C2 := mkTripleAlgebra Alg3C2.mk Alg3C2.x
  Alg3C2.y Alg3C2.z (fun _ _ ↦ Alg3C2.ext) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  ⟨one_x, one_y, one_z⟩ ⟨zero_x, zero_y, zero_z⟩ (fun _ _ ↦ ⟨add_x .., add_y .., add_z ..⟩)
  (fun _ _ ↦ ⟨mul_x .., by simp [mul_y], by simp [mul_z]⟩)

@[simp] theorem smul_x (c : ℂ) (a : Alg3C2) : (c • a).x = c * a.x := by rfl
@[simp] theorem smul_y (c : ℂ) (a : Alg3C2) : (c • a).y = c * a.y := by rfl
@[simp] theorem smul_z (c : ℂ) (a : Alg3C2) : (c • a).z = c * a.z := by rfl
@[simp] theorem algebraMap_x (c : ℂ) : (algebraMap ℂ Alg3C2 c).x = c := by rfl
@[simp] theorem algebraMap_y (c : ℂ) : (algebraMap ℂ Alg3C2 c).y = 0 := by rfl
@[simp] theorem algebraMap_z (c : ℂ) : (algebraMap ℂ Alg3C2 c).z = 0 := by rfl
/-- First basis element `e₁ = 1` of `Alg3C2`. -/
def e₁ : Alg3C2 := ⟨1, 0, 0⟩
/-- Second basis element `e₂` of `Alg3C2`. -/
def e₂ : Alg3C2 := ⟨0, 1, 0⟩
/-- Third basis element `e₃` of `Alg3C2`. -/
def e₃ : Alg3C2 := ⟨0, 0, 1⟩
@[simp] theorem e₁_x : e₁.x = 1 := by rfl
@[simp] theorem e₁_y : e₁.y = 0 := by rfl
@[simp] theorem e₁_z : e₁.z = 0 := by rfl
@[simp] theorem e₂_x : e₂.x = 0 := by rfl
@[simp] theorem e₂_y : e₂.y = 1 := by rfl
@[simp] theorem e₂_z : e₂.z = 0 := by rfl
@[simp] theorem e₃_x : e₃.x = 0 := by rfl
@[simp] theorem e₃_y : e₃.y = 0 := by rfl
@[simp] theorem e₃_z : e₃.z = 1 := by rfl
theorem e₁_eq_one : Alg3C2.e₁ = 1 := by rfl
@[simp] theorem e₂_mul_e₂ : e₂ * e₂ = e₂ := by ext <;> simp
@[simp] theorem e₂_mul_e₃ : e₂ * e₃ = 0 := by ext <;> simp
@[simp] theorem e₃_mul_e₂ : e₃ * e₂ = 0 := by ext <;> simp
@[simp] theorem e₃_mul_e₃ : e₃ * e₃ = 0 := by ext <;> simp
theorem eq_smul_e₁_add_smul_e₂_add_smul_e₃ (a : Alg3C2) :
    a = a.x • e₁ + a.y • e₂ + a.z • e₃ := by ext <;> simp
/-- Coordinate `ℂ`-linear equivalence `Alg3C2 ≃ₗ[ℂ] ℂ × ℂ × ℂ`. -/
def linearEquivProd : Alg3C2 ≃ₗ[ℂ] ℂ × ℂ × ℂ :=
  mkTripleLinearEquivProd Alg3C2.mk Alg3C2.x Alg3C2.y Alg3C2.z (fun _ _ ↦ rfl) (fun _ _ ↦ by simp)
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
theorem finrank : Module.finrank ℂ Alg3C2 = 3 := by rw [linearEquivProd.finrank_eq]; simp

/-- Scaling automorphism `e₃ ↦ c e₃` (`c ≠ 0`) of `Alg3C2`. -/
noncomputable def scaleE3Equiv (c : ℂ) (hc : c ≠ 0) : Alg3C2 ≃ₐ[ℂ] Alg3C2 where
  toFun a := ⟨a.x, a.y, c * a.z⟩; invFun a := ⟨a.x, a.y, c⁻¹ * a.z⟩
  left_inv _ := by ext <;> simp [inv_mul_cancel_left₀ hc]
  right_inv _ := by ext <;> simp [mul_inv_cancel_left₀ hc]
  map_mul' _ _ := by ext <;> simp; ring
  map_add' _ _ := by ext <;> simp; ring
  commutes' _ := by ext <;> simp

@[simp] theorem scaleE3Equiv_apply (c : ℂ) (hc : c ≠ 0) (a : Alg3C2) :
    scaleE3Equiv c hc a = ⟨a.x, a.y, c * a.z⟩ := by rfl

end Alg3C2

/-- Type `(C3)` (`ℂ × ℂ × ℂ`): basis `e₁ = 1`, `e₂`, `e₃` with `e₂² = e₂`, `e₃² = e₃`,
`e₂ e₃ = 0`. -/
@[ext] structure Alg3C3 where
  /-- Coordinate along `e₁ = 1`. -/
  x : ℂ
  /-- Coordinate along `e₂`. -/
  y : ℂ
  /-- Coordinate along `e₃`. -/
  z : ℂ

namespace Alg3C3

/-- Commutative ring structure on `Alg3C3`. -/
instance instCommRingAlg3C3 : CommRing Alg3C3 := mkTripleCommRing Alg3C3.mk Alg3C3.x Alg3C3.y
  Alg3C3.z (fun _ _ ↦ Alg3C3.ext) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) 1 0 1
  (mul_zero 1) (zero_mul 1)

@[simp] theorem zero_x : (0 : Alg3C3).x = 0 := by rfl
@[simp] theorem zero_y : (0 : Alg3C3).y = 0 := by rfl
@[simp] theorem zero_z : (0 : Alg3C3).z = 0 := by rfl
@[simp] theorem one_x : (1 : Alg3C3).x = 1 := by rfl
@[simp] theorem one_y : (1 : Alg3C3).y = 0 := by rfl
@[simp] theorem one_z : (1 : Alg3C3).z = 0 := by rfl
@[simp] theorem add_x (a b : Alg3C3) : (a + b).x = a.x + b.x := by rfl
@[simp] theorem add_y (a b : Alg3C3) : (a + b).y = a.y + b.y := by rfl
@[simp] theorem add_z (a b : Alg3C3) : (a + b).z = a.z + b.z := by rfl
@[simp] theorem neg_x (a : Alg3C3) : (-a).x = -a.x := by rfl
@[simp] theorem neg_y (a : Alg3C3) : (-a).y = -a.y := by rfl
@[simp] theorem neg_z (a : Alg3C3) : (-a).z = -a.z := by rfl
@[simp] theorem sub_x (a b : Alg3C3) : (a - b).x = a.x - b.x := by rfl
@[simp] theorem sub_y (a b : Alg3C3) : (a - b).y = a.y - b.y := by rfl
@[simp] theorem sub_z (a b : Alg3C3) : (a - b).z = a.z - b.z := by rfl
@[simp] theorem mul_x (a b : Alg3C3) : (a * b).x = a.x * b.x := by rfl
@[simp] theorem mul_y (a b : Alg3C3) : (a * b).y = a.x * b.y + a.y * b.x + a.y * b.y := by
  change a.x * b.y + a.y * b.x + 1 * a.y * b.y = _; ring
@[simp] theorem mul_z (a b : Alg3C3) : (a * b).z = a.x * b.z + a.z * b.x + a.z * b.z := by
  change a.x * b.z + a.z * b.x + 0 * a.y * b.y + 1 * a.z * b.z = _; ring

/-- `ℂ`-algebra structure on `Alg3C3`. -/
instance instAlgebraComplexAlg3C3 : Algebra ℂ Alg3C3 := mkTripleAlgebra Alg3C3.mk Alg3C3.x
  Alg3C3.y Alg3C3.z (fun _ _ ↦ Alg3C3.ext) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  ⟨one_x, one_y, one_z⟩ ⟨zero_x, zero_y, zero_z⟩ (fun _ _ ↦ ⟨add_x .., add_y .., add_z ..⟩)
  (fun _ _ ↦ ⟨mul_x .., by simp [mul_y], by simp [mul_z]⟩)

@[simp] theorem smul_x (c : ℂ) (a : Alg3C3) : (c • a).x = c * a.x := by rfl
@[simp] theorem smul_y (c : ℂ) (a : Alg3C3) : (c • a).y = c * a.y := by rfl
@[simp] theorem smul_z (c : ℂ) (a : Alg3C3) : (c • a).z = c * a.z := by rfl
@[simp] theorem algebraMap_x (c : ℂ) : (algebraMap ℂ Alg3C3 c).x = c := by rfl
@[simp] theorem algebraMap_y (c : ℂ) : (algebraMap ℂ Alg3C3 c).y = 0 := by rfl
@[simp] theorem algebraMap_z (c : ℂ) : (algebraMap ℂ Alg3C3 c).z = 0 := by rfl
/-- First basis element `e₁ = 1` of `Alg3C3`. -/
def e₁ : Alg3C3 := ⟨1, 0, 0⟩
/-- Second basis element `e₂` of `Alg3C3`. -/
def e₂ : Alg3C3 := ⟨0, 1, 0⟩
/-- Third basis element `e₃` of `Alg3C3`. -/
def e₃ : Alg3C3 := ⟨0, 0, 1⟩
@[simp] theorem e₁_x : e₁.x = 1 := by rfl
@[simp] theorem e₁_y : e₁.y = 0 := by rfl
@[simp] theorem e₁_z : e₁.z = 0 := by rfl
@[simp] theorem e₂_x : e₂.x = 0 := by rfl
@[simp] theorem e₂_y : e₂.y = 1 := by rfl
@[simp] theorem e₂_z : e₂.z = 0 := by rfl
@[simp] theorem e₃_x : e₃.x = 0 := by rfl
@[simp] theorem e₃_y : e₃.y = 0 := by rfl
@[simp] theorem e₃_z : e₃.z = 1 := by rfl
theorem e₁_eq_one : Alg3C3.e₁ = 1 := by rfl
@[simp] theorem e₂_mul_e₂ : e₂ * e₂ = e₂ := by ext <;> simp
@[simp] theorem e₂_mul_e₃ : e₂ * e₃ = 0 := by ext <;> simp
@[simp] theorem e₃_mul_e₂ : e₃ * e₂ = 0 := by ext <;> simp
@[simp] theorem e₃_mul_e₃ : e₃ * e₃ = e₃ := by ext <;> simp
theorem eq_smul_e₁_add_smul_e₂_add_smul_e₃ (a : Alg3C3) :
    a = a.x • e₁ + a.y • e₂ + a.z • e₃ := by ext <;> simp
/-- Coordinate `ℂ`-linear equivalence `Alg3C3 ≃ₗ[ℂ] ℂ × ℂ × ℂ`. -/
def linearEquivProd : Alg3C3 ≃ₗ[ℂ] ℂ × ℂ × ℂ :=
  mkTripleLinearEquivProd Alg3C3.mk Alg3C3.x Alg3C3.y Alg3C3.z (fun _ _ ↦ rfl) (fun _ _ ↦ by simp)
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
theorem finrank : Module.finrank ℂ Alg3C3 = 3 := by rw [linearEquivProd.finrank_eq]; simp

end Alg3C3

/-- Type `(C4)` (`ℂ[s, t]/(s², st, t²)`): basis `e₁ = 1`, `e₂`, `e₃` with
`e₂² = e₂ e₃ = e₃² = 0`. -/
@[ext] structure Alg3C4 where
  /-- Coordinate along `e₁ = 1`. -/
  x : ℂ
  /-- Coordinate along `e₂`. -/
  y : ℂ
  /-- Coordinate along `e₃`. -/
  z : ℂ

namespace Alg3C4

/-- Commutative ring structure on `Alg3C4`. -/
instance instCommRingAlg3C4 : CommRing Alg3C4 := mkTripleCommRing Alg3C4.mk Alg3C4.x Alg3C4.y
  Alg3C4.z (fun _ _ ↦ Alg3C4.ext) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) 0 0 0
  (mul_zero 0) (mul_zero 0)

@[simp] theorem zero_x : (0 : Alg3C4).x = 0 := by rfl
@[simp] theorem zero_y : (0 : Alg3C4).y = 0 := by rfl
@[simp] theorem zero_z : (0 : Alg3C4).z = 0 := by rfl
@[simp] theorem one_x : (1 : Alg3C4).x = 1 := by rfl
@[simp] theorem one_y : (1 : Alg3C4).y = 0 := by rfl
@[simp] theorem one_z : (1 : Alg3C4).z = 0 := by rfl
@[simp] theorem add_x (a b : Alg3C4) : (a + b).x = a.x + b.x := by rfl
@[simp] theorem add_y (a b : Alg3C4) : (a + b).y = a.y + b.y := by rfl
@[simp] theorem add_z (a b : Alg3C4) : (a + b).z = a.z + b.z := by rfl
@[simp] theorem neg_x (a : Alg3C4) : (-a).x = -a.x := by rfl
@[simp] theorem neg_y (a : Alg3C4) : (-a).y = -a.y := by rfl
@[simp] theorem neg_z (a : Alg3C4) : (-a).z = -a.z := by rfl
@[simp] theorem sub_x (a b : Alg3C4) : (a - b).x = a.x - b.x := by rfl
@[simp] theorem sub_y (a b : Alg3C4) : (a - b).y = a.y - b.y := by rfl
@[simp] theorem sub_z (a b : Alg3C4) : (a - b).z = a.z - b.z := by rfl
@[simp] theorem mul_x (a b : Alg3C4) : (a * b).x = a.x * b.x := by rfl
@[simp] theorem mul_y (a b : Alg3C4) : (a * b).y = a.x * b.y + a.y * b.x := by
  change a.x * b.y + a.y * b.x + 0 * a.y * b.y = _; ring
@[simp] theorem mul_z (a b : Alg3C4) : (a * b).z = a.x * b.z + a.z * b.x := by
  change a.x * b.z + a.z * b.x + 0 * a.y * b.y + 0 * a.z * b.z = _; ring

/-- `ℂ`-algebra structure on `Alg3C4`. -/
instance instAlgebraComplexAlg3C4 : Algebra ℂ Alg3C4 := mkTripleAlgebra Alg3C4.mk Alg3C4.x
  Alg3C4.y Alg3C4.z (fun _ _ ↦ Alg3C4.ext) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  ⟨one_x, one_y, one_z⟩ ⟨zero_x, zero_y, zero_z⟩ (fun _ _ ↦ ⟨add_x .., add_y .., add_z ..⟩)
  (fun _ _ ↦ ⟨mul_x .., by simp [mul_y], by simp [mul_z]⟩)

@[simp] theorem smul_x (c : ℂ) (a : Alg3C4) : (c • a).x = c * a.x := by rfl
@[simp] theorem smul_y (c : ℂ) (a : Alg3C4) : (c • a).y = c * a.y := by rfl
@[simp] theorem smul_z (c : ℂ) (a : Alg3C4) : (c • a).z = c * a.z := by rfl
@[simp] theorem algebraMap_x (c : ℂ) : (algebraMap ℂ Alg3C4 c).x = c := by rfl
@[simp] theorem algebraMap_y (c : ℂ) : (algebraMap ℂ Alg3C4 c).y = 0 := by rfl
@[simp] theorem algebraMap_z (c : ℂ) : (algebraMap ℂ Alg3C4 c).z = 0 := by rfl
/-- First basis element `e₁ = 1` of `Alg3C4`. -/
def e₁ : Alg3C4 := ⟨1, 0, 0⟩
/-- Second basis element `e₂` of `Alg3C4`. -/
def e₂ : Alg3C4 := ⟨0, 1, 0⟩
/-- Third basis element `e₃` of `Alg3C4`. -/
def e₃ : Alg3C4 := ⟨0, 0, 1⟩
@[simp] theorem e₁_x : e₁.x = 1 := by rfl
@[simp] theorem e₁_y : e₁.y = 0 := by rfl
@[simp] theorem e₁_z : e₁.z = 0 := by rfl
@[simp] theorem e₂_x : e₂.x = 0 := by rfl
@[simp] theorem e₂_y : e₂.y = 1 := by rfl
@[simp] theorem e₂_z : e₂.z = 0 := by rfl
@[simp] theorem e₃_x : e₃.x = 0 := by rfl
@[simp] theorem e₃_y : e₃.y = 0 := by rfl
@[simp] theorem e₃_z : e₃.z = 1 := by rfl
theorem e₁_eq_one : Alg3C4.e₁ = 1 := by rfl
@[simp] theorem e₂_mul_e₂ : e₂ * e₂ = 0 := by ext <;> simp
@[simp] theorem e₂_mul_e₃ : e₂ * e₃ = 0 := by ext <;> simp
@[simp] theorem e₃_mul_e₂ : e₃ * e₂ = 0 := by ext <;> simp
@[simp] theorem e₃_mul_e₃ : e₃ * e₃ = 0 := by ext <;> simp
theorem eq_smul_e₁_add_smul_e₂_add_smul_e₃ (a : Alg3C4) :
    a = a.x • e₁ + a.y • e₂ + a.z • e₃ := by ext <;> simp
/-- Coordinate `ℂ`-linear equivalence `Alg3C4 ≃ₗ[ℂ] ℂ × ℂ × ℂ`. -/
def linearEquivProd : Alg3C4 ≃ₗ[ℂ] ℂ × ℂ × ℂ :=
  mkTripleLinearEquivProd Alg3C4.mk Alg3C4.x Alg3C4.y Alg3C4.z (fun _ _ ↦ rfl) (fun _ _ ↦ by simp)
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
theorem finrank : Module.finrank ℂ Alg3C4 = 3 := by rw [linearEquivProd.finrank_eq]; simp

/-- General linear automorphism on the maximal ideal `m = span {e₂, e₃}` of `Alg3C4`. -/
noncomputable def glEquiv (p q r s : ℂ) (hdet : p * s - q * r ≠ 0) : Alg3C4 ≃ₐ[ℂ] Alg3C4 where
  toFun a := ⟨a.x, p * a.y + q * a.z, r * a.y + s * a.z⟩
  invFun a :=
    ⟨a.x, (p * s - q * r)⁻¹ * (s * a.y - q * a.z), (p * s - q * r)⁻¹ * (-r * a.y + p * a.z)⟩
  left_inv a := by have hinv := inv_mul_cancel₀ hdet; ext <;>
    [rfl; (dsimp; linear_combination a.y * hinv); (dsimp; linear_combination a.z * hinv)]
  right_inv a := by have hinv := inv_mul_cancel₀ hdet; ext <;>
    [rfl; (dsimp; linear_combination a.y * hinv); (dsimp; linear_combination a.z * hinv)]
  map_mul' _ _ := by ext <;> simp <;> ring
  map_add' _ _ := by ext <;> simp <;> ring
  commutes' _ := by ext <;> simp

@[simp] theorem glEquiv_apply (p q r s : ℂ) (hdet : p * s - q * r ≠ 0) (a : Alg3C4) :
    glEquiv p q r s hdet a = ⟨a.x, p * a.y + q * a.z, r * a.y + s * a.z⟩ := by rfl

end Alg3C4

/-! ### 2. Study's Classification of 3-Dimensional Complex Commutative Associative Algebras -/

private theorem triple_lin_indep {A : Type*} [CommRing A] [Algebra ℂ A]
    (h1 : (1 : A) ≠ 0) {u v : A} (hu : u ∉ Submodule.span ℂ {(1 : A)})
    (hv : v ∉ Submodule.span ℂ {(1 : A), u}) (a b c : ℂ) :
    a • (1 : A) + b • u + c • v = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  refine ⟨fun habc ↦ ?_, fun ⟨ha, hb, hc⟩ ↦ by simp [ha, hb, hc]⟩
  have hc : c = 0 := by
    by_contra hcne; refine hv (Submodule.mem_span_pair.mpr ⟨-c⁻¹ * a, -c⁻¹ * b, ?_⟩)
    rw [← inv_smul_smul₀ hcne v, eq_neg_of_add_eq_zero_right habc]; simp [smul_smul]; module
  subst hc; simp only [zero_smul, add_zero] at habc
  have hb : b = 0 := by
    by_contra hbne; refine hu (Submodule.mem_span_singleton.mpr ⟨-b⁻¹ * a, ?_⟩)
    rw [← inv_smul_smul₀ hbne u, eq_neg_of_add_eq_zero_right habc]; simp [smul_smul]
  subst hb; simp only [zero_smul, add_zero, smul_eq_zero] at habc
  exact ⟨habc.resolve_right h1, rfl, rfl⟩

private theorem triple_surjective {A : Type*} [CommRing A] [Algebra ℂ A]
    (hdim : Module.finrank ℂ A = 3) (h1 : (1 : A) ≠ 0) {u v : A}
    (hu : u ∉ Submodule.span ℂ {(1 : A)}) (hv : v ∉ Submodule.span ℂ {(1 : A), u}) (w : A) :
    ∃ a b c : ℂ, a • (1 : A) + b • u + c • v = w := by
  have _ : Module.Finite ℂ A := Module.finite_of_finrank_pos (by omega)
  let φ : (ℂ × ℂ × ℂ) →ₗ[ℂ] A :=
    { toFun := fun p ↦ p.1 • (1 : A) + p.2.1 • u + p.2.2 • v
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul]; rfl }
  have hinj : Function.Injective φ := fun p q hpq ↦ by
    have hsub : φ p - φ q = 0 := sub_eq_zero.mpr hpq
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at hsub
    rcases (triple_lin_indep h1 hu hv (p.1 - q.1) (p.2.1 - q.2.1) (p.2.2 - q.2.2)).mp (by
      calc (p.1 - q.1) • (1 : A) + (p.2.1 - q.2.1) • u + (p.2.2 - q.2.2) • v
          = (p.1 • (1 : A) + p.2.1 • u + p.2.2 • v) -
            (q.1 • (1 : A) + q.2.1 • u + q.2.2 • v) := by module
        _ = 0 := hsub) with ⟨h1', h2', h3'⟩
    exact Prod.ext (sub_eq_zero.mp h1') (Prod.ext (sub_eq_zero.mp h2') (sub_eq_zero.mp h3'))
  rcases (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    simp [Module.finrank_prod, hdim])).mp hinj w with ⟨⟨a, b, c⟩, hw⟩
  exact ⟨a, b, c, hw⟩

private theorem smul_idem_of_sq_eq {A : Type*} [CommRing A] [Algebra ℂ A]
    {p : A} {c : ℂ} (hc : c ≠ 0) (hp : p * p = c • p) : (c⁻¹ • p) * (c⁻¹ • p) = c⁻¹ • p := by
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hp, smul_smul,
    mul_assoc, inv_mul_cancel₀ hc, mul_one]

private theorem exists_idem_of_sq_eq_smul {A : Type*} [CommRing A] [Algebra ℂ A]
    {y u : A} {d : ℂ} (huu : u * u = u) (hyu : y * u = y) (hyy : y * y = d • u) :
    (d = 0 ∧ y * y = 0) ∨ ∃ v : A, v * v = v ∧ ∃ r : ℂ, r ≠ 0 ∧ y = (2 * r) • v - r • u := by
  rcases IsAlgClosed.exists_pow_nat_eq d zero_lt_two with ⟨r, hr⟩
  by_cases hr0 : r = 0
  · exact Or.inl ⟨by rw [← hr, hr0]; norm_num, by rw [hyy, ← hr, hr0]; simp⟩
  · have h2r : (2 : ℂ) * r ≠ 0 := mul_ne_zero two_ne_zero hr0
    let p := y + r • u
    have hpsq : p * p = (2 * r) • p := by
      simp only [p, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        hyy, ← hr, sq, hyu, mul_comm u y, huu]; module
    exact Or.inr ⟨(2 * r)⁻¹ • p, smul_idem_of_sq_eq h2r hpsq, r, hr0,
      by simp only [p, smul_inv_smul₀ h2r, add_sub_cancel_right]⟩

private theorem mkTripleAlgEquiv {B A : Type*} [CommRing B] [Algebra ℂ B]
    [CommRing A] [Algebra ℂ A] (hB : Module.finrank ℂ B = 3) (hA : Module.finrank ℂ A = 3)
    (h1 : (1 : A) ≠ 0) {u v : A} (hu : u ∉ Submodule.span ℂ {(1 : A)})
    (hv : v ∉ Submodule.span ℂ {(1 : A), u}) (fx fy fz : B → ℂ)
    (hext : ∀ a b : B, fx a = fx b → fy a = fy b → fz a = fz b → a = b)
    (hzero : fx 0 = 0 ∧ fy 0 = 0 ∧ fz 0 = 0) (hone : fx 1 = 1 ∧ fy 1 = 0 ∧ fz 1 = 0)
    (hadd : ∀ a b : B, fx (a + b) = fx a + fx b ∧ fy (a + b) = fy a + fy b ∧
      fz (a + b) = fz a + fz b)
    (halg : ∀ c : ℂ, fx (algebraMap ℂ B c) = c ∧ fy (algebraMap ℂ B c) = 0 ∧
      fz (algebraMap ℂ B c) = 0)
    (hmul : ∀ a b : B, fx (a * b) • (1 : A) + fy (a * b) • u + fz (a * b) • v =
      (fx a • (1 : A) + fy a • u + fz a • v) * (fx b • (1 : A) + fy b • u + fz b • v)) :
    Nonempty (A ≃ₐ[ℂ] B) := by
  have _ : Module.Finite ℂ B := Module.finite_of_finrank_pos (by omega)
  have _ : Module.Finite ℂ A := Module.finite_of_finrank_pos (by omega)
  let ψ : B →ₐ[ℂ] A :=
    { toFun := fun p ↦ fx p • (1 : A) + fy p • u + fz p • v
      map_one' := by simp [hone.1, hone.2.1, hone.2.2]
      map_mul' := hmul
      map_zero' := by simp [hzero.1, hzero.2.1, hzero.2.2]
      map_add' := fun _ _ ↦ by
        simp only [(hadd _ _).1, (hadd _ _).2.1, (hadd _ _).2.2, add_smul]; abel
      commutes' := fun c ↦ by
        rw [(halg c).1, (halg c).2.1, (halg c).2.2, Algebra.algebraMap_eq_smul_one]; module }
  have hinj : Function.Injective ψ := fun p q hpq ↦ by
    have hsub' : ψ p - ψ q = 0 := sub_eq_zero.mpr hpq; dsimp [ψ] at hsub'
    rcases (triple_lin_indep h1 hu hv (fx p - fx q) (fy p - fy q) (fz p - fz q)).mp (by
      calc (fx p - fx q) • (1 : A) + (fy p - fy q) • u + (fz p - fz q) • v
          = (fx p • (1 : A) + fy p • u + fz p • v) -
            (fx q • (1 : A) + fy q • u + fz q • v) := by module
        _ = 0 := hsub') with ⟨hx, hy, hz⟩
    exact hext p q (sub_eq_zero.mp hx) (sub_eq_zero.mp hy) (sub_eq_zero.mp hz)
  exact ⟨(AlgEquiv.ofBijective ψ ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := ψ.toLinearMap) (by omega)).mp hinj⟩).symm⟩

private theorem triple_basis_mul_eq {A : Type*} [CommRing A] [Algebra ℂ A]
    {u v : A} (huv : u * v = 0) (hvu : v * u = 0) (x₁ y₁ z₁ x₂ y₂ z₂ : ℂ) :
    (x₁ • (1 : A) + y₁ • u + z₁ • v) * (x₂ • (1 : A) + y₂ • u + z₂ • v) =
      (x₁ * x₂) • (1 : A) + (x₁ * y₂ + y₁ * x₂) • u + (x₁ * z₂ + z₁ * x₂) • v +
        (y₁ * y₂) • (u * u) + (z₁ * z₂) • (v * v) := by
  simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, one_mul,
    smul_add, smul_smul, huv, hvu, smul_zero]; module

private theorem exists_algEquiv_of_basis_rels {A : Type*} [CommRing A] [Algebra ℂ A]
    (hdim : Module.finrank ℂ A = 3) (h1 : (1 : A) ≠ 0) {u v : A}
    (hu : u ∉ Submodule.span ℂ {(1 : A)}) (hv : v ∉ Submodule.span ℂ {(1 : A), u})
    (huv : u * v = 0) :
    ((u * u = v ∧ v * v = 0) → Nonempty (A ≃ₐ[ℂ] Alg3C1)) ∧
    ((u * u = u ∧ v * v = 0) → Nonempty (A ≃ₐ[ℂ] Alg3C2)) ∧
    ((u * u = u ∧ v * v = v) → Nonempty (A ≃ₐ[ℂ] Alg3C3)) ∧
    ((u * u = 0 ∧ v * v = 0) → Nonempty (A ≃ₐ[ℂ] Alg3C4)) := by
  have hvu : v * u = 0 := by rw [mul_comm, huv]
  refine ⟨fun ⟨huu, hvv⟩ ↦ mkTripleAlgEquiv Alg3C1.finrank hdim h1 hu hv Alg3C1.x Alg3C1.y Alg3C1.z
      (fun _ _ ↦ Alg3C1.ext) (by simp) (by simp) (fun _ _ ↦ by simp)
      (fun _ ↦ by simp) fun p q ↦ by rw [triple_basis_mul_eq huv hvu, huu, hvv]; simp; module,
    fun ⟨huu, hvv⟩ ↦ mkTripleAlgEquiv Alg3C2.finrank hdim h1 hu hv Alg3C2.x Alg3C2.y Alg3C2.z
      (fun _ _ ↦ Alg3C2.ext) (by simp) (by simp) (fun _ _ ↦ by simp)
      (fun _ ↦ by simp) fun p q ↦ by rw [triple_basis_mul_eq huv hvu, huu, hvv]; simp; module,
    fun ⟨huu, hvv⟩ ↦ mkTripleAlgEquiv Alg3C3.finrank hdim h1 hu hv Alg3C3.x Alg3C3.y Alg3C3.z
      (fun _ _ ↦ Alg3C3.ext) (by simp) (by simp) (fun _ _ ↦ by simp)
      (fun _ ↦ by simp) fun p q ↦ by rw [triple_basis_mul_eq huv hvu, huu, hvv]; simp; module,
    fun ⟨huu, hvv⟩ ↦ mkTripleAlgEquiv Alg3C4.finrank hdim h1 hu hv Alg3C4.x Alg3C4.y Alg3C4.z
      (fun _ _ ↦ Alg3C4.ext) (by simp) (by simp) (fun _ _ ↦ by simp)
      (fun _ ↦ by simp) fun p q ↦ by rw [triple_basis_mul_eq huv hvu, huu, hvv]; simp⟩

private theorem cubic_factors (a b c : ℂ) : ∃ r₁ r₂ r₃ : ℂ,
    r₁ + r₂ + r₃ = c ∧ r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = -b ∧ r₁ * r₂ * r₃ = a := by
  let q : Polynomial ℂ :=
    Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C a
  let p : Polynomial ℂ := Polynomial.X ^ 3 - q
  have hq : q.degree < (Polynomial.X ^ 3 : Polynomial ℂ).degree := by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt
      (lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt
        (lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 2 c) (by decide))
        (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le (a := b)) (by decide))))
      (lt_of_le_of_lt Polynomial.degree_C_le (by decide)))
  rcases IsAlgClosed.exists_root p (ne_of_gt (by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hq, Polynomial.degree_X_pow]; decide)) with
    ⟨r₁, hr₁⟩
  have h1 : r₁ ^ 3 - (c * r₁ ^ 2 + b * r₁ + a) = 0 := by simpa [p, q] using hr₁
  let s := c - r₁; let t := b + c * r₁ - r₁ ^ 2
  rcases IsAlgClosed.exists_pow_nat_eq (s ^ 2 + 4 * t) zero_lt_two with ⟨δ, hδ⟩
  have hsq : δ ^ 2 = s ^ 2 + 4 * t := by simpa [sq] using hδ
  refine ⟨r₁, (s + δ) / 2, (s - δ) / 2, by dsimp [s]; ring,
    by dsimp [s, t]; linear_combination -4⁻¹ * hsq,
    by dsimp [s, t]; linear_combination h1 - (r₁ / 4) * hsq⟩

private theorem exists_not_mem_span_pair {A : Type*} [CommRing A] [Algebra ℂ A]
    (hdim : Module.finrank ℂ A = 3) (x y : A) :
    ∃ w : A, w ∉ Submodule.span ℂ ({x, y} : Set A) := by
  by_contra hall
  let f : (ℂ × ℂ) →ₗ[ℂ] A :=
    { toFun := fun p ↦ p.1 • x + p.2 • y
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul]; rfl }
  have hle := LinearMap.finrank_range_le f
  rw [LinearMap.range_eq_top.mpr fun z ↦ by
      rcases Submodule.mem_span_pair.mp (by by_contra hz; exact hall ⟨z, hz⟩) with ⟨a, b, hab⟩
      exact ⟨(a, b), hab⟩, finrank_top, hdim, Module.finrank_prod, Module.finrank_self] at hle
  omega

/-- Study (1890): Every 3-dimensional complex unital commutative associative algebra is isomorphic
as a `ℂ`-algebra to `Alg3C1`, `Alg3C2`, `Alg3C3`, or `Alg3C4`. -/
theorem exists_algEquiv_alg3 {A : Type*} [CommRing A] [Algebra ℂ A]
    (hdim : Module.finrank ℂ A = 3) :
    Nonempty (A ≃ₐ[ℂ] Alg3C1) ∨ Nonempty (A ≃ₐ[ℂ] Alg3C2) ∨
    Nonempty (A ≃ₐ[ℂ] Alg3C3) ∨ Nonempty (A ≃ₐ[ℂ] Alg3C4) := by
  have _ : Module.Finite ℂ A := Module.finite_of_finrank_pos (by omega)
  have h1 : (1 : A) ≠ 0 := fun h10 ↦ by
    have _ : Subsingleton A := subsingleton_of_zero_eq_one h10.symm
    have h0 : Module.finrank ℂ A = 0 := Module.finrank_zero_of_subsingleton; omega
  have hsq_lin : ∀ (z : A) (t : ℂ),
      (z - t • (1 : A)) * (z - t • (1 : A)) = z * z - (2 * t) • z + (t ^ 2) • (1 : A) :=
    fun z t ↦ by
      simp only [sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        mul_one, one_mul, smul_sub, smul_smul]; module
  have hspan1_shift : ∀ {z : A} (c : ℂ),
      z ∉ Submodule.span ℂ {(1 : A)} → z - c • (1 : A) ∉ Submodule.span ℂ {(1 : A)} :=
    fun {z} c hz hm ↦ hz (by
      rcases Submodule.mem_span_singleton.mp hm with ⟨k, hk⟩
      exact Submodule.mem_span_singleton.mpr ⟨k + c, by
        calc (k + c) • (1 : A) = k • (1 : A) + c • (1 : A) := by module
          _ = z := by rw [hk]; abel⟩)
  have hspan2_shift : ∀ {z w : A} (a b : ℂ),
      z ∉ Submodule.span ℂ {(1 : A), w} →
        z + a • (1 : A) + b • w ∉ Submodule.span ℂ {(1 : A), w} :=
    fun {z w} a b hz hm ↦ hz (by
      rcases Submodule.mem_span_pair.mp hm with ⟨k₁, k₂, hk⟩
      exact Submodule.mem_span_pair.mpr ⟨k₁ - a, k₂ - b, by
        calc (k₁ - a) • (1 : A) + (k₂ - b) • w
            = (k₁ • (1 : A) + k₂ • w) - a • (1 : A) - b • w := by module
          _ = z := by rw [hk]; abel⟩)
  by_cases hidem : ∃ e : A, e ∉ Submodule.span ℂ {(1 : A)} ∧ e * e = e
  · rcases hidem with ⟨e, he, hee⟩
    rcases exists_not_mem_span_pair hdim (1 : A) e with ⟨w₀, hw₀⟩
    have hor : e * w₀ ∉ Submodule.span ℂ {(1 : A), e} ∨
        (1 - e) * w₀ ∉ Submodule.span ℂ {(1 : A), e} := by
      by_contra hboth; push Not at hboth; apply hw₀
      rw [← show e * w₀ + (1 - e) * w₀ = w₀ by ring]; exact Submodule.add_mem _ hboth.1 hboth.2
    rcases (by
      rcases hor with hew | h1ew
      · refine ⟨1 - e, e * w₀, fun hm ↦ ?_, by linear_combination hee, fun hm ↦ hew ?_,
          by linear_combination -w₀ * hee⟩
        · rcases Submodule.mem_span_singleton.mp hm with ⟨k, hk⟩
          exact he (Submodule.mem_span_singleton.mpr ⟨1 - k, by
            rw [sub_smul, one_smul]; linear_combination -hk⟩)
        · rcases Submodule.mem_span_pair.mp hm with ⟨a, b, hab⟩
          exact Submodule.mem_span_pair.mpr ⟨a + b, -b, by
            rw [add_smul, neg_smul]; rw [smul_sub] at hab; linear_combination hab⟩
      · exact ⟨e, (1 - e) * w₀, he, hee, h1ew, by linear_combination -w₀ * hee⟩ :
      ∃ f w : A, f ∉ Submodule.span ℂ {(1 : A)} ∧ f * f = f ∧
        w ∉ Submodule.span ℂ {(1 : A), f} ∧ f * w = 0) with ⟨f, w, hf, hff, hw, hfw⟩
    rcases triple_surjective hdim h1 hf hw (w * w) with ⟨α, γ, β, hww⟩
    have hf_ne : f ≠ 0 := fun hf0 ↦ hf (by rw [hf0]; exact Submodule.zero_mem _)
    have hγ : γ = -α := by
      have h0 : f * (w * w) = 0 := by rw [← mul_assoc, hfw, zero_mul]
      rw [← hww, mul_add, mul_add, Algebra.mul_smul_comm, mul_one, Algebra.mul_smul_comm, hff,
        Algebra.mul_smul_comm, hfw, smul_zero, add_zero, ← add_smul] at h0
      linear_combination (smul_eq_zero.mp h0).resolve_right hf_ne
    let y : A := w + (β / 2) • (f - (1 : A))
    have hfy : f * y = 0 := by
      simp only [y, mul_add, Algebra.mul_smul_comm, mul_sub, mul_one, hfw, hff, sub_self,
        smul_zero, add_zero]
    have h1f2 : ((1 : A) - f) * ((1 : A) - f) = (1 : A) - f := by linear_combination hff
    have hy1f : y * ((1 : A) - f) = y := by linear_combination -hfy
    have hyy : y * y = (α + β ^ 2 / 4) • ((1 : A) - f) := by
      rw [show y * y = w * w + β • (w * (f - 1)) + (β ^ 2 / 4) • (((1 : A) - f) * ((1 : A) - f)) by
        have hsqf : (f - (1 : A)) * (f - (1 : A)) = ((1 : A) - f) * ((1 : A) - f) := by ring
        simp only [y, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          smul_add, smul_smul, mul_comm (f - 1) w, hsqf]; module, ← hww, hγ,
        show w * (f - (1 : A)) = -w by linear_combination hfw, h1f2]
      simp only [div_eq_mul_inv]; module
    have hy_not : y ∉ Submodule.span ℂ {(1 : A), f} := by
      convert hspan2_shift (-(β / 2)) (β / 2) hw using 2; simp only [y]; module
    rcases exists_idem_of_sq_eq_smul h1f2 hy1f hyy with ⟨_, hyy0⟩ | ⟨v, hvv, r, _, hy_eq⟩
    · exact Or.inr (Or.inl ((exists_algEquiv_of_basis_rels hdim h1 hf hy_not hfy).2.1 ⟨hff, hyy0⟩))
    · have hv_not : v ∉ Submodule.span ℂ {(1 : A), f} := fun hm ↦ hy_not (by
        rcases Submodule.mem_span_pair.mp hm with ⟨a, b, hab⟩
        exact Submodule.mem_span_pair.mpr ⟨2 * r * a - r, 2 * r * b + r, by
          rw [hy_eq, ← hab]; module⟩)
      have hfv : f * v = 0 := by
        have h0 := hfy
        rw [hy_eq, mul_sub, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
          show f * ((1 : A) - f) = 0 by linear_combination -hff,
          smul_zero, sub_zero, smul_eq_zero] at h0
        exact h0.resolve_left (mul_ne_zero two_ne_zero ‹r ≠ 0›)
      exact Or.inr (Or.inr (Or.inl
        ((exists_algEquiv_of_basis_rels hdim h1 hf hv_not hfv).2.2.1 ⟨hff, hvv⟩)))
  · by_cases hmono : ∃ x : A, x ∉ Submodule.span ℂ {(1 : A)} ∧
        x * x ∉ Submodule.span ℂ {(1 : A), x}
    · rcases hmono with ⟨x, hx, hx2⟩
      rcases triple_surjective hdim h1 hx hx2 (x * (x * x)) with ⟨a, b, c, hxxx⟩
      rcases cubic_factors a b c with ⟨r₁, r₂, r₃, he1, he2, he3⟩
      have hpoly : (x - r₁ • (1 : A)) * (x - r₂ • (1 : A)) * (x - r₃ • (1 : A)) = 0 := by
        rw [show (x - r₁ • (1 : A)) * (x - r₂ • (1 : A)) * (x - r₃ • (1 : A)) =
            x * (x * x) - (r₁ + r₂ + r₃) • (x * x) +
              (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) • x - (r₁ * r₂ * r₃) • (1 : A) by
          simp only [sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
            mul_one, one_mul, smul_sub, smul_smul, mul_comm (x * x) x]; module,
          he1, he2, he3, ← hxxx]; module
      have hlin : ∀ α β γ : ℂ, α • (1 : A) + β • x + γ • (x * x) = 0 → α = 0 ∧ β = 0 ∧ γ = 0 :=
        fun α β γ h ↦ (triple_lin_indep h1 hx hx2 α β γ).mp h
      have hdeg2 : ∀ α β : ℂ, x * x + α • x + β • (1 : A) ≠ 0 :=
        fun α β h0 ↦ one_ne_zero (hlin β α 1 (by rw [one_smul]; linear_combination h0)).2.2
      have hdistinct_absurd : ∀ r s t : ℂ, r ≠ s →
          (x - r • (1 : A)) * (x - t • (1 : A)) * (x - s • (1 : A)) = 0 → False :=
        fun r s t hrs hp ↦ by
        by_cases hts : t = s
        · subst hts
          let d := r - t; have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hrs)
          let w := x - t • (1 : A)
          have hw3 : w * (w * w) = d • (w * w) := by
            have h0 : (w - d • (1 : A)) * (w * w) = 0 := by
              rw [show w - d • (1 : A) = x - r • (1 : A) by simp only [w, d, sub_smul]; abel]
              simpa only [w, mul_assoc] using hp
            simp only [sub_mul, Algebra.smul_mul_assoc, one_mul] at h0; exact sub_eq_zero.mp h0
          have hw4 : (w * w) * (w * w) = (d ^ 2) • (w * w) := by
            rw [mul_assoc, hw3, Algebra.mul_smul_comm, hw3, smul_smul, sq]
          refine hidem ⟨(d ^ 2)⁻¹ • (w * w), fun hm ↦ ?_, smul_idem_of_sq_eq hd2 hw4⟩
          rcases Submodule.mem_span_singleton.mp hm with ⟨k, hk⟩
          have hww : w * w = (d ^ 2 * k) • (1 : A) := by
            rw [← smul_inv_smul₀ hd2 (w * w), ← hk, smul_smul]
          have hsq := hsq_lin x t; rw [hww] at hsq
          exact hdeg2 (-2 * t) (t ^ 2 - d ^ 2 * k) (by
            calc x * x + (-2 * t) • x + (t ^ 2 - d ^ 2 * k) • (1 : A)
                = (x * x - (2 * t) • x + (t ^ 2) • (1 : A)) - (d ^ 2 * k) • (1 : A) := by module
              _ = 0 := by rw [← hsq, sub_self])
        · let c₀ := (s - r) * (s - t); let p₀ := (x - r • (1 : A)) * (x - t • (1 : A))
          have hc₀ : c₀ ≠ 0 :=
            mul_ne_zero (sub_ne_zero.mpr (Ne.symm hrs)) (sub_ne_zero.mpr (Ne.symm hts))
          have hp₀sq : p₀ * p₀ = c₀ • p₀ := by
            have hdiff : p₀ * (p₀ - c₀ • (1 : A)) = 0 := by
              rw [show p₀ - c₀ • (1 : A) =
                  ((x - s • (1 : A)) + (s - r + (s - t)) • (1 : A)) * (x - s • (1 : A)) by
                simp only [p₀, c₀, sub_mul, mul_sub, add_mul, mul_add, Algebra.smul_mul_assoc,
                  Algebra.mul_smul_comm, mul_one, one_mul, smul_sub, smul_add, smul_smul]; module,
                ← mul_assoc, mul_comm p₀, mul_assoc, hp, mul_zero]
            simp only [mul_sub, Algebra.mul_smul_comm, mul_one] at hdiff; exact sub_eq_zero.mp hdiff
          refine hidem ⟨c₀⁻¹ • p₀, fun hm ↦ ?_, smul_idem_of_sq_eq hc₀ hp₀sq⟩
          rcases Submodule.mem_span_singleton.mp hm with ⟨k, hk⟩
          have hp₀_eq : p₀ = (c₀ * k) • (1 : A) := by
            rw [← smul_inv_smul₀ hc₀ p₀, ← hk, smul_smul]
          have hp₀_exp : p₀ = x * x - (r + t) • x + (r * t) • (1 : A) := by
            simp only [p₀, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
              mul_one, one_mul, smul_sub, smul_smul]; module
          exact hdeg2 (-(r + t)) (r * t - c₀ * k) (by
            calc x * x + (-(r + t)) • x + (r * t - c₀ * k) • (1 : A)
                = (x * x - (r + t) • x + (r * t) • (1 : A)) - (c₀ * k) • (1 : A) := by module
              _ = p₀ - p₀ := by rw [← hp₀_exp, ← hp₀_eq]
              _ = 0 := sub_self _)
      have h12 : r₁ = r₂ := by_contra fun hne ↦
        hdistinct_absurd r₁ r₂ r₃ hne (by linear_combination hpoly)
      have h13 : r₁ = r₃ := by_contra fun hne ↦ hdistinct_absurd r₁ r₃ r₂ hne hpoly
      subst h12; subst h13; left
      let u := x - r₁ • (1 : A); let v := u * u
      have hu : u ∉ Submodule.span ℂ {(1 : A)} := hspan1_shift r₁ hx
      have hv : v ∉ Submodule.span ℂ {(1 : A), u} := fun hm ↦ by
        rcases Submodule.mem_span_pair.mp hm with ⟨k₁, k₂, hk⟩
        have hv_eq := hsq_lin x r₁
        exact hdeg2 (-(2 * r₁ + k₂)) (r₁ ^ 2 - k₁ + k₂ * r₁) (by
          calc x * x + (-(2 * r₁ + k₂)) • x + (r₁ ^ 2 - k₁ + k₂ * r₁) • (1 : A)
              = (x * x - (2 * r₁) • x + r₁ ^ 2 • (1 : A)) -
                (k₁ • (1 : A) + k₂ • (x - r₁ • (1 : A))) := by module
            _ = 0 := by rw [← hv_eq, hk, sub_self])
      have huv : u * v = 0 := by simpa only [u, v, mul_assoc] using hpoly
      exact (exists_algEquiv_of_basis_rels hdim h1 hu hv huv).1
        ⟨rfl, by simp only [v]; linear_combination u * huv⟩
    · right; right; right
      have hnilp : ∀ x : A, ∃ c : ℂ, (x - c • (1 : A)) * (x - c • (1 : A)) = 0 := fun x ↦ by
        by_cases hx_mem : x ∈ Submodule.span ℂ {(1 : A)}
        · rcases Submodule.mem_span_singleton.mp hx_mem with ⟨k, rfl⟩; exact ⟨k, by simp⟩
        · rcases Submodule.mem_span_pair.mp
            (by_contra fun hx2 ↦ hmono ⟨x, hx_mem, hx2⟩) with ⟨α, β, hab⟩
          let y := x - (β / 2) • (1 : A)
          rcases exists_idem_of_sq_eq_smul (one_mul (1 : A)) (mul_one y) (by
            calc y * y = x * x - (2 * (β / 2)) • x + (β / 2) ^ 2 • (1 : A) := hsq_lin x (β / 2)
              _ = (α • (1 : A) + β • x) - (2 * (β / 2)) • x + (β / 2) ^ 2 • (1 : A) := by rw [hab]
              _ = (α + β ^ 2 / 4) • (1 : A) := by simp only [div_eq_mul_inv]; module) with
            ⟨_, hyy0⟩ | ⟨v, hvv, r, _, hy_eq⟩
          · exact ⟨β / 2, hyy0⟩
          · refine False.elim (hidem ⟨v, fun hm ↦ hx_mem ?_, hvv⟩)
            rcases Submodule.mem_span_singleton.mp hm with ⟨k, hk⟩
            exact Submodule.mem_span_singleton.mpr ⟨2 * r * k + (β / 2 - r), by
              rw [show x = y + (β / 2) • (1 : A) by simp [y], hy_eq, ← hk]; module⟩
      rcases exists_not_mem_span_pair hdim (1 : A) (1 : A) with ⟨u₀, hu₀⟩
      rw [Set.pair_eq_singleton] at hu₀
      rcases hnilp u₀ with ⟨c₁, hc₁⟩; let u := u₀ - c₁ • (1 : A)
      have hu : u ∉ Submodule.span ℂ {(1 : A)} := hspan1_shift c₁ hu₀
      rcases exists_not_mem_span_pair hdim (1 : A) u with ⟨v₀, hv₀⟩
      rcases hnilp v₀ with ⟨c₂, hc₂⟩; let v := v₀ - c₂ • (1 : A)
      have hv : v ∉ Submodule.span ℂ {(1 : A), u} := by
        convert hspan2_shift (-c₂) 0 hv₀ using 2; simp only [v]; module
      rcases hnilp (u + v) with ⟨c, hc⟩
      have hc' : (2 : ℂ) • (u * v) - (2 * c) • (u + v) + (c ^ 2) • (1 : A) = 0 := by
        have h1' := hsq_lin (u + v) c
        have h2' : (u + v) * (u + v) = (2 : ℂ) • (u * v) := by
          rw [two_smul, add_mul, mul_add, mul_add, hc₁, hc₂, mul_comm v u]; module
        linear_combination hc - h1' - h2'
      have hc0 : c = 0 := by
        by_contra hcne
        have huu : u * u = 0 := hc₁
        have hu_hc' : -((2 * c) • (u * v)) + (c ^ 2) • u = 0 := by
          have h0 := congrArg (u * ·) hc'
          simp only [mul_zero, mul_sub, mul_add, Algebra.mul_smul_comm, ← mul_assoc, huu,
            zero_mul, smul_zero, zero_add, zero_sub, mul_one] at h0; exact h0
        have hlin_uv : (c ^ 3) • (1 : A) + (-c ^ 2) • u + (-2 * c ^ 2) • v = 0 := by calc
          (c ^ 3) • (1 : A) + (-c ^ 2) • u + (-2 * c ^ 2) • v
              = (-((2 * c) • (u * v)) + (c ^ 2) • u) +
                c • ((2 : ℂ) • (u * v) - (2 * c) • (u + v) + (c ^ 2) • (1 : A)) := by module
          _ = 0 := by rw [hu_hc', hc', smul_zero, add_zero]
        exact mul_ne_zero (neg_ne_zero.mpr two_ne_zero) (pow_ne_zero 2 hcne)
          ((triple_lin_indep h1 hu hv _ _ _).mp hlin_uv).2.2
      rw [hc0] at hc'
      have huv : u * v = 0 :=
        (smul_eq_zero.mp (by simpa using hc' : (2 : ℂ) • (u * v) = 0)).resolve_left two_ne_zero
      exact (exists_algEquiv_of_basis_rels hdim h1 hu hv huv).2.2.2 ⟨hc₁, hc₂⟩

end Papers.arxiv_2602_12516
