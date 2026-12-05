module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Trélat, Matteo Pouillat, "ZFLean: a
   framework for set-level mathematics in Lean", arXiv:2604.24195,
   https://arxiv.org/abs/2604.24195. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Rat
public import Papers.arxiv_2604_24195.Naturals
public import Papers.arxiv_2604_24195.Pairs
import Mathlib.Tactic.Ring

/-!
# Set-Theoretic Integers (`ZFInt`) and Rationals (`ZFRat`)

This module formalizes the constructions of integers and rationals, their algebraic and order
structures, canonical set of integer representatives, and bridges to `ℤ` and `ℚ` from Sections 4.1
and 4.2 of Vincent Trélat and Matteo Pouillat, "ZFLean: a framework for set-level mathematics in
Lean" (`arXiv:2604.24195`).

## Main definitions

* `Papers.arxiv_2604_24195.zfIntSetoid`: equivalence relation $(a, b) \sim_{\mathbb{Z}} (c, d)
  \iff a + d = b + c$ on `ZFNat × ZFNat`.
* `Papers.arxiv_2604_24195.ZFInt`: quotient `(ZFNat × ZFNat) / ~_ℤ`, equipped with
  `CommRing ZFInt`, `LinearOrder ZFInt`, and `IsStrictOrderedRing ZFInt`.
* `Papers.arxiv_2604_24195.zfIntSet`: the canonical representative set
  $\mathbb{Z} = \mathbb{N} \times \{0_{\mathbb{N}}\} \cup \{0_{\mathbb{N}}\} \times \mathbb{N}$.
* `Papers.arxiv_2604_24195.ZFIntNZ`: nonzero integers $\mathsf{ZFInt}^\star$.
* `Papers.arxiv_2604_24195.zfRatSetoid`: equivalence relation $(a, b) \sim_{\mathbb{Q}} (c, d)
  \iff a \cdot d = b \cdot c$ on `ZFInt × ZFIntNZ`.
* `Papers.arxiv_2604_24195.ZFRat`: quotient `(ZFInt × ZFIntNZ) / ~_ℚ`, equipped with
  `Field ZFRat`.

## Main results

* `Papers.arxiv_2604_24195.zfIntSetEquivZFInt`: bijection between `{ x // x ∈ zfIntSet }` and
  `ZFInt` (Section 4.1 Definition).
* `Papers.arxiv_2604_24195.zfNatEquivNonnegZFInt`: bijection between `ZFNat` and nonnegative
  elements of `ZFInt` (Section 4.1 Remark).
* `Papers.arxiv_2604_24195.zfIntEquivInt`, `zfIntRingEquivInt`, `zfIntOrderIsoInt`: bridges
  between `ZFInt` and `ℤ` (Section 4.2).
* `Papers.arxiv_2604_24195.zfRatEquivRat`, `zfRatRingEquivRat`: bridges between `ZFRat` and `ℚ`.
-/

public section

namespace Papers.arxiv_2604_24195

open scoped ZFSet

universe u

/-! ### Integers (`ZFInt`) -/

/-- Equivalence relation $(a, b) \sim_{\mathbb{Z}} (c, d) \iff a + d = b + c$ on pairs of
`ZFNat` (Section 4.1). -/
def zfIntRel (p q : ZFNat.{u} × ZFNat.{u}) : Prop :=
  p.1 + q.2 = p.2 + q.1

/-- Setoid on `ZFNat × ZFNat` for constructing `ZFInt`. -/
def zfIntSetoid : Setoid (ZFNat.{u} × ZFNat.{u}) where
  r := zfIntRel
  iseqv :=
    { refl := fun p ↦ add_comm p.1 p.2
      symm := fun {p q} h ↦ by
        change q.1 + p.2 = q.2 + p.1
        rw [add_comm q.1 p.2, add_comm q.2 p.1]
        exact h.symm
      trans := fun {p q r} hpq hqr ↦ by
        change p.1 + r.2 = p.2 + r.1
        have h1 : p.1 + q.2 + (q.1 + r.2) = p.2 + q.1 + (q.2 + r.1) := by
          rw [hpq, hqr]
        have h2 : (p.1 + r.2) + (q.1 + q.2) = (p.2 + r.1) + (q.1 + q.2) := by
          calc (p.1 + r.2) + (q.1 + q.2) = p.1 + q.2 + (q.1 + r.2) := by ring
            _ = p.2 + q.1 + (q.2 + r.1) := h1
            _ = (p.2 + r.1) + (q.1 + q.2) := by ring
        exact ZFNat.add_right_cancel h2 }

/-- The type of set-theoretic integers
$\mathsf{ZFInt} \triangleq (\mathsf{ZFNat} \times \mathsf{ZFNat}) / \sim_{\mathbb{Z}}$
(Section 4.1 Definition). -/
@[expose]
def ZFInt : Type (u + 1) :=
  Quotient zfIntSetoid.{u}

namespace ZFInt

/-- Equivalence class constructor `[(a, b)]` for `ZFInt`. -/
def mk (a b : ZFNat.{u}) : ZFInt.{u} :=
  Quotient.mk zfIntSetoid (a, b)

/-- Equality criterion for `ZFInt.mk`. -/
theorem mk_eq_iff {a b c d : ZFNat.{u}} :
    mk a b = mk c d ↔ a + d = b + c :=
  Quotient.eq (r := zfIntSetoid)

/-- Induction principle for `ZFInt`. -/
theorem ind {P : ZFInt.{u} → Prop} (h : ∀ a b : ZFNat.{u}, P (mk a b)) : ∀ x : ZFInt.{u}, P x :=
  Quotient.ind fun p ↦ h p.1 p.2

/-- Zero integer $0_{\mathbb{Z}} \triangleq [(0_{\mathbb{N}}, 0_{\mathbb{N}})]$. -/
noncomputable def zero : ZFInt.{u} := mk 0 0

/-- Unit integer $1_{\mathbb{Z}} \triangleq [(1_{\mathbb{N}}, 0_{\mathbb{N}})]$. -/
noncomputable def one : ZFInt.{u} := mk 1 0

/-- Addition on `ZFInt` lifted from `(a, b) + (c, d) = (a + c, b + d)`. -/
noncomputable def add : ZFInt.{u} → ZFInt.{u} → ZFInt.{u} :=
  Quotient.lift₂ (fun p q ↦ mk (p.1 + q.1) (p.2 + q.2)) fun p₁ q₁ p₂ q₂ hp hq ↦ by
    apply Quotient.sound
    change (p₁.1 + q₁.1) + (p₂.2 + q₂.2) = (p₁.2 + q₁.2) + (p₂.1 + q₂.1)
    change p₁.1 + p₂.2 = p₁.2 + p₂.1 at hp
    change q₁.1 + q₂.2 = q₁.2 + q₂.1 at hq
    calc (p₁.1 + q₁.1) + (p₂.2 + q₂.2)
        = (p₁.1 + p₂.2) + (q₁.1 + q₂.2) := by ring
      _ = (p₁.2 + p₂.1) + (q₁.2 + q₂.1) := by rw [hp, hq]
      _ = (p₁.2 + q₁.2) + (p₂.1 + q₂.1) := by ring

/-- Negation on `ZFInt` defined by flipping pairs: `-[(a, b)] = [(b, a)]` (Section 4.1 Remark). -/
noncomputable def neg : ZFInt.{u} → ZFInt.{u} :=
  Quotient.lift (fun p ↦ mk p.2 p.1) fun p q h ↦ by
    apply Quotient.sound
    change p.2 + q.1 = p.1 + q.2
    exact h.symm

/-- Subtraction on `ZFInt` defined as addition of the opposite (Section 4.1 Remark). -/
noncomputable def sub (x y : ZFInt.{u}) : ZFInt.{u} :=
  add x (neg y)

/-- Multiplication on `ZFInt` lifted from `(a, b) * (c, d) = (ac + bd, ad + bc)`. -/
noncomputable def mul : ZFInt.{u} → ZFInt.{u} → ZFInt.{u} :=
  Quotient.lift₂ (fun p q ↦ mk (p.1 * q.1 + p.2 * q.2) (p.1 * q.2 + p.2 * q.1))
    fun p₁ q₁ p₂ q₂ hp hq ↦ by
      apply Quotient.sound
      change (p₁.1 * q₁.1 + p₁.2 * q₁.2) + (p₂.1 * q₂.2 + p₂.2 * q₂.1) =
        (p₁.1 * q₁.2 + p₁.2 * q₁.1) + (p₂.1 * q₂.1 + p₂.2 * q₂.2)
      change p₁.1 + p₂.2 = p₁.2 + p₂.1 at hp
      change q₁.1 + q₂.2 = q₁.2 + q₂.1 at hq
      apply ZFNat.toNat_injective
      have hp' := congrArg ZFNat.toNat hp
      have hq' := congrArg ZFNat.toNat hq
      simp only [ZFNat.toNat_add, ZFNat.toNat_mul] at hp' hq' ⊢
      have hz : ((p₁.1.toNat : ℤ) - p₁.2.toNat) * ((q₁.1.toNat : ℤ) - q₁.2.toNat) =
          ((p₂.1.toNat : ℤ) - p₂.2.toNat) * ((q₂.1.toNat : ℤ) - q₂.2.toNat) := by
        have h1 : (p₁.1.toNat : ℤ) - p₁.2.toNat = (p₂.1.toNat : ℤ) - p₂.2.toNat := by omega
        have h2 : (q₁.1.toNat : ℤ) - q₁.2.toNat = (q₂.1.toNat : ℤ) - q₂.2.toNat := by omega
        rw [h1, h2]
      have hz' : ((p₁.1.toNat * q₁.1.toNat + p₁.2.toNat * q₁.2.toNat +
          (p₂.1.toNat * q₂.2.toNat + p₂.2.toNat * q₂.1.toNat) : ℕ) : ℤ) =
          ((p₁.1.toNat * q₁.2.toNat + p₁.2.toNat * q₁.1.toNat +
          (p₂.1.toNat * q₂.1.toNat + p₂.2.toNat * q₂.2.toNat) : ℕ) : ℤ) := by
        apply sub_eq_zero.mp
        push_cast
        calc ((p₁.1.toNat : ℤ) * q₁.1.toNat + p₁.2.toNat * q₁.2.toNat +
                (p₂.1.toNat * q₂.2.toNat + p₂.2.toNat * q₂.1.toNat)) -
              (p₁.1.toNat * q₁.2.toNat + p₁.2.toNat * q₁.1.toNat +
                (p₂.1.toNat * q₂.1.toNat + p₂.2.toNat * q₂.2.toNat))
            = ((p₁.1.toNat : ℤ) - p₁.2.toNat) * ((q₁.1.toNat : ℤ) - q₁.2.toNat) -
              ((p₂.1.toNat : ℤ) - p₂.2.toNat) * ((q₂.1.toNat : ℤ) - q₂.2.toNat) := by ring
          _ = 0 := sub_eq_zero.mpr hz
      exact Int.ofNat.inj hz'

private theorem add_mk (a b c d : ZFNat.{u}) :
    add (mk a b) (mk c d) = mk (a + c) (b + d) := rfl

private theorem neg_mk_raw (a b : ZFNat.{u}) :
    neg (mk a b) = mk b a := rfl

private theorem mul_mk (a b c d : ZFNat.{u}) :
    mul (mk a b) (mk c d) = mk (a * c + b * d) (a * d + b * c) := rfl

private theorem add_assoc_raw (x y z : ZFInt.{u}) :
    add (add x y) z = add x (add y z) := by
  induction x using ZFInt.ind; induction y using ZFInt.ind; induction z using ZFInt.ind
  simp only [add_mk, mk_eq_iff]; ring

private theorem zero_add_raw (x : ZFInt.{u}) : add zero x = x := by
  induction x using ZFInt.ind
  simp only [zero, add_mk, mk_eq_iff]; ring

private theorem add_zero_raw (x : ZFInt.{u}) : add x zero = x := by
  induction x using ZFInt.ind
  simp only [zero, add_mk, mk_eq_iff]; ring

private theorem add_comm_raw (x y : ZFInt.{u}) : add x y = add y x := by
  induction x using ZFInt.ind; induction y using ZFInt.ind
  simp only [add_mk, mk_eq_iff]; ring

private theorem neg_add_cancel_raw (x : ZFInt.{u}) : add (neg x) x = zero := by
  induction x using ZFInt.ind
  simp only [zero, neg_mk_raw, add_mk, mk_eq_iff]; ring

private theorem left_distrib_raw (x y z : ZFInt.{u}) :
    mul x (add y z) = add (mul x y) (mul x z) := by
  induction x using ZFInt.ind; induction y using ZFInt.ind; induction z using ZFInt.ind
  simp only [add_mk, mul_mk, mk_eq_iff]; ring

private theorem right_distrib_raw (x y z : ZFInt.{u}) :
    mul (add x y) z = add (mul x z) (mul y z) := by
  induction x using ZFInt.ind; induction y using ZFInt.ind; induction z using ZFInt.ind
  simp only [add_mk, mul_mk, mk_eq_iff]; ring

private theorem zero_mul_raw (x : ZFInt.{u}) : mul zero x = zero := by
  induction x using ZFInt.ind
  simp only [zero, mul_mk, mk_eq_iff]; ring

private theorem mul_zero_raw (x : ZFInt.{u}) : mul x zero = zero := by
  induction x using ZFInt.ind
  simp only [zero, mul_mk, mk_eq_iff]

private theorem mul_assoc_raw (x y z : ZFInt.{u}) :
    mul (mul x y) z = mul x (mul y z) := by
  induction x using ZFInt.ind; induction y using ZFInt.ind; induction z using ZFInt.ind
  simp only [mul_mk, mk_eq_iff]; ring

private theorem one_mul_raw (x : ZFInt.{u}) : mul one x = x := by
  induction x using ZFInt.ind
  simp only [one, mul_mk, mk_eq_iff]; ring

private theorem mul_one_raw (x : ZFInt.{u}) : mul x one = x := by
  induction x using ZFInt.ind
  simp only [one, mul_mk, mk_eq_iff]; ring

private theorem mul_comm_raw (x y : ZFInt.{u}) : mul x y = mul y x := by
  induction x using ZFInt.ind; induction y using ZFInt.ind
  simp only [mul_mk, mk_eq_iff]; ring

/-- Commutative ring structure on `ZFInt` (Section 4.1 Definition). -/
noncomputable instance instCommRing : CommRing ZFInt.{u} where
  add := ZFInt.add
  add_assoc x y z := by exact add_assoc_raw x y z
  zero := ZFInt.zero
  zero_add x := by exact zero_add_raw x
  add_zero x := by exact add_zero_raw x
  nsmul := @nsmulRec ZFInt.{u} ⟨ZFInt.zero⟩ ⟨ZFInt.add⟩
  nsmul_zero _ := by rfl
  nsmul_succ _ _ := by rfl
  add_comm x y := by exact add_comm_raw x y
  neg := ZFInt.neg
  sub := ZFInt.sub
  sub_eq_add_neg _ _ := by rfl
  zsmul := @zsmulRec ZFInt.{u} ⟨ZFInt.zero⟩ ⟨ZFInt.add⟩ ⟨ZFInt.neg⟩
    (@nsmulRec ZFInt.{u} ⟨ZFInt.zero⟩ ⟨ZFInt.add⟩)
  zsmul_zero' _ := by rfl
  zsmul_succ' _ _ := by rfl
  zsmul_neg' _ _ := by rfl
  neg_add_cancel x := by exact neg_add_cancel_raw x
  mul := ZFInt.mul
  left_distrib x y z := by exact left_distrib_raw x y z
  right_distrib x y z := by exact right_distrib_raw x y z
  zero_mul x := by exact zero_mul_raw x
  mul_zero x := by exact mul_zero_raw x
  mul_assoc x y z := by exact mul_assoc_raw x y z
  one := ZFInt.one
  one_mul x := by exact one_mul_raw x
  mul_one x := by exact mul_one_raw x
  mul_comm x y := by exact mul_comm_raw x y

noncomputable instance instInhabited : Inhabited ZFInt.{u} := ⟨0⟩

/-- Computation rule for `ZFInt` addition on representatives. -/
@[simp] theorem mk_add_mk (a b c d : ZFNat.{u}) :
    mk a b + mk c d = mk (a + c) (b + d) := by rfl

/-- Computation rule for `ZFInt` negation on representatives. -/
@[simp] theorem neg_mk (a b : ZFNat.{u}) : -mk a b = mk b a := by rfl

/-- Computation rule for `ZFInt` multiplication on representatives. -/
@[simp] theorem mk_mul_mk (a b c d : ZFNat.{u}) :
    mk a b * mk c d = mk (a * c + b * d) (a * d + b * c) := by rfl

/-! ### Ordering and Bridge `ZFInt ≃ ℤ` -/

/-- Conversion `ZFInt → ℤ`. -/
noncomputable def toInt : ZFInt.{u} → ℤ :=
  Quotient.lift (fun p ↦ (p.1.toNat : ℤ) - (p.2.toNat : ℤ)) fun p q h ↦ by
    have h' := congrArg ZFNat.toNat h
    simp only [ZFNat.toNat_add] at h'
    omega

/-- Conversion `ℤ → ZFInt`. -/
noncomputable def ofInt (k : ℤ) : ZFInt.{u} :=
  if 0 ≤ k then mk (ZFNat.ofNat k.toNat) 0 else mk 0 (ZFNat.ofNat (-k).toNat)

/-- `toInt (mk a b) = (a.toNat : ℤ) - (b.toNat : ℤ)`. -/
@[simp] theorem toInt_mk (a b : ZFNat.{u}) :
    toInt (mk a b) = (a.toNat : ℤ) - (b.toNat : ℤ) := by rfl

/-- `toInt (ofInt k) = k`. -/
@[simp] theorem toInt_ofInt (k : ℤ) : toInt (ofInt.{u} k) = k := by
  unfold ofInt
  split_ifs with hk
  · simp only [toInt_mk, ZFNat.toNat_ofNat, ZFNat.toNat_zero, Nat.cast_zero, sub_zero]
    omega
  · simp only [toInt_mk, ZFNat.toNat_zero, Nat.cast_zero, ZFNat.toNat_ofNat, zero_sub]
    omega

/-- `ofInt (toInt x) = x`. -/
@[simp] theorem ofInt_toInt (x : ZFInt.{u}) : ofInt (toInt x) = x := by
  induction x using ZFInt.ind with
  | h a b =>
    unfold ofInt
    simp only [toInt_mk]
    split_ifs with h
    · rw [mk_eq_iff]
      apply ZFNat.toNat_injective
      simp only [ZFNat.toNat_add, ZFNat.toNat_ofNat, ZFNat.toNat_zero]
      omega
    · rw [mk_eq_iff]
      apply ZFNat.toNat_injective
      simp only [ZFNat.toNat_add, ZFNat.toNat_ofNat, ZFNat.toNat_zero]
      omega

/-- Injectivity of `toInt`. -/
theorem toInt_injective : Function.Injective (@toInt.{u}) := fun x y h ↦ by
  rw [← ofInt_toInt x, ← ofInt_toInt y, h]

/-- `toInt` preserves addition. -/
theorem toInt_add (x y : ZFInt.{u}) : toInt (x + y) = toInt x + toInt y := by
  induction x using ZFInt.ind; induction y using ZFInt.ind
  simp only [mk_add_mk, toInt_mk, ZFNat.toNat_add, Nat.cast_add]
  ring

/-- `toInt` preserves multiplication. -/
theorem toInt_mul (x y : ZFInt.{u}) : toInt (x * y) = toInt x * toInt y := by
  induction x using ZFInt.ind; induction y using ZFInt.ind
  simp only [mk_mul_mk, toInt_mk, ZFNat.toNat_add, ZFNat.toNat_mul, Nat.cast_add, Nat.cast_mul]
  ring

/-- `toInt 0 = 0`. -/
@[simp] theorem toInt_zero : toInt (0 : ZFInt.{u}) = 0 := by
  change toInt (mk 0 0) = 0
  simp

/-- `toInt 1 = 1`. -/
@[simp] theorem toInt_one : toInt (1 : ZFInt.{u}) = 1 := by
  change toInt (mk 1 0) = 1
  simp [ZFNat.one_eq_succ_zero]

/-- `toInt (-x) = -toInt x`. -/
@[simp] theorem toInt_neg (x : ZFInt.{u}) : toInt (-x) = -toInt x := by
  induction x using ZFInt.ind
  simp only [neg_mk, toInt_mk]
  ring

/-- Linear order on `ZFInt` (Section 4.1 Definition). -/
noncomputable instance instLinearOrder : LinearOrder ZFInt.{u} where
  le x y := toInt x ≤ toInt y
  lt x y := toInt x < toInt y
  le_refl _ := le_refl _
  le_trans _ _ _ h₁ h₂ := le_trans h₁ h₂
  le_antisymm _ _ h₁ h₂ := toInt_injective (le_antisymm h₁ h₂)
  lt_iff_le_not_ge _ _ := by exact Int.lt_iff_le_and_not_ge
  le_total x y := le_total (toInt x) (toInt y)
  toDecidableLE := Classical.decRel _

/-- Characterization of `≤` via `toInt`. -/
theorem le_iff_toInt_le {x y : ZFInt.{u}} : x ≤ y ↔ toInt x ≤ toInt y := by rfl

/-- Characterization of `<` via `toInt`. -/
theorem lt_iff_toInt_lt {x y : ZFInt.{u}} : x < y ↔ toInt x < toInt y := by rfl

/-- Representative characterization of `≤` on `ZFInt`: `[(a, b)] ≤ [(c, d)] ↔ a + d ≤ b + c`. -/
theorem mk_le_mk_iff {a b c d : ZFNat.{u}} : mk a b ≤ mk c d ↔ a + d ≤ b + c := by
  rw [le_iff_toInt_le, toInt_mk, toInt_mk, ← ZFNat.toNat_le_toNat_iff, ZFNat.toNat_add,
    ZFNat.toNat_add]
  omega

/-- Strict ordered ring structure on `ZFInt`. -/
noncomputable instance instIsStrictOrderedRing : IsStrictOrderedRing ZFInt.{u} where
  add_le_add_left a b hab c := by
    rw [le_iff_toInt_le, toInt_add, toInt_add]
    exact Int.add_le_add_right (le_iff_toInt_le.mp hab) (toInt c)
  le_of_add_le_add_left a b c h := by
    rw [le_iff_toInt_le] at h ⊢
    rw [toInt_add, toInt_add] at h
    exact le_of_add_le_add_left h
  zero_le_one := by
    rw [le_iff_toInt_le, toInt_zero, toInt_one]
    exact zero_le_one
  exists_pair_ne := ⟨0, 1, fun h ↦ by
    have h' := congrArg toInt h
    rw [toInt_zero, toInt_one] at h'
    exact zero_ne_one h'⟩
  mul_lt_mul_of_pos_left a ha b c hbc := by
    rw [lt_iff_toInt_lt, toInt_mul, toInt_mul]
    have ha' : (0 : ℤ) < toInt a := by
      simpa only [toInt_zero] using lt_iff_toInt_lt.mp ha
    exact Int.mul_lt_mul_of_pos_left (lt_iff_toInt_lt.mp hbc) ha'
  mul_lt_mul_of_pos_right a ha b c hbc := by
    rw [lt_iff_toInt_lt, toInt_mul, toInt_mul]
    have ha' : (0 : ℤ) < toInt a := by
      simpa only [toInt_zero] using lt_iff_toInt_lt.mp ha
    exact Int.mul_lt_mul_of_pos_right (lt_iff_toInt_lt.mp hbc) ha'

/-- `ZFInt` has no zero divisors (integral domain). -/
theorem mul_eq_zero_iff {x y : ZFInt.{u}} : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    have h' : toInt x * toInt y = 0 := by
      rw [← toInt_mul, h, toInt_zero]
    rcases Int.mul_eq_zero.mp h' with hx | hy
    · exact Or.inl (toInt_injective (hx.trans toInt_zero.symm))
    · exact Or.inr (toInt_injective (hy.trans toInt_zero.symm))
  · rintro (rfl | rfl) <;> simp

end ZFInt

/-- Canonical bridge `ZFInt ≃ ℤ` (Section 4.2). -/
noncomputable def zfIntEquivInt : ZFInt.{u} ≃ ℤ where
  toFun := ZFInt.toInt
  invFun := ZFInt.ofInt
  left_inv := ZFInt.ofInt_toInt
  right_inv := ZFInt.toInt_ofInt

/-- Ring isomorphism `ZFInt ≃+* ℤ`. -/
noncomputable def zfIntRingEquivInt : ZFInt.{u} ≃+* ℤ where
  toEquiv := zfIntEquivInt
  map_mul' := ZFInt.toInt_mul
  map_add' := ZFInt.toInt_add

/-- Order isomorphism `ZFInt ≃o ℤ`. -/
noncomputable def zfIntOrderIsoInt : ZFInt.{u} ≃o ℤ where
  toEquiv := zfIntEquivInt
  map_rel_iff' := ZFInt.le_iff_toInt_le.symm

/-- Canonical set of integer representatives
$\mathbb{Z} \triangleq (\mathbb{N} \times \{0_{\mathbb{N}}\}) \cup (\{0_{\mathbb{N}}\} \times
\mathbb{N})$ (Section 4.1 Definition). -/
noncomputable def zfIntSet : ZFSet.{u} :=
  zfNatSet.{u}.prod {∅} ∪ ({∅} : ZFSet.{u}).prod zfNatSet.{u}

/-- Forward map from `{ x // x ∈ zfIntSet }` to `ZFInt`. -/
private noncomputable def zfIntSetToZFInt (x : { x : ZFSet.{u} // x ∈ zfIntSet.{u} }) :
    ZFInt.{u} :=
  let _ : Decidable (x.1 ∈ zfNatSet.{u}.prod {∅}) := Classical.propDecidable _
  if h : x.1 ∈ zfNatSet.{u}.prod {∅} then
    ZFInt.mk ⟨fst x.1, fst_mem_of_mem_prod h⟩ 0
  else
    have h' : x.1 ∈ ({∅} : ZFSet.{u}).prod zfNatSet.{u} :=
      (ZFSet.mem_union.mp x.2).resolve_left h
    ZFInt.mk 0 ⟨snd x.1, snd_mem_of_mem_prod h'⟩

/-- Inverse map from `ZFInt` to `{ x // x ∈ zfIntSet }`. -/
private noncomputable def zfIntToZFIntSet (z : ZFInt.{u}) :
    { x : ZFSet.{u} // x ∈ zfIntSet.{u} } :=
  let k := ZFInt.toInt z
  if 0 ≤ k then
    ⟨(ZFNat.ofNat k.toNat).1.pair ∅,
      ZFSet.mem_union.mpr (Or.inl (ZFSet.pair_mem_prod.mpr
        ⟨(ZFNat.ofNat k.toNat).2, ZFSet.mem_singleton.mpr rfl⟩))⟩
  else
    ⟨(∅ : ZFSet.{u}).pair (ZFNat.ofNat (-k).toNat).1,
      ZFSet.mem_union.mpr (Or.inr (ZFSet.pair_mem_prod.mpr
        ⟨ZFSet.mem_singleton.mpr rfl, (ZFNat.ofNat (-k).toNat).2⟩))⟩

/-- The subtype of canonical representatives `{ x // x ∈ zfIntSet }` is equivalent to `ZFInt`
(Section 4.1 Definition). -/
noncomputable def zfIntSetEquivZFInt : { x : ZFSet.{u} // x ∈ zfIntSet.{u} } ≃ ZFInt.{u} where
  toFun := zfIntSetToZFInt
  invFun := zfIntToZFIntSet
  left_inv x := by
    apply Subtype.ext
    unfold zfIntSetToZFInt zfIntToZFIntSet
    dsimp only
    split_ifs with h1 h2 h3
    · obtain ⟨a, ha, b, hb, hx⟩ := ZFSet.mem_prod.mp h1
      rw [ZFSet.mem_singleton.mp hb] at hx
      let na : ZFNat.{u} := ⟨a, ha⟩
      have ha_eq : (⟨fst x.1, fst_mem_of_mem_prod h1⟩ : ZFNat.{u}) = na := by
        apply ZFNat.ext
        change fst x.1 = a
        rw [hx, fst_pair]
      have hto : ZFInt.toInt (ZFInt.mk ⟨fst x.1, fst_mem_of_mem_prod h1⟩ 0) =
          (ZFNat.toNat na : ℤ) := by
        rw [ha_eq, ZFInt.toInt_mk, ZFNat.toNat_zero, Nat.cast_zero, sub_zero]
      change (ZFNat.ofNat (ZFInt.toInt (ZFInt.mk ⟨fst x.1, fst_mem_of_mem_prod h1⟩ 0)).toNat).1.pair
        ∅ = x.1
      rw [hto, Int.toNat_natCast, ZFNat.ofNat_toNat]
      exact hx.symm
    · exfalso
      apply h2
      let nf : ZFNat.{u} := ⟨fst x.1, fst_mem_of_mem_prod h1⟩
      have hto : ZFInt.toInt (ZFInt.mk nf 0) = (ZFNat.toNat nf : ℤ) := by
        rw [ZFInt.toInt_mk, ZFNat.toNat_zero, Nat.cast_zero, sub_zero]
      change 0 ≤ ZFInt.toInt (ZFInt.mk nf 0)
      rw [hto]
      exact Int.natCast_nonneg _
    · have h' : x.1 ∈ ({∅} : ZFSet.{u}).prod zfNatSet.{u} :=
        (ZFSet.mem_union.mp x.2).resolve_left h1
      obtain ⟨a, ha, b, hb, hx⟩ := ZFSet.mem_prod.mp h'
      rw [ZFSet.mem_singleton.mp ha] at hx
      let nb : ZFNat.{u} := ⟨b, hb⟩
      have hb_eq : (⟨snd x.1, snd_mem_of_mem_prod h'⟩ : ZFNat.{u}) = nb := by
        apply ZFNat.ext
        change snd x.1 = b
        rw [hx, snd_pair]
      have hto : ZFInt.toInt (ZFInt.mk 0 ⟨snd x.1, snd_mem_of_mem_prod h'⟩) =
          -(ZFNat.toNat nb : ℤ) := by
        rw [hb_eq, ZFInt.toInt_mk, ZFNat.toNat_zero, Nat.cast_zero, zero_sub]
      rw [hto] at h3
      have hb0 : ZFNat.toNat nb = 0 := by omega
      have hb_zero : nb = 0 := ZFNat.toNat_injective (hb0.trans ZFNat.toNat_zero.symm)
      have hb_eq0 : b = ∅ := (congrArg Subtype.val hb_zero).trans ZFNat.val_zero
      have hx0 : x.1 = (∅ : ZFSet.{u}).pair ∅ := by
        rw [hx, hb_eq0]
      have h0N : (∅ : ZFSet.{u}) ∈ zfNatSet.{u} := ZFNat.val_zero ▸ (0 : ZFNat.{u}).2
      have hpair0 : (∅ : ZFSet.{u}).pair ∅ ∈ zfNatSet.{u}.prod {∅} :=
        ZFSet.pair_mem_prod.mpr ⟨h0N, ZFSet.mem_singleton.mpr rfl⟩
      rw [← hx0] at hpair0
      exact (h1 hpair0).elim
    · have h' : x.1 ∈ ({∅} : ZFSet.{u}).prod zfNatSet.{u} :=
        (ZFSet.mem_union.mp x.2).resolve_left h1
      obtain ⟨a, ha, b, hb, hx⟩ := ZFSet.mem_prod.mp h'
      rw [ZFSet.mem_singleton.mp ha] at hx
      let nb : ZFNat.{u} := ⟨b, hb⟩
      have hb_eq : (⟨snd x.1, snd_mem_of_mem_prod h'⟩ : ZFNat.{u}) = nb := by
        apply ZFNat.ext
        change snd x.1 = b
        rw [hx, snd_pair]
      have hto : ZFInt.toInt (ZFInt.mk 0 ⟨snd x.1, snd_mem_of_mem_prod h'⟩) =
          -(ZFNat.toNat nb : ℤ) := by
        rw [hb_eq, ZFInt.toInt_mk, ZFNat.toNat_zero, Nat.cast_zero, zero_sub]
      change (∅ : ZFSet.{u}).pair
        (ZFNat.ofNat (-ZFInt.toInt (ZFInt.mk 0 ⟨snd x.1, snd_mem_of_mem_prod h'⟩)).toNat).1 = x.1
      rw [hto, neg_neg, Int.toNat_natCast, ZFNat.ofNat_toNat]
      exact hx.symm
  right_inv z := by
    apply ZFInt.toInt_injective
    unfold zfIntToZFIntSet
    dsimp only
    split_ifs with h1
    · unfold zfIntSetToZFInt
      have hmem : (ZFNat.ofNat (ZFInt.toInt z).toNat).1.pair ∅ ∈ zfNatSet.{u}.prod {∅} :=
        ZFSet.pair_mem_prod.mpr
          ⟨(ZFNat.ofNat (ZFInt.toInt z).toNat).2, ZFSet.mem_singleton.mpr rfl⟩
      split_ifs with h2
      · have hfst : (⟨fst ((ZFNat.ofNat (ZFInt.toInt z).toNat).1.pair ∅),
            fst_mem_of_mem_prod h2⟩ : ZFNat.{u}) = ZFNat.ofNat (ZFInt.toInt z).toNat := by
          apply ZFNat.ext
          change fst ((ZFNat.ofNat (ZFInt.toInt z).toNat).1.pair ∅) = _
          exact fst_pair _ _
        rw [hfst, ZFInt.toInt_mk, ZFNat.toNat_ofNat, ZFNat.toNat_zero, Nat.cast_zero, sub_zero]
        omega
      · exact (h2 hmem).elim
    · unfold zfIntSetToZFInt
      have hnotmem : (∅ : ZFSet.{u}).pair (ZFNat.ofNat (-ZFInt.toInt z).toNat).1 ∉
          zfNatSet.{u}.prod {∅} := by
        intro hmem
        have hsnd0 : (ZFNat.ofNat (-ZFInt.toInt z).toNat).1 = ∅ :=
          ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hmem).2
        have hn0 : ZFNat.ofNat (-ZFInt.toInt z).toNat = 0 :=
          ZFNat.ext (hsnd0.trans ZFNat.val_zero.symm)
        have hto0 := congrArg ZFNat.toNat hn0
        rw [ZFNat.toNat_ofNat, ZFNat.toNat_zero] at hto0
        omega
      split_ifs with h3
      · exact (hnotmem h3).elim
      · dsimp only
        have hmem : ((∅ : ZFSet.{u}).pair (ZFNat.ofNat (-ZFInt.toInt z).toNat).1) ∈
            ({∅} : ZFSet.{u}).prod zfNatSet.{u} :=
          ZFSet.pair_mem_prod.mpr
            ⟨ZFSet.mem_singleton.mpr rfl, (ZFNat.ofNat (-ZFInt.toInt z).toNat).2⟩
        have hsnd : (⟨snd ((∅ : ZFSet.{u}).pair (ZFNat.ofNat (-ZFInt.toInt z).toNat).1),
            snd_mem_of_mem_prod hmem⟩ : ZFNat.{u}) = ZFNat.ofNat (-ZFInt.toInt z).toNat := by
          apply ZFNat.ext
          change snd ((∅ : ZFSet.{u}).pair (ZFNat.ofNat (-ZFInt.toInt z).toNat).1) = _
          exact snd_pair _ _
        rw [hsnd, ZFInt.toInt_mk, ZFNat.toNat_zero, Nat.cast_zero, ZFNat.toNat_ofNat, zero_sub]
        omega

/-- `ZFNat` is isomorphic to the nonnegative elements of `ZFInt` (Section 4.1 Remark). -/
noncomputable def zfNatEquivNonnegZFInt : ZFNat.{u} ≃ { z : ZFInt.{u} // 0 ≤ z } where
  toFun n := ⟨ZFInt.mk n 0, by
    rw [ZFInt.le_iff_toInt_le, ZFInt.toInt_zero, ZFInt.toInt_mk, ZFNat.toNat_zero,
      Nat.cast_zero, sub_zero]
    exact Int.natCast_nonneg _⟩
  invFun z := ZFNat.ofNat (ZFInt.toInt z.1).toNat
  left_inv n := by
    simp only [ZFInt.toInt_mk, ZFNat.toNat_zero, Nat.cast_zero, sub_zero, Int.toNat_natCast,
      ZFNat.ofNat_toNat]
  right_inv z := by
    apply Subtype.ext
    apply ZFInt.toInt_injective
    have hz : (0 : ℤ) ≤ ZFInt.toInt z.1 := by
      simpa only [ZFInt.toInt_zero] using ZFInt.le_iff_toInt_le.mp z.2
    simp only [ZFInt.toInt_mk, ZFNat.toNat_ofNat, ZFNat.toNat_zero, Nat.cast_zero, sub_zero]
    omega

/-! ### Rationals (`ZFRat`) -/

/-- Nonzero set-theoretic integers $\mathsf{ZFInt}^\star$ (Section 4.1). -/
@[expose]
def ZFIntNZ : Type (u + 1) :=
  { b : ZFInt.{u} // b ≠ 0 }

/-- Multiplication of two nonzero `ZFInt` elements is nonzero. -/
noncomputable def ZFIntNZ.mul (b d : ZFIntNZ.{u}) : ZFIntNZ.{u} :=
  ⟨b.1 * d.1, fun h ↦ (ZFInt.mul_eq_zero_iff.mp h).elim b.2 d.2⟩

/-- The unit element `1 : ZFIntNZ`. -/
noncomputable def ZFIntNZ.one : ZFIntNZ.{u} :=
  ⟨1, fun h ↦ by
    have h' := congrArg ZFInt.toInt h
    rw [ZFInt.toInt_one, ZFInt.toInt_zero] at h'
    exact one_ne_zero h'⟩

/-- Underlying integer of `ZFIntNZ.mul b d`. -/
@[simp] theorem ZFIntNZ.val_mul (b d : ZFIntNZ.{u}) : (b.mul d).1 = b.1 * d.1 := by rfl

/-- Underlying integer of `ZFIntNZ.one`. -/
@[simp] theorem ZFIntNZ.val_one : ZFIntNZ.one.{u}.1 = 1 := by rfl

/-- Equivalence relation $(a, b) \sim_{\mathbb{Q}} (c, d) \iff a \cdot d = b \cdot c$ on
`ZFInt × ZFIntNZ` (Section 4.1). -/
def zfRatRel (p q : ZFInt.{u} × ZFIntNZ.{u}) : Prop :=
  p.1 * q.2.1 = p.2.1 * q.1

/-- Setoid on `ZFInt × ZFIntNZ` for constructing `ZFRat`. -/
def zfRatSetoid : Setoid (ZFInt.{u} × ZFIntNZ.{u}) where
  r := zfRatRel
  iseqv :=
    { refl := fun p ↦ mul_comm p.1 p.2.1
      symm := fun {p q} h ↦ by
        change q.1 * p.2.1 = q.2.1 * p.1
        rw [mul_comm q.1 p.2.1, mul_comm q.2.1 p.1]
        exact h.symm
      trans := fun {p q r} hpq hqr ↦ by
        change p.1 * r.2.1 = p.2.1 * r.1
        change p.1 * q.2.1 = p.2.1 * q.1 at hpq
        change q.1 * r.2.1 = q.2.1 * r.1 at hqr
        have hmul : (p.1 * r.2.1 - p.2.1 * r.1) * q.2.1 = 0 := by
          calc (p.1 * r.2.1 - p.2.1 * r.1) * q.2.1
              = (p.1 * q.2.1) * r.2.1 - p.2.1 * (q.2.1 * r.1) := by ring
            _ = (p.2.1 * q.1) * r.2.1 - p.2.1 * (q.1 * r.2.1) := by rw [hpq, ← hqr]
            _ = 0 := by ring
        have hzero : p.1 * r.2.1 - p.2.1 * r.1 = 0 :=
          (ZFInt.mul_eq_zero_iff.mp hmul).resolve_right q.2.2
        exact sub_eq_zero.mp hzero }

/-- The type of set-theoretic rationals
$\mathsf{ZFRat} \triangleq (\mathsf{ZFInt} \times \mathsf{ZFInt}^\star) / \sim_{\mathbb{Q}}$
(Section 4.1). -/
@[expose]
def ZFRat : Type (u + 1) :=
  Quotient zfRatSetoid.{u}

namespace ZFRat

/-- Equivalence class constructor `[(a, b)]` for `ZFRat`. -/
def mk (a : ZFInt.{u}) (b : ZFIntNZ.{u}) : ZFRat.{u} :=
  Quotient.mk zfRatSetoid (a, b)

/-- Equality criterion for `ZFRat.mk`. -/
theorem mk_eq_iff {a c : ZFInt.{u}} {b d : ZFIntNZ.{u}} :
    mk a b = mk c d ↔ a * d.1 = b.1 * c :=
  Quotient.eq (r := zfRatSetoid)

/-- Induction principle for `ZFRat`. -/
theorem ind {P : ZFRat.{u} → Prop} (h : ∀ (a : ZFInt.{u}) (b : ZFIntNZ.{u}), P (mk a b)) :
    ∀ x : ZFRat.{u}, P x :=
  Quotient.ind fun p ↦ h p.1 p.2

/-- Zero rational `[(0, 1)]`. -/
noncomputable def zero : ZFRat.{u} := mk 0 ZFIntNZ.one

/-- Unit rational `[(1, 1)]`. -/
noncomputable def one : ZFRat.{u} := mk 1 ZFIntNZ.one

/-- Addition on `ZFRat`. -/
noncomputable def add : ZFRat.{u} → ZFRat.{u} → ZFRat.{u} :=
  Quotient.lift₂ (fun p q ↦ mk (p.1 * q.2.1 + q.1 * p.2.1) (ZFIntNZ.mul p.2 q.2))
    fun p₁ q₁ p₂ q₂ hp hq ↦ by
      apply Quotient.sound
      change (p₁.1 * q₁.2.1 + q₁.1 * p₁.2.1) * (p₂.2.1 * q₂.2.1) =
        (p₁.2.1 * q₁.2.1) * (p₂.1 * q₂.2.1 + q₂.1 * p₂.2.1)
      change p₁.1 * p₂.2.1 = p₁.2.1 * p₂.1 at hp
      change q₁.1 * q₂.2.1 = q₁.2.1 * q₂.1 at hq
      calc (p₁.1 * q₁.2.1 + q₁.1 * p₁.2.1) * (p₂.2.1 * q₂.2.1)
          = (p₁.1 * p₂.2.1) * q₁.2.1 * q₂.2.1 + (q₁.1 * q₂.2.1) * p₁.2.1 * p₂.2.1 := by ring
        _ = (p₁.2.1 * p₂.1) * q₁.2.1 * q₂.2.1 + (q₁.2.1 * q₂.1) * p₁.2.1 * p₂.2.1 := by
            rw [hp, hq]
        _ = (p₁.2.1 * q₁.2.1) * (p₂.1 * q₂.2.1 + q₂.1 * p₂.2.1) := by ring

/-- Negation on `ZFRat`. -/
noncomputable def neg : ZFRat.{u} → ZFRat.{u} :=
  Quotient.lift (fun p ↦ mk (-p.1) p.2) fun p q h ↦ by
    apply Quotient.sound
    change (-p.1) * q.2.1 = p.2.1 * (-q.1)
    change p.1 * q.2.1 = p.2.1 * q.1 at h
    calc (-p.1) * q.2.1 = -(p.1 * q.2.1) := by ring
      _ = -(p.2.1 * q.1) := by rw [h]
      _ = p.2.1 * (-q.1) := by ring

/-- Subtraction on `ZFRat`. -/
noncomputable def sub (x y : ZFRat.{u}) : ZFRat.{u} :=
  add x (neg y)

/-- Multiplication on `ZFRat`. -/
noncomputable def mul : ZFRat.{u} → ZFRat.{u} → ZFRat.{u} :=
  Quotient.lift₂ (fun p q ↦ mk (p.1 * q.1) (ZFIntNZ.mul p.2 q.2))
    fun p₁ q₁ p₂ q₂ hp hq ↦ by
      apply Quotient.sound
      change (p₁.1 * q₁.1) * (p₂.2.1 * q₂.2.1) = (p₁.2.1 * q₁.2.1) * (p₂.1 * q₂.1)
      change p₁.1 * p₂.2.1 = p₁.2.1 * p₂.1 at hp
      change q₁.1 * q₂.2.1 = q₁.2.1 * q₂.1 at hq
      calc (p₁.1 * q₁.1) * (p₂.2.1 * q₂.2.1)
          = (p₁.1 * p₂.2.1) * (q₁.1 * q₂.2.1) := by ring
        _ = (p₁.2.1 * p₂.1) * (q₁.2.1 * q₂.1) := by rw [hp, hq]
        _ = (p₁.2.1 * q₁.2.1) * (p₂.1 * q₂.1) := by ring

/-- Multiplicative inverse on `ZFRat` (with totalized `0⁻¹ = 0`). -/
noncomputable def inv : ZFRat.{u} → ZFRat.{u} :=
  Quotient.lift
    (fun p ↦
      let _ : Decidable (p.1 = 0) := Classical.propDecidable _
      if h : p.1 = 0 then zero else mk p.2.1 ⟨p.1, h⟩)
    fun p q h ↦ by
      change p.1 * q.2.1 = p.2.1 * q.1 at h
      split_ifs with hp hq hq
      · rfl
      · exfalso
        rw [hp, zero_mul] at h
        exact (ZFInt.mul_eq_zero_iff.mp h.symm).elim p.2.2 hq
      · exfalso
        rw [hq, mul_zero] at h
        exact (ZFInt.mul_eq_zero_iff.mp h).elim hp q.2.2
      · apply Quotient.sound
        change p.2.1 * q.1 = p.1 * q.2.1
        exact h.symm

/-- Division on `ZFRat`. -/
noncomputable def div (x y : ZFRat.{u}) : ZFRat.{u} :=
  mul x (inv y)

private theorem add_mk (a c : ZFInt.{u}) (b d : ZFIntNZ.{u}) :
    add (mk a b) (mk c d) = mk (a * d.1 + c * b.1) (ZFIntNZ.mul b d) := rfl

private theorem neg_mk_raw (a : ZFInt.{u}) (b : ZFIntNZ.{u}) :
    neg (mk a b) = mk (-a) b := rfl

private theorem mul_mk (a c : ZFInt.{u}) (b d : ZFIntNZ.{u}) :
    mul (mk a b) (mk c d) = mk (a * c) (ZFIntNZ.mul b d) := rfl

private theorem add_assoc_raw (x y z : ZFRat.{u}) :
    add (add x y) z = add x (add y z) := by
  induction x using ZFRat.ind; induction y using ZFRat.ind; induction z using ZFRat.ind
  simp only [add_mk, mk_eq_iff, ZFIntNZ.val_mul]; ring

private theorem zero_add_raw (x : ZFRat.{u}) : add zero x = x := by
  induction x using ZFRat.ind
  simp only [zero, add_mk, mk_eq_iff]
  change (0 * _ + _ * 1) * _ = (1 * _) * _
  ring

private theorem add_zero_raw (x : ZFRat.{u}) : add x zero = x := by
  induction x using ZFRat.ind
  simp only [zero, add_mk, mk_eq_iff]
  change (_ * 1 + 0 * _) * _ = (_ * 1) * _
  ring

private theorem add_comm_raw (x y : ZFRat.{u}) : add x y = add y x := by
  induction x using ZFRat.ind; induction y using ZFRat.ind
  simp only [add_mk, mk_eq_iff]
  change (_ + _) * (_ * _) = (_ * _) * (_ + _)
  ring

private theorem neg_add_cancel_raw (x : ZFRat.{u}) : add (neg x) x = zero := by
  induction x using ZFRat.ind
  simp only [zero, neg_mk_raw, add_mk, mk_eq_iff]
  change (_ * _ + _ * _) * 1 = (_ * _) * 0
  ring

private theorem left_distrib_raw (x y z : ZFRat.{u}) :
    mul x (add y z) = add (mul x y) (mul x z) := by
  induction x using ZFRat.ind; induction y using ZFRat.ind; induction z using ZFRat.ind
  simp only [add_mk, mul_mk, mk_eq_iff, ZFIntNZ.val_mul]; ring

private theorem right_distrib_raw (x y z : ZFRat.{u}) :
    mul (add x y) z = add (mul x z) (mul y z) := by
  induction x using ZFRat.ind; induction y using ZFRat.ind; induction z using ZFRat.ind
  simp only [add_mk, mul_mk, mk_eq_iff, ZFIntNZ.val_mul]; ring

private theorem zero_mul_raw (x : ZFRat.{u}) : mul zero x = zero := by
  induction x using ZFRat.ind
  simp only [zero, mul_mk, mk_eq_iff, ZFIntNZ.val_mul, ZFIntNZ.val_one]; ring

private theorem mul_zero_raw (x : ZFRat.{u}) : mul x zero = zero := by
  induction x using ZFRat.ind
  simp only [zero, mul_mk, mk_eq_iff, ZFIntNZ.val_mul, ZFIntNZ.val_one]; ring

private theorem mul_assoc_raw (x y z : ZFRat.{u}) :
    mul (mul x y) z = mul x (mul y z) := by
  induction x using ZFRat.ind; induction y using ZFRat.ind; induction z using ZFRat.ind
  simp only [mul_mk, mk_eq_iff, ZFIntNZ.val_mul]; ring

private theorem one_mul_raw (x : ZFRat.{u}) : mul one x = x := by
  induction x using ZFRat.ind
  simp only [one, mul_mk, mk_eq_iff, ZFIntNZ.val_mul, ZFIntNZ.val_one]; ring

private theorem mul_one_raw (x : ZFRat.{u}) : mul x one = x := by
  induction x using ZFRat.ind
  simp only [one, mul_mk, mk_eq_iff, ZFIntNZ.val_mul, ZFIntNZ.val_one]; ring

private theorem mul_comm_raw (x y : ZFRat.{u}) : mul x y = mul y x := by
  induction x using ZFRat.ind; induction y using ZFRat.ind
  simp only [mul_mk, mk_eq_iff, ZFIntNZ.val_mul]; ring

private theorem inv_mk (a : ZFInt.{u}) (b : ZFIntNZ.{u}) :
    inv (mk a b) =
      (let _ : Decidable (a = 0) := Classical.propDecidable _
       if h : a = 0 then zero else mk b.1 ⟨a, h⟩) := rfl

private theorem mul_inv_cancel_raw (x : ZFRat.{u}) (hx : x ≠ zero) :
    mul x (inv x) = one := by
  induction x using ZFRat.ind with
  | h a b =>
    have ha : a ≠ 0 := by
      intro ha0
      apply hx
      rw [ha0]
      change mk 0 b = mk 0 ZFIntNZ.one
      rw [mk_eq_iff]
      simp
    let aNZ : ZFIntNZ.{u} := ⟨a, ha⟩
    have hinv : inv (mk a b) = mk b.1 aNZ := by
      rw [inv_mk]
      simp only [ha, ↓reduceDIte]
      rfl
    rw [hinv, mul_mk]
    change mk (a * b.1) (b.mul aNZ) = mk 1 ZFIntNZ.one
    rw [mk_eq_iff]
    simp only [ZFIntNZ.val_mul, ZFIntNZ.val_one]
    change (a * b.1) * 1 = (b.1 * a) * 1
    ring

private theorem inv_zero_raw : inv (zero.{u}) = zero.{u} := by
  change inv (mk 0 ZFIntNZ.one) = zero
  rw [inv_mk]
  simp

/-- Commutative field structure on `ZFRat` (Section 4.1). -/
noncomputable instance instField : Field ZFRat.{u} where
  add := ZFRat.add
  add_assoc x y z := by exact add_assoc_raw x y z
  zero := ZFRat.zero
  zero_add x := by exact zero_add_raw x
  add_zero x := by exact add_zero_raw x
  nsmul := @nsmulRec ZFRat.{u} ⟨ZFRat.zero⟩ ⟨ZFRat.add⟩
  nsmul_zero _ := by rfl
  nsmul_succ _ _ := by rfl
  add_comm x y := by exact add_comm_raw x y
  neg := ZFRat.neg
  sub := ZFRat.sub
  sub_eq_add_neg _ _ := by rfl
  zsmul := @zsmulRec ZFRat.{u} ⟨ZFRat.zero⟩ ⟨ZFRat.add⟩ ⟨ZFRat.neg⟩
    (@nsmulRec ZFRat.{u} ⟨ZFRat.zero⟩ ⟨ZFRat.add⟩)
  zsmul_zero' _ := by rfl
  zsmul_succ' _ _ := by rfl
  zsmul_neg' _ _ := by rfl
  neg_add_cancel x := by exact neg_add_cancel_raw x
  mul := ZFRat.mul
  left_distrib x y z := by exact left_distrib_raw x y z
  right_distrib x y z := by exact right_distrib_raw x y z
  zero_mul x := by exact zero_mul_raw x
  mul_zero x := by exact mul_zero_raw x
  mul_assoc x y z := by exact mul_assoc_raw x y z
  one := ZFRat.one
  one_mul x := by exact one_mul_raw x
  mul_one x := by exact mul_one_raw x
  mul_comm x y := by exact mul_comm_raw x y
  inv := ZFRat.inv
  div := ZFRat.div
  div_eq_mul_inv _ _ := by rfl
  exists_pair_ne := ⟨ZFRat.zero, ZFRat.one, fun h ↦ by
    have h' : (0 : ZFInt.{u}) * 1 = 1 * 1 := mk_eq_iff.mp h
    simp at h'⟩
  mul_inv_cancel x hx := by exact mul_inv_cancel_raw x hx
  inv_zero := by exact inv_zero_raw
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl

noncomputable instance instInhabited : Inhabited ZFRat.{u} := ⟨0⟩

/-- Computation rule for `ZFRat` addition on representatives. -/
@[simp] theorem mk_add_mk (a c : ZFInt.{u}) (b d : ZFIntNZ.{u}) :
    mk a b + mk c d = mk (a * d.1 + c * b.1) (ZFIntNZ.mul b d) := by rfl

/-- Computation rule for `ZFRat` negation on representatives. -/
@[simp] theorem neg_mk (a : ZFInt.{u}) (b : ZFIntNZ.{u}) : -mk a b = mk (-a) b := by rfl

/-- Computation rule for `ZFRat` multiplication on representatives. -/
@[simp] theorem mk_mul_mk (a c : ZFInt.{u}) (b d : ZFIntNZ.{u}) :
    mk a b * mk c d = mk (a * c) (ZFIntNZ.mul b d) := by rfl

/-! ### Bridge `ZFRat ≃ ℚ` and `ZFRat ≃+* ℚ` -/

/-- Conversion `ZFRat → ℚ`. -/
noncomputable def toRat : ZFRat.{u} → ℚ :=
  Quotient.lift (fun p ↦ (ZFInt.toInt p.1 : ℚ) / (ZFInt.toInt p.2.1 : ℚ)) fun p q h ↦ by
    change p.1 * q.2.1 = p.2.1 * q.1 at h
    have hp2 : (ZFInt.toInt p.2.1 : ℚ) ≠ 0 := by
      intro h0
      exact p.2.2 (ZFInt.toInt_injective ((Int.cast_eq_zero.mp h0).trans ZFInt.toInt_zero.symm))
    have hq2 : (ZFInt.toInt q.2.1 : ℚ) ≠ 0 := by
      intro h0
      exact q.2.2 (ZFInt.toInt_injective ((Int.cast_eq_zero.mp h0).trans ZFInt.toInt_zero.symm))
    rw [div_eq_div_iff hp2 hq2]
    have h' := congrArg (fun z ↦ (ZFInt.toInt z : ℚ)) h
    simpa only [ZFInt.toInt_mul, Int.cast_mul, mul_comm] using h'

/-- Nonzero denominator constructor for `ofRat`. -/
private noncomputable def ofRatDen (q : ℚ) : ZFIntNZ.{u} :=
  ⟨ZFInt.ofInt (q.den : ℤ), fun h ↦ by
    have h' := congrArg ZFInt.toInt h
    rw [ZFInt.toInt_ofInt, ZFInt.toInt_zero] at h'
    exact q.den_nz (Int.ofNat.inj h')⟩

/-- Conversion `ℚ → ZFRat`. -/
noncomputable def ofRat (q : ℚ) : ZFRat.{u} :=
  mk (ZFInt.ofInt q.num) (ofRatDen q)

/-- `toRat (mk a b) = (a.toInt : ℚ) / (b.1.toInt : ℚ)`. -/
@[simp] theorem toRat_mk (a : ZFInt.{u}) (b : ZFIntNZ.{u}) :
    toRat (mk a b) = (ZFInt.toInt a : ℚ) / (ZFInt.toInt b.1 : ℚ) := by rfl

/-- `toRat (ofRat q) = q`. -/
@[simp] theorem toRat_ofRat (q : ℚ) : toRat (ofRat.{u} q) = q := by
  unfold ofRat
  rw [toRat_mk]
  change (ZFInt.toInt (ZFInt.ofInt q.num) : ℚ) / (ZFInt.toInt (ZFInt.ofInt (q.den : ℤ)) : ℚ) = q
  rw [ZFInt.toInt_ofInt, ZFInt.toInt_ofInt, Int.cast_natCast, Rat.num_div_den]

/-- `ofRat (toRat x) = x`. -/
@[simp] theorem ofRat_toRat (x : ZFRat.{u}) : ofRat (toRat x) = x := by
  induction x using ZFRat.ind with
  | h a b =>
    unfold ofRat
    rw [mk_eq_iff]
    apply ZFInt.toInt_injective
    change ZFInt.toInt (ZFInt.ofInt (toRat (mk a b)).num * b.1) =
      ZFInt.toInt (ZFInt.ofInt ((toRat (mk a b)).den : ℤ) * a)
    rw [ZFInt.toInt_mul, ZFInt.toInt_mul, ZFInt.toInt_ofInt, ZFInt.toInt_ofInt]
    have hb : (ZFInt.toInt b.1 : ℚ) ≠ 0 := by
      intro h0
      exact b.2 (ZFInt.toInt_injective ((Int.cast_eq_zero.mp h0).trans ZFInt.toInt_zero.symm))
    set q : ℚ := toRat (mk a b)
    have hq : (q.num : ℚ) / (q.den : ℚ) = (ZFInt.toInt a : ℚ) / (ZFInt.toInt b.1 : ℚ) := by
      rw [Rat.num_div_den]; rfl
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hmul := (div_eq_div_iff hden hb).mp hq
    have hcast : ((q.num * ZFInt.toInt b.1 : ℤ) : ℚ) = (((q.den : ℤ) * ZFInt.toInt a : ℤ) : ℚ) := by
      push_cast
      rw [hmul, mul_comm]
    exact Int.cast_injective hcast

/-- `toRat` preserves addition. -/
theorem toRat_add (x y : ZFRat.{u}) : toRat (x + y) = toRat x + toRat y := by
  induction x using ZFRat.ind with
  | h a b =>
    induction y using ZFRat.ind with
    | h c d =>
      have hb : (ZFInt.toInt b.1 : ℚ) ≠ 0 := by
        intro h0
        exact b.2 (ZFInt.toInt_injective ((Int.cast_eq_zero.mp h0).trans ZFInt.toInt_zero.symm))
      have hd : (ZFInt.toInt d.1 : ℚ) ≠ 0 := by
        intro h0
        exact d.2 (ZFInt.toInt_injective ((Int.cast_eq_zero.mp h0).trans ZFInt.toInt_zero.symm))
      rw [mk_add_mk, toRat_mk, toRat_mk, toRat_mk, ZFInt.toInt_add, ZFInt.toInt_mul,
        ZFInt.toInt_mul]
      change (((ZFInt.toInt a * ZFInt.toInt d.1 + ZFInt.toInt c * ZFInt.toInt b.1 : ℤ) : ℚ)) /
        (ZFInt.toInt (b.1 * d.1) : ℚ) = _
      rw [ZFInt.toInt_mul]
      push_cast
      rw [div_add_div _ _ hb hd]
      ring

/-- `toRat` preserves multiplication. -/
theorem toRat_mul (x y : ZFRat.{u}) : toRat (x * y) = toRat x * toRat y := by
  induction x using ZFRat.ind with
  | h a b =>
    induction y using ZFRat.ind with
    | h c d =>
      rw [mk_mul_mk, toRat_mk, toRat_mk, toRat_mk, ZFInt.toInt_mul]
      change ((ZFInt.toInt a * ZFInt.toInt c : ℤ) : ℚ) / (ZFInt.toInt (b.1 * d.1) : ℚ) = _
      rw [ZFInt.toInt_mul]
      push_cast
      ring

end ZFRat

/-- Canonical bridge `ZFRat ≃ ℚ`. -/
noncomputable def zfRatEquivRat : ZFRat.{u} ≃ ℚ where
  toFun := ZFRat.toRat
  invFun := ZFRat.ofRat
  left_inv := ZFRat.ofRat_toRat
  right_inv := ZFRat.toRat_ofRat

/-- Ring isomorphism `ZFRat ≃+* ℚ`. -/
noncomputable def zfRatRingEquivRat : ZFRat.{u} ≃+* ℚ where
  toEquiv := zfRatEquivRat
  map_mul' := ZFRat.toRat_mul
  map_add' := ZFRat.toRat_add

end Papers.arxiv_2604_24195

end
