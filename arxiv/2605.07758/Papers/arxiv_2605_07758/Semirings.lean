module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Ferreira, Kevin Batz, Alexandra
   Silva, "SMT-Based Active Learning of Weighted Automata", arXiv:2605.07758,
   https://arxiv.org/abs/2605.07758. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod

/-!
# Semirings for SMT-Based Active Learning of Weighted Automata

This module defines the four concrete semirings studied in Section 2 of Ferreira, Batz, and Silva,
"SMT-Based Active Learning of Weighted Automata" (`arXiv:2605.07758`):

1. The Boolean semiring `BoolSemiring` (`⟨{0, 1}, ∨, ∧, 0, 1⟩`).
2. The Tropical semiring `TropicalSemiring := MinTropical ℕ∞` (`⟨ℕ ∪ {∞}, min, +, ∞, 0⟩`),
   reusing Mathlib's canonical `MinTropical` and `ℕ∞` (`ENat`) carriers.
3. The family of `b`-bounded Tropical semirings `BoundedTropical b`
   (`⟨{0, ..., b} ∪ {∞}, min, +_b, ∞, 0⟩`).
4. The Bottleneck semiring `BottleneckSemiring` (`⟨ℕ ∪ {-∞, ∞}, max, min, -∞, ∞⟩`).

We also supply `Primcodable` encodings and primitive-recursiveness of the semiring operations
needed for Section 4–5 decidability proofs under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_07758

/-! ### 1. The Boolean Semiring `𝔹` -/

/-- The Boolean semiring `𝔹 = ⟨{0, 1}, ∨, ∧, 0, 1⟩` (Section 2, item 1). -/
@[ext]
structure BoolSemiring where
  /-- Underlying Boolean truth value (`false` is `0`, `true` is `1`). -/
  val : Bool
  deriving DecidableEq, Repr

namespace BoolSemiring

/-- Equivalence between `BoolSemiring` and `Bool`. -/
@[expose] def toBoolEquiv : BoolSemiring ≃ Bool where
  toFun b := b.val
  invFun b := ⟨b⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype BoolSemiring :=
  Fintype.ofEquiv Bool toBoolEquiv.symm

instance : Zero BoolSemiring := ⟨⟨false⟩⟩
instance : One BoolSemiring := ⟨⟨true⟩⟩
instance : Add BoolSemiring := ⟨fun x y ↦ ⟨x.val || y.val⟩⟩
instance : Mul BoolSemiring := ⟨fun x y ↦ ⟨x.val && y.val⟩⟩

@[simp] theorem val_zero : (0 : BoolSemiring).val = false := rfl
@[simp] theorem val_one : (1 : BoolSemiring).val = true := rfl
@[simp] theorem val_add (x y : BoolSemiring) : (x + y).val = (x.val || y.val) := rfl
@[simp] theorem val_mul (x y : BoolSemiring) : (x * y).val = (x.val && y.val) := rfl

instance : CommSemiring BoolSemiring where
  add_assoc a b c := by ext; simp [Bool.or_assoc]
  zero_add a := by ext; simp
  add_zero a := by ext; simp
  nsmul := nsmulRec
  add_comm a b := by ext; simp [Bool.or_comm]
  left_distrib a b c := by
    ext; simp only [val_mul, val_add]; cases a.val <;> cases b.val <;> cases c.val <;> rfl
  right_distrib a b c := by
    ext; simp only [val_mul, val_add]; cases a.val <;> cases b.val <;> cases c.val <;> rfl
  zero_mul a := by ext; simp
  mul_zero a := by ext; simp
  mul_assoc a b c := by ext; simp [Bool.and_assoc]
  one_mul a := by ext; simp
  mul_one a := by ext; simp
  mul_comm a b := by ext; simp [Bool.and_comm]

instance : Nontrivial BoolSemiring :=
  ⟨⟨0, 1, by decide⟩⟩

instance : Primcodable BoolSemiring :=
  Primcodable.ofEquiv Bool toBoolEquiv

/-- Addition in `BoolSemiring` is primitive recursive. -/
theorem primrec₂_add : Primrec₂ ((· + ·) : BoolSemiring → BoolSemiring → BoolSemiring) :=
  Primrec.dom_finite _

/-- Multiplication in `BoolSemiring` is primitive recursive. -/
theorem primrec₂_mul : Primrec₂ ((· * ·) : BoolSemiring → BoolSemiring → BoolSemiring) :=
  Primrec.dom_finite _

/-- Finite sum in `BoolSemiring` equals `1` iff some summand equals `1`. -/
theorem finset_sum_eq_one_iff {ι : Type*} (s : Finset ι) (f : ι → BoolSemiring) :
    (∑ i ∈ s, f i) = 1 ↔ ∃ i ∈ s, f i = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    constructor
    · intro h
      have hv : (f a).val = true ∨ (∑ i ∈ s, f i).val = true := by
        simpa [Bool.or_eq_true] using congrArg BoolSemiring.val h
      rcases hv with hfa | hsum
      · exact ⟨a, Finset.mem_insert_self a s, by ext; exact hfa⟩
      · obtain ⟨i, hi, hfi⟩ := ih.mp (by ext; exact hsum)
        exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩
    · rintro ⟨i, hi, hfi⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · ext; simp [hfi]
      · have hs : (∑ j ∈ s, f j) = 1 := ih.mpr ⟨i, his, hfi⟩
        ext; simp [hs]

/-- Product in `BoolSemiring` equals `1` iff both factors equal `1`. -/
theorem mul_eq_one_iff (x y : BoolSemiring) : x * y = 1 ↔ x = 1 ∧ y = 1 := by
  constructor
  · intro h
    have hv := congrArg BoolSemiring.val h
    simp only [val_mul, val_one, Bool.and_eq_true] at hv
    exact ⟨by ext; exact hv.1, by ext; exact hv.2⟩
  · rintro ⟨rfl, rfl⟩; rfl

end BoolSemiring

private theorem primrec₂_of_equiv_conj {α β : Type} [Primcodable β] (e : α ≃ β)
    {op : α → α → α} {f : β × β → β} (hf : Primrec f)
    (heq : ∀ x y, e.symm (f (e x, e y)) = op x y) :
    @Primrec₂ α α α (Primcodable.ofEquiv β e) (Primcodable.ofEquiv β e)
      (Primcodable.ofEquiv β e) op := by
  let _ : Primcodable α := Primcodable.ofEquiv β e
  have hcomp : Primrec fun p : α × α ↦ e.symm (f (e p.1, e p.2)) :=
    (Primrec.of_equiv_symm (e := e)).comp
      (hf.comp (Primrec.pair
        ((Primrec.of_equiv (e := e)).comp Primrec.fst)
        ((Primrec.of_equiv (e := e)).comp Primrec.snd)))
  exact hcomp.of_eq fun ⟨x, y⟩ ↦ heq x y

/-! ### 2. The Tropical Semiring `𝕋` -/

/-- The Tropical semiring `𝕋 = ⟨ℕ ∪ {∞}, min, +, ∞, 0⟩` (Section 2, item 2), represented by
Mathlib's canonical `MinTropical ℕ∞`. -/
abbrev TropicalSemiring : Type := MinTropical ℕ∞

namespace TropicalSemiring

/-- Embed a finite natural number into `TropicalSemiring`. -/
@[expose] def ofNat (n : ℕ) : TropicalSemiring := MinTropical.trop (n : ℕ∞)

/-- The additive identity `∞` of `TropicalSemiring`. -/
@[expose] def infty : TropicalSemiring := (0 : TropicalSemiring)

@[simp] theorem ofNat_zero : ofNat 0 = 1 := rfl
@[simp] theorem infty_eq_zero : infty = 0 := rfl

@[simp] theorem ofNat_add_ofNat (m n : ℕ) :
    ofNat m + ofNat n = ofNat (min m n) := by
  simp only [ofNat, ← MinTropical.trop_min]
  exact congrArg MinTropical.trop (WithTop.coe_min m n).symm

@[simp] theorem ofNat_mul_ofNat (m n : ℕ) :
    ofNat m * ofNat n = ofNat (m + n) := by
  simp only [ofNat, ← MinTropical.trop_add, Nat.cast_add]

/-- Equivalence between `TropicalSemiring` and `Option ℕ`, sending `∞` to `none` and `n` to
`some n`. -/
@[expose] def toOptionEquiv : TropicalSemiring ≃ Option ℕ where
  toFun x := x.untrop
  invFun o := MinTropical.trop o
  left_inv _ := rfl
  right_inv _ := rfl

/-- Primitive-recursive encoding of `TropicalSemiring` via `Option ℕ`. Defined as an explicit
`def` rather than a global instance to avoid orphan instances on Mathlib types. -/
@[expose, instance_reducible] def primcodable : Primcodable TropicalSemiring :=
  Primcodable.ofEquiv (Option ℕ) toOptionEquiv

/-- Addition (`min`) in `TropicalSemiring` is primitive recursive under `primcodable`. -/
theorem primrec₂_add :
    @Primrec₂ TropicalSemiring TropicalSemiring TropicalSemiring
      primcodable primcodable primcodable (· + ·) := by
  let f : Option ℕ × Option ℕ → Option ℕ := fun p ↦
    Option.casesOn p.1 p.2 fun m ↦ Option.casesOn p.2 (some m) fun n ↦ some (min m n)
  have hf_inner : Primrec (β := Option ℕ) fun q : (Option ℕ × Option ℕ) × ℕ ↦
      Option.casesOn q.1.2 (some q.2) fun n ↦ some (min q.2 n) :=
    Primrec.option_casesOn (Primrec.snd.comp Primrec.fst)
      (Primrec.option_some.comp Primrec.snd)
      (Primrec.to₂ <| Primrec.option_some.comp
        (Primrec.nat_min.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have hf : Primrec f :=
    Primrec.option_casesOn Primrec.fst Primrec.snd hf_inner.to₂
  refine primrec₂_of_equiv_conj toOptionEquiv hf fun x y ↦ ?_
  dsimp only [f]
  cases hx : x.untrop with
  | top =>
    have hx0 : x = 0 := MinTropical.untrop_injective hx
    subst hx0
    rw [zero_add]
    exact MinTropical.trop_untrop y
  | coe m =>
    have hxm : x = ofNat m := MinTropical.untrop_injective hx
    subst hxm
    cases hy : y.untrop with
    | top =>
      have hy0 : y = 0 := MinTropical.untrop_injective hy
      subst hy0
      rw [add_zero]
      rfl
    | coe n =>
      have hyn : y = ofNat n := MinTropical.untrop_injective hy
      subst hyn
      rw [ofNat_add_ofNat]
      rfl

/-- Multiplication (`+` on `ℕ∞`) in `TropicalSemiring` is primitive recursive under
`primcodable`. -/
theorem primrec₂_mul :
    @Primrec₂ TropicalSemiring TropicalSemiring TropicalSemiring
      primcodable primcodable primcodable (· * ·) := by
  let f : Option ℕ × Option ℕ → Option ℕ := fun p ↦
    Option.casesOn p.1 none fun m ↦ Option.casesOn p.2 none fun n ↦ some (m + n)
  have hf_inner : Primrec (β := Option ℕ) fun q : (Option ℕ × Option ℕ) × ℕ ↦
      Option.casesOn q.1.2 none fun n ↦ some (q.2 + n) :=
    Primrec.option_casesOn (Primrec.snd.comp Primrec.fst)
      (Primrec.const none)
      (Primrec.to₂ <| Primrec.option_some.comp
        (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have hf : Primrec f :=
    Primrec.option_casesOn Primrec.fst (Primrec.const none) hf_inner.to₂
  refine primrec₂_of_equiv_conj toOptionEquiv hf fun x y ↦ ?_
  dsimp only [f]
  cases hx : x.untrop with
  | top =>
    have hx0 : x = 0 := MinTropical.untrop_injective hx
    subst hx0
    rw [zero_mul]
    rfl
  | coe m =>
    have hxm : x = ofNat m := MinTropical.untrop_injective hx
    subst hxm
    cases hy : y.untrop with
    | top =>
      have hy0 : y = 0 := MinTropical.untrop_injective hy
      subst hy0
      rw [mul_zero]
      rfl
    | coe n =>
      have hyn : y = ofNat n := MinTropical.untrop_injective hy
      subst hyn
      rw [ofNat_mul_ofNat]
      rfl

end TropicalSemiring

/-! ### 3. The Bounded Tropical Semirings `𝕋_b` -/

/-- The `b`-bounded Tropical semiring `𝕋_b = ⟨{0, ..., b} ∪ {∞}, min, +_b, ∞, 0⟩`
(Section 2, item 3), encoded via `Fin (b + 2)` where `0, ..., b` represent finite weights and
`b + 1` represents `∞`. -/
@[ext]
structure BoundedTropical (b : ℕ) where
  /-- Value in `{0, ..., b, b + 1}`, where `b + 1` represents `∞`. -/
  val : Fin (b + 2)
  deriving DecidableEq, Repr

namespace BoundedTropical

/-- The additive identity `∞` of `BoundedTropical b`. -/
@[expose] def infty (b : ℕ) : BoundedTropical b := ⟨⟨b + 1, Nat.lt_succ_self (b + 1)⟩⟩

/-- Embed a finite weight `k ≤ b` into `BoundedTropical b`. -/
@[expose] def finite {b : ℕ} (k : Fin (b + 1)) : BoundedTropical b := ⟨k.castSucc⟩

/-- Equivalence between `BoundedTropical b` and `Fin (b + 2)`. -/
@[expose] def toFinEquiv (b : ℕ) : BoundedTropical b ≃ Fin (b + 2) where
  toFun x := x.val
  invFun k := ⟨k⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (b : ℕ) : Fintype (BoundedTropical b) :=
  Fintype.ofEquiv (Fin (b + 2)) (toFinEquiv b).symm

instance (b : ℕ) : Zero (BoundedTropical b) := ⟨infty b⟩
instance (b : ℕ) : One (BoundedTropical b) := ⟨⟨⟨0, Nat.zero_lt_succ (b + 1)⟩⟩⟩

instance (b : ℕ) : Add (BoundedTropical b) :=
  ⟨fun x y ↦ ⟨⟨min x.val.val y.val.val, by omega⟩⟩⟩

instance (b : ℕ) : Mul (BoundedTropical b) :=
  ⟨fun x y ↦ ⟨⟨min (x.val.val + y.val.val) (b + 1), by omega⟩⟩⟩

@[simp] theorem val_zero (b : ℕ) : (0 : BoundedTropical b).val.val = b + 1 := rfl
@[simp] theorem val_one (b : ℕ) : (1 : BoundedTropical b).val.val = 0 := rfl
@[simp] theorem val_infty (b : ℕ) : (infty b).val.val = b + 1 := rfl
@[simp] theorem val_finite {b : ℕ} (k : Fin (b + 1)) : (finite k).val.val = k.val := rfl

@[simp] theorem val_add {b : ℕ} (x y : BoundedTropical b) :
    (x + y).val.val = min x.val.val y.val.val := rfl

@[simp] theorem val_mul {b : ℕ} (x y : BoundedTropical b) :
    (x * y).val.val = min (x.val.val + y.val.val) (b + 1) := rfl

instance (b : ℕ) : CommSemiring (BoundedTropical b) where
  add_assoc x y z := by apply BoundedTropical.ext; apply Fin.ext; simp only [val_add]; omega
  zero_add x := by
    apply BoundedTropical.ext; apply Fin.ext; simp only [val_add, val_zero]; omega
  add_zero x := by
    apply BoundedTropical.ext; apply Fin.ext; simp only [val_add, val_zero]; omega
  nsmul := nsmulRec
  add_comm x y := by apply BoundedTropical.ext; apply Fin.ext; simp only [val_add]; omega
  left_distrib x y z := by
    apply BoundedTropical.ext; apply Fin.ext; simp only [val_mul, val_add]; omega
  right_distrib x y z := by
    apply BoundedTropical.ext; apply Fin.ext; simp only [val_mul, val_add]; omega
  zero_mul x := by
    apply BoundedTropical.ext; apply Fin.ext; simp only [val_mul, val_zero]; omega
  mul_zero x := by
    apply BoundedTropical.ext; apply Fin.ext; simp only [val_mul, val_zero]; omega
  mul_assoc x y z := by
    apply BoundedTropical.ext; apply Fin.ext; simp only [val_mul]; omega
  one_mul x := by
    apply BoundedTropical.ext; apply Fin.ext; simp only [val_mul, val_one]; omega
  mul_one x := by
    apply BoundedTropical.ext; apply Fin.ext; simp only [val_mul, val_one]; omega
  mul_comm x y := by
    apply BoundedTropical.ext; apply Fin.ext; simp only [val_mul]; omega

instance (b : ℕ) : Nontrivial (BoundedTropical b) :=
  ⟨⟨0, 1, by intro h; have := congrArg (fun x : BoundedTropical b ↦ x.val.val) h; simp at this⟩⟩

/-- Truncation of finite weights when `k₁ + k₂ ≤ b`. -/
theorem finite_mul_finite_of_le {b : ℕ} (k₁ k₂ : Fin (b + 1)) (h : k₁.val + k₂.val ≤ b) :
    finite k₁ * finite k₂ = finite ⟨k₁.val + k₂.val, Nat.lt_succ_of_le h⟩ := by
  apply BoundedTropical.ext; apply Fin.ext; simp only [val_mul, val_finite]; omega

/-- Overflow to `∞` when `k₁ + k₂ > b`. -/
theorem finite_mul_finite_of_gt {b : ℕ} (k₁ k₂ : Fin (b + 1)) (h : b < k₁.val + k₂.val) :
    finite k₁ * finite k₂ = infty b := by
  apply BoundedTropical.ext; apply Fin.ext; simp only [val_mul, val_finite, val_infty]; omega

private def ofTropicalFun (b : ℕ) (x : TropicalSemiring) : BoundedTropical b :=
  match x.untrop with
  | ⊤ => infty b
  | (n : ℕ) => ⟨⟨min n (b + 1), by omega⟩⟩

private theorem ofTropicalFun_val_zero (b : ℕ) : (ofTropicalFun b 0).val.val = b + 1 := rfl

private theorem ofTropicalFun_val_ofNat (b n : ℕ) :
    (ofTropicalFun b (TropicalSemiring.ofNat n)).val.val = min n (b + 1) := rfl

/-- Canonical surjective semiring homomorphism from `TropicalSemiring` to `BoundedTropical b`,
truncating weights strictly exceeding `b` to `∞`. -/
def ofTropical (b : ℕ) : TropicalSemiring →+* BoundedTropical b where
  toFun := ofTropicalFun b
  map_zero' := rfl
  map_one' := by
    apply BoundedTropical.ext; apply Fin.ext
    change min 0 (b + 1) = 0
    omega
  map_add' x y := by
    apply BoundedTropical.ext; apply Fin.ext
    cases hx : x.untrop with
    | top =>
      have hx0 : x = 0 := MinTropical.untrop_injective hx
      subst hx0
      cases hy : y.untrop with
      | top =>
        have hy0 : y = 0 := MinTropical.untrop_injective hy
        subst hy0
        simp [ofTropicalFun_val_zero]
      | coe n =>
        have hyn : y = TropicalSemiring.ofNat n := MinTropical.untrop_injective hy
        subst hyn
        simp only [zero_add, val_add, ofTropicalFun_val_zero, ofTropicalFun_val_ofNat]
        omega
    | coe m =>
      have hxm : x = TropicalSemiring.ofNat m := MinTropical.untrop_injective hx
      subst hxm
      cases hy : y.untrop with
      | top =>
        have hy0 : y = 0 := MinTropical.untrop_injective hy
        subst hy0
        simp only [add_zero, val_add, ofTropicalFun_val_zero, ofTropicalFun_val_ofNat]
        omega
      | coe n =>
        have hyn : y = TropicalSemiring.ofNat n := MinTropical.untrop_injective hy
        subst hyn
        simp only [TropicalSemiring.ofNat_add_ofNat, val_add, ofTropicalFun_val_ofNat]
        omega
  map_mul' x y := by
    apply BoundedTropical.ext; apply Fin.ext
    cases hx : x.untrop with
    | top =>
      have hx0 : x = 0 := MinTropical.untrop_injective hx
      subst hx0
      cases hy : y.untrop with
      | top =>
        have hy0 : y = 0 := MinTropical.untrop_injective hy
        subst hy0
        simp [ofTropicalFun_val_zero]
      | coe n =>
        have hyn : y = TropicalSemiring.ofNat n := MinTropical.untrop_injective hy
        subst hyn
        simp only [zero_mul, val_mul, ofTropicalFun_val_zero, ofTropicalFun_val_ofNat]
        omega
    | coe m =>
      have hxm : x = TropicalSemiring.ofNat m := MinTropical.untrop_injective hx
      subst hxm
      cases hy : y.untrop with
      | top =>
        have hy0 : y = 0 := MinTropical.untrop_injective hy
        subst hy0
        simp only [mul_zero, val_mul, ofTropicalFun_val_zero, ofTropicalFun_val_ofNat]
        omega
      | coe n =>
        have hyn : y = TropicalSemiring.ofNat n := MinTropical.untrop_injective hy
        subst hyn
        simp only [TropicalSemiring.ofNat_mul_ofNat, val_mul, ofTropicalFun_val_ofNat]
        omega

/-- `ofTropical b` is surjective onto `BoundedTropical b`. -/
theorem ofTropical_surjective (b : ℕ) : Function.Surjective (ofTropical b) := by
  intro y
  refine ⟨TropicalSemiring.ofNat y.val.val, ?_⟩
  apply BoundedTropical.ext; apply Fin.ext
  change (ofTropicalFun b (TropicalSemiring.ofNat y.val.val)).val.val = y.val.val
  rw [ofTropicalFun_val_ofNat]
  omega

instance (b : ℕ) : Primcodable (BoundedTropical b) :=
  Primcodable.ofEquiv (Fin (b + 2)) (toFinEquiv b)

/-- Addition in `BoundedTropical b` is primitive recursive. -/
theorem primrec₂_add (b : ℕ) :
    Primrec₂ ((· + ·) : BoundedTropical b → BoundedTropical b → BoundedTropical b) :=
  Primrec.dom_finite _

/-- Multiplication in `BoundedTropical b` is primitive recursive. -/
theorem primrec₂_mul (b : ℕ) :
    Primrec₂ ((· * ·) : BoundedTropical b → BoundedTropical b → BoundedTropical b) :=
  Primrec.dom_finite _

end BoundedTropical

/-! ### 4. The Bottleneck Semiring `𝔹ot` -/

/-- The Bottleneck semiring `𝔹ot = ⟨ℕ ∪ {-∞, ∞}, max, min, -∞, ∞⟩` (Section 2, item 4). -/
inductive BottleneckSemiring where
  /-- The bottom element `-∞` (additive identity `0`). -/
  | negInfty
  /-- A finite natural number `n ∈ ℕ`. -/
  | nat (n : ℕ)
  /-- The top element `+∞` (multiplicative identity `1`). -/
  | posInfty
  deriving DecidableEq, Repr

namespace BottleneckSemiring

/-- Equivalence between `BottleneckSemiring` and `WithTop (WithBot ℕ)`. -/
@[expose] def toWithTopWithBot : BottleneckSemiring ≃ WithTop (WithBot ℕ) where
  toFun
    | negInfty => ((⊥ : WithBot ℕ) : WithTop (WithBot ℕ))
    | nat n => (((n : ℕ) : WithBot ℕ) : WithTop (WithBot ℕ))
    | posInfty => ⊤
  invFun
    | ⊤ => posInfty
    | (x : WithBot ℕ) =>
      match x with
      | ⊥ => negInfty
      | (n : ℕ) => nat n
  left_inv x := by cases x <;> rfl
  right_inv x := by
    cases x with
    | top => rfl
    | coe y => cases y <;> rfl

/-- Standard total order `-∞ < 0 < 1 < ... < +∞` on `BottleneckSemiring`. -/
instance : LinearOrder BottleneckSemiring :=
  LinearOrder.lift' toWithTopWithBot toWithTopWithBot.injective

/-- Computable `max` on `BottleneckSemiring` matching the linear order. -/
@[expose] def bmax : BottleneckSemiring → BottleneckSemiring → BottleneckSemiring
  | posInfty, _ => posInfty
  | _, posInfty => posInfty
  | negInfty, y => y
  | x, negInfty => x
  | nat m, nat n => nat (max m n)

/-- Computable `min` on `BottleneckSemiring` matching the linear order. -/
@[expose] def bmin : BottleneckSemiring → BottleneckSemiring → BottleneckSemiring
  | negInfty, _ => negInfty
  | _, negInfty => negInfty
  | posInfty, y => y
  | x, posInfty => x
  | nat m, nat n => nat (min m n)

theorem negInfty_le (x : BottleneckSemiring) : negInfty ≤ x := by
  cases x <;> change toWithTopWithBot _ ≤ toWithTopWithBot _ <;> simp [toWithTopWithBot]

theorem le_posInfty (x : BottleneckSemiring) : x ≤ posInfty := by
  cases x <;> change toWithTopWithBot _ ≤ toWithTopWithBot _ <;> simp [toWithTopWithBot]

theorem nat_le_nat_iff (m n : ℕ) : nat m ≤ nat n ↔ m ≤ n := by
  change (WithTop.some (WithBot.some m)) ≤ (WithTop.some (WithBot.some n)) ↔ m ≤ n
  exact ⟨fun h ↦ WithBot.coe_le_coe.mp (WithTop.coe_le_coe.mp h),
    fun h ↦ WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mpr h)⟩

@[simp] theorem bmax_eq_max (x y : BottleneckSemiring) : bmax x y = max x y := by
  cases x with
  | negInfty =>
    cases y <;> simp [bmax, max_eq_right (negInfty_le _)]
  | posInfty =>
    cases y <;> simp [bmax, max_eq_left (le_posInfty _)]
  | nat m =>
    cases y with
    | negInfty => exact (max_eq_left (negInfty_le (nat m))).symm
    | posInfty => exact (max_eq_right (le_posInfty (nat m))).symm
    | nat n =>
      rw [bmax, max_def (nat m)]
      simp only [nat_le_nat_iff]
      split_ifs with h
      · exact congrArg nat (max_eq_right h)
      · exact congrArg nat (max_eq_left (Nat.le_of_not_ge h))

@[simp] theorem bmin_eq_min (x y : BottleneckSemiring) : bmin x y = min x y := by
  cases x with
  | negInfty =>
    cases y <;> simp [bmin, min_eq_left (negInfty_le _)]
  | posInfty =>
    cases y <;> simp [bmin, min_eq_right (le_posInfty _)]
  | nat m =>
    cases y with
    | negInfty => exact (min_eq_right (negInfty_le (nat m))).symm
    | posInfty => exact (min_eq_left (le_posInfty (nat m))).symm
    | nat n =>
      rw [bmin, min_def (nat m)]
      simp only [nat_le_nat_iff]
      split_ifs with h
      · exact congrArg nat (min_eq_left h)
      · exact congrArg nat (min_eq_right (Nat.le_of_not_ge h))

instance : Zero BottleneckSemiring := ⟨negInfty⟩
instance : One BottleneckSemiring := ⟨posInfty⟩
instance : Add BottleneckSemiring := ⟨bmax⟩
instance : Mul BottleneckSemiring := ⟨bmin⟩

@[simp] theorem zero_eq_negInfty : (0 : BottleneckSemiring) = negInfty := rfl
@[simp] theorem one_eq_posInfty : (1 : BottleneckSemiring) = posInfty := rfl
@[simp] theorem add_eq_max (x y : BottleneckSemiring) : x + y = max x y := bmax_eq_max x y
@[simp] theorem mul_eq_min (x y : BottleneckSemiring) : x * y = min x y := bmin_eq_min x y

instance : CommSemiring BottleneckSemiring where
  add_assoc x y z := by simp [max_assoc]
  zero_add x := by simp [max_eq_right (negInfty_le x)]
  add_zero x := by simp [max_eq_left (negInfty_le x)]
  nsmul := nsmulRec
  add_comm x y := by simp [max_comm]
  left_distrib x y z := by simp [min_max_distrib_left]
  right_distrib x y z := by simp [min_max_distrib_right]
  zero_mul x := by simp [min_eq_left (negInfty_le x)]
  mul_zero x := by simp [min_eq_right (negInfty_le x)]
  mul_assoc x y z := by simp [min_assoc]
  one_mul x := by simp [min_eq_right (le_posInfty x)]
  mul_one x := by simp [min_eq_left (le_posInfty x)]
  mul_comm x y := by simp [min_comm]

instance : Nontrivial BottleneckSemiring :=
  ⟨⟨0, 1, by decide⟩⟩

/-- Equivalence between `BottleneckSemiring` and `Option (Option ℕ)` for primitive-recursive
encoding (`none ↔ -∞`, `some none ↔ +∞`, `some (some n) ↔ n`). -/
@[expose] def toOptionEquiv : BottleneckSemiring ≃ Option (Option ℕ) where
  toFun
    | negInfty => none
    | posInfty => some none
    | nat n => some (some n)
  invFun
    | none => negInfty
    | some none => posInfty
    | some (some n) => nat n
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | (_ | n) <;> rfl

instance : Primcodable BottleneckSemiring :=
  Primcodable.ofEquiv (Option (Option ℕ)) toOptionEquiv

/-- Addition (`max`) in `BottleneckSemiring` is primitive recursive. -/
theorem primrec₂_add :
    Primrec₂ ((· + ·) : BottleneckSemiring → BottleneckSemiring → BottleneckSemiring) := by
  let f : Option (Option ℕ) × Option (Option ℕ) → Option (Option ℕ) := fun p ↦
    Option.casesOn p.1 p.2 fun x₁ ↦
      Option.casesOn p.2 (some x₁) fun x₂ ↦
        Option.casesOn x₁ (some none) fun m ↦
          Option.casesOn x₂ (some none) fun n ↦ some (some (max m n))
  have hinner_m : Primrec (β := Option (Option ℕ)) fun q : (Option ℕ × Option ℕ) × ℕ ↦
      Option.casesOn q.1.2 (some none) fun n ↦ some (some (max q.2 n)) :=
    Primrec.option_casesOn (Primrec.snd.comp Primrec.fst) (Primrec.const (some none))
      (Primrec.to₂ <| Primrec.option_some.comp (Primrec.option_some.comp
        (Primrec.nat_max.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)))
  have hinner : Primrec (β := Option (Option ℕ)) fun q : Option ℕ × Option ℕ ↦
      Option.casesOn q.1 (some none) fun m ↦
        Option.casesOn q.2 (some none) fun n ↦ some (some (max m n)) :=
    Primrec.option_casesOn Primrec.fst (Primrec.const (some none)) hinner_m.to₂
  have houter : Primrec (β := Option (Option ℕ))
      fun q : (Option (Option ℕ) × Option (Option ℕ)) × Option ℕ ↦
      Option.casesOn q.1.2 (some q.2) fun x₂ ↦
        Option.casesOn q.2 (some none) fun m ↦
          Option.casesOn x₂ (some none) fun n ↦ some (some (max m n)) :=
    Primrec.option_casesOn (Primrec.snd.comp Primrec.fst)
      (Primrec.option_some.comp Primrec.snd)
      (Primrec.to₂ <| hinner.to₂.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hf : Primrec f :=
    Primrec.option_casesOn Primrec.fst Primrec.snd houter.to₂
  refine primrec₂_of_equiv_conj toOptionEquiv hf fun x y ↦ ?_
  cases x <;> cases y <;> rfl

/-- Multiplication (`min`) in `BottleneckSemiring` is primitive recursive. -/
theorem primrec₂_mul :
    Primrec₂ ((· * ·) : BottleneckSemiring → BottleneckSemiring → BottleneckSemiring) := by
  let f : Option (Option ℕ) × Option (Option ℕ) → Option (Option ℕ) := fun p ↦
    Option.casesOn p.1 none fun x₁ ↦
      Option.casesOn p.2 none fun x₂ ↦
        Option.casesOn x₁ (some x₂) fun m ↦
          Option.casesOn x₂ (some (some m)) fun n ↦ some (some (min m n))
  have hinner_m : Primrec (β := Option (Option ℕ)) fun q : (Option ℕ × Option ℕ) × ℕ ↦
      Option.casesOn q.1.2 (some (some q.2)) fun n ↦ some (some (min q.2 n)) :=
    Primrec.option_casesOn (Primrec.snd.comp Primrec.fst)
      (Primrec.option_some.comp (Primrec.option_some.comp Primrec.snd))
      (Primrec.to₂ <| Primrec.option_some.comp (Primrec.option_some.comp
        (Primrec.nat_min.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)))
  have hinner : Primrec (β := Option (Option ℕ)) fun q : Option ℕ × Option ℕ ↦
      Option.casesOn q.1 (some q.2) fun m ↦
        Option.casesOn q.2 (some (some m)) fun n ↦ some (some (min m n)) :=
    Primrec.option_casesOn Primrec.fst (Primrec.option_some.comp Primrec.snd) hinner_m.to₂
  have houter : Primrec (β := Option (Option ℕ))
      fun q : (Option (Option ℕ) × Option (Option ℕ)) × Option ℕ ↦
      Option.casesOn q.1.2 none fun x₂ ↦
        Option.casesOn q.2 (some x₂) fun m ↦
          Option.casesOn x₂ (some (some m)) fun n ↦ some (some (min m n)) :=
    Primrec.option_casesOn (Primrec.snd.comp Primrec.fst) (Primrec.const none)
      (Primrec.to₂ <| hinner.to₂.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hf : Primrec f :=
    Primrec.option_casesOn Primrec.fst (Primrec.const none) houter.to₂
  refine primrec₂_of_equiv_conj toOptionEquiv hf fun x y ↦ ?_
  cases x <;> cases y <;> rfl

/-- Clamping homomorphism on `BottleneckSemiring`, sending every finite `n` to `min n M` while
fixing `-∞` and `+∞`. Because `clampHom M` is order-preserving and fixes both bounds, it is a
semiring endomorphism fixing every finite constant `≤ M`. -/
def clampHom (M : ℕ) : BottleneckSemiring →+* BottleneckSemiring where
  toFun
    | negInfty => negInfty
    | nat n => nat (min n M)
    | posInfty => posInfty
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by
    cases x <;> cases y <;> simp only [add_eq_max, ← bmax_eq_max, bmax]
    congr 1; omega
  map_mul' x y := by
    cases x <;> cases y <;> simp only [mul_eq_min, ← bmin_eq_min, bmin]
    congr 1; omega

@[simp] theorem clampHom_negInfty (M : ℕ) : clampHom M negInfty = negInfty := by rfl
@[simp] theorem clampHom_posInfty (M : ℕ) : clampHom M posInfty = posInfty := by rfl
@[simp] theorem clampHom_nat (M n : ℕ) : clampHom M (nat n) = nat (min n M) := by rfl

theorem clampHom_nat_of_le {M n : ℕ} (h : n ≤ M) : clampHom M (nat n) = nat n := by
  simp [Nat.min_eq_left h]

end BottleneckSemiring

end Papers.arxiv_2605_07758
