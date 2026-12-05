module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Magnot, "A Lorentzian
   SU(3)-covariant noncommutative KP hierarchy and hypercomplex gauge fields", arXiv:2601.17105
   (v1), https://arxiv.org/abs/2601.17105. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.RingTheory.Derivation.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Formal Pseudodifferential Operators over Noncommutative Differential Algebras

This module formalizes the algebra $\Psi(A, D)$ of formal pseudodifferential operators in an
abstract derivation $D$ with coefficients in a (possibly noncommutative) associative ring $A$.

## Main declarations

- `RingDerivation`: additive ring derivations $D : A \to+ A$ satisfying the Leibniz rule
  $D(ab) = D(a)b + aD(b)$, together with `Derivation.toRingDerivation`, iterated Leibniz formulas,
  and commutator brackets.
- `gbinom`: generalized integer-top binomial coefficients $\binom{m}{j}$ ($m \in \mathbb{Z}$,
  $j \in \mathbb{N}$), Pascal's identity, upper-negation reflection, and Chu--Vandermonde.
- `PseudoDiffOp`: formal Laurent series $\sum_{k \in \mathbb{Z}} a_k D^k$ with coefficients
  vanishing for $k \gg 0$, equipped with `AddCommGroup`, `Module`, `Ring`, and `Algebra`
  instances, projections `posPart` ($(\cdot)_+$), `negPart` ($(\cdot)_-$), `strictPosPart`
  ($(\cdot)_{\ge 1}$), and `constTerm`, fundamental commutation relations, and the conjugation
  projection identity `posPart_conj_dPow_one`.

## Source correspondence

- Jean-Pierre Magnot, *"A Lorentzian $SU(3)$-covariant noncommutative KP hierarchy and
  hypercomplex gauge fields"*, `arXiv:2601.17105v1`, Section 1 (formal pseudodifferential
  operators $\Psi(\mathcal{A}, D)$ and commutation $Da = aD + D(a)$), Section 3.2 (projections
  $(\cdot)_+$), and Section 6.2 (conjugation projection identity for BKP reductions).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_17105

open Finset

/-! ### 1. Additive Ring Derivations -/

section RingDerivation

/-- An additive ring derivation on a (possibly noncommutative) non-unital non-associative
semiring `A`: an additive endomorphism satisfying `D (a * b) = D a * b + a * D b`. -/
structure RingDerivation (A : Type*) [NonUnitalNonAssocSemiring A] extends A →+ A where
  protected leibniz' (a b : A) : toFun (a * b) = toFun a * b + a * toFun b

instance {A : Type*} [NonUnitalNonAssocSemiring A] :
    FunLike (RingDerivation A) A A where
  coe D := D.toFun
  coe_injective D₁ D₂ h := by
    cases D₁; cases D₂; congr; exact DFunLike.coe_injective h

instance {A : Type*} [NonUnitalNonAssocSemiring A] :
    AddMonoidHomClass (RingDerivation A) A A where
  map_add D := D.toAddMonoidHom.map_add'
  map_zero D := D.toAddMonoidHom.map_zero'

@[ext]
theorem RingDerivation.ext {A : Type*} [NonUnitalNonAssocSemiring A]
    {D₁ D₂ : RingDerivation A} (h : ∀ a : A, D₁ a = D₂ a) : D₁ = D₂ :=
  DFunLike.ext _ _ h

@[simp]
theorem RingDerivation.leibniz {A : Type*} [NonUnitalNonAssocSemiring A]
    (D : RingDerivation A) (a b : A) : D (a * b) = D a * b + a * D b :=
  D.leibniz' a b

@[simp]
theorem RingDerivation.map_one {A : Type*} [NonAssocRing A]
    (D : RingDerivation A) : D 1 = 0 := by
  have h : D 1 = D 1 + D 1 := by
    calc
      D 1 = D (1 * 1) := by rw [mul_one]
      _ = D 1 * 1 + 1 * D 1 := D.leibniz 1 1
      _ = D 1 + D 1 := by rw [mul_one, one_mul]
  exact left_eq_add.mp h

/-- View a commutative-algebra `Derivation R A A` as a `RingDerivation A`. -/
def Derivation.toRingDerivation {R : Type*} {A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (d : Derivation R A A) : RingDerivation A where
  toAddMonoidHom := d.toLinearMap.toAddMonoidHom
  leibniz' a b := by
    change d (a * b) = d a * b + a * d b
    rw [d.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b, add_comm]

@[simp]
theorem Derivation.coe_toRingDerivation {R : Type*} {A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (d : Derivation R A A) (a : A) : Derivation.toRingDerivation d a = d a :=
  rfl

namespace RingDerivation

section Semiring

variable {A : Type*} [NonUnitalNonAssocSemiring A] (D : RingDerivation A)

theorem iterate_map_zero (n : ℕ) : (D^[n]) 0 = 0 := by
  induction n with | zero => rfl | succ n ih => simp [Function.iterate_succ_apply', ih]

theorem iterate_map_add (n : ℕ) (a b : A) : (D^[n]) (a + b) = (D^[n]) a + (D^[n]) b := by
  induction n with | zero => rfl | succ n ih => simp [Function.iterate_succ_apply', ih]

theorem iterate_map_sum {ι : Type*} (s : Finset ι) (f : ι → A) (n : ℕ) :
    (D^[n]) (∑ i ∈ s, f i) = ∑ i ∈ s, (D^[n]) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, iterate_map_add, ih, Finset.sum_insert ha]

theorem iterate_map_nsmul (n k : ℕ) (a : A) : (D^[n]) (k • a) = k • (D^[n]) a := by
  induction n with | zero => rfl | succ n ih => simp [Function.iterate_succ_apply', ih]

/-- Iterated Leibniz rule `(D^[n]) (a * b) = ∑ j ≤ n, choose n j • (D^[j] a * D^[n - j] b)`. -/
theorem iterate_mul (n : ℕ) (a b : A) :
    (D^[n]) (a * b) =
      ∑ j ∈ Finset.range (n + 1), Nat.choose n j • ((D^[j]) a * (D^[n - j]) b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp_rw [map_nsmul, D.leibniz, nsmul_add, Finset.sum_add_distrib]
    have h1 :
        (∑ j ∈ Finset.range (n + 1), Nat.choose n j • (D ((D^[j]) a) * (D^[n - j]) b)) =
        ∑ j ∈ Finset.range (n + 2),
          (if j = 0 then 0 else Nat.choose n (j - 1)) • ((D^[j]) a * (D^[n + 1 - j]) b) := by
      symm; rw [Finset.sum_range_succ']; simp [Function.iterate_succ_apply']
    have h2 :
        (∑ j ∈ Finset.range (n + 1), Nat.choose n j • ((D^[j]) a * D ((D^[n - j]) b))) =
        ∑ j ∈ Finset.range (n + 2),
          (if j = n + 1 then 0 else Nat.choose n j) • ((D^[j]) a * (D^[n + 1 - j]) b) := by
      symm; rw [Finset.sum_range_succ]; simp only [↓reduceIte, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ n + 1 := Nat.ne_of_lt (Finset.mem_range.mp hj)
      have hsub : n + 1 - j = (n - j) + 1 :=
        Nat.sub_add_comm (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      rw [ite_eq_right (fun h ↦ absurd h hne), hsub, Function.iterate_succ_apply']
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← add_nsmul]; congr 1
    rcases j with _ | j
    · simp
    · by_cases hne : j + 1 = n + 1
      · obtain rfl := Nat.succ_inj.mp hne; simp
      · rw [ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero j)),
          ite_eq_right (fun h ↦ absurd h hne)]
        simp [Nat.choose_succ_succ]

end Semiring

section Ring

variable {A : Type*} [NonUnitalNonAssocRing A] (D : RingDerivation A)

theorem iterate_map_neg (n : ℕ) (a : A) : (D^[n]) (-a) = -(D^[n]) a := by
  induction n with | zero => rfl | succ n ih => simp [Function.iterate_succ_apply', ih]

theorem iterate_map_sub (n : ℕ) (a b : A) : (D^[n]) (a - b) = (D^[n]) a - (D^[n]) b := by
  rw [sub_eq_add_neg, iterate_map_add, iterate_map_neg, ← sub_eq_add_neg]

theorem iterate_map_zsmul (n : ℕ) (z : ℤ) (a : A) : (D^[n]) (z • a) = z • (D^[n]) a := by
  cases z with
  | ofNat k => simp [natCast_zsmul]
  | negSucc k =>
    simp only [negSucc_zsmul, iterate_map_neg]; congr 1; exact iterate_map_nsmul D n (k + 1) a

instance : Zero (RingDerivation A) where
  zero := { toAddMonoidHom := 0, leibniz' := fun _ _ ↦ by simp }

instance : Add (RingDerivation A) where
  add D₁ D₂ :=
    { toAddMonoidHom := D₁.toAddMonoidHom + D₂.toAddMonoidHom
      leibniz' := fun a b ↦ by
        change D₁ (a * b) + D₂ (a * b) = (D₁ a + D₂ a) * b + a * (D₁ b + D₂ b)
        simp only [leibniz, add_mul, mul_add]; abel }

instance : Neg (RingDerivation A) where
  neg D :=
    { toAddMonoidHom := -D.toAddMonoidHom
      leibniz' := fun a b ↦ by
        change -D (a * b) = (-D a) * b + a * (-D b)
        simp only [leibniz, neg_add, neg_mul, mul_neg] }

instance : Sub (RingDerivation A) where
  sub D₁ D₂ :=
    { toAddMonoidHom := D₁.toAddMonoidHom - D₂.toAddMonoidHom
      leibniz' := fun a b ↦ by
        change D₁ (a * b) - D₂ (a * b) = (D₁ a - D₂ a) * b + a * (D₁ b - D₂ b)
        simp only [leibniz, sub_mul, mul_sub]; abel }

instance : AddCommGroup (RingDerivation A) where
  add_assoc a b c := by ext x; exact add_assoc _ _ _
  zero_add a := by ext x; exact zero_add _
  add_zero a := by ext x; exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel a := by ext x; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext x; exact sub_eq_add_neg _ _
  add_comm a b := by ext x; exact add_comm _ _

/-- Commutator bracket `[D₁, D₂] = D₁ ∘ D₂ - D₂ ∘ D₁` of two additive ring derivations. -/
def comm (D₁ D₂ : RingDerivation A) : RingDerivation A where
  toAddMonoidHom :=
    D₁.toAddMonoidHom.comp D₂.toAddMonoidHom - D₂.toAddMonoidHom.comp D₁.toAddMonoidHom
  leibniz' a b := by
    change D₁ (D₂ (a * b)) - D₂ (D₁ (a * b)) =
      (D₁ (D₂ a) - D₂ (D₁ a)) * b + a * (D₁ (D₂ b) - D₂ (D₁ b))
    simp only [leibniz, map_add, sub_mul, mul_sub]; abel

@[simp] theorem comm_apply (D₁ D₂ : RingDerivation A) (a : A) :
    comm D₁ D₂ a = D₁ (D₂ a) - D₂ (D₁ a) := rfl

end Ring

@[simp] theorem iterate_map_one_succ {A : Type*} [NonAssocRing A]
    (D : RingDerivation A) (n : ℕ) : (D^[n + 1]) 1 = 0 := by
  rw [Function.iterate_succ_apply, map_one, iterate_map_zero]

end RingDerivation

end RingDerivation

/-! ### 2. Generalized Binomial Coefficients -/

section GeneralizedBinomial

/-- Generalized binomial coefficient $\binom{m}{j}$ for $m \in \mathbb{Z}$ and $j \in \mathbb{N}$,
defined by $\binom{m}{j}$ for $m \ge 0$ and $(-1)^j \binom{-m - 1 + j}{j}$ for $m < 0$. -/
def gbinom (m : ℤ) (j : ℕ) : ℤ :=
  if 0 ≤ m then
    (Nat.choose m.toNat j : ℤ)
  else
    (-1 : ℤ) ^ j * (Nat.choose ((-m - 1).toNat + j) j : ℤ)

@[simp] theorem gbinom_zero (m : ℤ) : gbinom m 0 = 1 := by unfold gbinom; split_ifs <;> simp
@[simp] theorem gbinom_zero_succ (j : ℕ) : gbinom 0 (j + 1) = 0 := by simp [gbinom]
theorem gbinom_ofNat (n j : ℕ) : gbinom (n : ℤ) j = (Nat.choose n j : ℤ) := by simp [gbinom]
theorem gbinom_ofNat_eq_zero {n j : ℕ} (h : n < j) : gbinom (n : ℤ) j = 0 := by
  rw [gbinom_ofNat, Nat.choose_eq_zero_of_lt h, Nat.cast_zero]

@[simp]
theorem gbinom_one (m : ℤ) : gbinom m 1 = m := by
  unfold gbinom
  split_ifs with hm
  · simp only [Nat.choose_one_right]; exact Int.toNat_of_nonneg hm
  · simp only [pow_one, Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
    rw [Int.toNat_of_nonneg (by omega)]; ring

/-- Pascal's recurrence `gbinom (m + 1) (j + 1) = gbinom m (j + 1) + gbinom m j` for all `m : ℤ`. -/
theorem gbinom_succ_succ (m : ℤ) (j : ℕ) :
    gbinom (m + 1) (j + 1) = gbinom m (j + 1) + gbinom m j := by
  by_cases hm0 : 0 ≤ m
  · have hm1 : 0 ≤ m + 1 := by omega
    have hto : (m + 1).toNat = m.toNat + 1 := by omega
    simp only [gbinom, hm0, hm1, ↓reduceIte, hto, Nat.choose_succ_succ, Nat.cast_add]; ring
  · by_cases hmeq : m = -1
    · subst hmeq
      have h0 : (-(-1 : ℤ) - 1).toNat = 0 := by omega
      simp [gbinom, pow_succ]
    · have hm1_neg : ¬ (0 ≤ m + 1) := by omega
      have hto : (-m - 1).toNat = (-(m + 1) - 1).toNat + 1 := by omega
      simp only [gbinom, hm0, hm1_neg, ↓reduceIte, hto]
      have hch :
          (((-(m + 1) - 1).toNat + 1 + (j + 1)).choose (j + 1) : ℤ) =
            (((-(m + 1) - 1).toNat + (j + 1)).choose j : ℤ) +
              (((-(m + 1) - 1).toNat + (j + 1)).choose (j + 1) : ℤ) := by
        rw [show (-(m + 1) - 1).toNat + 1 + (j + 1) = (-(m + 1) - 1).toNat + (j + 1) + 1 by omega,
          Nat.choose_succ_succ, Nat.cast_add]
      rw [hch, show (-(m + 1) - 1).toNat + 1 + j = (-(m + 1) - 1).toNat + (j + 1) by omega,
        pow_succ]; ring

/-- Multiplicative recurrence `(j + 1) * gbinom m (j + 1) = gbinom m j * (m - j)`. -/
theorem succ_mul_gbinom_succ (m : ℤ) (j : ℕ) :
    ((j + 1 : ℕ) : ℤ) * gbinom m (j + 1) = gbinom m j * (m - j) := by
  induction m using Int.induction_on generalizing j with
  | zero => rcases j with _ | j <;> simp
  | succ m ih =>
    rcases j with _ | j
    · simp
    · have ih1 := ih (j + 1); have ih0 := ih j
      rw [gbinom_succ_succ (m : ℤ) (j + 1), gbinom_succ_succ (m : ℤ) j]
      push_cast at ih1 ih0 ⊢; linarith
  | pred m ih =>
    induction j with
    | zero => simp
    | succ j ihj =>
      have hstep0 := gbinom_succ_succ (-(m : ℤ) - 1) j
      have hstep1 := gbinom_succ_succ (-(m : ℤ) - 1) (j + 1)
      have hsub : -(m : ℤ) - 1 + 1 = -(m : ℤ) := by ring
      rw [hsub] at hstep0 hstep1
      have ih1 := ih (j + 1)
      push_cast at ih1 ihj hstep0 hstep1 ⊢
      linear_combination (-(j : ℤ) - 2) * hstep1 + ih1 + (-(m : ℤ) - (j : ℤ) - 1) * hstep0 - ihj

/-- Upper negation identity `gbinom (-m) j = (-1)^j * gbinom (m + j - 1) j`. -/
theorem gbinom_neg (m : ℤ) (j : ℕ) :
    gbinom (-m) j = (-1 : ℤ) ^ j * gbinom (m + j - 1) j := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    induction m using Int.induction_on with
    | zero =>
      simp only [neg_zero, gbinom_zero_succ, zero_add, Nat.cast_succ, add_sub_cancel_right]
      rw [gbinom_ofNat_eq_zero (Nat.lt_succ_self j), mul_zero]
    | succ m ihm =>
      have h2 := gbinom_succ_succ (-((m : ℤ) + 1)) j
      rw [show -((m : ℤ) + 1) + 1 = -(m : ℤ) by ring] at h2
      have h4 := gbinom_succ_succ ((m : ℤ) + ((j + 1 : ℕ) : ℤ) - 1) j
      rw [show (m : ℤ) + ((j + 1 : ℕ) : ℤ) - 1 + 1 = (m : ℤ) + 1 + ((j + 1 : ℕ) : ℤ) - 1 by
        push_cast; ring] at h4
      rw [ihm, ih ((m : ℤ) + 1), pow_succ] at h2
      ring_nf at h2 h4 ⊢
      rw [show (-1 : ℤ) + (m : ℤ) + ((1 + j : ℕ) : ℤ) = (m : ℤ) + (j : ℤ) by push_cast; ring]
        at h2 h4
      linear_combination -h2 + (-1 : ℤ) ^ j * h4
    | pred m ihm =>
      rw [neg_neg] at ihm
      have h1 := gbinom_succ_succ (m : ℤ) j
      have h3 := gbinom_succ_succ (-(m : ℤ) - 1 + (j + 1 : ℕ) - 1) j
      have h3_lhs : -(m : ℤ) - 1 + (j + 1 : ℕ) - 1 + 1 = -(m : ℤ) + (j + 1 : ℕ) - 1 := by abel
      have h3_rhs : -(m : ℤ) - 1 + (j + 1 : ℕ) - 1 = -(m : ℤ) + j - 1 := by push_cast; abel
      rw [h3_lhs, h3_rhs] at h3
      have ih_neg := ih (-(m : ℤ))
      rw [neg_neg] at ih_neg
      rw [show -(-(m : ℤ) - 1) = (m : ℤ) + 1 by ring, h1, ihm, ih_neg, h3, pow_succ]
      ring_nf
      congr 3
      push_cast
      ring

/-- Splitting identity `gbinom m (a + b) * choose (a + b) a = gbinom m a * gbinom (m - a) b`. -/
theorem gbinom_mul_choose (m : ℤ) (a b : ℕ) :
    gbinom m (a + b) * (Nat.choose (a + b) a : ℤ) = gbinom m a * gbinom (m - a) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hpos : ((a + b + 1 : ℕ) : ℤ) * ((b + 1 : ℕ) : ℤ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpos
    have h2 : ((a + b + 1 : ℕ) : ℤ) * gbinom m (a + b + 1) =
        gbinom m (a + b) * (m - (a + b : ℕ)) := succ_mul_gbinom_succ m (a + b)
    have h3 : ((b + 1 : ℕ) : ℤ) * gbinom (m - a) (b + 1) =
        gbinom (m - a) b * (m - a - b) := succ_mul_gbinom_succ (m - a) b
    have h4 : (Nat.choose (a + b + 1) a : ℤ) * ((b + 1 : ℕ) : ℤ) =
        (Nat.choose (a + b) a : ℤ) * ((a + b + 1 : ℕ) : ℤ) := by
      have hnat := Nat.choose_mul_succ_eq (a + b) a
      rw [show a + b + 1 - a = b + 1 by omega] at hnat; exact_mod_cast hnat.symm
    have hsub : m - ((a + b : ℕ) : ℤ) = m - a - b := by push_cast; ring
    calc
      ((a + b + 1 : ℕ) : ℤ) * ((b + 1 : ℕ) : ℤ) *
          (gbinom m (a + (b + 1)) * (Nat.choose (a + (b + 1)) a : ℤ))
          = (((a + b + 1 : ℕ) : ℤ) * gbinom m (a + b + 1)) *
              ((Nat.choose (a + b + 1) a : ℤ) * ((b + 1 : ℕ) : ℤ)) := by
            rw [show a + (b + 1) = (a + b) + 1 by omega]; ring
      _ = (gbinom m (a + b) * (m - a - b)) *
            ((Nat.choose (a + b) a : ℤ) * ((a + b + 1 : ℕ) : ℤ)) := by rw [h2, h4, hsub]
      _ = (gbinom m (a + b) * (Nat.choose (a + b) a : ℤ)) *
            (m - a - b) * ((a + b + 1 : ℕ) : ℤ) := by ring
      _ = (gbinom m a * gbinom (m - a) b) * (m - a - b) * ((a + b + 1 : ℕ) : ℤ) := by rw [ih]
      _ = gbinom m a * (((b + 1 : ℕ) : ℤ) * gbinom (m - a) (b + 1)) *
            ((a + b + 1 : ℕ) : ℤ) := by rw [mul_assoc (gbinom m a), ← h3]
      _ = ((a + b + 1 : ℕ) : ℤ) * ((b + 1 : ℕ) : ℤ) *
            (gbinom m a * gbinom (m - a) (b + 1)) := by ring

/-- Chu--Vandermonde identity for generalized binomial coefficients:
`∑ x ∈ Finset.antidiagonal j, gbinom m x.1 * gbinom n x.2 = gbinom (m + n) j`. -/
theorem gbinom_add (m n : ℤ) (j : ℕ) :
    ∑ x ∈ Finset.antidiagonal j, gbinom m x.1 * gbinom n x.2 = gbinom (m + n) j := by
  induction j generalizing m n with
  | zero => simp
  | succ j ih =>
    have hsum (k : ℤ) :
        (∑ x ∈ Finset.antidiagonal (j + 1), gbinom k x.1 * gbinom n x.2) =
          gbinom k 0 * gbinom n (j + 1) +
            ∑ i ∈ Finset.range (j + 1), gbinom k (i + 1) * gbinom n (j - i) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']; simp [add_comm]
    induction m using Int.induction_on with
    | zero =>
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']; simp
    | succ m ihm =>
      rw [hsum ((m : ℤ) + 1)]
      simp_rw [gbinom_succ_succ (m : ℤ), add_mul, Finset.sum_add_distrib]
      have htail :
          (∑ i ∈ Finset.range (j + 1), gbinom (m : ℤ) i * gbinom n (j - i)) =
            gbinom ((m : ℤ) + n) j := by
        rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun x y ↦ gbinom (m : ℤ) x * gbinom n y) j]
        exact ih (m : ℤ) n
      have h0 := hsum (m : ℤ)
      simp only [gbinom_zero, one_mul] at h0 ⊢
      rw [htail, show (m : ℤ) + 1 + n = (m : ℤ) + n + 1 by ring, gbinom_succ_succ]; linarith
    | pred m ihm =>
      have h0 := hsum (-(m : ℤ))
      rw [hsum (-(m : ℤ) - 1)]
      rw [show -(m : ℤ) = -(m : ℤ) - 1 + 1 by ring] at h0
      simp_rw [gbinom_succ_succ (-(m : ℤ) - 1), add_mul, Finset.sum_add_distrib] at h0
      rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring] at h0
      have htail :
          (∑ i ∈ Finset.range (j + 1), gbinom (-(m : ℤ) - 1) i * gbinom n (j - i)) =
            gbinom (-(m : ℤ) - 1 + n) j := by
        rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun x y ↦ gbinom (-(m : ℤ) - 1) x * gbinom n y) j]
        exact ih (-(m : ℤ) - 1) n
      have hpasc := gbinom_succ_succ (-(m : ℤ) - 1 + n) j
      rw [show -(m : ℤ) - 1 + n + 1 = -(m : ℤ) + n by ring] at hpasc
      simp only [gbinom_zero, one_mul] at h0 ⊢
      rw [htail] at h0; linarith

theorem sum_range_gbinom_add (m n : ℤ) (j : ℕ) :
    (∑ b ∈ Finset.range (j + 1), gbinom m b * gbinom n (j - b)) = gbinom (m + n) j := by
  rw [← gbinom_add m n j, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

end GeneralizedBinomial

/-! ### 3. Algebra of Formal Pseudodifferential Operators -/

/-- General finite-sum re-indexing lemma for guarded `ite` sums. -/
theorem sum_ite_bij {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (t : Finset β) (P : α → Prop) [DecidablePred P]
    (Q : β → Prop) [DecidablePred Q] (f : α → M) (g : β → M)
    (φ : α → β) (ψ : β → α)
    (hφ : ∀ a ∈ s, P a → φ a ∈ t ∧ Q (φ a) ∧ ψ (φ a) = a ∧ g (φ a) = f a)
    (hψ : ∀ b ∈ t, Q b → ψ b ∈ s ∧ P (ψ b) ∧ φ (ψ b) = b) :
    (∑ a ∈ s, if P a then f a else 0) = ∑ b ∈ t, if Q b then g b else 0 := by
  refine Finset.sum_bij_ne_zero (fun a _ _ ↦ φ a) ?_ ?_ ?_ ?_
  · intro a ha hne
    have hpa : P a := by by_contra h; simp [h] at hne
    exact (hφ a ha hpa).1
  · intro a₁ ha₁ hne₁ a₂ ha₂ hne₂ heq
    have hp₁ : P a₁ := by by_contra h; simp [h] at hne₁
    have hp₂ : P a₂ := by by_contra h; simp [h] at hne₂
    calc a₁ = ψ (φ a₁) := (hφ a₁ ha₁ hp₁).2.2.1.symm
      _ = ψ (φ a₂) := by rw [heq]
      _ = a₂ := (hφ a₂ ha₂ hp₂).2.2.1
  · intro b hb hne
    have hqb : Q b := by by_contra h; simp [h] at hne
    rcases hψ b hb hqb with ⟨hmem, hpa, hinv⟩
    refine ⟨ψ b, hmem, ?_, hinv⟩
    have hg := (hφ (ψ b) hmem hpa).2.2.2
    rw [hinv] at hg
    simp only [hpa, ↓reduceIte, ← hg]
    intro hzero; apply hne; simp only [hqb, ↓reduceIte, hzero]
  · intro a ha hne
    have hpa : P a := by by_contra h; simp [h] at hne
    rcases hφ a ha hpa with ⟨_, hq, _, hg⟩
    simp [hpa, hq, hg]

/-- Formal pseudodifferential operator $\sum_{k \in \mathbb{Z}} a_k D^k \in \Psi(A, D)$ with
coefficients in `A` vanishing for sufficiently large positive orders. -/
@[ext]
structure PseudoDiffOp {A : Type*} [Ring A] (D : RingDerivation A) where
  /-- The coefficient of $D^k$ in the formal Laurent series $\sum_{k \in \mathbb{Z}} a_k D^k$. -/
  coeff : ℤ → A
  bddAbove : ∃ N : ℤ, ∀ k : ℤ, N < k → coeff k = 0

namespace PseudoDiffOp

section AddModule

variable {A : Type*} [Ring A] {D : RingDerivation A}

instance : Zero (PseudoDiffOp D) where
  zero := { coeff := fun _ ↦ 0, bddAbove := ⟨0, fun _ _ ↦ rfl⟩ }

@[simp] theorem coeff_zero (k : ℤ) : (0 : PseudoDiffOp D).coeff k = 0 := rfl

instance : Add (PseudoDiffOp D) where
  add P Q :=
    { coeff := fun k ↦ P.coeff k + Q.coeff k
      bddAbove := by
        rcases P.bddAbove with ⟨N, hN⟩; rcases Q.bddAbove with ⟨M, hM⟩
        exact ⟨max N M, fun k hk ↦ by
          rw [hN k (lt_of_le_of_lt (le_max_left N M) hk),
            hM k (lt_of_le_of_lt (le_max_right N M) hk), add_zero]⟩ }

@[simp] theorem coeff_add (P Q : PseudoDiffOp D) (k : ℤ) :
    (P + Q).coeff k = P.coeff k + Q.coeff k := rfl

instance : Neg (PseudoDiffOp D) where
  neg P :=
    { coeff := fun k ↦ -P.coeff k
      bddAbove := by
        rcases P.bddAbove with ⟨N, hN⟩; exact ⟨N, fun k hk ↦ by rw [hN k hk, neg_zero]⟩ }

@[simp] theorem coeff_neg (P : PseudoDiffOp D) (k : ℤ) : (-P).coeff k = -P.coeff k := rfl

instance : Sub (PseudoDiffOp D) where
  sub P Q :=
    { coeff := fun k ↦ P.coeff k - Q.coeff k
      bddAbove := by
        rcases P.bddAbove with ⟨N, hN⟩; rcases Q.bddAbove with ⟨M, hM⟩
        exact ⟨max N M, fun k hk ↦ by
          rw [hN k (lt_of_le_of_lt (le_max_left N M) hk),
            hM k (lt_of_le_of_lt (le_max_right N M) hk), sub_zero]⟩ }

@[simp] theorem coeff_sub (P Q : PseudoDiffOp D) (k : ℤ) :
    (P - Q).coeff k = P.coeff k - Q.coeff k := rfl

instance : AddCommGroup (PseudoDiffOp D) where
  add_assoc a b c := by ext k; exact add_assoc _ _ _
  zero_add a := by ext k; exact zero_add _
  add_zero a := by ext k; exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel a := by ext k; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext k; exact sub_eq_add_neg _ _
  add_comm a b := by ext k; exact add_comm _ _

theorem coeff_nsmul (n : ℕ) (P : PseudoDiffOp D) (k : ℤ) :
    (n • P).coeff k = n • P.coeff k := by
  induction n with | zero => simp | succ n ih => simp [ih, add_smul]

theorem coeff_zsmul (z : ℤ) (P : PseudoDiffOp D) (k : ℤ) :
    (z • P).coeff k = z • P.coeff k := by
  cases z with
  | ofNat n => simp [coeff_nsmul]
  | negSucc n => simp only [negSucc_zsmul, coeff_neg, coeff_nsmul]

instance {R : Type*} [Semiring R] [Module R A] : SMul R (PseudoDiffOp D) where
  smul r P :=
    { coeff := fun k ↦ r • P.coeff k
      bddAbove := by
        rcases P.bddAbove with ⟨N, hN⟩; exact ⟨N, fun k hk ↦ by rw [hN k hk, smul_zero]⟩ }

@[simp] theorem coeff_smul {R : Type*} [Semiring R] [Module R A]
    (r : R) (P : PseudoDiffOp D) (k : ℤ) : (r • P).coeff k = r • P.coeff k := rfl

instance {R : Type*} [Semiring R] [Module R A] : Module R (PseudoDiffOp D) where
  one_smul P := by ext k; exact one_smul R _
  mul_smul r s P := by ext k; exact mul_smul r s _
  smul_zero r := by ext k; exact smul_zero r
  smul_add r P Q := by ext k; exact smul_add r _ _
  add_smul r s P := by ext k; exact add_smul r s _
  zero_smul P := by ext k; exact zero_smul R _

/-- Embed an element `a : A` as the zero-order operator `a * D^0`. -/
def ofCoeff (a : A) : PseudoDiffOp D where
  coeff k := if k = 0 then a else 0
  bddAbove := ⟨0, fun _ hk ↦ ite_eq_right (fun h ↦ absurd h (ne_of_gt hk))⟩

@[simp] theorem coeff_ofCoeff (a : A) (k : ℤ) :
    (ofCoeff (D := D) a).coeff k = if k = 0 then a else 0 := rfl
@[simp] theorem ofCoeff_zero : ofCoeff (D := D) (0 : A) = 0 := by ext k; simp
@[simp] theorem ofCoeff_add (a b : A) :
    ofCoeff (D := D) (a + b) = ofCoeff a + ofCoeff b := by ext k; simp [ite_add_zero]
@[simp] theorem ofCoeff_neg (a : A) :
    ofCoeff (D := D) (-a) = -ofCoeff a := by ext k; simp; split_ifs <;> simp
@[simp] theorem ofCoeff_sub (a b : A) :
    ofCoeff (D := D) (a - b) = ofCoeff a - ofCoeff b := by ext k; simp; split_ifs <;> simp
@[simp] theorem ofCoeff_smul {R : Type*} [Semiring R] [Module R A] (r : R) (a : A) :
    ofCoeff (D := D) (r • a) = r • ofCoeff a := by ext k; simp

theorem ofCoeff_injective : Function.Injective (ofCoeff (D := D)) := fun _ _ h ↦ by
  simpa using congr_arg (fun P : PseudoDiffOp D ↦ P.coeff 0) h

@[simp] theorem ofCoeff_inj {a b : A} : ofCoeff (D := D) a = ofCoeff b ↔ a = b :=
  ofCoeff_injective.eq_iff

/-- The pure integer power `1 * D^k` in `PseudoDiffOp D`. -/
def dPow (k : ℤ) : PseudoDiffOp D where
  coeff m := if m = k then 1 else 0
  bddAbove := ⟨k, fun _ hm ↦ ite_eq_right (fun h ↦ absurd h (ne_of_gt hm))⟩

@[simp] theorem coeff_dPow (k m : ℤ) : (dPow (D := D) k).coeff m = if m = k then 1 else 0 := rfl

/-- Differential part `(P)_+` retaining nonnegative powers `k ≥ 0`. -/
def posPart (P : PseudoDiffOp D) : PseudoDiffOp D where
  coeff k := if 0 ≤ k then P.coeff k else 0
  bddAbove := by
    rcases P.bddAbove with ⟨N, hN⟩; exact ⟨N, fun k hk ↦ by split_ifs <;> simp [hN k hk]⟩

@[simp] theorem coeff_posPart (P : PseudoDiffOp D) (k : ℤ) :
    (posPart P).coeff k = if 0 ≤ k then P.coeff k else 0 := rfl

/-- Strictly negative part `(P)_-` retaining negative powers `k < 0`. -/
def negPart (P : PseudoDiffOp D) : PseudoDiffOp D where
  coeff k := if k < 0 then P.coeff k else 0
  bddAbove := ⟨0, fun _ hk ↦ ite_eq_right (fun h ↦ absurd h (not_lt.mpr (le_of_lt hk)))⟩

@[simp] theorem coeff_negPart (P : PseudoDiffOp D) (k : ℤ) :
    (negPart P).coeff k = if k < 0 then P.coeff k else 0 := rfl

/-- Strictly positive differential part `(P)_{≥ 1}` retaining powers `k ≥ 1`. -/
def strictPosPart (P : PseudoDiffOp D) : PseudoDiffOp D where
  coeff k := if 1 ≤ k then P.coeff k else 0
  bddAbove := by
    rcases P.bddAbove with ⟨N, hN⟩; exact ⟨N, fun k hk ↦ by split_ifs <;> simp [hN k hk]⟩

@[simp] theorem coeff_strictPosPart (P : PseudoDiffOp D) (k : ℤ) :
    (strictPosPart P).coeff k = if 1 ≤ k then P.coeff k else 0 := rfl

/-- Constant (zero-order) coefficient `P.coeff 0`. -/
def constTerm (P : PseudoDiffOp D) : A := P.coeff 0

@[simp] theorem constTerm_apply (P : PseudoDiffOp D) : constTerm P = P.coeff 0 := rfl

/-- Decomposition `P = (P)_+ + (P)_-`. -/
theorem eq_posPart_add_negPart (P : PseudoDiffOp D) : P = posPart P + negPart P := by
  ext k; simp only [coeff_add, coeff_posPart, coeff_negPart]; split_ifs <;> simp <;> omega

/-- Decomposition `(P)_+ = (P)_{≥ 1} + P_0`. -/
theorem posPart_eq_strictPosPart_add_ofCoeff (P : PseudoDiffOp D) :
    posPart P = strictPosPart P + ofCoeff (constTerm P) := by
  ext k; simp only [coeff_posPart, coeff_add, coeff_strictPosPart, coeff_ofCoeff, constTerm]
  split_ifs <;> simp_all <;> omega

@[simp] theorem posPart_zero : posPart (0 : PseudoDiffOp D) = 0 := by ext k; simp
@[simp] theorem posPart_add (P Q : PseudoDiffOp D) :
    posPart (P + Q) = posPart P + posPart Q := by ext k; simp [ite_add_zero]
@[simp] theorem posPart_neg (P : PseudoDiffOp D) :
    posPart (-P) = -posPart P := by ext k; simp; split_ifs <;> simp
@[simp] theorem posPart_sub (P Q : PseudoDiffOp D) :
    posPart (P - Q) = posPart P - posPart Q := by ext k; simp; split_ifs <;> simp
@[simp] theorem posPart_smul {R : Type*} [Semiring R] [Module R A] (r : R) (P : PseudoDiffOp D) :
    posPart (r • P) = r • posPart P := by ext k; simp
@[simp] theorem posPart_posPart (P : PseudoDiffOp D) :
    posPart (posPart P) = posPart P := by ext k; by_cases hk : 0 ≤ k <;> simp [hk]
@[simp] theorem posPart_negPart (P : PseudoDiffOp D) : posPart (negPart P) = 0 := by
  ext k; by_cases hk : 0 ≤ k <;> simp [hk, not_lt.mpr]
@[simp] theorem posPart_ofCoeff (a : A) : posPart (ofCoeff (D := D) a) = ofCoeff a := by
  ext k; by_cases hk : k = 0 <;> simp [hk]
@[simp] theorem posPart_dPow_of_nonneg {k : ℤ} (hk : 0 ≤ k) :
    posPart (dPow (D := D) k) = dPow k := by ext m; by_cases hm : m = k <;> simp [hm, hk]
@[simp] theorem posPart_dPow_of_neg {k : ℤ} (hk : k < 0) :
    posPart (dPow (D := D) k) = 0 := by ext m; by_cases hm : m = k <;> simp [hm, not_le.mpr hk]

@[simp] theorem negPart_zero : negPart (0 : PseudoDiffOp D) = 0 := by ext k; simp
@[simp] theorem negPart_add (P Q : PseudoDiffOp D) :
    negPart (P + Q) = negPart P + negPart Q := by ext k; simp [ite_add_zero]
@[simp] theorem negPart_neg (P : PseudoDiffOp D) :
    negPart (-P) = -negPart P := by ext k; simp; split_ifs <;> simp
@[simp] theorem negPart_sub (P Q : PseudoDiffOp D) :
    negPart (P - Q) = negPart P - negPart Q := by ext k; simp; split_ifs <;> simp
@[simp] theorem negPart_smul {R : Type*} [Semiring R] [Module R A] (r : R) (P : PseudoDiffOp D) :
    negPart (r • P) = r • negPart P := by ext k; simp
@[simp] theorem negPart_negPart (P : PseudoDiffOp D) :
    negPart (negPart P) = negPart P := by ext k; by_cases hk : k < 0 <;> simp [hk]
@[simp] theorem negPart_posPart (P : PseudoDiffOp D) : negPart (posPart P) = 0 := by
  ext k; by_cases hk : k < 0 <;> simp [hk, not_le.mpr]
@[simp] theorem negPart_ofCoeff (a : A) : negPart (ofCoeff (D := D) a) = 0 := by
  ext k; by_cases hk : k = 0 <;> simp [hk]
@[simp] theorem negPart_dPow_of_nonneg {k : ℤ} (hk : 0 ≤ k) :
    negPart (dPow (D := D) k) = 0 := by ext m; by_cases hm : m = k <;> simp [hm, not_lt.mpr hk]
@[simp] theorem negPart_dPow_of_neg {k : ℤ} (hk : k < 0) :
    negPart (dPow (D := D) k) = dPow k := by ext m; by_cases hm : m = k <;> simp [hm, hk]

@[simp] theorem strictPosPart_zero : strictPosPart (0 : PseudoDiffOp D) = 0 := by ext k; simp
@[simp] theorem strictPosPart_add (P Q : PseudoDiffOp D) :
    strictPosPart (P + Q) = strictPosPart P + strictPosPart Q := by ext k; simp [ite_add_zero]
@[simp] theorem strictPosPart_neg (P : PseudoDiffOp D) :
    strictPosPart (-P) = -strictPosPart P := by ext k; simp; split_ifs <;> simp
@[simp] theorem strictPosPart_sub (P Q : PseudoDiffOp D) :
    strictPosPart (P - Q) = strictPosPart P - strictPosPart Q := by ext k; simp; split_ifs <;> simp
@[simp] theorem strictPosPart_smul {R : Type*} [Semiring R] [Module R A]
    (r : R) (P : PseudoDiffOp D) : strictPosPart (r • P) = r • strictPosPart P := by ext k; simp
@[simp] theorem strictPosPart_ofCoeff (a : A) : strictPosPart (ofCoeff (D := D) a) = 0 := by
  ext k; by_cases hk : k = 0 <;> simp [hk]
@[simp] theorem strictPosPart_negPart (P : PseudoDiffOp D) : strictPosPart (negPart P) = 0 := by
  ext k; by_cases hk : 1 ≤ k
  · simp [hk, show ¬ (k < 0) by omega]
  · simp [hk]
@[simp] theorem strictPosPart_dPow_of_pos {k : ℤ} (hk : 1 ≤ k) :
    strictPosPart (dPow (D := D) k) = dPow k := by ext m; by_cases hm : m = k <;> simp [hm, hk]
@[simp] theorem strictPosPart_dPow_of_nonpos {k : ℤ} (hk : k ≤ 0) :
    strictPosPart (dPow (D := D) k) = 0 := by
  ext m; by_cases hm : m = k <;> simp [hm, show ¬ (1 ≤ k) by omega]

@[simp] theorem constTerm_zero : constTerm (0 : PseudoDiffOp D) = 0 := rfl
@[simp] theorem constTerm_add (P Q : PseudoDiffOp D) :
    constTerm (P + Q) = constTerm P + constTerm Q := rfl
@[simp] theorem constTerm_neg (P : PseudoDiffOp D) : constTerm (-P) = -constTerm P := rfl
@[simp] theorem constTerm_sub (P Q : PseudoDiffOp D) :
    constTerm (P - Q) = constTerm P - constTerm Q := rfl
@[simp] theorem constTerm_smul {R : Type*} [Semiring R] [Module R A] (r : R) (P : PseudoDiffOp D) :
    constTerm (r • P) = r • constTerm P := rfl
theorem constTerm_ofCoeff (a : A) : constTerm (ofCoeff (D := D) a) = a := by
  simp [constTerm]
theorem constTerm_dPow (k : ℤ) : constTerm (dPow (D := D) k) = if k = 0 then 1 else 0 := by
  simp [constTerm, eq_comm]
theorem constTerm_posPart (P : PseudoDiffOp D) :
    constTerm (posPart P) = constTerm P := by simp [constTerm]
theorem constTerm_negPart (P : PseudoDiffOp D) :
    constTerm (negPart P) = 0 := by simp [constTerm]
theorem constTerm_strictPosPart (P : PseudoDiffOp D) :
    constTerm (strictPosPart P) = 0 := by simp [constTerm]

end AddModule

/-! #### Multiplication and Ring / Algebra Instances -/

section MulRing

variable {A : Type*} [Ring A] {D : RingDerivation A}

private theorem mulSum_eq_of_le (P Q : PseudoDiffOp D) {N N' M M' : ℤ}
    (hN : ∀ r : ℤ, N < r → P.coeff r = 0) (hM : ∀ s : ℤ, M < s → Q.coeff s = 0)
    (hNN' : N ≤ N') (hMM' : M ≤ M') (k : ℤ) :
    (∑ r ∈ Finset.Icc (k - M) N, ∑ s ∈ Finset.Icc (k - N) M,
      if k ≤ r + s then
        gbinom r (r + s - k).toNat • (P.coeff r * (D^[(r + s - k).toNat]) (Q.coeff s))
      else 0) =
    ∑ r ∈ Finset.Icc (k - M') N', ∑ s ∈ Finset.Icc (k - N') M',
      if k ≤ r + s then
        gbinom r (r + s - k).toNat • (P.coeff r * (D^[(r + s - k).toNat]) (Q.coeff s))
      else 0 := by
  have hsub₁ : Finset.Icc (k - M) N ⊆ Finset.Icc (k - M') N' :=
    Finset.Icc_subset_Icc (by omega) hNN'
  rw [Finset.sum_subset hsub₁]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.mem_Icc] at hr
    have hsub₂ : Finset.Icc (k - N) M ⊆ Finset.Icc (k - N') M' :=
      Finset.Icc_subset_Icc (by omega) hMM'
    rw [Finset.sum_subset hsub₂]
    intro s _ hs; rw [Finset.mem_Icc] at hs; push Not at hs
    by_cases hsN : s < k - N
    · by_cases hrN : N < r
      · simp [hN r hrN]
      · simp [show ¬ (k ≤ r + s) by omega]
    · simp [hM s (hs (not_lt.mp hsN))]
  · intro r _ hr; rw [Finset.mem_Icc] at hr; push Not at hr
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hrN : N < r
    · simp [hN r hrN]
    · have hr_lt : r < k - M := by omega
      by_cases hsM : M < s
      · simp [hM s hsM]
      · simp [show ¬ (k ≤ r + s) by omega]

noncomputable instance : Mul (PseudoDiffOp D) where
  mul P Q :=
    { coeff := fun k ↦
        ∑ r ∈ Finset.Icc (k - Q.bddAbove.choose) P.bddAbove.choose,
          ∑ s ∈ Finset.Icc (k - P.bddAbove.choose) Q.bddAbove.choose,
            if k ≤ r + s then
              gbinom r (r + s - k).toNat • (P.coeff r * (D^[(r + s - k).toNat]) (Q.coeff s))
            else 0
      bddAbove := by
        refine ⟨P.bddAbove.choose + Q.bddAbove.choose, fun k hk ↦ ?_⟩
        refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun s hs ↦ ?_
        rw [Finset.mem_Icc] at hr hs; simp [show ¬ (k ≤ r + s) by omega] }

/-- Explicit finite-sum formula for `(P * Q).coeff k` given any upper bounds `N` and `M` on the
supports of `P` and `Q`. -/
theorem coeff_mul_eq (P Q : PseudoDiffOp D) {N M : ℤ}
    (hN : ∀ r : ℤ, N < r → P.coeff r = 0)
    (hM : ∀ s : ℤ, M < s → Q.coeff s = 0) (k : ℤ) :
    (P * Q).coeff k =
      ∑ r ∈ Finset.Icc (k - M) N, ∑ s ∈ Finset.Icc (k - N) M,
        if k ≤ r + s then
          gbinom r (r + s - k).toNat • (P.coeff r * (D^[(r + s - k).toNat]) (Q.coeff s))
        else 0 :=
  (mulSum_eq_of_le P Q P.bddAbove.choose_spec Q.bddAbove.choose_spec
    (le_max_left _ N) (le_max_left _ M) k).trans
    (mulSum_eq_of_le P Q hN hM (le_max_right _ N) (le_max_right _ M) k).symm

theorem coeff_mul_bddAbove (P Q : PseudoDiffOp D) {N M : ℤ}
    (hN : ∀ r : ℤ, N < r → P.coeff r = 0)
    (hM : ∀ s : ℤ, M < s → Q.coeff s = 0) {k : ℤ} (hk : N + M < k) :
    (P * Q).coeff k = 0 := by
  rw [coeff_mul_eq P Q hN hM k]
  refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun s hs ↦ ?_
  rw [Finset.mem_Icc] at hr hs; simp [show ¬ (k ≤ r + s) by omega]

@[simp]
theorem coeff_ofCoeff_mul (a : A) (Q : PseudoDiffOp D) (k : ℤ) :
    (ofCoeff (D := D) a * Q).coeff k = a * Q.coeff k := by
  rcases Q.bddAbove with ⟨M, hM⟩
  have h0 : ∀ r : ℤ, (0 : ℤ) < r → (ofCoeff (D := D) a).coeff r = 0 := fun _ hr ↦
    ite_eq_right (fun h ↦ absurd h (ne_of_gt hr))
  rw [coeff_mul_eq (ofCoeff a) Q h0 hM k]
  by_cases hkM : k ≤ M
  · rw [Finset.sum_eq_single 0]
    · simp only [coeff_ofCoeff, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single k]
      · simp
      · intro s _ hsk
        by_cases hks : k ≤ s
        · obtain ⟨j, hj⟩ : ∃ j : ℕ, (s - k).toNat = j + 1 :=
            Nat.exists_eq_succ_of_ne_zero (by omega)
          simp [hks, hj]
        · simp [hks]
      · intro hk_not; exact absurd (Finset.mem_Icc.mpr ⟨by omega, hkM⟩) hk_not
    · intro r _ hr0; simp [hr0]
    · intro h0_not; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) h0_not
  · have hemp : Finset.Icc (k - M) 0 = ∅ := Finset.Icc_eq_empty (by omega)
    simp [hemp, hM k (not_le.mp hkM)]

@[simp]
theorem coeff_mul_dPow (P : PseudoDiffOp D) (n k : ℤ) :
    (P * dPow (D := D) n).coeff k = P.coeff (k - n) := by
  rcases P.bddAbove with ⟨N, hN⟩
  have hn : ∀ s : ℤ, n < s → (dPow (D := D) n).coeff s = 0 := fun _ hs ↦
    ite_eq_right (fun h ↦ absurd h (ne_of_gt hs))
  rw [coeff_mul_eq P (dPow n) hN hn k]
  by_cases hkn : k - n ≤ N
  · rw [Finset.sum_eq_single (k - n)]
    · rw [Finset.sum_eq_single n]
      · simp
      · intro s _ hsn; simp [hsn]
      · intro hn_not; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hn_not
    · intro r _ hrkn
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rcases eq_or_ne s n with rfl | hsn
      · by_cases hkr : k ≤ r + s
        · obtain ⟨j, hj⟩ : ∃ j : ℕ, (r + s - k).toNat = j + 1 :=
            Nat.exists_eq_succ_of_ne_zero (by omega)
          simp [hkr, hj]
        · simp [hkr]
      · simp [hsn]
    · intro hkn_not; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hkn⟩) hkn_not
  · have hemp : Finset.Icc (k - n) N = ∅ := Finset.Icc_eq_empty (by omega)
    simp [hemp, hN (k - n) (not_le.mp hkn)]

instance : One (PseudoDiffOp D) where one := dPow 0

@[simp] theorem dPow_zero : dPow (D := D) 0 = 1 := rfl
@[simp] theorem ofCoeff_one : ofCoeff (D := D) (1 : A) = 1 := by ext k; rfl

/-- Multiplication of integer powers `D^(m + n) = D^m * D^n`. -/
theorem dPow_add (m n : ℤ) : dPow (D := D) (m + n) = dPow m * dPow n := by
  ext k; rw [coeff_mul_dPow, coeff_dPow, coeff_dPow]
  by_cases hk : k = m + n
  · subst hk; simp
  · simp [hk, show k - n ≠ m by omega]

@[simp] theorem dPow_mul_dPow_neg (k : ℤ) : dPow (D := D) k * dPow (-k) = 1 := by
  rw [← dPow_add, add_neg_cancel, dPow_zero]

@[simp] theorem dPow_neg_mul_dPow (k : ℤ) : dPow (D := D) (-k) * dPow k = 1 := by
  rw [← dPow_add, neg_add_cancel, dPow_zero]

/-- Explicit left multiplication by `dPow m`:
`(dPow m * Q).coeff k = ∑ j ≤ M + m - k, gbinom m j • (D^[j]) (Q.coeff (k + j - m))`. -/
theorem coeff_dPow_mul (m : ℤ) (Q : PseudoDiffOp D) {M : ℤ}
    (hM : ∀ s : ℤ, M < s → Q.coeff s = 0) (k : ℤ) :
    (dPow (D := D) m * Q).coeff k =
      ∑ j ∈ Finset.range (M + m - k + 1).toNat,
        gbinom m j • (D^[j]) (Q.coeff (k + (j : ℤ) - m)) := by
  have hm : ∀ r : ℤ, m < r → (dPow (D := D) m).coeff r = 0 := fun _ hr ↦
    ite_eq_right (fun h ↦ absurd h (ne_of_gt hr))
  rw [coeff_mul_eq (dPow m) Q hm hM k]
  by_cases hkm : k - m ≤ M
  · rw [Finset.sum_eq_single m]
    · simp only [coeff_dPow, ↓reduceIte, one_mul]
      refine Finset.sum_bij (fun s _ ↦ (m + s - k).toNat) ?_ ?_ ?_ ?_
      · intro s hs; rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega
      · intro s₁ hs₁ s₂ hs₂ h; rw [Finset.mem_Icc] at hs₁ hs₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨k + (j : ℤ) - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro s hs; rw [Finset.mem_Icc] at hs
        rw [show k + ((m + s - k).toNat : ℤ) - m = s by omega]
        simp [show k ≤ m + s by omega]
    · intro r _ hrm; simp [hrm]
    · intro hm_not; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hm_not
  · have hemp1 : Finset.Icc (k - M) m = ∅ := Finset.Icc_eq_empty (by omega)
    have hemp2 : (M + m - k + 1).toNat = 0 := by omega
    simp [hemp1, hemp2]

theorem coeff_dPow_mul_ofCoeff (r : ℤ) (b : A) (k : ℤ) :
    (dPow (D := D) r * ofCoeff b).coeff k =
      if k ≤ r then gbinom r (r - k).toNat • (D^[(r - k).toNat]) b else 0 := by
  have h0 : ∀ s : ℤ, (0 : ℤ) < s → (ofCoeff (D := D) b).coeff s = 0 := fun _ hs ↦
    ite_eq_right (fun h ↦ absurd h (ne_of_gt hs))
  rw [coeff_dPow_mul r (ofCoeff b) h0 k]
  by_cases hkr : k ≤ r
  · simp only [hkr, ↓reduceIte]
    have hmem : (r - k).toNat ∈ Finset.range ((0 : ℤ) + r - k + 1).toNat :=
      Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (r - k).toNat]
    · rw [show k + ((r - k).toNat : ℤ) - r = 0 by omega]; simp
    · intro j _ hj; simp [show k + (j : ℤ) - r ≠ 0 by omega]
    · intro hnot; exact absurd hmem hnot
  · simp only [hkr, ↓reduceIte, show ((0 : ℤ) + r - k + 1).toNat = 0 by omega,
      Finset.range_zero, Finset.sum_empty]

/-- Fundamental commutation relation `D * a = a * D + D(a)` in `PseudoDiffOp D`. -/
theorem dPow_one_mul_ofCoeff (a : A) :
    dPow (D := D) 1 * ofCoeff a = ofCoeff a * dPow 1 + ofCoeff (D a) := by
  ext k
  rw [coeff_dPow_mul_ofCoeff, coeff_add, coeff_mul_dPow, coeff_ofCoeff, coeff_ofCoeff]
  by_cases hk1 : k = 1
  · subst hk1; simp
  · by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hlt : 1 < k
      · simp [show ¬ (k ≤ 1) by omega, hk0, show k - 1 ≠ 0 by omega]
      · have hg : gbinom 1 (1 - k).toNat = 0 :=
          gbinom_ofNat_eq_zero (n := 1) (j := (1 - k).toNat) (by omega)
        simp [show k ≤ 1 by omega, hg, hk0, show k - 1 ≠ 0 by omega]

/-- Explicit right multiplication by `ofCoeff a`. -/
theorem coeff_mul_ofCoeff (P : PseudoDiffOp D) {N : ℤ}
    (hN : ∀ r : ℤ, N < r → P.coeff r = 0) (a : A) (k : ℤ) :
    (P * ofCoeff (D := D) a).coeff k =
      ∑ r ∈ Finset.Icc k N,
        gbinom r (r - k).toNat • (P.coeff r * (D^[(r - k).toNat]) a) := by
  have h0 : ∀ s : ℤ, (0 : ℤ) < s → (ofCoeff (D := D) a).coeff s = 0 := fun _ hs ↦
    ite_eq_right (fun h ↦ absurd h (ne_of_gt hs))
  rw [coeff_mul_eq P (ofCoeff a) hN h0 k]; simp only [sub_zero]
  refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.mem_Icc] at hr
  rw [Finset.sum_eq_single 0]
  · simp [hr.1]
  · intro s _ hs0; simp [hs0]
  · intro h0_not; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) h0_not

private def tripleMulSum (P Q R : PseudoDiffOp D) (N_P N_Q N_R k : ℤ) : A :=
  ∑ r ∈ Finset.Icc (k - N_Q - N_R) N_P,
    ∑ s ∈ Finset.Icc (k - N_P - N_R) N_Q,
      ∑ t ∈ Finset.Icc (k - N_P - N_Q) N_R,
        ∑ j₁ ∈ Finset.range (N_P + N_Q + N_R - k + 1).toNat,
          ∑ j₂ ∈ Finset.range (N_P + N_Q + N_R - k + 1).toNat,
            if r + s + t - (j₁ : ℤ) - (j₂ : ℤ) = k then
              (gbinom (r + s - j₁) j₂ * gbinom r j₁) •
                (P.coeff r * (D^[j₁]) (Q.coeff s) * (D^[j₂]) (R.coeff t))
            else 0

private def mulTripleTerm (P Q R : PseudoDiffOp D) (u r s t k : ℤ) : A :=
  if k ≤ u + t ∧ u ≤ r + s then
    (gbinom u (u + t - k).toNat * gbinom r (r + s - u).toNat) •
      (P.coeff r * (D^[(r + s - u).toNat]) (Q.coeff s) * (D^[(u + t - k).toNat]) (R.coeff t))
  else 0

private def rMulTripleTerm (P Q R : PseudoDiffOp D) (r s t v k : ℤ) (a : ℕ) : A :=
  if k ≤ r + v ∧ v ≤ s + t then
    (gbinom r (r + v - k).toNat * (Nat.choose (r + v - k).toNat a : ℤ) *
      gbinom s (s + t - v).toNat) •
        (P.coeff r * (D^[a]) (Q.coeff s) *
          (D^[(r + v - k).toNat - a + (s + t - v).toNat]) (R.coeff t))
  else 0

private theorem coeff_mul_mul_eq_triple (P Q R : PseudoDiffOp D) {N_P N_Q N_R : ℤ}
    (hP : ∀ r : ℤ, N_P < r → P.coeff r = 0)
    (hQ : ∀ s : ℤ, N_Q < s → Q.coeff s = 0)
    (hR : ∀ t : ℤ, N_R < t → R.coeff t = 0) (k : ℤ) :
    ((P * Q) * R).coeff k = tripleMulSum P Q R N_P N_Q N_R k := by
  have hPQ : ∀ u : ℤ, N_P + N_Q < u → (P * Q).coeff u = 0 :=
    fun _ hu ↦ coeff_mul_bddAbove P Q hP hQ hu
  rw [coeff_mul_eq (P * Q) R hPQ hR k]
  simp_rw [coeff_mul_eq P Q hP hQ]
  trans (∑ u ∈ Finset.Icc (k - N_R) (N_P + N_Q), ∑ t ∈ Finset.Icc (k - N_P - N_Q) N_R,
    ∑ r ∈ Finset.Icc (k - N_Q - N_R) N_P, ∑ s ∈ Finset.Icc (k - N_P - N_R) N_Q,
      mulTripleTerm P Q R u r s t k)
  · refine Finset.sum_congr rfl fun u hu ↦ ?_; rw [Finset.mem_Icc] at hu
    rw [show Finset.Icc (k - (N_P + N_Q)) N_R = Finset.Icc (k - N_P - N_Q) N_R by congr 1; ring]
    refine Finset.sum_congr rfl fun t ht ↦ ?_; rw [Finset.mem_Icc] at ht
    by_cases hkut : k ≤ u + t
    · simp only [hkut, ↓reduceIte, Finset.sum_mul, Finset.smul_sum]
      have hsub₁ : Finset.Icc (u - N_Q) N_P ⊆ Finset.Icc (k - N_Q - N_R) N_P :=
        Finset.Icc_subset_Icc (by omega) le_rfl
      rw [Finset.sum_subset hsub₁]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.mem_Icc] at hr
        have hsub₂ : Finset.Icc (u - N_P) N_Q ⊆ Finset.Icc (k - N_P - N_R) N_Q :=
          Finset.Icc_subset_Icc (by omega) le_rfl
        rw [Finset.sum_subset hsub₂]
        · refine Finset.sum_congr rfl fun s _ ↦ ?_
          by_cases hurs : u ≤ r + s <;> simp [mulTripleTerm, hkut, hurs, mul_smul, mul_assoc]
        · intro s hs hnot; rw [Finset.mem_Icc] at hs hnot
          have hurs : ¬ (u ≤ r + s) := by omega
          simp [hurs]
      · intro r hr hnot; rw [Finset.mem_Icc] at hr hnot
        refine Finset.sum_eq_zero fun s hs ↦ ?_; rw [Finset.mem_Icc] at hs
        have hurs : ¬ (u ≤ r + s) := by omega
        simp [hurs]
    · simp [mulTripleTerm, hkut]
  unfold tripleMulSum
  trans (∑ u ∈ Finset.Icc (k - N_R) (N_P + N_Q), ∑ r ∈ Finset.Icc (k - N_Q - N_R) N_P,
    ∑ t ∈ Finset.Icc (k - N_P - N_Q) N_R, ∑ s ∈ Finset.Icc (k - N_P - N_R) N_Q,
      mulTripleTerm P Q R u r s t k)
  · refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r hr ↦ ?_
  trans (∑ u ∈ Finset.Icc (k - N_R) (N_P + N_Q), ∑ s ∈ Finset.Icc (k - N_P - N_R) N_Q,
    ∑ t ∈ Finset.Icc (k - N_P - N_Q) N_R, mulTripleTerm P Q R u r s t k)
  · refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.mem_Icc] at hr hs ht
  let J := (N_P + N_Q + N_R - k + 1).toNat
  rw [← Finset.sum_product']; unfold mulTripleTerm
  refine sum_ite_bij
    (Finset.Icc (k - N_R) (N_P + N_Q)) (Finset.range J ×ˢ Finset.range J)
    (fun u ↦ k ≤ u + t ∧ u ≤ r + s) (fun p ↦ r + s + t - (p.1 : ℤ) - (p.2 : ℤ) = k)
    (fun u ↦ (gbinom u (u + t - k).toNat * gbinom r (r + s - u).toNat) •
      (P.coeff r * (D^[(r + s - u).toNat]) (Q.coeff s) * (D^[(u + t - k).toNat]) (R.coeff t)))
    (fun p ↦ (gbinom (r + s - p.1) p.2 * gbinom r p.1) •
      (P.coeff r * (D^[p.1]) (Q.coeff s) * (D^[p.2]) (R.coeff t)))
    (fun u ↦ ((r + s - u).toNat, (u + t - k).toNat)) (fun p ↦ r + s - (p.1 : ℤ))
    (fun u _ ⟨h1, h2⟩ ↦ ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩, by omega, by omega, by
      have hu : r + s - ((r + s - u).toNat : ℤ) = u := by omega
      rw [hu]⟩)
    (fun p hp heq ↦ by
      rcases p with ⟨p1, p2⟩
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩; rw [Finset.mem_range] at hp1 hp2
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
      ext <;> dsimp <;> omega)

private theorem mul_coeff_mul_eq_triple (P Q R : PseudoDiffOp D) {N_P N_Q N_R : ℤ}
    (hP : ∀ r : ℤ, N_P < r → P.coeff r = 0)
    (hQ : ∀ s : ℤ, N_Q < s → Q.coeff s = 0)
    (hR : ∀ t : ℤ, N_R < t → R.coeff t = 0) (k : ℤ) :
    (P * (Q * R)).coeff k = tripleMulSum P Q R N_P N_Q N_R k := by
  have hQR : ∀ v : ℤ, N_Q + N_R < v → (Q * R).coeff v = 0 :=
    fun _ hv ↦ coeff_mul_bddAbove Q R hQ hR hv
  rw [coeff_mul_eq P (Q * R) hP hQR k]
  simp_rw [coeff_mul_eq Q R hQ hR, D.iterate_map_sum]
  rw [show Finset.Icc (k - (N_Q + N_R)) N_P = Finset.Icc (k - N_Q - N_R) N_P by congr 1; ring]
  unfold tripleMulSum
  refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.mem_Icc] at hr
  trans (∑ s ∈ Finset.Icc (k - N_P - N_R) N_Q, ∑ t ∈ Finset.Icc (k - N_P - N_Q) N_R,
    ∑ v ∈ Finset.Icc (k - N_P) (N_Q + N_R), ∑ a ∈ Finset.range ((r + v - k).toNat + 1),
      rMulTripleTerm P Q R r s t v k a)
  · trans (∑ v ∈ Finset.Icc (k - N_P) (N_Q + N_R), ∑ s ∈ Finset.Icc (k - N_P - N_R) N_Q,
      ∑ t ∈ Finset.Icc (k - N_P - N_Q) N_R, ∑ a ∈ Finset.range ((r + v - k).toNat + 1),
        rMulTripleTerm P Q R r s t v k a)
    · refine Finset.sum_congr rfl fun v hv ↦ ?_; rw [Finset.mem_Icc] at hv
      by_cases hkrv : k ≤ r + v
      · simp only [hkrv, ↓reduceIte, Finset.mul_sum, Finset.smul_sum]
        have hsub₁ : Finset.Icc (v - N_R) N_Q ⊆ Finset.Icc (k - N_P - N_R) N_Q :=
          Finset.Icc_subset_Icc (by omega) le_rfl
        rw [Finset.sum_subset hsub₁]
        · refine Finset.sum_congr rfl fun s hs ↦ ?_; rw [Finset.mem_Icc] at hs
          have hsub₂ : Finset.Icc (v - N_Q) N_R ⊆ Finset.Icc (k - N_P - N_Q) N_R :=
            Finset.Icc_subset_Icc (by omega) le_rfl
          rw [Finset.sum_subset hsub₂]
          · refine Finset.sum_congr rfl fun t _ ↦ ?_
            by_cases hvst : v ≤ s + t
            · simp only [hvst, ↓reduceIte, D.iterate_map_zsmul, D.iterate_mul,
                Finset.mul_sum, Finset.smul_sum, rMulTripleTerm, hkrv, and_self]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [← Function.iterate_add_apply, Nat.add_comm ((r + v - k).toNat - a),
                mul_smul_comm, nsmul_eq_mul, ← mul_assoc (P.coeff r),
                (Nat.cast_commute _ (P.coeff r)).symm.eq, mul_assoc, ← nsmul_eq_mul,
                ← natCast_zsmul, smul_smul, smul_smul]
              congr 1
              · rw [mul_assoc (gbinom r _), mul_comm (gbinom s _), ← mul_assoc (gbinom r _)]
              · exact (mul_assoc (P.coeff r) _ _).symm
            · simp [rMulTripleTerm, hvst]
          · intro t ht hnot; rw [Finset.mem_Icc] at ht hnot
            simp [show ¬ (v ≤ s + t) by omega]
        · intro s hs hnot; rw [Finset.mem_Icc] at hs hnot
          refine Finset.sum_eq_zero fun t ht ↦ ?_; rw [Finset.mem_Icc] at ht
          simp [show ¬ (v ≤ s + t) by omega]
      · simp [rMulTripleTerm, hkrv]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.mem_Icc] at hs ht
  let J := (N_P + N_Q + N_R - k + 1).toNat
  unfold rMulTripleTerm
  trans (∑ j₁ ∈ Finset.range J, ∑ j₂ ∈ Finset.range J, ∑ b ∈ Finset.range (j₂ + 1),
    if r + s + t - (j₁ : ℤ) - (j₂ : ℤ) = k then
      (gbinom r (j₁ + b) * (Nat.choose (j₁ + b) j₁ : ℤ) * gbinom s (j₂ - b)) •
        (P.coeff r * (D^[j₁]) (Q.coeff s) * (D^[j₂]) (R.coeff t))
    else 0)
  · simp_rw [Finset.sum_sigma']
    refine sum_ite_bij _ _ _ _ _ _
      (fun p ↦ ⟨p.2, ⟨(r + p.1 - k).toNat - p.2 + (s + t - p.1).toNat,
        (r + p.1 - k).toNat - p.2⟩⟩)
      (fun q ↦ ⟨k - r + (q.1 : ℤ) + (q.2.2 : ℤ), q.1⟩)
      (by
        rintro ⟨v, a⟩ hp ⟨hkrv, hvst⟩
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp ⊢
        dsimp only at hp hkrv hvst ⊢
        have ha_le : a ≤ (r + v - k).toNat := Nat.lt_succ_iff.mp hp.2
        have h1 : a + ((r + v - k).toNat - a) = (r + v - k).toNat := Nat.add_sub_of_le ha_le
        have h2 : (r + v - k).toNat - a + (s + t - v).toNat - ((r + v - k).toNat - a) =
            (s + t - v).toNat := Nat.add_sub_cancel_left _ _
        refine ⟨⟨by omega, by omega, by omega⟩, by omega, ?_, ?_⟩
        · ext
          · simp; omega
          · rfl
        · simp [h1, h2])
      (by
        rintro ⟨j₁, j₂, b⟩ hq heq
        simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
        dsimp only at hq heq ⊢
        have hb_le : b ≤ j₂ := Nat.lt_succ_iff.mp hq.2.2
        refine ⟨⟨(Finset.mem_Icc.mpr ⟨by omega, by omega⟩ :
          k - r + (j₁ : ℤ) + (b : ℤ) ∈ Finset.Icc (k - N_P) (N_Q + N_R)), by omega⟩,
          ⟨by omega, by omega⟩, ?_⟩
        ext
        · rfl
        · simp only [Sigma.mk.inj_iff, heq_eq_eq]
          exact ⟨by omega, by omega⟩)
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  by_cases heq : r + s + t - (j₁ : ℤ) - (j₂ : ℤ) = k
  · simp only [heq, ↓reduceIte]; rw [← Finset.sum_smul]; congr 1
    simp_rw [gbinom_mul_choose r j₁, mul_assoc (gbinom r j₁)]
    rw [← Finset.mul_sum, sum_range_gbinom_add (r - j₁) s j₂,
      show (r : ℤ) - (j₁ : ℤ) + s = r + s - (j₁ : ℤ) by ring, mul_comm]
  · simp [heq]

theorem mul_assoc (P Q R : PseudoDiffOp D) : (P * Q) * R = P * (Q * R) := by
  rcases P.bddAbove with ⟨N_P, hP⟩; rcases Q.bddAbove with ⟨N_Q, hQ⟩
  rcases R.bddAbove with ⟨N_R, hR⟩
  ext k; rw [coeff_mul_mul_eq_triple P Q R hP hQ hR k, mul_coeff_mul_eq_triple P Q R hP hQ hR k]

theorem one_mul (P : PseudoDiffOp D) : (1 : PseudoDiffOp D) * P = P := by
  rw [← ofCoeff_one]; ext k; rw [coeff_ofCoeff_mul]; simp

theorem mul_one (P : PseudoDiffOp D) : P * (1 : PseudoDiffOp D) = P := by
  ext k; change (P * dPow 0).coeff k = P.coeff k; rw [coeff_mul_dPow, sub_zero]

theorem mul_add (P Q R : PseudoDiffOp D) : P * (Q + R) = P * Q + P * R := by
  rcases P.bddAbove with ⟨N, hN⟩; rcases (Q + R).bddAbove with ⟨M₁, hM₁⟩
  rcases Q.bddAbove with ⟨M₂, hM₂⟩; rcases R.bddAbove with ⟨M₃, hM₃⟩
  let M := max M₁ (max M₂ M₃)
  ext k
  rw [coeff_add,
    coeff_mul_eq P (Q + R) hN (M := M) (fun s hs ↦ hM₁ s (lt_of_le_of_lt (le_max_left _ _) hs)) k,
    coeff_mul_eq P Q hN (M := M)
      (fun s hs ↦ hM₂ s (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hs)) k,
    coeff_mul_eq P R hN (M := M)
      (fun s hs ↦ hM₃ s (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hs)) k]
  simp only [coeff_add, D.iterate_map_add, _root_.mul_add, smul_add]
  simp_rw [ite_add_zero, Finset.sum_add_distrib]

theorem add_mul (P Q R : PseudoDiffOp D) : (P + Q) * R = P * R + Q * R := by
  rcases (P + Q).bddAbove with ⟨N₁, hN₁⟩; rcases P.bddAbove with ⟨N₂, hN₂⟩
  rcases Q.bddAbove with ⟨N₃, hN₃⟩; rcases R.bddAbove with ⟨M, hM⟩
  let N := max N₁ (max N₂ N₃)
  ext k
  rw [coeff_add,
    coeff_mul_eq (P + Q) R (N := N) (fun r hr ↦ hN₁ r (lt_of_le_of_lt (le_max_left _ _) hr)) hM k,
    coeff_mul_eq P R (N := N)
      (fun r hr ↦ hN₂ r (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hr)) hM k,
    coeff_mul_eq Q R (N := N)
      (fun r hr ↦ hN₃ r (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hr)) hM k]
  simp only [coeff_add, _root_.add_mul, smul_add]
  simp_rw [ite_add_zero, Finset.sum_add_distrib]

theorem zero_mul (P : PseudoDiffOp D) : (0 : PseudoDiffOp D) * P = 0 := by
  rw [← ofCoeff_zero]; ext k; rw [coeff_ofCoeff_mul]; simp

theorem mul_zero (P : PseudoDiffOp D) : P * (0 : PseudoDiffOp D) = 0 := by
  rcases P.bddAbove with ⟨N, hN⟩; ext k
  rw [coeff_mul_eq P 0 hN (M := 0) (fun _ _ ↦ rfl) k, coeff_zero]
  refine Finset.sum_eq_zero fun _ _ ↦ ?_
  refine Finset.sum_eq_zero fun _ _ ↦ by simp

instance : NatCast (PseudoDiffOp D) where natCast n := ofCoeff (n : A)
instance : IntCast (PseudoDiffOp D) where intCast z := ofCoeff (z : A)
noncomputable instance : Pow (PseudoDiffOp D) ℕ where pow P n := npowRec n P

noncomputable instance : Ring (PseudoDiffOp D) where
  mul_assoc := mul_assoc; one_mul := one_mul; mul_one := mul_one
  npow := npowRec; npow_zero _ := rfl; npow_succ _ _ := rfl
  left_distrib := mul_add; right_distrib := add_mul; zero_mul := zero_mul; mul_zero := mul_zero
  natCast_zero := by change ofCoeff ((0 : ℕ) : A) = 0; simp
  natCast_succ n := by
    change ofCoeff ((n + 1 : ℕ) : A) = ofCoeff (n : A) + 1
    rw [Nat.cast_succ, ofCoeff_add, ofCoeff_one]
  intCast_ofNat n := by change ofCoeff ((n : ℤ) : A) = ofCoeff (n : A); simp
  intCast_negSucc n := by
    change ofCoeff (Int.negSucc n : A) = -ofCoeff ((n + 1 : ℕ) : A)
    rw [Int.cast_negSucc, ofCoeff_neg]

/-- Canonical ring homomorphism `A →+* PseudoDiffOp D` sending `a` to `a * D^0`. -/
def ofCoeffRingHom : A →+* PseudoDiffOp D where
  toFun := ofCoeff; map_one' := ofCoeff_one; map_zero' := ofCoeff_zero; map_add' := ofCoeff_add
  map_mul' a b := by ext k; rw [coeff_ofCoeff_mul, coeff_ofCoeff, coeff_ofCoeff]; split_ifs <;> simp

@[simp] theorem coe_ofCoeffRingHom : ⇑(ofCoeffRingHom (D := D)) = ofCoeff := rfl

theorem ofCoeff_mul_ofCoeff (a b : A) :
    ofCoeff (D := D) a * ofCoeff b = ofCoeff (a * b) :=
  (ofCoeffRingHom.map_mul a b).symm

/-- When `D` is `R`-linear (`∀ r a, D (r • a) = r • D a`), `PseudoDiffOp D` is an `R`-algebra. -/
@[instance_reducible]
noncomputable def algebraOfLinear {R : Type*} [CommSemiring R] [Algebra R A]
    (hlin : ∀ (r : R) (a : A), D (r • a) = r • D a) : Algebra R (PseudoDiffOp D) where
  algebraMap := ofCoeffRingHom.comp (algebraMap R A)
  commutes' r P := by
    rcases P.bddAbove with ⟨N, hN⟩
    have hD_alg : ∀ j : ℕ, (D^[j + 1]) (algebraMap R A r) = 0 := by
      intro j; induction j with
      | zero =>
        rw [Function.iterate_one, Algebra.algebraMap_eq_smul_one, hlin, D.map_one, smul_zero]
      | succ j ih => rw [Function.iterate_succ_apply', ih, map_zero]
    ext k
    rw [RingHom.coe_comp, Function.comp_apply, coe_ofCoeffRingHom,
      coeff_ofCoeff_mul, coeff_mul_ofCoeff P hN]
    by_cases hkN : k ≤ N
    · rw [Finset.sum_eq_single k]
      · rw [show (k - k).toNat = 0 by omega]; simp [Algebra.commutes]
      · intro s hs hsk; rw [Finset.mem_Icc] at hs
        obtain ⟨j, hj⟩ : ∃ j : ℕ, (s - k).toNat = j + 1 :=
          Nat.exists_eq_succ_of_ne_zero (by omega)
        simp [hj, hD_alg j]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hkN⟩) hnot
    · have hemp : Finset.Icc k N = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hemp, hN k (not_le.mp hkN)]
  smul_def' r P := by ext k; simp [RingHom.coe_comp, Algebra.smul_def]

noncomputable instance {R : Type*} [CommSemiring R] [Algebra R A]
    [Fact (∀ (r : R) (a : A), D (r • a) = r • D a)] :
    Algebra R (PseudoDiffOp D) :=
  algebraOfLinear Fact.out

/-- Canonical `R`-algebra embedding `A →ₐ[R] PseudoDiffOp D` when `D` is `R`-linear. -/
noncomputable def ofCoeffAlgHom {R : Type*} [CommSemiring R] [Algebra R A]
    (hlin : ∀ (r : R) (a : A), D (r • a) = r • D a) :
    @AlgHom R A (PseudoDiffOp D) _ _ _ _ (algebraOfLinear hlin) :=
  @AlgHom.mk R A (PseudoDiffOp D) _ _ _ _ (algebraOfLinear hlin) ofCoeffRingHom (fun _ ↦ rfl)

end MulRing

/-! #### Closure & Conjugation Properties of Projections -/

section Projections

variable {A : Type*} [Ring A] {D : RingDerivation A}

/-- Differential operators `(P)_+` are closed under multiplication. -/
theorem posPart_mul_posPart (P Q : PseudoDiffOp D) :
    posPart (posPart P * posPart Q) = posPart P * posPart Q := by
  rcases (posPart P).bddAbove with ⟨N, hN⟩; rcases (posPart Q).bddAbove with ⟨M, hM⟩
  ext k; rw [coeff_posPart]
  split_ifs with hk
  · rfl
  · symm
    rw [coeff_mul_eq (posPart P) (posPart Q) hN hM k]
    apply Finset.sum_eq_zero; intro r _
    apply Finset.sum_eq_zero; intro s _
    by_cases hr : 0 ≤ r
    · by_cases hs : 0 ≤ s
      · have hg : gbinom r (r + s - k).toNat = 0 := by
          rw [show r = (r.toNat : ℤ) from (Int.toNat_of_nonneg hr).symm]
          exact gbinom_ofNat_eq_zero (by omega)
        simp [hg]
      · simp [hs]
    · simp [hr]

/-- The product of two strictly negative operators has strictly negative order. -/
theorem negPart_mul_negPart (P Q : PseudoDiffOp D) :
    posPart (negPart P * negPart Q) = 0 := by
  ext k; rw [coeff_posPart, coeff_zero]
  split_ifs with hk
  · exact coeff_mul_bddAbove (negPart P) (negPart Q) (N := -1) (M := -1)
      (fun r hr ↦ by simp [show ¬ (r < 0) by omega])
      (fun s hs ↦ by simp [show ¬ (s < 0) by omega]) (by omega)
  · rfl

theorem coeff_dPow_one_mul_dPow_neg_one (P : PseudoDiffOp D) (k : ℤ) :
    (dPow (D := D) 1 * P * dPow (-1)).coeff k = P.coeff k + D (P.coeff (k + 1)) := by
  rcases P.bddAbove with ⟨M, hM⟩
  rw [coeff_mul_dPow, coeff_dPow_mul 1 P hM,
    show (M + 1 - (k - -1) + 1).toNat = (M - k + 1).toNat by omega]
  by_cases hMk : M < k
  · simp [show (M - k + 1).toNat = 0 by omega, hM k hMk, hM (k + 1) (by omega)]
  · have hle : k ≤ M := not_lt.mp hMk
    rw [show (M - k + 1).toNat = (M - k).toNat + 1 by omega]
    rcases eq_or_lt_of_le hle with hEq | hlt
    · rw [show (M - k).toNat = 0 by omega]; simp [hM (k + 1) (by omega)]
    · rw [show (M - k).toNat = (M - k - 1).toNat + 1 by omega,
        Finset.sum_range_succ', Finset.sum_range_succ',
        show k - -1 + (0 : ℕ) - 1 = k by ring,
        show k - -1 + ((0 + 1 : ℕ) : ℤ) - 1 = k + 1 by push_cast; ring]
      simp only [Nat.zero_add, gbinom_zero, one_smul, Function.iterate_zero, id_eq,
        gbinom_one, Function.iterate_one]
      rw [add_assoc, add_comm (D (P.coeff (k + 1)))]
      refine add_eq_right.mpr (Finset.sum_eq_zero fun j _ ↦ ?_)
      have hg : gbinom 1 (j + 1 + 1) = 0 :=
        gbinom_ofNat_eq_zero (n := 1) (j := j + 1 + 1) (by omega)
      simp [hg]

/-- Conjugation projection identity `(D P D⁻¹)_+ = D (P)_+ D⁻¹ - D(P_0) D⁻¹`
used in the BKP reduction analysis (Section 6.2, Proposition 6.1). -/
theorem posPart_conj_dPow_one (P : PseudoDiffOp D) :
    posPart (dPow (D := D) 1 * P * dPow (-1)) =
      dPow 1 * posPart P * dPow (-1) - ofCoeff (D (constTerm P)) * dPow (-1) := by
  ext k
  rw [coeff_posPart, coeff_dPow_one_mul_dPow_neg_one, coeff_sub,
    coeff_dPow_one_mul_dPow_neg_one, coeff_mul_dPow, coeff_posPart, coeff_posPart,
    coeff_ofCoeff, constTerm, show k - -1 = k + 1 by ring]
  by_cases hk0 : 0 ≤ k
  · simp [hk0, show 0 ≤ k + 1 by omega, show k + 1 ≠ 0 by omega]
  · by_cases hkm1 : k = -1
    · subst hkm1; simp
    · simp [hk0, show ¬ (0 ≤ k + 1) by omega, show k + 1 ≠ 0 by omega]

end Projections

end PseudoDiffOp

end Papers.arxiv_2601_17105
