module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Miroslav Kolařík, Helmut
   Länger, "Lattices and semilattices derived from commutative rings of characteristic 2
   satisfying the identity $x^{2^n}\approx x$", arXiv:2607.07323,
   https://arxiv.org/abs/2607.07323. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Order.BooleanAlgebra.Defs

import Mathlib.Algebra.Ring.Basic
import Mathlib.Order.Lattice
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# General Construction of Distributive Lattices and Boolean Algebras from Rings of Characteristic 2

This module formalizes Section 2 ("The general construction") of Chajda, Kolařík, and Länger
(`arXiv:2607.07323`), along with the variety $\mathcal V_n$ of unitary commutative rings of
characteristic $2$ satisfying $x^{2^n} = x$.

## Main declarations

* `IsCharTwo`: predicate asserting `∀ x : R, x + x = 0`.
* `IsDistributiveOp`: predicate asserting left additivity
  `∀ x y z : R, op (x + y) z = op x z + op y z`.
* `posPow`: positive integer powers `x ^ m` (`m ≥ 1`) in a non-unital semiring.
* `derivedSup`: the derived join operation `x ∨ y = x + y + (x ∧ y)`.
* `derivedDistribLattice`: Theorem 2.1(i), constructing a `DistribLattice R` from an idempotent,
  commutative, associative operation `∧` that distributes over `+` in a ring of characteristic $2$.
* `derivedBooleanAlgebra`: Theorem 2.1(ii), extending `derivedDistribLattice` to a
  `BooleanAlgebra R` with `x' = x + 1`, `⊥ = 0`, and `⊤ = 1` when `R` is unitary and `x ∧ 1 = x`.
* `charTwo_of_pow_two_mul_eq_self`: the observation that every unitary ring satisfying
  $x^{2m} = x$ for some $m \ge 1$ has characteristic $2$.
* `IsCharTwoPowRing`: non-unital commutative rings of characteristic $2$ satisfying $x^{2^n} = x$.
* `InVarietyV`: the variety $\mathcal V_n$ of unitary commutative rings of characteristic $2$
  satisfying $x^{2^n} = x$.

## Source correspondence

* Section 2, Definitions & Frobenius remark (`Cha_Kol_Lae_Rings.tex`, lines 85–92):
  `IsCharTwo`, `IsDistributiveOp`, `add_posPow_two_pow_of_isCharTwo`.
* Theorem 2.1 (`\label{th1}`, `Cha_Kol_Lae_Rings.tex`, lines 93–122):
  `derivedSup`, `derivedDistribLattice`, `derivedBooleanAlgebra`.
* Section 2, Observation (`Cha_Kol_Lae_Rings.tex`, line 124):
  `charTwo_of_pow_two_mul_eq_self`.
* Section 3 & Section 4 standing ring classes (`Cha_Kol_Lae_Rings.tex`, lines 128, 261):
  `IsCharTwoPowRing`, `InVarietyV`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07323

/-- A ring `(R, +, ·)` is of characteristic `2` if it satisfies the identity `x + x = 0`. -/
@[expose] def IsCharTwo (R : Type*) [Add R] [Zero R] : Prop :=
  ∀ x : R, x + x = 0

@[simp]
theorem isCharTwo_iff {R : Type*} [Add R] [Zero R] :
    IsCharTwo R ↔ ∀ x : R, x + x = 0 :=
  Iff.rfl

/-- A binary operation `op` on `R` is distributive with respect to `+` (on the left) if
`(x + y) op z = (x op z) + (y op z)` for all `x, y, z : R`. -/
@[expose] def IsDistributiveOp (R : Type*) [Add R] (op : R → R → R) : Prop :=
  ∀ x y z : R, op (x + y) z = op x z + op y z

@[simp]
theorem isDistributiveOp_iff {R : Type*} [Add R] (op : R → R → R) :
    IsDistributiveOp R op ↔ ∀ x y z : R, op (x + y) z = op x z + op y z :=
  Iff.rfl

/-- Given a binary operation `inf` on an additive type `R`, the derived join operation is
`derivedSup inf x y = x + y + inf x y`. -/
@[expose] def derivedSup {R : Type*} [Add R] (inf : R → R → R) (x y : R) : R :=
  x + y + inf x y

theorem derivedSup_def {R : Type*} [Add R] (inf : R → R → R) (x y : R) :
    derivedSup inf x y = x + y + inf x y :=
  rfl

/-- Positive integer power `x ^ m` (`m ≥ 1`) in a non-unital semiring `R`, with `posPow x 0 = 0`. -/
@[expose] def posPow {R : Type*} [NonUnitalSemiring R] (x : R) : ℕ → R
  | 0 => 0
  | n + 1 => Nat.rec x (fun _ acc => acc * x) n

section PosPow

variable {R : Type*} [NonUnitalSemiring R]

@[simp]
theorem posPow_zero (x : R) : posPow x 0 = 0 :=
  rfl

@[simp]
theorem posPow_one (x : R) : posPow x 1 = x :=
  rfl

@[simp]
theorem posPow_two (x : R) : posPow x 2 = x * x :=
  rfl

theorem posPow_succ_of_pos (x : R) {m : ℕ} (hm : 0 < m) :
    posPow x (m + 1) = posPow x m * x := by
  cases m with
  | zero => omega
  | succ k => rfl

theorem posPow_add_of_pos (x : R) {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    posPow x (m + k) = posPow x m * posPow x k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [posPow_one]
      exact posPow_succ_of_pos x hm
    | succ k' =>
      have hk1 : 0 < k' + 1 := Nat.succ_pos k'
      have hmk : 0 < m + (k' + 1) := Nat.add_pos_left hm (k' + 1)
      rw [← Nat.add_assoc, posPow_succ_of_pos x hmk, ih hk1, posPow_succ_of_pos x hk1, mul_assoc]

theorem posPow_mul_of_pos (x : R) {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    posPow x (m * k) = posPow (posPow x m) k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have hk1 : 0 < k' + 1 := Nat.succ_pos k'
      rw [Nat.mul_succ, posPow_add_of_pos x (Nat.mul_pos hm hk1) hm, ih hk1,
        posPow_succ_of_pos _ hk1]

theorem posPow_eq_pow {S : Type*} [Semiring S] (x : S) {m : ℕ} (hm : 0 < m) :
    posPow x m = x ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      have hm1 : 0 < m' + 1 := Nat.succ_pos m'
      rw [posPow_succ_of_pos x hm1, ih hm1]
      exact (pow_succ x (m' + 1)).symm

end PosPow

section CharTwoArithmetic

variable {R : Type*} [NonUnitalRing R]

/-- In a ring of characteristic `2`, adding an element to itself yields `0`. -/
theorem add_self_eq_zero (hchar : IsCharTwo R) (x : R) : x + x = 0 :=
  hchar x

/-- In a ring of characteristic `2`, negation is the identity: `-x = x`. -/
theorem neg_eq_self_of_isCharTwo (hchar : IsCharTwo R) (x : R) : -x = x := by
  have h : -x + (x + x) = -x + 0 := congrArg (-x + ·) (hchar x)
  rwa [← add_assoc, neg_add_cancel, zero_add, add_zero, eq_comm] at h

/-- In a ring of characteristic `2`, subtraction coincides with addition: `x - y = x + y`. -/
theorem sub_eq_add_of_isCharTwo (hchar : IsCharTwo R) (x y : R) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_self_of_isCharTwo hchar]

/-- In a ring of characteristic `2`, `x + y = 0` iff `x = y`. -/
theorem add_eq_zero_iff_eq_of_isCharTwo (hchar : IsCharTwo R) (x y : R) :
    x + y = 0 ↔ x = y := by
  rw [← sub_eq_add_of_isCharTwo hchar, sub_eq_zero]

/-- In a ring of characteristic `2`, `x + y + y = x`. -/
theorem add_add_cancel_right_of_isCharTwo (hchar : IsCharTwo R) (x y : R) :
    x + y + y = x := by
  rw [add_assoc, hchar y, add_zero]

/-- Right distributivity of a commutative operation that is distributive with respect to `+`. -/
theorem isDistributiveOp_right {op : R → R → R} (hcomm : ∀ x y, op x y = op y x)
    (hdistrib : IsDistributiveOp R op) (x y z : R) :
    op x (y + z) = op x y + op x z := by
  rw [hcomm, hdistrib, hcomm y x, hcomm z x]

end CharTwoArithmetic

section FrobeniusRemark

variable {R : Type*} [NonUnitalCommRing R]

/-- Squaring is additive in a commutative ring of characteristic `2`:
`(x + y) * (x + y) = x * x + y * y`. -/
theorem add_posPow_two_of_isCharTwo (hchar : IsCharTwo R) (x y : R) :
    posPow (x + y) 2 = posPow x 2 + posPow y 2 := by
  have h1 : (x + y) * (x + y) = x * x + (x * y + x * y) + y * y := by
    rw [mul_add, add_mul, add_mul, mul_comm y x]
    abel
  simp only [posPow_two]
  rw [h1, hchar (x * y), add_zero]

/-- Section 2 Frobenius identity: in a commutative ring of characteristic `2`,
`(x + y)^(2^k) = x^(2^k) + y^(2^k)` for every `k : ℕ`. -/
theorem add_posPow_two_pow_of_isCharTwo (hchar : IsCharTwo R) (x y : R) (k : ℕ) :
    posPow (x + y) (2 ^ k) = posPow x (2 ^ k) + posPow y (2 ^ k) := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    have h2k : 0 < 2 ^ k := Nat.two_pow_pos k
    have h2 : (0 : ℕ) < 2 := Nat.zero_lt_two
    rw [pow_succ', posPow_mul_of_pos _ h2 h2k, posPow_mul_of_pos _ h2 h2k,
      posPow_mul_of_pos _ h2 h2k, add_posPow_two_of_isCharTwo hchar]
    exact ih (posPow x 2) (posPow y 2)

end FrobeniusRemark

section GeneralConstruction

variable {R : Type*} [NonUnitalRing R]

/-- Commutativity of `derivedSup inf` when `inf` is commutative (Theorem 2.1(i)). -/
theorem derivedSup_comm {inf : R → R → R} (hcomm : ∀ x y, inf x y = inf y x) (a b : R) :
    derivedSup inf a b = derivedSup inf b a := by
  simp only [derivedSup_def]
  rw [add_comm a b, hcomm a b]

/-- Associativity of `derivedSup inf` when `inf` is commutative, associative, and distributive
over `+` in a ring of characteristic `2` (Theorem 2.1(i)). -/
theorem derivedSup_assoc {inf : R → R → R}
    (hcomm : ∀ x y, inf x y = inf y x)
    (hassoc : ∀ x y z, inf (inf x y) z = inf x (inf y z))
    (hdistrib : IsDistributiveOp R inf) (a b c : R) :
    derivedSup inf (derivedSup inf a b) c = derivedSup inf a (derivedSup inf b c) := by
  have hdistR := isDistributiveOp_right hcomm hdistrib
  simp only [derivedSup_def]
  rw [hdistrib (a + b) (inf a b) c, hdistrib a b c]
  rw [hdistR a (b + c) (inf b c), hdistR a b c, hassoc a b c]
  abel

/-- First absorption law `(a ∨ b) ∧ a = a` in Theorem 2.1(i). -/
theorem derivedSup_inf_self (hchar : IsCharTwo R) {inf : R → R → R}
    (hidem : ∀ x, inf x x = x) (hcomm : ∀ x y, inf x y = inf y x)
    (hassoc : ∀ x y z, inf (inf x y) z = inf x (inf y z))
    (hdistrib : IsDistributiveOp R inf) (a b : R) :
    inf (derivedSup inf a b) a = a := by
  simp only [derivedSup_def]
  rw [hdistrib (a + b) (inf a b) a, hdistrib a b a, hidem a]
  have haba : inf (inf a b) a = inf a b := by
    rw [hcomm a b, hassoc b a a, hidem a, hcomm b a]
  rw [haba, hcomm b a]
  exact add_add_cancel_right_of_isCharTwo hchar a (inf a b)

/-- Second absorption law `(a ∧ b) ∨ a = a` in Theorem 2.1(i). -/
theorem inf_derivedSup_self (hchar : IsCharTwo R) {inf : R → R → R}
    (hidem : ∀ x, inf x x = x) (hcomm : ∀ x y, inf x y = inf y x)
    (hassoc : ∀ x y z, inf (inf x y) z = inf x (inf y z)) (a b : R) :
    derivedSup inf (inf a b) a = a := by
  simp only [derivedSup_def]
  have haba : inf (inf a b) a = inf a b := by
    rw [hcomm a b, hassoc b a a, hidem a, hcomm b a]
  rw [haba, add_comm (inf a b) a]
  exact add_add_cancel_right_of_isCharTwo hchar a (inf a b)

/-- Distributivity law `(a ∨ b) ∧ c = (a ∧ c) ∨ (b ∧ c)` in Theorem 2.1(i). -/
theorem derivedSup_inf_distrib_right {inf : R → R → R}
    (hidem : ∀ x, inf x x = x) (hcomm : ∀ x y, inf x y = inf y x)
    (hassoc : ∀ x y z, inf (inf x y) z = inf x (inf y z))
    (hdistrib : IsDistributiveOp R inf) (a b c : R) :
    inf (derivedSup inf a b) c = derivedSup inf (inf a c) (inf b c) := by
  simp only [derivedSup_def]
  rw [hdistrib (a + b) (inf a b) c, hdistrib a b c]
  have habc : inf (inf a b) c = inf (inf a c) (inf b c) := by
    calc
      inf (inf a b) c = inf (inf a b) (inf c c) := by rw [hidem c]
      _ = inf a (inf b (inf c c)) := hassoc a b (inf c c)
      _ = inf a (inf (inf b c) c) := by rw [hassoc b c c]
      _ = inf a (inf c (inf b c)) := by rw [hcomm (inf b c) c]
      _ = inf (inf a c) (inf b c) := (hassoc a c (inf b c)).symm
  rw [habc]

/-- **Theorem 2.1(i)**: Let `R` be a (not necessarily unitary) ring of
characteristic `2`, and let `∧` be an idempotent, commutative, and associative binary operation
on `R` that is distributive with respect to `+`. Defining `x ∨ y := x + y + (x ∧ y)` equips `R`
with a `DistribLattice` structure. -/
@[instance_reducible]
def derivedDistribLattice (hchar : IsCharTwo R) (inf : R → R → R)
    (hidem : ∀ x, inf x x = x) (hcomm : ∀ x y, inf x y = inf y x)
    (hassoc : ∀ x y z, inf (inf x y) z = inf x (inf y z))
    (hdistrib : IsDistributiveOp R inf) : DistribLattice R :=
  let hlat : Lattice R := @Lattice.mk' R ⟨derivedSup inf⟩ ⟨inf⟩
    (derivedSup_comm hcomm)
    (derivedSup_assoc hcomm hassoc hdistrib)
    hcomm
    hassoc
    (fun a b => by
      change derivedSup inf a (inf a b) = a
      rw [derivedSup_comm hcomm]
      exact inf_derivedSup_self hchar hidem hcomm hassoc a b)
    (fun a b => by
      change inf a (derivedSup inf a b) = a
      rw [hcomm]
      exact derivedSup_inf_self hchar hidem hcomm hassoc hdistrib a b)
  @DistribLattice.ofInfSupLe R hlat fun a b c => le_of_eq <| by
    change inf a (derivedSup inf b c) = derivedSup inf (inf a b) (inf a c)
    rw [hcomm a (derivedSup inf b c), derivedSup_inf_distrib_right hidem hcomm hassoc hdistrib,
      hcomm b a, hcomm c a]

end GeneralConstruction

section UnitaryBooleanAlgebra

variable {R : Type*} [Ring R]

/-- Complement join law `a ∨ (a + 1) = 1` in Theorem 2.1(ii). -/
theorem derivedSup_add_one_self (hchar : IsCharTwo R) {inf : R → R → R}
    (hidem : ∀ x, inf x x = x) (hcomm : ∀ x y, inf x y = inf y x)
    (hdistrib : IsDistributiveOp R inf) (hinf_one : ∀ x, inf x 1 = x) (a : R) :
    derivedSup inf a (a + 1) = 1 := by
  have hdistR := isDistributiveOp_right hcomm hdistrib
  simp only [derivedSup_def]
  rw [hdistR a a 1, hidem a, hinf_one a]
  calc
    a + (a + 1) + (a + a) = (a + a) + 1 + (a + a) := by abel
    _ = 0 + 1 + 0 := by rw [hchar a]
    _ = 1 := by rw [zero_add, add_zero]

/-- Complement meet law `a ∧ (a + 1) = 0` in Theorem 2.1(ii). -/
theorem inf_add_one_self (hchar : IsCharTwo R) {inf : R → R → R}
    (hidem : ∀ x, inf x x = x) (hcomm : ∀ x y, inf x y = inf y x)
    (hdistrib : IsDistributiveOp R inf) (hinf_one : ∀ x, inf x 1 = x) (a : R) :
    inf a (a + 1) = 0 := by
  have hdistR := isDistributiveOp_right hcomm hdistrib
  rw [hdistR a a 1, hidem a, hinf_one a, hchar a]

/-- **Theorem 2.1(ii)**: Under the hypotheses of Theorem 2.1(i), if `R` is
unitary (`Ring R`), `x ∧ 1 = x` for all `x : R`, and `x' := x + 1`, then `(R, ∨, ∧, ', 0, 1)`
is a `BooleanAlgebra`. -/
@[instance_reducible]
def derivedBooleanAlgebra (hchar : IsCharTwo R) (inf : R → R → R)
    (hidem : ∀ x, inf x x = x) (hcomm : ∀ x y, inf x y = inf y x)
    (hassoc : ∀ x y z, inf (inf x y) z = inf x (inf y z))
    (hdistrib : IsDistributiveOp R inf) (hinf_one : ∀ x, inf x 1 = x) : BooleanAlgebra R :=
  let hdist := derivedDistribLattice hchar inf hidem hcomm hassoc hdistrib
  { hdist with
    compl := fun x => x + 1
    top := 1
    bot := 0
    inf_compl_le_bot := fun x => by
      change inf x (x + 1) ≤ 0
      rw [inf_add_one_self hchar hidem hcomm hdistrib hinf_one x]
    top_le_sup_compl := fun x => by
      change (1 : R) ≤ derivedSup inf x (x + 1)
      rw [derivedSup_add_one_self hchar hidem hcomm hdistrib hinf_one x]
    le_top := fun a => by
      change derivedSup inf a 1 = 1
      simp only [derivedSup_def, hinf_one a]
      calc
        a + 1 + a = (a + a) + 1 := by abel
        _ = 0 + 1 := by rw [hchar a]
        _ = 1 := zero_add 1
    bot_le := fun a => by
      change derivedSup inf 0 a = a
      simp only [derivedSup_def]
      have h0 : inf 0 a = 0 := by
        have h := hdistrib 0 0 a
        rw [zero_add] at h
        have hsub : inf 0 a + inf 0 a = inf 0 a + 0 := by
          rw [← h, add_zero]
        exact add_left_cancel hsub
      rw [h0, zero_add, add_zero] }

/-- **Section 2 Observation**: Every unitary ring `R` satisfying the identity `x ^ (2 * m) = x`
for some positive integer `m` (`0 < m`) has characteristic `2`. -/
theorem charTwo_of_pow_two_mul_eq_self {m : ℕ} (hm : 0 < m)
    (hpow : ∀ x : R, x ^ (2 * m) = x) : IsCharTwo R := by
  cases m with
  | zero => omega
  | succ k =>
    intro x
    have hneg : (-1 : R) ^ (2 * (k + 1)) = 1 := by
      rw [pow_mul, neg_one_sq, one_pow]
    have h1 : (-1 : R) = 1 := (hpow (-1)).symm.trans hneg
    have htwo : (1 : R) + 1 = 0 := by
      calc
        (1 : R) + 1 = (-1 : R) + 1 := by rw [h1]
        _ = 0 := neg_add_cancel 1
    calc
      x + x = (1 + 1) * x := by rw [add_mul, one_mul]
      _ = 0 * x := by rw [htwo]
      _ = 0 := zero_mul x

end UnitaryBooleanAlgebra

section VarietyDefinitions

/-- Standing ring class of Section 3: a (not necessarily unitary) commutative ring `R` of
characteristic `2` satisfying `x ^ (2 ^ n) = x` for all `x : R`. -/
@[expose] def IsCharTwoPowRing (n : ℕ) (R : Type*) [NonUnitalCommRing R] : Prop :=
  IsCharTwo R ∧ ∀ x : R, posPow x (2 ^ n) = x

/-- The variety `𝒱_n` of unitary commutative rings of characteristic `2` satisfying
`x ^ (2 ^ n) = x` for all `x : R` (Section 3, p. 4). -/
@[expose] def InVarietyV (n : ℕ) (R : Type*) [CommRing R] : Prop :=
  IsCharTwo R ∧ ∀ x : R, x ^ (2 ^ n) = x

theorem inVarietyV_toIsCharTwoPowRing {n : ℕ} {R : Type*} [CommRing R]
    (hR : InVarietyV n R) : IsCharTwoPowRing n R := by
  refine ⟨hR.1, fun x => ?_⟩
  rw [posPow_eq_pow x (Nat.two_pow_pos n)]
  exact hR.2 x

theorem inVarietyV_of_pow_eq_self {n : ℕ} (hn : 0 < n) {R : Type*} [CommRing R]
    (hpow : ∀ x : R, x ^ (2 ^ n) = x) : InVarietyV n R := by
  refine ⟨?_, hpow⟩
  have hmul : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k => rw [Nat.add_sub_cancel, pow_succ']
  exact charTwo_of_pow_two_mul_eq_self (Nat.two_pow_pos (n - 1)) (fun x => hmul ▸ hpow x)

end VarietyDefinitions

end Papers.arxiv_2607_07323
