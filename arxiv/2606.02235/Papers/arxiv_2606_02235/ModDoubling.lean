module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Schrottenloher, "Optimized Point
   Addition Circuits for Elliptic Curve Discrete Logarithms", arXiv:2606.02235,
   https://arxiv.org/abs/2606.02235. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02235.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4: Exact, Non-Exact, and Pseudo-Mersenne Modular Doubling (`arXiv:2606.02235`)

Formalizes the three modular doubling circuits of Section 4 (`sec:approxarith`,
`main.tex:529-572`) of André Schrottenloher, *Optimized Point Addition Circuits for Elliptic
Curve Discrete Logarithms* (`arXiv:2606.02235`):

- **Algorithm 5 (`algo:doubling`, `main.tex:532-543`)**: exact modular doubling circuit from
  Roetteler et al. (2017) on `(x_reg, anc1, anc2)` (`n + 2` qubits), proved 100% exact on all
  $0 \le x < q < 2^n$ for every odd modulus $q$.
- **Algorithm 6 (`algo:doubling-efficient`, `main.tex:547-558`)**: non-exact modular doubling
  for any odd modulus $q < 2^n$ using a `padding`-MSB comparison (`q_msbs = q / 2^(n - padding)`),
  proved exact outside the boundary window $\lfloor q/2^s \rfloor 2^s \le 2x < q$, exact for all
  inputs when `padding = n`, and failing on at most `2 ^ (n - padding)` inputs (in fact at most
  `q % 2^s / 2 + 1`, giving failure probability $\le 2^{-\text{padding}}$ when $2^{n-1} \le q$).
- **Algorithm 7 (`algo:doubling-special`, `main.tex:562-571`)**: pseudo-Mersenne modular doubling
  for $q = 2^n - f$ on `(x_reg, anc1)` (`n + 1` qubits, saving one ancilla qubit), adding $f$
  into the bottom `lsbs` bits when `anc1 = true`, proved exact whenever $2x < q$ or
  ($2^n \le 2x$ and $(2x \bmod 2^{\text{lsbs}}) + f < 2^{\text{lsbs}}$), with an explicit
  cardinality upper bound on failing inputs in `Finset.range q`.

Every circuit is built 1-to-1 from its elementary reversible steps (`Equiv.Perm`) and lifted to
a genuine quantum unitary operator (`statePermUnitary`) on `EuclideanSpace ℂ _`.

## Main definitions

* `Papers.arxiv_2606_02235.exactModDoublePerm`, `exactModDoubleUnitary`: Algorithm 5.
* `Papers.arxiv_2606_02235.efficientModDoublePerm`, `efficientModDoubleUnitary`: Algorithm 6.
* `Papers.arxiv_2606_02235.pseudoMersenneModDoublePerm`, `pseudoMersenneModDoubleUnitary`:
  Algorithm 7.

## Main results

* `Papers.arxiv_2606_02235.exactModDouble_correct`: unconditional exactness of Algorithm 5.
* `Papers.arxiv_2606_02235.efficientModDouble_correct`,
  `efficientModDouble_exact_of_full_padding`, `efficientModDouble_fail_card_le`: exactness
  region and failure-count bound for Algorithm 6.
* `Papers.arxiv_2606_02235.pseudoMersenneModDouble_correct`,
  `pseudoMersenneModDouble_fail_card_le`: exactness region and failure-count bound for
  Algorithm 7.
* `Papers.arxiv_2606_02235.modDoubling_witness_251`: concrete joint witness on the odd
  pseudo-Mersenne prime $q = 251 = 2^8 - 5$.
-/

public section

namespace Papers.arxiv_2606_02235

open Cslib.Quantum

/-! ### Elementary reversible register permutations for `(x_reg, anc1, anc2)` -/

/-- Pack `(x, a1) : Fin (2 ^ n) × Bool` into `Fin (2 ^ (n + 1))` as `x + a1 * 2^n`. -/
def packReg1 (n : ℕ) : Fin (2 ^ n) × Bool ≃ Fin (2 ^ (n + 1)) where
  toFun p := ⟨p.1.val + p.2.toNat * 2 ^ n, by
    have hx := p.1.isLt
    have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ, mul_two]
    cases p.2 <;> simp only [Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, add_zero, hp] <;>
      omega⟩
  invFun v := (⟨v.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩, decide (2 ^ n ≤ v.val))
  left_inv p := by
    rcases p with ⟨⟨x, hx⟩, a1⟩
    cases a1
    · simp only [Bool.toNat_false, zero_mul, add_zero, Prod.mk.injEq,
        Nat.mod_eq_of_lt hx, decide_eq_false_iff_not, not_le, hx, and_self]
    · simp only [Bool.toNat_true, one_mul, Prod.mk.injEq,
        Nat.add_mod_right, Nat.mod_eq_of_lt hx, decide_eq_true_eq, le_add_self, and_self]
  right_inv v := by
    ext
    simp only
    by_cases h : 2 ^ n ≤ v.val
    · have hv := v.isLt
      have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ, mul_two]
      have hmod : v.val % 2 ^ n = v.val - 2 ^ n := by
        rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      simp [h, hmod]
    · have hlt : v.val < 2 ^ n := not_le.mp h
      simp [h, Nat.mod_eq_of_lt hlt]

/-- Pack `(x, a1, a2) : Fin (2 ^ n) × Bool × Bool` into `Fin (2 ^ (n + 2))`. -/
def packReg2 (n : ℕ) : Fin (2 ^ n) × Bool × Bool ≃ Fin (2 ^ (n + 2)) :=
  (Equiv.prodAssoc (Fin (2 ^ n)) Bool Bool).symm.trans
    ((Equiv.prodCongr (packReg1 n) (Equiv.refl Bool)).trans (packReg1 (n + 1)))

/-- Reversible cyclic right shift `shift_right(x_reg + anc1, 1)` on `Fin (2 ^ n) × Bool`:
maps `v = x + a1 * 2^n` to `(2 * v) % 2^(n+1) + v / 2^n` (`main.tex:537,552,567`). -/
def shiftRightReg1 (n : ℕ) : Equiv.Perm (Fin (2 ^ n) × Bool) where
  toFun p :=
    let v := (packReg1 n p).val
    (packReg1 n).symm ⟨(2 * v) % 2 ^ (n + 1) + v / 2 ^ n, by
      have hv := (packReg1 n p).isLt
      have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
      have hdiv : v / 2 ^ n ≤ 1 :=
        Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))
      have hmod_even : (2 * v) % 2 ^ (n + 1) ≤ 2 ^ (n + 1) - 2 := by
        have hlt : (2 * v) % 2 ^ (n + 1) < 2 ^ (n + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
        have heven : ((2 * v) % 2 ^ (n + 1)) % 2 = 0 := by
          rw [hp, Nat.mul_mod_mul_left]
          omega
        omega
      omega⟩
  invFun p :=
    let w := (packReg1 n p).val
    (packReg1 n).symm ⟨w / 2 + (w % 2) * 2 ^ n, by
      have hw := (packReg1 n p).isLt
      have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
      by_cases he : w % 2 = 0
      · rw [he, zero_mul, add_zero]
        omega
      · have ho : w % 2 = 1 := by omega
        rw [ho, one_mul]
        omega⟩
  left_inv p := by
    apply (packReg1 n).injective
    ext
    simp only [Equiv.apply_symm_apply]
    have hv := (packReg1 n p).isLt
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
    by_cases h : (packReg1 n p).val < 2 ^ n
    · have hdiv : (packReg1 n p).val / 2 ^ n = 0 := Nat.div_eq_of_lt h
      have hmod : (2 * (packReg1 n p).val) % 2 ^ (n + 1) = 2 * (packReg1 n p).val :=
        Nat.mod_eq_of_lt (by omega)
      rw [hdiv, hmod, add_zero]
      have hev : (2 * (packReg1 n p).val) % 2 = 0 := by omega
      rw [hev, zero_mul, add_zero]
      omega
    · have hge : 2 ^ n ≤ (packReg1 n p).val := not_lt.mp h
      have hdiv : (packReg1 n p).val / 2 ^ n = 1 :=
        le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega)))
          (Nat.div_pos hge (Nat.two_pow_pos n))
      have hmod : (2 * (packReg1 n p).val) % 2 ^ (n + 1) =
          2 * (packReg1 n p).val - 2 ^ (n + 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hdiv, hmod]
      have hodd : (2 * (packReg1 n p).val - 2 ^ (n + 1) + 1) % 2 = 1 := by omega
      rw [hodd, one_mul]
      omega
  right_inv p := by
    apply (packReg1 n).injective
    ext
    simp only [Equiv.apply_symm_apply]
    have hw := (packReg1 n p).isLt
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
    by_cases he : (packReg1 n p).val % 2 = 0
    · rw [he, zero_mul, add_zero]
      have hlt : (packReg1 n p).val / 2 < 2 ^ n := by omega
      rw [Nat.div_eq_of_lt hlt, add_zero, Nat.mod_eq_of_lt (by omega)]
      omega
    · have ho : (packReg1 n p).val % 2 = 1 := by omega
      rw [ho, one_mul]
      have hlt : (packReg1 n p).val / 2 < 2 ^ n := by omega
      have hdiv : ((packReg1 n p).val / 2 + 2 ^ n) / 2 ^ n = 1 := by
        rw [Nat.add_div_right _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlt]
      have hmod : (2 * ((packReg1 n p).val / 2 + 2 ^ n)) % 2 ^ (n + 1) =
          2 * ((packReg1 n p).val / 2) := by
        have h1 : 2 * ((packReg1 n p).val / 2 + 2 ^ n) =
            2 * ((packReg1 n p).val / 2) + 2 ^ (n + 1) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hdiv, hmod]
      omega

private lemma add_sub_mod_cancel {a c m : ℕ} (ha : a < m) :
    (a + c + (m - c % m)) % m = a := by
  have hm : 0 < m := by omega
  have hcm : c % m < m := Nat.mod_lt c hm
  have h0 : (c + (m - c % m)) % m = 0 := by
    by_cases hcz : c % m = 0
    · rw [Nat.add_mod, hcz, Nat.sub_zero, Nat.mod_self, add_zero, Nat.zero_mod]
    · have hlt : m - c % m < m := by omega
      rw [Nat.add_mod, Nat.mod_eq_of_lt hlt, Nat.add_sub_of_le (le_of_lt hcm), Nat.mod_self]
  rw [Nat.add_assoc, Nat.add_mod, h0, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt ha]

/-- Lifting `shiftRightReg1 n` to `(x_reg, anc1, anc2)` leaving `anc2` unchanged. -/
def shiftRightReg2 (n : ℕ) : Equiv.Perm (Fin (2 ^ n) × Bool × Bool) :=
  (Equiv.prodAssoc (Fin (2 ^ n)) Bool Bool).symm.trans
    ((Equiv.prodCongr (shiftRightReg1 n) (Equiv.refl Bool)).trans
      (Equiv.prodAssoc (Fin (2 ^ n)) Bool Bool))

/-- Reversible addition of constant `c` modulo $2^k$ on `Fin (2 ^ k)`. -/
def addConstFin (k c : ℕ) : Equiv.Perm (Fin (2 ^ k)) where
  toFun v := ⟨(v.val + c) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
  invFun v := ⟨(v.val + (2 ^ k - c % 2 ^ k)) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
  left_inv v := by
    ext
    simp only [Nat.mod_add_mod]
    exact add_sub_mod_cancel v.isLt
  right_inv v := by
    ext
    simp only [Nat.mod_add_mod]
    rw [show v.val + (2 ^ k - c % 2 ^ k) + c = v.val + c + (2 ^ k - c % 2 ^ k) by ring]
    exact add_sub_mod_cancel v.isLt

/-- Reversible subtraction of constant `q` from the `(n+2)`-bit register `x_reg + anc1 + anc2`
(`sub_uint(q, x_reg + anc1 + anc2)`, `main.tex:538`). -/
def subConstReg2 (n q : ℕ) : Equiv.Perm (Fin (2 ^ n) × Bool × Bool) :=
  (packReg2 n).trans ((addConstFin (n + 2) q).symm.trans (packReg2 n).symm)

/-- Controlled addition of constant `q` to `x_reg + anc1` controlled on `anc2`
(`cadd_uint(anc2, q, x_reg + anc1)`, `main.tex:539`). -/
def caddConstReg1 (n q : ℕ) : Equiv.Perm (Fin (2 ^ n) × Bool × Bool) where
  toFun p :=
    if p.2.2 then
      let ab := (packReg1 n).symm (addConstFin (n + 1) q (packReg1 n (p.1, p.2.1)))
      (ab.1, ab.2, true)
    else p
  invFun p :=
    if p.2.2 then
      let ab := (packReg1 n).symm ((addConstFin (n + 1) q).symm (packReg1 n (p.1, p.2.1)))
      (ab.1, ab.2, true)
    else p
  left_inv p := by
    rcases p with ⟨x, a1, a2⟩
    cases a2
    · simp
    · simp
  right_inv p := by
    rcases p with ⟨x, a1, a2⟩
    cases a2
    · simp
    · simp

/-- Controlled subtraction of constant `q` from `x_reg + anc1` controlled on `anc2`
(`csub_uint(anc2, q, x_reg + anc1)`, `main.tex:555`). -/
def csubConstReg1 (n q : ℕ) : Equiv.Perm (Fin (2 ^ n) × Bool × Bool) :=
  (caddConstReg1 n q).symm

/-- Reversible MSB comparison `lt_uint(x_reg[-padding:] + anc1, q_msbs, anc2)` (`main.tex:553`),
where `s = n - padding` low bits are dropped. -/
def ltMsbConstReg2 (n s qMsbs : ℕ) : Equiv.Perm (Fin (2 ^ n) × Bool × Bool) where
  toFun p :=
    let v := (packReg1 n (p.1, p.2.1)).val
    (p.1, p.2.1, p.2.2 ^^ decide (v / 2 ^ s < qMsbs))
  invFun p :=
    let v := (packReg1 n (p.1, p.2.1)).val
    (p.1, p.2.1, p.2.2 ^^ decide (v / 2 ^ s < qMsbs))
  left_inv p := by rcases p with ⟨x, a1, a2⟩; simp
  right_inv p := by rcases p with ⟨x, a1, a2⟩; simp

/-- Reversible `x(anc2)` (`main.tex:540,554`). -/
def xAnc2Reg2 (n : ℕ) : Equiv.Perm (Fin (2 ^ n) × Bool × Bool) where
  toFun p := (p.1, p.2.1, !p.2.2)
  invFun p := (p.1, p.2.1, !p.2.2)
  left_inv p := by rcases p with ⟨x, a1, a2⟩; simp
  right_inv p := by rcases p with ⟨x, a1, a2⟩; simp

/-- Reversible `cx(x_reg[0], anc2)` (`main.tex:541,556`). -/
def cxLsbAnc2Reg2 (n : ℕ) : Equiv.Perm (Fin (2 ^ n) × Bool × Bool) where
  toFun p := (p.1, p.2.1, p.2.2 ^^ decide (p.1.val % 2 = 1))
  invFun p := (p.1, p.2.1, p.2.2 ^^ decide (p.1.val % 2 = 1))
  left_inv p := by rcases p with ⟨x, a1, a2⟩; simp
  right_inv p := by rcases p with ⟨x, a1, a2⟩; simp

/-- Reversible `cx(x_reg[0], anc1)` (`main.tex:569`). -/
def cxLsbAnc1Reg1 (n : ℕ) : Equiv.Perm (Fin (2 ^ n) × Bool) where
  toFun p := (p.1, p.2 ^^ decide (p.1.val % 2 = 1))
  invFun p := (p.1, p.2 ^^ decide (p.1.val % 2 = 1))
  left_inv p := by rcases p with ⟨x, a1⟩; simp
  right_inv p := by rcases p with ⟨x, a1⟩; simp

/-- Reversible `cadd_uint(anc1, f, x_reg[:lsbs])` (`main.tex:568`): controlled on `anc1`, adds `f`
modulo `2 ^ lsbs` to the bottom `lsbs` bits of `x_reg`, preserving the top `n - lsbs` bits. -/
def caddLsbsReg1 (n lsbs f : ℕ) (hlsbs : lsbs ≤ n) : Equiv.Perm (Fin (2 ^ n) × Bool) where
  toFun p :=
    if p.2 then
      let hi := p.1.val / 2 ^ lsbs
      let lo := (p.1.val % 2 ^ lsbs + f) % 2 ^ lsbs
      (⟨hi * 2 ^ lsbs + lo, by
        have hx := p.1.isLt
        have hlo : lo < 2 ^ lsbs := Nat.mod_lt _ (Nat.two_pow_pos lsbs)
        have hpow : 2 ^ n = 2 ^ (n - lsbs) * 2 ^ lsbs := by
          rw [← pow_add, Nat.sub_add_cancel hlsbs]
        have hhi : hi < 2 ^ (n - lsbs) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos lsbs), ← hpow]
          exact hx
        have hmul : (hi + 1) * 2 ^ lsbs ≤ 2 ^ n := by
          rw [hpow]
          exact Nat.mul_le_mul_right _ hhi
        linarith⟩, true)
    else p
  invFun p :=
    if p.2 then
      let hi := p.1.val / 2 ^ lsbs
      let lo := (p.1.val % 2 ^ lsbs + (2 ^ lsbs - f % 2 ^ lsbs)) % 2 ^ lsbs
      (⟨hi * 2 ^ lsbs + lo, by
        have hx := p.1.isLt
        have hlo : lo < 2 ^ lsbs := Nat.mod_lt _ (Nat.two_pow_pos lsbs)
        have hpow : 2 ^ n = 2 ^ (n - lsbs) * 2 ^ lsbs := by
          rw [← pow_add, Nat.sub_add_cancel hlsbs]
        have hhi : hi < 2 ^ (n - lsbs) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos lsbs), ← hpow]
          exact hx
        have hmul : (hi + 1) * 2 ^ lsbs ≤ 2 ^ n := by
          rw [hpow]
          exact Nat.mul_le_mul_right _ hhi
        linarith⟩, true)
    else p
  left_inv p := by
    rcases p with ⟨⟨x, hx⟩, a1⟩
    cases a1
    · simp
    · simp only [↓reduceIte, Prod.mk.injEq, Fin.mk.injEq, and_true]
      have hpos := Nat.two_pow_pos lsbs
      have hlo_lt : (x % 2 ^ lsbs + f) % 2 ^ lsbs < 2 ^ lsbs := Nat.mod_lt _ hpos
      have hdiv : (x / 2 ^ lsbs * 2 ^ lsbs + (x % 2 ^ lsbs + f) % 2 ^ lsbs) / 2 ^ lsbs =
          x / 2 ^ lsbs := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo_lt, zero_add]
      have hmod : (x / 2 ^ lsbs * 2 ^ lsbs + (x % 2 ^ lsbs + f) % 2 ^ lsbs) % 2 ^ lsbs =
          (x % 2 ^ lsbs + f) % 2 ^ lsbs := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlo_lt]
      rw [hdiv, hmod, Nat.mod_add_mod, add_sub_mod_cancel (Nat.mod_lt x hpos), mul_comm,
        Nat.div_add_mod]
  right_inv p := by
    rcases p with ⟨⟨x, hx⟩, a1⟩
    cases a1
    · simp
    · simp only [↓reduceIte, Prod.mk.injEq, Fin.mk.injEq, and_true]
      have hpos := Nat.two_pow_pos lsbs
      have hlo_lt : (x % 2 ^ lsbs + (2 ^ lsbs - f % 2 ^ lsbs)) % 2 ^ lsbs < 2 ^ lsbs :=
        Nat.mod_lt _ hpos
      have hdiv : (x / 2 ^ lsbs * 2 ^ lsbs +
          (x % 2 ^ lsbs + (2 ^ lsbs - f % 2 ^ lsbs)) % 2 ^ lsbs) / 2 ^ lsbs = x / 2 ^ lsbs := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo_lt, zero_add]
      have hmod : (x / 2 ^ lsbs * 2 ^ lsbs +
          (x % 2 ^ lsbs + (2 ^ lsbs - f % 2 ^ lsbs)) % 2 ^ lsbs) % 2 ^ lsbs =
          (x % 2 ^ lsbs + (2 ^ lsbs - f % 2 ^ lsbs)) % 2 ^ lsbs := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlo_lt]
      rw [hdiv, hmod, Nat.mod_add_mod]
      rw [show x % 2 ^ lsbs + (2 ^ lsbs - f % 2 ^ lsbs) + f =
          x % 2 ^ lsbs + f + (2 ^ lsbs - f % 2 ^ lsbs) by ring]
      rw [add_sub_mod_cancel (Nat.mod_lt x hpos), mul_comm, Nat.div_add_mod]

/-- Numerical value of `packReg1 n (x, a)`. -/
theorem packReg1_val (n : ℕ) (x : Fin (2 ^ n)) (a : Bool) :
    (packReg1 n (x, a)).val = x.val + a.toNat * 2 ^ n := by rfl

/-- Numerical value of `addConstFin k c v`. -/
theorem addConstFin_val (k c : ℕ) (v : Fin (2 ^ k)) :
    (addConstFin k c v).val = (v.val + c) % 2 ^ k := by rfl

/-- Numerical value of `(addConstFin k c).symm v`. -/
theorem addConstFin_symm_val (k c : ℕ) (v : Fin (2 ^ k)) :
    ((addConstFin k c).symm v).val = (v.val + (2 ^ k - c % 2 ^ k)) % 2 ^ k := by rfl

/-- `caddLsbsReg1` preserves the control qubit. -/
theorem caddLsbsReg1_snd (n lsbs f : ℕ) (hlsbs : lsbs ≤ n) (p : Fin (2 ^ n) × Bool) :
    (caddLsbsReg1 n lsbs f hlsbs p).2 = p.2 := by
  rcases p with ⟨x, a⟩
  cases a <;> rfl

/-- `(caddLsbsReg1 ...).symm` preserves the control qubit. -/
theorem caddLsbsReg1_symm_snd (n lsbs f : ℕ) (hlsbs : lsbs ≤ n) (p : Fin (2 ^ n) × Bool) :
    ((caddLsbsReg1 n lsbs f hlsbs).symm p).2 = p.2 := by
  rcases p with ⟨x, a⟩
  cases a <;> rfl

/-- Numerical value of `(caddLsbsReg1 n lsbs f hlsbs (y, true)).1`. -/
theorem caddLsbsReg1_fst_true (n lsbs f : ℕ) (hlsbs : lsbs ≤ n) (y : Fin (2 ^ n)) :
    (caddLsbsReg1 n lsbs f hlsbs (y, true)).1.val =
      y.val / 2 ^ lsbs * 2 ^ lsbs + (y.val % 2 ^ lsbs + f) % 2 ^ lsbs := by rfl

private lemma shiftRightReg1_false (n : ℕ) (x : Fin (2 ^ n)) :
    packReg1 n (shiftRightReg1 n (x, false)) =
      ⟨2 * x.val, by
        have hx := x.isLt
        have _hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
        omega⟩ := by
  ext
  simp only [shiftRightReg1, Equiv.coe_fn_mk, Equiv.apply_symm_apply, packReg1,
    Bool.toNat_false, zero_mul, add_zero]
  have hx := x.isLt
  have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
  rw [Nat.div_eq_of_lt hx, add_zero, Nat.mod_eq_of_lt (by omega)]

private lemma packReg2_val (n : ℕ) (x : Fin (2 ^ n)) (a1 a2 : Bool) :
    (packReg2 n (x, a1, a2)).val =
      x.val + a1.toNat * 2 ^ n + a2.toNat * 2 ^ (n + 1) := rfl

/-! ### Algorithm 5: Exact Modular Doubling (`algo:doubling`, `main.tex:532-543`) -/

/-- **Algorithm 5 (`algo:doubling`, `main.tex:532-543`)**: exact modular doubling circuit from
Roetteler et al. (2017):
1. `shift_right(x_reg + anc1, 1)`
2. `sub_uint(q, x_reg + anc1 + anc2)`
3. `cadd_uint(anc2, q, x_reg + anc1)`
4. `x(anc2)`
5. `cx(x_reg[0], anc2)`. -/
def exactModDoublePerm (n q : ℕ) : Equiv.Perm (Fin (2 ^ n) × Bool × Bool) :=
  (shiftRightReg2 n)
    |>.trans (subConstReg2 n q)
    |>.trans (caddConstReg1 n q)
    |>.trans (xAnc2Reg2 n)
    |>.trans (cxLsbAnc2Reg2 n)

/-- Quantum unitary operator realizing Algorithm 5 on `EuclideanSpace ℂ _`. -/
noncomputable def exactModDoubleUnitary (n q : ℕ) :
    EuclideanSpace ℂ (Fin (2 ^ n) × Bool × Bool) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (2 ^ n) × Bool × Bool) :=
  statePermUnitary (exactModDoublePerm n q)

/-- **Algorithm 5 unconditional exactness (`algo:doubling`, `main.tex:532-543`)**:
for every odd modulus $q < 2^n$ and every $x < q$, Algorithm 5 maps `(x, false, false)` to
`((2 * x) % q, false, false)` with zero ancilla garbage. -/
theorem exactModDouble_correct {n q : ℕ} (hq : Odd q) (hqn : q < 2 ^ n)
    (x : Fin (2 ^ n)) (hxq : x.val < q) :
    exactModDoublePerm n q (x, false, false) =
      (⟨(2 * x.val) % q, lt_trans (Nat.mod_lt _ (by omega)) hqn⟩, false, false) := by
  have hq1 : q % 2 = 1 := Nat.odd_iff.mp hq
  have hp1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
  have hp2 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [pow_succ, mul_comm]
  have hsh : shiftRightReg2 n (x, false, false) =
      ((shiftRightReg1 n (x, false)).1, (shiftRightReg1 n (x, false)).2, false) := rfl
  have hpack_sh : (packReg2 n (shiftRightReg2 n (x, false, false))).val = 2 * x.val := by
    rw [hsh, packReg2_val]
    have h1 := congrArg Fin.val (shiftRightReg1_false n x)
    simp only [packReg1, Equiv.coe_fn_mk] at h1
    simp only [Bool.toNat_false, zero_mul, add_zero]
    exact h1
  have hq_mod : q % 2 ^ (n + 2) = q := Nat.mod_eq_of_lt (by omega)
  have hsub_val : (packReg2 n (subConstReg2 n q (shiftRightReg2 n (x, false, false)))).val =
      (2 * x.val + (2 ^ (n + 2) - q)) % 2 ^ (n + 2) := by
    simp only [subConstReg2, Equiv.trans_apply, Equiv.apply_symm_apply, addConstFin,
      Equiv.coe_fn_symm_mk, hpack_sh, hq_mod]
  by_cases h2x : q ≤ 2 * x.val
  · have hmod_sub : (2 * x.val + (2 ^ (n + 2) - q)) % 2 ^ (n + 2) = 2 * x.val - q := by
      have h1 : 2 * x.val + (2 ^ (n + 2) - q) = (2 * x.val - q) + 2 ^ (n + 2) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hsub_eq : subConstReg2 n q (shiftRightReg2 n (x, false, false)) =
        (⟨2 * x.val - q, by omega⟩, false, false) := by
      apply (packReg2 n).injective
      ext
      rw [hsub_val, hmod_sub, packReg2_val]
      simp
    have h2mod : (2 * x.val) % q = 2 * x.val - q := by
      rw [Nat.mod_eq_sub_mod h2x, Nat.mod_eq_of_lt (by omega)]
    have hodd_out : (2 * x.val - q) % 2 = 1 := by omega
    simp only [exactModDoublePerm, Equiv.trans_apply, hsub_eq, caddConstReg1, Equiv.coe_fn_mk,
      Bool.false_eq_true, ↓reduceIte, xAnc2Reg2, cxLsbAnc2Reg2, hodd_out, decide_true,
      Bool.not_false, Bool.xor_self, h2mod]
  · have h2x_lt : 2 * x.val < q := not_le.mp h2x
    have hmod_sub : (2 * x.val + (2 ^ (n + 2) - q)) % 2 ^ (n + 2) =
        2 ^ (n + 2) + 2 * x.val - q := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    set st := subConstReg2 n q (shiftRightReg2 n (x, false, false))
    have hst_val : st.1.val + st.2.1.toNat * 2 ^ n + st.2.2.toNat * 2 ^ (n + 1) =
        2 ^ (n + 2) + 2 * x.val - q := by
      rw [← packReg2_val, hsub_val, hmod_sub]
    have ha2_sub : st.2.2 = true := by
      have hxlt := st.1.isLt
      cases ha1 : st.2.1 <;> cases ha2 : st.2.2 <;> simp [ha1, ha2] at hst_val ⊢ <;> omega
    have hlo_sub : (packReg1 n (st.1, st.2.1)).val = 2 ^ (n + 1) + 2 * x.val - q := by
      rw [ha2_sub] at hst_val
      simp only [Bool.toNat_true, one_mul] at hst_val
      have hpk : (packReg1 n (st.1, st.2.1)).val = st.1.val + st.2.1.toNat * 2 ^ n := rfl
      rw [hpk]
      omega
    have hcadd_eq : caddConstReg1 n q st = (⟨2 * x.val, by omega⟩, false, true) := by
      simp only [caddConstReg1, Equiv.coe_fn_mk, ha2_sub, ↓reduceIte]
      have h1 : (packReg1 n).symm (addConstFin (n + 1) q (packReg1 n (st.1, st.2.1))) =
          (⟨2 * x.val, by omega⟩, false) := by
        apply (packReg1 n).injective
        ext
        rw [Equiv.apply_symm_apply]
        simp only [addConstFin, Equiv.coe_fn_mk, hlo_sub]
        have hsum : 2 ^ (n + 1) + 2 * x.val - q + q = 2 * x.val + 2 ^ (n + 1) := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp [packReg1]
      rw [h1]
    have h2mod : (2 * x.val) % q = 2 * x.val := Nat.mod_eq_of_lt h2x_lt
    have heven_out : (2 * x.val) % 2 ≠ 1 := by omega
    simp only [exactModDoublePerm, Equiv.trans_apply, show
        subConstReg2 n q (shiftRightReg2 n (x, false, false)) = st from rfl,
      hcadd_eq, xAnc2Reg2, cxLsbAnc2Reg2, Equiv.coe_fn_mk, Bool.not_true, heven_out,
      decide_false, Bool.xor_false, h2mod]

/-! ### Algorithm 6: Non-Exact Modular Doubling (`algo:doubling-efficient`, `main.tex:547-558`) -/

/-- **Algorithm 6 (`algo:doubling-efficient`, `main.tex:547-558`)**: non-exact modular doubling
for any modulus $q < 2^n$, comparing only the top `padding` MSBs (`s = n - padding`):
1. `shift_right(x_reg + anc1, 1)`
2. `lt_uint(x_reg[-padding:] + anc1, q_msbs, anc2)`
3. `x(anc2)`
4. `csub_uint(anc2, q, x_reg + anc1)`
5. `cx(x_reg[0], anc2)`. -/
def efficientModDoublePerm (n padding q : ℕ) : Equiv.Perm (Fin (2 ^ n) × Bool × Bool) :=
  let s := n - padding
  (shiftRightReg2 n)
    |>.trans (ltMsbConstReg2 n s (q / 2 ^ s))
    |>.trans (xAnc2Reg2 n)
    |>.trans (csubConstReg1 n q)
    |>.trans (cxLsbAnc2Reg2 n)

/-- Quantum unitary operator realizing Algorithm 6 on `EuclideanSpace ℂ _`. -/
noncomputable def efficientModDoubleUnitary (n padding q : ℕ) :
    EuclideanSpace ℂ (Fin (2 ^ n) × Bool × Bool) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (2 ^ n) × Bool × Bool) :=
  statePermUnitary (efficientModDoublePerm n padding q)

/-- **Algorithm 6 exactness outside the MSB boundary window (`algo:doubling-efficient`,
`main.tex:547-558`)**: for any odd $q < 2^n$, `padding : ℕ` (with $s = n - \text{padding}$),
and $x < q$, Algorithm 6 computes `((2 * x) % q, false, false)` cleanly whenever $2x$ does not
fall into the boundary interval $[\lfloor q / 2^s \rfloor 2^s, q)$. -/
theorem efficientModDouble_correct {n padding q : ℕ} (hq : Odd q) (hqn : q < 2 ^ n)
    (x : Fin (2 ^ n)) (hxq : x.val < q)
    (hwin : ¬ (q / 2 ^ (n - padding) * 2 ^ (n - padding) ≤ 2 * x.val ∧ 2 * x.val < q)) :
    efficientModDoublePerm n padding q (x, false, false) =
      (⟨(2 * x.val) % q, lt_trans (Nat.mod_lt _ (by omega)) hqn⟩, false, false) := by
  set s := n - padding
  have hq1 : q % 2 = 1 := Nat.odd_iff.mp hq
  have hp1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
  have hpack_sh :
      (packReg1 n ((shiftRightReg2 n (x, false, false)).1,
        (shiftRightReg2 n (x, false, false)).2.1)).val = 2 * x.val :=
    congrArg Fin.val (shiftRightReg1_false n x)
  have hcmp : decide (2 * x.val / 2 ^ s < q / 2 ^ s) = decide (2 * x.val < q) := by
    have hpos := Nat.two_pow_pos s
    have hiff : 2 * x.val / 2 ^ s < q / 2 ^ s ↔ 2 * x.val < q := by
      constructor
      · intro h
        have h1 : (2 * x.val / 2 ^ s + 1) * 2 ^ s ≤ q / 2 ^ s * 2 ^ s :=
          Nat.mul_le_mul_right _ h
        have h2 : 2 * x.val < (2 * x.val / 2 ^ s + 1) * 2 ^ s := by
          have := Nat.div_add_mod (2 * x.val) (2 ^ s)
          have := Nat.mod_lt (2 * x.val) hpos
          linarith
        have h3 : q / 2 ^ s * 2 ^ s ≤ q := Nat.div_mul_le_self q (2 ^ s)
        omega
      · intro h
        by_contra hge
        have hle : q / 2 ^ s ≤ 2 * x.val / 2 ^ s := not_lt.mp hge
        have hmul : q / 2 ^ s * 2 ^ s ≤ 2 * x.val / 2 ^ s * 2 ^ s := Nat.mul_le_mul_right _ hle
        have hle2 : 2 * x.val / 2 ^ s * 2 ^ s ≤ 2 * x.val := Nat.div_mul_le_self _ _
        exact hwin ⟨le_trans hmul hle2, h⟩
    simp only [hiff]
  have hcmp' : decide (2 * x.val / 2 ^ (n - padding) < q / 2 ^ (n - padding)) =
      decide (2 * x.val < q) := hcmp
  by_cases h2x : q ≤ 2 * x.val
  · have hlt_f : decide (2 * x.val < q) = false := decide_eq_false (not_lt.mpr h2x)
    have hq_mod : q % 2 ^ (n + 1) = q := Nat.mod_eq_of_lt (by omega)
    have hsub : (packReg1 n).symm
        ((addConstFin (n + 1) q).symm (packReg1 n ((shiftRightReg2 n (x, false, false)).1,
          (shiftRightReg2 n (x, false, false)).2.1))) =
        (⟨2 * x.val - q, by omega⟩, false) := by
      apply (packReg1 n).injective
      ext
      rw [Equiv.apply_symm_apply]
      simp only [addConstFin, Equiv.coe_fn_symm_mk, hpack_sh, hq_mod]
      have h1 : 2 * x.val + (2 ^ (n + 1) - q) = (2 * x.val - q) + 2 ^ (n + 1) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp [packReg1]
    have h2mod : (2 * x.val) % q = 2 * x.val - q := by
      rw [Nat.mod_eq_sub_mod h2x, Nat.mod_eq_of_lt (by omega)]
    have hodd_out : (2 * x.val - q) % 2 = 1 := by omega
    simp only [efficientModDoublePerm, Equiv.trans_apply, ltMsbConstReg2, xAnc2Reg2,
      csubConstReg1, caddConstReg1, cxLsbAnc2Reg2, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      show (shiftRightReg2 n (x, false, false)).2.2 = false from rfl,
      hpack_sh, hcmp', hlt_f, Bool.not_false, ↓reduceIte, hsub, hodd_out, decide_true,
      Bool.xor_self, h2mod]
  · have h2x_lt : 2 * x.val < q := not_le.mp h2x
    have hlt_t : decide (2 * x.val < q) = true := decide_eq_true h2x_lt
    have hsh_eq : ((shiftRightReg2 n (x, false, false)).1,
        (shiftRightReg2 n (x, false, false)).2.1) = (⟨2 * x.val, by omega⟩, false) := by
      apply (packReg1 n).injective
      ext
      rw [hpack_sh]
      simp [packReg1]
    have h2mod : (2 * x.val) % q = 2 * x.val := Nat.mod_eq_of_lt h2x_lt
    have heven_out : (2 * x.val) % 2 ≠ 1 := by omega
    simp only [efficientModDoublePerm, Equiv.trans_apply, ltMsbConstReg2, xAnc2Reg2,
      csubConstReg1, caddConstReg1, cxLsbAnc2Reg2, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      show (shiftRightReg2 n (x, false, false)).2.2 = false from rfl, Bool.false_xor,
      hpack_sh, hcmp', hlt_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [show (shiftRightReg2 n (x, false, false)).1 = ⟨2 * x.val, by omega⟩ from
        congrArg Prod.fst hsh_eq,
      show (shiftRightReg2 n (x, false, false)).2.1 = false from
        congrArg Prod.snd hsh_eq,
      heven_out, decide_false, h2mod]

/-- **Full-precision exactness of Algorithm 6**: when `padding = n`, Algorithm 6 is 100% exact
on all inputs $x < q$. -/
theorem efficientModDouble_exact_of_full_padding {n q : ℕ} (hq : Odd q) (hqn : q < 2 ^ n)
    (x : Fin (2 ^ n)) (hxq : x.val < q) :
    efficientModDoublePerm n n q (x, false, false) =
      (⟨(2 * x.val) % q, lt_trans (Nat.mod_lt _ (by omega)) hqn⟩, false, false) := by
  apply efficientModDouble_correct hq hqn x hxq
  simp

/-- **Quantitative failure-count bound for Algorithm 6 (`main.tex:545`)**: the number of inputs
$x \in \{0, \dots, q - 1\}$ on which Algorithm 6 fails to output `((2 * x) % q, false, false)` is
at most $2^{n - \text{padding}}$. -/
theorem efficientModDouble_fail_card_le {n padding q : ℕ} (hq : Odd q) (hqn : q < 2 ^ n) :
    ((Finset.range q).filter fun x =>
      if h : x < 2 ^ n then
        efficientModDoublePerm n padding q (⟨x, h⟩, false, false) ≠
          (⟨(2 * x) % q, lt_trans (Nat.mod_lt _ hq.pos) hqn⟩, false, false)
      else False).card ≤ 2 ^ (n - padding) := by
  set s := n - padding
  have hsub : ((Finset.range q).filter fun x =>
      if h : x < 2 ^ n then
        efficientModDoublePerm n padding q (⟨x, h⟩, false, false) ≠
          (⟨(2 * x) % q, lt_trans (Nat.mod_lt _ hq.pos) hqn⟩, false, false)
      else False) ⊆
      Finset.Ico (q / 2 ^ s * 2 ^ s / 2) (q / 2 ^ s * 2 ^ s / 2 + 2 ^ s) := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    have hxn : x < 2 ^ n := lt_trans hx.1 hqn
    simp only [hxn, ↓reduceDIte] at hx
    have hwin : q / 2 ^ s * 2 ^ s ≤ 2 * x ∧ 2 * x < q := by
      by_contra hnot
      exact hx.2 (efficientModDouble_correct hq hqn ⟨x, hxn⟩ hx.1 hnot)
    rw [Finset.mem_Ico]
    have hmod : q < q / 2 ^ s * 2 ^ s + 2 ^ s := by
      have := Nat.div_add_mod q (2 ^ s)
      have := Nat.mod_lt q (Nat.two_pow_pos s)
      linarith
    omega
  exact le_trans (Finset.card_le_card hsub) (by rw [Nat.card_Ico, Nat.add_sub_cancel_left])

/-! ### Algorithm 7: Pseudo-Mersenne Modular Doubling (`algo:doubling-special`) -/

/-- **Algorithm 7 (`algo:doubling-special`, `main.tex:562-571`)**: pseudo-Mersenne modular
doubling for $q = 2^n - f$ on `(x_reg, anc1)` (`n + 1` qubits):
1. `shift_right(x_reg + anc1, 1)`
2. `cadd_uint(anc1, f, x_reg[:lsbs])`
3. `cx(x_reg[0], anc1)`. -/
def pseudoMersenneModDoublePerm (n lsbs f : ℕ) (hlsbs : lsbs ≤ n) :
    Equiv.Perm (Fin (2 ^ n) × Bool) :=
  (shiftRightReg1 n)
    |>.trans (caddLsbsReg1 n lsbs f hlsbs)
    |>.trans (cxLsbAnc1Reg1 n)

/-- Quantum unitary operator realizing Algorithm 7 on `EuclideanSpace ℂ _`. -/
noncomputable def pseudoMersenneModDoubleUnitary (n lsbs f : ℕ) (hlsbs : lsbs ≤ n) :
    EuclideanSpace ℂ (Fin (2 ^ n) × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ n) × Bool) :=
  statePermUnitary (pseudoMersenneModDoublePerm n lsbs f hlsbs)

/-- **Algorithm 7 correctness (`algo:doubling-special`, `main.tex:562-571`)**:
for an odd pseudo-Mersenne modulus $q = 2^n - f$ ($0 < f < 2^n$, `lsbs ≤ n`), Algorithm 7 maps
`(x, false)` cleanly to `((2 * x) % q, false)` whenever:
- $2x < q$, OR
- $2^n \le 2x$ and adding $f$ to the bottom `lsbs` bits of $2x - 2^n$ does not carry out of
  bit `lsbs - 1`, i.e., `((2 * x - 2 ^ n) % 2 ^ lsbs) + f < 2 ^ lsbs`. -/
theorem pseudoMersenneModDouble_correct {n lsbs f : ℕ} (hlsbs : lsbs ≤ n)
    (hf0 : 0 < f) (hfn : f < 2 ^ n) (hq_odd : Odd (2 ^ n - f))
    (x : Fin (2 ^ n)) (hxq : x.val < 2 ^ n - f)
    (hgood : 2 * x.val < 2 ^ n - f ∨
      (2 ^ n ≤ 2 * x.val ∧ (2 * x.val - 2 ^ n) % 2 ^ lsbs + f < 2 ^ lsbs)) :
    pseudoMersenneModDoublePerm n lsbs f hlsbs (x, false) =
      (⟨(2 * x.val) % (2 ^ n - f), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩, false) := by
  have hq1 : (2 ^ n - f) % 2 = 1 := Nat.odd_iff.mp hq_odd
  rcases hgood with hlt | ⟨hge, hnocarry⟩
  · have hsh : shiftRightReg1 n (x, false) = (⟨2 * x.val, by omega⟩, false) := by
      apply (packReg1 n).injective
      ext
      rw [shiftRightReg1_false]
      simp [packReg1]
    have h2mod : (2 * x.val) % (2 ^ n - f) = 2 * x.val := Nat.mod_eq_of_lt hlt
    have heven : (2 * x.val) % 2 ≠ 1 := by omega
    simp only [pseudoMersenneModDoublePerm, Equiv.trans_apply, hsh, caddLsbsReg1, cxLsbAnc1Reg1,
      Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, heven, decide_false, Bool.xor_false, h2mod]
  · have hsh : shiftRightReg1 n (x, false) = (⟨2 * x.val - 2 ^ n, by omega⟩, true) := by
      apply (packReg1 n).injective
      ext
      rw [shiftRightReg1_false]
      simp only [packReg1, Equiv.coe_fn_mk, Bool.toNat_true, one_mul]
      omega
    have hlo_add : ((2 * x.val - 2 ^ n) % 2 ^ lsbs + f) % 2 ^ lsbs =
        (2 * x.val - 2 ^ n) % 2 ^ lsbs + f := Nat.mod_eq_of_lt hnocarry
    have hval_add : (2 * x.val - 2 ^ n) / 2 ^ lsbs * 2 ^ lsbs +
        ((2 * x.val - 2 ^ n) % 2 ^ lsbs + f) % 2 ^ lsbs = 2 * x.val - (2 ^ n - f) := by
      rw [hlo_add]
      have hdm := Nat.div_add_mod (2 * x.val - 2 ^ n) (2 ^ lsbs)
      have hmul : (2 * x.val - 2 ^ n) / 2 ^ lsbs * 2 ^ lsbs + (2 * x.val - 2 ^ n) % 2 ^ lsbs =
          2 * x.val - 2 ^ n := by linarith
      omega
    have h2mod : (2 * x.val) % (2 ^ n - f) = 2 * x.val - (2 ^ n - f) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hodd_out : (2 * x.val - (2 ^ n - f)) % 2 = 1 := by omega
    simp only [pseudoMersenneModDoublePerm, Equiv.trans_apply, hsh, caddLsbsReg1, cxLsbAnc1Reg1,
      Equiv.coe_fn_mk, ↓reduceIte, hval_add, hodd_out, decide_true, Bool.xor_self, h2mod]

/-- **Quantitative failure-count bound for Algorithm 7 (`main.tex:560`)**:
for an odd pseudo-Mersenne prime $q = 2^n - f$ ($0 < f < 2^{\text{lsbs}}$, `lsbs ≤ n`),
the number of inputs $x \in \{0, \dots, q - 1\}$ on which Algorithm 7 fails is at most
$f + f \cdot 2^{n - \text{lsbs}}$. -/
theorem pseudoMersenneModDouble_fail_card_le {n lsbs f : ℕ} (hlsbs : lsbs ≤ n)
    (hf0 : 0 < f) (hfl : f < 2 ^ lsbs) (hq_odd : Odd (2 ^ n - f)) :
    have hfn : f < 2 ^ n := lt_of_lt_of_le hfl (Nat.pow_le_pow_right (by norm_num) hlsbs)
    ((Finset.range (2 ^ n - f)).filter fun x =>
      if h : x < 2 ^ n then
        pseudoMersenneModDoublePerm n lsbs f hlsbs (⟨x, h⟩, false) ≠
          (⟨(2 * x) % (2 ^ n - f), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩, false)
      else False).card ≤ f + f * 2 ^ (n - lsbs) := by
  have hfn : f < 2 ^ n := lt_of_lt_of_le hfl (Nat.pow_le_pow_right (by norm_num) hlsbs)
  set q := 2 ^ n - f
  set badGap : Finset ℕ := Finset.Ico (q / 2) (q / 2 + f)
  set badCarry : Finset ℕ := (Finset.range (2 ^ (n - lsbs)) ×ˢ Finset.range f).image
    fun p => (2 ^ n + p.1 * 2 ^ lsbs + (2 ^ lsbs - f + p.2)) / 2
  have hsub : ((Finset.range q).filter fun x =>
      if h : x < 2 ^ n then
        pseudoMersenneModDoublePerm n lsbs f hlsbs (⟨x, h⟩, false) ≠
          (⟨(2 * x) % q, lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩, false)
      else False) ⊆ badGap ∪ badCarry := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    have hxn : x < 2 ^ n := by omega
    simp only [hxn, ↓reduceDIte] at hx
    have hbad : ¬ (2 * x < q ∨ (2 ^ n ≤ 2 * x ∧ (2 * x - 2 ^ n) % 2 ^ lsbs + f < 2 ^ lsbs)) :=
      fun hgood => hx.2 (pseudoMersenneModDouble_correct hlsbs hf0 hfn hq_odd ⟨x, hxn⟩ hx.1 hgood)
    rw [Finset.mem_union]
    by_cases hge : 2 ^ n ≤ 2 * x
    · right
      have hcarry : 2 ^ lsbs ≤ (2 * x - 2 ^ n) % 2 ^ lsbs + f := by omega
      have hpos := Nat.two_pow_pos lsbs
      have hpow : 2 ^ n = 2 ^ (n - lsbs) * 2 ^ lsbs := by
        rw [← pow_add, Nat.sub_add_cancel hlsbs]
      have hdiff_lt : 2 * x - 2 ^ n < 2 ^ n := by omega
      have hhi_lt : (2 * x - 2 ^ n) / 2 ^ lsbs < 2 ^ (n - lsbs) := by
        rw [Nat.div_lt_iff_lt_mul hpos, ← hpow]
        exact hdiff_lt
      have hlo_lt : (2 * x - 2 ^ n) % 2 ^ lsbs < 2 ^ lsbs := Nat.mod_lt _ hpos
      have hr_lt : (2 * x - 2 ^ n) % 2 ^ lsbs - (2 ^ lsbs - f) < f := by omega
      rw [Finset.mem_image]
      refine ⟨((2 * x - 2 ^ n) / 2 ^ lsbs, (2 * x - 2 ^ n) % 2 ^ lsbs - (2 ^ lsbs - f)), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hhi_lt, Finset.mem_range.mpr hr_lt⟩
      · have hdm := Nat.div_add_mod (2 * x - 2 ^ n) (2 ^ lsbs)
        have hmul : (2 * x - 2 ^ n) / 2 ^ lsbs * 2 ^ lsbs + (2 * x - 2 ^ n) % 2 ^ lsbs =
            2 * x - 2 ^ n := by linarith
        have heq : 2 ^ n + (2 * x - 2 ^ n) / 2 ^ lsbs * 2 ^ lsbs +
            (2 ^ lsbs - f + ((2 * x - 2 ^ n) % 2 ^ lsbs - (2 ^ lsbs - f))) = 2 * x := by
          omega
        rw [heq]
        omega
    · left
      rw [Finset.mem_Ico]
      omega
  have hcard_gap : badGap.card = f := by
    simp [badGap]
  have hcard_carry : badCarry.card ≤ f * 2 ^ (n - lsbs) := by
    calc badCarry.card ≤ (Finset.range (2 ^ (n - lsbs)) ×ˢ Finset.range f).card :=
          Finset.card_image_le
      _ = 2 ^ (n - lsbs) * f := by rw [Finset.card_product, Finset.card_range, Finset.card_range]
      _ = f * 2 ^ (n - lsbs) := mul_comm _ _
  exact le_trans (Finset.card_le_card hsub)
    (le_trans (Finset.card_union_le _ _) (by omega))

/-! ### Concrete joint witness on $q = 251 = 2^8 - 5$ -/

/-- **Concrete joint non-degenerate witness for Algorithms 5, 6, 7**:
for the odd pseudo-Mersenne prime $q = 251 = 2^8 - 5$ ($n = 8, f = 5$) and $x = 200$:
- $2 \cdot 200 \bmod 251 = 149$;
- Algorithm 5 (`exactModDoublePerm`), Algorithm 6 (`efficientModDoublePerm`, `padding = 5`),
  and Algorithm 7 (`pseudoMersenneModDoublePerm`, `lsbs = 5`) all output `149` with cleanly
  uncomputed ancillas. -/
theorem modDoubling_witness_251 :
    exactModDoublePerm 8 251 (⟨200, by norm_num⟩, false, false) =
      (⟨149, by norm_num⟩, false, false) ∧
    efficientModDoublePerm 8 5 251 (⟨200, by norm_num⟩, false, false) =
      (⟨149, by norm_num⟩, false, false) ∧
    pseudoMersenneModDoublePerm 8 5 5 (by norm_num) (⟨200, by norm_num⟩, false) =
      (⟨149, by norm_num⟩, false) := by
  have hq : Odd 251 := ⟨125, rfl⟩
  have h1 := exactModDouble_correct (n := 8) hq (by norm_num) ⟨200, by norm_num⟩ (by norm_num)
  have h2 := efficientModDouble_correct (n := 8) (padding := 5) hq (by norm_num)
    ⟨200, by norm_num⟩ (by norm_num) (by norm_num)
  have h3 := pseudoMersenneModDouble_correct (n := 8) (lsbs := 5) (f := 5) (by norm_num)
    (by norm_num) (by norm_num) hq ⟨200, by norm_num⟩ (by norm_num)
    (Or.inr ⟨by norm_num, by norm_num⟩)
  exact ⟨h1, h2, h3⟩

end Papers.arxiv_2606_02235
