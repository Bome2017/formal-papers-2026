module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xabier Gutiérrez, Lorenzo Laneve, Mikel
   Sanz, "Quantum Eigenvalue Transformations for Arbitrary Matrices", arXiv:2604.19688,
   https://arxiv.org/abs/2604.19688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19688.BlockEncoding
public import CslibFrontier.Computability.Circuit.Quantum.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block-Encoding Regularization by Dumping Branches

This module formalizes Theorem 2 (`thm:block-encoding-regularization`, `main.tex:416-441`, proof
`main.tex:541-572`) and the worked `2`-regular example (`main.tex:616-659`) of Gutiérrez, Laneve,
and Sanz, *"Quantum Eigenvalue Transformations for Arbitrary Matrices"* (`arXiv:2604.19688`).

## Main definitions

* `bitsToNat`, `natToBits`, `bitsEquivFin`: little-endian encoding `(Fin b → Bool) ≃ Fin (2^b)`.
* `incPerm`, `quantumIncrementer`: the cyclic quantum incrementer `Q_{2^b} |x⟩ = |(x + 1) mod 2^b⟩`.
* `regStep1`, `regStep2`, `regQOp`, `regularizedUnitary`: the regularization circuit of Theorem 2.

## Main results

* `regularizedUnitary_pow_topLeftBlock`: exact power identity
  `topLeftBlock (b + a) ((regularizedUnitary b a U).1 ^ k) = (topLeftBlock a U.1) ^ k`
  for every `0 ≤ k ≤ 2 ^ b`.
* `block_encoding_regularization_exact`: exact (`ε = 0`) version of Theorem 2.
* `block_encoding_regularization`: approximate (`ε ≥ 0`) version of Theorem 2 under `‖A‖ ≤ 1`.
* `block_encoding_regularization_without_norm_le_one_false`: counterexample showing that for
  `b ≥ 1` and `ε > 0`, the approximate `2^b`-regularity bound fails without `‖A‖ ≤ 1`.
* `regularizedUnitary_not_succ_regular`: sharpness witness showing `regularizedUnitary 1 1 U` is
  `2`-regular but not `3`-regular (`main.tex:438, 650`).
* Explicit `2`-regular `4 × 4` block formulas and `P(z) = (1 + z^2)/2` example
  (`main.tex:616-659`).
-/

open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2604_19688

public section

/-! ### Little-Endian Binary Counter Encoding and Quantum Incrementer -/

/-- Little-endian natural number value of a `b`-bit register. -/
def bitsToNat {b : ℕ} (x : Fin b → Bool) : ℕ :=
  ∑ i : Fin b, if x i then 2 ^ (i : ℕ) else 0

/-- Little-endian `b`-bit representation of a natural number `m`. -/
def natToBits (b m : ℕ) : Fin b → Bool :=
  fun i ↦ Nat.testBit m (i : ℕ)

/-- `bitsToNat` on the empty register is `0`. -/
theorem bitsToNat_zero_dim (x : Fin 0 → Bool) : bitsToNat x = 0 := by
  simp [bitsToNat]

/-- Little-endian recurrence for `bitsToNat` on a `(b + 1)`-bit register. -/
theorem bitsToNat_succ {b : ℕ} (x : Fin (b + 1) → Bool) :
    bitsToNat x = (if x 0 then 1 else 0) + 2 * bitsToNat (fun i : Fin b ↦ x i.succ) := by
  rw [bitsToNat, Fin.sum_univ_succ, bitsToNat, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ']
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases x i.succ <;> simp

/-- `bitsToNat x` is strictly smaller than `2 ^ b`. -/
theorem bitsToNat_lt {b : ℕ} (x : Fin b → Bool) : bitsToNat x < 2 ^ b := by
  induction b with
  | zero => simp [bitsToNat]
  | succ b ih =>
    rw [bitsToNat_succ, pow_succ']
    have hrec := ih (fun i : Fin b ↦ x i.succ)
    cases x 0 <;> simp <;> omega

/-- `bitsToNat` of the all-zero bitstring `ancZero b` is `0`. -/
@[simp]
theorem bitsToNat_ancZero (b : ℕ) : bitsToNat (ancZero b) = 0 := by
  simp [bitsToNat]

/-- `bitsToNat` recovers `m` from `natToBits b m` whenever `m < 2 ^ b`. -/
theorem bitsToNat_natToBits (b m : ℕ) (hm : m < 2 ^ b) :
    bitsToNat (natToBits b m) = m := by
  induction b generalizing m with
  | zero =>
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0
    simp [bitsToNat]
  | succ b ih =>
    rw [bitsToNat_succ]
    have hdiv : m / 2 < 2 ^ b := by
      rw [pow_succ'] at hm
      omega
    have htail : (fun i : Fin b ↦ natToBits (b + 1) m i.succ) = natToBits b (m / 2) := by
      ext i
      simp only [natToBits, Fin.val_succ]
      rw [Nat.testBit_div_two]
    rw [htail, ih (m / 2) hdiv]
    simp only [natToBits, Fin.val_zero, Nat.testBit_zero]
    have hmod : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
    rcases hmod with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

/-- `natToBits b` is left-inverse to `bitsToNat`. -/
theorem natToBits_bitsToNat {b : ℕ} (x : Fin b → Bool) :
    natToBits b (bitsToNat x) = x := by
  induction b with
  | zero =>
    ext i
    exact i.elim0
  | succ b ih =>
    ext i
    cases i using Fin.cases with
    | zero =>
      rw [bitsToNat_succ]
      simp only [natToBits, Fin.val_zero, Nat.testBit_zero]
      cases hx : x 0 <;> simp [Nat.add_mod]
    | succ j =>
      rw [bitsToNat_succ]
      simp only [natToBits, Fin.val_succ]
      have hdiv : ((if x 0 then 1 else 0) + 2 * bitsToNat (fun i : Fin b ↦ x i.succ)) / 2 =
          bitsToNat (fun i : Fin b ↦ x i.succ) := by
        cases x 0 <;> simp
        omega
      rw [← Nat.testBit_div_two, hdiv]
      exact congrFun (ih (fun k : Fin b ↦ x k.succ)) j

/-- `bitsToNat x = 0` iff `x = ancZero b`. -/
theorem bitsToNat_eq_zero_iff {b : ℕ} (x : Fin b → Bool) :
    bitsToNat x = 0 ↔ x = ancZero b := by
  constructor
  · intro h
    have h1 := natToBits_bitsToNat x
    rw [h] at h1
    rw [← h1]
    ext i
    simp [natToBits]
  · intro h
    rw [h, bitsToNat_ancZero]

/-- Little-endian equivalence `(Fin b → Bool) ≃ Fin (2 ^ b)`. -/
def bitsEquivFin (b : ℕ) : (Fin b → Bool) ≃ Fin (2 ^ b) where
  toFun x := ⟨bitsToNat x, bitsToNat_lt x⟩
  invFun m := natToBits b m.1
  left_inv x := natToBits_bitsToNat x
  right_inv m := Fin.ext (bitsToNat_natToBits b m.1 m.2)

/-- Value of `bitsEquivFin` as a natural number. -/
@[simp]
theorem bitsEquivFin_apply_val (b : ℕ) (x : Fin b → Bool) :
    (bitsEquivFin b x : ℕ) = bitsToNat x := by rfl

/-- The cyclic `+1 mod 2^b` permutation on `Fin (2 ^ b)`. -/
private def finIncPerm (b : ℕ) : Equiv.Perm (Fin (2 ^ b)) where
  toFun k := ⟨(k.1 + 1) % 2 ^ b, Nat.mod_lt _ (by positivity)⟩
  invFun k := ⟨(k.1 + (2 ^ b - 1)) % 2 ^ b, Nat.mod_lt _ (by positivity)⟩
  left_inv k := by
    apply Fin.ext
    dsimp only
    have hpos : 0 < 2 ^ b := by positivity
    have hlt := k.2
    by_cases hlast : k.1 + 1 = 2 ^ b
    · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : (k.1 + 1) % 2 ^ b = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : k.1 + 1 + (2 ^ b - 1) = k.1 + 2 ^ b := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  right_inv k := by
    apply Fin.ext
    dsimp only
    have hpos : 0 < 2 ^ b := by positivity
    have hlt := k.2
    by_cases hk0 : k.1 = 0
    · rw [hk0, zero_add]
      have hlt1 : 2 ^ b - 1 < 2 ^ b := by omega
      rw [Nat.mod_eq_of_lt hlt1]
      have h2 : 2 ^ b - 1 + 1 = 2 ^ b := by omega
      rw [h2, Nat.mod_self]
    · have h1 : (k.1 + (2 ^ b - 1)) % 2 ^ b = k.1 - 1 := by
        have h2 : k.1 + (2 ^ b - 1) = (k.1 - 1) + 2 ^ b := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have h2 : k.1 - 1 + 1 = k.1 := by omega
      rw [h2, Nat.mod_eq_of_lt hlt]

/-- Cyclic increment permutation `x ↦ (x + 1) mod 2^b` on `b`-bit strings (`main.tex:420`). -/
def incPerm (b : ℕ) : Equiv.Perm (Fin b → Bool) :=
  (bitsEquivFin b).trans ((finIncPerm b).trans (bitsEquivFin b).symm)

/-- Value of `incPerm` under `bitsToNat` (`main.tex:420`). -/
theorem bitsToNat_incPerm (b : ℕ) (x : Fin b → Bool) :
    bitsToNat (incPerm b x) = (bitsToNat x + 1) % 2 ^ b := by
  change (bitsEquivFin b ((bitsEquivFin b).symm (finIncPerm b (bitsEquivFin b x))) : ℕ) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- `incPerm` for `b = 1` flips the single bit (coincides with Pauli `X`, `main.tex:632`). -/
theorem incPerm_one_apply (x : Fin 1 → Bool) (i : Fin 1) :
    incPerm 1 x i = !(x 0) := by
  fin_cases i
  have hval := bitsToNat_incPerm 1 x
  have hx : bitsToNat x = if x 0 then 1 else 0 := by
    rw [bitsToNat, Fin.sum_univ_one]; simp
  have hy : bitsToNat (incPerm 1 x) = if incPerm 1 x 0 then 1 else 0 := by
    rw [bitsToNat, Fin.sum_univ_one]; simp
  rw [hx, hy] at hval
  cases h1 : x 0 <;> cases h2 : incPerm 1 x 0 <;> simp_all

/-- The quantum incrementer gate `Q_{2^b}` (`main.tex:419-421`), built using
`Cslib.Quantum.Gate.ofPerm`. -/
noncomputable def quantumIncrementer (b : ℕ) : Cslib.Quantum.Gate b :=
  Cslib.Quantum.Gate.ofPerm (incPerm b)

/-- Action of `quantumIncrementer b` on computational basis states:
`Q_{2^b} |x⟩ = |(x + 1) mod 2^b⟩` (`main.tex:420`). -/
theorem quantumIncrementer_eval_ket (b : ℕ) (x : Fin b → Bool) :
    Cslib.Quantum.unitaryEquiv (quantumIncrementer b) (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (incPerm b x) := by
  ext y
  rw [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  simp only [quantumIncrementer, Cslib.Quantum.Gate.ofPerm_apply, Cslib.Quantum.ket_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro z _ hzx
    simp [hzx]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-! ### Register Splitting and Regularization Circuit (`main.tex:422-429, 541-551`) -/

/-- Split a `(b + a)`-qubit register into `b` counter ancillas and `a` original ancillas. -/
def splitCounterAncilla (b a : ℕ) :
    (Fin (b + a) → Bool) ≃ (Fin b → Bool) × (Fin a → Bool) where
  toFun x := (fun i ↦ x (Fin.castAdd a i), fun j ↦ x (Fin.natAdd b j))
  invFun p := Fin.addCases p.1 p.2
  left_inv x := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp
    · simp
  right_inv p := by
    ext i <;> simp

/-- `splitCounterAncilla` sends the all-zero `(b + a)`-bit string to `(ancZero b, ancZero a)`. -/
@[simp]
theorem splitCounterAncilla_ancZero (b a : ℕ) :
    splitCounterAncilla b a (ancZero (b + a)) = (ancZero b, ancZero a) := by
  ext i <;> simp [splitCounterAncilla]

/-- First layer of the regularization circuit (`main.tex:424-428`): `Q_{2^b} ⊗ U_A` acting on
counter (`C`), original ancillas (`O`), and system (`S`). -/
def regStep1 (b a : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ) :
    Matrix.unitaryGroup (((Fin b → Bool) × (Fin a → Bool)) × ι) ℂ :=
  ⟨Matrix.of fun p q ↦
      (if p.1.1 = incPerm b q.1.1 then (1 : ℂ) else 0) * U.1 (p.1.2, p.2) (q.1.2, q.2), by
    have hU : star U.1 * U.1 = 1 := (Matrix.mem_unitaryGroup_iff').mp U.property
    rw [Matrix.mem_unitaryGroup_iff']
    ext ⟨⟨c₁, o₁⟩, s₁⟩ ⟨⟨c₂, o₂⟩, s₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Matrix.star_apply, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    have hsum :
        (∑ c : Fin b → Bool, ∑ o : Fin a → Bool, ∑ s : ι,
          star ((if c = incPerm b c₁ then (1 : ℂ) else 0) * U.1 (o, s) (o₁, s₁)) *
            ((if c = incPerm b c₂ then (1 : ℂ) else 0) * U.1 (o, s) (o₂, s₂))) =
        (if incPerm b c₁ = incPerm b c₂ then (1 : ℂ) else 0) *
          (star U.1 * U.1) (o₁, s₁) (o₂, s₂) := by
      rw [Finset.sum_eq_single (incPerm b c₁)]
      · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun o _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [↓reduceIte, one_mul, Matrix.star_apply]
        by_cases hc : incPerm b c₁ = incPerm b c₂
        · simp [hc]
        · simp [hc]
      · intro c _ hc
        refine Finset.sum_eq_zero fun o _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
        simp [hc]
      · intro h
        exact absurd (Finset.mem_univ (incPerm b c₁)) h
    rw [hsum, hU, Matrix.one_apply]
    simp only [Prod.mk.injEq]
    have hinj : (incPerm b c₁ = incPerm b c₂) ↔ (c₁ = c₂) := (incPerm b).injective.eq_iff
    by_cases hc : c₁ = c₂
    · simp [hc]
    · simp [hinj, hc]⟩

/-- Second layer of the regularization circuit (`main.tex:424-428`): `octrl_O(Q_{2^b}†) ⊗ I_S`,
which applies `Q_{2^b}†` to the counter register whenever the original ancillas are in
`|0⟩^{⊗ a}`. -/
def regStep2 (b a : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix.unitaryGroup (((Fin b → Bool) × (Fin a → Bool)) × ι) ℂ :=
  ⟨Matrix.of fun p q ↦
      if p.1.2 = q.1.2 ∧ p.2 = q.2 then
        if q.1.2 = ancZero a then
          if p.1.1 = (incPerm b).symm q.1.1 then (1 : ℂ) else 0
        else
          if p.1.1 = q.1.1 then (1 : ℂ) else 0
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext ⟨⟨c₁, o₁⟩, s₁⟩ ⟨⟨c₂, o₂⟩, s₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Matrix.star_apply, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hos : o₁ = o₂ ∧ s₁ = s₂
    · rcases hos with ⟨rfl, rfl⟩
      have hinner : ∀ c : Fin b → Bool,
          (∑ o : Fin a → Bool, ∑ s : ι,
            star (if o = o₁ ∧ s = s₁ then
              if o₁ = ancZero a then
                if c = (incPerm b).symm c₁ then (1 : ℂ) else 0
              else if c = c₁ then 1 else 0 else 0) *
            (if o = o₁ ∧ s = s₁ then
              if o₁ = ancZero a then
                if c = (incPerm b).symm c₂ then (1 : ℂ) else 0
              else if c = c₂ then 1 else 0 else 0)) =
          if o₁ = ancZero a then
            if c = (incPerm b).symm c₁ ∧ c = (incPerm b).symm c₂ then (1 : ℂ) else 0
          else
            if c = c₁ ∧ c = c₂ then 1 else 0 := by
        intro c
        rw [Finset.sum_eq_single o₁]
        · rw [Finset.sum_eq_single s₁]
          · by_cases ho : o₁ = ancZero a
            · by_cases h1 : c = (incPerm b).symm c₁ <;>
                by_cases h2 : c = (incPerm b).symm c₂ <;> simp [ho, h1, h2]
            · by_cases h1 : c = c₁ <;> by_cases h2 : c = c₂ <;> simp [ho, h1, h2]
          · intro s _ hs; simp [hs]
          · intro h; exact absurd (Finset.mem_univ s₁) h
        · intro o _ ho
          exact Finset.sum_eq_zero fun s _ ↦ by simp [ho]
        · intro h; exact absurd (Finset.mem_univ o₁) h
      simp_rw [hinner]
      by_cases ho : o₁ = ancZero a
      · simp only [ho, ↓reduceIte, and_true]
        rw [Finset.sum_eq_single ((incPerm b).symm c₁)]
        · have hinj : ((incPerm b).symm c₁ = (incPerm b).symm c₂) ↔ (c₁ = c₂) :=
            (incPerm b).symm.injective.eq_iff
          simp [hinj]
        · intro c _ hc; simp [hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [ho, ↓reduceIte, and_true]
        rw [Finset.sum_eq_single c₁]
        · simp
        · intro c _ hc; simp [hc]
        · intro h; exact absurd (Finset.mem_univ c₁) h
    · have hnot : ¬ ((c₁ = c₂ ∧ o₁ = o₂) ∧ s₁ = s₂) := by tauto
      simp only [hnot, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun o _ ↦
        Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases h1 : o = o₁ ∧ s = s₁
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [hos, ↓reduceIte, mul_zero]
      · simp [h1]⟩

/-- The combined piecewise operator `Q = octrl_O(Q_{2^b}†) · (Q_{2^b} ⊗ I_O)` acting on `(C, O, S)`
(`main.tex:544-551`). -/
def regQOp (b a : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix.unitaryGroup (((Fin b → Bool) × (Fin a → Bool)) × ι) ℂ :=
  regStep2 b a ι * regStep1 b a (1 : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ)

/-- Entrywise characterization of `regQOp` (`main.tex:546-550`): fixes `|c⟩_C |0⟩_O` and increments
`|c⟩_C |j⟩_O ↦ |(c + 1) mod 2^b⟩_C |j⟩_O` when `j ≠ 0`. -/
theorem regQOp_apply (b a : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (c₁ c₂ : Fin b → Bool) (o₁ o₂ : Fin a → Bool) (s₁ s₂ : ι) :
    (regQOp b a ι).1 ((c₁, o₁), s₁) ((c₂, o₂), s₂) =
      if o₁ = o₂ ∧ s₁ = s₂ then
        if o₂ = ancZero a then
          if c₁ = c₂ then 1 else 0
        else
          if c₁ = incPerm b c₂ then 1 else 0
      else 0 := by
  rw [regQOp, Matrix.UnitaryGroup.mul_val, Matrix.mul_apply, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [regStep2, regStep1, Matrix.of_apply, Matrix.UnitaryGroup.one_val, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases hos : o₁ = o₂ ∧ s₁ = s₂
  · rcases hos with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    have hinner : ∀ c : Fin b → Bool,
        (∑ o : Fin a → Bool, ∑ s : ι,
          (if o₁ = o ∧ s₁ = s then
            if o = ancZero a then
              if c₁ = (incPerm b).symm c then (1 : ℂ) else 0
            else if c₁ = c then 1 else 0 else 0) *
          ((if c = incPerm b c₂ then (1 : ℂ) else 0) *
            if o = o₁ ∧ s = s₁ then 1 else 0)) =
        (if o₁ = ancZero a then
          if c₁ = (incPerm b).symm c then (1 : ℂ) else 0
        else if c₁ = c then 1 else 0) *
          if c = incPerm b c₂ then 1 else 0 := by
      intro c
      rw [Finset.sum_eq_single o₁]
      · rw [Finset.sum_eq_single s₁]
        · simp
        · intro s _ hs; simp [Ne.symm hs]
        · intro h; exact absurd (Finset.mem_univ s₁) h
      · intro o _ ho
        exact Finset.sum_eq_zero fun s _ ↦ by simp [Ne.symm ho]
      · intro h; exact absurd (Finset.mem_univ o₁) h
    simp_rw [hinner]
    rw [Finset.sum_eq_single (incPerm b c₂)]
    · simp only [↓reduceIte, mul_one, Equiv.symm_apply_apply]
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hos, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun o _ ↦
      Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases h1 : o₁ = o ∧ s₁ = s
    · have h2 : ¬ (o = o₂ ∧ s = s₂) := by rcases h1 with ⟨rfl, rfl⟩; exact hos
      simp [h1, h2]
    · simp [h1]

/-- Split-register version of the regularized unitary `regStep2 * regStep1` (`main.tex:424-428`). -/
def regUnitarySplit (b a : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ) :
    Matrix.unitaryGroup (((Fin b → Bool) × (Fin a → Bool)) × ι) ℂ :=
  regStep2 b a ι * regStep1 b a U

/-- Entrywise formula for `regUnitarySplit b a U`: applies `U` on `(O, S)` and increments `C` iff
the post-application ancilla `o₁` is nonzero. -/
theorem regUnitarySplit_apply (b a : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ)
    (c₁ c₂ : Fin b → Bool) (o₁ o₂ : Fin a → Bool) (s₁ s₂ : ι) :
    (regUnitarySplit b a U).1 ((c₁, o₁), s₁) ((c₂, o₂), s₂) =
      (if o₁ = ancZero a then
        if c₁ = c₂ then (1 : ℂ) else 0
      else
        if c₁ = incPerm b c₂ then 1 else 0) * U.1 (o₁, s₁) (o₂, s₂) := by
  rw [regUnitarySplit, Matrix.UnitaryGroup.mul_val, Matrix.mul_apply, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [regStep2, regStep1, Matrix.of_apply]
  have hinner : ∀ c : Fin b → Bool,
      (∑ o : Fin a → Bool, ∑ s : ι,
        (if o₁ = o ∧ s₁ = s then
          if o = ancZero a then
            if c₁ = (incPerm b).symm c then (1 : ℂ) else 0
          else if c₁ = c then 1 else 0 else 0) *
        ((if c = incPerm b c₂ then (1 : ℂ) else 0) * U.1 (o, s) (o₂, s₂))) =
      (if o₁ = ancZero a then
        if c₁ = (incPerm b).symm c then (1 : ℂ) else 0
      else if c₁ = c then 1 else 0) *
        ((if c = incPerm b c₂ then 1 else 0) * U.1 (o₁, s₁) (o₂, s₂)) := by
    intro c
    rw [Finset.sum_eq_single o₁]
    · rw [Finset.sum_eq_single s₁]
      · simp
      · intro s _ hs; simp [Ne.symm hs]
      · intro h; exact absurd (Finset.mem_univ s₁) h
    · intro o _ ho
      exact Finset.sum_eq_zero fun s _ ↦ by simp [Ne.symm ho]
    · intro h; exact absurd (Finset.mem_univ o₁) h
  simp_rw [hinner]
  rw [Finset.sum_eq_single (incPerm b c₂)]
  · simp only [↓reduceIte, one_mul, Equiv.symm_apply_apply]
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Lift `U` on `(O, S)` to `I_C ⊗ U` on `(C, O, S)`. -/
def liftIdentityCounter (b a : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ) :
    Matrix.unitaryGroup (((Fin b → Bool) × (Fin a → Bool)) × ι) ℂ :=
  ⟨Matrix.of fun p q ↦ (if p.1.1 = q.1.1 then (1 : ℂ) else 0) * U.1 (p.1.2, p.2) (q.1.2, q.2), by
    have hU : star U.1 * U.1 = 1 := (Matrix.mem_unitaryGroup_iff').mp U.property
    rw [Matrix.mem_unitaryGroup_iff']
    ext ⟨⟨c₁, o₁⟩, s₁⟩ ⟨⟨c₂, o₂⟩, s₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Matrix.star_apply, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single c₁]
    · have hmul : (∑ o : Fin a → Bool, ∑ s : ι,
          star ((1 : ℂ) * U.1 (o, s) (o₁, s₁)) *
            ((if c₁ = c₂ then (1 : ℂ) else 0) * U.1 (o, s) (o₂, s₂))) =
          (if c₁ = c₂ then (1 : ℂ) else 0) * (star U.1 * U.1) (o₁, s₁) (o₂, s₂) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun o _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [one_mul, Matrix.star_apply]
        by_cases hc : c₁ = c₂ <;> simp [hc]
      simp only [↓reduceIte]
      rw [hmul, hU, Matrix.one_apply]
      simp only [Prod.mk.injEq]
      by_cases hc : c₁ = c₂ <;> simp [hc]
    · intro c _ hc
      exact Finset.sum_eq_zero fun o _ ↦ Finset.sum_eq_zero fun s _ ↦ by simp [hc]
    · intro h; exact absurd (Finset.mem_univ c₁) h⟩

/-- The circuit `regStep2 * regStep1` coincides with `regQOp * (I_C ⊗ U)` (`main.tex:544-551`). -/
theorem regUnitarySplit_eq_regQOp_mul (b a : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ) :
    regUnitarySplit b a U = regQOp b a ι * liftIdentityCounter b a U := by
  apply Subtype.ext
  ext ⟨⟨c₁, o₁⟩, s₁⟩ ⟨⟨c₂, o₂⟩, s₂⟩
  rw [regUnitarySplit_apply, Matrix.UnitaryGroup.mul_val, Matrix.mul_apply,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [regQOp_apply]
  simp only [liftIdentityCounter, Matrix.of_apply]
  rw [Finset.sum_eq_single c₂]
  · rw [Finset.sum_eq_single o₁]
    · rw [Finset.sum_eq_single s₁]
      · simp
      · intro s _ hs; simp [Ne.symm hs]
      · intro h; exact absurd (Finset.mem_univ s₁) h
    · intro o _ ho
      exact Finset.sum_eq_zero fun s _ ↦ by simp [Ne.symm ho]
    · intro h; exact absurd (Finset.mem_univ o₁) h
  · intro c _ hc
    exact Finset.sum_eq_zero fun o _ ↦ Finset.sum_eq_zero fun s _ ↦ by simp [hc]
  · intro h; exact absurd (Finset.mem_univ c₂) h

/-- The `(b + a)`-ancilla regularized unitary `U_reg` obtained by flattening the `(C, O)` ancillas
of `regUnitarySplit b a U` (`main.tex:422-429`). -/
def regularizedUnitary (b a : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ) :
    Matrix.unitaryGroup ((Fin (b + a) → Bool) × ι) ℂ :=
  let e : ((Fin (b + a) → Bool) × ι) ≃ (((Fin b → Bool) × (Fin a → Bool)) × ι) :=
    Equiv.prodCongr (splitCounterAncilla b a) (Equiv.refl ι)
  ⟨Matrix.of fun p q ↦ (regUnitarySplit b a U).1 (e p) (e q), by
    have hV : star (regUnitarySplit b a U).1 * (regUnitarySplit b a U).1 = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp (regUnitarySplit b a U).property
    rw [Matrix.mem_unitaryGroup_iff']
    ext p q
    rw [Matrix.mul_apply]
    simp only [Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Fintype.sum_equiv e _
      (fun r ↦ star ((regUnitarySplit b a U).1 r (e p)) * (regUnitarySplit b a U).1 r (e q))
      (fun _ ↦ rfl)]
    have h1 := congrFun (congrFun hV (e p)) (e q)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at h1
    rw [h1]
    simp [e.injective.eq_iff]⟩

private lemma regularizedUnitary_pow_apply (b a : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ) (k : ℕ)
    (p q : (Fin (b + a) → Bool) × ι) :
    ((regularizedUnitary b a U).1 ^ k) p q =
      ((regUnitarySplit b a U).1 ^ k)
        (splitCounterAncilla b a p.1, p.2) (splitCounterAncilla b a q.1, q.2) := by
  let e : ((Fin (b + a) → Bool) × ι) ≃ (((Fin b → Bool) × (Fin a → Bool)) × ι) :=
    Equiv.prodCongr (splitCounterAncilla b a) (Equiv.refl ι)
  change ((regularizedUnitary b a U).1 ^ k) p q = ((regUnitarySplit b a U).1 ^ k) (e p) (e q)
  induction k generalizing p q with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, e.injective.eq_iff]
  | succ k ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_equiv e _ _ fun r ↦ ?_
    rw [ih r q]
    rfl

/-! ### Finitary Induction Proof of Exact Regularity (`main.tex:554-572`) -/

private lemma regUnitarySplit_pow_invariant (b a : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ) :
    ∀ k : ℕ, k < 2 ^ b →
      (∀ s₁ s₂ : ι,
        ((regUnitarySplit b a U).1 ^ k) ((ancZero b, ancZero a), s₁) ((ancZero b, ancZero a), s₂) =
          ((topLeftBlock a U.1) ^ k) s₁ s₂) ∧
      (∀ (c : Fin b → Bool) (o : Fin a → Bool) (s₁ s₂ : ι),
        k < bitsToNat c →
        ((regUnitarySplit b a U).1 ^ k) ((c, o), s₁) ((ancZero b, ancZero a), s₂) = 0) ∧
      (∀ (o : Fin a → Bool) (s₁ s₂ : ι),
        o ≠ ancZero a →
        ((regUnitarySplit b a U).1 ^ k) ((ancZero b, o), s₁) ((ancZero b, ancZero a), s₂) = 0)
  | 0, _ => by
    refine ⟨fun s₁ s₂ ↦ ?_, fun c o s₁ s₂ hc ↦ ?_, fun o s₁ s₂ ho ↦ ?_⟩
    · simp [Matrix.one_apply]
    · have hcne : c ≠ ancZero b := by
        intro h
        rw [h, bitsToNat_ancZero] at hc
        omega
      simp [hcne]
    · simp [ho]
  | k + 1, hk => by
    have ih := regUnitarySplit_pow_invariant b a U k (by omega)
    rcases ih with ⟨ih_tl, ih_gt, ih_zero⟩
    have hstep : ∀ (c : Fin b → Bool) (o : Fin a → Bool) (s₁ s₂ : ι),
        ((regUnitarySplit b a U).1 ^ (k + 1)) ((c, o), s₁) ((ancZero b, ancZero a), s₂) =
          ∑ o' : Fin a → Bool, ∑ s' : ι,
            U.1 (o, s₁) (o', s') *
              ((regUnitarySplit b a U).1 ^ k)
                (((if o = ancZero a then c else (incPerm b).symm c), o'), s')
                ((ancZero b, ancZero a), s₂) := by
      intro c o s₁ s₂
      rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [regUnitarySplit_apply]
      by_cases ho : o = ancZero a
      · simp only [ho, ↓reduceIte]
        rw [Finset.sum_eq_single c]
        · simp only [↓reduceIte, one_mul]
        · intro c' _ hc'
          exact Finset.sum_eq_zero fun o' _ ↦ Finset.sum_eq_zero fun s' _ ↦ by
            simp [Ne.symm hc']
        · intro h; exact absurd (Finset.mem_univ c) h
      · simp only [ho, ↓reduceIte]
        rw [Finset.sum_eq_single ((incPerm b).symm c)]
        · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
        · intro c' _ hc'
          have hne : c ≠ incPerm b c' := by
            intro h
            apply hc'
            rw [h, Equiv.symm_apply_apply]
          exact Finset.sum_eq_zero fun o' _ ↦ Finset.sum_eq_zero fun s' _ ↦ by
            simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨?_, ?_, ?_⟩
    · intro s₁ s₂
      rw [hstep, pow_succ', Matrix.mul_apply]
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (ancZero a)]
      · refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [ih_tl s' s₂, topLeftBlock_apply]
      · intro o' _ ho'
        refine Finset.sum_eq_zero fun s' _ ↦ ?_
        rw [ih_zero o' s' s₂ ho', mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c o s₁ s₂ hc
      rw [hstep]
      refine Finset.sum_eq_zero fun o' _ ↦ Finset.sum_eq_zero fun s' _ ↦ ?_
      by_cases ho : o = ancZero a
      · simp only [ho, ↓reduceIte]
        rw [ih_gt c o' s' s₂ (by omega), mul_zero]
      · simp only [ho, ↓reduceIte]
        have hprev : k < bitsToNat ((incPerm b).symm c) := by
          have hinc := bitsToNat_incPerm b ((incPerm b).symm c)
          rw [Equiv.apply_symm_apply] at hinc
          have hlt := bitsToNat_lt ((incPerm b).symm c)
          by_cases hwrap : bitsToNat ((incPerm b).symm c) + 1 = 2 ^ b
          · rw [hwrap, Nat.mod_self] at hinc
            omega
          · have hmod : (bitsToNat ((incPerm b).symm c) + 1) % 2 ^ b =
                bitsToNat ((incPerm b).symm c) + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hmod] at hinc
            omega
        rw [ih_gt ((incPerm b).symm c) o' s' s₂ hprev, mul_zero]
    · intro o s₁ s₂ ho
      rw [hstep]
      simp only [ho, ↓reduceIte]
      refine Finset.sum_eq_zero fun o' _ ↦ Finset.sum_eq_zero fun s' _ ↦ ?_
      have hlast : bitsToNat ((incPerm b).symm (ancZero b)) = 2 ^ b - 1 := by
        have hinc := bitsToNat_incPerm b ((incPerm b).symm (ancZero b))
        rw [Equiv.apply_symm_apply, bitsToNat_ancZero] at hinc
        have hlt := bitsToNat_lt ((incPerm b).symm (ancZero b))
        by_cases hwrap : bitsToNat ((incPerm b).symm (ancZero b)) + 1 = 2 ^ b
        · omega
        · have hmod : (bitsToNat ((incPerm b).symm (ancZero b)) + 1) % 2 ^ b =
              bitsToNat ((incPerm b).symm (ancZero b)) + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod] at hinc
          omega
      rw [ih_gt ((incPerm b).symm (ancZero b)) o' s' s₂ (by omega), mul_zero]

/-- Exact power identity for `regularizedUnitary b a U`: for every `0 ≤ k ≤ 2 ^ b`, the top-left
block of `U_reg ^ k` equals `(topLeftBlock a U) ^ k` (`main.tex:554-572`). -/
theorem regularizedUnitary_pow_topLeftBlock (b a : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ) {k : ℕ} (hk : k ≤ 2 ^ b) :
    topLeftBlock (b + a) ((regularizedUnitary b a U).1 ^ k) = (topLeftBlock a U.1) ^ k := by
  ext s₁ s₂
  rw [topLeftBlock_apply, regularizedUnitary_pow_apply, splitCounterAncilla_ancZero]
  by_cases hlt : k < 2 ^ b
  · exact (regUnitarySplit_pow_invariant b a U k hlt).1 s₁ s₂
  · have hkeq : k = 2 ^ b := by omega
    subst hkeq
    have hpos : 0 < 2 ^ b := by positivity
    set m := 2 ^ b - 1
    have hm_succ : m + 1 = 2 ^ b := by omega
    rw [← hm_succ]
    have ih := regUnitarySplit_pow_invariant b a U m (by omega)
    rcases ih with ⟨ih_tl, _, ih_zero⟩
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [regUnitarySplit_apply]
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single (ancZero b)]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.sum_eq_single (ancZero a)]
      · refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [ih_tl s' s₂, topLeftBlock_apply]
      · intro o' _ ho'
        refine Finset.sum_eq_zero fun s' _ ↦ ?_
        rw [ih_zero o' s' s₂ ho', mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c' _ hc'
      exact Finset.sum_eq_zero fun o' _ ↦ Finset.sum_eq_zero fun s' _ ↦ by
        simp [Ne.symm hc']
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma unitaryGroup_pow_val {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (k : ℕ) : (U ^ k).1 = U.1 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Matrix.UnitaryGroup.mul_val, ih]

private lemma isBlockEncoding_zero_of_eq {a : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ} {A : Matrix ι ι ℂ}
    (h : topLeftBlock a U.1 = A) : IsBlockEncoding a 0 U A := by
  rw [isBlockEncoding_iff, h, sub_self, norm_zero]

/-! ### Theorem 2 (`thm:block-encoding-regularization`, `main.tex:416-430`) -/

/-- Exact (`ε = 0`) version of **Theorem 2 (`thm:block-encoding-regularization`)**
(`main.tex:416-430`): if `U` is an exact `(a, 0)`-block-encoding of `A`, then
`regularizedUnitary b a U` is a `2^b`-regular `(b + a, 0)`-block-encoding of `A`. -/
theorem block_encoding_regularization_exact (b a : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ} {A : Matrix ι ι ℂ}
    (hU : IsBlockEncoding a 0 U A) :
    IsNRegularBlockEncoding (b + a) 0 (2 ^ b) (regularizedUnitary b a U) A := by
  have hAeq : topLeftBlock a U.1 = A := hU.topLeftBlock_eq
  have h1le : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  rw [isNRegularBlockEncoding_iff]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · refine isBlockEncoding_zero_of_eq ?_
    have h1 := regularizedUnitary_pow_topLeftBlock b a U h1le
    simpa [hAeq] using h1
  · rw [mul_zero]
    refine isBlockEncoding_zero_of_eq ?_
    rw [unitaryGroup_pow_val, regularizedUnitary_pow_topLeftBlock b a U hk, hAeq]

/-- **Theorem 2 (`thm:block-encoding-regularization`, approximate case)** (`main.tex:416-430`):
if `U` is an `(a, ε)`-block-encoding of `A` with `‖A‖ ≤ 1`, then `regularizedUnitary b a U` is a
`2^b`-regular `(b + a, ε)`-block-encoding of `A`.

The hypothesis `‖A‖ ≤ 1` is tacitly assumed in `main.tex:380` and necessary when `b ≥ 1` and
`ε > 0`; see `block_encoding_regularization_without_norm_le_one_false`. -/
theorem block_encoding_regularization (b a : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ℝ} {U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ} {A : Matrix ι ι ℂ}
    (hU : IsBlockEncoding a ε U A) (hAnorm : ‖A‖ ≤ 1) :
    IsNRegularBlockEncoding (b + a) ε (2 ^ b) (regularizedUnitary b a U) A := by
  have h1le : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hε : ‖topLeftBlock a U.1 - A‖ ≤ ε := (isBlockEncoding_iff a ε U A).mp hU
  rw [isNRegularBlockEncoding_iff]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [isBlockEncoding_iff]
    have h1 := regularizedUnitary_pow_topLeftBlock b a U h1le
    simp only [pow_one] at h1
    rw [h1]
    exact hε
  · rw [isBlockEncoding_iff, unitaryGroup_pow_val, regularizedUnitary_pow_topLeftBlock b a U hk]
    have htl : ‖topLeftBlock a U.1‖ ≤ 1 := norm_topLeftBlock_unitary_le_one a U
    have hpow := norm_pow_sub_pow_le htl hAnorm k
    exact hpow.trans (mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg k))

/-- Counterexample showing that for `b ≥ 1` and `ε > 0`, Theorem 2 (`main.tex:416-430`) fails
without the assumption `‖A‖ ≤ 1`: `U = I` is a `(0, ε)`-block-encoding of `A = (1 + ε) I`, yet
`‖topLeftBlock b (U_reg ^ 2) - A ^ 2‖ = 2ε + ε² > 2ε`. -/
theorem block_encoding_regularization_without_norm_le_one_false {b : ℕ} (hb : 1 ≤ b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : Matrix.unitaryGroup ((Fin 0 → Bool) × Fin 1) ℂ) (A : Matrix (Fin 1) (Fin 1) ℂ),
      IsBlockEncoding 0 ε U A ∧
      ¬ IsNRegularBlockEncoding (b + 0) ε (2 ^ b) (regularizedUnitary b 0 U) A := by
  let U : Matrix.unitaryGroup ((Fin 0 → Bool) × Fin 1) ℂ := 1
  let A : Matrix (Fin 1) (Fin 1) ℂ := (((1 + ε : ℝ) : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  refine ⟨U, A, ?_, ?_⟩
  · have htl : topLeftBlock 0 U.1 = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j; simp [topLeftBlock_apply, U, Matrix.one_apply]
    rw [isBlockEncoding_iff, htl]
    have hdiff : (1 : Matrix (Fin 1) (Fin 1) ℂ) - A =
        (-((ε : ℂ))) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j; simp [A]; ring
    rw [hdiff, norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hε.le]
    have h1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := by
      have hdiag : (1 : Matrix (Fin 1) (Fin 1) ℂ) = Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℂ)) := by
        ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
      rw [hdiag, Matrix.l2_opNorm_diagonal]
      simp
    rw [h1, mul_one]
  · intro hreg
    have h2le : 2 ≤ 2 ^ b := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    have h2 := hreg.pow_blockEncoding h2le
    rw [isBlockEncoding_iff, unitaryGroup_pow_val,
      regularizedUnitary_pow_topLeftBlock b 0 U h2le] at h2
    have htl : topLeftBlock 0 U.1 = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j; simp [topLeftBlock_apply, U, Matrix.one_apply]
    rw [htl, one_pow] at h2
    have hA2 : A ^ 2 = ((((1 + ε) ^ 2 : ℝ) : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [sq, smul_mul_smul_comm, mul_one]
      push_cast
      rw [sq]
    have hdiff : (1 : Matrix (Fin 1) (Fin 1) ℂ) - A ^ 2 =
        (-((((2 * ε + ε ^ 2 : ℝ) : ℂ)))) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [hA2]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> ring
    rw [hdiff, norm_smul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by nlinarith)] at h2
    have h1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := by
      have hdiag : (1 : Matrix (Fin 1) (Fin 1) ℂ) = Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℂ)) := by
        ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
      rw [hdiag, Matrix.l2_opNorm_diagonal]
      simp
    rw [h1, mul_one] at h2
    push_cast at h2
    nlinarith

/-! ### Worked `2`-Regular Example and Non-`(n + 1)`-Regularity (`main.tex:438, 616-659`) -/

/-- Extract the `(r, c)` block of a `1`-ancilla unitary `U` on `(Fin 1 → Bool) × ι`
(`main.tex:619-623`). -/
def ancillaBlock {ι : Type*} (U : Matrix ((Fin 1 → Bool) × ι) ((Fin 1 → Bool) × ι) ℂ)
    (r c : Bool) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ U (fun _ ↦ r, i) (fun _ ↦ c, j)

/-- Entrywise formula for `ancillaBlock`. -/
theorem ancillaBlock_apply {ι : Type*}
    (U : Matrix ((Fin 1 → Bool) × ι) ((Fin 1 → Bool) × ι) ℂ) (r c : Bool) (i j : ι) :
    ancillaBlock U r c i j = U (fun _ ↦ r, i) (fun _ ↦ c, j) := by rfl

private lemma ancZero_one_eq : ancZero 1 = fun _ ↦ false := by
  ext k; exact ancZero_apply 1 k

/-- The `(false, false)` block coincides with `topLeftBlock 1 U`. -/
theorem ancillaBlock_false_false {ι : Type*}
    (U : Matrix ((Fin 1 → Bool) × ι) ((Fin 1 → Bool) × ι) ℂ) :
    ancillaBlock U false false = topLeftBlock 1 U := by
  ext i j
  rw [ancillaBlock_apply, topLeftBlock_apply, ancZero_one_eq]

/-- Top-left block of `U_A^2` equals `A^2 + B C` (`main.tex:626`). -/
theorem topLeftBlock_sq_one_ancilla {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ((Fin 1 → Bool) × ι) ((Fin 1 → Bool) × ι) ℂ) :
    topLeftBlock 1 (U ^ 2) =
      ancillaBlock U false false ^ 2 +
        ancillaBlock U false true * ancillaBlock U true false := by
  ext i j
  rw [topLeftBlock_apply, ancZero_one_eq, sq, sq, Matrix.mul_apply, Fintype.sum_prod_type]
  have hsum : ∀ f : (Fin 1 → Bool) → ℂ,
      (∑ b : Fin 1 → Bool, f b) = f (fun _ ↦ false) + f (fun _ ↦ true) := by
    intro f
    let e : (Fin 1 → Bool) ≃ Bool :=
      { toFun := fun b ↦ b 0
        invFun := fun x _ ↦ x
        left_inv := fun b ↦ by ext k; fin_cases k; rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.sum_equiv e _ (fun x : Bool ↦ f (fun _ ↦ x)) (fun b ↦ by
      congr 1; ext k; fin_cases k; rfl)]
    simp [add_comm]
  rw [hsum]
  simp only [Matrix.add_apply, Matrix.mul_apply, ancillaBlock_apply]

/-- Extract the `((c₁, o₁), (c₂, o₂))` block of a `2`-ancilla matrix on `(Fin 2 → Bool) × ι`. -/
def twoAncillaBlock {ι : Type*}
    (M : Matrix ((Fin 2 → Bool) × ι) ((Fin 2 → Bool) × ι) ℂ)
    (c₁ o₁ c₂ o₂ : Bool) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ M (![c₁, o₁], i) (![c₂, o₂], j)

private lemma splitCounterAncilla_one_one (c o : Bool) :
    splitCounterAncilla 1 1 ![c, o] = (fun _ ↦ c, fun _ ↦ o) := by
  ext k <;> fin_cases k <;> rfl

/-- Exact `4 × 4` block matrix of `U_{A,2} = regularizedUnitary 1 1 U` (`main.tex:634-639`):
```
[ A  B  0  0 ]
[ 0  0  C  D ]
[ 0  0  A  B ]
[ C  D  0  0 ]
```
in basis order `(0,0), (0,1), (1,0), (1,1)` for `(counter, origAncilla)`. -/
theorem regularizedUnitary_two_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ((Fin 1 → Bool) × ι) ℂ) (c₁ o₁ c₂ o₂ : Bool) :
    twoAncillaBlock (regularizedUnitary 1 1 U).1 c₁ o₁ c₂ o₂ =
      if (if o₁ then c₁ = !c₂ else c₁ = c₂) then ancillaBlock U.1 o₁ o₂ else 0 := by
  ext i j
  change (regUnitarySplit 1 1 U).1
      (splitCounterAncilla 1 1 ![c₁, o₁], i) (splitCounterAncilla 1 1 ![c₂, o₂], j) = _
  rw [splitCounterAncilla_one_one, splitCounterAncilla_one_one, regUnitarySplit_apply]
  have hinc : incPerm 1 (fun _ : Fin 1 ↦ c₂) = fun _ : Fin 1 ↦ !c₂ := by
    ext k; exact incPerm_one_apply (fun _ ↦ c₂) k
  rw [hinc]
  have ho : ((fun _ : Fin 1 ↦ o₁) = ancZero 1) ↔ (o₁ = false) := by
    rw [ancZero_one_eq]
    constructor
    · intro h; exact congrFun h 0
    · intro h; ext k; rw [h]
  have hft : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
    have h0 := congrFun h 0
    cases h0
  cases o₁ <;> cases c₁ <;> cases c₂ <;> simp [ho, hft, hft.symm, ancillaBlock_apply]

/-- Exact `4 × 4` block matrix of `U_{A,2}^2` (`main.tex:643-648`):
```
[ A²  AB  BC  BD ]
[ DC  D²  CA  CB ]
[ BC  BD  A²  AB ]
[ CA  CB  DC  D² ]
```
-/
theorem regularizedUnitary_two_sq_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ((Fin 1 → Bool) × ι) ℂ) (c₁ o₁ c₂ o₂ : Bool) :
    twoAncillaBlock ((regularizedUnitary 1 1 U).1 ^ 2) c₁ o₁ c₂ o₂ =
      if c₁ = c₂ then
        if o₁ then
          ancillaBlock U.1 true true * ancillaBlock U.1 true o₂
        else
          ancillaBlock U.1 false false * ancillaBlock U.1 false o₂
      else
        if o₁ then
          ancillaBlock U.1 true false * ancillaBlock U.1 false o₂
        else
          ancillaBlock U.1 false true * ancillaBlock U.1 true o₂ := by
  have hsum4 : ∀ f : (Fin 2 → Bool) → ℂ,
      (∑ x : Fin 2 → Bool, f x) =
        f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
    intro f
    let e : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun x ↦ (x 0, x 1)
        invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun x ↦ by ext k; fin_cases k <;> rfl
        right_inv := fun p ↦ by rfl }
    rw [Fintype.sum_equiv e _ (fun p : Bool × Bool ↦ f ![p.1, p.2]) (fun x ↦ by
      congr 1; ext k; fin_cases k <;> rfl)]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    ring
  ext i j
  change ((regularizedUnitary 1 1 U).1 ^ 2) (![c₁, o₁], i) (![c₂, o₂], j) = _
  rw [sq, Matrix.mul_apply, Fintype.sum_prod_type, hsum4]
  have hblock : ∀ a₁ b₁ a₂ b₂ x y,
      (regularizedUnitary 1 1 U).1 (![a₁, b₁], x) (![a₂, b₂], y) =
        twoAncillaBlock (regularizedUnitary 1 1 U).1 a₁ b₁ a₂ b₂ x y :=
    fun _ _ _ _ _ _ ↦ rfl
  simp_rw [hblock, regularizedUnitary_two_blocks]
  cases c₁ <;> cases o₁ <;> cases c₂ <;> cases o₂ <;>
    simp [Matrix.mul_apply]

/-- Top-left block of `U_{A,2}^3` equals `A^3 + B D C` (`main.tex:650`). -/
theorem regularizedUnitary_two_cube_topLeftBlock {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ((Fin 1 → Bool) × ι) ℂ) :
    topLeftBlock 2 ((regularizedUnitary 1 1 U).1 ^ 3) =
      ancillaBlock U.1 false false ^ 3 +
        ancillaBlock U.1 false true * ancillaBlock U.1 true true *
          ancillaBlock U.1 true false := by
  have hsum4 : ∀ f : (Fin 2 → Bool) → ℂ,
      (∑ x : Fin 2 → Bool, f x) =
        f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
    intro f
    let e : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun x ↦ (x 0, x 1)
        invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun x ↦ by ext k; fin_cases k <;> rfl
        right_inv := fun p ↦ by rfl }
    rw [Fintype.sum_equiv e _ (fun p : Bool × Bool ↦ f ![p.1, p.2]) (fun x ↦ by
      congr 1; ext k; fin_cases k <;> rfl)]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    ring
  have hanc : ancZero 2 = ![false, false] := by
    ext k; fin_cases k <;> simp [ancZero_apply]
  ext i j
  rw [topLeftBlock_apply, hanc, pow_succ, Matrix.mul_apply, Fintype.sum_prod_type, hsum4]
  have hsq : ∀ a₁ b₁ a₂ b₂ x y,
      ((regularizedUnitary 1 1 U).1 ^ 2) (![a₁, b₁], x) (![a₂, b₂], y) =
        twoAncillaBlock ((regularizedUnitary 1 1 U).1 ^ 2) a₁ b₁ a₂ b₂ x y :=
    fun _ _ _ _ _ _ ↦ rfl
  have h1 : ∀ a₁ b₁ a₂ b₂ x y,
      (regularizedUnitary 1 1 U).1 (![a₁, b₁], x) (![a₂, b₂], y) =
        twoAncillaBlock (regularizedUnitary 1 1 U).1 a₁ b₁ a₂ b₂ x y :=
    fun _ _ _ _ _ _ ↦ rfl
  simp_rw [hsq, h1, regularizedUnitary_two_sq_blocks, regularizedUnitary_two_blocks]
  simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false,
    Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Matrix.add_apply, pow_succ, Matrix.mul_apply, sq, Matrix.mul_apply]

/-- Worked polynomial transformation `P(z) = (1 + z^2) / 2` on `U_{A,2}` (`main.tex:651-658`). -/
theorem regularizedUnitary_two_quad_poly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ((Fin 1 → Bool) × ι) ℂ) :
    let P : Polynomial ℂ := Polynomial.C ((2 : ℂ)⁻¹) * (1 + Polynomial.X ^ 2)
    topLeftBlock 2 (Polynomial.aeval (regularizedUnitary 1 1 U).1 P) =
      Polynomial.aeval (topLeftBlock 1 U.1) P := by
  intro P
  have hdeg : P.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_X_pow_le 2))
  have hreg : IsNRegularBlockEncoding 2 0 2 (regularizedUnitary 1 1 U) (topLeftBlock 1 U.1) := by
    have h := block_encoding_regularization_exact 1 1 (U := U) (A := topLeftBlock 1 U.1)
      (isBlockEncoding_zero_of_eq rfl)
    simpa using h
  have hPnorm : ∀ z : ℂ, ‖z‖ < 1 → ‖P.eval z‖ ≤ 1 := by
    intro z hz
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, norm_mul, norm_inv,
      Complex.norm_ofNat]
    have htri : ‖1 + z ^ 2‖ ≤ 2 := by
      have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      calc
        ‖1 + z ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2‖ := norm_add_le _ _
        _ = 1 + ‖z‖ ^ 2 := by rw [norm_one, norm_pow]
        _ ≤ 2 := by linarith
    linarith
  exact eigenvalue_transformation_robustness_exact hdeg hPnorm hreg

/-- Sharpness witness (`main.tex:438, 650`): there exists an exact `(1, 0)`-block-encoding `U`
of `A` (the single-qubit Hadamard gate) such that `regularizedUnitary 1 1 U` is `2`-regular, yet
`U_A^2` does not block-encode `A^2` and `regularizedUnitary 1 1 U` is NOT `3`-regular. -/
theorem regularizedUnitary_not_succ_regular :
    ∃ (U : Matrix.unitaryGroup ((Fin 1 → Bool) × Fin 1) ℂ) (A : Matrix (Fin 1) (Fin 1) ℂ),
      IsBlockEncoding 1 0 U A ∧
      topLeftBlock 1 (U.1 ^ 2) ≠ A ^ 2 ∧
      IsNRegularBlockEncoding 2 0 2 (regularizedUnitary 1 1 U) A ∧
      ¬ IsNRegularBlockEncoding 2 0 3 (regularizedUnitary 1 1 U) A := by
  let H : Matrix.unitaryGroup ((Fin 1 → Bool) × Fin 1) ℂ :=
    ⟨Matrix.of fun p q ↦ (Cslib.Quantum.Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        p.1 q.1, by
      have hH : star (Cslib.Quantum.Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
          (Cslib.Quantum.Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 :=
        (Matrix.mem_unitaryGroup_iff').mp Cslib.Quantum.Gate.hadamard.property
      rw [Matrix.mem_unitaryGroup_iff']
      ext ⟨b₁, i⟩ ⟨b₂, j⟩
      fin_cases i; fin_cases j
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.star_apply, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq,
        Fintype.sum_unique, and_true]
      have h1 := congrFun (congrFun hH b₁) b₂
      simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using h1⟩
  let A : Matrix (Fin 1) (Fin 1) ℂ := topLeftBlock 1 H.1
  have hH_block : ∀ r c : Bool,
      ancillaBlock H.1 r c 0 0 =
        (if r && c then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    intro r c
    change (Cslib.Quantum.Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (fun _ ↦ r) (fun _ ↦ c) = _
    rw [Cslib.Quantum.Gate.hadamard_apply]
  have hsqrt_ne : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  refine ⟨H, A, isBlockEncoding_zero_of_eq rfl, ?_, ?_, ?_⟩
  · intro heq
    have hsq := congrFun (congrFun (topLeftBlock_sq_one_ancilla H.1) 0) 0
    rw [heq] at hsq
    simp only [A, ancillaBlock_false_false, Matrix.add_apply, Matrix.mul_apply,
      Fintype.sum_unique, Fin.default_eq_zero] at hsq
    have hzero : ancillaBlock H.1 false true 0 0 * ancillaBlock H.1 true false 0 0 = 0 := by
      have h1 : (topLeftBlock 1 H.1 ^ 2) 0 0 + 0 =
          (topLeftBlock 1 H.1 ^ 2) 0 0 +
            ancillaBlock H.1 false true 0 0 * ancillaBlock H.1 true false 0 0 := by
        simpa using hsq
      exact (add_left_cancel h1).symm
    rw [hH_block false true, hH_block true false] at hzero
    simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, one_mul] at hzero
    exact mul_ne_zero hsqrt_ne hsqrt_ne hzero
  · have h := block_encoding_regularization_exact 1 1 (U := H) (A := A)
      (isBlockEncoding_zero_of_eq rfl)
    simpa using h
  · intro h3
    have hcube := h3.pow_blockEncoding (le_refl 3)
    rw [mul_zero] at hcube
    have hcube_eq := hcube.topLeftBlock_eq
    rw [unitaryGroup_pow_val, regularizedUnitary_two_cube_topLeftBlock] at hcube_eq
    have h0 := congrFun (congrFun hcube_eq 0) 0
    simp only [A, ancillaBlock_false_false, Matrix.add_apply, Matrix.mul_apply,
      Fintype.sum_unique, Fin.default_eq_zero] at h0
    have hzero : ancillaBlock H.1 false true 0 0 * ancillaBlock H.1 true true 0 0 *
        ancillaBlock H.1 true false 0 0 = 0 := by
      have h1 : (topLeftBlock 1 H.1 ^ 3) 0 0 +
          ancillaBlock H.1 false true 0 0 * ancillaBlock H.1 true true 0 0 *
            ancillaBlock H.1 true false 0 0 = (topLeftBlock 1 H.1 ^ 3) 0 0 + 0 := by
        simpa using h0
      exact add_left_cancel h1
    rw [hH_block false true, hH_block true true, hH_block true false] at hzero
    simp only [Bool.false_and, Bool.and_self, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, one_mul, neg_mul] at hzero
    have hne : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hsqrt_ne (neg_ne_zero.mpr hsqrt_ne)) hsqrt_ne
    exact hne hzero

end

end Papers.arxiv_2604_19688
