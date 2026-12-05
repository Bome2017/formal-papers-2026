module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Li, Ji Guan, Mingsheng Ying,
   "QSeqSim: A Symbolic Simulator for Qiskit While Loops Using Sequential Quantum Circuits",
   arXiv:2605.14881, https://arxiv.org/abs/2605.14881, DOI:
   https://doi.org/10.1007/978-3-032-26204-2_30. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Papers.arxiv_2605_14881.BitSlice
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Boolean Bit-Slice Clifford+T Gate Transformations

This module formalizes the Boolean gate update rules for the Clifford+T gate set
`{X, Z, H, S, T, CNOT}` on bit-sliced states `(k, {F_x^i})` (Tsai et al., 2021), as invoked by
`BDDCombSim`, Algorithm 1 (`Simulator`), Algorithm 2 (`BDDSeqSim`), and the Repeat-Until-Success
worked example of `QSeqSim` (`arXiv:2605.14881`, Sections 4 and Appendix E).

All signed arithmetic on bit slices is implemented via genuine Boolean ripple-carry addition,
subtraction, and two's-complement negation on `Fin r → Bool`, and proved sound against the exact
unitary gate actions of `Cslib.Quantum.PlacedGate.eval` and `Cslib.Quantum.Circuit.eval`.

## Main definitions

* `Papers.arxiv_2605_14881.bitAdd`, `bitSub`, `bitNeg`: ripple-carry Boolean arithmetic on
  `r`-bit two's-complement bit vectors.
* `Papers.arxiv_2605_14881.phaseS`: single-qubit phase gate `S = T² = diag(1, i)`.
* `Papers.arxiv_2605_14881.CliffordTGate`: inductive syntax for `{X, Z, H, S, T, CNOT}` on `n`
  qubits, with unitary semantics `toPlacedGate` and symbolic Boolean update `applyGate`.
* `Papers.arxiv_2605_14881.GateNoOverflow`, `CircuitNoOverflow`: exact `r`-bit two's-complement
  no-overflow conditions for bit-sliced gate simulation.

## Main results

* `Papers.arxiv_2605_14881.decodeTwosComp_bitAdd`, `decodeTwosComp_bitSub`,
  `decodeTwosComp_bitNeg`: exactness of Boolean ripple-carry two's-complement arithmetic.
* `Papers.arxiv_2605_14881.applyGate_sound`: every overflow-free Boolean gate update agrees
  exactly with `Cslib.Quantum.PlacedGate.eval`.
* `Papers.arxiv_2605_14881.applyCircuit_sound`: soundness for arbitrary Clifford+T circuits.
-/

public section

namespace Papers.arxiv_2605_14881

open Finset

/-! ### Boolean Ripple-Carry Two's-Complement Arithmetic -/

/-- `r`-bit ripple-carry adder on bit vectors `Fin r → Bool` with carry-in `cin`, returning the
`r`-bit sum and carry-out bit. -/
def bitAddCarry : ∀ (r : ℕ), (Fin r → Bool) → (Fin r → Bool) → Bool → (Fin r → Bool) × Bool
  | 0, _, _, cin => (Fin.elim0, cin)
  | r + 1, a, b, cin =>
    let s0 := (a 0 ^^ b 0) ^^ cin
    let c0 := (a 0 && b 0) || (cin && (a 0 ^^ b 0))
    let rest := bitAddCarry r (fun i ↦ a i.succ) (fun i ↦ b i.succ) c0
    (Fin.cons s0 rest.1, rest.2)

/-- `r`-bit Boolean two's-complement addition `a + b`. -/
def bitAdd {r : ℕ} (a b : Fin r → Bool) : Fin r → Bool :=
  (bitAddCarry r a b false).1

/-- `r`-bit Boolean two's-complement subtraction `a - b = a + (~b) + 1`. -/
def bitSub {r : ℕ} (a b : Fin r → Bool) : Fin r → Bool :=
  (bitAddCarry r a (fun i ↦ !b i) true).1

/-- `r`-bit Boolean two's-complement negation `-b = (~b) + 1`. -/
def bitNeg {r : ℕ} (b : Fin r → Bool) : Fin r → Bool :=
  (bitAddCarry r (fun _ ↦ false) (fun i ↦ !b i) true).1

private theorem decodeUnsigned_bitAddCarry (r : ℕ) (a b : Fin r → Bool) (cin : Bool) :
    decodeUnsigned (bitAddCarry r a b cin).1 +
        2 ^ r * (if (bitAddCarry r a b cin).2 then 1 else 0) =
      decodeUnsigned a + decodeUnsigned b + (if cin then 1 else 0) := by
  induction r generalizing cin with
  | zero =>
    simp only [bitAddCarry, decodeUnsigned_zero, zero_add, pow_zero, one_mul]
    rfl
  | succ r ih =>
    simp only [bitAddCarry]
    set s0 := (a 0 ^^ b 0) ^^ cin
    set c0 := (a 0 && b 0) || (cin && (a 0 ^^ b 0))
    have hbit :
        (if s0 then 1 else 0) + 2 * (if c0 then 1 else 0) =
          (if a 0 then 1 else 0) + (if b 0 then 1 else 0) + (if cin then 1 else 0) := by
      cases ha : a 0 <;> cases hb : b 0 <;> cases cin <;> simp [s0, c0, ha, hb]
    have hih := ih (fun i ↦ a i.succ) (fun i ↦ b i.succ) c0
    rw [decodeUnsigned_succ (Fin.cons s0 _), decodeUnsigned_succ a, decodeUnsigned_succ b]
    simp only [Fin.cons_zero, Fin.cons_succ]
    change (if s0 then 1 else 0) +
        2 * decodeUnsigned (bitAddCarry r (fun i ↦ a i.succ) (fun i ↦ b i.succ) c0).1 +
        2 ^ (r + 1) *
          (if (bitAddCarry r (fun i ↦ a i.succ) (fun i ↦ b i.succ) c0).2 then 1 else 0) = _
    rw [pow_succ', mul_assoc]
    linarith

private theorem decodeUnsigned_not_add (r : ℕ) (b : Fin r → Bool) :
    decodeUnsigned b + decodeUnsigned (fun i ↦ !b i) + 1 = 2 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [decodeUnsigned_succ b, decodeUnsigned_succ (fun i ↦ !b i)]
    have hih := ih (fun i ↦ b i.succ)
    have h0 : (if b 0 then 1 else 0) + (if !b 0 then 1 else 0) = 1 := by
      cases b 0 <;> rfl
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
    omega

private theorem twosComp_eq_of_modEq {r : ℕ} (hr : 1 ≤ r) {b : Fin r → Bool} {z : ℤ}
    (hcong : decodeTwosComp b ≡ z [ZMOD (2 ^ r : ℤ)])
    (hlo : -(2 ^ (r - 1) : ℤ) ≤ z) (hhi : z < (2 ^ (r - 1) : ℤ)) :
    decodeTwosComp b = z := by
  obtain ⟨hdlo, hdhi⟩ := decodeTwosComp_bounds hr b
  have hpow : (2 ^ r : ℤ) = 2 * (2 ^ (r - 1) : ℤ) := by
    cases r with
    | zero => omega
    | succ r => simp [pow_succ]; ring
  rw [Int.modEq_iff_dvd] at hcong
  obtain ⟨m, hm⟩ := hcong
  have hm0 : m = 0 := by nlinarith [hpow, hlo, hhi, hdlo, hdhi]
  rw [hm0, mul_zero] at hm
  linarith

/-- Signed `r`-bit ripple-carry addition satisfies modular congruence modulo `2^r`. -/
theorem decodeTwosComp_bitAdd_modEq {r : ℕ} (a b : Fin r → Bool) :
    decodeTwosComp (bitAdd a b) ≡ decodeTwosComp a + decodeTwosComp b [ZMOD (2 ^ r : ℤ)] := by
  have hu : (decodeUnsigned (bitAdd a b) : ℤ) ≡
      (decodeUnsigned a : ℤ) + (decodeUnsigned b : ℤ) [ZMOD (2 ^ r : ℤ)] := by
    have h := decodeUnsigned_bitAddCarry r a b false
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h
    rw [Int.modEq_iff_dvd]
    refine ⟨(if (bitAddCarry r a b false).2 then (1 : ℤ) else 0), ?_⟩
    have hZ : (decodeUnsigned (bitAdd a b) : ℤ) +
        (2 ^ r : ℤ) * (if (bitAddCarry r a b false).2 then 1 else 0) =
        (decodeUnsigned a : ℤ) + (decodeUnsigned b : ℤ) := by
      unfold bitAdd
      exact_mod_cast h
    linarith
  exact (decodeTwosComp_modEq_unsigned _).trans
    (hu.trans ((decodeTwosComp_modEq_unsigned a).symm.add (decodeTwosComp_modEq_unsigned b).symm))

/-- Signed `r`-bit ripple-carry addition is exact whenever the sum does not overflow. -/
theorem decodeTwosComp_bitAdd {r : ℕ} (hr : 1 ≤ r) (a b : Fin r → Bool)
    (hlo : -(2 ^ (r - 1) : ℤ) ≤ decodeTwosComp a + decodeTwosComp b)
    (hhi : decodeTwosComp a + decodeTwosComp b < (2 ^ (r - 1) : ℤ)) :
    decodeTwosComp (bitAdd a b) = decodeTwosComp a + decodeTwosComp b :=
  twosComp_eq_of_modEq hr (decodeTwosComp_bitAdd_modEq a b) hlo hhi

/-- Signed `r`-bit ripple-carry subtraction is exact whenever the difference does not overflow. -/
theorem decodeTwosComp_bitSub {r : ℕ} (hr : 1 ≤ r) (a b : Fin r → Bool)
    (hlo : -(2 ^ (r - 1) : ℤ) ≤ decodeTwosComp a - decodeTwosComp b)
    (hhi : decodeTwosComp a - decodeTwosComp b < (2 ^ (r - 1) : ℤ)) :
    decodeTwosComp (bitSub a b) = decodeTwosComp a - decodeTwosComp b := by
  apply twosComp_eq_of_modEq hr _ hlo hhi
  have hu : (decodeUnsigned (bitSub a b) : ℤ) ≡
      (decodeUnsigned a : ℤ) - (decodeUnsigned b : ℤ) [ZMOD (2 ^ r : ℤ)] := by
    have h := decodeUnsigned_bitAddCarry r a (fun i ↦ !b i) true
    have hnot := decodeUnsigned_not_add r b
    simp only [↓reduceIte] at h
    rw [Int.modEq_iff_dvd]
    refine ⟨(if (bitAddCarry r a (fun i ↦ !b i) true).2 then (1 : ℤ) else 0) - 1, ?_⟩
    have hZ : (decodeUnsigned (bitSub a b) : ℤ) +
        (2 ^ r : ℤ) * (if (bitAddCarry r a (fun i ↦ !b i) true).2 then 1 else 0) =
        (decodeUnsigned a : ℤ) + (decodeUnsigned (fun i ↦ !b i) : ℤ) + 1 := by
      unfold bitSub
      exact_mod_cast h
    have hnotZ : (decodeUnsigned b : ℤ) + (decodeUnsigned (fun i ↦ !b i) : ℤ) + 1 =
        (2 ^ r : ℤ) := by
      exact_mod_cast hnot
    linarith
  exact (decodeTwosComp_modEq_unsigned _).trans
    (hu.trans ((decodeTwosComp_modEq_unsigned a).symm.sub (decodeTwosComp_modEq_unsigned b).symm))

/-- Signed `r`-bit two's-complement negation is exact whenever `decodeTwosComp b ≠ -2^(r-1)`. -/
theorem decodeTwosComp_bitNeg {r : ℕ} (hr : 1 ≤ r) (b : Fin r → Bool)
    (hlo : -(2 ^ (r - 1) : ℤ) < decodeTwosComp b) :
    decodeTwosComp (bitNeg b) = -decodeTwosComp b := by
  have hb := decodeTwosComp_bounds hr b
  have hsub := decodeTwosComp_bitSub hr (fun _ ↦ false) b
    (by rw [decodeTwosComp_false]; omega)
    (by rw [decodeTwosComp_false]; omega)
  simpa only [bitNeg, bitSub, decodeTwosComp_false, zero_sub] using hsub

/-- Adding the zero bit vector on the right is the identity. -/
theorem bitAdd_false_right {r : ℕ} (a : Fin r → Bool) :
    bitAdd a (fun _ ↦ false) = a := by
  cases r with
  | zero => funext i; exact Fin.elim0 i
  | succ r =>
    apply decodeTwosComp_injective (r + 1)
    have hb := decodeTwosComp_bounds (Nat.succ_pos r) a
    rw [decodeTwosComp_bitAdd (Nat.succ_pos r) a (fun _ ↦ false)
      (by rw [decodeTwosComp_false, add_zero]; exact hb.1)
      (by rw [decodeTwosComp_false, add_zero]; exact hb.2),
      decodeTwosComp_false, add_zero]

/-- Subtracting the zero bit vector on the right is the identity. -/
theorem bitSub_false_right {r : ℕ} (a : Fin r → Bool) :
    bitSub a (fun _ ↦ false) = a := by
  cases r with
  | zero => funext i; exact Fin.elim0 i
  | succ r =>
    apply decodeTwosComp_injective (r + 1)
    have hb := decodeTwosComp_bounds (Nat.succ_pos r) a
    rw [decodeTwosComp_bitSub (Nat.succ_pos r) a (fun _ ↦ false)
      (by rw [decodeTwosComp_false, sub_zero]; exact hb.1)
      (by rw [decodeTwosComp_false, sub_zero]; exact hb.2),
      decodeTwosComp_false, sub_zero]

/-! ### Phase `S` Gate and Wire Embeddings -/

/-- Single-qubit phase gate `S = T² = diag(1, i)`. -/
noncomputable def phaseS : Cslib.Quantum.Gate 1 :=
  Cslib.Quantum.Gate.phaseT * Cslib.Quantum.Gate.phaseT

/-- Matrix entries of `phaseS = diag(1, i)`. -/
theorem phaseS_apply (y x : Fin 1 → Bool) :
    (phaseS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.I else 1) else 0 := by
  change ((Cslib.Quantum.Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (Cslib.Quantum.Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) y x = _
  rw [Matrix.mul_apply]
  have hsum :
      (∑ z : Fin 1 → Bool,
        (Cslib.Quantum.Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y z *
        (Cslib.Quantum.Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) z x) =
      ∑ b : Bool,
        (if y 0 = b then (if b then omega else 1) else 0) *
        (if b = x 0 then (if x 0 then omega else 1) else 0) :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun z ↦ by
      simp only [Cslib.Quantum.Gate.phaseT_apply, ← omega_eq_exp, Equiv.funUnique_apply]
      rfl
  rw [hsum, Fintype.sum_bool]
  cases y 0 <;> cases x 0
  · simp
  · simp
  · simp
  · simp [← sq, omega_sq]

/-- Embedding of a single target qubit `t` into an `n`-qubit register. -/
def singleWire {n : ℕ} (t : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ t, fun i j _ ↦ Subsingleton.elim i j⟩

@[simp]
theorem singleWire_apply {n : ℕ} (t : Fin n) (i : Fin 1) : singleWire t i = t := by
  rfl

/-- Embedding of a distinct `(control, target)` pair `(c, t)` into an `n`-qubit register. -/
def pairWire {n : ℕ} (c t : Fin n) (hct : c ≠ t) : Fin 2 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then c else t, fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩

@[simp]
theorem pairWire_apply_zero {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    pairWire c t hct 0 = c := by
  rfl

@[simp]
theorem pairWire_apply_one {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    pairWire c t hct 1 = t := by
  rfl

/-! ### Exact Action of Placed Clifford+T Gates on `Qubits n` -/

private theorem eval_singleWire_diag {n : ℕ} (U : Cslib.Quantum.Gate 1) (t : Fin n)
    (d : Bool → ℂ)
    (hU : ∀ y x : Fin 1 → Bool,
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
        if y 0 = x 0 then d (x 0) else 0)
    (Φ : Cslib.Quantum.Qubits n) (z : Cslib.BitString n) :
    ((Cslib.Quantum.PlacedGate.mk 1 U (singleWire t)).eval Φ).ofLp z = d (z t) * Φ.ofLp z := by
  simp only [Cslib.Quantum.PlacedGate.eval, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec,
    dotProduct, Cslib.Quantum.PlacedGate.matrix_apply, hU]
  rw [Finset.sum_eq_single z]
  · simp only [Function.comp_apply, singleWire_apply, implies_true, ↓reduceIte]
  · intro x _ hxz
    by_cases hoff : ∀ j, (¬∃ i, singleWire t i = j) → z j = x j
    · have hne : z t ≠ x t := by
        intro hzt
        apply hxz
        funext j
        by_cases hjt : j = t
        · subst hjt; exact hzt.symm
        · exact (hoff j fun ⟨_, hi⟩ ↦ hjt hi.symm).symm
      rw [ite_eq_left hoff]
      simp only [Function.comp_apply, singleWire_apply, ite_eq_right hne, zero_mul]
    · rw [ite_eq_right hoff, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ z) hmem

private theorem eval_singleWire_hadamard {n : ℕ} (t : Fin n) (Φ : Cslib.Quantum.Qubits n)
    (z : Cslib.BitString n) :
    ((Cslib.Quantum.PlacedGate.mk 1 Cslib.Quantum.Gate.hadamard (singleWire t)).eval Φ).ofLp z =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (Φ.ofLp (Function.update z t false) +
          (if z t then (-1 : ℂ) else 1) * Φ.ofLp (Function.update z t true)) := by
  simp only [Cslib.Quantum.PlacedGate.eval, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec,
    dotProduct, Cslib.Quantum.PlacedGate.matrix_apply, Cslib.Quantum.Gate.hadamard_apply]
  have hne01 : Function.update z t false ≠ Function.update z t true := by
    intro h
    have h0 := congrFun h t
    simp at h0
  rw [← Finset.sum_subset (s₁ := {Function.update z t false, Function.update z t true})
    (Finset.subset_univ _)]
  · rw [Finset.sum_pair hne01]
    have hoff (b : Bool) :
        ∀ j : Fin n, (¬∃ i : Fin 1, singleWire t i = j) → z j = Function.update z t b j := by
      intro j hj
      have hjt : j ≠ t := fun h ↦ hj ⟨0, h.symm⟩
      simp [Function.update_of_ne hjt]
    rw [ite_eq_left (hoff false), ite_eq_left (hoff true)]
    simp only [Function.comp_apply, singleWire_apply, Function.update_self, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, one_mul, Bool.and_true]
    cases z t
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      ring
    · simp only [↓reduceIte]
      ring
  · intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have hfalse : ¬∀ j : Fin n, (¬∃ i : Fin 1, singleWire t i = j) → z j = x j := by
      intro hoff
      cases hxt : x t
      · apply hx.1
        funext j
        by_cases hjt : j = t
        · subst hjt; simp [hxt]
        · rw [Function.update_of_ne hjt]
          exact (hoff j fun ⟨_, hi⟩ ↦ hjt hi.symm).symm
      · apply hx.2
        funext j
        by_cases hjt : j = t
        · subst hjt; simp [hxt]
        · rw [Function.update_of_ne hjt]
          exact (hoff j fun ⟨_, hi⟩ ↦ hjt hi.symm).symm
    rw [ite_eq_right hfalse, zero_mul]

private theorem eval_singleWire_not {n : ℕ} (t : Fin n) (Φ : Cslib.Quantum.Qubits n)
    (z : Cslib.BitString n) :
    ((Cslib.Quantum.PlacedGate.mk 1 Cslib.Quantum.Gate.not (singleWire t)).eval Φ).ofLp z =
      Φ.ofLp (Function.update z t !(z t)) := by
  have hinv : Function.Involutive (fun x : Cslib.BitString n ↦ Function.update x t !(x t)) := by
    intro x
    funext j
    by_cases hjt : j = t
    · subst hjt; simp
    · simp [Function.update_of_ne hjt]
  refine Cslib.Quantum.PlacedGate.eval_apply_of_involutive _ hinv (fun x ↦ ?_) Φ z
  ext y
  rw [Cslib.Quantum.PlacedGate.eval_ket_apply, Cslib.Quantum.PlacedGate.matrix_apply,
    Cslib.Quantum.Gate.not_apply, Cslib.Quantum.ket_apply]
  have hiff :
      ((∀ j, (¬∃ i, singleWire t i = j) → y j = x j) ∧
        y ∘ singleWire t = fun _ ↦ !(x ∘ singleWire t) 0) ↔
      y = Function.update x t !(x t) := by
    constructor
    · rintro ⟨hoff, h0⟩
      funext j
      by_cases hjt : j = t
      · subst hjt
        simpa only [Function.comp_apply, singleWire_apply, Function.update_self] using congrFun h0 0
      · rw [Function.update_of_ne hjt]
        exact hoff j fun ⟨_, hi⟩ ↦ hjt hi.symm
    · rintro rfl
      refine ⟨fun j hj ↦ ?_, funext fun i ↦ ?_⟩
      · have hjt : j ≠ t := fun h ↦ hj ⟨0, h.symm⟩
        simp [Function.update_of_ne hjt]
      · simp
  by_cases hy : y = Function.update x t !(x t)
  · have h := hiff.mpr hy
    rw [ite_eq_left h.1, ite_eq_left h.2, ite_eq_left hy]
  · rw [ite_eq_right hy]
    by_cases hoff : ∀ j, (¬∃ i, singleWire t i = j) → y j = x j
    · have hne : y ∘ singleWire t ≠ fun _ ↦ !(x ∘ singleWire t) 0 :=
        fun h0 ↦ hy (hiff.mp ⟨hoff, h0⟩)
      rw [ite_eq_left hoff, ite_eq_right hne]
    · rw [ite_eq_right hoff]

private theorem eval_pairWire_cnot {n : ℕ} (c t : Fin n) (hct : c ≠ t)
    (Φ : Cslib.Quantum.Qubits n) (z : Cslib.BitString n) :
    ((Cslib.Quantum.PlacedGate.mk 2 Cslib.Quantum.Gate.cnot (pairWire c t hct)).eval Φ).ofLp z =
      Φ.ofLp (Function.update z t (z t ^^ z c)) := by
  have hinv : Function.Involutive (fun x : Cslib.BitString n ↦
      Function.update x t (x t ^^ x c)) := by
    intro x
    funext j
    by_cases hjt : j = t
    · subst hjt
      simp [Function.update_of_ne hct]
    · simp [Function.update_of_ne hjt]
  refine Cslib.Quantum.PlacedGate.eval_apply_of_involutive _ hinv (fun x ↦ ?_) Φ z
  ext y
  rw [Cslib.Quantum.PlacedGate.eval_ket_apply, Cslib.Quantum.PlacedGate.matrix_apply,
    Cslib.Quantum.Gate.cnot_apply, Cslib.Quantum.ket_apply]
  have hiff :
      ((∀ j, (¬∃ i, pairWire c t hct i = j) → y j = x j) ∧
        y ∘ pairWire c t hct =
          Function.update (x ∘ pairWire c t hct) 1
            ((x ∘ pairWire c t hct) 1 ^^ (x ∘ pairWire c t hct) 0)) ↔
      y = Function.update x t (x t ^^ x c) := by
    constructor
    · rintro ⟨hoff, hp⟩
      funext j
      by_cases hjt : j = t
      · subst hjt
        simpa only [Function.comp_apply, pairWire_apply_one, pairWire_apply_zero,
          Function.update_self] using congrFun hp 1
      · by_cases hjc : j = c
        · subst hjc
          rw [Function.update_of_ne hct]
          have h0 := congrFun hp 0
          simpa only [Function.comp_apply, pairWire_apply_zero, Function.update_of_ne
            (show (0 : Fin 2) ≠ 1 by decide)] using h0
        · rw [Function.update_of_ne hjt]
          exact hoff j fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all
    · rintro rfl
      refine ⟨fun j hj ↦ ?_, funext fun i ↦ ?_⟩
      · have hjt : j ≠ t := fun h ↦ hj ⟨1, by simp [h]⟩
        simp [Function.update_of_ne hjt]
      · fin_cases i
        · simp [Function.update_of_ne hct]
        · simp
  by_cases hy : y = Function.update x t (x t ^^ x c)
  · have h := hiff.mpr hy
    rw [ite_eq_left h.1, ite_eq_left h.2, ite_eq_left hy]
  · rw [ite_eq_right hy]
    by_cases hoff : ∀ j, (¬∃ i, pairWire c t hct i = j) → y j = x j
    · have hne :
          y ∘ pairWire c t hct ≠
            Function.update (x ∘ pairWire c t hct) 1
              ((x ∘ pairWire c t hct) 1 ^^ (x ∘ pairWire c t hct) 0) :=
        fun hp ↦ hy (hiff.mp ⟨hoff, hp⟩)
      rw [ite_eq_left hoff, ite_eq_right hne]
    · rw [ite_eq_right hoff]

/-! ### Clifford+T Gate Syntax, Boolean Updates, and Soundness -/

/-- Clifford+T gates on an `n`-qubit register supported by the Boolean kernel `BDDCombSim`
(`arXiv:2605.14881`, Section 4). -/
inductive CliffordTGate (n : ℕ) : Type
  | x (t : Fin n)
  | z (t : Fin n)
  | h (t : Fin n)
  | s (t : Fin n)
  | tGate (t : Fin n)
  | cnot (c t : Fin n) (hct : c ≠ t)
  deriving DecidableEq

/-- Exact unitary placed-gate semantics of a `CliffordTGate` in `Cslib.Quantum.PlacedGate`. -/
noncomputable def CliffordTGate.toPlacedGate {n : ℕ} :
    CliffordTGate n → Cslib.Quantum.PlacedGate n
  | .x t => ⟨1, Cslib.Quantum.Gate.not, singleWire t⟩
  | .z t => ⟨1, Cslib.Quantum.Gate.pauliZ, singleWire t⟩
  | .h t => ⟨1, Cslib.Quantum.Gate.hadamard, singleWire t⟩
  | .s t => ⟨1, phaseS, singleWire t⟩
  | .tGate t => ⟨1, Cslib.Quantum.Gate.phaseT, singleWire t⟩
  | .cnot c t hct => ⟨2, Cslib.Quantum.Gate.cnot, pairWire c t hct⟩

/-- Unitary circuit semantics of a list of `CliffordTGate`s in `Cslib.Quantum.Circuit`. -/
noncomputable def toQuantumCircuit {n : ℕ} (C : List (CliffordTGate n)) :
    Cslib.Quantum.Circuit n :=
  C.map CliffordTGate.toPlacedGate

@[simp]
theorem toQuantumCircuit_nil (n : ℕ) : toQuantumCircuit ([] : List (CliffordTGate n)) = [] := by
  rfl

@[simp]
theorem toQuantumCircuit_cons {n : ℕ} (g : CliffordTGate n) (C : List (CliffordTGate n)) :
    toQuantumCircuit (g :: C) = g.toPlacedGate :: toQuantumCircuit C := by
  rfl

/-- Coordinatewise action of `CliffordTGate.x t` on `Qubits n`. -/
theorem eval_gate_x {n : ℕ} (t : Fin n) (Φ : Cslib.Quantum.Qubits n) (z : Cslib.BitString n) :
    ((CliffordTGate.x t).toPlacedGate.eval Φ).ofLp z = Φ.ofLp (Function.update z t !(z t)) :=
  eval_singleWire_not t Φ z

/-- Coordinatewise action of `CliffordTGate.cnot c t hct` on `Qubits n`. -/
theorem eval_gate_cnot {n : ℕ} (c t : Fin n) (hct : c ≠ t) (Φ : Cslib.Quantum.Qubits n)
    (z : Cslib.BitString n) :
    ((CliffordTGate.cnot c t hct).toPlacedGate.eval Φ).ofLp z =
      Φ.ofLp (Function.update z t (z t ^^ z c)) :=
  eval_pairWire_cnot c t hct Φ z

/-- Coordinatewise action of `CliffordTGate.h t` on `Qubits n`. -/
theorem eval_gate_h {n : ℕ} (t : Fin n) (Φ : Cslib.Quantum.Qubits n) (z : Cslib.BitString n) :
    ((CliffordTGate.h t).toPlacedGate.eval Φ).ofLp z =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (Φ.ofLp (Function.update z t false) +
          (if z t then (-1 : ℂ) else 1) * Φ.ofLp (Function.update z t true)) :=
  eval_singleWire_hadamard t Φ z

/-- Coordinatewise action of `CliffordTGate.tGate t` on `Qubits n`. -/
theorem eval_gate_tGate {n : ℕ} (t : Fin n) (Φ : Cslib.Quantum.Qubits n) (z : Cslib.BitString n) :
    ((CliffordTGate.tGate t).toPlacedGate.eval Φ).ofLp z =
      (if z t then omega else 1) * Φ.ofLp z :=
  eval_singleWire_diag _ t (fun b ↦ if b then omega else 1)
    (fun y x ↦ by rw [Cslib.Quantum.Gate.phaseT_apply, ← omega_eq_exp]) Φ z

/-- Boolean bit-slice gate update rule on `(k, {F_x^i})` for each Clifford+T gate
(Tsai et al., 2021; `QSeqSim`, Section 4). -/
def applyGate {n r : ℕ} (ψ : BitSlicedState n r) : CliffordTGate n → BitSlicedState n r
  | .x t =>
    { scale := ψ.scale
      slice := fun x i z ↦ ψ.slice x i (Function.update z t !(z t)) }
  | .cnot c t _ =>
    { scale := ψ.scale
      slice := fun x i z ↦ ψ.slice x i (Function.update z t (z t ^^ z c)) }
  | .z t =>
    { scale := ψ.scale
      slice := fun x i z ↦
        if z t then bitNeg (fun j ↦ ψ.slice x j z) i else ψ.slice x i z }
  | .s t =>
    { scale := ψ.scale
      slice := fun x i z ↦
        if z t then
          match x with
          | .a => ψ.slice .c i z
          | .b => ψ.slice .d i z
          | .c => bitNeg (fun j ↦ ψ.slice .a j z) i
          | .d => bitNeg (fun j ↦ ψ.slice .b j z) i
        else ψ.slice x i z }
  | .tGate t =>
    { scale := ψ.scale
      slice := fun x i z ↦
        if z t then
          match x with
          | .a => ψ.slice .b i z
          | .b => ψ.slice .c i z
          | .c => ψ.slice .d i z
          | .d => bitNeg (fun j ↦ ψ.slice .a j z) i
        else ψ.slice x i z }
  | .h t =>
    { scale := ψ.scale + 1
      slice := fun x i z ↦
        let f0 : Fin r → Bool := fun j ↦ ψ.slice x j (Function.update z t false)
        let f1 : Fin r → Bool := fun j ↦ ψ.slice x j (Function.update z t true)
        if z t then bitSub f0 f1 i else bitAdd f0 f1 i }

/-- Exact `r`-bit two's-complement no-overflow condition ensuring that `applyGate ψ g` represents
the exact amplitudes without signed integer wrap-around. -/
def GateNoOverflow {n r : ℕ} (ψ : BitSlicedState n r) : CliffordTGate n → Prop
  | .x _ => True
  | .cnot _ _ _ => True
  | .z t => 1 ≤ r ∧ ∀ x z, z t = true → -(2 ^ (r - 1) : ℤ) < ψ.coeff x z
  | .s t => 1 ≤ r ∧ ∀ z, z t = true →
      -(2 ^ (r - 1) : ℤ) < ψ.coeff .a z ∧ -(2 ^ (r - 1) : ℤ) < ψ.coeff .b z
  | .tGate t => 1 ≤ r ∧ ∀ z, z t = true → -(2 ^ (r - 1) : ℤ) < ψ.coeff .a z
  | .h t => 1 ≤ r ∧ ∀ x z,
      -(2 ^ (r - 1) : ℤ) ≤
        ψ.coeff x (Function.update z t false) + ψ.coeff x (Function.update z t true) ∧
      ψ.coeff x (Function.update z t false) + ψ.coeff x (Function.update z t true) <
        (2 ^ (r - 1) : ℤ) ∧
      -(2 ^ (r - 1) : ℤ) ≤
        ψ.coeff x (Function.update z t false) - ψ.coeff x (Function.update z t true) ∧
      ψ.coeff x (Function.update z t false) - ψ.coeff x (Function.update z t true) <
        (2 ^ (r - 1) : ℤ)

/-- **Soundness of Boolean Clifford+T gate updates**: whenever `GateNoOverflow ψ g` holds, the
symbolic Boolean update `applyGate ψ g` denotes the exact unitary state
`g.toPlacedGate.eval ψ.toState`. -/
theorem applyGate_sound {n r : ℕ} (ψ : BitSlicedState n r) (g : CliffordTGate n)
    (hov : GateNoOverflow ψ g) :
    (applyGate ψ g).toState = g.toPlacedGate.eval ψ.toState := by
  cases g with
  | x t =>
    ext z
    rw [BitSlicedState.toState_apply, CliffordTGate.toPlacedGate, eval_singleWire_not,
      BitSlicedState.toState_apply]
    exact BitSlicedState.amp_eq_of_slice_eq rfl (fun _ _ ↦ rfl)
  | cnot c t hct =>
    ext z
    rw [BitSlicedState.toState_apply, CliffordTGate.toPlacedGate, eval_pairWire_cnot,
      BitSlicedState.toState_apply]
    exact BitSlicedState.amp_eq_of_slice_eq rfl (fun _ _ ↦ rfl)
  | z t =>
    obtain ⟨hr, hbound⟩ := hov
    ext z
    have hZ : ∀ y x : Fin 1 → Bool,
        (Cslib.Quantum.Gate.pauliZ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
          if y 0 = x 0 then (if x 0 then -1 else 1) else 0 := by
      intro y x
      rw [Cslib.Quantum.Gate.pauliZ_apply]
      by_cases h : y 0 = x 0 <;> simp [h]
    rw [BitSlicedState.toState_apply, CliffordTGate.toPlacedGate,
      eval_singleWire_diag _ t (fun b ↦ if b then -1 else 1) hZ,
      BitSlicedState.toState_apply]
    by_cases hzt : z t = true
    · have hc (x : AmpComp) : (applyGate ψ (.z t)).coeff x z = -ψ.coeff x z := by
        rw [BitSlicedState.coeff_eq, BitSlicedState.coeff_eq]
        have hfun : (fun i : Fin r ↦ (applyGate ψ (.z t)).slice x i z) =
            bitNeg (fun j ↦ ψ.slice x j z) := by
          funext i
          simp [applyGate, hzt]
        rw [hfun]
        exact decodeTwosComp_bitNeg hr _
          (by simpa only [BitSlicedState.coeff_eq] using hbound x z hzt)
      rw [BitSlicedState.amp_eq, BitSlicedState.amp_eq, hc, hc, hc, hc]
      simp only [applyGate, hzt, ↓reduceIte, ← ampEval_neg]
      ring
    · have hztf : z t = false := Bool.eq_false_iff.mpr hzt
      have hamp := BitSlicedState.amp_eq_of_slice_eq
        (ψ₁ := applyGate ψ (.z t)) (ψ₂ := ψ) (z₁ := z) (z₂ := z) rfl
        (fun x i ↦ by simp [applyGate, hztf])
      rw [hamp]
      simp [hztf]
  | s t =>
    obtain ⟨hr, hbound⟩ := hov
    ext z
    rw [BitSlicedState.toState_apply, CliffordTGate.toPlacedGate,
      eval_singleWire_diag _ t (fun b ↦ if b then Complex.I else 1) phaseS_apply,
      BitSlicedState.toState_apply]
    by_cases hzt : z t = true
    · have hca : (applyGate ψ (.s t)).coeff .a z = ψ.coeff .c z := by
        rw [BitSlicedState.coeff_eq, BitSlicedState.coeff_eq]
        congr 1; funext i; simp [applyGate, hzt]
      have hcb : (applyGate ψ (.s t)).coeff .b z = ψ.coeff .d z := by
        rw [BitSlicedState.coeff_eq, BitSlicedState.coeff_eq]
        congr 1; funext i; simp [applyGate, hzt]
      have hcc : (applyGate ψ (.s t)).coeff .c z = -ψ.coeff .a z := by
        rw [BitSlicedState.coeff_eq, BitSlicedState.coeff_eq]
        have hfun : (fun i : Fin r ↦ (applyGate ψ (.s t)).slice .c i z) =
            bitNeg (fun j ↦ ψ.slice .a j z) := by
          funext i; simp [applyGate, hzt]
        rw [hfun]
        exact decodeTwosComp_bitNeg hr _
          (by simpa only [BitSlicedState.coeff_eq] using (hbound z hzt).1)
      have hcd : (applyGate ψ (.s t)).coeff .d z = -ψ.coeff .b z := by
        rw [BitSlicedState.coeff_eq, BitSlicedState.coeff_eq]
        have hfun : (fun i : Fin r ↦ (applyGate ψ (.s t)).slice .d i z) =
            bitNeg (fun j ↦ ψ.slice .b j z) := by
          funext i; simp [applyGate, hzt]
        rw [hfun]
        exact decodeTwosComp_bitNeg hr _
          (by simpa only [BitSlicedState.coeff_eq] using (hbound z hzt).2)
      rw [BitSlicedState.amp_eq, BitSlicedState.amp_eq, hca, hcb, hcc, hcd]
      simp only [applyGate, hzt, ↓reduceIte, ← ampEval_mul_I]
      ring
    · have hztf : z t = false := Bool.eq_false_iff.mpr hzt
      have hamp := BitSlicedState.amp_eq_of_slice_eq
        (ψ₁ := applyGate ψ (.s t)) (ψ₂ := ψ) (z₁ := z) (z₂ := z) rfl
        (fun x i ↦ by simp [applyGate, hztf])
      rw [hamp]
      simp [hztf]
  | tGate t =>
    obtain ⟨hr, hbound⟩ := hov
    ext z
    have hT : ∀ y x : Fin 1 → Bool,
        (Cslib.Quantum.Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
          if y 0 = x 0 then (if x 0 then omega else 1) else 0 := by
      intro y x
      rw [Cslib.Quantum.Gate.phaseT_apply, ← omega_eq_exp]
    rw [BitSlicedState.toState_apply, CliffordTGate.toPlacedGate,
      eval_singleWire_diag _ t (fun b ↦ if b then omega else 1) hT,
      BitSlicedState.toState_apply]
    by_cases hzt : z t = true
    · have hca : (applyGate ψ (.tGate t)).coeff .a z = ψ.coeff .b z := by
        rw [BitSlicedState.coeff_eq, BitSlicedState.coeff_eq]
        congr 1; funext i; simp [applyGate, hzt]
      have hcb : (applyGate ψ (.tGate t)).coeff .b z = ψ.coeff .c z := by
        rw [BitSlicedState.coeff_eq, BitSlicedState.coeff_eq]
        congr 1; funext i; simp [applyGate, hzt]
      have hcc : (applyGate ψ (.tGate t)).coeff .c z = ψ.coeff .d z := by
        rw [BitSlicedState.coeff_eq, BitSlicedState.coeff_eq]
        congr 1; funext i; simp [applyGate, hzt]
      have hcd : (applyGate ψ (.tGate t)).coeff .d z = -ψ.coeff .a z := by
        rw [BitSlicedState.coeff_eq, BitSlicedState.coeff_eq]
        have hfun : (fun i : Fin r ↦ (applyGate ψ (.tGate t)).slice .d i z) =
            bitNeg (fun j ↦ ψ.slice .a j z) := by
          funext i; simp [applyGate, hzt]
        rw [hfun]
        exact decodeTwosComp_bitNeg hr _
          (by simpa only [BitSlicedState.coeff_eq] using hbound z hzt)
      rw [BitSlicedState.amp_eq, BitSlicedState.amp_eq, hca, hcb, hcc, hcd]
      simp only [applyGate, hzt, ↓reduceIte, ← ampEval_mul_omega]
      ring
    · have hztf : z t = false := Bool.eq_false_iff.mpr hzt
      have hamp := BitSlicedState.amp_eq_of_slice_eq
        (ψ₁ := applyGate ψ (.tGate t)) (ψ₂ := ψ) (z₁ := z) (z₂ := z) rfl
        (fun x i ↦ by simp [applyGate, hztf])
      rw [hamp]
      simp [hztf]
  | h t =>
    obtain ⟨hr, hbound⟩ := hov
    ext z
    rw [BitSlicedState.toState_apply, CliffordTGate.toPlacedGate, eval_singleWire_hadamard,
      BitSlicedState.toState_apply, BitSlicedState.toState_apply]
    have hcoeff (x : AmpComp) :
        (applyGate ψ (.h t)).coeff x z =
          if z t then
            ψ.coeff x (Function.update z t false) - ψ.coeff x (Function.update z t true)
          else
            ψ.coeff x (Function.update z t false) + ψ.coeff x (Function.update z t true) := by
      obtain ⟨haddlo, haddhi, hsublo, hsubhi⟩ := hbound x z
      simp only [BitSlicedState.coeff_eq] at haddlo haddhi hsublo hsubhi ⊢
      cases hzt : z t
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hfun : (fun i : Fin r ↦ (applyGate ψ (.h t)).slice x i z) =
            bitAdd (fun j ↦ ψ.slice x j (Function.update z t false))
              (fun j ↦ ψ.slice x j (Function.update z t true)) := by
          funext i; simp [applyGate, hzt]
        rw [hfun]
        exact decodeTwosComp_bitAdd hr _ _ haddlo haddhi
      · simp only [↓reduceIte]
        have hfun : (fun i : Fin r ↦ (applyGate ψ (.h t)).slice x i z) =
            bitSub (fun j ↦ ψ.slice x j (Function.update z t false))
              (fun j ↦ ψ.slice x j (Function.update z t true)) := by
          funext i; simp [applyGate, hzt]
        rw [hfun]
        exact decodeTwosComp_bitSub hr _ _ hsublo hsubhi
    rw [BitSlicedState.amp_eq, BitSlicedState.amp_eq, BitSlicedState.amp_eq,
      hcoeff, hcoeff, hcoeff, hcoeff]
    simp only [applyGate, scaleFactorReal_add_one, Complex.ofReal_mul]
    cases z t
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, ← ampEval_add]
      ring
    · simp only [↓reduceIte, ← ampEval_sub]
      ring

/-- Apply a sequential list of Clifford+T gates to a bit-sliced state. -/
def applyCircuit {n r : ℕ} (ψ : BitSlicedState n r) :
    List (CliffordTGate n) → BitSlicedState n r
  | [] => ψ
  | g :: gs => applyCircuit (applyGate ψ g) gs

@[simp]
theorem applyGate_cnot_scale {n r : ℕ} (ψ : BitSlicedState n r) (c t : Fin n) (hct : c ≠ t) :
    (applyGate ψ (.cnot c t hct)).scale = ψ.scale := by
  rfl

@[simp]
theorem applyGate_cnot_slice {n r : ℕ} (ψ : BitSlicedState n r) (c t : Fin n) (hct : c ≠ t)
    (x : AmpComp) (i : Fin r) (z : Cslib.BitString n) :
    (applyGate ψ (.cnot c t hct)).slice x i z =
      ψ.slice x i (Function.update z t (z t ^^ z c)) := by
  rfl

@[simp]
theorem applyGate_h_scale {n r : ℕ} (ψ : BitSlicedState n r) (t : Fin n) :
    (applyGate ψ (.h t)).scale = ψ.scale + 1 := by
  rfl

@[simp]
theorem applyGate_h_slice {n r : ℕ} (ψ : BitSlicedState n r) (t : Fin n)
    (x : AmpComp) (i : Fin r) (z : Cslib.BitString n) :
    (applyGate ψ (.h t)).slice x i z =
      if z t then
        bitSub (fun j ↦ ψ.slice x j (Function.update z t false))
          (fun j ↦ ψ.slice x j (Function.update z t true)) i
      else
        bitAdd (fun j ↦ ψ.slice x j (Function.update z t false))
          (fun j ↦ ψ.slice x j (Function.update z t true)) i := by
  rfl

@[simp]
theorem applyCircuit_nil {n r : ℕ} (ψ : BitSlicedState n r) :
    applyCircuit ψ [] = ψ := by
  rfl

@[simp]
theorem applyCircuit_cons {n r : ℕ} (ψ : BitSlicedState n r) (g : CliffordTGate n)
    (gs : List (CliffordTGate n)) :
    applyCircuit ψ (g :: gs) = applyCircuit (applyGate ψ g) gs := by
  rfl

/-- Inductive no-overflow invariant along a Clifford+T circuit. -/
def CircuitNoOverflow {n r : ℕ} (ψ : BitSlicedState n r) : List (CliffordTGate n) → Prop
  | [] => True
  | g :: gs => GateNoOverflow ψ g ∧ CircuitNoOverflow (applyGate ψ g) gs

/-- Characterization of `GateNoOverflow` for `cnot`. -/
theorem gateNoOverflow_cnot {n r : ℕ} (ψ : BitSlicedState n r) (c t : Fin n) (hct : c ≠ t) :
    GateNoOverflow ψ (.cnot c t hct) := by
  trivial

/-- Characterization of `GateNoOverflow` for `tGate`. -/
theorem gateNoOverflow_tGate_iff {n r : ℕ} (ψ : BitSlicedState n r) (t : Fin n) :
    GateNoOverflow ψ (.tGate t) ↔
      1 ≤ r ∧ ∀ z, z t = true → -(2 ^ (r - 1) : ℤ) < ψ.coeff .a z := by
  rfl

/-- Characterization of `GateNoOverflow` for `h`. -/
theorem gateNoOverflow_h_iff {n r : ℕ} (ψ : BitSlicedState n r) (t : Fin n) :
    GateNoOverflow ψ (.h t) ↔
      1 ≤ r ∧ ∀ x z,
        -(2 ^ (r - 1) : ℤ) ≤
          ψ.coeff x (Function.update z t false) + ψ.coeff x (Function.update z t true) ∧
        ψ.coeff x (Function.update z t false) + ψ.coeff x (Function.update z t true) <
          (2 ^ (r - 1) : ℤ) ∧
        -(2 ^ (r - 1) : ℤ) ≤
          ψ.coeff x (Function.update z t false) - ψ.coeff x (Function.update z t true) ∧
        ψ.coeff x (Function.update z t false) - ψ.coeff x (Function.update z t true) <
          (2 ^ (r - 1) : ℤ) := by
  rfl

/-- Empty circuit is trivially overflow-free. -/
theorem circuitNoOverflow_nil {n r : ℕ} (ψ : BitSlicedState n r) :
    CircuitNoOverflow ψ [] := by
  trivial

/-- Non-empty circuit no-overflow characterization. -/
theorem circuitNoOverflow_cons_iff {n r : ℕ} (ψ : BitSlicedState n r) (g : CliffordTGate n)
    (gs : List (CliffordTGate n)) :
    CircuitNoOverflow ψ (g :: gs) ↔
      GateNoOverflow ψ g ∧ CircuitNoOverflow (applyGate ψ g) gs := by
  rfl

/-- **Soundness of Boolean Clifford+T circuit simulation**: an overflow-free circuit `C` simulated
on `(k, {F_x^i})` agrees exactly with `Cslib.Quantum.Circuit.eval (toQuantumCircuit C)`. -/
theorem applyCircuit_sound {n r : ℕ} (ψ : BitSlicedState n r) (C : List (CliffordTGate n))
    (hov : CircuitNoOverflow ψ C) :
    (applyCircuit ψ C).toState = (toQuantumCircuit C).eval ψ.toState := by
  induction C generalizing ψ with
  | nil =>
    simp [applyCircuit, toQuantumCircuit]
  | cons g gs ih =>
    obtain ⟨hg, hgs⟩ := hov
    simp only [applyCircuit, toQuantumCircuit, List.map_cons, Cslib.Quantum.Circuit.eval_cons]
    rw [ih (applyGate ψ g) hgs, applyGate_sound ψ g hg]
    rfl

end Papers.arxiv_2605_14881
