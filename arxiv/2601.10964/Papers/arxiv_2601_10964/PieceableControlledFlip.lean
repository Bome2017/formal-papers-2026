module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. C. Papadopoulos, Ramin
   Ayanzadeh, "Stabilizer Code-Generic Universal Fault-Tolerant Quantum Computation",
   arXiv:2601.10964, https://arxiv.org/abs/2601.10964. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Register
public import Papers.arxiv_2601_10964.GeneralizedShorCode

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pieceable Transversal Controlled-Flip Gates from `GSCH` to Arbitrary Stabilizer Codes

This module formalizes the core pieceable fault-tolerant primitive of Papadopoulos and Ayanzadeh
(`arXiv:2601.10964`, `main.tex:83-84, 91-92, 133, 150, 157-162`): using the Hadamard dual of the
Generalized Shor Code (`GSCH_{a, b}`) as control, an arbitrary involutive logical Pauli operator
`P̄` (in particular `X̄` or `Z̄`) on any target stabilizer code `C` with `P̄.weight ≤ b` is
implemented via `a` transversal subregister layers `U_0, ..., U_{a - 1}`.

## Main definitions

* `Papers.arxiv_2601_10964.twoQubitCtrlPauliMat`: physical 2-qubit controlled-Pauli gate
  acting on control qubit `(i, r)` in `GSCH` and target qubit `q` in `C`.
* `Papers.arxiv_2601_10964.subregisterCtrlUnitary`: single-subregister transversal unitary
  layer `U_i` on `(Fin a × Fin b) ⊕ ι`.
* `Papers.arxiv_2601_10964.prefixCtrlUnitary`, `Papers.arxiv_2601_10964.fullControlledFlip`:
  prefix composition `U_{k - 1} ⋯ U_0` (`k ≤ a`) and full `a`-round controlled-flip unitary.
* `Papers.arxiv_2601_10964.conjSubregisterCtrl`: explicit Clifford conjugation of any Pauli
  operator by a single transversal subregister layer `U_i`.
* `Papers.arxiv_2601_10964.czUnitary`, `Papers.arxiv_2601_10964.cnotTargetLeftUnitary`:
  two-qubit logical `CZ` and reverse-`CNOT` unitaries on `Bool × Bool`.

## Main results

* `Papers.arxiv_2601_10964.subregisterCtrlMat_eq_prod_twoQubit`: exact factorization of each
  subregister layer into pairwise-commuting physical 2-qubit gates on disjoint qubit pairs.
* `Papers.arxiv_2601_10964.subregisterCtrlMat_conj_pauli`,
  `Papers.arxiv_2601_10964.weight_leftPart_conjSubregisterCtrl_le`,
  `Papers.arxiv_2601_10964.weight_rightPart_conjSubregisterCtrl_le`: exact Clifford
  conjugation and single-fault non-amplification.
* `Papers.arxiv_2601_10964.fullControlledFlip_encodePair_logX`,
  `Papers.arxiv_2601_10964.fullControlledFlip_encodePair_logZ`,
  `Papers.arxiv_2601_10964.fullControlledFlip_gsc_logZ`: exact logical `CX_{GSCH → Q}`,
  `CZ_{GSCH → Q}`, and basis-changed `CX_{Q → GSC}` (`main.tex:91-92`).
-/

public section

noncomputable section

namespace Papers.arxiv_2601_10964

open Complex Finset Matrix Submodule
open InformationTheory.Coding
open Cslib.Quantum
open scoped BigOperators ComplexConjugate

/-! ### 1. Phase-sign arithmetic and subregister assignments -/

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide

private lemma zmod4_cases (α : ZMod 4) : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by revert α; decide

private lemma I_pow_mod_four (n : ℕ) : (Complex.I : ℂ) ^ n = Complex.I ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

private lemma I_pow_zmod4_add (α β : ZMod 4) :
    (Complex.I : ℂ) ^ (α + β).val = Complex.I ^ α.val * Complex.I ^ β.val := by
  rw [← pow_add, I_pow_mod_four (α + β).val, I_pow_mod_four (α.val + β.val)]
  congr 1; revert α β; decide

private lemma neg_one_pow_zmod2_add (x y : ZMod 2) :
    (-1 : ℂ) ^ (x + y).val = (-1 : ℂ) ^ x.val * (-1 : ℂ) ^ y.val := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
    simp [zmod2_add_self, ZMod.val_one]

private lemma I_pow_two_mul_zmod2 (x : ZMod 2) :
    (Complex.I : ℂ) ^ (2 * (x.val : ZMod 4)).val = (-1 : ℂ) ^ x.val := by
  rcases zmod2_cases x with rfl | rfl
  · simp
  · have h2 : (2 * ((1 : ZMod 2).val : ZMod 4)).val = 2 := by decide
    rw [h2, ZMod.val_one, pow_one, Complex.I_sq]

private lemma prod_I_pow_val {α : Type*} (s : Finset α) (f : α → ZMod 4) :
    (∏ x ∈ s, (Complex.I : ℂ) ^ (f x).val) = Complex.I ^ (∑ x ∈ s, f x).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.prod_insert hxt, Finset.sum_insert hxt, I_pow_zmod4_add, ih]

private lemma prod_neg_one_pow_val {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    (∏ x ∈ s, (-1 : ℂ) ^ (f x).val) = (-1 : ℂ) ^ (∑ x ∈ s, f x).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.prod_insert hxt, Finset.sum_insert hxt, neg_one_pow_zmod2_add, ih]

section GlobalPhase

variable {b : ℕ} {ι : Type*} [Fintype ι]

/-- Global quarter-turn phase `α` in the local-factor decomposition
`P = i^α ⨂_q σ_q` (`PauliOp.ofLocalFactors`). -/
def globalPhaseSign (P : PauliOp ι) : ZMod 4 :=
  (PauliOp.localFactorsEquiv.symm P).1

theorem globalPhaseSign_eq (P : PauliOp ι) :
    globalPhaseSign P = P.phase - ∑ q : ι, ((P.xVec q * P.zVec q).val : ZMod 4) := by
  simp [globalPhaseSign, PauliOp.localFactorsEquiv_symm_apply]

theorem phase_eq_globalPhaseSign_add (P : PauliOp ι) :
    P.phase = globalPhaseSign P + ∑ q : ι, ((P.xVec q * P.zVec q).val : ZMod 4) := by
  rw [globalPhaseSign_eq, sub_add_cancel]

/-- For every involutive Pauli operator (`P * P = 1`), its local-factor global phase is `0` or
`2` (representing `+1` or `-1`). -/
theorem globalPhaseSign_eq_zero_or_two {P : PauliOp ι} (hsq : P * P = 1) :
    globalPhaseSign P = 0 ∨ globalPhaseSign P = 2 := by
  classical
  have hph : (P * P).phase = 0 := congrArg PauliOp.phase hsq
  rw [PauliOp.phase_mul, phase_eq_globalPhaseSign_add P] at hph
  have hsum : (∑ q : ι, ((P.xVec q * P.zVec q).val : ZMod 4)) +
      (∑ q : ι, ((P.xVec q * P.zVec q).val : ZMod 4)) +
      2 * ((∑ q : ι, P.zVec q * P.xVec q).val : ZMod 4) = 0 := by
    have h2 : 2 * ((∑ q : ι, P.zVec q * P.xVec q).val : ZMod 4) =
        ∑ q : ι, 2 * ((P.xVec q * P.zVec q).val : ZMod 4) := by
      have hcomm : (∑ q : ι, P.zVec q * P.xVec q) = ∑ q : ι, P.xVec q * P.zVec q :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hcomm]
      clear hcomm hph hsq
      induction (Finset.univ : Finset ι) using Finset.induction with
      | empty => simp
      | insert q s hqs ih =>
        rw [Finset.sum_insert hqs, Finset.sum_insert hqs, ← ih]
        exact (by decide : ∀ x y : ZMod 2,
          2 * ((x + y).val : ZMod 4) = 2 * (x.val : ZMod 4) + 2 * (y.val : ZMod 4)) _ _
    rw [h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    exact (by decide : ∀ x : ZMod 2,
      (x.val : ZMod 4) + (x.val : ZMod 4) + 2 * (x.val : ZMod 4) = 0) (P.xVec q * P.zVec q)
  have h2α : globalPhaseSign P + globalPhaseSign P = 0 := by
    calc globalPhaseSign P + globalPhaseSign P
        = globalPhaseSign P + globalPhaseSign P + 0 := (add_zero _).symm
      _ = globalPhaseSign P + globalPhaseSign P +
            ((∑ q : ι, ((P.xVec q * P.zVec q).val : ZMod 4)) +
              (∑ q : ι, ((P.xVec q * P.zVec q).val : ZMod 4)) +
              2 * ((∑ q : ι, P.zVec q * P.xVec q).val : ZMod 4)) := by rw [hsum]
      _ = (globalPhaseSign P + ∑ q : ι, ((P.xVec q * P.zVec q).val : ZMod 4)) +
            (globalPhaseSign P + ∑ q : ι, ((P.xVec q * P.zVec q).val : ZMod 4)) +
            2 * ((∑ q : ι, P.zVec q * P.xVec q).val : ZMod 4) := by ring
      _ = 0 := hph
  rcases zmod4_cases (globalPhaseSign P) with h | h | h | h
  · exact .inl h
  · rw [h] at h2α; exact absurd h2α (by decide)
  · exact .inr h
  · rw [h] at h2α; exact absurd h2α (by decide)

private lemma I_pow_globalPhaseSign_sq {P : PauliOp ι} (hsq : P * P = 1) :
    (Complex.I : ℂ) ^ (globalPhaseSign P).val * Complex.I ^ (globalPhaseSign P).val = 1 := by
  rcases globalPhaseSign_eq_zero_or_two hsq with h | h
  · rw [h]; simp
  · have hv : (2 : ZMod 4).val = 2 := by decide
    rw [h, hv, Complex.I_sq]; norm_num

private lemma star_I_pow_globalPhaseSign {P : PauliOp ι} (hsq : P * P = 1) :
    star ((Complex.I : ℂ) ^ (globalPhaseSign P).val) = Complex.I ^ (globalPhaseSign P).val := by
  rcases globalPhaseSign_eq_zero_or_two hsq with h | h
  · rw [h]; simp
  · have hv : (2 : ZMod 4).val = 2 := by decide
    rw [h, hv, Complex.I_sq]; simp

/-- Whenever `P.weight ≤ b`, there exists an injective assignment `P.support ↪ Fin b` pairing
each physical qubit in `P.support` with a distinct qubit inside a `GSCH_{a, b}` subregister. -/
theorem exists_subregisterAssignment {P : PauliOp ι} (hwt : P.weight ≤ b) :
    Nonempty (P.support ↪ Fin b) := by
  have hcard : Fintype.card P.support ≤ Fintype.card (Fin b) := by
    rw [Fintype.card_coe, Fintype.card_fin, ← PauliOp.weight_def]
    exact hwt
  exact Function.Embedding.nonempty_of_card_le hcard

end GlobalPhase

/-! ### 2. Physical 2-qubit gates and subregister transversal layers -/

section SubregisterLayer

variable {a b : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Local Hermitian single-qubit Pauli phase `i^{x z} (-1)^{z v}` at bit `v`. -/
def localPauliPhase (x z v : ZMod 2) : ℂ :=
  (Complex.I : ℂ) ^ (x * z).val * (-1 : ℂ) ^ (z * v).val

private lemma localPauliPhase_mul_flip (x z v : ZMod 2) :
    localPauliPhase x z (v + x) * localPauliPhase x z v = 1 := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl <;>
    rcases zmod2_cases v with rfl | rfl <;>
    simp [localPauliPhase, zmod2_add_self, ZMod.val_one, Complex.I_mul_I]

private lemma star_localPauliPhase (x z v : ZMod 2) :
    star (localPauliPhase x z v) = localPauliPhase x z (v + x) := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl <;>
    rcases zmod2_cases v with rfl | rfl <;>
    simp [localPauliPhase, zmod2_add_self, ZMod.val_one]

/-- Physical 2-qubit controlled-Pauli gate `C_c(σ_{x,z})` acting on control qubit `.inl c` in
`GSCH_{a, b}` and target qubit `.inr t` in `C`. -/
def twoQubitCtrlPauliMat (c : Fin a × Fin b) (t : ι) (x z : ZMod 2) :
    Matrix ((Fin a × Fin b) ⊕ ι → ZMod 2) ((Fin a × Fin b) ⊕ ι → ZMod 2) ℂ :=
  Matrix.of fun u v ↦
    if u = Function.update v (.inr t) (v (.inr t) + v (.inl c) * x) then
      if v (.inl c) = 1 then localPauliPhase x z (v (.inr t)) else 1
    else 0

/-- Single-qubit phase gate `Z` (when `α = 2`) or identity (when `α = 0`) on control qubit
`.inl c` handling the global sign of an involutive Pauli operator. -/
def ctrlSignMat (c : Fin a × Fin b) (α : ZMod 4) :
    Matrix ((Fin a × Fin b) ⊕ ι → ZMod 2) ((Fin a × Fin b) ⊕ ι → ZMod 2) ℂ :=
  Matrix.of fun u v ↦
    if u = v then (if v (.inl c) = 1 then (Complex.I : ℂ) ^ α.val else 1) else 0

/-- Target bit-flip involution induced by a single-subregister controlled-`P` layer on subregister
`i : Fin a`. -/
def ctrlFlip (i : Fin a) (P : PauliOp ι) (assign : P.support ↪ Fin b)
    (v : (Fin a × Fin b) ⊕ ι → ZMod 2) : (Fin a × Fin b) ⊕ ι → ZMod 2
  | .inl p => v (.inl p)
  | .inr q =>
      if hq : q ∈ P.support then v (.inr q) + v (.inl (i, assign ⟨q, hq⟩)) * P.xVec q
      else v (.inr q)

@[simp] theorem ctrlFlip_inl (i : Fin a) (P : PauliOp ι) (assign : P.support ↪ Fin b)
    (v : (Fin a × Fin b) ⊕ ι → ZMod 2) (p : Fin a × Fin b) :
    ctrlFlip i P assign v (.inl p) = v (.inl p) := by
  rfl

theorem ctrlFlip_inr_of_mem (i : Fin a) (P : PauliOp ι) (assign : P.support ↪ Fin b)
    (v : (Fin a × Fin b) ⊕ ι → ZMod 2) {q : ι} (hq : q ∈ P.support) :
    ctrlFlip i P assign v (.inr q) = v (.inr q) + v (.inl (i, assign ⟨q, hq⟩)) * P.xVec q := by
  simp [ctrlFlip, hq]

theorem ctrlFlip_inr_of_notMem (i : Fin a) (P : PauliOp ι) (assign : P.support ↪ Fin b)
    (v : (Fin a × Fin b) ⊕ ι → ZMod 2) {q : ι} (hq : q ∉ P.support) :
    ctrlFlip i P assign v (.inr q) = v (.inr q) := by
  simp [ctrlFlip, hq]

/-- `ctrlFlip` is an involution on computational-basis strings. -/
@[simp] theorem ctrlFlip_involutive (i : Fin a) (P : PauliOp ι) (assign : P.support ↪ Fin b)
    (v : (Fin a × Fin b) ⊕ ι → ZMod 2) :
    ctrlFlip i P assign (ctrlFlip i P assign v) = v := by
  funext x
  cases x with
  | inl p => rfl
  | inr q =>
    by_cases hq : q ∈ P.support
    · simp only [ctrlFlip, hq, ↓reduceDIte, add_assoc, zmod2_add_self, add_zero]
    · simp [ctrlFlip, hq]

/-- `ctrlFlip` is linear over `ZMod 2`. -/
theorem ctrlFlip_add (i : Fin a) (P : PauliOp ι) (assign : P.support ↪ Fin b)
    (v w : (Fin a × Fin b) ⊕ ι → ZMod 2) :
    ctrlFlip i P assign (v + w) = ctrlFlip i P assign v + ctrlFlip i P assign w := by
  funext x
  cases x with
  | inl p => rfl
  | inr q =>
    by_cases hq : q ∈ P.support
    · simp only [ctrlFlip, hq, ↓reduceDIte, Pi.add_apply]; ring
    · simp [ctrlFlip, hq]

/-- Phase factor induced by a single-subregister controlled-`P` layer on subregister `i`. -/
def ctrlPhase (i : Fin a) (hb : 0 < b) (P : PauliOp ι) (assign : P.support ↪ Fin b)
    (v : (Fin a × Fin b) ⊕ ι → ZMod 2) : ℂ :=
  (if v (.inl (i, ⟨0, hb⟩)) = 1 then (Complex.I : ℂ) ^ (globalPhaseSign P).val else 1) *
    ∏ q : P.support,
      if v (.inl (i, assign q)) = 1 then
        localPauliPhase (P.xVec q.1) (P.zVec q.1) (v (.inr q.1))
      else 1

private lemma ctrlPhase_mul_flip (i : Fin a) (hb : 0 < b) {P : PauliOp ι} (hsq : P * P = 1)
    (assign : P.support ↪ Fin b) (v : (Fin a × Fin b) ⊕ ι → ZMod 2) :
    ctrlPhase i hb P assign (ctrlFlip i P assign v) * ctrlPhase i hb P assign v = 1 := by
  simp only [ctrlPhase, ctrlFlip_inl]
  rw [mul_mul_mul_comm]
  have h1 : (if v (.inl (i, ⟨0, hb⟩)) = 1 then (Complex.I : ℂ) ^ (globalPhaseSign P).val else 1) *
      (if v (.inl (i, ⟨0, hb⟩)) = 1 then (Complex.I : ℂ) ^ (globalPhaseSign P).val else 1) = 1 := by
    by_cases h0 : v (.inl (i, ⟨0, hb⟩)) = 1
    · simp [h0, I_pow_globalPhaseSign_sq hsq]
    · simp [h0]
  have h2 : (∏ q : P.support,
        if v (.inl (i, assign q)) = 1 then
          localPauliPhase (P.xVec q.1) (P.zVec q.1) (ctrlFlip i P assign v (.inr q.1))
        else 1) *
      (∏ q : P.support,
        if v (.inl (i, assign q)) = 1 then
          localPauliPhase (P.xVec q.1) (P.zVec q.1) (v (.inr q.1))
        else 1) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun q _ ↦ ?_
    by_cases hq1 : v (.inl (i, assign q)) = 1
    · simp only [hq1, ↓reduceIte, ctrlFlip_inr_of_mem i P assign v q.2, one_mul]
      exact localPauliPhase_mul_flip _ _ _
    · simp [hq1]
  rw [h1, h2, mul_one]

private lemma star_ctrlPhase (i : Fin a) (hb : 0 < b) {P : PauliOp ι} (hsq : P * P = 1)
    (assign : P.support ↪ Fin b) (v : (Fin a × Fin b) ⊕ ι → ZMod 2) :
    star (ctrlPhase i hb P assign v) = ctrlPhase i hb P assign (ctrlFlip i P assign v) := by
  rw [ctrlPhase, ctrlPhase, star_mul, mul_comm, star_prod]
  simp only [ctrlFlip_inl]
  congr 1
  · by_cases h0 : v (.inl (i, ⟨0, hb⟩)) = 1
    · simp [h0, star_I_pow_globalPhaseSign hsq]
    · simp [h0]
  · refine Finset.prod_congr rfl fun q _ ↦ ?_
    by_cases hq1 : v (.inl (i, assign q)) = 1
    · simp only [hq1, ↓reduceIte, ctrlFlip_inr_of_mem i P assign v q.2, one_mul]
      exact star_localPauliPhase _ _ _
    · simp [hq1]

/-- Computational-basis matrix of the transversal subregister controlled-`P` layer `U_i` on
subregister `i : Fin a` (`main.tex:150, 157`). -/
def subregisterCtrlMat (i : Fin a) (hb : 0 < b) (P : PauliOp ι) (assign : P.support ↪ Fin b) :
    Matrix ((Fin a × Fin b) ⊕ ι → ZMod 2) ((Fin a × Fin b) ⊕ ι → ZMod 2) ℂ :=
  Matrix.of fun u v ↦
    if u = ctrlFlip i P assign v then ctrlPhase i hb P assign v else 0

theorem subregisterCtrlMat_apply (i : Fin a) (hb : 0 < b) (P : PauliOp ι)
    (assign : P.support ↪ Fin b) (u v : (Fin a × Fin b) ⊕ ι → ZMod 2) :
    subregisterCtrlMat i hb P assign u v =
      if u = ctrlFlip i P assign v then ctrlPhase i hb P assign v else 0 := by
  rfl

/-- `subregisterCtrlMat` is Hermitian (`U_i† = U_i`) for every involutive `P`. -/
theorem subregisterCtrlMat_conjTranspose (i : Fin a) (hb : 0 < b) {P : PauliOp ι}
    (hsq : P * P = 1) (assign : P.support ↪ Fin b) :
    (subregisterCtrlMat i hb P assign).conjTranspose = subregisterCtrlMat i hb P assign := by
  ext u v
  simp only [Matrix.conjTranspose_apply, subregisterCtrlMat_apply]
  by_cases huv : v = ctrlFlip i P assign u
  · have hvu : u = ctrlFlip i P assign v := by rw [huv, ctrlFlip_involutive]
    rw [ite_eq_left huv, ite_eq_left hvu, star_ctrlPhase i hb hsq assign u, ← huv]
  · have hvu : u ≠ ctrlFlip i P assign v := fun h ↦ huv (by rw [h, ctrlFlip_involutive])
    rw [ite_eq_right huv, ite_eq_right hvu, star_zero]

/-- `subregisterCtrlMat` is involutive (`U_i * U_i = 1`) for every involutive `P`. -/
theorem subregisterCtrlMat_mul_self (i : Fin a) (hb : 0 < b) {P : PauliOp ι} (hsq : P * P = 1)
    (assign : P.support ↪ Fin b) :
    subregisterCtrlMat i hb P assign * subregisterCtrlMat i hb P assign = 1 := by
  ext u v
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (ctrlFlip i P assign v)]
  · simp only [subregisterCtrlMat_apply, ctrlFlip_involutive, ↓reduceIte]
    by_cases huv : u = v
    · subst huv
      rw [ite_eq_left rfl, ite_eq_left rfl, ctrlPhase_mul_flip i hb hsq assign u]
    · rw [ite_eq_right huv, ite_eq_right huv, zero_mul]
  · intro w _ hw
    simp [subregisterCtrlMat_apply, hw]
  · intro h; exact (h (mem_univ _)).elim

/-- Bundled unitary `subregisterCtrlUnitary i` for a single transversal subregister layer `U_i`. -/
def subregisterCtrlUnitary (i : Fin a) (hb : 0 < b) (P : PauliOp ι) (hsq : P * P = 1)
    (assign : P.support ↪ Fin b) : Matrix.unitaryGroup ((Fin a × Fin b) ⊕ ι → ZMod 2) ℂ :=
  ⟨subregisterCtrlMat i hb P assign, by
    rw [Matrix.mem_unitaryGroup_iff']
    change (subregisterCtrlMat i hb P assign).conjTranspose * subregisterCtrlMat i hb P assign = 1
    rw [subregisterCtrlMat_conjTranspose i hb hsq assign,
      subregisterCtrlMat_mul_self i hb hsq assign]⟩

@[simp] theorem coe_subregisterCtrlUnitary (i : Fin a) (hb : 0 < b) (P : PauliOp ι)
    (hsq : P * P = 1) (assign : P.support ↪ Fin b) :
    (subregisterCtrlUnitary i hb P hsq assign : Matrix _ _ ℂ) =
      subregisterCtrlMat i hb P assign := by
  rfl

/-- Physical 2-qubit controlled-Pauli gates targeting distinct data qubits commute. -/
theorem commute_twoQubitCtrlPauliMat {c₁ c₂ : Fin a × Fin b} {t₁ t₂ : ι} (ht : t₁ ≠ t₂)
    (x₁ z₁ x₂ z₂ : ZMod 2) :
    Commute (twoQubitCtrlPauliMat c₁ t₁ x₁ z₁) (twoQubitCtrlPauliMat c₂ t₂ x₂ z₂) := by
  rw [commute_iff_eq]
  ext u v
  simp only [Matrix.mul_apply, twoQubitCtrlPauliMat, Matrix.of_apply]
  let w₁ := Function.update v (.inr t₂) (v (.inr t₂) + v (.inl c₂) * x₂)
  let w₂ := Function.update v (.inr t₁) (v (.inr t₁) + v (.inl c₁) * x₁)
  rw [Finset.sum_eq_single w₁, Finset.sum_eq_single w₂]
  · have hw1 : w₁ = Function.update v (.inr t₂) (v (.inr t₂) + v (.inl c₂) * x₂) := rfl
    have hw2 : w₂ = Function.update v (.inr t₁) (v (.inr t₁) + v (.inl c₁) * x₁) := rfl
    have hswap : Function.update w₁ (.inr t₁) (w₁ (.inr t₁) + w₁ (.inl c₁) * x₁) =
        Function.update w₂ (.inr t₂) (w₂ (.inr t₂) + w₂ (.inl c₂) * x₂) := by
      have hne : (Sum.inr t₁ : (Fin a × Fin b) ⊕ ι) ≠ Sum.inr t₂ := fun h ↦ ht (Sum.inr.inj h)
      funext y
      by_cases hy1 : y = .inr t₁
      · subst hy1; simp [w₁, w₂, hne]
      · by_cases hy2 : y = .inr t₂
        · subst hy2; simp [w₁, w₂, Ne.symm hne]
        · simp [w₁, w₂, hy1, hy2]
    have h1 : w₁ (.inl c₁) = v (.inl c₁) := by simp [w₁]
    have h2 : w₂ (.inl c₂) = v (.inl c₂) := by simp [w₂]
    have h3 : w₁ (.inr t₁) = v (.inr t₁) := by
      have hne : (Sum.inr t₁ : (Fin a × Fin b) ⊕ ι) ≠ Sum.inr t₂ := fun h ↦ ht (Sum.inr.inj h)
      simp [w₁, hne]
    have h4 : w₂ (.inr t₂) = v (.inr t₂) := by
      have hne : (Sum.inr t₂ : (Fin a × Fin b) ⊕ ι) ≠ Sum.inr t₁ := fun h ↦ ht (Sum.inr.inj h).symm
      simp [w₂, hne]
    rw [hswap, ite_eq_left hw1, ite_eq_left hw2, h1, h2, h3, h4]
    split_ifs <;> ring
  · intro w _ hw; simp [w₂, hw]
  · intro h; exact (h (mem_univ _)).elim
  · intro w _ hw; simp [w₁, hw]
  · intro h; exact (h (mem_univ _)).elim

/-- **Transversal Gate-Layer Factorization**: `subregisterCtrlMat i` factors into the global-sign
gate on `(i, 0)` followed by the product of `|P.support|` pairwise-commuting physical 2-qubit
gates `twoQubitCtrlPauliMat (i, assign q) q` acting on disjoint control-target qubit pairs. -/
theorem subregisterCtrlMat_eq_prod_twoQubit (i : Fin a) (hb : 0 < b) (P : PauliOp ι)
    (assign : P.support ↪ Fin b) :
    subregisterCtrlMat i hb P assign =
      ctrlSignMat (i, ⟨0, hb⟩) (globalPhaseSign P) *
        (P.support.attach.toList.map fun q ↦
          twoQubitCtrlPauliMat (i, assign q) q.1 (P.xVec q.1) (P.zVec q.1)).prod := by
  have hlist : ∀ (l : List P.support), l.Nodup →
      ∀ u v : (Fin a × Fin b) ⊕ ι → ZMod 2,
        (l.map fun q ↦ twoQubitCtrlPauliMat (i, assign q) q.1 (P.xVec q.1) (P.zVec q.1)).prod u v =
          if u = (fun x ↦ match x with
            | .inl p => v (.inl p)
            | .inr r =>
                if hr : ∃ q ∈ l, q.1 = r then
                  v (.inr r) + v (.inl (i, assign hr.choose)) * P.xVec r
                else v (.inr r)) then
            (l.map fun q ↦ if v (.inl (i, assign q)) = 1 then
              localPauliPhase (P.xVec q.1) (P.zVec q.1) (v (.inr q.1)) else 1).prod
          else 0 := by
    intro l
    induction l with
    | nil =>
      intro _ u v
      simp only [List.map_nil, List.prod_nil, Matrix.one_apply, List.not_mem_nil, false_and,
        exists_false, ↓reduceDIte]
      have hid : (fun x : (Fin a × Fin b) ⊕ ι ↦ match x with
          | .inl p => v (.inl p) | .inr r => v (.inr r)) = v := funext fun x ↦ by cases x <;> rfl
      rw [hid]
    | cons q₀ t ih =>
      intro hnd u v
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
      let f_t : ((Fin a × Fin b) ⊕ ι) → ZMod 2 := fun x ↦ match x with
        | .inl p => v (.inl p)
        | .inr r =>
            if hr : ∃ q ∈ t, q.1 = r then
              v (.inr r) + v (.inl (i, assign hr.choose)) * P.xVec r
            else v (.inr r)
      rw [Finset.sum_eq_single f_t]
      · rw [ih hnd.2 f_t v, ite_eq_left rfl]
        simp only [twoQubitCtrlPauliMat, Matrix.of_apply]
        have hf_inl : f_t (.inl (i, assign q₀)) = v (.inl (i, assign q₀)) := rfl
        have hnot_t : ¬ ∃ q ∈ t, q.1 = q₀.1 := by
          rintro ⟨q, hqt, hqq⟩
          exact hnd.1 (Subtype.ext hqq ▸ hqt)
        have hf_inr : f_t (.inr q₀.1) = v (.inr q₀.1) := by
          change (if hr : ∃ q ∈ t, q.1 = q₀.1 then
            v (.inr q₀.1) + v (.inl (i, assign hr.choose)) * P.xVec q₀.1 else v (.inr q₀.1)) = _
          simp only [hnot_t, ↓reduceDIte]
        have hupd : Function.update f_t (.inr q₀.1) (f_t (.inr q₀.1) + f_t (.inl (i, assign q₀)) *
            P.xVec q₀.1) =
            (fun x ↦ match x with
              | .inl p => v (.inl p)
              | .inr r =>
                  if hr : ∃ q ∈ q₀ :: t, q.1 = r then
                    v (.inr r) + v (.inl (i, assign hr.choose)) * P.xVec r
                  else v (.inr r)) := by
          funext x
          cases x with
          | inl p => rfl
          | inr r =>
            by_cases hrq : r = q₀.1
            · subst hrq
              rw [Function.update_self, hf_inr, hf_inl]
              have hex : ∃ q ∈ q₀ :: t, q.1 = q₀.1 := ⟨q₀, List.mem_cons_self .., rfl⟩
              change _ = if hr : ∃ q ∈ q₀ :: t, q.1 = q₀.1 then
                v (.inr q₀.1) + v (.inl (i, assign hr.choose)) * P.xVec q₀.1 else v (.inr q₀.1)
              simp only [hex, ↓reduceDIte]
              have hch : hex.choose = q₀ := Subtype.ext hex.choose_spec.2
              rw [hch]
            · have hne : (Sum.inr r : (Fin a × Fin b) ⊕ ι) ≠ Sum.inr q₀.1 :=
                fun h ↦ hrq (Sum.inr.inj h)
              rw [Function.update_of_ne hne]
              change (if h1 : ∃ q ∈ t, q.1 = r then
                  v (.inr r) + v (.inl (i, assign h1.choose)) * P.xVec r else v (.inr r)) =
                if h2 : ∃ q ∈ q₀ :: t, q.1 = r then
                  v (.inr r) + v (.inl (i, assign h2.choose)) * P.xVec r else v (.inr r)
              by_cases h1 : ∃ q ∈ t, q.1 = r
              · have h2 : ∃ q ∈ q₀ :: t, q.1 = r :=
                  ⟨h1.choose, List.mem_cons_of_mem q₀ h1.choose_spec.1, h1.choose_spec.2⟩
                simp only [h1, h2, ↓reduceDIte]
                have hch : h2.choose = h1.choose :=
                  Subtype.ext (h2.choose_spec.2.trans h1.choose_spec.2.symm)
                rw [hch]
              · have h2 : ¬ ∃ q ∈ q₀ :: t, q.1 = r := by
                  rintro ⟨q, hq, hqr⟩
                  rcases List.mem_cons.mp hq with rfl | hqt
                  · exact hrq hqr.symm
                  · exact h1 ⟨q, hqt, hqr⟩
                simp only [h1, h2, ↓reduceDIte]
        rw [hupd, hf_inl, hf_inr]
        split_ifs <;> simp
      · intro w _ hw
        rw [ih hnd.2 w v, ite_eq_right hw, mul_zero]
      · intro h; exact (h (mem_univ _)).elim
  ext u v
  rw [Matrix.mul_apply, Finset.sum_eq_single u]
  · simp only [ctrlSignMat, Matrix.of_apply, ↓reduceIte]
    rw [hlist _ (Finset.nodup_toList _) u v]
    have hflip : (fun x : (Fin a × Fin b) ⊕ ι ↦ match x with
        | .inl p => v (.inl p)
        | .inr r =>
            if hr : ∃ q ∈ P.support.attach.toList, q.1 = r then
              v (.inr r) + v (.inl (i, assign hr.choose)) * P.xVec r
            else v (.inr r)) = ctrlFlip i P assign v := by
      funext x
      cases x with
      | inl p => rfl
      | inr r =>
        change (if h1 : ∃ q ∈ P.support.attach.toList, q.1 = r then
            v (.inr r) + v (.inl (i, assign h1.choose)) * P.xVec r else v (.inr r)) =
          if h2 : r ∈ P.support then
            v (.inr r) + v (.inl (i, assign ⟨r, h2⟩)) * P.xVec r else v (.inr r)
        by_cases h2 : r ∈ P.support
        · have h1 : ∃ q ∈ P.support.attach.toList, q.1 = r :=
            ⟨⟨r, h2⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
          simp only [h1, h2, ↓reduceDIte]
          have hch : h1.choose = ⟨r, h2⟩ := Subtype.ext h1.choose_spec.2
          rw [hch]
        · have h1 : ¬ ∃ q ∈ P.support.attach.toList, q.1 = r := by
            rintro ⟨q, _, rfl⟩; exact h2 q.2
          simp only [h1, h2, ↓reduceDIte]
    have hprod : (P.support.attach.toList.map fun q ↦
          if v (.inl (i, assign q)) = 1 then
            localPauliPhase (P.xVec q.1) (P.zVec q.1) (v (.inr q.1))
          else 1).prod =
        ∏ q : P.support,
          if v (.inl (i, assign q)) = 1 then
            localPauliPhase (P.xVec q.1) (P.zVec q.1) (v (.inr q.1))
          else 1 := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList,
        ← Finset.prod_eq_multiset_prod, ← Finset.univ_eq_attach]
    rw [hflip, hprod, subregisterCtrlMat_apply, ctrlPhase]
    by_cases huv : u = ctrlFlip i P assign v
    · rw [ite_eq_left huv, ite_eq_left huv]
      have hinl : u (.inl (i, ⟨0, hb⟩)) = v (.inl (i, ⟨0, hb⟩)) := by rw [huv, ctrlFlip_inl]
      rw [hinl]
    · rw [ite_eq_right huv, ite_eq_right huv, mul_zero]
  · intro w _ hw; simp [ctrlSignMat, Ne.symm hw]
  · intro h; exact (h (mem_univ _)).elim

end SubregisterLayer

/-! ### 3. Exact Clifford conjugation and single-fault weight propagation -/

section CliffordPropagation

variable {a b : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `X`-exponent vector of `U_i E U_i†`. -/
def conjXVec (i : Fin a) (P : PauliOp ι) (assign : P.support ↪ Fin b)
    (E : PauliOp ((Fin a × Fin b) ⊕ ι)) : (Fin a × Fin b) ⊕ ι → ZMod 2 :=
  ctrlFlip i P assign E.xVec

/-- `Z`-exponent vector of `U_i E U_i†`. -/
def conjZVec (i : Fin a) (P : PauliOp ι) (assign : P.support ↪ Fin b)
    (E : PauliOp ((Fin a × Fin b) ⊕ ι)) : (Fin a × Fin b) ⊕ ι → ZMod 2
  | .inl p =>
      E.zVec (.inl p) +
        if p.1 = i then
          ∑ q : P.support, if assign q = p.2 then
            E.xVec (.inr q.1) * P.zVec q.1 + E.zVec (.inr q.1) * P.xVec q.1
          else 0
        else 0
  | .inr q =>
      E.zVec (.inr q) +
        if hq : q ∈ P.support then E.xVec (.inl (i, assign ⟨q, hq⟩)) * P.zVec q else 0

/-- Exact Clifford conjugation `U_i E U_i†` of any Pauli operator `E` by `subregisterCtrlMat i`. -/
def conjSubregisterCtrl (i : Fin a) (hb : 0 < b) (P : PauliOp ι) (assign : P.support ↪ Fin b)
    (E : PauliOp ((Fin a × Fin b) ⊕ ι)) : PauliOp ((Fin a × Fin b) ⊕ ι) :=
  ⟨E.phase +
    (if E.xVec (.inl (i, ⟨0, hb⟩)) = 1 then globalPhaseSign P else 0) +
    ∑ q : P.support,
      (((E.xVec (.inl (i, assign q)) * P.xVec q.1 * P.zVec q.1).val : ZMod 4) +
        2 * ((E.xVec (.inl (i, assign q)) * E.xVec (.inr q.1) * P.zVec q.1).val : ZMod 4)),
    conjXVec i P assign E,
    conjZVec i P assign E⟩

private lemma local_conj_phase (px pz ec et ez vc vt : ZMod 2) :
    (if vc + ec = 1 then localPauliPhase px pz (vt + vc * px + et) else 1) *
      ((-1 : ℂ) ^ (ez * (vt + vc * px)).val) *
      (if vc = 1 then localPauliPhase px pz vt else 1) =
    (Complex.I : ℂ) ^ (((ec * px * pz).val : ZMod 4) +
        2 * ((ec * et * pz).val : ZMod 4)).val *
      (-1 : ℂ) ^ ((ez + ec * pz) * vt).val *
      (-1 : ℂ) ^ ((et * pz + ez * px) * vc).val := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rcases zmod2_cases ec with rfl | rfl <;> rcases zmod2_cases vc with rfl | rfl
  · simp
  · simp only [add_zero, ↓reduceIte, zero_mul, one_mul, mul_one, ZMod.val_zero, Nat.cast_zero,
      mul_zero, pow_zero, localPauliPhase]
    have hI : (Complex.I : ℂ) ^ (px * pz).val * Complex.I ^ (px * pz).val =
        (-1 : ℂ) ^ (px * pz).val := by
      rcases zmod2_cases (px * pz) with h | h <;> rw [h]
      · simp
      · simp [ZMod.val_one, Complex.I_mul_I]
    have hL : (Complex.I : ℂ) ^ (px * pz).val * (-1 : ℂ) ^ (pz * (vt + px + et)).val *
          (-1 : ℂ) ^ (ez * (vt + px)).val *
          (Complex.I ^ (px * pz).val * (-1 : ℂ) ^ (pz * vt).val) =
        (Complex.I ^ (px * pz).val * Complex.I ^ (px * pz).val) *
          ((-1 : ℂ) ^ (pz * (vt + px + et)).val * (-1 : ℂ) ^ (pz * vt).val *
            (-1 : ℂ) ^ (ez * (vt + px)).val) := by ring
    rw [hL, hI, ← neg_one_pow_zmod2_add, ← neg_one_pow_zmod2_add, ← neg_one_pow_zmod2_add,
      ← neg_one_pow_zmod2_add]
    congr 2
    have h2 : pz * px + px * pz = 0 := by rw [mul_comm pz px, zmod2_add_self]
    have h2' : pz * vt + pz * vt = 0 := zmod2_add_self _
    calc px * pz + (pz * (vt + px + et) + pz * vt + ez * (vt + px))
        = (pz * vt + pz * vt) + (pz * px + px * pz) + (ez * vt + (et * pz + ez * px)) := by ring
      _ = ez * vt + (et * pz + ez * px) := by rw [h2', h2, zero_add, zero_add]
  · simp only [zero_add, h01, ↓reduceIte, zero_mul, add_zero, one_mul, mul_one, mul_zero,
      ZMod.val_zero, pow_zero, localPauliPhase, I_pow_zmod4_add, I_pow_two_mul_zmod2]
    have hv : ((px * pz).val : ZMod 4).val = (px * pz).val := by
      rcases zmod2_cases (px * pz) with h | h <;> rw [h] <;> decide
    rw [hv, mul_assoc, ← neg_one_pow_zmod2_add, mul_assoc, ← neg_one_pow_zmod2_add]
    congr 3; ring
  · have h11 : (1 : ZMod 2) + 1 = 0 := zmod2_add_self 1
    simp only [h11, h01, ↓reduceIte, one_mul, mul_one, localPauliPhase, I_pow_zmod4_add,
      I_pow_two_mul_zmod2]
    have hv : ((px * pz).val : ZMod 4).val = (px * pz).val := by
      rcases zmod2_cases (px * pz) with h | h <;> rw [h] <;> decide
    rw [hv]
    have hL : (-1 : ℂ) ^ (ez * (vt + px)).val *
          ((Complex.I : ℂ) ^ (px * pz).val * (-1 : ℂ) ^ (pz * vt).val) =
        Complex.I ^ (px * pz).val *
          ((-1 : ℂ) ^ (pz * vt).val * (-1 : ℂ) ^ (ez * (vt + px)).val) := by ring
    have hR : (Complex.I : ℂ) ^ (px * pz).val * (-1 : ℂ) ^ (et * pz).val *
          (-1 : ℂ) ^ ((ez + pz) * vt).val * (-1 : ℂ) ^ (et * pz + ez * px).val =
        Complex.I ^ (px * pz).val *
          ((-1 : ℂ) ^ (et * pz).val *
            ((-1 : ℂ) ^ ((ez + pz) * vt).val * (-1 : ℂ) ^ (et * pz + ez * px).val)) := by ring
    rw [hL, hR, ← neg_one_pow_zmod2_add, ← neg_one_pow_zmod2_add, ← neg_one_pow_zmod2_add]
    congr 3
    have h2 : et * pz + et * pz = 0 := zmod2_add_self _
    calc pz * vt + ez * (vt + px)
        = 0 + ((ez + pz) * vt + ez * px) := by ring
      _ = (et * pz + et * pz) + ((ez + pz) * vt + ez * px) := by rw [h2]
      _ = et * pz + ((ez + pz) * vt + (et * pz + ez * px)) := by ring

/-- **Exact Clifford Conjugation Identity**: conjugating any Pauli operator `E` by a single
transversal subregister layer `U_i = subregisterCtrlMat i` yields the Pauli operator
`conjSubregisterCtrl i hb P assign E`. -/
theorem subregisterCtrlMat_conj_pauli (i : Fin a) (hb : 0 < b) {P : PauliOp ι} (hsq : P * P = 1)
    (assign : P.support ↪ Fin b) (E : PauliOp ((Fin a × Fin b) ⊕ ι)) :
    subregisterCtrlMat i hb P assign * E.toMatrix * subregisterCtrlMat i hb P assign =
      (conjSubregisterCtrl i hb P assign E).toMatrix := by
  ext u v
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (ctrlFlip i P assign v)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (ctrlFlip i P assign u)]
    · simp only [subregisterCtrlMat_apply, ctrlFlip_involutive, ↓reduceIte, PauliOp.toMatrix_apply]
      have hiff : ctrlFlip i P assign u = ctrlFlip i P assign v + E.xVec ↔
          u = v + (conjSubregisterCtrl i hb P assign E).xVec := by
        constructor
        · intro h
          have h1 := congrArg (ctrlFlip i P assign) h
          rw [ctrlFlip_involutive, ctrlFlip_add, ctrlFlip_involutive] at h1
          exact h1
        · intro h
          rw [h, ctrlFlip_add]
          simp [conjSubregisterCtrl, conjXVec]
      by_cases hu : u = v + (conjSubregisterCtrl i hb P assign E).xVec
      · have hfu : ctrlFlip i P assign u = ctrlFlip i P assign v + E.xVec := hiff.mpr hu
        rw [ite_eq_left hfu, ite_eq_left hu]
        simp only [conjSubregisterCtrl, ctrlPhase, ctrlFlip_inl, I_pow_zmod4_add,
          Fintype.prod_sum_type]
        have hu_inl : ∀ p : Fin a × Fin b, u (.inl p) = v (.inl p) + E.xVec (.inl p) := fun p ↦ by
          have := congrFun hu (.inl p)
          simpa [conjSubregisterCtrl, conjXVec] using this
        have hsign :
            (if u (.inl (i, ⟨0, hb⟩)) = 1 then (Complex.I : ℂ) ^ (globalPhaseSign P).val else 1) *
              (if v (.inl (i, ⟨0, hb⟩)) = 1 then
                (Complex.I : ℂ) ^ (globalPhaseSign P).val else 1) =
            (Complex.I : ℂ) ^ (if E.xVec (.inl (i, ⟨0, hb⟩)) = 1 then globalPhaseSign P
              else 0).val := by
          rw [hu_inl]
          rcases zmod2_cases (E.xVec (.inl (i, ⟨0, hb⟩))) with he | he <;>
            rcases zmod2_cases (v (.inl (i, ⟨0, hb⟩))) with hv | hv
          · simp [he, hv]
          · simp [he, hv, I_pow_globalPhaseSign_sq hsq]
          · simp [he, hv]
          · simp [he, hv, zmod2_add_self]
        have hfu_inr : ∀ q : P.support,
            ctrlFlip i P assign u (.inr q.1) =
              v (.inr q.1) + v (.inl (i, assign q)) * P.xVec q.1 + E.xVec (.inr q.1) := fun q ↦ by
          have hq := congrFun hfu (.inr q.1)
          simpa [ctrlFlip_inr_of_mem i P assign v q.2] using hq
        have hprod_off :
            (∏ q : ι, (-1 : ℂ) ^ (E.zVec (.inr q) * ctrlFlip i P assign v (.inr q)).val) =
            (∏ q : P.support,
              (-1 : ℂ) ^ (E.zVec (.inr q.1) *
                (v (.inr q.1) + v (.inl (i, assign q)) * P.xVec q.1)).val) *
            (∏ q ∈ (Finset.univ \ P.support), (-1 : ℂ) ^ (E.zVec (.inr q) * v (.inr q)).val) := by
          rw [← Finset.prod_sdiff (Finset.subset_univ P.support), mul_comm]
          congr 1
          · rw [← Finset.prod_attach P.support, ← Finset.univ_eq_attach]
            refine Finset.prod_congr rfl fun q _ ↦ ?_
            rw [ctrlFlip_inr_of_mem i P assign v q.2]
          · refine Finset.prod_congr rfl fun q hq ↦ ?_
            rw [Finset.mem_sdiff] at hq
            rw [ctrlFlip_inr_of_notMem i P assign v hq.2]
        have hprod_rhs_inr :
            (∏ q : ι, (-1 : ℂ) ^ (conjZVec i P assign E (.inr q) * v (.inr q)).val) =
            (∏ q : P.support,
              (-1 : ℂ) ^ ((E.zVec (.inr q.1) + E.xVec (.inl (i, assign q)) * P.zVec q.1) *
                v (.inr q.1)).val) *
            (∏ q ∈ (Finset.univ \ P.support), (-1 : ℂ) ^ (E.zVec (.inr q) * v (.inr q)).val) := by
          rw [← Finset.prod_sdiff (Finset.subset_univ P.support), mul_comm]
          congr 1
          · rw [← Finset.prod_attach P.support, ← Finset.univ_eq_attach]
            refine Finset.prod_congr rfl fun q _ ↦ ?_
            simp [conjZVec, q.2]
          · refine Finset.prod_congr rfl fun q hq ↦ ?_
            rw [Finset.mem_sdiff] at hq
            simp [conjZVec, hq.2]
        have hprod_rhs_inl :
            (∏ p : Fin a × Fin b, (-1 : ℂ) ^ (conjZVec i P assign E (.inl p) * v (.inl p)).val) =
            (∏ p : Fin a × Fin b, (-1 : ℂ) ^ (E.zVec (.inl p) * v (.inl p)).val) *
            (∏ q : P.support,
              (-1 : ℂ) ^ ((E.xVec (.inr q.1) * P.zVec q.1 + E.zVec (.inr q.1) * P.xVec q.1) *
                v (.inl (i, assign q))).val) := by
          conv_lhs => simp only [conjZVec, add_mul, neg_one_pow_zmod2_add]
          rw [Finset.prod_mul_distrib]
          congr 1
          rw [prod_neg_one_pow_val, prod_neg_one_pow_val]
          congr 2
          rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
          · simp only [↓reduceIte, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Finset.sum_eq_single (assign q)]
            · simp
            · intro r _ hr; simp [Ne.symm hr]
            · intro h; exact (h (mem_univ _)).elim
          · intro j _ hj; refine Finset.sum_eq_zero fun r _ ↦ by simp [hj]
          · intro h; exact (h (mem_univ i)).elim
        have hcore :
            (∏ q : P.support,
              if u (.inl (i, assign q)) = 1 then
                localPauliPhase (P.xVec q.1) (P.zVec q.1) (ctrlFlip i P assign u (.inr q.1))
              else 1) *
            (∏ q : P.support,
              (-1 : ℂ) ^ (E.zVec (.inr q.1) *
                (v (.inr q.1) + v (.inl (i, assign q)) * P.xVec q.1)).val) *
            (∏ q : P.support,
              if v (.inl (i, assign q)) = 1 then
                localPauliPhase (P.xVec q.1) (P.zVec q.1) (v (.inr q.1))
              else 1) =
            (∏ q : P.support,
              (Complex.I : ℂ) ^ (((E.xVec (.inl (i, assign q)) * P.xVec q.1 * P.zVec q.1).val :
                  ZMod 4) +
                2 * ((E.xVec (.inl (i, assign q)) * E.xVec (.inr q.1) * P.zVec q.1).val :
                  ZMod 4)).val) *
            (∏ q : P.support,
              (-1 : ℂ) ^ ((E.zVec (.inr q.1) + E.xVec (.inl (i, assign q)) * P.zVec q.1) *
                v (.inr q.1)).val) *
            (∏ q : P.support,
              (-1 : ℂ) ^ ((E.xVec (.inr q.1) * P.zVec q.1 + E.zVec (.inr q.1) * P.xVec q.1) *
                v (.inl (i, assign q))).val) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun q _ ↦ ?_
          rw [hu_inl, hfu_inr]
          exact local_conj_phase (P.xVec q.1) (P.zVec q.1) (E.xVec (.inl (i, assign q)))
            (E.xVec (.inr q.1)) (E.zVec (.inr q.1)) (v (.inl (i, assign q))) (v (.inr q.1))
        rw [hprod_off, hprod_rhs_inr, hprod_rhs_inl, ← prod_I_pow_val]
        calc ((if u (.inl (i, ⟨0, hb⟩)) = 1 then (Complex.I : ℂ) ^ (globalPhaseSign P).val else 1) *
                ∏ q : P.support,
                  if u (.inl (i, assign q)) = 1 then
                    localPauliPhase (P.xVec q.1) (P.zVec q.1) (ctrlFlip i P assign u (.inr q.1))
                  else 1) *
              (Complex.I ^ E.phase.val *
                ((∏ p : Fin a × Fin b, (-1 : ℂ) ^ (E.zVec (.inl p) * v (.inl p)).val) *
                  ((∏ q : P.support,
                    (-1 : ℂ) ^ (E.zVec (.inr q.1) *
                      (v (.inr q.1) + v (.inl (i, assign q)) * P.xVec q.1)).val) *
                    ∏ q ∈ Finset.univ \ P.support,
                      (-1 : ℂ) ^ (E.zVec (.inr q) * v (.inr q)).val))) *
              ((if v (.inl (i, ⟨0, hb⟩)) = 1 then
                  (Complex.I : ℂ) ^ (globalPhaseSign P).val else 1) *
                ∏ q : P.support,
                  if v (.inl (i, assign q)) = 1 then
                    localPauliPhase (P.xVec q.1) (P.zVec q.1) (v (.inr q.1))
                  else 1)
            = Complex.I ^ E.phase.val *
              ((if u (.inl (i, ⟨0, hb⟩)) = 1 then (Complex.I : ℂ) ^ (globalPhaseSign P).val
                else 1) *
                (if v (.inl (i, ⟨0, hb⟩)) = 1 then (Complex.I : ℂ) ^ (globalPhaseSign P).val
                else 1)) *
              ((∏ q : P.support,
                if u (.inl (i, assign q)) = 1 then
                  localPauliPhase (P.xVec q.1) (P.zVec q.1) (ctrlFlip i P assign u (.inr q.1))
                else 1) *
                (∏ q : P.support,
                  (-1 : ℂ) ^ (E.zVec (.inr q.1) *
                    (v (.inr q.1) + v (.inl (i, assign q)) * P.xVec q.1)).val) *
                (∏ q : P.support,
                  if v (.inl (i, assign q)) = 1 then
                    localPauliPhase (P.xVec q.1) (P.zVec q.1) (v (.inr q.1))
                  else 1)) *
              (∏ p : Fin a × Fin b, (-1 : ℂ) ^ (E.zVec (.inl p) * v (.inl p)).val) *
              (∏ q ∈ Finset.univ \ P.support, (-1 : ℂ) ^ (E.zVec (.inr q) * v (.inr q)).val) := by
              ring
          _ = Complex.I ^ E.phase.val *
              (Complex.I ^ (if E.xVec (.inl (i, ⟨0, hb⟩)) = 1 then globalPhaseSign P else 0).val) *
              ((∏ q : P.support,
                (Complex.I : ℂ) ^ (((E.xVec (.inl (i, assign q)) * P.xVec q.1 * P.zVec q.1).val :
                    ZMod 4) +
                  2 * ((E.xVec (.inl (i, assign q)) * E.xVec (.inr q.1) * P.zVec q.1).val :
                    ZMod 4)).val) *
                (∏ q : P.support,
                  (-1 : ℂ) ^ ((E.zVec (.inr q.1) + E.xVec (.inl (i, assign q)) * P.zVec q.1) *
                    v (.inr q.1)).val) *
                (∏ q : P.support,
                  (-1 : ℂ) ^ ((E.xVec (.inr q.1) * P.zVec q.1 + E.zVec (.inr q.1) * P.xVec q.1) *
                    v (.inl (i, assign q))).val)) *
              (∏ p : Fin a × Fin b, (-1 : ℂ) ^ (E.zVec (.inl p) * v (.inl p)).val) *
              (∏ q ∈ Finset.univ \ P.support, (-1 : ℂ) ^ (E.zVec (.inr q) * v (.inr q)).val) := by
              rw [hsign, hcore]
          _ = _ := by ring
      · have hfu : ctrlFlip i P assign u ≠ ctrlFlip i P assign v + E.xVec :=
          fun h ↦ hu (hiff.mp h)
        rw [ite_eq_right hfu, ite_eq_right hu]
        ring
    · intro w _ hw
      have hne : u ≠ ctrlFlip i P assign w := fun h ↦ hw (by rw [h, ctrlFlip_involutive])
      simp [subregisterCtrlMat_apply, hne]
    · intro h; exact (h (mem_univ _)).elim
  · intro w _ hw
    simp [subregisterCtrlMat_apply, hw]
  · intro h; exact (h (mem_univ _)).elim

/-- **Transversal Non-Amplification (Ancilla Side)**: conjugating an error `E` by a single
subregister layer `U_i` produces an ancilla-register error of weight at most `E.weight`. -/
theorem weight_leftPart_conjSubregisterCtrl_le (i : Fin a) (hb : 0 < b) (P : PauliOp ι)
    (assign : P.support ↪ Fin b) (E : PauliOp ((Fin a × Fin b) ⊕ ι)) :
    (leftPart (conjSubregisterCtrl i hb P assign E)).weight ≤ E.weight := by
  rw [weight_eq_weight_leftPart_add_rightPart E]
  have hsub : (leftPart (conjSubregisterCtrl i hb P assign E)).support ⊆
      (leftPart E).support ∪
        ((rightPart E).support.filter (· ∈ P.support)).attach.image
          (fun q ↦ (i, assign ⟨q.1, (Finset.mem_filter.mp q.2).2⟩)) := by
    intro p hp
    rw [PauliOp.mem_support_iff] at hp
    by_cases hE : p ∈ (leftPart E).support
    · exact Finset.mem_union_left _ hE
    · apply Finset.mem_union_right
      rw [PauliOp.mem_support_iff] at hE; push Not at hE
      have hEx : E.xVec (.inl p) = 0 := by simpa using hE.1
      have hEz : E.zVec (.inl p) = 0 := by simpa using hE.2
      have hcx : (leftPart (conjSubregisterCtrl i hb P assign E)).xVec p = 0 := by
        simpa [conjSubregisterCtrl, conjXVec] using hEx
      have hcz : (leftPart (conjSubregisterCtrl i hb P assign E)).zVec p ≠ 0 :=
        hp.resolve_left (not_not.mpr hcx)
      simp only [zVec_leftPart, conjSubregisterCtrl, Function.comp_apply,
        conjZVec, hEz, zero_add] at hcz
      by_cases hpi : p.1 = i
      · simp only [hpi, ↓reduceIte] at hcz
        have hex : ∃ q : P.support, assign q = p.2 ∧
            E.xVec (.inr q.1) * P.zVec q.1 + E.zVec (.inr q.1) * P.xVec q.1 ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hcz
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          by_cases hq : assign q = p.2
          · simp [hq, hall q hq]
          · simp [hq]
        obtain ⟨q, hq_eq, hq_nz⟩ := hex
        have hq_mem : q.1 ∈ (rightPart E).support := by
          rw [PauliOp.mem_support_iff]
          by_contra h0; push Not at h0
          have h0x : E.xVec (.inr q.1) = 0 := by simpa using h0.1
          have h0z : E.zVec (.inr q.1) = 0 := by simpa using h0.2
          simp [h0x, h0z] at hq_nz
        rw [Finset.mem_image]
        refine ⟨⟨q.1, Finset.mem_filter.mpr ⟨hq_mem, q.2⟩⟩, Finset.mem_attach _ _,
          Prod.ext hpi.symm hq_eq⟩
      · simp [hpi] at hcz
  simp only [PauliOp.weight_def]
  calc (leftPart (conjSubregisterCtrl i hb P assign E)).support.card
      ≤ ((leftPart E).support ∪
          ((rightPart E).support.filter (· ∈ P.support)).attach.image
            (fun q ↦ (i, assign ⟨q.1, (Finset.mem_filter.mp q.2).2⟩))).card :=
        Finset.card_le_card hsub
    _ ≤ (leftPart E).support.card +
          (((rightPart E).support.filter (· ∈ P.support)).attach.image
            (fun q ↦ (i, assign ⟨q.1, (Finset.mem_filter.mp q.2).2⟩))).card :=
        Finset.card_union_le _ _
    _ ≤ (leftPart E).support.card +
          ((rightPart E).support.filter (· ∈ P.support)).attach.card :=
        Nat.add_le_add_left (Finset.card_image_le) _
    _ ≤ (leftPart E).support.card + (rightPart E).support.card := by
        rw [Finset.card_attach]
        exact Nat.add_le_add_left (Finset.card_filter_le _ _) _

/-- **Transversal Non-Amplification (Data Side)**: conjugating an error `E` by a single
subregister layer `U_i` produces a data-register error of weight at most `E.weight`. -/
theorem weight_rightPart_conjSubregisterCtrl_le (i : Fin a) (hb : 0 < b) (P : PauliOp ι)
    (assign : P.support ↪ Fin b) (E : PauliOp ((Fin a × Fin b) ⊕ ι)) :
    (rightPart (conjSubregisterCtrl i hb P assign E)).weight ≤ E.weight := by
  rw [weight_eq_weight_leftPart_add_rightPart E, Nat.add_comm]
  let pushed : Finset ι :=
    (P.support.attach.filter fun q ↦ (i, assign q) ∈ (leftPart E).support).image Subtype.val
  have hsub : (rightPart (conjSubregisterCtrl i hb P assign E)).support ⊆
      (rightPart E).support ∪ pushed := by
    intro q hq
    rw [PauliOp.mem_support_iff] at hq
    by_cases hE : q ∈ (rightPart E).support
    · exact Finset.mem_union_left _ hE
    · apply Finset.mem_union_right
      rw [PauliOp.mem_support_iff] at hE; push Not at hE
      have hEx : E.xVec (.inr q) = 0 := by simpa using hE.1
      have hEz : E.zVec (.inr q) = 0 := by simpa using hE.2
      by_cases hqP : q ∈ P.support
      · have hinl : (i, assign ⟨q, hqP⟩) ∈ (leftPart E).support := by
          rw [PauliOp.mem_support_iff]
          left
          intro hx0
          have hx0' : E.xVec (.inl (i, assign ⟨q, hqP⟩)) = 0 := by simpa using hx0
          rcases hq with hcx | hcz
          · simp [conjSubregisterCtrl, conjXVec, ctrlFlip_inr_of_mem i P assign _ hqP, hEx, hx0']
              at hcx
          · simp [conjSubregisterCtrl, conjZVec, hqP, hEz, hx0'] at hcz
        exact Finset.mem_image.mpr ⟨⟨q, hqP⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hinl⟩, rfl⟩
      · exfalso
        rcases hq with hcx | hcz
        · simp [conjSubregisterCtrl, conjXVec, ctrlFlip_inr_of_notMem i P assign _ hqP, hEx] at hcx
        · simp [conjSubregisterCtrl, conjZVec, hqP, hEz] at hcz
  have hcard_pushed : pushed.card ≤ (leftPart E).support.card := by
    have hinj : Function.Injective (fun q : P.support ↦ (i, assign q)) :=
      fun _ _ h ↦ assign.injective (Prod.mk.inj h).2
    have hsub_anc :
        (P.support.attach.filter fun q ↦ (i, assign q) ∈ (leftPart E).support).image
          (fun q ↦ (i, assign q)) ⊆ (leftPart E).support := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp hq).2
    calc pushed.card
        ≤ (P.support.attach.filter fun q ↦ (i, assign q) ∈ (leftPart E).support).card :=
          Finset.card_image_le
      _ = ((P.support.attach.filter fun q ↦ (i, assign q) ∈ (leftPart E).support).image
            (fun q ↦ (i, assign q))).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (leftPart E).support.card := Finset.card_le_card hsub_anc
  simp only [PauliOp.weight_def]
  calc (rightPart (conjSubregisterCtrl i hb P assign E)).support.card
      ≤ ((rightPart E).support ∪ pushed).card := Finset.card_le_card hsub
    _ ≤ (rightPart E).support.card + pushed.card := Finset.card_union_le _ _
    _ ≤ (rightPart E).support.card + (leftPart E).support.card :=
        Nat.add_le_add_left hcard_pushed _

end CliffordPropagation

/-! ### 4. Prefix layers and exact logical controlled-flip action -/

section PrefixAndLogicalAction

variable {a b : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Composition `U_{k - 1} ⋯ U_0` of the first `k` transversal subregister layers (`k ≤ a`). -/
def prefixCtrlUnitary (k : ℕ) (hk : k ≤ a) (hb : 0 < b) (P : PauliOp ι) (hsq : P * P = 1)
    (assign : P.support ↪ Fin b) : Matrix.unitaryGroup ((Fin a × Fin b) ⊕ ι → ZMod 2) ℂ :=
  match k with
  | 0 => 1
  | k' + 1 =>
      subregisterCtrlUnitary ⟨k', hk⟩ hb P hsq assign *
        prefixCtrlUnitary k' (Nat.le_of_succ_le hk) hb P hsq assign

/-- Full `a`-round pieceable transversal controlled-`P` unitary `U_{a - 1} ⋯ U_0` from
`GSCH_{a, b}` to any stabilizer code on `ι` (`main.tex:91, 133, 150`). -/
def fullControlledFlip (hb : 0 < b) (P : PauliOp ι) (hsq : P * P = 1)
    (assign : P.support ↪ Fin b) : Matrix.unitaryGroup ((Fin a × Fin b) ⊕ ι → ZMod 2) ℂ :=
  prefixCtrlUnitary a (le_refl a) hb P hsq assign

/-- Action of a single subregister layer `U_i` on any state `Ψ` whose ancilla coordinates are
block-constant on subregister `i`. -/
theorem subregisterCtrlUnitary_apply_of_blockConst (i : Fin a) (hb : 0 < b) {P : PauliOp ι}
    (hsq : P * P = 1) (assign : P.support ↪ Fin b) (Ψ : QubitHilbert ((Fin a × Fin b) ⊕ ι))
    (hbc : ∀ x : (Fin a × Fin b) ⊕ ι → ZMod 2, Ψ.ofLp x ≠ 0 →
      ∀ r : Fin b, x (.inl (i, r)) = x (.inl (i, ⟨0, hb⟩)))
    (x : (Fin a × Fin b) ⊕ ι → ZMod 2) :
    (unitaryEquiv (subregisterCtrlUnitary i hb P hsq assign) Ψ).ofLp x =
      if x (.inl (i, ⟨0, hb⟩)) = 1 then
        ((inrPauli (ι₁ := Fin a × Fin b) P).toLin Ψ).ofLp x
      else Ψ.ofLp x := by
  rw [unitaryEquiv_apply, coe_subregisterCtrlUnitary]
  simp only [Matrix.mulVec, dotProduct, subregisterCtrlMat_apply]
  rw [Finset.sum_eq_single (ctrlFlip i P assign x)]
  · rw [ctrlFlip_involutive, ite_eq_left rfl]
    by_cases hx_bc : ∀ r : Fin b, x (.inl (i, r)) = x (.inl (i, ⟨0, hb⟩))
    · have hfl_eq : ctrlFlip i P assign x =
          if x (.inl (i, ⟨0, hb⟩)) = 1 then x + (inrPauli (ι₁ := Fin a × Fin b) P).xVec
          else x := by
        funext y
        cases y with
        | inl p =>
          by_cases hc : x (.inl (i, ⟨0, hb⟩)) = 1 <;> simp [hc]
        | inr q =>
          by_cases hc : x (.inl (i, ⟨0, hb⟩)) = 1
          · simp only [hc, ↓reduceIte, Pi.add_apply, xVec_inrPauli_inr]
            by_cases hq : q ∈ P.support
            · rw [ctrlFlip_inr_of_mem i P assign x hq, hx_bc (assign ⟨q, hq⟩), hc, one_mul]
            · rw [ctrlFlip_inr_of_notMem i P assign x hq]
              rw [PauliOp.mem_support_iff] at hq; push Not at hq
              simp [hq.1]
          · have hc0 : x (.inl (i, ⟨0, hb⟩)) = 0 := (zmod2_cases _).resolve_right hc
            simp only [hc, ↓reduceIte]
            by_cases hq : q ∈ P.support
            · rw [ctrlFlip_inr_of_mem i P assign x hq, hx_bc (assign ⟨q, hq⟩), hc0, zero_mul,
                add_zero]
            · rw [ctrlFlip_inr_of_notMem i P assign x hq]
      by_cases hc : x (.inl (i, ⟨0, hb⟩)) = 1
      · rw [ite_eq_left hc]
        rw [ite_eq_left hc] at hfl_eq
        rw [pauliToLin_ofLp]
        simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply]
        let v₀ := x + (inrPauli (ι₁ := Fin a × Fin b) P).xVec
        have hv₀ : x = v₀ + (inrPauli (ι₁ := Fin a × Fin b) P).xVec := by
          funext y; simp [v₀, add_assoc, zmod2_add_self]
        rw [Finset.sum_eq_single v₀]
        · rw [ite_eq_left hv₀, hfl_eq]
          congr 1
          simp only [ctrlPhase, Pi.add_apply, xVec_inrPauli_inl, add_zero, hc, ↓reduceIte,
            Fintype.prod_sum_type, phase_inrPauli, zVec_inrPauli_inl, zVec_inrPauli_inr,
            zero_mul, ZMod.val_zero, pow_zero, prod_const_one, one_mul]
          have hsub_all : ∀ q : P.support, x (.inl (i, assign q)) = 1 := fun q ↦ by
            rw [hx_bc (assign q), hc]
          simp only [hsub_all, ↓reduceIte, localPauliPhase]
          rw [Finset.prod_mul_distrib]
          have hI_sum : (∑ q : P.support, ((P.xVec q.1 * P.zVec q.1).val : ZMod 4)) =
              ∑ q : ι, ((P.xVec q * P.zVec q).val : ZMod 4) := by
            rw [Finset.univ_eq_attach,
              Finset.sum_attach P.support (fun q ↦ ((P.xVec q * P.zVec q).val : ZMod 4))]
            refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ ?_
            rw [PauliOp.mem_support_iff] at hq; push Not at hq; simp [hq.1]
          have hZ_prod : (∏ q : P.support,
                (-1 : ℂ) ^ (P.zVec q.1 * v₀ (.inr q.1)).val) =
              ∏ q : ι, (-1 : ℂ) ^ (P.zVec q * v₀ (.inr q)).val := by
            rw [Finset.univ_eq_attach,
              Finset.prod_attach P.support (fun q ↦ (-1 : ℂ) ^ (P.zVec q * v₀ (.inr q)).val)]
            refine Finset.prod_subset (Finset.subset_univ _) fun q _ hq ↦ ?_
            rw [PauliOp.mem_support_iff] at hq; push Not at hq; simp [hq.2]
          have hI_val : (∏ q : P.support, (Complex.I : ℂ) ^ (P.xVec q.1 * P.zVec q.1).val) =
              Complex.I ^ (∑ q : P.support, ((P.xVec q.1 * P.zVec q.1).val : ZMod 4)).val := by
            rw [← prod_I_pow_val]
            refine Finset.prod_congr rfl fun q _ ↦ ?_
            rcases zmod2_cases (P.xVec q.1 * P.zVec q.1) with h | h <;> rw [h]
            · simp
            · have h1 : ((1 : ZMod 2).val : ZMod 4).val = 1 := by decide
              rw [h1, ZMod.val_one]
          have hph : (Complex.I : ℂ) ^ (globalPhaseSign P).val *
              Complex.I ^ (∑ q : P.support, ((P.xVec q.1 * P.zVec q.1).val : ZMod 4)).val =
              Complex.I ^ P.phase.val := by
            rw [hI_sum, ← I_pow_zmod4_add, ← phase_eq_globalPhaseSign_add]
          rw [← mul_assoc, hI_val, hph]
          exact congrArg (Complex.I ^ P.phase.val * ·) hZ_prod
        · intro v _ hv
          have hne : x ≠ v + (inrPauli (ι₁ := Fin a × Fin b) P).xVec := fun h ↦ hv (by
            funext y; have := congrFun h y
            simp [v₀, this, add_assoc, zmod2_add_self])
          simp [hne]
        · intro h; exact (h (mem_univ _)).elim
      · rw [ite_eq_right hc]
        rw [ite_eq_right hc] at hfl_eq
        rw [hfl_eq]
        have hph1 : ctrlPhase i hb P assign x = 1 := by
          simp only [ctrlPhase, hc, ↓reduceIte, one_mul]
          refine Finset.prod_eq_one fun q _ ↦ ?_
          rw [hx_bc (assign q), ite_eq_right hc]
        rw [hph1, one_mul]
    · have hzero1 : Ψ.ofLp (ctrlFlip i P assign x) = 0 := by
        by_contra hne
        exact hx_bc fun r ↦ by simpa using hbc _ hne r
      have hzero2 : Ψ.ofLp x = 0 := by
        by_contra hne; exact hx_bc (hbc x hne)
      have hzero3 : ((inrPauli (ι₁ := Fin a × Fin b) P).toLin Ψ).ofLp x = 0 := by
        rw [pauliToLin_ofLp]
        simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        by_cases hv : x = v + (inrPauli (ι₁ := Fin a × Fin b) P).xVec
        · have hv0 : Ψ.ofLp v = 0 := by
            by_contra hne
            exact hx_bc fun r ↦ by
              have h1 := congrFun hv (.inl (i, r))
              have h2 := congrFun hv (.inl (i, ⟨0, hb⟩))
              simp only [Pi.add_apply, xVec_inrPauli_inl, add_zero] at h1 h2
              rw [h1, h2]; exact hbc v hne r
          rw [hv0, mul_zero]
        · simp [hv]
      rw [hzero1, mul_zero, hzero2, hzero3, ite_self]
  · intro w _ hw
    have hne : x ≠ ctrlFlip i P assign w := fun h ↦ hw (by rw [h, ctrlFlip_involutive])
    simp [hne]
  · intro h; exact (h (mem_univ _)).elim

/-- Exact prefix action of `prefixCtrlUnitary k` on any state `Ψ` whose ancilla coordinates are
block-constant across all `a` subregisters: applies `P^(∑_{j < k} x (j, 0))` on the target
register. -/
theorem prefixCtrlUnitary_apply_of_blockConst (k : ℕ) (hk : k ≤ a) (hb : 0 < b)
    {P : PauliOp ι} (hsq : P * P = 1) (assign : P.support ↪ Fin b)
    (Ψ : QubitHilbert ((Fin a × Fin b) ⊕ ι))
    (hbc : ∀ x : (Fin a × Fin b) ⊕ ι → ZMod 2, Ψ.ofLp x ≠ 0 →
      ∀ j : Fin a, ∀ r : Fin b, x (.inl (j, r)) = x (.inl (j, ⟨0, hb⟩)))
    (x : (Fin a × Fin b) ⊕ ι → ZMod 2) :
    (unitaryEquiv (prefixCtrlUnitary k hk hb P hsq assign) Ψ).ofLp x =
      if (∑ j : Fin a with j.val < k, x (.inl (j, ⟨0, hb⟩))) = 1 then
        ((inrPauli (ι₁ := Fin a × Fin b) P).toLin Ψ).ofLp x
      else Ψ.ofLp x := by
  induction k generalizing x with
  | zero =>
    simp [prefixCtrlUnitary]
  | succ k' ih =>
    have hlt : k' < a := hk
    have hle : k' ≤ a := Nat.le_of_succ_le hk
    change (unitaryEquiv (subregisterCtrlUnitary ⟨k', hlt⟩ hb P hsq assign *
      prefixCtrlUnitary k' hle hb P hsq assign) Ψ).ofLp x = _
    rw [unitaryEquiv_mul]
    have hbc_prev : ∀ y : (Fin a × Fin b) ⊕ ι → ZMod 2,
        (unitaryEquiv (prefixCtrlUnitary k' hle hb P hsq assign) Ψ).ofLp y ≠ 0 →
        ∀ r : Fin b, y (.inl (⟨k', hlt⟩, r)) = y (.inl (⟨k', hlt⟩, ⟨0, hb⟩)) := by
      intro y hy
      rw [ih hle y] at hy
      by_cases hs : (∑ j : Fin a with j.val < k', y (.inl (j, ⟨0, hb⟩))) = 1
      · rw [ite_eq_left hs] at hy
        rw [pauliToLin_ofLp] at hy
        simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply, phase_inrPauli] at hy
        have hex : ∃ v, (if y = v + (inrPauli (ι₁ := Fin a × Fin b) P).xVec then
            Complex.I ^ P.phase.val *
              ∏ q, (-1 : ℂ) ^ ((inrPauli (ι₁ := Fin a × Fin b) P).zVec q * v q).val
            else 0) * Ψ.ofLp v ≠ 0 := by
          by_contra hall; push Not at hall
          exact hy (Finset.sum_eq_zero fun v _ ↦ hall v)
        obtain ⟨v, hv⟩ := hex
        have hvy : y = v + (inrPauli (ι₁ := Fin a × Fin b) P).xVec := by
          by_contra hne; simp [hne] at hv
        have hv0 : Ψ.ofLp v ≠ 0 := fun h ↦ by simp [h] at hv
        intro r
        have h1 := congrFun hvy (.inl (⟨k', hlt⟩, r))
        have h2 := congrFun hvy (.inl (⟨k', hlt⟩, ⟨0, hb⟩))
        simp only [Pi.add_apply, xVec_inrPauli_inl, add_zero] at h1 h2
        rw [h1, h2]
        exact hbc v hv0 ⟨k', hlt⟩ r
      · rw [ite_eq_right hs] at hy
        exact hbc y hy ⟨k', hlt⟩
    rw [subregisterCtrlUnitary_apply_of_blockConst ⟨k', hlt⟩ hb hsq assign _ hbc_prev x]
    have hsum_split : (∑ j : Fin a with j.val < k' + 1, x (.inl (j, ⟨0, hb⟩))) =
        x (.inl (⟨k', hlt⟩, ⟨0, hb⟩)) + ∑ j : Fin a with j.val < k', x (.inl (j, ⟨0, hb⟩)) := by
      have hfilt : (Finset.univ.filter fun j : Fin a ↦ j.val < k' + 1) =
          insert ⟨k', hlt⟩ (Finset.univ.filter fun j : Fin a ↦ j.val < k') := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h
          by_cases hjk : j.val = k'
          · exact .inl (Fin.ext hjk)
          · exact .inr (by omega)
        · rintro (rfl | h)
          · simp
          · omega
      have hnotmem : (⟨k', hlt⟩ : Fin a) ∉ Finset.univ.filter (fun j : Fin a ↦ j.val < k') := by
        simp
      rw [hfilt, Finset.sum_insert hnotmem]
    have hstep_P :
        ((inrPauli (ι₁ := Fin a × Fin b) P).toLin
          (unitaryEquiv (prefixCtrlUnitary k' hle hb P hsq assign) Ψ)).ofLp x =
        if (∑ j : Fin a with j.val < k', x (.inl (j, ⟨0, hb⟩))) = 1 then
          Ψ.ofLp x
        else ((inrPauli (ι₁ := Fin a × Fin b) P).toLin Ψ).ofLp x := by
      rw [pauliToLin_ofLp]
      simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply]
      have hP_inl : ∀ v, x = v + (inrPauli (ι₁ := Fin a × Fin b) P).xVec →
          (∑ j : Fin a with j.val < k', v (.inl (j, ⟨0, hb⟩))) =
            ∑ j : Fin a with j.val < k', x (.inl (j, ⟨0, hb⟩)) := fun v hv ↦ by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have := congrFun hv (.inl (j, ⟨0, hb⟩))
        simpa using this.symm
      by_cases hs : (∑ j : Fin a with j.val < k', x (.inl (j, ⟨0, hb⟩))) = 1
      · rw [ite_eq_left hs]
        have heq : (∑ v, (if x = v + (inrPauli (ι₁ := Fin a × Fin b) P).xVec then
              Complex.I ^ (inrPauli (ι₁ := Fin a × Fin b) P).phase.val *
                ∏ q, (-1 : ℂ) ^ ((inrPauli (ι₁ := Fin a × Fin b) P).zVec q * v q).val
              else 0) * (unitaryEquiv (prefixCtrlUnitary k' hle hb P hsq assign) Ψ).ofLp v) =
            ((inrPauli (ι₁ := Fin a × Fin b) P).toLin
              ((inrPauli (ι₁ := Fin a × Fin b) P).toLin Ψ)).ofLp x := by
          rw [pauliToLin_ofLp]
          simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hv : x = v + (inrPauli (ι₁ := Fin a × Fin b) P).xVec
          · rw [ite_eq_left hv, ih hle v, hP_inl v hv, ite_eq_left hs]
          · simp [hv]
        rw [heq, ← LinearMap.comp_apply, ← PauliOp.toLin_mul, ← map_mul, hsq, map_one,
          PauliOp.toLin_one, LinearMap.id_apply]
      · rw [ite_eq_right hs]
        rw [pauliToLin_ofLp]
        simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hv : x = v + (inrPauli (ι₁ := Fin a × Fin b) P).xVec
        · rw [ite_eq_left hv, ih hle v, hP_inl v hv, ite_eq_right hs]
        · simp [hv]
    rw [hsum_split, hstep_P, ih hle x]
    rcases zmod2_cases (x (.inl (⟨k', hlt⟩, ⟨0, hb⟩))) with hx1 | hx1 <;>
      rcases zmod2_cases (∑ j : Fin a with j.val < k', x (.inl (j, ⟨0, hb⟩))) with hs | hs <;>
      simp [hx1, hs, zmod2_add_self]

/-- Exact action of `fullControlledFlip` on `|0_L⟩_{GSCH} ⊗ φ`: leaves `φ` unchanged
(`main.tex:91`). -/
theorem fullControlledFlip_gschKet0 (ha : 0 < a) (hb : 0 < b) {P : PauliOp ι} (hsq : P * P = 1)
    (assign : P.support ↪ Fin b) (φ : QubitHilbert ι) :
    unitaryEquiv (fullControlledFlip (a := a) hb P hsq assign)
        (tensorState (gschEncoded a b ha hb).ket0 φ) =
      tensorState (gschEncoded a b ha hb).ket0 φ := by
  ext x
  have hbc : ∀ y : (Fin a × Fin b) ⊕ ι → ZMod 2,
      (tensorState (gschEncoded a b ha hb).ket0 φ).ofLp y ≠ 0 →
      ∀ j : Fin a, ∀ r : Fin b, y (.inl (j, r)) = y (.inl (j, ⟨0, hb⟩)) := by
    intro y hy
    rw [tensorState_apply, gschKet0_ofLp] at hy
    by_contra hnot
    have hneg : ¬ ((∀ i r, (y ∘ Sum.inl) (i, r) = (y ∘ Sum.inl) (i, ⟨0, hb⟩)) ∧
        (∑ i : Fin a, (y ∘ Sum.inl) (i, ⟨0, hb⟩)) = 0) := fun h ↦ hnot h.1
    rw [ite_eq_right hneg, zero_mul] at hy
    exact hy rfl
  rw [fullControlledFlip, prefixCtrlUnitary_apply_of_blockConst a (le_refl a) hb hsq assign _ hbc x]
  have hall : (Finset.univ.filter fun j : Fin a ↦ j.val < a) = Finset.univ := by
    ext j; simp
  rw [hall]
  by_cases hs : (∑ j : Fin a, x (.inl (j, ⟨0, hb⟩))) = 1
  · rw [ite_eq_left hs]
    have hpar_ne : (∑ j : Fin a, (x ∘ Sum.inl) (j, ⟨0, hb⟩)) ≠ 0 := by
      change (∑ j : Fin a, x (.inl (j, ⟨0, hb⟩))) ≠ 0; rw [hs]; decide
    rw [inrPauli_toLin_tensorState, tensorState_apply, tensorState_apply, gschKet0_ofLp,
      ite_eq_right (fun h ↦ hpar_ne h.2), zero_mul, zero_mul]
  · rw [ite_eq_right hs]

/-- Exact action of `fullControlledFlip` on `|1_L⟩_{GSCH} ⊗ φ`: applies `P.toLin` to `φ`
(`main.tex:91`). -/
theorem fullControlledFlip_gschKet1 (ha : 0 < a) (hb : 0 < b) {P : PauliOp ι} (hsq : P * P = 1)
    (assign : P.support ↪ Fin b) (φ : QubitHilbert ι) :
    unitaryEquiv (fullControlledFlip (a := a) hb P hsq assign)
        (tensorState (gschEncoded a b ha hb).ket1 φ) =
      tensorState (gschEncoded a b ha hb).ket1 (P.toLin φ) := by
  ext x
  have hbc : ∀ y : (Fin a × Fin b) ⊕ ι → ZMod 2,
      (tensorState (gschEncoded a b ha hb).ket1 φ).ofLp y ≠ 0 →
      ∀ j : Fin a, ∀ r : Fin b, y (.inl (j, r)) = y (.inl (j, ⟨0, hb⟩)) := by
    intro y hy
    rw [tensorState_apply, gschKet1_ofLp] at hy
    by_contra hnot
    have hneg : ¬ ((∀ i r, (y ∘ Sum.inl) (i, r) = (y ∘ Sum.inl) (i, ⟨0, hb⟩)) ∧
        (∑ i : Fin a, (y ∘ Sum.inl) (i, ⟨0, hb⟩)) = 1) := fun h ↦ hnot h.1
    rw [ite_eq_right hneg, zero_mul] at hy
    exact hy rfl
  rw [fullControlledFlip, prefixCtrlUnitary_apply_of_blockConst a (le_refl a) hb hsq assign _ hbc x]
  have hall : (Finset.univ.filter fun j : Fin a ↦ j.val < a) = Finset.univ := by
    ext j; simp
  rw [hall]
  by_cases hs : (∑ j : Fin a, x (.inl (j, ⟨0, hb⟩))) = 1
  · rw [ite_eq_left hs, inrPauli_toLin_tensorState]
  · rw [ite_eq_right hs, tensorState_apply, tensorState_apply, gschKet1_ofLp,
      ite_eq_right (fun h ↦ hs h.2), zero_mul, zero_mul]

/-- Two-qubit logical controlled-`Z` unitary on `Bool × Bool`: `|a, b⟩ ↦ (-1)^(a ∧ b) |a, b⟩`. -/
def czUnitary : Matrix.unitaryGroup (Bool × Bool) ℂ :=
  ⟨Matrix.diagonal fun p : Bool × Bool ↦ if p.1 && p.2 then -1 else 1, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext p q
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single p]
    · by_cases hpq : p = q
      · subst hpq
        rcases p with ⟨x, y⟩
        cases x <;> cases y <;> simp
      · simp [hpq]
    · intro r _ hr; simp [hr]
    · intro h; exact (h (mem_univ _)).elim⟩

theorem czUnitary_mulVec (v : Bool × Bool → ℂ) (p : Bool × Bool) :
    ((czUnitary : Matrix (Bool × Bool) (Bool × Bool) ℂ) *ᵥ v) p =
      (if p.1 && p.2 then -1 else 1) * v p := by
  simp [czUnitary, Matrix.mulVec_diagonal]

/-- Two-qubit logical `CNOT` controlled by the second qubit and targeting the first qubit:
`|a, b⟩ ↦ |a ⊕ b, b⟩`. -/
def cnotTargetLeftUnitary : Matrix.unitaryGroup (Bool × Bool) ℂ :=
  onFirst ⟨Gate.hadamardMatrix, Gate.hadamardMatrix_mem_unitaryGroup⟩ * czUnitary *
    onFirst ⟨Gate.hadamardMatrix, Gate.hadamardMatrix_mem_unitaryGroup⟩

theorem cnotTargetLeftUnitary_mulVec (v : Bool × Bool → ℂ) (x y : Bool) :
    ((cnotTargetLeftUnitary : Matrix (Bool × Bool) (Bool × Bool) ℂ) *ᵥ v) (x, y) =
      v (x ^^ y, y) := by
  simp only [cnotTargetLeftUnitary, Submonoid.coe_mul, coe_onFirst, ← Matrix.mulVec_mulVec,
    Matrix.kronecker_one_mulVec_apply, Gate.hadamardMatrix_mulVec, czUnitary_mulVec]
  have hs : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  cases x <;> cases y <;> simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
    Bool.and_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
  · linear_combination (2 * v (false, false)) * hs
  · linear_combination (2 * v (true, true)) * hs
  · linear_combination (2 * v (true, false)) * hs
  · linear_combination (2 * v (false, true)) * hs

/-- **Logical Controlled-`X` from `GSCH_{a, b}` to Any Stabilizer Code (`main.tex:91`)**:
the `a`-round pieceable transversal circuit `fullControlledFlip` with `P = Q.logX` implements
exact logical `CNOT` (`Cslib.Quantum.Gate.cnotMatrix`) on `GSCH_{a, b} ⊗ Q`. -/
theorem fullControlledFlip_encodePair_logX (ha : 0 < a) (hb : 0 < b) (Q : EncodedQubit ι)
    (assign : Q.logX.support ↪ Fin b) (Ψ : EuclideanSpace ℂ (Bool × Bool)) :
    unitaryEquiv (fullControlledFlip (a := a) hb Q.logX Q.logX_mul_self assign)
        (encodePair (gschEncoded a b ha hb) Q Ψ) =
      encodePair (gschEncoded a b ha hb) Q
        (unitaryEquiv ⟨Gate.cnotMatrix, Gate.cnotMatrix_mem_unitaryGroup⟩ Ψ) := by
  have hket : ∀ p : Bool × Bool,
      unitaryEquiv (fullControlledFlip (a := a) hb Q.logX Q.logX_mul_self assign)
          (tensorState ((gschEncoded a b ha hb).basisKet p.1) (Q.basisKet p.2)) =
        tensorState ((gschEncoded a b ha hb).basisKet p.1) (Q.basisKet (p.2 ^^ p.1)) := by
    rintro ⟨x, y⟩
    cases x with
    | false =>
      simpa using fullControlledFlip_gschKet0 ha hb Q.logX_mul_self assign (Q.basisKet y)
    | true =>
      have h1 := fullControlledFlip_gschKet1 ha hb Q.logX_mul_self assign (Q.basisKet y)
      cases y <;> simpa using h1
  rw [encodePair_apply, map_sum]
  simp_rw [map_smul, hket]
  rw [encodePair_apply]
  have hbij : Function.Bijective (fun p : Bool × Bool ↦ (p.1, p.2 ^^ p.1)) :=
    ⟨fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h ↦ by
        cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> simp at h ⊢,
      fun ⟨x, y⟩ ↦ ⟨(x, y ^^ x), by cases x <;> cases y <;> simp⟩⟩
  refine (Fintype.sum_bijective (fun p : Bool × Bool ↦ (p.1, p.2 ^^ p.1)) hbij _ _ fun p ↦ ?_)
  simp [unitaryEquiv_apply, Gate.cnotMatrix_mulVec]

/-- **Logical Controlled-`Z` from `GSCH_{a, b}` to Any Stabilizer Code (`main.tex:91`)**:
the `a`-round pieceable transversal circuit `fullControlledFlip` with `P = Q.logZ` implements
exact logical `CZ` (`czUnitary`) on `GSCH_{a, b} ⊗ Q`. -/
theorem fullControlledFlip_encodePair_logZ (ha : 0 < a) (hb : 0 < b) (Q : EncodedQubit ι)
    (assign : Q.logZ.support ↪ Fin b) (Ψ : EuclideanSpace ℂ (Bool × Bool)) :
    unitaryEquiv (fullControlledFlip (a := a) hb Q.logZ Q.logZ_mul_self assign)
        (encodePair (gschEncoded a b ha hb) Q Ψ) =
      encodePair (gschEncoded a b ha hb) Q (unitaryEquiv czUnitary Ψ) := by
  rw [encodePair_apply, map_sum, encodePair_apply]
  refine Finset.sum_congr rfl fun ⟨x, y⟩ _ ↦ ?_
  rw [map_smul, unitaryEquiv_apply, czUnitary_mulVec]
  cases x with
  | false =>
    simp [fullControlledFlip_gschKet0 ha hb Q.logZ_mul_self assign]
  | true =>
    cases y with
    | false =>
      simp [fullControlledFlip_gschKet1 ha hb Q.logZ_mul_self assign, Q.logZ_ket0]
    | true =>
      simp only [EncodedQubit.basisKet_true]
      rw [fullControlledFlip_gschKet1 ha hb Q.logZ_mul_self assign,
        Q.logZ_ket1, ← neg_one_smul ℂ Q.ket1, tensorState_smul_right, neg_one_smul, smul_neg]
      simp [neg_smul]

/-- **Basis-Changed Controlled-Flip on `GSC_{a, b}` (`main.tex:92`)**: on `GSC_{a, b} ⊗ Q`, the
exact same pieceable transversal circuit `fullControlledFlip` with `P = Q.logZ` implements
`(H_GSC ⊗ I) ∘ CZ ∘ (H_GSC ⊗ I) = CX_{Q → GSC}` (controlled by the arbitrary target code `Q`,
targeting the ancilla `GSC_{a, b}`). -/
theorem fullControlledFlip_gsc_logZ (ha : 0 < a) (hb : 0 < b) (Q : EncodedQubit ι)
    (assign : Q.logZ.support ↪ Fin b) (Ψ : EuclideanSpace ℂ (Bool × Bool)) :
    unitaryEquiv (fullControlledFlip (a := a) hb Q.logZ Q.logZ_mul_self assign)
        (encodePair (gscEncoded a b ha hb) Q Ψ) =
      encodePair (gscEncoded a b ha hb) Q (unitaryEquiv cnotTargetLeftUnitary Ψ) := by
  let H1 : Matrix.unitaryGroup (Bool × Bool) ℂ :=
    onFirst ⟨Gate.hadamardMatrix, Gate.hadamardMatrix_mem_unitaryGroup⟩
  have henc : ∀ Φ : EuclideanSpace ℂ (Bool × Bool),
      encodePair (gscEncoded a b ha hb) Q Φ =
        encodePair (gschEncoded a b ha hb) Q (unitaryEquiv H1 Φ) := by
    intro Φ
    have hbasis : ∀ x y : Bool,
        encodePair (gscEncoded a b ha hb) Q (ket (x, y)) =
          encodePair (gschEncoded a b ha hb) Q (unitaryEquiv H1 (ket (x, y))) := fun x y ↦ by
      rw [encodePair_ket, ← EncodedQubit.encode_ket, ← EncodedQubit.encode_ket,
        encode_gsc_eq_gsch_hadamard, ← encodePair_prodState]
      congr 1
      ext ⟨u, v⟩
      simp only [H1, prodState_apply, unitaryEquiv_apply, coe_onFirst,
        Matrix.kronecker_one_mulVec_apply]
      cases x <;> cases y <;> cases u <;> cases v <;> simp [Gate.hadamardMatrix_mulVec]
    rw [← sum_smul_ket Φ, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun ⟨x, y⟩ _ ↦ by rw [map_smul, map_smul, map_smul, hbasis x y]
  rw [henc Ψ, fullControlledFlip_encodePair_logZ ha hb Q assign, henc, ← unitaryEquiv_mul,
    ← unitaryEquiv_mul]
  have hH : Gate.hadamardMatrix * Gate.hadamardMatrix = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp Gate.hadamardMatrix_mem_unitaryGroup
    rwa [Gate.star_hadamardMatrix] at h
  have hHsq : H1 * H1 = 1 := by
    apply Subtype.ext
    simp only [H1, Submonoid.coe_mul, coe_onFirst, Submonoid.coe_one, ← Matrix.mul_kronecker_mul,
      mul_one, hH, Matrix.one_kronecker_one]
  apply congrArg (encodePair (gschEncoded a b ha hb) Q)
  apply congrArg (fun U ↦ unitaryEquiv U Ψ)
  calc czUnitary * H1 = 1 * (czUnitary * H1) := (one_mul _).symm
    _ = (H1 * H1) * (czUnitary * H1) := by rw [hHsq]
    _ = H1 * (H1 * czUnitary * H1) := by simp [mul_assoc]

end PrefixAndLogicalAction

end Papers.arxiv_2601_10964
