module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialiang Tang, Jialin Zhang, Xiaoming Sun,
   "SAQNN: Spectral Adaptive Quantum Neural Network as a Universal Approximator",
   arXiv:2602.09718, https://arxiv.org/abs/2602.09718. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09718.MultiCtrl
public import CslibFrontier.Foundations.Quantum.Measurement

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SAQNN State Preparation Block & Lemma `lemma:real` (`arXiv:2602.09718`)

This module formalizes the multiplexor-`R_y` state preparation block
`P(θ) = MR_y^{(m)} ⋯ MR_y^{(1)}` of Section 3 (`main.tex:582-638`), its `{1-qubit, CNOT}`
synthesis via Lemma 1, and Lemma `lemma:real` (`main.tex:923-925`), together with binary
bit-string indexing, circuit inversion, and the LCU amplitude constructor shared across Fourier,
Chebyshev, and compiled SAQNNs.

## Main definitions

* `natToBits`, `bitsToNat`, `prefixEmb`: binary encoding of control basis states and register
  prefix embeddings.
* `placedGateInv`, `circuitInv`: unitary inversion of circuits preserving `elementaryGateSet`.
* `StatePrepParams`, `statePrepLayer`, `statePrepGate`, `statePrepCircuit`: the `m`-qubit
  multiplexor-`R_y` state preparation unitary (`2^m - 1` parameters) and its `{1-qubit, CNOT}`
  synthesis.

## Main results

* `statePrepParamCount_eq`: `StatePrepParams m` has exactly `2 ^ m - 1` real parameters.
* `statePrep_elementary_synthesis`: `{1-qubit, CNOT}` synthesis of `P(θ)` with `≤ 2 ^ m` CNOTs
  and `≤ 2 ^ (m + 1)` elementary gates.
* `lemma_real_statePrep`: Lemma `lemma:real` (`main.tex:923-925`) — `P(θ)` prepares any `m`-qubit
  real-amplitude unit state (`m ≥ 1`).
* `exists_lcu_statePrep`: prepares real nonnegative LCU amplitudes with padding regulator
  `a_0² = 1 - (∑ w_r) / a` for any `a > 0` with `∑ w_r ≤ a` (`main.tex:989-998, 1038`).
-/

public section

namespace Papers.arxiv_2602_09718

open Cslib.Quantum
open Matrix Finset

/-! ### Bit-string / integer indexing and circuit inversion -/

/-- Binary encoding of a natural number `k` as an `m`-bit vector (LSB at index `0`). -/
def natToBits (m : ℕ) (k : ℕ) : Fin m → Bool :=
  fun i ↦ k.testBit i.val

/-- Integer value of an `m`-bit vector `b` (LSB at index `0`). -/
def bitsToNat {m : ℕ} (b : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, if b i then 2 ^ i.val else 0

/-- `natToBits m 0` is the all-`false` basis string. -/
@[simp] theorem natToBits_zero (m : ℕ) : natToBits m 0 = fun _ ↦ false := by
  funext i; simp [natToBits]

/-- `bitsToNat` of the all-`false` bit string is `0`. -/
@[simp] theorem bitsToNat_false (m : ℕ) : bitsToNat (fun _ : Fin m ↦ false) = 0 := by
  simp [bitsToNat]

/-- Every `m`-bit vector encodes a number strictly less than `2 ^ m`. -/
theorem bitsToNat_lt {m : ℕ} (b : Fin m → Bool) : bitsToNat b < 2 ^ m := by
  induction m with
  | zero => simp [bitsToNat]
  | succ m ih =>
    unfold bitsToNat
    rw [Fin.sum_univ_castSucc]
    have h1 : (∑ i : Fin m, if b i.castSucc then 2 ^ i.castSucc.val else 0) =
        bitsToNat (fun i : Fin m ↦ b i.castSucc) := rfl
    rw [h1]
    have hlt := ih (fun i : Fin m ↦ b i.castSucc)
    have h2 : (if b (Fin.last m) then 2 ^ (Fin.last m).val else 0) ≤ 2 ^ m := by
      split_ifs <;> simp
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

/-- `bitsToNat` is a left inverse to `natToBits` on `[0, 2 ^ m)`. -/
theorem bitsToNat_natToBits {m k : ℕ} (hk : k < 2 ^ m) :
    bitsToNat (natToBits m k) = k := by
  induction m generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; simp [bitsToNat]
  | succ m ih =>
    unfold bitsToNat
    rw [Fin.sum_univ_succ]
    have hhead : (if natToBits (m + 1) k 0 then 2 ^ (0 : Fin (m + 1)).val else 0) = k % 2 := by
      simp only [natToBits, Fin.val_zero, Nat.testBit_zero, pow_zero]
      have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · simp [h0]
      · simp [h1]
    have htail : (∑ i : Fin m, if natToBits (m + 1) k i.succ then 2 ^ i.succ.val else 0) =
        2 * bitsToNat (natToBits m (k / 2)) := by
      rw [bitsToNat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [natToBits, Fin.val_succ, Nat.testBit_succ, pow_succ]
      by_cases htb : (k / 2).testBit i.val = true
      · simp only [htb, ↓reduceIte]; ring
      · simp [htb]
    rw [hhead, htail, ih (by omega)]
    omega

/-- `bitsToNat b = 0` iff `b` is the all-`false` bit string. -/
theorem bitsToNat_eq_zero_iff {m : ℕ} (b : Fin m → Bool) :
    bitsToNat b = 0 ↔ b = fun _ ↦ false := by
  constructor
  · intro h
    funext i
    unfold bitsToNat at h
    have hi := Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ i)
    cases hbi : b i
    · rfl
    · simp only [hbi, ↓reduceIte] at hi
      exact absurd hi (by positivity)
  · intro h; rw [h, bitsToNat_false]

/-- `natToBits` is a left inverse to `bitsToNat`. -/
theorem natToBits_bitsToNat {m : ℕ} (b : Fin m → Bool) :
    natToBits m (bitsToNat b) = b := by
  induction m with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    have hsplit : bitsToNat b =
        (if b 0 then 1 else 0) + 2 * bitsToNat (fun i : Fin m ↦ b i.succ) := by
      unfold bitsToNat
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hbi : b i.succ = true
      · simp only [hbi, ↓reduceIte]; ring
      · simp [hbi]
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [natToBits, Fin.val_zero, Nat.testBit_zero, hsplit]
      cases b 0 <;> simp
    · simp only [natToBits, Fin.val_succ, Nat.testBit_succ, hsplit]
      have hdiv : ((if b 0 then 1 else 0) + 2 * bitsToNat (fun k : Fin m ↦ b k.succ)) / 2 =
          bitsToNat (fun k : Fin m ↦ b k.succ) := by
        cases b 0
        · simp
        · simp; omega
      rw [hdiv]
      exact congrFun (ih (fun k : Fin m ↦ b k.succ)) j

/-- `natToBits m` is injective on `[0, 2 ^ m)`. -/
theorem natToBits_injective {m a b : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m)
    (h : natToBits m a = natToBits m b) : a = b := by
  have := congrArg bitsToNat h
  rwa [bitsToNat_natToBits ha, bitsToNat_natToBits hb] at this

/-- Embedding the first `k` qubits into an `m`-qubit register (`k ≤ m`). -/
def prefixEmb (m k : ℕ) (hk : k ≤ m) : Fin k ↪ Fin m :=
  ⟨fun i ↦ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩,
   fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)⟩

/-- Value of `prefixEmb` on an index. -/
@[simp] theorem prefixEmb_apply (m k : ℕ) (hk : k ≤ m) (i : Fin k) :
    (prefixEmb m k hk i).val = i.val := by
  rfl

/-- Inverse of a single placed gate (replacing the gate by its unitary inverse). -/
noncomputable def placedGateInv {q : ℕ} (g : PlacedGate q) : PlacedGate q :=
  ⟨g.arity, g.gate⁻¹, g.wires⟩

/-- Inverse (adjoint) of a quantum circuit: invert each gate and reverse execution order. -/
noncomputable def circuitInv {q : ℕ} (C : Circuit q) : Circuit q :=
  (C.map placedGateInv).reverse

/-- Length is preserved by `circuitInv`. -/
@[simp] theorem length_circuitInv {q : ℕ} (C : Circuit q) :
    (circuitInv C).length = C.length := by
  simp [circuitInv]

/-- `circuitInv` preserves membership in `elementaryGateSet`. -/
theorem circuitInv_isOver {q : ℕ} {C : Circuit q} (hC : C.IsOver elementaryGateSet) :
    (circuitInv C).IsOver elementaryGateSet := by
  intro g hg
  simp only [circuitInv, List.mem_reverse, List.mem_map] at hg
  rcases hg with ⟨g₀, hg₀, rfl⟩
  exact mem_elementaryGateSet_inv (hC g₀ hg₀)

/-- The matrix of `circuitInv C` is the unitary inverse `C.matrix⁻¹`. -/
theorem circuitInv_matrix {q : ℕ} (C : Circuit q) :
    (circuitInv C).matrix = C.matrix⁻¹ := by
  induction C with
  | nil => simp [circuitInv]
  | cons g rest ih =>
    simp only [circuitInv, List.map_cons, List.reverse_cons, Circuit.matrix_append,
      Circuit.matrix_cons, Circuit.matrix_nil, one_mul, _root_.mul_inv_rev]
    rw [← circuitInv, ih]
    congr 1
    exact map_inv (place g.wires) g.gate

/-- Matrix entry `(P⁻¹ * V * P)_{x₀, x₀}` equals the inner product `⟨P |x₀⟩, V (P |x₀)⟩`. -/
theorem conj_matrix_diag_eq_inner {q : ℕ} (P V : Gate q) (x₀ : Fin q → Bool) :
    (P⁻¹ * V * P).1 x₀ x₀ =
      inner ℂ (unitaryEquiv P (ket x₀)) (unitaryEquiv V (unitaryEquiv P (ket x₀))) := by
  have h0 : (P⁻¹ * V * P).1 x₀ x₀ =
      inner ℂ (ket x₀) (unitaryEquiv (P⁻¹ * V * P) (ket x₀)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single x₀]
    · simp [ket_apply, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    · intro b _ hb; simp [ket_apply, hb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [h0, ← (unitaryEquiv P).inner_map_map]
  congr 1
  rw [← unitaryEquiv_mul, ← unitaryEquiv_mul]
  congr 1
  simp [mul_assoc]

/-! ### State preparation block `P(θ)` and Lemma `lemma:real` (`main.tex:582-638, 923-925`) -/

/-- Trainable parameters of the `m`-qubit SAQNN state preparation block:
the `i`-th multiplexor-`R_y` gate has `2 ^ i` angles (`main.tex:627-635`). -/
abbrev StatePrepParams (m : ℕ) := ∀ i : Fin m, (Fin i.val → Bool) → ℝ

/-- Total number of real parameters in `StatePrepParams m` is `2 ^ m - 1` (`main.tex:627`). -/
theorem statePrepParamCount_eq (m : ℕ) :
    (∑ i : Fin m, Fintype.card (Fin i.val → Bool)) = 2 ^ m - 1 := by
  have h1 : (∑ i : Fin m, Fintype.card (Fin i.val → Bool)) = ∑ i : Fin m, 2 ^ i.val := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [h1]; clear h1
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

/-- The `i`-th multiplexor-`R_y` layer `MR_y^{(i+1)}` placed on qubits `0 .. i`. -/
noncomputable def statePrepLayer {m : ℕ} (θ : StatePrepParams m) (i : Fin m) : Gate m :=
  place (prefixEmb m (i.val + 1) i.isLt) (muxRotY (θ i))

/-- Prefix product `MR_y^{(k)} ⋯ MR_y^{(1)}` of the first `k` state preparation layers. -/
noncomputable def statePrepGateAux (m : ℕ) : (k : ℕ) → k ≤ m → StatePrepParams m → Gate m
  | 0, _, _ => 1
  | k + 1, hk, θ =>
    statePrepLayer θ ⟨k, hk⟩ * statePrepGateAux m k (Nat.le_of_succ_le hk) θ

/-- Full `m`-qubit SAQNN state preparation unitary `P(θ) = MR_y^{(m)} ⋯ MR_y^{(1)}`
(`main.tex:588-636`). -/
noncomputable def statePrepGate {m : ℕ} (θ : StatePrepParams m) : Gate m :=
  statePrepGateAux m m le_rfl θ

/-- `{1-qubit, CNOT}` elementary circuit synthesis of `P(θ)` via Lemma 1 (`main.tex:484-519`). -/
noncomputable def statePrepCircuitAux (m : ℕ) :
    (k : ℕ) → k ≤ m → StatePrepParams m → Circuit m
  | 0, _, _ => []
  | k + 1, hk, θ =>
    statePrepCircuitAux m k (Nat.le_of_succ_le hk) θ ++
      reindexCircuit (prefixEmb m (k + 1) hk)
        (Classical.choose (lemma1_muxRot_synthesis .y k (θ ⟨k, hk⟩)))

/-- Complete `{1-qubit, CNOT}` synthesis of `statePrepGate θ`. -/
noncomputable def statePrepCircuit {m : ℕ} (θ : StatePrepParams m) : Circuit m :=
  statePrepCircuitAux m m le_rfl θ

/-- **Elementary synthesis of `P(θ)`** (`main.tex:484-519, 627-636`):
`statePrepCircuit θ` implements `statePrepGate θ` over `{1-qubit, CNOT}` with at most `2 ^ m`
CNOT gates and at most `2 ^ (m + 1)` elementary gates. -/
theorem statePrep_elementary_synthesis {m : ℕ} (θ : StatePrepParams m) :
    (statePrepCircuit θ).IsOver elementaryGateSet ∧
    (statePrepCircuit θ).matrix = statePrepGate θ ∧
    cnotCount (statePrepCircuit θ) ≤ 2 ^ m ∧
    (statePrepCircuit θ).length ≤ 2 ^ (m + 1) := by
  have haux : ∀ (k : ℕ) (hk : k ≤ m),
      (statePrepCircuitAux m k hk θ).IsOver elementaryGateSet ∧
      (statePrepCircuitAux m k hk θ).matrix = statePrepGateAux m k hk θ ∧
      cnotCount (statePrepCircuitAux m k hk θ) ≤ 2 ^ k - 1 ∧
      (statePrepCircuitAux m k hk θ).length ≤ 2 ^ (k + 1) - 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ hg ↦ by simp [statePrepCircuitAux] at hg, by rfl, by simp [statePrepCircuitAux],
        by simp [statePrepCircuitAux]⟩
    | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with ⟨hover, hmat, hcnot, hlen⟩
      have hspec := Classical.choose_spec (lemma1_muxRot_synthesis .y k (θ ⟨k, hk⟩))
      rcases hspec with ⟨hco, hcm, hcc, hcl⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact isOver_append hover (isOver_reindexCircuit _ hco)
      · simp only [statePrepCircuitAux, statePrepGateAux, statePrepLayer, Circuit.matrix_append,
          matrix_reindexCircuit, hmat, hcm]
      · simp only [statePrepCircuitAux, cnotCount_append, cnotCount_reindexCircuit]
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
      · simp only [statePrepCircuitAux, List.length_append, length_reindexCircuit]
        have hpos : 2 ≤ 2 ^ (k + 1) := by
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
          have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega
        have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
        omega
  rcases haux m le_rfl with ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, le_trans h3 (Nat.sub_le _ _), le_trans h4 (Nat.sub_le _ _)⟩

private def snocBool {m : ℕ} (p : Fin m → Bool) (b : Bool) : Fin (m + 1) → Bool :=
  Fin.snoc (α := fun _ ↦ Bool) p b

private lemma snocBool_castSucc {m : ℕ} (p : Fin m → Bool) (b : Bool) (i : Fin m) :
    snocBool p b i.castSucc = p i :=
  Fin.snoc_castSucc (α := fun _ ↦ Bool) b p i

private lemma snocBool_last {m : ℕ} (p : Fin m → Bool) (b : Bool) :
    snocBool p b (Fin.last m) = b :=
  Fin.snoc_last (α := fun _ ↦ Bool) b p

private lemma place_prefix_statePrepGateAux {m : ℕ} (k : ℕ) (hk : k ≤ m)
    (θ : StatePrepParams (m + 1)) :
    place (prefixEmb (m + 1) m (Nat.le_succ m))
        (statePrepGateAux m k hk (fun i ↦ θ i.castSucc)) =
      statePrepGateAux (m + 1) k (Nat.le_trans hk (Nat.le_succ m)) θ := by
  induction k with
  | zero => simp [statePrepGateAux]
  | succ k ih =>
    simp only [statePrepGateAux, map_mul, ih (Nat.le_of_succ_le hk)]
    congr 1
    simp only [statePrepLayer]
    rw [place_trans]
    congr 1

private lemma statePrepGate_succ {m : ℕ} (θ : StatePrepParams (m + 1)) :
    statePrepGate θ =
      muxRotY (fun c : Fin m → Bool ↦ θ (Fin.last m) c) *
        place (prefixEmb (m + 1) m (Nat.le_succ m))
          (statePrepGate (fun i : Fin m ↦ θ i.castSucc)) := by
  unfold statePrepGate
  simp only [statePrepGateAux]
  rw [place_prefix_statePrepGateAux m le_rfl θ]
  congr 1
  unfold statePrepLayer
  have hid : prefixEmb (m + 1) (m + 1) le_rfl = Function.Embedding.refl (Fin (m + 1)) := by
    ext i; rfl
  change place (prefixEmb (m + 1) (m + 1) le_rfl)
      (muxRotY (fun c : Fin m → Bool ↦ θ (Fin.last m) c)) = _
  rw [hid, place_refl]

private lemma place_prefix_eval_ket {m : ℕ} (U : Gate m) (p : Fin m → Bool) (b : Bool) :
    unitaryEquiv (place (prefixEmb (m + 1) m (Nat.le_succ m)) U) (ket (snocBool p b)) =
      ∑ q : Fin m → Bool, (U.1 q p) • ket (snocBool q b) := by
  ext y
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single (snocBool p b)]
  · rw [ket_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one, place_apply]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
    have hcond : (∀ j : Fin (m + 1),
        (¬∃ i : Fin m, prefixEmb (m + 1) m (Nat.le_succ m) i = j) →
        y j = snocBool p b j) ↔ y (Fin.last m) = b := by
      constructor
      · intro h
        have hlast := h (Fin.last m) (by
          rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp [prefixEmb_apply] at this; omega)
        simpa [snocBool_last] using hlast
      · intro h j
        refine Fin.lastCases (fun _ ↦ ?_) (fun i hj ↦ ?_) j
        · simpa [snocBool_last] using h
        · exfalso
          exact hj ⟨i, Fin.ext (show (prefixEmb (m + 1) m _ i).val = i.castSucc.val by rfl)⟩
    let qy : Fin m → Bool := fun i ↦ y i.castSucc
    have hcomp_y : y ∘ prefixEmb (m + 1) m (Nat.le_succ m) = qy := by
      funext i; exact congrArg y (Fin.ext rfl)
    have hcomp_p : snocBool p b ∘ prefixEmb (m + 1) m (Nat.le_succ m) = p := by
      funext i
      change snocBool p b (Fin.castSucc i) = p i
      exact snocBool_castSucc p b i
    by_cases hlast : y (Fin.last m) = b
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hcond.mpr hlast)), hcomp_y, hcomp_p,
        Finset.sum_eq_single qy]
      · have hy : y = snocBool qy b := by
          funext j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simpa [snocBool_last] using hlast
          · simp [qy, snocBool_castSucc]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hy), mul_one]
      · intro q _ hq
        have hne : y ≠ snocBool q b := by
          intro heq; apply hq; funext i
          have := congrFun heq i.castSucc
          simpa [qy, snocBool_castSucc] using this.symm
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hcond.mp hlast))]
      symm
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hne : y ≠ snocBool q b := by
        intro heq; apply hlast
        have := congrFun heq (Fin.last m)
        simpa [snocBool_last] using this
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]
  · intro z _ hz; simp [ket_apply, hz]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma muxRotY_eval_ket_snoc_false {m : ℕ} (α : (Fin m → Bool) → ℝ) (p : Fin m → Bool) :
    unitaryEquiv (muxRotY α) (ket (snocBool p false)) =
      (Real.cos (α p / 2) : ℂ) • ket (snocBool p false) +
      (Real.sin (α p / 2) : ℂ) • ket (snocBool p true) := by
  have h1 := unitaryEquiv_rotY_ket_false (α p)
  have hcos : (rotY (α p)).1 (fun _ ↦ false) (fun _ ↦ false) = (Real.cos (α p / 2) : ℂ) := by
    have := congrArg (fun v : Qubits 1 ↦ v.ofLp (fun _ ↦ false)) h1
    simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul] at this
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ false)] at this
    · have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := by
        intro h; exact Bool.false_ne_true (congrFun h 0)
      simpa [hne] using this
    · intro b _ hb; simp [hb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hsin : (rotY (α p)).1 (fun _ ↦ true) (fun _ ↦ false) = (Real.sin (α p / 2) : ℂ) := by
    have := congrArg (fun v : Qubits 1 ↦ v.ofLp (fun _ ↦ true)) h1
    simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul] at this
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ false)] at this
    · have hne : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) := by
        intro h; exact Bool.false_ne_true (congrFun h 0).symm
      simpa [hne] using this
    · intro b _ hb; simp [hb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  ext y
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single (snocBool p false)]
  · rw [ket_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one, muxRot_apply,
      PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      ket_apply, ket_apply]
    have hpx : (splitAddEquiv m 1 (snocBool p false)).1 = p := by
      funext i; simp only [splitAddEquiv_apply_fst]; exact snocBool_castSucc p false i
    have hbx : (splitAddEquiv m 1 (snocBool p false)).2 = fun _ ↦ false := by
      funext a; fin_cases a; simp only [splitAddEquiv_apply_snd]; exact snocBool_last p false
    have hby : (splitAddEquiv m 1 y).2 = fun _ ↦ y (Fin.last m) := by
      funext a; fin_cases a; simp only [splitAddEquiv_apply_snd]; rfl
    rw [hpx, hbx, hby]
    by_cases htop : (splitAddEquiv m 1 y).1 = p
    · rw [ite_eq_left_of_eq_true _ _ (eq_true htop)]
      have hneq : snocBool p false ≠ snocBool p true := by
        intro h; have := congrFun h (Fin.last m); simp [snocBool_last] at this
      have hy_eq : y = snocBool p (y (Fin.last m)) := by
        funext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [snocBool_last]
        · have hi := congrFun htop i
          simp only [splitAddEquiv_apply_fst] at hi
          rw [snocBool_castSucc]
          exact hi
      cases hyl : y (Fin.last m)
      · have hyf : y = snocBool p false := by rw [hy_eq, hyl]
        have hnt : y ≠ snocBool p true := by rw [hyf]; exact hneq
        rw [ite_eq_left_of_eq_true _ _ (eq_true hyf), ite_eq_right_of_eq_false _ _ (eq_false hnt)]
        simpa [rotGate_y] using hcos
      · have hyt : y = snocBool p true := by rw [hy_eq, hyl]
        have hnf : y ≠ snocBool p false := by rw [hyt]; exact hneq.symm
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnf), ite_eq_left_of_eq_true _ _ (eq_true hyt)]
        simpa [rotGate_y] using hsin
    · rw [ite_eq_right_of_eq_false _ _ (eq_false htop)]
      have hnf : y ≠ snocBool p false := by
        intro h; apply htop; rw [h]; exact hpx
      have hnt : y ≠ snocBool p true := by
        intro h; apply htop; rw [h]
        funext i; simp only [splitAddEquiv_apply_fst]; exact snocBool_castSucc p true i
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnf), ite_eq_right_of_eq_false _ _ (eq_false hnt)]
      simp
  · intro z _ hz; simp [ket_apply, hz]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma exists_angle_pair (u v : ℝ) :
    ∃ α : ℝ,
      Real.sqrt (u ^ 2 + v ^ 2) * Real.cos (α / 2) = u ∧
      Real.sqrt (u ^ 2 + v ^ 2) * Real.sin (α / 2) = v := by
  by_cases h0 : u ^ 2 + v ^ 2 = 0
  · have hu : u = 0 := by nlinarith
    have hv : v = 0 := by nlinarith
    refine ⟨0, ?_, ?_⟩ <;> simp [hu, hv]
  · let z : ℂ := ⟨u, v⟩
    have hnorm : ‖z‖ = Real.sqrt (u ^ 2 + v ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      congr 1; ring
    have hz : z ≠ 0 := by
      intro h; apply h0
      have : ‖z‖ ^ 2 = 0 := by simp [h]
      rw [hnorm, Real.sq_sqrt (by positivity)] at this
      exact this
    refine ⟨2 * Complex.arg z, ?_, ?_⟩
    · rw [mul_div_cancel_left₀ _ (by norm_num), ← hnorm]
      have hcos := Complex.cos_arg hz
      have hne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      rw [hcos, mul_div_cancel₀ _ hne]
    · rw [mul_div_cancel_left₀ _ (by norm_num), ← hnorm]
      have hsin := Complex.sin_arg z
      have hne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      rw [hsin, mul_div_cancel₀ _ hne]

private lemma sum_fin_succ_bool {m : ℕ} {α : Type*} [AddCommMonoid α]
    (f : (Fin (m + 1) → Bool) → α) :
    (∑ x : Fin (m + 1) → Bool, f x) =
      ∑ p : Fin m → Bool, (f (snocBool p false) + f (snocBool p true)) := by
  let e : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool :=
    { toFun := fun x ↦ (fun i ↦ x i.castSucc, x (Fin.last m))
      invFun := fun pb ↦ snocBool pb.1 pb.2
      left_inv := fun x ↦ funext fun j ↦ Fin.lastCases (by simp [snocBool_last])
        (fun i ↦ by simp [snocBool_castSucc]) j
      right_inv := fun ⟨p, b⟩ ↦ by
        ext i
        · exact snocBool_castSucc p b i
        · exact snocBool_last p b }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [e, Equiv.coe_fn_symm_mk, Fintype.sum_bool, add_comm]

/-- **Lemma `lemma:real`** (`main.tex:923-925`):
For every `m ≥ 1` and every real unit amplitude vector `a : (Fin m → Bool) → ℝ` with
`∑ x, (a x)^2 = 1`, there exist state-preparation angles `θ : StatePrepParams m` such that
`P(θ) |0⟩^m = ∑ x, a_x |x⟩`. -/
theorem lemma_real_statePrep {m : ℕ} (hm : 1 ≤ m) (a : (Fin m → Bool) → ℝ)
    (ha : ∑ x : Fin m → Bool, (a x) ^ 2 = 1) :
    ∃ θ : StatePrepParams m,
      unitaryEquiv (statePrepGate θ) (ket (fun _ ↦ false)) =
        ∑ x : Fin m → Bool, (a x : ℂ) • ket x := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  clear hm
  induction k with
  | zero =>
    let u := a (fun _ ↦ false)
    let v := a (fun _ ↦ true)
    have huv : u ^ 2 + v ^ 2 = 1 := by
      have hsum := sum_fin_succ_bool (fun x : Fin 1 → Bool ↦ (a x) ^ 2)
      rw [hsum] at ha
      have hsnoc0 : snocBool (Fin.elim0 : Fin 0 → Bool) false = fun _ ↦ false :=
        funext fun i ↦ by fin_cases i; exact snocBool_last _ _
      have hsnoc1 : snocBool (Fin.elim0 : Fin 0 → Bool) true = fun _ ↦ true :=
        funext fun i ↦ by fin_cases i; exact snocBool_last _ _
      have hcard : (∑ p : Fin 0 → Bool,
          (a (snocBool p false) ^ 2 + a (snocBool p true) ^ 2)) = u ^ 2 + v ^ 2 := by
        rw [Finset.sum_eq_single Fin.elim0]
        · rw [hsnoc0, hsnoc1]
        · intro b _ hb; exact absurd (Subsingleton.elim b Fin.elim0) hb
        · intro hm; exact absurd (Finset.mem_univ _) hm
      linarith
    rcases exists_angle_pair u v with ⟨α, hcos, hsin⟩
    rw [huv, Real.sqrt_one, one_mul] at hcos hsin
    refine ⟨fun _ _ ↦ α, ?_⟩
    have hgate : statePrepGate (fun _ _ ↦ α : StatePrepParams 1) = rotY α := by
      rw [statePrepGate_succ]
      have h0 : statePrepGate (fun i : Fin 0 ↦ (fun _ _ ↦ α : StatePrepParams 1) i.castSucc) =
          1 := rfl
      rw [h0, map_one, mul_one]
      apply Subtype.ext; ext y x
      rw [muxRot_apply]
      have hsub : (splitAddEquiv 0 1 y).1 = (splitAddEquiv 0 1 x).1 := Subsingleton.elim _ _
      rw [ite_eq_left_of_eq_true _ _ (eq_true hsub)]
      have hy : (splitAddEquiv 0 1 y).2 = y :=
        funext fun i ↦ by rw [splitAddEquiv_apply_snd]; exact congrArg y (Fin.ext (by simp))
      have hx : (splitAddEquiv 0 1 x).2 = x :=
        funext fun i ↦ by rw [splitAddEquiv_apply_snd]; exact congrArg x (Fin.ext (by simp))
      rw [hy, hx, rotGate_y]
    rw [hgate, unitaryEquiv_rotY_ket_false, hcos, hsin, sum_fin_succ_bool]
    rw [Finset.sum_eq_single Fin.elim0]
    · have hsnoc0 : snocBool (Fin.elim0 : Fin 0 → Bool) false = fun _ ↦ false :=
        funext fun i ↦ by fin_cases i; exact snocBool_last _ _
      have hsnoc1 : snocBool (Fin.elim0 : Fin 0 → Bool) true = fun _ ↦ true :=
        funext fun i ↦ by fin_cases i; exact snocBool_last _ _
      rw [hsnoc0, hsnoc1]
    · intro b _ hb; exact absurd (Subsingleton.elim b Fin.elim0) hb
    · intro hm; exact absurd (Finset.mem_univ _) hm
  | succ k ih =>
    let r : (Fin (k + 1) → Bool) → ℝ :=
      fun p ↦ Real.sqrt ((a (snocBool p false)) ^ 2 + (a (snocBool p true)) ^ 2)
    have hr_sum : ∑ p : Fin (k + 1) → Bool, (r p) ^ 2 = 1 := by
      have h1 : ∀ p : Fin (k + 1) → Bool,
          (r p) ^ 2 = (a (snocBool p false)) ^ 2 + (a (snocBool p true)) ^ 2 :=
        fun p ↦ Real.sq_sqrt (by positivity)
      simp_rw [h1]
      rw [← sum_fin_succ_bool (fun x ↦ (a x) ^ 2)]
      exact ha
    rcases ih r hr_sum with ⟨θ₀, hθ₀⟩
    have hα_ex : ∀ p : Fin (k + 1) → Bool, ∃ α : ℝ,
        r p * Real.cos (α / 2) = a (snocBool p false) ∧
        r p * Real.sin (α / 2) = a (snocBool p true) :=
      fun p ↦ exists_angle_pair (a (snocBool p false)) (a (snocBool p true))
    choose α hα_cos hα_sin using hα_ex
    let θ : StatePrepParams (k + 2) := fun i ↦
      if hi : i.val < k + 1 then θ₀ ⟨i.val, hi⟩
      else fun c ↦ α (c ∘ (Fin.cast (by omega)))
    have hθ_init : (fun i : Fin (k + 1) ↦ θ i.castSucc) = θ₀ := by
      funext i c
      dsimp only [θ]
      have hi : i.castSucc.val < k + 1 := i.isLt
      rw [dite_eq_left_of_eq_true (eq_true hi)]
      rfl
    have hθ_last : (fun c : Fin (k + 1) → Bool ↦ θ (Fin.last (k + 1)) c) = α := by
      funext c
      simp only [θ, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
      congr 1
    refine ⟨θ, ?_⟩
    rw [statePrepGate_succ, hθ_init, hθ_last, unitaryEquiv_mul]
    have h0snoc : (fun _ : Fin (k + 2) ↦ false) = snocBool (fun _ : Fin (k + 1) ↦ false) false :=
      funext fun j ↦ Fin.lastCases (by simp [snocBool_last]) (fun i ↦ by simp [snocBool_castSucc]) j
    rw [h0snoc, place_prefix_eval_ket]
    have hcoeff : ∀ q : Fin (k + 1) → Bool,
        (statePrepGate θ₀).1 q (fun _ ↦ false) = (r q : ℂ) := by
      intro q
      have hq := congrArg (fun v : Qubits (k + 1) ↦ v.ofLp q) hθ₀
      simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply, WithLp.ofLp_sum,
        Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at hq
      rw [Finset.sum_eq_single (fun _ : Fin (k + 1) ↦ false)] at hq
      · rw [Finset.sum_eq_single q] at hq
        · simpa using hq
        · intro b _ hb; simp [hb.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro b _ hb; simp [hb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hcoeff]
    rw [map_sum]
    conv_rhs => rw [sum_fin_succ_bool]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [LinearIsometryEquiv.map_smul, muxRotY_eval_ket_snoc_false, smul_add, smul_smul, smul_smul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, hα_cos p, hα_sin p]

/-- Construct state-preparation parameters `θ` and real amplitudes `amp` satisfying
`amp (r + 1)² = w r / a` for `0 ≤ r < n`, `amp 0² = 1 - (∑ w r) / a`, and `amp b = 0` for
`bitsToNat b > n`, for any nonnegative weights `w : Fin n → ℝ` with `∑ w r ≤ a` and `a > 0`
(`main.tex:989-998, 1038`). -/
theorem exists_lcu_statePrep {m n : ℕ} (hm : 1 ≤ m) (hn : n < 2 ^ m)
    (w : Fin n → ℝ) (hw : ∀ r, 0 ≤ w r) {a : ℝ} (ha_pos : 0 < a)
    (ha_ge : ∑ r : Fin n, w r ≤ a) :
    ∃ (θ : StatePrepParams m) (amp : (Fin m → Bool) → ℝ),
      unitaryEquiv (statePrepGate θ) (ket (fun _ ↦ false)) =
        ∑ b : Fin m → Bool, (amp b : ℂ) • ket b ∧
      (∀ r : Fin n, (amp (natToBits m (r.val + 1))) ^ 2 = w r / a) ∧
      (∀ b : Fin m → Bool, n < bitsToNat b → amp b = 0) := by
  let S_n : ℝ := ∑ r : Fin n, w r
  let amp : (Fin m → Bool) → ℝ := fun b ↦
    if h0 : bitsToNat b = 0 then Real.sqrt (1 - S_n / a)
    else if hle : bitsToNat b ≤ n then
      Real.sqrt (w ⟨bitsToNat b - 1, by omega⟩ / a)
    else 0
  have hS_div : S_n / a ≤ 1 := (div_le_one ha_pos).mpr ha_ge
  have hamp_sq : ∑ b : Fin m → Bool, (amp b) ^ 2 = 1 := by
    let b0 : Fin m → Bool := fun _ ↦ false
    let S_mid : Finset (Fin m → Bool) :=
      Finset.univ.filter (fun b ↦ 1 ≤ bitsToNat b ∧ bitsToNat b ≤ n)
    have hdisj : b0 ∉ S_mid := by simp [S_mid, b0]
    have hsub : (∑ b : Fin m → Bool, (amp b) ^ 2) =
        (amp b0) ^ 2 + ∑ b ∈ S_mid, (amp b) ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ (insert b0 S_mid)),
        Finset.sum_insert hdisj]
      intro b _ hb
      simp only [Finset.mem_insert, S_mid, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or] at hb
      have hne0 : bitsToNat b ≠ 0 := fun h ↦ hb.1 ((bitsToNat_eq_zero_iff b).mp h)
      have hgt : ¬bitsToNat b ≤ n := by omega
      simp [amp, hne0, hgt]
    rw [hsub]
    have h0 : (amp b0) ^ 2 = 1 - S_n / a := by
      simp only [amp, b0, bitsToNat_false, ↓reduceDIte]
      exact Real.sq_sqrt (by linarith)
    have hmid : (∑ b ∈ S_mid, (amp b) ^ 2) = S_n / a := by
      rw [Finset.sum_div]
      refine Finset.sum_bij (fun b _ ↦ ⟨bitsToNat b - 1, by
          simp only [S_mid, Finset.mem_filter] at *; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro b₁ hb₁ b₂ hb₂ heq
        simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
        have hv : bitsToNat b₁ = bitsToNat b₂ := by
          have := congrArg Fin.val heq; dsimp at this; omega
        have := congrArg (natToBits m) hv
        rwa [natToBits_bitsToNat, natToBits_bitsToNat] at this
      · intro r _
        refine ⟨natToBits m (r.val + 1), ?_, ?_⟩
        · simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [bitsToNat_natToBits (by omega)]; omega
        · ext; dsimp; rw [bitsToNat_natToBits (by omega)]; omega
      · intro b hb
        simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have hne0 : bitsToNat b ≠ 0 := by omega
        simp only [amp, hne0, ↓reduceDIte, hb.2]
        exact Real.sq_sqrt (div_nonneg (hw _) ha_pos.le)
    rw [h0, hmid]; ring
  rcases lemma_real_statePrep hm amp hamp_sq with ⟨θ, hθ⟩
  refine ⟨θ, amp, hθ, ?_, ?_⟩
  · intro r
    have hbit : bitsToNat (natToBits m (r.val + 1)) = r.val + 1 := bitsToNat_natToBits (by omega)
    have hne0 : bitsToNat (natToBits m (r.val + 1)) ≠ 0 := by omega
    have hle : bitsToNat (natToBits m (r.val + 1)) ≤ n := by omega
    simp only [amp, hne0, ↓reduceDIte, hle]
    have hidx : (⟨bitsToNat (natToBits m (r.val + 1)) - 1, by omega⟩ : Fin n) = r := by
      ext; dsimp; omega
    rw [hidx]
    exact Real.sq_sqrt (div_nonneg (hw r) ha_pos.le)
  · intro b hb
    have hne0 : bitsToNat b ≠ 0 := by omega
    have hnotle : ¬bitsToNat b ≤ n := by omega
    simp [amp, hne0, hnotle]

end Papers.arxiv_2602_09718
