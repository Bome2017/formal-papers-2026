module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengyuan Yang, Charles Yuan, "The
   Time-Space Complexity of Checking Multiple Assertions in Quantum Programs", arXiv:2607.11665,
   https://arxiv.org/abs/2607.11665. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11665.SharedTransfer

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semantic Stability Dichotomy (Appendix B)

This module formalizes Appendix B (`app:robust-proof`, `main.tex:730-843`) of `arXiv:2607.11665`:
- Lemma `thm:prefix-invariance-firstfail` (`prefix_invariance_firstFail`): under the gap promise
  with `i* = FirstFail_η(Q)`, the reduced program state before every assertion `k ≤ i*` under any
  instrumentation equals the bare-execution state `|φ_k⟩⟨φ_k|`.
- Theorem `thm:stable` (`semantic_stability_existFail_firstFail`): strategy-independent semantics
  of `ExistFail_η` and `FirstFail_η`.
- Example `exp:instability` (`instabilityQ0`, `instabilityQ1`, `instabilityQ2`) and Theorem
  `thm:instable` (`semantic_instability_listAll`): semantic instability of `ListAll_η`.
-/

public section

namespace Papers.arxiv_2607_11665

open Matrix Finset Cslib.Quantum
open scoped Kronecker

/-! ### Reduced program state and prefix invariance (Lemma `thm:prefix-invariance-firstfail`) -/

/-- The reduced density matrix on the program register `Tr_anc(|Ψ⟩⟨Ψ|)`. -/
noncomputable def reducedProgState {q m : ℕ}
    (Ψ : EuclideanSpace ℂ ((Fin q → Bool) × (Fin m → Bool))) :
    Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
  partialTraceRight (pureState Ψ)

theorem pureState_prodState {ι κ : Type*} (φ : EuclideanSpace ℂ ι) (ξ : EuclideanSpace ℂ κ) :
    pureState (prodState φ ξ) = pureState φ ⊗ₖ pureState ξ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [pureState_apply, prodState_apply, Matrix.kroneckerMap_apply, star_mul']
  ring

theorem reducedProgState_prodState {q m : ℕ}
    (φ : EuclideanSpace ℂ (Fin q → Bool)) {ξ : EuclideanSpace ℂ (Fin m → Bool)} (hξ : ‖ξ‖ = 1) :
    reducedProgState (prodState φ ξ) = pureState φ := by
  rw [reducedProgState, pureState_prodState, partialTraceRight_kronecker]
  have htr : (pureState ξ).trace = 1 := (isDensityMatrix_pureState hξ).trace_eq_one
  rw [htr, one_smul]

/-- Applying a block to `|φ⟩ ⊗ |ξ⟩` when `P |φ⟩ = |φ⟩` preserves `|φ⟩` and transforms `|ξ⟩`
by a unit vector (proof of Lemma `thm:prefix-invariance-firstfail`, `main.tex:747`). -/
theorem applyBlock_prodState_pass {q m : ℕ}
    {P : Matrix (Fin q → Bool) (Fin q → Bool) ℂ}
    {φ : EuclideanSpace ℂ (Fin q → Bool)}
    (hpass : Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ) P φ = φ)
    (ops : List (BlockOp m)) {ξ : EuclideanSpace ℂ (Fin m → Bool)} (hξ : ‖ξ‖ = 1) :
    ∃ ξ' : EuclideanSpace ℂ (Fin m → Bool),
      ‖ξ'‖ = 1 ∧ applyBlock P ops (prodState φ ξ) = prodState φ ξ' := by
  refine ⟨Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
      (inducedAncillaBlock m ops false).1 ξ, ?_, ?_⟩
  · rw [norm_toEuclideanCLM_unitary (inducedAncillaBlock m ops false).2, hξ]
  · exact applyBlock_prodState_deterministic
      ⟨fun _ => hpass, fun h => Bool.noConfusion h⟩ ops ξ

/-- Inductive product-state invariant: if every assertion before step `k` has `failProb = 0`,
then `execStep I Q k` factorizes as `|φ_k⟩ ⊗ |ξ⟩` for a unit ancilla state `|ξ⟩`. -/
theorem execStep_prefix_product {q n : ℕ} (I : Instrumentation n) (Q : QuantumProgram q n)
    (k : ℕ) (hk : k ≤ n) (hzero : ∀ j : Fin n, j.1 < k → failProb Q j = 0) :
    ∃ ξ : EuclideanSpace ℂ (Fin I.ancillas → Bool),
      ‖ξ‖ = 1 ∧ execStep I Q k = prodState (bareStep Q k) ξ := by
  induction k with
  | zero =>
    exact ⟨ket (zeroBits I.ancillas), norm_ket _, by rw [bareStep_zero, execStep_zero]⟩
  | succ k ih =>
    have hlt : k < n := by omega
    rcases ih (by omega) (fun j hj => hzero j (by omega)) with ⟨ξ, hξnorm, hξeq⟩
    rw [execStep_succ_of_lt I Q hlt, hξeq, toEuclideanCLM_kronecker_prodState,
      map_one, one_apply_eq_self]
    have hbare : Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ)
        (Q.segments ⟨k, Nat.lt_succ_of_lt hlt⟩).1 (bareStep Q k) = bareStep Q (k + 1) :=
      (bareStep_succ_of_le Q (by omega)).symm
    rw [hbare]
    by_cases hen : (⟨k, hlt⟩ : Fin n) ∈ I.enabled
    · simp only [hen, ↓reduceIte]
      have hf0 : failProb Q ⟨k, hlt⟩ = 0 := hzero ⟨k, hlt⟩ (Nat.lt_succ_self k)
      rw [failProb_eq, bareStateBefore_eq, norm_one_sub_sq_eq_zero_iff] at hf0
      exact applyBlock_prodState_pass hf0 (I.block ⟨k, hlt⟩) hξnorm
    · simp only [hen, ↓reduceIte]
      exact ⟨ξ, hξnorm, rfl⟩

/-- Product-state factorization immediately before assertion `k` whenever all strictly earlier
assertions pass with certainty. -/
theorem execStateBefore_prefix_product {q n : ℕ} (I : Instrumentation n) (Q : QuantumProgram q n)
    (k : Fin n) (hzero : ∀ j : Fin n, j < k → failProb Q j = 0) :
    ∃ ξ : EuclideanSpace ℂ (Fin I.ancillas → Bool),
      ‖ξ‖ = 1 ∧ execStateBefore I Q k = prodState (bareStateBefore Q k) ξ := by
  rcases execStep_prefix_product I Q k.1 (Nat.le_of_lt k.2) (fun j hj => hzero j hj) with
    ⟨ξ, hξnorm, hξeq⟩
  refine ⟨ξ, hξnorm, ?_⟩
  rw [execStateBefore_eq, hξeq, toEuclideanCLM_kronecker_prodState, map_one, one_apply_eq_self]
  have hbare : Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ)
      (Q.segments k.castSucc).1 (bareStep Q k.1) = bareStateBefore Q k := by
    rw [bareStateBefore_eq]
    exact (bareStep_succ_of_le Q (Nat.le_of_lt k.2)).symm
  rw [hbare]

/-- **Lemma `thm:prefix-invariance-firstfail` (Prefix Invariance under Arbitrary Instrumentation,
`main.tex:734-750`)**:
Under the gap promise with `i* = FirstFail_η(Q)`, for every instrumentation `I` and every
assertion index `k ≤ i*`, the reduced program state before the `k`-th assertion equals
`|φ_k⟩⟨φ_k|`. -/
theorem prefix_invariance_firstFail {q n : ℕ} (Q : QuantumProgram q n) {η : ℝ}
    (hgap : HasGapPromise Q η) {iStar : Fin n} (hfirst : firstFailProb Q η = some iStar)
    (I : Instrumentation n) (k : Fin n) (hk : k ≤ iStar) :
    reducedProgState (execStateBefore I Q k) = pureState (bareStateBefore Q k) := by
  rw [firstFailProb_eq, taskFirst_eq_some_iff] at hfirst
  have hzero : ∀ j : Fin n, j < k → failProb Q j = 0 := by
    intro j hj
    have hjlt : j < iStar := lt_of_lt_of_le hj hk
    have hpf := hfirst.2 j hjlt
    rw [probFailurePattern_apply, decide_eq_false_iff_not] at hpf
    rcases ((hasGapPromise_iff Q η).mp hgap).2 j with h0 | hge
    · exact h0
    · exact absurd hge hpf
  rcases execStateBefore_prefix_product I Q k hzero with ⟨ξ, hξnorm, hξeq⟩
  rw [hξeq, reducedProgState_prodState _ hξnorm]

/-- Companion of Lemma `thm:prefix-invariance-firstfail` when `FirstFail_η(Q) = ⊥`:
the reduced program state equals `|φ_k⟩⟨φ_k|` before EVERY assertion `k : Fin n`. -/
theorem prefix_invariance_noFail {q n : ℕ} (Q : QuantumProgram q n) {η : ℝ}
    (hgap : HasGapPromise Q η) (hnone : firstFailProb Q η = none)
    (I : Instrumentation n) (k : Fin n) :
    reducedProgState (execStateBefore I Q k) = pureState (bareStateBefore Q k) := by
  rw [firstFailProb_eq, taskFirst_eq_none_iff] at hnone
  have hzero : ∀ j : Fin n, j < k → failProb Q j = 0 := by
    intro j _
    have hpf : probFailurePattern Q η j = false := congrFun hnone j
    rw [probFailurePattern_apply, decide_eq_false_iff_not] at hpf
    rcases ((hasGapPromise_iff Q η).mp hgap).2 j with h0 | hge
    · exact h0
    · exact absurd hge hpf
  rcases execStateBefore_prefix_product I Q k hzero with ⟨ξ, hξnorm, hξeq⟩
  rw [hξeq, reducedProgState_prodState _ hξnorm]

/-! ### Strategy-independent semantics (Theorem `thm:stable`) -/

/-- Probability weight carried by the fail branch `((I - P) ⊗ X_a)|Ψ⟩` of checker call `C_{P → a}`
acting on joint state `Ψ` (`main.tex:754`). -/
noncomputable def checkerFailWeight {q m : ℕ} (P : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)
    (a : Fin m) (Ψ : EuclideanSpace ℂ ((Fin q → Bool) × (Fin m → Bool))) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := (Fin q → Bool) × (Fin m → Bool)) (𝕜 := ℂ)
    ((1 - P) ⊗ₖ ancillaBitFlip m a) Ψ‖ ^ 2

/-- On a product state `|φ⟩ ⊗ |ξ⟩` with unit `|ξ⟩`, `checkerFailWeight` equals `‖(I - P)|φ⟩‖²`. -/
theorem checkerFailWeight_prodState {q m : ℕ} (P : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)
    (a : Fin m) (φ : EuclideanSpace ℂ (Fin q → Bool))
    {ξ : EuclideanSpace ℂ (Fin m → Bool)} (hξ : ‖ξ‖ = 1) :
    checkerFailWeight P a (prodState φ ξ) =
      ‖Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ) (1 - P) φ‖ ^ 2 := by
  rw [checkerFailWeight, toEuclideanCLM_kronecker_prodState, norm_prodState,
    norm_toEuclideanCLM_unitary (ancillaBitFlip_mem_unitaryGroup m a), hξ, mul_one]

/-- Joint state immediately before executing the `j`-th operation of block `I.block k` at
assertion position `k`. -/
noncomputable def execBlockBeforeOp {q n : ℕ} (I : Instrumentation n) (Q : QuantumProgram q n)
    (k : Fin n) (j : ℕ) : EuclideanSpace ℂ ((Fin q → Bool) × (Fin I.ancillas → Bool)) :=
  applyBlock (Q.projectors k) ((I.block k).take j) (execStateBefore I Q k)

/-- An instrumentation `I` *can record a failure at position `k`* if `k ∈ I.enabled` and some
checker call in `I.block k` carries strictly positive fail-branch weight. -/
def CanRecordFailureAt {q n : ℕ} (I : Instrumentation n) (Q : QuantumProgram q n)
    (k : Fin n) : Prop :=
  k ∈ I.enabled ∧
    ∃ (j : Fin (I.block k).length) (a : Fin I.ancillas),
      (I.block k)[j.1] = .checker a ∧
      0 < checkerFailWeight (Q.projectors k) a (execBlockBeforeOp I Q k j.1)

private theorem applyBlock_ancillaOnly_prodState {q m : ℕ}
    (P : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)
    (ops : List (BlockOp m)) (hno : ∀ op ∈ ops, ∀ a : Fin m, op ≠ .checker a)
    (φ : EuclideanSpace ℂ (Fin q → Bool)) {ξ : EuclideanSpace ℂ (Fin m → Bool)} (hξ : ‖ξ‖ = 1) :
    ∃ ξ' : EuclideanSpace ℂ (Fin m → Bool),
      ‖ξ'‖ = 1 ∧ applyBlock P ops (prodState φ ξ) = prodState φ ξ' := by
  induction ops generalizing ξ with
  | nil => exact ⟨ξ, hξ, applyBlock_nil P _⟩
  | cons op ops ih =>
    cases op with
    | checker a => exact absurd rfl (hno (.checker a) List.mem_cons_self a)
    | ancillaUnitary V =>
      rw [applyBlock_cons, applyBlockOp_ancillaUnitary, toEuclideanCLM_kronecker_prodState,
        map_one, one_apply_eq_self]
      have hVnorm : ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) V.1 ξ‖ = 1 := by
        rw [norm_toEuclideanCLM_unitary V.2, hξ]
      exact ih (fun o ho => hno o (List.mem_cons_of_mem _ ho)) hVnorm

/-- **Theorem `thm:stable` (Strategy-Independent Semantics of `ExistFail` and `FirstFail`,
`main.tex:752-769`)**:
1. If `FirstFail_η(Q) = ⊥`, then every checker call in any instrumentation `I` records a failure
   with probability `0`.
2. If `FirstFail_η(Q) = some i*`, then every checker call at any position `j < i*` records a
   failure with probability `0`; and if `i* ∈ I.enabled`, the first checker call of `I.block i*`
   meets the undisturbed bare-execution state `|φ_{i*}⟩` and records a failure with probability
   exactly `failProb Q i* ≥ η`. -/
theorem semantic_stability_existFail_firstFail {q n : ℕ} (Q : QuantumProgram q n) {η : ℝ}
    (hgap : HasGapPromise Q η) (I : Instrumentation n) :
    (firstFailProb Q η = none →
      ∀ (k : Fin n) (j : Fin (I.block k).length) (a : Fin I.ancillas),
        (I.block k)[j.1] = .checker a →
        checkerFailWeight (Q.projectors k) a (execBlockBeforeOp I Q k j.1) = 0) ∧
    (∀ iStar : Fin n, firstFailProb Q η = some iStar →
      (∀ (k : Fin n), k < iStar →
        ∀ (j : Fin (I.block k).length) (a : Fin I.ancillas),
          (I.block k)[j.1] = .checker a →
          checkerFailWeight (Q.projectors k) a (execBlockBeforeOp I Q k j.1) = 0) ∧
      (∀ (j₀ : Fin (I.block iStar).length) (a : Fin I.ancillas),
        (I.block iStar)[j₀.1] = .checker a →
        (∀ (j : Fin (I.block iStar).length), j.1 < j₀.1 →
          ∀ a' : Fin I.ancillas, (I.block iStar)[j.1] ≠ .checker a') →
        reducedProgState (execBlockBeforeOp I Q iStar j₀.1) =
          pureState (bareStateBefore Q iStar) ∧
        checkerFailWeight (Q.projectors iStar) a (execBlockBeforeOp I Q iStar j₀.1) =
          failProb Q iStar ∧
        η ≤ failProb Q iStar)) := by
  have hzero_at : ∀ k : Fin n, (∀ j : Fin n, j ≤ k → failProb Q j = 0) →
      ∀ (j : Fin (I.block k).length) (a : Fin I.ancillas),
        checkerFailWeight (Q.projectors k) a (execBlockBeforeOp I Q k j.1) = 0 := by
    intro k hk j a
    rcases execStateBefore_prefix_product I Q k (fun m hm => hk m (le_of_lt hm)) with
      ⟨ξ, hξnorm, hξeq⟩
    have hfk : failProb Q k = 0 := hk k (le_refl k)
    have hpass : Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ)
        (Q.projectors k) (bareStateBefore Q k) = bareStateBefore Q k := by
      rw [failProb_eq, norm_one_sub_sq_eq_zero_iff] at hfk
      exact hfk
    rw [execBlockBeforeOp, hξeq]
    rcases applyBlock_prodState_pass hpass ((I.block k).take j.1) hξnorm with ⟨ξ', hξ'norm, hξ'eq⟩
    rw [hξ'eq, checkerFailWeight_prodState _ _ _ hξ'norm, ← failProb_eq, hk k (le_refl k)]
  constructor
  · intro hnone k j a _
    rw [firstFailProb_eq, taskFirst_eq_none_iff] at hnone
    refine hzero_at k (fun m _ => ?_) j a
    have hpf : probFailurePattern Q η m = false := congrFun hnone m
    rw [probFailurePattern_apply, decide_eq_false_iff_not] at hpf
    rcases ((hasGapPromise_iff Q η).mp hgap).2 m with h0 | hge
    · exact h0
    · exact absurd hge hpf
  · intro iStar hfirst
    rw [firstFailProb_eq, taskFirst_eq_some_iff] at hfirst
    have hlt_zero : ∀ m : Fin n, m < iStar → failProb Q m = 0 := by
      intro m hm
      have hpf := hfirst.2 m hm
      rw [probFailurePattern_apply, decide_eq_false_iff_not] at hpf
      rcases ((hasGapPromise_iff Q η).mp hgap).2 m with h0 | hge
      · exact h0
      · exact absurd hge hpf
    constructor
    · intro k hk j a _
      exact hzero_at k (fun m hm => hlt_zero m (lt_of_le_of_lt hm hk)) j a
    · intro j₀ a _ hfirst_op
      rcases execStateBefore_prefix_product I Q iStar hlt_zero with ⟨ξ, hξnorm, hξeq⟩
      have hno : ∀ op ∈ (I.block iStar).take j₀.1, ∀ a' : Fin I.ancillas, op ≠ .checker a' := by
        intro op hop a'
        rw [List.mem_iff_getElem] at hop
        rcases hop with ⟨idx, hidx_lt, hget⟩
        have hlt_j0 : idx < j₀.1 := by
          have : ((I.block iStar).take j₀.1).length = min j₀.1 (I.block iStar).length :=
            List.length_take
          omega
        have hlt_len : idx < (I.block iStar).length := lt_trans hlt_j0 j₀.2
        have hget' : (I.block iStar)[idx] = op := by
          simpa [List.getElem_take] using hget
        rw [← hget']
        exact hfirst_op ⟨idx, hlt_len⟩ hlt_j0 a'
      rw [execBlockBeforeOp, hξeq]
      rcases applyBlock_ancillaOnly_prodState (Q.projectors iStar) ((I.block iStar).take j₀.1)
        hno (bareStateBefore Q iStar) hξnorm with ⟨ξ', hξ'norm, hξ'eq⟩
      rw [hξ'eq]
      have hge : η ≤ failProb Q iStar := by
        have ht := hfirst.1
        rw [probFailurePattern_apply, decide_eq_true_iff] at ht
        exact ht
      refine ⟨reducedProgState_prodState _ hξ'norm, ?_, hge⟩
      rw [checkerFailWeight_prodState _ _ _ hξ'norm, ← failProb_eq]

/-- Strategy-level consequence of Theorem `thm:stable` (`main.tex:760`):
for any `T`-round strategy whose rounds jointly check every assertion (each enabled block contains
a checker call), some round can record a failure iff `ExistFail_η(Q) = true`, and when
`FirstFail_η(Q) = some i*`, `i*` is the least position where any round can record a failure. -/
theorem semantic_stability_strategy_consequence {q n T : ℕ} (Q : QuantumProgram q n) {η : ℝ}
    (hgap : HasGapPromise Q η) (S : Strategy n T)
    (hcov : ∀ k : Fin n, ∃ t : Fin T,
      k ∈ (S.rounds t).enabled ∧
      ∃ (j : Fin ((S.rounds t).block k).length) (a : Fin (S.rounds t).ancillas),
        ((S.rounds t).block k)[j.1] = .checker a) :
    ((∃ (t : Fin T) (k : Fin n), CanRecordFailureAt (S.rounds t) Q k) ↔
      existFailProb Q η = true) ∧
    (∀ iStar : Fin n, firstFailProb Q η = some iStar →
      (∃ t : Fin T, CanRecordFailureAt (S.rounds t) Q iStar) ∧
      (∀ (j : Fin n), j < iStar → ∀ t : Fin T, ¬ CanRecordFailureAt (S.rounds t) Q j)) := by
  have hfirst_rec : ∀ iStar : Fin n, firstFailProb Q η = some iStar →
      (∃ t : Fin T, CanRecordFailureAt (S.rounds t) Q iStar) ∧
      (∀ (j : Fin n), j < iStar → ∀ t : Fin T, ¬ CanRecordFailureAt (S.rounds t) Q j) := by
    intro iStar hfirst
    constructor
    · rcases hcov iStar with ⟨t, hen, j, a, hja⟩
      have hex_nat : ∃ idx : ℕ, ∃ hidx : idx < ((S.rounds t).block iStar).length,
          ∃ a' : Fin (S.rounds t).ancillas, ((S.rounds t).block iStar)[idx] = .checker a' :=
        ⟨j.1, j.2, a, hja⟩
      classical
      let idx₀ := Nat.find hex_nat
      have hspec := Nat.find_spec hex_nat
      rcases hspec with ⟨hidx₀, a₀, ha₀⟩
      have hmin : ∀ (m : Fin ((S.rounds t).block iStar).length), m.1 < idx₀ →
          ∀ a' : Fin (S.rounds t).ancillas, ((S.rounds t).block iStar)[m.1] ≠ .checker a' := by
        intro m hm a' heq
        exact Nat.find_min hex_nat hm ⟨m.2, a', heq⟩
      have hst := (semantic_stability_existFail_firstFail Q hgap (S.rounds t)).2 iStar hfirst
      have hrec := hst.2 ⟨idx₀, hidx₀⟩ a₀ ha₀ hmin
      have hpos : 0 < checkerFailWeight (Q.projectors iStar) a₀
          (execBlockBeforeOp (S.rounds t) Q iStar idx₀) := by
        rw [hrec.2.1]
        exact lt_of_lt_of_le ((hasGapPromise_iff Q η).mp hgap).1 hrec.2.2
      exact ⟨t, hen, ⟨idx₀, hidx₀⟩, a₀, ha₀, hpos⟩
    · intro k hk t ⟨_, j, a, hja, hpos⟩
      have hst := (semantic_stability_existFail_firstFail Q hgap (S.rounds t)).2 iStar hfirst
      have h0 := hst.1 k hk j a hja
      linarith
  refine ⟨?_, hfirst_rec⟩
  constructor
  · rintro ⟨t, k, _, j, a, hja, hpos⟩
    cases hff : firstFailProb Q η with
    | none =>
      have h0 := (semantic_stability_existFail_firstFail Q hgap (S.rounds t)).1 hff k j a hja
      linarith
    | some iStar =>
      rw [firstFailProb_eq, taskFirst_eq_some_iff] at hff
      rw [existFailProb_eq, taskExist_eq_true_iff]
      exact ⟨iStar, hff.1⟩
  · intro hexist
    cases hff : firstFailProb Q η with
    | none =>
      rw [firstFailProb_eq, taskFirst_eq_none_iff] at hff
      rw [existFailProb_eq, taskExist_eq_true_iff] at hexist
      rcases hexist with ⟨i, hi⟩
      have hf : probFailurePattern Q η i = false := congrFun hff i
      simp [hf] at hi
    | some iStar =>
      rcases (hfirst_rec iStar hff).1 with ⟨t, ht⟩
      exact ⟨t, iStar, ht⟩

/-! ### Example `exp:instability` and Theorem `thm:instable` (Instability of `ListAll_η`) -/

/-- Lift a single-qubit matrix `M : Matrix Bool Bool ℂ` to `Fin 1 → Bool`. -/
noncomputable def liftOneQubit (M : Matrix Bool Bool ℂ) :
    Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  fun x y => M (x 0) (y 0)

theorem liftOneQubit_mem_unitaryGroup {M : Matrix Bool Bool ℂ}
    (hM : M ∈ Matrix.unitaryGroup Bool ℂ) :
    liftOneQubit M ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hM ⊢
  ext x y
  have hxy := congrFun (congrFun hM (x 0)) (y 0)
  have heq : x = y ↔ x 0 = y 0 :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
  simp only [Matrix.mul_apply, Matrix.star_apply, liftOneQubit, Matrix.one_apply, heq] at hxy ⊢
  rw [← hxy]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ (fun f => ?_)
  rfl

/-- Single-qubit Hadamard unitary on `Fin 1 → Bool`. -/
noncomputable def hadamard1 : Matrix.unitaryGroup (Fin 1 → Bool) ℂ :=
  ⟨liftOneQubit Gate.hadamardMatrix,
    liftOneQubit_mem_unitaryGroup Gate.hadamardMatrix_mem_unitaryGroup⟩

/-- Single-qubit Pauli-`Z` unitary on `Fin 1 → Bool`. -/
noncomputable def pauliZ1 : Matrix.unitaryGroup (Fin 1 → Bool) ℂ :=
  ⟨liftOneQubit pauliZ, liftOneQubit_mem_unitaryGroup pauliZ_mem_unitaryGroup⟩

/-- Single-qubit `|+⟩ = 2^{-1/2}(|0⟩ + |1⟩)` state on `Fin 1 → Bool`. -/
noncomputable def ketPlus1 : EuclideanSpace ℂ (Fin 1 → Bool) :=
  WithLp.toLp 2 fun _ => ((Real.sqrt 2 : ℝ)⁻¹ : ℝ)

/-- Single-qubit `|-⟩ = 2^{-1/2}(|0⟩ - |1⟩)` state on `Fin 1 → Bool`. -/
noncomputable def ketMinus1 : EuclideanSpace ℂ (Fin 1 → Bool) :=
  WithLp.toLp 2 fun x => (if x 0 then -1 else 1) * ((Real.sqrt 2 : ℝ)⁻¹ : ℝ)

private theorem norm_sq_inv_sqrt_two : ‖(((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem sum_fin1_bool {M : Type*} [AddCommMonoid M] (g : (Fin 1 → Bool) → M) :
    ∑ x : Fin 1 → Bool, g x = g (fun _ => false) + g (fun _ => true) := by
  refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) g (fun c => g (fun _ => c))
    (fun f => ?_)).trans ?_
  · congr 1; ext i; fin_cases i; rfl
  · rw [Fintype.sum_bool, add_comm]

private theorem norm_ketPlus1 : ‖ketPlus1‖ = 1 := by
  have hsq : ‖ketPlus1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, sum_fin1_bool]
    simp only [ketPlus1, WithLp.ofLp_toLp, norm_sq_inv_sqrt_two]
    norm_num
  nlinarith [norm_nonneg ketPlus1]

private theorem norm_ketMinus1 : ‖ketMinus1‖ = 1 := by
  have hsq : ‖ketMinus1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, sum_fin1_bool]
    simp only [ketMinus1, WithLp.ofLp_toLp, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul,
      norm_neg, norm_sq_inv_sqrt_two]
    norm_num
  nlinarith [norm_nonneg ketMinus1]

private theorem zeroBits_one_eq : zeroBits 1 = fun _ : Fin 1 => false := by
  ext i; exact zeroBits_apply 1 i

private theorem toEuclideanCLM_hadamard1_ket0 :
    Matrix.toEuclideanCLM (n := Fin 1 → Bool) (𝕜 := ℂ) hadamard1.1 (ket (zeroBits 1)) =
      ketPlus1 := by
  ext x
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, hadamard1, liftOneQubit,
    Gate.hadamardMatrix, ket_apply, ketPlus1, WithLp.ofLp_toLp]
  rw [Finset.sum_eq_single (zeroBits 1)]
  · simp [zeroBits_apply]
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem toEuclideanCLM_pauliZ1_ketPlus :
    Matrix.toEuclideanCLM (n := Fin 1 → Bool) (𝕜 := ℂ) pauliZ1.1 ketPlus1 = ketMinus1 := by
  ext x
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, pauliZ1, liftOneQubit,
    pauliZ_apply, ketPlus1, ketMinus1, WithLp.ofLp_toLp]
  rw [Finset.sum_eq_single x]
  · simp
  · intro k _ hk
    have hne : x 0 ≠ k 0 := fun h => hk (funext fun i => by fin_cases i; exact h.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Correct program `Q₀` of Example `exp:instability` (`main.tex:777`). -/
noncomputable def instabilityQ0 : QuantumProgram 1 2 where
  init := ket (zeroBits 1)
  init_norm := norm_ket _
  segments i := if i.1 = 1 then hadamard1 else 1
  projectors i := if i.1 = 0 then pureState (ket (zeroBits 1)) else pureState ketPlus1
  isProjector i := by
    split_ifs
    · exact IsProjector.pureState (norm_ket _)
    · exact IsProjector.pureState norm_ketPlus1

/-- Buggy variant `Q₁` (*Misplaced Gates*) of Example `exp:instability` (`main.tex:784`). -/
noncomputable def instabilityQ1 : QuantumProgram 1 2 where
  init := ket (zeroBits 1)
  init_norm := norm_ket _
  segments i := if i.1 = 0 then hadamard1 else 1
  projectors i := if i.1 = 0 then pureState (ket (zeroBits 1)) else pureState ketPlus1
  isProjector i := by
    split_ifs
    · exact IsProjector.pureState (norm_ket _)
    · exact IsProjector.pureState norm_ketPlus1

/-- Buggy variant `Q₂` (*Additional Phase Flip*) of Example `exp:instability` (`main.tex:791`). -/
noncomputable def instabilityQ2 : QuantumProgram 1 2 where
  init := ket (zeroBits 1)
  init_norm := norm_ket _
  segments i := if i.1 = 0 then hadamard1 else if i.1 = 1 then pauliZ1 else 1
  projectors i := if i.1 = 0 then pureState (ket (zeroBits 1)) else pureState ketPlus1
  isProjector i := by
    split_ifs
    · exact IsProjector.pureState (norm_ket _)
    · exact IsProjector.pureState norm_ketPlus1

private theorem instabilityQ1_bare :
    bareStateBefore instabilityQ1 0 = ketPlus1 ∧ bareStateBefore instabilityQ1 1 = ketPlus1 := by
  have h1step : bareStep instabilityQ1 1 = ketPlus1 := by
    rw [bareStep_succ_of_le _ (by omega), bareStep_zero]
    exact toEuclideanCLM_hadamard1_ket0
  have h1 : bareStateBefore instabilityQ1 0 = ketPlus1 := by
    rw [bareStateBefore_eq]; exact h1step
  have h2 : bareStateBefore instabilityQ1 1 = ketPlus1 := by
    rw [bareStateBefore_eq]
    change bareStep instabilityQ1 2 = ketPlus1
    rw [bareStep_succ_of_le _ (by omega), h1step]
    change Matrix.toEuclideanCLM (n := Fin 1 → Bool) (𝕜 := ℂ) 1 ketPlus1 = ketPlus1
    rw [map_one, one_apply_eq_self]
  exact ⟨h1, h2⟩

private theorem instabilityQ2_bare :
    bareStateBefore instabilityQ2 0 = ketPlus1 ∧ bareStateBefore instabilityQ2 1 = ketMinus1 := by
  have h1step : bareStep instabilityQ2 1 = ketPlus1 := by
    rw [bareStep_succ_of_le _ (by omega), bareStep_zero]
    exact toEuclideanCLM_hadamard1_ket0
  have h1 : bareStateBefore instabilityQ2 0 = ketPlus1 := by
    rw [bareStateBefore_eq]; exact h1step
  have h2 : bareStateBefore instabilityQ2 1 = ketMinus1 := by
    rw [bareStateBefore_eq]
    change bareStep instabilityQ2 2 = ketMinus1
    rw [bareStep_succ_of_le _ (by omega), h1step]
    exact toEuclideanCLM_pauliZ1_ketPlus
  exact ⟨h1, h2⟩

private theorem failProb_ketPlus_ket0 :
    ‖Matrix.toEuclideanCLM (n := Fin 1 → Bool) (𝕜 := ℂ)
      (1 - pureState (ket (zeroBits 1))) ketPlus1‖ ^ 2 = 1 / 2 := by
  rw [EuclideanSpace.norm_sq_eq, sum_fin1_bool]
  have hval : ∀ b : Bool,
      (Matrix.toEuclideanCLM (n := Fin 1 → Bool) (𝕜 := ℂ)
        (1 - pureState (ket (zeroBits 1))) ketPlus1).ofLp (fun _ => b) =
        if b then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
    intro b
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.sub_apply,
      Matrix.one_apply, pureState_apply, ket_apply, ketPlus1]
    rw [sum_fin1_bool]
    have hne_ft : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
      intro h; have := congrFun h 0; simp at this
    cases b <;> simp [zeroBits_one_eq, hne_ft, hne_ft.symm]
  rw [hval false, hval true]
  simp only [Bool.false_eq_true, ↓reduceIte, norm_zero, zero_pow two_ne_zero, zero_add]
  exact norm_sq_inv_sqrt_two

private theorem failProb_ketPlus_ketPlus :
    ‖Matrix.toEuclideanCLM (n := Fin 1 → Bool) (𝕜 := ℂ)
      (1 - pureState ketPlus1) ketPlus1‖ ^ 2 = 0 := by
  rw [norm_one_sub_sq_eq_zero_iff]
  ext x
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, pureState_apply,
    ketPlus1, WithLp.ofLp_toLp]
  rw [sum_fin1_bool]
  have hsq2 : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  simp only [Complex.star_def, Complex.conj_ofReal]
  calc (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) +
        (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)
      = (2 : ℂ) * ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)) *
          (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) := by ring
    _ = (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) := by rw [hsq2]; ring

private theorem failProb_ketMinus_ketPlus :
    ‖Matrix.toEuclideanCLM (n := Fin 1 → Bool) (𝕜 := ℂ)
      (1 - pureState ketPlus1) ketMinus1‖ ^ 2 = 1 := by
  rw [(IsProjector.pureState norm_ketPlus1).norm_one_sub_sq_eq_one_iff norm_ketMinus1]
  ext x
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, pureState_apply,
    ketPlus1, ketMinus1, WithLp.ofLp_zero, Pi.zero_apply]
  rw [sum_fin1_bool]
  simp

/-- Verification of Example `exp:instability` (`main.tex:773-798`): failure probabilities,
gap promise for `η = 1/2`, and `ListAll_{1/2}` answers `{0}` for `Q₁` and `{0, 1}` for `Q₂`. -/
theorem instability_example_facts :
    HasGapPromise instabilityQ1 (1 / 2) ∧
    HasGapPromise instabilityQ2 (1 / 2) ∧
    listAllProb instabilityQ1 (1 / 2) = {0} ∧
    listAllProb instabilityQ2 (1 / 2) = {0, 1} := by
  have hq1_0 : failProb instabilityQ1 0 = 1 / 2 := by
    rw [failProb_eq, instabilityQ1_bare.1]
    exact failProb_ketPlus_ket0
  have hq1_1 : failProb instabilityQ1 1 = 0 := by
    rw [failProb_eq, instabilityQ1_bare.2]
    exact failProb_ketPlus_ketPlus
  have hq2_0 : failProb instabilityQ2 0 = 1 / 2 := by
    rw [failProb_eq, instabilityQ2_bare.1]
    exact failProb_ketPlus_ket0
  have hq2_1 : failProb instabilityQ2 1 = 1 := by
    rw [failProb_eq, instabilityQ2_bare.2]
    exact failProb_ketMinus_ketPlus
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hasGapPromise_iff]
    refine ⟨by norm_num, fun i => ?_⟩
    fin_cases i
    · right; change 1 / 2 ≤ failProb instabilityQ1 0; linarith
    · left; exact hq1_1
  · rw [hasGapPromise_iff]
    refine ⟨by norm_num, fun i => ?_⟩
    fin_cases i
    · right; change 1 / 2 ≤ failProb instabilityQ2 0; linarith
    · right; change 1 / 2 ≤ failProb instabilityQ2 1; linarith
  · ext i
    rw [listAllProb_eq, mem_taskList, probFailurePattern_apply, decide_eq_true_iff]
    fin_cases i
    · change 1 / 2 ≤ failProb instabilityQ1 0 ↔ (0 : Fin 2) ∈ ({0} : Finset (Fin 2))
      rw [hq1_0]; simp
    · change 1 / 2 ≤ failProb instabilityQ1 1 ↔ (1 : Fin 2) ∈ ({0} : Finset (Fin 2))
      rw [hq1_1]; norm_num
  · ext i
    rw [listAllProb_eq, mem_taskList, probFailurePattern_apply, decide_eq_true_iff]
    fin_cases i
    · change 1 / 2 ≤ failProb instabilityQ2 0 ↔ (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))
      rw [hq2_0]; simp
    · change 1 / 2 ≤ failProb instabilityQ2 1 ↔ (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))
      rw [hq2_1]; norm_num

/-- Single-round/2-ancillas instrumentation (one fresh ancilla per assertion). -/
def singleRoundTwoAncilla : Instrumentation 2 where
  ancillas := 2
  enabled := Finset.univ
  block i := [.checker i]
  measured := Finset.univ

/-- Single-ancilla instrumentation enabling only assertion `i`. -/
def singleAncillaRound {n : ℕ} (i : Fin n) : Instrumentation n where
  ancillas := 1
  enabled := {i}
  block _ := [.checker 0]
  measured := Finset.univ

/-- Single-ancilla/2-rounds strategy (each round enables one assertion with one ancilla). -/
def singleAncillaTwoRounds : Strategy 2 2 where
  rounds t := singleAncillaRound t

private theorem Pplus_on_ket (b : Bool) :
    Matrix.toEuclideanCLM (n := Fin 1 → Bool) (𝕜 := ℂ)
      (pureState ketPlus1) (ket (fun _ : Fin 1 => b)) =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • ketPlus1 ∧
    Matrix.toEuclideanCLM (n := Fin 1 → Bool) (𝕜 := ℂ)
      (1 - pureState ketPlus1) (ket (fun _ : Fin 1 => b)) =
      ((if b then (-1 : ℂ) else 1) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)) • ketMinus1 := by
  have hP : Matrix.toEuclideanCLM (n := Fin 1 → Bool) (𝕜 := ℂ)
      (pureState ketPlus1) (ket (fun _ : Fin 1 => b)) =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • ketPlus1 := by
    ext z
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, pureState_apply,
      ket_apply, ketPlus1, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (fun _ : Fin 1 => b)]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨hP, ?_⟩
  rw [map_sub, map_one, sub_apply, one_apply_eq_self, hP]
  ext z
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hz : z = (fun _ : Fin 1 => false) ∨ z = (fun _ : Fin 1 => true) := by
    cases h : z 0
    · left; ext i; fin_cases i; exact h
    · right; ext i; fin_cases i; exact h
  have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
    intro h; have := congrFun h 0; simp at this
  rcases hz with rfl | rfl <;> cases b <;>
    simp [ket_apply, ketPlus1, ketMinus1, hne, hne.symm] <;>
    ring_nf <;>
    rw [hsq2] <;> ring

private theorem P0_on_ketPlus :
    Matrix.toEuclideanCLM (n := Fin 1 → Bool) (𝕜 := ℂ)
      (pureState (ket (zeroBits 1))) ketPlus1 =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • ket (zeroBits 1) ∧
    Matrix.toEuclideanCLM (n := Fin 1 → Bool) (𝕜 := ℂ)
      (1 - pureState (ket (zeroBits 1))) ketPlus1 =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • ket (fun _ : Fin 1 => true) := by
  have hP0 : Matrix.toEuclideanCLM (n := Fin 1 → Bool) (𝕜 := ℂ)
      (pureState (ket (zeroBits 1))) ketPlus1 =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • ket (zeroBits 1) := by
    ext z
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, pureState_apply,
      ket_apply, ketPlus1, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [sum_fin1_bool]
    have hne : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) := by
      intro h; have := congrFun h 0; simp at this
    simp [zeroBits_one_eq, hne]
  refine ⟨hP0, ?_⟩
  rw [map_sub, map_one, sub_apply, one_apply_eq_self, hP0]
  ext z
  have hz : z = (fun _ : Fin 1 => false) ∨ z = (fun _ : Fin 1 => true) := by
    cases h : z 0
    · left; ext i; fin_cases i; exact h
    · right; ext i; fin_cases i; exact h
  have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
    intro h; have := congrFun h 0; simp at this
  rcases hz with rfl | rfl <;>
    simp [ketPlus1, ket_apply, zeroBits_one_eq, hne, hne.symm]

private theorem step1_instability (Q : QuantumProgram 1 2)
    (hinit : Q.init = ket (zeroBits 1))
    (hseg0 : Q.segments ⟨0, by omega⟩ = hadamard1)
    (hproj0 : Q.projectors ⟨0, by omega⟩ = pureState (ket (zeroBits 1))) :
    execStep singleRoundTwoAncilla Q 1 =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) •
        (prodState (ket (fun _ : Fin 1 => false))
            (ket (fun _ : Fin singleRoundTwoAncilla.ancillas => false)) +
         prodState (ket (fun _ : Fin 1 => true))
            (ket (fun j : Fin singleRoundTwoAncilla.ancillas => j.1 == 0))) := by
  rw [execStep_succ_of_lt _ _ (by omega), execStep_zero, hinit, hseg0,
    toEuclideanCLM_kronecker_prodState, map_one, one_apply_eq_self,
    toEuclideanCLM_hadamard1_ket0]
  have hen : (⟨0, by omega⟩ : Fin 2) ∈ singleRoundTwoAncilla.enabled := Finset.mem_univ _
  simp only [hen, ↓reduceIte]
  change applyBlock (Q.projectors ⟨0, by omega⟩) [.checker ⟨0, by decide⟩] _ = _
  rw [applyBlock_cons, applyBlock_nil, applyBlockOp_checker, hproj0,
    toEuclideanCLM_checkerUnitary_prodState, P0_on_ketPlus.1, P0_on_ketPlus.2,
    toEuclideanCLM_ancillaBitFlip_ket]
  have hupd : Function.update (zeroBits singleRoundTwoAncilla.ancillas)
      (⟨0, by decide⟩ : Fin singleRoundTwoAncilla.ancillas)
      (!zeroBits singleRoundTwoAncilla.ancillas ⟨0, by decide⟩) =
      fun j : Fin singleRoundTwoAncilla.ancillas => j.1 == 0 := by
    ext j; fin_cases j <;> simp [Function.update, zeroBits_apply, Fin.ext_iff]
  have hz2 : zeroBits singleRoundTwoAncilla.ancillas =
      fun _ : Fin singleRoundTwoAncilla.ancillas => false := by
    ext j; exact zeroBits_apply _ j
  rw [hupd, hz2, zeroBits_one_eq]
  ext ⟨x, y⟩
  simp [prodState_apply]

private theorem readoutProb_four_branch
    (s₁ s₂ s₃ s₄ : ℂ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (hs₃ : s₃ = 1 ∨ s₃ = -1) (hs₄ : s₄ = 1 ∨ s₄ = -1)
    (r : Readout singleRoundTwoAncilla) :
    let c : ℂ := (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)
    let y00 : Fin singleRoundTwoAncilla.ancillas → Bool := fun _ => false
    let y01 : Fin singleRoundTwoAncilla.ancillas → Bool := fun j => j.1 == 1
    let y10 : Fin singleRoundTwoAncilla.ancillas → Bool := fun j => j.1 == 0
    let y11 : Fin singleRoundTwoAncilla.ancillas → Bool := fun _ => true
    let Ψ : EuclideanSpace ℂ ((Fin 1 → Bool) × (Fin singleRoundTwoAncilla.ancillas → Bool)) :=
      (s₁ * c) • prodState ketPlus1 (ket y00) +
      (s₂ * c) • prodState ketMinus1 (ket y01) +
      (s₃ * c) • prodState ketPlus1 (ket y10) +
      (s₄ * c) • prodState ketMinus1 (ket y11)
    readoutProb singleRoundTwoAncilla Ψ r = 1 / 4 := by
  intro c y00 y01 y10 y11 Ψ
  let yr : Fin singleRoundTwoAncilla.ancillas → Bool := fun j => r ⟨j, Finset.mem_univ _⟩
  have hfilt : (Finset.univ.filter fun
      p : (Fin 1 → Bool) × (Fin singleRoundTwoAncilla.ancillas → Bool) =>
      restrictReadout singleRoundTwoAncilla p.2 = r) =
      (Finset.univ : Finset (Fin 1 → Bool)) ×ˢ {yr} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton]
    constructor
    · intro h; ext j
      have hj := congrFun h ⟨j, Finset.mem_univ _⟩
      rwa [restrictReadout_apply] at hj
    · intro h; subst h; ext ⟨j, _⟩; exact restrictReadout_apply _ _ _
  rw [readoutProb_eq, hfilt, measureProb, Finset.sum_product_right, Finset.sum_singleton,
    sum_fin1_bool]
  have hnorm_c : ‖c‖ ^ 2 = (1 / 4 : ℝ) := by
    simp only [c, norm_mul, mul_pow, norm_sq_inv_sqrt_two]; norm_num
  have hnorm_sc : ∀ s : ℂ, (s = 1 ∨ s = -1) →
      ‖s * c * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (1 / 8 : ℝ) ∧
      ‖-(s * c * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ))‖ ^ 2 = (1 / 8 : ℝ) := by
    intro s hs
    have h1 : ‖s * c * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (1 / 8 : ℝ) := by
      rcases hs with rfl | rfl
      · rw [one_mul, norm_mul, mul_pow, hnorm_c, norm_sq_inv_sqrt_two]; norm_num
      · rw [neg_one_mul, neg_mul, norm_neg, norm_mul, mul_pow, hnorm_c, norm_sq_inv_sqrt_two]
        norm_num
    exact ⟨h1, by rw [norm_neg]; exact h1⟩
  have hy_cases : yr = y00 ∨ yr = y01 ∨ yr = y10 ∨ yr = y11 := by
    cases h0 : yr ⟨0, by decide⟩ <;> cases h1 : yr ⟨1, by decide⟩
    · left; ext j; fin_cases j <;> simp [y00, h0, h1]
    · right; left; ext j; fin_cases j <;> simp [y01, h0, h1]
    · right; right; left; ext j; fin_cases j <;> simp [y10, h0, h1]
    · right; right; right; ext j; fin_cases j <;> simp [y11, h0, h1]
  have hne00_01 : y00 ≠ y01 := fun h => by
    have := congrFun h ⟨1, by decide⟩; simp [y00, y01] at this
  have hne00_10 : y00 ≠ y10 := fun h => by
    have := congrFun h ⟨0, by decide⟩; simp [y00, y10] at this
  have hne00_11 : y00 ≠ y11 := fun h => by
    have := congrFun h ⟨0, by decide⟩; simp [y00, y11] at this
  have hne01_10 : y01 ≠ y10 := fun h => by
    have := congrFun h ⟨0, by decide⟩; simp [y01, y10] at this
  have hne01_11 : y01 ≠ y11 := fun h => by
    have := congrFun h ⟨0, by decide⟩; simp [y01, y11] at this
  have hne10_11 : y10 ≠ y11 := fun h => by
    have := congrFun h ⟨1, by decide⟩; simp [y10, y11] at this
  rcases hy_cases with hy | hy | hy | hy <;> rw [hy]
  · simp only [Ψ, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      prodState_apply, ket_apply, ketPlus1, ketMinus1,
      hne00_01, hne00_10, hne00_11, ↓reduceIte, mul_zero, mul_one, add_zero]
    rw [(hnorm_sc s₁ hs₁).1]; norm_num
  · simp only [Ψ, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      prodState_apply, ket_apply, ketPlus1, ketMinus1,
      hne00_01.symm, hne01_10, hne01_11, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add,
      Bool.false_eq_true, one_mul, neg_mul, mul_neg]
    rw [(hnorm_sc s₂ hs₂).1, (hnorm_sc s₂ hs₂).2]; norm_num
  · simp only [Ψ, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      prodState_apply, ket_apply, ketPlus1, ketMinus1,
      hne00_10.symm, hne01_10.symm, hne10_11, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add]
    rw [(hnorm_sc s₃ hs₃).1]; norm_num
  · simp only [Ψ, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      prodState_apply, ket_apply, ketPlus1, ketMinus1,
      hne00_11.symm, hne01_11.symm, hne10_11.symm, ↓reduceIte, mul_zero, mul_one,
      add_zero, zero_add, Bool.false_eq_true, one_mul, neg_mul, mul_neg]
    rw [(hnorm_sc s₄ hs₄).1, (hnorm_sc s₄ hs₄).2]; norm_num

private theorem singleRoundTwoAncilla_readoutProb_Q1 (r : Readout singleRoundTwoAncilla) :
    readoutProb singleRoundTwoAncilla
      (execFinalState singleRoundTwoAncilla instabilityQ1) r = 1 / 4 := by
  have hstep1 := step1_instability instabilityQ1 rfl rfl rfl
  have hfin : execFinalState singleRoundTwoAncilla instabilityQ1 =
      execStep singleRoundTwoAncilla instabilityQ1 2 := by
    rw [execFinalState_eq]
    change Matrix.toEuclideanCLM
      (n := (Fin 1 → Bool) × (Fin singleRoundTwoAncilla.ancillas → Bool)) (𝕜 := ℂ)
      ((1 : Matrix _ _ ℂ) ⊗ₖ 1) _ = _
    rw [Matrix.one_kronecker_one, map_one, one_apply_eq_self]
  rw [hfin, execStep_succ_of_lt _ _ (by omega), hstep1]
  have hseg1 : (instabilityQ1.segments ⟨1, by omega⟩).1 = 1 := rfl
  rw [hseg1, Matrix.one_kronecker_one, map_one, one_apply_eq_self]
  have hen : (⟨1, by omega⟩ : Fin 2) ∈ singleRoundTwoAncilla.enabled := Finset.mem_univ _
  simp only [hen, ↓reduceIte]
  have hblk : singleRoundTwoAncilla.block ⟨1, by omega⟩ = [.checker ⟨1, by decide⟩] := rfl
  have hproj : instabilityQ1.projectors ⟨1, by omega⟩ = pureState ketPlus1 := rfl
  rw [hblk, hproj, applyBlock_cons, applyBlock_nil, applyBlockOp_checker,
    map_smul, map_add, toEuclideanCLM_checkerUnitary_prodState,
    toEuclideanCLM_checkerUnitary_prodState,
    (Pplus_on_ket false).1, (Pplus_on_ket false).2, (Pplus_on_ket true).1, (Pplus_on_ket true).2,
    toEuclideanCLM_ancillaBitFlip_ket, toEuclideanCLM_ancillaBitFlip_ket]
  have hu0 : Function.update (fun _ : Fin singleRoundTwoAncilla.ancillas => false)
      ⟨1, by decide⟩ (!false) = fun j : Fin singleRoundTwoAncilla.ancillas => j.1 == 1 := by
    ext j; fin_cases j <;> simp
  have hu1 : Function.update (fun j : Fin singleRoundTwoAncilla.ancillas => j.1 == 0)
      ⟨1, by decide⟩ (!(1 == 0)) = fun _ : Fin singleRoundTwoAncilla.ancillas => true := by
    ext j; fin_cases j <;> simp
  have hstate :
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) •
        (prodState ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • ketPlus1)
            (ket (fun _ : Fin singleRoundTwoAncilla.ancillas => false)) +
          prodState (((if false then (-1 : ℂ) else 1) *
              (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)) • ketMinus1)
            (ket (Function.update (fun _ : Fin singleRoundTwoAncilla.ancillas => false)
              ⟨1, by decide⟩ (!false))) +
          (prodState ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • ketPlus1)
              (ket (fun j : Fin singleRoundTwoAncilla.ancillas => j.1 == 0)) +
            prodState (((if true then (-1 : ℂ) else 1) *
                (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)) • ketMinus1)
              (ket (Function.update (fun j : Fin singleRoundTwoAncilla.ancillas => j.1 == 0)
                ⟨1, by decide⟩
                (!((⟨1, by decide⟩ : Fin singleRoundTwoAncilla.ancillas).1 == 0)))))) =
      ((1 : ℂ) * ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ))) •
        prodState ketPlus1 (ket (fun _ : Fin singleRoundTwoAncilla.ancillas => false)) +
      ((1 : ℂ) * ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ))) •
        prodState ketMinus1 (ket (fun j : Fin singleRoundTwoAncilla.ancillas => j.1 == 1)) +
      ((1 : ℂ) * ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ))) •
        prodState ketPlus1 (ket (fun j : Fin singleRoundTwoAncilla.ancillas => j.1 == 0)) +
      ((-1 : ℂ) * ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ))) •
        prodState ketMinus1 (ket (fun _ : Fin singleRoundTwoAncilla.ancillas => true)) := by
    rw [hu0, hu1]
    ext ⟨x, y⟩
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      prodState_apply, Bool.false_eq_true, ↓reduceIte]
    ring
  rw [hstate]
  exact readoutProb_four_branch 1 1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) r

private theorem singleRoundTwoAncilla_readoutProb_Q2 (r : Readout singleRoundTwoAncilla) :
    readoutProb singleRoundTwoAncilla
      (execFinalState singleRoundTwoAncilla instabilityQ2) r = 1 / 4 := by
  have hstep1 := step1_instability instabilityQ2 rfl rfl rfl
  have hfin : execFinalState singleRoundTwoAncilla instabilityQ2 =
      execStep singleRoundTwoAncilla instabilityQ2 2 := by
    rw [execFinalState_eq]
    change Matrix.toEuclideanCLM
      (n := (Fin 1 → Bool) × (Fin singleRoundTwoAncilla.ancillas → Bool)) (𝕜 := ℂ)
      ((1 : Matrix _ _ ℂ) ⊗ₖ 1) _ = _
    rw [Matrix.one_kronecker_one, map_one, one_apply_eq_self]
  rw [hfin, execStep_succ_of_lt _ _ (by omega), hstep1]
  have hZket : ∀ b : Bool,
      Matrix.toEuclideanCLM (n := Fin 1 → Bool) (𝕜 := ℂ) pauliZ1.1 (ket (fun _ : Fin 1 => b)) =
        (if b then (-1 : ℂ) else 1) • ket (fun _ : Fin 1 => b) := by
    intro b
    ext z
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, pauliZ1, liftOneQubit,
      pauliZ_apply, ket_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (fun _ : Fin 1 => b)]
    · by_cases hzb : z = fun _ : Fin 1 => b
      · subst hzb; simp
      · have hne : z 0 ≠ b := fun h => hzb (funext fun i => by fin_cases i; exact h)
        simp [hzb, hne]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hseg1 : (instabilityQ2.segments ⟨1, by omega⟩).1 = pauliZ1.1 := rfl
  rw [hseg1, map_smul, map_add, toEuclideanCLM_kronecker_prodState,
    toEuclideanCLM_kronecker_prodState, map_one, one_apply_eq_self, one_apply_eq_self,
    hZket false, hZket true]
  have hen : (⟨1, by omega⟩ : Fin 2) ∈ singleRoundTwoAncilla.enabled := Finset.mem_univ _
  simp only [hen, ↓reduceIte, Bool.false_eq_true, one_smul, prodState_smul_left]
  have hblk : singleRoundTwoAncilla.block ⟨1, by omega⟩ = [.checker ⟨1, by decide⟩] := rfl
  have hproj : instabilityQ2.projectors ⟨1, by omega⟩ = pureState ketPlus1 := rfl
  rw [hblk, hproj, applyBlock_cons, applyBlock_nil, applyBlockOp_checker,
    map_smul, map_add, map_smul, toEuclideanCLM_checkerUnitary_prodState,
    toEuclideanCLM_checkerUnitary_prodState,
    (Pplus_on_ket false).1, (Pplus_on_ket false).2, (Pplus_on_ket true).1, (Pplus_on_ket true).2,
    toEuclideanCLM_ancillaBitFlip_ket, toEuclideanCLM_ancillaBitFlip_ket]
  have hu0 : Function.update (fun _ : Fin singleRoundTwoAncilla.ancillas => false)
      ⟨1, by decide⟩ (!false) = fun j : Fin singleRoundTwoAncilla.ancillas => j.1 == 1 := by
    ext j; fin_cases j <;> simp
  have hu1 : Function.update (fun j : Fin singleRoundTwoAncilla.ancillas => j.1 == 0)
      ⟨1, by decide⟩ (!(1 == 0)) = fun _ : Fin singleRoundTwoAncilla.ancillas => true := by
    ext j; fin_cases j <;> simp
  have hstate :
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) •
        (prodState ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • ketPlus1)
            (ket (fun _ : Fin singleRoundTwoAncilla.ancillas => false)) +
          prodState (((if false then (-1 : ℂ) else 1) *
              (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)) • ketMinus1)
            (ket (Function.update (fun _ : Fin singleRoundTwoAncilla.ancillas => false)
              ⟨1, by decide⟩ (!false))) +
          (-1 : ℂ) •
            (prodState ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • ketPlus1)
                (ket (fun j : Fin singleRoundTwoAncilla.ancillas => j.1 == 0)) +
              prodState (((if true then (-1 : ℂ) else 1) *
                  (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)) • ketMinus1)
                (ket (Function.update (fun j : Fin singleRoundTwoAncilla.ancillas => j.1 == 0)
                  ⟨1, by decide⟩
                  (!((⟨1, by decide⟩ : Fin singleRoundTwoAncilla.ancillas).1 == 0)))))) =
      ((1 : ℂ) * ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ))) •
        prodState ketPlus1 (ket (fun _ : Fin singleRoundTwoAncilla.ancillas => false)) +
      ((1 : ℂ) * ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ))) •
        prodState ketMinus1 (ket (fun j : Fin singleRoundTwoAncilla.ancillas => j.1 == 1)) +
      ((-1 : ℂ) * ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ))) •
        prodState ketPlus1 (ket (fun j : Fin singleRoundTwoAncilla.ancillas => j.1 == 0)) +
      ((1 : ℂ) * ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ))) •
        prodState ketMinus1 (ket (fun _ : Fin singleRoundTwoAncilla.ancillas => true)) := by
    rw [hu0, hu1]
    ext ⟨x, y⟩
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      prodState_apply, Bool.false_eq_true, ↓reduceIte]
    ring
  rw [hstate]
  exact readoutProb_four_branch 1 1 (-1) 1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) r

private theorem singleAncilla_round_prob_true {q n : ℕ} (Q : QuantumProgram q n) (i : Fin n) :
    readoutProb (singleAncillaRound i) (execFinalState (singleAncillaRound i) Q) (fun _ => true) =
      failProb Q i := by
  let I := singleAncillaRound i
  have hpre : execStateBefore I Q i =
      prodState (bareStateBefore Q i) (ket (zeroBits I.ancillas)) := by
    have hstep : ∀ k : ℕ, k ≤ i.1 →
        execStep I Q k = prodState (bareStep Q k) (ket (zeroBits I.ancillas)) := by
      intro k hk
      induction k with
      | zero => rw [bareStep_zero, execStep_zero]
      | succ k ih =>
        have hlt : k < n := by omega
        have hnot : (⟨k, hlt⟩ : Fin n) ∉ I.enabled := by
          simp only [I, singleAncillaRound, Finset.mem_singleton]
          intro heq
          have : k = i.1 := congrArg Fin.val heq
          omega
        rw [execStep_succ_of_lt I Q hlt, ih (by omega), toEuclideanCLM_kronecker_prodState,
          map_one, one_apply_eq_self]
        simp only [hnot, ↓reduceIte]
        rw [← bareStep_succ_of_le Q (by omega)]
    rw [execStateBefore_eq, hstep i.1 (le_refl _), toEuclideanCLM_kronecker_prodState,
      map_one, one_apply_eq_self, bareStateBefore_eq]
    have hcast : i.castSucc = ⟨i.1, Nat.lt_succ_of_le (Nat.le_of_lt i.2)⟩ := rfl
    rw [hcast, ← bareStep_succ_of_le Q (Nat.le_of_lt i.2)]
  have hafter : execStep I Q (i.1 + 1) =
      prodState (Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ)
        (Q.projectors i) (bareStateBefore Q i)) (ket (zeroBits I.ancillas)) +
      prodState (Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ)
        (1 - Q.projectors i) (bareStateBefore Q i)) (ket (fun _ : Fin I.ancillas => true)) := by
    rw [← execStateAfter_eq_execStep, execStateAfter_eq]
    have hen : i ∈ I.enabled := Finset.mem_singleton_self i
    simp only [hen, ↓reduceIte]
    rw [hpre]
    have hblk : I.block i = [.checker ⟨0, Nat.zero_lt_one⟩] := rfl
    rw [hblk, applyBlock_cons, applyBlock_nil, applyBlockOp_checker,
      toEuclideanCLM_checkerUnitary_prodState, toEuclideanCLM_ancillaBitFlip_ket]
    have hupd : Function.update (zeroBits I.ancillas) (⟨0, Nat.zero_lt_one⟩ : Fin I.ancillas)
        (!zeroBits I.ancillas ⟨0, Nat.zero_lt_one⟩) = fun _ : Fin I.ancillas => true := by
      ext j; fin_cases j; simp [zeroBits_apply]
    rw [hupd]
  have hfilt : (Finset.univ.filter fun p : (Fin q → Bool) × (Fin I.ancillas → Bool) =>
      restrictReadout I p.2 = fun _ => true) =
      (Finset.univ : Finset (Fin q → Bool)) ×ˢ {fun _ : Fin I.ancillas => true} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton]
    constructor
    · intro h; ext j
      have hj := congrFun h ⟨j, Finset.mem_univ _⟩
      rwa [restrictReadout_apply] at hj
    · intro h; subst h; ext ⟨j, _⟩; exact restrictReadout_apply _ _ _
  have hpost : ∀ k : ℕ, i.1 + 1 ≤ k → k ≤ n →
      readoutProb I (execStep I Q k) (fun _ => true) = failProb Q i := by
    intro k hk1 hk2
    have hprod_form : ∃ U : Matrix.unitaryGroup (Fin q → Bool) ℂ,
        execStep I Q k =
          Matrix.toEuclideanCLM (n := (Fin q → Bool) × (Fin I.ancillas → Bool)) (𝕜 := ℂ)
            (U.1 ⊗ₖ (1 : Matrix _ _ ℂ)) (execStep I Q (i.1 + 1)) := by
      induction k, hk1 using Nat.le_induction with
      | base =>
        exact ⟨1, by rw [OneMemClass.coe_one, Matrix.one_kronecker_one, map_one, one_apply_eq_self]⟩
      | succ m hm ih =>
        rcases ih (by omega) with ⟨U, hU⟩
        have hlt : m < n := by omega
        have hnot : (⟨m, hlt⟩ : Fin n) ∉ I.enabled := by
          simp only [I, singleAncillaRound, Finset.mem_singleton]
          intro heq
          have : m = i.1 := congrArg Fin.val heq
          omega
        refine ⟨Q.segments ⟨m, Nat.lt_succ_of_lt hlt⟩ * U, ?_⟩
        rw [execStep_succ_of_lt I Q hlt]
        simp only [hnot, ↓reduceIte]
        rw [hU]
        have hmul : ((Q.segments ⟨m, Nat.lt_succ_of_lt hlt⟩ * U).1 ⊗ₖ
            (1 : Matrix (Fin I.ancillas → Bool) (Fin I.ancillas → Bool) ℂ)) =
            ((Q.segments ⟨m, Nat.lt_succ_of_lt hlt⟩).1 ⊗ₖ (1 : Matrix _ _ ℂ)) *
              (U.1 ⊗ₖ (1 : Matrix _ _ ℂ)) := by
          rw [← Matrix.mul_kronecker_mul, mul_one]; rfl
        rw [hmul, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rcases hprod_form with ⟨U, hU⟩
    rw [hU, hafter, map_add, toEuclideanCLM_kronecker_prodState,
      toEuclideanCLM_kronecker_prodState, map_one, one_apply_eq_self, one_apply_eq_self,
      readoutProb_eq, hfilt, measureProb, Finset.sum_product_right, Finset.sum_singleton]
    have hne : (fun _ : Fin I.ancillas => true) ≠ zeroBits I.ancillas := by
      intro h; have := congrFun h ⟨0, Nat.zero_lt_one⟩; simp [zeroBits_apply] at this
    have hsq : ∑ x : Fin q → Bool,
        ‖(prodState (Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ) U.1
            (Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ)
              (Q.projectors i) (bareStateBefore Q i))) (ket (zeroBits I.ancillas)) +
          prodState (Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ) U.1
            (Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ)
              (1 - Q.projectors i) (bareStateBefore Q i)))
            (ket (fun _ : Fin I.ancillas => true))).ofLp (x, fun _ => true)‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ) U.1
          (Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ)
            (1 - Q.projectors i) (bareStateBefore Q i))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [prodState_apply, ket_apply, hne]
    rw [hsq, norm_toEuclideanCLM_unitary U.2, failProb_eq]
  have hfin_eq : readoutProb I (execFinalState I Q) (fun _ => true) =
      readoutProb I (execStep I Q n) (fun _ => true) := by
    rw [execFinalState_eq, readoutProb_eq, readoutProb_eq, hfilt, measureProb, measureProb,
      Finset.sum_product_right, Finset.sum_singleton,
      Finset.sum_product_right, Finset.sum_singleton]
    let v : EuclideanSpace ℂ (Fin q → Bool) :=
      WithLp.toLp 2 fun x => (execStep I Q n).ofLp (x, fun _ => true)
    have hlhs : ∑ x : Fin q → Bool,
        ‖(Matrix.toEuclideanCLM (n := (Fin q → Bool) × (Fin I.ancillas → Bool)) (𝕜 := ℂ)
          ((Q.segments ⟨n, Nat.lt_succ_self n⟩).1 ⊗ₖ
            (1 : Matrix (Fin I.ancillas → Bool) (Fin I.ancillas → Bool) ℂ))
          (execStep I Q n)).ofLp (x, fun _ => true)‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ)
          (Q.segments ⟨n, Nat.lt_succ_self n⟩).1 v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 2
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
        Matrix.one_apply, v]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.sum_eq_single (fun _ : Fin I.ancillas => true)]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs, norm_toEuclideanCLM_unitary (Q.segments _).2, EuclideanSpace.norm_sq_eq]
  rw [hfin_eq]
  exact hpost n i.2 (le_refl n)

/-- **Theorem `thm:instable` (Semantic Instability of `ListAll_η`, `main.tex:800-843`)**:
For `η = 1/2 > 0`, the programs `instabilityQ1` and `instabilityQ2` both satisfy the gap promise
and have distinct `ListAll_η` answers (`{0}` vs. `{0, 1}`), yet:
(i) under the single-round/2-ancillas instrumentation, their ancilla readout distributions are
    identically uniform (`1/4` on every readout), so for any number `k` of independent repetitions
    and any classical decoder `dec`, the output distributions on `Q₁` and `Q₂` coincide;
(ii) under the single-ancilla/2-rounds strategy, round `0` outputs `1` with probability `1/2` on
     both programs and round `1` outputs `1` with probability `0` on `Q₁` and `1` on `Q₂`, so
     declaring assertion `i` failing iff it triggers in at least one of `k` repetitions recovers
     `{0}` on `Q₁` and `{0, 1}` on `Q₂`, each with probability `1 - (1/2)^k` (for `k ≥ 1`). -/
theorem semantic_instability_listAll :
    ∃ (η : ℝ) (Q₁ Q₂ : QuantumProgram 1 2),
      0 < η ∧
      HasGapPromise Q₁ η ∧ HasGapPromise Q₂ η ∧
      listAllProb Q₁ η ≠ listAllProb Q₂ η ∧
      (∀ r : Readout singleRoundTwoAncilla,
        readoutProb singleRoundTwoAncilla (execFinalState singleRoundTwoAncilla Q₁) r = 1 / 4 ∧
        readoutProb singleRoundTwoAncilla (execFinalState singleRoundTwoAncilla Q₂) r = 1 / 4) ∧
      (∀ (k : ℕ) (dec : (Fin k → Readout singleRoundTwoAncilla) → Finset (Fin 2))
          (ans : Finset (Fin 2)),
        ∑ rs ∈ Finset.univ.filter (fun rs => dec rs = ans),
            (∏ j : Fin k, readoutProb singleRoundTwoAncilla
              (execFinalState singleRoundTwoAncilla Q₁) (rs j)) =
        ∑ rs ∈ Finset.univ.filter (fun rs => dec rs = ans),
            (∏ j : Fin k, readoutProb singleRoundTwoAncilla
              (execFinalState singleRoundTwoAncilla Q₂) (rs j))) ∧
      (readoutProb (singleAncillaTwoRounds.rounds 0)
          (execFinalState (singleAncillaTwoRounds.rounds 0) Q₁) (fun _ => true) = 1 / 2 ∧
        readoutProb (singleAncillaTwoRounds.rounds 1)
          (execFinalState (singleAncillaTwoRounds.rounds 1) Q₁) (fun _ => true) = 0 ∧
        readoutProb (singleAncillaTwoRounds.rounds 0)
          (execFinalState (singleAncillaTwoRounds.rounds 0) Q₂) (fun _ => true) = 1 / 2 ∧
        readoutProb (singleAncillaTwoRounds.rounds 1)
          (execFinalState (singleAncillaTwoRounds.rounds 1) Q₂) (fun _ => true) = 1) ∧
      (∀ k : ℕ,
        let pQ1_0 := readoutProb (singleAncillaTwoRounds.rounds 0)
          (execFinalState (singleAncillaTwoRounds.rounds 0) Q₁) (fun _ => true)
        let pQ1_1 := readoutProb (singleAncillaTwoRounds.rounds 1)
          (execFinalState (singleAncillaTwoRounds.rounds 1) Q₁) (fun _ => true)
        let pQ2_0 := readoutProb (singleAncillaTwoRounds.rounds 0)
          (execFinalState (singleAncillaTwoRounds.rounds 0) Q₂) (fun _ => true)
        let pQ2_1 := readoutProb (singleAncillaTwoRounds.rounds 1)
          (execFinalState (singleAncillaTwoRounds.rounds 1) Q₂) (fun _ => true)
        (1 - (1 - pQ1_0) ^ k) * (1 - pQ1_1) ^ k = 1 - (1 / 2 : ℝ) ^ k ∧
        (1 - (1 - pQ2_0) ^ k) * (1 - (1 - pQ2_1) ^ k) =
          if k = 0 then 0 else 1 - (1 / 2 : ℝ) ^ k) := by
  have hq10 : readoutProb (singleAncillaTwoRounds.rounds 0)
      (execFinalState (singleAncillaTwoRounds.rounds 0) instabilityQ1) (fun _ => true) = 1 / 2 := by
    change readoutProb (singleAncillaRound 0)
      (execFinalState (singleAncillaRound 0) instabilityQ1) (fun _ => true) = 1 / 2
    rw [singleAncilla_round_prob_true instabilityQ1 0, failProb_eq, instabilityQ1_bare.1]
    exact failProb_ketPlus_ket0
  have hq11 : readoutProb (singleAncillaTwoRounds.rounds 1)
      (execFinalState (singleAncillaTwoRounds.rounds 1) instabilityQ1) (fun _ => true) = 0 := by
    change readoutProb (singleAncillaRound 1)
      (execFinalState (singleAncillaRound 1) instabilityQ1) (fun _ => true) = 0
    rw [singleAncilla_round_prob_true instabilityQ1 1, failProb_eq, instabilityQ1_bare.2]
    exact failProb_ketPlus_ketPlus
  have hq20 : readoutProb (singleAncillaTwoRounds.rounds 0)
      (execFinalState (singleAncillaTwoRounds.rounds 0) instabilityQ2) (fun _ => true) = 1 / 2 := by
    change readoutProb (singleAncillaRound 0)
      (execFinalState (singleAncillaRound 0) instabilityQ2) (fun _ => true) = 1 / 2
    rw [singleAncilla_round_prob_true instabilityQ2 0, failProb_eq, instabilityQ2_bare.1]
    exact failProb_ketPlus_ket0
  have hq21 : readoutProb (singleAncillaTwoRounds.rounds 1)
      (execFinalState (singleAncillaTwoRounds.rounds 1) instabilityQ2) (fun _ => true) = 1 := by
    change readoutProb (singleAncillaRound 1)
      (execFinalState (singleAncillaRound 1) instabilityQ2) (fun _ => true) = 1
    rw [singleAncilla_round_prob_true instabilityQ2 1, failProb_eq, instabilityQ2_bare.2]
    exact failProb_ketMinus_ketPlus
  refine ⟨1 / 2, instabilityQ1, instabilityQ2, by norm_num,
    instability_example_facts.1, instability_example_facts.2.1, ?_, ?_, ?_,
    ⟨hq10, hq11, hq20, hq21⟩, ?_⟩
  · rw [instability_example_facts.2.2.1, instability_example_facts.2.2.2]
    intro h
    have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by rw [h]; simp
    simp at h1
  · intro r
    exact ⟨singleRoundTwoAncilla_readoutProb_Q1 r, singleRoundTwoAncilla_readoutProb_Q2 r⟩
  · intro k dec ans
    refine Finset.sum_congr rfl fun rs _ => Finset.prod_congr rfl fun j _ => ?_
    rw [singleRoundTwoAncilla_readoutProb_Q1 (rs j), singleRoundTwoAncilla_readoutProb_Q2 (rs j)]
  · intro k
    dsimp only
    rw [hq10, hq11, hq20, hq21]
    constructor
    · norm_num
    · cases k with
      | zero => norm_num
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, sub_self, zero_pow (Nat.succ_ne_zero k),
          sub_zero, mul_one]
        norm_num

end Papers.arxiv_2607_11665
