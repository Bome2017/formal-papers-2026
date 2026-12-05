module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Bartusek, Eli Goldin, "A Note on
   Boosting Uncloneable Encryption in Microcrypt", arXiv:2605.27647,
   https://arxiv.org/abs/2605.27647. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27647.ExpandedSchemeDQRE
public import Papers.arxiv_2605_27647.SlotHybridCompiler
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Slot-Wrapping Gadgets for Expanded-Scheme Hybrids

This module provides reusable channel-level dephasing, prefix-lifting, and single-slot extraction /
reinsertion gadgets shared between **Step B of Theorem 3.7** (`ExpandedSchemeINDCPA.lean`) and the
normal-form pseudorandomness hybrid of **Corollary 3.8** (`NormalFormExpansion.lean`).

## Main definitions

* `wireOnRight`: lifts a channel `Φ : CPTPChannel (Fin a → Bool) (Fin b → Bool)` to act on the
  right register of `Fin (pref + a) → Bool`.
* `liftLeftEquiv`: wire bijection `(pref, (q, rest)) ≃ (q, (pref, rest))`.
* `slotWrapOne`, `hybWrapProg`: per-slot and full-vector two-label wrappers for the `ℓ_dk¹`-step
  hybrid.
* `targetSlotSplit`, `extractSlotRight`, `reinsertSlotRight`, `extractSlotWrapProg`,
  `reinsertSlotWrapProg`: target-slot splitter and joiner compatible with
  `SlotHybridCompiler.slotHybridAdv`.

## Main results

* `comp_dephase_eq_of_basisState`: two channels agreeing on all computational basis states agree
  after `QProg.dephase`.
* `eval_hybWrapProg_zero_encodeBoth`: `k = 0` of `hybWrapProg` on `DQRE.encodeBothLabelsProg`
  equals `encWrapLabelsProg` on `DQRE.encodeCoreProg`.
* `eval_reinsert_oracle_extract`: `reinsertSlotWrapProg ∘ classicalOracleStep O ∘
  extractSlotWrapProg` reproduces `hybWrapProg ... j` on the left oracle and
  `hybWrapProg ... (j + 1)` on the right oracle.

## References

* J. Bartusek and E. Goldin, *A Note on Boosting Uncloneable Encryption in Microcrypt*,
  arXiv:2605.27647, Section 3 (Theorem 3.7, Corollary 3.8).
-/

namespace Papers.arxiv_2605_27647

open scoped Matrix ComplexOrder BigOperators NNReal ENNReal Kronecker
open Matrix Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability QuantumEncScheme

public section

private theorem reindex_comp_symm {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    (CPTPChannel.reindex e).comp (CPTPChannel.reindex e.symm) = CPTPChannel.id := by
  apply CPTPChannel.ext; ext M p q
  simp [CPTPChannel.comp_toLinearMap, CPTPChannel.reindex_toLinearMap_apply,
    CPTPChannel.id_toLinearMap]

private theorem reindex_symm_comp {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    (CPTPChannel.reindex e.symm).comp (CPTPChannel.reindex e) = CPTPChannel.id := by
  apply CPTPChannel.ext; ext M p q
  simp [CPTPChannel.comp_toLinearMap, CPTPChannel.reindex_toLinearMap_apply,
    CPTPChannel.id_toLinearMap]

/-! ### Channel-Level `wireOnRight`, Dephasing, and Prefix-Lifting Helpers -/

/-- Lift a channel `Φ` on `a → b` qubits to act on the right register of `pref + a → pref + b`
qubits, leaving the left `pref` qubits untouched. -/
noncomputable def wireOnRight (pref : ℕ) {a b : ℕ}
    (Φ : CPTPChannel (Fin a → Bool) (Fin b → Bool)) :
    CPTPChannel (Fin (pref + a) → Bool) (Fin (pref + b) → Bool) :=
  (CPTPChannel.reindex (splitBitsEquiv pref b).symm).comp
    ((CPTPChannel.onRight (Fin pref → Bool) Φ).comp
      (CPTPChannel.reindex (splitBitsEquiv pref a)))

/-- `((QProg.id pref).tensor Q).eval` equals `wireOnRight pref Q.eval`. -/
theorem eval_id_tensor_eq_wireOnRight (pref : ℕ) {a b : ℕ} (Q : QProg a b) :
    ((QProg.id pref).tensor Q).eval = wireOnRight pref Q.eval := by
  dsimp only [wireOnRight]
  rw [QProg.eval_tensor, QProg.eval_id, CPTPChannel.tensor_id_left]

/-- Composition of `wireOnRight` channels. -/
theorem wireOnRight_comp (pref : ℕ) {a b c : ℕ}
    (Ψ : CPTPChannel (Fin b → Bool) (Fin c → Bool))
    (Φ : CPTPChannel (Fin a → Bool) (Fin b → Bool)) :
    (wireOnRight pref Ψ).comp (wireOnRight pref Φ) = wireOnRight pref (Ψ.comp Φ) := by
  dsimp only [wireOnRight]
  have hassoc :
      ((CPTPChannel.reindex (splitBitsEquiv pref c).symm).comp
        ((CPTPChannel.onRight (Fin pref → Bool) Ψ).comp
          (CPTPChannel.reindex (splitBitsEquiv pref b)))).comp
        ((CPTPChannel.reindex (splitBitsEquiv pref b).symm).comp
          ((CPTPChannel.onRight (Fin pref → Bool) Φ).comp
            (CPTPChannel.reindex (splitBitsEquiv pref a)))) =
      (CPTPChannel.reindex (splitBitsEquiv pref c).symm).comp
        (((CPTPChannel.onRight (Fin pref → Bool) Ψ).comp
          (((CPTPChannel.reindex (splitBitsEquiv pref b)).comp
            (CPTPChannel.reindex (splitBitsEquiv pref b).symm)).comp
            (CPTPChannel.onRight (Fin pref → Bool) Φ))).comp
          (CPTPChannel.reindex (splitBitsEquiv pref a))) := by
    simp only [CPTPChannel.comp_assoc]
  rw [hassoc, reindex_comp_symm, CPTPChannel.id_comp, ← CPTPChannel.tensor_id_left,
    ← CPTPChannel.tensor_id_left, ← CPTPChannel.tensor_comp, CPTPChannel.id_comp,
    CPTPChannel.tensor_id_left]

/-- Two CPTP channels that agree on every computational basis state agree after `QProg.dephase`. -/
theorem comp_dephase_eq_of_basisState {w : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (Φ Ψ : CPTPChannel (Fin w → Bool) α)
    (h : ∀ x : Fin w → Bool, Φ.applyState (basisState x) = Ψ.applyState (basisState x)) :
    Φ.comp (QProg.dephase w).eval = Ψ.comp (QProg.dephase w).eval := by
  apply CPTPChannel.ext; ext M a b
  have hdeph : (QProg.dephase w).eval.toLinearMap M =
      ∑ x : Fin w → Bool, M x x • (basisState x).mat := by
    ext p q
    simp only [QProg.eval_dephase, CPTPChannel.measureAndApply_toLinearMap_apply,
      CPTPChannel.id_toLinearMap, LinearMap.id_apply, classicalDensityBranch_apply, id_eq,
      basisState_mat_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun x _ => by split_ifs with hx <;> simp [hx]
  simp only [CPTPChannel.comp_toLinearMap, LinearMap.comp_apply, hdeph, map_sum, map_smul,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx := congrArg (fun ρ => ρ.mat a b) (h x)
  simp only [CPTPChannel.applyState_mat] at hx
  rw [hx]

/-- `QProg.dephase` is idempotent on `eval`. -/
theorem eval_dephase_comp_dephase (w : ℕ) :
    (QProg.dephase w).eval.comp (QProg.dephase w).eval = (QProg.dephase w).eval := by
  apply CPTPChannel.ext; ext M p q
  simp only [CPTPChannel.comp_toLinearMap, LinearMap.comp_apply, QProg.eval_dephase,
    CPTPChannel.measureAndApply_toLinearMap_apply, CPTPChannel.id_toLinearMap, LinearMap.id_apply,
    classicalDensityBranch_apply, id_eq]
  by_cases hpq : p = q
  · subst hpq
    rw [Finset.sum_eq_single p, Finset.sum_eq_single p]
    · simp only [and_self, ↓reduceIte]
    · intro x _ hx; simp [Ne.symm hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x _ hx; simp [Ne.symm hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro x _; by_cases h : p = x
      · subst h; simp [Ne.symm hpq]
      · simp [h]
    · intro x _; by_cases h : p = x
      · subst h; simp [Ne.symm hpq]
      · simp [h]

/-- Tensor product of two `QProg.dephase` channels equals `QProg.dephase (a + b)`. -/
theorem eval_dephase_tensor_dephase (a b : ℕ) :
    ((QProg.dephase a).tensor (QProg.dephase b)).eval = (QProg.dephase (a + b)).eval := by
  apply CPTPChannel.ext; ext M p q
  simp only [QProg.eval_tensor, QProg.eval_dephase, CPTPChannel.tensor_eq,
    CPTPChannel.comp_toLinearMap, LinearMap.comp_apply, CPTPChannel.reindex_toLinearMap_apply,
    CPTPChannel.onLeft_toLinearMap_apply, CPTPChannel.onRight_toLinearMap_apply,
    CPTPChannel.measureAndApply_toLinearMap_apply, CPTPChannel.id_toLinearMap, LinearMap.id_apply,
    classicalDensityBranch_apply, id_eq, Equiv.symm_symm, Matrix.of_apply,
    splitBitsEquiv_symm_apply]
  by_cases hpq : p = q
  · subst hpq
    have hsp : appendBits (splitBitsEquiv a b p).1 (splitBitsEquiv a b p).2 = p := by
      rw [← splitBitsEquiv_symm_apply]; exact (splitBitsEquiv a b).symm_apply_apply p
    rw [Finset.sum_eq_single (splitBitsEquiv a b p).2,
      Finset.sum_eq_single (splitBitsEquiv a b p).1, Finset.sum_eq_single p]
    · simp [hsp]
    · intro x _ hx; simp [Ne.symm hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x _ hx; simp [Ne.symm hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro y _ hy; simp [Ne.symm hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · have hne : (splitBitsEquiv a b p).1 ≠ (splitBitsEquiv a b q).1 ∨
        (splitBitsEquiv a b p).2 ≠ (splitBitsEquiv a b q).2 := by
      by_contra h
      have h1 : (splitBitsEquiv a b p).1 = (splitBitsEquiv a b q).1 := by
        by_contra hc; exact h (Or.inl hc)
      have h2 : (splitBitsEquiv a b p).2 = (splitBitsEquiv a b q).2 := by
        by_contra hc; exact h (Or.inr hc)
      exact hpq ((splitBitsEquiv a b).injective (Prod.ext h1 h2))
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro x _; by_cases h : p = x
      · subst h; simp [Ne.symm hpq]
      · simp [h]
    · intro y _
      rcases hne with h1 | h2
      · by_cases hy : (splitBitsEquiv a b p).2 = y ∧ (splitBitsEquiv a b q).2 = y
        · simp only [hy.1, hy.2, and_self, ↓reduceIte]
          exact Finset.sum_eq_zero fun x _ => by
            by_cases hx : (splitBitsEquiv a b p).1 = x
            · subst hx; simp [Ne.symm h1]
            · simp [hx]
        · simp [hy]
      · by_cases hy : (splitBitsEquiv a b p).2 = y
        · subst hy; simp [Ne.symm h2]
        · simp [hy]

/-- `foldTensor k (fun _ => QProg.dephase w)` equals `QProg.dephase (k * w)` on `eval`. -/
theorem eval_foldTensor_dephase (k w : ℕ) :
    (QProg.foldTensor k fun _ => QProg.dephase w).eval = (QProg.dephase (k * w)).eval := by
  rw [QProg.eval_foldTensor_eq_foldTensorChannel]
  induction k with
  | zero =>
    rw [foldTensorChannel_zero]
    have : Subsingleton (Fin (0 * w) → Bool) :=
      ⟨fun f g => funext fun i => absurd i.isLt (by simp)⟩
    apply CPTPChannel.ext; ext M p q
    have hpq : p = q := Subsingleton.elim _ _
    subst hpq
    simp only [CPTPChannel.reindex_toLinearMap_apply, QProg.eval_dephase,
      CPTPChannel.measureAndApply_toLinearMap_apply, CPTPChannel.id_toLinearMap,
      LinearMap.id_apply, classicalDensityBranch_apply, id_eq]
    rw [Finset.sum_eq_single p]
    · simp [Subsingleton.elim ((bitEquiv _).symm p) p]
    · intro x _ hx; exact absurd (Subsingleton.elim x p) hx
    · intro hm; exact absurd (Finset.mem_univ _) hm
  | succ k ih =>
    rw [foldTensorChannel_succ, ih]
    have hten : ((CPTPChannel.reindex (splitBitsEquiv (k * w) w).symm).comp
        (((QProg.dephase (k * w)).eval.tensor (QProg.dephase w).eval).comp
          (CPTPChannel.reindex (splitBitsEquiv (k * w) w)))) =
        (QProg.dephase (k * w + w)).eval := by
      rw [← QProg.eval_tensor, eval_dephase_tensor_dephase]
    have hassoc :
        (CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k w).symm))).comp
          ((CPTPChannel.reindex (splitBitsEquiv (k * w) w).symm).comp
            ((((QProg.dephase (k * w)).eval.tensor (QProg.dephase w).eval).comp
              ((CPTPChannel.reindex (splitBitsEquiv (k * w) w)).comp
                (CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k w)))))))) =
        (CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k w).symm))).comp
          (((CPTPChannel.reindex (splitBitsEquiv (k * w) w).symm).comp
            (((QProg.dephase (k * w)).eval.tensor (QProg.dephase w).eval).comp
              (CPTPChannel.reindex (splitBitsEquiv (k * w) w)))).comp
            (CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k w))))) := by
      simp only [CPTPChannel.comp_assoc]
    rw [hassoc, hten]
    apply CPTPChannel.ext; ext M p q
    simp only [CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
      CPTPChannel.reindex_toLinearMap_apply, QProg.eval_dephase,
      CPTPChannel.measureAndApply_toLinearMap_apply, CPTPChannel.id_toLinearMap,
      LinearMap.id_apply, classicalDensityBranch_apply, id_eq]
    let e := bitEquiv (finCongr (Nat.succ_mul k w))
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hinv : (bitEquiv (finCongr (Nat.succ_mul k w).symm)).symm = e := by
      ext z i
      simp only [e, bitEquiv_symm_apply, bitEquiv_apply]
      exact congrArg z (Fin.ext rfl)
    rw [hinv]
    simp only [e.apply_eq_iff_eq]
    have he1 : (bitEquiv (finCongr (Nat.succ_mul k w))).symm (e p) = p := e.symm_apply_apply p
    have he2 : (bitEquiv (finCongr (Nat.succ_mul k w))).symm (e q) = q := e.symm_apply_apply q
    rw [he1, he2]

/-- `QProg.discard` absorbs a preceding `QProg.dephase`. -/
theorem eval_discard_comp_dephase (w : ℕ) :
    (QProg.discard w).eval.comp (QProg.dephase w).eval = (QProg.discard w).eval := by
  apply CPTPChannel.ext_of_applyState; intro ρ
  rw [CPTPChannel.comp_applyState, QProg.eval_discard_applyState, QProg.eval_discard_applyState]

/-- `classicalOracleStep O` acting on `joinState (basisState x) ρ` produces `joinState (O x) ρ`. -/
theorem classicalOracleStep_applyState_joinState_basisState {qIn qOut st : ℕ}
    (O : (Fin qIn → Bool) → QubitState qOut)
    (x : Fin qIn → Bool) (ρ : QubitState st) :
    (classicalOracleStep (stateQ := st) O).applyState (joinState (basisState x) ρ) =
      joinState (O x) ρ := by
  apply DensityState.ext; ext p q
  simp only [CPTPChannel.applyState_mat, classicalOracleStep_toLinearMap_apply, joinState_mat,
    submatrix_apply, kroneckerMap_apply, basisState_mat_apply, splitBitsEquiv_appendBits]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [hy]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Wire bijection lifting `q` past `pref`: `(pref, (q, rest)) ↦ (q, (pref, rest))`. -/
def liftLeftEquiv (pref q rest : ℕ) :
    Fin (pref + (q + rest)) ≃ Fin (q + (pref + rest)) :=
  let e1 := finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)
  let e2 : Fin pref ⊕ (Fin q ⊕ Fin rest) ≃ Fin q ⊕ (Fin pref ⊕ Fin rest) :=
    { toFun
        | Sum.inl p => Sum.inr (Sum.inl p)
        | Sum.inr (Sum.inl x) => Sum.inl x
        | Sum.inr (Sum.inr r) => Sum.inr (Sum.inr r)
      invFun
        | Sum.inl x => Sum.inr (Sum.inl x)
        | Sum.inr (Sum.inl p) => Sum.inl p
        | Sum.inr (Sum.inr r) => Sum.inr (Sum.inr r)
      left_inv := fun z => by rcases z with p | (x | r) <;> rfl
      right_inv := fun z => by rcases z with x | (p | r) <;> rfl }
  let e3 := (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  (e1.trans e2).trans e3

/-- Conjugating `classicalOracleStep O` by `liftLeftEquiv` equals `wireOnRight pref` of
`classicalOracleStep O`. -/
theorem classicalOracleStep_conj_liftLeftEquiv {pref qIn qOut rest : ℕ}
    (O : (Fin qIn → Bool) → QubitState qOut) :
    (QProg.reindex (liftLeftEquiv pref qOut rest).symm).eval.comp
      ((classicalOracleStep (stateQ := pref + rest) O).comp
        (QProg.reindex (liftLeftEquiv pref qIn rest)).eval) =
      wireOnRight pref (classicalOracleStep (stateQ := rest) O) := by
  apply CPTPChannel.ext; ext M p q
  simp only [wireOnRight, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply, QProg.eval_reindex,
    CPTPChannel.reindex_toLinearMap_apply, classicalOracleStep_toLinearMap_apply,
    CPTPChannel.onRight_toLinearMap_apply, Equiv.symm_symm, Matrix.of_apply,
    splitBitsEquiv_symm_apply]
  have hL : ∀ z : Fin (pref + (qOut + rest)) → Bool,
      let w := bitEquiv (liftLeftEquiv pref qOut rest) z
      (splitBitsEquiv qOut (pref + rest) w).1 =
        (splitBitsEquiv qOut rest (splitBitsEquiv pref (qOut + rest) z).2).1 ∧
      (splitBitsEquiv pref rest (splitBitsEquiv qOut (pref + rest) w).2).1 =
        (splitBitsEquiv pref (qOut + rest) z).1 ∧
      (splitBitsEquiv pref rest (splitBitsEquiv qOut (pref + rest) w).2).2 =
        (splitBitsEquiv qOut rest (splitBitsEquiv pref (qOut + rest) z).2).2 := fun z => by
    refine ⟨?_, ?_, ?_⟩ <;> ext i <;>
      simp [bitEquiv_apply, liftLeftEquiv, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  have hR : ∀ (x : Fin qIn → Bool) (y : Fin (pref + rest) → Bool),
      (bitEquiv (liftLeftEquiv pref qIn rest)).symm (appendBits x y) =
        appendBits (splitBitsEquiv pref rest y).1
          (appendBits x (splitBitsEquiv pref rest y).2) := fun x y => by
    ext i
    rw [bitEquiv_symm_apply]
    revert i
    refine Fin.addCases (fun a => ?_) (Fin.addCases (fun b => ?_) (fun c => ?_))
    · simp [liftLeftEquiv, appendBits_fst, appendBits_snd,
        finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    · simp [liftLeftEquiv, appendBits_fst, appendBits_snd, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left]
    · simp [liftLeftEquiv, appendBits_snd, finSumFinEquiv_symm_apply_natAdd,
        finSumFinEquiv_apply_right]
  have hbe : (bitEquiv (liftLeftEquiv pref qOut rest).symm).symm =
      bitEquiv (liftLeftEquiv pref qOut rest) := by
    ext z i; simp [bitEquiv_symm_apply, bitEquiv_apply]
  rw [hbe]
  rcases hL p with ⟨hp1, hp2, hp3⟩
  rcases hL q with ⟨hq1, hq2, hq3⟩
  rw [hp1, hq1]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hR, hR, hp2, hp3, hq2, hq3]

/-- Fixing parameter `p` on `(reindex liftPrefixEquiv).comp ((id pref).tensor Q)` equals
`wireOnRight pref (Q.fixParam p).eval`. -/
theorem eval_liftPrefix_comp_tensor_fixParam {a b pref c d : ℕ}
    (p : Fin (a + b) → Bool) (Q : QProg ((a + b) + c) d) :
    (((QProg.reindex (liftPrefixEquiv a b pref c)).comp
      ((QProg.id pref).tensor Q)).fixParam p).eval =
      wireOnRight pref (Q.fixParam p).eval := by
  have hprep_lm : ∀ (M : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ),
      (QProg.prepareBitsFixed p).eval.toLinearMap M =
        M (fun _ => false) (fun _ => false) • (basisState p).mat := by
    intro M
    have hM : M = M (fun _ => false) (fun _ => false) • (zeroState 0).mat := by
      ext x y
      have hx : x = fun _ => false := Subsingleton.elim _ _
      have hy : y = fun _ => false := Subsingleton.elim _ _
      subst hx; subst hy
      simp [zeroState_eq, basisState_mat_apply]
    have h0 : (QProg.prepareBitsFixed p).eval.toLinearMap (zeroState 0).mat = (basisState p).mat :=
      by simpa only [CPTPChannel.applyState_mat] using
        congrArg DensityState.mat (QProg.eval_prepareBitsFixed p)
    calc (QProg.prepareBitsFixed p).eval.toLinearMap M
        = (QProg.prepareBitsFixed p).eval.toLinearMap
            (M (fun _ => false) (fun _ => false) • (zeroState 0).mat) := by rw [← hM]
      _ = M (fun _ => false) (fun _ => false) • (basisState p).mat := by rw [map_smul, h0]
  have hLmat : ∀ (m : ℕ) (M : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
      (x y : Fin ((a + b) + m) → Bool),
      ((QProg.prepareBitsFixed p).tensor (QProg.id m)).eval.toLinearMap
        ((CPTPChannel.reindex (bitEquiv (finCongr (Nat.zero_add m).symm))).toLinearMap M) x y =
      (basisState p).mat (splitBitsEquiv (a + b) m x).1 (splitBitsEquiv (a + b) m y).1 *
        M (splitBitsEquiv (a + b) m x).2 (splitBitsEquiv (a + b) m y).2 := by
    intro m M x y
    simp only [QProg.eval_tensor, QProg.eval_id, CPTPChannel.tensor_id_right,
      CPTPChannel.comp_toLinearMap, LinearMap.comp_apply, CPTPChannel.reindex_toLinearMap_apply,
      CPTPChannel.onLeft_toLinearMap_apply, hprep_lm, Matrix.smul_apply, smul_eq_mul,
      Equiv.symm_symm, Matrix.of_apply]
    have h1 : ∀ z : Fin m → Bool,
        (bitEquiv (finCongr (Nat.zero_add m).symm)).symm
          ((splitBitsEquiv 0 m).symm (fun _ => false, z)) = z := fun z => by
      ext i
      simp only [bitEquiv_symm_apply, splitBitsEquiv_symm_apply, appendBits_apply]
      have hge : ¬((finCongr (Nat.zero_add m).symm) i).val < 0 := by omega
      simp only [hge, ↓reduceDIte]
      exact congrArg z (Fin.ext (by simp))
    rw [h1, h1, mul_comm]
  have hprep : (QProg.reindex (liftPrefixEquiv a b pref c)).eval.comp
      (((QProg.prepareBitsFixed p).tensor (QProg.id (pref + c))).eval.comp
        (QProg.reindex (finCongr (Nat.zero_add (pref + c)).symm)).eval) =
      wireOnRight pref
        (((QProg.prepareBitsFixed p).tensor (QProg.id c)).eval.comp
          (QProg.reindex (finCongr (Nat.zero_add c).symm)).eval) := by
    apply CPTPChannel.ext; ext M u v
    simp only [wireOnRight, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply, QProg.eval_reindex,
      CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.onRight_toLinearMap_apply,
      Equiv.symm_symm]
    rw [hLmat (pref + c), hLmat c]
    simp only [Matrix.of_apply, splitBitsEquiv_symm_apply]
    have hR : ∀ z : Fin (pref + ((a + b) + c)) → Bool,
        let w := (bitEquiv (liftPrefixEquiv a b pref c)).symm z
        (splitBitsEquiv (a + b) (pref + c) w).1 =
          (splitBitsEquiv (a + b) c (splitBitsEquiv pref ((a + b) + c) z).2).1 ∧
        (splitBitsEquiv (a + b) (pref + c) w).2 =
          appendBits (splitBitsEquiv pref ((a + b) + c) z).1
            (splitBitsEquiv (a + b) c (splitBitsEquiv pref ((a + b) + c) z).2).2 := fun z => by
      let z1 := (splitBitsEquiv pref ((a + b) + c) z).1
      let z2 := (splitBitsEquiv (a + b) c (splitBitsEquiv pref ((a + b) + c) z).2).1
      let z3 := (splitBitsEquiv (a + b) c (splitBitsEquiv pref ((a + b) + c) z).2).2
      have hbasis := eval_reindex_liftPrefixEquiv_joinState (a := a) (b := b) (pref := pref)
        (c := c) (basisState z2) (basisState z1) (basisState z3)
      simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, joinState_basisState] at hbasis
      have hbit : (bitEquiv (liftPrefixEquiv a b pref c)) (appendBits z2 (appendBits z1 z3)) =
          appendBits z1 (appendBits z2 z3) := by
        have hmat := congrArg (fun ρ => ρ.mat (appendBits z1 (appendBits z2 z3))
          (appendBits z1 (appendBits z2 z3))) hbasis
        simp only [reindexState_mat, submatrix_apply, basisState_mat_apply, and_self,
          ↓reduceIte] at hmat
        have hne : ((1 : ℂ) ≠ 0) := one_ne_zero
        by_contra hneq
        have hne' : (bitEquiv (liftPrefixEquiv a b pref c)).symm
            (appendBits z1 (appendBits z2 z3)) ≠ appendBits z2 (appendBits z1 z3) := by
          intro heq
          exact hneq (by rw [← heq, Equiv.apply_symm_apply])
        simp only [hne', ↓reduceIte] at hmat
        exact hne hmat.symm
      have hz_eq : appendBits z1 (appendBits z2 z3) = z := by
        dsimp only [z1, z2, z3]
        have h23 : appendBits (splitBitsEquiv (a + b) c (splitBitsEquiv pref ((a + b) + c) z).2).1
            (splitBitsEquiv (a + b) c (splitBitsEquiv pref ((a + b) + c) z).2).2 =
            (splitBitsEquiv pref ((a + b) + c) z).2 := by
          rw [← splitBitsEquiv_symm_apply]; exact (splitBitsEquiv (a + b) c).symm_apply_apply _
        rw [h23, ← splitBitsEquiv_symm_apply]
        exact (splitBitsEquiv pref ((a + b) + c)).symm_apply_apply z
      have hw : (bitEquiv (liftPrefixEquiv a b pref c)).symm z =
          appendBits z2 (appendBits z1 z3) := by
        rw [← hz_eq, ← hbit, Equiv.symm_apply_apply]
      dsimp only
      rw [hw, splitBitsEquiv_appendBits]
      exact ⟨rfl, rfl⟩
    rcases hR u with ⟨hu1, hu2⟩
    rcases hR v with ⟨hv1, hv2⟩
    rw [hu1, hu2, hv1, hv2]
  rw [QProg.fixParam_eq, QProg.fixParam_eq]
  simp only [QProg.eval_comp, eval_id_tensor_eq_wireOnRight]
  have hassoc :
      (((wireOnRight pref Q.eval).comp (QProg.reindex (liftPrefixEquiv a b pref c)).eval).comp
        ((QProg.prepareBitsFixed p).tensor (QProg.id (pref + c))).eval).comp
        (QProg.reindex (finCongr (Nat.zero_add (pref + c)).symm)).eval =
      (wireOnRight pref Q.eval).comp
        ((QProg.reindex (liftPrefixEquiv a b pref c)).eval.comp
          (((QProg.prepareBitsFixed p).tensor (QProg.id (pref + c))).eval.comp
            (QProg.reindex (finCongr (Nat.zero_add (pref + c)).symm)).eval)) := by
    simp only [CPTPChannel.comp_assoc]
  rw [hassoc, hprep, wireOnRight_comp, CPTPChannel.comp_assoc]

/-- Composition of two `foldTensorChannel`s equals `foldTensorChannel` of the pointwise
compositions. -/
theorem foldTensorChannel_comp {a b c : ℕ} (k : ℕ)
    (Φ : Fin k → CPTPChannel (Fin a → Bool) (Fin b → Bool))
    (Ψ : Fin k → CPTPChannel (Fin b → Bool) (Fin c → Bool)) :
    (foldTensorChannel k Ψ).comp (foldTensorChannel k Φ) =
      foldTensorChannel k (fun i => (Ψ i).comp (Φ i)) := by
  induction k with
  | zero =>
    rw [foldTensorChannel_zero, foldTensorChannel_zero, foldTensorChannel_zero]
    have : Subsingleton (Fin (0 * a) → Bool) :=
      ⟨fun f g => funext fun i => absurd i.isLt (by simp)⟩
    apply CPTPChannel.ext; ext M u v
    simp only [CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
      CPTPChannel.reindex_toLinearMap_apply]
    congr 1 <;> exact Subsingleton.elim _ _
  | succ k ih =>
    rw [foldTensorChannel_succ, foldTensorChannel_succ, foldTensorChannel_succ]
    have h1 : (CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k b)))).comp
        (CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k b).symm))) = CPTPChannel.id := by
      have he : bitEquiv (finCongr (Nat.succ_mul k b).symm) =
          (bitEquiv (finCongr (Nat.succ_mul k b))).symm := by
        ext z i
        simp only [bitEquiv_apply, bitEquiv_symm_apply]
        exact congrArg z (Fin.ext rfl)
      rw [he, reindex_comp_symm]
    have hassoc :
        ((CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k c).symm))).comp
          ((CPTPChannel.reindex (splitBitsEquiv (k * c) c).symm).comp
            (((foldTensorChannel k (fun i => Ψ i.castSucc)).tensor (Ψ (Fin.last k))).comp
              ((CPTPChannel.reindex (splitBitsEquiv (k * b) b)).comp
                (CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k b)))))))).comp
          ((CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k b).symm))).comp
            ((CPTPChannel.reindex (splitBitsEquiv (k * b) b).symm).comp
              (((foldTensorChannel k (fun i => Φ i.castSucc)).tensor (Φ (Fin.last k))).comp
                ((CPTPChannel.reindex (splitBitsEquiv (k * a) a)).comp
                  (CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k a)))))))) =
        (CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k c).symm))).comp
          ((CPTPChannel.reindex (splitBitsEquiv (k * c) c).symm).comp
            ((((foldTensorChannel k (fun i => Ψ i.castSucc)).tensor (Ψ (Fin.last k))).comp
              (((CPTPChannel.reindex (splitBitsEquiv (k * b) b)).comp
                (((CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k b)))).comp
                  (CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k b).symm)))).comp
                  (CPTPChannel.reindex (splitBitsEquiv (k * b) b).symm))).comp
                ((foldTensorChannel k (fun i => Φ i.castSucc)).tensor (Φ (Fin.last k))))).comp
              ((CPTPChannel.reindex (splitBitsEquiv (k * a) a)).comp
                (CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k a))))))) := by
      simp only [CPTPChannel.comp_assoc]
    rw [hassoc, h1, CPTPChannel.id_comp, reindex_comp_symm, CPTPChannel.id_comp,
      ← CPTPChannel.tensor_comp, ih]

/-! ### Per-Slot Wrapper, `hybWrapProg`, and Bridge to `encWrapLabelsProg` -/

/-- Prepare `zeroState w` from a `0`-qubit wire (`QProg 0 w`). -/
def prepareZeros (w : ℕ) : QProg 0 w :=
  (QProg.appendZero 0 w).comp (QProg.reindex (finCongr (Nat.zero_add w)))

/-- Exact gate cost of `prepareZeros w`. -/
theorem cost_prepareZeros (w : ℕ) : (prepareZeros w).cost = 2 * w := by
  simp only [prepareZeros, QProg.cost_comp, QProg.cost_appendZero, QProg.cost_reindex]; omega

/-- Evaluating `prepareZeros w` on `zeroState 0` produces `zeroState w`. -/
theorem eval_prepareZeros (w : ℕ) :
    (prepareZeros w).eval.applyState (zeroState 0) = zeroState w := by
  simp only [prepareZeros, QProg.eval_comp, CPTPChannel.comp_applyState,
    QProg.eval_appendZero_applyState]
  apply DensityState.ext; ext a b
  simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
    submatrix_apply, joinState_mat, kroneckerMap_apply, zeroState_eq, basisState_mat_apply]
  have h1 : ∀ z : Fin w → Bool,
      (splitBitsEquiv 0 w ((bitEquiv (finCongr (Nat.zero_add w))).symm z)).1 =
        fun _ => false := fun _ => Subsingleton.elim _ _
  have h2 : ∀ z : Fin w → Bool,
      (splitBitsEquiv 0 w ((bitEquiv (finCongr (Nat.zero_add w))).symm z)).2 = z := fun z => by
    ext i; simp only [splitBitsEquiv_snd, bitEquiv_symm_apply]
    exact congrArg z (Fin.ext (by simp))
  rw [h1 a, h1 b, h2 a, h2 b]; simp

/-- Single-slot two-label encryption program (`cL + cL → ctW + ctW`): encrypts the active label
`b` under `ek_b`, and encrypts either the real inactive label (`realInact = true`) or `0^{cL}`
(`realInact = false`) under `ek_{!b}`, dephasing inputs first. -/
@[expose]
def slotWrapOne (S_lab : QuantumEncScheme) (n : ℕ) (b : Bool) (realInact : Bool)
    (ek0 ek1 : Fin (S_lab.ℓ_ek n) → Bool) :
    QProg (S_lab.ℓ_m n + S_lab.ℓ_m n) (S_lab.ℓ_ct n + S_lab.ℓ_ct n) :=
  let cL := S_lab.ℓ_m n
  let zeroEnc (ek : Fin (S_lab.ℓ_ek n) → Bool) : QProg cL (S_lab.ℓ_ct n) :=
    ((QProg.discard cL).comp (prepareZeros cL)).comp ((S_lab.enc n).fixParam ek)
  let realEnc (ek : Fin (S_lab.ℓ_ek n) → Bool) : QProg cL (S_lab.ℓ_ct n) :=
    (QProg.dephase cL).comp ((S_lab.enc n).fixParam ek)
  if realInact then
    (realEnc ek0).tensor (realEnc ek1)
  else if b then
    (zeroEnc ek0).tensor (realEnc ek1)
  else
    (realEnc ek0).tensor (zeroEnc ek1)

/-- Uniform polynomial cost bound for `slotWrapOne`. -/
theorem cost_slotWrapOne_le (S_lab : QuantumEncScheme) (n : ℕ) (b realInact : Bool)
    (ek0 ek1 : Fin (S_lab.ℓ_ek n) → Bool) :
    (slotWrapOne S_lab n b realInact ek0 ek1).cost ≤
      12 * (S_lab.ℓ_ek n + S_lab.ℓ_m n + (S_lab.enc n).cost + 1) := by
  have hfix : ∀ ek : Fin (S_lab.ℓ_ek n) → Bool,
      ((S_lab.enc n).fixParam ek).cost =
        S_lab.ℓ_m n + 5 * S_lab.ℓ_ek n + (S_lab.enc n).cost := fun ek => by
    rw [QProg.cost_fixParam, QProg.fixParamCost_eq]
  dsimp only [slotWrapOne]
  split_ifs <;>
    simp only [QProg.cost_tensor, QProg.cost_comp, QProg.cost_dephase, QProg.cost_discard,
      cost_prepareZeros, hfix] <;>
    omega

/-- Action of `slotWrapOne` on computational basis states. -/
theorem eval_slotWrapOne_basisState (S_lab : QuantumEncScheme) (n : ℕ) (b realInact : Bool)
    (ek0 ek1 : Fin (S_lab.ℓ_ek n) → Bool)
    (lab0 lab1 : Fin (S_lab.ℓ_m n) → Bool) :
    (slotWrapOne S_lab n b realInact ek0 ek1).eval.applyState
        (joinState (basisState lab0) (basisState lab1)) =
      if realInact then
        joinState (S_lab.encState n ek0 lab0) (S_lab.encState n ek1 lab1)
      else if b then
        joinState (S_lab.encState n ek0 (fun _ => false)) (S_lab.encState n ek1 lab1)
      else
        joinState (S_lab.encState n ek0 lab0) (S_lab.encState n ek1 (fun _ => false)) := by
  have hreal : ∀ ek lab,
      (((QProg.dephase (S_lab.ℓ_m n)).comp ((S_lab.enc n).fixParam ek)).eval.applyState
        (basisState lab)) = S_lab.encState n ek lab := fun ek lab => by
    rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_dephase_basisState,
      QProg.eval_fixParam_applyState, joinState_basisState, QuantumEncScheme.encState_eq]
  have hzero : ∀ ek lab,
      ((((QProg.discard (S_lab.ℓ_m n)).comp (prepareZeros (S_lab.ℓ_m n))).comp
        ((S_lab.enc n).fixParam ek)).eval.applyState (basisState lab)) =
        S_lab.encState n ek (fun _ => false) := fun ek lab => by
    rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_comp, CPTPChannel.comp_applyState,
      QProg.eval_discard_applyState, eval_prepareZeros, QProg.eval_fixParam_applyState,
      zeroState_eq, joinState_basisState, QuantumEncScheme.encState_eq]
  dsimp only [slotWrapOne]
  split_ifs <;> rw [QProg.eval_tensor_joinState]
  · rw [hreal, hreal]
  · rw [hzero, hreal]
  · rw [hreal, hzero]

/-- `slotWrapOne` absorbs a preceding `QProg.dephase (cL + cL)`. -/
theorem eval_slotWrapOne_comp_dephase (S_lab : QuantumEncScheme) (n : ℕ) (b realInact : Bool)
    (ek0 ek1 : Fin (S_lab.ℓ_ek n) → Bool) :
    (slotWrapOne S_lab n b realInact ek0 ek1).eval.comp
        (QProg.dephase (S_lab.ℓ_m n + S_lab.ℓ_m n)).eval =
      (slotWrapOne S_lab n b realInact ek0 ek1).eval := by
  rw [← eval_dephase_tensor_dephase]
  dsimp only [slotWrapOne]
  have h1 : ∀ ek,
      ((QProg.dephase (S_lab.ℓ_m n)).comp
        ((QProg.dephase (S_lab.ℓ_m n)).comp ((S_lab.enc n).fixParam ek))).eval =
      ((QProg.dephase (S_lab.ℓ_m n)).comp ((S_lab.enc n).fixParam ek)).eval := fun ek => by
    rw [QProg.eval_comp, QProg.eval_comp, CPTPChannel.comp_assoc, eval_dephase_comp_dephase]
  have h2 : ∀ ek,
      ((QProg.dephase (S_lab.ℓ_m n)).comp
        (((QProg.discard (S_lab.ℓ_m n)).comp (prepareZeros (S_lab.ℓ_m n))).comp
          ((S_lab.enc n).fixParam ek))).eval =
      (((QProg.discard (S_lab.ℓ_m n)).comp (prepareZeros (S_lab.ℓ_m n))).comp
        ((S_lab.enc n).fixParam ek)).eval := fun ek => by
    rw [QProg.eval_comp, QProg.eval_comp, QProg.eval_comp, CPTPChannel.comp_assoc,
      CPTPChannel.comp_assoc, eval_discard_comp_dephase]
  have hten_comp : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
      (P₁ : QProg a₁ b₁) (Q₁ : QProg b₁ c₁) (P₂ : QProg a₂ b₂) (Q₂ : QProg b₂ c₂),
      (Q₁.tensor Q₂).eval.comp (P₁.tensor P₂).eval =
        ((P₁.comp Q₁).tensor (P₂.comp Q₂)).eval := by
    intro a₁ b₁ c₁ a₂ b₂ c₂ P₁ Q₁ P₂ Q₂
    simp only [QProg.eval_tensor, QProg.eval_comp, CPTPChannel.comp_assoc]
    rw [← CPTPChannel.comp_assoc (CPTPChannel.reindex (splitBitsEquiv b₁ b₂)),
      reindex_comp_symm, CPTPChannel.id_comp,
      ← CPTPChannel.comp_assoc (Q₁.eval.tensor Q₂.eval), ← CPTPChannel.tensor_comp]
  split_ifs
  · rw [hten_comp, QProg.eval_tensor, QProg.eval_tensor, h1, h1]
  · rw [hten_comp, QProg.eval_tensor, QProg.eval_tensor, h2, h1]
  · rw [hten_comp, QProg.eval_tensor, QProg.eval_tensor, h1, h2]

/-- `k`-hybrid two-label wrapper (`prefW + ℓ * (cL + cL) → prefW + ℓ * (ctW + ctW)`): slots
`i < k` encrypt both labels; slots `i ≥ k` encrypt `0^{cL}` in inactive slot `!dk1 i`. -/
@[expose]
def hybWrapProg (S_lab : QuantumEncScheme) (n ℓ prefW : ℕ)
    (ekPairs : Fin ℓ → (Fin (S_lab.ℓ_ek n) → Bool) × (Fin (S_lab.ℓ_ek n) → Bool))
    (dk1 : Fin ℓ → Bool) (k : ℕ) :
    QProg (prefW + ℓ * (S_lab.ℓ_m n + S_lab.ℓ_m n))
      (prefW + ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)) :=
  (QProg.id prefW).tensor (QProg.foldTensor ℓ fun i =>
    slotWrapOne S_lab n (dk1 i) (decide (i.val < k)) (ekPairs i).1 (ekPairs i).2)

/-- At `k = ℓ`, every slot encrypts both real labels independently of `dk1`. -/
theorem hybWrapProg_full_congr_dk (S_lab : QuantumEncScheme) (n ℓ prefW : ℕ)
    (ekPairs : Fin ℓ → (Fin (S_lab.ℓ_ek n) → Bool) × (Fin (S_lab.ℓ_ek n) → Bool))
    (dk1 dk2 : Fin ℓ → Bool) :
    hybWrapProg S_lab n ℓ prefW ekPairs dk1 ℓ =
      hybWrapProg S_lab n ℓ prefW ekPairs dk2 ℓ := by
  dsimp only [hybWrapProg]
  congr 2; funext i
  simp only [i.isLt, decide_true, slotWrapOne, ↓reduceIte]

/-- Exact gate/operation cost of `hybWrapProg`. -/
theorem cost_hybWrapProg (S_lab : QuantumEncScheme) (n ℓ prefW : ℕ)
    (ekPairs : Fin ℓ → (Fin (S_lab.ℓ_ek n) → Bool) × (Fin (S_lab.ℓ_ek n) → Bool))
    (dk1 : Fin ℓ → Bool) (k : ℕ) :
    (hybWrapProg S_lab n ℓ prefW ekPairs dk1 k).cost =
      (QProg.foldTensor ℓ fun i =>
        slotWrapOne S_lab n (dk1 i) (decide (i.val < k)) (ekPairs i).1 (ekPairs i).2).cost := by
  dsimp only [hybWrapProg]; simp only [QProg.cost_tensor, QProg.cost_id, Nat.zero_add]

/-- Key bridge: `k = 0` of `hybWrapProg` applied to `encodeBothLabelsProg` produces the EXACT
same state as `encodeCoreProg` followed by `encWrapLabelsProg` (via
`DQRE.selectLabels_encodeBothLabelsProg`). -/
theorem eval_hybWrapProg_zero_encodeBoth (D : DQRE) (S_lab : QuantumEncScheme) (n : ℕ)
    {k ℓ_q ℓ ℓ_out : ℕ} (U : QProg (k + (ℓ_q + ℓ)) ℓ_out)
    (hCL : S_lab.ℓ_m n = D.cLabLen n U.fixParamCost ℓ_q ℓ ℓ_out)
    (ekPairs : Fin ℓ → (Fin (S_lab.ℓ_ek n) → Bool) × (Fin (S_lab.ℓ_ek n) → Bool))
    (dk1 : Fin ℓ → Bool) (p : Fin k → Bool) (ρ : QubitState ℓ_q) :
    let s := U.fixParamCost
    let prefW := D.hatCLen n s ℓ_q ℓ ℓ_out + ℓ_q * D.qLabQ n s ℓ_q ℓ ℓ_out
    let ekPack : Fin (ℓ * (S_lab.ℓ_ek n + S_lab.ℓ_ek n)) → Bool :=
      packBlocksEquiv ℓ (S_lab.ℓ_ek n + S_lab.ℓ_ek n)
        (fun i => appendBits (ekPairs i).1 (ekPairs i).2)
    (hybWrapProg S_lab n ℓ prefW ekPairs dk1 0).eval.applyState
        (reindexState (bitEquiv (finCongr (by rw [hCL])))
          ((D.encodeBothLabelsProg n U).eval.applyState (joinState (basisState p) ρ))) =
      (encWrapLabelsProg S_lab n ℓ prefW).eval.applyState
        (joinState (basisState (appendBits ekPack dk1))
          (reindexState (bitEquiv (finCongr (by change prefW + ℓ * _ = _; rw [hCL])))
            ((D.encodeCoreProg n U).eval.applyState
              (joinState (basisState (appendBits p dk1)) ρ)))) := by
  intro s prefW ekPack
  -- Reduce `encodeCoreProg` via `DQRE.selectLabels_encodeBothLabelsProg` with `E = 0`.
  have hsel := DQRE.selectLabels_encodeBothLabelsProg D n U p dk1 0
  have hsel0 :
      let cL := D.cLabLen n s ℓ_q ℓ ℓ_out
      let selOne (b : Bool) : QProg (cL + cL) cL :=
        (DQRE.prependConstBit b (cL + cL)).comp (QProg.cswapSelect cL)
      let selAll : QProg (prefW + ℓ * (cL + cL)) (prefW + ℓ * cL) :=
        (QProg.id prefW).tensor (QProg.foldTensor ℓ fun i => selOne (dk1 i))
      selAll.eval.applyState
          ((D.encodeBothLabelsProg n U).eval.applyState (joinState (basisState p) ρ)) =
        (D.encodeCoreProg n U).eval.applyState (joinState (basisState (appendBits p dk1)) ρ) := by
    dsimp only
    have h0 := congrArg (fun Φ => (QProg.reindex (finCongr (Nat.add_zero _))).eval.applyState
      (Φ.applyState (joinState ρ (zeroState 0)))) hsel
    have hdrop : ∀ {w : ℕ} (τ : QubitState w),
        (QProg.reindex (finCongr (Nat.add_zero w))).eval.applyState (joinState τ (zeroState 0)) =
          τ := fun {w} τ => by
      apply DensityState.ext; ext a b
      simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
        submatrix_apply, joinState_mat, kroneckerMap_apply, zeroState_eq, basisState_mat_apply]
      have h1 : ∀ z : Fin w → Bool, (splitBitsEquiv w 0
          ((bitEquiv (finCongr (Nat.add_zero w))).symm z)).1 = z := fun z => by
        ext i; simp only [splitBitsEquiv_fst, bitEquiv_symm_apply]
        exact congrArg z (Fin.ext (by simp))
      have h2 : ∀ z : Fin w → Bool, (splitBitsEquiv w 0
          ((bitEquiv (finCongr (Nat.add_zero w))).symm z)).2 = fun _ => false := fun _ =>
        Subsingleton.elim _ _
      rw [h1 a, h1 b, h2 a, h2 b]; simp
    rw [DQRE.encodeWithRefProg_eq] at h0
    erw [QProg.eval_onLeft_joinState, QProg.eval_onLeft_joinState, QProg.eval_comp,
      CPTPChannel.comp_applyState, QProg.eval_fixParam_applyState, QProg.eval_fixParam_applyState,
      hdrop, hdrop] at h0
    exact h0
  have hre_refl : ∀ {w : ℕ} (σ : QubitState w),
      reindexState (bitEquiv (Equiv.refl (Fin w))) σ = σ := fun {w} σ => by
    apply DensityState.ext; ext a b
    have hb : ∀ z : Fin w → Bool, (bitEquiv (Equiv.refl (Fin w))).symm z = z :=
      fun z => funext fun _ => by rw [bitEquiv_symm_apply]; rfl
    rw [reindexState_mat, submatrix_apply, hb a, hb b]
  -- Move the `hCL` reindexing inside `selAll`.
  have hcast_sel : ∀ {m c₁ c₂ : ℕ} (hm : m = prefW + ℓ * c₁) (h : c₁ = c₂)
      (τ : QubitState (prefW + ℓ * (c₁ + c₁))) (σ : QubitState m),
      ((QProg.id prefW).tensor (QProg.foldTensor ℓ fun i =>
          (DQRE.prependConstBit (dk1 i) (c₁ + c₁)).comp (QProg.cswapSelect c₁))).eval.applyState τ =
        reindexState (bitEquiv (finCongr hm)) σ →
      reindexState (bitEquiv (finCongr (by rw [hm, h]))) σ =
        ((QProg.id prefW).tensor (QProg.foldTensor ℓ fun i =>
          (DQRE.prependConstBit (dk1 i) (c₂ + c₂)).comp (QProg.cswapSelect c₂))).eval.applyState
          (reindexState (bitEquiv (finCongr (by rw [h]))) τ) := by
    intro m c₁ c₂ hm h τ σ hσ
    subst hm; subst h
    simp only [finCongr_refl, hre_refl] at hσ ⊢
    exact hσ.symm
  have hsel_rew := hcast_sel (m := D.encOutLen n U.fixParamCost ℓ_q ℓ ℓ_out)
    (c₁ := D.cLabLen n U.fixParamCost ℓ_q ℓ ℓ_out) (c₂ := S_lab.ℓ_m n)
    rfl hCL.symm ((D.encodeBothLabelsProg n U).eval.applyState (joinState (basisState p) ρ))
    ((D.encodeCoreProg n U).eval.applyState (joinState (basisState (appendBits p dk1)) ρ))
    (hsel0.trans (by
      have hre_id : ∀ {w₁ w₂ : ℕ} (hw : w₁ = w₂) (σ : QubitState w₁) (σ' : QubitState w₂),
          (∀ (a b : Fin w₂ → Bool),
            σ.mat (fun i => a (finCongr hw i)) (fun i => b (finCongr hw i)) = σ'.mat a b) →
          σ' = reindexState (bitEquiv (finCongr hw)) σ := fun {w₁ w₂} hw σ σ' h => by
        apply DensityState.ext; ext a b
        rw [reindexState_mat, submatrix_apply, ← h a b]
        congr 1 <;> funext i <;> rw [bitEquiv_symm_apply]
      exact hre_id rfl _ _ fun a b => rfl))
  rw [hsel_rew]
  -- `encodeBothLabelsProg` (after `hCL` cast) is invariant under right-dephasing.
  have hdeph_both :
      ((QProg.id prefW).tensor (QProg.dephase (ℓ * (S_lab.ℓ_m n + S_lab.ℓ_m n)))).eval.applyState
        (reindexState (bitEquiv (finCongr (by rw [hCL])))
          ((D.encodeBothLabelsProg n U).eval.applyState (joinState (basisState p) ρ))) =
      reindexState (bitEquiv (finCongr (by rw [hCL])))
        ((D.encodeBothLabelsProg n U).eval.applyState (joinState (basisState p) ρ)) := by
    have hfold_deph :
        (QProg.foldTensor ℓ fun i => D.bothLabelsProg n s ℓ_q ℓ ℓ_out i).eval =
          (QProg.foldTensor ℓ fun _ =>
            (QProg.dephase (D.cLabLen n s ℓ_q ℓ ℓ_out)).tensor
              (QProg.dephase (D.cLabLen n s ℓ_q ℓ ℓ_out))).eval.comp
            (QProg.foldTensor ℓ fun i => D.bothLabelsProg n s ℓ_q ℓ ℓ_out i).eval := by
      rw [QProg.eval_foldTensor_eq_foldTensorChannel, QProg.eval_foldTensor_eq_foldTensorChannel,
        foldTensorChannel_comp]
      congr 1; funext i
      rw [DQRE.eval_bothLabelsProg, ← CPTPChannel.comp_assoc]
      congr 1
      simp only [QProg.eval_tensor, CPTPChannel.comp_assoc]
      rw [← CPTPChannel.comp_assoc (CPTPChannel.reindex (splitBitsEquiv _ _)),
        reindex_comp_symm, CPTPChannel.id_comp,
        ← CPTPChannel.comp_assoc ((QProg.dephase _).eval.tensor _), ← CPTPChannel.tensor_comp]
      simp only [QProg.eval_comp, ← CPTPChannel.comp_assoc, eval_dephase_comp_dephase]
    have hdeph_eq : (QProg.dephase (ℓ * (D.cLabLen n s ℓ_q ℓ ℓ_out +
        D.cLabLen n s ℓ_q ℓ ℓ_out))).eval =
        (QProg.foldTensor ℓ fun _ =>
          (QProg.dephase (D.cLabLen n s ℓ_q ℓ ℓ_out)).tensor
            (QProg.dephase (D.cLabLen n s ℓ_q ℓ ℓ_out))).eval := by
      rw [← eval_foldTensor_dephase, QProg.eval_foldTensor_eq_foldTensorChannel,
        QProg.eval_foldTensor_eq_foldTensorChannel]
      congr 1; funext _; exact (eval_dephase_tensor_dephase _ _).symm
    have hstep : ((QProg.id prefW).tensor
          (QProg.dephase (ℓ * (D.cLabLen n s ℓ_q ℓ ℓ_out +
            D.cLabLen n s ℓ_q ℓ ℓ_out)))).eval.applyState
          ((D.encodeBothLabelsProg n U).eval.applyState (joinState (basisState p) ρ)) =
        (D.encodeBothLabelsProg n U).eval.applyState (joinState (basisState p) ρ) := by
      rw [DQRE.eval_encodeBothLabelsProg, CPTPChannel.comp_applyState,
        ← CPTPChannel.comp_applyState]
      congr 1
      rw [eval_id_tensor_eq_wireOnRight, eval_id_tensor_eq_wireOnRight, wireOnRight_comp,
        hdeph_eq, ← hfold_deph]
    have hcast_deph : ∀ {c₁ c₂ : ℕ} (h : c₁ = c₂) (τ : QubitState (prefW + ℓ * (c₁ + c₁))),
        ((QProg.id prefW).tensor (QProg.dephase (ℓ * (c₁ + c₁)))).eval.applyState τ = τ →
        ((QProg.id prefW).tensor (QProg.dephase (ℓ * (c₂ + c₂)))).eval.applyState
            (reindexState (bitEquiv (finCongr (by rw [h]))) τ) =
          reindexState (bitEquiv (finCongr (by rw [h]))) τ := by
      intro c₁ c₂ h τ hτ; subst h
      simpa only [finCongr_refl, hre_refl] using hτ
    exact hcast_deph hCL.symm _ hstep
  rw [← hdeph_both]
  -- Reduce to channel equality on `prefW + ℓ * (S_lab.ℓ_m n + S_lab.ℓ_m n)`.
  rw [← CPTPChannel.comp_applyState,
    ← QProg.eval_fixParam_applyState (encWrapLabelsProg S_lab n ℓ prefW),
    ← CPTPChannel.comp_applyState, ← CPTPChannel.comp_applyState]
  refine congrArg (fun Φ : CPTPChannel _ _ => Φ.applyState _) ?_
  rw [eval_encWrapLabelsProg_fixParam]
  dsimp only [hybWrapProg]
  rw [eval_liftPrefix_comp_tensor_fixParam, eval_id_tensor_eq_wireOnRight,
    eval_id_tensor_eq_wireOnRight, eval_id_tensor_eq_wireOnRight,
    wireOnRight_comp, wireOnRight_comp, wireOnRight_comp]
  congr 1
  -- Apply `comp_dephase_eq_of_basisState` on `ℓ * (S_lab.ℓ_m n + S_lab.ℓ_m n)`!
  apply comp_dephase_eq_of_basisState
  intro x
  let f := (packBlocksEquiv ℓ (S_lab.ℓ_m n + S_lab.ℓ_m n)).symm x
  have hx : basisState x = foldTensorStates ℓ fun i =>
      joinState (basisState (splitBitsEquiv (S_lab.ℓ_m n) (S_lab.ℓ_m n) (f i)).1)
        (basisState (splitBitsEquiv (S_lab.ℓ_m n) (S_lab.ℓ_m n) (f i)).2) := by
    have h1 : x = packBlocksEquiv ℓ (S_lab.ℓ_m n + S_lab.ℓ_m n) f :=
      ((packBlocksEquiv ℓ (S_lab.ℓ_m n + S_lab.ℓ_m n)).apply_symm_apply x).symm
    rw [h1, ← foldTensorStates_basisState]
    congr 1; funext i
    rw [joinState_basisState, ← splitBitsEquiv_symm_apply, Equiv.symm_apply_apply]
  rw [hx, CPTPChannel.comp_applyState, QProg.eval_foldTensor_foldTensorStates,
    QProg.eval_foldTensor_foldTensorStates, QProg.eval_fixParam_applyState]
  have hsel_i : ∀ i : Fin ℓ,
      ((DQRE.prependConstBit (dk1 i) (S_lab.ℓ_m n + S_lab.ℓ_m n)).comp
        (QProg.cswapSelect (S_lab.ℓ_m n))).eval.applyState
        (joinState (basisState (splitBitsEquiv (S_lab.ℓ_m n) (S_lab.ℓ_m n) (f i)).1)
          (basisState (splitBitsEquiv (S_lab.ℓ_m n) (S_lab.ℓ_m n) (f i)).2)) =
      basisState (if dk1 i then (splitBitsEquiv (S_lab.ℓ_m n) (S_lab.ℓ_m n) (f i)).2
        else (splitBitsEquiv (S_lab.ℓ_m n) (S_lab.ℓ_m n) (f i)).1) := fun i => by
    rw [QProg.eval_comp, CPTPChannel.comp_applyState, DQRE.eval_prependConstBit_applyState,
      QProg.eval_cswapSelect_joinState]
    cases dk1 i <;> rfl
  simp_rw [hsel_i]
  rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_comp, CPTPChannel.comp_applyState,
    ← joinState_basisState, QProg.eval_tensor_joinState, QProg.eval_tensor_joinState,
    QProg.eval_id, CPTPChannel.id_applyState, QProg.eval_id, CPTPChannel.id_applyState,
    reindex_mul_one_basisState, ← foldTensorStates_basisState (k := ℓ)
      (fun i => appendBits (ekPairs i).1 (ekPairs i).2),
    eval_reindex_interleaveTriples_foldTensorStates, QProg.eval_foldTensor_foldTensorStates]
  congr 1; funext i
  rw [eval_slotWrapOne_basisState, eval_encSlotPairProg_basisState]
  simp only [Nat.not_lt_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
  cases dk1 i <;> rfl

/-! ### Target-Slot Extraction & Reinsertion Programs (`slotSplit` / `slotJoin`) -/

/-- Single-slot splitter for target slot `j` (`cL + cL → (cL + cL) + ctW`): encrypts the active
label `b` under `ekAct` into `ctW`, and emits `(0^{cL}, lab_{!b})` as the `(cL + cL)` IND-CPA
left-vs-right query. -/
def targetSlotSplit (S_lab : QuantumEncScheme) (n : ℕ) (b : Bool)
    (ekAct : Fin (S_lab.ℓ_ek n) → Bool) :
    QProg (S_lab.ℓ_m n + S_lab.ℓ_m n) ((S_lab.ℓ_m n + S_lab.ℓ_m n) + S_lab.ℓ_ct n) :=
  let cL := S_lab.ℓ_m n
  let emitPair : QProg cL (cL + cL) :=
    ((QProg.dephase cL).comp (QProg.appendZero cL cL)).comp (QProg.swap cL cL)
  let encAct : QProg cL (S_lab.ℓ_ct n) := (QProg.dephase cL).comp ((S_lab.enc n).fixParam ekAct)
  if b then
    emitPair.tensor encAct
  else
    (encAct.tensor emitPair).comp (QProg.swap (S_lab.ℓ_ct n) (cL + cL))

/-- Polynomial cost bound for `targetSlotSplit`. -/
theorem cost_targetSlotSplit_le (S_lab : QuantumEncScheme) (n : ℕ) (b : Bool)
    (ekAct : Fin (S_lab.ℓ_ek n) → Bool) :
    (targetSlotSplit S_lab n b ekAct).cost ≤
      12 * (S_lab.ℓ_ek n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.enc n).cost + 1) := by
  have hfix : ((S_lab.enc n).fixParam ekAct).cost =
      S_lab.ℓ_m n + 5 * S_lab.ℓ_ek n + (S_lab.enc n).cost := by
    rw [QProg.cost_fixParam, QProg.fixParamCost_eq]
  dsimp only [targetSlotSplit]
  split_ifs <;>
    simp only [QProg.cost_comp, QProg.cost_tensor, QProg.cost_dephase, QProg.cost_appendZero,
      QProg.cost_swap, hfix] <;>
    omega

/-- Right-wire slot extraction (`ℓ * (cL + cL) → (cL + cL) + (ctW + (ℓ - 1) * (ctW + ctW))`) for
target slot `j : Fin ℓ`. -/
@[expose]
def extractSlotRight (S_lab : QuantumEncScheme) (n ℓ : ℕ)
    (ekPairs : Fin ℓ → (Fin (S_lab.ℓ_ek n) → Bool) × (Fin (S_lab.ℓ_ek n) → Bool))
    (dk1 : Fin ℓ → Bool) (j : Fin ℓ) :
    QProg (ℓ * (S_lab.ℓ_m n + S_lab.ℓ_m n))
      ((S_lab.ℓ_m n + S_lab.ℓ_m n) +
        (S_lab.ℓ_ct n + (ℓ - 1) * (S_lab.ℓ_ct n + S_lab.ℓ_ct n))) :=
  let cL := S_lab.ℓ_m n
  let ctW := S_lab.ℓ_ct n
  let ekAct := if dk1 j then (ekPairs j).2 else (ekPairs j).1
  let otherWrap : QProg ((ℓ - 1) * (cL + cL)) ((ℓ - 1) * (ctW + ctW)) :=
    QProg.foldTensor (ℓ - 1) fun i : Fin (ℓ - 1) =>
      if h : i.val < j.val then
        let idx : Fin ℓ := ⟨i.val, lt_trans h j.isLt⟩
        slotWrapOne S_lab n (dk1 idx) true (ekPairs idx).1 (ekPairs idx).2
      else
        let idx : Fin ℓ := ⟨i.val + 1, by have := i.isLt; have := j.isLt; omega⟩
        slotWrapOne S_lab n (dk1 idx) false (ekPairs idx).1 (ekPairs idx).2
  ((QProg.reindex (insertSlotEquiv ℓ j (cL + cL)).symm).comp
    ((targetSlotSplit S_lab n (dk1 j) ekAct).tensor otherWrap)).comp
    (QProg.assocLR (cL + cL) ctW ((ℓ - 1) * (ctW + ctW)))

/-- Right-wire slot reinsertion (`ctW + (ctW + (ℓ - 1) * (ctW + ctW)) → ℓ * (ctW + ctW)`). -/
@[expose]
def reinsertSlotRight (S_lab : QuantumEncScheme) (n ℓ : ℕ) (dk1 : Fin ℓ → Bool) (j : Fin ℓ) :
    QProg (S_lab.ℓ_ct n + (S_lab.ℓ_ct n + (ℓ - 1) * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)))
      (ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)) :=
  let ctW := S_lab.ℓ_ct n
  let orderSlot : QProg (ctW + ctW) (ctW + ctW) :=
    if dk1 j then QProg.id (ctW + ctW) else QProg.swap ctW ctW
  ((QProg.assocRL ctW ctW ((ℓ - 1) * (ctW + ctW))).comp
    (orderSlot.onLeft ((ℓ - 1) * (ctW + ctW)))).comp
    (QProg.reindex (insertSlotEquiv ℓ j (ctW + ctW)))

/-- Full-register extraction (`prefW + ℓ * (cL + cL) → (cL + cL) + auxW`). -/
@[expose]
def extractSlotWrapProg (S_lab : QuantumEncScheme) (n ℓ prefW : ℕ)
    (ekPairs : Fin ℓ → (Fin (S_lab.ℓ_ek n) → Bool) × (Fin (S_lab.ℓ_ek n) → Bool))
    (dk1 : Fin ℓ → Bool) (j : Fin ℓ) :
    QProg (prefW + ℓ * (S_lab.ℓ_m n + S_lab.ℓ_m n))
      ((S_lab.ℓ_m n + S_lab.ℓ_m n) +
        (prefW + (S_lab.ℓ_ct n + (ℓ - 1) * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)))) :=
  ((QProg.id prefW).tensor (extractSlotRight S_lab n ℓ ekPairs dk1 j)).comp
    (QProg.reindex (liftLeftEquiv prefW (S_lab.ℓ_m n + S_lab.ℓ_m n)
      (S_lab.ℓ_ct n + (ℓ - 1) * (S_lab.ℓ_ct n + S_lab.ℓ_ct n))))

/-- Full-register reinsertion (`ctW + auxW → prefW + ℓ * (ctW + ctW)`). -/
@[expose]
def reinsertSlotWrapProg (S_lab : QuantumEncScheme) (n ℓ prefW : ℕ)
    (dk1 : Fin ℓ → Bool) (j : Fin ℓ) :
    QProg (S_lab.ℓ_ct n + (prefW + (S_lab.ℓ_ct n + (ℓ - 1) * (S_lab.ℓ_ct n + S_lab.ℓ_ct n))))
      (prefW + ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)) :=
  (QProg.reindex (liftLeftEquiv prefW (S_lab.ℓ_ct n)
      (S_lab.ℓ_ct n + (ℓ - 1) * (S_lab.ℓ_ct n + S_lab.ℓ_ct n))).symm).comp
    ((QProg.id prefW).tensor (reinsertSlotRight S_lab n ℓ dk1 j))

/-- Exact cost expansion of `extractSlotWrapProg`. -/
theorem cost_extractSlotWrapProg (S_lab : QuantumEncScheme) (n ℓ prefW : ℕ)
    (ekPairs : Fin ℓ → (Fin (S_lab.ℓ_ek n) → Bool) × (Fin (S_lab.ℓ_ek n) → Bool))
    (dk1 : Fin ℓ → Bool) (j : Fin ℓ) :
    let cL := S_lab.ℓ_m n
    let ctW := S_lab.ℓ_ct n
    let ekAct := if dk1 j then (ekPairs j).2 else (ekPairs j).1
    (extractSlotWrapProg S_lab n ℓ prefW ekPairs dk1 j).cost =
      (0 +
        (((ℓ * (cL + cL) +
          ((targetSlotSplit S_lab n (dk1 j) ekAct).cost +
            (QProg.foldTensor (ℓ - 1) fun i : Fin (ℓ - 1) =>
              if h : i.val < j.val then
                let idx : Fin ℓ := ⟨i.val, lt_trans h j.isLt⟩
                slotWrapOne S_lab n (dk1 idx) true (ekPairs idx).1 (ekPairs idx).2
              else
                let idx : Fin ℓ := ⟨i.val + 1, by have := i.isLt; have := j.isLt; omega⟩
                slotWrapOne S_lab n (dk1 idx) false (ekPairs idx).1 (ekPairs idx).2).cost)) +
          ((cL + cL) + ctW + (ℓ - 1) * (ctW + ctW)))) +
      (prefW + ((cL + cL) + (ctW + (ℓ - 1) * (ctW + ctW))))) := by
  dsimp only [extractSlotWrapProg, extractSlotRight]
  simp only [QProg.cost_comp, QProg.cost_tensor, QProg.cost_id, QProg.cost_reindex,
    QProg.cost_assocLR]

/-- Exact cost expansion of `reinsertSlotWrapProg`. -/
theorem cost_reinsertSlotWrapProg (S_lab : QuantumEncScheme) (n ℓ prefW : ℕ)
    (dk1 : Fin ℓ → Bool) (j : Fin ℓ) :
    let ctW := S_lab.ℓ_ct n
    (reinsertSlotWrapProg S_lab n ℓ prefW dk1 j).cost =
      (ctW + (prefW + (ctW + (ℓ - 1) * (ctW + ctW)))) +
      (0 +
        (((ctW + ctW + (ℓ - 1) * (ctW + ctW)) +
          (if dk1 j then QProg.id (ctW + ctW) else QProg.swap ctW ctW).cost) +
          (ctW + ctW + (ℓ - 1) * (ctW + ctW)))) := by
  dsimp only [reinsertSlotWrapProg, reinsertSlotRight]
  simp only [QProg.cost_comp, QProg.cost_reindex, QProg.cost_tensor, QProg.cost_id,
    QProg.cost_assocRL, QProg.cost_onLeft]
  omega

/-- `extractSlotWrapProg` depends only on the active key at slot `j` and the key pairs at slots
`i ≠ j` (independent of the inactive key at slot `j`). -/
theorem extractSlotWrapProg_congr_inact (S_lab : QuantumEncScheme) (n ℓ prefW : ℕ)
    (ekPairs₁ ekPairs₂ : Fin ℓ → (Fin (S_lab.ℓ_ek n) → Bool) × (Fin (S_lab.ℓ_ek n) → Bool))
    (dk1 : Fin ℓ → Bool) (j : Fin ℓ)
    (hact : (if dk1 j then (ekPairs₁ j).2 else (ekPairs₁ j).1) =
            (if dk1 j then (ekPairs₂ j).2 else (ekPairs₂ j).1))
    (hother : ∀ i : Fin ℓ, i ≠ j → ekPairs₁ i = ekPairs₂ i) :
    extractSlotWrapProg S_lab n ℓ prefW ekPairs₁ dk1 j =
      extractSlotWrapProg S_lab n ℓ prefW ekPairs₂ dk1 j := by
  dsimp only [extractSlotWrapProg, extractSlotRight]
  congr 1; congr 1; congr 1; congr 1; congr 1
  · rw [hact]
  · congr 1; funext i
    by_cases hi : i.val < j.val
    · have hne : (⟨i.val, lt_trans hi j.isLt⟩ : Fin ℓ) ≠ j := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp only [hi, ↓reduceDIte, hother _ hne]
    · have hne : (⟨i.val + 1, by have := i.isLt; have := j.isLt; omega⟩ : Fin ℓ) ≠ j :=
        fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp only [hi, ↓reduceDIte, hother _ hne]

/-- Channel identity for `reinsertSlotWrapProg ∘ classicalOracleStep O ∘ extractSlotWrapProg`:
with left-oracle (`0^{cL}` encrypted under `ekInact`), it equals `hybWrapProg ... j.val`; with
right-oracle (`lab_{j, !dk1 j}` encrypted under `ekInact`), it equals `hybWrapProg ... (j.val + 1)`.
-/
theorem eval_reinsert_oracle_extract (S_lab : QuantumEncScheme) (n ℓ prefW : ℕ)
    (ekPairs : Fin ℓ → (Fin (S_lab.ℓ_ek n) → Bool) × (Fin (S_lab.ℓ_ek n) → Bool))
    (dk1 : Fin ℓ → Bool) (j : Fin ℓ) (isRight : Bool) :
    let cL := S_lab.ℓ_m n
    let ctW := S_lab.ℓ_ct n
    let ekInact := if dk1 j then (ekPairs j).1 else (ekPairs j).2
    let O : (Fin (cL + cL) → Bool) → QubitState ctW := fun p =>
      S_lab.encState n ekInact
        (if isRight then (splitBitsEquiv cL cL p).2 else (splitBitsEquiv cL cL p).1)
    (reinsertSlotWrapProg S_lab n ℓ prefW dk1 j).eval.comp
      ((classicalOracleStep (stateQ := prefW + (ctW + (ℓ - 1) * (ctW + ctW))) O).comp
        (extractSlotWrapProg S_lab n ℓ prefW ekPairs dk1 j).eval) =
      (hybWrapProg S_lab n ℓ prefW ekPairs dk1 (if isRight then j.val + 1 else j.val)).eval := by
  intro cL ctW ekInact O
  dsimp only [reinsertSlotWrapProg, extractSlotWrapProg, hybWrapProg]
  simp only [QProg.eval_comp, eval_id_tensor_eq_wireOnRight]
  have hmid :
      ((wireOnRight prefW (reinsertSlotRight S_lab n ℓ dk1 j).eval).comp
        (QProg.reindex (liftLeftEquiv prefW ctW (ctW + (ℓ - 1) * (ctW + ctW))).symm).eval).comp
        ((classicalOracleStep O).comp
          ((QProg.reindex (liftLeftEquiv prefW (cL + cL) (ctW + (ℓ - 1) * (ctW + ctW)))).eval.comp
            (wireOnRight prefW (extractSlotRight S_lab n ℓ ekPairs dk1 j).eval))) =
      (wireOnRight prefW (reinsertSlotRight S_lab n ℓ dk1 j).eval).comp
        (((QProg.reindex (liftLeftEquiv prefW ctW (ctW + (ℓ - 1) * (ctW + ctW))).symm).eval.comp
          ((classicalOracleStep O).comp
            (QProg.reindex (liftLeftEquiv prefW (cL + cL)
              (ctW + (ℓ - 1) * (ctW + ctW)))).eval)).comp
          (wireOnRight prefW (extractSlotRight S_lab n ℓ ekPairs dk1 j).eval)) := by
    simp only [CPTPChannel.comp_assoc]
  rw [hmid, classicalOracleStep_conj_liftLeftEquiv O, wireOnRight_comp, wireOnRight_comp]
  congr 1
  have hten_comp : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
      (P₁ : QProg a₁ b₁) (Q₁ : QProg b₁ c₁) (P₂ : QProg a₂ b₂) (Q₂ : QProg b₂ c₂),
      (Q₁.tensor Q₂).eval.comp (P₁.tensor P₂).eval =
        ((P₁.comp Q₁).tensor (P₂.comp Q₂)).eval := by
    intro a₁ b₁ c₁ a₂ b₂ c₂ P₁ Q₁ P₂ Q₂
    simp only [QProg.eval_tensor, QProg.eval_comp, CPTPChannel.comp_assoc]
    rw [← CPTPChannel.comp_assoc (CPTPChannel.reindex (splitBitsEquiv b₁ b₂)),
      reindex_comp_symm, CPTPChannel.id_comp,
      ← CPTPChannel.comp_assoc (Q₁.eval.tensor Q₂.eval), ← CPTPChannel.tensor_comp]
  -- Both right-wire channels absorb `QProg.dephase (ℓ * (cL + cL))`.
  have hdeph_rhs :
      (QProg.foldTensor ℓ fun i =>
        slotWrapOne S_lab n (dk1 i) (decide (i.val < if isRight then j.val + 1 else j.val))
          (ekPairs i).1 (ekPairs i).2).eval =
      (QProg.foldTensor ℓ fun i =>
        slotWrapOne S_lab n (dk1 i) (decide (i.val < if isRight then j.val + 1 else j.val))
          (ekPairs i).1 (ekPairs i).2).eval.comp (QProg.dephase (ℓ * (cL + cL))).eval := by
    rw [← eval_foldTensor_dephase, QProg.eval_foldTensor_eq_foldTensorChannel,
      QProg.eval_foldTensor_eq_foldTensorChannel, foldTensorChannel_comp]
    congr 1; funext i; exact (eval_slotWrapOne_comp_dephase _ _ _ _ _ _).symm
  have hdeph_lhs :
      (extractSlotRight S_lab n ℓ ekPairs dk1 j).eval =
      (extractSlotRight S_lab n ℓ ekPairs dk1 j).eval.comp
        (QProg.dephase (ℓ * (cL + cL))).eval := by
    have htarget : ∀ b ek,
        (targetSlotSplit S_lab n b ek).eval.comp (QProg.dephase (cL + cL)).eval =
          (targetSlotSplit S_lab n b ek).eval := fun b ek => by
      rw [← eval_dephase_tensor_dephase]
      dsimp only [targetSlotSplit]
      have h1 : ((QProg.dephase cL).comp
          (((QProg.dephase cL).comp (QProg.appendZero cL cL)).comp (QProg.swap cL cL))).eval =
          (((QProg.dephase cL).comp (QProg.appendZero cL cL)).comp (QProg.swap cL cL)).eval := by
        simp only [QProg.eval_comp, CPTPChannel.comp_assoc, eval_dephase_comp_dephase]
      have h2 : ((QProg.dephase cL).comp
          ((QProg.dephase cL).comp ((S_lab.enc n).fixParam ek))).eval =
          ((QProg.dephase cL).comp ((S_lab.enc n).fixParam ek)).eval := by
        simp only [QProg.eval_comp, CPTPChannel.comp_assoc, eval_dephase_comp_dephase]
      split_ifs
      · rw [hten_comp, QProg.eval_tensor, QProg.eval_tensor, h1, h2]
      · rw [QProg.eval_comp, CPTPChannel.comp_assoc, hten_comp, QProg.eval_tensor,
          QProg.eval_tensor, h2, h1]
    have hre_deph : (QProg.reindex (insertSlotEquiv ℓ j (cL + cL)).symm).eval.comp
        (QProg.dephase (ℓ * (cL + cL))).eval =
        ((QProg.dephase (cL + cL)).tensor (QProg.dephase ((ℓ - 1) * (cL + cL)))).eval.comp
          (QProg.reindex (insertSlotEquiv ℓ j (cL + cL)).symm).eval := by
      rw [eval_dephase_tensor_dephase]
      apply CPTPChannel.ext; ext M p q
      simp only [CPTPChannel.comp_toLinearMap, LinearMap.comp_apply, QProg.eval_reindex,
        CPTPChannel.reindex_toLinearMap_apply, QProg.eval_dephase,
        CPTPChannel.measureAndApply_toLinearMap_apply, CPTPChannel.id_toLinearMap,
        LinearMap.id_apply, classicalDensityBranch_apply, id_eq]
      let e := bitEquiv (insertSlotEquiv ℓ j (cL + cL))
      have hbe : (bitEquiv (insertSlotEquiv ℓ j (cL + cL)).symm).symm = e := by
        ext z i; simp [e, bitEquiv_symm_apply, bitEquiv_apply]
      rw [hbe, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [e.apply_eq_iff_eq]
    dsimp only [extractSlotRight]
    simp only [QProg.eval_comp]
    rw [CPTPChannel.comp_assoc, CPTPChannel.comp_assoc, hre_deph,
      ← CPTPChannel.comp_assoc ((targetSlotSplit _ _ _ _).tensor _).eval, hten_comp,
      QProg.eval_tensor, QProg.eval_tensor]
    simp only [QProg.eval_comp, htarget]
    have hoth : (QProg.foldTensor (ℓ - 1) fun i : Fin (ℓ - 1) =>
        if h : i.val < j.val then
          slotWrapOne S_lab n (dk1 ⟨i.val, lt_trans h j.isLt⟩) true
            (ekPairs ⟨i.val, lt_trans h j.isLt⟩).1 (ekPairs ⟨i.val, lt_trans h j.isLt⟩).2
        else
          slotWrapOne S_lab n (dk1 ⟨i.val + 1, by have := i.isLt; have := j.isLt; omega⟩) false
            (ekPairs ⟨i.val + 1, by have := i.isLt; have := j.isLt; omega⟩).1
            (ekPairs ⟨i.val + 1, by have := i.isLt; have := j.isLt; omega⟩).2).eval.comp
        (QProg.dephase ((ℓ - 1) * (cL + cL))).eval =
        (QProg.foldTensor (ℓ - 1) fun i : Fin (ℓ - 1) =>
        if h : i.val < j.val then
          slotWrapOne S_lab n (dk1 ⟨i.val, lt_trans h j.isLt⟩) true
            (ekPairs ⟨i.val, lt_trans h j.isLt⟩).1 (ekPairs ⟨i.val, lt_trans h j.isLt⟩).2
        else
          slotWrapOne S_lab n (dk1 ⟨i.val + 1, by have := i.isLt; have := j.isLt; omega⟩) false
            (ekPairs ⟨i.val + 1, by have := i.isLt; have := j.isLt; omega⟩).1
            (ekPairs ⟨i.val + 1, by have := i.isLt; have := j.isLt; omega⟩).2).eval := by
      rw [← eval_foldTensor_dephase, QProg.eval_foldTensor_eq_foldTensorChannel,
        QProg.eval_foldTensor_eq_foldTensorChannel, foldTensorChannel_comp]
      congr 1; funext i; split_ifs <;> exact eval_slotWrapOne_comp_dephase _ _ _ _ _ _
    rw [hoth]
  rw [hdeph_rhs, hdeph_lhs, ← CPTPChannel.comp_assoc, ← CPTPChannel.comp_assoc]
  apply comp_dephase_eq_of_basisState
  intro x
  let f := (packBlocksEquiv ℓ (cL + cL)).symm x
  let slotSt : Fin ℓ → QubitState (cL + cL) := fun i =>
    joinState (basisState (splitBitsEquiv cL cL (f i)).1)
      (basisState (splitBitsEquiv cL cL (f i)).2)
  have hx : basisState x = foldTensorStates ℓ slotSt := by
    have h1 : x = packBlocksEquiv ℓ (cL + cL) f :=
      ((packBlocksEquiv ℓ (cL + cL)).apply_symm_apply x).symm
    rw [h1, ← foldTensorStates_basisState]
    congr 1; funext i
    dsimp only [slotSt]
    rw [joinState_basisState, ← splitBitsEquiv_symm_apply, Equiv.symm_apply_apply]
  rw [hx]
  have hinv_ins :
      (QProg.reindex (insertSlotEquiv ℓ j (S_lab.ℓ_m n + S_lab.ℓ_m n)).symm).eval.applyState
        (foldTensorStates ℓ slotSt) =
      joinState (slotSt j) (foldTensorStates (ℓ - 1) fun i : Fin (ℓ - 1) =>
        if h : i.val < j.val then slotSt ⟨i.val, lt_trans h j.isLt⟩
        else slotSt ⟨i.val + 1, by have := i.isLt; have := j.isLt; omega⟩) := by
    have hbe : bitEquiv (insertSlotEquiv ℓ j (S_lab.ℓ_m n + S_lab.ℓ_m n)).symm =
        (bitEquiv (insertSlotEquiv ℓ j (S_lab.ℓ_m n + S_lab.ℓ_m n))).symm := by
      ext z i; simp [bitEquiv_apply, bitEquiv_symm_apply]
    rw [← eval_reindex_insertSlotEquiv ℓ j slotSt, ← CPTPChannel.comp_applyState,
      QProg.eval_reindex, QProg.eval_reindex, hbe, reindex_symm_comp,
      CPTPChannel.id_applyState]
  have htarget_eval : ∀ (lab0 lab1 : Fin (S_lab.ℓ_m n) → Bool),
      (targetSlotSplit S_lab n (dk1 j)
        (if dk1 j then (ekPairs j).2 else (ekPairs j).1)).eval.applyState
        (joinState (basisState lab0) (basisState lab1)) =
      joinState (basisState (appendBits (fun _ : Fin (S_lab.ℓ_m n) => false)
        (if dk1 j then lab0 else lab1)))
        (S_lab.encState n (if dk1 j then (ekPairs j).2 else (ekPairs j).1)
          (if dk1 j then lab1 else lab0)) := fun lab0 lab1 => by
    have hemit : ∀ lab : Fin (S_lab.ℓ_m n) → Bool,
        (((QProg.dephase (S_lab.ℓ_m n)).comp
          (QProg.appendZero (S_lab.ℓ_m n) (S_lab.ℓ_m n))).comp
          (QProg.swap (S_lab.ℓ_m n) (S_lab.ℓ_m n))).eval.applyState (basisState lab) =
        basisState (appendBits (fun _ : Fin (S_lab.ℓ_m n) => false) lab) := fun lab => by
      rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_comp,
        CPTPChannel.comp_applyState, QProg.eval_dephase_basisState,
        QProg.eval_appendZero_applyState, QProg.eval_swap_joinState, zeroState_eq,
        joinState_basisState]
    have henc : ∀ ek (lab : Fin (S_lab.ℓ_m n) → Bool),
        ((QProg.dephase (S_lab.ℓ_m n)).comp ((S_lab.enc n).fixParam ek)).eval.applyState
          (basisState lab) =
        S_lab.encState n ek lab := fun ek lab => by
      rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_dephase_basisState,
        QProg.eval_fixParam_applyState, joinState_basisState, QuantumEncScheme.encState_eq]
    dsimp only [targetSlotSplit]
    cases hdj : dk1 j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_tensor_joinState, henc, hemit,
        QProg.eval_swap_joinState]
    · simp only [↓reduceIte]
      rw [QProg.eval_tensor_joinState, hemit, henc]
  dsimp only [extractSlotRight, reinsertSlotRight]
  simp only [CPTPChannel.comp_applyState, QProg.eval_comp, QProg.eval_foldTensor_foldTensorStates]
  rw [hinv_ins, QProg.eval_tensor_joinState, QProg.eval_foldTensor_foldTensorStates]
  dsimp only [slotSt]
  rw [htarget_eval, QProg.eval_assocLR_joinState,
    classicalOracleStep_applyState_joinState_basisState, QProg.eval_assocRL_joinState,
    QProg.eval_onLeft_joinState]
  let outSlots : Fin ℓ → QubitState (ctW + ctW) := fun i =>
    (slotWrapOne S_lab n (dk1 i) (decide (i.val < if isRight then j.val + 1 else j.val))
      (ekPairs i).1 (ekPairs i).2).eval.applyState (slotSt i)
  have hj_out :
      ((if dk1 j then QProg.id (S_lab.ℓ_ct n + S_lab.ℓ_ct n)
        else QProg.swap (S_lab.ℓ_ct n) (S_lab.ℓ_ct n)).eval.applyState
        (joinState (O (appendBits (fun _ : Fin (S_lab.ℓ_m n) => false)
          (if dk1 j then (splitBitsEquiv cL cL (f j)).1 else (splitBitsEquiv cL cL (f j)).2)))
          (S_lab.encState n (if dk1 j then (ekPairs j).2 else (ekPairs j).1)
            (if dk1 j then (splitBitsEquiv cL cL (f j)).2 else
              (splitBitsEquiv cL cL (f j)).1)))) = outSlots j := by
    dsimp only [outSlots, slotSt, O, ekInact, cL, ctW]
    rw [splitBitsEquiv_appendBits, eval_slotWrapOne_basisState]
    cases isRight <;> cases hdj : dk1 j <;>
      simp [QProg.eval_id, CPTPChannel.id_applyState, QProg.eval_swap_joinState]
  have hoth_out :
      (foldTensorStates (ℓ - 1) fun i : Fin (ℓ - 1) =>
        (if h : i.val < j.val then
          slotWrapOne S_lab n (dk1 ⟨i.val, lt_trans h j.isLt⟩) true
            (ekPairs ⟨i.val, lt_trans h j.isLt⟩).1 (ekPairs ⟨i.val, lt_trans h j.isLt⟩).2
        else
          slotWrapOne S_lab n (dk1 ⟨i.val + 1, by have := i.isLt; have := j.isLt; omega⟩) false
            (ekPairs ⟨i.val + 1, by have := i.isLt; have := j.isLt; omega⟩).1
            (ekPairs ⟨i.val + 1, by have := i.isLt; have := j.isLt; omega⟩).2).eval.applyState
          (if h : i.val < j.val then
            joinState (basisState (splitBitsEquiv cL cL (f ⟨i.val, lt_trans h j.isLt⟩)).1)
              (basisState (splitBitsEquiv cL cL (f ⟨i.val, lt_trans h j.isLt⟩)).2)
          else
            joinState
              (basisState (splitBitsEquiv cL cL
                (f ⟨i.val + 1, by have := i.isLt; have := j.isLt; omega⟩)).1)
              (basisState (splitBitsEquiv cL cL
                (f ⟨i.val + 1, by have := i.isLt; have := j.isLt; omega⟩)).2))) =
      foldTensorStates (ℓ - 1) fun i : Fin (ℓ - 1) =>
        if h : i.val < j.val then outSlots ⟨i.val, lt_trans h j.isLt⟩
        else outSlots ⟨i.val + 1, by have := i.isLt; have := j.isLt; omega⟩ := by
    congr 1; funext i
    by_cases hi : i.val < j.val
    · have hlt : i.val < if isRight then j.val + 1 else j.val := by cases isRight <;> simp <;> omega
      simp only [hi, ↓reduceDIte, outSlots, slotSt, hlt, decide_true]
    · have hnlt : ¬(i.val + 1 < if isRight then j.val + 1 else j.val) := by
        cases isRight <;> simp <;> omega
      simp only [hi, ↓reduceDIte, outSlots, slotSt, hnlt, decide_false]
  rw [hj_out, hoth_out, eval_reindex_insertSlotEquiv]

end

end Papers.arxiv_2605_27647
