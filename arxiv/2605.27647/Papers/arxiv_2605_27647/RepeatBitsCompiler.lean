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

public import Papers.arxiv_2605_27647.RepeatBits
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bit-by-Bit Oracle Query Compiler for `repeatBits`

Constructs the constant-width quantum workspace compiler that translates a single `L(λ)`-bit
encryption oracle query (or `(L(λ), L(λ))`-bit pair query) into `L(λ)` adaptive single-bit oracle
queries, proving exact channel-level simulation identities (`singleBitBlock_eq`, `pairBitBlock_eq`,
`classicalOracleStep_copyBits_eq`).

## Main definitions

* `absorbSlotMerge`, `initBuf`, `finishBuf`, `packScratch`, `unpackScratch`.
* `emitSingleBitStep`, `emitPairBitStep`.

## Main results

* `singleBitBlock_eq`: exact simulation of a single `L`-bit query via `L` single-bit rounds.
* `pairBitBlock_eq`: exact simulation of a `(L, L)` pair query via `L` pair-bit rounds.
* `classicalOracleStep_copyBits_eq`: diagonalization of a pair oracle via `copyBits`.
-/

namespace Papers.arxiv_2605_27647

open scoped Matrix ComplexOrder BigOperators NNReal ENNReal
open Matrix Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability

public section

/-! ### Matrix Kronecker Product Helpers -/

/-- Matrix Kronecker product indexed on `Fin (a + b) → Bool` via `splitBitsEquiv a b`. -/
private def joinMat {a b : ℕ}
    (A : Matrix (Fin a → Bool) (Fin a → Bool) ℂ)
    (B : Matrix (Fin b → Bool) (Fin b → Bool) ℂ) :
    Matrix (Fin (a + b) → Bool) (Fin (a + b) → Bool) ℂ :=
  fun p q => A (splitBitsEquiv a b p).1 (splitBitsEquiv a b q).1 *
    B (splitBitsEquiv a b p).2 (splitBitsEquiv a b q).2

private theorem eval_onLeft_joinMat {a b c : ℕ} (P : QProg a b)
    (A : Matrix (Fin a → Bool) (Fin a → Bool) ℂ)
    (B : Matrix (Fin c → Bool) (Fin c → Bool) ℂ) :
    (P.onLeft c).eval.toLinearMap (joinMat A B) = joinMat (P.eval.toLinearMap A) B := by
  ext p q
  simp only [QProg.eval_onLeft, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
    CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.onLeft_toLinearMap_apply, joinMat,
    Equiv.symm_symm, splitBitsEquiv_symm_apply]
  have hmat : (Matrix.of fun i i' =>
      A (splitBitsEquiv a c (appendBits i (splitBitsEquiv b c p).2)).1
        (splitBitsEquiv a c (appendBits i' (splitBitsEquiv b c q).2)).1 *
      B (splitBitsEquiv a c (appendBits i (splitBitsEquiv b c p).2)).2
        (splitBitsEquiv a c (appendBits i' (splitBitsEquiv b c q).2)).2) =
      B (splitBitsEquiv b c p).2 (splitBitsEquiv b c q).2 • A := by
    ext i i'; simp [splitBitsEquiv_appendBits, mul_comm]
  rw [hmat, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]

private theorem eval_onRight_joinMat {a b c : ℕ} (P : QProg b c)
    (A : Matrix (Fin a → Bool) (Fin a → Bool) ℂ)
    (B : Matrix (Fin b → Bool) (Fin b → Bool) ℂ) :
    (P.onRight a).eval.toLinearMap (joinMat A B) = joinMat A (P.eval.toLinearMap B) := by
  ext p q
  simp only [QProg.eval_onRight, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
    CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.onRight_toLinearMap_apply, joinMat,
    Equiv.symm_symm, splitBitsEquiv_symm_apply]
  have hmat : (Matrix.of fun i i' =>
      A (splitBitsEquiv a b (appendBits (splitBitsEquiv a c p).1 i)).1
        (splitBitsEquiv a b (appendBits (splitBitsEquiv a c q).1 i')).1 *
      B (splitBitsEquiv a b (appendBits (splitBitsEquiv a c p).1 i)).2
        (splitBitsEquiv a b (appendBits (splitBitsEquiv a c q).1 i')).2) =
      A (splitBitsEquiv a c p).1 (splitBitsEquiv a c q).1 • B := by
    ext i i'; simp [splitBitsEquiv_appendBits]
  rw [hmat, map_smul, Matrix.smul_apply, smul_eq_mul]

private theorem eval_appendZero_toLinearMap (n a : ℕ)
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (QProg.appendZero n a).eval.toLinearMap M = joinMat M (zeroState a).mat := by
  ext p q
  simp only [QProg.eval_appendZero, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
    CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.appendAncilla_toLinearMap,
    Equiv.symm_symm, kroneckerMap_apply, joinMat]

private theorem eval_swap_joinMat {a b : ℕ}
    (A : Matrix (Fin a → Bool) (Fin a → Bool) ℂ)
    (B : Matrix (Fin b → Bool) (Fin b → Bool) ℂ) :
    (QProg.swap a b).eval.toLinearMap (joinMat A B) = joinMat B A := by
  ext p q
  rw [QProg.eval_swap, CPTPChannel.reindex_toLinearMap_apply]
  simp only [joinMat]
  have hsp : ∀ z : Fin (b + a) → Bool,
      let u := (bitEquiv ((finSumFinEquiv.symm.trans
        (Equiv.sumComm (Fin a) (Fin b))).trans finSumFinEquiv)).symm z
      (splitBitsEquiv a b u).1 = (splitBitsEquiv b a z).2 ∧
      (splitBitsEquiv a b u).2 = (splitBitsEquiv b a z).1 := by
    intro z; refine ⟨?_, ?_⟩ <;> ext i <;>
      simp [bitEquiv_symm_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  rw [(hsp p).1, (hsp p).2, (hsp q).1, (hsp q).2]; ring

private theorem dephase_onLeft_toLinearMap {a b : ℕ}
    (M : Matrix (Fin (a + b) → Bool) (Fin (a + b) → Bool) ℂ) :
    ((QProg.dephase a).onLeft b).eval.toLinearMap M =
      ∑ x : Fin a → Bool,
        joinMat (basisState x).mat (fun u v => M (appendBits x u) (appendBits x v)) := by
  ext p q
  simp only [QProg.eval_onLeft, QProg.eval_dephase, CPTPChannel.comp_toLinearMap,
    LinearMap.comp_apply, CPTPChannel.reindex_toLinearMap_apply,
    CPTPChannel.onLeft_toLinearMap_apply, CPTPChannel.measureAndApply_toLinearMap_apply,
    CPTPChannel.id_toLinearMap, LinearMap.id_apply, classicalDensityBranch_apply, id_eq,
    Equiv.symm_symm, splitBitsEquiv_symm_apply, Matrix.of_apply, Matrix.sum_apply, joinMat,
    basisState_mat_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : (splitBitsEquiv a b p).1 = x ∧ (splitBitsEquiv a b q).1 = x <;> simp [h]

private theorem classicalOracleStep_joinMat {qIn qOut W : ℕ}
    (O : (Fin qIn → Bool) → QubitState qOut) (x : Fin qIn → Bool)
    (N : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) :
    (classicalOracleStep (stateQ := W) O).toLinearMap (joinMat (basisState x).mat N) =
      joinMat (O x).mat N := by
  ext p q
  simp only [classicalOracleStep_toLinearMap_apply, joinMat, splitBitsEquiv_appendBits,
    basisState_mat_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [hy]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-! ### Bit-Extraction and Slot-Buffer Primitives -/

/-- Copy classical bit `idx` of a `w`-qubit register onto a freshly prepended qubit `0`. -/
private def copyOneBit (w : ℕ) (idx : Fin w) : QProg w (1 + w) :=
  ((QProg.appendZero w 1).comp (QProg.swap w 1)).comp
    (QProg.cnotGate ⟨1 + idx.val, by omega⟩ ⟨0, by omega⟩
      (fun h => by have := congrArg Fin.val h; dsimp at this; omega))

private theorem cost_copyOneBit (w : ℕ) (idx : Fin w) : (copyOneBit w idx).cost = w + 3 := by
  simp only [copyOneBit, QProg.cost_comp, QProg.cost_appendZero, QProg.cost_swap,
    QProg.cost_cnotGate]
  omega

private theorem copyOneBit_joinMat {mW rest : ℕ} (idx : Fin mW) (x : Fin mW → Bool)
    (N : Matrix (Fin rest → Bool) (Fin rest → Bool) ℂ) :
    (copyOneBit (mW + rest) ⟨idx.val, by omega⟩).eval.toLinearMap (joinMat (basisState x).mat N) =
      joinMat (basisState (fun _ : Fin 1 => x idx)).mat (joinMat (basisState x).mat N) := by
  rw [copyOneBit, QProg.eval_comp, QProg.eval_comp, CPTPChannel.comp_toLinearMap,
    CPTPChannel.comp_toLinearMap, LinearMap.comp_apply, LinearMap.comp_apply,
    eval_appendZero_toLinearMap, eval_swap_joinMat, QProg.eval_cnotGate_eq_reindex]
  let cnotPerm : Equiv.Perm (Fin (1 + (mW + rest)) → Bool) :=
    { toFun := fun z =>
        Function.update z ⟨0, by omega⟩ (z ⟨0, by omega⟩ ^^ z ⟨1 + idx.val, by omega⟩)
      invFun := fun z =>
        Function.update z ⟨0, by omega⟩ (z ⟨0, by omega⟩ ^^ z ⟨1 + idx.val, by omega⟩)
      left_inv := fun z => by
        ext j; by_cases hj : j = ⟨0, by omega⟩
        · subst hj; simp
        · simp
      right_inv := fun z => by
        ext j; by_cases hj : j = ⟨0, by omega⟩
        · subst hj; simp
        · simp }
  change (CPTPChannel.reindex cnotPerm).toLinearMap _ = _
  ext p q
  simp only [CPTPChannel.reindex_toLinearMap_apply, joinMat, zeroState_eq, basisState_mat_apply]
  have hperm : ∀ z : Fin (1 + (mW + rest)) → Bool,
      (splitBitsEquiv 1 (mW + rest) (cnotPerm.symm z)).2 = (splitBitsEquiv 1 (mW + rest) z).2 ∧
      (splitBitsEquiv 1 (mW + rest) (cnotPerm.symm z)).1 0 =
        xor ((splitBitsEquiv 1 (mW + rest) z).1 0)
          ((splitBitsEquiv mW rest (splitBitsEquiv 1 (mW + rest) z).2).1 idx) := by
    intro z; refine ⟨?_, ?_⟩
    · ext j
      simp only [cnotPerm, Equiv.coe_fn_symm_mk, splitBitsEquiv_snd, Fin.natAdd]
      have hne : (⟨1 + j.val, by omega⟩ : Fin (1 + (mW + rest))) ≠ ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [Function.update_of_ne hne]
    · simp only [cnotPerm, Equiv.coe_fn_symm_mk, splitBitsEquiv_fst, splitBitsEquiv_snd,
        Fin.castAdd,
        Fin.natAdd]
      have h0 : (Fin.castLE (by omega) (0 : Fin 1) : Fin (1 + (mW + rest))) = ⟨0, by omega⟩ :=
        Fin.ext rfl
      rw [h0, Function.update_self]
      congr 1
  rcases hperm p with ⟨hp2, hp1⟩
  rcases hperm q with ⟨hq2, hq1⟩
  rw [hp2, hq2]
  by_cases hpx : (splitBitsEquiv mW rest (splitBitsEquiv 1 (mW + rest) p).2).1 = x
  · by_cases hqx : (splitBitsEquiv mW rest (splitBitsEquiv 1 (mW + rest) q).2).1 = x
    · have hp1' : (splitBitsEquiv 1 (mW + rest) (cnotPerm.symm p)).1 = (fun _ => false) ↔
          (splitBitsEquiv 1 (mW + rest) p).1 = (fun _ => x idx) := by
        constructor <;> intro h <;> ext i <;> rw [Subsingleton.elim i 0]
        · have h0 := congrFun h 0; rw [hp1, hpx] at h0
          cases hb : (splitBitsEquiv 1 (mW + rest) p).1 0 <;> cases hx : x idx <;> simp_all
        · have h0 := congrFun h 0; rw [hp1, hpx, h0]; simp
      have hq1' : (splitBitsEquiv 1 (mW + rest) (cnotPerm.symm q)).1 = (fun _ => false) ↔
          (splitBitsEquiv 1 (mW + rest) q).1 = (fun _ => x idx) := by
        constructor <;> intro h <;> ext i <;> rw [Subsingleton.elim i 0]
        · have h0 := congrFun h 0; rw [hq1, hqx] at h0
          cases hb : (splitBitsEquiv 1 (mW + rest) q).1 0 <;> cases hx : x idx <;> simp_all
        · have h0 := congrFun h 0; rw [hq1, hqx, h0]; simp
      simp [hpx, hqx, hp1', hq1']
    · simp [hpx, hqx]
  · simp [hpx]

private theorem copyOneBit_joinMat_nested {k mW rest : ℕ} (idx : Fin mW)
    (A : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) (x : Fin mW → Bool)
    (N : Matrix (Fin rest → Bool) (Fin rest → Bool) ℂ) :
    (copyOneBit (k + (mW + rest)) ⟨k + idx.val, by omega⟩).eval.toLinearMap
        (joinMat A (joinMat (basisState x).mat N)) =
      joinMat (basisState (fun _ : Fin 1 => x idx)).mat
        (joinMat A (joinMat (basisState x).mat N)) := by
  rw [copyOneBit, QProg.eval_comp, QProg.eval_comp, CPTPChannel.comp_toLinearMap,
    CPTPChannel.comp_toLinearMap, LinearMap.comp_apply, LinearMap.comp_apply,
    eval_appendZero_toLinearMap, eval_swap_joinMat, QProg.eval_cnotGate_eq_reindex]
  let cnotPerm : Equiv.Perm (Fin (1 + (k + (mW + rest))) → Bool) :=
    { toFun := fun z =>
        Function.update z ⟨0, by omega⟩ (z ⟨0, by omega⟩ ^^ z ⟨1 + (k + idx.val), by omega⟩)
      invFun := fun z =>
        Function.update z ⟨0, by omega⟩ (z ⟨0, by omega⟩ ^^ z ⟨1 + (k + idx.val), by omega⟩)
      left_inv := fun z => by
        ext j; by_cases hj : j = ⟨0, by omega⟩
        · subst hj; simp
        · simp
      right_inv := fun z => by
        ext j; by_cases hj : j = ⟨0, by omega⟩
        · subst hj; simp
        · simp }
  change (CPTPChannel.reindex cnotPerm).toLinearMap _ = _
  ext p q
  simp only [CPTPChannel.reindex_toLinearMap_apply, joinMat, zeroState_eq, basisState_mat_apply]
  have hperm : ∀ z : Fin (1 + (k + (mW + rest))) → Bool,
      (splitBitsEquiv 1 (k + (mW + rest)) (cnotPerm.symm z)).2 =
        (splitBitsEquiv 1 (k + (mW + rest)) z).2 ∧
      (splitBitsEquiv 1 (k + (mW + rest)) (cnotPerm.symm z)).1 0 =
        xor ((splitBitsEquiv 1 (k + (mW + rest)) z).1 0)
          ((splitBitsEquiv mW rest
            (splitBitsEquiv k (mW + rest) (splitBitsEquiv 1 (k + (mW + rest)) z).2).2).1 idx) := by
    intro z; refine ⟨?_, ?_⟩
    · ext j
      simp only [cnotPerm, Equiv.coe_fn_symm_mk, splitBitsEquiv_snd, Fin.natAdd]
      have hne : (⟨1 + j.val, by omega⟩ : Fin (1 + (k + (mW + rest)))) ≠ ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [Function.update_of_ne hne]
    · simp only [cnotPerm, Equiv.coe_fn_symm_mk, splitBitsEquiv_fst, splitBitsEquiv_snd,
        Fin.castAdd,
        Fin.natAdd]
      have h0 : (Fin.castLE (by omega) (0 : Fin 1) : Fin (1 + (k + (mW + rest)))) =
          ⟨0, by omega⟩ := Fin.ext rfl
      rw [h0, Function.update_self]
      congr 1
  rcases hperm p with ⟨hp2, hp1⟩
  rcases hperm q with ⟨hq2, hq1⟩
  rw [hp2, hq2]
  by_cases hpx : (splitBitsEquiv mW rest
      (splitBitsEquiv k (mW + rest) (splitBitsEquiv 1 (k + (mW + rest)) p).2).2).1 = x
  · by_cases hqx : (splitBitsEquiv mW rest
        (splitBitsEquiv k (mW + rest) (splitBitsEquiv 1 (k + (mW + rest)) q).2).2).1 = x
    · have hp1' : (splitBitsEquiv 1 (k + (mW + rest)) (cnotPerm.symm p)).1 = (fun _ => false) ↔
          (splitBitsEquiv 1 (k + (mW + rest)) p).1 = (fun _ => x idx) := by
        constructor <;> intro h <;> ext i <;> rw [Subsingleton.elim i 0]
        · have h0 := congrFun h 0; rw [hp1, hpx] at h0
          cases hb : (splitBitsEquiv 1 (k + (mW + rest)) p).1 0 <;>
            cases hx : x idx <;> simp_all
        · have h0 := congrFun h 0; rw [hp1, hpx, h0]; simp
      have hq1' : (splitBitsEquiv 1 (k + (mW + rest)) (cnotPerm.symm q)).1 = (fun _ => false) ↔
          (splitBitsEquiv 1 (k + (mW + rest)) q).1 = (fun _ => x idx) := by
        constructor <;> intro h <;> ext i <;> rw [Subsingleton.elim i 0]
        · have h0 := congrFun h 0; rw [hq1, hqx] at h0
          cases hb : (splitBitsEquiv 1 (k + (mW + rest)) q).1 0 <;>
            cases hx : x idx <;> simp_all
        · have h0 := congrFun h 0; rw [hq1, hqx, h0]; simp
      simp [hpx, hqx, hp1', hq1']
    · simp [hpx, hqx]
  · simp [hpx]

/-- Wire permutation swapping an incoming `c`-qubit block at `[0, c)` with slot `j` inside
`mW + (L * c + st)` and moving the replaced `c` qubits to the right tail to be traced out. -/
private def swapSlotEquiv (mW L c st : ℕ) (j : Fin L) :
    Fin (c + (mW + (L * c + st))) ≃ Fin ((mW + (L * c + st)) + c) where
  toFun i :=
    if h1 : i.val < c then
      ⟨mW + j.val * c + i.val, by
        have hjc : (j.val + 1) * c ≤ L * c := Nat.mul_le_mul_right c j.isLt
        have : (j.val + 1) * c = j.val * c + c := Nat.succ_mul j.val c
        omega⟩
    else if h2 : i.val < c + mW + j.val * c then
      ⟨i.val - c, by
        have hjc : j.val * c ≤ L * c := Nat.mul_le_mul_right c (Nat.le_of_lt j.isLt)
        omega⟩
    else if h3 : i.val < c + mW + (j.val + 1) * c then
      ⟨mW + L * c + st + (i.val - (c + mW + j.val * c)), by
        have : (j.val + 1) * c = j.val * c + c := Nat.succ_mul j.val c
        omega⟩
    else
      ⟨i.val - c, by have := i.isLt; omega⟩
  invFun k :=
    if h1 : k.val < mW + j.val * c then
      ⟨k.val + c, by
        have hjc : j.val * c ≤ L * c := Nat.mul_le_mul_right c (Nat.le_of_lt j.isLt)
        omega⟩
    else if h2 : k.val < mW + (j.val + 1) * c then
      ⟨k.val - (mW + j.val * c), by
        have : (j.val + 1) * c = j.val * c + c := Nat.succ_mul j.val c
        omega⟩
    else if h3 : k.val < mW + L * c + st then
      ⟨k.val + c, by have := k.isLt; omega⟩
    else
      ⟨c + mW + j.val * c + (k.val - (mW + L * c + st)), by
        have hjc : (j.val + 1) * c ≤ L * c := Nat.mul_le_mul_right c j.isLt
        have : (j.val + 1) * c = j.val * c + c := Nat.succ_mul j.val c
        have := k.isLt
        omega⟩
  left_inv i := by
    have hjc : (j.val + 1) * c ≤ L * c := Nat.mul_le_mul_right c j.isLt
    have hmul : (j.val + 1) * c = j.val * c + c := Nat.succ_mul j.val c
    have hi := i.isLt
    apply Fin.ext; dsimp only
    by_cases h1 : i.val < c
    · simp only [h1, ↓reduceDIte]
      have ha : ¬(mW + j.val * c + i.val < mW + j.val * c) := by omega
      have hb : mW + j.val * c + i.val < mW + (j.val + 1) * c := by omega
      simp only [ha, hb, ↓reduceDIte]; omega
    · by_cases h2 : i.val < c + mW + j.val * c
      · simp only [h1, h2, ↓reduceDIte]
        have ha : i.val - c < mW + j.val * c := by omega
        simp only [ha, ↓reduceDIte]; omega
      · by_cases h3 : i.val < c + mW + (j.val + 1) * c
        · simp only [h1, h2, h3, ↓reduceDIte]
          have ha : ¬(mW + L * c + st + (i.val - (c + mW + j.val * c)) < mW + j.val * c) := by
            omega
          have hb : ¬(mW + L * c + st + (i.val - (c + mW + j.val * c)) < mW + (j.val + 1) * c) :=
            by omega
          have hc : ¬(mW + L * c + st + (i.val - (c + mW + j.val * c)) < mW + L * c + st) := by
            omega
          simp only [ha, hb, hc, ↓reduceDIte]; omega
        · simp only [h1, h2, h3, ↓reduceDIte]
          have ha : ¬(i.val - c < mW + j.val * c) := by omega
          have hb : ¬(i.val - c < mW + (j.val + 1) * c) := by omega
          have hc : i.val - c < mW + L * c + st := by omega
          simp only [ha, hb, hc, ↓reduceDIte]; omega
  right_inv k := by
    have hjc : (j.val + 1) * c ≤ L * c := Nat.mul_le_mul_right c j.isLt
    have hmul : (j.val + 1) * c = j.val * c + c := Nat.succ_mul j.val c
    have hk := k.isLt
    apply Fin.ext; dsimp only
    by_cases h1 : k.val < mW + j.val * c
    · simp only [h1, ↓reduceDIte]
      have ha : ¬(k.val + c < c) := by omega
      have hb : k.val + c < c + mW + j.val * c := by omega
      simp only [ha, hb, ↓reduceDIte]; omega
    · by_cases h2 : k.val < mW + (j.val + 1) * c
      · simp only [h1, h2, ↓reduceDIte]
        have ha : k.val - (mW + j.val * c) < c := by omega
        simp only [ha, ↓reduceDIte]; omega
      · by_cases h3 : k.val < mW + L * c + st
        · simp only [h1, h2, h3, ↓reduceDIte]
          have ha : ¬(k.val + c < c) := by omega
          have hb : ¬(k.val + c < c + mW + j.val * c) := by omega
          have hc : ¬(k.val + c < c + mW + (j.val + 1) * c) := by omega
          simp only [ha, hb, hc, ↓reduceDIte]; omega
        · simp only [h1, h2, h3, ↓reduceDIte]
          have ha : ¬(c + mW + j.val * c + (k.val - (mW + L * c + st)) < c) := by omega
          have hb : ¬(c + mW + j.val * c + (k.val - (mW + L * c + st)) < c + mW + j.val * c) := by
            omega
          have hc : c + mW + j.val * c + (k.val - (mW + L * c + st)) <
              c + mW + (j.val + 1) * c := by omega
          simp only [ha, hb, hc, ↓reduceDIte]; omega

/-- Absorb an incoming `c`-qubit ciphertext into slot `j` of the `L * c` buffer, tracing out the
previous contents of slot `j`. -/
def absorbSlotMerge (mW L c st : ℕ) (j : Fin L) :
    QProg (c + (mW + (L * c + st))) (mW + (L * c + st)) :=
  (QProg.reindex (swapSlotEquiv mW L c st j)).comp (QProg.traceRight (mW + (L * c + st)) c)

/-- Gate-cost formula for `absorbSlotMerge`. -/
theorem cost_absorbSlotMerge (mW L c st : ℕ) (j : Fin L) :
    (absorbSlotMerge mW L c st j).cost = c + (mW + (L * c + st)) + c := by
  simp only [absorbSlotMerge, QProg.cost_comp, QProg.cost_reindex, QProg.cost_traceRight]

private theorem absorbSlotMerge_joinMat {mW L c st : ℕ} (j : Fin L)
    (σ : QubitState c) (A : Matrix (Fin mW → Bool) (Fin mW → Bool) ℂ)
    (slots : Fin L → QubitState c)
    (B : Matrix (Fin st → Bool) (Fin st → Bool) ℂ) :
    (absorbSlotMerge mW L c st j).eval.toLinearMap
        (joinMat σ.mat (joinMat A (joinMat (foldTensorStates L slots).mat B))) =
      joinMat A (joinMat (foldTensorStates L (Function.update slots j σ)).mat B) := by
  ext p q
  simp only [absorbSlotMerge, QProg.eval_comp, QProg.eval_traceRight, QProg.eval_reindex,
    CPTPChannel.comp_toLinearMap, LinearMap.comp_apply, CPTPChannel.partialTraceRight_toLinearMap,
    CPTPChannel.reindex_toLinearMap_apply, partialTraceRight_apply, splitBitsEquiv_symm_apply,
    joinMat, foldTensorStates_mat]
  have hslot_ext : ∀ (z : Fin (mW + (L * c + st)) → Bool) (r : Fin c → Bool),
      let u := (bitEquiv (swapSlotEquiv mW L c st j)).symm (appendBits z r)
      (splitBitsEquiv c (mW + (L * c + st)) u).1 =
        (fun t : Fin c =>
          (splitBitsEquiv (L * c) st (splitBitsEquiv mW (L * c + st) z).2).1
            ⟨j.val * c + t.val, by have := j.isLt; have := t.isLt; nlinarith⟩) ∧
      (splitBitsEquiv mW (L * c + st) (splitBitsEquiv c (mW + (L * c + st)) u).2).1 =
        (splitBitsEquiv mW (L * c + st) z).1 ∧
      (splitBitsEquiv (L * c) st
        (splitBitsEquiv mW (L * c + st) (splitBitsEquiv c (mW + (L * c + st)) u).2).2).2 =
        (splitBitsEquiv (L * c) st (splitBitsEquiv mW (L * c + st) z).2).2 ∧
      (∀ i : Fin L, ∀ t : Fin c,
        (splitBitsEquiv (L * c) st
          (splitBitsEquiv mW (L * c + st) (splitBitsEquiv c (mW + (L * c + st)) u).2).2).1
            ⟨i.val * c + t.val, by have := i.isLt; have := t.isLt; nlinarith⟩ =
        if i = j then r t
        else (splitBitsEquiv (L * c) st (splitBitsEquiv mW (L * c + st) z).2).1
          ⟨i.val * c + t.val, by have := i.isLt; have := t.isLt; nlinarith⟩) := by
    intro z r; refine ⟨?_, ?_, ?_, ?_⟩
    · ext t
      simp only [bitEquiv_symm_apply, swapSlotEquiv, Equiv.coe_fn_mk, splitBitsEquiv_fst,
        splitBitsEquiv_snd,
        Fin.val_castAdd, appendBits_apply]
      have ht : t.val < c := t.isLt
      have hlt : mW + j.val * c + t.val < mW + (L * c + st) := by have := j.isLt; nlinarith
      simp only [ht, ↓reduceDIte, hlt]
      exact congrArg z (Fin.ext (by simp only [Fin.val_natAdd, Fin.val_castAdd]; omega))
    · ext t
      simp only [bitEquiv_symm_apply, swapSlotEquiv, Equiv.coe_fn_mk, splitBitsEquiv_fst,
        splitBitsEquiv_snd,
        Fin.val_castAdd, Fin.val_natAdd, appendBits_apply]
      have h1 : ¬(c + t.val < c) := by omega
      have h2 : c + t.val < c + mW + j.val * c := by have := t.isLt; omega
      have hlt : c + t.val - c < mW + (L * c + st) := by have := t.isLt; omega
      simp only [h1, h2, ↓reduceDIte, hlt]
      exact congrArg z (Fin.ext (by simp only [Fin.val_castAdd]; omega))
    · ext t
      simp only [bitEquiv_symm_apply, swapSlotEquiv, Equiv.coe_fn_mk, splitBitsEquiv_snd,
        Fin.val_natAdd, appendBits_apply]
      have hj := j.isLt; have ht := t.isLt
      have h1 : ¬(c + (mW + (L * c + t.val)) < c) := by omega
      have h2 : ¬(c + (mW + (L * c + t.val)) < c + mW + j.val * c) := by nlinarith
      have h3 : ¬(c + (mW + (L * c + t.val)) < c + mW + (j.val + 1) * c) := by nlinarith
      have hlt : c + (mW + (L * c + t.val)) - c < mW + (L * c + st) := by omega
      simp only [h1, h2, h3, ↓reduceDIte, hlt]
      exact congrArg z (Fin.ext (by simp only [Fin.val_natAdd]; omega))
    · intro i t
      simp only [bitEquiv_symm_apply, swapSlotEquiv, Equiv.coe_fn_mk, splitBitsEquiv_fst,
        splitBitsEquiv_snd,
        Fin.val_castAdd, Fin.val_natAdd, appendBits_apply]
      have hi := i.isLt; have hj := j.isLt; have ht := t.isLt
      have hic : (i.val + 1) * c ≤ L * c := Nat.mul_le_mul_right c hi
      have hmul_i : (i.val + 1) * c = i.val * c + c := Nat.succ_mul i.val c
      have h1 : ¬(c + (mW + (i.val * c + t.val)) < c) := by omega
      by_cases hij : i = j
      · subst hij
        have h2 : ¬(c + (mW + (i.val * c + t.val)) < c + mW + i.val * c) := by omega
        have h3 : c + (mW + (i.val * c + t.val)) < c + mW + (i.val + 1) * c := by omega
        have hlt : ¬(mW + L * c + st +
            (c + (mW + (i.val * c + t.val)) - (c + mW + i.val * c)) <
            mW + (L * c + st)) := by omega
        simp only [h1, h2, h3, hlt, ↓reduceDIte, ↓reduceIte]
        exact congrArg r (Fin.ext (by dsimp only; omega))
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp only [hij, ↓reduceIte]
        by_cases hltij : i.val < j.val
        · have h2 : c + (mW + (i.val * c + t.val)) < c + mW + j.val * c := by
            have : (i.val + 1) * c ≤ j.val * c := Nat.mul_le_mul_right c (by omega)
            omega
          have hlt : c + (mW + (i.val * c + t.val)) - c < mW + (L * c + st) := by omega
          simp only [h1, h2, hlt, ↓reduceDIte]
          exact congrArg z (Fin.ext (by simp only [Fin.val_natAdd, Fin.val_castAdd]; omega))
        · have hgtij : j.val < i.val := by omega
          have h2 : ¬(c + (mW + (i.val * c + t.val)) < c + mW + j.val * c) := by
            have : j.val * c ≤ i.val * c := Nat.mul_le_mul_right c (by omega)
            omega
          have h3 : ¬(c + (mW + (i.val * c + t.val)) < c + mW + (j.val + 1) * c) := by
            have : (j.val + 1) * c ≤ i.val * c := Nat.mul_le_mul_right c (by omega)
            omega
          have hlt : c + (mW + (i.val * c + t.val)) - c < mW + (L * c + st) := by omega
          simp only [h1, h2, h3, hlt, ↓reduceDIte]
          exact congrArg z (Fin.ext (by simp only [Fin.val_natAdd, Fin.val_castAdd]; omega))
  have hterm : ∀ r : Fin c → Bool,
      σ.mat (splitBitsEquiv c (mW + (L * c + st))
          ((bitEquiv (swapSlotEquiv mW L c st j)).symm (appendBits p r))).1
        (splitBitsEquiv c (mW + (L * c + st))
          ((bitEquiv (swapSlotEquiv mW L c st j)).symm (appendBits q r))).1 *
      (A (splitBitsEquiv mW (L * c + st) (splitBitsEquiv c (mW + (L * c + st))
          ((bitEquiv (swapSlotEquiv mW L c st j)).symm (appendBits p r))).2).1
        (splitBitsEquiv mW (L * c + st) (splitBitsEquiv c (mW + (L * c + st))
          ((bitEquiv (swapSlotEquiv mW L c st j)).symm (appendBits q r))).2).1 *
      ((∏ i : Fin L, (slots i).mat
        (fun t : Fin c => (splitBitsEquiv (L * c) st (splitBitsEquiv mW (L * c + st)
          (splitBitsEquiv c (mW + (L * c + st))
            ((bitEquiv (swapSlotEquiv mW L c st j)).symm (appendBits p r))).2).2).1
          ⟨i.val * c + t.val, by have := i.isLt; have := t.isLt; nlinarith⟩)
        (fun t : Fin c => (splitBitsEquiv (L * c) st (splitBitsEquiv mW (L * c + st)
          (splitBitsEquiv c (mW + (L * c + st))
            ((bitEquiv (swapSlotEquiv mW L c st j)).symm (appendBits q r))).2).2).1
          ⟨i.val * c + t.val, by have := i.isLt; have := t.isLt; nlinarith⟩)) *
      B (splitBitsEquiv (L * c) st (splitBitsEquiv mW (L * c + st)
          (splitBitsEquiv c (mW + (L * c + st))
            ((bitEquiv (swapSlotEquiv mW L c st j)).symm (appendBits p r))).2).2).2
        (splitBitsEquiv (L * c) st (splitBitsEquiv mW (L * c + st)
          (splitBitsEquiv c (mW + (L * c + st))
            ((bitEquiv (swapSlotEquiv mW L c st j)).symm (appendBits q r))).2).2).2)) =
      (slots j).mat r r *
      (A (splitBitsEquiv mW (L * c + st) p).1 (splitBitsEquiv mW (L * c + st) q).1 *
      ((∏ i : Fin L, (Function.update slots j σ i).mat
        (fun t : Fin c => (splitBitsEquiv (L * c) st (splitBitsEquiv mW (L * c + st) p).2).1
          ⟨i.val * c + t.val, by have := i.isLt; have := t.isLt; nlinarith⟩)
        (fun t : Fin c => (splitBitsEquiv (L * c) st (splitBitsEquiv mW (L * c + st) q).2).1
          ⟨i.val * c + t.val, by have := i.isLt; have := t.isLt; nlinarith⟩)) *
      B (splitBitsEquiv (L * c) st (splitBitsEquiv mW (L * c + st) p).2).2
        (splitBitsEquiv (L * c) st (splitBitsEquiv mW (L * c + st) q).2).2)) := by
    intro r
    rcases hslot_ext p r with ⟨hp1, hp2, hp3, hp4⟩
    rcases hslot_ext q r with ⟨hq1, hq2, hq3, hq4⟩
    rw [hp1, hq1, hp2, hq2, hp3, hq3]
    have hprodL := Finset.mul_prod_erase Finset.univ
      (fun i : Fin L => (slots i).mat
        (fun t : Fin c => (splitBitsEquiv (L * c) st (splitBitsEquiv mW (L * c + st)
          (splitBitsEquiv c (mW + (L * c + st))
            ((bitEquiv (swapSlotEquiv mW L c st j)).symm (appendBits p r))).2).2).1
          ⟨i.val * c + t.val, by have := i.isLt; have := t.isLt; nlinarith⟩)
        (fun t : Fin c => (splitBitsEquiv (L * c) st (splitBitsEquiv mW (L * c + st)
          (splitBitsEquiv c (mW + (L * c + st))
            ((bitEquiv (swapSlotEquiv mW L c st j)).symm (appendBits q r))).2).2).1
          ⟨i.val * c + t.val, by have := i.isLt; have := t.isLt; nlinarith⟩))
      (Finset.mem_univ j)
    have hprodR := Finset.mul_prod_erase Finset.univ
      (fun i : Fin L => (Function.update slots j σ i).mat
        (fun t : Fin c => (splitBitsEquiv (L * c) st (splitBitsEquiv mW (L * c + st) p).2).1
          ⟨i.val * c + t.val, by have := i.isLt; have := t.isLt; nlinarith⟩)
        (fun t : Fin c => (splitBitsEquiv (L * c) st (splitBitsEquiv mW (L * c + st) q).2).1
          ⟨i.val * c + t.val, by have := i.isLt; have := t.isLt; nlinarith⟩))
      (Finset.mem_univ j)
    rw [← hprodL, ← hprodR]
    have hj_eqL : (slots j).mat
        (fun t : Fin c => (splitBitsEquiv (L * c) st (splitBitsEquiv mW (L * c + st)
          (splitBitsEquiv c (mW + (L * c + st))
            ((bitEquiv (swapSlotEquiv mW L c st j)).symm (appendBits p r))).2).2).1
          ⟨j.val * c + t.val, by have := j.isLt; have := t.isLt; nlinarith⟩)
        (fun t : Fin c => (splitBitsEquiv (L * c) st (splitBitsEquiv mW (L * c + st)
          (splitBitsEquiv c (mW + (L * c + st))
            ((bitEquiv (swapSlotEquiv mW L c st j)).symm (appendBits q r))).2).2).1
          ⟨j.val * c + t.val, by have := j.isLt; have := t.isLt; nlinarith⟩) =
        (slots j).mat r r := by
      congr 1 <;> ext t
      · simpa using hp4 j t
      · simpa using hq4 j t
    have hrest_eq : (∏ i ∈ Finset.univ.erase j, (slots i).mat
        (fun t : Fin c => (splitBitsEquiv (L * c) st (splitBitsEquiv mW (L * c + st)
          (splitBitsEquiv c (mW + (L * c + st))
            ((bitEquiv (swapSlotEquiv mW L c st j)).symm (appendBits p r))).2).2).1
          ⟨i.val * c + t.val, by have := i.isLt; have := t.isLt; nlinarith⟩)
        (fun t : Fin c => (splitBitsEquiv (L * c) st (splitBitsEquiv mW (L * c + st)
          (splitBitsEquiv c (mW + (L * c + st))
            ((bitEquiv (swapSlotEquiv mW L c st j)).symm (appendBits q r))).2).2).1
          ⟨i.val * c + t.val, by have := i.isLt; have := t.isLt; nlinarith⟩)) =
        ∏ i ∈ Finset.univ.erase j, (Function.update slots j σ i).mat
          (fun t : Fin c => (splitBitsEquiv (L * c) st (splitBitsEquiv mW (L * c + st) p).2).1
            ⟨i.val * c + t.val, by have := i.isLt; have := t.isLt; nlinarith⟩)
          (fun t : Fin c => (splitBitsEquiv (L * c) st (splitBitsEquiv mW (L * c + st) q).2).1
            ⟨i.val * c + t.val, by have := i.isLt; have := t.isLt; nlinarith⟩) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      rw [Function.update_of_ne hne]
      congr 1 <;> ext t
      · simpa [hne] using hp4 i t
      · simpa [hne] using hq4 i t
    rw [hj_eqL, hrest_eq, Function.update_self]
    ring
  simp_rw [hterm, ← Finset.sum_mul]
  have htr : ∑ r : Fin c → Bool, (slots j).mat r r = 1 := (slots j).trace_eq_one
  rw [htr, one_mul]

/-- Channel version of `TwoPhaseOracleAdversary.runRounds`. -/
private noncomputable def runRoundsChannel {qIn qOut stateQ : ℕ} :
    (k : ℕ) →
    (Fin k → QProg stateQ (qIn + stateQ)) →
    (Fin k → QProg (qOut + stateQ) stateQ) →
    (Fin k → (Fin qIn → Bool) → QubitState qOut) →
    CPTPChannel (Fin stateQ → Bool) (Fin stateQ → Bool)
  | 0, _, _, _ => CPTPChannel.id
  | k + 1, step, merge, O =>
      ((merge (Fin.last k)).eval.comp
        (classicalOracleStep (stateQ := stateQ) (O (Fin.last k)))).comp
        ((step (Fin.last k)).eval.comp
          (runRoundsChannel k (fun i => step i.castSucc) (fun i => merge i.castSucc)
            (fun i => O i.castSucc)))

private theorem runRoundsChannel_applyState {qIn qOut stateQ : ℕ} (k : ℕ)
    (step : Fin k → QProg stateQ (qIn + stateQ))
    (merge : Fin k → QProg (qOut + stateQ) stateQ)
    (O : Fin k → (Fin qIn → Bool) → QubitState qOut)
    (ρ : QubitState stateQ) :
    (runRoundsChannel k step merge O).applyState ρ =
      TwoPhaseOracleAdversary.runRounds k step merge O ρ := by
  induction k with
  | zero =>
    rw [TwoPhaseOracleAdversary.runRounds_zero]
    simp [runRoundsChannel]
  | succ k ih =>
    rw [TwoPhaseOracleAdversary.runRounds_succ]
    simp only [runRoundsChannel, CPTPChannel.comp_applyState, ih]

/-- Insert `zeroState (L * c)` between the `mW`-qubit message buffer and the `st`-qubit state. -/
def initBuf (mW L c st : ℕ) : QProg (mW + st) (mW + (L * c + st)) :=
  ((QProg.appendZero st (L * c)).comp (QProg.swap st (L * c))).onRight mW

/-- Gate-cost formula for `initBuf`. -/
theorem cost_initBuf (mW L c st : ℕ) :
    (initBuf mW L c st).cost = 2 * (L * c) + st := by
  simp only [initBuf, QProg.cost_onRight, QProg.cost_comp, QProg.cost_appendZero, QProg.cost_swap]
  omega

private theorem initBuf_joinMat {mW L c st : ℕ}
    (A : Matrix (Fin mW → Bool) (Fin mW → Bool) ℂ)
    (B : Matrix (Fin st → Bool) (Fin st → Bool) ℂ) :
    (initBuf mW L c st).eval.toLinearMap (joinMat A B) =
      joinMat A (joinMat (zeroState (L * c)).mat B) := by
  rw [initBuf, eval_onRight_joinMat, QProg.eval_comp, CPTPChannel.comp_toLinearMap,
    LinearMap.comp_apply, eval_appendZero_toLinearMap, eval_swap_joinMat]

/-- Trace out the `mW`-qubit classical query buffer on the left, exposing `L * c + st`. -/
def finishBuf (mW L c st : ℕ) : QProg (mW + (L * c + st)) (L * c + st) :=
  (QProg.swap mW (L * c + st)).comp (QProg.traceRight (L * c + st) mW)

/-- Gate-cost formula for `finishBuf`. -/
theorem cost_finishBuf (mW L c st : ℕ) :
    (finishBuf mW L c st).cost = 2 * mW + L * c + st := by
  simp only [finishBuf, QProg.cost_comp, QProg.cost_swap, QProg.cost_traceRight]
  omega

private theorem finishBuf_joinMat {mW L c st : ℕ} (x : Fin mW → Bool)
    (N : Matrix (Fin (L * c + st) → Bool) (Fin (L * c + st) → Bool) ℂ) :
    (finishBuf mW L c st).eval.toLinearMap (joinMat (basisState x).mat N) = N := by
  rw [finishBuf, QProg.eval_comp, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
    eval_swap_joinMat]
  ext p q
  simp only [QProg.eval_traceRight, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
    CPTPChannel.partialTraceRight_toLinearMap, CPTPChannel.reindex_toLinearMap_apply,
    partialTraceRight_apply, splitBitsEquiv_symm_apply, joinMat,
    splitBitsEquiv_appendBits, basisState_mat_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [hy]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Pack `st` into `mW + (L * c + st)` by prepending `|0^{mW}⟩` and `|0^{L*c}⟩`. -/
def packScratch (mW L c st : ℕ) : QProg st (mW + (L * c + st)) :=
  ((QProg.appendZero st (mW + L * c)).comp (QProg.swap st (mW + L * c))).comp
    (QProg.assocLR mW (L * c) st)

/-- Gate-cost formula for `packScratch`. -/
theorem cost_packScratch (mW L c st : ℕ) :
    (packScratch mW L c st).cost = 3 * mW + 3 * (L * c) + 2 * st := by
  simp only [packScratch, QProg.cost_comp, QProg.cost_appendZero, QProg.cost_swap,
    QProg.cost_assocLR]
  omega

/-- Action of `packScratch` on an arbitrary state `ρ`. -/
theorem eval_packScratch_applyState {mW L c st : ℕ} (ρ : QubitState st) :
    (packScratch mW L c st).eval.applyState ρ =
      joinState (zeroState mW) (joinState (zeroState (L * c)) ρ) := by
  have hzero : zeroState (mW + L * c) = joinState (zeroState mW) (zeroState (L * c)) := by
    rw [zeroState_eq, zeroState_eq, zeroState_eq, joinState_basisState]
    congr 1; ext j; rw [appendBits_apply]; split_ifs <;> rfl
  simp only [packScratch, QProg.eval_comp, CPTPChannel.comp_applyState,
    QProg.eval_appendZero_applyState, QProg.eval_swap_joinState, hzero,
    QProg.eval_assocLR_joinState]

/-- Unpack `st` from `mW + (L * c + st)` by tracing out the left `mW + L * c` scratch qubits. -/
def unpackScratch (mW L c st : ℕ) : QProg (mW + (L * c + st)) st :=
  ((QProg.assocRL mW (L * c) st).comp (QProg.swap (mW + L * c) st)).comp
    (QProg.traceRight st (mW + L * c))

/-- Gate-cost formula for `unpackScratch`. -/
theorem cost_unpackScratch (mW L c st : ℕ) :
    (unpackScratch mW L c st).cost = 3 * mW + 3 * (L * c) + 2 * st := by
  simp only [unpackScratch, QProg.cost_comp, QProg.cost_assocRL, QProg.cost_swap,
    QProg.cost_traceRight]
  omega

/-- Action of `unpackScratch` on a product scratch state. -/
theorem eval_unpackScratch_joinState {mW L c st : ℕ}
    (ρ₁ : QubitState mW) (ρ₂ : QubitState (L * c)) (σ : QubitState st) :
    (unpackScratch mW L c st).eval.applyState (joinState ρ₁ (joinState ρ₂ σ)) = σ := by
  simp only [unpackScratch, QProg.eval_comp, CPTPChannel.comp_applyState,
    QProg.eval_assocRL_joinState, QProg.eval_swap_joinState, QProg.eval_traceRight_joinState]

/-- Step `j` emitting padded bit `padBitToMsg m hm (x j)` from `L + (L * c + st)`. -/
def emitSingleBitStep (L m : ℕ) (hm : 1 ≤ m) (c st : ℕ) (j : Fin L) :
    QProg (L + (L * c + st)) (m + (L + (L * c + st))) :=
  (copyOneBit (L + (L * c + st)) ⟨j.val, by omega⟩).comp
    ((padBitProg m hm).onLeft (L + (L * c + st)))

/-- Gate-cost upper bound for `emitSingleBitStep`. -/
theorem cost_emitSingleBitStep (L m : ℕ) (hm : 1 ≤ m) (c st : ℕ) (j : Fin L) :
    (emitSingleBitStep L m hm c st j).cost ≤ 2 * m + L + L * c + st + 3 := by
  simp only [emitSingleBitStep, QProg.cost_comp, cost_copyOneBit, QProg.cost_onLeft]
  have := cost_padBitProg m hm
  omega

private theorem emitSingleBitStep_joinMat {L m c st : ℕ} (hm : 1 ≤ m) (j : Fin L)
    (x : Fin L → Bool) (N : Matrix (Fin (L * c + st) → Bool) (Fin (L * c + st) → Bool) ℂ) :
    (emitSingleBitStep L m hm c st j).eval.toLinearMap (joinMat (basisState x).mat N) =
      joinMat (basisState (padBitToMsg m hm (x j))).mat (joinMat (basisState x).mat N) := by
  rw [emitSingleBitStep, QProg.eval_comp, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
    copyOneBit_joinMat, eval_onLeft_joinMat, ← CPTPChannel.applyState_mat,
    eval_padBitProg_basisState]

/-- Step `j` emitting padded bit pair `(padBit (m₀ j), padBit (m₁ j))` from
`(L + L) + (L * c + st)`. -/
def emitPairBitStep (L m : ℕ) (hm : 1 ≤ m) (c st : ℕ) (j : Fin L) :
    QProg ((L + L) + (L * c + st)) ((m + m) + ((L + L) + (L * c + st))) :=
  let W := (L + L) + (L * c + st)
  let s1 : QProg W (m + W) :=
    (copyOneBit W ⟨L + j.val, by omega⟩).comp ((padBitProg m hm).onLeft W)
  let s2 : QProg (m + W) (m + (m + W)) :=
    (copyOneBit (m + W) ⟨m + j.val, by omega⟩).comp ((padBitProg m hm).onLeft (m + W))
  (s1.comp s2).comp (QProg.assocRL m m W)

/-- Gate-cost upper bound for `emitPairBitStep`. -/
theorem cost_emitPairBitStep (L m : ℕ) (hm : 1 ≤ m) (c st : ℕ) (j : Fin L) :
    (emitPairBitStep L m hm c st j).cost ≤ 7 * m + 3 * (L + L + L * c + st) + 6 := by
  simp only [emitPairBitStep, QProg.cost_comp, cost_copyOneBit, QProg.cost_onLeft,
    QProg.cost_assocRL]
  have := cost_padBitProg m hm
  omega

private theorem emitPairBitStep_joinMat {L m c st : ℕ} (hm : 1 ≤ m) (j : Fin L)
    (mm : Fin (L + L) → Bool)
    (N : Matrix (Fin (L * c + st) → Bool) (Fin (L * c + st) → Bool) ℂ) :
    (emitPairBitStep L m hm c st j).eval.toLinearMap (joinMat (basisState mm).mat N) =
      joinMat (basisState (appendBits
          (padBitToMsg m hm ((splitBitsEquiv L L mm).1 j))
          (padBitToMsg m hm ((splitBitsEquiv L L mm).2 j)))).mat
        (joinMat (basisState mm).mat N) := by
  let W := (L + L) + (L * c + st)
  have h1 : ((copyOneBit W ⟨L + j.val, by omega⟩).comp
        ((padBitProg m hm).onLeft W)).eval.toLinearMap
      (joinMat (basisState mm).mat N) =
      joinMat (basisState (padBitToMsg m hm ((splitBitsEquiv L L mm).2 j))).mat
        (joinMat (basisState mm).mat N) := by
    rw [QProg.eval_comp, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
      copyOneBit_joinMat (mW := L + L) (rest := L * c + st) ⟨L + j.val, by omega⟩ mm N,
      eval_onLeft_joinMat, ← CPTPChannel.applyState_mat, eval_padBitProg_basisState]
    congr 4
    simp [Fin.natAdd]
  have h2 : ((copyOneBit (m + W) ⟨m + j.val, by omega⟩).comp
        ((padBitProg m hm).onLeft (m + W))).eval.toLinearMap
      (joinMat (basisState (padBitToMsg m hm ((splitBitsEquiv L L mm).2 j))).mat
        (joinMat (basisState mm).mat N)) =
      joinMat (basisState (padBitToMsg m hm ((splitBitsEquiv L L mm).1 j))).mat
        (joinMat (basisState (padBitToMsg m hm ((splitBitsEquiv L L mm).2 j))).mat
          (joinMat (basisState mm).mat N)) := by
    rw [QProg.eval_comp, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
      copyOneBit_joinMat_nested (k := m) (mW := L + L) (rest := L * c + st)
        ⟨j.val, by omega⟩ (basisState (padBitToMsg m hm ((splitBitsEquiv L L mm).2 j))).mat mm N,
      eval_onLeft_joinMat, ← CPTPChannel.applyState_mat, eval_padBitProg_basisState]
    congr 5
    simp only [splitBitsEquiv_fst]
    exact congrArg mm (Fin.ext rfl)
  rw [emitPairBitStep, QProg.eval_comp, QProg.eval_comp, CPTPChannel.comp_toLinearMap,
    CPTPChannel.comp_toLinearMap, LinearMap.comp_apply, LinearMap.comp_apply, h1, h2]
  ext p q
  simp only [QProg.eval_assocRL, CPTPChannel.reindex_toLinearMap_apply, joinMat,
    basisState_mat_apply]
  have hrl : ∀ z : Fin ((m + m) + W) → Bool,
      let u := (bitEquiv (finCongr (Nat.add_assoc m m W).symm)).symm z
      (splitBitsEquiv m (m + W) u).1 =
        (splitBitsEquiv m m (splitBitsEquiv (m + m) W z).1).1 ∧
      (splitBitsEquiv m W (splitBitsEquiv m (m + W) u).2).1 =
        (splitBitsEquiv m m (splitBitsEquiv (m + m) W z).1).2 ∧
      (splitBitsEquiv m W (splitBitsEquiv m (m + W) u).2).2 =
        (splitBitsEquiv (m + m) W z).2 := by
    intro z; refine ⟨?_, ?_, ?_⟩ <;> ext k <;>
      simp only [bitEquiv_symm_apply, splitBitsEquiv_fst,
        splitBitsEquiv_snd, finCongr_apply, Fin.castAdd, Fin.natAdd] <;>
      exact congrArg z (Fin.ext (by simp [Nat.add_assoc]))
  rcases hrl p with ⟨hp1, hp2, hp3⟩
  rcases hrl q with ⟨hq1, hq2, hq3⟩
  rw [hp1, hp2, hp3, hq1, hq2, hq3]
  dsimp only [W]
  have hpair : ∀ (z : Fin (m + m) → Bool) (x y : Fin m → Bool),
      ((splitBitsEquiv m m z).1 = x ∧ (splitBitsEquiv m m z).2 = y) ↔ z = appendBits x y := by
    intro z x y; constructor
    · rintro ⟨hx, hy⟩; subst hx; subst hy
      rw [← splitBitsEquiv_symm_apply]; exact ((splitBitsEquiv m m).symm_apply_apply z).symm
    · intro h; subst h; simp [splitBitsEquiv_appendBits]
  by_cases hp : (splitBitsEquiv (m + m) (L + L + (L * c + st)) p).1 =
      appendBits (padBitToMsg m hm ((splitBitsEquiv L L mm).1 j))
        (padBitToMsg m hm ((splitBitsEquiv L L mm).2 j))
  · by_cases hq : (splitBitsEquiv (m + m) (L + L + (L * c + st)) q).1 =
        appendBits (padBitToMsg m hm ((splitBitsEquiv L L mm).1 j))
          (padBitToMsg m hm ((splitBitsEquiv L L mm).2 j))
    · simp only [hp, hq, splitBitsEquiv_appendBits, and_self, ↓reduceIte, one_mul]
    · have hnq : ¬((splitBitsEquiv m m
            (splitBitsEquiv (m + m) (L + L + (L * c + st)) q).1).1 =
          padBitToMsg m hm ((splitBitsEquiv L L mm).1 j) ∧
          (splitBitsEquiv m m (splitBitsEquiv (m + m) (L + L + (L * c + st)) q).1).2 =
          padBitToMsg m hm ((splitBitsEquiv L L mm).2 j)) := fun h => hq ((hpair _ _ _).mp h)
      by_cases hqA : (splitBitsEquiv m m
            (splitBitsEquiv (m + m) (L + L + (L * c + st)) q).1).1 =
          padBitToMsg m hm ((splitBitsEquiv L L mm).1 j)
      · have hqB : (splitBitsEquiv m m
              (splitBitsEquiv (m + m) (L + L + (L * c + st)) q).1).2 ≠
            padBitToMsg m hm ((splitBitsEquiv L L mm).2 j) := fun h => hnq ⟨hqA, h⟩
        simp only [hq, hqB, and_false, ↓reduceIte, zero_mul, mul_zero]
      · simp only [hq, hqA, and_false, ↓reduceIte, zero_mul]
  · have hnp : ¬((splitBitsEquiv m m
          (splitBitsEquiv (m + m) (L + L + (L * c + st)) p).1).1 =
        padBitToMsg m hm ((splitBitsEquiv L L mm).1 j) ∧
        (splitBitsEquiv m m (splitBitsEquiv (m + m) (L + L + (L * c + st)) p).1).2 =
        padBitToMsg m hm ((splitBitsEquiv L L mm).2 j)) := fun h => hp ((hpair _ _ _).mp h)
    by_cases hpA : (splitBitsEquiv m m
          (splitBitsEquiv (m + m) (L + L + (L * c + st)) p).1).1 =
        padBitToMsg m hm ((splitBitsEquiv L L mm).1 j)
    · have hpB : (splitBitsEquiv m m
            (splitBitsEquiv (m + m) (L + L + (L * c + st)) p).1).2 ≠
          padBitToMsg m hm ((splitBitsEquiv L L mm).2 j) := fun h => hnp ⟨hpA, h⟩
      simp only [hp, hpB, false_and, ↓reduceIte, zero_mul, mul_zero]
    · simp only [hp, hpA, false_and, ↓reduceIte, zero_mul]

/-! ### Exact Block Simulation Identities -/

/-- Exact block simulation identity for single-bit queries (`mW = L`). -/
theorem singleBitBlock_eq {L m c st : ℕ} (hm : 1 ≤ m)
    (O1 : Fin L → (Fin m → Bool) → QubitState c) (ρ : QubitState (L + st)) :
    (finishBuf L L c st).eval.applyState
      (TwoPhaseOracleAdversary.runRounds L
        (emitSingleBitStep L m hm c st) (absorbSlotMerge L L c st) O1
        ((initBuf L L c st).eval.applyState (((QProg.dephase L).onLeft st).eval.applyState ρ))) =
      (classicalOracleStep (stateQ := st) (fun x : Fin L → Bool =>
        foldTensorStates L fun j => O1 j (padBitToMsg m hm (x j)))).applyState ρ := by
  have hloop : ∀ (k : ℕ) (hk : k ≤ L) (x : Fin L → Bool)
      (B : Matrix (Fin st → Bool) (Fin st → Bool) ℂ),
      (runRoundsChannel k
        (fun j : Fin k => emitSingleBitStep L m hm c st ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
        (fun j : Fin k => absorbSlotMerge L L c st ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
        (fun j : Fin k => O1 ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)).toLinearMap
        (joinMat (basisState x).mat (joinMat (zeroState (L * c)).mat B)) =
      joinMat (basisState x).mat
        (joinMat (foldTensorStates L fun i =>
          if i.val < k then O1 i (padBitToMsg m hm (x i)) else zeroState c).mat B) := by
    intro k hk x B
    induction k with
    | zero =>
      rw [runRoundsChannel, CPTPChannel.id_toLinearMap, LinearMap.id_apply,
        zeroState_eq_foldTensorStates L c]
      simp
    | succ k ih =>
      simp only [runRoundsChannel, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
        Fin.val_castSucc]
      rw [ih (Nat.le_of_succ_le hk), emitSingleBitStep_joinMat, classicalOracleStep_joinMat,
        absorbSlotMerge_joinMat]
      congr 3; congr 1; funext i
      simp only [Fin.val_last]
      by_cases hi : i = ⟨k, hk⟩
      · subst hi; simp
      · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
        rw [Function.update_of_ne hi]
        have hiff : (i.val < k + 1) ↔ (i.val < k) := by omega
        simp [hiff]
  rw [← runRoundsChannel_applyState]
  apply DensityState.ext
  simp only [CPTPChannel.applyState_mat, dephase_onLeft_toLinearMap, map_sum]
  have hterm : ∀ x : Fin L → Bool,
      (finishBuf L L c st).eval.toLinearMap
        ((runRoundsChannel L (emitSingleBitStep L m hm c st)
          (absorbSlotMerge L L c st) O1).toLinearMap
          ((initBuf L L c st).eval.toLinearMap
            (joinMat (basisState x).mat
              (fun u v => ρ.mat (appendBits x u) (appendBits x v))))) =
      joinMat (foldTensorStates L fun j => O1 j (padBitToMsg m hm (x j))).mat
        (fun u v => ρ.mat (appendBits x u) (appendBits x v)) := by
    intro x
    let B : Matrix (Fin st → Bool) (Fin st → Bool) ℂ :=
      fun u v => ρ.mat (appendBits x u) (appendBits x v)
    change (finishBuf L L c st).eval.toLinearMap
        ((runRoundsChannel L (emitSingleBitStep L m hm c st)
          (absorbSlotMerge L L c st) O1).toLinearMap
          ((initBuf L L c st).eval.toLinearMap (joinMat (basisState x).mat B))) =
      joinMat (foldTensorStates L fun j => O1 j (padBitToMsg m hm (x j))).mat B
    rw [initBuf_joinMat]
    have hL := hloop L le_rfl x B
    have hfull : (runRoundsChannel L (emitSingleBitStep L m hm c st)
        (absorbSlotMerge L L c st) O1).toLinearMap
        (joinMat (basisState x).mat (joinMat (zeroState (L * c)).mat B)) =
        joinMat (basisState x).mat
          (joinMat (foldTensorStates L fun i => O1 i (padBitToMsg m hm (x i))).mat B) := by
      simpa [Fin.isLt] using hL
    rw [hfull, finishBuf_joinMat]
  trans ∑ x : Fin L → Bool,
      joinMat (foldTensorStates L fun j => O1 j (padBitToMsg m hm (x j))).mat
        (fun u v => ρ.mat (appendBits x u) (appendBits x v))
  · exact Finset.sum_congr rfl fun x _ => hterm x
  · ext p q
    simp only [Matrix.sum_apply, joinMat, classicalOracleStep_toLinearMap_apply]

/-- Exact block simulation identity for pair queries (`mW = L + L`). -/
theorem pairBitBlock_eq {L m c st : ℕ} (hm : 1 ≤ m)
    (O2 : Fin L → (Fin (m + m) → Bool) → QubitState c) (ρ : QubitState ((L + L) + st)) :
    (finishBuf (L + L) L c st).eval.applyState
      (TwoPhaseOracleAdversary.runRounds L
        (emitPairBitStep L m hm c st) (absorbSlotMerge (L + L) L c st) O2
        ((initBuf (L + L) L c st).eval.applyState
          (((QProg.dephase (L + L)).onLeft st).eval.applyState ρ))) =
      (classicalOracleStep (stateQ := st) (fun mm : Fin (L + L) → Bool =>
        foldTensorStates L fun j => O2 j (appendBits
          (padBitToMsg m hm ((splitBitsEquiv L L mm).1 j))
          (padBitToMsg m hm ((splitBitsEquiv L L mm).2 j))))).applyState ρ := by
  have hloop : ∀ (k : ℕ) (hk : k ≤ L) (mm : Fin (L + L) → Bool)
      (B : Matrix (Fin st → Bool) (Fin st → Bool) ℂ),
      (runRoundsChannel k
        (fun j : Fin k => emitPairBitStep L m hm c st ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
        (fun j : Fin k => absorbSlotMerge (L + L) L c st ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
        (fun j : Fin k => O2 ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)).toLinearMap
        (joinMat (basisState mm).mat (joinMat (zeroState (L * c)).mat B)) =
      joinMat (basisState mm).mat
        (joinMat (foldTensorStates L fun i =>
          if i.val < k then O2 i (appendBits
            (padBitToMsg m hm ((splitBitsEquiv L L mm).1 i))
            (padBitToMsg m hm ((splitBitsEquiv L L mm).2 i)))
          else zeroState c).mat B) := by
    intro k hk mm B
    induction k with
    | zero =>
      rw [runRoundsChannel, CPTPChannel.id_toLinearMap, LinearMap.id_apply,
        zeroState_eq_foldTensorStates L c]
      simp
    | succ k ih =>
      simp only [runRoundsChannel, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
        Fin.val_castSucc]
      rw [ih (Nat.le_of_succ_le hk), emitPairBitStep_joinMat, classicalOracleStep_joinMat,
        absorbSlotMerge_joinMat]
      congr 3; congr 1; funext i
      simp only [Fin.val_last]
      by_cases hi : i = ⟨k, hk⟩
      · subst hi; simp
      · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
        rw [Function.update_of_ne hi]
        have hiff : (i.val < k + 1) ↔ (i.val < k) := by omega
        simp [hiff]
  rw [← runRoundsChannel_applyState]
  apply DensityState.ext
  simp only [CPTPChannel.applyState_mat, dephase_onLeft_toLinearMap, map_sum]
  have hterm : ∀ mm : Fin (L + L) → Bool,
      (finishBuf (L + L) L c st).eval.toLinearMap
        ((runRoundsChannel L (emitPairBitStep L m hm c st)
          (absorbSlotMerge (L + L) L c st) O2).toLinearMap
          ((initBuf (L + L) L c st).eval.toLinearMap
            (joinMat (basisState mm).mat
              (fun u v => ρ.mat (appendBits mm u) (appendBits mm v))))) =
      joinMat (foldTensorStates L fun j => O2 j (appendBits
          (padBitToMsg m hm ((splitBitsEquiv L L mm).1 j))
          (padBitToMsg m hm ((splitBitsEquiv L L mm).2 j)))).mat
        (fun u v => ρ.mat (appendBits mm u) (appendBits mm v)) := by
    intro mm
    let B : Matrix (Fin st → Bool) (Fin st → Bool) ℂ :=
      fun u v => ρ.mat (appendBits mm u) (appendBits mm v)
    change (finishBuf (L + L) L c st).eval.toLinearMap
        ((runRoundsChannel L (emitPairBitStep L m hm c st)
          (absorbSlotMerge (L + L) L c st) O2).toLinearMap
          ((initBuf (L + L) L c st).eval.toLinearMap (joinMat (basisState mm).mat B))) =
      joinMat (foldTensorStates L fun j => O2 j (appendBits
          (padBitToMsg m hm ((splitBitsEquiv L L mm).1 j))
          (padBitToMsg m hm ((splitBitsEquiv L L mm).2 j)))).mat B
    rw [initBuf_joinMat]
    have hL := hloop L le_rfl mm B
    have hfull : (runRoundsChannel L (emitPairBitStep L m hm c st)
        (absorbSlotMerge (L + L) L c st) O2).toLinearMap
        (joinMat (basisState mm).mat (joinMat (zeroState (L * c)).mat B)) =
        joinMat (basisState mm).mat
          (joinMat (foldTensorStates L fun i => O2 i (appendBits
            (padBitToMsg m hm ((splitBitsEquiv L L mm).1 i))
            (padBitToMsg m hm ((splitBitsEquiv L L mm).2 i)))).mat B) := by
      simpa [Fin.isLt] using hL
    rw [hfull, finishBuf_joinMat]
  trans ∑ mm : Fin (L + L) → Bool,
      joinMat (foldTensorStates L fun j => O2 j (appendBits
          (padBitToMsg m hm ((splitBitsEquiv L L mm).1 j))
          (padBitToMsg m hm ((splitBitsEquiv L L mm).2 j)))).mat
        (fun u v => ρ.mat (appendBits mm u) (appendBits mm v))
  · exact Finset.sum_congr rfl fun mm _ => hterm mm
  · ext p q
    simp only [Matrix.sum_apply, joinMat, classicalOracleStep_toLinearMap_apply]

/-- Composing `copyBits L` before a pair-query oracle matches a single-query oracle on `(x, x)`. -/
theorem classicalOracleStep_copyBits_eq {L qOut st : ℕ}
    (O2 : (Fin (L + L) → Bool) → QubitState qOut) (ρ : QubitState (L + st)) :
    (classicalOracleStep (stateQ := st) O2).applyState
        (((QProg.copyBits L).onLeft st).eval.applyState
          (((QProg.dephase L).onLeft st).eval.applyState ρ)) =
      (classicalOracleStep (stateQ := st) (fun x : Fin L → Bool => O2 (appendBits x x))).applyState
        ρ := by
  apply DensityState.ext
  rw [CPTPChannel.applyState_mat, CPTPChannel.applyState_mat, CPTPChannel.applyState_mat,
    CPTPChannel.applyState_mat, dephase_onLeft_toLinearMap, map_sum, map_sum]
  have hterm : ∀ x : Fin L → Bool,
      (classicalOracleStep (stateQ := st) O2).toLinearMap
        (((QProg.copyBits L).onLeft st).eval.toLinearMap
          (joinMat (basisState x).mat
            (fun u v => ρ.mat (appendBits x u) (appendBits x v)))) =
      joinMat (O2 (appendBits x x)).mat
        (fun u v => ρ.mat (appendBits x u) (appendBits x v)) := by
    intro x
    let B : Matrix (Fin st → Bool) (Fin st → Bool) ℂ :=
      fun u v => ρ.mat (appendBits x u) (appendBits x v)
    change (classicalOracleStep (stateQ := st) O2).toLinearMap
        (((QProg.copyBits L).onLeft st).eval.toLinearMap (joinMat (basisState x).mat B)) =
      joinMat (O2 (appendBits x x)).mat B
    rw [eval_onLeft_joinMat, ← CPTPChannel.applyState_mat, QProg.eval_copyBits_basisState,
      classicalOracleStep_joinMat]
  trans ∑ x : Fin L → Bool,
      joinMat (O2 (appendBits x x)).mat
        (fun u v => ρ.mat (appendBits x u) (appendBits x v))
  · exact Finset.sum_congr rfl fun x _ => hterm x
  · ext p q
    simp only [Matrix.sum_apply, joinMat, classicalOracleStep_toLinearMap_apply]

end

end Papers.arxiv_2605_27647
