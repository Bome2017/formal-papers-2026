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

public import Papers.arxiv_2605_27647.PiratesCompiler
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generic Slot-Hybrid Multi-Query Compiler

Compiles a `CloneAdversary S t t'` together with fixed `(dk, b)` and one factored oracle slot
`(encSplit, chalSplit, encJoin)` into a `MultiQueryAdversary qIn qOut` making
`adv.C.q₁ n + t n + adv.C.q₂ n` adaptive queries to an external oracle `O : (Fin (qIn n) → Bool) →
QubitState (qOut n)`.

Reused by both Step B of Theorem 3.7 (`ExpandedSchemeSecurity.lean`, via
`IsReusableINDCPA.multiChallenge_negligible`) and Corollary 3.8 (`NormalFormExpansion.lean`, via
`IsPseudorandom.multiChallenge_negligible`).

## Main definitions

* `inducedSlotOracle`: single-query oracle induced by `(splitProg, joinProg)` and oracle `O`.
* `slotHybridAdv`: compiled `MultiQueryAdversary qIn qOut` simulating `adv` and `piratesEvalProg`.

## Main results

* `slotHybridAdv_eval_measureFirstBit`: exact probability identity equating `slotHybridAdv` run
  with oracle `O` to `piratesWinProb adv n dk b (adv.C.runTwoPhase n (O_enc O) (O_chal O)^⊗t)`.
-/

namespace Papers.arxiv_2605_27647

open scoped Matrix ComplexOrder BigOperators NNReal ENNReal
open Matrix Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability QuantumEncScheme

public section

/-! ### Oracle Sandwich and Shift-Buffer Primitives -/

/-- Oracle induced by pre-processing `splitP : QProg mW (qIn + auxW)`, querying `O` on the left
`qIn` qubits, and post-processing `joinP : QProg (qOut + auxW) ctW`. -/
@[expose]
noncomputable def inducedSlotOracle {mW qIn qOut auxW ctW : ℕ}
    (splitP : QProg mW (qIn + auxW)) (joinP : QProg (qOut + auxW) ctW)
    (O : (Fin qIn → Bool) → QubitState qOut) (m : Fin mW → Bool) : QubitState ctW :=
  joinP.eval.applyState
    ((classicalOracleStep (stateQ := auxW) O).applyState (splitP.eval.applyState (basisState m)))

/-- Pointwise evaluation of `inducedSlotOracle` on a classical query `m`. -/
theorem inducedSlotOracle_apply {mW qIn qOut auxW ctW : ℕ}
    (splitP : QProg mW (qIn + auxW)) (joinP : QProg (qOut + auxW) ctW)
    (O : (Fin qIn → Bool) → QubitState qOut) (m : Fin mW → Bool) :
    inducedSlotOracle splitP joinP O m =
      joinP.eval.applyState
        ((classicalOracleStep (stateQ := auxW) O).applyState
          (splitP.eval.applyState (basisState m))) := rfl

/-- Dephasing the left `mW` qubits equals `classicalOracleStep basisState`. -/
theorem eval_dephase_onLeft_eq_classicalOracleStep {mW st : ℕ} :
    ((QProg.dephase mW).onLeft st).eval =
      classicalOracleStep (stateQ := st) (fun x : Fin mW → Bool => basisState x) := by
  apply CPTPChannel.ext; ext M p q
  simp only [QProg.eval_onLeft, QProg.eval_dephase, CPTPChannel.comp_toLinearMap,
    LinearMap.comp_apply, CPTPChannel.reindex_toLinearMap_apply,
    CPTPChannel.onLeft_toLinearMap_apply, CPTPChannel.measureAndApply_toLinearMap_apply,
    CPTPChannel.id_toLinearMap, LinearMap.id_apply, classicalDensityBranch_apply, id_eq,
    Equiv.symm_symm, splitBitsEquiv_symm_apply, Matrix.of_apply,
    classicalOracleStep_toLinearMap_apply, basisState_mat_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : (splitBitsEquiv mW st p).1 = x ∧ (splitBitsEquiv mW st q).1 = x
  · rcases h with ⟨hp, hq⟩
    simp only [hp, hq, and_self, ↓reduceIte, one_mul]
  · simp [h]

private theorem eval_comp_applyState {m k n : ℕ} (P : QProg m k) (Q : QProg k n)
    (ρ : QubitState m) :
    (P.comp Q).eval.applyState ρ = Q.eval.applyState (P.eval.applyState ρ) := by
  rw [QProg.eval_comp, CPTPChannel.comp_applyState]

/-- `classicalOracleStep O` acting on the left `qIn` qubits commutes past an untouched right
register `st` across `assocLR` / `assocRL`. -/
theorem classicalOracleStep_assocLR_joinState {qIn qOut auxW st : ℕ}
    (O : (Fin qIn → Bool) → QubitState qOut)
    (ρ : QubitState (qIn + auxW)) (σ : QubitState st) :
    (QProg.assocRL qOut auxW st).eval.applyState
        ((classicalOracleStep (stateQ := auxW + st) O).applyState
          ((QProg.assocLR qIn auxW st).eval.applyState (joinState ρ σ))) =
      joinState ((classicalOracleStep (stateQ := auxW) O).applyState ρ) σ := by
  apply DensityState.ext; ext p q
  simp only [CPTPChannel.applyState_mat, QProg.eval_assocRL, QProg.eval_assocLR,
    CPTPChannel.reindex_toLinearMap_apply, classicalOracleStep_toLinearMap_apply, joinState_mat,
    submatrix_apply, kroneckerMap_apply]
  have hspR : ∀ z : Fin ((qOut + auxW) + st) → Bool,
      let w := (bitEquiv (finCongr (Nat.add_assoc qOut auxW st).symm)).symm z
      (splitBitsEquiv qOut (auxW + st) w).1 =
        (splitBitsEquiv qOut auxW (splitBitsEquiv (qOut + auxW) st z).1).1 ∧
      (splitBitsEquiv auxW st (splitBitsEquiv qOut (auxW + st) w).2).1 =
        (splitBitsEquiv qOut auxW (splitBitsEquiv (qOut + auxW) st z).1).2 ∧
      (splitBitsEquiv auxW st (splitBitsEquiv qOut (auxW + st) w).2).2 =
        (splitBitsEquiv (qOut + auxW) st z).2 := fun z => by
    refine ⟨?_, ?_, ?_⟩ <;> ext j <;>
      simp only [bitEquiv_symm_apply, splitBitsEquiv_fst,
        splitBitsEquiv_snd] <;>
      exact congrArg z (Fin.ext (by simp [Nat.add_assoc]))
  have hspL : ∀ (x : Fin qIn → Bool) (y : Fin (auxW + st) → Bool),
      let w := (bitEquiv (finCongr (Nat.add_assoc qIn auxW st))).symm (appendBits x y)
      (splitBitsEquiv (qIn + auxW) st w).1 = appendBits x (splitBitsEquiv auxW st y).1 ∧
      (splitBitsEquiv (qIn + auxW) st w).2 = (splitBitsEquiv auxW st y).2 := fun x y => by
    refine ⟨?_, ?_⟩ <;> ext j
    · simp only [bitEquiv_symm_apply, splitBitsEquiv_fst,
        appendBits_apply]
      by_cases hj : j.val < qIn
      · simp only [hj, ↓reduceDIte]
        have hlt : (finCongr (Nat.add_assoc qIn auxW st) (Fin.castAdd st j)).val < qIn := by
          simp [hj]
        simp only [hlt, ↓reduceDIte]
        exact congrArg x (Fin.ext (by simp))
      · simp only [hj, ↓reduceDIte]
        have hge : ¬((finCongr (Nat.add_assoc qIn auxW st) (Fin.castAdd st j)).val < qIn) := by
          simp [hj]
        simp only [hge, ↓reduceDIte]
        exact congrArg y (Fin.ext (by simp))
    · simp only [bitEquiv_symm_apply, splitBitsEquiv_snd,
        appendBits_apply]
      have hge :
          ¬((finCongr (Nat.add_assoc qIn auxW st) (Fin.natAdd (qIn + auxW) j)).val < qIn) := by
        simp; omega
      simp only [hge, ↓reduceDIte]
      exact congrArg y (Fin.ext (by simp; omega))
  rcases hspR p with ⟨hp1, hp2, hp3⟩
  rcases hspR q with ⟨hq1, hq2, hq3⟩
  rw [hp1, hq1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases hspL x (splitBitsEquiv qOut (auxW + st)
    ((bitEquiv (finCongr (Nat.add_assoc qOut auxW st).symm)).symm p)).2 with ⟨hLp1, hLp2⟩
  rcases hspL x (splitBitsEquiv qOut (auxW + st)
    ((bitEquiv (finCongr (Nat.add_assoc qOut auxW st).symm)).symm q)).2 with ⟨hLq1, hLq2⟩
  rw [hLp1, hLp2, hLq1, hLq2, hp2, hp3, hq2, hq3]
  ring

private theorem joinState_mixState_left {α : Type*} [Fintype α] {a b : ℕ}
    (p : PMF α) (f : α → QubitState a) (σ : QubitState b) :
    joinState (mixState p f) σ = mixState p (fun x => joinState (f x) σ) := by
  apply DensityState.ext; ext u v
  rw [joinState_mat, submatrix_apply, kroneckerMap_apply, mixState_mat, mixState_mat,
    Matrix.sum_apply, Matrix.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => by
    simp only [Matrix.smul_apply, Complex.real_smul, joinState_mat, submatrix_apply,
      kroneckerMap_apply]; ring

private theorem joinState_mixState_right {α : Type*} [Fintype α] {a b : ℕ}
    (ρ : QubitState a) (p : PMF α) (g : α → QubitState b) :
    joinState ρ (mixState p g) = mixState p (fun x => joinState ρ (g x)) := by
  apply DensityState.ext; ext u v
  rw [joinState_mat, submatrix_apply, kroneckerMap_apply, mixState_mat, mixState_mat,
    Matrix.sum_apply, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by
    simp only [Matrix.smul_apply, Complex.real_smul, joinState_mat, submatrix_apply,
      kroneckerMap_apply]; ring

private theorem eval_dephase_assocLR_joinState {mW st P : ℕ}
    (σ : QubitState (mW + st)) (τ : QubitState P) :
    ((QProg.dephase mW).onLeft (st + P)).eval.applyState
        ((QProg.assocLR mW st P).eval.applyState (joinState σ τ)) =
      (QProg.assocLR mW st P).eval.applyState
        (joinState (((QProg.dephase mW).onLeft st).eval.applyState σ) τ) := by
  have h1 := classicalOracleStep_assocLR_joinState (qIn := mW) (qOut := mW) (auxW := st) (st := P)
    (fun x => basisState x) σ τ
  have h2 := congrArg (QProg.assocLR mW st P).eval.applyState h1
  have hcancel : ∀ ω : QubitState (mW + (st + P)),
      (QProg.assocLR mW st P).eval.applyState ((QProg.assocRL mW st P).eval.applyState ω) = ω := by
    intro ω
    apply DensityState.ext; ext u v
    simp only [QProg.eval_assocLR, QProg.eval_assocRL, CPTPChannel.reindex_applyState,
      reindexState_mat, submatrix_apply]
    have hinv : ∀ z : Fin (mW + (st + P)) → Bool,
        (bitEquiv (finCongr (Nat.add_assoc mW st P).symm)).symm
          ((bitEquiv (finCongr (Nat.add_assoc mW st P))).symm z) = z := fun z => by
      ext j; simp [bitEquiv_symm_apply]
    rw [hinv u, hinv v]
  rw [hcancel] at h2
  simpa only [eval_dephase_onLeft_eq_classicalOracleStep] using h2

/-- Prepend `zeroState a` on the left of a `b`-qubit register. -/
private def prependZero (a b : ℕ) : QProg b (a + b) :=
  (QProg.appendZero b a).comp (QProg.swap b a)

private theorem cost_prependZero (a b : ℕ) : (prependZero a b).cost = 2 * a + b := by
  simp only [prependZero, QProg.cost_comp, QProg.cost_appendZero, QProg.cost_swap]; omega

private theorem eval_prependZero_applyState {a b : ℕ} (ρ : QubitState b) :
    (prependZero a b).eval.applyState ρ = joinState (zeroState a) ρ := by
  simp only [prependZero, QProg.eval_comp, CPTPChannel.comp_applyState,
    QProg.eval_appendZero_applyState, QProg.eval_swap_joinState]

/-- Trace out the left `a` qubits of an `(a + b)`-qubit register. -/
private def dropLeft (a b : ℕ) : QProg (a + b) b :=
  (QProg.swap a b).comp (QProg.traceRight b a)

private theorem cost_dropLeft (a b : ℕ) : (dropLeft a b).cost = 2 * a + b := by
  simp only [dropLeft, QProg.cost_comp, QProg.cost_swap, QProg.cost_traceRight]; omega

private theorem eval_dropLeft_joinState {a b : ℕ} (ρ : QubitState a) (σ : QubitState b) :
    (dropLeft a b).eval.applyState (joinState ρ σ) = σ := by
  simp only [dropLeft, QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_swap_joinState,
    QProg.eval_traceRight_joinState]

/-- Right-shift a `t`-slot buffer of `ctW`-qubit states, inserting a fresh `ctW`-qubit state on
the left and tracing out the rightmost slot (`0 < t`). -/
private def shiftInSlot (t ctW : ℕ) (ht : 0 < t) : QProg (ctW + t * ctW) (t * ctW) :=
  have hR : t * ctW = (t - 1) * ctW + ctW := by
    cases t with
    | zero => omega
    | succ k => simp [Nat.succ_mul]
  have hL : ctW + (t - 1) * ctW = t * ctW := by
    cases t with
    | zero => omega
    | succ k => rw [Nat.succ_mul, Nat.add_comm]; simp
  (((QProg.id ctW).tensor (QProg.reindex (finCongr hR))).comp
    (QProg.assocRL ctW ((t - 1) * ctW) ctW)).comp
    ((QProg.traceRight (ctW + (t - 1) * ctW) ctW).comp (QProg.reindex (finCongr hL)))

private theorem cost_shiftInSlot (t ctW : ℕ) (ht : 0 < t) :
    (shiftInSlot t ctW ht).cost ≤ 4 * (t * ctW) + 3 * ctW := by
  dsimp only [shiftInSlot]
  simp only [QProg.cost_comp, QProg.cost_tensor, QProg.cost_id, QProg.cost_reindex,
    QProg.cost_assocRL, QProg.cost_traceRight]
  have h1 : (t - 1) * ctW ≤ t * ctW := Nat.mul_le_mul_right ctW (Nat.sub_le t 1)
  have h2 : ctW ≤ t * ctW := Nat.le_mul_of_pos_left ctW ht
  omega

private theorem eval_shiftInSlot_joinState {t ctW : ℕ} (ht : 0 < t)
    (σ : QubitState ctW) (slots : Fin t → QubitState ctW) :
    (shiftInSlot t ctW ht).eval.applyState (joinState σ (foldTensorStates t slots)) =
      foldTensorStates t (fun i =>
        if _h : i.val = 0 then σ else slots ⟨i.val - 1, by have := i.isLt; omega⟩) := by
  cases t with
  | zero => omega
  | succ k =>
    dsimp only [shiftInSlot]
    simp only [QProg.eval_comp, CPTPChannel.comp_applyState,
      QProg.eval_tensor_joinState, QProg.eval_id, CPTPChannel.id_applyState]
    have hsplit : (QProg.reindex (finCongr (by simp [Nat.succ_mul] :
        (k + 1) * ctW = k * ctW + ctW))).eval.applyState (foldTensorStates (k + 1) slots) =
        joinState (foldTensorStates k fun i => slots i.castSucc) (slots (Fin.last k)) := by
      apply DensityState.ext; ext a b
      rw [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat, submatrix_apply,
        joinState_mat, submatrix_apply, kroneckerMap_apply, foldTensorStates_mat,
        foldTensorStates_mat, Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        congr 1 <;> ext j <;>
          simp only [bitEquiv_symm_apply, splitBitsEquiv_fst] <;>
          exact congrArg _ (Fin.ext (by simp))
      · congr 1 <;> ext j <;>
          simp only [bitEquiv_symm_apply, splitBitsEquiv_snd] <;>
          exact congrArg _ (Fin.ext (by simp))
    rw [hsplit, QProg.eval_assocRL_joinState, QProg.eval_traceRight_joinState]
    apply DensityState.ext; ext a b
    simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
      submatrix_apply, joinState_mat, kroneckerMap_apply, foldTensorStates_mat]
    rw [Fin.prod_univ_succ]
    congr 1
    · simp only [Fin.val_zero, ↓reduceDIte]
      congr 1 <;> ext t' <;>
        simp only [splitBitsEquiv_fst, bitEquiv_symm_apply,
          zero_mul, zero_add] <;>
        exact congrArg _ (Fin.ext (by simp))
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel]
      congr 1 <;> ext t' <;>
        simp only [splitBitsEquiv_snd, bitEquiv_symm_apply] <;>
        exact congrArg _ (Fin.ext (by simp [Nat.succ_mul]; omega))

/-- Copy `mm` from `(mm, (ctBuf, R))`, apply `chalSplit` to the copy, and pack into
`qIn + (auxW + (mm + (ctBuf + R)))`. -/
private noncomputable def chalEmitProg {mmW qIn auxW : ℕ} (t ctW R : ℕ)
    (chalSplit : QProg mmW (qIn + auxW)) :
    QProg (mmW + (t * ctW + R)) (qIn + (auxW + (mmW + (t * ctW + R)))) :=
  (((QProg.copyBits mmW).onLeft (t * ctW + R)).comp
    (QProg.assocLR mmW mmW (t * ctW + R))).comp
    ((chalSplit.onLeft (mmW + (t * ctW + R))).comp
      (QProg.assocLR qIn auxW (mmW + (t * ctW + R))))

private theorem cost_chalEmitProg {mmW qIn auxW : ℕ} (t ctW R : ℕ)
    (chalSplit : QProg mmW (qIn + auxW)) :
    (chalEmitProg t ctW R chalSplit).cost =
      chalSplit.cost + 5 * mmW + qIn + auxW + 2 * (t * ctW + R) := by
  simp only [chalEmitProg, QProg.cost_comp, QProg.cost_onLeft, QProg.cost_copyBits,
    QProg.cost_assocLR]
  omega

/-- Join `(qOut, auxW)` via `encJoin` and shift the resulting `ctW`-qubit ciphertext into the
`t`-slot buffer inside `mmW + (t * ctW + R)`. -/
private def chalAbsorbProg {mmW qOut auxW : ℕ} (t ctW R : ℕ) (ht : 0 < t)
    (encJoin : QProg (qOut + auxW) ctW) :
    QProg (qOut + (auxW + (mmW + (t * ctW + R)))) (mmW + (t * ctW + R)) :=
  ((QProg.assocRL qOut auxW (mmW + (t * ctW + R))).comp
    (encJoin.onLeft (mmW + (t * ctW + R)))).comp
    (((QProg.assocRL ctW mmW (t * ctW + R)).comp
      (((QProg.swap ctW mmW).onLeft (t * ctW + R)).comp
        (QProg.assocLR mmW ctW (t * ctW + R)))).comp
      (((QProg.assocRL ctW (t * ctW) R).comp ((shiftInSlot t ctW ht).onLeft R)).onRight mmW))

private theorem cost_chalAbsorbProg {qOut auxW : ℕ} (mmW t ctW R : ℕ) (ht : 0 < t)
    (encJoin : QProg (qOut + auxW) ctW) :
    (chalAbsorbProg (mmW := mmW) t ctW R ht encJoin).cost ≤
      encJoin.cost + qOut + auxW + 4 * mmW + 8 * (t * ctW) + 9 * ctW + 4 * R := by
  dsimp only [chalAbsorbProg]
  simp only [QProg.cost_comp, QProg.cost_onLeft, QProg.cost_onRight, QProg.cost_assocRL,
    QProg.cost_assocLR, QProg.cost_swap]
  have hs := cost_shiftInSlot t ctW ht
  omega

private theorem eval_chalRound_joinState {mmW qIn qOut auxW ctW R : ℕ} (t : ℕ) (ht : 0 < t)
    (chalSplit : QProg mmW (qIn + auxW)) (encJoin : QProg (qOut + auxW) ctW)
    (O : (Fin qIn → Bool) → QubitState qOut)
    (mm : Fin mmW → Bool) (slots : Fin t → QubitState ctW) (ρ : QubitState R) :
    (chalAbsorbProg t ctW R ht encJoin).eval.applyState
        ((classicalOracleStep (stateQ := auxW + (mmW + (t * ctW + R))) O).applyState
          ((chalEmitProg t ctW R chalSplit).eval.applyState
            (joinState (basisState mm) (joinState (foldTensorStates t slots) ρ)))) =
      joinState (basisState mm)
        (joinState
          (foldTensorStates t fun i =>
            if i.val = 0 then inducedSlotOracle chalSplit encJoin O mm
            else slots ⟨i.val - 1, by have := i.isLt; omega⟩) ρ) := by
  dsimp only [chalEmitProg, chalAbsorbProg]
  simp only [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_onLeft_joinState,
    QProg.eval_copyBits_basisState, ← joinState_basisState, QProg.eval_assocLR_joinState]
  rw [classicalOracleStep_assocLR_joinState, QProg.eval_onLeft_joinState]
  simp only [QProg.eval_assocRL_joinState, QProg.eval_onLeft_joinState, QProg.eval_swap_joinState,
    QProg.eval_assocLR_joinState, QProg.eval_onRight_joinState, QProg.eval_comp,
    CPTPChannel.comp_applyState, eval_shiftInSlot_joinState]
  rfl

/-- Fixed `0`-query challenge transition when `t = 0`: runs `preFinish`, traces out `mm`, prepends
`zeroState (0 * ctW)`, and runs `postInit` on the left of `pirAdvW`. -/
private def zeroChalProg {S : QuantumEncScheme} {t t' : ℕ → ℕ}
    (adv : CloneAdversary S t t') (n : ℕ) (ht0 : t n = 0) :
    QProg (adv.C.stateQ n + t' n * adv.pirateAdviceQ n)
      (adv.C.stateQ n + t' n * adv.pirateAdviceQ n) :=
  let P := t' n * adv.pirateAdviceQ n
  have h0 : 0 + adv.C.stateQ n = t n * S.ℓ_ct n + adv.C.stateQ n := by simp [ht0]
  (((adv.C.preFinish n).comp
    (((dropLeft (S.ℓ_m n + S.ℓ_m n) (adv.C.stateQ n)).comp
      ((prependZero 0 (adv.C.stateQ n)).comp (QProg.reindex (finCongr h0)))).comp
      (adv.C.postInit n))).onLeft P)

private theorem cost_zeroChalProg {S : QuantumEncScheme} {t t' : ℕ → ℕ}
    (adv : CloneAdversary S t t') (n : ℕ) (ht0 : t n = 0) :
    (zeroChalProg adv n ht0).cost ≤
      (adv.C.preFinish n).cost + (adv.C.postInit n).cost +
        4 * S.ℓ_m n + 3 * adv.C.stateQ n := by
  dsimp only [zeroChalProg]
  simp only [QProg.cost_onLeft, QProg.cost_comp, cost_dropLeft, cost_prependZero,
    QProg.cost_reindex]
  omega

private theorem eval_zeroChalProg_joinState {S : QuantumEncScheme} {t t' : ℕ → ℕ}
    (adv : CloneAdversary S t t') (n : ℕ) (ht0 : t n = 0)
    (O_chal : (Fin (S.ℓ_m n + S.ℓ_m n) → Bool) → QubitState (S.ℓ_ct n))
    (σ : QubitState (adv.C.stateQ n)) (τ : QubitState (t' n * adv.pirateAdviceQ n)) :
    (zeroChalProg adv n ht0).eval.applyState (joinState σ τ) =
      joinState
        ((adv.C.postInit n).eval.applyState
          ((classicalOracleStep (stateQ := adv.C.stateQ n)
            (fun mm => tensorPowQubits (t n) (O_chal mm))).applyState
            ((adv.C.preFinish n).eval.applyState σ))) τ := by
  dsimp only [zeroChalProg]
  rw [QProg.eval_onLeft_joinState]
  congr 1
  simp only [QProg.eval_comp, CPTPChannel.comp_applyState]
  congr 1
  obtain ⟨p, ρ_st, hmix⟩ := classicalOracleStep_eq_mixState
    (qIn := S.ℓ_m n + S.ℓ_m n) (stateQ := adv.C.stateQ n) ((adv.C.preFinish n).eval.applyState σ)
  rw [hmix (fun mm => tensorPowQubits (t n) (O_chal mm))]
  have hdeph_drop : (dropLeft (S.ℓ_m n + S.ℓ_m n) (adv.C.stateQ n)).eval =
      (dropLeft (S.ℓ_m n + S.ℓ_m n) (adv.C.stateQ n)).eval.comp
        ((QProg.dephase (S.ℓ_m n + S.ℓ_m n)).onLeft (adv.C.stateQ n)).eval := by
    apply CPTPChannel.ext; ext M a b
    simp only [dropLeft, QProg.eval_comp, QProg.eval_swap, QProg.eval_traceRight,
      eval_dephase_onLeft_eq_classicalOracleStep, CPTPChannel.comp_toLinearMap,
      LinearMap.comp_apply, CPTPChannel.partialTraceRight_toLinearMap,
      CPTPChannel.reindex_toLinearMap_apply, partialTraceRight_apply,
      classicalOracleStep_toLinearMap_apply, splitBitsEquiv_symm_apply, basisState_mat_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsw : ∀ z : Fin (adv.C.stateQ n) → Bool,
        (bitEquiv ((finSumFinEquiv.symm.trans
          (Equiv.sumComm (Fin (S.ℓ_m n + S.ℓ_m n)) (Fin (adv.C.stateQ n)))).trans
          finSumFinEquiv)).symm (appendBits z r) = appendBits r z := fun z => by
      ext j; rw [bitEquiv_symm_apply]
      revert j
      refine Fin.addCases (fun u => ?_) (fun u => ?_)
      · simp [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_apply_right, appendBits_fst,
          appendBits_snd]
      · simp [finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left, appendBits_fst,
          appendBits_snd]
    rw [hsw a, hsw b, Finset.sum_eq_single r]
    · simp [splitBitsEquiv_appendBits]
    · intro x _ hx; simp [splitBitsEquiv_appendBits, Ne.symm hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [← CPTPChannel.comp_applyState (QProg.reindex _).eval,
    ← CPTPChannel.comp_applyState _ (dropLeft _ _).eval, hdeph_drop,
    CPTPChannel.comp_applyState, CPTPChannel.comp_applyState, CPTPChannel.comp_applyState,
    eval_dephase_onLeft_eq_classicalOracleStep, hmix basisState, CPTPChannel.applyState_mixState,
    CPTPChannel.applyState_mixState, CPTPChannel.applyState_mixState]
  congr 1; funext mm
  rw [eval_dropLeft_joinState, eval_prependZero_applyState]
  apply DensityState.ext; ext a b
  simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat, submatrix_apply,
    joinState_mat, kroneckerMap_apply]
  have h0eq : ∀ z : Fin (t n * S.ℓ_ct n + adv.C.stateQ n) → Bool,
      let w := (bitEquiv (finCongr (by simp [ht0] :
        0 + adv.C.stateQ n = t n * S.ℓ_ct n + adv.C.stateQ n))).symm z
      (splitBitsEquiv 0 (adv.C.stateQ n) w).2 =
        (splitBitsEquiv (t n * S.ℓ_ct n) (adv.C.stateQ n) z).2 := fun z => by
    ext j
    simp only [bitEquiv_symm_apply, splitBitsEquiv_snd]
    exact congrArg z (Fin.ext (by simp [ht0]))
  have htr0 : (zeroState 0).mat (splitBitsEquiv 0 (adv.C.stateQ n)
        ((bitEquiv (finCongr (by simp [ht0] :
          0 + adv.C.stateQ n = t n * S.ℓ_ct n + adv.C.stateQ n))).symm a)).1
        (splitBitsEquiv 0 (adv.C.stateQ n)
        ((bitEquiv (finCongr (by simp [ht0] :
          0 + adv.C.stateQ n = t n * S.ℓ_ct n + adv.C.stateQ n))).symm b)).1 =
      (tensorPowQubits (t n) (O_chal mm)).mat
        (splitBitsEquiv (t n * S.ℓ_ct n) (adv.C.stateQ n) a).1
        (splitBitsEquiv (t n * S.ℓ_ct n) (adv.C.stateQ n) b).1 := by
    have hcard : t n * S.ℓ_ct n = 0 := by simp [ht0]
    have htr1 := (zeroState 0).trace_eq_one
    have htr2 := (tensorPowQubits (t n) (O_chal mm)).trace_eq_one
    have hsub1 : Unique (Fin 0 → Bool) := Unique.mk' _
    have hsub2 : Unique (Fin (t n * S.ℓ_ct n) → Bool) :=
      { default := fun _ => false, uniq := fun f => by ext i; exact absurd i.isLt (by omega) }
    simp only [Matrix.trace, Matrix.diag_apply] at htr1 htr2
    rw [Fintype.sum_unique] at htr1 htr2
    have hzero : ∀ x y : Fin 0 → Bool, (zeroState 0).mat x y = 1 := fun x y => by
      rw [← htr1]; congr 1 <;> exact Subsingleton.elim _ _
    have hpow : ∀ x y : Fin (t n * S.ℓ_ct n) → Bool,
        (tensorPowQubits (t n) (O_chal mm)).mat x y = 1 := fun x y => by
      rw [← htr2]; congr 1 <;> exact Subsingleton.elim _ _
    rw [hzero, hpow]
  rw [h0eq a, h0eq b, htr0]

/-! ### Per-Round Step, Merge, and Finish Programs -/

/-- Unpack `auxW + (mmW + (ctBufW + R))` down to `R`. -/
private def unpackWorkspace (auxW mmW ctBufW R : ℕ) :
    QProg (auxW + (mmW + (ctBufW + R))) R :=
  (dropLeft auxW (mmW + (ctBufW + R))).comp
    ((dropLeft mmW (ctBufW + R)).comp (dropLeft ctBufW R))

private theorem cost_unpackWorkspace (auxW mmW ctBufW R : ℕ) :
    (unpackWorkspace auxW mmW ctBufW R).cost =
      2 * auxW + 3 * mmW + 4 * ctBufW + 3 * R := by
  simp only [unpackWorkspace, QProg.cost_comp, cost_dropLeft]; omega

private theorem eval_unpackWorkspace {auxW mmW ctBufW R : ℕ}
    (a : QubitState auxW) (b : QubitState mmW) (c : QubitState ctBufW) (d : QubitState R) :
    (unpackWorkspace auxW mmW ctBufW R).eval.applyState
        (joinState a (joinState b (joinState c d))) = d := by
  simp only [unpackWorkspace, QProg.eval_comp, CPTPChannel.comp_applyState,
    eval_dropLeft_joinState]

/-- Pack `R` into `auxW + (mmW + (ctBufW + R))` by prepending zero registers. -/
private def packWorkspace (auxW mmW ctBufW R : ℕ) :
    QProg R (auxW + (mmW + (ctBufW + R))) :=
  (prependZero ctBufW R).comp
    ((prependZero mmW (ctBufW + R)).comp (prependZero auxW (mmW + (ctBufW + R))))

private theorem cost_packWorkspace (auxW mmW ctBufW R : ℕ) :
    (packWorkspace auxW mmW ctBufW R).cost =
      2 * auxW + 3 * mmW + 4 * ctBufW + 3 * R := by
  simp only [packWorkspace, QProg.cost_comp, cost_prependZero]; omega

private theorem eval_packWorkspace {auxW mmW ctBufW R : ℕ} (d : QubitState R) :
    (packWorkspace auxW mmW ctBufW R).eval.applyState d =
      joinState (zeroState auxW) (joinState (zeroState mmW) (joinState (zeroState ctBufW) d)) := by
  simp only [packWorkspace, QProg.eval_comp, CPTPChannel.comp_applyState,
    eval_prependZero_applyState]

/-- Single pre/post encryption query step compiled onto workspace `auxW + (mmW + (ctBufW + R))`. -/
private def encRoundStep {mW qIn auxW st P : ℕ} (mmW ctBufW : ℕ)
    (preOp : QProg (st + P) (st + P)) (advStep : QProg st (mW + st))
    (encSplit : QProg mW (qIn + auxW)) :
    QProg (auxW + (mmW + (ctBufW + (st + P)))) (qIn + (auxW + (mmW + (ctBufW + (st + P))))) :=
  let R := st + P
  let bufW := mmW + (ctBufW + R)
  ((((unpackWorkspace auxW mmW ctBufW R).comp preOp).comp
    (((advStep.onLeft P).comp (QProg.assocLR mW st P)).comp
      (((QProg.dephase mW).onLeft R).comp (encSplit.onLeft R)))).comp
    (((prependZero ctBufW R).comp (prependZero mmW (ctBufW + R))).onRight (qIn + auxW))).comp
    (QProg.assocLR qIn auxW bufW)

private theorem cost_encRoundStep {mW qIn auxW st P : ℕ} (mmW ctBufW : ℕ)
    (preOp : QProg (st + P) (st + P)) (advStep : QProg st (mW + st))
    (encSplit : QProg mW (qIn + auxW)) :
    (encRoundStep mmW ctBufW preOp advStep encSplit).cost ≤
      preOp.cost + advStep.cost + encSplit.cost +
        4 * auxW + 8 * mmW + 8 * ctBufW + 8 * (st + P) + 4 * mW + qIn := by
  simp only [encRoundStep, QProg.cost_comp, cost_unpackWorkspace, QProg.cost_onLeft,
    QProg.cost_onRight, QProg.cost_assocLR, QProg.cost_dephase, cost_prependZero]
  omega

/-- Single pre/post encryption query merge compiled onto workspace `auxW + (mmW + (ctBufW + R))`. -/
private def encRoundMerge {ctW qOut auxW st P : ℕ} (mmW ctBufW : ℕ)
    (advMerge : QProg (ctW + st) st) (encJoin : QProg (qOut + auxW) ctW) :
    QProg (qOut + (auxW + (mmW + (ctBufW + (st + P))))) (auxW + (mmW + (ctBufW + (st + P)))) :=
  let R := st + P
  let bufW := mmW + (ctBufW + R)
  (((QProg.assocRL qOut auxW bufW).comp (encJoin.onLeft bufW)).comp
    (((dropLeft mmW (ctBufW + R)).comp (dropLeft ctBufW R)).onRight ctW)).comp
    (((QProg.assocRL ctW st P).comp (advMerge.onLeft P)).comp (packWorkspace auxW mmW ctBufW R))

private theorem cost_encRoundMerge {ctW qOut auxW st : ℕ} (P mmW ctBufW : ℕ)
    (advMerge : QProg (ctW + st) st) (encJoin : QProg (qOut + auxW) ctW) :
    (encRoundMerge (P := P) mmW ctBufW advMerge encJoin).cost ≤
      advMerge.cost + encJoin.cost +
        4 * auxW + 8 * mmW + 8 * ctBufW + 8 * (st + P) + 2 * ctW + 2 * qOut := by
  simp only [encRoundMerge, QProg.cost_comp, QProg.cost_assocRL, QProg.cost_onLeft,
    QProg.cost_onRight, cost_dropLeft, cost_packWorkspace]
  omega

private theorem eval_encRound_applyState {mW ctW qIn qOut auxW st P : ℕ} (mmW ctBufW : ℕ)
    (advStep : QProg st (mW + st)) (advMerge : QProg (ctW + st) st)
    (encSplit : QProg mW (qIn + auxW)) (encJoin : QProg (qOut + auxW) ctW)
    (O : (Fin qIn → Bool) → QubitState qOut)
    (σ : QubitState st) (τ : QubitState P) :
    (encRoundMerge mmW ctBufW advMerge encJoin).eval.applyState
        ((classicalOracleStep (stateQ := auxW + (mmW + (ctBufW + (st + P)))) O).applyState
          ((encRoundStep mmW ctBufW (QProg.id (st + P)) advStep encSplit).eval.applyState
            (joinState (zeroState auxW)
              (joinState (zeroState mmW) (joinState (zeroState ctBufW) (joinState σ τ)))))) =
      joinState (zeroState auxW)
        (joinState (zeroState mmW)
          (joinState (zeroState ctBufW)
            (joinState
              (advMerge.eval.applyState
                ((classicalOracleStep (stateQ := st)
                  (inducedSlotOracle encSplit encJoin O)).applyState
                  (advStep.eval.applyState σ))) τ))) := by
  dsimp only [encRoundStep, encRoundMerge]
  simp only [QProg.eval_comp, CPTPChannel.comp_applyState, eval_unpackWorkspace, QProg.eval_id,
    CPTPChannel.id_applyState, QProg.eval_onLeft_joinState]
  obtain ⟨p, ρ_st, hmix⟩ := classicalOracleStep_eq_mixState (qIn := mW) (stateQ := st)
    (advStep.eval.applyState σ)
  rw [hmix (inducedSlotOracle encSplit encJoin O)]
  have hdeph_assoc : ((QProg.dephase mW).onLeft (st + P)).eval.applyState
      ((QProg.assocLR mW st P).eval.applyState (joinState (advStep.eval.applyState σ) τ)) =
      mixState p (fun m => joinState (basisState m) (joinState (ρ_st m) τ)) := by
    rw [eval_dephase_assocLR_joinState, eval_dephase_onLeft_eq_classicalOracleStep,
      hmix basisState, joinState_mixState_left, CPTPChannel.applyState_mixState]
    congr 1; funext m
    exact QProg.eval_assocLR_joinState (basisState m) (ρ_st m) τ
  rw [hdeph_assoc]
  simp only [CPTPChannel.applyState_mixState, QProg.eval_onLeft_joinState,
    QProg.eval_onRight_joinState, QProg.eval_comp, CPTPChannel.comp_applyState,
    eval_prependZero_applyState, classicalOracleStep_assocLR_joinState, eval_dropLeft_joinState,
    QProg.eval_assocRL_joinState, eval_packWorkspace]
  rw [joinState_mixState_left, joinState_mixState_right, joinState_mixState_right,
    joinState_mixState_right]
  rfl

/-! ### Compiled Multi-Query Slot-Hybrid Adversary -/

/-- Compile a `CloneAdversary S t t'`, fixed `(dk, b)`, and a single factored oracle slot
`(encSplit, chalSplit, encJoin)` into a `MultiQueryAdversary qIn qOut` making
`adv.C.q₁ n + t n + adv.C.q₂ n` adaptive queries. -/
noncomputable def slotHybridAdv {S : QuantumEncScheme} {t t' : ℕ → ℕ}
    (ht : PolynomiallyBounded t) (ht' : PolynomiallyBounded t')
    (adv : CloneAdversary S t t')
    (dk : (n : ℕ) → Fin (S.ℓ_dk n) → Bool) (b : ℕ → Bool)
    (qIn qOut auxW : ℕ → ℕ)
    (hqIn : PolynomiallyBounded qIn) (hqOut : PolynomiallyBounded qOut)
    (haux : PolynomiallyBounded auxW)
    (encSplit : (n : ℕ) → QProg (S.ℓ_m n) (qIn n + auxW n))
    (chalSplit : (n : ℕ) → QProg (S.ℓ_m n + S.ℓ_m n) (qIn n + auxW n))
    (encJoin : (n : ℕ) → QProg (qOut n + auxW n) (S.ℓ_ct n))
    (hEncSplit : PolynomiallyBounded fun n => (encSplit n).cost)
    (hChalSplit : PolynomiallyBounded fun n => (chalSplit n).cost)
    (hEncJoin : PolynomiallyBounded fun n => (encJoin n).cost) :
    MultiQueryAdversary qIn qOut where
  q n := adv.C.q₁ n + t n + adv.C.q₂ n
  polyQ := (adv.C.polyQ₁.add ht).add adv.C.polyQ₂
  stateQ n :=
    auxW n + ((S.ℓ_m n + S.ℓ_m n) +
      (t n * S.ℓ_ct n + (adv.C.stateQ n + t' n * adv.pirateAdviceQ n)))
  polyState :=
    haux.add ((S.polyM.add S.polyM).add
      ((ht.mul S.polyCt).add (adv.C.polyState.add (ht'.mul adv.polyPirateAdvice))))
  initState n :=
    joinState (zeroState (auxW n))
      (joinState (zeroState (S.ℓ_m n + S.ℓ_m n))
        (joinState (zeroState (t n * S.ℓ_ct n))
          (joinState (adv.C.initState n) (foldTensorStates (t' n) (adv.pirateAdvice n)))))
  step n r :=
    let R := adv.C.stateQ n + t' n * adv.pirateAdviceQ n
    let mmW := S.ℓ_m n + S.ℓ_m n
    let ctBufW := t n * S.ℓ_ct n
    let bufW := mmW + (ctBufW + R)
    let P := t' n * adv.pirateAdviceQ n
    if h1 : r.val < adv.C.q₁ n then
      encRoundStep mmW ctBufW (QProg.id R) (adv.C.preStep n ⟨r.val, h1⟩) (encSplit n)
    else if h2 : r.val < adv.C.q₁ n + t n then
      if r.val = adv.C.q₁ n then
        (((unpackWorkspace (auxW n) mmW ctBufW R).comp
          (((adv.C.preFinish n).onLeft P).comp (QProg.assocLR mmW (adv.C.stateQ n) P))).comp
          (((QProg.dephase mmW).onLeft R).comp ((prependZero ctBufW R).onRight mmW))).comp
          (chalEmitProg (t n) (S.ℓ_ct n) R (chalSplit n))
      else
        (dropLeft (auxW n) bufW).comp (chalEmitProg (t n) (S.ℓ_ct n) R (chalSplit n))
    else
      let preOp : QProg R R :=
        if h0 : t n = 0 ∧ r.val = adv.C.q₁ n then zeroChalProg adv n h0.1 else QProg.id R
      encRoundStep mmW ctBufW preOp
        (adv.C.postStep n ⟨r.val - (adv.C.q₁ n + t n), by have := r.isLt; omega⟩) (encSplit n)
  merge n r :=
    let R := adv.C.stateQ n + t' n * adv.pirateAdviceQ n
    let mmW := S.ℓ_m n + S.ℓ_m n
    let ctBufW := t n * S.ℓ_ct n
    let bufW := mmW + (ctBufW + R)
    let P := t' n * adv.pirateAdviceQ n
    if h1 : r.val < adv.C.q₁ n then
      encRoundMerge mmW ctBufW (adv.C.preMerge n ⟨r.val, h1⟩) (encJoin n)
    else if h2 : r.val < adv.C.q₁ n + t n then
      have htPos : 0 < t n := by omega
      if r.val + 1 = adv.C.q₁ n + t n then
        ((chalAbsorbProg (t n) (S.ℓ_ct n) R htPos (encJoin n)).comp
          (dropLeft mmW (ctBufW + R))).comp
          (((QProg.assocRL ctBufW (adv.C.stateQ n) P).comp
            ((adv.C.postInit n).onLeft P)).comp (packWorkspace (auxW n) mmW ctBufW R))
      else
        (chalAbsorbProg (t n) (S.ℓ_ct n) R htPos (encJoin n)).comp (prependZero (auxW n) bufW)
    else
      encRoundMerge mmW ctBufW
        (adv.C.postMerge n ⟨r.val - (adv.C.q₁ n + t n), by have := r.isLt; omega⟩) (encJoin n)
  finish n :=
    let R := adv.C.stateQ n + t' n * adv.pirateAdviceQ n
    let mmW := S.ℓ_m n + S.ℓ_m n
    let ctBufW := t n * S.ℓ_ct n
    let P := t' n * adv.pirateAdviceQ n
    let midOp : QProg R R :=
      if h0 : t n = 0 ∧ adv.C.q₂ n = 0 then zeroChalProg adv n h0.1 else QProg.id R
    (((unpackWorkspace (auxW n) mmW ctBufW R).comp midOp).comp
      ((adv.C.postFinish n).onLeft P)).comp (piratesEvalProg adv n (dk n) (b n))
  polyCost := by
    let Q (n : ℕ) := adv.C.q₁ n + t n + adv.C.q₂ n
    let R (n : ℕ) := adv.C.stateQ n + t' n * adv.pirateAdviceQ n
    let perRound (n : ℕ) :=
      (encSplit n).cost + (chalSplit n).cost + (encJoin n).cost +
      10 * auxW n + 40 * S.ℓ_m n + 30 * (t n * S.ℓ_ct n) + 15 * S.ℓ_ct n +
      25 * R n + 3 * qIn n + 3 * qOut n
    have hQ : PolynomiallyBounded Q := (adv.C.polyQ₁.add ht).add adv.C.polyQ₂
    have hR : PolynomiallyBounded R := adv.C.polyState.add (ht'.mul adv.polyPirateAdvice)
    have hper : PolynomiallyBounded perRound :=
      ((((((((hEncSplit.add hChalSplit).add hEncJoin).add
        ((PolynomiallyBounded.const 10).mul haux)).add
        ((PolynomiallyBounded.const 40).mul S.polyM)).add
        ((PolynomiallyBounded.const 30).mul (ht.mul S.polyCt))).add
        ((PolynomiallyBounded.const 15).mul S.polyCt)).add
        ((PolynomiallyBounded.const 25).mul hR)).add
        ((PolynomiallyBounded.const 3).mul hqIn)).add
        ((PolynomiallyBounded.const 3).mul hqOut)
    have hpirBound : PolynomiallyBounded fun n =>
        (∑ i : Fin (t' n), (adv.pirateProg n i).cost) +
        t' n * (6 * S.ℓ_dk n + 2 * adv.regQ n + 2 * adv.pirateAdviceQ n) +
        t' n * (t' n * (adv.regQ n + adv.pirateAdviceQ n) + t' n) +
        (t' n * adv.regQ n + t' n * adv.pirateAdviceQ n) +
        3 * (t' n + 1) ^ 2 + 25 * t' n + 25 := by
      have hsq : PolynomiallyBounded fun n => (t' n + 1) ^ 2 := by
        have h1 := ht'.add (PolynomiallyBounded.const 1)
        simpa [pow_two] using h1.mul h1
      exact (((((adv.polyPirateCost.add
        (ht'.mul ((((PolynomiallyBounded.const 6).mul S.polyDk).add
          ((PolynomiallyBounded.const 2).mul adv.polyReg)).add
          ((PolynomiallyBounded.const 2).mul adv.polyPirateAdvice)))).add
        (ht'.mul ((ht'.mul (adv.polyReg.add adv.polyPirateAdvice)).add ht'))).add
        ((ht'.mul adv.polyReg).add (ht'.mul adv.polyPirateAdvice))).add
        ((PolynomiallyBounded.const 3).mul hsq)).add
        ((PolynomiallyBounded.const 25).mul ht')).add (PolynomiallyBounded.const 25)
    have htotal : PolynomiallyBounded fun n =>
        3 * (((∑ i : Fin (adv.C.q₁ n), ((adv.C.preStep n i).cost + (adv.C.preMerge n i).cost)) +
          (adv.C.preFinish n).cost + (adv.C.postInit n).cost +
          (∑ j : Fin (adv.C.q₂ n), ((adv.C.postStep n j).cost + (adv.C.postMerge n j).cost)) +
          (adv.C.postFinish n).cost)) +
        Q n * perRound n +
        (2 * auxW n + 12 * S.ℓ_m n + 4 * (t n * S.ℓ_ct n) + 8 * R n) +
        ((∑ i : Fin (t' n), (adv.pirateProg n i).cost) +
          t' n * (6 * S.ℓ_dk n + 2 * adv.regQ n + 2 * adv.pirateAdviceQ n) +
          t' n * (t' n * (adv.regQ n + adv.pirateAdviceQ n) + t' n) +
          (t' n * adv.regQ n + t' n * adv.pirateAdviceQ n) +
          3 * (t' n + 1) ^ 2 + 25 * t' n + 25) :=
      ((((PolynomiallyBounded.const 3).mul adv.C.polyCost).add (hQ.mul hper)).add
        (((((PolynomiallyBounded.const 2).mul haux).add
          ((PolynomiallyBounded.const 12).mul S.polyM)).add
          ((PolynomiallyBounded.const 4).mul (ht.mul S.polyCt))).add
          ((PolynomiallyBounded.const 8).mul hR))).add hpirBound
    refine htotal.mono_of_le fun n => ?_
    -- Split the sum over `Fin (q₁ + t + q₂)` into pre, challenge, and post blocks.
    have hsum_split : ∀ f : Fin (adv.C.q₁ n + t n + adv.C.q₂ n) → ℕ,
        ∑ r : Fin (adv.C.q₁ n + t n + adv.C.q₂ n), f r =
          (∑ i : Fin (adv.C.q₁ n), f ⟨i.val, by omega⟩) +
          (∑ j : Fin (t n), f ⟨adv.C.q₁ n + j.val, by omega⟩) +
          (∑ k : Fin (adv.C.q₂ n), f ⟨adv.C.q₁ n + t n + k.val, by omega⟩) := by
      intro f
      rw [Fin.sum_univ_add, Fin.sum_univ_add]
      rfl
    rw [hsum_split]
    have hQmul : adv.C.q₁ n * perRound n + t n * perRound n + adv.C.q₂ n * perRound n =
        Q n * perRound n := by dsimp only [Q]; ring
    have hsplit_if : (if t n = 0 then (adv.C.preFinish n).cost + (adv.C.postInit n).cost else 0) +
        (if t n = 0 ∧ adv.C.q₂ n = 0 then (adv.C.preFinish n).cost + (adv.C.postInit n).cost
         else 0) ≤
        2 * ((adv.C.preFinish n).cost + (adv.C.postInit n).cost) := by
      split_ifs <;> omega
    have hbd1 : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ C : ℕ),
        a₁ ≤ b₁ → a₂ ≤ b₂ → a₃ ≤ b₃ → a₄ ≤ b₄ → b₁ + b₂ + b₃ + b₄ ≤ C →
        a₁ + a₂ + a₃ + a₄ ≤ C := fun _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 => by omega
    refine hbd1 _
      ((∑ i : Fin (adv.C.q₁ n), ((adv.C.preStep n i).cost + (adv.C.preMerge n i).cost)) +
        adv.C.q₁ n * perRound n) _
      ((adv.C.preFinish n).cost + (adv.C.postInit n).cost + t n * perRound n) _
      ((∑ k : Fin (adv.C.q₂ n), ((adv.C.postStep n k).cost + (adv.C.postMerge n k).cost)) +
        (if t n = 0 then (adv.C.preFinish n).cost + (adv.C.postInit n).cost else 0) +
        adv.C.q₂ n * perRound n) _
      ((adv.C.postFinish n).cost +
        (if t n = 0 ∧ adv.C.q₂ n = 0 then (adv.C.preFinish n).cost + (adv.C.postInit n).cost
         else 0) +
        (2 * auxW n + 12 * S.ℓ_m n + 4 * (t n * S.ℓ_ct n) + 8 * R n) +
        ((∑ i : Fin (t' n), (adv.pirateProg n i).cost) +
          t' n * (6 * S.ℓ_dk n + 2 * adv.regQ n + 2 * adv.pirateAdviceQ n) +
          t' n * (t' n * (adv.regQ n + adv.pirateAdviceQ n) + t' n) +
          (t' n * adv.regQ n + t' n * adv.pirateAdviceQ n) +
          3 * (t' n + 1) ^ 2 + 25 * t' n + 25)) _ ?_ ?_ ?_ ?_ ?_
    · -- Pre-queries sum bound
      calc ∑ i : Fin (adv.C.q₁ n), _
          ≤ ∑ i : Fin (adv.C.q₁ n),
              (((adv.C.preStep n i).cost + (adv.C.preMerge n i).cost) + perRound n) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hs := cost_encRoundStep (S.ℓ_m n + S.ℓ_m n) (t n * S.ℓ_ct n)
              (QProg.id (adv.C.stateQ n + t' n * adv.pirateAdviceQ n))
              (adv.C.preStep n i) (encSplit n)
            have hm := cost_encRoundMerge (t' n * adv.pirateAdviceQ n)
              (S.ℓ_m n + S.ℓ_m n) (t n * S.ℓ_ct n) (adv.C.preMerge n i) (encJoin n)
            have hi_eta : (⟨i.val, i.isLt⟩ : Fin (adv.C.q₁ n)) = i := Fin.eta i _
            simp only [i.isLt, ↓reduceDIte, hi_eta, QProg.cost_id, perRound, R] at hs hm ⊢
            omega
        _ = (∑ i : Fin (adv.C.q₁ n), ((adv.C.preStep n i).cost + (adv.C.preMerge n i).cost)) +
            adv.C.q₁ n * perRound n := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]
    · -- Challenge queries sum bound
      have hterm : ∀ j : Fin (t n),
          (if h1 : adv.C.q₁ n + j.val < adv.C.q₁ n then
              encRoundStep (S.ℓ_m n + S.ℓ_m n) (t n * S.ℓ_ct n)
                (QProg.id (adv.C.stateQ n + t' n * adv.pirateAdviceQ n))
                (adv.C.preStep n ⟨adv.C.q₁ n + j.val, h1⟩) (encSplit n)
            else if h2 : adv.C.q₁ n + j.val < adv.C.q₁ n + t n then
              if adv.C.q₁ n + j.val = adv.C.q₁ n then
                (((unpackWorkspace (auxW n) (S.ℓ_m n + S.ℓ_m n) (t n * S.ℓ_ct n)
                      (adv.C.stateQ n + t' n * adv.pirateAdviceQ n)).comp
                    (((adv.C.preFinish n).onLeft (t' n * adv.pirateAdviceQ n)).comp
                      (QProg.assocLR (S.ℓ_m n + S.ℓ_m n) (adv.C.stateQ n)
                        (t' n * adv.pirateAdviceQ n)))).comp
                  (((QProg.dephase (S.ℓ_m n + S.ℓ_m n)).onLeft
                      (adv.C.stateQ n + t' n * adv.pirateAdviceQ n)).comp
                    ((prependZero (t n * S.ℓ_ct n)
                      (adv.C.stateQ n + t' n * adv.pirateAdviceQ n)).onRight
                      (S.ℓ_m n + S.ℓ_m n)))).comp
                  (chalEmitProg (t n) (S.ℓ_ct n)
                    (adv.C.stateQ n + t' n * adv.pirateAdviceQ n) (chalSplit n))
              else
                (dropLeft (auxW n)
                  ((S.ℓ_m n + S.ℓ_m n) + (t n * S.ℓ_ct n +
                    (adv.C.stateQ n + t' n * adv.pirateAdviceQ n)))).comp
                  (chalEmitProg (t n) (S.ℓ_ct n)
                    (adv.C.stateQ n + t' n * adv.pirateAdviceQ n) (chalSplit n))
            else
              encRoundStep (S.ℓ_m n + S.ℓ_m n) (t n * S.ℓ_ct n)
                (if h0 : t n = 0 ∧ adv.C.q₁ n + j.val = adv.C.q₁ n then
                  zeroChalProg adv n h0.1
                else QProg.id (adv.C.stateQ n + t' n * adv.pirateAdviceQ n))
                (adv.C.postStep n ⟨adv.C.q₁ n + j.val - (adv.C.q₁ n + t n), by omega⟩)
                (encSplit n)).cost +
          (if h1 : adv.C.q₁ n + j.val < adv.C.q₁ n then
              encRoundMerge (S.ℓ_m n + S.ℓ_m n) (t n * S.ℓ_ct n)
                (adv.C.preMerge n ⟨adv.C.q₁ n + j.val, h1⟩) (encJoin n)
            else if h2 : adv.C.q₁ n + j.val < adv.C.q₁ n + t n then
              if adv.C.q₁ n + j.val + 1 = adv.C.q₁ n + t n then
                ((chalAbsorbProg (t n) (S.ℓ_ct n) (adv.C.stateQ n + t' n * adv.pirateAdviceQ n)
                    (by omega) (encJoin n)).comp
                  (dropLeft (S.ℓ_m n + S.ℓ_m n)
                    (t n * S.ℓ_ct n + (adv.C.stateQ n + t' n * adv.pirateAdviceQ n)))).comp
                  (((QProg.assocRL (t n * S.ℓ_ct n) (adv.C.stateQ n)
                      (t' n * adv.pirateAdviceQ n)).comp
                    ((adv.C.postInit n).onLeft (t' n * adv.pirateAdviceQ n))).comp
                    (packWorkspace (auxW n) (S.ℓ_m n + S.ℓ_m n) (t n * S.ℓ_ct n)
                      (adv.C.stateQ n + t' n * adv.pirateAdviceQ n)))
              else
                (chalAbsorbProg (t n) (S.ℓ_ct n) (adv.C.stateQ n + t' n * adv.pirateAdviceQ n)
                    (by omega) (encJoin n)).comp
                  (prependZero (auxW n)
                    ((S.ℓ_m n + S.ℓ_m n) + (t n * S.ℓ_ct n +
                      (adv.C.stateQ n + t' n * adv.pirateAdviceQ n))))
            else
              encRoundMerge (S.ℓ_m n + S.ℓ_m n) (t n * S.ℓ_ct n)
                (adv.C.postMerge n ⟨adv.C.q₁ n + j.val - (adv.C.q₁ n + t n), by omega⟩)
                (encJoin n)).cost ≤
            (if j.val = 0 then (adv.C.preFinish n).cost else 0) +
            (if j.val + 1 = t n then (adv.C.postInit n).cost else 0) + perRound n := by
        intro j
        have hn1 : ¬(adv.C.q₁ n + j.val < adv.C.q₁ n) := by omega
        have h2 : adv.C.q₁ n + j.val < adv.C.q₁ n + t n := by have := j.isLt; omega
        have hca := cost_chalAbsorbProg (S.ℓ_m n + S.ℓ_m n)
          (t n) (S.ℓ_ct n) (adv.C.stateQ n + t' n * adv.pirateAdviceQ n) (by omega) (encJoin n)
        simp only [hn1, h2, ↓reduceDIte]
        have heq0 : (adv.C.q₁ n + j.val = adv.C.q₁ n) ↔ j.val = 0 := by omega
        have heq1 : (adv.C.q₁ n + j.val + 1 = adv.C.q₁ n + t n) ↔ j.val + 1 = t n := by omega
        simp only [heq0, heq1]
        split_ifs <;>
          simp only [QProg.cost_comp, cost_unpackWorkspace, cost_packWorkspace, QProg.cost_onLeft,
            QProg.cost_onRight, QProg.cost_assocLR, QProg.cost_assocRL, QProg.cost_dephase,
            cost_prependZero, cost_dropLeft, cost_chalEmitProg, perRound, R] <;>
          omega
      calc ∑ j : Fin (t n), _
          ≤ ∑ j : Fin (t n),
              ((if j.val = 0 then (adv.C.preFinish n).cost else 0) +
               (if j.val + 1 = t n then (adv.C.postInit n).cost else 0) + perRound n) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = (∑ j : Fin (t n), if j.val = 0 then (adv.C.preFinish n).cost else 0) +
            (∑ j : Fin (t n), if j.val + 1 = t n then (adv.C.postInit n).cost else 0) +
            t n * perRound n := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]
        _ ≤ (adv.C.preFinish n).cost + (adv.C.postInit n).cost + t n * perRound n := by
            have ha : (∑ j : Fin (t n), if j.val = 0 then (adv.C.preFinish n).cost else 0) ≤
                (adv.C.preFinish n).cost := by
              cases ht_eq : t n with
              | zero => simp
              | succ m =>
                rw [Finset.sum_eq_single ⟨0, by omega⟩]
                · simp
                · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [this]
                · intro hm; exact absurd (Finset.mem_univ _) hm
            have hb : (∑ j : Fin (t n),
                if j.val + 1 = t n then (adv.C.postInit n).cost else 0) ≤
                (adv.C.postInit n).cost := by
              by_cases ht0 : t n = 0
              · rw [Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)]; omega
              · rw [Finset.sum_eq_single ⟨t n - 1, by omega⟩]
                · simp [show t n - 1 + 1 = t n by omega]
                · intro j _ hj
                  have : j.val + 1 ≠ t n := fun h => hj (Fin.ext (by simp; omega))
                  simp [this]
                · intro hm; exact absurd (Finset.mem_univ _) hm
            omega
    · -- Post-queries sum bound
      calc ∑ k : Fin (adv.C.q₂ n), _
          ≤ ∑ k : Fin (adv.C.q₂ n),
              (((adv.C.postStep n k).cost + (adv.C.postMerge n k).cost) +
               (if t n = 0 ∧ k.val = 0 then (adv.C.preFinish n).cost + (adv.C.postInit n).cost
                else 0) + perRound n) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hn1 : ¬(adv.C.q₁ n + t n + k.val < adv.C.q₁ n) := by omega
            have hn2 : ¬(adv.C.q₁ n + t n + k.val < adv.C.q₁ n + t n) := by omega
            have hidx : (⟨adv.C.q₁ n + t n + k.val - (adv.C.q₁ n + t n), by omega⟩ :
                Fin (adv.C.q₂ n)) = k := Fin.ext (by simp)
            simp only [hn1, hn2, ↓reduceDIte, hidx]
            have hm := cost_encRoundMerge (t' n * adv.pirateAdviceQ n)
              (S.ℓ_m n + S.ℓ_m n) (t n * S.ℓ_ct n) (adv.C.postMerge n k) (encJoin n)
            by_cases h0 : t n = 0 ∧ adv.C.q₁ n + t n + k.val = adv.C.q₁ n
            · have hk0 : k.val = 0 := by omega
              have hzc := cost_zeroChalProg adv n h0.1
              have hs := cost_encRoundStep (S.ℓ_m n + S.ℓ_m n) (t n * S.ℓ_ct n)
                (zeroChalProg adv n h0.1) (adv.C.postStep n k) (encSplit n)
              simp only [h0.1, hk0, add_zero, and_self, ↓reduceDIte, ↓reduceIte, perRound, R]
                at hs hm ⊢
              omega
            · have h0' : ¬(t n = 0 ∧ k.val = 0) := fun h => h0 ⟨h.1, by omega⟩
              have hs := cost_encRoundStep (S.ℓ_m n + S.ℓ_m n) (t n * S.ℓ_ct n)
                (QProg.id (adv.C.stateQ n + t' n * adv.pirateAdviceQ n))
                (adv.C.postStep n k) (encSplit n)
              simp only [h0, h0', ↓reduceDIte, ↓reduceIte, QProg.cost_id, perRound, R] at hs hm ⊢
              omega
        _ = (∑ k : Fin (adv.C.q₂ n), ((adv.C.postStep n k).cost + (adv.C.postMerge n k).cost)) +
            (∑ k : Fin (adv.C.q₂ n),
              if t n = 0 ∧ k.val = 0 then (adv.C.preFinish n).cost + (adv.C.postInit n).cost
              else 0) + adv.C.q₂ n * perRound n := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]
        _ ≤ (∑ k : Fin (adv.C.q₂ n), ((adv.C.postStep n k).cost + (adv.C.postMerge n k).cost)) +
            (if t n = 0 then (adv.C.preFinish n).cost + (adv.C.postInit n).cost else 0) +
            adv.C.q₂ n * perRound n := by
            have hzc : (∑ k : Fin (adv.C.q₂ n),
                if t n = 0 ∧ k.val = 0 then (adv.C.preFinish n).cost + (adv.C.postInit n).cost
                else 0) ≤
                if t n = 0 then (adv.C.preFinish n).cost + (adv.C.postInit n).cost else 0 := by
              by_cases ht0 : t n = 0
              · simp only [ht0, true_and, ↓reduceIte]
                cases hq2 : adv.C.q₂ n with
                | zero => simp
                | succ m =>
                  rw [Finset.sum_eq_single ⟨0, by omega⟩]
                  · simp
                  · intro k _ hk; have : k.val ≠ 0 := fun h => hk (Fin.ext h); simp [this]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
              · simp [ht0]
            omega
    · -- Finish cost bound
      have hpir := cost_piratesEvalProg_le adv n (dk n) (b n)
      simp only [QProg.cost_comp, cost_unpackWorkspace, QProg.cost_onLeft]
      by_cases h0 : t n = 0 ∧ adv.C.q₂ n = 0
      · have hzc := cost_zeroChalProg adv n h0.1
        simp only [h0.1, h0.2, and_self, ↓reduceDIte, ↓reduceIte, R]
        omega
      · simp only [h0, ↓reduceDIte, ↓reduceIte, QProg.cost_id, R]
        omega
    · dsimp only; omega

/-- Exact winning-probability identity for `slotHybridAdv`: executing `slotHybridAdv` with any
stationary oracle `O` reproduces `piratesWinProb adv n (dk n) (b n)` on `adv.C.runTwoPhase n`
against the induced encryption and `t`-copy challenge oracles. -/
theorem slotHybridAdv_eval_measureFirstBit {S : QuantumEncScheme} {t t' : ℕ → ℕ}
    (ht : PolynomiallyBounded t) (ht' : PolynomiallyBounded t')
    (adv : CloneAdversary S t t')
    (dk : (n : ℕ) → Fin (S.ℓ_dk n) → Bool) (b : ℕ → Bool)
    (qIn qOut auxW : ℕ → ℕ)
    (hqIn : PolynomiallyBounded qIn) (hqOut : PolynomiallyBounded qOut)
    (haux : PolynomiallyBounded auxW)
    (encSplit : (n : ℕ) → QProg (S.ℓ_m n) (qIn n + auxW n))
    (chalSplit : (n : ℕ) → QProg (S.ℓ_m n + S.ℓ_m n) (qIn n + auxW n))
    (encJoin : (n : ℕ) → QProg (qOut n + auxW n) (S.ℓ_ct n))
    (hEncSplit : PolynomiallyBounded fun n => (encSplit n).cost)
    (hChalSplit : PolynomiallyBounded fun n => (chalSplit n).cost)
    (hEncJoin : PolynomiallyBounded fun n => (encJoin n).cost)
    (n : ℕ) (O : (Fin (qIn n) → Bool) → QubitState (qOut n)) :
    (measureFirstBit (by omega)
        ((slotHybridAdv ht ht' adv dk b qIn qOut auxW hqIn hqOut haux
            encSplit chalSplit encJoin hEncSplit hChalSplit hEncJoin).run n O) true).toReal =
      piratesWinProb adv n (dk n) (b n)
        (adv.C.runTwoPhase n
          (inducedSlotOracle (encSplit n) (encJoin n) O)
          (fun mm => tensorPowQubits (t n)
            (inducedSlotOracle (chalSplit n) (encJoin n) O mm))) := by
  let B := slotHybridAdv ht ht' adv dk b qIn qOut auxW hqIn hqOut haux
    encSplit chalSplit encJoin hEncSplit hChalSplit hEncJoin
  let R := adv.C.stateQ n + t' n * adv.pirateAdviceQ n
  let mmW := S.ℓ_m n + S.ℓ_m n
  let ctBufW := t n * S.ℓ_ct n
  let stepF : Fin (adv.C.q₁ n + t n + adv.C.q₂ n) →
      QProg (auxW n + ((S.ℓ_m n + S.ℓ_m n) +
        (t n * S.ℓ_ct n + (adv.C.stateQ n + t' n * adv.pirateAdviceQ n))))
        (qIn n + (auxW n + ((S.ℓ_m n + S.ℓ_m n) +
        (t n * S.ℓ_ct n + (adv.C.stateQ n + t' n * adv.pirateAdviceQ n))))) := B.step n
  let mergeF : Fin (adv.C.q₁ n + t n + adv.C.q₂ n) →
      QProg (qOut n + (auxW n + ((S.ℓ_m n + S.ℓ_m n) +
        (t n * S.ℓ_ct n + (adv.C.stateQ n + t' n * adv.pirateAdviceQ n)))))
        (auxW n + ((S.ℓ_m n + S.ℓ_m n) +
        (t n * S.ℓ_ct n + (adv.C.stateQ n + t' n * adv.pirateAdviceQ n)))) := B.merge n
  let finF : QProg (auxW n + ((S.ℓ_m n + S.ℓ_m n) +
      (t n * S.ℓ_ct n + (adv.C.stateQ n + t' n * adv.pirateAdviceQ n)))) 1 := B.finish n
  let pirAdv : QubitState (t' n * adv.pirateAdviceQ n) :=
    foldTensorStates (t' n) (adv.pirateAdvice n)
  let inv (σ : QubitState (adv.C.stateQ n)) :
      QubitState (auxW n + ((S.ℓ_m n + S.ℓ_m n) +
        (t n * S.ℓ_ct n + (adv.C.stateQ n + t' n * adv.pirateAdviceQ n)))) :=
    joinState (zeroState (auxW n))
      (joinState (zeroState (S.ℓ_m n + S.ℓ_m n))
        (joinState (zeroState (t n * S.ℓ_ct n)) (joinState σ pirAdv)))
  let O_enc := inducedSlotOracle (encSplit n) (encJoin n) O
  let O_chal := inducedSlotOracle (chalSplit n) (encJoin n) O
  -- Helper: split `runRounds (a + b)` into `runRounds a` followed by `runRounds b`.
  have hrun_add : ∀ {s : ℕ} (a c : ℕ) (st : Fin (a + c) → QProg s (qIn n + s))
      (mg : Fin (a + c) → QProg (qOut n + s) s) (ρ : QubitState s),
      TwoPhaseOracleAdversary.runRounds (a + c) st mg (fun _ => O) ρ =
        TwoPhaseOracleAdversary.runRounds c
          (fun j => st ⟨a + j.val, by omega⟩) (fun j => mg ⟨a + j.val, by omega⟩) (fun _ => O)
          (TwoPhaseOracleAdversary.runRounds a
            (fun i => st ⟨i.val, by omega⟩) (fun i => mg ⟨i.val, by omega⟩) (fun _ => O) ρ) := by
    intro s a c st mg ρ
    induction c with
    | zero =>
      rw [TwoPhaseOracleAdversary.runRounds_zero]
      exact MultiQueryAdversary.runRounds_congr_len rfl _ _ _ _ _ _
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ρ
    | succ c ih =>
      erw [TwoPhaseOracleAdversary.runRounds_succ (a + c), TwoPhaseOracleAdversary.runRounds_succ c]
      have hprev := ih (fun i => st i.castSucc) (fun i => mg i.castSucc)
      simpa only [Fin.castSucc_mk, Fin.val_castSucc, Fin.last] using congrArg
        (fun τ => (mg ⟨a + c, by omega⟩).eval.applyState
          ((classicalOracleStep (stateQ := s) O).applyState
            ((st ⟨a + c, by omega⟩).eval.applyState τ))) hprev
  -- Phase 1: `q₁ n` pre-queries preserve `inv`.
  have hphase1 : ∀ (k : ℕ) (hk : k ≤ adv.C.q₁ n),
      TwoPhaseOracleAdversary.runRounds k
        (fun i => stepF ⟨i.val, by omega⟩)
        (fun i => mergeF ⟨i.val, by omega⟩)
        (fun _ => O) (inv (adv.C.initState n)) =
      inv (TwoPhaseOracleAdversary.runRounds k
        (fun i => adv.C.preStep n ⟨i.val, by omega⟩)
        (fun i => adv.C.preMerge n ⟨i.val, by omega⟩)
        (fun _ => O_enc) (adv.C.initState n)) := by
    intro k hk
    induction k with
    | zero => rw [TwoPhaseOracleAdversary.runRounds_zero, TwoPhaseOracleAdversary.runRounds_zero]
    | succ k ih =>
      rw [TwoPhaseOracleAdversary.runRounds_succ, TwoPhaseOracleAdversary.runRounds_succ]
      simp only [Fin.val_castSucc]
      rw [ih (Nat.le_of_succ_le hk)]
      have hlt : k < adv.C.q₁ n := hk
      dsimp only [stepF, mergeF, B, slotHybridAdv]
      simp only [Fin.val_last, hlt, ↓reduceDIte]
      exact eval_encRound_applyState mmW ctBufW (adv.C.preStep n ⟨k, hlt⟩)
        (adv.C.preMerge n ⟨k, hlt⟩) (encSplit n) (encJoin n) O _ pirAdv
  let σ_pre : QubitState (adv.C.stateQ n) :=
    TwoPhaseOracleAdversary.runRounds (adv.C.q₁ n) (adv.C.preStep n) (adv.C.preMerge n)
      (fun _ => O_enc) (adv.C.initState n)
  let σ_mid : QubitState (adv.C.stateQ n) :=
    (adv.C.postInit n).eval.applyState
      ((classicalOracleStep (stateQ := adv.C.stateQ n)
        (fun mm => tensorPowQubits (t n) (O_chal mm))).applyState
        ((adv.C.preFinish n).eval.applyState σ_pre))
  -- Phase 2: `t n` challenge queries (when `0 < t n`) map `inv σ_pre` to `inv σ_mid`.
  have hphase2_pos : (htPos : 0 < t n) →
      TwoPhaseOracleAdversary.runRounds (t n)
        (fun j => stepF ⟨adv.C.q₁ n + j.val, by omega⟩)
        (fun j => mergeF ⟨adv.C.q₁ n + j.val, by omega⟩)
        (fun _ => O) (inv σ_pre) = inv σ_mid := by
    intro htPos
    obtain ⟨p, ρ_st, hmix⟩ := classicalOracleStep_eq_mixState
      (qIn := S.ℓ_m n + S.ℓ_m n) (stateQ := adv.C.stateQ n)
      ((adv.C.preFinish n).eval.applyState σ_pre)
    have hdeph_m : ((QProg.dephase (S.ℓ_m n + S.ℓ_m n)).onLeft
          (adv.C.stateQ n + t' n * adv.pirateAdviceQ n)).eval.applyState
        ((QProg.assocLR (S.ℓ_m n + S.ℓ_m n) (adv.C.stateQ n)
          (t' n * adv.pirateAdviceQ n)).eval.applyState
          (joinState ((adv.C.preFinish n).eval.applyState σ_pre) pirAdv)) =
        mixState p (fun mm => joinState (basisState mm) (joinState (ρ_st mm) pirAdv)) := by
      rw [eval_dephase_assocLR_joinState, eval_dephase_onLeft_eq_classicalOracleStep,
        hmix basisState, joinState_mixState_left, CPTPChannel.applyState_mixState]
      congr 1; funext mm
      exact QProg.eval_assocLR_joinState (basisState mm) (ρ_st mm) pirAdv
    -- Loop invariant after `k` challenge rounds (`1 ≤ k < t n`):
    have hloop : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < t n),
        TwoPhaseOracleAdversary.runRounds k
          (fun j => stepF ⟨adv.C.q₁ n + j.val, by omega⟩)
          (fun j => mergeF ⟨adv.C.q₁ n + j.val, by omega⟩)
          (fun _ => O) (inv σ_pre) =
        mixState p (fun mm =>
          joinState (zeroState (auxW n))
            (joinState (basisState mm)
              (joinState (foldTensorStates (t n) fun i =>
                if i.val < k then O_chal mm else zeroState (S.ℓ_ct n))
                (joinState (ρ_st mm) pirAdv)))) := by
      intro k hk1 hk2
      induction k with
      | zero => omega
      | succ k ih =>
        rw [TwoPhaseOracleAdversary.runRounds_succ]
        have hn1 : ¬(adv.C.q₁ n + k < adv.C.q₁ n) := by omega
        have hlt2 : adv.C.q₁ n + k < adv.C.q₁ n + t n := by omega
        have hne_last : ¬(adv.C.q₁ n + k + 1 = adv.C.q₁ n + t n) := by omega
        cases k with
        | zero =>
          rw [TwoPhaseOracleAdversary.runRounds_zero]
          dsimp only [stepF, mergeF, B, slotHybridAdv, inv, mmW, ctBufW, R]
          simp only [Fin.val_last, add_zero]
          have hn1' : ¬(adv.C.q₁ n < adv.C.q₁ n) := by omega
          have hlt2' : adv.C.q₁ n < adv.C.q₁ n + t n := by omega
          have hne_last' : ¬(adv.C.q₁ n + 1 = adv.C.q₁ n + t n) := by omega
          simp only [hn1', hlt2', hne_last', ↓reduceDIte, ↓reduceIte]
          simp only [eval_comp_applyState, eval_unpackWorkspace, QProg.eval_onLeft_joinState]
          rw [hdeph_m]
          simp only [CPTPChannel.applyState_mixState, QProg.eval_onRight_joinState,
            eval_prependZero_applyState, zeroState_eq_foldTensorStates (t n) (S.ℓ_ct n),
            eval_chalRound_joinState]
          congr 1; funext mm
          congr 3; congr 1; funext i
          by_cases hi : i.val = 0
          · simp [hi, O_chal]
          · have : ¬(i.val < 1) := by omega
            simp [hi, this]
        | succ k' =>
          simp only [Fin.val_castSucc]
          rw [ih (by omega) (by omega)]
          have hne0 : ¬(adv.C.q₁ n + (k' + 1) = adv.C.q₁ n) := by omega
          dsimp only [stepF, mergeF, B, slotHybridAdv, mmW, ctBufW, R]
          simp only [Fin.val_last, hn1, hlt2, hne0, hne_last, ↓reduceDIte, ↓reduceIte]
          simp only [eval_comp_applyState, CPTPChannel.applyState_mixState,
            eval_dropLeft_joinState, eval_chalRound_joinState, eval_prependZero_applyState]
          congr 1; funext mm
          congr 3; congr 1; funext i
          by_cases hi : i.val = 0
          · simp [hi, O_chal]
          · have hiff : (i.val - 1 < k' + 1) ↔ (i.val < k' + 1 + 1) := by omega
            simp [hi, hiff]
    -- Final challenge round `t n - 1`:
    have ht_succ : t n = (t n - 1) + 1 := by omega
    rw [MultiQueryAdversary.runRounds_congr_len ht_succ
      (fun j => stepF ⟨adv.C.q₁ n + j.val, by omega⟩)
      (fun j => mergeF ⟨adv.C.q₁ n + j.val, by omega⟩)
      (fun _ => O)
      (fun j => stepF ⟨adv.C.q₁ n + j.val, by omega⟩)
      (fun j => mergeF ⟨adv.C.q₁ n + j.val, by omega⟩)
      (fun _ => O) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
      TwoPhaseOracleAdversary.runRounds_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hn1 : ¬(adv.C.q₁ n + (t n - 1) < adv.C.q₁ n) := by omega
    have hlt2 : adv.C.q₁ n + (t n - 1) < adv.C.q₁ n + t n := by omega
    have heq_last : adv.C.q₁ n + (t n - 1) + 1 = adv.C.q₁ n + t n := by omega
    by_cases hm0 : t n - 1 = 0
    · have hprev0 : TwoPhaseOracleAdversary.runRounds (t n - 1)
          (fun i => stepF ⟨adv.C.q₁ n + i.val, by omega⟩)
          (fun i => mergeF ⟨adv.C.q₁ n + i.val, by omega⟩) (fun _ => O) (inv σ_pre) =
          inv σ_pre := by
        rw [MultiQueryAdversary.runRounds_congr_len hm0 _ _ _
          (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
          (fun i => absurd i.isLt (by omega)) (fun i => absurd i.isLt (by omega))
          (fun i => absurd i.isLt (by omega)), TwoPhaseOracleAdversary.runRounds_zero]
      rw [hprev0]
      have heq0 : adv.C.q₁ n + (t n - 1) = adv.C.q₁ n := by omega
      have hn1' : ¬(adv.C.q₁ n < adv.C.q₁ n) := by omega
      have hlt2' : adv.C.q₁ n < adv.C.q₁ n + t n := by omega
      have heq_last' : adv.C.q₁ n + 1 = adv.C.q₁ n + t n := by omega
      dsimp only [stepF, mergeF, B, slotHybridAdv, inv, mmW, ctBufW, R]
      simp only [heq0, hn1', hlt2', heq_last', ↓reduceDIte, ↓reduceIte]
      simp only [eval_comp_applyState, eval_unpackWorkspace, QProg.eval_onLeft_joinState]
      rw [hdeph_m]
      simp only [CPTPChannel.applyState_mixState, QProg.eval_onRight_joinState,
        eval_prependZero_applyState, zeroState_eq_foldTensorStates (t n) (S.ℓ_ct n),
        eval_chalRound_joinState, eval_dropLeft_joinState, QProg.eval_assocRL_joinState,
        QProg.eval_onLeft_joinState, eval_packWorkspace]
      have hfold1 : ∀ mm,
          (foldTensorStates (t n) fun i =>
            if i.val = 0 then inducedSlotOracle (chalSplit n) (encJoin n) O mm
            else zeroState (S.ℓ_ct n)) =
          tensorPowQubits (t n) (O_chal mm) := fun mm => by
        rw [tensorPowQubits_eq_foldTensorStates]
        congr 1; funext i; have hi : i.val = 0 := by have := i.isLt; omega
        simp [hi, O_chal]
      simp_rw [hfold1]
      dsimp only [σ_mid]
      rw [hmix (fun mm => tensorPowQubits (t n) (O_chal mm)), CPTPChannel.applyState_mixState,
        joinState_mixState_left, joinState_mixState_right, joinState_mixState_right,
        joinState_mixState_right]
    · have hprev := hloop (t n - 1) (by omega) (by omega)
      rw [hprev]
      have hne0 : ¬(adv.C.q₁ n + (t n - 1) = adv.C.q₁ n) := by omega
      dsimp only [stepF, mergeF, B, slotHybridAdv, mmW, ctBufW, R]
      simp only [hn1, hlt2, hne0, heq_last, ↓reduceDIte, ↓reduceIte]
      simp only [eval_comp_applyState, CPTPChannel.applyState_mixState,
        eval_dropLeft_joinState, eval_chalRound_joinState, QProg.eval_assocRL_joinState,
        QProg.eval_onLeft_joinState, eval_packWorkspace]
      have hfoldAll : ∀ mm,
          (foldTensorStates (t n) fun i =>
            if i.val = 0 then inducedSlotOracle (chalSplit n) (encJoin n) O mm
            else if (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (t n)).val < t n - 1 then
              O_chal mm
            else zeroState (S.ℓ_ct n)) =
          tensorPowQubits (t n) (O_chal mm) := fun mm => by
        rw [tensorPowQubits_eq_foldTensorStates]
        congr 1; funext i
        by_cases hi : i.val = 0
        · simp [hi, O_chal]
        · have hlt : i.val - 1 < t n - 1 := by have := i.isLt; omega
          simp [hi, hlt]
      simp_rw [hfoldAll]
      dsimp only [inv, σ_mid, mmW, ctBufW, R]
      rw [hmix (fun mm => tensorPowQubits (t n) (O_chal mm)), CPTPChannel.applyState_mixState,
        joinState_mixState_left, joinState_mixState_right, joinState_mixState_right,
        joinState_mixState_right]
  -- Phase 3: `q₂ n` post-queries.
  have hphase3 : ∀ (k : ℕ) (hk : k ≤ adv.C.q₂ n) (hk_pos : 0 < k ∨ 0 < t n),
      TwoPhaseOracleAdversary.runRounds k
        (fun j => stepF ⟨adv.C.q₁ n + t n + j.val, by omega⟩)
        (fun j => mergeF ⟨adv.C.q₁ n + t n + j.val, by omega⟩)
        (fun _ => O) (inv (if t n = 0 then σ_pre else σ_mid)) =
      inv (TwoPhaseOracleAdversary.runRounds k
        (fun j => adv.C.postStep n ⟨j.val, by omega⟩)
        (fun j => adv.C.postMerge n ⟨j.val, by omega⟩)
        (fun _ => O_enc) σ_mid) := by
    intro k hk hk_pos
    induction k with
    | zero =>
      have htPos : 0 < t n := by
        rcases hk_pos with h | h
        · omega
        · exact h
      have hne0 : t n ≠ 0 := by omega
      simp [hne0, TwoPhaseOracleAdversary.runRounds_zero]
    | succ k ih =>
      rw [TwoPhaseOracleAdversary.runRounds_succ, TwoPhaseOracleAdversary.runRounds_succ]
      have hn1 : ¬(adv.C.q₁ n + t n + k < adv.C.q₁ n) := by omega
      have hn2 : ¬(adv.C.q₁ n + t n + k < adv.C.q₁ n + t n) := by omega
      have hidx : (⟨adv.C.q₁ n + t n + k - (adv.C.q₁ n + t n), by omega⟩ :
          Fin (adv.C.q₂ n)) = ⟨k, hk⟩ := Fin.ext (by simp)
      cases k with
      | zero =>
        rw [TwoPhaseOracleAdversary.runRounds_zero, TwoPhaseOracleAdversary.runRounds_zero]
        dsimp only [stepF, mergeF, B, slotHybridAdv]
        simp only [Fin.val_last, hn1, hn2, hidx, ↓reduceDIte]
        by_cases ht0 : t n = 0
        · simp only [ht0, add_zero, and_self, ↓reduceIte, ↓reduceDIte]
          have hstep_eq : (encRoundStep mmW ctBufW (zeroChalProg adv n ht0)
                (adv.C.postStep n ⟨0, hk⟩) (encSplit n)).eval.applyState (inv σ_pre) =
              (encRoundStep mmW ctBufW (QProg.id R) (adv.C.postStep n ⟨0, hk⟩)
                (encSplit n)).eval.applyState (inv σ_mid) := by
            dsimp only [encRoundStep, inv, mmW, ctBufW, R]
            simp only [eval_comp_applyState, eval_unpackWorkspace]
            rw [eval_zeroChalProg_joinState adv n ht0 O_chal σ_pre pirAdv, QProg.eval_id,
              CPTPChannel.id_applyState]
          rw [hstep_eq]
          exact eval_encRound_applyState mmW ctBufW (adv.C.postStep n ⟨0, hk⟩)
            (adv.C.postMerge n ⟨0, hk⟩) (encSplit n) (encJoin n) O σ_mid pirAdv
        · simp only [ht0, false_and, ↓reduceIte, ↓reduceDIte]
          exact eval_encRound_applyState mmW ctBufW (adv.C.postStep n ⟨0, hk⟩)
            (adv.C.postMerge n ⟨0, hk⟩) (encSplit n) (encJoin n) O σ_mid pirAdv
      | succ k' =>
        simp only [Fin.val_castSucc]
        rw [ih (Nat.le_of_succ_le hk) (Or.inl (by omega))]
        have hcond : ¬(t n = 0 ∧ adv.C.q₁ n + t n + (k' + 1) = adv.C.q₁ n) := by omega
        dsimp only [stepF, mergeF, B, slotHybridAdv]
        simp only [Fin.val_last, hn1, hn2, hidx, hcond, ↓reduceDIte]
        exact eval_encRound_applyState mmW ctBufW (adv.C.postStep n ⟨k' + 1, hk⟩)
          (adv.C.postMerge n ⟨k' + 1, hk⟩) (encSplit n) (encJoin n) O _ pirAdv
  -- Combine all three phases and `finish`.
  have hfull_run : (B.run n O) =
      (piratesEvalProg adv n (dk n) (b n)).eval.applyState
        (joinState (adv.C.runTwoPhase n O_enc (fun mm => tensorPowQubits (t n) (O_chal mm)))
          pirAdv) := by
    rw [MultiQueryAdversary.run_eq, MultiQueryAdversary.runSeq_eq,
      TwoPhaseOracleAdversary.runTwoPhase_eq, TwoPhaseOracleAdversary.runTwoPhaseSeq_eq]
    change finF.eval.applyState
      (TwoPhaseOracleAdversary.runRounds (adv.C.q₁ n + t n + adv.C.q₂ n) stepF mergeF
        (fun _ => O) (inv (adv.C.initState n))) = _
    have hrun_split : TwoPhaseOracleAdversary.runRounds (adv.C.q₁ n + t n + adv.C.q₂ n)
          stepF mergeF (fun _ => O) (inv (adv.C.initState n)) =
        TwoPhaseOracleAdversary.runRounds (adv.C.q₂ n)
          (fun j => stepF ⟨adv.C.q₁ n + t n + j.val, by omega⟩)
          (fun j => mergeF ⟨adv.C.q₁ n + t n + j.val, by omega⟩) (fun _ => O)
          (TwoPhaseOracleAdversary.runRounds (t n)
            (fun j => stepF ⟨adv.C.q₁ n + j.val, by omega⟩)
            (fun j => mergeF ⟨adv.C.q₁ n + j.val, by omega⟩) (fun _ => O)
            (TwoPhaseOracleAdversary.runRounds (adv.C.q₁ n)
              (fun i => stepF ⟨i.val, by omega⟩)
              (fun i => mergeF ⟨i.val, by omega⟩) (fun _ => O)
              (inv (adv.C.initState n)))) := by
      have h1 := hrun_add (adv.C.q₁ n + t n) (adv.C.q₂ n) stepF mergeF (inv (adv.C.initState n))
      have h2 := hrun_add (adv.C.q₁ n) (t n)
        (fun r => stepF ⟨r.val, by omega⟩)
        (fun r => mergeF ⟨r.val, by omega⟩) (inv (adv.C.initState n))
      rw [h1, h2]
    rw [hrun_split]
    have hp1 : TwoPhaseOracleAdversary.runRounds (adv.C.q₁ n)
        (fun i => stepF ⟨i.val, by omega⟩)
        (fun i => mergeF ⟨i.val, by omega⟩)
        (fun _ => O) (inv (adv.C.initState n)) = inv σ_pre := hphase1 (adv.C.q₁ n) le_rfl
    rw [hp1]
    by_cases ht0 : t n = 0
    · have hp2 : TwoPhaseOracleAdversary.runRounds (t n)
          (fun j => stepF ⟨adv.C.q₁ n + j.val, by omega⟩)
          (fun j => mergeF ⟨adv.C.q₁ n + j.val, by omega⟩) (fun _ => O) (inv σ_pre) =
          inv σ_pre := by
        rw [MultiQueryAdversary.runRounds_congr_len ht0 _ _ _
          (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
          (fun i => absurd i.isLt (by omega)) (fun i => absurd i.isLt (by omega))
          (fun i => absurd i.isLt (by omega)), TwoPhaseOracleAdversary.runRounds_zero]
      rw [hp2]
      by_cases hq2 : adv.C.q₂ n = 0
      · have hp3 : TwoPhaseOracleAdversary.runRounds (adv.C.q₂ n)
            (fun j => stepF ⟨adv.C.q₁ n + t n + j.val, by omega⟩)
            (fun j => mergeF ⟨adv.C.q₁ n + t n + j.val, by omega⟩) (fun _ => O)
            (inv σ_pre) = inv σ_pre := by
          rw [MultiQueryAdversary.runRounds_congr_len hq2 _ _ _
            (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
            (fun i => absurd i.isLt (by omega)) (fun i => absurd i.isLt (by omega))
            (fun i => absurd i.isLt (by omega)), TwoPhaseOracleAdversary.runRounds_zero]
        have hp3_adv : TwoPhaseOracleAdversary.runRounds (adv.C.q₂ n) (adv.C.postStep n)
            (adv.C.postMerge n) (fun _ => O_enc) σ_mid = σ_mid := by
          rw [MultiQueryAdversary.runRounds_congr_len hq2 _ _ _
            (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
            (fun i => absurd i.isLt (by omega)) (fun i => absurd i.isLt (by omega))
            (fun i => absurd i.isLt (by omega)), TwoPhaseOracleAdversary.runRounds_zero]
        rw [hp3]
        dsimp only [finF, B, slotHybridAdv, inv, mmW, ctBufW, R]
        simp only [ht0, hq2, and_self, ↓reduceDIte, eval_comp_applyState,
          eval_unpackWorkspace, eval_zeroChalProg_joinState adv n ht0 O_chal σ_pre pirAdv,
          QProg.eval_onLeft_joinState]
        change (piratesEvalProg adv n (dk n) (b n)).eval.applyState
            (joinState ((adv.C.postFinish n).eval.applyState σ_mid) pirAdv) =
          (piratesEvalProg adv n (dk n) (b n)).eval.applyState
            (joinState ((adv.C.postFinish n).eval.applyState
              (TwoPhaseOracleAdversary.runRounds (adv.C.q₂ n) (adv.C.postStep n)
                (adv.C.postMerge n) (fun _ => O_enc) σ_mid)) pirAdv)
        rw [hp3_adv]
      · have hp3 := hphase3 (adv.C.q₂ n) le_rfl (Or.inl (by omega))
        rw [ite_eq_left_iff.mpr (fun h => absurd ht0 h)] at hp3
        rw [hp3]
        dsimp only [finF, B, slotHybridAdv, inv, mmW, ctBufW, R]
        have hnot0 : ¬(t n = 0 ∧ adv.C.q₂ n = 0) := fun h => hq2 h.2
        simp only [hnot0, ↓reduceDIte, eval_comp_applyState,
          eval_unpackWorkspace, QProg.eval_id, CPTPChannel.id_applyState,
          QProg.eval_onLeft_joinState]
        rfl
    · have htPos : 0 < t n := by omega
      rw [hphase2_pos htPos]
      have hp3 := hphase3 (adv.C.q₂ n) le_rfl (Or.inr htPos)
      rw [ite_eq_right_iff.mpr (fun h => absurd h ht0)] at hp3
      rw [hp3]
      dsimp only [finF, B, slotHybridAdv, inv, mmW, ctBufW, R]
      have hnot0 : ¬(t n = 0 ∧ adv.C.q₂ n = 0) := fun h => ht0 h.1
      simp only [hnot0, ↓reduceDIte, eval_comp_applyState,
        eval_unpackWorkspace, QProg.eval_id, CPTPChannel.id_applyState,
        QProg.eval_onLeft_joinState]
      rfl
  rw [hfull_run]
  exact eval_piratesEvalProg_measureFirstBit adv n (dk n) (b n) _

end

end Papers.arxiv_2605_27647
