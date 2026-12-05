module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youlong Ding, "Linear-Time Verification of
   Rings and Fields", arXiv:2608.07272, https://arxiv.org/abs/2608.07272. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07272.VerifyRingProg
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Ring Verification: Odometer Row Sweep & Algorithm 2 (`verifyDistributiveProg`)

This module implements and certifies the `O(n²)` outer odometer row sweep (`checkDistRowsProg`)
and complete Algorithm 2 (`verifyDistributiveProg`, `alg:bilinear`, `main.tex:521-548`) of
Youlong Ding, *"Linear-Time Verification of Rings and Fields"* (`arXiv:2608.07272`).

## Main definitions

* `Papers.arxiv_2608_07272.addPhiRowStep`, `Papers.arxiv_2608_07272.odometerRowCarryStep`,
  `Papers.arxiv_2608_07272.odometerRowStep`: advances `aDig` by one odometer step and updates
  `rowR` by adding `φ_j` for each elementary increment `e_j`.
* `Papers.arxiv_2608_07272.checkRowEqStep`, `Papers.arxiv_2608_07272.checkDistRowsProg`:
  verifies `M(τ(rx), τ(ry)) = rowR[ry]` across all `rx, ry < n` in `O(n²)` ops.
* `Papers.arxiv_2608_07272.verifyDistributiveProg`: complete Word-RAM Algorithm 2
  (`alg:bilinear`).

## Main results

* `Papers.arxiv_2608_07272.odometerRowStep_cost_and_digits`: per-transition cost
  `(5 * n + 4) * (carryCount d m + 1)` and digit advancement.
* `Papers.arxiv_2608_07272.verifyDistributiveProg_realizes`,
  `Papers.arxiv_2608_07272.memoryCost_verifyDistributiveProg_le`: Word-RAM realization and
  `O(n²)` memory-cost bound for Algorithm 2.
-/

public section

namespace Papers.arxiv_2608_07272

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write StateTransitionSpec.clientState_map

/-! ### 1. `O(n²)` Outer Odometer Row Sweep (`checkDistRowsProg`) -/

/-- Inner loop step updating `rowR[ry] ← A(rowR[ry], phiArr[i * n + ry])`. -/
@[expose] def addPhiRowStep : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | (((base, n), i), (ry, ok)) => do
    let _ ← Memory.read 0
    if ok = 1 then do
      let cur ← Memory.read (rowRBase base n + ry)
      let p ← Memory.read (phiArrBase base n + i * n + ry)
      if cur < n ∧ p < n then do
        let sum ← Memory.read (addAddr n cur p)
        if sum < n then do
          Memory.write (rowRBase base n + ry) sum
          pure (ry + 1, 1)
        else pure (ry + 1, 0)
      else pure (ry + 1, 0)
    else pure (ry + 1, 0)

/-- Single carry iteration of `odometerRowStep`: adds row `φ_j` into `rowR` and increments
`aDig[j]` modulo `d_j`. -/
@[expose] def odometerRowCarryStep :
    (((ℕ × ℕ) × ℕ) × (ℕ × (ℕ × ℕ))) → Memory.Prog (ℕ × (ℕ × ℕ))
  | (((base, n), k), (ok, (j, cont))) => do
    let _ ← Memory.read 0
    if ok = 1 ∧ cont ≠ 0 ∧ j < k then do
      let dj ← Memory.read (outDBase base n + j)
      let dig ← Memory.read (aDigBase base n + j)
      if 2 ≤ dj ∧ dig < dj then do
        let stR ← iterate addPhiRowStep ((base, n), j) n (0, 1)
        if stR.2 = 1 then
          if dig + 1 < dj then do
            Memory.write (aDigBase base n + j) (dig + 1)
            pure (1, (j + 1, 0))
          else do
            Memory.write (aDigBase base n + j) 0
            pure (1, (j + 1, 1))
        else pure (0, (j, 0))
      else pure (0, (j, 0))
    else pure (ok, (j, 0))

/-- Advances `aDig` by one odometer step and applies `rowR[ry] ← A(rowR[ry], phiArr[j * n + ry])`
for every elementary increment `e_j` in the transition. -/
@[expose] def odometerRowStep : (((ℕ × ℕ) × ℕ) × ℕ) → Memory.Prog ℕ
  | (((base, n), k), ok) => do
    let st ← boundedWhile (fun _ st => st.2.2 ≠ 0) odometerRowCarryStep
      ((base, n), k) (k + 1) (ok, (0, 1))
    pure st.1

/-- Inner loop step comparing `M(τ[rx], τ[ry])` with `rowR[ry]` for column `ry`. -/
@[expose] def checkRowEqStep : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | (((base, n), rx), (ry, ok)) => do
    let _ ← Memory.read 0
    if ok = 1 then do
      let tx ← Memory.read (tauBase base n + rx)
      let ty ← Memory.read (tauBase base n + ry)
      let rval ← Memory.read (rowRBase base n + ry)
      if tx < n ∧ ty < n then do
        let mxy ← Memory.read (mulAddr n tx ty)
        if mxy = rval then pure (ry + 1, 1)
        else pure (ry + 1, 0)
      else pure (ry + 1, 0)
    else pure (ry + 1, 0)

/-- Outer loop step of `checkDistRowsProg`: verifies row `rx` and advances `(aDig, rowR)`. -/
@[expose] def checkDistOuterStep : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | (((base, n), k), (rx, ok)) => do
    let _ ← Memory.read 0
    if ok = 1 then do
      let stC ← iterate checkRowEqStep ((base, n), rx) n (0, 1)
      if stC.2 = 1 then
        if rx + 1 < n then do
          let ok' ← odometerRowStep (((base, n), k), 1)
          pure (rx + 1, ok')
        else pure (rx + 1, 1)
      else pure (rx + 1, 0)
    else pure (rx + 1, 0)

/-- Algorithm 2 lines 11–18 (`main.tex:538-546`): initializes `rowR[0..n-1] := z` and `aDig := 0`,
then sweeps `rx = 0..n-1` checking `M(τ(rx), τ(ry)) = rowR[ry]` and updating `rowR` by `φ_i` on
each elementary odometer increment `e_i`. -/
@[expose] def checkDistRowsProg : ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog ℕ
  | ((base, n), (k, z)) => do
    if 1 ≤ n ∧ k ≤ n ∧ z < n then do
      let _ ← fillRange ((rowRBase base n, z), n)
      let _ ← fillRange ((aDigBase base n, 0), k)
      let st ← iterate checkDistOuterStep ((base, n), k) n (0, 1)
      pure st.2
    else pure 0

private theorem addPhiRowStep_realizes :
    Realizes .exact addPhiRowStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        Fits w (d.1.1.1 + ringScratch d.1.1.2) ∧
        Fits w (2 + 2 * (d.1.1.2 * d.1.1.2)) ∧
        d.1.2 < d.1.1.2 ∧ d.2.1 < d.1.1.2)
      (fun _ _ => 0) := by
  unfold addPhiRowStep
  realize
  all_goals
    rcases d with ⟨⟨⟨base, n⟩, i⟩, ⟨ry, ok⟩⟩
    dsimp only at *
    first
    | exact h.1.of_le (by grind)
    | exact h.1.of_le (by nlinarith)

private theorem odometerRowCarryStep_realizes :
    Realizes .exact odometerRowCarryStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ =>
        Fits w (d.1.1.1 + ringScratch d.1.1.2) ∧
        Fits w (2 + 2 * (d.1.1.2 * d.1.1.2)) ∧
        d.1.2 ≤ d.1.1.2 ∧ d.2.2.1 ≤ d.1.2)
      (fun _ _ => 0) := by
  unfold odometerRowCarryStep
  realize [addPhiRowStep_realizes]
  all_goals
    rcases d with ⟨⟨⟨base, n⟩, k⟩, ⟨ok, ⟨j, cont⟩⟩⟩
    dsimp only at *
    first
    | omega
    | exact h.1.of_le (by grind)
    | exact (hmem.mem_fits (outDBase base n + j)).of_le (by omega)
    | (refine iterationSafe_of_stepInv _ _ w _
         (fun rem (st : ℕ × ℕ) _ => st.1 + rem = n) ?_ (n := n) (a := (0, 1)) (s := _)
         (Nat.zero_add _)
       intro rem ⟨ry, ok'⟩ t hsum
       dsimp only at hsum ⊢
       refine ⟨⟨h.1, h.2.1, by omega, by omega⟩, ?_⟩
       unfold addPhiRowStep; dsimp only
       rw [clientResult_bind_read]
       by_cases h1 : ok' = 1
       · rw [ite_eq_left h1, clientResult_bind_read, clientResult_bind_read]
         by_cases h2 : t.mem (rowRBase base n + ry) < n ∧
             t.mem (phiArrBase base n + j * n + ry) < n
         · rw [ite_eq_left h2, clientResult_bind_read]
           by_cases h3 : t.mem (addAddr n (t.mem (rowRBase base n + ry))
               (t.mem (phiArrBase base n + j * n + ry))) < n
           · rw [ite_eq_left h3, clientResult_bind_write, clientResult_pure]; dsimp only; omega
           · rw [ite_eq_right h3, clientResult_pure]; dsimp only; omega
         · rw [ite_eq_right h2, clientResult_pure]; dsimp only; omega
       · rw [ite_eq_right h1, clientResult_pure]; dsimp only; omega)

theorem odometerRowStep_realizes :
    Realizes .exact odometerRowStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        Fits w (d.1.1.1 + ringScratch d.1.1.2) ∧
        Fits w (2 + 2 * (d.1.1.2 * d.1.1.2)) ∧
        d.1.2 ≤ d.1.1.2)
      (fun _ _ => 0) := by
  unfold odometerRowStep
  realize [odometerRowCarryStep_realizes]
  all_goals
    rcases d with ⟨⟨⟨base, n⟩, k⟩, ok⟩
    dsimp only at *
    try exact h.1.of_le (by grind)
  intro _
  refine whileSafe_of_rank (fun _ st => st.2.2 ≠ 0) odometerRowCarryStep _ w ((base, n), k)
    (fun st _ => st.2.1 ≤ k)
    (fun st _ => if st.2.2 = 0 then 0 else k + 1 - st.2.1)
    (fun st _ _ h0 => by
      by_cases hc : st.2.2 = 0
      · exact not_not.mpr hc
      · simp only [hc, ↓reduceIte] at h0; omega)
    ?_ (m := k + 1) (a := (ok, (0, 1))) (s := _) (Nat.zero_le _) (by simp)
  rintro ⟨ok', ⟨j, cont⟩⟩ u hj hcont
  dsimp only at hj hcont ⊢
  refine ⟨⟨h.1, h.2.1, h.2.2, hj⟩, ?_⟩
  unfold odometerRowCarryStep; dsimp only
  rw [clientResult_bind_read]
  by_cases h1 : ok' = 1 ∧ cont ≠ 0 ∧ j < k
  · rw [ite_eq_left h1, clientResult_bind_read, clientResult_bind_read]
    by_cases h2 : 2 ≤ u.mem (outDBase base n + j) ∧
        u.mem (aDigBase base n + j) < u.mem (outDBase base n + j)
    · rw [ite_eq_left h2, clientResult_bind]
      by_cases hstR : ((Memory.spec 0).clientResult u
          (iterate addPhiRowStep ((base, n), j) n (0, 1))).2 = 1
      · rw [ite_eq_left hstR]
        by_cases hdig : u.mem (aDigBase base n + j) + 1 < u.mem (outDBase base n + j)
        · rw [ite_eq_left hdig, clientResult_bind_write, clientResult_pure]
          exact ⟨by dsimp only; omega, by simp only [hcont, ↓reduceIte]; omega⟩
        · rw [ite_eq_right hdig, clientResult_bind_write, clientResult_pure]
          exact ⟨by dsimp only; omega, by simp only [hcont, Nat.one_ne_zero, ↓reduceIte]; omega⟩
      · rw [ite_eq_right hstR, clientResult_pure]
        exact ⟨hj, by simp only [hcont, ↓reduceIte]; omega⟩
    · rw [ite_eq_right h2, clientResult_pure]; exact ⟨hj, by simp only [hcont, ↓reduceIte]; omega⟩
  · rw [ite_eq_right h1, clientResult_pure]; exact ⟨hj, by simp only [hcont, ↓reduceIte]; omega⟩

private theorem checkRowEqStep_realizes :
    Realizes .exact checkRowEqStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        Fits w (d.1.1.1 + ringScratch d.1.1.2) ∧
        Fits w (2 + 2 * (d.1.1.2 * d.1.1.2)) ∧
        d.1.2 < d.1.1.2 ∧ d.2.1 < d.1.1.2)
      (fun _ _ => 0) := by
  unfold checkRowEqStep
  realize
  all_goals
    rcases d with ⟨⟨⟨base, n⟩, rx⟩, ⟨ry, ok⟩⟩
    dsimp only at *
    first
    | exact h.1.of_le (by grind)
    | exact h.2.1.of_le (by nlinarith)

private theorem checkDistOuterStep_realizes :
    Realizes .exact checkDistOuterStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        Fits w (d.1.1.1 + ringScratch d.1.1.2) ∧
        Fits w (2 + 2 * (d.1.1.2 * d.1.1.2)) ∧
        d.1.2 ≤ d.1.1.2 ∧ d.2.1 < d.1.1.2)
      (fun _ _ => 0) := by
  unfold checkDistOuterStep
  realize [checkRowEqStep_realizes, odometerRowStep_realizes]
  all_goals
    rcases d with ⟨⟨⟨base, n⟩, k⟩, ⟨rx, ok⟩⟩
    dsimp only at *
    first
    | exact h.2.2.1
    | exact h.1.of_le (by grind)
    | (refine iterationSafe_of_stepInv _ _ w _
         (fun rem (st : ℕ × ℕ) _ => st.1 + rem = n) ?_ (n := n) (a := (0, 1)) (s := _)
         (Nat.zero_add _)
       intro rem ⟨ry, ok'⟩ t hsum
       dsimp only at hsum ⊢
       refine ⟨⟨h.1, h.2.1, h.2.2.2, by omega⟩, ?_⟩
       unfold checkRowEqStep; dsimp only
       rw [clientResult_bind_read]
       by_cases h1 : ok' = 1
       · rw [ite_eq_left h1, clientResult_bind_read, clientResult_bind_read,
           clientResult_bind_read]
         by_cases h2 : t.mem (tauBase base n + rx) < n ∧ t.mem (tauBase base n + ry) < n
         · rw [ite_eq_left h2, clientResult_bind_read]
           split_ifs <;> (rw [clientResult_pure]; dsimp only; omega)
         · rw [ite_eq_right h2, clientResult_pure]; dsimp only; omega
       · rw [ite_eq_right h1, clientResult_pure]; dsimp only; omega)

theorem checkDistRowsProg_realizes :
    Realizes .exact checkDistRowsProg
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        Fits w (d.1.1 + ringScratch d.1.2) ∧ Fits w (2 + 2 * (d.1.2 * d.1.2)))
      (fun _ _ => 0) := by
  unfold checkDistRowsProg
  realize [fillRange_realizes, checkDistOuterStep_realizes]
  all_goals
    rcases d with ⟨⟨base, n⟩, ⟨k, z⟩⟩
    dsimp only at *
    first
    | exact h.1.of_le (by grind)
    | (refine iterationSafe_of_stepInv _ _ w _
         (fun rem (st : ℕ × ℕ) _ => st.1 + rem = n) ?_ (n := n) (a := (0, 1)) (s := _)
         (Nat.zero_add _)
       intro rem ⟨rx, ok⟩ t hsum
       dsimp only at hsum ⊢
       refine ⟨⟨h.1, h.2, by omega, by omega⟩, ?_⟩
       unfold checkDistOuterStep; dsimp only
       rw [clientResult_bind_read]
       by_cases h1 : ok = 1
       · rw [ite_eq_left h1, clientResult_bind]
         split_ifs
         · rw [clientResult_bind, clientResult_pure]; dsimp only; omega
         · rw [clientResult_pure]; dsimp only; omega
         · rw [clientResult_pure]; dsimp only; omega
       · rw [ite_eq_right h1, clientResult_pure]; dsimp only; omega)

theorem preservesAt_addPhiRow {a base n i : ℕ}
    (ha : a < rowRBase base n ∨ metaBase base n ≤ a) :
    PreservesAt a (iterate addPhiRowStep ((base, n), i) n (0, 1)) := by
  refine preservesAt_iterate_fst 1 fun ry hry ok => ⟨fun t => ?_, fun t => ?_⟩
  · unfold addPhiRowStep; dsimp only
    rw [clientState_bind_read]
    by_cases h1 : ok = 1
    · rw [ite_eq_left h1, clientState_bind_read, clientState_bind_read]
      by_cases h2 : t.mem (rowRBase base n + ry) < n ∧ t.mem (phiArrBase base n + i * n + ry) < n
      · rw [ite_eq_left h2, clientState_bind_read]
        by_cases h3 : t.mem (addAddr n (t.mem (rowRBase base n + ry))
            (t.mem (phiArrBase base n + i * n + ry))) < n
        · rw [ite_eq_left h3, clientState_bind_write, clientState_pure]
          exact Function.update_of_ne (by grind) _ _
        · rw [ite_eq_right h3, clientState_pure]
      · rw [ite_eq_right h2, clientState_pure]
    · rw [ite_eq_right h1, clientState_pure]
  · unfold addPhiRowStep; dsimp only
    rw [clientResult_bind_read]
    by_cases h1 : ok = 1
    · rw [ite_eq_left h1, clientResult_bind_read, clientResult_bind_read]
      by_cases h2 : t.mem (rowRBase base n + ry) < n ∧ t.mem (phiArrBase base n + i * n + ry) < n
      · rw [ite_eq_left h2, clientResult_bind_read]
        by_cases h3 : t.mem (addAddr n (t.mem (rowRBase base n + ry))
            (t.mem (phiArrBase base n + i * n + ry))) < n
        · rw [ite_eq_left h3, clientResult_bind_write, clientResult_pure]
        · rw [ite_eq_right h3, clientResult_pure]
      · rw [ite_eq_right h2, clientResult_pure]
    · rw [ite_eq_right h1, clientResult_pure]

theorem preservesAt_odometerRowStep {a base n k ok : ℕ}
    (ha1 : a < aDigBase base n ∨ bDigBase base n ≤ a)
    (ha2 : a < rowRBase base n ∨ metaBase base n ≤ a) (hk : k ≤ n) :
    PreservesAt a (odometerRowStep (((base, n), k), ok)) := by
  unfold odometerRowStep
  refine preservesAt_bind ?_ (fun _ _ => rfl)
  refine preservesAt_boundedWhile _ (fun ⟨ok', ⟨j, cont⟩⟩ _ u => ?_) (k + 1) _
  unfold odometerRowCarryStep; dsimp only
  rw [clientState_bind_read]
  by_cases h1 : ok' = 1 ∧ cont ≠ 0 ∧ j < k
  · rw [ite_eq_left h1, clientState_bind_read, clientState_bind_read]
    by_cases h2 : 2 ≤ u.mem (outDBase base n + j) ∧
        u.mem (aDigBase base n + j) < u.mem (outDBase base n + j)
    · rw [ite_eq_left h2, clientState_bind]
      have hpr := preservesAt_addPhiRow (i := j) ha2 u
      split_ifs
      · rw [clientState_bind_write, clientState_pure]
        dsimp only
        rw [Function.update_of_ne (by grind), hpr]
      · rw [clientState_bind_write, clientState_pure]
        dsimp only
        rw [Function.update_of_ne (by grind), hpr]
      · rw [clientState_pure]; exact hpr
    · rw [ite_eq_right h2, clientState_pure]
  · rw [ite_eq_right h1, clientState_pure]

theorem preservesAt_checkRowEq {a base n rx : ℕ} :
    PreservesAt a (iterate checkRowEqStep ((base, n), rx) n (0, 1)) := by
  refine preservesAt_iterate_fst 1 fun ry _ ok => ⟨fun t => ?_, fun t => ?_⟩
  · unfold checkRowEqStep; dsimp only
    rw [clientState_bind_read]
    by_cases h1 : ok = 1
    · rw [ite_eq_left h1, clientState_bind_read, clientState_bind_read, clientState_bind_read]
      by_cases h2 : t.mem (tauBase base n + rx) < n ∧ t.mem (tauBase base n + ry) < n
      · rw [ite_eq_left h2, clientState_bind_read]
        split_ifs <;> rw [clientState_pure]
      · rw [ite_eq_right h2, clientState_pure]
    · rw [ite_eq_right h1, clientState_pure]
  · unfold checkRowEqStep; dsimp only
    rw [clientResult_bind_read]
    by_cases h1 : ok = 1
    · rw [ite_eq_left h1, clientResult_bind_read, clientResult_bind_read, clientResult_bind_read]
      by_cases h2 : t.mem (tauBase base n + rx) < n ∧ t.mem (tauBase base n + ry) < n
      · rw [ite_eq_left h2, clientResult_bind_read]
        split_ifs <;> rw [clientResult_pure]
      · rw [ite_eq_right h2, clientResult_pure]
    · rw [ite_eq_right h1, clientResult_pure]

theorem preservesAt_checkDistRowsProg {a base n k z : ℕ}
    (ha1 : a < aDigBase base n ∨ bDigBase base n ≤ a)
    (ha2 : a < rowRBase base n ∨ metaBase base n ≤ a) :
    PreservesAt a (checkDistRowsProg ((base, n), (k, z))) := by
  unfold checkDistRowsProg; dsimp only
  by_cases hc : 1 ≤ n ∧ k ≤ n ∧ z < n
  · rw [ite_eq_left hc]
    refine preservesAt_bind (fun t =>
      (fillRange_spec (rowRBase base n) z n t).2.1 a
        (by grind)) fun _ =>
      preservesAt_bind (fun t =>
        (fillRange_spec (aDigBase base n) 0 k t).2.1 a
          (by grind)) fun _ =>
      preservesAt_bind ?_ (fun _ _ => rfl)
    refine preservesAt_iterate_fst 1 fun rx _ ok => ⟨fun t => ?_, fun t => ?_⟩
    · unfold checkDistOuterStep; dsimp only
      rw [clientState_bind_read]
      by_cases h1 : ok = 1
      · rw [ite_eq_left h1, clientState_bind]
        have hprC := preservesAt_checkRowEq (a := a) (base := base) (n := n) (rx := rx) t
        split_ifs
        · rw [clientState_bind, clientState_pure,
            preservesAt_odometerRowStep ha1 ha2 hc.2.1, hprC]
        · rw [clientState_pure, hprC]
        · rw [clientState_pure, hprC]
      · rw [ite_eq_right h1, clientState_pure]
    · unfold checkDistOuterStep; dsimp only
      rw [clientResult_bind_read]
      by_cases h1 : ok = 1
      · rw [ite_eq_left h1, clientResult_bind]
        split_ifs
        · rw [clientResult_bind, clientResult_pure]
        · rw [clientResult_pure]
        · rw [clientResult_pure]
      · rw [ite_eq_right h1, clientResult_pure]
  · rw [ite_eq_right hc]; exact fun _ => rfl

private theorem validHistory_addPhiRow {w base n i : ℕ} {s : Memory.State}
    (hs : RingMemReady w base n s) (hi : i < n) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (iterate addPhiRowStep ((base, n), i) n (0, 1))) := by
  refine validHistory_iterate_stateInv (w := w) addPhiRowStep ((base, n), i)
    (fun rem (st : ℕ × ℕ) u => RingMemReady w base n u ∧ st.1 + rem = n) ?_ n (0, 1) s
    ⟨hs, Nat.zero_add _⟩
  rintro rem ⟨ry, ok⟩ u ⟨hu, hsum⟩
  dsimp only at hsum
  have hfr := hu.2.2; have hbase := hu.2.1
  unfold addPhiRowStep; dsimp only
  refine ⟨?_, ?_⟩
  · refine validHistory_read_bind (by grind) ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_read_bind
      (by grind) ?_
    refine validHistory_read_bind
      (by nlinarith) ?_
    refine validHistory_ite (fun h2 => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_read_bind
      (by nlinarith [h2.1, h2.2]) ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    exact validHistory_write_bind
      (by grind)
      (hu.1.mem_fits _) (validHistory_pure _ _ _)
  · rw [clientResult_bind_read, clientState_bind_read]
    by_cases h1 : ok = 1
    · rw [ite_eq_left h1, clientResult_bind_read, clientState_bind_read,
        clientResult_bind_read, clientState_bind_read]
      by_cases h2 : u.mem (rowRBase base n + ry) < n ∧ u.mem (phiArrBase base n + i * n + ry) < n
      · rw [ite_eq_left h2, clientResult_bind_read, clientState_bind_read]
        by_cases h3 : u.mem (addAddr n (u.mem (rowRBase base n + ry))
            (u.mem (phiArrBase base n + i * n + ry))) < n
        · rw [ite_eq_left h3, clientResult_bind_write, clientState_bind_write,
            clientResult_pure, clientState_pure]
          exact ⟨ringMemReady_write hu (rowRBase base n + ry) _ (hu.1.mem_fits _),
            by dsimp only; omega⟩
        · rw [ite_eq_right h3, clientResult_pure, clientState_pure]
          exact ⟨hu, by dsimp only; omega⟩
      · rw [ite_eq_right h2, clientResult_pure, clientState_pure]; exact ⟨hu, by dsimp only; omega⟩
    · rw [ite_eq_right h1, clientResult_pure, clientState_pure]; exact ⟨hu, by dsimp only; omega⟩

theorem validHistory_odometerRowStep {w base n k ok : ℕ} {s : Memory.State}
    (hs : RingMemReady w base n s) (hk : k ≤ n) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (odometerRowStep (((base, n), k), ok))) := by
  unfold odometerRowStep
  refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
  refine validHistory_boundedWhile_stateInv (w := w) (fun _ st => st.2.2 ≠ 0) odometerRowCarryStep
    ((base, n), k) (fun st u => RingMemReady w base n u ∧ st.2.1 ≤ k) ?_ (k + 1) (ok, (0, 1)) s
    ⟨hs, Nat.zero_le _⟩
  rintro ⟨ok', ⟨j, cont⟩⟩ u ⟨hu, hj⟩ _
  dsimp only at hj
  have hfr := hu.2.2
  unfold odometerRowCarryStep; dsimp only
  refine ⟨?_, ?_⟩
  · refine validHistory_read_bind (by grind) ?_
    refine validHistory_ite (fun h1 => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_read_bind
      (by grind) ?_
    refine validHistory_read_bind
      (by grind) ?_
    refine validHistory_ite (fun h2 => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_bind_ringReady hu (validHistory_addPhiRow hu (by omega)) fun _ u1 hu1 => ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_ite (fun _ => ?_) (fun _ => ?_)
    · exact validHistory_write_bind
        (by have := hu1.2.2; grind)
        ((hu.1.mem_fits (outDBase base n + j)).of_le (by omega)) (validHistory_pure _ _ _)
    · exact validHistory_write_bind
        (by have := hu1.2.2; grind)
        (fits_zero w) (validHistory_pure _ _ _)
  · rw [clientResult_bind_read, clientState_bind_read]
    by_cases h1 : ok' = 1 ∧ cont ≠ 0 ∧ j < k
    · rw [ite_eq_left h1, clientResult_bind_read, clientState_bind_read,
        clientResult_bind_read, clientState_bind_read]
      by_cases h2 : 2 ≤ u.mem (outDBase base n + j) ∧
          u.mem (aDigBase base n + j) < u.mem (outDBase base n + j)
      · rw [ite_eq_left h2, clientResult_bind, clientState_bind]
        have hu1 := MonotoneMemInv.pres hu (validHistory_addPhiRow (i := j) hu (by omega))
        split_ifs
        · rw [clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
          exact ⟨ringMemReady_write hu1 (aDigBase base n + j) _
            ((hu.1.mem_fits (outDBase base n + j)).of_le (by omega)), by dsimp only; omega⟩
        · rw [clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
          exact ⟨ringMemReady_write hu1 (aDigBase base n + j) _ (fits_zero w),
            by dsimp only; omega⟩
        · rw [clientResult_pure, clientState_pure]; exact ⟨hu1, hj⟩
      · rw [ite_eq_right h2, clientResult_pure, clientState_pure]; exact ⟨hu, hj⟩
    · rw [ite_eq_right h1, clientResult_pure, clientState_pure]; exact ⟨hu, hj⟩

private theorem validHistory_checkRowEq {w base n rx : ℕ} {s : Memory.State}
    (hs : RingMemReady w base n s) (hrx : rx < n) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (iterate checkRowEqStep ((base, n), rx) n (0, 1))) := by
  refine validHistory_iterate_stateInv (w := w) checkRowEqStep ((base, n), rx)
    (fun rem (st : ℕ × ℕ) u => RingMemReady w base n u ∧ st.1 + rem = n) ?_ n (0, 1) s
    ⟨hs, Nat.zero_add _⟩
  rintro rem ⟨ry, ok⟩ u ⟨hu, hsum⟩
  dsimp only at hsum
  have hfr := hu.2.2; have hbase := hu.2.1
  unfold checkRowEqStep; dsimp only
  refine ⟨?_, ?_⟩
  · refine validHistory_read_bind (by grind) ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_read_bind
      (by grind) ?_
    refine validHistory_read_bind
      (by grind) ?_
    refine validHistory_read_bind
      (by grind) ?_
    refine validHistory_ite (fun h2 => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_read_bind
      (by nlinarith [h2.1, h2.2]) ?_
    exact validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _)
  · rw [clientResult_bind_read, clientState_bind_read]
    by_cases h1 : ok = 1
    · rw [ite_eq_left h1, clientResult_bind_read, clientState_bind_read,
        clientResult_bind_read, clientState_bind_read,
        clientResult_bind_read, clientState_bind_read]
      by_cases h2 : u.mem (tauBase base n + rx) < n ∧ u.mem (tauBase base n + ry) < n
      · rw [ite_eq_left h2, clientResult_bind_read, clientState_bind_read]
        split_ifs <;> (rw [clientResult_pure, clientState_pure]; exact ⟨hu, by dsimp only; omega⟩)
      · rw [ite_eq_right h2, clientResult_pure, clientState_pure]; exact ⟨hu, by dsimp only; omega⟩
    · rw [ite_eq_right h1, clientResult_pure, clientState_pure]; exact ⟨hu, by dsimp only; omega⟩

theorem validHistory_checkDistRowsProg {w base n k z : ℕ} {s : Memory.State}
    (hs : RingMemReady w base n s) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (checkDistRowsProg ((base, n), (k, z)))) := by
  unfold checkDistRowsProg
  refine validHistory_ite (fun hc => ?_) (fun _ => validHistory_pure _ _ _)
  have hfit_z : Fits w z := hs.1.frontier_fits.of_le (by
    have := hs.2.2; grind)
  have hf1 : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (fillRange ((rowRBase base n, z), n))) :=
    validHistory_fillRange hs
      (fun _ hu => by
        have := hu.2.2; grind) hfit_z
  refine validHistory_bind_ringReady hs hf1 fun _ s1 hs1 => ?_
  have hf2 : (Memory.spec w).ValidHistory s1
      ((Memory.spec w).clientHistory s1 (fillRange ((aDigBase base n, 0), k))) :=
    validHistory_fillRange hs1
      (fun _ hu => by
        have := hu.2.2; grind)
      (fits_zero w)
  refine validHistory_bind_ringReady hs1 hf2 fun _ s2 hs2 => ?_
  refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
  refine validHistory_iterate_stateInv (w := w) checkDistOuterStep ((base, n), k)
    (fun rem (st : ℕ × ℕ) u => RingMemReady w base n u ∧ st.1 + rem = n) ?_ n (0, 1) s2
    ⟨hs2, Nat.zero_add _⟩
  rintro rem ⟨rx, ok⟩ u ⟨hu, hsum⟩
  dsimp only at hsum
  unfold checkDistOuterStep; dsimp only
  refine ⟨?_, ?_⟩
  · refine validHistory_read_bind
      (by have := hu.2.2; grind) ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_bind_ringReady hu (validHistory_checkRowEq hu (by omega)) fun _ u1 hu1 => ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    exact validHistory_bind_step (validHistory_odometerRowStep hu1 hc.2.1) (validHistory_pure _ _ _)
  · rw [clientResult_bind_read, clientState_bind_read]
    by_cases h1 : ok = 1
    · rw [ite_eq_left h1, clientResult_bind, clientState_bind]
      have hu1 := MonotoneMemInv.pres hu (validHistory_checkRowEq (rx := rx) hu (by omega))
      split_ifs
      · rw [clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
        exact ⟨MonotoneMemInv.pres hu1 (validHistory_odometerRowStep (ok := 1) hu1 hc.2.1),
          by dsimp only; omega⟩
      · rw [clientResult_pure, clientState_pure]; exact ⟨hu1, by dsimp only; omega⟩
      · rw [clientResult_pure, clientState_pure]; exact ⟨hu1, by dsimp only; omega⟩
    · rw [ite_eq_right h1, clientResult_pure, clientState_pure]; exact ⟨hu, by dsimp only; omega⟩

/-- Per-transition cost and digit-evolution lemma for `odometerRowStep`: costs at most
`(5 * n + 4) * (carryCount d m + 1)` ops, and on `ok' = 1` advances `aDigBase` from `m` to
`m + 1`. -/
theorem odometerRowStep_cost_and_digits {base n k m : ℕ} {d : Fin k → ℕ}
    (hm : m + 1 < n) {s : Memory.State}
    (hord : OrdersAndStridesLoaded base n d s)
    (hdig : TupleDigitsAt (aDigBase base n) (mixedRadixTuple d m) s) :
    let prog := odometerRowStep (((base, n), k), 1)
    memoryCost prog s ≤ (5 * n + 4) * (carryCount d m + 1) ∧
    ((Memory.spec 0).clientResult s prog = 1 →
      TupleDigitsAt (aDigBase base n) (mixedRadixTuple d (m + 1))
        ((Memory.spec 0).clientState s prog)) := by
  have hd_pos : ∀ i, 0 < d i := fun i => by have := hord.1 i; omega
  have hm_prod : m + 1 < ∏ i : Fin k, d i := hord.2.1.symm ▸ hm
  have hr_lt : carryCount d m < k := carryCount_lt hd_pos hm_prod
  have hk_le : k ≤ n :=
    le_trans (length_le_log_of_two_le hord.1 hord.2.1) (Nat.log_le_self 2 n)
  let r := carryCount d m
  let Inv (st : ℕ × (ℕ × ℕ)) (u : Memory.State) : Prop :=
    (∀ a, a < aDigBase base n ∨ (bDigBase base n ≤ a ∧ a < rowRBase base n) ∨
      metaBase base n ≤ a → u.mem a = s.mem a) ∧
    (st.2.2 ≠ 0 → st.1 = 1 ∧ st.2.1 ≤ r ∧
      (∀ i : Fin k, u.mem (aDigBase base n + i.1) =
        if i.1 < st.2.1 then 0 else (mixedRadixTuple d m i).val)) ∧
    (st.2.2 = 0 → st.1 = 1 → TupleDigitsAt (aDigBase base n) (mixedRadixTuple d (m + 1)) u)
  let rank (st : ℕ × (ℕ × ℕ)) (_ : Memory.State) : ℕ :=
    if st.2.2 = 0 then 0 else r + 1 - st.2.1
  have hadd_cost : ∀ i t, memoryCost (iterate addPhiRowStep ((base, n), i) n (0, 1)) t ≤ 5 * n :=
    fun i t => by
    have hstep : ∀ a u, memoryCost (addPhiRowStep (((base, n), i), a)) u ≤ 5 := fun ⟨ry, ok⟩ u => by
      unfold addPhiRowStep; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read]
      by_cases h1 : ok = 1
      · rw [ite_eq_left h1, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
        by_cases h2 : u.mem (rowRBase base n + ry) < n ∧ u.mem (phiArrBase base n + i * n + ry) < n
        · rw [ite_eq_left h2, memoryCost_bind', memoryCost_read, clientResult_read,
            clientState_read]
          by_cases h3 : u.mem (addAddr n (u.mem (rowRBase base n + ry))
              (u.mem (phiArrBase base n + i * n + ry))) < n
          · rw [ite_eq_left h3, memoryCost_bind', memoryCost_write, memoryCost_pure]
          · rw [ite_eq_right h3, memoryCost_pure]; omega
        · rw [ite_eq_right h2, memoryCost_pure]; omega
      · rw [ite_eq_right h1, memoryCost_pure]; omega
    simpa [Nat.mul_comm] using
      memoryCost_iterate_le_of addPhiRowStep 5 ((base, n), i) hstep n (0, 1) t
  have hbw := boundedWhile_spec_and_cost (fun _ st => st.2.2 ≠ 0) odometerRowCarryStep
    ((base, n), k) Inv rank (5 * n + 4)
    (fun st _ ⟨_, hlive, _⟩ h0 => by
      by_cases hc : st.2.2 = 0
      · exact not_not.mpr hc
      · have hle := (hlive hc).2.1; simp only [rank, hc, ↓reduceIte] at h0; omega)
    (fun ⟨ok', ⟨j, cont⟩⟩ u ⟨hpres, hlive, _⟩ hcont => by
      obtain ⟨hok1, hj_le, hudig⟩ := hlive hcont
      dsimp only at hok1 hj_le hudig hcont
      have hj_lt : j < k := lt_of_le_of_lt hj_le hr_lt
      have hd_j : u.mem (outDBase base n + j) = d ⟨j, hj_lt⟩ :=
        (hpres _ (Or.inl (by grind))).trans (hord.2.2.1 ⟨j, hj_lt⟩)
      have hdj2 : 2 ≤ d ⟨j, hj_lt⟩ := hord.1 ⟨j, hj_lt⟩
      have hdig_j : u.mem (aDigBase base n + j) = (mixedRadixTuple d m ⟨j, hj_lt⟩).val := by
        simpa [Nat.lt_irrefl] using hudig ⟨j, hj_lt⟩
      have hlt_dj : (mixedRadixTuple d m ⟨j, hj_lt⟩).val < d ⟨j, hj_lt⟩ := by
        rw [mixedRadixTuple_val_eq hd_pos]; exact Nat.mod_lt _ (hd_pos _)
      have hcost : memoryCost (odometerRowCarryStep (((base, n), k), (ok', (j, cont)))) u ≤
          5 * n + 4 := by
        unfold odometerRowCarryStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientState_read]
        by_cases h1 : ok' = 1 ∧ cont ≠ 0 ∧ j < k
        · rw [ite_eq_left h1, memoryCost_bind', memoryCost_read, clientResult_read,
            clientState_read, memoryCost_bind', memoryCost_read, clientResult_read,
            clientState_read]
          by_cases h2 : 2 ≤ u.mem (outDBase base n + j) ∧
              u.mem (aDigBase base n + j) < u.mem (outDBase base n + j)
          · rw [ite_eq_left h2, memoryCost_bind']
            have hcadd := hadd_cost j u
            split_ifs
            · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]; omega
            · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]; omega
            · rw [memoryCost_pure]; omega
          · rw [ite_eq_right h2, memoryCost_pure]; omega
        · rw [ite_eq_right h1, memoryCost_pure]; omega
      refine ⟨hcost, ?_⟩
      unfold odometerRowCarryStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read, ite_eq_left ⟨hok1, hcont, hj_lt⟩,
        clientResult_bind_read, clientState_bind_read,
        clientResult_bind_read, clientState_bind_read, hd_j, hdig_j,
        ite_eq_left ⟨hdj2, hlt_dj⟩, clientResult_bind, clientState_bind]
      let u1 := (Memory.spec 0).clientState u (iterate addPhiRowStep ((base, n), j) n (0, 1))
      have hpres1 : ∀ a, a < rowRBase base n ∨ metaBase base n ≤ a → u1.mem a = u.mem a :=
        fun a ha => preservesAt_addPhiRow ha u
      by_cases hstR : ((Memory.spec 0).clientResult u
          (iterate addPhiRowStep ((base, n), j) n (0, 1))).2 = 1
      · rw [ite_eq_left hstR]
        by_cases hlt_r : j < r
        · have hmax : (mixedRadixTuple d m ⟨j, hj_lt⟩).val + 1 = d ⟨j, hj_lt⟩ := by
            rw [mixedRadixTuple_val_eq hd_pos]
            exact digit_eq_sub_one_of_lt_carryCount d m (j := ⟨j, hj_lt⟩) hlt_r
          rw [ite_eq_right (by omega), clientResult_bind_write, clientState_bind_write,
            clientResult_pure, clientState_pure]
          refine ⟨⟨fun a ha => by
              dsimp only
              rw [Function.update_of_ne
                    (by grind),
                hpres1 a (by rcases ha with h | ⟨_, h⟩ | h
                             · exact Or.inl (by grind)
                             · exact Or.inl h
                             · exact Or.inr h)]
              exact hpres a ha,
            fun _ => ⟨rfl, by dsimp only; omega, fun i => ?_⟩,
            fun h => absurd h Nat.one_ne_zero⟩, ?_⟩
          · dsimp only
            by_cases hij : i.1 = j
            · rw [hij, Function.update_self]; simp
            · rw [Function.update_of_ne (by omega),
                hpres1 _ (Or.inl (by grind)), hudig i]
              by_cases hil : i.1 < j
              · simp [hil, Nat.lt_succ_of_lt hil]
              · have : ¬ i.1 < j + 1 := by omega
                simp [hil, this]
          · simp only [rank, Nat.one_ne_zero, ↓reduceIte, hcont]; omega
        · have hjeq : j = r := by omega
          have hdig_lt : (mixedRadixTuple d m ⟨j, hj_lt⟩).val + 1 < d ⟨j, hj_lt⟩ := by
            rw [mixedRadixTuple_val_eq hd_pos]
            have h := digit_add_one_lt_of_eq_carryCount hd_pos m hr_lt
            have hj' : (⟨r, hr_lt⟩ : Fin k) = ⟨j, hj_lt⟩ := Fin.ext hjeq.symm
            dsimp only [r] at hjeq hj'
            simpa only [hj', hjeq] using h
          rw [ite_eq_left hdig_lt, clientResult_bind_write, clientState_bind_write,
            clientResult_pure, clientState_pure]
          refine ⟨⟨fun a ha => by
              dsimp only
              rw [Function.update_of_ne
                    (by grind),
                hpres1 a (by rcases ha with h | ⟨_, h⟩ | h
                             · exact Or.inl (by grind)
                             · exact Or.inl h
                             · exact Or.inr h)]
              exact hpres a ha,
            fun h => absurd rfl h, fun _ _ i => ?_⟩, ?_⟩
          · dsimp only
            rw [mixedRadixTuple_succ_val hord.1 hm_prod i]
            by_cases hij : i.1 = j
            · have hi_eq : i = ⟨j, hj_lt⟩ := Fin.ext hij
              subst hi_eq; rw [Function.update_self]; dsimp only [r] at hjeq; simp [hjeq]
            · rw [Function.update_of_ne (by omega),
                hpres1 _ (Or.inl (by grind)), hudig i]
              by_cases hil : i.1 < j
              · have : i.1 < carryCount d m := by omega
                simp [hil, this]
              · have h1 : ¬ i.1 < carryCount d m := by omega
                have h2 : i.1 ≠ carryCount d m := by omega
                simp [hil, h1, h2]
          · simp only [rank, ↓reduceIte, hcont]; omega
      · rw [ite_eq_right hstR, clientResult_pure, clientState_pure]
        refine ⟨⟨fun a ha => (hpres1 a (by
              rcases ha with h | ⟨_, h⟩ | h
              · exact Or.inl (by grind)
              · exact Or.inl h
              · exact Or.inr h)).trans (hpres a ha),
            fun h => absurd rfl h, fun _ h => absurd h Nat.zero_ne_one⟩,
          by simp only [rank, ↓reduceIte, hcont]; omega⟩)
    (k + 1) (1, (0, 1)) s
    ⟨fun _ _ => rfl, fun _ => ⟨rfl, Nat.zero_le _, fun i => by simp [hdig i]⟩,
      fun h => absurd h Nat.one_ne_zero⟩
    (by simp only [rank, Nat.one_ne_zero, ↓reduceIte, Nat.sub_zero]; omega)
  unfold odometerRowStep; dsimp only
  rw [memoryCost_bind', memoryCost_pure, Nat.add_zero, clientResult_bind, clientState_bind,
    clientResult_pure, clientState_pure]
  rcases hbw with ⟨hcost, ⟨_, _, hdone⟩, hstop⟩
  simp only [rank, Nat.one_ne_zero, ↓reduceIte, Nat.sub_zero] at hcost
  exact ⟨hcost, hdone (not_not.mp hstop)⟩

theorem memoryCost_checkDistRowsProg_le {base n k z : ℕ} {d : Fin k → ℕ}
    {s : Memory.State} (hord : OrdersAndStridesLoaded base n d s) :
    memoryCost (checkDistRowsProg ((base, n), (k, z))) s ≤ 18 * (n * n) + 12 * n + 4 := by
  have hd_pos : ∀ i, 0 < d i := fun i => by have := hord.1 i; omega
  unfold checkDistRowsProg; dsimp only
  by_cases hc : 1 ≤ n ∧ k ≤ n ∧ z < n
  · rw [ite_eq_left hc, memoryCost_bind', memoryCost_bind', memoryCost_bind',
      memoryCost_pure, Nat.add_zero]
    have hc_f1 := memoryCost_fillRange_le ((rowRBase base n, z), n) s
    dsimp only at hc_f1
    let s1 := (Memory.spec 0).clientState s (fillRange ((rowRBase base n, z), n))
    have hs1 := fillRange_spec (rowRBase base n) z n s
    have hc_f2 := memoryCost_fillRange_le ((aDigBase base n, 0), k) s1
    dsimp only at hc_f2
    let s2 := (Memory.spec 0).clientState s1 (fillRange ((aDigBase base n, 0), k))
    have hs2 := fillRange_spec (aDigBase base n) 0 k s1
    have hord2 : OrdersAndStridesLoaded base n d s2 :=
      ordersAndStridesLoaded_of_preserves hord fun x _ hx2 =>
        (hs2.2.1 x (Or.inl hx2)).trans
          (hs1.2.1 x (Or.inl (by grind)))
    have haDig2 : TupleDigitsAt (aDigBase base n) (mixedRadixTuple d 0) s2 := fun j => by
      rw [mixedRadixTuple_val_eq hd_pos, Nat.zero_div, Nat.zero_mod, hs2.1 j.1 j.2]
    have hcheck_c : ∀ rx t, memoryCost (iterate checkRowEqStep ((base, n), rx) n (0, 1)) t ≤
        5 * n := fun rx t => by
      have hst : ∀ a u, memoryCost (checkRowEqStep (((base, n), rx), a)) u ≤ 5 :=
        fun ⟨ry, ok⟩ u => by
        unfold checkRowEqStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientState_read]
        by_cases h1 : ok = 1
        · rw [ite_eq_left h1, memoryCost_bind', memoryCost_read, clientResult_read,
            clientState_read, memoryCost_bind', memoryCost_read, clientResult_read,
            clientState_read, memoryCost_bind', memoryCost_read, clientResult_read,
            clientState_read]
          by_cases h2 : u.mem (tauBase base n + rx) < n ∧ u.mem (tauBase base n + ry) < n
          · rw [ite_eq_left h2, memoryCost_bind', memoryCost_read, clientResult_read,
              clientState_read]
            split_ifs <;> rw [memoryCost_pure]
          · rw [ite_eq_right h2, memoryCost_pure]; omega
        · rw [ite_eq_right h1, memoryCost_pure]; omega
      simpa [Nat.mul_comm] using
        memoryCost_iterate_le_of checkRowEqStep 5 ((base, n), rx) hst n (0, 1) t
    let Inv (rx : ℕ) (ok : ℕ) (u : Memory.State) : Prop :=
      OrdersAndStridesLoaded base n d u ∧
      (ok = 1 → rx < n → TupleDigitsAt (aDigBase base n) (mixedRadixTuple d rx) u)
    have hiter := memoryCost_iterate_sum checkDistOuterStep ((base, n), k) Inv
      (fun rx =>
        if rx + 1 < n then 5 * n + 1 + (5 * n + 4) * (carryCount d rx + 1) else 5 * n + 1) n
      (fun rx ok u hrx ⟨huord, huaDig⟩ => by
        unfold checkDistOuterStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientState_read,
          clientResult_bind_read, clientState_bind_read]
        by_cases hok : ok = 1
        · rw [ite_eq_left hok]
          have hcc := hcheck_c rx u
          let u1 := (Memory.spec 0).clientState u (iterate checkRowEqStep ((base, n), rx) n (0, 1))
          have hpr1 : ∀ a, u1.mem a = u.mem a := fun a => preservesAt_checkRowEq u
          have hu1ord : OrdersAndStridesLoaded base n d u1 :=
            ordersAndStridesLoaded_of_preserves huord fun x _ _ => hpr1 x
          have hu1a : TupleDigitsAt (aDigBase base n) (mixedRadixTuple d rx) u1 :=
            fun j => (hpr1 _).trans (huaDig hok hrx j)
          by_cases hrx1 : rx + 1 < n
          · have hrow := odometerRowStep_cost_and_digits hrx1 hu1ord hu1a
            dsimp only [u1] at hrow
            refine ⟨?_, ?_, ?_⟩
            · simp only [hrx1, ↓reduceIte]
              rw [memoryCost_bind']
              by_cases hstC : ((Memory.spec 0).clientResult u
                  (iterate checkRowEqStep ((base, n), rx) n (0, 1))).2 = 1
              · rw [ite_eq_left hstC, memoryCost_bind', memoryCost_pure, Nat.add_zero]
                omega
              · rw [ite_eq_right hstC, memoryCost_pure]; omega
            · rw [clientResult_bind]
              by_cases hstC : ((Memory.spec 0).clientResult u
                  (iterate checkRowEqStep ((base, n), rx) n (0, 1))).2 = 1
              · rw [ite_eq_left hstC, ite_eq_left hrx1, clientResult_bind, clientResult_pure]
              · rw [ite_eq_right hstC, clientResult_pure]
            · rw [clientResult_bind, clientState_bind]
              by_cases hstC : ((Memory.spec 0).clientResult u
                  (iterate checkRowEqStep ((base, n), rx) n (0, 1))).2 = 1
              · rw [ite_eq_left hstC, ite_eq_left hrx1, clientResult_bind, clientState_bind,
                  clientResult_pure, clientState_pure]
                refine ⟨ordersAndStridesLoaded_of_preserves hu1ord fun x _ hx2 =>
                  preservesAt_odometerRowStep (Or.inl hx2)
                    (Or.inl (by grind)) hc.2.1 u1,
                  fun hres _ => hrow.2 hres⟩
              · rw [ite_eq_right hstC, clientResult_pure, clientState_pure]
                exact ⟨hu1ord, fun h => absurd h Nat.zero_ne_one⟩
          · refine ⟨?_, ?_, ?_⟩
            · simp only [hrx1, ↓reduceIte]
              rw [memoryCost_bind']
              by_cases hstC : ((Memory.spec 0).clientResult u
                  (iterate checkRowEqStep ((base, n), rx) n (0, 1))).2 = 1
              · rw [ite_eq_left hstC, memoryCost_pure]; omega
              · rw [ite_eq_right hstC, memoryCost_pure]; omega
            · rw [clientResult_bind]
              by_cases hstC : ((Memory.spec 0).clientResult u
                  (iterate checkRowEqStep ((base, n), rx) n (0, 1))).2 = 1
              · rw [ite_eq_left hstC, ite_eq_right hrx1, clientResult_pure]
              · rw [ite_eq_right hstC, clientResult_pure]
            · rw [clientResult_bind, clientState_bind]
              by_cases hstC : ((Memory.spec 0).clientResult u
                  (iterate checkRowEqStep ((base, n), rx) n (0, 1))).2 = 1
              · rw [ite_eq_left hstC, ite_eq_right hrx1, clientResult_pure, clientState_pure]
                exact ⟨hu1ord, fun _ h => by omega⟩
              · rw [ite_eq_right hstC, clientResult_pure, clientState_pure]
                exact ⟨hu1ord, fun h => absurd h Nat.zero_ne_one⟩
        · rw [ite_eq_right hok, memoryCost_pure, clientResult_pure, clientState_pure]
          exact ⟨by split_ifs <;> omega, rfl, huord, fun h => absurd h Nat.zero_ne_one⟩)
      n 0 1 s2 (by omega) ⟨hord2, fun _ _ => haDig2⟩
    have hsum :
        ∑ t ∈ Finset.range n,
          (if 0 + t + 1 < n then 5 * n + 1 + (5 * n + 4) * (carryCount d (0 + t) + 1)
            else 5 * n + 1) ≤
        15 * (n * n) + 10 * n := by
      have hsplit :
          ∑ t ∈ Finset.range n,
            (if 0 + t + 1 < n then 5 * n + 1 + (5 * n + 4) * (carryCount d (0 + t) + 1)
              else 5 * n + 1) =
          (∑ t ∈ Finset.range (n - 1),
            (5 * n + 1 + (5 * n + 4) * (carryCount d t + 1))) + (5 * n + 1) := by
        have hn1 : n = (n - 1) + 1 := by omega
        conv_lhs => arg 1; rw [hn1]
        rw [Finset.sum_range_succ, Nat.zero_add, ite_eq_right (by omega)]
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.mem_range] at ht
        rw [Nat.zero_add, ite_eq_left (by omega)]
      rw [hsplit, ← Fin.sum_univ_eq_sum_range, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
      have hcc := sum_carryCount_add_one_le hord.1 hord.2.1
      have hmul1 : (n - 1) * (5 * n + 1) + (5 * n + 1) = 5 * (n * n) + n := by
        have hn1 : (n - 1) + 1 = n := by omega
        calc (n - 1) * (5 * n + 1) + (5 * n + 1) = ((n - 1) + 1) * (5 * n + 1) := by ring
          _ = n * (5 * n + 1) := by rw [hn1]
          _ = 5 * (n * n) + n := by ring
      have hmul2 : (5 * n + 4) * (∑ m : Fin (n - 1), (carryCount d m.1 + 1)) ≤
          (5 * n + 4) * (2 * n) := Nat.mul_le_mul_left _ hcc
      have hmul3 : (5 * n + 4) * (2 * n) = 10 * (n * n) + 8 * n := by ring
      omega
    have hcost_it := hiter.1
    dsimp only [s2, s1] at hcost_it hc_f2
    omega
  · rw [ite_eq_right hc, memoryCost_pure]; omega

/-! ### 2. Complete Algorithm 2 (`verifyDistributiveProg`) -/

/-- Complete Word-RAM implementation of Algorithm 2 (`alg:bilinear`, `main.tex:521-548`):
given a certified abelian coordinate system `(k, z, d, stride, g, τ)` at `base`, checks whether `M`
satisfies both distributive laws over `([n], A)` in deterministic `O(n²)` operations. -/
@[expose] def verifyDistributiveProg : ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog ℕ
  | ((base, n), (k, z)) => do
    let okC ← computeStructConstsProg ((base, n), (k, z))
    if okC = 1 then do
      let okP ← buildPhiRowsProg ((base, n), (k, z))
      if okP = 1 then
        checkDistRowsProg ((base, n), (k, z))
      else pure 0
    else pure 0

theorem verifyDistributiveProg_realizes :
    Realizes .exact verifyDistributiveProg
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        Fits w (d.1.1 + ringScratch d.1.2) ∧ Fits w (2 + 2 * (d.1.2 * d.1.2)))
      (fun _ _ => 0) := by
  unfold verifyDistributiveProg
  realize [computeStructConstsProg_realizes, buildPhiRowsProg_realizes, checkDistRowsProg_realizes]
  all_goals
    first
    | exact h.1
    | exact h.2
    | exact h.1.of_le (by grind)

theorem preservesAt_verifyDistributiveProg {a base n k z : ℕ}
    (ha1 : a < aDigBase base n ∨ (zDigBase base n ≤ a ∧ a < rowRBase base n) ∨
      (metaBase base n ≤ a ∧ a < cArrBase base n)) :
    PreservesAt a (verifyDistributiveProg ((base, n), (k, z))) := by
  unfold verifyDistributiveProg; dsimp only
  refine preservesAt_bind (preservesAt_computeStructConstsProg
    (Or.inl (by
      rcases ha1 with h | ⟨_, h⟩ | ⟨_, h⟩
      · grind
      · grind
      · exact h))) fun okC => ?_
  by_cases hC : okC = 1
  · rw [ite_eq_left hC]
    refine preservesAt_bind (preservesAt_buildPhiRowsProg
      (by rcases ha1 with h | ⟨h, _⟩ | ⟨h, _⟩
          · exact Or.inl (by grind)
          · exact Or.inr h
          · exact Or.inr (by grind))
      (by rcases ha1 with h | ⟨_, h⟩ | ⟨_, h⟩
          · grind
          · grind
          · grind)) fun okP => ?_
    by_cases hP : okP = 1
    · rw [ite_eq_left hP]
      exact preservesAt_checkDistRowsProg
        (by rcases ha1 with h | ⟨h, _⟩ | ⟨h, _⟩
            · exact Or.inl h
            · exact Or.inr (by grind)
            · exact Or.inr (by grind))
        (by rcases ha1 with h | ⟨_, h⟩ | ⟨h, _⟩
            · exact Or.inl (by grind)
            · exact Or.inl h
            · exact Or.inr h)
    · rw [ite_eq_right hP]; exact fun _ => rfl
  · rw [ite_eq_right hC]; exact fun _ => rfl

theorem validHistory_verifyDistributiveProg {w base n k z : ℕ} {s : Memory.State}
    (hs : RingMemReady w base n s) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (verifyDistributiveProg ((base, n), (k, z)))) := by
  unfold verifyDistributiveProg
  refine validHistory_bind_ringReady hs (validHistory_computeStructConstsProg hs)
    fun _ s1 hs1 => ?_
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_ringReady hs1 (validHistory_buildPhiRowsProg hs1)
    fun _ s2 hs2 => ?_
  exact validHistory_ite (fun _ => validHistory_checkDistRowsProg hs2)
    (fun _ => validHistory_pure _ _ _)

theorem memoryCost_verifyDistributiveProg_le {base n k z : ℕ} {d : Fin k → ℕ}
    {s : Memory.State} (hord : OrdersAndStridesLoaded base n d s) :
    memoryCost (verifyDistributiveProg ((base, n), (k, z))) s ≤ 190 * (n * n + 1) := by
  have hk_log : k ≤ Nat.log 2 n := length_le_log_of_two_le hord.1 hord.2.1
  unfold verifyDistributiveProg; dsimp only
  rw [memoryCost_bind']
  have hc1 := memoryCost_computeStructConstsProg_le (base := base) (z := z) hk_log s
  let s1 := (Memory.spec 0).clientState s (computeStructConstsProg ((base, n), (k, z)))
  have hord1 : OrdersAndStridesLoaded base n d s1 :=
    ordersAndStridesLoaded_of_preserves hord fun x _ hx2 =>
      preservesAt_computeStructConstsProg
        (Or.inl (by grind)) s
  split_ifs
  · rw [memoryCost_bind']
    have hc2 := memoryCost_buildPhiRowsProg_le (z := z) hord1
    let s2 := (Memory.spec 0).clientState s1 (buildPhiRowsProg ((base, n), (k, z)))
    have hord2 : OrdersAndStridesLoaded base n d s2 :=
      ordersAndStridesLoaded_of_preserves hord1 fun x _ hx2 =>
        preservesAt_buildPhiRowsProg
          (Or.inl (by grind))
          (by grind) s1
    split_ifs
    · have hc3 := memoryCost_checkDistRowsProg_le (z := z) hord2
      have hn_le_sq : n ≤ n * n := Nat.le_mul_self n
      dsimp only [s2, s1] at hc3 hc2
      omega
    · rw [memoryCost_pure]
      have hn_le_sq : n ≤ n * n := Nat.le_mul_self n
      dsimp only [s1] at hc2
      omega
  · rw [memoryCost_pure]
    have hn_le_sq : n ≤ n * n := Nat.le_mul_self n
    omega

/-! ### 3. Semantic Evaluation Lemmas for Spec Modules -/

/-- Operational transition of `addPhiRowStep` on the valid branch (`ok = 1`). -/
theorem addPhiRowStep_of_ok {base n i ry cur p sum : ℕ} {u : Memory.State}
    (hcur : u.mem (rowRBase base n + ry) = cur) (hp : u.mem (phiArrBase base n + i * n + ry) = p)
    (hbd : cur < n ∧ p < n) (hsum : u.mem (addAddr n cur p) = sum) (hsum_lt : sum < n) :
    let prog := addPhiRowStep (((base, n), i), (ry, 1))
    (Memory.spec 0).clientResult u prog = (ry + 1, 1) ∧
    (Memory.spec 0).clientState u prog =
      ⟨Function.update u.mem (rowRBase base n + ry) sum, u.frontier⟩ := by
  dsimp only; unfold addPhiRowStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_left rfl,
    clientResult_bind_read, clientState_bind_read, clientResult_bind_read, clientState_bind_read,
    hcur, hp, ite_eq_left hbd, clientResult_bind_read, clientState_bind_read, hsum,
    ite_eq_left hsum_lt, clientResult_bind_write, clientState_bind_write,
    clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Unconditional per-step cost bound `≤ 5 * n + 4` for `odometerRowCarryStep`. -/
theorem memoryCost_odometerRowCarryStep_le (base n k ok j cont : ℕ) (u : Memory.State) :
    memoryCost (odometerRowCarryStep (((base, n), k), (ok, (j, cont)))) u ≤ 5 * n + 4 := by
  have hadd_c : ∀ t, memoryCost (iterate addPhiRowStep ((base, n), j) n (0, 1)) t ≤ 5 * n :=
    fun t => by
      have hs : ∀ a v, memoryCost (addPhiRowStep (((base, n), j), a)) v ≤ 5 := fun ⟨ry, ok'⟩ v => by
        unfold addPhiRowStep; dsimp only
        exact le_trans (memoryCost_read_bind_le (k := 4) fun _ _ =>
          memoryCost_ite_le (k := 4) (memoryCost_read_bind_le (k := 3) fun _ _ =>
            memoryCost_read_bind_le (k := 2) fun _ _ =>
              memoryCost_ite_le (k := 2) (memoryCost_read_bind_le (k := 1) fun _ _ =>
                memoryCost_ite_le (k := 1)
                  (memoryCost_write_bind_le (k := 0) fun _ _ => Nat.zero_le _)
                  (Nat.zero_le _)) (Nat.zero_le _)) (Nat.zero_le _)) (by omega)
      simpa [Nat.mul_comm] using
        memoryCost_iterate_le_of addPhiRowStep 5 ((base, n), j) hs n (0, 1) t
  unfold odometerRowCarryStep; dsimp only
  refine le_trans (memoryCost_read_bind_le (k := 5 * n + 3) fun _ _ =>
    memoryCost_ite_le (k := 5 * n + 3) (memoryCost_read_bind_le (k := 5 * n + 2) fun _ _ =>
      memoryCost_read_bind_le (k := 5 * n + 1) fun _ _ =>
        memoryCost_ite_le (k := 5 * n + 1) ?_ (Nat.zero_le _)) (Nat.zero_le _)) (by omega)
  rw [memoryCost_bind']
  refine le_trans (Nat.add_le_add (hadd_c _)
    (memoryCost_ite_le (k := 1) (memoryCost_ite_le (k := 1)
      (memoryCost_write_bind_le (k := 0) fun _ _ => Nat.zero_le _)
      (memoryCost_write_bind_le (k := 0) fun _ _ => Nat.zero_le _)) (Nat.zero_le _))) (by omega)

/-- Operational transition of `odometerRowCarryStep` on the valid branch (`ok = 1`). -/
theorem odometerRowCarryStep_of_ok {base n k j cont dj dig : ℕ} {u : Memory.State}
    (hc1 : 1 = 1 ∧ cont ≠ 0 ∧ j < k) (hdj : u.mem (outDBase base n + j) = dj)
    (hdig : u.mem (aDigBase base n + j) = dig) (hc2 : 2 ≤ dj ∧ dig < dj)
    (hadd : ((Memory.spec 0).clientResult u (iterate addPhiRowStep ((base, n), j) n (0, 1))).2 =
      1) :
    let u1 := (Memory.spec 0).clientState u (iterate addPhiRowStep ((base, n), j) n (0, 1))
    let prog := odometerRowCarryStep (((base, n), k), (1, (j, cont)))
    (Memory.spec 0).clientResult u prog =
      (if dig + 1 < dj then (1, (j + 1, 0)) else (1, (j + 1, 1))) ∧
    (Memory.spec 0).clientState u prog =
      ⟨Function.update u1.mem (aDigBase base n + j) (if dig + 1 < dj then dig + 1 else 0),
        u1.frontier⟩ := by
  dsimp only; unfold odometerRowCarryStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_left hc1,
    clientResult_bind_read, clientState_bind_read, clientResult_bind_read, clientState_bind_read,
    hdj, hdig, ite_eq_left hc2, clientResult_bind, clientState_bind, ite_eq_left hadd]
  by_cases hlt : dig + 1 < dj
  · rw [ite_eq_left hlt, ite_eq_left hlt, ite_eq_left hlt, clientResult_bind_write,
      clientState_bind_write, clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_right hlt, clientResult_bind_write,
      clientState_bind_write, clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩

/-- Operational reduction of `odometerRowStep` to its `boundedWhile` loop. -/
theorem odometerRowStep_run (base n k ok : ℕ) (s : Memory.State) :
    let wP := boundedWhile (fun _ st => st.2.2 ≠ 0) odometerRowCarryStep ((base, n), k) (k + 1)
      (ok, (0, 1))
    (Memory.spec 0).clientResult s (odometerRowStep (((base, n), k), ok)) =
      ((Memory.spec 0).clientResult s wP).1 ∧
    (Memory.spec 0).clientState s (odometerRowStep (((base, n), k), ok)) =
      (Memory.spec 0).clientState s wP := by
  dsimp only; unfold odometerRowStep; dsimp only
  rw [clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩

/-- Operational transition of `checkRowEqStep` when `ok = 1` and `τ[rx], τ[ry] < n`. -/
theorem checkRowEqStep_of_ok {base n rx ry tx ty rval mxy : ℕ} {u : Memory.State}
    (htx : u.mem (tauBase base n + rx) = tx) (hty : u.mem (tauBase base n + ry) = ty)
    (hrv : u.mem (rowRBase base n + ry) = rval) (hbd : tx < n ∧ ty < n)
    (hm : u.mem (mulAddr n tx ty) = mxy) :
    (Memory.spec 0).clientResult u (checkRowEqStep (((base, n), rx), (ry, 1))) =
      (if mxy = rval then (ry + 1, 1) else (ry + 1, 0)) ∧
    (Memory.spec 0).clientState u (checkRowEqStep (((base, n), rx), (ry, 1))) = u := by
  unfold checkRowEqStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_left rfl,
    clientResult_bind_read, clientState_bind_read, clientResult_bind_read, clientState_bind_read,
    clientResult_bind_read, clientState_bind_read, htx, hty, hrv, ite_eq_left hbd,
    clientResult_bind_read, clientState_bind_read, hm]
  by_cases h : mxy = rval
  · rw [ite_eq_left h, ite_eq_left h]; exact ⟨clientResult_pure _ _, clientState_pure _ _⟩
  · rw [ite_eq_right h, ite_eq_right h]; exact ⟨clientResult_pure _ _, clientState_pure _ _⟩

/-- Operational transition of `checkRowEqStep` when `ok ≠ 1`. -/
theorem checkRowEqStep_of_ne {base n rx ry ok : ℕ} (hok : ok ≠ 1) (u : Memory.State) :
    (Memory.spec 0).clientResult u (checkRowEqStep (((base, n), rx), (ry, ok))) = (ry + 1, 0) ∧
    (Memory.spec 0).clientState u (checkRowEqStep (((base, n), rx), (ry, ok))) = u := by
  unfold checkRowEqStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_right hok]
  exact ⟨clientResult_pure _ _, clientState_pure _ _⟩

/-- Operational transition of `checkDistOuterStep`. -/
theorem checkDistOuterStep_run (base n k rx ok : ℕ) (u : Memory.State) :
    let itC := iterate checkRowEqStep ((base, n), rx) n (0, 1)
    let stC := (Memory.spec 0).clientResult u itC
    let u1 := (Memory.spec 0).clientState u itC
    let prog := checkDistOuterStep (((base, n), k), (rx, ok))
    (ok = 1 →
      (stC.2 = 1 → rx + 1 < n →
        let od := odometerRowStep (((base, n), k), 1)
        (Memory.spec 0).clientResult u prog = (rx + 1, (Memory.spec 0).clientResult u1 od) ∧
        (Memory.spec 0).clientState u prog = (Memory.spec 0).clientState u1 od) ∧
      (stC.2 = 1 → ¬ rx + 1 < n →
        (Memory.spec 0).clientResult u prog = (rx + 1, 1) ∧
        (Memory.spec 0).clientState u prog = u1) ∧
      (stC.2 ≠ 1 →
        (Memory.spec 0).clientResult u prog = (rx + 1, 0) ∧
        (Memory.spec 0).clientState u prog = u1)) ∧
    (ok ≠ 1 →
      (Memory.spec 0).clientResult u prog = (rx + 1, 0) ∧
      (Memory.spec 0).clientState u prog = u) := by
  dsimp only; unfold checkDistOuterStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read]
  refine ⟨fun hok => ?_, fun hok => by
    rw [ite_eq_right hok]; exact ⟨clientResult_pure _ _, clientState_pure _ _⟩⟩
  rw [ite_eq_left hok, clientResult_bind, clientState_bind]
  refine ⟨fun hst hrx => ?_, fun hst hrx => ?_, fun hst => ?_⟩
  · rw [ite_eq_left hst, ite_eq_left hrx, clientResult_bind, clientState_bind, clientResult_pure,
      clientState_pure]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_left hst, ite_eq_right hrx]; exact ⟨clientResult_pure _ _, clientState_pure _ _⟩
  · rw [ite_eq_right hst]; exact ⟨clientResult_pure _ _, clientState_pure _ _⟩

/-- Operational result of `checkDistRowsProg` on valid parameters. -/
theorem clientResult_checkDistRowsProg_of_ok {base n k z : ℕ} (hc : 1 ≤ n ∧ k ≤ n ∧ z < n)
    (s : Memory.State) :
    let s1 := (Memory.spec 0).clientState s (fillRange ((rowRBase base n, z), n))
    let s2 := (Memory.spec 0).clientState s1 (fillRange ((aDigBase base n, 0), k))
    (Memory.spec 0).clientResult s (checkDistRowsProg ((base, n), (k, z))) =
      ((Memory.spec 0).clientResult s2 (iterate checkDistOuterStep ((base, n), k) n (0, 1))).2 := by
  dsimp only; unfold checkDistRowsProg; dsimp only
  rw [ite_eq_left hc, clientResult_bind, clientResult_bind, clientResult_bind, clientResult_pure]

/-- Operational reduction of `verifyDistributiveProg` to its three phases. -/
theorem clientResult_verifyDistributiveProg (base n k z : ℕ) (s : Memory.State) :
    let pC := computeStructConstsProg ((base, n), (k, z))
    let s1 := (Memory.spec 0).clientState s pC
    let pP := buildPhiRowsProg ((base, n), (k, z))
    let s2 := (Memory.spec 0).clientState s1 pP
    (Memory.spec 0).clientResult s (verifyDistributiveProg ((base, n), (k, z))) =
      (if (Memory.spec 0).clientResult s pC = 1 then
        if (Memory.spec 0).clientResult s1 pP = 1 then
          (Memory.spec 0).clientResult s2 (checkDistRowsProg ((base, n), (k, z)))
        else 0
       else 0) := by
  dsimp only; unfold verifyDistributiveProg; dsimp only; rw [clientResult_bind]
  by_cases h1 : (Memory.spec 0).clientResult s (computeStructConstsProg ((base, n), (k, z))) = 1
  · rw [ite_eq_left h1, ite_eq_left h1, clientResult_bind]
    by_cases h2 : (Memory.spec 0).clientResult
        ((Memory.spec 0).clientState s (computeStructConstsProg ((base, n), (k, z))))
        (buildPhiRowsProg ((base, n), (k, z))) = 1
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2, clientResult_pure]
  · rw [ite_eq_right h1, ite_eq_right h1, clientResult_pure]

end Papers.arxiv_2608_07272
