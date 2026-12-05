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

public import Papers.arxiv_2608_07272.ExtendCosetsProg
import Papers.arxiv_2608_07272.AbelianMath
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclic-Decomposition Word-RAM Core

This module defines and certifies `decomposePGroupProg`, `cyclicDecompCore`, and the standalone
`cyclicDecompProg` wrapper for Lemma 3.4 (`lem:abelian-decomposition`, `main.tex:351-370`) of
Youlong Ding, *"Linear-Time Verification of Rings and Fields"* (`arXiv:2608.07272`), establishing
the unconditional `O((n + 1) (log n + 1)²)` Word-RAM time bound on every input table.

## Main definitions

* `Papers.arxiv_2608_07272.decomposePGroupProg`: iteratively decomposes a Sylow `p`-subgroup
  `P` of order `q = p^e` into cyclic direct summands in `O(q (log q + 1)²)` time.
* `Papers.arxiv_2608_07272.cyclicDecompCore`: full cyclic-decomposition routine parameterized
  by scratch base `(base, n)`.
* `Papers.arxiv_2608_07272.cyclicDecompProg`: standalone Word-RAM wrapper allocating
  `abelianScratch n` words and executing `cyclicDecompCore`.

## Main results

* `Papers.arxiv_2608_07272.decomposePGroupProg_realizes`,
  `Papers.arxiv_2608_07272.cyclicDecompCore_realizes`,
  `Papers.arxiv_2608_07272.cyclicDecompProg_realizes`: exact-basis `Realizes` certificates
  with zero residual local work.
* `Papers.arxiv_2608_07272.memoryCost_cyclicDecompCore_le`: unconditional
  `O((n + 1) (log n + 1)²)` memory-cost bound.
-/

public section

namespace Papers.arxiv_2608_07272

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write StateTransitionSpec.clientState_map

/-! ### 7. Full `p`-Group Decomposition (`decomposePGroupProg`) -/

/-- Single iteration step initializing `cosetID[i] := i` and `rep[i] := elemOfP[i]`. -/
@[expose] def initCosetsStep : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((base, n), i) => do
    let x ← Memory.read (elemOfPBase base n + i)
    Memory.write (cosetIDBase base n + i) i
    Memory.write (repBase base n + i) x
    pure (i + 1)

private theorem initCosetsStep_realizes :
    Realizes .exact initCosetsStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (d.1.1 + abelianScratch d.1.2) ∧ d.2 < d.1.2)
      (fun _ _ => 0) := by
  unfold initCosetsStep
  realize
  all_goals
    rcases d with ⟨⟨base, n⟩, i⟩
    dsimp only at *
    exact h.1.of_le (by grind)

private theorem initCosetsStep_preserves {a : ℕ} (base n : ℕ)
    (ha : a < cosetIDBase base n ∨ localGBase base n ≤ a)
    (i : ℕ) (hi : i < n) (u : Memory.State) :
    ((Memory.spec 0).clientState u (initCosetsStep ((base, n), i))).mem a = u.mem a := by
  unfold initCosetsStep
  rw [clientState_bind_read, clientState_bind_write, clientState_bind_write, clientState_pure]
  dsimp only
  rw [Function.update_of_ne (by grind), Function.update_of_ne (by grind)]

/-- Operational transition of `initCosetsStep`. -/
theorem initCosetsStep_run (base n i : ℕ) (u : Memory.State) :
    (Memory.spec 0).clientResult u (initCosetsStep ((base, n), i)) = i + 1 ∧
    (Memory.spec 0).clientState u (initCosetsStep ((base, n), i)) =
      ⟨Function.update (Function.update u.mem (cosetIDBase base n + i) i)
        (repBase base n + i) (u.mem (elemOfPBase base n + i)), u.frontier⟩ := by
  unfold initCosetsStep
  rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_write,
    clientState_bind_write, clientResult_bind_write, clientState_bind_write,
    clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Single while-loop step of `decomposePGroupProg`: picks a max-order coset, lifts it, and
extends `H_t` and the coset partition. -/
@[expose] def decomposePGroupStep :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ((ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ))) →
      Memory.Prog ((ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ))
  | (((((base, n), (z, p)), (q, e)), ((ok, (hSize, t)), ((numCosets, zeroCoset), _cont)))) => do
    let _ ← Memory.read 0
    if ok = 1 ∧ 1 ≤ hSize ∧ hSize < q ∧ t < q ∧ numCosets ≤ q ∧ q ≤ n then
      let resMax ← findMaxOrderCosetProg (((base, n), (z, p)), ((q, e), (numCosets, zeroCoset)))
      let okMax := resMax.1.1; let bestU := resMax.1.2; let bestOrd := resMax.2.2
      if okMax = 1 ∧ 2 ≤ bestOrd ∧ bestOrd ≤ q / hSize ∧ bestU < numCosets then
        let repX ← Memory.read (repBase base n + bestU)
        if repX < n then
          let resLift ← liftGeneratorProg (((base, n), (z, q)), ((hSize, t), (bestOrd, repX)))
          if resLift.1 = 1 ∧ resLift.2 < n then
            let resExt ← extendHAndCosetsProg
              (((base, n), (z, q)), ((hSize, t), (bestOrd, resLift.2)))
            let okExt := resExt.1.1; let hSize' := resExt.1.2
            let numCosets' := resExt.2.1; let zeroCoset' := resExt.2.2
            if okExt = 1 ∧ hSize' = hSize * bestOrd ∧ hSize' ≤ q ∧ numCosets' ≤ q then
              if hSize' < q then pure ((1, (hSize', t + 1)), ((numCosets', zeroCoset'), 1))
              else pure ((1, (hSize', t + 1)), ((numCosets', zeroCoset'), 0))
            else pure ((0, (hSize, t)), ((numCosets, zeroCoset), 0))
          else pure ((0, (hSize, t)), ((numCosets, zeroCoset), 0))
        else pure ((0, (hSize, t)), ((numCosets, zeroCoset), 0))
      else pure ((0, (hSize, t)), ((numCosets, zeroCoset), 0))
    else
      if ok = 1 ∧ hSize = q then pure ((1, (hSize, t)), ((numCosets, zeroCoset), 0))
      else pure ((0, (hSize, t)), ((numCosets, zeroCoset), 0))

private theorem decomposePGroupStep_realizes :
    Realizes .exact decomposePGroupStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) ×
        ((ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ))))
      (WordEncoding.encode (α := (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)))
      (fun w d _ =>
        Fits w (d.1.1.1.1 + abelianScratch d.1.1.1.2) ∧
        2 + d.1.1.1.2 * d.1.1.1.2 ≤ d.1.1.1.1 ∧
        d.1.2.1 ≤ d.1.1.1.2 ∧ 1 ≤ d.1.2.2 ∧ d.1.2.2 ≤ d.1.1.1.2)
      (fun _ _ => 0) := by
  unfold decomposePGroupStep
  realize [findMaxOrderCosetProg_realizes, liftGeneratorProg_realizes,
    extendHAndCosetsProg_realizes]
  all_goals
    rcases d with ⟨⟨⟨⟨base, n⟩, ⟨z, p⟩⟩, ⟨q, e⟩⟩,
      ⟨⟨ok, ⟨hSize, t⟩⟩, ⟨⟨numCosets, zeroCoset⟩, cont⟩⟩⟩
    dsimp only at *
    first
      | omega
      | exact h.1
      | (apply h.1.of_le; grind)
      | (have hm : ((Memory.spec 0).clientResult s (findMaxOrderCosetProg
            (((base, n), (z, p)), ((q, e), (numCosets, zeroCoset))))).2.2 * hSize ≤ q :=
           (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
         apply h.1.of_le; nlinarith)

private def pGroupRank (q : ℕ) (st : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) : ℕ :=
  if st.2.2 = 0 then 0 else bitLenCore (q / st.1.2.1)

private theorem decomposePGroupStep_cases
    (base n z p q e ok hSize t numCosets zeroCoset cont : ℕ) (u : Memory.State) :
    let prog := decomposePGroupStep
      ((((base, n), (z, p)), (q, e)), ((ok, (hSize, t)), ((numCosets, zeroCoset), cont)))
    let maxP := findMaxOrderCosetProg (((base, n), (z, p)), ((q, e), (numCosets, zeroCoset)))
    let resMax := (Memory.spec 0).clientResult u maxP
    let repX := u.mem (repBase base n + resMax.1.2)
    let liftP := liftGeneratorProg (((base, n), (z, q)), ((hSize, t), (resMax.2.2, repX)))
    let resLift := (Memory.spec 0).clientResult u liftP
    let extP := extendHAndCosetsProg (((base, n), (z, q)), ((hSize, t), (resMax.2.2, resLift.2)))
    let resExt := (Memory.spec 0).clientResult u extP
    let uExt := (Memory.spec 0).clientState u extP
    ((ok = 1 ∧ 1 ≤ hSize ∧ hSize < q ∧ t < q ∧ numCosets ≤ q ∧ q ≤ n) ∧
     (resMax.1.1 = 1 ∧ 2 ≤ resMax.2.2 ∧ resMax.2.2 ≤ q / hSize ∧ resMax.1.2 < numCosets) ∧
     repX < n ∧ (resLift.1 = 1 ∧ resLift.2 < n) ∧
     (Memory.spec 0).clientState u prog = uExt ∧
     (Memory.spec 0).clientResult u prog =
       (if resExt.1.1 = 1 ∧ resExt.1.2 = hSize * resMax.2.2 ∧
           resExt.1.2 ≤ q ∧ resExt.2.1 ≤ q then
          if resExt.1.2 < q then ((1, (resExt.1.2, t + 1)), ((resExt.2.1, resExt.2.2), 1))
          else ((1, (resExt.1.2, t + 1)), ((resExt.2.1, resExt.2.2), 0))
        else ((0, (hSize, t)), ((numCosets, zeroCoset), 0))) ∧
     memoryCost prog u ≤
       1 + memoryCost maxP u + 1 + memoryCost liftP u + memoryCost extP u) ∨
    ((Memory.spec 0).clientState u prog = u ∧
     ((Memory.spec 0).clientResult u prog).2.2 = 0 ∧
     memoryCost prog u ≤
       1 + (if ok = 1 ∧ 1 ≤ hSize ∧ hSize < q ∧ t < q ∧ numCosets ≤ q ∧ q ≤ n then
         memoryCost maxP u +
         (if resMax.1.1 = 1 ∧ 2 ≤ resMax.2.2 ∧ resMax.2.2 ≤ q / hSize ∧ resMax.1.2 < numCosets then
           1 + (if repX < n then memoryCost liftP u else 0)
         else 0)
       else 0)) := by
  dsimp only
  unfold decomposePGroupStep
  rw [clientState_bind_read, clientResult_bind_read, memoryCost_bind', memoryCost_read,
    clientState_read]
  by_cases h1 : ok = 1 ∧ 1 ≤ hSize ∧ hSize < q ∧ t < q ∧ numCosets ≤ q ∧ q ≤ n
  · rw [ite_eq_left h1, clientState_bind, clientResult_bind, memoryCost_bind',
      clientState_findMaxOrderCosetProg]
    set resMax := (Memory.spec 0).clientResult u
      (findMaxOrderCosetProg (((base, n), (z, p)), ((q, e), (numCosets, zeroCoset))))
    dsimp only
    by_cases h2 : resMax.1.1 = 1 ∧ 2 ≤ resMax.2.2 ∧ resMax.2.2 ≤ q / hSize ∧
        resMax.1.2 < numCosets
    · rw [ite_eq_left h2, clientState_bind_read, clientResult_bind_read, memoryCost_bind',
        memoryCost_read, clientState_read, clientResult_read]
      set repX := u.mem (repBase base n + resMax.1.2)
      by_cases h3 : repX < n
      · rw [ite_eq_left h3, clientState_bind, clientResult_bind, memoryCost_bind',
          clientState_liftGeneratorProg]
        set resLift := (Memory.spec 0).clientResult u
          (liftGeneratorProg (((base, n), (z, q)), ((hSize, t), (resMax.2.2, repX))))
        by_cases h4 : resLift.1 = 1 ∧ resLift.2 < n
        · left
          rw [ite_eq_left h4, clientState_bind, clientResult_bind, memoryCost_bind']
          refine ⟨h1, h2, h3, h4, ?_, ?_, ?_⟩
          · split_ifs <;> rfl
          · split_ifs <;> rfl
          · refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
              (Nat.add_le_add_left (Nat.add_le_add_left
                (memoryCost_ite_le (k := 0) (memoryCost_ite_le (k := 0) (by simp) (by simp))
                  (by simp)) _) _) _) _) _) (by omega)
        · right
          rw [ite_eq_right h4, clientState_pure, clientResult_pure, memoryCost_pure,
            ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
          exact ⟨rfl, rfl, by omega⟩
      · right
        rw [ite_eq_right h3, clientState_pure, clientResult_pure, memoryCost_pure,
          ite_eq_left h1, ite_eq_left h2, ite_eq_right h3]
        exact ⟨rfl, rfl, by omega⟩
    · right
      rw [ite_eq_right h2, clientState_pure, clientResult_pure, memoryCost_pure,
        ite_eq_left h1, ite_eq_right h2]
      exact ⟨rfl, rfl, by omega⟩
  · right
    rw [ite_eq_right h1, ite_eq_right h1]
    split_ifs <;>
      (rw [clientState_pure, clientResult_pure, memoryCost_pure]; exact ⟨rfl, rfl, by omega⟩)

private theorem decomposePGroupStep_rank_lt
    (env : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))
    (st : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) (u : Memory.State)
    (hcont : st.2.2 ≠ 0) (hpos : 1 ≤ st.1.2.1) (hlt : st.1.2.1 ≤ env.2.1) :
    pGroupRank env.2.1 ((Memory.spec 0).clientResult u (decomposePGroupStep (env, st))) <
      pGroupRank env.2.1 st ∧
    (let r := (Memory.spec 0).clientResult u (decomposePGroupStep (env, st))
     r.2.2 ≠ 0 → 1 ≤ r.1.2.1 ∧ r.1.2.1 ≤ env.2.1) := by
  rcases env with ⟨⟨⟨base, n⟩, ⟨z, p⟩⟩, ⟨q, e⟩⟩
  rcases st with ⟨⟨ok, ⟨hSize, t⟩⟩, ⟨⟨numCosets, zeroCoset⟩, cont⟩⟩
  dsimp only at hcont hpos hlt ⊢
  have hqdiv_pos : 0 < q / hSize := Nat.div_pos hlt hpos
  have hr_pos : 0 < pGroupRank q ((ok, (hSize, t)), ((numCosets, zeroCoset), cont)) := by
    unfold pGroupRank; simp only [hcont, ↓reduceIte]; exact bitLenCore_pos hqdiv_pos.ne'
  rcases decomposePGroupStep_cases base n z p q e ok hSize t numCosets zeroCoset cont u with
    ⟨_, h2, _, _, _, hres, _⟩ | ⟨_, hres0, _⟩
  · rw [hres]
    split_ifs with h5 h6
    · refine ⟨?_, fun _ => ⟨by nlinarith, h5.2.2.1⟩⟩
      unfold pGroupRank
      simp only [Nat.one_ne_zero, ↓reduceIte, hcont, h5.2.1]
      rw [← Nat.div_div_eq_div_mul]
      exact bitLenCore_div_lt hqdiv_pos.ne' h2.2.1
    · exact ⟨by unfold pGroupRank; simp only [↓reduceIte]; exact hr_pos, fun h => absurd rfl h⟩
    · exact ⟨by unfold pGroupRank; simp only [↓reduceIte]; exact hr_pos, fun h => absurd rfl h⟩
  · exact ⟨by unfold pGroupRank; simp only [hres0, ↓reduceIte]; exact hr_pos,
      fun h => absurd hres0 h⟩

private theorem decomposePGroupStep_preserves {a : ℕ}
    (env : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))
    (ha : a < elemOfHBase env.1.1.1 env.1.1.2 ∨ outGBase env.1.1.1 env.1.1.2 ≤ a)
    (hq : env.2.1 ≤ env.1.1.2)
    (st : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) (u : Memory.State) :
    ((Memory.spec 0).clientState u (decomposePGroupStep (env, st))).mem a = u.mem a := by
  rcases env with ⟨⟨⟨base, n⟩, ⟨z, p⟩⟩, ⟨q, e⟩⟩
  rcases st with ⟨⟨ok, ⟨hSize, t⟩⟩, ⟨⟨numCosets, zeroCoset⟩, cont⟩⟩
  rcases decomposePGroupStep_cases base n z p q e ok hSize t numCosets zeroCoset cont u with
    ⟨_, _, _, _, hst, _, _⟩ | ⟨hst, _, _⟩
  · rw [hst]; exact preservesAt_extendHAndCosetsProg ha hq u
  · rw [hst]

/-- Decompose a Sylow `p`-subgroup `P` of order `q = p^e` already loaded in `inP`/`elemOfP`/`idxInP`
into cyclic direct summands, appending `(g_j, d_j)` to `outG`/`outD` starting at index `kOut`.
Returns `(ok, kOut')`. -/
@[expose] def decomposePGroupProg (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) :
    Memory.Prog (ℕ × ℕ) := do
  let base := d.1.1.1; let n := d.1.1.2; let z := d.1.2.1; let p := d.1.2.2
  let q := d.2.1.1; let e := d.2.1.2; let kOut := d.2.2
  if 2 ≤ p ∧ 1 ≤ q ∧ q ≤ n ∧ 1 ≤ e ∧ e ≤ n ∧ z < n ∧ kOut ≤ n then
    let zIdx ← Memory.read (idxInPBase base n + z)
    if zIdx < q then
      Memory.write (elemOfHBase base n + 0) z
      Memory.write (hRankBase base n + zIdx) 0
      let _ ← iterate initCosetsStep (base, n) q 0
      let st ← boundedWhile (fun _ st => st.2.2 ≠ 0) decomposePGroupStep
        (((base, n), (z, p)), (q, e)) (Nat.log 2 q + 1) ((1, (1, 0)), ((q, zIdx), 1))
      let ok := st.1.1; let hSize := st.1.2.1; let t := st.1.2.2
      if ok = 1 ∧ hSize = q ∧ t ≤ q ∧ kOut + t ≤ n then
        copyRange ((localGBase base n, outGBase base n + kOut), t)
        copyRange ((localDBase base n, outDBase base n + kOut), t)
        pure (1, kOut + t)
      else pure (0, kOut)
    else pure (0, kOut)
  else pure (0, kOut)

theorem decomposePGroupProg_realizes :
    Realizes .exact decomposePGroupProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        Fits w (d.1.1.1 + abelianScratch d.1.1.2) ∧
        2 + d.1.1.2 * d.1.1.2 ≤ d.1.1.1)
      (fun _ _ => 0) := by
  unfold decomposePGroupProg
  realize [initCosetsStep_realizes, decomposePGroupStep_realizes, copyRange_realizes]
  all_goals
    rcases d with ⟨⟨⟨base, n⟩, ⟨z, p⟩⟩, ⟨⟨q, e⟩, kOut⟩⟩
    dsimp only at *
    try (first
      | omega
      | (apply h.1.of_le; grind))
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (i : ℕ) _ => i + rem = q) ?_
      (n := q) (a := 0) (s := _) (Nat.zero_add _)
    intro rem i u hsum
    dsimp only at hsum ⊢
    refine ⟨⟨h.1, by omega⟩, ?_⟩
    unfold initCosetsStep
    rw [clientResult_bind_read, clientResult_bind_write, clientResult_bind_write,
      clientResult_pure]
    omega
  · intro _
    refine whileSafe_of_rank (fun _ st => st.2.2 ≠ 0) decomposePGroupStep _ w
      (((base, n), (z, p)), (q, e))
      (fun (st : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) _ =>
        st.2.2 ≠ 0 → 1 ≤ st.1.2.1 ∧ st.1.2.1 ≤ q)
      (fun st _ => pGroupRank q st)
      (fun st _ ha h0 => by
        unfold pGroupRank at h0
        by_cases hc : st.2.2 = 0
        · exact not_not.mpr hc
        · have ⟨h1, h2⟩ := ha hc
          have hpos : 0 < q / st.1.2.1 := Nat.div_pos h2 h1
          simp only [hc, ↓reduceIte] at h0
          have := bitLenCore_pos hpos.ne'; omega)
      ?_
      (m := Nat.log 2 q + 1) (a := ((1, (1, 0)), ((q, _), 1))) (s := _)
      (fun _ => by dsimp only; exact ⟨le_rfl, by omega⟩)
      (by unfold pGroupRank; simp only [Nat.one_ne_zero, ↓reduceIte, Nat.div_one]
          exact bitLenCore_le_log_succ q)
    intro st u ha hcont
    have ⟨h1, h2⟩ := ha hcont
    have hr := decomposePGroupStep_rank_lt (((base, n), (z, p)), (q, e)) st u hcont h1 h2
    exact ⟨⟨h.1, h.2, by omega, by omega, by omega⟩, hr.2, hr.1⟩

theorem preservesAt_decomposePGroupProg {a : ℕ}
    {d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)}
    (ha : a < d.1.1.1 ∨ strideBase d.1.1.1 d.1.1.2 ≤ a ∨
      (outGBase d.1.1.1 d.1.1.2 ≤ a ∧ a < outGBase d.1.1.1 d.1.1.2 + d.2.2) ∨
      (outDBase d.1.1.1 d.1.1.2 ≤ a ∧ a < outDBase d.1.1.1 d.1.1.2 + d.2.2)) :
    PreservesAt a (decomposePGroupProg d) := by
  rcases d with ⟨⟨⟨base, n⟩, ⟨z, p⟩⟩, ⟨⟨q, e⟩, kOut⟩⟩
  intro s
  unfold decomposePGroupProg; dsimp only
  by_cases hc : 2 ≤ p ∧ 1 ≤ q ∧ q ≤ n ∧ 1 ≤ e ∧ e ≤ n ∧ z < n ∧ kOut ≤ n
  · rw [ite_eq_left hc, clientState_bind_read]
    set zIdx := s.mem (idxInPBase base n + z)
    by_cases hz : zIdx < q
    · rw [ite_eq_left hz, clientState_bind_write, clientState_bind_write, clientState_bind]
      set s1 : Memory.State :=
        ⟨Function.update (Function.update s.mem (elemOfHBase base n + 0) z)
          (hRankBase base n + zIdx) 0, s.frontier⟩
      have hs1 : s1.mem a = s.mem a := by
        dsimp only [s1]
        rw [Function.update_of_ne (by grind),
          Function.update_of_ne (by grind)]
      have hinit : ((Memory.spec 0).clientState s1
          (iterate initCosetsStep (base, n) q 0)).mem a = s1.mem a := by
        refine (iterate_invariant_of initCosetsStep (base, n)
          (fun rem (i : ℕ) t => i + rem = q ∧ t.mem a = s1.mem a)
          (fun rem i t ⟨hsum, hm⟩ => by
            refine ⟨?_, ?_⟩
            · unfold initCosetsStep
              rw [clientResult_bind_read, clientResult_bind_write, clientResult_bind_write,
                clientResult_pure]; omega
            · exact (initCosetsStep_preserves base n
                (by grind) i (by omega) t).trans hm)
          ⟨Nat.zero_add _, rfl⟩).2
      set s2 := (Memory.spec 0).clientState s1 (iterate initCosetsStep (base, n) q 0)
      rw [clientState_bind]
      have hwhile : ((Memory.spec 0).clientState s2
          (boundedWhile (fun _ st => st.2.2 ≠ 0) decomposePGroupStep
            (((base, n), (z, p)), (q, e)) (Nat.log 2 q + 1)
            ((1, (1, 0)), ((q, zIdx), 1)))).mem a = s2.mem a :=
        preservesAt_boundedWhile (fun _ st => st.2.2 ≠ 0)
          (fun st' _ t' => decomposePGroupStep_preserves _
            (by grind) hc.2.2.1 st' t')
          (Nat.log 2 q + 1) ((1, (1, 0)), ((q, zIdx), 1)) s2
      set st := (Memory.spec 0).clientResult s2
        (boundedWhile (fun _ st => st.2.2 ≠ 0) decomposePGroupStep
          (((base, n), (z, p)), (q, e)) (Nat.log 2 q + 1) ((1, (1, 0)), ((q, zIdx), 1)))
      set s3 := (Memory.spec 0).clientState s2
        (boundedWhile (fun _ st => st.2.2 ≠ 0) decomposePGroupStep
          (((base, n), (z, p)), (q, e)) (Nat.log 2 q + 1) ((1, (1, 0)), ((q, zIdx), 1)))
      by_cases hok : st.1.1 = 1 ∧ st.1.2.1 = q ∧ st.1.2.2 ≤ q ∧ kOut + st.1.2.2 ≤ n
      · rw [ite_eq_left hok, clientState_bind, clientState_bind, clientState_pure]
        have hc1 : ((Memory.spec 0).clientState s3
            (copyRange ((localGBase base n, outGBase base n + kOut), st.1.2.2))).mem a =
            s3.mem a :=
          (copyRange_spec (by grind) s3).2.1 a
            (by grind)
        set s4 := (Memory.spec 0).clientState s3
          (copyRange ((localGBase base n, outGBase base n + kOut), st.1.2.2))
        have hc2 : ((Memory.spec 0).clientState s4
            (copyRange ((localDBase base n, outDBase base n + kOut), st.1.2.2))).mem a =
            s4.mem a :=
          (copyRange_spec (by grind) s4).2.1 a
            (by grind)
        exact hc2.trans (hc1.trans (hwhile.trans (hinit.trans hs1)))
      · rw [ite_eq_right hok, clientState_pure]; exact hwhile.trans (hinit.trans hs1)
    · rw [ite_eq_right hz]; rfl
  · rw [ite_eq_right hc]; rfl

private theorem decomposePGroupStep_cost_le
    {base n z p q e : ℕ} (hp : 2 ≤ p) (hq1 : 1 ≤ q)
    (he : e * (Nat.log 2 p + 1) ≤ 2 * (Nat.log 2 q + 1))
    (st : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) (u : Memory.State)
    (ht : st.1.2.2 ≤ Nat.log 2 q) :
    memoryCost (decomposePGroupStep ((((base, n), (z, p)), (q, e)), st)) u ≤
      60 * q * (Nat.log 2 q + 1) := by
  rcases st with ⟨⟨ok, ⟨hSize, t⟩⟩, ⟨⟨numCosets, zeroCoset⟩, cont⟩⟩
  dsimp only at ht
  set B := q * (Nat.log 2 q + 1)
  have hB1 : 1 ≤ B := Nat.mul_pos hq1 (Nat.succ_pos _)
  have hB_eq : 60 * q * (Nat.log 2 q + 1) = 60 * B := by dsimp only [B]; ring
  rw [hB_eq]
  have hlogq_le_q : Nat.log 2 q + 1 ≤ 2 * q := by
    have h1 : Nat.log 2 q < 2 ^ Nat.log 2 q := Nat.lt_two_pow_self
    have h2 : 2 ^ Nat.log 2 q ≤ q := Nat.pow_log_le_self 2 (by omega)
    omega
  have he_le_log : e ≤ 2 * (Nat.log 2 q + 1) := by
    have : 1 ≤ Nat.log 2 p := Nat.log_pos (by decide) hp
    nlinarith
  have hmax_bound : numCosets ≤ q →
      memoryCost (findMaxOrderCosetProg (((base, n), (z, p)), ((q, e), (numCosets, zeroCoset)))) u ≤
        18 * B := fun hnc => by
    have hmax := memoryCost_findMaxOrderCosetProg_le
      (((base, n), (z, p)), ((q, e), (numCosets, zeroCoset))) u
    dsimp only at hmax
    have hinner : e * (3 * (Nat.log 2 p + 1) + 5) + 1 ≤ 18 * (Nat.log 2 q + 1) := by
      have : e * (3 * (Nat.log 2 p + 1) + 5) = 3 * (e * (Nat.log 2 p + 1)) + 5 * e := by ring
      omega
    have hm := Nat.mul_le_mul hnc hinner
    have : q * (18 * (Nat.log 2 q + 1)) = 18 * B := by dsimp only [B]; ring
    omega
  have hlift_bound : ∀ bo rx, bo ≤ q →
      memoryCost (liftGeneratorProg (((base, n), (z, q)), ((hSize, t), (bo, rx)))) u ≤
        14 * B + 5 := fun bo rx hbo => by
    have hlift := memoryCost_liftGeneratorProg_le
      (((base, n), (z, q)), ((hSize, t), (bo, rx))) u hbo
    dsimp only at hlift
    have h1' : t + 1 ≤ 2 * q := by omega
    have h2' : 3 * (Nat.log 2 q + 1) + 4 ≤ 7 * (Nat.log 2 q + 1) := by omega
    have h3' := Nat.mul_le_mul h1' h2'
    have : 2 * q * (7 * (Nat.log 2 q + 1)) = 14 * B := by dsimp only [B]; ring
    omega
  rcases decomposePGroupStep_cases base n z p q e ok hSize t numCosets zeroCoset cont u with
    ⟨h1, h2, _, _, _, _, hcost⟩ | ⟨_, _, hcost⟩
  · set resMax := (Memory.spec 0).clientResult u
      (findMaxOrderCosetProg (((base, n), (z, p)), ((q, e), (numCosets, zeroCoset))))
    set repX := u.mem (repBase base n + resMax.1.2)
    set resLift := (Memory.spec 0).clientResult u
      (liftGeneratorProg (((base, n), (z, q)), ((hSize, t), (resMax.2.2, repX))))
    have hm := hmax_bound h1.2.2.2.2.1
    have hl := hlift_bound resMax.2.2 repX (le_trans h2.2.2.1 (Nat.div_le_self _ _))
    have hext := memoryCost_extendHAndCosetsProg_le
      (((base, n), (z, q)), ((hSize, t), (resMax.2.2, resLift.2))) u
    dsimp only at hext
    have hq_le_B : q ≤ B := Nat.le_mul_of_pos_right q (Nat.succ_pos _)
    omega
  · split_ifs at hcost with h1 h2 h3
    · have hm := hmax_bound h1.2.2.2.2.1
      have hl := hlift_bound
        ((Memory.spec 0).clientResult u
          (findMaxOrderCosetProg (((base, n), (z, p)), ((q, e), (numCosets, zeroCoset))))).2.2
        (u.mem (repBase base n + ((Memory.spec 0).clientResult u
          (findMaxOrderCosetProg (((base, n), (z, p)), ((q, e), (numCosets, zeroCoset))))).1.2))
        (le_trans h2.2.2.1 (Nat.div_le_self _ _))
      omega
    · have hm := hmax_bound h1.2.2.2.2.1; omega
    · have hm := hmax_bound h1.2.2.2.2.1; omega
    · omega

private theorem decomposePGroupStep_pow_t
    (env : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))
    (st : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) (u : Memory.State)
    (h2t : 2 ^ st.1.2.2 ≤ st.1.2.1)
    (hcont' : ((Memory.spec 0).clientResult u (decomposePGroupStep (env, st))).2.2 ≠ 0) :
    2 ^ ((Memory.spec 0).clientResult u (decomposePGroupStep (env, st))).1.2.2 ≤
      ((Memory.spec 0).clientResult u (decomposePGroupStep (env, st))).1.2.1 := by
  rcases env with ⟨⟨⟨base, n⟩, ⟨z, p⟩⟩, ⟨q, e⟩⟩
  rcases st with ⟨⟨ok, ⟨hSize, t⟩⟩, ⟨⟨numCosets, zeroCoset⟩, cont⟩⟩
  dsimp only at h2t hcont' ⊢
  rcases decomposePGroupStep_cases base n z p q e ok hSize t numCosets zeroCoset cont u with
    ⟨_, h2, _, _, _, hres, _⟩ | ⟨_, hres0, _⟩
  · rw [hres] at hcont' ⊢
    split_ifs at hcont' ⊢ with h5 h6
    · dsimp only; rw [pow_succ, h5.2.1]; nlinarith
    · exact absurd rfl hcont'
    · exact absurd rfl hcont'
  · exact absurd hres0 hcont'

theorem memoryCost_decomposePGroupProg_le
    (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) (s : Memory.State)
    (he : d.2.1.2 * (Nat.log 2 d.1.2.2 + 1) ≤ 2 * (Nat.log 2 d.2.1.1 + 1)) :
    memoryCost (decomposePGroupProg d) s ≤
      60 * d.2.1.1 * (Nat.log 2 d.2.1.1 + 1) ^ 2 + 12 * d.2.1.1 + 3 := by
  rcases d with ⟨⟨⟨base, n⟩, ⟨z, p⟩⟩, ⟨⟨q, e⟩, kOut⟩⟩
  dsimp only at he
  unfold decomposePGroupProg; dsimp only
  by_cases hc : 2 ≤ p ∧ 1 ≤ q ∧ q ≤ n ∧ 1 ≤ e ∧ e ≤ n ∧ z < n ∧ kOut ≤ n
  · rw [ite_eq_left hc]
    refine memoryCost_read_bind_le (k := 60 * q * (Nat.log 2 q + 1) ^ 2 + 12 * q + 2) fun zIdx _ =>
      memoryCost_ite_le (k := 60 * q * (Nat.log 2 q + 1) ^ 2 + 12 * q + 2) ?_
        (by simp [memoryCost_pure])
    refine memoryCost_write_bind_le (k := 60 * q * (Nat.log 2 q + 1) ^ 2 + 12 * q + 1) fun _ _ =>
      memoryCost_write_bind_le (k := 60 * q * (Nat.log 2 q + 1) ^ 2 + 12 * q) fun _ s1 => ?_
    rw [memoryCost_bind']
    have hinit : memoryCost (iterate initCosetsStep (base, n) q 0) s1 ≤ 3 * q := by
      have hstep : ∀ i u, memoryCost (initCosetsStep ((base, n), i)) u ≤ 3 := fun i u => by
        unfold initCosetsStep
        exact memoryCost_read_bind_le (k := 2) fun _ _ =>
          memoryCost_write_bind_le (k := 1) fun _ _ =>
            memoryCost_write_bind_le (k := 0) fun _ _ => Nat.zero_le _
      exact le_trans (memoryCost_iterate_le_of initCosetsStep 3 (base, n) hstep q 0 s1) (by omega)
    set s2 := (Memory.spec 0).clientState s1 (iterate initCosetsStep (base, n) q 0)
    rw [memoryCost_bind']
    have hwhile := boundedWhile_spec_and_cost (fun _ st => st.2.2 ≠ 0) decomposePGroupStep
      (((base, n), (z, p)), (q, e))
      (fun (st : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) _ =>
        st.2.2 ≠ 0 → 1 ≤ st.1.2.1 ∧ st.1.2.1 ≤ q ∧ 2 ^ st.1.2.2 ≤ st.1.2.1)
      (fun st _ => pGroupRank q st) (60 * q * (Nat.log 2 q + 1))
      (fun st _ ha h0 => by
        unfold pGroupRank at h0
        by_cases hc0 : st.2.2 = 0
        · exact not_not.mpr hc0
        · have ⟨h1, h2, _⟩ := ha hc0
          have hpos : 0 < q / st.1.2.1 := Nat.div_pos h2 h1
          simp only [hc0, ↓reduceIte] at h0
          have := bitLenCore_pos hpos.ne'; omega)
      (fun st u ha hcont => by
        have ⟨h1, h2, h2t⟩ := ha hcont
        have ht_le : st.1.2.2 ≤ Nat.log 2 q :=
          Nat.le_log_of_pow_le (by decide) (le_trans h2t h2)
        have hcost := decomposePGroupStep_cost_le (base := base) (n := n) (z := z)
          hc.1 hc.2.1 he st u ht_le
        have hr := decomposePGroupStep_rank_lt (((base, n), (z, p)), (q, e)) st u hcont h1 h2
        exact ⟨hcost, fun hcont' =>
          ⟨(hr.2 hcont').1, (hr.2 hcont').2,
            decomposePGroupStep_pow_t (((base, n), (z, p)), (q, e)) st u h2t hcont'⟩, hr.1⟩)
      (Nat.log 2 q + 1) ((1, (1, 0)), ((q, zIdx), 1)) s2
      (fun _ => ⟨le_rfl, hc.2.1, by simp⟩)
      (by unfold pGroupRank; simp only [Nat.one_ne_zero, ↓reduceIte, Nat.div_one]
          exact bitLenCore_le_log_succ q)
    have hrank_le : pGroupRank q ((1, (1, 0)), ((q, zIdx), 1)) ≤
        Nat.log 2 q + 1 := by
      unfold pGroupRank; simp only [Nat.one_ne_zero, ↓reduceIte, Nat.div_one]
      exact bitLenCore_le_log_succ q
    have hw_le : memoryCost (boundedWhile (fun _ st => st.2.2 ≠ 0) decomposePGroupStep
        (((base, n), (z, p)), (q, e)) (Nat.log 2 q + 1)
        ((1, (1, 0)), ((q, zIdx), 1))) s2 ≤
        60 * q * (Nat.log 2 q + 1) ^ 2 := by
      calc _ ≤ (60 * q * (Nat.log 2 q + 1)) *
              pGroupRank q ((1, (1, 0)), ((q, zIdx), 1)) := hwhile.1
        _ ≤ (60 * q * (Nat.log 2 q + 1)) * (Nat.log 2 q + 1) :=
            Nat.mul_le_mul_left _ hrank_le
        _ = 60 * q * (Nat.log 2 q + 1) ^ 2 := by ring
    refine le_trans (Nat.add_le_add hinit (Nat.add_le_add hw_le (?_ : _ ≤ 9 * q))) (by omega)
    set st := (Memory.spec 0).clientResult s2 (boundedWhile (fun _ st => st.2.2 ≠ 0)
      decomposePGroupStep (((base, n), (z, p)), (q, e)) (Nat.log 2 q + 1)
      ((1, (1, 0)), ((q, zIdx), 1)))
    set s3 := (Memory.spec 0).clientState s2 (boundedWhile (fun _ st => st.2.2 ≠ 0)
      decomposePGroupStep (((base, n), (z, p)), (q, e)) (Nat.log 2 q + 1)
      ((1, (1, 0)), ((q, zIdx), 1)))
    by_cases hok : st.1.1 = 1 ∧ st.1.2.1 = q ∧ st.1.2.2 ≤ q ∧ kOut + st.1.2.2 ≤ n
    · rw [ite_eq_left hok, memoryCost_bind', memoryCost_bind', memoryCost_pure, Nat.add_zero]
      have hc1 := memoryCost_copyRange_le ((localGBase base n, outGBase base n + kOut), st.1.2.2) s3
      have hc2 := memoryCost_copyRange_le ((localDBase base n, outDBase base n + kOut), st.1.2.2)
        ((Memory.spec 0).clientState s3
          (copyRange ((localGBase base n, outGBase base n + kOut), st.1.2.2)))
      dsimp only at hc1 hc2; omega
    · rw [ite_eq_right hok, memoryCost_pure]; exact Nat.zero_le _
  · rw [ite_eq_right hc, memoryCost_pure]; exact Nat.zero_le _

theorem validHistory_decomposePGroupProg {w : ℕ}
    {d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)} {s : Memory.State}
    (hs : AbelianMemReady w d.1.1.1 d.1.1.2 s)
    (hw : Fits w (d.1.1.1 + abelianScratch d.1.1.2)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (decomposePGroupProg d)) := by
  rcases d with ⟨⟨⟨base, n⟩, ⟨z, p⟩⟩, ⟨⟨q, e⟩, kOut⟩⟩
  dsimp only at hs hw
  unfold decomposePGroupProg; dsimp only
  refine validHistory_ite (fun hc => ?_) (fun _ => validHistory_pure _ _ _)
  have hfr := hs.2.2
  refine validHistory_read_bind (by grind) ?_
  refine validHistory_ite (fun hz => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_write_bind (by grind) (hw.of_le (by grind)) ?_
  have hs1 := abelianMemReady_write hs (elemOfHBase base n + 0) z (hw.of_le (by grind))
  refine validHistory_write_bind (by grind) (fits_zero w) ?_
  have hs2 := abelianMemReady_write hs1 (hRankBase base n + s.mem (idxInPBase base n + z)) 0
    (fits_zero w)
  refine validHistory_bind_abelianReady hs2 ?_ fun _ s3 hs3 => ?_
  · refine validHistory_iterate_nat (Inv := AbelianMemReady w base n) q 0
      (fun i hi u hu => ⟨?_, ?_⟩) hs2
    · have hfru := hu.2.2; unfold initCosetsStep
      refine validHistory_read_bind (by grind) (validHistory_write_bind (by grind)
        (hw.of_le (by grind)) (validHistory_write_bind (by grind)
          (hu.1.mem_fits (elemOfPBase base n + i)) (validHistory_pure _ _ _)))
    · exact (initCosetsStep_run base n i u).1
  · refine validHistory_bind_abelianReady hs3 ?_ fun _ s4 hs4 => ?_
    · refine validHistory_boundedWhile_inv (Inv := AbelianMemReady w base n) _ _ _
        (fun ⟨⟨ok, ⟨hSize, t⟩⟩, ⟨⟨numCosets, zeroCoset⟩, cont⟩⟩ u hu _ => ?_) _ _ hs3
      have hfru := hu.2.2; unfold decomposePGroupStep; dsimp only
      refine validHistory_read_bind (by grind) (validHistory_ite (fun h1 => ?_)
        (fun _ => validHistory_ite (fun _ => validHistory_pure _ _ _)
          (fun _ => validHistory_pure _ _ _)))
      refine validHistory_bind_step (validHistory_findMaxOrderCosetProg hu hc.2.2.1
        (by dsimp only; omega)) ?_
      rw [clientState_findMaxOrderCosetProg]
      refine validHistory_ite (fun h2 => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_read_bind (by grind) (validHistory_ite (fun _ => ?_)
        (fun _ => validHistory_pure _ _ _))
      refine validHistory_bind_step (validHistory_liftGeneratorProg hu hc.2.2.1
        (by dsimp only; omega) (by dsimp only; omega)) ?_
      rw [clientState_liftGeneratorProg]
      refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_bind_step (validHistory_extendHAndCosetsProg hu hw hc.2.2.1) ?_
      exact validHistory_ite (fun _ => validHistory_ite (fun _ => validHistory_pure _ _ _)
        (fun _ => validHistory_pure _ _ _)) (fun _ => validHistory_pure _ _ _)
    · refine validHistory_ite (fun hok => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_bind_abelianReady hs4 (validHistory_copyRange hs4 (fun _ ht' => ht'.1)
        (fun t' ht' => by have := ht'.2.2; grind)) fun _ s5 hs5 => ?_
      exact validHistory_bind_step (validHistory_copyRange hs5 (fun _ ht' => ht'.1)
        (fun t' ht' => by have := ht'.2.2; grind)) (validHistory_pure _ _ _)

/-! ### 8. Full Cyclic Decomposition (`cyclicDecompCore` & `cyclicDecompProg`) -/

/-- Single trial-division step of `cyclicDecompCore`: extracts and decomposes the Sylow
`p`-subgroup whenever `p ∣ rem`. -/
@[expose] def factorStep :
    (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ))) →
      Memory.Prog ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ))
  | ((((base, n), z), ((ok, kOut), ((rem, p), _cont)))) => do
    let _ ← Memory.read 0
    if ok = 1 ∧ 2 ≤ p ∧ p ≤ rem / p ∧ rem ≤ n ∧ kOut ≤ n then
      if rem % p = 0 then
        let resDiv ← divPrimePowerProg (rem, p)
        let q := resDiv.1; let e := resDiv.2.1; let rem' := resDiv.2.2
        if 2 ≤ q ∧ q ≤ n ∧ 1 ≤ e ∧ e ≤ n ∧ 1 ≤ rem' ∧ rem' < rem then
          let m := n / q
          let okS ← extractSylowProg (((base, n), (z, q)), m)
          if okS = 1 then
            let resP ← decomposePGroupProg (((base, n), (z, p)), ((q, e), kOut))
            if resP.1 = 1 ∧ resP.2 ≤ n then
              let p' := p + 1
              if p' ≤ rem' / p' then pure ((1, resP.2), ((rem', p'), 1))
              else pure ((1, resP.2), ((rem', p'), 0))
            else pure ((0, kOut), ((rem, p), 0))
          else pure ((0, kOut), ((rem, p), 0))
        else pure ((0, kOut), ((rem, p), 0))
      else
        let p' := p + 1
        if p' ≤ rem / p' then pure ((1, kOut), ((rem, p'), 1))
        else pure ((1, kOut), ((rem, p'), 0))
    else pure ((ok, kOut), ((rem, p), 0))

private theorem factorStep_realizes :
    Realizes .exact factorStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ))))
      (WordEncoding.encode (α := (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)))
      (fun w d _ =>
        Fits w (d.1.1.1 + abelianScratch d.1.1.2) ∧
        2 + d.1.1.2 * d.1.1.2 ≤ d.1.1.1)
      (fun _ _ => 0) := by
  unfold factorStep
  realize [divPrimePowerProg_realizes, extractSylowProg_realizes, decomposePGroupProg_realizes]
  all_goals
    rcases d with ⟨⟨⟨base, n⟩, z⟩, ⟨⟨ok, kOut⟩, ⟨⟨rem, p⟩, cont⟩⟩⟩
    dsimp only at *
    first
      | omega
      | exact h.1
      | (apply h.1.of_le; grind)
      | (have hp_le : p ≤ rem := le_trans (show p ≤ rem / p by omega) (Nat.div_le_self rem p)
         apply h.1.of_le; grind)

private def factorRank (n : ℕ) (st : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) : ℕ :=
  if st.2.2 = 0 then 0 else n + 1 - st.2.1.2

private theorem factorStep_rank_lt (base n z : ℕ)
    (st : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) (u : Memory.State)
    (hcont : st.2.2 ≠ 0) (hp : st.2.1.2 ≤ n) :
    factorRank n ((Memory.spec 0).clientResult u (factorStep (((base, n), z), st))) <
      factorRank n st ∧
    (let r := (Memory.spec 0).clientResult u (factorStep (((base, n), z), st))
     r.2.2 ≠ 0 → r.2.1.2 ≤ n) := by
  rcases st with ⟨⟨ok, kOut⟩, ⟨⟨rem, p⟩, cont⟩⟩
  dsimp only at hcont hp ⊢
  have hr_pos : 0 < factorRank n ((ok, kOut), ((rem, p), cont)) := by
    unfold factorRank; simp only [hcont, ↓reduceIte]; omega
  have hstop : ∀ a b c d, factorRank n ((a, b), ((c, d), 0)) <
      factorRank n ((ok, kOut), ((rem, p), cont)) ∧
      ((0 : ℕ) ≠ 0 → d ≤ n) := fun _ _ _ _ =>
    ⟨by unfold factorRank; simp only [↓reduceIte]; exact hr_pos, fun h => absurd rfl h⟩
  unfold factorStep; rw [clientResult_bind_read]
  by_cases h1 : ok = 1 ∧ 2 ≤ p ∧ p ≤ rem / p ∧ rem ≤ n ∧ kOut ≤ n
  · rw [ite_eq_left h1]
    by_cases h2 : rem % p = 0
    · rw [ite_eq_left h2, clientResult_bind, clientState_divPrimePowerProg]
      set resDiv := (Memory.spec 0).clientResult u (divPrimePowerProg (rem, p)); dsimp only
      by_cases h3 : 2 ≤ resDiv.1 ∧ resDiv.1 ≤ n ∧ 1 ≤ resDiv.2.1 ∧ resDiv.2.1 ≤ n ∧
          1 ≤ resDiv.2.2 ∧ resDiv.2.2 < rem
      · rw [ite_eq_left h3, clientResult_bind]
        by_cases h4 : (Memory.spec 0).clientResult u
            (extractSylowProg (((base, n), (z, resDiv.1)), n / resDiv.1)) = 1
        · rw [ite_eq_left h4, clientResult_bind]
          set rP := (Memory.spec 0).clientResult
            ((Memory.spec 0).clientState u
              (extractSylowProg (((base, n), (z, resDiv.1)), n / resDiv.1)))
            (decomposePGroupProg (((base, n), (z, p)), ((resDiv.1, resDiv.2.1), kOut)))
          by_cases h5 : rP.1 = 1 ∧ rP.2 ≤ n
          · rw [ite_eq_left h5]
            by_cases h6 : p + 1 ≤ resDiv.2.2 / (p + 1)
            · rw [ite_eq_left h6, clientResult_pure]
              exact ⟨by unfold factorRank; simp only [Nat.one_ne_zero, ↓reduceIte, hcont]; omega,
                fun _ => le_trans h6 (le_trans (Nat.div_le_self _ _) (by omega))⟩
            · rw [ite_eq_right h6, clientResult_pure]; exact hstop _ _ _ _
          · rw [ite_eq_right h5, clientResult_pure]; exact hstop _ _ _ _
        · rw [ite_eq_right h4, clientResult_pure]; exact hstop _ _ _ _
      · rw [ite_eq_right h3, clientResult_pure]; exact hstop _ _ _ _
    · rw [ite_eq_right h2]
      by_cases h6 : p + 1 ≤ rem / (p + 1)
      · rw [ite_eq_left h6, clientResult_pure]
        exact ⟨by unfold factorRank; simp only [Nat.one_ne_zero, ↓reduceIte, hcont]; omega,
          fun _ => le_trans h6 (le_trans (Nat.div_le_self _ _) h1.2.2.2.1)⟩
      · rw [ite_eq_right h6, clientResult_pure]; exact hstop _ _ _ _
  · rw [ite_eq_right h1, clientResult_pure]; exact hstop _ _ _ _

private theorem factorStep_preserves {a : ℕ} (base n z : ℕ)
    (ha : a < base ∨ strideBase base n ≤ a)
    (st : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) (u : Memory.State) :
    ((Memory.spec 0).clientState u (factorStep (((base, n), z), st))).mem a = u.mem a := by
  rcases st with ⟨⟨ok, kOut⟩, ⟨⟨rem, p⟩, cont⟩⟩
  unfold factorStep; rw [clientState_bind_read]
  by_cases h1 : ok = 1 ∧ 2 ≤ p ∧ p ≤ rem / p ∧ rem ≤ n ∧ kOut ≤ n
  · rw [ite_eq_left h1]
    by_cases h2 : rem % p = 0
    · rw [ite_eq_left h2, clientState_bind, clientState_divPrimePowerProg]
      set resDiv := (Memory.spec 0).clientResult u (divPrimePowerProg (rem, p)); dsimp only
      by_cases h3 : 2 ≤ resDiv.1 ∧ resDiv.1 ≤ n ∧ 1 ≤ resDiv.2.1 ∧ resDiv.2.1 ≤ n ∧
          1 ≤ resDiv.2.2 ∧ resDiv.2.2 < rem
      · rw [ite_eq_left h3, clientState_bind]
        have hs1 := preservesAt_extractSylowProg (a := a)
          (d := (((base, n), (z, resDiv.1)), n / resDiv.1)) h3.2.1 (by grind) u
        by_cases h4 : (Memory.spec 0).clientResult u
            (extractSylowProg (((base, n), (z, resDiv.1)), n / resDiv.1)) = 1
        · rw [ite_eq_left h4, clientState_bind]
          have hs2 := preservesAt_decomposePGroupProg (a := a)
            (d := (((base, n), (z, p)), ((resDiv.1, resDiv.2.1), kOut)))
            (ha.elim Or.inl (Or.inr ∘ Or.inl))
            ((Memory.spec 0).clientState u
              (extractSylowProg (((base, n), (z, resDiv.1)), n / resDiv.1)))
          split_ifs <;> exact hs2.trans hs1
        · rw [ite_eq_right h4, clientState_pure]; exact hs1
      · rw [ite_eq_right h3]; rfl
    · rw [ite_eq_right h2]; dsimp only; split_ifs <;> rfl
  · rw [ite_eq_right h1]; rfl

/-- Core cyclic-decomposition routine (Lemma 3.4) running in allocated scratch memory at `base`.
Writes `outG[0..k-1]`, `outD[0..k-1]`, `meta[0] := k`, `meta[1] := z`, and returns `(ok, (k, z))`.
Runs unconditionally in `O((n + 1) (log n + 1)²)` time on every input table. -/
@[expose] def cyclicDecompCore (d : ℕ × ℕ) : Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let base := d.1; let n := d.2
  if n = 0 then pure (0, (0, 0))
  else if n = 1 then
    let v ← Memory.read (addAddr 1 0 0)
    if v = 0 then
      Memory.write (metaBase base 1 + 0) 0
      Memory.write (metaBase base 1 + 1) 0
      pure (1, (0, 0))
    else pure (0, (0, 0))
  else
    let resZ ← findZeroProg n
    if resZ.1 = 1 ∧ resZ.2 < n then
      let z := resZ.2
      let st ← boundedWhile (fun _ st => st.2.2 ≠ 0) factorStep ((base, n), z) (n + 1)
        ((1, 0), ((n, 2), 1))
      let ok := st.1.1; let kOut := st.1.2; let rem := st.2.1.1
      if ok = 1 then
        if 1 < rem ∧ rem ≤ n ∧ kOut ≤ n then
          let okS ← extractSylowProg (((base, n), (z, rem)), n / rem)
          if okS = 1 then
            let resP ← decomposePGroupProg (((base, n), (z, rem)), ((rem, 1), kOut))
            if resP.1 = 1 ∧ resP.2 ≤ n then
              Memory.write (metaBase base n + 0) resP.2
              Memory.write (metaBase base n + 1) z
              pure (1, (resP.2, z))
            else pure (0, (0, 0))
          else pure (0, (0, 0))
        else if rem = 1 ∧ kOut ≤ n then
          Memory.write (metaBase base n + 0) kOut
          Memory.write (metaBase base n + 1) z
          pure (1, (kOut, z))
        else pure (0, (0, 0))
      else pure (0, (0, 0))
    else pure (0, (0, 0))

theorem cyclicDecompCore_realizes :
    Realizes .exact cyclicDecompCore (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ => Fits w (d.1 + abelianScratch d.2) ∧ 2 + d.2 * d.2 ≤ d.1)
      (fun _ _ => 0) := by
  unfold cyclicDecompCore
  realize [findZeroProg_realizes, factorStep_realizes, extractSylowProg_realizes,
    decomposePGroupProg_realizes]
  all_goals
    rcases d with ⟨base, n⟩
    dsimp only at *
    try (first
      | omega
      | exact h.1
      | (apply h.1.of_le; grind))
  · intro _
    refine whileSafe_of_rank (fun _ st => st.2.2 ≠ 0) factorStep _ w ((base, n), _)
      (fun (st : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) _ => st.2.2 ≠ 0 → st.2.1.2 ≤ n)
      (fun st _ => factorRank n st)
      (fun st _ ha h0 => by
        unfold factorRank at h0
        by_cases hc : st.2.2 = 0
        · exact not_not.mpr hc
        · have := ha hc; simp only [hc, ↓reduceIte] at h0; omega)
      ?_
      (m := n + 1) (a := ((1, 0), ((n, 2), 1))) (s := _)
      (fun _ => by dsimp only; omega)
      (by unfold factorRank; simp only [Nat.one_ne_zero, ↓reduceIte]; omega)
    intro st u ha hcont
    have hr := factorStep_rank_lt base n ((Memory.spec 0).clientResult s (findZeroProg n)).2
      st u hcont (ha hcont)
    exact ⟨⟨h.1, h.2⟩, hr.2, hr.1⟩

theorem preservesAt_cyclicDecompCore {a : ℕ} {d : ℕ × ℕ}
    (ha : a < d.1 ∨ (strideBase d.1 d.2 ≤ a ∧ a < metaBase d.1 d.2) ∨
      metaBase d.1 d.2 + 2 ≤ a) :
    PreservesAt a (cyclicDecompCore d) := by
  rcases d with ⟨base, n⟩
  intro s
  unfold cyclicDecompCore; dsimp only
  by_cases hn0 : n = 0
  · rw [ite_eq_left hn0]; rfl
  · rw [ite_eq_right hn0]
    by_cases hn1 : n = 1
    · subst hn1; rw [ite_eq_left rfl, clientState_bind_read]
      by_cases hv : s.mem (addAddr 1 0 0) = 0
      · rw [ite_eq_left hv, clientState_bind_write, clientState_bind_write, clientState_pure]
        dsimp only
        rw [Function.update_of_ne (by grind),
          Function.update_of_ne (by grind)]
      · rw [ite_eq_right hv]; rfl
    · rw [ite_eq_right hn1, clientState_bind, clientState_findZeroProg]
      set resZ := (Memory.spec 0).clientResult s (findZeroProg n)
      by_cases hz : resZ.1 = 1 ∧ resZ.2 < n
      · rw [ite_eq_left hz, clientState_bind]
        have hw := preservesAt_boundedWhile (fun _ st => st.2.2 ≠ 0)
          (fun st' _ t' => factorStep_preserves (a := a) base n resZ.2
            (by grind) st' t')
          (n + 1) ((1, 0), ((n, 2), 1)) s
        set st := (Memory.spec 0).clientResult s
          (boundedWhile (fun _ st => st.2.2 ≠ 0) factorStep ((base, n), resZ.2) (n + 1)
            ((1, 0), ((n, 2), 1)))
        set s1 := (Memory.spec 0).clientState s
          (boundedWhile (fun _ st => st.2.2 ≠ 0) factorStep ((base, n), resZ.2) (n + 1)
            ((1, 0), ((n, 2), 1)))
        by_cases hok : st.1.1 = 1
        · rw [ite_eq_left hok]
          by_cases hrem : 1 < st.2.1.1 ∧ st.2.1.1 ≤ n ∧ st.1.2 ≤ n
          · rw [ite_eq_left hrem, clientState_bind]
            have hs1 := preservesAt_extractSylowProg (a := a)
              (d := (((base, n), (resZ.2, st.2.1.1)), n / st.2.1.1)) hrem.2.1 (by grind) s1
            by_cases hokS : (Memory.spec 0).clientResult s1
                (extractSylowProg (((base, n), (resZ.2, st.2.1.1)), n / st.2.1.1)) = 1
            · rw [ite_eq_left hokS, clientState_bind]
              set s2 := (Memory.spec 0).clientState s1
                (extractSylowProg (((base, n), (resZ.2, st.2.1.1)), n / st.2.1.1))
              have hs2 := preservesAt_decomposePGroupProg (a := a)
                (d := (((base, n), (resZ.2, st.2.1.1)), ((st.2.1.1, 1), st.1.2))) (by grind) s2
              set rP := (Memory.spec 0).clientResult s2
                (decomposePGroupProg (((base, n), (resZ.2, st.2.1.1)), ((st.2.1.1, 1), st.1.2)))
              by_cases hokP : rP.1 = 1 ∧ rP.2 ≤ n
              · rw [ite_eq_left hokP, clientState_bind_write, clientState_bind_write,
                  clientState_pure]; dsimp only
                rw [Function.update_of_ne (by grind), Function.update_of_ne (by grind)]
                exact hs2.trans (hs1.trans hw)
              · rw [ite_eq_right hokP, clientState_pure]; exact hs2.trans (hs1.trans hw)
            · rw [ite_eq_right hokS, clientState_pure]; exact hs1.trans hw
          · rw [ite_eq_right hrem]
            by_cases hrem1 : st.2.1.1 = 1 ∧ st.1.2 ≤ n
            · rw [ite_eq_left hrem1, clientState_bind_write, clientState_bind_write,
                clientState_pure]; dsimp only
              rw [Function.update_of_ne (by grind), Function.update_of_ne (by grind)]; exact hw
            · rw [ite_eq_right hrem1, clientState_pure]; exact hw
        · rw [ite_eq_right hok, clientState_pure]; exact hw
      · rw [ite_eq_right hz]; rfl

private def factorPotVal (n r : ℕ) : ℕ :=
  let L := Nat.log 2 n + 1
  10 * n * L * (Nat.log 2 r + 1) + 80 * L ^ 2 * (2 * n - 2 * (n / r))

private def factorPot (n : ℕ) (st : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) : ℕ :=
  if st.2.2 = 0 then 0 else factorPotVal n st.2.1.1

private theorem factorStep_pot_le (base n z : ℕ) (hn : 2 ≤ n)
    (st : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) (u : Memory.State)
    (hcont : st.2.2 ≠ 0) (hinv_rem : st.2.1.1 ∣ n ∧ 1 ≤ st.2.1.1 ∧ st.2.1.1 ≤ n) :
    let st' := (Memory.spec 0).clientResult u (factorStep (((base, n), z), st))
    memoryCost (factorStep (((base, n), z), st)) u + factorPot n st' ≤ 1 + factorPot n st ∧
    (st'.2.1.1 ∣ n ∧ 1 ≤ st'.2.1.1 ∧ st'.2.1.1 ≤ n) := by
  rcases st with ⟨⟨ok, kOut⟩, ⟨⟨rem, p⟩, cont⟩⟩
  rcases hinv_rem with ⟨hdvd, hrem1, hremn⟩
  dsimp only at hcont hdvd hrem1 hremn ⊢
  set L := Nat.log 2 n + 1
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hpot_rem : factorPot n ((ok, kOut), ((rem, p), cont)) = factorPotVal n rem := by
    unfold factorPot; simp [hcont]
  unfold factorStep; dsimp only
  rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_bind_read]
  by_cases h1 : ok = 1 ∧ 2 ≤ p ∧ p ≤ rem / p ∧ rem ≤ n ∧ kOut ≤ n
  · rw [ite_eq_left h1]
    by_cases h2 : rem % p = 0
    · rw [ite_eq_left h2, memoryCost_bind', clientResult_bind, clientState_divPrimePowerProg]
      have hdiv_spec := divPrimePowerProg_spec h1.2.1 hrem1 h2 u
      set resDiv := (Memory.spec 0).clientResult u (divPrimePowerProg (rem, p))
      dsimp only at hdiv_spec
      have hq_le_n : resDiv.1 ≤ n := le_trans hdiv_spec.2.2.2.1 hremn
      have he_le_n : resDiv.2.1 ≤ n := le_trans hdiv_spec.2.2.2.2.1 hremn
      have hrem'_lt : resDiv.2.2 < rem := by
        have := hdiv_spec.2.2.2.2.2.2.1; omega
      have h3 : 2 ≤ resDiv.1 ∧ resDiv.1 ≤ n ∧ 1 ≤ resDiv.2.1 ∧ resDiv.2.1 ≤ n ∧
          1 ≤ resDiv.2.2 ∧ resDiv.2.2 < rem :=
        ⟨hdiv_spec.2.2.1, hq_le_n, hdiv_spec.2.1, he_le_n, hdiv_spec.2.2.2.2.2.1, hrem'_lt⟩
      rw [ite_eq_left h3]
      have hdiv_cost := memoryCost_divPrimePowerProg_le (rem, p) u
      dsimp only at hdiv_cost
      have hlog_rem : Nat.log 2 rem + 1 ≤ L :=
        Nat.add_le_add_right (Nat.log_mono_right hremn) 1
      rw [memoryCost_bind', clientResult_bind]
      have hsy_cost := memoryCost_extractSylowProg_le
        (((base, n), (z, resDiv.1)), n / resDiv.1) u
      dsimp only at hsy_cost
      have hlog_nq : Nat.log 2 (n / resDiv.1) + 1 ≤ L :=
        Nat.add_le_add_right (Nat.log_mono_right (Nat.div_le_self _ _)) 1
      have hsy_le : n + n * (3 * (Nat.log 2 (n / resDiv.1) + 1) + 5) + 1 ≤ 9 * n * L + 1 := by
        have h35 : 3 * (Nat.log 2 (n / resDiv.1) + 1) + 5 ≤ 8 * L := by omega
        have := Nat.mul_le_mul_left n h35
        nlinarith
      set okS := (Memory.spec 0).clientResult u
        (extractSylowProg (((base, n), (z, resDiv.1)), n / resDiv.1))
      set u1 := (Memory.spec 0).clientState u
        (extractSylowProg (((base, n), (z, resDiv.1)), n / resDiv.1))
      have hlog_drop : Nat.log 2 resDiv.2.2 + 1 ≤ Nat.log 2 rem := by
        have hle : resDiv.2.2 ≤ rem / 2 := hdiv_spec.2.2.2.2.2.2.1
        have hlog2 := Nat.log_mono_right (b := 2) hle
        rw [Nat.log_div_base 2 rem] at hlog2
        have hrem2 : 2 ≤ rem := by nlinarith only [hdiv_spec.2.2.1, hdiv_spec.2.2.2.2.2.1,
          hdiv_spec.2.2.2.2.2.2.2.1]
        have hpos := Nat.log_pos (by decide) hrem2
        omega
      have hrem'_dvd : resDiv.2.2 ∣ n :=
        dvd_trans ⟨resDiv.1, by rw [Nat.mul_comm]; exact hdiv_spec.2.2.2.2.2.2.2.1.symm⟩ hdvd
      have hq_pot_drop : 2 * n - 2 * (n / resDiv.2.2) + resDiv.1 ≤ 2 * n - 2 * (n / rem) := by
        obtain ⟨d, hd⟩ := hdvd
        have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hd; omega
        have hnr : n / rem = d := by rw [hd, Nat.mul_div_cancel_left d hrem1]
        have hnr' : n / resDiv.2.2 = d * resDiv.1 := by
          have h1' : n = (d * resDiv.1) * resDiv.2.2 := by
            rw [hd, ← hdiv_spec.2.2.2.2.2.2.2.1]; ring
          rw [h1', Nat.mul_div_cancel _ hdiv_spec.2.2.2.2.2.1]
        have hle1 : d * resDiv.1 ≤ n := by rw [← hnr']; exact Nat.div_le_self _ _
        have hgap : 2 * d + resDiv.1 ≤ 2 * (d * resDiv.1) := by
          have := hdiv_spec.2.2.1; nlinarith only [hd1, this]
        rw [hnr, hnr']; omega
      have hpot_drop :
          factorPotVal n resDiv.2.2 + 10 * n * L + 80 * L ^ 2 * resDiv.1 ≤ factorPotVal n rem := by
        unfold factorPotVal
        have h1' : 10 * n * L * (Nat.log 2 resDiv.2.2 + 1) + 10 * n * L ≤
            10 * n * L * (Nat.log 2 rem + 1) := by
          have := Nat.mul_le_mul_left (10 * n * L) (Nat.add_le_add_right hlog_drop 1)
          linarith only [this]
        have h2' : 80 * L ^ 2 * (2 * n - 2 * (n / resDiv.2.2)) + 80 * L ^ 2 * resDiv.1 ≤
            80 * L ^ 2 * (2 * n - 2 * (n / rem)) := by
          have := Nat.mul_le_mul_left (80 * L ^ 2) hq_pot_drop
          linarith only [this]
        dsimp only [L] at h1' h2' ⊢; omega
      have he_mul : resDiv.2.1 * (Nat.log 2 p + 1) ≤ 2 * (Nat.log 2 resDiv.1 + 1) := by
        rw [hdiv_spec.1]
        exact le_trans (mul_log_add_one_le_two_mul_log_pow h1.2.1) (by omega)
      have hdp_cost := memoryCost_decomposePGroupProg_le
        (((base, n), (z, p)), ((resDiv.1, resDiv.2.1), kOut)) u1 he_mul
      dsimp only at hdp_cost
      have hlog_q_le : Nat.log 2 resDiv.1 + 1 ≤ L :=
        Nat.add_le_add_right (Nat.log_mono_right hq_le_n) 1
      have hdp_le : 60 * resDiv.1 * (Nat.log 2 resDiv.1 + 1) ^ 2 + 12 * resDiv.1 + 3 ≤
          75 * L ^ 2 * resDiv.1 := by
        have hsq : (Nat.log 2 resDiv.1 + 1) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hlog_q_le 2
        have h1' : 60 * resDiv.1 * (Nat.log 2 resDiv.1 + 1) ^ 2 ≤ 60 * resDiv.1 * L ^ 2 :=
          Nat.mul_le_mul_left _ hsq
        have h2' : 1 ≤ L ^ 2 := by nlinarith only [hL1]
        have hq2 := hdiv_spec.2.2.1
        nlinarith only [h1', h2', hq2]
      have hdiv_le_nL : Nat.log 2 rem + 1 + (9 * n * L + 1) ≤ 10 * n * L := by
        have h1' : L ≤ n * L := Nat.le_mul_of_pos_left L (by omega)
        nlinarith only [hlog_rem, hL1, h1', hn]
      by_cases h4 : okS = 1
      · rw [ite_eq_left h4, memoryCost_bind', clientResult_bind]
        set resP := (Memory.spec 0).clientResult u1
          (decomposePGroupProg (((base, n), (z, p)), ((resDiv.1, resDiv.2.1), kOut)))
        by_cases h5 : resP.1 = 1 ∧ resP.2 ≤ n
        · rw [ite_eq_left h5]
          by_cases h6 : p + 1 ≤ resDiv.2.2 / (p + 1)
          · rw [ite_eq_left h6, memoryCost_pure, clientResult_pure]
            refine ⟨?_, hrem'_dvd, hdiv_spec.2.2.2.2.2.1, le_of_lt (lt_of_lt_of_le hrem'_lt hremn)⟩
            rw [hpot_rem]; unfold factorPot; simp only [Nat.one_ne_zero, ↓reduceIte]
            linarith only [hdiv_cost, hsy_cost, hsy_le, hdp_cost, hdp_le, hdiv_le_nL, hpot_drop]
          · rw [ite_eq_right h6, memoryCost_pure, clientResult_pure]
            refine ⟨?_, hrem'_dvd, hdiv_spec.2.2.2.2.2.1, le_of_lt (lt_of_lt_of_le hrem'_lt hremn)⟩
            rw [hpot_rem]; unfold factorPot; simp only [↓reduceIte]
            linarith only [hdiv_cost, hsy_cost, hsy_le, hdp_cost, hdp_le, hdiv_le_nL, hpot_drop]
        · rw [ite_eq_right h5, memoryCost_pure, clientResult_pure]
          refine ⟨?_, hdvd, hrem1, hremn⟩
          rw [hpot_rem]; unfold factorPot; simp only [↓reduceIte]
          have : 10 * n * L + 80 * L ^ 2 * resDiv.1 ≤ factorPotVal n rem := by omega
          linarith only [hdiv_cost, hsy_cost, hsy_le, hdp_cost, hdp_le, hdiv_le_nL, this]
      · rw [ite_eq_right h4, memoryCost_pure, clientResult_pure]
        refine ⟨?_, hdvd, hrem1, hremn⟩
        rw [hpot_rem]; unfold factorPot; simp only [↓reduceIte]
        have : 10 * n * L ≤ factorPotVal n rem := by omega
        linarith only [hdiv_cost, hsy_cost, hsy_le, hdiv_le_nL, this]
    · rw [ite_eq_right h2]
      by_cases h6 : p + 1 ≤ rem / (p + 1)
      · rw [ite_eq_left h6, memoryCost_pure, clientResult_pure]
        refine ⟨?_, hdvd, hrem1, hremn⟩
        rw [hpot_rem]; unfold factorPot; simp only [Nat.one_ne_zero, ↓reduceIte]; omega
      · rw [ite_eq_right h6, memoryCost_pure, clientResult_pure]
        refine ⟨?_, hdvd, hrem1, hremn⟩
        rw [hpot_rem]; unfold factorPot; simp only [↓reduceIte]; omega
  · rw [ite_eq_right h1, memoryCost_pure, clientResult_pure]
    refine ⟨?_, hdvd, hrem1, hremn⟩
    rw [hpot_rem]; unfold factorPot; simp only [↓reduceIte]; omega

private theorem factorWhile_cost_le (base n z : ℕ) (hn : 2 ≤ n) (s : Memory.State) :
    memoryCost (boundedWhile (fun _ st => st.2.2 ≠ 0) factorStep ((base, n), z) (n + 1)
      ((1, 0), ((n, 2), 1))) s ≤
      200 * n * (Nat.log 2 n + 1) ^ 2 + n := by
  have hinv : ∀ m st u,
      (st.2.2 ≠ 0 → st.2.1.2 ≤ n) →
      (st.2.1.1 ∣ n ∧ 1 ≤ st.2.1.1 ∧ st.2.1.1 ≤ n) →
      factorRank n st ≤ m →
      memoryCost (boundedWhile (fun _ st => st.2.2 ≠ 0) factorStep ((base, n), z) m st) u +
        factorPot n ((Memory.spec 0).clientResult u
          (boundedWhile (fun _ st => st.2.2 ≠ 0) factorStep ((base, n), z) m st)) ≤
        factorRank n st + factorPot n st := by
    intro m
    induction m with
    | zero =>
      intro st u _ _ _
      simp [boundedWhile, clientResult_pure]
    | succ m ih =>
      intro st u hp_le hrem hrm
      by_cases hcont : st.2.2 ≠ 0
      · have hbw : boundedWhile (fun _ st => st.2.2 ≠ 0) factorStep ((base, n), z) (m + 1) st =
            (factorStep (((base, n), z), st) >>=
              boundedWhile (fun _ st => st.2.2 ≠ 0) factorStep ((base, n), z) m) := by
          simp [boundedWhile, hcont]
        rw [hbw, memoryCost_bind', clientResult_bind]
        have hstep_r := factorStep_rank_lt base n z st u hcont (hp_le hcont)
        have hstep_p := factorStep_pot_le base n z hn st u hcont hrem
        have hih := ih ((Memory.spec 0).clientResult u (factorStep (((base, n), z), st)))
          ((Memory.spec 0).clientState u (factorStep (((base, n), z), st)))
          hstep_r.2 hstep_p.2 (by omega)
        omega
      · have hbw : boundedWhile (fun _ st => st.2.2 ≠ 0) factorStep ((base, n), z) (m + 1) st =
            pure st := by
          simp [boundedWhile, hcont]
        rw [hbw, memoryCost_pure, clientResult_pure]; omega
  have h0 := hinv (n + 1) ((1, 0), ((n, 2), 1)) s
    (fun _ => by dsimp only; omega) ⟨dvd_refl n, by dsimp only; omega, le_rfl⟩
    (by unfold factorRank; simp only [Nat.one_ne_zero, ↓reduceIte]; omega)
  have hr0 : factorRank n ((1, 0), ((n, 2), 1)) ≤ n := by
    unfold factorRank; simp only [Nat.one_ne_zero, ↓reduceIte]; omega
  have hp0 : factorPot n ((1, 0), ((n, 2), 1)) ≤ 200 * n * (Nat.log 2 n + 1) ^ 2 := by
    unfold factorPot factorPotVal
    simp only [Nat.one_ne_zero, ↓reduceIte]
    set L := Nat.log 2 n + 1
    have h1' : 10 * n * L * L = 10 * n * L ^ 2 := by ring
    have h2' : 80 * L ^ 2 * (2 * n - 2 * (n / n)) ≤ 160 * n * L ^ 2 := by
      have : 2 * n - 2 * (n / n) ≤ 2 * n := Nat.sub_le _ _
      have := Nat.mul_le_mul_left (80 * L ^ 2) this
      linarith [show 80 * L ^ 2 * (2 * n) = 160 * n * L ^ 2 by ring]
    have h3' : 10 * n * L ^ 2 + 160 * n * L ^ 2 ≤ 200 * n * L ^ 2 := by
      have : 0 ≤ n * L ^ 2 := Nat.zero_le _
      linarith only [this]
    linarith only [h1', h2', h3']
  omega

/-- Unconditional `O((n + 1) (log n + 1)²)` memory-cost bound for `cyclicDecompCore` on every
input table (valid or invalid). -/
theorem memoryCost_cyclicDecompCore_le (d : ℕ × ℕ) (s : Memory.State) :
    memoryCost (cyclicDecompCore d) s ≤ 300 * (d.2 + 1) * (Nat.log 2 d.2 + 1) ^ 2 + 10 := by
  rcases d with ⟨base, n⟩
  unfold cyclicDecompCore; dsimp only
  by_cases hn0 : n = 0
  · rw [ite_eq_left hn0, memoryCost_pure]; exact Nat.zero_le _
  · rw [ite_eq_right hn0]
    by_cases hn1 : n = 1
    · subst hn1; rw [ite_eq_left rfl]
      refine le_trans (memoryCost_read_bind_le (k := 2) fun _ _ =>
        memoryCost_ite_le (k := 2)
          (memoryCost_write_bind_le (k := 1) fun _ _ =>
            memoryCost_write_bind_le (k := 0) fun _ _ => Nat.zero_le _)
          (by simp [memoryCost_pure])) (by omega)
    · rw [ite_eq_right hn1, memoryCost_bind', clientState_findZeroProg]
      have hfz := memoryCost_findZeroProg_le n s
      have hn2 : 2 ≤ n := by omega
      set L := Nat.log 2 n + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      set resZ := (Memory.spec 0).clientResult s (findZeroProg n)
      by_cases hz : resZ.1 = 1 ∧ resZ.2 < n
      · rw [ite_eq_left hz, memoryCost_bind']
        have hfw := factorWhile_cost_le base n resZ.2 hn2 s
        set st := (Memory.spec 0).clientResult s
          (boundedWhile (fun _ st => st.2.2 ≠ 0) factorStep ((base, n), resZ.2) (n + 1)
            ((1, 0), ((n, 2), 1)))
        set s1 := (Memory.spec 0).clientState s
          (boundedWhile (fun _ st => st.2.2 ≠ 0) factorStep ((base, n), resZ.2) (n + 1)
            ((1, 0), ((n, 2), 1)))
        have hsum : n + (200 * n * L ^ 2 + n) + (90 * n * L ^ 2 + 8) ≤
            300 * (n + 1) * L ^ 2 + 10 := by
          have : 1 ≤ L ^ 2 := by nlinarith
          nlinarith
        refine le_trans (Nat.add_le_add hfz (Nat.add_le_add hfw
          (?_ : _ ≤ 90 * n * L ^ 2 + 8))) (by dsimp only [L] at hsum ⊢; omega)
        refine memoryCost_ite_le (k := 90 * n * L ^ 2 + 8) ?_
          (by rw [memoryCost_pure]; exact Nat.zero_le _)
        by_cases hrem : 1 < st.2.1.1 ∧ st.2.1.1 ≤ n ∧ st.1.2 ≤ n
        · rw [ite_eq_left hrem, memoryCost_bind']
          have hsy := memoryCost_extractSylowProg_le
            (((base, n), (resZ.2, st.2.1.1)), n / st.2.1.1) s1
          dsimp only at hsy
          have hlog_nq : Nat.log 2 (n / st.2.1.1) + 1 ≤ L :=
            Nat.add_le_add_right (Nat.log_mono_right (Nat.div_le_self _ _)) 1
          have hsy_le : n + n * (3 * (Nat.log 2 (n / st.2.1.1) + 1) + 5) + 1 ≤
              9 * n * L ^ 2 + 1 := by
            have := Nat.mul_le_mul_left n
              (show 3 * (Nat.log 2 (n / st.2.1.1) + 1) + 5 ≤ 8 * L by omega)
            nlinarith
          refine le_trans (Nat.add_le_add (le_trans hsy hsy_le)
            (memoryCost_ite_le (k := 80 * n * L ^ 2 + 7) ?_
              (by rw [memoryCost_pure]; exact Nat.zero_le _))) (by linarith)
          rw [memoryCost_bind']
          have hdp := memoryCost_decomposePGroupProg_le
            (((base, n), (resZ.2, st.2.1.1)), ((st.2.1.1, 1), st.1.2))
            ((Memory.spec 0).clientState s1
              (extractSylowProg (((base, n), (resZ.2, st.2.1.1)), n / st.2.1.1)))
            (by simp only [Nat.one_mul]; omega)
          dsimp only at hdp
          have hlog_r : Nat.log 2 st.2.1.1 + 1 ≤ L :=
            Nat.add_le_add_right (Nat.log_mono_right hrem.2.1) 1
          have hdp_le : 60 * st.2.1.1 * (Nat.log 2 st.2.1.1 + 1) ^ 2 + 12 * st.2.1.1 + 3 ≤
              80 * n * L ^ 2 + 3 := by
            have h1' := Nat.mul_le_mul (Nat.mul_le_mul_left 60 hrem.2.1)
              (Nat.pow_le_pow_left hlog_r 2)
            nlinarith
          refine le_trans (Nat.add_le_add (le_trans hdp hdp_le)
            (memoryCost_ite_le (k := 2)
              (memoryCost_write_bind_le (k := 1) fun _ _ =>
                memoryCost_write_bind_le (k := 0) fun _ _ => by simp [memoryCost_pure])
              (by simp [memoryCost_pure]))) (by omega)
        · rw [ite_eq_right hrem]
          exact memoryCost_ite_le (k := 90 * n * L ^ 2 + 8)
            (le_trans (memoryCost_write_bind_le (k := 1) fun _ _ =>
              memoryCost_write_bind_le (k := 0) fun _ _ => by simp [memoryCost_pure]) (by omega))
            (by simp [memoryCost_pure])
      · rw [ite_eq_right hz, memoryCost_pure]
        have : 1 ≤ L ^ 2 := by nlinarith
        nlinarith

theorem validHistory_cyclicDecompCore {w : ℕ} {d : ℕ × ℕ} {s : Memory.State}
    (hs : AbelianMemReady w d.1 d.2 s)
    (hw : Fits w (d.1 + abelianScratch d.2)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (cyclicDecompCore d)) := by
  rcases d with ⟨base, n⟩
  dsimp only at hs hw
  unfold cyclicDecompCore; dsimp only
  refine validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => ?_)
  refine validHistory_ite (fun hn1 => ?_) (fun _ => ?_)
  · subst hn1
    have hfr := hs.2.2; have h2 := hs.2.1
    refine validHistory_read_bind (by grind) ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    exact validHistory_write_bind (by grind)
      (fits_zero w)
      (validHistory_write_bind (by grind)
        (fits_zero w) (validHistory_pure _ _ _))
  · refine validHistory_bind_step (validHistory_findZeroProg (by
      have := hs.2.1; have := hs.2.2; grind)) ?_
    rw [clientState_findZeroProg]
    refine validHistory_ite (fun hz => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_bind_abelianReady hs ?_ fun _ s1 hs1 => ?_
    · refine validHistory_boundedWhile_inv (Inv := AbelianMemReady w base n) _ _ _
        (fun ⟨⟨ok, kOut⟩, ⟨⟨rem, p⟩, cont⟩⟩ u hu _ => ?_) _ _ hs
      have hfru := hu.2.2
      unfold factorStep; dsimp only
      refine validHistory_read_bind (by grind) ?_
      refine validHistory_ite (fun h1 => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_ite (fun _ => ?_)
        (fun _ => validHistory_ite (fun _ => validHistory_pure _ _ _)
          (fun _ => validHistory_pure _ _ _))
      refine validHistory_bind_step (validHistory_divPrimePowerProg (by
        grind)) ?_
      rw [clientState_divPrimePowerProg]
      refine validHistory_ite (fun h3 => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_bind_abelianReady hu (validHistory_extractSylowProg hu hw h3.2.1)
        fun _ u1 hu1 => ?_
      refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_bind_step (validHistory_decomposePGroupProg hu1 hw) ?_
      exact validHistory_ite
        (fun _ => validHistory_ite (fun _ => validHistory_pure _ _ _)
          (fun _ => validHistory_pure _ _ _))
        (fun _ => validHistory_pure _ _ _)
    · refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_ite (fun hrem => ?_) (fun _ => ?_)
      · refine validHistory_bind_abelianReady hs1 (validHistory_extractSylowProg hs1 hw hrem.2.1)
          fun _ s2 hs2 => ?_
        refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
        refine validHistory_bind_abelianReady hs2 (validHistory_decomposePGroupProg hs2 hw)
          fun _ s3 hs3 => ?_
        refine validHistory_ite (fun hokP => ?_) (fun _ => validHistory_pure _ _ _)
        have hfr3 := hs3.2.2
        exact validHistory_write_bind (by grind)
          (hw.of_le (by grind))
          (validHistory_write_bind (by grind)
            (hw.of_le (by grind))
            (validHistory_pure _ _ _))
      · refine validHistory_ite (fun hrem1 => ?_) (fun _ => validHistory_pure _ _ _)
        have hfr1 := hs1.2.2
        exact validHistory_write_bind (by grind)
          (hw.of_le (by grind))
          (validHistory_write_bind (by grind)
            (hw.of_le (by grind))
            (validHistory_pure _ _ _))

/-- Standalone top-level Word-RAM program for Lemma 3.4: reads `n` from cell `1`, allocates
`abelianScratch n` words, and runs `cyclicDecompCore`, returning `ok` (`1` or `0`). -/
@[expose] def cyclicDecompProg (_ : Unit) : Memory.Prog ℕ := do
  let n ← Memory.read 1
  let base ← Memory.allocDirty (abelianScratch n)
  let res ← cyclicDecompCore (base, n)
  pure res.1

theorem cyclicDecompProg_realizes :
    Realizes .exact cyclicDecompProg (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ))
      (fun w _ s =>
        s.mem 1 = s.mem 1 ∧
        2 + s.mem 1 * s.mem 1 ≤ s.frontier ∧
        Fits w (s.frontier + abelianScratch (s.mem 1)))
      (fun _ _ => 0) := by
  unfold cyclicDecompProg
  realize [cyclicDecompCore_realizes]
  all_goals
    first
      | omega
      | exact h.2.2
      | (apply h.2.2.of_le; grind)

/-! ### Semantic Evaluation Lemmas for `CyclicDecomp` -/

/-- Operational transition of `decomposePGroupStep` on the valid extension branch. -/
theorem decomposePGroupStep_of_ok
    {base n z p q e hSize t numCosets zeroCoset cont repX gNew : ℕ} {u : Memory.State}
    (hc1 : 1 = 1 ∧ 1 ≤ hSize ∧ hSize < q ∧ t < q ∧ numCosets ≤ q ∧ q ≤ n)
    (hc2 :
      let r := (Memory.spec 0).clientResult u
        (findMaxOrderCosetProg (((base, n), (z, p)), ((q, e), (numCosets, zeroCoset))))
      r.1.1 = 1 ∧ 2 ≤ r.2.2 ∧ r.2.2 ≤ q / hSize ∧ r.1.2 < numCosets)
    (hrep : u.mem (repBase base n + ((Memory.spec 0).clientResult u
      (findMaxOrderCosetProg (((base, n), (z, p)), ((q, e), (numCosets, zeroCoset))))).1.2) = repX)
    (hrep_lt : repX < n)
    (hlift : (Memory.spec 0).clientResult u (liftGeneratorProg (((base, n), (z, q)),
      ((hSize, t), (((Memory.spec 0).clientResult u (findMaxOrderCosetProg
        (((base, n), (z, p)), ((q, e), (numCosets, zeroCoset))))).2.2, repX)))) = (1, gNew))
    (hg_lt : gNew < n) :
    let bo := ((Memory.spec 0).clientResult u
      (findMaxOrderCosetProg (((base, n), (z, p)), ((q, e), (numCosets, zeroCoset))))).2.2
    let extP := extendHAndCosetsProg (((base, n), (z, q)), ((hSize, t), (bo, gNew)))
    let rE := (Memory.spec 0).clientResult u extP
    let pStep := decomposePGroupStep
      ((((base, n), (z, p)), (q, e)), ((1, (hSize, t)), ((numCosets, zeroCoset), cont)))
    (rE.1.1 = 1 ∧ rE.1.2 = hSize * bo ∧ rE.1.2 ≤ q ∧ rE.2.1 ≤ q) →
    (Memory.spec 0).clientResult u pStep =
      (if rE.1.2 < q then ((1, (rE.1.2, t + 1)), ((rE.2.1, rE.2.2), 1))
       else ((1, (rE.1.2, t + 1)), ((rE.2.1, rE.2.2), 0))) ∧
    (Memory.spec 0).clientState u pStep = (Memory.spec 0).clientState u extP := by
  intro bo extP rE pStep hc5
  unfold pStep decomposePGroupStep
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_left hc1, clientResult_bind,
    clientState_bind, clientState_findMaxOrderCosetProg]
  dsimp only
  rw [ite_eq_left hc2, clientResult_bind_read, clientState_bind_read, hrep, ite_eq_left hrep_lt,
    clientResult_bind, clientState_bind, clientState_liftGeneratorProg, hlift,
    ite_eq_left ⟨rfl, hg_lt⟩, clientResult_bind, clientState_bind, ite_eq_left hc5]
  dsimp only
  split_ifs <;> exact ⟨clientResult_pure _ _, clientState_pure _ _⟩

/-- Operational reduction of `decomposePGroupProg` on the valid branch. -/
theorem decomposePGroupProg_of_ok {base n z p q e kOut zIdx : ℕ} {s : Memory.State}
    (hc : 2 ≤ p ∧ 1 ≤ q ∧ q ≤ n ∧ 1 ≤ e ∧ e ≤ n ∧ z < n ∧ kOut ≤ n)
    (hzIdx : s.mem (idxInPBase base n + z) = zIdx) (hzIdx_lt : zIdx < q) :
    let s0 : Memory.State := ⟨Function.update (Function.update s.mem (elemOfHBase base n + 0) z)
        (hRankBase base n + zIdx) 0, s.frontier⟩
    let s1 := (Memory.spec 0).clientState s0 (iterate initCosetsStep (base, n) q 0)
    let wP := boundedWhile (fun _ st => st.2.2 ≠ 0) decomposePGroupStep
      (((base, n), (z, p)), (q, e)) (Nat.log 2 q + 1) ((1, (1, 0)), ((q, zIdx), 1))
    let st := (Memory.spec 0).clientResult s1 wP
    let s2 := (Memory.spec 0).clientState s1 wP
    let s3 := (Memory.spec 0).clientState s2
      (copyRange ((localGBase base n, outGBase base n + kOut), st.1.2.2))
    (st.1.1 = 1 ∧ st.1.2.1 = q ∧ st.1.2.2 ≤ q ∧ kOut + st.1.2.2 ≤ n) →
    (Memory.spec 0).clientResult s (decomposePGroupProg (((base, n), (z, p)), ((q, e), kOut))) =
      (1, kOut + st.1.2.2) ∧
    (Memory.spec 0).clientState s (decomposePGroupProg (((base, n), (z, p)), ((q, e), kOut))) =
      (Memory.spec 0).clientState s3
        (copyRange ((localDBase base n, outDBase base n + kOut), st.1.2.2)) := by
  intro s0 s1 wP st s2 s3 hok
  unfold decomposePGroupProg; dsimp only
  rw [ite_eq_left hc, clientResult_bind_read, clientState_bind_read, hzIdx, ite_eq_left hzIdx_lt,
    clientResult_bind_write, clientState_bind_write, clientResult_bind_write,
    clientState_bind_write, clientResult_bind, clientState_bind, clientResult_bind,
    clientState_bind, ite_eq_left hok, clientResult_bind, clientState_bind,
    clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Operational transition of `factorStep` when `p ∣ rem` and all subcalls succeed. -/
theorem factorStep_of_dvd {base n z kOut rem p cont q e rem' kOut' : ℕ} {u : Memory.State}
    (hc1 : 1 = 1 ∧ 2 ≤ p ∧ p ≤ rem / p ∧ rem ≤ n ∧ kOut ≤ n) (hdvd : rem % p = 0)
    (hdiv : (Memory.spec 0).clientResult u (divPrimePowerProg (rem, p)) = (q, (e, rem')))
    (hc3 : 2 ≤ q ∧ q ≤ n ∧ 1 ≤ e ∧ e ≤ n ∧ 1 ≤ rem' ∧ rem' < rem)
    (hsyl : (Memory.spec 0).clientResult u (extractSylowProg (((base, n), (z, q)), n / q)) = 1)
    (hdec : (Memory.spec 0).clientResult
      ((Memory.spec 0).clientState u (extractSylowProg (((base, n), (z, q)), n / q)))
      (decomposePGroupProg (((base, n), (z, p)), ((q, e), kOut))) = (1, kOut'))
    (hk' : kOut' ≤ n) :
    let u1 := (Memory.spec 0).clientState u (extractSylowProg (((base, n), (z, q)), n / q))
    let prog := factorStep (((base, n), z), ((1, kOut), ((rem, p), cont)))
    (Memory.spec 0).clientResult u prog =
      (if p + 1 ≤ rem' / (p + 1) then ((1, kOut'), ((rem', p + 1), 1))
       else ((1, kOut'), ((rem', p + 1), 0))) ∧
    (Memory.spec 0).clientState u prog =
      (Memory.spec 0).clientState u1
        (decomposePGroupProg (((base, n), (z, p)), ((q, e), kOut))) := by
  dsimp only; unfold factorStep
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_left hc1, ite_eq_left hdvd,
    clientResult_bind, clientState_bind, clientState_divPrimePowerProg, hdiv]
  dsimp only
  rw [ite_eq_left hc3, clientResult_bind, clientState_bind, hsyl, ite_eq_left rfl,
    clientResult_bind, clientState_bind, hdec, ite_eq_left ⟨rfl, hk'⟩]
  dsimp only
  split_ifs <;> exact ⟨clientResult_pure _ _, clientState_pure _ _⟩

/-- Operational transition of `factorStep` when `¬ (p ∣ rem)`. -/
theorem factorStep_of_not_dvd {base n z kOut rem p cont : ℕ} {u : Memory.State}
    (hc1 : 1 = 1 ∧ 2 ≤ p ∧ p ≤ rem / p ∧ rem ≤ n ∧ kOut ≤ n) (hndvd : rem % p ≠ 0) :
    let prog := factorStep (((base, n), z), ((1, kOut), ((rem, p), cont)))
    (Memory.spec 0).clientResult u prog =
      (if p + 1 ≤ rem / (p + 1) then ((1, kOut), ((rem, p + 1), 1))
       else ((1, kOut), ((rem, p + 1), 0))) ∧
    (Memory.spec 0).clientState u prog = u := by
  dsimp only; unfold factorStep
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_left hc1, ite_eq_right hndvd]
  dsimp only
  split_ifs <;> exact ⟨clientResult_pure _ _, clientState_pure _ _⟩

/-- Operational transition of `factorStep` when `¬ (p ≤ rem / p)`. -/
theorem factorStep_of_done {base n z ok kOut rem p cont : ℕ} {u : Memory.State}
    (hdone : ¬ (p ≤ rem / p)) :
    (Memory.spec 0).clientResult u (factorStep (((base, n), z), ((ok, kOut), ((rem, p), cont)))) =
      ((ok, kOut), ((rem, p), 0)) ∧
    (Memory.spec 0).clientState u (factorStep (((base, n), z), ((ok, kOut), ((rem, p), cont)))) =
      u := by
  unfold factorStep
  rw [clientResult_bind_read, clientState_bind_read,
    ite_eq_right (fun h => hdone h.2.2.1), clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Operational reduction of `cyclicDecompCore` when `n = 1` and `A(0, 0) = 0`. -/
theorem cyclicDecompCore_one {base : ℕ} {s : Memory.State} (h0 : s.mem (addAddr 1 0 0) = 0) :
    (Memory.spec 0).clientResult s (cyclicDecompCore (base, 1)) = (1, (0, 0)) ∧
    (Memory.spec 0).clientState s (cyclicDecompCore (base, 1)) =
      ⟨Function.update (Function.update s.mem (metaBase base 1 + 0) 0)
        (metaBase base 1 + 1) 0, s.frontier⟩ := by
  unfold cyclicDecompCore; dsimp only
  rw [ite_eq_right (by decide : (1 : ℕ) ≠ 0), ite_eq_left rfl, clientResult_bind_read,
    clientState_bind_read, h0, ite_eq_left rfl, clientResult_bind_write, clientState_bind_write,
    clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Operational reduction of `cyclicDecompCore` when `2 ≤ n` and `findZeroProg n = (1, z)`. -/
theorem cyclicDecompCore_ge2 {base n z : ℕ} {s : Memory.State} (hn : 2 ≤ n)
    (hZ : (Memory.spec 0).clientResult s (findZeroProg n) = (1, z)) (hz : z < n) :
    let wP := boundedWhile (fun _ st => st.2.2 ≠ 0) factorStep ((base, n), z) (n + 1)
      ((1, 0), ((n, 2), 1))
    let st := (Memory.spec 0).clientResult s wP
    let s1 := (Memory.spec 0).clientState s wP
    (st.1.1 = 1 ∧ st.2.1.1 = 1 ∧ st.1.2 ≤ n →
      (Memory.spec 0).clientResult s (cyclicDecompCore (base, n)) = (1, (st.1.2, z)) ∧
      (Memory.spec 0).clientState s (cyclicDecompCore (base, n)) =
        ⟨Function.update (Function.update s1.mem (metaBase base n + 0) st.1.2)
          (metaBase base n + 1) z, s1.frontier⟩) ∧
    (∀ kOut', st.1.1 = 1 → 1 < st.2.1.1 → st.2.1.1 ≤ n → st.1.2 ≤ n →
      (Memory.spec 0).clientResult s1
        (extractSylowProg (((base, n), (z, st.2.1.1)), n / st.2.1.1)) = 1 →
      (let s2 := (Memory.spec 0).clientState s1
        (extractSylowProg (((base, n), (z, st.2.1.1)), n / st.2.1.1))
       (Memory.spec 0).clientResult s2
         (decomposePGroupProg (((base, n), (z, st.2.1.1)), ((st.2.1.1, 1), st.1.2))) = (1, kOut') →
       kOut' ≤ n →
       let s3 := (Memory.spec 0).clientState s2
         (decomposePGroupProg (((base, n), (z, st.2.1.1)), ((st.2.1.1, 1), st.1.2)))
       (Memory.spec 0).clientResult s (cyclicDecompCore (base, n)) = (1, (kOut', z)) ∧
       (Memory.spec 0).clientState s (cyclicDecompCore (base, n)) =
         ⟨Function.update (Function.update s3.mem (metaBase base n + 0) kOut')
           (metaBase base n + 1) z, s3.frontier⟩)) := by
  intro wP st s1; refine ⟨?_, ?_⟩
  · rintro ⟨hok, hrem1, hk⟩
    dsimp only [st, wP] at hok hrem1 hk ⊢
    unfold cyclicDecompCore; dsimp only
    rw [ite_eq_right (by omega : n ≠ 0), ite_eq_right (by omega : n ≠ 1), clientResult_bind,
      clientState_bind, clientState_findZeroProg, hZ, ite_eq_left ⟨rfl, hz⟩]; dsimp only
    rw [clientResult_bind, clientState_bind, ite_eq_left hok, ite_eq_right (by omega),
      ite_eq_left ⟨hrem1, hk⟩, clientResult_bind_write, clientState_bind_write,
      clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
    exact ⟨rfl, rfl⟩
  · intro kOut' hok hrem1 hremle hk hsyl s2 hdec hk' s3
    dsimp only [s3, s2, st, wP] at hok hrem1 hremle hk hsyl hdec ⊢
    unfold cyclicDecompCore; dsimp only
    rw [ite_eq_right (by omega : n ≠ 0), ite_eq_right (by omega : n ≠ 1), clientResult_bind,
      clientState_bind, clientState_findZeroProg, hZ, ite_eq_left ⟨rfl, hz⟩]; dsimp only
    rw [clientResult_bind, clientState_bind, ite_eq_left hok, ite_eq_left ⟨hrem1, hremle, hk⟩,
      clientResult_bind, clientState_bind, hsyl, ite_eq_left rfl, clientResult_bind,
      clientState_bind, hdec, ite_eq_left ⟨rfl, hk'⟩, clientResult_bind_write,
      clientState_bind_write, clientResult_bind_write, clientState_bind_write,
      clientResult_pure, clientState_pure]
    exact ⟨rfl, rfl⟩

/-- `ValidHistory` certificate for `cyclicDecompProg` on an initialized abelian-table state. -/
theorem validHistory_cyclicDecompProg {w n : ℕ} {s : Memory.State}
    (hs_wf : Memory.WellFormed w s) (hn : s.mem 1 = n) (hfr : s.frontier = 2 + n * n)
    (hw : Fits w (2 + n * n + abelianScratch n)) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (cyclicDecompProg ())) := by
  unfold cyclicDecompProg
  refine validHistory_read_bind (by rw [hfr]; omega) ?_
  rw [hn]; refine validHistory_allocDirty_bind (by rw [hfr]; exact hw) ?_; rw [hfr]
  have hready : AbelianMemReady w (2 + n * n) n ⟨s.mem, 2 + n * n + abelianScratch n⟩ :=
    ⟨⟨hw, hs_wf.mem_fits⟩, le_rfl, le_rfl⟩
  exact validHistory_bind_step (validHistory_cyclicDecompCore hready hw) (validHistory_pure _ _ _)

/-- Operational reduction and cost bound of `cyclicDecompProg` to `cyclicDecompCore`. -/
theorem cyclicDecompProg_run {n : ℕ} {s : Memory.State} (hn : s.mem 1 = n)
    (hfr : s.frontier = 2 + n * n) :
    let sAlloc : Memory.State := ⟨s.mem, 2 + n * n + abelianScratch n⟩
    (Memory.spec 0).clientResult s (cyclicDecompProg ()) =
      ((Memory.spec 0).clientResult sAlloc (cyclicDecompCore (2 + n * n, n))).1 ∧
    (Memory.spec 0).clientState s (cyclicDecompProg ()) =
      (Memory.spec 0).clientState sAlloc (cyclicDecompCore (2 + n * n, n)) ∧
    memoryCost (cyclicDecompProg ()) s ≤ 300 * (n + 1) * (Nat.log 2 n + 1) ^ 2 + 12 := by
  unfold cyclicDecompProg
  refine ⟨?_, ?_, ?_⟩
  · rw [clientResult_bind_read, hn, clientResult_bind, clientResult_allocDirty,
      clientState_allocDirty, hfr, clientResult_bind, clientResult_pure]
  · rw [clientState_bind_read, hn, clientState_bind, clientResult_allocDirty,
      clientState_allocDirty, hfr, clientState_bind, clientState_pure]
  · rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hn,
      memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, clientState_allocDirty,
      hfr, memoryCost_bind', memoryCost_pure, Nat.add_zero]
    have hc := memoryCost_cyclicDecompCore_le (2 + n * n, n) ⟨s.mem, 2 + n * n + abelianScratch n⟩
    dsimp only at hc
    omega

end Papers.arxiv_2608_07272
