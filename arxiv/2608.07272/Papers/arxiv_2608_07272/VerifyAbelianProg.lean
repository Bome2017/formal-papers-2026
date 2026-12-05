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

public import Papers.arxiv_2608_07272.OdometerProg
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Abelian Group Verification: Table-Check Subroutines (Algorithm 1)

This module implements and certifies the Word-RAM bijection-check and nested-odometer
addition-table verification subroutines of Algorithm 1 (`alg:verifyabelian`, `main.tex:414-437`)
of Youlong Ding, *"Linear-Time Verification of Rings and Fields"* (`arXiv:2608.07272`), establishing
exact-basis Word-RAM realization, history validity, memory preservation, and unconditional `O(n²)`
operation counts whenever `OrdersAndStridesLoaded` holds.

## Main definitions

* `Papers.arxiv_2608_07272.checkTauBijectionProg`: checks `τ : 𝒟 → [n]` is a bijection,
  materializes `σ = τ⁻¹`, and sets `g_i := τ(e_i)`.
* `Papers.arxiv_2608_07272.odometerDualStep`, `Papers.arxiv_2608_07272.checkAddTableProg`:
  `O(n²)` nested odometer sweep verifying `A(τ(a), τ(b)) = τ(a ⊕ b)`.

## Main results

* `Papers.arxiv_2608_07272.checkTauBijectionProg_realizes`,
  `Papers.arxiv_2608_07272.checkAddTableProg_realizes`: Word-RAM realization certificates.
* `Papers.arxiv_2608_07272.odometerDualStep_spec`: `O(carryCount + 1)` cost and exact
  `(bDig, zDig, zRank)` update.
* `Papers.arxiv_2608_07272.memoryCost_checkTauBijectionProg_le`,
  `Papers.arxiv_2608_07272.memoryCost_checkAddTableProg_le`: unconditional `O(n)` / `O(n²)`
  memory-cost bounds.
-/

public section

namespace Papers.arxiv_2608_07272

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write StateTransitionSpec.clientState_map

/-! ### 1. Checking Bijectivity of `τ`, Materializing `σ = τ⁻¹` and `g_i = τ(e_i)` -/

/-- Single iteration step of `checkTauBijectionProg`: checks `τ[r] < n`, marks `seenTau`, and
writes `σ[τ[r]] := r`. -/
@[expose] def checkTauBijStep : ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | ((base, n), (r, ok)) => do
    let _ ← Memory.read 0
    if ok = 1 then do
      let v ← Memory.read (tauBase base n + r)
      if v < n then do
        let seen ← Memory.read (seenTauBase base n + v)
        if seen = 0 then do
          Memory.write (seenTauBase base n + v) 1
          Memory.write (sigmaBase base n + v) r
          pure (r + 1, 1)
        else pure (r + 1, 0)
      else pure (r + 1, 0)
    else pure (r + 1, 0)

/-- Single iteration step copying `g_i := τ[stride[i]]` into `outG[i]`. -/
@[expose] def copyGenFromTauStep : ((ℕ × ℕ) × ℕ) → Memory.Prog ℕ
  | ((base, n), i) => do
    let si ← Memory.read (strideBase base n + i)
    if si < n then do
      let gi ← Memory.read (tauBase base n + si)
      Memory.write (outGBase base n + i) gi
      pure (i + 1)
    else pure (i + 1)

/-- Checks `τ[0..n-1]` is a bijection `[0..n-1] → [0..n-1]`, writes `σ := τ⁻¹`, and overwrites
`outG[i] := τ[stride[i]]` (`g_i := τ(e_i)`). -/
@[expose] def checkTauBijectionProg : ((ℕ × ℕ) × ℕ) → Memory.Prog ℕ
  | ((base, n), k) => do
    if k ≤ n then do
      let _ ← fillRange ((seenTauBase base n, 0), n)
      let st ← iterate checkTauBijStep (base, n) n (0, 1)
      if st.2 = 1 then do
        let _ ← iterate copyGenFromTauStep (base, n) k 0
        pure 1
      else pure 0
    else pure 0

private theorem checkTauBijStep_realizes :
    Realizes .exact checkTauBijStep
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => Fits w (d.1.1 + abelianScratch d.1.2) ∧ d.2.1 < d.1.2)
      (fun _ _ => 0) := by
  unfold checkTauBijStep
  realize
  all_goals
    rcases d with ⟨⟨base, n⟩, ⟨r, ok⟩⟩
    dsimp only at *
    exact h.1.of_le (by grind)

private theorem copyGenFromTauStep_realizes :
    Realizes .exact copyGenFromTauStep
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (d.1.1 + abelianScratch d.1.2) ∧ d.2 < d.1.2)
      (fun _ _ => 0) := by
  unfold copyGenFromTauStep
  realize
  all_goals
    rcases d with ⟨⟨base, n⟩, i⟩
    dsimp only at *
    exact h.1.of_le (by grind)

/-- Operational transition of `checkTauBijStep`. -/
theorem checkTauBijStep_run (base n r ok : ℕ) (u : Memory.State) :
    let v := u.mem (tauBase base n + r)
    let prog := checkTauBijStep ((base, n), (r, ok))
    (Memory.spec 0).clientResult u prog =
      (if ok = 1 then
        if v < n then if u.mem (seenTauBase base n + v) = 0 then (r + 1, 1) else (r + 1, 0)
        else (r + 1, 0)
      else (r + 1, 0)) ∧
    (Memory.spec 0).clientState u prog =
      (if ok = 1 then
        if v < n then
          if u.mem (seenTauBase base n + v) = 0 then
            ⟨Function.update (Function.update u.mem (seenTauBase base n + v) 1)
              (sigmaBase base n + v) r, u.frontier⟩
          else u
        else u
      else u) := by
  dsimp only; unfold checkTauBijStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read]
  by_cases h1 : ok = 1
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h1, clientResult_bind_read,
      clientState_bind_read]
    by_cases h2 : u.mem (tauBase base n + r) < n
    · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_left h2, clientResult_bind_read,
        clientState_bind_read]
      by_cases h3 : u.mem (seenTauBase base n + u.mem (tauBase base n + r)) = 0
      · rw [ite_eq_left h3, ite_eq_left h3, ite_eq_left h3, clientResult_bind_write,
          clientState_bind_write, clientResult_bind_write, clientState_bind_write,
          clientResult_pure, clientState_pure]
        exact ⟨rfl, rfl⟩
      · rw [ite_eq_right h3, ite_eq_right h3, ite_eq_right h3]
        exact ⟨clientResult_pure _ _, clientState_pure _ _⟩
    · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right h2]
      exact ⟨clientResult_pure _ _, clientState_pure _ _⟩
  · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h1]
    exact ⟨clientResult_pure _ _, clientState_pure _ _⟩

theorem checkTauBijectionProg_realizes :
    Realizes .exact checkTauBijectionProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (d.1.1 + abelianScratch d.1.2))
      (fun _ _ => 0) := by
  unfold checkTauBijectionProg
  realize [fillRange_realizes, checkTauBijStep_realizes, copyGenFromTauStep_realizes]
  all_goals
    rcases d with ⟨⟨base, n⟩, k⟩
    dsimp only at *
    first
    | exact h.of_le (by grind)
    | (refine iterationSafe_of_stepInv _ _ w _
         (fun rem (st : ℕ × ℕ) _ => st.1 + rem = n) ?_ (n := n) (a := (0, 1)) (s := _)
         (Nat.zero_add _)
       intro rem ⟨r, ok⟩ t hsum; dsimp only at hsum ⊢
       refine ⟨⟨h, by omega⟩, ?_⟩
       rw [(checkTauBijStep_run base n r ok t).1]; split_ifs <;> (dsimp only; omega))
    | (refine iterationSafe_of_stepInv _ _ w _
         (fun rem (i : ℕ) _ => i + rem = k) ?_ (n := k) (a := 0) (s := _) (Nat.zero_add _)
       intro rem i t hsum; dsimp only at hsum ⊢
       refine ⟨⟨h, by omega⟩, ?_⟩
       unfold copyGenFromTauStep; dsimp only; rw [clientResult_bind_read]
       by_cases h1 : t.mem (strideBase base n + i) < n
       · rw [ite_eq_left h1, clientResult_bind_read, clientResult_bind_write, clientResult_pure]
         omega
       · rw [ite_eq_right h1, clientResult_pure]; omega)

theorem preservesAt_checkTauBijectionProg {a base n k : ℕ}
    (ha1 : a < outGBase base n ∨ outDBase base n ≤ a)
    (ha2 : a < sigmaBase base n ∨ rowRBase base n ≤ a) :
    PreservesAt a (checkTauBijectionProg ((base, n), k)) := by
  unfold checkTauBijectionProg; dsimp only
  by_cases hk : k ≤ n
  · rw [ite_eq_left hk]
    refine preservesAt_bind (fun t => (fillRange_spec (seenTauBase base n) 0 n t).2.1 a (by grind))
      fun _ => preservesAt_bind ?_ fun st => ?_
    · refine preservesAt_iterate_fst 1 fun r _ ok => ⟨fun t => ?_, fun t => ?_⟩
      · rw [(checkTauBijStep_run base n r ok t).2]
        split_ifs
        · dsimp only; rw [Function.update_of_ne (by grind), Function.update_of_ne (by grind)]
        all_goals rfl
      · rw [(checkTauBijStep_run base n r ok t).1]; split_ifs <;> rfl
    · by_cases hst : st.2 = 1
      · rw [ite_eq_left hst]
        refine preservesAt_bind (fun t => ?_) (fun _ _ => rfl)
        have hcp := iterate_invariant_of copyGenFromTauStep (base, n)
          (fun rem i u => i + rem = k ∧ u.mem a = t.mem a)
          (fun rem i u ⟨hsum, hmem⟩ => by
            unfold copyGenFromTauStep; dsimp only
            rw [clientResult_bind_read, clientState_bind_read]
            by_cases h1 : u.mem (strideBase base n + i) < n
            · rw [ite_eq_left h1, clientResult_bind_read, clientState_bind_read,
                clientResult_bind_write, clientState_bind_write,
                clientResult_pure, clientState_pure]
              refine ⟨by omega, ?_⟩
              dsimp only
              rw [Function.update_of_ne (by grind), hmem]
            · rw [ite_eq_right h1, clientResult_pure, clientState_pure]; exact ⟨by omega, hmem⟩)
          (n := k) (a := 0) (s := t) ⟨Nat.zero_add _, rfl⟩
        exact hcp.2
      · rw [ite_eq_right hst]; exact fun _ => rfl
  · rw [ite_eq_right hk]; exact fun _ => rfl

theorem validHistory_checkTauBijectionProg {w base n k : ℕ} {s : Memory.State}
    (hs : AbelianMemReady w base n s) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (checkTauBijectionProg ((base, n), k))) := by
  unfold checkTauBijectionProg
  refine validHistory_ite (fun hk => ?_) (fun _ => validHistory_pure _ _ _)
  have hfill : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (fillRange ((seenTauBase base n, 0), n))) :=
    validHistory_fillRange hs
      (fun _ hu => by have := hu.2.2; grind)
      (fits_zero w)
  refine validHistory_bind_abelianReady hs hfill fun _ s1 hs1 => ?_
  have hbij : (Memory.spec w).ValidHistory s1
      ((Memory.spec w).clientHistory s1 (iterate checkTauBijStep (base, n) n (0, 1))) := by
    refine validHistory_iterate_stateInv (w := w) checkTauBijStep (base, n)
      (fun rem (st : ℕ × ℕ) u => AbelianMemReady w base n u ∧ st.1 + rem = n) ?_ n (0, 1) s1
      ⟨hs1, Nat.zero_add _⟩
    rintro rem ⟨r, ok⟩ u ⟨hu, hsum⟩
    dsimp only at hsum
    have hfr := hu.2.2
    refine ⟨?_, ?_⟩
    · unfold checkTauBijStep; dsimp only
      refine validHistory_read_bind (by grind) ?_
      refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_read_bind (by grind) ?_
      refine validHistory_ite (fun hv => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_read_bind (by grind) ?_
      refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_write_bind (by grind)
        (hu.1.frontier_fits.of_le (by grind)) ?_
      exact validHistory_write_bind (by grind)
        (hu.1.frontier_fits.of_le (by grind))
        (validHistory_pure _ _ _)
    · rw [(checkTauBijStep_run base n r ok u).1, (checkTauBijStep_run base n r ok u).2]
      split_ifs
      · have h1w := abelianMemReady_write hu (seenTauBase base n + u.mem (tauBase base n + r)) 1
          (hu.1.frontier_fits.of_le (by grind))
        exact ⟨abelianMemReady_write h1w (sigmaBase base n + u.mem (tauBase base n + r)) r
          (hu.1.frontier_fits.of_le (by grind)), by dsimp only; omega⟩
      all_goals exact ⟨hu, by dsimp only; omega⟩
  refine validHistory_bind_abelianReady hs1 hbij fun st s2 hs2 => ?_
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
  refine validHistory_iterate_stateInv (w := w) copyGenFromTauStep (base, n)
    (fun rem i u => AbelianMemReady w base n u ∧ i + rem = k) ?_ k 0 s2 ⟨hs2, Nat.zero_add _⟩
  rintro rem i u ⟨hu, hsum⟩
  have hfr := hu.2.2
  unfold copyGenFromTauStep; dsimp only
  refine ⟨?_, ?_⟩
  · refine validHistory_read_bind (by grind) ?_
    refine validHistory_ite (fun hsi => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_read_bind (by grind) ?_
    exact validHistory_write_bind (by grind)
      (hu.1.mem_fits _) (validHistory_pure _ _ _)
  · rw [clientResult_bind_read, clientState_bind_read]
    by_cases h1 : u.mem (strideBase base n + i) < n
    · rw [ite_eq_left h1, clientResult_bind_read, clientState_bind_read,
        clientResult_bind_write, clientState_bind_write,
        clientResult_pure, clientState_pure]
      exact ⟨abelianMemReady_write hu _ _ (hu.1.mem_fits _), by omega⟩
    · rw [ite_eq_right h1, clientResult_pure, clientState_pure]; exact ⟨hu, by omega⟩

theorem memoryCost_checkTauBijectionProg_le (base n k : ℕ) (s : Memory.State) :
    memoryCost (checkTauBijectionProg ((base, n), k)) s ≤ 9 * n := by
  unfold checkTauBijectionProg; dsimp only
  by_cases hk : k ≤ n
  · rw [ite_eq_left hk, memoryCost_bind', memoryCost_bind']
    have hc_fill := memoryCost_fillRange_le ((seenTauBase base n, 0), n) s
    dsimp only at hc_fill
    have hstep1 : ∀ a t, memoryCost (checkTauBijStep ((base, n), a)) t ≤ 5 := fun ⟨r, ok⟩ t => by
      unfold checkTauBijStep; dsimp only
      exact le_trans (memoryCost_read_bind_le (k := 4) fun _ _ =>
        memoryCost_ite_le (k := 4) (memoryCost_read_bind_le (k := 3) fun _ _ =>
          memoryCost_ite_le (k := 3) (memoryCost_read_bind_le (k := 2) fun _ _ =>
            memoryCost_ite_le (k := 2) (memoryCost_write_bind_le (k := 1) fun _ _ =>
              memoryCost_write_bind_le (k := 0) fun _ _ => Nat.zero_le _)
            (Nat.zero_le _)) (Nat.zero_le _)) (Nat.zero_le _)) (by omega)
    have h1 := memoryCost_iterate_le_of checkTauBijStep 5 (base, n) hstep1 n (0, 1)
      ((Memory.spec 0).clientState s (fillRange ((seenTauBase base n, 0), n)))
    split_ifs
    · rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
      have hstep2 : ∀ a t, memoryCost (copyGenFromTauStep ((base, n), a)) t ≤ 3 := fun i t => by
        unfold copyGenFromTauStep; dsimp only
        exact le_trans (memoryCost_read_bind_le (k := 2) fun _ _ =>
          memoryCost_ite_le (k := 2) (memoryCost_read_bind_le (k := 1) fun _ _ =>
            memoryCost_write_bind_le (k := 0) fun _ _ => Nat.zero_le _) (Nat.zero_le _)) (by omega)
      have h2 := memoryCost_iterate_le_of copyGenFromTauStep 3 (base, n) hstep2 k 0
        ((Memory.spec 0).clientState
          ((Memory.spec 0).clientState s (fillRange ((seenTauBase base n, 0), n)))
          (iterate checkTauBijStep (base, n) n (0, 1)))
      omega
    · rw [memoryCost_pure]; omega
  · rw [ite_eq_right hk, memoryCost_pure]; omega

/-! ### 2. `O(n²)` Odometer Addition-Table Verification (`checkAddTableProg`) -/

/-- One carry iteration applying elementary increment `e_j` simultaneously to `bDig` and
`(zDig, zRank)` (Algorithm 1, line 15, `main.tex:432`). -/
@[expose] def odometerDualCarryStep :
    (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) → Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ))
  | (((base, n), k), ((ok, zRank), (j, cont))) => do
    let _ ← Memory.read 0
    if ok = 1 ∧ cont ≠ 0 ∧ j < k ∧ zRank < n then do
      let dj ← Memory.read (outDBase base n + j)
      let sj ← Memory.read (strideBase base n + j)
      let bj ← Memory.read (bDigBase base n + j)
      let zj ← Memory.read (zDigBase base n + j)
      if 2 ≤ dj ∧ dj ≤ n ∧ sj ≤ n ∧ bj < dj ∧ zj < dj then
        if zj + 1 < dj then do
          let zr' := zRank + sj
          if zr' < n then do
            Memory.write (zDigBase base n + j) (zj + 1)
            if bj + 1 < dj then do
              Memory.write (bDigBase base n + j) (bj + 1)
              pure ((1, zr'), (j + 1, 0))
            else do
              Memory.write (bDigBase base n + j) 0
              pure ((1, zr'), (j + 1, 1))
          else pure ((0, zRank), (j, 0))
        else do
          let delta := (dj - 1) * sj
          if delta ≤ zRank then do
            let zr' := zRank - delta
            Memory.write (zDigBase base n + j) 0
            if bj + 1 < dj then do
              Memory.write (bDigBase base n + j) (bj + 1)
              pure ((1, zr'), (j + 1, 0))
            else do
              Memory.write (bDigBase base n + j) 0
              pure ((1, zr'), (j + 1, 1))
          else pure ((0, zRank), (j, 0))
      else pure ((0, zRank), (j, 0))
    else pure ((ok, zRank), (j, 0))

/-- Advance the dual `(b, z = a ⊕ b)` mixed-radix odometers and rank `zRank` by one step. -/
@[expose] def odometerDualStep : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | (((base, n), k), (ok, zRank)) => do
    let st ← boundedWhile (fun _ st => st.2.2 ≠ 0) odometerDualCarryStep
      ((base, n), k) (k + 1) ((ok, zRank), (0, 1))
    pure st.1

/-- Inner loop step of `checkAddTableProg`: checks `A(τ[a], τ[b]) = τ[zRank]` and advances
`(b, z)`. -/
@[expose] def checkAddInnerStep :
    ((((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × (ℕ × ℕ))) → Memory.Prog (ℕ × (ℕ × ℕ))
  | ((((base, n), k), a), (b, (ok, zRank))) => do
    let _ ← Memory.read 0
    if ok = 1 ∧ zRank < n then do
      let ta ← Memory.read (tauBase base n + a)
      let tb ← Memory.read (tauBase base n + b)
      let tz ← Memory.read (tauBase base n + zRank)
      if ta < n ∧ tb < n then do
        let ab ← Memory.read (addAddr n ta tb)
        if ab = tz then
          if b + 1 < n then do
            let res ← odometerDualStep (((base, n), k), (1, zRank))
            pure (b + 1, res)
          else pure (b + 1, (1, zRank))
        else pure (b + 1, (0, zRank))
      else pure (b + 1, (0, zRank))
    else pure (b + 1, (0, zRank))

/-- Outer loop step of `checkAddTableProg`: runs `checkAddInnerStep` over `b = 0, …, n - 1`
and advances `aDig`. -/
@[expose] def checkAddOuterStep :
    (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | (((base, n), k), (a, ok)) => do
    let _ ← Memory.read 0
    if ok = 1 then do
      let _ ← copyRange ((aDigBase base n, zDigBase base n), k)
      let _ ← fillRange ((bDigBase base n, 0), k)
      let st ← iterate checkAddInnerStep (((base, n), k), a) n (0, (1, a))
      if st.2.1 = 1 then
        if a + 1 < n then do
          let ok' ← odometerDigitsStep (((base, n), (aDigBase base n, k)), 1)
          pure (a + 1, ok')
        else pure (a + 1, 1)
      else pure (a + 1, 0)
    else pure (a + 1, 0)

/-- Algorithm 1 lines 11–17: checks `A(τ(a), τ(b)) = τ(a ⊕ b)` for all `(a, b) ∈ 𝒟²` in `O(n²)`
time via nested odometer sweeps. -/
@[expose] def checkAddTableProg : ((ℕ × ℕ) × ℕ) → Memory.Prog ℕ
  | ((base, n), k) => do
    if 1 ≤ n ∧ k ≤ n then do
      let _ ← fillRange ((aDigBase base n, 0), k)
      let st ← iterate checkAddOuterStep ((base, n), k) n (0, 1)
      pure st.2
    else pure 0

private theorem odometerDualCarryStep_realizes :
    Realizes .exact odometerDualCarryStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (fun w d _ =>
        Fits w (d.1.1.1 + abelianScratch d.1.1.2) ∧ Fits w (d.1.1.2 * d.1.1.2) ∧
        d.1.2 ≤ d.1.1.2 ∧ d.2.2.1 ≤ d.1.2)
      (fun _ _ => 0) := by
  unfold odometerDualCarryStep
  realize
  all_goals
    rcases d with ⟨⟨⟨base, n⟩, k⟩, ⟨⟨ok, zRank⟩, ⟨j, cont⟩⟩⟩
    dsimp only at *
    first
    | omega
    | exact h.1.of_le (by grind)
    | exact h.2.1.of_le (Nat.mul_le_mul (by omega) (by omega))

private theorem odometerDualCarryStep_summary
    (base n k ok' zr j cont : ℕ) (u : Memory.State) (hj : j ≤ k) :
    let prog := odometerDualCarryStep (((base, n), k), ((ok', zr), (j, cont)))
    let res := (Memory.spec 0).clientResult u prog
    let u' := (Memory.spec 0).clientState u prog
    memoryCost prog u ≤ 7 ∧
    res.2.1 ≤ k ∧ (res.2.2 = 0 ∨ res.2.1 = j + 1) ∧
    (u' = u ∨ (j < k ∧ ∃ vz vb, vz < n ∧ vb < n ∧
      u' = ⟨Function.update (Function.update u.mem (zDigBase base n + j) vz)
        (bDigBase base n + j) vb, u.frontier⟩)) := by
  dsimp only; unfold odometerDualCarryStep; dsimp only
  rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_bind_read,
    clientState_bind_read]
  by_cases h1 : ok' = 1 ∧ cont ≠ 0 ∧ j < k ∧ zr < n
  · rw [ite_eq_left h1, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      clientResult_bind_read, clientState_bind_read, clientResult_bind_read, clientState_bind_read,
      clientResult_bind_read, clientState_bind_read, clientResult_bind_read, clientState_bind_read]
    by_cases h2 : 2 ≤ u.mem (outDBase base n + j) ∧ u.mem (outDBase base n + j) ≤ n ∧
        u.mem (strideBase base n + j) ≤ n ∧
        u.mem (bDigBase base n + j) < u.mem (outDBase base n + j) ∧
        u.mem (zDigBase base n + j) < u.mem (outDBase base n + j)
    · rw [ite_eq_left h2]
      by_cases h3 : u.mem (zDigBase base n + j) + 1 < u.mem (outDBase base n + j)
      · rw [ite_eq_left h3]
        by_cases h4 : zr + u.mem (strideBase base n + j) < n
        · rw [ite_eq_left h4, memoryCost_bind', memoryCost_write, clientResult_bind_write,
            clientState_bind_write]
          split_ifs <;>
            (rw [memoryCost_bind', memoryCost_write, memoryCost_pure, clientResult_bind_write,
              clientState_bind_write, clientResult_pure, clientState_pure]
             exact ⟨by omega, by dsimp only; omega, by first | exact Or.inl rfl | exact Or.inr rfl,
               Or.inr ⟨h1.2.2.1, _, _, by omega, by omega, rfl⟩⟩)
        · rw [ite_eq_right h4, memoryCost_pure, clientResult_pure, clientState_pure]
          exact ⟨by omega, hj, Or.inl rfl, Or.inl rfl⟩
      · rw [ite_eq_right h3]
        by_cases h4 : (u.mem (outDBase base n + j) - 1) * u.mem (strideBase base n + j) ≤ zr
        · rw [ite_eq_left h4, memoryCost_bind', memoryCost_write, clientResult_bind_write,
            clientState_bind_write]
          split_ifs <;>
            (rw [memoryCost_bind', memoryCost_write, memoryCost_pure, clientResult_bind_write,
              clientState_bind_write, clientResult_pure, clientState_pure]
             exact ⟨by omega, by dsimp only; omega, by first | exact Or.inl rfl | exact Or.inr rfl,
               Or.inr ⟨h1.2.2.1, _, _, by omega, by omega, rfl⟩⟩)
        · rw [ite_eq_right h4, memoryCost_pure, clientResult_pure, clientState_pure]
          exact ⟨by omega, hj, Or.inl rfl, Or.inl rfl⟩
    · rw [ite_eq_right h2, memoryCost_pure, clientResult_pure, clientState_pure]
      exact ⟨by omega, hj, Or.inl rfl, Or.inl rfl⟩
  · rw [ite_eq_right h1, memoryCost_pure, clientResult_pure, clientState_pure]
    exact ⟨by omega, hj, Or.inl rfl, Or.inl rfl⟩

theorem odometerDualStep_realizes :
    Realizes .exact odometerDualStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        Fits w (d.1.1.1 + abelianScratch d.1.1.2) ∧ Fits w (d.1.1.2 * d.1.1.2) ∧
        d.1.2 ≤ d.1.1.2)
      (fun _ _ => 0) := by
  unfold odometerDualStep
  realize [odometerDualCarryStep_realizes]
  all_goals
    rcases d with ⟨⟨⟨base, n⟩, k⟩, ⟨ok, zRank⟩⟩
    dsimp only at *
    try exact h.1.of_le (by grind)
  intro _
  refine whileSafe_of_rank (fun _ st => st.2.2 ≠ 0) odometerDualCarryStep _ w ((base, n), k)
    (fun st _ => st.2.1 ≤ k) (fun st _ => if st.2.2 = 0 then 0 else k + 1 - st.2.1)
    (fun st _ _ h0 => by
      by_cases hc : st.2.2 = 0
      · exact not_not.mpr hc
      · simp only [hc, ↓reduceIte] at h0; omega)
    ?_ (m := k + 1) (a := ((ok, zRank), (0, 1))) (s := _) (Nat.zero_le _) (by simp)
  rintro ⟨⟨ok', zr⟩, ⟨j, cont⟩⟩ u hj hcont
  dsimp only at hj hcont ⊢
  obtain ⟨_, hj', hprog, _⟩ := odometerDualCarryStep_summary base n k ok' zr j cont u hj
  refine ⟨⟨h.1, h.2.1, h.2.2, hj⟩, hj', ?_⟩
  rcases hprog with h0 | hinc
  · simp [h0, hcont]; omega
  · simp only [hcont, ↓reduceIte, hinc]; split_ifs <;> omega

private theorem checkAddInnerStep_realizes :
    Realizes .exact checkAddInnerStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ =>
        Fits w (d.1.1.1.1 + abelianScratch d.1.1.1.2) ∧ Fits w (2 + d.1.1.1.2 * d.1.1.1.2) ∧
        d.1.1.2 ≤ d.1.1.1.2 ∧ d.1.2 < d.1.1.1.2 ∧ d.2.1 < d.1.1.1.2)
      (fun _ _ => 0) := by
  unfold checkAddInnerStep
  realize [odometerDualStep_realizes]
  all_goals
    rcases d with ⟨⟨⟨⟨base, n⟩, k⟩, a⟩, ⟨b, ⟨ok, zRank⟩⟩⟩
    dsimp only at *
    first
    | exact h.2.2.1
    | exact h.1.of_le (by grind)
    | exact h.2.1.of_le (by nlinarith)

private theorem checkAddOuterStep_realizes :
    Realizes .exact checkAddOuterStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        Fits w (d.1.1.1 + abelianScratch d.1.1.2) ∧ Fits w (2 + d.1.1.2 * d.1.1.2) ∧
        d.1.2 ≤ d.1.1.2 ∧ d.2.1 < d.1.1.2)
      (fun _ _ => 0) := by
  unfold checkAddOuterStep
  realize [copyRange_realizes, fillRange_realizes, checkAddInnerStep_realizes,
    odometerDigitsStep_realizes]
  all_goals
    rcases d with ⟨⟨⟨base, n⟩, k⟩, ⟨a, ok⟩⟩
    dsimp only at *
    first
    | exact h.2.2.1
    | exact h.1.of_le (by grind)
    | (refine iterationSafe_of_stepInv _ _ w _
         (fun rem (st : ℕ × (ℕ × ℕ)) _ => st.1 + rem = n) ?_
         (n := n) (a := (0, (1, a))) (s := _) (Nat.zero_add _)
       intro rem ⟨b, ok', zr⟩ t hsum
       dsimp only at hsum ⊢
       refine ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2, by omega⟩, ?_⟩
       unfold checkAddInnerStep; dsimp only
       rw [clientResult_bind_read]
       by_cases h1 : ok' = 1 ∧ zr < n
       · rw [ite_eq_left h1, clientResult_bind_read, clientResult_bind_read,
           clientResult_bind_read]
         by_cases h2 : t.mem (tauBase base n + a) < n ∧ t.mem (tauBase base n + b) < n
         · rw [ite_eq_left h2, clientResult_bind_read]
           split_ifs
           · rw [clientResult_bind, clientResult_pure]; dsimp only; omega
           · rw [clientResult_pure]; dsimp only; omega
           · rw [clientResult_pure]; dsimp only; omega
         · rw [ite_eq_right h2, clientResult_pure]; dsimp only; omega
       · rw [ite_eq_right h1, clientResult_pure]; dsimp only; omega)

theorem checkAddTableProg_realizes :
    Realizes .exact checkAddTableProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        Fits w (d.1.1 + abelianScratch d.1.2) ∧ Fits w (2 + d.1.2 * d.1.2))
      (fun _ _ => 0) := by
  unfold checkAddTableProg
  realize [fillRange_realizes, checkAddOuterStep_realizes]
  all_goals
    rcases d with ⟨⟨base, n⟩, k⟩
    dsimp only at *
    first
    | exact h.1.of_le (by grind)
    | (refine iterationSafe_of_stepInv _ _ w _
         (fun rem (st : ℕ × ℕ) _ => st.1 + rem = n) ?_ (n := n) (a := (0, 1)) (s := _)
         (Nat.zero_add _)
       intro rem ⟨a, ok⟩ t hsum
       dsimp only at hsum ⊢
       refine ⟨⟨h.1, h.2, by omega, by omega⟩, ?_⟩
       unfold checkAddOuterStep; dsimp only
       rw [clientResult_bind_read]
       by_cases h1 : ok = 1
       · rw [ite_eq_left h1, clientResult_bind, clientResult_bind, clientResult_bind]
         split_ifs
         · rw [clientResult_bind, clientResult_pure]; dsimp only; omega
         · rw [clientResult_pure]; dsimp only; omega
         · rw [clientResult_pure]; dsimp only; omega
       · rw [ite_eq_right h1, clientResult_pure]; dsimp only; omega)

theorem preservesAt_odometerDualStep {a base n k ok zRank : ℕ}
    (ha : a < bDigBase base n ∨ tauBase base n ≤ a) (hk : k ≤ n) :
    PreservesAt a (odometerDualStep (((base, n), k), (ok, zRank))) := by
  unfold odometerDualStep
  refine preservesAt_bind ?_ (fun _ _ => rfl)
  refine preservesAt_boundedWhile _ (fun ⟨⟨ok', zr⟩, ⟨j, cont⟩⟩ _ u => ?_) (k + 1) _
  by_cases hj : j ≤ k
  · rcases (odometerDualCarryStep_summary base n k ok' zr j cont u hj).2.2.2 with
      hu' | ⟨hjlt, vz, vb, _, _, hu'⟩
    · rw [hu']
    · rw [hu']; dsimp only
      rw [Function.update_of_ne (by grind), Function.update_of_ne (by grind)]
  · unfold odometerDualCarryStep; dsimp only
    rw [clientState_bind_read, ite_eq_right (fun h => hj (le_of_lt h.2.2.1)), clientState_pure]

theorem preservesAt_checkAddTableProg {a base n k : ℕ}
    (ha : a < aDigBase base n ∨ tauBase base n ≤ a) :
    PreservesAt a (checkAddTableProg ((base, n), k)) := by
  unfold checkAddTableProg; dsimp only
  by_cases hc : 1 ≤ n ∧ k ≤ n
  · rw [ite_eq_left hc]
    refine preservesAt_bind (fun t =>
      (fillRange_spec (aDigBase base n) 0 k t).2.1 a
        (by grind)) fun _ =>
      preservesAt_bind ?_ (fun _ _ => rfl)
    refine preservesAt_iterate_fst 1 fun x hx ok => ⟨fun t => ?_, fun t => ?_⟩
    · unfold checkAddOuterStep; dsimp only
      rw [clientState_bind_read]
      by_cases hok : ok = 1
      · rw [ite_eq_left hok, clientState_bind, clientState_bind, clientState_bind]
        have hcp : ((Memory.spec 0).clientState t
            (copyRange ((aDigBase base n, zDigBase base n), k))).mem a = t.mem a :=
          (copyRange_spec (Or.inl (by grind)) t).2.1 a
            (by grind)
        have hfl : ∀ u, ((Memory.spec 0).clientState u
            (fillRange ((bDigBase base n, 0), k))).mem a = u.mem a := fun u =>
          (fillRange_spec (bDigBase base n) 0 k u).2.1 a
            (by grind)
        have hin : ∀ u, ((Memory.spec 0).clientState u
            (iterate checkAddInnerStep (((base, n), k), x) n (0, (1, x)))).mem a = u.mem a :=
          fun u => (preservesAt_iterate_fst (1, x) fun b _ ⟨ok', zr⟩ => ⟨fun v => by
            unfold checkAddInnerStep; dsimp only; rw [clientState_bind_read]
            by_cases h1 : ok' = 1 ∧ zr < n
            · rw [ite_eq_left h1, clientState_bind_read, clientState_bind_read,
                clientState_bind_read]
              by_cases h2 : v.mem (tauBase base n + x) < n ∧ v.mem (tauBase base n + b) < n
              · rw [ite_eq_left h2, clientState_bind_read]
                split_ifs
                · rw [clientState_bind, clientState_pure]
                  exact preservesAt_odometerDualStep (by grind) hc.2 v
                all_goals rw [clientState_pure]
              · rw [ite_eq_right h2, clientState_pure]
            · rw [ite_eq_right h1, clientState_pure], fun v => by
            unfold checkAddInnerStep; dsimp only; rw [clientResult_bind_read]
            by_cases h1 : ok' = 1 ∧ zr < n
            · rw [ite_eq_left h1, clientResult_bind_read, clientResult_bind_read,
                clientResult_bind_read]
              by_cases h2 : v.mem (tauBase base n + x) < n ∧ v.mem (tauBase base n + b) < n
              · rw [ite_eq_left h2, clientResult_bind_read]
                split_ifs <;> simp only [clientResult_bind, clientResult_pure]
              · rw [ite_eq_right h2, clientResult_pure]
            · rw [ite_eq_right h1, clientResult_pure]⟩) u
        split_ifs
        · rw [clientState_bind, clientState_pure,
            preservesAt_odometerDigitsStep (by grind), hin, hfl, hcp]
        all_goals rw [clientState_pure, hin, hfl, hcp]
      · rw [ite_eq_right hok, clientState_pure]
    · unfold checkAddOuterStep; dsimp only; rw [clientResult_bind_read]
      by_cases hok : ok = 1
      · rw [ite_eq_left hok, clientResult_bind, clientResult_bind, clientResult_bind]
        split_ifs <;> simp only [clientResult_bind, clientResult_pure]
      · rw [ite_eq_right hok, clientResult_pure]
  · rw [ite_eq_right hc]; exact fun _ => rfl

theorem validHistory_odometerDualStep {w base n k ok zRank : ℕ} {s : Memory.State}
    (hs : AbelianMemReady w base n s) (hk : k ≤ n) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (odometerDualStep (((base, n), k), (ok, zRank)))) := by
  unfold odometerDualStep
  refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
  refine validHistory_boundedWhile_stateInv (w := w) (fun _ st => st.2.2 ≠ 0)
    odometerDualCarryStep ((base, n), k)
    (fun st u => AbelianMemReady w base n u ∧ st.2.1 ≤ k) ?_ (k + 1) ((ok, zRank), (0, 1)) s
    ⟨hs, Nat.zero_le _⟩
  rintro ⟨⟨ok', zr⟩, ⟨j, cont⟩⟩ u ⟨hu, hj⟩ hcont
  dsimp only at hj
  have hfr := hu.2.2
  have hfit_n : ∀ v ≤ n, Fits w v := fun v hv =>
    hu.1.frontier_fits.of_le (by grind)
  refine ⟨?_, ?_⟩
  · unfold odometerDualCarryStep; dsimp only
    refine validHistory_read_bind (by grind) ?_
    refine validHistory_ite (fun h1 => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_read_bind (by grind) ?_
    refine validHistory_read_bind (by grind) ?_
    refine validHistory_read_bind (by grind) ?_
    refine validHistory_read_bind (by grind) ?_
    refine validHistory_ite (fun h2 => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_ite (fun h3 => ?_) (fun _ => ?_)
    · refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_write_bind (by grind)
        (hfit_n _ (by omega)) ?_
      refine validHistory_ite (fun _ => ?_) (fun _ => ?_)
      · exact validHistory_write_bind (by grind)
          (hfit_n _ (by omega)) (validHistory_pure _ _ _)
      · exact validHistory_write_bind (by grind)
          (fits_zero w) (validHistory_pure _ _ _)
    · refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_write_bind (by grind)
        (fits_zero w) ?_
      refine validHistory_ite (fun _ => ?_) (fun _ => ?_)
      · exact validHistory_write_bind (by grind)
          (hfit_n _ (by omega)) (validHistory_pure _ _ _)
      · exact validHistory_write_bind (by grind)
          (fits_zero w) (validHistory_pure _ _ _)
  · obtain ⟨_, hj', _, hu'⟩ := odometerDualCarryStep_summary base n k ok' zr j cont u hj
    rcases hu' with hu' | ⟨_, vz, vb, hvz, hvb, hu'⟩
    · rw [hu']; exact ⟨hu, hj'⟩
    · rw [hu']
      exact ⟨abelianMemReady_write (abelianMemReady_write hu _ _ (hfit_n vz (le_of_lt hvz)))
        _ _ (hfit_n vb (le_of_lt hvb)), hj'⟩

private theorem validHistory_checkAddInner {w base n k a : ℕ} {s : Memory.State}
    (hs : AbelianMemReady w base n s) (hk : k ≤ n) (ha : a < n) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (iterate checkAddInnerStep (((base, n), k), a) n (0, (1, a)))) := by
  refine validHistory_iterate_stateInv (w := w) checkAddInnerStep (((base, n), k), a)
    (fun rem' (st : ℕ × (ℕ × ℕ)) v => AbelianMemReady w base n v ∧ st.1 + rem' = n) ?_
    n (0, (1, a)) s ⟨hs, Nat.zero_add _⟩
  rintro rem' ⟨b, ok', zr⟩ v ⟨hv, hsum'⟩
  dsimp only at hsum'
  have hfr := hv.2.2; have hbase := hv.2.1
  unfold checkAddInnerStep; dsimp only
  refine ⟨?_, ?_⟩
  · refine validHistory_read_bind (by grind) ?_
    refine validHistory_ite (fun h1 => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_read_bind (by grind) ?_
    refine validHistory_read_bind (by grind) ?_
    refine validHistory_read_bind (by grind) ?_
    refine validHistory_ite (fun h2 => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_read_bind
      (by nlinarith [h2.1, h2.2]) ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    exact validHistory_bind_step (validHistory_odometerDualStep hv hk) (validHistory_pure _ _ _)
  · rw [clientResult_bind_read, clientState_bind_read]
    by_cases h1 : ok' = 1 ∧ zr < n
    · rw [ite_eq_left h1, clientResult_bind_read, clientState_bind_read,
        clientResult_bind_read, clientState_bind_read,
        clientResult_bind_read, clientState_bind_read]
      by_cases h2 : v.mem (tauBase base n + a) < n ∧ v.mem (tauBase base n + b) < n
      · rw [ite_eq_left h2, clientResult_bind_read, clientState_bind_read]
        split_ifs
        · rw [clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
          exact ⟨MonotoneMemInv.pres hv (validHistory_odometerDualStep hv hk), by dsimp only; omega⟩
        · rw [clientResult_pure, clientState_pure]; exact ⟨hv, by dsimp only; omega⟩
        · rw [clientResult_pure, clientState_pure]; exact ⟨hv, by dsimp only; omega⟩
      · rw [ite_eq_right h2, clientResult_pure, clientState_pure]; exact ⟨hv, by dsimp only; omega⟩
    · rw [ite_eq_right h1, clientResult_pure, clientState_pure]; exact ⟨hv, by dsimp only; omega⟩

theorem validHistory_checkAddTableProg {w base n k : ℕ} {s : Memory.State}
    (hs : AbelianMemReady w base n s) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (checkAddTableProg ((base, n), k))) := by
  unfold checkAddTableProg
  refine validHistory_ite (fun hc => ?_) (fun _ => validHistory_pure _ _ _)
  have hfill : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (fillRange ((aDigBase base n, 0), k))) :=
    validHistory_fillRange hs
      (fun _ hu => by have := hu.2.2; grind)
      (fits_zero w)
  refine validHistory_bind_abelianReady hs hfill fun _ s1 hs1 => ?_
  refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
  refine validHistory_iterate_stateInv (w := w) checkAddOuterStep ((base, n), k)
    (fun rem (st : ℕ × ℕ) u => AbelianMemReady w base n u ∧ st.1 + rem = n) ?_
    n (0, 1) s1 ⟨hs1, Nat.zero_add _⟩
  rintro rem ⟨a, ok⟩ u ⟨hu, hsum⟩
  dsimp only at hsum
  unfold checkAddOuterStep; dsimp only
  refine ⟨?_, ?_⟩
  · refine validHistory_read_bind (by have := hu.2.2; grind) ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    have hcp : (Memory.spec w).ValidHistory u
        ((Memory.spec w).clientHistory u (copyRange ((aDigBase base n, zDigBase base n), k))) :=
      validHistory_copyRange hu (fun _ hv => hv.1)
        (fun _ hv => by have := hv.2.2; grind)
    refine validHistory_bind_abelianReady hu hcp fun _ u1 hu1 => ?_
    have hfb : (Memory.spec w).ValidHistory u1
        ((Memory.spec w).clientHistory u1 (fillRange ((bDigBase base n, 0), k))) :=
      validHistory_fillRange hu1
        (fun _ hv => by have := hv.2.2; grind)
        (fits_zero w)
    refine validHistory_bind_abelianReady hu1 hfb fun _ u2 hu2 => ?_
    refine validHistory_bind_abelianReady hu2 (validHistory_checkAddInner hu2 hc.2 (by omega))
      fun st u3 hu3 => ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    exact validHistory_bind_step
      (validHistory_odometerDigitsStep hu3
        (by have := hu3.2.2; grind) hc.2)
      (validHistory_pure _ _ _)
  · rw [clientResult_bind_read, clientState_bind_read]
    by_cases hok : ok = 1
    · rw [ite_eq_left hok]
      have hcp : (Memory.spec w).ValidHistory u
          ((Memory.spec w).clientHistory u (copyRange ((aDigBase base n, zDigBase base n), k))) :=
        validHistory_copyRange hu (fun _ hv => hv.1)
          (fun _ hv => by
            have := hv.2.2; grind)
      have hu1 := MonotoneMemInv.pres hu hcp
      have hfb : (Memory.spec w).ValidHistory _
          ((Memory.spec w).clientHistory _ (fillRange ((bDigBase base n, 0), k))) :=
        validHistory_fillRange hu1
          (fun _ hv => by have := hv.2.2; grind)
          (fits_zero w)
      have hu2 := MonotoneMemInv.pres hu1 hfb
      have hu3 := MonotoneMemInv.pres hu2 (validHistory_checkAddInner (a := a) hu2 hc.2 (by omega))
      rw [clientResult_bind, clientState_bind, clientResult_bind, clientState_bind,
        clientResult_bind, clientState_bind]
      split_ifs
      · rw [clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
        have hdig := validHistory_odometerDigitsStep (digBase := aDigBase base n) (ok := 1) hu3
          (by have := hu3.2.2; grind) hc.2
        exact ⟨MonotoneMemInv.pres hu3 hdig, by dsimp only; omega⟩
      · rw [clientResult_pure, clientState_pure]; exact ⟨hu3, by dsimp only; omega⟩
      · rw [clientResult_pure, clientState_pure]; exact ⟨hu3, by dsimp only; omega⟩
    · rw [ite_eq_right hok, clientResult_pure, clientState_pure]; exact ⟨hu, by dsimp only; omega⟩

/-- Per-transition cost and exact state evolution of `odometerDualStep`:
costs at most `7 * (carryCount d b + 1)` ops, returns `(1, mixedRadixRank d (a + b'))`,
and updates `bDig` and `zDig`. -/
theorem odometerDualStep_spec {base n k b : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)]
    (hb : b + 1 < n) (a : TupleGroup d) {s : Memory.State}
    (hord : OrdersAndStridesLoaded base n d s)
    (hbDig : TupleDigitsAt (bDigBase base n) (mixedRadixTuple d b) s)
    (hzDig : TupleDigitsAt (zDigBase base n) (a + mixedRadixTuple d b) s) :
    let zRank := mixedRadixRank d (a + mixedRadixTuple d b)
    let prog := odometerDualStep (((base, n), k), (1, zRank))
    let res := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    memoryCost prog s ≤ 7 * (carryCount d b + 1) ∧
    res = (1, mixedRadixRank d (a + mixedRadixTuple d (b + 1))) ∧
    TupleDigitsAt (bDigBase base n) (mixedRadixTuple d (b + 1)) s' ∧
    TupleDigitsAt (zDigBase base n) (a + mixedRadixTuple d (b + 1)) s' := by
  have hd_pos : ∀ i, 0 < d i := fun i => by have := hord.1 i; omega
  have hb_prod : b + 1 < ∏ i : Fin k, d i := hord.2.1.symm ▸ hb
  have hr_lt : carryCount d b < k := carryCount_lt hd_pos hb_prod
  have hk_le : k ≤ n :=
    le_trans (length_le_log_of_two_le hord.1 hord.2.1) (Nat.log_le_self 2 n)
  have hdb : outDBase base n + n ≤ bDigBase base n := by grind
  have hsb : strideBase base n + n ≤ bDigBase base n := by grind
  have hbz : bDigBase base n + n ≤ zDigBase base n := by grind
  have hzt : zDigBase base n + n ≤ tauBase base n := by grind
  let r := carryCount d b
  let partialInc (j : ℕ) : TupleGroup d :=
    fun i => if i.1 < j then (1 : ZMod (d i)) else 0
  have hinc_zero : partialInc 0 = 0 := funext fun i => by simp [partialInc]
  have hinc_succ : ∀ j (hj : j < k),
      partialInc (j + 1) = partialInc j + unitVec d ⟨j, hj⟩ := fun j hj => by
    funext i
    simp only [partialInc, Pi.add_apply, unitVec_apply]
    by_cases hij : i.1 < j
    · have h1 : i.1 < j + 1 := Nat.lt_succ_of_lt hij
      have h2 : i ≠ ⟨j, hj⟩ := fun h => by subst h; exact Nat.lt_irrefl _ hij
      simp [hij, h1, h2]
    · by_cases heq : i.1 = j
      · have h2 : i = ⟨j, hj⟩ := Fin.ext heq
        simp [h2]
      · have h1 : ¬ i.1 < j + 1 := by omega
        have h2 : i ≠ ⟨j, hj⟩ := fun h => heq (congrArg Fin.val h)
        simp [hij, h1, h2]
  have hinc_final : mixedRadixTuple d b + partialInc (r + 1) = mixedRadixTuple d (b + 1) :=
    mixedRadixTuple_add_carry_eq hd_pos hb_prod
  let Inv (st : (ℕ × ℕ) × (ℕ × ℕ)) (u : Memory.State) : Prop :=
    st.1.1 = 1 ∧
    (∀ x, x < bDigBase base n ∨ tauBase base n ≤ x → u.mem x = s.mem x) ∧
    (st.2.2 ≠ 0 → st.2.1 ≤ r ∧
      st.1.2 = mixedRadixRank d (a + mixedRadixTuple d b + partialInc st.2.1) ∧
      TupleDigitsAt (zDigBase base n) (a + mixedRadixTuple d b + partialInc st.2.1) u ∧
      (∀ i : Fin k, u.mem (bDigBase base n + i.1) =
        if i.1 < st.2.1 then 0 else (mixedRadixTuple d b i).val)) ∧
    (st.2.2 = 0 →
      st.1.2 = mixedRadixRank d (a + mixedRadixTuple d (b + 1)) ∧
      TupleDigitsAt (bDigBase base n) (mixedRadixTuple d (b + 1)) u ∧
      TupleDigitsAt (zDigBase base n) (a + mixedRadixTuple d (b + 1)) u)
  let rank (st : (ℕ × ℕ) × (ℕ × ℕ)) (_ : Memory.State) : ℕ :=
    if st.2.2 = 0 then 0 else r + 1 - st.2.1
  have hbw := boundedWhile_spec_and_cost (fun _ st => st.2.2 ≠ 0) odometerDualCarryStep
    ((base, n), k) Inv rank 7
    (fun st _ ⟨_, _, hlive, _⟩ h0 => by
      by_cases hc : st.2.2 = 0
      · exact not_not.mpr hc
      · have hle := (hlive hc).1
        simp only [rank, hc, ↓reduceIte] at h0; omega)
    (fun ⟨⟨ok', zr⟩, ⟨j, cont⟩⟩ u ⟨hok1, hpres, hlive, _⟩ hcont => by
      obtain ⟨hj_le, hzr_eq, huz, hub⟩ := hlive hcont
      dsimp only at hok1 hj_le hzr_eq huz hub hcont
      have hj_lt : j < k := lt_of_le_of_lt hj_le hr_lt
      let zCur : TupleGroup d := a + mixedRadixTuple d b + partialInc j
      have hzr_lt : zr < n := by
        rw [hzr_eq, ← hord.2.1]; exact mixedRadixRank_lt hd_pos zCur
      have hd_j : u.mem (outDBase base n + j) = d ⟨j, hj_lt⟩ :=
        (hpres _ (Or.inl (by omega))).trans (hord.2.2.1 ⟨j, hj_lt⟩)
      have hs_j : u.mem (strideBase base n + j) = prefixProd d j :=
        (hpres _ (Or.inl (by omega))).trans (hord.2.2.2 ⟨j, hj_lt⟩)
      have hdj2 : 2 ≤ d ⟨j, hj_lt⟩ := hord.1 ⟨j, hj_lt⟩
      have hdj_le : d ⟨j, hj_lt⟩ ≤ n := by
        rw [← hord.2.1]
        have h1 : d ⟨j, hj_lt⟩ ∣ ∏ i : Fin k, d i :=
          Finset.dvd_prod_of_mem d (Finset.mem_univ (⟨j, hj_lt⟩ : Fin k))
        exact Nat.le_of_dvd (Finset.prod_pos fun i _ => hd_pos i) h1
      have hsj_le : prefixProd d j ≤ n := by
        rw [← hord.2.1, ← prefixProd_full]
        exact prefixProd_mono hd_pos (Nat.le_of_lt hj_lt) le_rfl
      have hbj_eq : u.mem (bDigBase base n + j) = (mixedRadixTuple d b ⟨j, hj_lt⟩).val := by
        simpa [Nat.lt_irrefl] using hub ⟨j, hj_lt⟩
      have hzj_eq : u.mem (zDigBase base n + j) = (zCur ⟨j, hj_lt⟩).val := huz ⟨j, hj_lt⟩
      have hbj_lt : (mixedRadixTuple d b ⟨j, hj_lt⟩).val < d ⟨j, hj_lt⟩ := ZMod.val_lt _
      have hzj_lt : (zCur ⟨j, hj_lt⟩).val < d ⟨j, hj_lt⟩ := ZMod.val_lt _
      have hcost : memoryCost (odometerDualCarryStep
          (((base, n), k), ((ok', zr), (j, cont)))) u ≤ 7 :=
        (odometerDualCarryStep_summary base n k ok' zr j cont u (le_of_lt hj_lt)).1
      refine ⟨hcost, ?_⟩
      let zNext : TupleGroup d := zCur + unitVec d ⟨j, hj_lt⟩
      have hzNext_eq : zNext = a + mixedRadixTuple d b + partialInc (j + 1) := by
        dsimp only [zNext, zCur]; rw [hinc_succ j hj_lt, add_assoc]
      have hzNext_lt : mixedRadixRank d zNext < n := by
        rw [← hord.2.1]; exact mixedRadixRank_lt hd_pos zNext
      have hrank_upd := mixedRadixRank_add_unitVec hord.1 zCur ⟨j, hj_lt⟩
      have h1lt_j : Fact (1 < d ⟨j, hj_lt⟩) := ⟨by omega⟩
      have huz_step : ∀ (u' : Memory.State),
          (∀ i : Fin k, u'.mem (zDigBase base n + i.1) =
            if i.1 = j then (if (zCur ⟨j, hj_lt⟩).val + 1 < d ⟨j, hj_lt⟩
              then (zCur ⟨j, hj_lt⟩).val + 1 else 0)
            else u.mem (zDigBase base n + i.1)) →
          TupleDigitsAt (zDigBase base n) zNext u' := fun u' hu' i => by
        rw [hu' i]
        by_cases hij : i.1 = j
        · have hi_eq : i = ⟨j, hj_lt⟩ := Fin.ext hij
          subst hi_eq
          simp only [↓reduceIte, zNext, Pi.add_apply, unitVec_apply, ZMod.val_add,
            @ZMod.val_one _ h1lt_j]
          split_ifs with hlt
          · exact (Nat.mod_eq_of_lt hlt).symm
          · have hmax : (zCur ⟨j, hj_lt⟩).val + 1 = d ⟨j, hj_lt⟩ := by omega
            rw [hmax, Nat.mod_self]
        · have hne : i ≠ ⟨j, hj_lt⟩ := fun h => hij (congrArg Fin.val h)
          simp [hij, huz i, zNext, Pi.add_apply, unitVec_apply, hne]; rfl
      have hfinish_b : ∀ (zr' : ℕ) (uz : Memory.State),
          zr' = mixedRadixRank d zNext →
          (∀ x, x < bDigBase base n ∨ tauBase base n ≤ x → uz.mem x = s.mem x) →
          (∀ i : Fin k, uz.mem (bDigBase base n + i.1) =
            if i.1 < j then 0 else (mixedRadixTuple d b i).val) →
          TupleDigitsAt (zDigBase base n) zNext uz →
          let progB : Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ)) :=
            if (mixedRadixTuple d b ⟨j, hj_lt⟩).val + 1 < d ⟨j, hj_lt⟩ then do
              Memory.write (bDigBase base n + j) ((mixedRadixTuple d b ⟨j, hj_lt⟩).val + 1)
              pure ((1, zr'), (j + 1, 0))
            else do
              Memory.write (bDigBase base n + j) 0
              pure ((1, zr'), (j + 1, 1))
          Inv ((Memory.spec 0).clientResult uz progB) ((Memory.spec 0).clientState uz progB) ∧
          rank ((Memory.spec 0).clientResult uz progB) ((Memory.spec 0).clientState uz progB) <
            rank ((ok', zr), (j, cont)) u := by
        intro zr' uz hzr' hpresz hubz huzz
        dsimp only
        by_cases hlt_r : j < r
        · have hmax : (mixedRadixTuple d b ⟨j, hj_lt⟩).val + 1 = d ⟨j, hj_lt⟩ := by
            rw [mixedRadixTuple_val_eq hd_pos]
            exact digit_eq_sub_one_of_lt_carryCount d b (j := ⟨j, hj_lt⟩) hlt_r
          rw [ite_eq_right (by omega), clientResult_bind_write, clientState_bind_write,
            clientResult_pure, clientState_pure]
          refine ⟨⟨rfl,
            fun x hx => by dsimp only; rw [Function.update_of_ne (by omega)]; exact hpresz x hx,
            fun _ => ⟨by dsimp only; omega, hzNext_eq ▸ hzr', fun i => by
              dsimp only; rw [Function.update_of_ne (by omega)]
              simpa only [hzNext_eq] using huzz i,
              fun i => by
                dsimp only
                by_cases hij : i.1 = j
                · rw [hij, Function.update_self]; simp
                · rw [Function.update_of_ne (by omega), hubz i]
                  by_cases hil : i.1 < j
                  · simp [hil, Nat.lt_succ_of_lt hil]
                  · have : ¬ i.1 < j + 1 := by omega
                    simp [hil, this]⟩,
            fun h => absurd h Nat.one_ne_zero⟩, ?_⟩
          simp only [rank, Nat.one_ne_zero, ↓reduceIte, hcont]; omega
        · have hjeq : j = r := by omega
          have hdig_lt : (mixedRadixTuple d b ⟨j, hj_lt⟩).val + 1 < d ⟨j, hj_lt⟩ := by
            rw [mixedRadixTuple_val_eq hd_pos]
            have h := digit_add_one_lt_of_eq_carryCount hd_pos b hr_lt
            have hj' : (⟨r, hr_lt⟩ : Fin k) = ⟨j, hj_lt⟩ := Fin.ext hjeq.symm
            dsimp only [r] at hjeq hj'
            simpa only [hj', hjeq] using h
          have hzNext_fin : zNext = a + mixedRadixTuple d (b + 1) := by
            rw [hzNext_eq, hjeq, add_assoc, hinc_final]
          rw [ite_eq_left hdig_lt, clientResult_bind_write, clientState_bind_write,
            clientResult_pure, clientState_pure]
          refine ⟨⟨rfl,
            fun x hx => by dsimp only; rw [Function.update_of_ne (by omega)]; exact hpresz x hx,
            fun h => absurd rfl h,
            fun _ => ⟨hzNext_fin ▸ hzr', fun i => by
              dsimp only
              rw [mixedRadixTuple_succ_val hord.1 hb_prod i]
              by_cases hij : i.1 = j
              · have hi_eq : i = ⟨j, hj_lt⟩ := Fin.ext hij
                subst hi_eq; rw [Function.update_self]; dsimp only [r] at hjeq; simp [hjeq]
              · rw [Function.update_of_ne (by omega), hubz i]
                by_cases hil : i.1 < j
                · have : i.1 < carryCount d b := by omega
                  simp [hil, this]
                · have h1 : ¬ i.1 < carryCount d b := by omega
                  have h2 : i.1 ≠ carryCount d b := by omega
                  simp [hil, h1, h2],
              fun i => by
                dsimp only; rw [Function.update_of_ne (by omega)]
                simpa only [hzNext_fin] using huzz i⟩⟩, ?_⟩
          simp only [rank, ↓reduceIte, hcont]; omega
      unfold odometerDualCarryStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read,
        ite_eq_left ⟨hok1, hcont, hj_lt, hzr_lt⟩,
        clientResult_bind_read, clientState_bind_read,
        clientResult_bind_read, clientState_bind_read,
        clientResult_bind_read, clientState_bind_read,
        clientResult_bind_read, clientState_bind_read,
        hd_j, hs_j, hbj_eq, hzj_eq,
        ite_eq_left ⟨hdj2, hdj_le, hsj_le, hbj_lt, hzj_lt⟩]
      by_cases hz_lt : (zCur ⟨j, hj_lt⟩).val + 1 < d ⟨j, hj_lt⟩
      · rw [ite_eq_left hz_lt] at hrank_upd ⊢
        have hzr'_eq : zr + prefixProd d j = mixedRadixRank d zNext := by
          rw [hzr_eq, hrank_upd]
        rw [ite_eq_left (hzr'_eq.symm ▸ hzNext_lt), clientResult_bind_write, clientState_bind_write]
        exact hfinish_b (zr + prefixProd d j) _ hzr'_eq
          (fun x hx => by dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres x hx)
          (fun i => by dsimp only; rw [Function.update_of_ne (by omega)]; exact hub i)
          (huz_step _ fun i => by
            dsimp only
            by_cases hij : i.1 = j
            · rw [hij, Function.update_self, ite_eq_left rfl, ite_eq_left hz_lt]
            · rw [Function.update_of_ne (by omega), ite_eq_right hij])
      · rw [ite_eq_right hz_lt] at hrank_upd ⊢
        rcases hrank_upd with ⟨hdelta_le, hzr'_eq⟩
        rw [ite_eq_left (hzr_eq.symm ▸ hdelta_le), clientResult_bind_write, clientState_bind_write]
        exact hfinish_b (zr - (d ⟨j, hj_lt⟩ - 1) * prefixProd d j) _
          (by rw [hzr_eq, hzr'_eq])
          (fun x hx => by dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres x hx)
          (fun i => by dsimp only; rw [Function.update_of_ne (by omega)]; exact hub i)
          (huz_step _ fun i => by
            dsimp only
            by_cases hij : i.1 = j
            · rw [hij, Function.update_self, ite_eq_left rfl, ite_eq_right hz_lt]
            · rw [Function.update_of_ne (by omega), ite_eq_right hij]))
    (k + 1) ((1, mixedRadixRank d (a + mixedRadixTuple d b)), (0, 1)) s
    ⟨rfl, fun _ _ => rfl,
      fun _ => ⟨Nat.zero_le _, by simp [hinc_zero], by simpa [hinc_zero] using hzDig,
        fun i => by simp [hbDig i]⟩,
      fun h => absurd h Nat.one_ne_zero⟩
    (by simp only [rank, Nat.one_ne_zero, ↓reduceIte, Nat.sub_zero]; omega)
  unfold odometerDualStep; dsimp only
  rw [memoryCost_bind', memoryCost_pure, Nat.add_zero, clientResult_bind, clientState_bind,
    clientResult_pure, clientState_pure]
  rcases hbw with ⟨hcost, ⟨hok1, _, _, hdone⟩, hstop⟩
  obtain ⟨hzr, hbd, hzd⟩ := hdone (not_not.mp hstop)
  simp only [rank, Nat.one_ne_zero, ↓reduceIte, Nat.sub_zero] at hcost
  exact ⟨hcost, Prod.ext hok1 hzr, hbd, hzd⟩

/-- Per-row cost helper for the inner loop of `checkAddTableProg`. -/
private theorem memoryCost_checkAddInner_le {base n k a : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)]
    (hn : 1 ≤ n) (hk : k ≤ n) (ha : a < n) {u2 : Memory.State}
    (hu2_ord : OrdersAndStridesLoaded base n d u2)
    (hu2_a : TupleDigitsAt (aDigBase base n) (mixedRadixTuple d a) u2)
    (hu2_b : TupleDigitsAt (bDigBase base n) (mixedRadixTuple d 0) u2)
    (hu2_z : TupleDigitsAt (zDigBase base n) (mixedRadixTuple d a + mixedRadixTuple d 0) u2) :
    let prog := iterate checkAddInnerStep (((base, n), k), a) n (0, (1, a))
    memoryCost prog u2 ≤ 19 * n ∧
    OrdersAndStridesLoaded base n d ((Memory.spec 0).clientState u2 prog) ∧
    TupleDigitsAt (aDigBase base n) (mixedRadixTuple d a)
      ((Memory.spec 0).clientState u2 prog) := by
  have hd_pos : ∀ i, 0 < d i := fun i => by have := hu2_ord.1 i; omega
  have ha_rank : a = mixedRadixRank d (mixedRadixTuple d a + mixedRadixTuple d 0) := by
    have h0 : mixedRadixTuple d 0 = 0 := funext fun i => by
      rw [mixedRadixTuple_apply, Nat.zero_div, Nat.zero_mod, Nat.cast_zero]; rfl
    rw [h0, add_zero, mixedRadixRank_mixedRadixTuple hd_pos (hu2_ord.2.1.symm ▸ ha)]
  let InvIn (b : ℕ) (st : ℕ × ℕ) (v : Memory.State) : Prop :=
    OrdersAndStridesLoaded base n d v ∧
    TupleDigitsAt (aDigBase base n) (mixedRadixTuple d a) v ∧
    (st.1 = 1 → b < n →
      st.2 = mixedRadixRank d (mixedRadixTuple d a + mixedRadixTuple d b) ∧
      TupleDigitsAt (bDigBase base n) (mixedRadixTuple d b) v ∧
      TupleDigitsAt (zDigBase base n) (mixedRadixTuple d a + mixedRadixTuple d b) v)
  have hinner := memoryCost_iterate_sum checkAddInnerStep (((base, n), k), a) InvIn
    (fun b => if b + 1 < n then 5 + 7 * (carryCount d b + 1) else 5) n
    (fun b ⟨ok', zr⟩ v _ ⟨hvord, hva, hvok⟩ => by
      unfold checkAddInnerStep; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read,
        clientResult_bind_read, clientState_bind_read]
      by_cases h1 : ok' = 1 ∧ zr < n
      · rw [ite_eq_left h1, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
          clientState_bind_read, clientResult_bind_read, clientState_bind_read]
        by_cases h2 : v.mem (tauBase base n + a) < n ∧ v.mem (tauBase base n + b) < n
        · rw [ite_eq_left h2, memoryCost_bind', memoryCost_read, clientResult_read,
            clientState_read, clientResult_bind_read, clientState_bind_read]
          by_cases h3 : v.mem (addAddr n (v.mem (tauBase base n + a))
              (v.mem (tauBase base n + b))) = v.mem (tauBase base n + zr)
          · rw [ite_eq_left h3]
            by_cases hb_lt : b + 1 < n
            · obtain ⟨hzr_eq, hvb, hvz⟩ := hvok h1.1 (by omega)
              dsimp only at hzr_eq hvb hvz
              have hdual := odometerDualStep_spec hb_lt (mixedRadixTuple d a) hvord hvb hvz
              dsimp only at hdual; rw [← hzr_eq] at hdual
              have hpres_d : ∀ x, x < bDigBase base n ∨ tauBase base n ≤ x →
                  ((Memory.spec 0).clientState v
                    (odometerDualStep (((base, n), k), (1, zr)))).mem x = v.mem x :=
                fun x hx => preservesAt_odometerDualStep hx hk v
              rw [ite_eq_left hb_lt, ite_eq_left hb_lt, memoryCost_bind', memoryCost_pure,
                Nat.add_zero, clientResult_bind, clientState_bind, clientResult_pure,
                clientState_pure]
              refine ⟨by omega, rfl,
                ordersAndStridesLoaded_of_preserves hvord fun x _ hx2 =>
                  hpres_d x (Or.inl (by grind)),
                fun j => (hpres_d _ (Or.inl (by grind))).trans (hva j),
                fun _ _ => ⟨by rw [hdual.2.1], hdual.2.2.1, hdual.2.2.2⟩⟩
            · rw [ite_eq_right hb_lt, ite_eq_right hb_lt, memoryCost_pure, clientResult_pure,
                clientState_pure]
              exact ⟨by omega, rfl, hvord, hva, fun _ h => by omega⟩
          · rw [ite_eq_right h3, memoryCost_pure, clientResult_pure, clientState_pure]
            exact ⟨by split_ifs <;> omega, rfl, hvord, hva, fun h => absurd h Nat.zero_ne_one⟩
        · rw [ite_eq_right h2, memoryCost_pure, clientResult_pure, clientState_pure]
          exact ⟨by split_ifs <;> omega, rfl, hvord, hva, fun h => absurd h Nat.zero_ne_one⟩
      · rw [ite_eq_right h1, memoryCost_pure, clientResult_pure, clientState_pure]
        exact ⟨by split_ifs <;> omega, rfl, hvord, hva, fun h => absurd h Nat.zero_ne_one⟩)
    n 0 (1, a) u2 (by omega) ⟨hu2_ord, hu2_a, fun _ _ => ⟨ha_rank, hu2_b, hu2_z⟩⟩
  have hsum_in :
      ∑ t ∈ Finset.range n,
        (if 0 + t + 1 < n then 5 + 7 * (carryCount d (0 + t) + 1) else 5) ≤ 19 * n := by
    have hsplit : ∑ t ∈ Finset.range n,
        (if 0 + t + 1 < n then 5 + 7 * (carryCount d (0 + t) + 1) else 5) =
      (∑ t ∈ Finset.range (n - 1), (5 + 7 * (carryCount d t + 1))) + 5 := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn1, Finset.sum_range_succ]
      simp only [Nat.zero_add, lt_self_iff_false, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_range] at ht
      rw [ite_eq_left (by omega)]
    rw [hsplit, ← Fin.sum_univ_eq_sum_range, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hcc := sum_carryCount_add_one_le hu2_ord.1 hu2_ord.2.1
    omega
  exact ⟨hinner.1.trans hsum_in, hinner.2.2.1, hinner.2.2.2.1⟩

/-- `O(n²)` memory-cost bound for `checkAddTableProg` whenever `OrdersAndStridesLoaded` holds
(valid unconditionally for every table `A`, group or non-group). -/
theorem memoryCost_checkAddTableProg_le {base n k : ℕ} {d : Fin k → ℕ}
    {s : Memory.State} (hord : OrdersAndStridesLoaded base n d s) :
    memoryCost (checkAddTableProg ((base, n), k)) s ≤ 27 * (n * n) + 12 * n + 4 := by
  have hd_pos : ∀ i, 0 < d i := fun i => by have := hord.1 i; omega
  have : ∀ i, NeZero (d i) := fun i => ⟨(hd_pos i).ne'⟩
  unfold checkAddTableProg; dsimp only
  by_cases hc : 1 ≤ n ∧ k ≤ n
  · rw [ite_eq_left hc, memoryCost_bind', memoryCost_bind', memoryCost_pure, Nat.add_zero]
    have hc_fill0 := memoryCost_fillRange_le ((aDigBase base n, 0), k) s
    dsimp only at hc_fill0
    let s1 := (Memory.spec 0).clientState s (fillRange ((aDigBase base n, 0), k))
    have hs1 := fillRange_spec (aDigBase base n) 0 k s
    have hord1 : OrdersAndStridesLoaded base n d s1 :=
      ordersAndStridesLoaded_of_preserves hord fun x hx1 hx2 =>
        hs1.2.1 x (Or.inl (by omega))
    have haDig1 : TupleDigitsAt (aDigBase base n) (mixedRadixTuple d 0) s1 := fun j => by
      rw [mixedRadixTuple_val_eq hd_pos, Nat.zero_div, Nat.zero_mod, hs1.1 j.1 j.2]
    let InvOuter (a : ℕ) (ok : ℕ) (u : Memory.State) : Prop :=
      OrdersAndStridesLoaded base n d u ∧
      (ok = 1 → a < n → TupleDigitsAt (aDigBase base n) (mixedRadixTuple d a) u)
    have houter : ∀ rem a ok u, a + rem = n → InvOuter a ok u →
        memoryCost (iterate checkAddOuterStep ((base, n), k) rem (a, ok)) u ≤
          ∑ t ∈ Finset.range rem,
            (if a + t + 1 < n then 23 * n + 4 * (carryCount d (a + t) + 1) else 23 * n) := by
      intro rem
      induction rem with
      | zero => intro _ _ _ _ _; simp [iterate, memoryCost_pure]
      | succ rem ih =>
        intro a ok u hsum ⟨huord, huaDig⟩
        have ha_lt : a < n := by omega
        have hiter : iterate checkAddOuterStep ((base, n), k) (rem + 1) (a, ok) =
            (checkAddOuterStep (((base, n), k), (a, ok)) >>=
              iterate checkAddOuterStep ((base, n), k) rem) := rfl
        rw [hiter, memoryCost_bind', Finset.sum_range_succ']
        have hshift : ∀ t,
            (if a + (t + 1) + 1 < n then 23 * n + 4 * (carryCount d (a + (t + 1)) + 1)
              else 23 * n) =
            (if a + 1 + t + 1 < n then 23 * n + 4 * (carryCount d (a + 1 + t) + 1)
              else 23 * n) := fun t => by
          have : a + (t + 1) = a + 1 + t := by omega
          rw [this]
        simp_rw [hshift, Nat.add_zero]
        let tail := iterate checkAddOuterStep ((base, n), k) rem
        change memoryCost (checkAddOuterStep (((base, n), k), (a, ok))) u +
          memoryCost (tail ((Memory.spec 0).clientResult u
            (checkAddOuterStep (((base, n), k), (a, ok)))))
            ((Memory.spec 0).clientState u (checkAddOuterStep (((base, n), k), (a, ok)))) ≤ _
        unfold checkAddOuterStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientState_read,
          clientResult_bind_read, clientState_bind_read]
        by_cases hok : ok = 1
        · rw [ite_eq_left hok]
          have hcp := copyRange_spec (src := aDigBase base n) (dst := zDigBase base n) (len := k)
            (Or.inl (by grind)) u
          have hc_cp := memoryCost_copyRange_le ((aDigBase base n, zDigBase base n), k) u
          dsimp only at hc_cp
          let u1 := (Memory.spec 0).clientState u
            (copyRange ((aDigBase base n, zDigBase base n), k))
          have hfb := fillRange_spec (bDigBase base n) 0 k u1
          have hc_fb := memoryCost_fillRange_le ((bDigBase base n, 0), k) u1
          dsimp only at hc_fb
          let u2 := (Memory.spec 0).clientState u1 (fillRange ((bDigBase base n, 0), k))
          have hu2_ord : OrdersAndStridesLoaded base n d u2 :=
            ordersAndStridesLoaded_of_preserves huord fun x hx1 hx2 =>
              (hfb.2.1 x (Or.inl (by grind))).trans
                (hcp.2.1 x (Or.inl (by grind)))
          have hu2_a : TupleDigitsAt (aDigBase base n) (mixedRadixTuple d a) u2 := fun j => by
            rw [hfb.2.1 _ (Or.inl (by grind)),
              hcp.2.1 _ (Or.inl (by grind))]
            exact huaDig hok ha_lt j
          have hu2_b : TupleDigitsAt (bDigBase base n) (mixedRadixTuple d 0) u2 := fun j => by
            rw [mixedRadixTuple_val_eq hd_pos, Nat.zero_div, Nat.zero_mod, hfb.1 j.1 j.2]
          have hu2_z : TupleDigitsAt (zDigBase base n)
              (mixedRadixTuple d a + mixedRadixTuple d 0) u2 := fun j => by
            have h0 : mixedRadixTuple d 0 = 0 := funext fun i => by
              rw [mixedRadixTuple_apply, Nat.zero_div, Nat.zero_mod, Nat.cast_zero]; rfl
            rw [h0, add_zero, hfb.2.1 _ (Or.inr (by grind)),
              hcp.1 j.1 j.2]
            exact huaDig hok ha_lt j
          obtain ⟨hcost_in, hu3_ord, hu3_a⟩ :=
            memoryCost_checkAddInner_le hc.1 hc.2 ha_lt hu2_ord hu2_a hu2_b hu2_z
          let u3 := (Memory.spec 0).clientState u2
            (iterate checkAddInnerStep (((base, n), k), a) n (0, (1, a)))
          rw [memoryCost_bind', memoryCost_bind', memoryCost_bind',
            clientResult_bind, clientState_bind,
            clientResult_bind, clientState_bind, clientResult_bind, clientState_bind]
          by_cases hst : ((Memory.spec 0).clientResult u2
              (iterate checkAddInnerStep (((base, n), k), a) n (0, (1, a)))).2.1 = 1
          · rw [ite_eq_left hst]
            by_cases ha1_lt : a + 1 < n
            · rw [ite_eq_left ha1_lt, ite_eq_left ha1_lt, memoryCost_bind', memoryCost_pure,
                Nat.add_zero, clientResult_bind, clientState_bind,
                clientResult_pure, clientState_pure]
              have hdig_step := odometerDigitsStep_spec (digBase := aDigBase base n)
                (Or.inl (by grind)) ha1_lt hu3_ord hu3_a
              have hpres_a : ∀ x, x < aDigBase base n ∨ aDigBase base n + k ≤ x →
                  ((Memory.spec 0).clientState u3
                    (odometerDigitsStep (((base, n), (aDigBase base n, k)), 1))).mem x =
                    u3.mem x := fun x hx => preservesAt_odometerDigitsStep hx u3
              have hih := ih (a + 1) 1 _ (by omega)
                ⟨ordersAndStridesLoaded_of_preserves hu3_ord fun x hx1 hx2 =>
                  hpres_a x (Or.inl hx2), fun _ _ => hdig_step.2.2⟩
              have hc_dig := hdig_step.1
              have hres_dig := hdig_step.2.1
              dsimp only [tail, u3, u2, u1] at hih hc_dig hres_dig hcost_in hc_fb hc_cp ⊢
              rw [hres_dig]
              omega
            · rw [ite_eq_right ha1_lt, ite_eq_right ha1_lt, memoryCost_pure,
                clientResult_pure, clientState_pure]
              have hih := ih (a + 1) 1 u3 (by omega) ⟨hu3_ord, fun _ h => by omega⟩
              dsimp only [tail, u3, u2, u1] at hih hcost_in hc_fb hc_cp ⊢
              omega
          · rw [ite_eq_right hst, memoryCost_pure, clientResult_pure, clientState_pure]
            have hih := ih (a + 1) 0 u3 (by omega)
              ⟨hu3_ord, fun h => absurd h Nat.zero_ne_one⟩
            dsimp only [tail, u3, u2, u1] at hih hcost_in hc_fb hc_cp ⊢
            split_ifs <;> omega
        · rw [ite_eq_right hok, memoryCost_pure, clientResult_pure, clientState_pure]
          have hih := ih (a + 1) 0 u (by omega) ⟨huord, fun h => absurd h Nat.zero_ne_one⟩
          dsimp only [tail] at hih ⊢
          split_ifs <;> omega
    have hc_all := houter n 0 1 s1 (Nat.zero_add n) ⟨hord1, fun _ _ => haDig1⟩
    have hsum_out :
        ∑ t ∈ Finset.range n,
          (if 0 + t + 1 < n then 23 * n + 4 * (carryCount d (0 + t) + 1) else 23 * n) ≤
        23 * (n * n) + 8 * n := by
      have hsplit : ∑ t ∈ Finset.range n,
          (if 0 + t + 1 < n then 23 * n + 4 * (carryCount d (0 + t) + 1) else 23 * n) =
        (∑ t ∈ Finset.range (n - 1), (23 * n + 4 * (carryCount d t + 1))) + 23 * n := by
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
      have hmul : (n - 1) * (23 * n) + 23 * n = 23 * (n * n) := by
        have hn1 : (n - 1) + 1 = n := by omega
        calc (n - 1) * (23 * n) + 23 * n = ((n - 1) + 1) * (23 * n) := by ring
          _ = n * (23 * n) := by rw [hn1]
          _ = 23 * (n * n) := by ring
      omega
    dsimp only [s1] at hc_all
    omega
  · rw [ite_eq_right hc, memoryCost_pure]; omega

/-! ### 4. Semantic Evaluation Lemmas for Spec Modules -/

/-- Operational transition of `copyGenFromTauStep` when `stride[i] < n`. -/
theorem copyGenFromTauStep_of_lt {base n i si : ℕ} {u : Memory.State}
    (hsi : u.mem (strideBase base n + i) = si) (hlt : si < n) :
    let prog := copyGenFromTauStep ((base, n), i)
    (Memory.spec 0).clientResult u prog = i + 1 ∧
    (Memory.spec 0).clientState u prog =
      ⟨Function.update u.mem (outGBase base n + i) (u.mem (tauBase base n + si)), u.frontier⟩ := by
  dsimp only; unfold copyGenFromTauStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, hsi, ite_eq_left hlt,
    clientResult_bind_read, clientState_bind_read, clientResult_bind_write,
    clientState_bind_write, clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Operational reduction of `checkTauBijectionProg` when `k ≤ n`. -/
theorem checkTauBijectionProg_of_le {base n k : ℕ} (hk : k ≤ n) (s : Memory.State) :
    let s1 := (Memory.spec 0).clientState s (fillRange ((seenTauBase base n, 0), n))
    let itB := iterate checkTauBijStep (base, n) n (0, 1)
    let stB := (Memory.spec 0).clientResult s1 itB
    let s2 := (Memory.spec 0).clientState s1 itB
    let prog := checkTauBijectionProg ((base, n), k)
    (Memory.spec 0).clientResult s prog = (if stB.2 = 1 then 1 else 0) ∧
    (Memory.spec 0).clientState s prog =
      (if stB.2 = 1 then (Memory.spec 0).clientState s2 (iterate copyGenFromTauStep (base, n) k 0)
       else s2) := by
  dsimp only; unfold checkTauBijectionProg; dsimp only
  rw [ite_eq_left hk, clientResult_bind, clientState_bind, clientResult_bind, clientState_bind]
  by_cases h : ((Memory.spec 0).clientResult
      ((Memory.spec 0).clientState s (fillRange ((seenTauBase base n, 0), n)))
      (iterate checkTauBijStep (base, n) n (0, 1))).2 = 1
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, clientResult_bind, clientState_bind,
      clientResult_pure, clientState_pure]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
    exact ⟨clientResult_pure _ _, clientState_pure _ _⟩

/-- Operational transition of `checkAddInnerStep`. -/
theorem checkAddInnerStep_run (base n k a b ok' zr : ℕ) (v : Memory.State) :
    let prog := checkAddInnerStep ((((base, n), k), a), (b, (ok', zr)))
    let ta := v.mem (tauBase base n + a)
    let tb := v.mem (tauBase base n + b)
    let tz := v.mem (tauBase base n + zr)
    (ok' = 1 ∧ zr < n → ta < n ∧ tb < n → v.mem (addAddr n ta tb) = tz →
      (b + 1 < n →
        let od := odometerDualStep (((base, n), k), (1, zr))
        (Memory.spec 0).clientResult v prog = (b + 1, (Memory.spec 0).clientResult v od) ∧
        (Memory.spec 0).clientState v prog = (Memory.spec 0).clientState v od) ∧
      (¬ b + 1 < n →
        (Memory.spec 0).clientResult v prog = (b + 1, (1, zr)) ∧
        (Memory.spec 0).clientState v prog = v)) ∧
    (ok' = 1 ∧ zr < n → ta < n ∧ tb < n → v.mem (addAddr n ta tb) ≠ tz →
      (Memory.spec 0).clientResult v prog = (b + 1, (0, zr)) ∧
      (Memory.spec 0).clientState v prog = v) ∧
    (¬ (ok' = 1 ∧ zr < n) →
      (Memory.spec 0).clientResult v prog = (b + 1, (0, zr)) ∧
      (Memory.spec 0).clientState v prog = v) := by
  dsimp only; unfold checkAddInnerStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read]
  refine ⟨fun h1 h2 h3 => ?_, fun h1 h2 h3 => ?_, fun h1 => ?_⟩
  · rw [ite_eq_left h1, clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
      clientState_bind_read, clientResult_bind_read, clientState_bind_read, ite_eq_left h2,
      clientResult_bind_read, clientState_bind_read, ite_eq_left h3]
    exact ⟨fun hb => by
        rw [ite_eq_left hb, clientResult_bind, clientState_bind, clientResult_pure,
          clientState_pure]; exact ⟨rfl, rfl⟩,
      fun hb => by rw [ite_eq_right hb, clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩⟩
  · rw [ite_eq_left h1, clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
      clientState_bind_read, clientResult_bind_read, clientState_bind_read, ite_eq_left h2,
      clientResult_bind_read, clientState_bind_read, ite_eq_right h3, clientResult_pure,
      clientState_pure]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right h1, clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩

/-- Operational transition of `checkAddOuterStep`. -/
theorem checkAddOuterStep_run (base n k a ok : ℕ) (u : Memory.State) :
    let prog := checkAddOuterStep (((base, n), k), (a, ok))
    (ok = 1 →
      let u1 := (Memory.spec 0).clientState u (copyRange ((aDigBase base n, zDigBase base n), k))
      let u2 := (Memory.spec 0).clientState u1 (fillRange ((bDigBase base n, 0), k))
      let itIn := iterate checkAddInnerStep (((base, n), k), a) n (0, (1, a))
      let stIn := (Memory.spec 0).clientResult u2 itIn
      let u3 := (Memory.spec 0).clientState u2 itIn
      (stIn.2.1 = 1 ∧ a + 1 < n →
        let od := odometerDigitsStep (((base, n), (aDigBase base n, k)), 1)
        (Memory.spec 0).clientResult u prog = (a + 1, (Memory.spec 0).clientResult u3 od) ∧
        (Memory.spec 0).clientState u prog = (Memory.spec 0).clientState u3 od) ∧
      (¬ (stIn.2.1 = 1 ∧ a + 1 < n) →
        (Memory.spec 0).clientResult u prog = (a + 1, if stIn.2.1 = 1 then 1 else 0) ∧
        (Memory.spec 0).clientState u prog = u3)) ∧
    (ok ≠ 1 →
      (Memory.spec 0).clientResult u prog = (a + 1, 0) ∧
      (Memory.spec 0).clientState u prog = u) := by
  dsimp only; unfold checkAddOuterStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read]
  refine ⟨fun hok => ?_, fun hok => by
    rw [ite_eq_right hok, clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩⟩
  rw [ite_eq_left hok, clientResult_bind, clientState_bind, clientResult_bind, clientState_bind,
    clientResult_bind, clientState_bind]
  exact ⟨fun h1 => by
      rw [ite_eq_left h1.1, ite_eq_left h1.2, clientResult_bind, clientState_bind,
        clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩,
    fun h1 => by
      by_cases hs : ((Memory.spec 0).clientResult
          ((Memory.spec 0).clientState
            ((Memory.spec 0).clientState u (copyRange ((aDigBase base n, zDigBase base n), k)))
            (fillRange ((bDigBase base n, 0), k)))
          (iterate checkAddInnerStep (((base, n), k), a) n (0, (1, a)))).2.1 = 1
      · have ha : ¬ a + 1 < n := fun ha => h1 ⟨hs, ha⟩
        rw [ite_eq_left hs, ite_eq_left hs, ite_eq_right ha]
        exact ⟨clientResult_pure _ _, clientState_pure _ _⟩
      · rw [ite_eq_right hs, ite_eq_right hs]
        exact ⟨clientResult_pure _ _, clientState_pure _ _⟩⟩

/-- Operational result of `checkAddTableProg` when `1 ≤ n ∧ k ≤ n`. -/
theorem clientResult_checkAddTableProg_of_ok {base n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (s : Memory.State) :
    let s1 := (Memory.spec 0).clientState s (fillRange ((aDigBase base n, 0), k))
    (Memory.spec 0).clientResult s (checkAddTableProg ((base, n), k)) =
      ((Memory.spec 0).clientResult s1 (iterate checkAddOuterStep ((base, n), k) n (0, 1))).2 := by
  dsimp only; unfold checkAddTableProg; dsimp only
  rw [ite_eq_left ⟨hn, hk⟩, clientResult_bind, clientResult_bind, clientResult_pure]

/-- `checkAddTableProg` always returns `0` or `1`. -/
theorem checkAddTableProg_res_le_one (base n k : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (checkAddTableProg ((base, n), k)) ≤ 1 := by
  unfold checkAddTableProg; dsimp only
  by_cases hc : 1 ≤ n ∧ k ≤ n
  · rw [ite_eq_left hc, clientResult_bind, clientResult_bind, clientResult_pure]
    exact (iterate_invariant_of checkAddOuterStep ((base, n), k) (fun _ st _ => st.2 ≤ 1)
      (fun _ ⟨a, ok⟩ u _ => by
        by_cases h1 : ok = 1
        · have ho := (checkAddOuterStep_run base n k a ok u).1 h1
          by_cases h2 : ((Memory.spec 0).clientResult
              ((Memory.spec 0).clientState
                ((Memory.spec 0).clientState u (copyRange ((aDigBase base n, zDigBase base n), k)))
                (fillRange ((bDigBase base n, 0), k)))
              (iterate checkAddInnerStep (((base, n), k), a) n (0, (1, a)))).2.1 = 1 ∧ a + 1 < n
          · rw [(ho.1 h2).1]; exact odometerDigitsStep_res_le_one le_rfl _
          · rw [(ho.2 h2).1]; dsimp only; split_ifs <;> omega
        · rw [((checkAddOuterStep_run base n k a ok u).2 h1).1]; exact Nat.zero_le 1)
      (n := n) (a := (0, 1)) (s := _) le_rfl)
  · rw [ite_eq_right hc, clientResult_pure]; exact Nat.zero_le 1

end Papers.arxiv_2608_07272
