module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Dortmann, Markus Vieth, Bertil Schmidt,
   "Cuckoo-GPU: Accelerating Cuckoo Filters on Modern GPUs", arXiv:2603.15486,
   https://arxiv.org/abs/2603.15486. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15486.Defs
public import Papers.arxiv_2603_15486.SWAR
public import Papers.arxiv_2603_15486.Operations
public import Papers.arxiv_2603_15486.Concurrency
public import Papers.arxiv_2603_15486.FPR

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Concrete Intended-Domain Witnesses and Separations

Provides unconditional, non-degenerate, intended-domain witnesses (using the paper's actual
64-bit word layouts `fig2Layout` and `evalLayout`) verifying joint satisfiability of every
structure, policy, operation invariant, concurrent progress system, and probabilistic bound in
`Papers.arxiv_2603_15486`:

- `nonvacuity_xor_and_offset_policies`: concrete 16-bucket XOR policy vs. non-power-of-two
  6-bucket Offset + Choice-Bit policy (Section 4.6.2, `main.tex:501-522`).
- `dfs_vs_bfs_depth_separation`: concrete `evalLayout` (`W = 64, f = 16, b = 16`) state where
  1-step DFS eviction fails while `bfsLookaheadInsert` succeeds in depth 1 (Section 4.6.1,
  `main.tex:485-499`).
- `nonvacuity_replayOps_amq`: concrete dynamic `insert`/`query`/`delete` operation trace on
  `evalLayout` with 256-bit vectorized loads (`loadWidth = 4`), verifying `ValidOpSeq` and
  `Cslib.DataStructure.ApproximateMembership.NoFalseNegatives`.
- `nonvacuity_lockFree_concurrent`: concrete 4-thread GPU `cuckooProgressSystem` witnessing
  `IsLockFree`, `IsObstructionFree`, and concurrent multiset conservation.
- `nonvacuity_fpr_and_pairwiseHash`: concrete Section 5 evaluation parameters (`f = 16, b = 16,
  α = 0.95`) plus an unconditional pairwise-independent hash family witnessing the AMQ FPR bound.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_15486

open Cslib.DataStructure.ApproximateMembership
open Cslib.Distributed.ConcurrentObjects
open Cslib.Probability

/-- Intended-domain witness for `xorPolicy` (16 buckets, `evalLayout`) and `offsetPolicy`
(non-power-of-two 6 buckets with `ChoiceTag 15` packed into `BitVec 16`), together with an
explicit counterexample showing `m = 6` fails XOR closure (`4 ^^^ 3 = 7 ≥ 6`). -/
theorem nonvacuity_xor_and_offset_policies :
    let fpHash : BitVec 16 → Fin (2 ^ 4) := fun t => ⟨(t.toNat % 15) + 1, by omega⟩
    let xpol := xorPolicy 4 16 fpHash
    let opol := offsetPolicy 6 (by omega) 15 (fun t => t.toNat + 1)
    let tag16 : BitVec 16 := BitVec.ofNat 16 0x1234
    let ct : ChoiceTag 15 := ⟨BitVec.ofNat 15 0x234, false⟩
    xpol.altBucket ⟨3, by decide⟩ tag16 ≠ ⟨3, by decide⟩ ∧
    xpol.altBucket (xpol.altBucket ⟨3, by decide⟩ tag16) tag16 = ⟨3, by decide⟩ ∧
    opol.altBucket (opol.altBucket ⟨5, by decide⟩ ct) (opol.altTag ct) = ⟨5, by decide⟩ ∧
    ¬(∀ i < 6, ∀ h < 6, i ^^^ h < 6) := by
  dsimp only
  let fpHash : BitVec 16 → Fin (2 ^ 4) := fun t => ⟨(t.toNat % 15) + 1, by omega⟩
  let xpol := xorPolicy 4 16 fpHash
  let opol := offsetPolicy 6 (by omega) 15 (fun t => t.toNat + 1)
  let tag16 : BitVec 16 := BitVec.ofNat 16 0x1234
  let ct : ChoiceTag 15 := ⟨BitVec.ofNat 15 0x234, false⟩
  refine ⟨?_, xpol.altBucket_invol ⟨3, by decide⟩ tag16,
    opol.altBucket_invol ⟨5, by decide⟩ ct, ?_⟩
  · rw [xorPolicy_alt_ne_self_iff]
    simp
  · rw [xor_closed_iff_isPowTwo (by omega)]
    rintro ⟨k, hk⟩
    have hlt : k < 3 := by
      by_contra hge
      have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    interval_cases k <;> omega

/-- Concrete DFS vs. BFS eviction depth separation on `evalLayout` (`W = 64, f = 16, b = 16`,
`inspectCount = 8 = bucketSize / 2`, Section 4.6.1, `main.tex:485-499`):
bucket `0` and bucket `1` are both full, while bucket `2` is empty. Slot `0` of bucket `0` holds
tag `1` (whose XOR alternate bucket is full bucket `1`), whereas slot `1` of bucket `0` holds tag
`2` (whose XOR alternate bucket is empty bucket `2`). Then:
- `bfsLookaheadInsert` (inspecting the first `8 = bucketSize / 2` slots) succeeds in **depth 1**
  with exact multiset conservation;
- 1-step `insertDFS` (`maxEvictions = 1`) that evicts slot `0` returns `.failure`! -/
theorem dfs_vs_bfs_depth_separation :
    let p := LayoutParams.evalLayout
    let fpHash : BitVec p.fpBits → Fin (2 ^ 2) := fun t => ⟨t.toNat % 4, Nat.mod_lt _ (by omega)⟩
    let pol := xorPolicy 2 p.fpBits fpHash
    let tag1 : BitVec p.fpBits := BitVec.ofNat p.fpBits 1
    let tag2 : BitVec p.fpBits := BitVec.ofNat p.fpBits 2
    let tag3 : BitVec p.fpBits := BitVec.ofNat p.fpBits 3
    let fullBkt0 : PackedBucket p :=
      packBucket p fun s => if s.val = 1 then tag2 else tag1
    let fullBkt1 : PackedBucket p := packBucket p fun _ => tag1
    let flt : PackedFilter p 4 := fun i =>
      if i.val = 0 then fullBkt0
      else if i.val = 1 then fullBkt1
      else emptyBucket p
    (∃ flt', bfsLookaheadInsert p pol (p.bucketSize / 2) flt ⟨0, by decide⟩ tag3 = some flt' ∧
      filterItemMultiset p pol flt' =
        pol.entryOrbit ⟨0, by decide⟩ tag3 ::ₘ filterItemMultiset p pol flt) ∧
    (∃ fltF bF tF,
      insertDFS p pol 1 false (fun _ => ⟨0, by decide⟩) flt ⟨0, by decide⟩ tag1 =
        .failure fltF bF tF) := by
  dsimp only
  set p := LayoutParams.evalLayout
  set fpHash : BitVec p.fpBits → Fin (2 ^ 2) := fun t => ⟨t.toNat % 4, Nat.mod_lt _ (by omega)⟩
  set pol := xorPolicy 2 p.fpBits fpHash
  set tag1 : BitVec p.fpBits := BitVec.ofNat p.fpBits 1
  set tag2 : BitVec p.fpBits := BitVec.ofNat p.fpBits 2
  set tag3 : BitVec p.fpBits := BitVec.ofNat p.fpBits 3
  set fullBkt0 : PackedBucket p := packBucket p fun s => if s.val = 1 then tag2 else tag1
  set fullBkt1 : PackedBucket p := packBucket p fun _ => tag1
  set flt : PackedFilter p 4 := fun i =>
    if i.val = 0 then fullBkt0
    else if i.val = 1 then fullBkt1
    else emptyBucket p
  have ht1_nz : tag1 ≠ 0 := by decide
  have ht2_nz : tag2 ≠ 0 := by decide
  have ht3_nz : tag3 ≠ 0 := by decide
  have hpol_nz : ∀ t : BitVec p.fpBits, t ≠ 0 → pol.altTag t ≠ 0 := fun _ ht => ht
  have hbfs_spec := bfsLookaheadInsert_spec p pol hpol_nz (p.bucketSize / 2) flt
    ⟨0, by decide⟩ tag3 ht3_nz
  constructor
  · have hisSome :
        (bfsLookaheadInsert p pol (p.bucketSize / 2) flt ⟨0, by decide⟩ tag3).isSome := by
      apply hbfs_spec.2
      refine ⟨⟨1, by decide⟩, by decide, ?_, ⟨0, by decide⟩, ?_⟩
      · have hr : readSlot p (flt ⟨0, by decide⟩) ⟨1, by decide⟩ = tag2 := by
          simp [flt, fullBkt0, readSlot_packBucket]
        rw [hr]; exact ht2_nz
      · have hr : readSlot p (flt ⟨0, by decide⟩) ⟨1, by decide⟩ = tag2 := by
          simp [flt, fullBkt0, readSlot_packBucket]
        rw [hr]
        have halt2 : pol.altBucket ⟨0, by decide⟩ tag2 = ⟨2, by decide⟩ := by
          apply Fin.ext
          rw [xorPolicy_altBucket_val]
          decide
        rw [halt2]
        simp [flt]
    cases hres : bfsLookaheadInsert p pol (p.bucketSize / 2) flt ⟨0, by decide⟩ tag3 with
    | none => rw [hres] at hisSome; cases hisSome
    | some flt' => exact ⟨flt', rfl, hbfs_spec.1 flt' hres⟩
  · -- Show 1-step `insertDFS` picking slot `0` fails: buckets `0` and `1` are full, swapping
    -- `tag1` into slot `0` of bucket `0` evicts `tag1`, whose alternate is full bucket `1`.
    have hfull0 : tryInsertBucket p (flt ⟨0, by decide⟩) tag1 = none := by
      rw [(tryInsertBucket_spec p _ tag1).2]
      intro s
      have hr : readSlot p (flt ⟨0, by decide⟩) s = if s.val = 1 then tag2 else tag1 := by
        simp [flt, fullBkt0, readSlot_packBucket]
      rw [hr]
      split_ifs <;> assumption
    have halt1 : pol.altBucket ⟨0, by decide⟩ tag1 = ⟨1, by decide⟩ := by
      apply Fin.ext
      rw [xorPolicy_altBucket_val]
      decide
    have hfull1 : tryInsertBucket p (flt ⟨1, by decide⟩) tag1 = none := by
      rw [(tryInsertBucket_spec p _ tag1).2]
      intro s
      have hr : readSlot p (flt ⟨1, by decide⟩) s = tag1 := by
        simp [flt, fullBkt1, readSlot_packBucket]
      rw [hr]
      exact ht1_nz
    have hslot0 : readSlot p (flt ⟨0, by decide⟩) ⟨0, by decide⟩ = tag1 := by
      simp [flt, fullBkt0, readSlot_packBucket]
    have hne01 : (⟨1, by decide⟩ : Fin 4) ≠ ⟨0, by decide⟩ := by decide
    have halt_tag : pol.altTag tag1 = tag1 := rfl
    have hfail := insertDFS_one_failure_of_full p pol (fun _ => ⟨0, by decide⟩) flt
      ⟨0, by decide⟩ tag1 hfull0 (by rw [halt1, halt_tag]; exact hfull1)
      (by rw [hslot0]; exact ht1_nz) (by
        dsimp only
        rw [hslot0, halt1, halt_tag, Function.update_of_ne hne01]
        exact hfull1)
    exact ⟨_, _, _, hfail⟩

/-- Intended-domain end-to-end witness for `replayOps_noFalseNegatives` on `evalLayout`
(`W = 64, f = 16, b = 16`) with 256-bit vectorized loads (`loadWidth = 4`), `m = 4` buckets,
universe `U = 8`, capacity `n = 4`, and a mixed `insert`/`query`/`delete`/`query` trace. -/
theorem nonvacuity_replayOps_amq :
    let p := LayoutParams.evalLayout
    let fpHash : BitVec p.fpBits → Fin (2 ^ 2) := fun t => ⟨(t.toNat % 3) + 1, by omega⟩
    let pol := xorPolicy 2 p.fpBits fpHash
    let primary : Fin 8 → Fin 4 := fun u => ⟨u.val % 4, Nat.mod_lt _ (by omega)⟩
    let fpOf : Fin 8 → BitVec p.fpBits := fun u => BitVec.ofNat p.fpBits (u.val + 1)
    let ops : List (Op 8) :=
      [.insert ⟨0, by decide⟩, .insert ⟨1, by decide⟩, .query ⟨0, by decide⟩,
       .delete ⟨0, by decide⟩, .query ⟨1, by decide⟩]
    ValidOpSeq 4 ops ∧
    ∃ flt' tr,
      replayOps p 4 (by omega) (by decide : 4 ∣ p.wordsPerBucket) pol primary fpOf 8
        (fun _ => false) (fun _ _ => ⟨0, by decide⟩) 0 (emptyFilter p 4) ops = some (flt', tr) ∧
      NoFalseNegatives ops tr := by
  dsimp only
  set p := LayoutParams.evalLayout
  set fpHash : BitVec p.fpBits → Fin (2 ^ 2) := fun t => ⟨(t.toNat % 3) + 1, by omega⟩
  set pol := xorPolicy 2 p.fpBits fpHash
  set primary : Fin 8 → Fin 4 := fun u => ⟨u.val % 4, Nat.mod_lt _ (by omega)⟩
  set fpOf : Fin 8 → BitVec p.fpBits := fun u => BitVec.ofNat p.fpBits (u.val + 1)
  set ops : List (Op 8) :=
    [.insert ⟨0, by decide⟩, .insert ⟨1, by decide⟩, .query ⟨0, by decide⟩,
     .delete ⟨0, by decide⟩, .query ⟨1, by decide⟩]
  have hv : ValidOpSeq 4 ops := by
    simp [ops, ValidOpSeq, ValidOpSeqFrom, ValidOp, stepSet]
  have hfp_nz : ∀ u : Fin 8, fpOf u ≠ 0 := by
    intro u h0
    have := congrArg BitVec.toNat h0
    have hz : (0 : BitVec p.fpBits).toNat = 0 := BitVec.toNat_zero
    rw [hz] at this
    simp only [fpOf, BitVec.toNat_ofNat] at this
    have hlt : u.val + 1 < 2 ^ p.fpBits := by
      rw [LayoutParams.evalLayout_fpBits]
      omega
    rw [Nat.mod_eq_of_lt hlt] at this
    omega
  -- Prove insertion 0 succeeds directly into empty bucket 0.
  have htry0_ne : tryInsertBucket p (emptyFilter p 4 (primary ⟨0, by decide⟩))
      (fpOf ⟨0, by decide⟩) ≠ none := by
    intro hnone
    have hall := (tryInsertBucket_spec p _ _).2.mp hnone
    exact hall ⟨0, by decide⟩ (by rw [emptyFilter_apply, readSlot_emptyBucket])
  cases htry0 : tryInsertBucket p (emptyFilter p 4 (primary ⟨0, by decide⟩))
      (fpOf ⟨0, by decide⟩) with
  | none => exact absurd htry0 htry0_ne
  | some b0' =>
    let flt1 := Function.update (emptyFilter p 4) (primary ⟨0, by decide⟩) b0'
    have hne01 : primary ⟨1, by decide⟩ ≠ primary ⟨0, by decide⟩ := by decide
    have htry1_ne : tryInsertBucket p (flt1 (primary ⟨1, by decide⟩))
        (fpOf ⟨1, by decide⟩) ≠ none := by
      intro hnone
      have hall := (tryInsertBucket_spec p _ _).2.mp hnone
      have hb1 : flt1 (primary ⟨1, by decide⟩) = emptyBucket p := by
        dsimp only [flt1]
        rw [Function.update_of_ne hne01]
        rfl
      exact hall ⟨0, by decide⟩ (by rw [hb1]; simp)
    cases htry1 : tryInsertBucket p (flt1 (primary ⟨1, by decide⟩))
        (fpOf ⟨1, by decide⟩) with
    | none => exact absurd htry1 htry1_ne
    | some b1' =>
      let flt2 := Function.update flt1 (primary ⟨1, by decide⟩) b1'
      -- Show `removeKey` on key `0` succeeds on `flt2`.
      obtain ⟨s0, hs0_empty, hb0'⟩ := (tryInsertBucket_spec p _ _).1 b0' htry0
      have hslot0_flt2 : readSlot p (flt2 (primary ⟨0, by decide⟩)) s0 = fpOf ⟨0, by decide⟩ := by
        simp only [flt2, Function.update_of_ne hne01.symm, flt1, Function.update_self, hb0',
          readSlot_writeSlot_self]
      have hrem0_ne :
          removeKey p pol flt2 (primary ⟨0, by decide⟩) (fpOf ⟨0, by decide⟩) ≠ none := by
        intro hnone
        have hnotmem := (removeKey_spec p pol flt2 (primary ⟨0, by decide⟩)
          (fpOf ⟨0, by decide⟩) (hfp_nz _) (hfp_nz _)).2.mp hnone
        apply hnotmem
        rw [mem_filterItemMultiset_iff p pol flt2 (primary ⟨0, by decide⟩) (fpOf ⟨0, by decide⟩)
          (hfp_nz _) (hfp_nz _)]
        exact Or.inl ⟨s0, hslot0_flt2⟩
      cases hrem0 : removeKey p pol flt2 (primary ⟨0, by decide⟩) (fpOf ⟨0, by decide⟩) with
      | none => exact absurd hrem0 hrem0_ne
      | some flt3 =>
        have hdvd4 : 4 ∣ p.wordsPerBucket := by decide
        have hrep : replayOps p 4 (by omega) hdvd4 pol primary fpOf 8 (fun _ => false)
            (fun _ _ => ⟨0, by decide⟩) 0 (emptyFilter p 4) ops =
            some (flt3,
              [⟨.insert ⟨0, by decide⟩, ()⟩,
               ⟨.insert ⟨1, by decide⟩, ()⟩,
               ⟨.query ⟨0, by decide⟩,
                 containsKey p 4 (by omega) hdvd4 pol flt2 (primary ⟨0, by decide⟩)
                   (fpOf ⟨0, by decide⟩)⟩,
               ⟨.delete ⟨0, by decide⟩, ()⟩,
               ⟨.query ⟨1, by decide⟩,
                 containsKey p 4 (by omega) hdvd4 pol flt3 (primary ⟨1, by decide⟩)
                   (fpOf ⟨1, by decide⟩)⟩]) := by
          have hins0 := insertDFS_eq_success_of_primary p pol 8 false (fun _ => ⟨0, by decide⟩)
            (emptyFilter p 4) (primary ⟨0, by decide⟩) (fpOf ⟨0, by decide⟩) htry0
          have hins1 := insertDFS_eq_success_of_primary p pol 8 false (fun _ => ⟨0, by decide⟩)
            flt1 (primary ⟨1, by decide⟩) (fpOf ⟨1, by decide⟩) htry1
          dsimp only [ops]
          rw [replayOps_cons_insert_success (hins := hins0),
            replayOps_cons_insert_success (hins := hins1),
            replayOps_cons_query,
            replayOps_cons_delete_some (hrem := hrem0),
            replayOps_cons_query,
            replayOps_nil]
          rfl
        refine ⟨hv, flt3, _, hrep, ?_⟩
        exact (replayOps_noFalseNegatives p 4 (by omega) hdvd4 pol (fun _ h => h)
          primary fpOf hfp_nz 8 (fun _ => false) (fun _ _ => ⟨0, by decide⟩) ops flt3 _ hv hrep).2

/-- Concrete intended-domain witness for `cuckooProgressSystem` over 4 concurrent GPU threads
(`Fin 4`) on `evalLayout` (`W = 64, f = 16, b = 16`), witnessing `IsLockFree`,
`IsObstructionFree`, and `cuckooProgressSystem_multiset_conservation`. -/
theorem nonvacuity_lockFree_concurrent :
    let p := LayoutParams.evalLayout
    let pol := xorPolicy 2 p.fpBits (fun _ => ⟨1, by decide⟩)
    let sys := cuckooProgressSystem p 4 (Fin 4) (emptyFilter p 4)
    sys.IsLockFree ∧ sys.IsObstructionFree ∧
    ∀ s, sys.Reachable s →
      filterItemMultiset p pol s.filter + s.removed.map (fun e => pol.entryOrbit e.1 e.2) =
        s.inserted.map (fun e => pol.entryOrbit e.1 e.2) := by
  dsimp only
  set p := LayoutParams.evalLayout
  set pol := xorPolicy 2 p.fpBits (fun _ => ⟨1, by decide⟩)
  refine ⟨cuckooProgressSystem_isLockFree p 4 (Fin 4) (emptyFilter p 4),
    cuckooProgressSystem_isObstructionFree p 4 (Fin 4) (emptyFilter p 4), fun s hs => ?_⟩
  simpa using cuckooProgressSystem_multiset_conservation p (Fin 4) pol (emptyFilter p 4) hs

/-- Concrete intended-domain witness for Section 5's FPR parameters (`f = 16, b = 16, α = 0.95`,
`main.tex:578, 583, 660`) and an unconditional pairwise-independent Cuckoo hash family. -/
theorem nonvacuity_fpr_and_pairwiseHash :
    (0 < cuckooFPR 16 16 (19 / 20) ∧
     cuckooFPR 16 4 (19 / 20) < cuckooFPR 16 16 (19 / 20) ∧
     cuckooFPR 16 16 (19 / 20) < cuckooFPR 15 16 (19 / 20) ∧
     cuckooFPR 15 16 (19 / 20) ≤ 2 * cuckooFPR 16 16 (19 / 20)) ∧
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
      (h : ι → BitVec 64 → Fin (2 ^ 4) × BitVec 16),
      IsPairwiseIndependentHash h ∧
      ∀ (fpHash : BitVec 16 → Fin (2 ^ 4)) (S : Finset (BitVec 64))
        (u : BitVec 64), u ∉ S →
        ((PMF.uniformOfFintype ι).toOuterMeasure
            {i : ι | ∃ x ∈ S, xorCollides (h i) fpHash x u}).toReal ≤
          (2 * (S.card : ℝ)) / ((2 ^ 4 : ℝ) * (2 ^ 16 : ℝ)) := by
  have hpos : 0 < cuckooFPR 16 16 (19 / 20) := by
    have h0 : cuckooFPR 16 16 0 = 0 := cuckooFPR_zero_load 16 16
    rw [← h0]
    exact cuckooFPR_strictMono_loadFactor (by omega) (by omega) (by norm_num)
  have hcpu := cuckooFPR_gpu_gt_cpu (f := 16) (α := 19 / 20) (by omega) (by norm_num)
  have htrade := cuckooFPR_choiceBit_tradeoff (f := 16) (b := 16) (α := 19 / 20)
    (by omega) (by omega) (by norm_num) (by norm_num)
  refine ⟨⟨hpos, hcpu, htrade.1, htrade.2⟩, ?_⟩
  obtain ⟨ι, hfin, hne, h, hh⟩ := exists_pairwiseIndependent_cuckooHash 64 4 16
  exact ⟨ι, hfin, hne, h, hh, fun fpHash S u hu =>
    pairwiseIndependent_xor_fpr_le hh fpHash S hu⟩

end Papers.arxiv_2603_15486
