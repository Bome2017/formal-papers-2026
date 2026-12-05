module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Bekos, Giordano Da Lozzo, Petr
   Hliněný, Michael Kaufmann, "Product Structure Meets Track Layouts", arXiv:2608.27096,
   https://arxiv.org/abs/2608.27096. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27096.WordRAMPhase2Spec

import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith

/-!
# Word-RAM Verification of Algorithm 1, Phase 3

This module defines and verifies Phase 3 (`phase3Code`) of our fixed-program `Cslib.WordRAM`
realization of Algorithm 1 (`\label{alg:path-track-layout}`, `main.tex:500-502`), concatenating
every nonempty bucket `B_{i,a}` onto its target track `L_{(2h + 1)a + ((i + 1) mod (2h + 1))}`
in `O(1)` time per bucket, totaling at most `24 * n + 9 * p + 3` instructions.

## Main definitions

- `phase3InnerBody`, `phase3OuterBody`, `phase3Code`: structured Word-RAM code for Phase 3.
- `Phase3Post`: postcondition stating that every track `L_ℓ` holds its exact linked list of
  vertices matching `algPathTrackLayout`.

## Main results

- `phase3Code_exec`: complete correctness and exact linear-time contract for `phase3Code`.
-/

public section

open Cslib.WordRAM

namespace Papers.arxiv_2608_27096

/-! ### 0. Phase 3 Word-RAM Code -/

section Phase3Program

/-- Phase 3 inner loop body: concatenate bucket `b = rS4 - 1` onto track
`L_{(2h + 1)a + ((i + 1) mod (2h + 1))}` in `O(1)` time (`L501-502`). -/
@[expose] def phase3InnerBody : Code .standard 40 := ram[
  rS7 ← rS4 - rOne;
  rS9 ← rBTrack + rS7; rS6 ← *rS9;
  rS8 ← rModK * rS6;
  rS8 ← rS8 + rS1;
  rS9 ← rBHead + rS7; rS10 ← *rS9;
  rS9 ← rBTail + rS7; rS11 ← *rS9;
  rS9 ← rLHead + rS8; rS2 ← *rS9;
  if rS2 = rZero then [
    *rS9 ← rS10;
    rS9 ← rLTail + rS8; *rS9 ← rS11
  ] else [
    rS9 ← rLTail + rS8; rS2 ← *rS9;
    *rS9 ← rS11;
    rS2 ← rS2 - rOne;
    rS9 ← rVNext + rS2; *rS9 ← rS10
  ];
  rS9 ← rBNext + rS7; rS4 ← *rS9
]

/-- Phase 3 outer loop body: process all active buckets `a ∈ 𝒜_i` for path vertex `i = rS0`
(`L500-502`). -/
@[expose] def phase3OuterBody : Code .standard 40 := ram[
  rS1 ← rS0 + rOne;
  rS1 ← rS1 % rModK;
  rS9 ← rAHead + rS0; rS4 ← *rS9;
  while rZero < rS4 do [ ⟪phase3InnerBody⟫ ];
  rS0 ← rS0 + rOne
]

/-- Phase 3: concatenate every nonempty bucket `B_{i,a}` onto its track `L_ℓ` (`L500-502`). -/
@[expose] def phase3Code : Code .standard 40 :=
  ram[ rS0 ← #0; while rS0 < rP do [ ⟪phase3OuterBody⟫ ] ]

end Phase3Program

/-! ### 1. Phase 3 Specification and Combinatorial Lemmas -/

section Phase3Spec

/-- Contribution of bucket list `bs` at path index `i` to output track `ℓ`. -/
private def phase3BucketContrib (inst : Alg1Instance) (g : Phase2Ghost inst) (i : ℕ)
    (bs : List ℕ) (ℓ : ℕ) : List (Fin inst.n) :=
  bs.flatMap fun b ↦
    if (2 * inst.h + 1) * g.bTrack b + (i + 1) % (2 * inst.h + 1) = ℓ then g.bVerts b else []

/-- Expected contents of output track `ℓ` after processing path vertices `0 .. i - 1` and bucket
prefix `prefB` of `g.aBuckets i`. -/
private def phase3TrackVerts (inst : Alg1Instance) (g : Phase2Ghost inst) (i : ℕ)
    (prefB : List ℕ) (ℓ : ℕ) : List (Fin inst.n) :=
  (((List.finRange inst.p).take i).flatMap fun i' ↦
      phase3BucketContrib inst g i'.val (g.aBuckets i') ℓ) ++
    phase3BucketContrib inst g i prefB ℓ

/-- List of all bucket IDs already concatenated up to `(i, prefB)`. -/
private def processedBuckets (inst : Alg1Instance) (g : Phase2Ghost inst) (i : ℕ)
    (prefB : List ℕ) : List ℕ :=
  (((List.finRange inst.p).take i).flatMap fun i' ↦ g.aBuckets i') ++ prefB

private theorem phase3TrackVerts_zero (inst : Alg1Instance) (g : Phase2Ghost inst) (ℓ : ℕ) :
    phase3TrackVerts inst g 0 [] ℓ = [] := by
  simp [phase3TrackVerts, phase3BucketContrib]

private theorem phase3TrackVerts_append_bucket (inst : Alg1Instance) (g : Phase2Ghost inst)
    (i : ℕ) (prefB : List ℕ) (b ℓ : ℕ) :
    phase3TrackVerts inst g i (prefB ++ [b]) ℓ =
      if (2 * inst.h + 1) * g.bTrack b + (i + 1) % (2 * inst.h + 1) = ℓ then
        phase3TrackVerts inst g i prefB ℓ ++ g.bVerts b
      else
        phase3TrackVerts inst g i prefB ℓ := by
  simp only [phase3TrackVerts, phase3BucketContrib, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  split_ifs <;> simp [List.append_assoc]

private theorem phase3TrackVerts_succ_i (inst : Alg1Instance) (g : Phase2Ghost inst)
    {i : ℕ} (hi : i < inst.p) (ℓ : ℕ) :
    phase3TrackVerts inst g i (g.aBuckets ⟨i, hi⟩) ℓ = phase3TrackVerts inst g (i + 1) [] ℓ := by
  simp only [phase3TrackVerts, phase3BucketContrib, List.flatMap_nil, List.append_nil]
  rw [List.take_succ_eq_append_getElem (by simp [hi]), List.flatMap_append]
  simp

private theorem processedBuckets_append_bucket (inst : Alg1Instance) (g : Phase2Ghost inst)
    (i : ℕ) (prefB : List ℕ) (b : ℕ) :
    processedBuckets inst g i (prefB ++ [b]) = processedBuckets inst g i prefB ++ [b] := by
  simp [processedBuckets, List.append_assoc]

private theorem processedBuckets_succ_i (inst : Alg1Instance) (g : Phase2Ghost inst)
    {i : ℕ} (hi : i < inst.p) :
    processedBuckets inst g i (g.aBuckets ⟨i, hi⟩) = processedBuckets inst g (i + 1) [] := by
  simp only [processedBuckets, List.append_nil]
  rw [List.take_succ_eq_append_getElem (by simp [hi]), List.flatMap_append]
  simp

private theorem mem_phase3BucketContrib_exists {inst : Alg1Instance} {g : Phase2Ghost inst}
    {i : ℕ} {bs : List ℕ} {ℓ : ℕ} {u : Fin inst.n}
    (hu : u ∈ phase3BucketContrib inst g i bs ℓ) :
    ∃ b ∈ bs, u ∈ g.bVerts b := by
  simp only [phase3BucketContrib, List.mem_flatMap] at hu
  obtain ⟨b, hb, hmem⟩ := hu
  split_ifs at hmem
  · exact ⟨b, hb, hmem⟩
  · simp at hmem

private theorem mem_phase3TrackVerts_exists {inst : Alg1Instance} {g : Phase2Ghost inst}
    {i : ℕ} {prefB : List ℕ} {ℓ : ℕ} {u : Fin inst.n}
    (hu : u ∈ phase3TrackVerts inst g i prefB ℓ) :
    ∃ b ∈ processedBuckets inst g i prefB, u ∈ g.bVerts b := by
  simp only [phase3TrackVerts, processedBuckets, List.mem_append, List.mem_flatMap] at hu ⊢
  rcases hu with ⟨i', hi', hmem⟩ | hmem
  · obtain ⟨b, hb, hub⟩ := mem_phase3BucketContrib_exists hmem
    exact ⟨b, Or.inl ⟨i', hi', hb⟩, hub⟩
  · obtain ⟨b, hb, hub⟩ := mem_phase3BucketContrib_exists hmem
    exact ⟨b, Or.inr hb, hub⟩

private theorem mem_processedBuckets_lt {inst : Alg1Instance} {g : Phase2Ghost inst}
    {i : ℕ} {prefB : List ℕ} (hsub : ∀ b ∈ prefB, ∃ i₀ : Fin inst.p, b ∈ g.aBuckets i₀)
    (ha_lt : ∀ i₀ : Fin inst.p, ∀ b ∈ g.aBuckets i₀, b < g.numB)
    {b : ℕ} (hb : b ∈ processedBuckets inst g i prefB) : b < g.numB := by
  simp only [processedBuckets, List.mem_append, List.mem_flatMap] at hb
  rcases hb with ⟨i', _, hbi⟩ | hb_pref
  · exact ha_lt i' b hbi
  · obtain ⟨i₀, hbi⟩ := hsub b hb_pref
    exact ha_lt i₀ b hbi

private theorem next_bucket_not_processed {inst : Alg1Instance} {g : Phase2Ghost inst}
    {i : ℕ} (hi : i < inst.p) {prefB restB : List ℕ} {b : ℕ}
    (hsplit : g.aBuckets ⟨i, hi⟩ = prefB ++ b :: restB)
    (ha_nodup : ∀ i₀ : Fin inst.p, (g.aBuckets i₀).Nodup)
    (ha_disj : ∀ i₁ i₂ : Fin inst.p, i₁ ≠ i₂ → ∀ b ∈ g.aBuckets i₁, b ∉ g.aBuckets i₂) :
    b ∉ processedBuckets inst g i prefB := by
  simp only [processedBuckets, List.mem_append, List.mem_flatMap, not_or]
  constructor
  · rintro ⟨i', hi'_take, hbi'⟩
    have hi'_lt : i'.val < i := by
      obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hi'_take
      rw [List.length_take] at hk
      rw [List.getElem_take, List.getElem_finRange] at hgk
      have hval : i'.val = k := congrArg Fin.val hgk.symm
      omega
    have hne : i' ≠ ⟨i, hi⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hbi : b ∈ g.aBuckets ⟨i, hi⟩ := by rw [hsplit]; simp
    exact ha_disj i' ⟨i, hi⟩ hne b hbi' hbi
  · intro hb_pref
    have hnd := ha_nodup ⟨i, hi⟩
    rw [hsplit, List.nodup_append] at hnd
    exact hnd.2.2 b hb_pref b List.mem_cons_self rfl

/-- At `i = p`, `phase3TrackVerts` equals `algPathTrackLayout` on every output track `ℓ`. -/
private theorem phase3TrackVerts_end {inst : Alg1Instance} {g : Phase2Ghost inst} {x : Data 40}
    (hP : Phase2Post inst g x) (ℓ : Fin ((2 * inst.h + 1) * inst.t)) :
    phase3TrackVerts inst g inst.p [] ℓ.val =
      algPathTrackLayout inst.h inst.tracksH.tracks inst.vx inst.vy ℓ := by
  rw [algPathTrackLayout_eq_def]
  simp only [phase3TrackVerts, phase3BucketContrib, List.flatMap_nil, List.append_nil,
    List.take_of_length_le (show (List.finRange inst.p).length ≤ inst.p by simp)]
  refine List.flatMap_congr fun i _ ↦ ?_
  have hact := hP.hactive i
  have hsub : ∀ b ∈ g.aBuckets i,
      ∃ (htr : g.bTrack b < inst.t),
        g.bVerts b = bucket inst.tracksH.tracks inst.vx inst.vy i ⟨g.bTrack b, htr⟩ := by
    intro b hb
    have htr := hP.hbTrack_lt b (hP.ha_lt i b hb)
    exact ⟨htr, hP.hbucket i b hb htr⟩
  suffices hgen : ∀ (bs : List ℕ) (as : List (Fin inst.t)),
      bs.map g.bTrack = as.map Fin.val →
      (∀ b ∈ bs, ∃ (htr : g.bTrack b < inst.t),
        g.bVerts b = bucket inst.tracksH.tracks inst.vx inst.vy i ⟨g.bTrack b, htr⟩) →
      (bs.flatMap fun b ↦
          if (2 * inst.h + 1) * g.bTrack b + (i.val + 1) % (2 * inst.h + 1) = ℓ.val then
            g.bVerts b else []) =
        (as.flatMap fun a ↦
          if pathPowerTrackIndex inst.h inst.t i a = ℓ then
            bucket inst.tracksH.tracks inst.vx inst.vy i a else []) from
    hgen (g.aBuckets i) (activeTracks inst.tracksH.tracks inst.vx inst.vy i) hact hsub
  intro bs
  induction bs with
  | nil =>
    intro as hmap _
    cases as with
    | nil => rfl
    | cons _ _ => simp at hmap
  | cons b bs' ih =>
    intro as hmap hsub'
    cases as with
    | nil => simp at hmap
    | cons a as' =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      obtain ⟨hba, hrest⟩ := hmap
      obtain ⟨htr, hbv⟩ := hsub' b List.mem_cons_self
      have ha_eq : (⟨g.bTrack b, htr⟩ : Fin inst.t) = a := Fin.ext hba
      rw [ha_eq] at hbv
      have hidx_iff :
          ((2 * inst.h + 1) * g.bTrack b + (i.val + 1) % (2 * inst.h + 1) = ℓ.val) ↔
            (pathPowerTrackIndex inst.h inst.t i a = ℓ) := by
        constructor
        · intro h; apply Fin.ext; rw [pathPowerTrackIndex_val, ← hba]; exact h
        · intro h; rw [← h, pathPowerTrackIndex_val, hba]
      simp only [List.flatMap_cons,
        ih as' hrest (fun b' hb' ↦ hsub' b' (List.mem_cons_of_mem b hb'))]
      congr 1
      by_cases hcond : pathPowerTrackIndex inst.h inst.t i a = ℓ
      · simp only [hcond, hidx_iff.mpr hcond, ↓reduceIte, hbv]
      · simp only [hcond, show ¬((2 * inst.h + 1) * g.bTrack b + (i.val + 1) % (2 * inst.h + 1) =
          ℓ.val) from fun h ↦ hcond (hidx_iff.mp h), ↓reduceIte]

/-- Total number of buckets across all active lists `𝒜_i` is at most `g.numB ≤ n`. -/
private theorem sum_aBuckets_length_le {inst : Alg1Instance} {g : Phase2Ghost inst} {x : Data 40}
    (hP : Phase2Post inst g x) :
    ((List.finRange inst.p).map fun i ↦ (g.aBuckets i).length).sum ≤ inst.n := by
  have hflat_nd : ((List.finRange inst.p).flatMap g.aBuckets).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ ↦ hP.ha_nodup i, ?_⟩
    exact (List.nodup_finRange inst.p).imp fun hne b h1 h2 ↦ hP.ha_disj _ _ hne b h1 h2
  have hsub : ((List.finRange inst.p).flatMap g.aBuckets).toFinset ⊆ Finset.range g.numB := by
    intro b hb
    simp only [List.mem_toFinset, List.mem_flatMap, Finset.mem_range] at hb ⊢
    obtain ⟨i, _, hbi⟩ := hb
    exact hP.ha_lt i b hbi
  have hlen : ((List.finRange inst.p).flatMap g.aBuckets).length ≤ g.numB := by
    calc ((List.finRange inst.p).flatMap g.aBuckets).length
        = ((List.finRange inst.p).flatMap g.aBuckets).toFinset.card :=
          (List.toFinset_card_of_nodup hflat_nd).symm
      _ ≤ (Finset.range g.numB).card := Finset.card_le_card hsub
      _ = g.numB := Finset.card_range _
  rw [List.length_flatMap] at hlen
  exact le_trans hlen hP.hnumB_le

/-- Loop invariant for Phase 3 at outer index `i ≤ p` and bucket prefix `prefB` of
`g.aBuckets i`. -/
private structure Phase3Inv (inst : Alg1Instance) (g : Phase2Ghost inst) (x₀ : Data 40)
    (i : ℕ) (prefB : List ℕ) (d : Data 40) : Prop where
  hregs : BaseRegs (MemLayout.ofInstance inst) d
  hkeep_low : ∀ addr, addr < (MemLayout.ofInstance inst).lHeadBase → d.mem addr = x₀.mem addr
  hkeep_mid : ∀ addr, (MemLayout.ofInstance inst).cHeadBase ≤ addr →
    addr < (MemLayout.ofInstance inst).vNextBase → d.mem addr = x₀.mem addr
  hkeep_hi : ∀ addr, (MemLayout.ofInstance inst).bTrackBase ≤ addr → d.mem addr = x₀.mem addr
  hL : ∀ ℓ : Fin ((2 * inst.h + 1) * inst.t),
    HoldsLinkedList (MemLayout.ofInstance inst).vNextBase
      (d.mem ((MemLayout.ofInstance inst).lHeadBase + ℓ.val))
      (d.mem ((MemLayout.ofInstance inst).lTailBase + ℓ.val))
      ((phase3TrackVerts inst g i prefB ℓ.val).map Fin.val) d.mem
  hL_nodup : ∀ ℓ : Fin ((2 * inst.h + 1) * inst.t),
    (phase3TrackVerts inst g i prefB ℓ.val).Nodup
  hB_unproc : ∀ b < g.numB, b ∉ processedBuckets inst g i prefB →
    HoldsLinkedList (MemLayout.ofInstance inst).vNextBase
      (d.mem ((MemLayout.ofInstance inst).bHeadBase + b))
      (d.mem ((MemLayout.ofInstance inst).bTailBase + b))
      ((g.bVerts b).map Fin.val) d.mem

/-- Postcondition of Phase 3: every output track `L_ℓ` holds `algPathTrackLayout ... ℓ` as a
singly linked list in `vNext`. -/
structure Phase3Post (inst : Alg1Instance) (y : Data 40) : Prop where
  /-- Base registers remain intact. -/
  hregs : BaseRegs (MemLayout.ofInstance inst) y
  /-- Every output track `ℓ < (2h + 1) * t` holds `algPathTrackLayout ... ℓ` in `vNext`. -/
  hL : ∀ ℓ : Fin ((2 * inst.h + 1) * inst.t),
    HoldsLinkedList (MemLayout.ofInstance inst).vNextBase
      (y.mem ((MemLayout.ofInstance inst).lHeadBase + ℓ.val))
      (y.mem ((MemLayout.ofInstance inst).lTailBase + ℓ.val))
      ((algPathTrackLayout inst.h inst.tracksH.tracks inst.vx inst.vy ℓ).map Fin.val) y.mem

/-- Block ordering inequalities needed for Phase 3 and Phase 4. -/
theorem phase34_block_bounds (inst : Alg1Instance) :
    let L := MemLayout.ofInstance inst
    L.lHeadBase + L.numL = L.lTailBase ∧
    L.lTailBase + L.numL = L.cHeadBase ∧
    L.cHeadBase + inst.m = L.cTailBase ∧
    L.cTailBase + inst.m = L.aHeadBase ∧
    L.aHeadBase + inst.p = L.aTailBase ∧
    L.aTailBase + inst.p = L.lastABase ∧
    L.lastABase + inst.p = L.cNextBase ∧
    L.cNextBase + inst.n = L.vNextBase ∧
    L.vNextBase + inst.n = L.bTrackBase ∧
    L.bTrackBase + inst.n = L.bHeadBase ∧
    L.bHeadBase + inst.n = L.bTailBase ∧
    L.bTailBase + inst.n = L.bNextBase ∧
    L.bNextBase + inst.n = L.outHdrBase ∧
    L.outHdrBase + 1 = L.outOffBase ∧
    L.outOffBase + L.numL + 1 = L.outVertBase ∧
    L.outVertBase + inst.n = L.totalWords ∧
    L.totalWords + L.modK = L.wordBound ∧
    L.modK = 2 * inst.h + 1 ∧
    L.numL = (2 * inst.h + 1) * inst.t := by
  refine ⟨(MemLayout.lTailBase_eq _).symm, (MemLayout.cHeadBase_eq _).symm,
    (MemLayout.cTailBase_eq _).symm, (MemLayout.aHeadBase_eq _).symm,
    (MemLayout.aTailBase_eq _).symm, (MemLayout.lastABase_eq _).symm,
    (MemLayout.cNextBase_eq _).symm, (MemLayout.vNextBase_eq _).symm,
    (MemLayout.bTrackBase_eq _).symm, (MemLayout.bHeadBase_eq _).symm,
    (MemLayout.bTailBase_eq _).symm, (MemLayout.bNextBase_eq _).symm,
    (MemLayout.outHdrBase_eq _).symm, (MemLayout.outOffBase_eq _).symm,
    (MemLayout.outVertBase_eq _).symm, (MemLayout.totalWords_def _).symm,
    (MemLayout.wordBound_def _).symm, MemLayout.modK_eq _, by
      rw [MemLayout.numL_eq, MemLayout.modK_eq]; rfl⟩

/-- Word-fitting bounds for `phase3InnerBody`. -/
private theorem phase3_fits {w : ℕ} (inst : Alg1Instance)
    (hfit : Fits w (MemLayout.ofInstance inst).wordBound)
    {b a rem lastV : ℕ} (hb : b < inst.n) (ha : a < inst.t) (hrem : rem < 2 * inst.h + 1)
    (hlV : lastV < inst.n) :
    let L := MemLayout.ofInstance inst
    let ℓ := L.modK * a + rem
    ℓ < L.numL ∧
    Fits w b ∧ Fits w (L.bTrackBase + b) ∧ Fits w (L.modK * a) ∧ Fits w ℓ ∧
    Fits w (L.bHeadBase + b) ∧ Fits w (L.bTailBase + b) ∧
    Fits w (L.lHeadBase + ℓ) ∧ Fits w (L.lTailBase + ℓ) ∧
    Fits w lastV ∧ Fits w (L.vNextBase + lastV) ∧ Fits w (L.bNextBase + b) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, hmK, hnL⟩ :=
    phase34_block_bounds inst
  have hmul : (MemLayout.ofInstance inst).modK * a + rem < (MemLayout.ofInstance inst).numL := by
    rw [hmK, hnL]
    have hle : (2 * inst.h + 1) * (a + 1) ≤ (2 * inst.h + 1) * inst.t :=
      Nat.mul_le_mul_left _ (Nat.succ_le_of_lt ha)
    linarith
  exact ⟨hmul, hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
    hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
    hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
    hfit.of_le (by omega), hfit.of_le (by omega)⟩

end Phase3Spec

/-! ### 2. Phase 3 Symbolic Execution and Full Contract (`phase3Code_exec`) -/

section Phase3Proofs

/-- Isolated symbolic-execution step for `phase3InnerBody`, Branch 1 (`lHead[ℓ] = 0`). -/
private theorem phase3Inner_empty_step {w : ℕ} (inst : Alg1Instance) {d : Data 40}
    {i rem b a bHd bTl : ℕ}
    (hregs : BaseRegs (MemLayout.ofInstance inst) d)
    (hrS0 : d.regs rS0 = i) (hrS1 : d.regs rS1 = rem) (hrS4 : d.regs rS4 = b + 1)
    (hbTr : d.mem ((MemLayout.ofInstance inst).bTrackBase + b) = a)
    (hbHd : d.mem ((MemLayout.ofInstance inst).bHeadBase + b) = bHd)
    (hbTl : d.mem ((MemLayout.ofInstance inst).bTailBase + b) = bTl)
    (hlHd : d.mem ((MemLayout.ofInstance inst).lHeadBase +
      ((MemLayout.ofInstance inst).modK * a + rem)) = 0)
    (hFb : Fits w b) (hFbTr : Fits w ((MemLayout.ofInstance inst).bTrackBase + b))
    (hFm : Fits w ((MemLayout.ofInstance inst).modK * a))
    (hFl : Fits w ((MemLayout.ofInstance inst).modK * a + rem))
    (hFbH : Fits w ((MemLayout.ofInstance inst).bHeadBase + b))
    (hFbT : Fits w ((MemLayout.ofInstance inst).bTailBase + b))
    (hFlH : Fits w ((MemLayout.ofInstance inst).lHeadBase +
      ((MemLayout.ofInstance inst).modK * a + rem)))
    (hFlT : Fits w ((MemLayout.ofInstance inst).lTailBase +
      ((MemLayout.ofInstance inst).modK * a + rem)))
    (hFbN : Fits w ((MemLayout.ofInstance inst).bNextBase + b)) :
    ∃ z, ExecWithin w phase3InnerBody d z 22 ∧
      BaseRegs (MemLayout.ofInstance inst) z ∧
      z.regs rS0 = i ∧ z.regs rS1 = rem ∧
      z.mem = Function.update
        (Function.update d.mem
          ((MemLayout.ofInstance inst).lHeadBase + ((MemLayout.ofInstance inst).modK * a + rem))
          bHd)
        ((MemLayout.ofInstance inst).lTailBase + ((MemLayout.ofInstance inst).modK * a + rem))
        bTl ∧
      z.regs rS4 = z.mem ((MemLayout.ofInstance inst).bNextBase + b) := by
  refine WP.exists_execWithin ?_
  unfold phase3InnerBody
  wram_exec [hregs.hZero, hregs.hOne, hregs.hModK, hregs.hBTrack, hregs.hBHead, hregs.hBTail,
    hregs.hLHead, hregs.hLTail, hregs.hVNext, hregs.hBNext, hrS0, hrS1, hrS4,
    hbTr, hbHd, hbTl, hlHd]
  refine ⟨hregs.of_eq fun idx hidx ↦ by
      have h1 : idx ≠ rS7 := fun h ↦ by subst h; simp at hidx
      have h2 : idx ≠ rS9 := fun h ↦ by subst h; simp at hidx
      have h3 : idx ≠ rS6 := fun h ↦ by subst h; simp at hidx
      have h4 : idx ≠ rS8 := fun h ↦ by subst h; simp at hidx
      have h5 : idx ≠ rS10 := fun h ↦ by subst h; simp at hidx
      have h6 : idx ≠ rS11 := fun h ↦ by subst h; simp at hidx
      have h7 : idx ≠ rS2 := fun h ↦ by subst h; simp at hidx
      have h8 : idx ≠ rS4 := fun h ↦ by subst h; simp at hidx
      wram_simp [h1, h2, h3, h4, h5, h6, h7, h8],
    by wram_simp [hrS0], by wram_simp [hrS1],
    by simp only [Data.set_mem, Data.write_mem], by wram_simp⟩

/-- Isolated symbolic-execution step for `phase3InnerBody`, Branch 2 (`lHead[ℓ] ≠ 0`). -/
private theorem phase3Inner_nonempty_step {w : ℕ} (inst : Alg1Instance) {d : Data 40}
    {i rem b a bHd bTl lastV : ℕ}
    (hregs : BaseRegs (MemLayout.ofInstance inst) d)
    (hrS0 : d.regs rS0 = i) (hrS1 : d.regs rS1 = rem) (hrS4 : d.regs rS4 = b + 1)
    (hbTr : d.mem ((MemLayout.ofInstance inst).bTrackBase + b) = a)
    (hbHd : d.mem ((MemLayout.ofInstance inst).bHeadBase + b) = bHd)
    (hbTl : d.mem ((MemLayout.ofInstance inst).bTailBase + b) = bTl)
    (hlHd : d.mem ((MemLayout.ofInstance inst).lHeadBase +
      ((MemLayout.ofInstance inst).modK * a + rem)) ≠ 0)
    (hlTl : d.mem ((MemLayout.ofInstance inst).lTailBase +
      ((MemLayout.ofInstance inst).modK * a + rem)) = lastV + 1)
    (hFb : Fits w b) (hFbTr : Fits w ((MemLayout.ofInstance inst).bTrackBase + b))
    (hFm : Fits w ((MemLayout.ofInstance inst).modK * a))
    (hFl : Fits w ((MemLayout.ofInstance inst).modK * a + rem))
    (hFbH : Fits w ((MemLayout.ofInstance inst).bHeadBase + b))
    (hFbT : Fits w ((MemLayout.ofInstance inst).bTailBase + b))
    (hFlH : Fits w ((MemLayout.ofInstance inst).lHeadBase +
      ((MemLayout.ofInstance inst).modK * a + rem)))
    (hFlT : Fits w ((MemLayout.ofInstance inst).lTailBase +
      ((MemLayout.ofInstance inst).modK * a + rem)))
    (hFlV : Fits w lastV) (hFvN : Fits w ((MemLayout.ofInstance inst).vNextBase + lastV))
    (hFbN : Fits w ((MemLayout.ofInstance inst).bNextBase + b)) :
    ∃ z, ExecWithin w phase3InnerBody d z 22 ∧
      BaseRegs (MemLayout.ofInstance inst) z ∧
      z.regs rS0 = i ∧ z.regs rS1 = rem ∧
      z.mem = Function.update
        (Function.update d.mem
          ((MemLayout.ofInstance inst).lTailBase + ((MemLayout.ofInstance inst).modK * a + rem))
          bTl)
        ((MemLayout.ofInstance inst).vNextBase + lastV) bHd ∧
      z.regs rS4 = z.mem ((MemLayout.ofInstance inst).bNextBase + b) := by
  refine WP.exists_execWithin ?_
  unfold phase3InnerBody
  wram_exec [hregs.hZero, hregs.hOne, hregs.hModK, hregs.hBTrack, hregs.hBHead, hregs.hBTail,
    hregs.hLHead, hregs.hLTail, hregs.hVNext, hregs.hBNext, hrS0, hrS1, hrS4,
    hbTr, hbHd, hbTl, hlHd, hlTl]
  refine ⟨hregs.of_eq fun idx hidx ↦ by
      have h1 : idx ≠ rS7 := fun h ↦ by subst h; simp at hidx
      have h2 : idx ≠ rS9 := fun h ↦ by subst h; simp at hidx
      have h3 : idx ≠ rS6 := fun h ↦ by subst h; simp at hidx
      have h4 : idx ≠ rS8 := fun h ↦ by subst h; simp at hidx
      have h5 : idx ≠ rS10 := fun h ↦ by subst h; simp at hidx
      have h6 : idx ≠ rS11 := fun h ↦ by subst h; simp at hidx
      have h7 : idx ≠ rS2 := fun h ↦ by subst h; simp at hidx
      have h8 : idx ≠ rS4 := fun h ↦ by subst h; simp at hidx
      wram_simp [h1, h2, h3, h4, h5, h6, h7, h8],
    by wram_simp [hrS0], by wram_simp [hrS1],
    by simp only [Data.set_mem, Data.write_mem], by wram_simp⟩

/-- Pure memory-update facts for Phase 3 Branch 1 (`lHead[ℓ₀] = 0`). -/
private theorem phase3_mem_empty (inst : Alg1Instance) (m : ℕ → ℕ)
    {ℓ₀ bHd bTl : ℕ} (hℓ₀ : ℓ₀ < (2 * inst.h + 1) * inst.t) :
    let L := MemLayout.ofInstance inst
    let m' := Function.update (Function.update m (L.lHeadBase + ℓ₀) bHd) (L.lTailBase + ℓ₀) bTl
    (∀ addr, addr < L.lHeadBase ∨ L.cHeadBase ≤ addr → m' addr = m addr) ∧
    m' (L.lHeadBase + ℓ₀) = bHd ∧ m' (L.lTailBase + ℓ₀) = bTl ∧
    (∀ ℓ < (2 * inst.h + 1) * inst.t, ℓ ≠ ℓ₀ →
      m' (L.lHeadBase + ℓ) = m (L.lHeadBase + ℓ) ∧
      m' (L.lTailBase + ℓ) = m (L.lTailBase + ℓ)) := by
  obtain ⟨h1, h2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnL⟩ :=
    phase34_block_bounds inst
  refine ⟨fun addr hor ↦ ?_, ?_, by simp, fun ℓ hℓ hne ↦ ⟨?_, ?_⟩⟩
  · rcases hor with hlt | hge
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · rw [Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

/-- Pure memory-update facts for Phase 3 Branch 2 (`lHead[ℓ₀] ≠ 0`). -/
private theorem phase3_mem_nonempty (inst : Alg1Instance) (m : ℕ → ℕ)
    {ℓ₀ lastV bHd bTl : ℕ} (hℓ₀ : ℓ₀ < (2 * inst.h + 1) * inst.t) (hlV : lastV < inst.n) :
    let L := MemLayout.ofInstance inst
    let m' := Function.update (Function.update m (L.lTailBase + ℓ₀) bTl) (L.vNextBase + lastV) bHd
    (∀ addr, addr < L.lHeadBase ∨ (L.cHeadBase ≤ addr ∧ addr < L.vNextBase) ∨
        L.bTrackBase ≤ addr → m' addr = m addr) ∧
    m' (L.lHeadBase + ℓ₀) = m (L.lHeadBase + ℓ₀) ∧
    m' (L.lTailBase + ℓ₀) = bTl ∧
    m' (L.vNextBase + lastV) = bHd ∧
    (∀ u < inst.n, u ≠ lastV → m' (L.vNextBase + u) = m (L.vNextBase + u)) ∧
    (∀ ℓ < (2 * inst.h + 1) * inst.t, ℓ ≠ ℓ₀ →
      m' (L.lHeadBase + ℓ) = m (L.lHeadBase + ℓ) ∧
      m' (L.lTailBase + ℓ) = m (L.lTailBase + ℓ)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, _, _, _, _, _, _, hnL⟩ :=
    phase34_block_bounds inst
  refine ⟨fun addr hor ↦ ?_, ?_, ?_, by simp, fun u hu hne ↦ ?_, fun ℓ hℓ hne ↦ ⟨?_, ?_⟩⟩
  · rcases hor with hlt | ⟨hlo, hhi⟩ | hge
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · rw [Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

/-- Branch 1 of `phase3InnerBody`: target track `ℓ₀` is currently empty. -/
private theorem phase3Inner_empty {w : ℕ} (inst : Alg1Instance) (g : Phase2Ghost inst)
    (x₀ : Data 40) (hP : Phase2Post inst g x₀)
    (hfit : Fits w (MemLayout.ofInstance inst).wordBound)
    {i : ℕ} (hi : i < inst.p) {prefB restB : List ℕ} {b : ℕ}
    (hsplit : g.aBuckets ⟨i, hi⟩ = prefB ++ b :: restB)
    {d : Data 40} (hI : Phase3Inv inst g x₀ i prefB d)
    (hrS0 : d.regs rS0 = i) (hrS1 : d.regs rS1 = (i + 1) % (2 * inst.h + 1))
    (hrS4 : d.regs rS4 = b + 1)
    (hl0 : d.mem ((MemLayout.ofInstance inst).lHeadBase +
      ((MemLayout.ofInstance inst).modK * g.bTrack b + (i + 1) % (2 * inst.h + 1))) = 0) :
    ∃ z, ExecWithin w phase3InnerBody d z 22 ∧
      Phase3Inv inst g x₀ i (prefB ++ [b]) z ∧
      z.regs rS0 = i ∧ z.regs rS1 = (i + 1) % (2 * inst.h + 1) ∧
      z.regs rS4 = x₀.mem ((MemLayout.ofInstance inst).bNextBase + b) := by
  have hb_mem : b ∈ g.aBuckets ⟨i, hi⟩ := by rw [hsplit]; simp
  have hb_lt : b < g.numB := hP.ha_lt ⟨i, hi⟩ b hb_mem
  have hb_n : b < inst.n := Nat.lt_of_lt_of_le hb_lt hP.hnumB_le
  have ha_lt : g.bTrack b < inst.t := hP.hbTrack_lt b hb_lt
  have hrem_lt : (i + 1) % (2 * inst.h + 1) < 2 * inst.h + 1 := Nat.mod_lt _ (by omega)
  have hb_unproc : b ∉ processedBuckets inst g i prefB :=
    next_bucket_not_processed hi hsplit hP.ha_nodup hP.ha_disj
  have hpref_sub : ∀ b' ∈ prefB, ∃ i₀ : Fin inst.p, b' ∈ g.aBuckets i₀ := fun b' hb' ↦
    ⟨⟨i, hi⟩, by rw [hsplit]; exact List.mem_append_left _ hb'⟩
  have hmK : (MemLayout.ofInstance inst).modK = 2 * inst.h + 1 := MemLayout.modK_eq _
  have hℓ_lt : (MemLayout.ofInstance inst).modK * g.bTrack b + (i + 1) % (2 * inst.h + 1) <
      (2 * inst.h + 1) * inst.t := by
    rw [hmK]
    have hle : (2 * inst.h + 1) * (g.bTrack b + 1) ≤ (2 * inst.h + 1) * inst.t :=
      Nat.mul_le_mul_left _ (Nat.succ_le_of_lt ha_lt)
    linarith
  let ℓ₀ : Fin ((2 * inst.h + 1) * inst.t) :=
    ⟨(MemLayout.ofInstance inst).modK * g.bTrack b + (i + 1) % (2 * inst.h + 1), hℓ_lt⟩
  have hℓ₀_val : (2 * inst.h + 1) * g.bTrack b + (i + 1) % (2 * inst.h + 1) = ℓ₀.val := by
    simp [ℓ₀, hmK]
  have hdisj_b : ∀ (ℓ : Fin ((2 * inst.h + 1) * inst.t)) (u : Fin inst.n),
      u ∈ phase3TrackVerts inst g i prefB ℓ.val → u ∉ g.bVerts b := by
    intro ℓ u hu hub
    obtain ⟨b', hb'_proc, hub'⟩ := mem_phase3TrackVerts_exists hu
    have hb'_lt : b' < g.numB := mem_processedBuckets_lt hpref_sub hP.ha_lt hb'_proc
    exact hP.hb_disj b' hb'_lt b hb_lt (fun heq ↦ hb_unproc (heq ▸ hb'_proc)) u hub' hub
  have hbTr_read : d.mem ((MemLayout.ofInstance inst).bTrackBase + b) = g.bTrack b := by
    rw [hI.hkeep_hi _ (Nat.le_add_right _ _)]; exact hP.hbTrack b hb_lt
  have hempty_L : phase3TrackVerts inst g i prefB ℓ₀.val = [] :=
    List.map_eq_nil_iff.mp ((hI.hL ℓ₀).head_eq_zero_iff.mp hl0)
  obtain ⟨_, hFb, hFbTr, hFm, hFl, hFbH, hFbT, hFlH, hFlT, _, _, hFbN⟩ :=
    phase3_fits inst hfit hb_n ha_lt hrem_lt hb_n
  obtain ⟨z, hexec, hzregs, hzs0, hzs1, hzmem, hzs4⟩ :=
    phase3Inner_empty_step inst hI.hregs hrS0 hrS1 hrS4 hbTr_read rfl rfl hl0
      hFb hFbTr hFm hFl hFbH hFbT hFlH hFlT hFbN
  obtain ⟨hkeep_out, hhd0, htl0, hother⟩ :=
    phase3_mem_empty inst d.mem (bHd := d.mem ((MemLayout.ofInstance inst).bHeadBase + b))
      (bTl := d.mem ((MemLayout.ofInstance inst).bTailBase + b)) hℓ_lt
  have hge_cHead : (MemLayout.ofInstance inst).cHeadBase ≤ (MemLayout.ofInstance inst).vNextBase ∧
      (MemLayout.ofInstance inst).cHeadBase ≤ (MemLayout.ofInstance inst).bTrackBase ∧
      (MemLayout.ofInstance inst).bTrackBase ≤ (MemLayout.ofInstance inst).bHeadBase ∧
      (MemLayout.ofInstance inst).bHeadBase ≤ (MemLayout.ofInstance inst).bTailBase ∧
      (MemLayout.ofInstance inst).bTailBase ≤ (MemLayout.ofInstance inst).bNextBase := by
    obtain ⟨_, _, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, _, _, _, _, _, _⟩ :=
      phase34_block_bounds inst
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨z, hexec, ?_, hzs0, hzs1,
    hzs4.trans (by
      rw [hzmem, hkeep_out _ (Or.inr (by omega)), hI.hkeep_hi _ (by omega)])⟩
  refine
    { hregs := hzregs
      hkeep_low := fun addr hlt ↦ by
        rw [hzmem, hkeep_out addr (Or.inl hlt)]; exact hI.hkeep_low _ hlt
      hkeep_mid := fun addr hlo hhi ↦ by
        rw [hzmem, hkeep_out addr (Or.inr hlo)]; exact hI.hkeep_mid _ hlo hhi
      hkeep_hi := fun addr hge ↦ by
        rw [hzmem, hkeep_out addr (Or.inr (le_trans hge_cHead.2.1 hge))]; exact hI.hkeep_hi _ hge
      hL := fun ℓ ↦ by
        rw [phase3TrackVerts_append_bucket, hℓ₀_val]
        by_cases hℓ : ℓ₀ = ℓ
        · subst hℓ
          simp only [↓reduceIte, hempty_L, List.nil_append]
          rw [hzmem, hhd0, htl0]
          exact (hI.hB_unproc b hb_lt hb_unproc).frame fun u _ ↦
            hkeep_out _ (Or.inr (le_trans hge_cHead.1 (Nat.le_add_right _ _)))
        · have hne_val : ℓ₀.val ≠ ℓ.val := fun hv ↦ hℓ (Fin.ext hv)
          simp only [hne_val, ↓reduceIte]
          rw [hzmem, (hother ℓ.val ℓ.isLt (Ne.symm hne_val)).1,
            (hother ℓ.val ℓ.isLt (Ne.symm hne_val)).2]
          exact (hI.hL ℓ).frame fun u _ ↦
            hkeep_out _ (Or.inr (le_trans hge_cHead.1 (Nat.le_add_right _ _)))
      hL_nodup := fun ℓ ↦ by
        rw [phase3TrackVerts_append_bucket, hℓ₀_val]
        split_ifs
        · rw [List.nodup_append]
          exact ⟨hI.hL_nodup ℓ, hP.hb_nodup b hb_lt, fun u hu v hv heq ↦
            hdisj_b ℓ u hu (heq ▸ hv)⟩
        · exact hI.hL_nodup ℓ
      hB_unproc := fun b' hb'_lt hb'_unproc ↦ by
        have hb'_unproc0 : b' ∉ processedBuckets inst g i prefB := fun hm ↦
          hb'_unproc (by rw [processedBuckets_append_bucket]; exact List.mem_append_left _ hm)
        rw [hzmem, hkeep_out _ (Or.inr (by omega)), hkeep_out _ (Or.inr (by omega))]
        exact (hI.hB_unproc b' hb'_lt hb'_unproc0).frame fun u _ ↦
          hkeep_out _ (Or.inr (le_trans hge_cHead.1 (Nat.le_add_right _ _))) }

/-- Branch 2 of `phase3InnerBody`: target track `ℓ₀` is nonempty, link `lastV → bHead[b]`. -/
private theorem phase3Inner_nonempty {w : ℕ} (inst : Alg1Instance) (g : Phase2Ghost inst)
    (x₀ : Data 40) (hP : Phase2Post inst g x₀)
    (hfit : Fits w (MemLayout.ofInstance inst).wordBound)
    {i : ℕ} (hi : i < inst.p) {prefB restB : List ℕ} {b : ℕ}
    (hsplit : g.aBuckets ⟨i, hi⟩ = prefB ++ b :: restB)
    {d : Data 40} (hI : Phase3Inv inst g x₀ i prefB d)
    (hrS0 : d.regs rS0 = i) (hrS1 : d.regs rS1 = (i + 1) % (2 * inst.h + 1))
    (hrS4 : d.regs rS4 = b + 1)
    (hl0 : d.mem ((MemLayout.ofInstance inst).lHeadBase +
      ((MemLayout.ofInstance inst).modK * g.bTrack b + (i + 1) % (2 * inst.h + 1))) ≠ 0) :
    ∃ z, ExecWithin w phase3InnerBody d z 22 ∧
      Phase3Inv inst g x₀ i (prefB ++ [b]) z ∧
      z.regs rS0 = i ∧ z.regs rS1 = (i + 1) % (2 * inst.h + 1) ∧
      z.regs rS4 = x₀.mem ((MemLayout.ofInstance inst).bNextBase + b) := by
  have hb_mem : b ∈ g.aBuckets ⟨i, hi⟩ := by rw [hsplit]; simp
  have hb_lt : b < g.numB := hP.ha_lt ⟨i, hi⟩ b hb_mem
  have hb_n : b < inst.n := Nat.lt_of_lt_of_le hb_lt hP.hnumB_le
  have ha_lt : g.bTrack b < inst.t := hP.hbTrack_lt b hb_lt
  have hrem_lt : (i + 1) % (2 * inst.h + 1) < 2 * inst.h + 1 := Nat.mod_lt _ (by omega)
  have hb_unproc : b ∉ processedBuckets inst g i prefB :=
    next_bucket_not_processed hi hsplit hP.ha_nodup hP.ha_disj
  have hpref_sub : ∀ b' ∈ prefB, ∃ i₀ : Fin inst.p, b' ∈ g.aBuckets i₀ := fun b' hb' ↦
    ⟨⟨i, hi⟩, by rw [hsplit]; exact List.mem_append_left _ hb'⟩
  have hmK : (MemLayout.ofInstance inst).modK = 2 * inst.h + 1 := MemLayout.modK_eq _
  have hℓ_lt : (MemLayout.ofInstance inst).modK * g.bTrack b + (i + 1) % (2 * inst.h + 1) <
      (2 * inst.h + 1) * inst.t := by
    rw [hmK]
    have hle : (2 * inst.h + 1) * (g.bTrack b + 1) ≤ (2 * inst.h + 1) * inst.t :=
      Nat.mul_le_mul_left _ (Nat.succ_le_of_lt ha_lt)
    linarith
  let ℓ₀ : Fin ((2 * inst.h + 1) * inst.t) :=
    ⟨(MemLayout.ofInstance inst).modK * g.bTrack b + (i + 1) % (2 * inst.h + 1), hℓ_lt⟩
  have hℓ₀_val : (2 * inst.h + 1) * g.bTrack b + (i + 1) % (2 * inst.h + 1) = ℓ₀.val := by
    simp [ℓ₀, hmK]
  have hdisj_b : ∀ (ℓ : Fin ((2 * inst.h + 1) * inst.t)) (u : Fin inst.n),
      u ∈ phase3TrackVerts inst g i prefB ℓ.val → u ∉ g.bVerts b := by
    intro ℓ u hu hub
    obtain ⟨b', hb'_proc, hub'⟩ := mem_phase3TrackVerts_exists hu
    have hb'_lt : b' < g.numB := mem_processedBuckets_lt hpref_sub hP.ha_lt hb'_proc
    exact hP.hb_disj b' hb'_lt b hb_lt (fun heq ↦ hb_unproc (heq ▸ hb'_proc)) u hub' hub
  have hbTr_read : d.mem ((MemLayout.ofInstance inst).bTrackBase + b) = g.bTrack b := by
    rw [hI.hkeep_hi _ (Nat.le_add_right _ _)]; exact hP.hbTrack b hb_lt
  have hne_L : (phase3TrackVerts inst g i prefB ℓ₀.val).map Fin.val ≠ [] := fun hnil ↦
    hl0 ((hI.hL ℓ₀).head_eq_zero_iff.mpr hnil)
  obtain ⟨lastV, hlastV_mem, hlTl_eq, _⟩ := (hI.hL ℓ₀).tail_mem_of_ne_nil hne_L
  obtain ⟨lastV_fin, hlastV_fin_mem, hlastV_eq⟩ := List.mem_map.mp hlastV_mem
  have hlastV_lt : lastV < inst.n := hlastV_eq ▸ lastV_fin.isLt
  obtain ⟨_, hFb, hFbTr, hFm, hFl, hFbH, hFbT, hFlH, hFlT, hFlV, hFvN, hFbN⟩ :=
    phase3_fits inst hfit hb_n ha_lt hrem_lt hlastV_lt
  obtain ⟨z, hexec, hzregs, hzs0, hzs1, hzmem, hzs4⟩ :=
    phase3Inner_nonempty_step inst hI.hregs hrS0 hrS1 hrS4 hbTr_read rfl rfl hl0 hlTl_eq
      hFb hFbTr hFm hFl hFbH hFbT hFlH hFlT hFlV hFvN hFbN
  obtain ⟨hkeep_out, hhd0, htl0, hvN_last, hvN_other, hother⟩ :=
    phase3_mem_nonempty inst d.mem (bHd := d.mem ((MemLayout.ofInstance inst).bHeadBase + b))
      (bTl := d.mem ((MemLayout.ofInstance inst).bTailBase + b)) hℓ_lt hlastV_lt
  have hlastV_not_other_track : ∀ ℓ : Fin ((2 * inst.h + 1) * inst.t), ℓ ≠ ℓ₀ →
      lastV ∉ (phase3TrackVerts inst g i prefB ℓ.val).map Fin.val := by
    intro ℓ hne_ℓ hmem_ℓ
    obtain ⟨u, hu, huv⟩ := List.mem_map.mp hmem_ℓ
    have hu_eq : u = lastV_fin := Fin.ext (huv.trans hlastV_eq.symm)
    subst hu_eq
    obtain ⟨b₁, hb₁_proc, hu₁⟩ := mem_phase3TrackVerts_exists hlastV_fin_mem
    obtain ⟨b₂, hb₂_proc, hu₂⟩ := mem_phase3TrackVerts_exists hu
    have hb₁_lt := mem_processedBuckets_lt hpref_sub hP.ha_lt hb₁_proc
    have hb₂_lt := mem_processedBuckets_lt hpref_sub hP.ha_lt hb₂_proc
    have hb_eq : b₁ = b₂ := by
      by_contra hneb; exact hP.hb_disj b₁ hb₁_lt b₂ hb₂_lt hneb u hu₁ hu₂
    subst hb_eq
    have huniq : ∀ {ℓ₁ : ℕ}, u ∈ phase3TrackVerts inst g i prefB ℓ₁ →
        ∃ i' : Fin inst.p, b₁ ∈ g.aBuckets i' ∧
          (2 * inst.h + 1) * g.bTrack b₁ + (i'.val + 1) % (2 * inst.h + 1) = ℓ₁ := by
      intro ℓ₁ hm
      simp only [phase3TrackVerts, phase3BucketContrib, List.mem_append, List.mem_flatMap] at hm
      rcases hm with ⟨i', _, b', hb', hub'⟩ | ⟨b', hb', hub'⟩
      · split_ifs at hub' with htr
        · have hb'_lt := hP.ha_lt i' b' hb'
          have heq' : b' = b₁ := by
            by_contra hneb; exact hP.hb_disj b' hb'_lt b₁ hb₁_lt hneb u hub' hu₁
          subst heq'; exact ⟨i', hb', htr⟩
        · simp at hub'
      · split_ifs at hub' with htr
        · have hb'_mem : b' ∈ g.aBuckets ⟨i, hi⟩ := by rw [hsplit]; exact List.mem_append_left _ hb'
          have hb'_lt := hP.ha_lt ⟨i, hi⟩ b' hb'_mem
          have heq' : b' = b₁ := by
            by_contra hneb; exact hP.hb_disj b' hb'_lt b₁ hb₁_lt hneb u hub' hu₁
          subst heq'; exact ⟨⟨i, hi⟩, hb'_mem, htr⟩
        · simp at hub'
    obtain ⟨i₁, hi₁, hℓ₁⟩ := huniq hlastV_fin_mem
    obtain ⟨i₂, hi₂, hℓ₂⟩ := huniq hu
    have hi_eq : i₁ = i₂ := by by_contra hnei; exact hP.ha_disj i₁ i₂ hnei b₁ hi₁ hi₂
    subst hi_eq
    exact hne_ℓ (Fin.ext (hℓ₂.symm.trans hℓ₁))
  have hb_ge : (MemLayout.ofInstance inst).bTrackBase ≤ (MemLayout.ofInstance inst).bHeadBase ∧
      (MemLayout.ofInstance inst).bHeadBase ≤ (MemLayout.ofInstance inst).bTailBase ∧
      (MemLayout.ofInstance inst).bTailBase ≤ (MemLayout.ofInstance inst).bNextBase := by
    obtain ⟨_, _, _, _, _, _, _, _, _, h10, h11, h12, _, _, _, _, _, _, _⟩ :=
      phase34_block_bounds inst
    exact ⟨by omega, by omega, by omega⟩
  refine ⟨z, hexec, ?_, hzs0, hzs1,
    hzs4.trans (by
      rw [hzmem, hkeep_out _ (Or.inr (Or.inr (by omega))), hI.hkeep_hi _ (by omega)])⟩
  refine
    { hregs := hzregs
      hkeep_low := fun addr hlt ↦ by
        rw [hzmem, hkeep_out addr (Or.inl hlt)]; exact hI.hkeep_low _ hlt
      hkeep_mid := fun addr hlo hhi ↦ by
        rw [hzmem, hkeep_out addr (Or.inr (Or.inl ⟨hlo, hhi⟩))]; exact hI.hkeep_mid _ hlo hhi
      hkeep_hi := fun addr hge ↦ by
        rw [hzmem, hkeep_out addr (Or.inr (Or.inr hge))]; exact hI.hkeep_hi _ hge
      hL := fun ℓ ↦ by
        rw [phase3TrackVerts_append_bucket, hℓ₀_val]
        by_cases hℓ : ℓ₀ = ℓ
        · subst hℓ
          simp only [↓reduceIte, List.map_append]
          rw [hzmem, hhd0, htl0]
          have hne_b : (g.bVerts b).map Fin.val ≠ [] := by simp [hP.hb_nonempty b hb_lt]
          have hdisj_map : ∀ u ∈ (phase3TrackVerts inst g i prefB ℓ₀.val).map Fin.val,
              u ∉ (g.bVerts b).map Fin.val := by
            intro u hu hub
            obtain ⟨u₁, hu₁, rfl⟩ := List.mem_map.mp hu
            obtain ⟨u₂, hu₂, hequ⟩ := List.mem_map.mp hub
            exact hdisj_b ℓ₀ u₁ hu₁ (Fin.ext hequ.symm ▸ hu₂)
          have hcat := (hI.hL ℓ₀).concat_nonempty (hI.hB_unproc b hb_lt hb_unproc) hne_L hne_b
            (List.Nodup.map Fin.val_injective (hI.hL_nodup ℓ₀)) hdisj_map
          have hsub : d.mem ((MemLayout.ofInstance inst).lTailBase + ℓ₀.val) - 1 = lastV := by
            omega
          rw [hsub] at hcat
          refine hcat.frame fun u hu ↦ ?_
          have hu_lt : u < inst.n := by
            rw [List.mem_append, List.mem_map, List.mem_map] at hu
            rcases hu with ⟨w', _, rfl⟩ | ⟨w', _, rfl⟩ <;> exact w'.isLt
          by_cases hul : u = lastV
          · subst hul; rw [hvN_last, Function.update_self]
          · rw [hvN_other u hu_lt hul, Function.update_of_ne (fun h ↦ hul (Nat.add_left_cancel h))]
        · have hne_val : ℓ₀.val ≠ ℓ.val := fun hv ↦ hℓ (Fin.ext hv)
          simp only [hne_val, ↓reduceIte]
          rw [hzmem, (hother ℓ.val ℓ.isLt (Ne.symm hne_val)).1,
            (hother ℓ.val ℓ.isLt (Ne.symm hne_val)).2]
          refine (hI.hL ℓ).frame fun u hu ↦ ?_
          obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
          have hu_ne : u'.val ≠ lastV := fun heq ↦
            hlastV_not_other_track ℓ (Ne.symm hℓ) (heq ▸ List.mem_map_of_mem hu')
          exact hvN_other u'.val u'.isLt hu_ne
      hL_nodup := fun ℓ ↦ by
        rw [phase3TrackVerts_append_bucket, hℓ₀_val]
        split_ifs
        · rw [List.nodup_append]
          exact ⟨hI.hL_nodup ℓ, hP.hb_nodup b hb_lt, fun u hu v hv heq ↦
            hdisj_b ℓ u hu (heq ▸ hv)⟩
        · exact hI.hL_nodup ℓ
      hB_unproc := fun b' hb'_lt hb'_unproc ↦ by
        have hb'_unproc0 : b' ∉ processedBuckets inst g i prefB := fun hm ↦
          hb'_unproc (by rw [processedBuckets_append_bucket]; exact List.mem_append_left _ hm)
        rw [hzmem, hkeep_out _ (Or.inr (Or.inr (by omega))),
          hkeep_out _ (Or.inr (Or.inr (by omega)))]
        refine (hI.hB_unproc b' hb'_lt hb'_unproc0).frame fun u hu ↦ ?_
        obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
        have hu_ne : u'.val ≠ lastV := fun heq ↦ by
          have hu_eq : u' = lastV_fin := Fin.ext (heq.trans hlastV_eq.symm)
          subst hu_eq
          obtain ⟨b₁, hb₁_proc, hu₁⟩ := mem_phase3TrackVerts_exists hlastV_fin_mem
          have hb₁_lt := mem_processedBuckets_lt hpref_sub hP.ha_lt hb₁_proc
          exact hP.hb_disj b₁ hb₁_lt b' hb'_lt (fun h ↦ hb'_unproc0 (h ▸ hb₁_proc)) u' hu₁ hu'
        exact hvN_other u'.val u'.isLt hu_ne }

/-- Single-step invariant preservation for `phase3InnerBody` on bucket `b`. -/
private theorem phase3InnerBody_exec {w : ℕ} (inst : Alg1Instance) (g : Phase2Ghost inst)
    (x₀ : Data 40) (hP : Phase2Post inst g x₀)
    (hfit : Fits w (MemLayout.ofInstance inst).wordBound)
    {i : ℕ} (hi : i < inst.p) {prefB restB : List ℕ} {b : ℕ}
    (hsplit : g.aBuckets ⟨i, hi⟩ = prefB ++ b :: restB)
    {d : Data 40} (hI : Phase3Inv inst g x₀ i prefB d)
    (hrS0 : d.regs rS0 = i) (hrS1 : d.regs rS1 = (i + 1) % (2 * inst.h + 1))
    (hrS4 : d.regs rS4 = b + 1) :
    ∃ z, ExecWithin w phase3InnerBody d z 22 ∧
      Phase3Inv inst g x₀ i (prefB ++ [b]) z ∧
      z.regs rS0 = i ∧ z.regs rS1 = (i + 1) % (2 * inst.h + 1) ∧
      z.regs rS4 = x₀.mem ((MemLayout.ofInstance inst).bNextBase + b) := by
  by_cases hl0 : d.mem ((MemLayout.ofInstance inst).lHeadBase +
      ((MemLayout.ofInstance inst).modK * g.bTrack b + (i + 1) % (2 * inst.h + 1))) = 0
  · exact phase3Inner_empty inst g x₀ hP hfit hi hsplit hI hrS0 hrS1 hrS4 hl0
  · exact phase3Inner_nonempty inst g x₀ hP hfit hi hsplit hI hrS0 hrS1 hrS4 hl0

/-- Inner `while rZero < rS4` loop of Phase 3 walking the suffix `remB` of `g.aBuckets i` in
`24 * remB.length + 2` instructions. -/
private theorem phase3InnerLoop_exec {w : ℕ} (inst : Alg1Instance) (g : Phase2Ghost inst)
    (x₀ : Data 40) (hP : Phase2Post inst g x₀)
    (hfit : Fits w (MemLayout.ofInstance inst).wordBound) {i : ℕ} (hi : i < inst.p) :
    ∀ (remB prefB : List ℕ) (tl : ℕ) (d : Data 40),
      g.aBuckets ⟨i, hi⟩ = prefB ++ remB →
      Phase3Inv inst g x₀ i prefB d →
      HoldsLinkedList (MemLayout.ofInstance inst).bNextBase (d.regs rS4) tl remB x₀.mem →
      d.regs rS0 = i → d.regs rS1 = (i + 1) % (2 * inst.h + 1) →
      ∃ z, ExecWithin w (Code.loop (.lt rZero rS4) phase3InnerBody) d z (24 * remB.length + 2) ∧
        Phase3Inv inst g x₀ i (prefB ++ remB) z ∧ z.regs rS0 = i := by
  intro remB
  induction remB with
  | nil =>
    intro prefB tl d _ hI hrem hrS0 _
    have hrS4 : d.regs rS4 = 0 := hrem.1
    have hnot : ¬ (Cond.lt rZero rS4).Holds d := by
      simp [Cond.holds_lt, hI.hregs.hZero, hrS4]
    exact ⟨d, ExecWithin.loop_exit hnot, by simpa using hI, hrS0⟩
  | cons b restB ih =>
    intro prefB tl d hsplit hI hrem hrS0 hrS1
    obtain ⟨hrS4, tl', hrest, _, _⟩ := hrem.cons_head
    have hcond : (Cond.lt rZero rS4).Holds d := by
      simp [Cond.holds_lt, hI.hregs.hZero, hrS4]
    obtain ⟨z₁, he₁, hI₁, hs0₁, hs1₁, hs4₁⟩ :=
      phase3InnerBody_exec inst g x₀ hP hfit hi hsplit hI hrS0 hrS1 hrS4
    have hsplit' : g.aBuckets ⟨i, hi⟩ = (prefB ++ [b]) ++ restB := by
      simpa [List.append_assoc] using hsplit
    obtain ⟨z₂, he₂, hI₂, hs0₂⟩ :=
      ih (prefB ++ [b]) tl' z₁ hsplit' hI₁ (hs4₁ ▸ hrest) hs0₁ hs1₁
    refine ⟨z₂, (ExecWithin.loop_iter hcond he₁ he₂).mono ?_, ?_, hs0₂⟩
    · simp only [List.length_cons]; omega
    · simpa [List.append_assoc] using hI₂

/-- Outer loop body (`phase3OuterBody`) for path vertex `i < p`. -/
private theorem phase3OuterBody_exec {w : ℕ} (inst : Alg1Instance) (g : Phase2Ghost inst)
    (x₀ : Data 40) (hP : Phase2Post inst g x₀)
    (hfit : Fits w (MemLayout.ofInstance inst).wordBound) {i : ℕ} (hi : i < inst.p)
    {d : Data 40} (hI : Phase3Inv inst g x₀ i [] d) (hrS0 : d.regs rS0 = i) :
    ∃ z, ExecWithin w phase3OuterBody d z (24 * (g.aBuckets ⟨i, hi⟩).length + 7) ∧
      Phase3Inv inst g x₀ (i + 1) [] z ∧ z.regs rS0 = i + 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, hmK, _⟩ :=
    phase34_block_bounds inst
  have hF_ip1 : Fits w (i + 1) := hfit.of_le (by omega)
  have hF_mod : Fits w ((i + 1) % (MemLayout.ofInstance inst).modK) :=
    hfit.of_le (le_trans (Nat.le_of_lt (Nat.mod_lt _ (by omega))) (by omega))
  have hF_aH : Fits w ((MemLayout.ofInstance inst).aHeadBase + i) := hfit.of_le (by omega)
  have hmod_ne : (MemLayout.ofInstance inst).modK ≠ 0 := by omega
  have haH_eq : d.mem ((MemLayout.ofInstance inst).aHeadBase + i) =
      x₀.mem ((MemLayout.ofInstance inst).aHeadBase + i) :=
    hI.hkeep_mid _ (by omega) (by omega)
  refine WP.exists_execWithin ?_
  unfold phase3OuterBody
  wram_exec [hI.hregs.hOne, hI.hregs.hModK, hI.hregs.hAHead, hrS0, haH_eq]
  wram_call (phase3InnerLoop_exec inst g x₀ hP hfit hi (g.aBuckets ⟨i, hi⟩) []
    (x₀.mem ((MemLayout.ofInstance inst).aTailBase + i)) _ (by simp)
    { hregs := hI.hregs.of_eq fun idx hidx ↦ by
        have h1' : idx ≠ rS1 := fun h ↦ by subst h; simp at hidx
        have h2' : idx ≠ rS9 := fun h ↦ by subst h; simp at hidx
        have h3' : idx ≠ rS4 := fun h ↦ by subst h; simp at hidx
        wram_simp [h1', h2', h3']
      hkeep_low := hI.hkeep_low
      hkeep_mid := hI.hkeep_mid
      hkeep_hi := hI.hkeep_hi
      hL := hI.hL
      hL_nodup := hI.hL_nodup
      hB_unproc := hI.hB_unproc }
    (by wram_simp; exact hP.haBuckets ⟨i, hi⟩)
    (by wram_simp [hrS0]) (by wram_simp [hmK]))
    with z₂ ⟨hI₂, hs0₂⟩
  have hI₂' : Phase3Inv inst g x₀ (i + 1) [] z₂ :=
    { hregs := hI₂.hregs
      hkeep_low := hI₂.hkeep_low
      hkeep_mid := hI₂.hkeep_mid
      hkeep_hi := hI₂.hkeep_hi
      hL := fun ℓ ↦ by
        have h := hI₂.hL ℓ
        rwa [List.nil_append, phase3TrackVerts_succ_i inst g hi] at h
      hL_nodup := fun ℓ ↦ by
        have h := hI₂.hL_nodup ℓ
        rwa [List.nil_append, phase3TrackVerts_succ_i inst g hi] at h
      hB_unproc := fun b hb hnot ↦ by
        refine hI₂.hB_unproc b hb fun hm ↦ hnot ?_
        rwa [List.nil_append, processedBuckets_succ_i inst g hi] at hm }
  wram_exec [hI₂'.hregs.hOne, hs0₂]
  refine ⟨?_, by wram_simp⟩
  exact
    { hregs := hI₂'.hregs.of_eq fun idx hidx ↦ by
        have h1' : idx ≠ rS0 := fun h ↦ by subst h; simp at hidx
        wram_simp [h1']
      hkeep_low := hI₂'.hkeep_low
      hkeep_mid := hI₂'.hkeep_mid
      hkeep_hi := hI₂'.hkeep_hi
      hL := hI₂'.hL
      hL_nodup := hI₂'.hL_nodup
      hB_unproc := hI₂'.hB_unproc }

/-- Outer `while rS0 < rP` loop of Phase 3 scanning the remaining `k` path vertices from `i`. -/
private theorem phase3OuterLoop_exec {w : ℕ} (inst : Alg1Instance) (g : Phase2Ghost inst)
    (x₀ : Data 40) (hP : Phase2Post inst g x₀)
    (hfit : Fits w (MemLayout.ofInstance inst).wordBound) :
    ∀ (k i : ℕ), i + k = inst.p → ∀ (d : Data 40),
      Phase3Inv inst g x₀ i [] d → d.regs rS0 = i →
      ∃ z, ExecWithin w (Code.loop (.lt rS0 rP) phase3OuterBody) d z
          (24 * (((List.finRange inst.p).drop i).map fun i' ↦ (g.aBuckets i').length).sum +
            9 * k + 2) ∧
        Phase3Inv inst g x₀ inst.p [] z := by
  intro k
  induction k with
  | zero =>
    intro i hik d hI hrS0
    have hi_eq : i = inst.p := by omega
    have hnot : ¬ (Cond.lt rS0 rP).Holds d := by
      simp only [Cond.holds_lt, hrS0, hI.hregs.hP, MemLayout.ofInstance_p, hi_eq]; omega
    exact ⟨d, (ExecWithin.loop_exit hnot).mono (by omega), hi_eq ▸ hI⟩
  | succ k ih =>
    intro i hik d hI hrS0
    have hi : i < inst.p := by omega
    have hcond : (Cond.lt rS0 rP).Holds d := by
      simp only [Cond.holds_lt, hrS0, hI.hregs.hP, MemLayout.ofInstance_p]; exact hi
    obtain ⟨z₁, he₁, hI₁, hs0₁⟩ := phase3OuterBody_exec inst g x₀ hP hfit hi hI hrS0
    obtain ⟨z₂, he₂, hI₂⟩ := ih (i + 1) (by omega) z₁ hI₁ hs0₁
    have hdrop : (List.finRange inst.p).drop i =
        ⟨i, hi⟩ :: (List.finRange inst.p).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hi])]; simp
    refine ⟨z₂, (ExecWithin.loop_iter hcond he₁ he₂).mono ?_, hI₂⟩
    rw [hdrop, List.map_cons, List.sum_cons]; omega

/-- **Phase 3 contract (`phase3Code`)**: starting from `Phase2Post`, `phase3Code` concatenates all
nonempty buckets onto their target tracks `L_ℓ` in at most `24 * n + 9 * p + 3` instructions. -/
theorem phase3Code_exec {w : ℕ} (inst : Alg1Instance) (g : Phase2Ghost inst) (x : Data 40)
    (hfit : Fits w (MemLayout.ofInstance inst).wordBound) (hP : Phase2Post inst g x) :
    ∃ y, ExecWithin w phase3Code x y (24 * inst.n + 9 * inst.p + 3) ∧ Phase3Post inst y := by
  have hF0 : Fits w 0 := hfit.of_le (Nat.zero_le _)
  obtain ⟨h1, h2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnL⟩ := phase34_block_bounds inst
  refine WP.exists_execWithin ?_
  unfold phase3Code
  wram_exec
  wram_call (phase3OuterLoop_exec inst g x hP hfit inst.p 0 (by omega) _
    { hregs := hP.hregs.of_eq fun idx hidx ↦ by
        have h1' : idx ≠ rS0 := fun h ↦ by subst h; simp at hidx
        wram_simp [h1']
      hkeep_low := fun _ _ ↦ rfl
      hkeep_mid := fun _ _ _ ↦ rfl
      hkeep_hi := fun _ _ ↦ rfl
      hL := fun ℓ ↦ by
        have hℓ := ℓ.isLt
        rw [phase3TrackVerts_zero, List.map_nil]
        have hh := hP.hzL ((MemLayout.ofInstance inst).lHeadBase + ℓ.val) (by omega) (by omega)
        have ht := hP.hzL ((MemLayout.ofInstance inst).lTailBase + ℓ.val) (by omega) (by omega)
        wram_simp [hh, ht]
        exact HoldsLinkedList.nil _ _
      hL_nodup := fun ℓ ↦ by rw [phase3TrackVerts_zero]; exact List.nodup_nil
      hB_unproc := fun b hb _ ↦ hP.hbVerts b hb }
    (by wram_simp))
    with y hIf
  have hsum := sum_aBuckets_length_le hP
  simp only [List.drop_zero]
  refine ⟨by omega,
    { hregs := hIf.hregs
      hL := fun ℓ ↦ by rw [← phase3TrackVerts_end hP ℓ]; exact hIf.hL ℓ }⟩

end Phase3Proofs

end Papers.arxiv_2608_27096
