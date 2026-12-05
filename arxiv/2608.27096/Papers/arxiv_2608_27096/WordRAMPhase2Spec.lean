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

public import Papers.arxiv_2608_27096.WordRAMLayout

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Phase 2 Ghost State, Invariants, and Partial-Bucket Lemmas

This module defines the ghost state (`Phase2Ghost`), the postcondition (`Phase2Post`) handed from
Phase 2 to Phase 3, and the loop invariant (`Phase2Inv`) together with all combinatorial and
memory-framing lemmas supporting `phase2Code_exec` in `WordRAMPhase2.lean`.

## Main definitions

- `Phase2Ghost`: ghost state recording allocated bucket count `numB`, track assignments `bTrack`,
  bucket vertex lists `bVerts`, and active bucket-ID lists `aBuckets`.
- `Phase2Post`: postcondition established by Phase 2 and consumed by Phase 3.
- `Phase2Inv`: loop invariant maintained across all three nested loops of Phase 2.

## Main results

- `frame_read_only`, `phase2_block_bounds`, `newBucketGhost_ok`, `sum_vertexList_tracksH`:
  framing, layout-separation, ghost-update, and total-work lemmas for Phase 2.
-/

public section

open Cslib.WordRAM

namespace Papers.arxiv_2608_27096

/-! ### 1. Ghost State and Postcondition for Phase 2 -/

section Phase2Spec

/-- Ghost state tracking all dynamically allocated nonempty buckets and active lists in Phase 2. -/
structure Phase2Ghost (inst : Alg1Instance) where
  /-- Number of allocated buckets (`0 ≤ numB ≤ n`). -/
  numB : ℕ
  /-- Input track index `a < t` associated with bucket ID `b` (`b < numB`). -/
  bTrack : ℕ → ℕ
  /-- Vertex list of bucket ID `b` (`b < numB`). -/
  bVerts : ℕ → List (Fin inst.n)
  /-- List of bucket IDs in `𝒜_i` (`i : Fin p`). -/
  aBuckets : Fin inst.p → List ℕ

/-- Postcondition established at the end of Phase 2 (`phase2Code`) and consumed by Phase 3. -/
structure Phase2Post (inst : Alg1Instance) (g : Phase2Ghost inst) (d : Data 40) : Prop where
  /-- Base registers `0..27` remain intact. -/
  hregs : BaseRegs (MemLayout.ofInstance inst) d
  /-- Input arrays remain intact. -/
  hin : InputInMem inst d.mem
  /-- Output track arrays `lHead`, `lTail` remain zero-initialized. -/
  hzL : ∀ addr, (MemLayout.ofInstance inst).lHeadBase ≤ addr →
    addr < (MemLayout.ofInstance inst).cHeadBase → d.mem addr = 0
  /-- At most `n` buckets were allocated. -/
  hnumB_le : g.numB ≤ inst.n
  /-- Every allocated bucket has track index `< t`. -/
  hbTrack_lt : ∀ b < g.numB, g.bTrack b < inst.t
  /-- `bTrack[b]` stores `g.bTrack b` for every allocated bucket `b < numB`. -/
  hbTrack : ∀ b < g.numB,
    d.mem ((MemLayout.ofInstance inst).bTrackBase + b) = g.bTrack b
  /-- `(bHead[b], bTail[b])` in `vNext` realizes `(g.bVerts b).map Fin.val`. -/
  hbVerts : ∀ b < g.numB,
    HoldsLinkedList (MemLayout.ofInstance inst).vNextBase
      (d.mem ((MemLayout.ofInstance inst).bHeadBase + b))
      (d.mem ((MemLayout.ofInstance inst).bTailBase + b))
      ((g.bVerts b).map Fin.val) d.mem
  /-- `(aHead[i], aTail[i])` in `bNext` realizes `g.aBuckets i`. -/
  haBuckets : ∀ i : Fin inst.p,
    HoldsLinkedList (MemLayout.ofInstance inst).bNextBase
      (d.mem ((MemLayout.ofInstance inst).aHeadBase + i.val))
      (d.mem ((MemLayout.ofInstance inst).aTailBase + i.val))
      (g.aBuckets i) d.mem
  /-- Every allocated bucket is nonempty. -/
  hb_nonempty : ∀ b < g.numB, g.bVerts b ≠ []
  /-- Every allocated bucket has no duplicate vertices. -/
  hb_nodup : ∀ b < g.numB, (g.bVerts b).Nodup
  /-- Distinct allocated buckets are vertex-disjoint. -/
  hb_disj : ∀ b₁ < g.numB, ∀ b₂ < g.numB, b₁ ≠ b₂ → ∀ v ∈ g.bVerts b₁, v ∉ g.bVerts b₂
  /-- Every bucket ID in `g.aBuckets i` is `< g.numB`. -/
  ha_lt : ∀ i : Fin inst.p, ∀ b ∈ g.aBuckets i, b < g.numB
  /-- Each `g.aBuckets i` has no duplicate bucket IDs. -/
  ha_nodup : ∀ i : Fin inst.p, (g.aBuckets i).Nodup
  /-- Active bucket lists for distinct path vertices `i₁ ≠ i₂` are bucket-ID-disjoint. -/
  ha_disj : ∀ i₁ i₂ : Fin inst.p, i₁ ≠ i₂ → ∀ b ∈ g.aBuckets i₁, b ∉ g.aBuckets i₂
  /-- Mapping `g.aBuckets i` by `g.bTrack` yields `activeTracks` (as `ℕ`). -/
  hactive : ∀ i : Fin inst.p,
    (g.aBuckets i).map g.bTrack =
      (activeTracks inst.tracksH.tracks inst.vx inst.vy i).map Fin.val
  /-- Every bucket `b ∈ g.aBuckets i` stores `bucket inst.tracksH.tracks inst.vx inst.vy i a`. -/
  hbucket : ∀ i : Fin inst.p, ∀ b ∈ g.aBuckets i, ∀ (hb : g.bTrack b < inst.t),
    g.bVerts b = bucket inst.tracksH.tracks inst.vx inst.vy i ⟨g.bTrack b, hb⟩

end Phase2Spec

/-! ### 2. Partial Bucket Specifications and Combinatorial Lemmas -/

section Phase2Helpers

/-- Partial contents of bucket `B_{i,a}` after processing the first `j` vertices of `T_a` and a
prefix `pref` of `C_y` (the `j`-th vertex of `T_a`). -/
def curTrackBucket (inst : Alg1Instance) (a j : ℕ)
    (pref : List (Fin inst.n)) (i : Fin inst.p) : List (Fin inst.n) :=
  if ha : a < inst.t then
    (((inst.tracksH.tracks ⟨a, ha⟩).take j).flatMap fun y ↦
        (vertexList inst.vy y).filter fun v ↦ decide (inst.vx v = i)) ++
      (pref.filter fun v ↦ decide (inst.vx v = i))
  else []

/-- Expected contents of bucket `B_{i,a₀}` at progress point `(a, j, pref)` of Phase 2. -/
def expectedBucket (inst : Alg1Instance) (a j : ℕ) (pref : List (Fin inst.n))
    (i : Fin inst.p) (a₀ : Fin inst.t) : List (Fin inst.n) :=
  if a₀.val < a then bucket inst.tracksH.tracks inst.vx inst.vy i a₀
  else if a₀.val = a then curTrackBucket inst a j pref i
  else []

/-- Expected active-track list `𝒜_i` at progress point `(a, j, pref)` of Phase 2. -/
def expectedActive (inst : Alg1Instance) (a j : ℕ) (pref : List (Fin inst.n))
    (i : Fin inst.p) : List (Fin inst.t) :=
  (List.finRange inst.t).filter fun a₀ ↦ !(expectedBucket inst a j pref i a₀).isEmpty

/-- `curTrackBucket` at `j = 0, pref = []` is empty. -/
theorem curTrackBucket_zero (inst : Alg1Instance) (a : ℕ) (i : Fin inst.p) :
    curTrackBucket inst a 0 [] i = [] := by
  unfold curTrackBucket; split_ifs <;> simp

/-- `expectedBucket` at `a₀.val = a` equals `curTrackBucket`. -/
theorem expectedBucket_eq_cur (inst : Alg1Instance) {a j : ℕ} {pref : List (Fin inst.n)}
    {i : Fin inst.p} {a₀ : Fin inst.t} (h : a₀.val = a) :
    expectedBucket inst a j pref i a₀ = curTrackBucket inst a j pref i := by
  simp [expectedBucket, h]

/-- Every track `a₀ ∈ expectedActive` has `a₀.val ≤ a`. -/
theorem mem_expectedActive_le {inst : Alg1Instance} {a j : ℕ} {pref : List (Fin inst.n)}
    {i : Fin inst.p} {a₀ : Fin inst.t} (h : a₀ ∈ expectedActive inst a j pref i) :
    a₀.val ≤ a := by
  simp only [expectedActive, List.mem_filter, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    expectedBucket] at h
  by_contra hgt
  have h1 : ¬ a₀.val < a := by omega
  have h2 : ¬ a₀.val = a := by omega
  simp only [h1, h2, ↓reduceIte] at h
  exact h.2 rfl

/-- If `curTrackBucket = []`, every track in `expectedActive` is strictly `< a`. -/
theorem mem_expectedActive_lt_of_empty {inst : Alg1Instance} {a j : ℕ}
    {pref : List (Fin inst.n)} {i : Fin inst.p} {a₀ : Fin inst.t}
    (h : a₀ ∈ expectedActive inst a j pref i) (hempty : curTrackBucket inst a j pref i = []) :
    a₀.val < a := by
  have hle := mem_expectedActive_le h
  simp only [expectedActive, List.mem_filter, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    expectedBucket] at h
  by_contra hge
  have heq : a₀.val = a := by omega
  simp only [heq, lt_irrefl, ↓reduceIte, hempty] at h
  exact h.2 rfl

/-- Appending one vertex `v` to `pref` updates `curTrackBucket` only at `i = inst.vx v`. -/
theorem curTrackBucket_append_singleton (inst : Alg1Instance) {a : ℕ} (ha : a < inst.t)
    (j : ℕ) (pref : List (Fin inst.n)) (v : Fin inst.n) (i : Fin inst.p) :
    curTrackBucket inst a j (pref ++ [v]) i =
      if inst.vx v = i then curTrackBucket inst a j pref i ++ [v]
      else curTrackBucket inst a j pref i := by
  unfold curTrackBucket
  simp only [ha, ↓reduceDIte, List.filter_append, List.filter_cons, List.filter_nil]
  by_cases hv : inst.vx v = i
  · simp [hv, List.append_assoc]
  · simp [hv]

/-- Appending one vertex `v` leaves `expectedBucket` unchanged away from `(inst.vx v, a)`. -/
theorem expectedBucket_append_of_ne (inst : Alg1Instance) {a : ℕ} (ha : a < inst.t)
    (j : ℕ) (pref : List (Fin inst.n)) (v : Fin inst.n) (i : Fin inst.p) (a₀ : Fin inst.t)
    (hne : i ≠ inst.vx v ∨ a₀.val ≠ a) :
    expectedBucket inst a j (pref ++ [v]) i a₀ = expectedBucket inst a j pref i a₀ := by
  unfold expectedBucket
  split_ifs with hlt heq
  · rfl
  · rcases hne with hi | ha0
    · rw [curTrackBucket_append_singleton inst ha]; simp [Ne.symm hi]
    · exact absurd heq ha0
  · rfl

/-- Appending one vertex `v` leaves `expectedActive` unchanged for `i ≠ inst.vx v`. -/
theorem expectedActive_append_of_ne (inst : Alg1Instance) {a : ℕ} (ha : a < inst.t)
    (j : ℕ) (pref : List (Fin inst.n)) (v : Fin inst.n) {i : Fin inst.p} (hi : i ≠ inst.vx v) :
    expectedActive inst a j (pref ++ [v]) i = expectedActive inst a j pref i := by
  unfold expectedActive; congr 1; funext a₀
  rw [expectedBucket_append_of_ne inst ha j pref v i a₀ (Or.inl hi)]

/-- Appending one vertex `v` updates `expectedActive` at `inst.vx v` by appending `⟨a, ha⟩` iff
`curTrackBucket` was previously empty. -/
theorem expectedActive_append_self (inst : Alg1Instance) {a : ℕ} (ha : a < inst.t)
    (j : ℕ) (pref : List (Fin inst.n)) (v : Fin inst.n) :
    expectedActive inst a j (pref ++ [v]) (inst.vx v) =
      if curTrackBucket inst a j pref (inst.vx v) = [] then
        expectedActive inst a j pref (inst.vx v) ++ [⟨a, ha⟩]
      else expectedActive inst a j pref (inst.vx v) := by
  let aFin : Fin inst.t := ⟨a, ha⟩
  have hsplit : List.finRange inst.t =
      (List.finRange inst.t).take a ++ [aFin] ++ (List.finRange inst.t).drop (a + 1) := by
    have hlt' : a < (List.finRange inst.t).length := by simp [ha]
    conv_lhs => rw [← List.take_append_drop a (List.finRange inst.t),
      List.drop_eq_getElem_cons hlt']
    simp [aFin]
  have hdrop_nil : ∀ (p' : List (Fin inst.n)),
      ((List.finRange inst.t).drop (a + 1)).filter
        (fun a₀ ↦ !(expectedBucket inst a j p' (inst.vx v) a₀).isEmpty) = [] := by
    intro p'
    rw [List.filter_eq_nil_iff]
    intro a₀ ha₀
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp ha₀
    rw [List.length_drop, List.length_finRange] at hk
    rw [List.getElem_drop, List.getElem_finRange] at heq
    have hval : a₀.val = a + 1 + k := congrArg Fin.val heq.symm
    have h1 : ¬ a₀.val < a := by omega
    have h2 : ¬ a₀.val = a := by omega
    simp [expectedBucket, h1, h2]
  have htake_eq :
      ((List.finRange inst.t).take a).filter
        (fun a₀ ↦ !(expectedBucket inst a j (pref ++ [v]) (inst.vx v) a₀).isEmpty) =
      ((List.finRange inst.t).take a).filter
        (fun a₀ ↦ !(expectedBucket inst a j pref (inst.vx v) a₀).isEmpty) := by
    refine List.filter_congr fun a₀ ha₀ ↦ ?_
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp ha₀
    rw [List.length_take, List.length_finRange] at hk
    rw [List.getElem_take, List.getElem_finRange] at heq
    have hval : a₀.val = k := congrArg Fin.val heq.symm
    rw [expectedBucket_append_of_ne inst ha j pref v (inst.vx v) a₀ (Or.inr (by omega))]
  have hcur_new : expectedBucket inst a j (pref ++ [v]) (inst.vx v) aFin =
      curTrackBucket inst a j pref (inst.vx v) ++ [v] := by
    simp only [expectedBucket, aFin, lt_irrefl, ↓reduceIte]
    rw [curTrackBucket_append_singleton inst ha]; simp
  have hcur_old : expectedBucket inst a j pref (inst.vx v) aFin =
      curTrackBucket inst a j pref (inst.vx v) := by
    simp [expectedBucket, aFin]
  have hne_new : (!(curTrackBucket inst a j pref (inst.vx v) ++ [v]).isEmpty) = true := by simp
  unfold expectedActive
  conv_lhs => rw [hsplit, List.filter_append, List.filter_append, hdrop_nil, List.append_nil,
    htake_eq, List.filter_cons, List.filter_nil, hcur_new, hne_new]
  conv_rhs => rw [hsplit, List.filter_append, List.filter_append, hdrop_nil, List.append_nil,
    List.filter_cons, List.filter_nil, hcur_old]
  by_cases hempty : curTrackBucket inst a j pref (inst.vx v) = []
  · simp [hempty, aFin]
  · have hne_old : (!(curTrackBucket inst a j pref (inst.vx v)).isEmpty) = true := by
      simp [hempty]
    simp [hempty, hne_old]

/-- Advancing `j` after scanning all of `C_{T_a[j]}` leaves `curTrackBucket` unchanged. -/
theorem curTrackBucket_succ_j (inst : Alg1Instance) {a : ℕ} (ha : a < inst.t) {j : ℕ}
    (hj : j < (inst.tracksH.tracks ⟨a, ha⟩).length) (i : Fin inst.p) :
    curTrackBucket inst a j (vertexList inst.vy ((inst.tracksH.tracks ⟨a, ha⟩)[j]'hj)) i =
      curTrackBucket inst a (j + 1) [] i := by
  unfold curTrackBucket
  simp only [ha, ↓reduceDIte, List.filter_nil, List.append_nil]
  rw [List.take_succ_eq_append_getElem hj, List.flatMap_append]
  simp

/-- Advancing `j` after scanning all of `C_{T_a[j]}` leaves `expectedBucket` unchanged. -/
theorem expectedBucket_succ_j (inst : Alg1Instance) {a : ℕ} (ha : a < inst.t) {j : ℕ}
    (hj : j < (inst.tracksH.tracks ⟨a, ha⟩).length) (i : Fin inst.p) (a₀ : Fin inst.t) :
    expectedBucket inst a j (vertexList inst.vy ((inst.tracksH.tracks ⟨a, ha⟩)[j]'hj)) i a₀ =
      expectedBucket inst a (j + 1) [] i a₀ := by
  unfold expectedBucket
  split_ifs
  · rfl
  · rw [curTrackBucket_succ_j inst ha hj i]
  · rfl

/-- Advancing `j` after scanning all of `C_{T_a[j]}` leaves `expectedActive` unchanged. -/
theorem expectedActive_succ_j (inst : Alg1Instance) {a : ℕ} (ha : a < inst.t) {j : ℕ}
    (hj : j < (inst.tracksH.tracks ⟨a, ha⟩).length) (i : Fin inst.p) :
    expectedActive inst a j (vertexList inst.vy ((inst.tracksH.tracks ⟨a, ha⟩)[j]'hj)) i =
      expectedActive inst a (j + 1) [] i := by
  unfold expectedActive; congr 1; funext a₀; rw [expectedBucket_succ_j inst ha hj]

/-- Advancing `a` after scanning all of `T_a` leaves `expectedBucket` unchanged. -/
theorem expectedBucket_succ_a (inst : Alg1Instance) {a : ℕ} (ha : a < inst.t)
    (i : Fin inst.p) (a₀ : Fin inst.t) :
    expectedBucket inst a (inst.tracksH.tracks ⟨a, ha⟩).length [] i a₀ =
      expectedBucket inst (a + 1) 0 [] i a₀ := by
  unfold expectedBucket curTrackBucket
  by_cases hlt : a₀.val < a
  · have hlt' : a₀.val < a + 1 := by omega
    simp [hlt, hlt']
  · by_cases heq : a₀.val = a
    · have ha0 : a₀ = ⟨a, ha⟩ := Fin.ext heq
      subst ha0
      simp only [lt_irrefl, Nat.lt_succ_self, ha, ↓reduceIte, ↓reduceDIte, List.filter_nil,
        List.append_nil, List.take_length, bucket_eq_flatMap]
    · have h1 : ¬ a₀.val < a + 1 := by omega
      simp only [hlt, heq, h1, ↓reduceIte]
      by_cases heq1 : a₀.val = a + 1
      · simp only [heq1, ↓reduceIte]; split_ifs <;> simp
      · simp [heq1]

/-- Advancing `a` after scanning all of `T_a` leaves `expectedActive` unchanged. -/
theorem expectedActive_succ_a (inst : Alg1Instance) {a : ℕ} (ha : a < inst.t)
    (i : Fin inst.p) :
    expectedActive inst a (inst.tracksH.tracks ⟨a, ha⟩).length [] i =
      expectedActive inst (a + 1) 0 [] i := by
  unfold expectedActive; congr 1; funext a₀; rw [expectedBucket_succ_a inst ha]

/-- At `(0, 0, [])`, `expectedBucket` is empty. -/
theorem expectedBucket_zero (inst : Alg1Instance) (i : Fin inst.p) (a₀ : Fin inst.t) :
    expectedBucket inst 0 0 [] i a₀ = [] := by
  unfold expectedBucket curTrackBucket
  split_ifs with h1 h2 h3
  · omega
  · simp
  · rfl
  · rfl

/-- At `(0, 0, [])`, `expectedActive` is empty. -/
theorem expectedActive_zero (inst : Alg1Instance) (i : Fin inst.p) :
    expectedActive inst 0 0 [] i = [] := by
  unfold expectedActive
  rw [List.filter_eq_nil_iff]
  intro a₀ _; simp [expectedBucket_zero]

/-- At `(t, 0, [])`, `expectedBucket` equals `bucket`. -/
theorem expectedBucket_end (inst : Alg1Instance) (i : Fin inst.p) (a₀ : Fin inst.t) :
    expectedBucket inst inst.t 0 [] i a₀ =
      bucket inst.tracksH.tracks inst.vx inst.vy i a₀ := by
  simp [expectedBucket, a₀.isLt]

/-- At `(t, 0, [])`, `expectedActive` equals `activeTracks`. -/
theorem expectedActive_end (inst : Alg1Instance) (i : Fin inst.p) :
    expectedActive inst inst.t 0 [] i =
      activeTracks inst.tracksH.tracks inst.vx inst.vy i := by
  rw [activeTracks_eq_filter]
  unfold expectedActive; congr 1; funext a₀; rw [expectedBucket_end]

/-- Pigeonhole bound: `numB` pairwise-disjoint nonempty lists omitting `v` satisfy `numB < n`. -/
theorem numB_lt_of_fresh {n numB : ℕ} {bVerts : ℕ → List (Fin n)} {v : Fin n}
    (hne : ∀ b < numB, bVerts b ≠ [])
    (hdisj : ∀ b₁ < numB, ∀ b₂ < numB, b₁ ≠ b₂ → ∀ u ∈ bVerts b₁, u ∉ bVerts b₂)
    (hfresh : ∀ b < numB, v ∉ bVerts b) : numB < n := by
  choose rep hrep using fun b : Fin numB ↦
    List.exists_mem_of_ne_nil (bVerts b.val) (hne b.val b.isLt)
  let f : Option (Fin numB) → Fin n
    | none => v
    | some b => rep b
  have hinj : Function.Injective f := by
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some b =>
        have h : v = rep b := hxy
        exact False.elim (hfresh b.val b.isLt (h ▸ hrep b))
    | some b₁ =>
      cases y with
      | none =>
        have h : rep b₁ = v := hxy
        exact False.elim (hfresh b₁.val b₁.isLt (h ▸ hrep b₁))
      | some b₂ =>
        by_contra hne'
        have hne_val : b₁.val ≠ b₂.val := fun hv ↦ hne' (congrArg Option.some (Fin.ext hv))
        have h : rep b₁ = rep b₂ := hxy
        exact hdisj b₁.val b₁.isLt b₂.val b₂.isLt hne_val (rep b₁) (hrep b₁) (h ▸ hrep b₂)
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_option, Fintype.card_fin] at hcard
  omega

/-- Pigeonhole bound: `numB` pairwise-disjoint nonempty lists in `Fin n` satisfy `numB ≤ n`. -/
theorem numB_le_of_disj {n numB : ℕ} {bVerts : ℕ → List (Fin n)}
    (hne : ∀ b < numB, bVerts b ≠ [])
    (hdisj : ∀ b₁ < numB, ∀ b₂ < numB, b₁ ≠ b₂ → ∀ u ∈ bVerts b₁, u ∉ bVerts b₂) :
    numB ≤ n := by
  choose rep hrep using fun b : Fin numB ↦
    List.exists_mem_of_ne_nil (bVerts b.val) (hne b.val b.isLt)
  have hinj : Function.Injective rep := by
    intro b₁ b₂ hxy
    by_contra hne'
    have hne_val : b₁.val ≠ b₂.val := fun hv ↦ hne' (Fin.ext hv)
    exact hdisj b₁.val b₁.isLt b₂.val b₂.isLt hne_val (rep b₁) (hrep b₁) (hxy ▸ hrep b₂)
  have hcard := Fintype.card_le_of_injective rep hinj
  simp only [Fintype.card_fin] at hcard
  exact hcard

/-- Sum of `|C_y|` over all `y ∈ T_a` and `a < t` equals `n`. -/
theorem sum_vertexList_tracksH (inst : Alg1Instance) :
    (((List.finRange inst.t).map fun a ↦
        ((inst.tracksH.tracks a).map fun y ↦ (vertexList inst.vy y).length).sum).sum) =
      inst.n := by
  have hflat :
      (((List.finRange inst.t).map fun a ↦
          ((inst.tracksH.tracks a).map fun y ↦ (vertexList inst.vy y).length).sum).sum) =
        (((List.finRange inst.t).flatMap inst.tracksH.tracks).map
          fun y ↦ (vertexList inst.vy y).length).sum := by
    induction (List.finRange inst.t) with
    | nil => simp
    | cons a rest ih => simp [ih]
  rw [hflat]
  have hperm :
      ((List.finRange inst.t).flatMap inst.tracksH.tracks).Perm (List.finRange inst.m) := by
    have hnd : ((List.finRange inst.t).flatMap inst.tracksH.tracks).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun a _ ↦ inst.tracksH.nodup a, ?_⟩
      refine (List.nodup_finRange inst.t).imp_of_mem ?_
      intro a₁ _ a₂ _ hne y h1 h2
      exact inst.tracksH.disjoint hne y h1 h2
    refine (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange inst.m)).mpr fun y ↦ ?_
    simp only [List.mem_flatMap, List.mem_finRange, true_and, iff_true]
    exact inst.tracksH.cover y
  rw [(hperm.map _).sum_eq]
  have hsum_fin : (((List.finRange inst.m).map fun y ↦ (vertexList inst.vy y).length).sum) =
      ∑ y : Fin inst.m, (vertexList inst.vy y).length := by
    rw [Fin.sum_univ_def]
  rw [hsum_fin]
  have hcard : ∀ y : Fin inst.m,
      (vertexList inst.vy y).length =
        (Finset.univ.filter fun v : Fin inst.n ↦ inst.vy v = y).card := by
    intro y
    rw [vertexList_eq_filter]
    have hnd : ((List.finRange inst.n).filter fun v ↦ decide (inst.vy v = y)).Nodup :=
      (List.nodup_finRange inst.n).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext v; simp
  simp_rw [hcard]
  have hpart := Finset.card_eq_sum_card_fiberwise (f := inst.vy) (s := Finset.univ)
    (t := Finset.univ) (fun v _ ↦ Finset.mem_univ _)
  simpa using hpart.symm

end Phase2Helpers

/-! ### 3. Loop Invariant and Shared Framing/Ghost Lemmas -/

section Phase2Invariant

/-- Main invariant maintained across all three nested loops of Phase 2 at progress `(a, j, pref)`.
-/
structure Phase2Inv (inst : Alg1Instance) (a j : ℕ) (pref : List (Fin inst.n))
    (g : Phase2Ghost inst) (d : Data 40) : Prop where
  /-- Base registers `0..27` match `MemLayout.ofInstance inst`. -/
  hregs : BaseRegs (MemLayout.ofInstance inst) d
  /-- Input arrays remain intact. -/
  hin : InputInMem inst d.mem
  /-- Vertex lists `C_y` remain intact in `(cHead, cTail, cNext)`. -/
  hC : ∀ yv : Fin inst.m,
    HoldsLinkedList (MemLayout.ofInstance inst).cNextBase
      (d.mem ((MemLayout.ofInstance inst).cHeadBase + yv.val))
      (d.mem ((MemLayout.ofInstance inst).cTailBase + yv.val))
      ((vertexList inst.vy yv).map Fin.val) d.mem
  /-- Output track arrays `lHead`, `lTail` remain zeroed. -/
  hzL : ∀ addr, (MemLayout.ofInstance inst).lHeadBase ≤ addr →
    addr < (MemLayout.ofInstance inst).cHeadBase → d.mem addr = 0
  /-- `rS5` holds the allocated bucket count `g.numB`. -/
  hrS5 : d.regs rS5 = g.numB
  /-- Every allocated bucket has track index `< t`. -/
  hbTrack_lt : ∀ b < g.numB, g.bTrack b < inst.t
  /-- `bTrack[b] = g.bTrack b` for `b < numB`. -/
  hbTrack : ∀ b < g.numB,
    d.mem ((MemLayout.ofInstance inst).bTrackBase + b) = g.bTrack b
  /-- `(bHead[b], bTail[b])` in `vNext` realizes `(g.bVerts b).map Fin.val`. -/
  hbVerts : ∀ b < g.numB,
    HoldsLinkedList (MemLayout.ofInstance inst).vNextBase
      (d.mem ((MemLayout.ofInstance inst).bHeadBase + b))
      (d.mem ((MemLayout.ofInstance inst).bTailBase + b))
      ((g.bVerts b).map Fin.val) d.mem
  /-- `(aHead[i], aTail[i])` in `bNext` realizes `g.aBuckets i`. -/
  haBuckets : ∀ i : Fin inst.p,
    HoldsLinkedList (MemLayout.ofInstance inst).bNextBase
      (d.mem ((MemLayout.ofInstance inst).aHeadBase + i.val))
      (d.mem ((MemLayout.ofInstance inst).aTailBase + i.val))
      (g.aBuckets i) d.mem
  /-- `lastA[i] ≤ a + 1`, with equality iff `curTrackBucket inst a j pref i ≠ []`. -/
  hlastA : ∀ i : Fin inst.p,
    d.mem ((MemLayout.ofInstance inst).lastABase + i.val) ≤ a + 1 ∧
    (d.mem ((MemLayout.ofInstance inst).lastABase + i.val) = a + 1 ↔
      curTrackBucket inst a j pref i ≠ [])
  /-- Every allocated bucket is nonempty. -/
  hb_nonempty : ∀ b < g.numB, g.bVerts b ≠ []
  /-- Every allocated bucket has no duplicate vertices. -/
  hb_nodup : ∀ b < g.numB, (g.bVerts b).Nodup
  /-- Distinct allocated buckets are vertex-disjoint. -/
  hb_disj : ∀ b₁ < g.numB, ∀ b₂ < g.numB, b₁ ≠ b₂ → ∀ v ∈ g.bVerts b₁, v ∉ g.bVerts b₂
  /-- Every bucket ID in `g.aBuckets i` is `< g.numB`. -/
  ha_lt : ∀ i : Fin inst.p, ∀ b ∈ g.aBuckets i, b < g.numB
  /-- Each `g.aBuckets i` has no duplicate bucket IDs. -/
  ha_nodup : ∀ i : Fin inst.p, (g.aBuckets i).Nodup
  /-- Active lists for distinct path vertices are bucket-ID-disjoint. -/
  ha_disj : ∀ i₁ i₂ : Fin inst.p, i₁ ≠ i₂ → ∀ b ∈ g.aBuckets i₁, b ∉ g.aBuckets i₂
  /-- Every allocated bucket appears in some `g.aBuckets i`. -/
  hseen : ∀ b < g.numB, ∃ i : Fin inst.p, b ∈ g.aBuckets i
  /-- Mapping `g.aBuckets i` by `g.bTrack` matches `expectedActive`. -/
  hactive : ∀ i : Fin inst.p,
    (g.aBuckets i).map g.bTrack = (expectedActive inst a j pref i).map Fin.val
  /-- Every bucket `b ∈ g.aBuckets i` matches `expectedBucket`. -/
  hbucket : ∀ i : Fin inst.p, ∀ b ∈ g.aBuckets i, ∀ (hb : g.bTrack b < inst.t),
    g.bVerts b = expectedBucket inst a j pref i ⟨g.bTrack b, hb⟩

/-- Exact block-separation equations for `MemLayout.ofInstance inst` (no `let` binder so
syntactic matching with `MemLayout.ofInstance inst` is immediate). -/
theorem phase2_block_bounds (inst : Alg1Instance) :
    (MemLayout.ofInstance inst).tOffBase + inst.t + 1 = (MemLayout.ofInstance inst).tVertBase ∧
    (MemLayout.ofInstance inst).tVertBase + inst.m = (MemLayout.ofInstance inst).vxBase ∧
    (MemLayout.ofInstance inst).vxBase + inst.n = (MemLayout.ofInstance inst).vyBase ∧
    (MemLayout.ofInstance inst).vyBase + inst.n = (MemLayout.ofInstance inst).lHeadBase ∧
    (MemLayout.ofInstance inst).lHeadBase ≤ (MemLayout.ofInstance inst).cHeadBase ∧
    (MemLayout.ofInstance inst).cHeadBase + inst.m = (MemLayout.ofInstance inst).cTailBase ∧
    (MemLayout.ofInstance inst).cTailBase + inst.m = (MemLayout.ofInstance inst).aHeadBase ∧
    (MemLayout.ofInstance inst).aHeadBase + inst.p = (MemLayout.ofInstance inst).aTailBase ∧
    (MemLayout.ofInstance inst).aTailBase + inst.p = (MemLayout.ofInstance inst).lastABase ∧
    (MemLayout.ofInstance inst).lastABase + inst.p = (MemLayout.ofInstance inst).cNextBase ∧
    (MemLayout.ofInstance inst).cNextBase + inst.n = (MemLayout.ofInstance inst).vNextBase ∧
    (MemLayout.ofInstance inst).vNextBase + inst.n = (MemLayout.ofInstance inst).bTrackBase ∧
    (MemLayout.ofInstance inst).bTrackBase + inst.n = (MemLayout.ofInstance inst).bHeadBase ∧
    (MemLayout.ofInstance inst).bHeadBase + inst.n = (MemLayout.ofInstance inst).bTailBase ∧
    (MemLayout.ofInstance inst).bTailBase + inst.n = (MemLayout.ofInstance inst).bNextBase ∧
    (MemLayout.ofInstance inst).bNextBase + inst.n = (MemLayout.ofInstance inst).outHdrBase ∧
    (MemLayout.ofInstance inst).outHdrBase ≤ (MemLayout.ofInstance inst).wordBound ∧
    inst.n ≤ (MemLayout.ofInstance inst).wordBound ∧
    inst.t ≤ (MemLayout.ofInstance inst).wordBound ∧
    inst.m ≤ (MemLayout.ofInstance inst).wordBound ∧
    inst.p ≤ (MemLayout.ofInstance inst).wordBound := by
  have hLp : (MemLayout.ofInstance inst).p = inst.p := rfl
  have hLm : (MemLayout.ofInstance inst).m = inst.m := rfl
  have hLt : (MemLayout.ofInstance inst).t = inst.t := rfl
  have hLn : (MemLayout.ofInstance inst).n = inst.n := rfl
  refine ⟨by rw [MemLayout.tVertBase_eq, MemLayout.tOffBase_eq, hLt],
    (MemLayout.vxBase_eq _).symm, (MemLayout.vyBase_eq _).symm, (MemLayout.lHeadBase_eq _).symm,
    by rw [MemLayout.cHeadBase_eq, MemLayout.lTailBase_eq]; omega,
    (MemLayout.cTailBase_eq _).symm, (MemLayout.aHeadBase_eq _).symm,
    (MemLayout.aTailBase_eq _).symm, (MemLayout.lastABase_eq _).symm,
    (MemLayout.cNextBase_eq _).symm, (MemLayout.vNextBase_eq _).symm,
    (MemLayout.bTrackBase_eq _).symm, (MemLayout.bHeadBase_eq _).symm,
    (MemLayout.bTailBase_eq _).symm, (MemLayout.bNextBase_eq _).symm,
    (MemLayout.outHdrBase_eq _).symm,
    by rw [MemLayout.wordBound_def, MemLayout.totalWords_def, MemLayout.outVertBase_eq,
      MemLayout.outOffBase_eq]; omega,
    by rw [MemLayout.wordBound_eq]; omega,
    by rw [MemLayout.wordBound_eq]; omega,
    by rw [MemLayout.wordBound_eq]; omega,
    by rw [MemLayout.wordBound_eq]; omega⟩

/-- Shared memory-region framing for `hin`, `hC`, and `hzL`: any memory `mem'` agreeing with
`d.mem` on `[0 .. aHeadBase)` and `[cNextBase .. vNextBase)` preserves all three. -/
theorem frame_read_only {inst : Alg1Instance} {a j : ℕ} {pref : List (Fin inst.n)}
    {g : Phase2Ghost inst} {d : Data 40} (hI : Phase2Inv inst a j pref g d) {mem' : ℕ → ℕ}
    (heq : ∀ addr, addr < (MemLayout.ofInstance inst).aHeadBase ∨
        ((MemLayout.ofInstance inst).cNextBase ≤ addr ∧
          addr < (MemLayout.ofInstance inst).vNextBase) →
      mem' addr = d.mem addr) :
    InputInMem inst mem' ∧
    (∀ yv : Fin inst.m,
      HoldsLinkedList (MemLayout.ofInstance inst).cNextBase
        (mem' ((MemLayout.ofInstance inst).cHeadBase + yv.val))
        (mem' ((MemLayout.ofInstance inst).cTailBase + yv.val))
        ((vertexList inst.vy yv).map Fin.val) mem') ∧
    (∀ addr, (MemLayout.ofInstance inst).lHeadBase ≤ addr →
      addr < (MemLayout.ofInstance inst).cHeadBase → mem' addr = 0) := by
  obtain ⟨_, _, _, _, h5, h6, h7, _, _, _, h11, _, _, _, _, _, _, _, _, _, _⟩ :=
    phase2_block_bounds inst
  refine ⟨hI.hin.frame fun addr haddr ↦ heq addr (Or.inl (by omega)),
    fun yv ↦ ?_, fun addr hlo hhi ↦ (heq addr (Or.inl (by omega))).trans (hI.hzL addr hlo hhi)⟩
  have hyv_lt : yv.val < inst.m := yv.isLt
  rw [heq _ (Or.inl (by omega)), heq _ (Or.inl (by omega))]
  refine (hI.hC yv).frame fun u hu ↦ ?_
  rw [List.mem_map] at hu
  obtain ⟨u', _, rfl⟩ := hu
  have hu_lt : u'.val < inst.n := u'.isLt
  exact heq _ (Or.inr ⟨by omega, by omega⟩)

/-- When `curTrackBucket ≠ []`, `g.aBuckets i` ends at a bucket `b` on track `a`. -/
theorem Phase2Inv.last_bucket_eq {inst : Alg1Instance} {a j : ℕ} (ha : a < inst.t)
    {pref : List (Fin inst.n)} {g : Phase2Ghost inst} {d : Data 40}
    (hI : Phase2Inv inst a j pref g d) {i : Fin inst.p}
    (hne : curTrackBucket inst a j pref i ≠ []) :
    ∃ (b : ℕ), (g.aBuckets i).getLast? = some b ∧ b < g.numB ∧ g.bTrack b = a ∧
      g.bVerts b = curTrackBucket inst a j pref i := by
  have hmem_a : (⟨a, ha⟩ : Fin inst.t) ∈ expectedActive inst a j pref i := by
    simp only [expectedActive, List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, expectedBucket, lt_irrefl, ↓reduceIte]
    exact hne
  have hact_ne : expectedActive inst a j pref i ≠ [] := List.ne_nil_of_mem hmem_a
  have haB_ne : g.aBuckets i ≠ [] := by
    intro hnil
    have h := hI.hactive i
    rw [hnil, List.map_nil] at h
    exact hact_ne (List.map_eq_nil_iff.mp h.symm)
  let b := (g.aBuckets i).getLast haB_ne
  have hb_last : (g.aBuckets i).getLast? = some b := List.getLast?_eq_some_getLast haB_ne
  have hb_mem : b ∈ g.aBuckets i := List.getLast_mem haB_ne
  have hb_lt : b < g.numB := hI.ha_lt i b hb_mem
  have hmap_last : ((g.aBuckets i).map g.bTrack).getLast? = some (g.bTrack b) := by
    rw [List.getLast?_map, hb_last]; rfl
  have hexp_last : ((expectedActive inst a j pref i).map Fin.val).getLast? = some a := by
    have hsorted : (expectedActive inst a j pref i).Pairwise (· < ·) :=
      (List.pairwise_lt_finRange inst.t).filter _
    have hgl : (expectedActive inst a j pref i).getLast hact_ne = ⟨a, ha⟩ := by
      have hle : ((expectedActive inst a j pref i).getLast hact_ne).val ≤ a :=
        mem_expectedActive_le (List.getLast_mem hact_ne)
      by_contra hne_gl
      have hne_val : ((expectedActive inst a j pref i).getLast hact_ne).val ≠ a :=
        fun hv ↦ hne_gl (Fin.ext hv)
      have hlt_gl : ((expectedActive inst a j pref i).getLast hact_ne) < ⟨a, ha⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem_a
      have hlen_pos : 0 < (expectedActive inst a j pref i).length :=
        List.length_pos_of_ne_nil hact_ne
      have hlast_idx : (expectedActive inst a j pref i).getLast hact_ne =
          (expectedActive inst a j pref i)[(expectedActive inst a j pref i).length - 1]'(by
            omega) :=
        List.getLast_eq_getElem hact_ne
      by_cases hlast_eq : idx = (expectedActive inst a j pref i).length - 1
      · subst hlast_eq; rw [hlast_idx, hget] at hne_gl; exact hne_gl rfl
      · have hlt_pw := List.pairwise_iff_getElem.mp hsorted idx
          ((expectedActive inst a j pref i).length - 1) hidx (by omega) (by omega)
        rw [hget, ← hlast_idx] at hlt_pw
        exact not_lt_of_gt hlt_gl hlt_pw
    rw [List.getLast?_map, List.getLast?_eq_some_getLast hact_ne, hgl]; rfl
  rw [hI.hactive i] at hmap_last
  have htr : g.bTrack b = a := Option.some.inj (hmap_last.symm.trans hexp_last)
  have hbv : g.bVerts b = curTrackBucket inst a j pref i := by
    have hb_tr_lt : g.bTrack b < inst.t := hI.hbTrack_lt b hb_lt
    rw [hI.hbucket i b hb_mem hb_tr_lt]
    simp [expectedBucket, htr]
  exact ⟨b, hb_last, hb_lt, htr, hbv⟩

/-- The next unprocessed vertex `v` in `C_{T_a[j]}` does not occur in any allocated bucket. -/
theorem Phase2Inv.fresh_vertex {inst : Alg1Instance} {a j : ℕ} (ha : a < inst.t)
    (hj : j < (inst.tracksH.tracks ⟨a, ha⟩).length)
    {pref rest : List (Fin inst.n)} {v : Fin inst.n}
    (hsplit : vertexList inst.vy ((inst.tracksH.tracks ⟨a, ha⟩)[j]'hj) = pref ++ v :: rest)
    {g : Phase2Ghost inst} {d : Data 40} (hI : Phase2Inv inst a j pref g d) :
    ∀ b < g.numB, v ∉ g.bVerts b := by
  let y : Fin inst.m := (inst.tracksH.tracks ⟨a, ha⟩)[j]'hj
  have hvy : inst.vy v = y := by
    have hv_mem : v ∈ vertexList inst.vy y := by rw [hsplit]; simp
    exact (mem_vertexList_iff inst.vy).mp hv_mem
  have hy_mem : y ∈ inst.tracksH.tracks ⟨a, ha⟩ := List.getElem_mem hj
  intro b hb hvb
  obtain ⟨i, hbi⟩ := hI.hseen b hb
  have htr_lt : g.bTrack b < inst.t := hI.hbTrack_lt b hb
  rw [hI.hbucket i b hbi htr_lt] at hvb
  unfold expectedBucket at hvb
  split_ifs at hvb with hlt heq
  · have hmem := (mem_bucket_iff inst.tracksH.tracks inst.vx inst.vy).mp hvb
    rw [hvy] at hmem
    have hne : (⟨g.bTrack b, htr_lt⟩ : Fin inst.t) ≠ ⟨a, ha⟩ := fun h ↦ by
      have hv : g.bTrack b = a := congrArg Fin.val h
      dsimp only at hlt
      omega
    exact inst.tracksH.disjoint hne y hmem.2 hy_mem
  · unfold curTrackBucket at hvb
    simp only [ha, ↓reduceDIte, List.mem_append, List.mem_flatMap, List.mem_filter,
      mem_vertexList_iff, decide_eq_true_eq] at hvb
    rcases hvb with ⟨y', hy'_take, hvy', _⟩ | ⟨hv_pref, _⟩
    · have hy'_eq : y' = y := hvy'.symm.trans hvy
      subst hy'_eq
      obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hy'_take
      rw [List.length_take] at hk
      rw [List.getElem_take] at hgk
      have hk_lt_j : k < j := by omega
      have hnd := List.pairwise_iff_getElem.mp (inst.tracksH.nodup ⟨a, ha⟩) k j
        (by omega) hj hk_lt_j
      exact hnd hgk
    · have hnd : (vertexList inst.vy y).Nodup := by
        rw [vertexList_eq_filter]
        exact (List.nodup_finRange inst.n).filter _
      rw [hsplit, List.nodup_append] at hnd
      exact hnd.2.2 v hv_pref v List.mem_cons_self rfl
  · simp at hvb

/-- The tail pointer of a nonempty `HoldsLinkedList` equals `l.getLast + 1`. -/
theorem holdsLinkedList_tail_eq_getLast {nextBase hd tl : ℕ} {l : List ℕ} {mem : ℕ → ℕ}
    (h : HoldsLinkedList nextBase hd tl l mem) (hne : l ≠ []) : tl = l.getLast hne + 1 := by
  induction l generalizing hd with
  | nil => exact False.elim (hne rfl)
  | cons x rest ih =>
    cases rest with
    | nil => exact h.2.1
    | cons y rest' => exact ih h.2.2 (List.cons_ne_nil y rest')

/-- Pure ghost-state invariants for allocating a new singleton bucket `[v]` on track `a` at
`i₀ = inst.vx v` when `curTrackBucket inst a j pref i₀ = []`. -/
structure NewBucketGhostOk (inst : Alg1Instance) (a j : ℕ) (pref : List (Fin inst.n))
    (v : Fin inst.n) (g' : Phase2Ghost inst) : Prop where
  /-- Every allocated bucket has track index `< t`. -/
  hbTrack_lt : ∀ b < g'.numB, g'.bTrack b < inst.t
  /-- Every allocated bucket is nonempty. -/
  hb_nonempty : ∀ b < g'.numB, g'.bVerts b ≠ []
  /-- Every allocated bucket has no duplicates. -/
  hb_nodup : ∀ b < g'.numB, (g'.bVerts b).Nodup
  /-- Distinct allocated buckets are vertex-disjoint. -/
  hb_disj : ∀ b₁ < g'.numB, ∀ b₂ < g'.numB, b₁ ≠ b₂ → ∀ u ∈ g'.bVerts b₁, u ∉ g'.bVerts b₂
  /-- Every bucket ID in `g'.aBuckets i` is `< g'.numB`. -/
  ha_lt : ∀ i : Fin inst.p, ∀ b ∈ g'.aBuckets i, b < g'.numB
  /-- Each `g'.aBuckets i` has no duplicate bucket IDs. -/
  ha_nodup : ∀ i : Fin inst.p, (g'.aBuckets i).Nodup
  /-- Active lists for distinct path vertices are disjoint. -/
  ha_disj : ∀ i₁ i₂ : Fin inst.p, i₁ ≠ i₂ → ∀ b ∈ g'.aBuckets i₁, b ∉ g'.aBuckets i₂
  /-- Every allocated bucket belongs to some `g'.aBuckets i`. -/
  hseen : ∀ b < g'.numB, ∃ i : Fin inst.p, b ∈ g'.aBuckets i
  /-- Mapping `g'.aBuckets i` by `g'.bTrack` matches `expectedActive`. -/
  hactive : ∀ i : Fin inst.p,
    (g'.aBuckets i).map g'.bTrack = (expectedActive inst a j (pref ++ [v]) i).map Fin.val
  /-- Every bucket `b ∈ g'.aBuckets i` matches `expectedBucket`. -/
  hbucket : ∀ i : Fin inst.p, ∀ b ∈ g'.aBuckets i, ∀ (htr : g'.bTrack b < inst.t),
    g'.bVerts b = expectedBucket inst a j (pref ++ [v]) i ⟨g'.bTrack b, htr⟩

/-- Verification of all pure ghost invariants when allocating a fresh bucket for `v`. -/
theorem newBucketGhost_ok {inst : Alg1Instance} {a j : ℕ} (ha : a < inst.t)
    {pref : List (Fin inst.n)} {v : Fin inst.n} {g : Phase2Ghost inst} {d : Data 40}
    (hI : Phase2Inv inst a j pref g d)
    (hfresh : ∀ b < g.numB, v ∉ g.bVerts b)
    (hcur : curTrackBucket inst a j pref (inst.vx v) = []) :
    let i₀ := inst.vx v
    let bNew := g.numB
    NewBucketGhostOk inst a j pref v
      { numB := bNew + 1
        bTrack := Function.update g.bTrack bNew a
        bVerts := Function.update g.bVerts bNew [v]
        aBuckets := Function.update g.aBuckets i₀ (g.aBuckets i₀ ++ [bNew]) } := by
  let i₀ := inst.vx v
  let bNew := g.numB
  refine
    { hbTrack_lt := fun b hb ↦ by
        change b < bNew + 1 at hb
        by_cases hbb : b = bNew
        · subst hbb; simp [bNew, ha]
        · simp only [bNew, Function.update_of_ne hbb]; exact hI.hbTrack_lt b (by omega)
      hb_nonempty := fun b hb ↦ by
        change b < bNew + 1 at hb
        by_cases hbb : b = bNew
        · subst hbb; simp [bNew]
        · simp only [bNew, Function.update_of_ne hbb]; exact hI.hb_nonempty b (by omega)
      hb_nodup := fun b hb ↦ by
        change b < bNew + 1 at hb
        by_cases hbb : b = bNew
        · subst hbb; simp [bNew]
        · simp only [bNew, Function.update_of_ne hbb]; exact hI.hb_nodup b (by omega)
      hb_disj := fun b₁ hb₁ b₂ hb₂ hne u hu₁ hu₂ ↦ by
        change b₁ < bNew + 1 at hb₁
        change b₂ < bNew + 1 at hb₂
        by_cases h1 : b₁ = bNew
        · subst h1
          have h2 : b₂ ≠ bNew := Ne.symm hne
          simp only [bNew, Function.update_self, Function.update_of_ne h2,
            List.mem_singleton] at hu₁ hu₂
          subst hu₁; exact hfresh b₂ (by omega) hu₂
        · by_cases h2 : b₂ = bNew
          · subst h2
            simp only [bNew, Function.update_self, Function.update_of_ne h1,
              List.mem_singleton] at hu₁ hu₂
            subst hu₂; exact hfresh b₁ (by omega) hu₁
          · simp only [bNew, Function.update_of_ne h1, Function.update_of_ne h2] at hu₁ hu₂
            exact hI.hb_disj b₁ (by omega) b₂ (by omega) hne u hu₁ hu₂
      ha_lt := fun i b hb ↦ by
        change b < bNew + 1
        by_cases hi : i = i₀
        · subst hi
          simp only [i₀, Function.update_self, List.mem_append, List.mem_singleton] at hb
          rcases hb with hb | rfl
          · have := hI.ha_lt i₀ b hb; omega
          · omega
        · simp only [i₀, Function.update_of_ne hi] at hb
          have := hI.ha_lt i b hb; omega
      ha_nodup := fun i ↦ by
        by_cases hi : i = i₀
        · subst hi
          simp only [i₀, Function.update_self, List.nodup_append, List.nodup_singleton,
            List.mem_singleton, forall_eq, true_and]
          exact ⟨hI.ha_nodup i₀, fun b hb heq ↦ by have := hI.ha_lt i₀ b hb; omega⟩
        · simp only [i₀, Function.update_of_ne hi]; exact hI.ha_nodup i
      ha_disj := fun i₁ i₂ hne b h1 h2 ↦ by
        by_cases hi1 : i₁ = i₀
        · subst hi1
          simp only [i₀, Function.update_self, Function.update_of_ne (Ne.symm hne),
            List.mem_append, List.mem_singleton] at h1 h2
          rcases h1 with h1 | rfl
          · exact hI.ha_disj i₀ i₂ hne b h1 h2
          · have := hI.ha_lt i₂ bNew h2; omega
        · by_cases hi2 : i₂ = i₀
          · subst hi2
            simp only [i₀, Function.update_self, Function.update_of_ne hi1,
              List.mem_append, List.mem_singleton] at h1 h2
            rcases h2 with h2 | rfl
            · exact hI.ha_disj i₁ i₀ hne b h1 h2
            · have := hI.ha_lt i₁ bNew h1; omega
          · simp only [i₀, Function.update_of_ne hi1, Function.update_of_ne hi2] at h1 h2
            exact hI.ha_disj i₁ i₂ hne b h1 h2
      hseen := fun b hb ↦ by
        change b < bNew + 1 at hb
        by_cases hbb : b = bNew
        · subst hbb; exact ⟨i₀, by simp [i₀, bNew]⟩
        · obtain ⟨i, hbi⟩ := hI.hseen b (by omega)
          refine ⟨i, ?_⟩
          by_cases hi : i = i₀
          · subst hi; simp [i₀, hbi]
          · simp [i₀, Function.update_of_ne hi, hbi]
      hactive := fun i ↦ by
        by_cases hi : i = i₀
        · subst hi
          simp only [i₀, Function.update_self, List.map_append, List.map_cons, List.map_nil]
          have hmap_old : (g.aBuckets i₀).map (Function.update g.bTrack g.numB a) =
              (g.aBuckets i₀).map g.bTrack := List.map_congr_left fun b hb ↦ by
            have := hI.ha_lt i₀ b hb; exact Function.update_of_ne (by omega) _ _
          rw [hmap_old, hI.hactive i₀, expectedActive_append_self inst ha]
          simp [i₀, hcur]
        · simp only [i₀, Function.update_of_ne hi]
          have hmap_old : (g.aBuckets i).map (Function.update g.bTrack g.numB a) =
              (g.aBuckets i).map g.bTrack := List.map_congr_left fun b hb ↦ by
            have := hI.ha_lt i b hb; exact Function.update_of_ne (by omega) _ _
          rw [hmap_old, hI.hactive i, expectedActive_append_of_ne inst ha j pref v hi]
      hbucket := fun i b hb htr ↦ by
        by_cases hbb : b = bNew
        · subst hbb
          have hi : i = i₀ := by
            by_contra hne_i
            simp only [i₀, Function.update_of_ne hne_i] at hb
            have := hI.ha_lt i bNew hb; omega
          subst hi
          simp only [i₀, bNew, Function.update_self]
          have hcur_eq : expectedBucket inst a j (pref ++ [v]) (inst.vx v) ⟨a, ha⟩ =
              curTrackBucket inst a j (pref ++ [v]) (inst.vx v) := by
            simp [expectedBucket]
          rw [hcur_eq, curTrackBucket_append_singleton inst ha]
          simp [hcur]
        · have hbi : b ∈ g.aBuckets i := by
            by_cases hi : i = i₀
            · subst hi
              simp only [i₀, Function.update_self, List.mem_append, List.mem_singleton] at hb
              exact hb.resolve_right hbb
            · simpa [i₀, Function.update_of_ne hi] using hb
          have htr' : g.bTrack b < inst.t := by
            simpa [bNew, Function.update_of_ne hbb] using htr
          simp only [bNew, Function.update_of_ne hbb]
          rw [hI.hbucket i b hbi htr']
          have hne_or : i ≠ inst.vx v ∨ g.bTrack b ≠ a := by
            by_cases hi : i = i₀
            · subst hi; right
              have hmem_map : g.bTrack b ∈ (expectedActive inst a j pref i₀).map Fin.val := by
                rw [← hI.hactive i₀]; exact List.mem_map_of_mem hbi
              rw [List.mem_map] at hmem_map
              obtain ⟨a₀, ha₀_mem, ha₀_val⟩ := hmem_map
              have hlt_a := mem_expectedActive_lt_of_empty ha₀_mem hcur
              omega
            · exact Or.inl hi
          exact (expectedBucket_append_of_ne inst ha j pref v i ⟨g.bTrack b, htr'⟩ hne_or).symm }

/-- `expectedActive` has no duplicate track indices. -/
theorem expectedActive_nodup (inst : Alg1Instance) (a j : ℕ) (pref : List (Fin inst.n))
    (i : Fin inst.p) : (expectedActive inst a j pref i).Nodup :=
  (List.nodup_finRange inst.t).filter _

/-- `csrTrackOffset` is monotone in its track-prefix index. -/
theorem csrTrackOffset_mono {m t : ℕ} (tracks : Fin t → List (Fin m)) :
    ∀ {a b : ℕ}, a ≤ b → b ≤ t → csrTrackOffset tracks a ≤ csrTrackOffset tracks b := by
  intro a b hab
  induction hab with
  | refl => intro _; exact Nat.le_refl _
  | @step b' _ ih =>
    intro hb'
    have h1 := ih (Nat.le_of_succ_le hb')
    have h2 := csrTrackOffset_succ tracks (Nat.lt_of_succ_le hb')
    rw [Nat.succ_eq_add_one, h2]
    omega

/-- Prefix sum of track lengths over `List.finRange t` matches `csrTrackOffset`. -/
theorem sum_tracksH_length_eq (inst : Alg1Instance) :
    ((List.finRange inst.t).map fun tr ↦ (inst.tracksH.tracks tr).length).sum = inst.m := by
  have htake : ∀ k ≤ inst.t,
      (((List.finRange inst.t).take k).map fun tr ↦ (inst.tracksH.tracks tr).length).sum =
        csrTrackOffset inst.tracksH.tracks k := by
    intro k
    induction k with
    | zero => intro _; simp [csrTrackOffset_zero]
    | succ k ih =>
      intro hk
      have hlt : k < inst.t := by omega
      rw [List.take_succ_eq_append_getElem (by simp [hlt]), List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        ih (Nat.le_of_lt hlt), csrTrackOffset_succ inst.tracksH.tracks hlt]
      simp
  have hfull := htake inst.t (Nat.le_refl _)
  rw [List.take_of_length_le (by simp)] at hfull
  exact hfull.trans (csrTrackOffset_end inst.tracksH)

/-- Word-fitting bounds needed for Branch 1 (append to existing bucket). -/
theorem phase2_fits_append {w : ℕ} (inst : Alg1Instance)
    (hfit : Fits w (MemLayout.ofInstance inst).wordBound)
    {v i₀ b₀ lastV : ℕ} (hv : v < inst.n) (hi : i₀ < inst.p) (hb : b₀ < inst.n)
    (hl : lastV < inst.n) :
    Fits w v ∧ Fits w (v + 1) ∧
    Fits w ((MemLayout.ofInstance inst).vxBase + v) ∧
    Fits w ((MemLayout.ofInstance inst).vNextBase + v) ∧
    Fits w ((MemLayout.ofInstance inst).lastABase + i₀) ∧
    Fits w ((MemLayout.ofInstance inst).aTailBase + i₀) ∧
    Fits w b₀ ∧ Fits w ((MemLayout.ofInstance inst).bTailBase + b₀) ∧
    Fits w lastV ∧ Fits w ((MemLayout.ofInstance inst).vNextBase + lastV) ∧
    Fits w ((MemLayout.ofInstance inst).cNextBase + v) := by
  obtain ⟨_, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, _, _,
    _⟩ := phase2_block_bounds inst
  exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
    hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
    hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
    hfit.of_le (by omega), hfit.of_le (by omega)⟩

/-- Word-fitting bounds needed for Branches 2a and 2b (allocate new bucket). -/
theorem phase2_fits_new {w : ℕ} (inst : Alg1Instance)
    (hfit : Fits w (MemLayout.ofInstance inst).wordBound)
    {v i₀ bNew lastB : ℕ} (hv : v < inst.n) (hi : i₀ < inst.p) (hb : bNew < inst.n)
    (hl : lastB < inst.n) :
    Fits w v ∧ Fits w (v + 1) ∧
    Fits w ((MemLayout.ofInstance inst).vxBase + v) ∧
    Fits w ((MemLayout.ofInstance inst).vNextBase + v) ∧
    Fits w ((MemLayout.ofInstance inst).lastABase + i₀) ∧
    Fits w (bNew + 1) ∧ Fits w ((MemLayout.ofInstance inst).bTrackBase + bNew) ∧
    Fits w ((MemLayout.ofInstance inst).bHeadBase + bNew) ∧
    Fits w ((MemLayout.ofInstance inst).bTailBase + bNew) ∧
    Fits w ((MemLayout.ofInstance inst).bNextBase + bNew) ∧
    Fits w ((MemLayout.ofInstance inst).aHeadBase + i₀) ∧
    Fits w ((MemLayout.ofInstance inst).aTailBase + i₀) ∧
    Fits w lastB ∧ Fits w ((MemLayout.ofInstance inst).bNextBase + lastB) ∧
    Fits w ((MemLayout.ofInstance inst).cNextBase + v) := by
  obtain ⟨_, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, _, _,
    _⟩ := phase2_block_bounds inst
  exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
    hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
    hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
    hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
    hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega)⟩

/-- Block-index classifier partitioning Phase 2 memory regions into 10 disjoint intervals. -/
private def phase2BlkId (L : MemLayout) (addr : ℕ) : ℕ :=
  if addr < L.aHeadBase then 0
  else if addr < L.aTailBase then 1
  else if addr < L.lastABase then 2
  else if addr < L.cNextBase then 3
  else if addr < L.vNextBase then 4
  else if addr < L.bTrackBase then 5
  else if addr < L.bHeadBase then 6
  else if addr < L.bTailBase then 7
  else if addr < L.bNextBase then 8
  else 9

private theorem ne_of_phase2BlkId {L : MemLayout} {x y : ℕ}
    (h : phase2BlkId L x ≠ phase2BlkId L y) : x ≠ y :=
  fun heq ↦ h (congrArg (phase2BlkId L) heq)

private theorem phase2BlkId_lt_aHead {inst : Alg1Instance} {addr : ℕ}
    (h : addr < (MemLayout.ofInstance inst).aHeadBase) :
    phase2BlkId (MemLayout.ofInstance inst) addr = 0 := by
  simp [phase2BlkId, h]

private theorem phase2BlkId_aHead {inst : Alg1Instance} {i : ℕ} (hi : i < inst.p) :
    phase2BlkId (MemLayout.ofInstance inst) ((MemLayout.ofInstance inst).aHeadBase + i) = 1 := by
  obtain ⟨_, _, _, _, _, _, _, h8, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    phase2_block_bounds inst
  unfold phase2BlkId; split_ifs <;> omega

private theorem phase2BlkId_aTail {inst : Alg1Instance} {i : ℕ} (hi : i < inst.p) :
    phase2BlkId (MemLayout.ofInstance inst) ((MemLayout.ofInstance inst).aTailBase + i) = 2 := by
  obtain ⟨_, _, _, _, _, _, _, h8, h9, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    phase2_block_bounds inst
  unfold phase2BlkId; split_ifs <;> omega

private theorem phase2BlkId_lastA {inst : Alg1Instance} {i : ℕ} (hi : i < inst.p) :
    phase2BlkId (MemLayout.ofInstance inst) ((MemLayout.ofInstance inst).lastABase + i) = 3 := by
  obtain ⟨_, _, _, _, _, _, _, h8, h9, h10, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    phase2_block_bounds inst
  unfold phase2BlkId; split_ifs <;> omega

private theorem phase2BlkId_cNext {inst : Alg1Instance} {addr : ℕ}
    (h1 : (MemLayout.ofInstance inst).cNextBase ≤ addr)
    (h2 : addr < (MemLayout.ofInstance inst).vNextBase) :
    phase2BlkId (MemLayout.ofInstance inst) addr = 4 := by
  obtain ⟨_, _, _, _, _, _, _, h8, h9, h10, h11, _, _, _, _, _, _, _, _, _, _⟩ :=
    phase2_block_bounds inst
  unfold phase2BlkId; split_ifs <;> omega

private theorem phase2BlkId_vNext {inst : Alg1Instance} {u : ℕ} (hu : u < inst.n) :
    phase2BlkId (MemLayout.ofInstance inst) ((MemLayout.ofInstance inst).vNextBase + u) = 5 := by
  obtain ⟨_, _, _, _, _, _, _, h8, h9, h10, h11, h12, _, _, _, _, _, _, _, _, _⟩ :=
    phase2_block_bounds inst
  unfold phase2BlkId; split_ifs <;> omega

private theorem phase2BlkId_bTrack {inst : Alg1Instance} {b : ℕ} (hb : b < inst.n) :
    phase2BlkId (MemLayout.ofInstance inst) ((MemLayout.ofInstance inst).bTrackBase + b) = 6 := by
  obtain ⟨_, _, _, _, _, _, _, h8, h9, h10, h11, h12, h13, _, _, _, _, _, _, _, _⟩ :=
    phase2_block_bounds inst
  unfold phase2BlkId; split_ifs <;> omega

private theorem phase2BlkId_bHead {inst : Alg1Instance} {b : ℕ} (hb : b < inst.n) :
    phase2BlkId (MemLayout.ofInstance inst) ((MemLayout.ofInstance inst).bHeadBase + b) = 7 := by
  obtain ⟨_, _, _, _, _, _, _, h8, h9, h10, h11, h12, h13, h14, _, _, _, _, _, _, _⟩ :=
    phase2_block_bounds inst
  unfold phase2BlkId; split_ifs <;> omega

private theorem phase2BlkId_bTail {inst : Alg1Instance} {b : ℕ} (hb : b < inst.n) :
    phase2BlkId (MemLayout.ofInstance inst) ((MemLayout.ofInstance inst).bTailBase + b) = 8 := by
  obtain ⟨_, _, _, _, _, _, _, h8, h9, h10, h11, h12, h13, h14, h15, _, _, _, _, _, _⟩ :=
    phase2_block_bounds inst
  unfold phase2BlkId; split_ifs <;> omega

private theorem phase2BlkId_bNext {inst : Alg1Instance} {b : ℕ} :
    phase2BlkId (MemLayout.ofInstance inst) ((MemLayout.ofInstance inst).bNextBase + b) = 9 := by
  obtain ⟨_, _, _, _, _, _, _, h8, h9, h10, h11, h12, h13, h14, h15, _, _, _, _, _, _⟩ :=
    phase2_block_bounds inst
  unfold phase2BlkId; split_ifs <;> omega

private theorem upd8_of_ne {m : ℕ → ℕ}
    {x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ addr : ℕ}
    (h1 : addr ≠ x₁) (h2 : addr ≠ x₂) (h3 : addr ≠ x₃) (h4 : addr ≠ x₄)
    (h5 : addr ≠ x₅) (h6 : addr ≠ x₆) (h7 : addr ≠ x₇) (h8 : addr ≠ x₈) :
    Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update m
        x₈ y₈) x₇ y₇) x₆ y₆) x₅ y₅) x₄ y₄) x₃ y₃) x₂ y₂) x₁ y₁ addr = m addr := by
  rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
    Function.update_of_ne h4, Function.update_of_ne h5, Function.update_of_ne h6,
    Function.update_of_ne h7, Function.update_of_ne h8]

/-- Pure memory-update characterization for Branch 1 (`append`). -/
theorem phase2_mem_append (inst : Alg1Instance) (m : ℕ → ℕ)
    {v i₀ b₀ lastV : ℕ} (hv : v < inst.n) (hi : i₀ < inst.p) (hb : b₀ < inst.n)
    (hl : lastV < inst.n) (hlne : lastV ≠ v) :
    let L := MemLayout.ofInstance inst
    let m' := Function.update (Function.update
      (Function.update m (L.vNextBase + v) 0) (L.bTailBase + b₀) (v + 1))
      (L.vNextBase + lastV) (v + 1)
    (∀ addr, addr < L.vNextBase → m' addr = m addr) ∧
    (∀ b < inst.n, m' (L.bTrackBase + b) = m (L.bTrackBase + b) ∧
      m' (L.bHeadBase + b) = m (L.bHeadBase + b) ∧
      m' (L.bNextBase + b) = m (L.bNextBase + b)) ∧
    m' (L.bTailBase + b₀) = v + 1 ∧
    (∀ b < inst.n, b ≠ b₀ → m' (L.bTailBase + b) = m (L.bTailBase + b)) ∧
    m' (L.vNextBase + lastV) = v + 1 ∧
    m' (L.vNextBase + v) = 0 ∧
    (∀ u < inst.n, u ≠ lastV → u ≠ v → m' (L.vNextBase + u) = m (L.vNextBase + u)) ∧
    Function.update m (L.vNextBase + v) 0 (L.lastABase + i₀) = m (L.lastABase + i₀) ∧
    Function.update m (L.vNextBase + v) 0 (L.aTailBase + i₀) = m (L.aTailBase + i₀) ∧
    Function.update m (L.vNextBase + v) 0 (L.bTailBase + b₀) = m (L.bTailBase + b₀) := by
  have hL5 := phase2BlkId_vNext (inst := inst) hv
  have hL5l := phase2BlkId_vNext (inst := inst) hl
  have hL8 := phase2BlkId_bTail (inst := inst) hb
  have hL3 := phase2BlkId_lastA (inst := inst) hi
  have hL2 := phase2BlkId_aTail (inst := inst) hi
  have hlow : ∀ addr, addr < (MemLayout.ofInstance inst).vNextBase →
      Function.update (Function.update
        (Function.update m ((MemLayout.ofInstance inst).vNextBase + v) 0)
        ((MemLayout.ofInstance inst).bTailBase + b₀) (v + 1))
        ((MemLayout.ofInstance inst).vNextBase + lastV) (v + 1) addr = m addr := by
    intro addr hlt
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h12, h13, h14, _, _, _, _, _, _, _⟩ :=
      phase2_block_bounds inst
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  refine ⟨hlow, fun b hbl ↦ ?_, ?_, fun b hbl hne ↦ ?_, by simp, ?_,
    fun u hul h1u h2u ↦ ?_,
    Function.update_of_ne (ne_of_phase2BlkId (by rw [hL3, hL5]; decide)) _ _,
    Function.update_of_ne (ne_of_phase2BlkId (by rw [hL2, hL5]; decide)) _ _,
    Function.update_of_ne (ne_of_phase2BlkId (by rw [hL8, hL5]; decide)) _ _⟩
  · have h6 := phase2BlkId_bTrack (inst := inst) hbl
    have h7 := phase2BlkId_bHead (inst := inst) hbl
    have h9 := phase2BlkId_bNext (inst := inst) (b := b)
    refine ⟨?_, ?_, ?_⟩
    · rw [Function.update_of_ne (ne_of_phase2BlkId (by rw [h6, hL5l]; decide)),
        Function.update_of_ne (ne_of_phase2BlkId (by rw [h6, hL8]; decide)),
        Function.update_of_ne (ne_of_phase2BlkId (by rw [h6, hL5]; decide))]
    · rw [Function.update_of_ne (ne_of_phase2BlkId (by rw [h7, hL5l]; decide)),
        Function.update_of_ne (ne_of_phase2BlkId (by rw [h7, hL8]; decide)),
        Function.update_of_ne (ne_of_phase2BlkId (by rw [h7, hL5]; decide))]
    · rw [Function.update_of_ne (ne_of_phase2BlkId (by rw [h9, hL5l]; decide)),
        Function.update_of_ne (ne_of_phase2BlkId (by rw [h9, hL8]; decide)),
        Function.update_of_ne (ne_of_phase2BlkId (by rw [h9, hL5]; decide))]
  · rw [Function.update_of_ne (ne_of_phase2BlkId (by rw [hL8, hL5l]; decide)),
      Function.update_self]
  · have h8b := phase2BlkId_bTail (inst := inst) hbl
    rw [Function.update_of_ne (ne_of_phase2BlkId (by rw [h8b, hL5l]; decide)),
      Function.update_of_ne (fun h ↦ hne (Nat.add_left_cancel h)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h8b, hL5]; decide))]
  · rw [Function.update_of_ne (fun h ↦ hlne (Nat.add_left_cancel h).symm),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [hL5, hL8]; decide)),
      Function.update_self]
  · have h5u := phase2BlkId_vNext (inst := inst) hul
    rw [Function.update_of_ne (fun h ↦ h1u (Nat.add_left_cancel h)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h5u, hL8]; decide)),
      Function.update_of_ne (fun h ↦ h2u (Nat.add_left_cancel h))]

/-- Bundled block-ID classifications for the addresses touched when creating a new bucket. -/
private theorem phase2BlkIds_new (inst : Alg1Instance) {v i₀ bNew : ℕ}
    (hv : v < inst.n) (hi : i₀ < inst.p) (hb : bNew < inst.n) :
    let L := MemLayout.ofInstance inst
    phase2BlkId L (L.aHeadBase + i₀) = 1 ∧
    phase2BlkId L (L.aTailBase + i₀) = 2 ∧
    phase2BlkId L (L.lastABase + i₀) = 3 ∧
    phase2BlkId L (L.vNextBase + v) = 5 ∧
    phase2BlkId L (L.bTrackBase + bNew) = 6 ∧
    phase2BlkId L (L.bHeadBase + bNew) = 7 ∧
    phase2BlkId L (L.bTailBase + bNew) = 8 ∧
    phase2BlkId L (L.bNextBase + bNew) = 9 :=
  ⟨phase2BlkId_aHead hi, phase2BlkId_aTail hi, phase2BlkId_lastA hi, phase2BlkId_vNext hv,
    phase2BlkId_bTrack hb, phase2BlkId_bHead hb, phase2BlkId_bTail hb, phase2BlkId_bNext⟩

/-- Intermediate read invariance for Branches 2a & 2b (after writing bucket `bNew` fields). -/
theorem phase2_mid_reads_new (inst : Alg1Instance) (m : ℕ → ℕ)
    {a v i₀ bNew : ℕ} (hv : v < inst.n) (hi : i₀ < inst.p) (hb : bNew < inst.n) :
    let L := MemLayout.ofInstance inst
    let m₁ := Function.update m (L.vNextBase + v) 0
    let m₆ := Function.update (Function.update (Function.update (Function.update
      (Function.update m₁ (L.lastABase + i₀) (a + 1)) (L.bTrackBase + bNew) a)
      (L.bHeadBase + bNew) (v + 1)) (L.bTailBase + bNew) (v + 1)) (L.bNextBase + bNew) 0
    m₁ (L.lastABase + i₀) = m (L.lastABase + i₀) ∧
    m₆ (L.aHeadBase + i₀) = m (L.aHeadBase + i₀) ∧
    m₆ (L.aTailBase + i₀) = m (L.aTailBase + i₀) := by
  obtain ⟨h1, h2, h3, h5, h6, h7, h8, h9⟩ := phase2BlkIds_new inst hv hi hb
  refine ⟨Function.update_of_ne (ne_of_phase2BlkId (by rw [h3, h5]; decide)) _ _, ?_, ?_⟩
  · rw [Function.update_of_ne (ne_of_phase2BlkId (by rw [h1, h9]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h1, h8]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h1, h7]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h1, h6]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h1, h3]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h1, h5]; decide))]
  · rw [Function.update_of_ne (ne_of_phase2BlkId (by rw [h2, h9]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h2, h8]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h2, h7]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h2, h6]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h2, h3]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h2, h5]; decide))]

/-- Pure memory-update characterization for Branch 2a (`new_empty`). -/
theorem phase2_mem_new_empty (inst : Alg1Instance) (m : ℕ → ℕ)
    {a v i₀ bNew : ℕ} (hv : v < inst.n) (hi : i₀ < inst.p) (hb : bNew < inst.n) :
    let L := MemLayout.ofInstance inst
    let m' := Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update m (L.vNextBase + v) 0)
        (L.lastABase + i₀) (a + 1)) (L.bTrackBase + bNew) a)
      (L.bHeadBase + bNew) (v + 1)) (L.bTailBase + bNew) (v + 1))
      (L.bNextBase + bNew) 0) (L.aHeadBase + i₀) (bNew + 1)) (L.aTailBase + i₀) (bNew + 1)
    (∀ addr, addr < L.aHeadBase ∨ (L.cNextBase ≤ addr ∧ addr < L.vNextBase) → m' addr = m addr) ∧
    (m' (L.aTailBase + i₀) = bNew + 1 ∧ m' (L.aHeadBase + i₀) = bNew + 1 ∧
      m' (L.bNextBase + bNew) = 0 ∧ m' (L.bTailBase + bNew) = v + 1 ∧
      m' (L.bHeadBase + bNew) = v + 1 ∧ m' (L.bTrackBase + bNew) = a ∧
      m' (L.lastABase + i₀) = a + 1 ∧ m' (L.vNextBase + v) = 0) ∧
    (∀ b < inst.n, b ≠ bNew →
      m' (L.bTrackBase + b) = m (L.bTrackBase + b) ∧
      m' (L.bHeadBase + b) = m (L.bHeadBase + b) ∧
      m' (L.bTailBase + b) = m (L.bTailBase + b) ∧
      m' (L.bNextBase + b) = m (L.bNextBase + b)) ∧
    (∀ u < inst.n, u ≠ v → m' (L.vNextBase + u) = m (L.vNextBase + u)) ∧
    (∀ i < inst.p, i ≠ i₀ →
      m' (L.aHeadBase + i) = m (L.aHeadBase + i) ∧
      m' (L.aTailBase + i) = m (L.aTailBase + i) ∧
      m' (L.lastABase + i) = m (L.lastABase + i)) := by
  obtain ⟨h1, h2, h3, h5, h6, h7, h8, h9⟩ := phase2BlkIds_new inst hv hi hb
  refine ⟨fun addr hor ↦ ?_, ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun b hbl hne ↦ ?_, fun u hul hne ↦ ?_, fun i hil hne ↦ ?_⟩
  · have ha : phase2BlkId (MemLayout.ofInstance inst) addr = 0 ∨
        phase2BlkId (MemLayout.ofInstance inst) addr = 4 := by
      rcases hor with h | ⟨hlo, hhi⟩
      · exact Or.inl (phase2BlkId_lt_aHead h)
      · exact Or.inr (phase2BlkId_cNext hlo hhi)
    rcases ha with ha | ha <;>
      exact upd8_of_ne
        (ne_of_phase2BlkId (by rw [ha, h2]; decide))
        (ne_of_phase2BlkId (by rw [ha, h1]; decide))
        (ne_of_phase2BlkId (by rw [ha, h9]; decide))
        (ne_of_phase2BlkId (by rw [ha, h8]; decide))
        (ne_of_phase2BlkId (by rw [ha, h7]; decide))
        (ne_of_phase2BlkId (by rw [ha, h6]; decide))
        (ne_of_phase2BlkId (by rw [ha, h3]; decide))
        (ne_of_phase2BlkId (by rw [ha, h5]; decide))
  · rw [Function.update_of_ne (ne_of_phase2BlkId (by rw [h1, h2]; decide)), Function.update_self]
  · rw [Function.update_of_ne (ne_of_phase2BlkId (by rw [h9, h2]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h9, h1]; decide)), Function.update_self]
  · rw [Function.update_of_ne (ne_of_phase2BlkId (by rw [h8, h2]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h8, h1]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h8, h9]; decide)), Function.update_self]
  · rw [Function.update_of_ne (ne_of_phase2BlkId (by rw [h7, h2]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h7, h1]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h7, h9]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h7, h8]; decide)), Function.update_self]
  · rw [Function.update_of_ne (ne_of_phase2BlkId (by rw [h6, h2]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h6, h1]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h6, h9]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h6, h8]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h6, h7]; decide)), Function.update_self]
  · rw [Function.update_of_ne (ne_of_phase2BlkId (by rw [h3, h2]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h3, h1]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h3, h9]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h3, h8]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h3, h7]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h3, h6]; decide)), Function.update_self]
  · rw [Function.update_of_ne (ne_of_phase2BlkId (by rw [h5, h2]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h5, h1]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h5, h9]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h5, h8]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h5, h7]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h5, h6]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h5, h3]; decide)), Function.update_self]
  · have hb6 := phase2BlkId_bTrack (inst := inst) hbl
    have hb7 := phase2BlkId_bHead (inst := inst) hbl
    have hb8 := phase2BlkId_bTail (inst := inst) hbl
    have hb9 := phase2BlkId_bNext (inst := inst) (b := b)
    exact ⟨upd8_of_ne (ne_of_phase2BlkId (by rw [hb6, h2]; decide))
        (ne_of_phase2BlkId (by rw [hb6, h1]; decide))
        (ne_of_phase2BlkId (by rw [hb6, h9]; decide))
        (ne_of_phase2BlkId (by rw [hb6, h8]; decide))
        (ne_of_phase2BlkId (by rw [hb6, h7]; decide))
        (fun h ↦ hne (Nat.add_left_cancel h))
        (ne_of_phase2BlkId (by rw [hb6, h3]; decide))
        (ne_of_phase2BlkId (by rw [hb6, h5]; decide)),
      upd8_of_ne (ne_of_phase2BlkId (by rw [hb7, h2]; decide))
        (ne_of_phase2BlkId (by rw [hb7, h1]; decide))
        (ne_of_phase2BlkId (by rw [hb7, h9]; decide))
        (ne_of_phase2BlkId (by rw [hb7, h8]; decide))
        (fun h ↦ hne (Nat.add_left_cancel h))
        (ne_of_phase2BlkId (by rw [hb7, h6]; decide))
        (ne_of_phase2BlkId (by rw [hb7, h3]; decide))
        (ne_of_phase2BlkId (by rw [hb7, h5]; decide)),
      upd8_of_ne (ne_of_phase2BlkId (by rw [hb8, h2]; decide))
        (ne_of_phase2BlkId (by rw [hb8, h1]; decide))
        (ne_of_phase2BlkId (by rw [hb8, h9]; decide))
        (fun h ↦ hne (Nat.add_left_cancel h))
        (ne_of_phase2BlkId (by rw [hb8, h7]; decide))
        (ne_of_phase2BlkId (by rw [hb8, h6]; decide))
        (ne_of_phase2BlkId (by rw [hb8, h3]; decide))
        (ne_of_phase2BlkId (by rw [hb8, h5]; decide)),
      upd8_of_ne (ne_of_phase2BlkId (by rw [hb9, h2]; decide))
        (ne_of_phase2BlkId (by rw [hb9, h1]; decide))
        (fun h ↦ hne (Nat.add_left_cancel h))
        (ne_of_phase2BlkId (by rw [hb9, h8]; decide))
        (ne_of_phase2BlkId (by rw [hb9, h7]; decide))
        (ne_of_phase2BlkId (by rw [hb9, h6]; decide))
        (ne_of_phase2BlkId (by rw [hb9, h3]; decide))
        (ne_of_phase2BlkId (by rw [hb9, h5]; decide))⟩
  · have hu5 := phase2BlkId_vNext (inst := inst) hul
    exact upd8_of_ne (ne_of_phase2BlkId (by rw [hu5, h2]; decide))
      (ne_of_phase2BlkId (by rw [hu5, h1]; decide))
      (ne_of_phase2BlkId (by rw [hu5, h9]; decide))
      (ne_of_phase2BlkId (by rw [hu5, h8]; decide))
      (ne_of_phase2BlkId (by rw [hu5, h7]; decide))
      (ne_of_phase2BlkId (by rw [hu5, h6]; decide))
      (ne_of_phase2BlkId (by rw [hu5, h3]; decide))
      (fun h ↦ hne (Nat.add_left_cancel h))
  · have hi1 := phase2BlkId_aHead (inst := inst) hil
    have hi2 := phase2BlkId_aTail (inst := inst) hil
    have hi3 := phase2BlkId_lastA (inst := inst) hil
    exact ⟨upd8_of_ne (ne_of_phase2BlkId (by rw [hi1, h2]; decide))
        (fun h ↦ hne (Nat.add_left_cancel h))
        (ne_of_phase2BlkId (by rw [hi1, h9]; decide))
        (ne_of_phase2BlkId (by rw [hi1, h8]; decide))
        (ne_of_phase2BlkId (by rw [hi1, h7]; decide))
        (ne_of_phase2BlkId (by rw [hi1, h6]; decide))
        (ne_of_phase2BlkId (by rw [hi1, h3]; decide))
        (ne_of_phase2BlkId (by rw [hi1, h5]; decide)),
      upd8_of_ne (fun h ↦ hne (Nat.add_left_cancel h))
        (ne_of_phase2BlkId (by rw [hi2, h1]; decide))
        (ne_of_phase2BlkId (by rw [hi2, h9]; decide))
        (ne_of_phase2BlkId (by rw [hi2, h8]; decide))
        (ne_of_phase2BlkId (by rw [hi2, h7]; decide))
        (ne_of_phase2BlkId (by rw [hi2, h6]; decide))
        (ne_of_phase2BlkId (by rw [hi2, h3]; decide))
        (ne_of_phase2BlkId (by rw [hi2, h5]; decide)),
      upd8_of_ne (ne_of_phase2BlkId (by rw [hi3, h2]; decide))
        (ne_of_phase2BlkId (by rw [hi3, h1]; decide))
        (ne_of_phase2BlkId (by rw [hi3, h9]; decide))
        (ne_of_phase2BlkId (by rw [hi3, h8]; decide))
        (ne_of_phase2BlkId (by rw [hi3, h7]; decide))
        (ne_of_phase2BlkId (by rw [hi3, h6]; decide))
        (fun h ↦ hne (Nat.add_left_cancel h))
        (ne_of_phase2BlkId (by rw [hi3, h5]; decide))⟩

/-- Pure memory-update characterization for Branch 2b (`new_nonempty`). -/
theorem phase2_mem_new_nonempty (inst : Alg1Instance) (m : ℕ → ℕ)
    {a v i₀ bNew lastB : ℕ} (hv : v < inst.n) (hi : i₀ < inst.p) (hb : bNew < inst.n)
    (hl : lastB < bNew) :
    let L := MemLayout.ofInstance inst
    let m' := Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update m (L.vNextBase + v) 0)
        (L.lastABase + i₀) (a + 1)) (L.bTrackBase + bNew) a)
      (L.bHeadBase + bNew) (v + 1)) (L.bTailBase + bNew) (v + 1))
      (L.bNextBase + bNew) 0) (L.aTailBase + i₀) (bNew + 1)) (L.bNextBase + lastB) (bNew + 1)
    (∀ addr, addr < L.aHeadBase ∨ (L.cNextBase ≤ addr ∧ addr < L.vNextBase) → m' addr = m addr) ∧
    (m' (L.bNextBase + lastB) = bNew + 1 ∧ m' (L.aTailBase + i₀) = bNew + 1 ∧
      m' (L.bNextBase + bNew) = 0 ∧ m' (L.bTailBase + bNew) = v + 1 ∧
      m' (L.bHeadBase + bNew) = v + 1 ∧ m' (L.bTrackBase + bNew) = a ∧
      m' (L.lastABase + i₀) = a + 1 ∧ m' (L.vNextBase + v) = 0) ∧
    (∀ b < inst.n, b ≠ bNew →
      m' (L.bTrackBase + b) = m (L.bTrackBase + b) ∧
      m' (L.bHeadBase + b) = m (L.bHeadBase + b) ∧
      m' (L.bTailBase + b) = m (L.bTailBase + b)) ∧
    (∀ b < inst.n, b ≠ bNew → b ≠ lastB → m' (L.bNextBase + b) = m (L.bNextBase + b)) ∧
    (∀ u < inst.n, u ≠ v → m' (L.vNextBase + u) = m (L.vNextBase + u)) ∧
    (∀ i < inst.p, m' (L.aHeadBase + i) = m (L.aHeadBase + i)) ∧
    (∀ i < inst.p, i ≠ i₀ →
      m' (L.aTailBase + i) = m (L.aTailBase + i) ∧
      m' (L.lastABase + i) = m (L.lastABase + i)) := by
  obtain ⟨_, h2, h3, h5, h6, h7, h8, h9⟩ := phase2BlkIds_new inst hv hi hb
  have h9l := phase2BlkId_bNext (inst := inst) (b := lastB)
  have hne_lb : bNew ≠ lastB := Nat.ne_of_gt hl
  refine ⟨fun addr hor ↦ ?_, ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun b hbl hne ↦ ?_, fun b hbl h1b h2b ↦ ?_, fun u hul hne ↦ ?_,
    fun i hil ↦ ?_, fun i hil hne ↦ ?_⟩
  · have ha : phase2BlkId (MemLayout.ofInstance inst) addr = 0 ∨
        phase2BlkId (MemLayout.ofInstance inst) addr = 4 := by
      rcases hor with h | ⟨hlo, hhi⟩
      · exact Or.inl (phase2BlkId_lt_aHead h)
      · exact Or.inr (phase2BlkId_cNext hlo hhi)
    rcases ha with ha | ha <;>
      exact upd8_of_ne
        (ne_of_phase2BlkId (by rw [ha, h9l]; decide))
        (ne_of_phase2BlkId (by rw [ha, h2]; decide))
        (ne_of_phase2BlkId (by rw [ha, h9]; decide))
        (ne_of_phase2BlkId (by rw [ha, h8]; decide))
        (ne_of_phase2BlkId (by rw [ha, h7]; decide))
        (ne_of_phase2BlkId (by rw [ha, h6]; decide))
        (ne_of_phase2BlkId (by rw [ha, h3]; decide))
        (ne_of_phase2BlkId (by rw [ha, h5]; decide))
  · rw [Function.update_of_ne (ne_of_phase2BlkId (by rw [h2, h9l]; decide)), Function.update_self]
  · rw [Function.update_of_ne (fun h ↦ hne_lb (Nat.add_left_cancel h)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h9, h2]; decide)), Function.update_self]
  · rw [Function.update_of_ne (ne_of_phase2BlkId (by rw [h8, h9l]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h8, h2]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h8, h9]; decide)), Function.update_self]
  · rw [Function.update_of_ne (ne_of_phase2BlkId (by rw [h7, h9l]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h7, h2]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h7, h9]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h7, h8]; decide)), Function.update_self]
  · rw [Function.update_of_ne (ne_of_phase2BlkId (by rw [h6, h9l]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h6, h2]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h6, h9]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h6, h8]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h6, h7]; decide)), Function.update_self]
  · rw [Function.update_of_ne (ne_of_phase2BlkId (by rw [h3, h9l]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h3, h2]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h3, h9]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h3, h8]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h3, h7]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h3, h6]; decide)), Function.update_self]
  · rw [Function.update_of_ne (ne_of_phase2BlkId (by rw [h5, h9l]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h5, h2]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h5, h9]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h5, h8]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h5, h7]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h5, h6]; decide)),
      Function.update_of_ne (ne_of_phase2BlkId (by rw [h5, h3]; decide)), Function.update_self]
  · have hb6 := phase2BlkId_bTrack (inst := inst) hbl
    have hb7 := phase2BlkId_bHead (inst := inst) hbl
    have hb8 := phase2BlkId_bTail (inst := inst) hbl
    exact ⟨upd8_of_ne (ne_of_phase2BlkId (by rw [hb6, h9l]; decide))
        (ne_of_phase2BlkId (by rw [hb6, h2]; decide))
        (ne_of_phase2BlkId (by rw [hb6, h9]; decide))
        (ne_of_phase2BlkId (by rw [hb6, h8]; decide))
        (ne_of_phase2BlkId (by rw [hb6, h7]; decide))
        (fun h ↦ hne (Nat.add_left_cancel h))
        (ne_of_phase2BlkId (by rw [hb6, h3]; decide))
        (ne_of_phase2BlkId (by rw [hb6, h5]; decide)),
      upd8_of_ne (ne_of_phase2BlkId (by rw [hb7, h9l]; decide))
        (ne_of_phase2BlkId (by rw [hb7, h2]; decide))
        (ne_of_phase2BlkId (by rw [hb7, h9]; decide))
        (ne_of_phase2BlkId (by rw [hb7, h8]; decide))
        (fun h ↦ hne (Nat.add_left_cancel h))
        (ne_of_phase2BlkId (by rw [hb7, h6]; decide))
        (ne_of_phase2BlkId (by rw [hb7, h3]; decide))
        (ne_of_phase2BlkId (by rw [hb7, h5]; decide)),
      upd8_of_ne (ne_of_phase2BlkId (by rw [hb8, h9l]; decide))
        (ne_of_phase2BlkId (by rw [hb8, h2]; decide))
        (ne_of_phase2BlkId (by rw [hb8, h9]; decide))
        (fun h ↦ hne (Nat.add_left_cancel h))
        (ne_of_phase2BlkId (by rw [hb8, h7]; decide))
        (ne_of_phase2BlkId (by rw [hb8, h6]; decide))
        (ne_of_phase2BlkId (by rw [hb8, h3]; decide))
        (ne_of_phase2BlkId (by rw [hb8, h5]; decide))⟩
  · have hb9 := phase2BlkId_bNext (inst := inst) (b := b)
    exact upd8_of_ne (fun h ↦ h2b (Nat.add_left_cancel h))
      (ne_of_phase2BlkId (by rw [hb9, h2]; decide))
      (fun h ↦ h1b (Nat.add_left_cancel h))
      (ne_of_phase2BlkId (by rw [hb9, h8]; decide))
      (ne_of_phase2BlkId (by rw [hb9, h7]; decide))
      (ne_of_phase2BlkId (by rw [hb9, h6]; decide))
      (ne_of_phase2BlkId (by rw [hb9, h3]; decide))
      (ne_of_phase2BlkId (by rw [hb9, h5]; decide))
  · have hu5 := phase2BlkId_vNext (inst := inst) hul
    exact upd8_of_ne (ne_of_phase2BlkId (by rw [hu5, h9l]; decide))
      (ne_of_phase2BlkId (by rw [hu5, h2]; decide))
      (ne_of_phase2BlkId (by rw [hu5, h9]; decide))
      (ne_of_phase2BlkId (by rw [hu5, h8]; decide))
      (ne_of_phase2BlkId (by rw [hu5, h7]; decide))
      (ne_of_phase2BlkId (by rw [hu5, h6]; decide))
      (ne_of_phase2BlkId (by rw [hu5, h3]; decide))
      (fun h ↦ hne (Nat.add_left_cancel h))
  · have hi1 := phase2BlkId_aHead (inst := inst) hil
    exact upd8_of_ne (ne_of_phase2BlkId (by rw [hi1, h9l]; decide))
      (ne_of_phase2BlkId (by rw [hi1, h2]; decide))
      (ne_of_phase2BlkId (by rw [hi1, h9]; decide))
      (ne_of_phase2BlkId (by rw [hi1, h8]; decide))
      (ne_of_phase2BlkId (by rw [hi1, h7]; decide))
      (ne_of_phase2BlkId (by rw [hi1, h6]; decide))
      (ne_of_phase2BlkId (by rw [hi1, h3]; decide))
      (ne_of_phase2BlkId (by rw [hi1, h5]; decide))
  · have hi2 := phase2BlkId_aTail (inst := inst) hil
    have hi3 := phase2BlkId_lastA (inst := inst) hil
    exact ⟨upd8_of_ne (ne_of_phase2BlkId (by rw [hi2, h9l]; decide))
        (fun h ↦ hne (Nat.add_left_cancel h))
        (ne_of_phase2BlkId (by rw [hi2, h9]; decide))
        (ne_of_phase2BlkId (by rw [hi2, h8]; decide))
        (ne_of_phase2BlkId (by rw [hi2, h7]; decide))
        (ne_of_phase2BlkId (by rw [hi2, h6]; decide))
        (ne_of_phase2BlkId (by rw [hi2, h3]; decide))
        (ne_of_phase2BlkId (by rw [hi2, h5]; decide)),
      upd8_of_ne (ne_of_phase2BlkId (by rw [hi3, h9l]; decide))
        (ne_of_phase2BlkId (by rw [hi3, h2]; decide))
        (ne_of_phase2BlkId (by rw [hi3, h9]; decide))
        (ne_of_phase2BlkId (by rw [hi3, h8]; decide))
        (ne_of_phase2BlkId (by rw [hi3, h7]; decide))
        (ne_of_phase2BlkId (by rw [hi3, h6]; decide))
        (fun h ↦ hne (Nat.add_left_cancel h))
        (ne_of_phase2BlkId (by rw [hi3, h5]; decide))⟩

end Phase2Invariant

end Papers.arxiv_2608_27096
