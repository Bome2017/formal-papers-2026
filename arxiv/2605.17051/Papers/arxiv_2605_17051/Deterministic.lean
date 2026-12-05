module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Dallot, Darya Melnyk, Maciej Pacut,
   Stefan Schmid, "Online Graph Embedding in Star Graphs", arXiv:2605.17051,
   https://arxiv.org/abs/2605.17051. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.Online.Behavioral
public import Papers.arxiv_2605_17051.OptStar
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Finset.Card

/-!
# Deterministic Online Graph Embedding in Star Graphs

This module formalizes Section 3 (`sec:det`) of
Julien Dallot, Darya Melnyk, Maciej Pacut, and Stefan Schmid,
*Online Graph Embedding in Star Graphs* (`arXiv:2605.17051`):

* Algorithm 1 (`alg:det_d_unit_leadertracking`): Deterministic PivotTracking.
* Definition 3 (`def:expensive_cheap`): cheap and expensive requests relative to `OPT*`.
* Definition 4 (`def:block_decomposition`): unique block decomposition
  `σ = Γ* (E+ Γ+)* E*`.
* Theorem 1 (`th:det-ub`): Deterministic PivotTracking is `3/2`-competitive.
* Theorem 2 (`lem:any_r_lb-det`): no deterministic online algorithm achieves a competitive ratio
  strictly below `3/2` on a star host graph with at least `3` hosts (even with an arbitrary finite
  additive constant).

## Main definitions

* `Papers.arxiv_2605_17051.deterministicPivotTracking`: Algorithm 1 as a
  `Cslib.DataStructure.Online.DetStrategy`.
* `Papers.arxiv_2605_17051.IsCheapFor`, `Papers.arxiv_2605_17051.IsExpensiveFor`:
  Definition 3 (`def:expensive_cheap`).
* `Papers.arxiv_2605_17051.Block`, `Papers.arxiv_2605_17051.BlockDecomposition`:
  Definition 4 (`def:block_decomposition`).

## Main results

* `Papers.arxiv_2605_17051.exists_blockDecomposition`,
  `Papers.arxiv_2605_17051.blockDecomposition_unique`: existence and uniqueness of the block
  decomposition.
* `Papers.arxiv_2605_17051.deterministicPivotTracking_cost_le`,
  `Papers.arxiv_2605_17051.deterministicPivotTracking_isCompetitive`: Theorem 1 (`th:det-ub`).
* `Papers.arxiv_2605_17051.deterministic_lower_bound`,
  `Papers.arxiv_2605_17051.deterministic_lower_bound_strict`: Theorem 2 (`lem:any_r_lb-det`).
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2605_17051

open Cslib.DataStructure.Online

/-! ### Definition 3 (`def:expensive_cheap`) and Definition 4 (`def:block_decomposition`) -/

section Blocks

/-- A request `reqs[i]` is cheap with respect to an `OPT*` trajectory `cs` when `OPT*` pays `1`
for it (Definition 3, `def:expensive_cheap`). -/
def IsCheapFor {X : Type} [DecidableEq X] (x₀ : X) (reqs : List (Request X)) (cs : List X)
    (hlen : cs.length = reqs.length) {i : ℕ} (hi : i < reqs.length) : Prop :=
  centerStepCost ((x₀ :: cs)[i]'(by rw [List.length_cons, hlen]; omega)) reqs[i]
    (cs[i]'(by omega)) = 1

/-- A request `reqs[i]` is expensive with respect to an `OPT*` trajectory `cs` when `OPT*` pays `2`
for it (Definition 3, `def:expensive_cheap`). -/
def IsExpensiveFor {X : Type} [DecidableEq X] (x₀ : X) (reqs : List (Request X)) (cs : List X)
    (hlen : cs.length = reqs.length) {i : ℕ} (hi : i < reqs.length) : Prop :=
  centerStepCost ((x₀ :: cs)[i]'(by rw [List.length_cons, hlen]; omega)) reqs[i]
    (cs[i]'(by omega)) = 2

/-- A single block `E+ Γ+` consisting of a nonempty sequence of expensive requests followed by a
nonempty sequence of cheap requests (Definition 4, `def:block_decomposition`). -/
@[ext]
structure Block (α : Type*) where
  /-- Nonempty expensive segment `E+`. -/
  expensive : List α
  /-- Nonempty cheap segment `Γ+`. -/
  cheap : List α
  /-- The expensive segment has at least one request. -/
  expensive_ne_nil : expensive ≠ []
  /-- The cheap segment has at least one request. -/
  cheap_ne_nil : cheap ≠ []

/-- A block decomposition `Γ* (E+ Γ+)* E*` of a finite sequence (Definition 4,
`def:block_decomposition`). -/
@[ext]
structure BlockDecomposition (α : Type*) where
  /-- Initial cheap prefix `Γ*`. -/
  prefixCheap : List α
  /-- Sequence of blocks `(E+ Γ+)*`. -/
  blocks : List (Block α)
  /-- Final expensive suffix `E*`. -/
  suffixExpensive : List α

namespace Block

/-- Flatten a block into tagged elements (`false` = expensive, `true` = cheap). -/
def toTagged {α : Type*} (B : Block α) : List (α × Bool) :=
  B.expensive.map (·, false) ++ B.cheap.map (·, true)

/-- Underlying untagged elements of a block. -/
def toList {α : Type*} (B : Block α) : List α :=
  B.expensive ++ B.cheap

theorem toTagged_eq_append {α : Type*} (B : Block α) :
    B.toTagged = B.expensive.map (·, false) ++ B.cheap.map (·, true) := by
  rfl

theorem toList_eq_append {α : Type*} (B : Block α) :
    B.toList = B.expensive ++ B.cheap := by
  rfl

theorem map_fst_toTagged {α : Type*} (B : Block α) : B.toTagged.map Prod.fst = B.toList := by
  simp [toTagged, toList, Function.comp_def]

end Block

namespace BlockDecomposition

/-- Flatten a block decomposition into tagged elements (`false` = expensive, `true` = cheap). -/
def toTagged {α : Type*} (d : BlockDecomposition α) : List (α × Bool) :=
  d.prefixCheap.map (·, true) ++ d.blocks.flatMap Block.toTagged ++
    d.suffixExpensive.map (·, false)

/-- Underlying untagged list of a block decomposition. -/
def toList {α : Type*} (d : BlockDecomposition α) : List α :=
  d.prefixCheap ++ d.blocks.flatMap Block.toList ++ d.suffixExpensive

theorem toTagged_eq_append {α : Type*} (d : BlockDecomposition α) :
    d.toTagged = d.prefixCheap.map (·, true) ++ d.blocks.flatMap Block.toTagged ++
      d.suffixExpensive.map (·, false) := by
  rfl

theorem toList_eq_append {α : Type*} (d : BlockDecomposition α) :
    d.toList = d.prefixCheap ++ d.blocks.flatMap Block.toList ++ d.suffixExpensive := by
  rfl

theorem map_fst_toTagged {α : Type*} (d : BlockDecomposition α) :
    d.toTagged.map Prod.fst = d.toList := by
  simp only [toTagged, toList, List.map_append, List.map_map, Function.comp_def, List.map_id',
    List.map_flatMap]
  congr 2
  congr 1
  funext B
  exact B.map_fst_toTagged

/-- Prepend a single tagged element to a block decomposition. -/
def consTagged {α : Type*} (a : α) : Bool → BlockDecomposition α → BlockDecomposition α
  | true, d => ⟨a :: d.prefixCheap, d.blocks, d.suffixExpensive⟩
  | false, d =>
    match d.prefixCheap with
    | c :: cs =>
      ⟨[], ⟨[a], c :: cs, List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩ :: d.blocks,
        d.suffixExpensive⟩
    | [] =>
      match d.blocks with
      | B :: Bs =>
        ⟨[], ⟨a :: B.expensive, B.cheap, List.cons_ne_nil _ _, B.cheap_ne_nil⟩ :: Bs,
          d.suffixExpensive⟩
      | [] => ⟨[], [], a :: d.suffixExpensive⟩

theorem toTagged_consTagged {α : Type*} (a : α) (b : Bool) (d : BlockDecomposition α) :
    (consTagged a b d).toTagged = (a, b) :: d.toTagged := by
  rcases d with ⟨pref, bl, suf⟩
  cases b with
  | true => simp [consTagged, toTagged]
  | false =>
    cases pref with
    | cons c cs =>
      simp [consTagged, toTagged, Block.toTagged, List.append_assoc]
    | nil =>
      cases bl with
      | nil => simp [consTagged, toTagged]
      | cons B Bs =>
        simp [consTagged, toTagged, Block.toTagged, List.append_assoc]

end BlockDecomposition

/-- Existence of the block decomposition `Γ* (E+ Γ+)* E*` for every tagged sequence
(Definition 4, `def:block_decomposition`). -/
theorem exists_blockDecomposition {α : Type*} (xs : List (α × Bool)) :
    ∃ d : BlockDecomposition α, d.toTagged = xs := by
  induction xs with
  | nil => exact ⟨⟨[], [], []⟩, by simp [BlockDecomposition.toTagged]⟩
  | cons p ps ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨BlockDecomposition.consTagged p.1 p.2 d, ?_⟩
    rw [BlockDecomposition.toTagged_consTagged, hd]

private theorem map_true_eq_append_of_head_false {α : Type*} {xs ys : List α}
    {zs ws : List (α × Bool)}
    (hz : ∀ p, zs.head? = some p → p.2 = false)
    (hw : ∀ p, ws.head? = some p → p.2 = false)
    (heq : xs.map (·, true) ++ zs = ys.map (·, true) ++ ws) :
    xs = ys ∧ zs = ws := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simpa using heq
    | cons y ys' =>
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append] at heq
      have := hz (y, true) (by rw [heq]; rfl)
      cases this
  | cons x xs' ih =>
    cases ys with
    | nil =>
      simp only [List.map_cons, List.cons_append, List.map_nil, List.nil_append] at heq
      have := hw (x, true) (by rw [← heq]; rfl)
      cases this
    | cons y ys' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Prod.mk.injEq,
        and_true] at heq
      obtain ⟨rfl, hrest⟩ := heq
      obtain ⟨rfl, rfl⟩ := ih hrest
      exact ⟨rfl, rfl⟩

private theorem map_false_eq_append_of_head_true {α : Type*} {xs ys : List α}
    {zs ws : List (α × Bool)}
    (hz : ∀ p, zs.head? = some p → p.2 = true)
    (hw : ∀ p, ws.head? = some p → p.2 = true)
    (heq : xs.map (·, false) ++ zs = ys.map (·, false) ++ ws) :
    xs = ys ∧ zs = ws := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simpa using heq
    | cons y ys' =>
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append] at heq
      have := hz (y, false) (by rw [heq]; rfl)
      cases this
  | cons x xs' ih =>
    cases ys with
    | nil =>
      simp only [List.map_cons, List.cons_append, List.map_nil, List.nil_append] at heq
      have := hw (x, false) (by rw [← heq]; rfl)
      cases this
    | cons y ys' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Prod.mk.injEq,
        and_true] at heq
      obtain ⟨rfl, hrest⟩ := heq
      obtain ⟨rfl, rfl⟩ := ih hrest
      exact ⟨rfl, rfl⟩

private theorem head_blocks_append_false {α : Type*} (bs : List (Block α)) (suf : List α)
    (p : α × Bool) (hp : (bs.flatMap Block.toTagged ++ suf.map (·, false)).head? = some p) :
    p.2 = false := by
  cases bs with
  | nil =>
    cases suf with
    | nil => simp at hp
    | cons s ss =>
      simp only [List.flatMap_nil, List.nil_append, List.map_cons, List.head?_cons,
        Option.some.injEq] at hp
      rw [← hp]
  | cons B Bs =>
    cases hE : B.expensive with
    | nil => exact (B.expensive_ne_nil hE).elim
    | cons e es =>
      simp only [List.flatMap_cons, Block.toTagged, hE, List.map_cons, List.cons_append,
        List.head?_cons, Option.some.injEq] at hp
      rw [← hp]

private theorem blocks_suffix_unique {α : Type*} (bs₁ bs₂ : List (Block α)) (s₁ s₂ : List α)
    (heq : bs₁.flatMap Block.toTagged ++ s₁.map (·, false) =
      bs₂.flatMap Block.toTagged ++ s₂.map (·, false)) :
    bs₁ = bs₂ ∧ s₁ = s₂ := by
  induction bs₁ generalizing bs₂ with
  | nil =>
    cases bs₂ with
    | nil =>
      simp only [List.flatMap_nil, List.nil_append] at heq
      have hfst := congrArg (List.map Prod.fst) heq
      simp only [List.map_map, Function.comp_def, List.map_id'] at hfst
      exact ⟨rfl, hfst⟩
    | cons B₂ Bs₂ =>
      exfalso
      cases hC : B₂.cheap with
      | nil => exact B₂.cheap_ne_nil hC
      | cons c cs =>
        have hmem : (c, true) ∈ (B₂ :: Bs₂).flatMap Block.toTagged ++ s₂.map (·, false) :=
          List.mem_append_left _ (List.mem_flatMap.mpr ⟨B₂, List.mem_cons_self, by
            simp [Block.toTagged, hC]⟩)
        rw [← heq] at hmem
        simp at hmem
  | cons B₁ Bs₁ ih =>
    cases bs₂ with
    | nil =>
      exfalso
      cases hC : B₁.cheap with
      | nil => exact B₁.cheap_ne_nil hC
      | cons c cs =>
        have hmem : (c, true) ∈ (B₁ :: Bs₁).flatMap Block.toTagged ++ s₁.map (·, false) :=
          List.mem_append_left _ (List.mem_flatMap.mpr ⟨B₁, List.mem_cons_self, by
            simp [Block.toTagged, hC]⟩)
        rw [heq] at hmem
        simp at hmem
    | cons B₂ Bs₂ =>
      simp only [List.flatMap_cons, Block.toTagged, List.append_assoc] at heq
      have hhead_true : ∀ (B : Block α) (rest : List (α × Bool)) (p : α × Bool),
          (B.cheap.map (·, true) ++ rest).head? = some p → p.2 = true := by
        intro B rest p hp
        cases hC : B.cheap with
        | nil => exact (B.cheap_ne_nil hC).elim
        | cons c cs =>
          simp only [hC, List.map_cons, List.cons_append, List.head?_cons,
            Option.some.injEq] at hp
          rw [← hp]
      obtain ⟨hE, heq2⟩ := map_false_eq_append_of_head_true
        (hhead_true B₁ _) (hhead_true B₂ _) heq
      obtain ⟨hC, heq3⟩ := map_true_eq_append_of_head_false
        (head_blocks_append_false Bs₁ s₁) (head_blocks_append_false Bs₂ s₂) heq2
      have hB : B₁ = B₂ := Block.ext hE hC
      obtain ⟨hBs, hs⟩ := ih Bs₂ heq3
      exact ⟨congrArg₂ List.cons hB hBs, hs⟩

/-- Uniqueness of the block decomposition `Γ* (E+ Γ+)* E*`
(Definition 4, `def:block_decomposition`). -/
theorem blockDecomposition_unique {α : Type*} {d₁ d₂ : BlockDecomposition α}
    (h : d₁.toTagged = d₂.toTagged) : d₁ = d₂ := by
  unfold BlockDecomposition.toTagged at h
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨hpref, hrest⟩ := map_true_eq_append_of_head_false
    (head_blocks_append_false d₁.blocks d₁.suffixExpensive)
    (head_blocks_append_false d₂.blocks d₂.suffixExpensive) h
  obtain ⟨hbl, hsuf⟩ := blocks_suffix_unique d₁.blocks d₂.blocks
    d₁.suffixExpensive d₂.suffixExpensive hrest
  exact BlockDecomposition.ext hpref hbl hsuf

end Blocks

/-! ### Algorithm 1 (`alg:det_d_unit_leadertracking`) and Theorem 1 (`th:det-ub`) -/

section DeterministicUpper

variable {X H : Type} [LinearOrder X] [DecidableEq H]

/-- Nonemptiness of `C ∩ req.toFinset` extracted from `isIntersection C req`. -/
theorem isIntersection_nonempty {X : Type*} [DecidableEq X] {C : Finset X}
    {req : Request X} (h : isIntersection C req) : (C ∩ req.toFinset).Nonempty := by
  obtain ⟨y, hyC, hyr⟩ := (isIntersection_iff_exists_mem C req).mp h
  exact ⟨y, Finset.mem_inter.mpr ⟨hyC, Request.mem_toFinset.mpr hyr⟩⟩

/-- Deterministic PivotTracking (Algorithm 1, `alg:det_d_unit_leadertracking`), breaking ties via
the fixed `LinearOrder X`. -/
noncomputable abbrev deterministicPivotTracking (r : H) :
    DetStrategy (starEmbeddingProblem (X := X) r) where
  Mem := (X ≃ H) × Finset X
  ValidMem m := m.1.symm r ∈ m.2
  project m := m.1
  init φ₀ := (φ₀, {φ₀.symm r})
  step m req :=
    if h : isIntersection m.2 req then
      let C' := m.2 ∩ req.toFinset
      if m.1.symm r ∈ C' then (m.1, C')
      else (moveToCenter r m.1 (C'.min' (isIntersection_nonempty h)), C')
    else
      (m.1, m.2 ∪ req.toFinset)
  valid_init _ := ⟨Finset.mem_singleton_self _, rfl⟩
  valid_step {m} req hm := by
    refine ⟨?_, trivial⟩
    by_cases h : isIntersection m.2 req
    · simp only [h, ↓reduceDIte]
      split_ifs with hmem
      · exact hmem
      · rw [moveToCenter_symm_center]
        exact Finset.min'_mem _ (isIntersection_nonempty h)
    · simp only [h, ↓reduceDIte]
      exact Finset.mem_union_left _ hm

/-- Candidate-set component after stepping `deterministicPivotTracking`. -/
theorem deterministicPivotTracking_step_cand (r : H) (m : (X ≃ H) × Finset X) (req : Request X) :
    ((deterministicPivotTracking r).step m req).2 = candStep m.2 req := by
  change (if h : isIntersection m.2 req then
      let C' := m.2 ∩ req.toFinset
      if m.1.symm r ∈ C' then (m.1, C')
      else (moveToCenter r m.1 (C'.min' (isIntersection_nonempty h)), C')
    else (m.1, m.2 ∪ req.toFinset)).2 = candStep m.2 req
  by_cases h : isIntersection m.2 req
  · rw [candStep_of_isIntersection h]
    simp only [h, ↓reduceDIte]
    split_ifs <;> rfl
  · rw [candStep_of_not_isIntersection h]
    simp only [h, ↓reduceDIte]

/-- Candidate-set component after running `deterministicPivotTracking` on a request list. -/
theorem deterministicPivotTracking_runMem_cand (r : H) (m : (X ≃ H) × Finset X)
    (reqs : List (Request X)) :
    ((deterministicPivotTracking r).runMem m reqs).2 = candSetFrom m.2 reqs := by
  induction reqs generalizing m with
  | nil =>
    rw [DetStrategy.runMem_nil (A := deterministicPivotTracking r), candSetFrom_nil]
  | cons req reqs ih =>
    rw [DetStrategy.runMem_cons (A := deterministicPivotTracking r), candSetFrom_cons,
      ih, deterministicPivotTracking_step_cand]

/-- Single-step cost of `deterministicPivotTracking` on an intersection step. -/
theorem deterministicPivotTracking_stepCost_inter (r : H) {m : (X ≃ H) × Finset X}
    {req : Request X} (h : isIntersection m.2 req) :
    (starEmbeddingProblem (X := X) r).stepCost m.1 req
        ((deterministicPivotTracking r).project ((deterministicPivotTracking r).step m req)) =
      if m.1.symm r ∈ m.2 ∩ req.toFinset then 1 else 2 := by
  have hproj : (deterministicPivotTracking r).project ((deterministicPivotTracking r).step m req) =
      if m.1.symm r ∈ m.2 ∩ req.toFinset then m.1
      else moveToCenter r m.1 ((m.2 ∩ req.toFinset).min' (isIntersection_nonempty h)) := by
    change (if h' : isIntersection m.2 req then
        let C' := m.2 ∩ req.toFinset
        if m.1.symm r ∈ C' then (m.1, C')
        else (moveToCenter r m.1 (C'.min' (isIntersection_nonempty h')), C')
      else (m.1, m.2 ∪ req.toFinset)).1 = _
    simp only [h, ↓reduceDIte]
    split_ifs <;> rfl
  rw [hproj]
  split_ifs with hmem
  · change starSwapDist r m.1 m.1 + serveCost r m.1 req = 1
    rw [starSwapDist_self, serveCost_eq_ite,
      ite_eq_left (Request.mem_toFinset.mp (Finset.mem_inter.mp hmem).2)]
  · change starSwapDist r m.1
        (moveToCenter r m.1 ((m.2 ∩ req.toFinset).min' (isIntersection_nonempty h))) +
      serveCost r
        (moveToCenter r m.1 ((m.2 ∩ req.toFinset).min' (isIntersection_nonempty h))) req = 2
    have hmin_mem : (m.2 ∩ req.toFinset).min' (isIntersection_nonempty h) ∈ m.2 ∩ req.toFinset :=
      Finset.min'_mem _ (isIntersection_nonempty h)
    have hne : m.1.symm r ≠ (m.2 ∩ req.toFinset).min' (isIntersection_nonempty h) :=
      fun heq ↦ hmem (heq ▸ hmin_mem)
    rw [starSwapDist_moveToCenter, ite_eq_right hne, serveCost_eq_ite, moveToCenter_symm_center,
      ite_eq_left (Request.mem_toFinset.mp (Finset.mem_inter.mp hmin_mem).2)]

/-- Single-step cost of `deterministicPivotTracking` on a union step. -/
theorem deterministicPivotTracking_stepCost_union (r : H) {m : (X ≃ H) × Finset X}
    (hm : m.1.symm r ∈ m.2) {req : Request X} (h : ¬ isIntersection m.2 req) :
    (starEmbeddingProblem (X := X) r).stepCost m.1 req
        ((deterministicPivotTracking r).project ((deterministicPivotTracking r).step m req)) =
      2 := by
  have hproj : (deterministicPivotTracking r).project ((deterministicPivotTracking r).step m req) =
      m.1 := by
    change (if h' : isIntersection m.2 req then
        let C' := m.2 ∩ req.toFinset
        if m.1.symm r ∈ C' then (m.1, C')
        else (moveToCenter r m.1 (C'.min' (isIntersection_nonempty h')), C')
      else (m.1, m.2 ∪ req.toFinset)).1 = m.1
    simp only [h, ↓reduceDIte]
  rw [hproj]
  change starSwapDist r m.1 m.1 + serveCost r m.1 req = 2
  have hnotmem : m.1.symm r ∉ req := by
    intro hmem
    exact h ((isIntersection_iff_exists_mem m.2 req).mpr ⟨m.1.symm r, hm, hmem⟩)
  rw [starSwapDist_self, serveCost_eq_ite, ite_eq_right hnotmem]

/-- Composition of `DetStrategy.runMem` across concatenated request lists. -/
private theorem detStrategy_runMem_append {P : Problem} (A : DetStrategy P) (m : A.Mem)
    (reqs₁ reqs₂ : List P.Req) :
    A.runMem m (reqs₁ ++ reqs₂) = A.runMem (A.runMem m reqs₁) reqs₂ := by
  induction reqs₁ generalizing m with
  | nil => rfl
  | cons req reqs ih => exact ih (A.step m req)

/-- Additivity of `DetStrategy.costFrom` across concatenated request lists. -/
private theorem detStrategy_costFrom_append {P : Problem} (A : DetStrategy P) (m : A.Mem)
    (reqs₁ reqs₂ : List P.Req) :
    A.costFrom m (reqs₁ ++ reqs₂) = A.costFrom m reqs₁ + A.costFrom (A.runMem m reqs₁) reqs₂ := by
  induction reqs₁ generalizing m with
  | nil => simp
  | cons req reqs ih =>
    simp only [List.cons_append, DetStrategy.costFrom_cons, DetStrategy.runMem_cons, ih,
      Nat.add_assoc]

/-- Tag each request in `reqs` with `true` (intersection / cheap) or `false` (union / expensive)
starting from candidate set `C`. -/
def tagRequests {X : Type*} [DecidableEq X] (C : Finset X) :
    List (Request X) → List (Request X × Bool)
  | [] => []
  | req :: reqs => (req, decide (isIntersection C req)) :: tagRequests (candStep C req) reqs

@[simp]
theorem tagRequests_nil {X : Type*} [DecidableEq X] (C : Finset X) :
    tagRequests C [] = [] := by
  rfl

@[simp]
theorem tagRequests_cons {X : Type*} [DecidableEq X] (C : Finset X) (req : Request X)
    (reqs : List (Request X)) :
    tagRequests C (req :: reqs) =
      (req, decide (isIntersection C req)) :: tagRequests (candStep C req) reqs := by
  rfl

theorem tagRequests_append {X : Type*} [DecidableEq X] (C : Finset X)
    (reqs₁ reqs₂ : List (Request X)) :
    tagRequests C (reqs₁ ++ reqs₂) =
      tagRequests C reqs₁ ++ tagRequests (candSetFrom C reqs₁) reqs₂ := by
  induction reqs₁ generalizing C with
  | nil => simp
  | cons r rs ih => simp [ih]

theorem length_tagRequests {X : Type*} [DecidableEq X] (C : Finset X) (reqs : List (Request X)) :
    (tagRequests C reqs).length = reqs.length := by
  induction reqs generalizing C with
  | nil => rfl
  | cons r rs ih => simp [ih]

theorem map_fst_tagRequests {X : Type*} [DecidableEq X] (C : Finset X) (reqs : List (Request X)) :
    (tagRequests C reqs).map Prod.fst = reqs := by
  induction reqs generalizing C with
  | nil => rfl
  | cons r rs ih => simp [ih]

/-- Candidate-set-based `OPT*` cost sum: `1` per intersection step, `2` per union step. -/
def optCostFrom {X : Type*} [DecidableEq X] (C : Finset X) : List (Request X) → ℕ
  | [] => 0
  | req :: reqs =>
    (if isIntersection C req then 1 else 2) + optCostFrom (candStep C req) reqs

@[simp]
theorem optCostFrom_nil {X : Type*} [DecidableEq X] (C : Finset X) :
    optCostFrom C [] = 0 := by
  rfl

@[simp]
theorem optCostFrom_cons {X : Type*} [DecidableEq X] (C : Finset X) (req : Request X)
    (reqs : List (Request X)) :
    optCostFrom C (req :: reqs) =
      (if isIntersection C req then 1 else 2) + optCostFrom (candStep C req) reqs := by
  rfl

theorem optCostFrom_append {X : Type*} [DecidableEq X] (C : Finset X)
    (reqs₁ reqs₂ : List (Request X)) :
    optCostFrom C (reqs₁ ++ reqs₂) =
      optCostFrom C reqs₁ + optCostFrom (candSetFrom C reqs₁) reqs₂ := by
  induction reqs₁ generalizing C with
  | nil => simp
  | cons r rs ih => simp [ih, Nat.add_assoc]

/-- By Lemma 2 (`tracking_lemma`), `optCostFrom {x₀} reqs` equals the cost of `OPT*` on `reqs`. -/
theorem optCostFrom_eq_optStar {X : Type} [DecidableEq X] {x₀ : X} {reqs : List (Request X)}
    {cs : List X} (hopt : IsOptStar x₀ reqs cs) :
    optCostFrom {x₀} reqs = centerScheduleCost x₀ reqs cs := by
  have hcand_eq : ∀ k ≤ reqs.length, candSetFrom {x₀} (reqs.take k) = candBefore x₀ reqs k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
        candSetFrom_append, candSetFrom_cons, candSetFrom_nil, ih (by omega),
        candBefore_succ x₀ reqs (by omega)]
  have hsum : ∀ k (hk : k ≤ reqs.length),
      optCostFrom {x₀} (reqs.take k) =
        ∑ i : Fin k,
          centerStepCost ((x₀ :: cs)[i.1]'(by rw [List.length_cons, hopt.length_eq]; omega))
            (reqs[i.1]'(by omega)) (cs[i.1]'(by rw [hopt.length_eq]; omega)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
        optCostFrom_append, optCostFrom_cons, optCostFrom_nil, Nat.add_zero, ih (by omega),
        Fin.sum_univ_castSucc, hcand_eq k (by omega)]
      congr 1
      have htrk := tracking_lemma hopt (by omega : k < reqs.length)
      simp only [Fin.val_last]
      by_cases hint : isIntersection (candBefore x₀ reqs k) reqs[k]
      · rw [ite_eq_left hint]
        exact (htrk.1.mp hint).symm
      · rw [ite_eq_right hint]
        exact (htrk.2.mp hint).symm
  have hfull := hsum reqs.length le_rfl
  rw [List.take_length] at hfull
  rw [hfull, centerScheduleCost_eq_sum x₀ reqs cs hopt.length_eq]

private theorem det_cost_all_union (r : H) (m : (X ≃ H) × Finset X)
    (hm : (deterministicPivotTracking r).ValidMem m) (rs : List (Request X))
    (hE : tagRequests m.2 rs = rs.map (·, false)) :
    (deterministicPivotTracking r).costFrom m rs = 2 * rs.length ∧
      optCostFrom m.2 rs = 2 * rs.length := by
  induction rs generalizing m with
  | nil =>
    rw [DetStrategy.costFrom_nil (A := deterministicPivotTracking r)]
    simp
  | cons req rs ih =>
    simp only [tagRequests_cons, List.map_cons, List.cons.injEq, Prod.mk.injEq, true_and] at hE
    have hnot : ¬ isIntersection m.2 req := by simpa using hE.1
    have hstep := deterministicPivotTracking_stepCost_union r hm hnot
    have hm' :
        (deterministicPivotTracking r).ValidMem ((deterministicPivotTracking r).step m req) :=
      ((deterministicPivotTracking r).valid_step req hm).1
    have hcand' : ((deterministicPivotTracking r).step m req).2 = candStep m.2 req :=
      deterministicPivotTracking_step_cand r m req
    obtain ⟨hc, ho⟩ :=
      ih ((deterministicPivotTracking r).step m req) hm' (by rw [hcand']; exact hE.2)
    rw [hcand'] at ho
    rw [DetStrategy.costFrom_cons (A := deterministicPivotTracking r), optCostFrom_cons, hstep,
      ite_eq_right hnot, hc, ho]
    simp only [List.length_cons]
    omega

private theorem det_cost_all_inter (r : H) (m : (X ≃ H) × Finset X)
    (hm : (deterministicPivotTracking r).ValidMem m) (rs : List (Request X))
    (hG : tagRequests m.2 rs = rs.map (·, true)) :
    (deterministicPivotTracking r).costFrom m rs ≤ rs.length + (m.2.card - 1) ∧
      optCostFrom m.2 rs = rs.length := by
  induction rs generalizing m with
  | nil =>
    rw [DetStrategy.costFrom_nil (A := deterministicPivotTracking r)]
    simp
  | cons req rs ih =>
    simp only [tagRequests_cons, List.map_cons, List.cons.injEq, Prod.mk.injEq, true_and] at hG
    have hint : isIntersection m.2 req := by simpa using hG.1
    have hstep := deterministicPivotTracking_stepCost_inter r hint
    have hm' :
        (deterministicPivotTracking r).ValidMem ((deterministicPivotTracking r).step m req) :=
      ((deterministicPivotTracking r).valid_step req hm).1
    have hcand' : ((deterministicPivotTracking r).step m req).2 = candStep m.2 req :=
      deterministicPivotTracking_step_cand r m req
    obtain ⟨hc, ho⟩ :=
      ih ((deterministicPivotTracking r).step m req) hm' (by rw [hcand']; exact hG.2)
    rw [hcand'] at hc ho
    have hcost_cons : (deterministicPivotTracking r).costFrom m (req :: rs) =
        (if m.1.symm r ∈ m.2 ∩ req.toFinset then 1 else 2) +
          (deterministicPivotTracking r).costFrom
            ((deterministicPivotTracking r).step m req) rs := by
      rw [DetStrategy.costFrom_cons (A := deterministicPivotTracking r)]
      exact congrArg (· + _) hstep
    rw [optCostFrom_cons, ite_eq_left hint, ho]
    refine ⟨?_, by simp [List.length_cons]; omega⟩
    rw [hcost_cons]
    have hsub : candStep m.2 req ⊆ m.2 := by
      rw [candStep_of_isIntersection hint]
      exact Finset.inter_subset_left
    have hcard_le : (candStep m.2 req).card ≤ m.2.card := Finset.card_le_card hsub
    have hcard_pos : 1 ≤ (candStep m.2 req).card :=
      Finset.card_pos.mpr (candStep_nonempty ⟨m.1.symm r, hm⟩ req)
    by_cases hmem : m.1.symm r ∈ m.2 ∩ req.toFinset
    · have h1 : (if m.1.symm r ∈ m.2 ∩ req.toFinset then 1 else 2) = 1 := ite_eq_left hmem
      rw [h1]
      calc 1 + (deterministicPivotTracking r).costFrom
              ((deterministicPivotTracking r).step m req) rs
          ≤ 1 + (rs.length + ((candStep m.2 req).card - 1)) := Nat.add_le_add_left hc 1
        _ ≤ (req :: rs).length + (m.2.card - 1) := by simp only [List.length_cons]; omega
    · have h2 : (if m.1.symm r ∈ m.2 ∩ req.toFinset then 1 else 2) = 2 := ite_eq_right hmem
      rw [h2]
      have hssub : candStep m.2 req ⊂ m.2 := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hsub, fun heq ↦ hmem ?_⟩
        rw [← candStep_of_isIntersection hint, heq]
        exact hm
      have hcard_lt : (candStep m.2 req).card < m.2.card := Finset.card_lt_card hssub
      calc 2 + (deterministicPivotTracking r).costFrom
              ((deterministicPivotTracking r).step m req) rs
          ≤ 2 + (rs.length + ((candStep m.2 req).card - 1)) := Nat.add_le_add_left hc 2
        _ ≤ (req :: rs).length + (m.2.card - 1) := by simp only [List.length_cons]; omega

private theorem det_cost_block (r : H) (m : (X ≃ H) × Finset X)
    (hm : (deterministicPivotTracking r).ValidMem m) (B : Block (Request X))
    (hB : tagRequests m.2 B.toList = B.toTagged) :
    2 * (deterministicPivotTracking r).costFrom m B.toList ≤ 3 * optCostFrom m.2 B.toList := by
  have hsplit : tagRequests m.2 B.expensive = B.expensive.map (·, false) ∧
      tagRequests (candSetFrom m.2 B.expensive) B.cheap = B.cheap.map (·, true) := by
    rw [Block.toList, Block.toTagged, tagRequests_append] at hB
    exact List.append_inj hB (by simp [length_tagRequests])
  rw [Block.toList, detStrategy_costFrom_append (A := deterministicPivotTracking r),
    optCostFrom_append]
  obtain ⟨hcE, hoE⟩ := det_cost_all_union r m hm B.expensive hsplit.1
  set m₁ := (deterministicPivotTracking r).runMem m B.expensive
  have hm₁ : (deterministicPivotTracking r).ValidMem m₁ :=
    (deterministicPivotTracking r).validMem_runMem hm B.expensive
  have hcand₁ : m₁.2 = candSetFrom m.2 B.expensive :=
    deterministicPivotTracking_runMem_cand r m B.expensive
  cases hC : B.cheap with
  | nil => exact (B.cheap_ne_nil hC).elim
  | cons g gs =>
    have hG : tagRequests m₁.2 (g :: gs) = (g :: gs).map (·, true) := by
      rw [hcand₁, ← hC]; exact hsplit.2
    simp only [tagRequests_cons, List.map_cons, List.cons.injEq, Prod.mk.injEq, true_and] at hG
    have hint : isIntersection m₁.2 g := by simpa using hG.1
    have hstep_g := deterministicPivotTracking_stepCost_inter r hint
    have hm₂ : (deterministicPivotTracking r).ValidMem
        ((deterministicPivotTracking r).step m₁ g) :=
      ((deterministicPivotTracking r).valid_step g hm₁).1
    have hcand₂ : ((deterministicPivotTracking r).step m₁ g).2 = candStep m₁.2 g :=
      deterministicPivotTracking_step_cand r m₁ g
    obtain ⟨hc_gs, ho_gs⟩ := det_cost_all_inter r ((deterministicPivotTracking r).step m₁ g)
      hm₂ gs (by rw [hcand₂]; exact hG.2)
    rw [hcand₂] at hc_gs ho_gs
    have hcard₂ : (candStep m₁.2 g).card ≤ 2 := card_candStep_le_two_of_isIntersection hint
    have hE_pos : 1 ≤ B.expensive.length := List.length_pos_of_ne_nil B.expensive_ne_nil
    rw [DetStrategy.costFrom_cons (A := deterministicPivotTracking r), hstep_g]
    rw [← hcand₁, optCostFrom_cons, ite_eq_left hint, ho_gs]
    have hcost_g : (if m₁.1.symm r ∈ m₁.2 ∩ g.toFinset then 1 else 2) ≤ 2 := by
      split_ifs <;> omega
    cases gs with
    | nil =>
      rw [DetStrategy.costFrom_nil (A := deterministicPivotTracking r)]
      simp only [List.length_nil] at hc_gs ⊢
      omega
    | cons g' gs' =>
      simp only [List.length_cons] at hc_gs ⊢
      omega

private theorem det_cost_blocks (r : H) (m : (X ≃ H) × Finset X)
    (hm : (deterministicPivotTracking r).ValidMem m) (bs : List (Block (Request X)))
    (hbs : tagRequests m.2 (bs.flatMap Block.toList) = bs.flatMap Block.toTagged) :
    2 * (deterministicPivotTracking r).costFrom m (bs.flatMap Block.toList) ≤
      3 * optCostFrom m.2 (bs.flatMap Block.toList) := by
  induction bs generalizing m with
  | nil =>
    simp only [List.flatMap_nil]
    rw [DetStrategy.costFrom_nil (A := deterministicPivotTracking r)]
    simp
  | cons B Bs ih =>
    simp only [List.flatMap_cons] at hbs ⊢
    rw [tagRequests_append] at hbs
    have hinj := List.append_inj hbs (by
      rw [length_tagRequests, Block.toList, Block.toTagged]
      simp)
    rw [detStrategy_costFrom_append (A := deterministicPivotTracking r), optCostFrom_append]
    have hB := det_cost_block r m hm B hinj.1
    set m' := (deterministicPivotTracking r).runMem m B.toList
    have hm' : (deterministicPivotTracking r).ValidMem m' :=
      (deterministicPivotTracking r).validMem_runMem hm B.toList
    have hcand' : m'.2 = candSetFrom m.2 B.toList :=
      deterministicPivotTracking_runMem_cand r m B.toList
    have hBs := ih m' hm' (by rw [hcand']; exact hinj.2)
    rw [hcand'] at hBs
    omega

/-- Theorem 1 (`th:det-ub`), integer form: Deterministic PivotTracking incurs at most `3/2` times
the cost of any valid offline schedule from the same initial configuration. -/
theorem deterministicPivotTracking_cost_le [Finite X] [Finite H] (r : H) (φ₀ : X ≃ H)
    (reqs : List (Request X)) (offStates : List (X ≃ H))
    (hv : (starEmbeddingProblem (X := X) r).ValidSchedule φ₀ reqs offStates) :
    2 * (deterministicPivotTracking r).cost φ₀ reqs ≤
      3 * (starEmbeddingProblem (X := X) r).scheduleCost φ₀ reqs offStates := by
  obtain ⟨cs, hopt⟩ := exists_isOptStar (φ₀.symm r) reqs
  have hoff_ge : centerScheduleCost (φ₀.symm r) reqs cs ≤
      (starEmbeddingProblem (X := X) r).scheduleCost φ₀ reqs offStates := by
    calc centerScheduleCost (φ₀.symm r) reqs cs
        ≤ centerScheduleCost (φ₀.symm r) reqs (offStates.map fun φ ↦ φ.symm r) :=
          hopt.cost_le _ (by simp [hv.length_eq])
      _ ≤ (starEmbeddingProblem (X := X) r).scheduleCost φ₀ reqs offStates :=
          centerScheduleCost_le_scheduleCost r φ₀ reqs offStates hv.length_eq
  rw [(deterministicPivotTracking r).cost_eq_costFrom trivial]
  have hopt_eq : optCostFrom {φ₀.symm r} reqs = centerScheduleCost (φ₀.symm r) reqs cs :=
    optCostFrom_eq_optStar hopt
  suffices hmain :
      2 * (deterministicPivotTracking r).costFrom ((deterministicPivotTracking r).init φ₀) reqs ≤
        3 * optCostFrom {φ₀.symm r} reqs by
    omega
  obtain ⟨d, hd⟩ := exists_blockDecomposition (tagRequests {φ₀.symm r} reqs)
  have hreqs : reqs = d.toList := by
    have hfst := congrArg (List.map Prod.fst) hd
    rw [BlockDecomposition.map_fst_toTagged, map_fst_tagRequests] at hfst
    exact hfst.symm
  rw [hreqs] at hd ⊢
  unfold BlockDecomposition.toList at hd ⊢
  unfold BlockDecomposition.toTagged at hd
  rw [tagRequests_append, tagRequests_append] at hd
  have hsplit1 := List.append_inj hd (by simp [length_tagRequests, Block.toTagged, Block.toList])
  have hsplit2 := List.append_inj hsplit1.1 (by simp [length_tagRequests])
  set m₀ := (deterministicPivotTracking r).init φ₀
  have hm₀ : (deterministicPivotTracking r).ValidMem m₀ :=
    ((deterministicPivotTracking r).valid_init trivial).1
  have hcand₀ : m₀.2 = {φ₀.symm r} := rfl
  rw [detStrategy_costFrom_append, detStrategy_costFrom_append,
    optCostFrom_append, optCostFrom_append]
  -- Prefix Γ*: candidate set starts as singleton {φ₀.symm r}, so cost ≤ length + 0 = optCost
  have hpref := det_cost_all_inter r m₀ hm₀ d.prefixCheap hsplit2.1.symm
  rw [hcand₀] at hpref
  have hcard₀ : ({φ₀.symm r} : Finset X).card = 1 := Finset.card_singleton (φ₀.symm r)
  -- Blocks (E+ Γ+)*: 2 * ALG ≤ 3 * OPT*
  set m₁ := (deterministicPivotTracking r).runMem m₀ d.prefixCheap
  have hm₁ : (deterministicPivotTracking r).ValidMem m₁ :=
    (deterministicPivotTracking r).validMem_runMem hm₀ d.prefixCheap
  have hcand₁ : m₁.2 = candSetFrom {φ₀.symm r} d.prefixCheap :=
    deterministicPivotTracking_runMem_cand r m₀ d.prefixCheap
  have hbl := det_cost_blocks r m₁ hm₁ d.blocks (by rw [hcand₁]; exact hsplit2.2.symm)
  rw [hcand₁] at hbl
  -- Suffix E*: ALG = OPT* = 2 * length
  set m₂ := (deterministicPivotTracking r).runMem m₁ (d.blocks.flatMap Block.toList)
  have hm₂ : (deterministicPivotTracking r).ValidMem m₂ :=
    (deterministicPivotTracking r).validMem_runMem hm₁ _
  have hcand₂ : m₂.2 = candSetFrom (candSetFrom {φ₀.symm r} d.prefixCheap)
      (d.blocks.flatMap Block.toList) := by
    rw [deterministicPivotTracking_runMem_cand, hcand₁]
  have hsuf := det_cost_all_union r m₂ hm₂ d.suffixExpensive (by
    rw [hcand₂, ← candSetFrom_append]; exact hsplit1.2.symm)
  rw [hcand₂] at hsuf
  rw [detStrategy_runMem_append (A := deterministicPivotTracking r), candSetFrom_append]
  have hm₂_eq : (deterministicPivotTracking r).runMem
      ((deterministicPivotTracking r).runMem m₀ d.prefixCheap)
      (d.blocks.flatMap Block.toList) = m₂ := rfl
  rw [hm₂_eq]
  omega

/-- Theorem 1 (`th:det-ub`): Deterministic PivotTracking is `3/2`-competitive (zero additive
constant) in the `Cslib.DataStructure.Online` framework. -/
theorem deterministicPivotTracking_isCompetitive [Finite X] [Finite H] (r : H) :
    (BehavioralStrategy.ofDetStrategy (deterministicPivotTracking (X := X) r)).IsCompetitive
      (3 / 2 : ℝ≥0∞) 0 := by
  intro φ₀ hs₀ reqs offStates hv
  rw [BehavioralStrategy.expectedCost_ofDetStrategy _ hs₀, add_zero]
  have hnat := deterministicPivotTracking_cost_le r φ₀ reqs offStates hv
  have hcast :
      ((2 : ℝ≥0∞) * ((deterministicPivotTracking r).cost φ₀ reqs : ℝ≥0∞)) ≤
        (3 : ℝ≥0∞) * ((starEmbeddingProblem (X := X) r).scheduleCost φ₀ reqs offStates : ℝ≥0∞) := by
    exact_mod_cast hnat
  calc ((deterministicPivotTracking r).cost φ₀ reqs : ℝ≥0∞)
      = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * ((deterministicPivotTracking r).cost φ₀ reqs : ℝ≥0∞)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ (2 : ℝ≥0∞)⁻¹ *
          ((3 : ℝ≥0∞) *
            ((starEmbeddingProblem (X := X) r).scheduleCost φ₀ reqs offStates : ℝ≥0∞)) := by
        gcongr
    _ = (3 / 2 : ℝ≥0∞) *
          ((starEmbeddingProblem (X := X) r).scheduleCost φ₀ reqs offStates : ℝ≥0∞) := by
        rw [div_eq_mul_inv]
        ring

end DeterministicUpper

/-! ### Theorem 2 (`lem:any_r_lb-det`): Deterministic Lower Bound of `3/2` -/

section DeterministicLower

variable {X H : Type} [DecidableEq H]

private theorem exists_three_distinct [Fintype X] (h3 : 3 ≤ Fintype.card X) :
    ∃ x₁ x₂ x₃ : X, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
  classical
  have h1 : 0 < Fintype.card X := by omega
  obtain ⟨x₁⟩ := Fintype.card_pos_iff.mp h1
  have h2 : (Finset.univ.erase x₁).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  obtain ⟨x₂, hx₂⟩ := h2
  have h12 : x₁ ≠ x₂ := (Finset.mem_erase.mp hx₂).1.symm
  have h3' : ((Finset.univ.erase x₁).erase x₂).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hx₂,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  obtain ⟨x₃, hx₃⟩ := h3'
  have h23 : x₂ ≠ x₃ := (Finset.mem_erase.mp hx₃).1.symm
  have h13 : x₁ ≠ x₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃).2).1.symm
  exact ⟨x₁, x₂, x₃, h12, h13, h23⟩

private theorem count_three_pairs [DecidableEq X] {x₁ x₂ x₃ : X} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃)
    (h23 : x₂ ≠ x₃) (reqs : List (Request X))
    (hmem : ∀ req ∈ reqs, req = Request.mkPair h23 ∨ req = Request.mkPair h13 ∨
      req = Request.mkPair h12) :
    (reqs.countP fun req ↦ decide (x₁ ∈ req)) +
      (reqs.countP fun req ↦ decide (x₂ ∈ req)) +
      (reqs.countP fun req ↦ decide (x₃ ∈ req)) = 2 * reqs.length := by
  induction reqs with
  | nil => simp
  | cons req rs ih =>
    have hrest := ih (fun r hr ↦ hmem r (List.mem_cons_of_mem _ hr))
    have hhead := hmem req List.mem_cons_self
    simp only [List.countP_cons, List.length_cons]
    rcases hhead with rfl | rfl | rfl
    · have c1 : ¬ (x₁ ∈ Request.mkPair h23) := by simp [h12, h13]
      have c2 : x₂ ∈ Request.mkPair h23 := by simp
      have c3 : x₃ ∈ Request.mkPair h23 := by simp
      simp only [c1, c2, c3, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
      omega
    · have c1 : x₁ ∈ Request.mkPair h13 := by simp
      have c2 : ¬ (x₂ ∈ Request.mkPair h13) := by simp [h12.symm, h23]
      have c3 : x₃ ∈ Request.mkPair h13 := by simp
      simp only [c1, c2, c3, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
      omega
    · have c1 : x₁ ∈ Request.mkPair h12 := by simp
      have c2 : x₂ ∈ Request.mkPair h12 := by simp
      have c3 : ¬ (x₃ ∈ Request.mkPair h12) := by simp [h13.symm, h23.symm]
      simp only [c1, c2, c3, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
      omega

private theorem centerScheduleCost_const_le [DecidableEq X] (x₀ x : X) (reqs : List (Request X)) :
    centerScheduleCost x₀ reqs (List.replicate reqs.length x) +
        (reqs.countP fun req ↦ decide (x ∈ req)) ≤
      1 + 2 * reqs.length := by
  have hstay : ∀ rs : List (Request X),
      centerScheduleCost x rs (List.replicate rs.length x) +
          (rs.countP fun req ↦ decide (x ∈ req)) =
        2 * rs.length := by
    intro rs
    induction rs with
    | nil => simp
    | cons req rs ih =>
      simp only [List.length_cons, List.replicate_succ, centerScheduleCost_cons, List.countP_cons]
      by_cases hm : x ∈ req
      · rw [centerStepCost_same_mem x hm]
        simp only [hm, decide_true, ↓reduceIte]
        omega
      · rw [centerStepCost_same_not_mem x hm]
        simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega
  cases reqs with
  | nil => simp
  | cons req rs =>
    simp only [List.length_cons, List.replicate_succ, centerScheduleCost_cons, List.countP_cons]
    have hrest := hstay rs
    by_cases hm : x ∈ req
    · have h1 := centerStepCost_le_two_of_mem x₀ hm
      simp only [hm, decide_true, ↓reduceIte]
      omega
    · have h1 : centerStepCost x₀ req x ≤ 3 := by
        by_cases heq : x₀ = x
        · subst heq; rw [centerStepCost_same_not_mem x₀ hm]; omega
        · rw [centerStepCost_ne_not_mem heq hm]
      simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

/-- Theorem 2 (`lem:any_r_lb-det`), asymptotic form: on any star host graph with at least `3`
hosts, no deterministic online algorithm is `(c, b)`-competitive for any `c < 3/2` and any finite
additive constant `b < ∞`. -/
theorem deterministic_lower_bound [Finite H] (r : H) (φ₀ : X ≃ H)
    (h3 : 3 ≤ Nat.card H) (A : DetStrategy (starEmbeddingProblem (X := X) r))
    {c b : ℝ≥0∞} (hc : c < 3 / 2) (hb : b ≠ ∞) :
    ¬ (BehavioralStrategy.ofDetStrategy A).IsCompetitiveFrom φ₀ c b := by
  classical
  have _ : Fintype H := Fintype.ofFinite H
  have _ : Fintype X := Fintype.ofEquiv H φ₀.symm
  have hcardX : 3 ≤ Fintype.card X := by
    rw [Fintype.card_congr φ₀, ← Nat.card_eq_fintype_card]
    exact h3
  obtain ⟨x₁, x₂, x₃, h12, h13, h23⟩ := exists_three_distinct hcardX
  let chooseReq : (X ≃ H) → Request X := fun φ ↦
    if φ.symm r = x₁ then Request.mkPair h23
    else if φ.symm r = x₂ then Request.mkPair h13
    else Request.mkPair h12
  have hnotmem : ∀ φ : X ≃ H, φ.symm r ∉ chooseReq φ := by
    intro φ
    simp only [chooseReq]
    split_ifs with h1 h2
    · rw [h1]; simp [h12, h13]
    · rw [h2]; simp [h12.symm, h23]
    · simp [h1, h2]
  have hstep2 : ∀ {m : A.Mem}, A.ValidMem m →
      2 ≤ (starEmbeddingProblem (X := X) r).stepCost (A.project m) (chooseReq (A.project m))
        (A.project (A.step m (chooseReq (A.project m)))) := by
    intro m _
    calc 2 ≤ centerStepCost ((A.project m).symm r) (chooseReq (A.project m))
              ((A.project (A.step m (chooseReq (A.project m)))).symm r) :=
          two_le_centerStepCost_of_not_mem (hnotmem (A.project m)) _
      _ ≤ (starEmbeddingProblem (X := X) r).stepCost (A.project m) (chooseReq (A.project m))
            (A.project (A.step m (chooseReq (A.project m)))) :=
          centerStepCost_le_stepCost r _ _ _
  have hmem3 : ∀ {m : A.Mem}, A.ValidMem m →
      chooseReq (A.project m) = Request.mkPair h23 ∨
        chooseReq (A.project m) = Request.mkPair h13 ∨
        chooseReq (A.project m) = Request.mkPair h12 := by
    intro m _
    simp only [chooseReq]
    split_ifs <;> simp
  -- Choose sequence length `N` large enough in `ℝ` so `c * (4/3 * N + 1) + b < 2 * N`
  have h32_lt_top : (3 / 2 : ℝ≥0∞) < ∞ := by
    rw [lt_top_iff_ne_top]
    exact ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hc_top : c ≠ ∞ := ne_top_of_lt (lt_trans hc h32_lt_top)
  have hc_real : c.toReal < 3 / 2 := by
    have h1 : (3 / 2 : ℝ≥0∞) ≠ ∞ := h32_lt_top.ne
    have hlt := (ENNReal.toReal_lt_toReal hc_top h1).mpr hc
    have h32 : ((3 / 2 : ℝ≥0∞)).toReal = 3 / 2 := by
      rw [ENNReal.toReal_div]; norm_num
    linarith
  have hgap : (0 : ℝ) < 2 - (4 / 3 : ℝ) * c.toReal := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((c.toReal + b.toReal) / (2 - (4 / 3 : ℝ) * c.toReal))
  intro hcomp
  set reqs := A.adaptiveRequests chooseReq φ₀ N
  have hlen : reqs.length = N := A.adaptiveRequests_length chooseReq φ₀ N
  have halg : 2 * N ≤ A.cost φ₀ reqs := by
    simpa [Nat.mul_comm] using A.le_cost_adaptiveRequests hstep2 trivial N
  have hsum := count_three_pairs h12 h13 h23 reqs (fun req hr ↦
    A.mem_adaptiveRequests
      (Q := fun q ↦ q = Request.mkPair h23 ∨ q = Request.mkPair h13 ∨ q = Request.mkPair h12)
      hmem3 trivial hr)
  rw [hlen] at hsum
  let cnt : X → ℕ := fun z ↦ reqs.countP fun req ↦ decide (z ∈ req)
  have hsum' : cnt x₁ + cnt x₂ + cnt x₃ = 2 * N := hsum
  -- Pick the most frequently requested node among {x₁, x₂, x₃}
  have hex : ∃ x : X, 2 * N ≤ 3 * cnt x := by
    by_cases h1 : cnt x₂ ≤ cnt x₁ ∧ cnt x₃ ≤ cnt x₁
    · exact ⟨x₁, by omega⟩
    · by_cases h2 : cnt x₁ ≤ cnt x₂ ∧ cnt x₃ ≤ cnt x₂
      · exact ⟨x₂, by omega⟩
      · exact ⟨x₃, by omega⟩
  obtain ⟨x, hx⟩ := hex
  let cs : List X := List.replicate reqs.length x
  let offStates : List (X ≃ H) := liftCenterSchedule r φ₀ cs
  have hv : (starEmbeddingProblem (X := X) r).ValidSchedule φ₀ reqs offStates :=
    validSchedule_liftCenterSchedule r φ₀ reqs cs (List.length_replicate)
  have hoff_eq : (starEmbeddingProblem (X := X) r).scheduleCost φ₀ reqs offStates =
      centerScheduleCost (φ₀.symm r) reqs cs :=
    scheduleCost_liftCenterSchedule r φ₀ reqs cs (List.length_replicate)
  have hoff_bound : 3 * (starEmbeddingProblem (X := X) r).scheduleCost φ₀ reqs offStates ≤
      3 + 4 * N := by
    have hle : centerScheduleCost (φ₀.symm r) reqs cs + cnt x ≤ 1 + 2 * reqs.length :=
      centerScheduleCost_const_le (φ₀.symm r) x reqs
    rw [hlen] at hle
    rw [hoff_eq]
    omega
  have hbound := hcomp reqs offStates hv
  rw [BehavioralStrategy.expectedCost_ofDetStrategy A trivial] at hbound
  have hrhs_top :
      c * ((starEmbeddingProblem (X := X) r).scheduleCost φ₀ reqs offStates : ℝ≥0∞) + b ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hc_top (ENNReal.natCast_ne_top _), hb⟩
  have hreal_le : (A.cost φ₀ reqs : ℝ) ≤
      c.toReal * ((starEmbeddingProblem (X := X) r).scheduleCost φ₀ reqs offStates : ℝ) +
        b.toReal := by
    have hle := ENNReal.toReal_mono hrhs_top hbound
    rw [ENNReal.toReal_natCast,
      ENNReal.toReal_add (ENNReal.mul_ne_top hc_top (ENNReal.natCast_ne_top _)) hb,
      ENNReal.toReal_mul, ENNReal.toReal_natCast] at hle
    exact hle
  have hoff_real :
      ((starEmbeddingProblem (X := X) r).scheduleCost φ₀ reqs offStates : ℝ) ≤
        1 + (4 / 3 : ℝ) * N := by
    have hcast :
        (3 : ℝ) * ((starEmbeddingProblem (X := X) r).scheduleCost φ₀ reqs offStates : ℝ) ≤
          3 + 4 * (N : ℝ) := by
      exact_mod_cast hoff_bound
    linarith
  have halg_real : (2 : ℝ) * N ≤ (A.cost φ₀ reqs : ℝ) := by exact_mod_cast halg
  have hc_nonneg : 0 ≤ c.toReal := ENNReal.toReal_nonneg
  have hmul : c.toReal * ((starEmbeddingProblem (X := X) r).scheduleCost φ₀ reqs offStates : ℝ) ≤
      c.toReal * (1 + (4 / 3 : ℝ) * N) :=
    mul_le_mul_of_nonneg_left hoff_real hc_nonneg
  have hN_mul : c.toReal + b.toReal < (N : ℝ) * (2 - (4 / 3 : ℝ) * c.toReal) :=
    (div_lt_iff₀ hgap).mp hN
  linarith

/-- Theorem 2 (`lem:any_r_lb-det`), strict form (`b = 0`): no deterministic online algorithm is
`c`-competitive for any `c < 3/2` on a star host graph with at least `3` hosts. -/
theorem deterministic_lower_bound_strict [Finite H] (r : H) (φ₀ : X ≃ H)
    (h3 : 3 ≤ Nat.card H) (A : DetStrategy (starEmbeddingProblem (X := X) r))
    {c : ℝ≥0∞} (hc : c < 3 / 2) :
    ¬ (BehavioralStrategy.ofDetStrategy A).IsCompetitive c 0 := by
  intro hcomp
  exact deterministic_lower_bound r φ₀ h3 A hc (by simp) (hcomp φ₀ trivial)

end DeterministicLower

end Papers.arxiv_2605_17051
