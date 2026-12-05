module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Júlia Baligács, Václav Blažej, Jadwiga
   Czyżewska, Michał Pilipczuk, Evangelos Protopapas, "A coarse block-cut tree theorem",
   arXiv:2607.07111v1, https://arxiv.org/abs/2607.07111. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TwoSweepDiam
public import Papers.arxiv_2607_07111.BlockTree

/-!
# Computable $\mathsf{BFS}$-Layering and Coarse Block-Cut Tree Construction

This module formalizes Phases 1–3 of the algorithmic construction of the $\mathsf{BFS}$-layering
blocks, the layering tree `Papers.arxiv_2607_07111.blockTree`, and $d$-compact block recognition
from Section 3 of *A coarse block-cut tree theorem* (`arXiv:2607.07111v1`), using materialized
`Vector` lookup tables and explicitly threaded step accumulators under standard Lean axioms:

1. **Instrumented array/list combinators**: `tabulateVec`, `replicateVecSteps`, `filterSteps`,
   `mapSteps`, `filterMapSteps`, `flatMapSteps`, `appendSteps`, `findSteps`, `listFoldSteps`,
   `listToVectorSteps`, `groupByKeyAux`, and `groupByKeyVec`.
2. **Phase 1 (`allPairsDist`)**: runs `adjListBfs` from every source `s : Fin n` and materializes
   an `n × n` `Vector` distance table in `≤ 2 * (n * (n + m))` instrumented steps.
3. **Phase 2 (`computeSameBlockTable`, `blockTree`)**: materializes layer-`≥ i` restricted
   adjacency lists once per vertex `u : Fin n`, runs `adjListBfs` once per `u` into an `n × n`
   boolean table, extracts canonical block representatives, indexes blocks in `O(n)`, and builds
   `blockTreeAdj` via vertex buckets in `O(n^2 + m)` steps.
4. **Phase 3 (O(`n^2`) compactness recognition & `computeBlockData`)**: computes per-vertex
   intra-block maximum distances across all pairs once (`n^2 + n` steps) and flags `d`-compact
   blocks in a single `O(n)` scan (`computeBlockData_spec`).

## Source correspondence

Corresponds to `notes.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_07111

open SimpleGraph

/-! ### 0. Instrumented Vector and List Combinators -/

section InstrumentedContainers

/-- Prefix helper tabulating `f ⟨0, _⟩, …, f ⟨k - 1, _⟩` into a `Vector α k` in one pass while
threading an explicit `steps` accumulator (`1 + (f i).2` per entry). -/
def tabulateVecPrefix {n : ℕ} {α : Type*} (f : Fin n → α × ℕ) :
    ∀ (k : ℕ), k ≤ n → ℕ → Vector α k × ℕ
  | 0, _, steps => (#v[], steps)
  | k + 1, hk, steps =>
    let prev := tabulateVecPrefix f k (Nat.le_of_succ_le hk) steps
    let cur := f ⟨k, hk⟩
    (prev.1.push cur.1, prev.2 + (1 + cur.2))

/-- Materializes `(fun i ↦ (f i).1) : Fin n → α` into an `O(1)`-indexed `Vector α n` in `n`
passes, accumulating `1 + (f i).2` steps per index. -/
def tabulateVec {n : ℕ} {α : Type*} (f : Fin n → α × ℕ) (steps : ℕ) : Vector α n × ℕ :=
  tabulateVecPrefix f n le_rfl steps

lemma tabulateVecPrefix_get {n : ℕ} {α : Type*} (f : Fin n → α × ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n) (steps : ℕ) (i : ℕ) (hi : i < k),
      (tabulateVecPrefix f k hk steps).1[i] = (f ⟨i, Nat.lt_of_lt_of_le hi hk⟩).1
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, hk, steps, i, hi => by
    dsimp only [tabulateVecPrefix]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [Vector.getElem_push_lt hlt]
      exact tabulateVecPrefix_get f k (Nat.le_of_succ_le hk) steps i hlt
    · rw [Vector.getElem_push_eq]

/-- Random-access specification for `tabulateVec`. -/
@[simp]
lemma tabulateVec_get {n : ℕ} {α : Type*} (f : Fin n → α × ℕ) (steps : ℕ) (i : Fin n) :
    (tabulateVec f steps).1[i.1] = (f i).1 :=
  tabulateVecPrefix_get f n le_rfl steps i.1 i.isLt

lemma tabulateVecPrefix_steps {n : ℕ} {α : Type*} (f : Fin n → α × ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n) (steps : ℕ),
      (tabulateVecPrefix f k hk steps).2 =
        steps + ∑ j : Fin k, (1 + (f ⟨j.1, Nat.lt_of_lt_of_le j.isLt hk⟩).2)
  | 0, _, steps => by simp [tabulateVecPrefix]
  | k + 1, hk, steps => by
    dsimp only [tabulateVecPrefix]
    rw [tabulateVecPrefix_steps f k (Nat.le_of_succ_le hk) steps, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

/-- Exact instrumented step count for `tabulateVec`. -/
lemma tabulateVec_steps {n : ℕ} {α : Type*} (f : Fin n → α × ℕ) (steps : ℕ) :
    (tabulateVec f steps).2 = steps + ∑ j : Fin n, (1 + (f j).2) :=
  tabulateVecPrefix_steps f n le_rfl steps

/-- Allocates a `Vector α n` filled with `a` in `n` instrumented steps. -/
def replicateVecSteps {α : Type*} (n : ℕ) (a : α) (steps : ℕ) : Vector α n × ℕ :=
  tabulateVec (fun _ ↦ (a, 0)) steps

/-- Random-access specification for `replicateVecSteps`. -/
@[simp]
lemma replicateVecSteps_get {α : Type*} (n : ℕ) (a : α) (steps : ℕ) (i : Fin n) :
    (replicateVecSteps n a steps).1[i.1] = a := by
  simp [replicateVecSteps]

/-- Exact instrumented step count for `replicateVecSteps`. -/
lemma replicateVecSteps_steps {α : Type*} (n : ℕ) (a : α) (steps : ℕ) :
    (replicateVecSteps n a steps).2 = steps + n := by
  simp [replicateVecSteps, tabulateVec_steps]

/-- Instrumented list filter accumulating `1` step per element. -/
def filterSteps {α : Type*} (p : α → Bool) : List α → ℕ → List α × ℕ
  | [], steps => ([], steps)
  | a :: as, steps =>
    let res := filterSteps p as (steps + 1)
    if p a then (a :: res.1, res.2) else res

/-- Value and step count of `filterSteps`. -/
lemma filterSteps_spec {α : Type*} (p : α → Bool) :
    ∀ (as : List α) (steps : ℕ),
      (filterSteps p as steps).1 = as.filter p ∧ (filterSteps p as steps).2 = steps + as.length
  | [], steps => by simp [filterSteps]
  | a :: as, steps => by
    obtain ⟨h1, h2⟩ := filterSteps_spec p as (steps + 1)
    dsimp only [filterSteps]
    cases hpa : p a <;> simp [h1, h2, hpa, List.length_cons] <;> omega

/-- Instrumented list map accumulating `1` step per element. -/
def mapSteps {α β : Type*} (f : α → β) : List α → ℕ → List β × ℕ
  | [], steps => ([], steps)
  | a :: as, steps =>
    let res := mapSteps f as (steps + 1)
    (f a :: res.1, res.2)

/-- Value and step count of `mapSteps`. -/
lemma mapSteps_spec {α β : Type*} (f : α → β) :
    ∀ (as : List α) (steps : ℕ),
      (mapSteps f as steps).1 = as.map f ∧ (mapSteps f as steps).2 = steps + as.length
  | [], steps => by simp [mapSteps]
  | a :: as, steps => by
    obtain ⟨h1, h2⟩ := mapSteps_spec f as (steps + 1)
    simp [mapSteps, h1, h2, List.length_cons]; omega

/-- Instrumented list `filterMap` accumulating `1` step per element. -/
def filterMapSteps {α β : Type*} (f : α → Option β) : List α → ℕ → List β × ℕ
  | [], steps => ([], steps)
  | a :: as, steps =>
    let res := filterMapSteps f as (steps + 1)
    match f a with
    | some b => (b :: res.1, res.2)
    | none => res

/-- Value and step count of `filterMapSteps`. -/
lemma filterMapSteps_spec {α β : Type*} (f : α → Option β) :
    ∀ (as : List α) (steps : ℕ),
      (filterMapSteps f as steps).1 = as.filterMap f ∧
        (filterMapSteps f as steps).2 = steps + as.length
  | [], steps => by simp [filterMapSteps]
  | a :: as, steps => by
    obtain ⟨h1, h2⟩ := filterMapSteps_spec f as (steps + 1)
    dsimp only [filterMapSteps]
    cases hfa : f a <;> simp [h1, h2, hfa, List.length_cons] <;> omega

/-- Instrumented list `append` accumulating `1` step per node of the left list. -/
def appendSteps {α : Type*} : List α → List α → ℕ → List α × ℕ
  | [], ys, steps => (ys, steps)
  | x :: xs, ys, steps =>
    let res := appendSteps xs ys (steps + 1)
    (x :: res.1, res.2)

/-- Value and step count of `appendSteps`. -/
lemma appendSteps_spec {α : Type*} :
    ∀ (xs ys : List α) (steps : ℕ),
      (appendSteps xs ys steps).1 = xs ++ ys ∧ (appendSteps xs ys steps).2 = steps + xs.length
  | [], ys, steps => by simp [appendSteps]
  | x :: xs, ys, steps => by
    obtain ⟨h1, h2⟩ := appendSteps_spec xs ys (steps + 1)
    simp [appendSteps, h1, h2, List.length_cons]; omega

/-- Instrumented list `flatMap` accumulating `1` step per outer element plus output list steps. -/
def flatMapSteps {α β : Type*} (f : α → List β) : List α → ℕ → List β × ℕ
  | [], steps => ([], steps)
  | a :: as, steps =>
    let ys := f a
    let rest := flatMapSteps f as (steps + 1)
    appendSteps ys rest.1 rest.2

/-- Value and step count of `flatMapSteps`. -/
lemma flatMapSteps_spec {α β : Type*} (f : α → List β) :
    ∀ (as : List α) (steps : ℕ),
      (flatMapSteps f as steps).1 = as.flatMap f ∧
        (flatMapSteps f as steps).2 = steps + as.length + (as.flatMap f).length
  | [], steps => by simp [flatMapSteps]
  | a :: as, steps => by
    obtain ⟨h1, h2⟩ := flatMapSteps_spec f as (steps + 1)
    obtain ⟨ha1, ha2⟩ := appendSteps_spec (f a) (flatMapSteps f as (steps + 1)).1
      (flatMapSteps f as (steps + 1)).2
    dsimp only [flatMapSteps]
    rw [ha1, ha2, h1, h2]
    refine ⟨by simp [List.flatMap_cons], ?_⟩
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

/-- Instrumented linear scan `List.find?` accumulating `1` step per inspected element. -/
def findSteps {α : Type*} (p : α → Bool) : List α → ℕ → Option α × ℕ
  | [], steps => (none, steps)
  | a :: as, steps =>
    if p a then (some a, steps + 1) else findSteps p as (steps + 1)

/-- Value and step-count bound for `findSteps`. -/
lemma findSteps_spec {α : Type*} (p : α → Bool) :
    ∀ (as : List α) (steps : ℕ),
      (findSteps p as steps).1 = as.find? p ∧ (findSteps p as steps).2 ≤ steps + as.length
  | [], steps => by simp [findSteps]
  | a :: as, steps => by
    dsimp only [findSteps]
    by_cases hpa : p a = true
    · rw [ite_eq_left hpa, List.find?_cons_of_pos hpa]
      exact ⟨rfl, by simp only [List.length_cons]; omega⟩
    · obtain ⟨h1, h2⟩ := findSteps_spec p as (steps + 1)
      rw [ite_eq_right hpa, List.find?_cons_of_neg hpa, h1]
      exact ⟨rfl, by simp only [List.length_cons]; omega⟩

/-- Instrumented left fold accumulating `1 + (step s a).2` steps per list element. -/
def listFoldSteps {α σ : Type*} (step : σ → α → σ × ℕ) : List α → σ → ℕ → σ × ℕ
  | [], s, steps => (s, steps)
  | a :: as, s, steps =>
    let cur := step s a
    listFoldSteps step as cur.1 (steps + (1 + cur.2))

/-- Base case of `listFoldSteps` on the empty list. -/
@[simp, grind =]
lemma listFoldSteps_nil {α σ : Type*} (step : σ → α → σ × ℕ) (s : σ) (steps : ℕ) :
    listFoldSteps step [] s steps = (s, steps) := rfl

/-- Step case of `listFoldSteps` on `a :: as`. -/
@[simp, grind =]
lemma listFoldSteps_cons {α σ : Type*} (step : σ → α → σ × ℕ) (a : α) (as : List α)
    (s : σ) (steps : ℕ) :
    listFoldSteps step (a :: as) s steps =
      let cur := step s a
      listFoldSteps step as cur.1 (steps + (1 + cur.2)) := rfl

private lemma listToArraySteps_spec {α : Type*} :
    ∀ (l : List α) (arr : Array α) (steps : ℕ),
      let res := listFoldSteps (fun a x ↦ (a.push x, 0)) l arr steps
      res.1.toList = arr.toList ++ l ∧ res.2 = steps + l.length
  | [], arr, steps => by simp [listFoldSteps]
  | a :: as, arr, steps => by
    obtain ⟨h1, h2⟩ := listToArraySteps_spec as (arr.push a) (steps + (1 + 0))
    dsimp only [listFoldSteps] at h1 h2 ⊢
    rw [h1, h2, Array.toList_push, List.append_assoc, List.singleton_append]
    exact ⟨rfl, by simp only [List.length_cons]; omega⟩

/-- Converts a list `l` into an `O(1)`-indexed `Vector α l.length` in `l.length` instrumented
pushes. -/
def listToVectorSteps {α : Type*} (l : List α) (steps : ℕ) : Vector α l.length × ℕ :=
  let res := listFoldSteps (fun arr x ↦ (arr.push x, 0)) l (Array.emptyWithCapacity l.length) steps
  have hsz : res.1.size = l.length := by
    rw [← Array.length_toList, (listToArraySteps_spec l (Array.emptyWithCapacity l.length) steps).1]
    simp [Array.emptyWithCapacity]
  (⟨res.1, hsz⟩, res.2)

/-- Random-access and step-count specification for `listToVectorSteps`. -/
lemma listToVectorSteps_spec {α : Type*} (l : List α) (steps : ℕ) :
    (∀ i : Fin l.length, (listToVectorSteps l steps).1[i.1] = l[i.1]) ∧
      (listToVectorSteps l steps).2 = steps + l.length := by
  have hspec := listToArraySteps_spec l (Array.emptyWithCapacity l.length) steps
  have hempty : (Array.emptyWithCapacity l.length : Array α).toList = [] := rfl
  have hlist : (listFoldSteps (fun a x ↦ (a.push x, 0)) l
      (Array.emptyWithCapacity l.length) steps).1.toList = l := by
    rw [hspec.1, hempty, List.nil_append]
  refine ⟨fun i ↦ ?_, hspec.2⟩
  dsimp only [listToVectorSteps]
  have hi_lt : i.1 < (listFoldSteps (fun a x ↦ (a.push x, 0)) l
      (Array.emptyWithCapacity l.length) steps).1.toList.length := by
    rw [hlist]; exact i.isLt
  have hget : (listFoldSteps (fun arr x ↦ (arr.push x, 0)) l
      (Array.emptyWithCapacity l.length) steps).1[i.1]'(by
        rw [← Array.length_toList]; exact hi_lt) =
      (listFoldSteps (fun a x ↦ (a.push x, 0)) l
        (Array.emptyWithCapacity l.length) steps).1.toList[i.1] :=
    (Array.getElem_toList hi_lt).symm
  change (listFoldSteps (fun arr x ↦ (arr.push x, 0)) l (Array.emptyWithCapacity l.length)
    steps).1[i.1]'(by rw [← Array.length_toList]; exact hi_lt) = l[i.1]
  rw [hget]
  simp only [hlist]

/-- Groups elements `a` of a list into the bucket of their key `key a` (when `some b`). -/
def groupByKeyAux {α β : Type*} [DecidableEq β] (key : α → Option β) :
    List α → (β → List α) → (β → List α)
  | [], m => m
  | a :: as, m =>
    match key a with
    | some b => groupByKeyAux key as (Function.update m b (a :: m b))
    | none => groupByKeyAux key as m

/-- Deduplication and bucket-membership specification for `groupByKeyAux`. -/
lemma groupByKeyAux_spec {α β : Type*} [DecidableEq β] (key : α → Option β) :
    ∀ (as : List α) (m : β → List α),
      as.Nodup → (∀ b, (m b).Nodup ∧ ∀ a ∈ as, a ∉ m b) →
      ∀ b, (groupByKeyAux key as m b).Nodup ∧
        (∀ a, a ∈ groupByKeyAux key as m b ↔ a ∈ m b ∨ (a ∈ as ∧ key a = some b))
  | [], m, _, hm, b => ⟨(hm b).1, fun a ↦ by simp [groupByKeyAux]⟩
  | a :: as, m, hnd, hm, b => by
    rcases List.nodup_cons.mp hnd with ⟨ha, hnd'⟩
    cases hka : key a with
    | none =>
      have hm' : ∀ b', (m b').Nodup ∧ ∀ z ∈ as, z ∉ m b' := fun b' ↦
        ⟨(hm b').1, fun z hz ↦ (hm b').2 z (List.mem_cons_of_mem a hz)⟩
      obtain ⟨h1, h2⟩ := groupByKeyAux_spec key as m hnd' hm' b
      refine ⟨by simpa [groupByKeyAux, hka] using h1, fun z ↦ ?_⟩
      simp only [groupByKeyAux, hka, List.mem_cons]; rw [h2 z]
      by_cases hza : z = a
      · subst hza; simp [hka, ha]
      · simp [hza]
    | some b₀ =>
      let m' := Function.update m b₀ (a :: m b₀)
      have hm'_ne : ∀ {b'}, b' ≠ b₀ → m' b' = m b' := fun hb' ↦ Function.update_of_ne hb' _ _
      have hm' : ∀ b', (m' b').Nodup ∧ ∀ z ∈ as, z ∉ m' b' := fun b' ↦ by
        by_cases hb' : b' = b₀
        · subst hb'; simp only [m', Function.update_self, List.nodup_cons, List.mem_cons]
          exact ⟨⟨(hm b').2 a List.mem_cons_self, (hm b').1⟩, fun z hz hmem ↦
            hmem.elim (fun h ↦ ha (h ▸ hz)) ((hm b').2 z (List.mem_cons_of_mem a hz))⟩
        · rw [hm'_ne hb']; exact ⟨(hm b').1, fun z hz ↦ (hm b').2 z (List.mem_cons_of_mem a hz)⟩
      obtain ⟨h1, h2⟩ := groupByKeyAux_spec key as m' hnd' hm' b
      refine ⟨by simpa [groupByKeyAux, hka] using h1, fun z ↦ ?_⟩
      simp only [groupByKeyAux, hka, List.mem_cons]; rw [h2 z]
      by_cases hb : b = b₀
      · subst hb; simp only [m', Function.update_self, List.mem_cons]
        by_cases hza : z = a <;> simp [hza, hka]
      · rw [hm'_ne hb]; by_cases hza : z = a
        · subst hza; simp [hka, Ne.symm hb, ha]
        · simp [hza]

/-- Weighted bucket sum bound for `groupByKeyAux`. -/
lemma groupByKeyAux_sum_map {α β : Type*} [DecidableEq β] [Fintype β]
    (key : α → Option β) (f : α → ℕ) :
    ∀ (as : List α) (m : β → List α),
      ∑ b : β, ((groupByKeyAux key as m b).map f).sum ≤
        (∑ b : β, ((m b).map f).sum) + (as.map f).sum
  | [], m => by simp [groupByKeyAux]
  | a :: as, m => by
    cases hka : key a with
    | none =>
      have ih := groupByKeyAux_sum_map key f as m
      simp only [groupByKeyAux, hka, List.map_cons, List.sum_cons] at ih ⊢; omega
    | some b₀ =>
      let m' := Function.update m b₀ (a :: m b₀)
      have ih := groupByKeyAux_sum_map key f as m'
      have hm'_sum : ∑ b : β, ((m' b).map f).sum = (∑ b : β, ((m b).map f).sum) + f a := by
        have hpt : ∀ b : β, ((m' b).map f).sum =
            ((m b).map f).sum + (if b = b₀ then f a else 0) := fun b ↦ by
          by_cases hb : b = b₀ <;> [subst hb; skip] <;> simp [m', add_comm, *]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
      dsimp only [m'] at ih hm'_sum
      simp only [groupByKeyAux, hka, List.map_cons, List.sum_cons] at ih ⊢; omega

/-- Materializes buckets `groupByKeyAux key as (fun _ ↦ [])` into an `O(1)`-indexed `Vector` of
length `k` in `k + as.length` instrumented steps. -/
def groupByKeyVec {α : Type*} {k : ℕ} (key : α → Option (Fin k)) (as : List α)
    (steps : ℕ) : Vector (List α) k × ℕ :=
  let init := replicateVecSteps k ([] : List α) steps
  listFoldSteps (fun vec a ↦
    match key a with
    | some b => (vec.set b.1 (a :: vec[b.1]), 0)
    | none => (vec, 0)) as init.1 init.2

private lemma groupByKeyVec_fold_eq {α : Type*} {k : ℕ} (key : α → Option (Fin k)) :
    ∀ (as : List α) (vec : Vector (List α) k) (m : Fin k → List α) (steps : ℕ),
      (∀ b : Fin k, vec[b.1] = m b) →
      let res := listFoldSteps (fun v a ↦
        match key a with | some b => (v.set b.1 (a :: v[b.1]), 0) | none => (v, 0)) as vec steps
      (∀ b : Fin k, res.1[b.1] = groupByKeyAux key as m b) ∧ res.2 = steps + as.length
  | [], vec, m, steps, hm => by simp [listFoldSteps, groupByKeyAux, hm]
  | a :: as, vec, m, steps, hm => by
    dsimp only [listFoldSteps, groupByKeyAux]
    cases hka : key a with
    | none =>
      obtain ⟨h1, h2⟩ := groupByKeyVec_fold_eq key as vec m (steps + (1 + 0)) hm
      refine ⟨h1, ?_⟩
      rw [h2]; simp only [List.length_cons]; omega
    | some b₀ =>
      let vec' := vec.set b₀.1 (a :: vec[b₀.1])
      let m' := Function.update m b₀ (a :: m b₀)
      have hm' : ∀ b : Fin k, vec'[b.1] = m' b := fun b ↦ by
        by_cases hb : b = b₀
        · subst hb; simp [vec', m', hm b]
        · have hb' : b₀.1 ≠ b.1 := fun h ↦ hb (Fin.ext h).symm
          simp [vec', m', Function.update_of_ne hb, Vector.getElem_set_ne b₀.isLt b.isLt hb', hm b]
      obtain ⟨h1, h2⟩ := groupByKeyVec_fold_eq key as vec' m' (steps + (1 + 0)) hm'
      refine ⟨h1, ?_⟩
      rw [h2]; simp only [List.length_cons]; omega

/-- Bucket values and exact instrumented step count for `groupByKeyVec`. -/
lemma groupByKeyVec_spec {α : Type*} {k : ℕ} (key : α → Option (Fin k)) (as : List α)
    (steps : ℕ) :
    (∀ b : Fin k, (groupByKeyVec key as steps).1[b.1] = groupByKeyAux key as (fun _ ↦ []) b) ∧
      (groupByKeyVec key as steps).2 = steps + k + as.length := by
  dsimp only [groupByKeyVec]
  obtain ⟨h1, h2⟩ := groupByKeyVec_fold_eq key as (replicateVecSteps k ([] : List α) steps).1
    (fun _ ↦ []) (replicateVecSteps k ([] : List α) steps).2
    (fun b ↦ replicateVecSteps_get k [] steps b)
  refine ⟨h1, ?_⟩
  rw [h2, replicateVecSteps_steps]

end InstrumentedContainers

/-! ### 1. Phase 1: Materialized All-Pairs Shortest Paths -/

section AllPairsDist

/-- Computable all-pairs shortest-path matrix `distMat : Vector (Vector ℕ n) n` on an
adjacency-list graph `A`, running `adjListBfs A s` once from each source `s : Fin n` and returning
`(distMat, steps)`. -/
def allPairsDist {n : ℕ} (A : AdjListGraph n) : Vector (Vector ℕ n) n × ℕ :=
  tabulateVec (fun s ↦
    let bfs := adjListBfs A s
    let row := tabulateVec (fun v ↦ ((bfs.1 v).getD 0, 0)) bfs.2.2
    (row.1, row.2)) 0

/-- Definitional expansion of `allPairsDist`. -/
lemma allPairsDist_def {n : ℕ} (A : AdjListGraph n) :
    allPairsDist A =
      tabulateVec (fun s ↦
        let bfs := adjListBfs A s
        let row := tabulateVec (fun v ↦ ((bfs.1 v).getD 0, 0)) bfs.2.2
        (row.1, row.2)) 0 := rfl

/-- Distance entry `(allPairsDist A).1[s.1][v.1]`. -/
@[simp]
lemma allPairsDist_get {n : ℕ} (A : AdjListGraph n) (s v : Fin n) :
    (allPairsDist A).1[s.1][v.1] = ((adjListBfs A s).1 v).getD 0 := by
  simp [allPairsDist_def]

/-- Exact instrumented step count `(allPairsDist A).2`. -/
lemma allPairsDist_steps_eq {n : ℕ} (A : AdjListGraph n) :
    (allPairsDist A).2 = ∑ s : Fin n, (1 + (adjListBfs A s).2.2 + n) := by
  rw [allPairsDist_def, tabulateVec_steps, zero_add]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [tabulateVec_steps]
  simp only [add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-- On a connected graph `G` represented by `A`, `(allPairsDist A).1[s.1][v.1] = G.dist s v`. -/
theorem allPairsDist_eq {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (hG : G.Connected) (s v : Fin n) :
    (allPairsDist A).1[s.1][v.1] = G.dist s v := by
  simp [adjListBfs_dist_eq hA hG s v]

private lemma sum_adj_length_eq {n : ℕ} {A : AdjListGraph n}
    {G : SimpleGraph (Fin n)} [Fintype G.edgeSet] (hA : A.Represents G) :
    ∑ v : Fin n, (A.adj v).length = 2 * G.edgeFinset.card := by
  classical
  have hdeg : ∑ v : Fin n, (A.adj v).length = ∑ v : Fin n, G.degree v :=
    Finset.sum_congr rfl fun v _ ↦ hA.length_adj_eq_degree v
  rw [hdeg, G.sum_degrees_eq_twice_card_edges]
  congr 1
  simp only [SimpleGraph.edgeFinset_card]
  exact congrArg (@Fintype.card G.edgeSet) (Subsingleton.elim _ _)

private lemma two_mul_card_edges_le {n : ℕ} (G : SimpleGraph (Fin n))
    [Fintype G.edgeSet] :
    2 * G.edgeFinset.card ≤ n * G.edgeFinset.card := by
  by_cases hn : n ≤ 1
  · have h0 : G.edgeFinset.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v => exact G.ne_of_adj he (Fin.ext (by omega))
    simp [h0]
  · exact Nat.mul_le_mul_right _ (by omega)

/-- Total elementary steps of `allPairsDist A` are at most `2 * (n * (n + G.edgeFinset.card))`.
-/
theorem allPairsDist_steps_le {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    [Fintype G.edgeSet] (hA : A.Represents G) :
    (allPairsDist A).2 ≤ 2 * (n * (n + G.edgeFinset.card)) := by
  have hsum := sum_adj_length_eq hA
  rw [allPairsDist_steps_eq]
  calc
    ∑ s : Fin n, (1 + (adjListBfs A s).2.2 + n)
        ≤ ∑ _s : Fin n, 2 * (n + G.edgeFinset.card) := Finset.sum_le_sum fun s _ ↦ by
            have hnpos : 1 ≤ n := s.pos
            have hbfs := (adjListBfs_steps_le hA s).trans_eq hsum
            omega
    _ = 2 * (n * (n + G.edgeFinset.card)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

end AllPairsDist

/-! ### 2. Phase 2: Materialized Layer-`≥ i` $\mathsf{BFS}$ and `O(n^2 + m)` `blockTree` -/

section LayerGeBfs

/-- Subgraph adjacency list obtained by restricting `A` to vertices `x` with `i ≤ layer x`
and filtering neighbor lists to vertices `y` with `i ≤ layer y`. -/
def layerGeAdjList {n : ℕ} (A : AdjListGraph n) (layer : Fin n → ℕ) (i : ℕ) :
    AdjListGraph n where
  adj x :=
    if i ≤ layer x then (A.adj x).filter (fun y ↦ decide (i ≤ layer y)) else []

/-- Adjacency list of `layerGeAdjList A layer i` at vertex `x`. -/
@[simp]
lemma layerGeAdjList_adj {n : ℕ} (A : AdjListGraph n) (layer : Fin n → ℕ) (i : ℕ)
    (x : Fin n) :
    (layerGeAdjList A layer i).adj x =
      if i ≤ layer x then (A.adj x).filter (fun y ↦ decide (i ≤ layer y)) else [] := rfl

/-- Materializes `layerGeAdjList` into a `Vector (List (Fin n)) n` in one `O(n + m)` pass with
instrumented step count. -/
def filterLayerGeAdj {n : ℕ} (A : AdjListGraph n) (layerVec : Vector ℕ n) (i : ℕ)
    (steps : ℕ) : AdjListGraph n × ℕ :=
  let res := tabulateVec (fun x ↦
    if i ≤ layerVec[x.1] then
      filterSteps (fun y ↦ decide (i ≤ layerVec[y.1])) (A.adj x) 0
    else ([], 0)) steps
  (⟨fun x ↦ res.1[x.1]⟩, res.2)

private lemma filterLayerGeAdj_eq {n : ℕ} (A : AdjListGraph n) (layerVec : Vector ℕ n)
    (i steps : ℕ) :
    (filterLayerGeAdj A layerVec i steps).1 = layerGeAdjList A (fun y ↦ layerVec[y.1]) i := by
  dsimp only [filterLayerGeAdj]
  congr 1; funext x; rw [tabulateVec_get]
  by_cases hx : i ≤ layerVec[x.1]
  · simp [hx, (filterSteps_spec _ _ _).1]
  · simp [hx]

private lemma filterLayerGeAdj_steps_le {n : ℕ} (A : AdjListGraph n) (layerVec : Vector ℕ n)
    (i steps : ℕ) :
    (filterLayerGeAdj A layerVec i steps).2 ≤ steps + n + ∑ x : Fin n, (A.adj x).length := by
  dsimp only [filterLayerGeAdj]; rw [tabulateVec_steps]
  have hsum : ∑ x : Fin n,
      (1 + (if i ≤ layerVec[x.1] then
        filterSteps (fun y ↦ decide (i ≤ layerVec[y.1])) (A.adj x) 0 else ([], 0)).2) ≤
      ∑ x : Fin n, (1 + (A.adj x).length) := Finset.sum_le_sum fun x _ ↦ by
    split_ifs <;> [simpa using Nat.le_of_eq (filterSteps_spec _ _ 0).2; simp]
  have h1 : ∑ x : Fin n, (1 + (A.adj x).length) = n + ∑ x : Fin n, (A.adj x).length := by
    simp [Finset.sum_add_distrib]
  omega

/-- Simple graph on `Fin n` induced by vertices in layers `≥ i`. -/
def layerGeGraph {n : ℕ} (G : SimpleGraph (Fin n)) (layer : Fin n → ℕ) (i : ℕ) :
    SimpleGraph (Fin n) where
  Adj x y := i ≤ layer x ∧ i ≤ layer y ∧ G.Adj x y
  symm := { symm := fun _ _ ⟨hx, hy, hxy⟩ ↦ ⟨hy, hx, hxy.symm⟩ }
  loopless := { irrefl := fun _ ⟨_, _, hxx⟩ ↦ G.ne_of_adj hxx rfl }

/-- Adjacency characterization in `layerGeGraph`. -/
@[simp, grind =]
lemma layerGeGraph_adj {n : ℕ} {G : SimpleGraph (Fin n)} {layer : Fin n → ℕ} {i : ℕ}
    {x y : Fin n} :
    (layerGeGraph G layer i).Adj x y ↔ i ≤ layer x ∧ i ≤ layer y ∧ G.Adj x y := Iff.rfl

/-- If `A` represents `G`, then `layerGeAdjList A layer i` represents `layerGeGraph G layer i`.
-/
lemma layerGeAdjList_represents {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (layer : Fin n → ℕ) (i : ℕ) :
    (layerGeAdjList A layer i).Represents (layerGeGraph G layer i) := by
  rw [AdjListGraph.represents_iff]
  intro x
  by_cases hx : i ≤ layer x
  · refine ⟨?_, fun y ↦ ?_⟩
    · simp only [layerGeAdjList_adj, hx, ↓reduceIte]
      exact (hA.nodup x).filter _
    · simp only [layerGeAdjList_adj, hx, ↓reduceIte, List.mem_filter, decide_eq_true_eq,
        hA.mem_adj_iff, layerGeGraph_adj]
      tauto
  · simp [layerGeAdjList_adj, hx]

/-- Filtering to layers `≥ i` does not increase any vertex's adjacency-list length. -/
lemma layerGeAdjList_length_le {n : ℕ} (A : AdjListGraph n) (layer : Fin n → ℕ)
    (i : ℕ) (x : Fin n) :
    ((layerGeAdjList A layer i).adj x).length ≤ (A.adj x).length := by
  by_cases hx : i ≤ layer x
  · simp only [layerGeAdjList_adj, hx, ↓reduceIte]
    exact List.length_filter_le _ _
  · simp [layerGeAdjList_adj, hx]

/-- When `layer = fun v ↦ G.dist r v`, `layerEquiv G r (layer u) u v` holds if and only if
`u` and `v` lie in the same layer and are reachable in `layerGeGraph G layer (layer u)`. -/
theorem layerEquiv_iff_layerGeGraph_reachable {n : ℕ} (G : SimpleGraph (Fin n))
    (r : Fin n) (layer : Fin n → ℕ) (hlayer : layer = fun v ↦ G.dist r v)
    (u v : Fin n) :
    layerEquiv G r (layer u) u v ↔
      layer u = layer v ∧ (layerGeGraph G layer (layer u)).Reachable u v := by
  subst hlayer
  rw [layerEquiv_iff]
  simp only [vertexLayer_def, true_and]
  rw [eq_comm (a := G.dist r v)]
  refine and_congr_right fun _ ↦ ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨q⟩ ↦ ?_⟩
  · have hreach : ∀ {a c : Fin n} (p' : G.Walk a c),
        (∀ w ∈ p'.support, G.dist r u ≤ G.dist r w) →
        (layerGeGraph G (fun x ↦ G.dist r x) (G.dist r u)).Reachable a c := by
      intro a c p'
      induction p' with
      | nil => intro _; exact Reachable.refl _
      | @cons a b c hadj q ih =>
        intro hp'
        have hq := ih fun w hw ↦ hp' w (Walk.support_cons _ _ ▸ List.mem_cons_of_mem a hw)
        have hab : (layerGeGraph G (fun x ↦ G.dist r x) (G.dist r u)).Adj a b :=
          ⟨hp' a (Walk.support_cons _ _ ▸ List.mem_cons_self),
           hp' b (Walk.support_cons _ _ ▸ List.mem_cons_of_mem a q.start_mem_support), hadj⟩
        exact hab.reachable.trans hq
    exact hreach p hp
  · have hwalk : ∀ {a c : Fin n}, G.dist r u ≤ G.dist r a →
        (layerGeGraph G (fun x ↦ G.dist r x) (G.dist r u)).Walk a c →
        ∃ p : G.Walk a c, ∀ w ∈ p.support, G.dist r u ≤ G.dist r w := by
      intro a c ha q'
      induction q' with
      | nil => exact ⟨Walk.nil, fun w hw ↦ by
          rw [Walk.support_nil, List.mem_singleton] at hw; rw [hw]; exact ha⟩
      | @cons a b c hadj q'' ih =>
        obtain ⟨p, hp⟩ := ih hadj.2.1
        refine ⟨Walk.cons hadj.2.2 p, fun w hw ↦ ?_⟩
        rcases List.mem_cons.mp (Walk.support_cons _ _ ▸ hw) with rfl | hw
        · exact hadj.1
        · exact hp w hw
    exact hwalk le_rfl q

private lemma relaxNeighbors_reachable {n : ℕ} {G : SimpleGraph (Fin n)} {r u : Fin n}
    (hru : G.Reachable r u) (d : ℕ) (ws : List (Fin n)) (hws : ∀ w ∈ ws, G.Adj u w)
    (distMap : Fin n → Option ℕ)
    (hdist : ∀ x, (distMap x).isSome = true → G.Reachable r x) :
    let res := relaxNeighbors d ws distMap
    (∀ x ∈ res.1, G.Reachable r x) ∧ (∀ x, (res.2 x).isSome = true → G.Reachable r x) := by
  induction ws generalizing distMap with
  | nil => rw [relaxNeighbors_nil]; exact ⟨fun _ hx ↦ absurd hx List.not_mem_nil, hdist⟩
  | cons w ws ih =>
    have hrw := hru.trans (hws w List.mem_cons_self).reachable
    have hws' : ∀ z ∈ ws, G.Adj u z := fun z hz ↦ hws z (List.mem_cons_of_mem w hz)
    have hrel : relaxNeighbors d (w :: ws) distMap =
        match distMap w with
        | some _ => relaxNeighbors d ws distMap
        | none =>
          let res := relaxNeighbors d ws (Function.update distMap w (some d))
          (w :: res.1, res.2) := rfl
    cases hdw : distMap w with
    | some k => dsimp only; rw [hrel, hdw]; exact ih hws' distMap hdist
    | none =>
      have hdist' : ∀ x, (Function.update distMap w (some d) x).isSome = true →
          G.Reachable r x := fun x hx ↦ by
        by_cases hxw : x = w
        · subst hxw; exact hrw
        · rw [Function.update_of_ne hxw] at hx; exact hdist x hx
      obtain ⟨h1, h2⟩ := ih hws' (Function.update distMap w (some d)) hdist'
      dsimp only; rw [hrel, hdw]
      exact ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hrw) (h1 x), h2⟩

private lemma adjListBfsLoop_reachable {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (r : Fin n) (fuel : ℕ) :
    ∀ (queue : List (Fin n)) (distMap : Fin n → Option ℕ) (last : Fin n) (steps : ℕ),
      (∀ x ∈ queue, G.Reachable r x) →
      (∀ x, (distMap x).isSome = true → G.Reachable r x) →
      ∀ x, ((adjListBfsLoop A fuel queue distMap last steps).1 x).isSome = true →
        G.Reachable r x := by
  induction fuel with
  | zero =>
    intro _ distMap _ _ _ hdist x hx; rw [adjListBfsLoop_zero] at hx; exact hdist x hx
  | succ fuel ih =>
    intro queue distMap last steps hq hdist x hx
    cases queue with
    | nil => rw [adjListBfsLoop_nil] at hx; exact hdist x hx
    | cons u rest =>
      have hloop : adjListBfsLoop A (fuel + 1) (u :: rest) distMap last steps =
          adjListBfsLoop A fuel
            (rest ++ (relaxNeighbors ((distMap u).getD 0 + 1) (A.adj u) distMap).1)
            (relaxNeighbors ((distMap u).getD 0 + 1) (A.adj u) distMap).2
            u (steps + (A.adj u).length) := rfl
      rw [hloop] at hx
      obtain ⟨h1, h2⟩ := relaxNeighbors_reachable (hq u List.mem_cons_self)
        ((distMap u).getD 0 + 1) (A.adj u) (fun w hw ↦ (hA.mem_adj_iff u w).mp hw) distMap hdist
      exact ih _ _ _ _ (fun z hz ↦ (List.mem_append.mp hz).elim
        (fun h ↦ hq z (List.mem_cons_of_mem u h)) (h1 z)) h2 x hx

/-- Reachability characterization of `SimpleGraph.adjListBfs`: vertex `v` is visited
(`isSome = true`) if and only if `v` is reachable from `r` in `G`. -/
theorem adjListBfs_isSome_iff_reachable {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (r v : Fin n) :
    ((adjListBfs A r).1 v).isSome = true ↔ G.Reachable r v := by
  refine ⟨fun hv ↦ ?_, fun hr ↦ ?_⟩
  · rw [adjListBfs_def] at hv
    refine adjListBfsLoop_reachable hA r n [r] (Function.update (fun _ ↦ none) r (some 0)) r 0
      (fun x hx ↦ ?_) (fun x hx ↦ ?_) v hv
    · simp only [List.mem_singleton] at hx; rw [hx]
    · by_cases hxr : x = r
      · rw [hxr]
      · rw [Function.update_of_ne hxr] at hx; simp at hx
  · rw [adjListBfs_dist_eq_of_reachable hA hr]; rfl

/-- Runs layer-`≥ i` $\mathsf{BFS}$ once per vertex `u : Fin n` and materializes the `n × n`
same-block Boolean table together with the instrumented step count. -/
def computeSameBlockTable {n : ℕ} (A : AdjListGraph n) (layerVec : Vector ℕ n) (steps : ℕ) :
    Vector (Vector Bool n) n × ℕ :=
  tabulateVec (fun u ↦
    let lu := layerVec[u.1]
    let geAdj := filterLayerGeAdj A layerVec lu 0
    let bfs := adjListBfs geAdj.1 u
    let row := tabulateVec (fun v ↦ (decide (lu = layerVec[v.1]) && (bfs.1 v).isSome, 0))
      (geAdj.2 + bfs.2.2)
    (row.1, row.2)) steps

/-- Correctness of the materialized `computeSameBlockTable` entries. -/
theorem computeSameBlockTable_get {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (r : Fin n) (layerVec : Vector ℕ n)
    (hlayer : (fun v ↦ layerVec[v.1]) = fun v ↦ G.dist r v) (steps : ℕ) (u v : Fin n) :
    (computeSameBlockTable A layerVec steps).1[u.1][v.1] = true ↔ blockRel G r u v := by
  dsimp only [computeSameBlockTable]
  rw [tabulateVec_get, tabulateVec_get, filterLayerGeAdj_eq, Bool.and_eq_true, decide_eq_true_eq,
    adjListBfs_isSome_iff_reachable (layerGeAdjList_represents hA (fun y ↦ layerVec[y.1]) _),
    ← layerEquiv_iff_layerGeGraph_reachable G r (fun y ↦ layerVec[y.1]) hlayer u v, blockRel_iff]
  refine ⟨fun h ↦ ⟨layerVec[u.1], h⟩, fun ⟨i, hi⟩ ↦ ?_⟩
  have hlu : layerVec[u.1] = i := by
    have := congrFun hlayer u; rw [this]; exact (layerEquiv_iff.mp hi).1
  rwa [hlu]

/-- Exact `O(n(n + m))` instrumented step-count bound for `computeSameBlockTable`. -/
theorem computeSameBlockTable_steps_le {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    [Fintype G.edgeSet] (hA : A.Represents G) (layerVec : Vector ℕ n) (steps : ℕ) :
    (computeSameBlockTable A layerVec steps).2 ≤ steps + 4 * (n * (n + G.edgeFinset.card)) := by
  have hsum := sum_adj_length_eq hA
  dsimp only [computeSameBlockTable]; rw [tabulateVec_steps]
  calc
    steps + ∑ u : Fin n, (1 + (tabulateVec _ _).2)
        ≤ steps + ∑ _u : Fin n, 4 * (n + G.edgeFinset.card) :=
          Nat.add_le_add_left (Finset.sum_le_sum fun u _ ↦ by
            rw [tabulateVec_steps]
            simp only [add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one]
            have h1 := filterLayerGeAdj_steps_le A layerVec layerVec[u.1] 0
            rw [zero_add, hsum] at h1
            have hrep_ge := layerGeAdjList_represents hA (fun y ↦ layerVec[y.1]) layerVec[u.1]
            rw [← filterLayerGeAdj_eq A layerVec layerVec[u.1] 0] at hrep_ge
            have h2 := adjListBfs_steps_le hrep_ge u
            have h3 : ∑ x : Fin n, ((filterLayerGeAdj A layerVec layerVec[u.1] 0).1.adj x).length ≤
                ∑ x : Fin n, (A.adj x).length := Finset.sum_le_sum fun x _ ↦ by
              rw [filterLayerGeAdj_eq]
              exact layerGeAdjList_length_le A (fun y ↦ layerVec[y.1]) _ x
            rw [hsum] at h3
            have hnpos : 1 ≤ n := u.pos
            omega) steps
    _ = steps + 4 * (n * (n + G.edgeFinset.card)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

end LayerGeBfs

/-! ### 3. Block Indexing, `O(n^2 + m)` `blockTree`, and `O(n^2)` Compactness -/

section BlockPartitionAndCompact

/-- Populates an inverse map `repsVec[i] ↦ some i` into a preallocated `Vector` in `m₀` steps.
-/
def buildIdxMapLoop {n k : ℕ} (repsVec : Vector (Fin n) k) :
    ∀ (i : ℕ), i ≤ k → Vector (Option (Fin k)) n → ℕ → Vector (Option (Fin k)) n × ℕ
  | 0, _, m, steps => (m, steps)
  | i + 1, hi, m, steps =>
    let prev := buildIdxMapLoop repsVec i (Nat.le_of_succ_le hi) m steps
    (prev.1.set repsVec[i].1 (some ⟨i, hi⟩), prev.2 + 1)

private lemma buildIdxMapLoop_spec {n k : ℕ} (repsVec : Vector (Fin n) k)
    (hinj : ∀ ⦃i j : Fin k⦄, repsVec[i.1] = repsVec[j.1] → i = j) :
    ∀ (m₀ : ℕ) (hm₀ : m₀ ≤ k) (vec : Vector (Option (Fin k)) n) (steps : ℕ),
      (∀ w : Fin n, ∀ i : Fin k, vec[w.1] = some i → repsVec[i.1] = w) →
      let res := buildIdxMapLoop repsVec m₀ hm₀ vec steps
      (∀ b : Fin k, b.1 < m₀ → res.1[repsVec[b.1].1] = some b) ∧
      (∀ w : Fin n, ∀ b : Fin k, res.1[w.1] = some b → repsVec[b.1] = w) ∧
      res.2 = steps + m₀
  | 0, _, vec, steps, h1 =>
    ⟨fun _ hb ↦ absurd hb (Nat.not_lt_zero _), fun w b hwb ↦ h1 w b hwb,
      by simp [buildIdxMapLoop]⟩
  | m₀ + 1, hm₀, vec, steps, h1 => by
    obtain ⟨ih2, ih3, ih4⟩ := buildIdxMapLoop_spec repsVec hinj m₀ (Nat.le_of_succ_le hm₀)
      vec steps h1
    dsimp only [buildIdxMapLoop]
    refine ⟨fun b hb ↦ ?_, fun w b hwb ↦ ?_, by rw [ih4]; omega⟩
    · by_cases hbm : b.1 = m₀
      · have hbeq : b = ⟨m₀, hm₀⟩ := Fin.ext hbm
        subst hbeq; rw [Vector.getElem_set_self]
      · have hlt : b.1 < m₀ := by omega
        have hne : repsVec[m₀].1 ≠ repsVec[b.1].1 := fun heq ↦
          hbm (congrArg Fin.val (hinj (i := ⟨m₀, hm₀⟩) (j := b) (Fin.ext heq)).symm)
        rw [Vector.getElem_set_ne (repsVec[m₀].isLt) (repsVec[b.1].isLt) hne]
        exact ih2 b hlt
    · by_cases hw : repsVec[m₀].1 = w.1
      · obtain rfl : w = repsVec[m₀] := Fin.ext hw.symm
        rw [Vector.getElem_set_self, Option.some.injEq] at hwb
        subst hwb; rfl
      · rw [Vector.getElem_set_ne (repsVec[m₀].isLt) w.isLt hw] at hwb
        exact ih3 w b hwb

/-- Marks all neighbor blocks of vertices in `blkVerts` into a `Vector Bool k` scratchpad row
and returns the sorted neighbor list of block `b` together with instrumented steps. -/
def buildBlockTreeRow {n k : ℕ} (A : AdjListGraph n) (blockIdxVec : Vector (Fin k) n)
    (blkVerts : List (Fin n)) (b : Fin k) : List (Fin k) × ℕ :=
  let row0 := replicateVecSteps k false 0
  let marked := listFoldSteps (fun row u ↦
    listFoldSteps (fun r' v ↦
      let bv := blockIdxVec[v.1]
      if bv ≠ b then (r'.set bv.1 true, 0) else (r', 0)) (A.adj u) row 0)
    blkVerts row0.1 row0.2
  filterSteps (fun b' ↦ marked.1[b'.1]) (List.finRange k) marked.2

/-- Groups vertices into `Vector (List (Fin n)) k`, then computes each block `b`'s sorted
neighbor list in `blockTreeAdj` using a single `Vector Bool k` mark array in `O(k^2 + n + m)`
total steps. -/
def buildBlockTreeAdj {n k : ℕ} (A : AdjListGraph n) (blockIdxVec : Vector (Fin k) n)
    (steps : ℕ) : AdjListGraph k × ℕ :=
  let vertsRes := groupByKeyVec (fun u ↦ some blockIdxVec[u.1]) (List.finRange n) steps
  let adjRes := tabulateVec (fun b : Fin k ↦ buildBlockTreeRow A blockIdxVec vertsRes.1[b.1] b)
    vertsRes.2
  (⟨fun b ↦ adjRes.1[b.1]⟩, adjRes.2)

private lemma markRow_edges_spec {n k : ℕ} (blockIdxVec : Vector (Fin k) n) (b : Fin k) :
    ∀ (vs : List (Fin n)) (row : Vector Bool k) (steps : ℕ),
      let res := listFoldSteps (fun r' v ↦
        let bv := blockIdxVec[v.1]
        if bv ≠ b then (r'.set bv.1 true, 0) else (r', 0)) vs row steps
      (∀ b' : Fin k, res.1[b'.1] = true ↔
        row[b'.1] = true ∨ (b' ≠ b ∧ ∃ v ∈ vs, blockIdxVec[v.1] = b')) ∧
      res.2 = steps + vs.length
  | [], row, steps => by simp [listFoldSteps]
  | v :: vs, row, steps => by
    dsimp only [listFoldSteps]
    by_cases hne : blockIdxVec[v.1] ≠ b
    · rw [ite_eq_left hne]
      obtain ⟨h1, h2⟩ := markRow_edges_spec blockIdxVec b vs (row.set blockIdxVec[v.1].1 true)
        (steps + (1 + 0))
      refine ⟨fun b' ↦ (h1 b').trans ?_, by rw [h2]; simp only [List.length_cons]; omega⟩
      by_cases hbb' : blockIdxVec[v.1].1 = b'.1
      · have hbeq : b' = blockIdxVec[v.1] := (Fin.ext hbb').symm
        rw [hbeq, Vector.getElem_set_self]
        simp [hne]
      · rw [Vector.getElem_set_ne (blockIdxVec[v.1].isLt) b'.isLt hbb']
        simp only [List.mem_cons]
        exact ⟨fun h ↦ h.imp id fun ⟨hb', w, hw, hbw⟩ ↦ ⟨hb', w, Or.inr hw, hbw⟩,
          fun h ↦ h.imp id fun ⟨hb', w, hw, hbw⟩ ↦
            ⟨hb', w, hw.elim (fun hwe ↦ absurd (by subst hwe; exact congrArg Fin.val hbw) hbb') id,
              hbw⟩⟩
    · rw [ite_eq_right hne]
      have hbv : blockIdxVec[v.1] = b := of_not_not hne
      obtain ⟨h1, h2⟩ := markRow_edges_spec blockIdxVec b vs row (steps + (1 + 0))
      refine ⟨fun b' ↦ (h1 b').trans ?_, by rw [h2]; simp only [List.length_cons]; omega⟩
      simp only [List.mem_cons]
      refine ⟨fun h ↦ h.imp id fun ⟨hb', w, hw, hbw⟩ ↦ ⟨hb', w, Or.inr hw, hbw⟩,
        fun h ↦ h.imp id fun ⟨hb', w, hw, hbw⟩ ↦ ⟨hb', w, ?_, hbw⟩⟩
      rcases hw with rfl | hw
      · exact absurd (hbv.symm.trans hbw).symm hb'
      · exact hw

private lemma markRow_verts_spec {n k : ℕ} (A : AdjListGraph n) (blockIdxVec : Vector (Fin k) n)
    (b : Fin k) :
    ∀ (us : List (Fin n)) (row : Vector Bool k) (steps : ℕ),
      let res := listFoldSteps (fun row u ↦
        listFoldSteps (fun r' v ↦
          let bv := blockIdxVec[v.1]
          if bv ≠ b then (r'.set bv.1 true, 0) else (r', 0)) (A.adj u) row 0) us row steps
      (∀ b' : Fin k, res.1[b'.1] = true ↔
        row[b'.1] = true ∨ (b' ≠ b ∧ ∃ u ∈ us, ∃ v ∈ A.adj u, blockIdxVec[v.1] = b')) ∧
      res.2 = steps + (us.map fun u ↦ 1 + (A.adj u).length).sum
  | [], row, steps => by simp [listFoldSteps]
  | u :: us, row, steps => by
    dsimp only [listFoldSteps]
    obtain ⟨h1, h2⟩ := markRow_edges_spec blockIdxVec b (A.adj u) row 0
    set mid := listFoldSteps _ (A.adj u) row 0
    obtain ⟨ih1, ih2⟩ := markRow_verts_spec A blockIdxVec b us mid.1 (steps + (1 + mid.2))
    refine ⟨fun b' ↦ (ih1 b').trans ?_, ?_⟩
    · rw [h1 b']
      simp only [List.mem_cons]
      refine ⟨?_, ?_⟩
      · rintro ((hr | ⟨hb', v, hv, hbv⟩) | ⟨hb', x, hx, v, hv, hbv⟩)
        · exact Or.inl hr
        · exact Or.inr ⟨hb', u, Or.inl rfl, v, hv, hbv⟩
        · exact Or.inr ⟨hb', x, Or.inr hx, v, hv, hbv⟩
      · rintro (hr | ⟨hb', x, rfl | hx, v, hv, hbv⟩)
        · exact Or.inl (Or.inl hr)
        · exact Or.inl (Or.inr ⟨hb', v, hv, hbv⟩)
        · exact Or.inr ⟨hb', x, hx, v, hv, hbv⟩
    · rw [ih2, h2, zero_add, List.map_cons, List.sum_cons]; omega

private lemma buildBlockTreeRow_spec {n k : ℕ} (A : AdjListGraph n)
    (blockIdxVec : Vector (Fin k) n) (blkVerts : List (Fin n)) (b : Fin k) :
    (buildBlockTreeRow A blockIdxVec blkVerts b).1.Nodup ∧
      (∀ b' : Fin k, b' ∈ (buildBlockTreeRow A blockIdxVec blkVerts b).1 ↔
        b' ≠ b ∧ ∃ u ∈ blkVerts, ∃ v ∈ A.adj u, blockIdxVec[v.1] = b') ∧
      (buildBlockTreeRow A blockIdxVec blkVerts b).2 =
        2 * k + (blkVerts.map fun u ↦ 1 + (A.adj u).length).sum := by
  dsimp only [buildBlockTreeRow]
  have hf := filterSteps_spec
    (fun b' : Fin k ↦ (listFoldSteps (fun row u ↦
      listFoldSteps (fun r' v ↦
        let bv := blockIdxVec[v.1]
        if bv ≠ b then (r'.set bv.1 true, 0) else (r', 0)) (A.adj u) row 0)
      blkVerts (replicateVecSteps k false 0).1 (replicateVecSteps k false 0).2).1[b'.1])
    (List.finRange k)
    (listFoldSteps (fun row u ↦
      listFoldSteps (fun r' v ↦
        let bv := blockIdxVec[v.1]
        if bv ≠ b then (r'.set bv.1 true, 0) else (r', 0)) (A.adj u) row 0)
      blkVerts (replicateVecSteps k false 0).1 (replicateVecSteps k false 0).2).2
  have hm := markRow_verts_spec A blockIdxVec b blkVerts
    (replicateVecSteps k false 0).1 (replicateVecSteps k false 0).2
  rw [hf.1]
  refine ⟨(List.nodup_finRange k).filter _, fun b' ↦ ?_, ?_⟩
  · simp only [List.mem_filter, List.mem_finRange, true_and]
    rw [hm.1 b', replicateVecSteps_get]
    simp only [Bool.false_eq_true, false_or]
  · rw [hf.2, hm.2, replicateVecSteps_steps, List.length_finRange, zero_add]
    omega

private lemma buildBlockTreeAdj_spec {n k : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (r : Fin n) (e : Block G r ≃ Fin k)
    (blockIdxVec : Vector (Fin k) n) (hidx : ∀ u : Fin n, e (blockOf G r u) = blockIdxVec[u.1])
    (steps : ℕ) :
    (buildBlockTreeAdj A blockIdxVec steps).1.Represents ((blockTree G r).comap e.symm) ∧
      (buildBlockTreeAdj A blockIdxVec steps).2 ≤
        steps + k + n + (k + 2 * (k * k) + n + ∑ u : Fin n, (A.adj u).length) := by
  dsimp only [buildBlockTreeAdj]
  set vertsRes := groupByKeyVec (fun u : Fin n ↦ some blockIdxVec[u.1]) (List.finRange n) steps
  obtain ⟨hbv_eq, hbv_steps⟩ := groupByKeyVec_spec (fun u : Fin n ↦ some blockIdxVec[u.1])
    (List.finRange n) steps
  have hbv_spec := groupByKeyAux_spec (fun u : Fin n ↦ some blockIdxVec[u.1]) (List.finRange n)
    (fun _ ↦ []) (List.nodup_finRange n) (fun _ ↦ ⟨List.nodup_nil, fun _ _ ↦ List.not_mem_nil⟩)
  have hrep : (⟨fun b ↦ (tabulateVec (fun b : Fin k ↦
      buildBlockTreeRow A blockIdxVec vertsRes.1[b.1] b) vertsRes.2).1[b.1]⟩ :
      AdjListGraph k).Represents ((blockTree G r).comap e.symm) := by
    rw [AdjListGraph.represents_iff]; intro b
    dsimp only
    rw [tabulateVec_get]
    have hrow := buildBlockTreeRow_spec A blockIdxVec vertsRes.1[b.1] b
    refine ⟨hrow.1, fun b' ↦ ?_⟩
    rw [hrow.2.1 b', comap_adj, blockTree_adj_iff]
    have hmem_b : ∀ u : Fin n, u ∈ vertsRes.1[b.1] ↔ u ∈ blockSupport G r (e.symm b) := fun u ↦ by
      change u ∈ (groupByKeyVec (fun x : Fin n ↦ some blockIdxVec[x.1])
          (List.finRange n) steps).1[b.1] ↔ _
      rw [hbv_eq b, (hbv_spec b).2 u]
      simp only [List.not_mem_nil, List.mem_finRange, true_and, false_or, Option.some.injEq,
        mem_blockSupport_iff, ← hidx u]
      exact ⟨fun h ↦ by rw [← h, e.symm_apply_apply], fun h ↦ by rw [h, e.apply_symm_apply]⟩
    refine ⟨fun ⟨hb', u, hu, v, hv, hbv⟩ ↦ ⟨fun heq ↦ hb' (e.symm.injective heq).symm, u,
        (hmem_b u).mp hu, v, ?_, (hA.mem_adj_iff u v).mp hv⟩,
      fun ⟨hne, u, hu, v, hv, huv⟩ ↦ ⟨fun heq ↦ hne (congrArg e.symm heq).symm, u,
        (hmem_b u).mpr hu, v, (hA.mem_adj_iff u v).mpr huv, ?_⟩⟩
    · rw [mem_blockSupport_iff, ← hbv, ← hidx v, e.symm_apply_apply]
    · rw [mem_blockSupport_iff] at hv; rw [← hidx v, hv, e.apply_symm_apply]
  refine ⟨hrep, ?_⟩
  rw [tabulateVec_steps, hbv_steps]
  have hsum_rows : ∑ b : Fin k, (1 + (buildBlockTreeRow A blockIdxVec vertsRes.1[b.1] b).2) =
      k + 2 * (k * k) + ∑ b : Fin k, ((groupByKeyAux (fun u : Fin n ↦ some blockIdxVec[u.1])
        (List.finRange n) (fun _ ↦ []) b).map fun u ↦ 1 + (A.adj u).length).sum := by
    have hpt : ∀ b : Fin k, (1 + (buildBlockTreeRow A blockIdxVec vertsRes.1[b.1] b).2) =
        1 + 2 * k + ((groupByKeyAux (fun u : Fin n ↦ some blockIdxVec[u.1])
          (List.finRange n) (fun _ ↦ []) b).map fun u ↦ 1 + (A.adj u).length).sum := fun b ↦ by
      rw [(buildBlockTreeRow_spec A blockIdxVec _ b).2.2, hbv_eq b]; omega
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    ring
  rw [hsum_rows, List.length_finRange]
  have hmap := groupByKeyAux_sum_map (fun u : Fin n ↦ some blockIdxVec[u.1])
    (fun u ↦ 1 + (A.adj u).length) (List.finRange n) (fun _ ↦ [])
  simp only [List.map_nil, List.sum_nil, Finset.sum_const_zero, zero_add] at hmap
  have hrhs : ((List.finRange n).map fun u ↦ 1 + (A.adj u).length).sum =
      n + ∑ u : Fin n, (A.adj u).length := by
    rw [← Fin.sum_univ_def (fun u : Fin n ↦ 1 + (A.adj u).length), Finset.sum_add_distrib]
    simp
  omega

/-- Scans `vs` to accumulate the maximum distance entry in `distRow` over entries where
`sameRow[v.1] = true`, returning `(maxDist, steps)`. -/
def listMaxDistSteps {n : ℕ} (sameRow : Vector Bool n) (distRow : Vector ℕ n) :
    List (Fin n) → ℕ → ℕ → ℕ × ℕ
  | [], acc, steps => (acc, steps)
  | v :: vs, acc, steps =>
    listMaxDistSteps sameRow distRow vs
      (if sameRow[v.1] then max acc distRow[v.1] else acc) (steps + 1)

private lemma listMaxDistSteps_spec {n : ℕ} (sameRow : Vector Bool n) (distRow : Vector ℕ n)
    (d : ℕ) :
    ∀ (vs : List (Fin n)) (acc steps : ℕ),
      ((listMaxDistSteps sameRow distRow vs acc steps).1 ≤ d ↔
        acc ≤ d ∧ ∀ v ∈ vs, sameRow[v.1] = true → distRow[v.1] ≤ d) ∧
      (listMaxDistSteps sameRow distRow vs acc steps).2 = steps + vs.length
  | [], acc, steps => by simp [listMaxDistSteps]
  | w :: ws, acc, steps => by
    obtain ⟨h1, h2⟩ := listMaxDistSteps_spec sameRow distRow d ws
      (if sameRow[w.1] then max acc distRow[w.1] else acc) (steps + 1)
    dsimp only [listMaxDistSteps]
    refine ⟨?_, by rw [h2]; simp only [List.length_cons]; omega⟩
    rw [h1]
    cases hw : sameRow[w.1]
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨hacc, hall⟩ ↦ ⟨hacc, fun hbad ↦ by simp [hw] at hbad, hall⟩,
        fun ⟨hacc, _, hall⟩ ↦ ⟨hacc, hall⟩⟩
    · simp only [↓reduceIte, max_le_iff, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨⟨hacc, hdw⟩, hall⟩ ↦ ⟨hacc, fun _ ↦ hdw, hall⟩,
        fun ⟨hacc, hdw, hall⟩ ↦ ⟨⟨hacc, hdw hw⟩, hall⟩⟩

private lemma compactFold_spec {n k : ℕ} (blockIdxVec : Vector (Fin k) n) (vertOk : Fin n → Bool) :
    ∀ (us : List (Fin n)) (vec : Vector Bool k) (steps : ℕ),
      let res := listFoldSteps (fun v u ↦
        if vertOk u then (v, 0) else (v.set blockIdxVec[u.1].1 false, 0)) us vec steps
      (∀ b : Fin k, res.1[b.1] = true ↔
        vec[b.1] = true ∧ ∀ u ∈ us, blockIdxVec[u.1] = b → vertOk u = true) ∧
      res.2 = steps + us.length
  | [], vec, steps => by simp [listFoldSteps]
  | u :: us, vec, steps => by
    dsimp only [listFoldSteps]
    by_cases hu : vertOk u = true
    · rw [ite_eq_left hu]
      obtain ⟨h1, h2⟩ := compactFold_spec blockIdxVec vertOk us vec (steps + (1 + 0))
      refine ⟨fun b ↦ (h1 b).trans ?_, by rw [h2]; simp only [List.length_cons]; omega⟩
      simp [hu]
    · rw [ite_eq_right hu]
      have huf : vertOk u = false := Bool.eq_false_iff.mpr hu
      obtain ⟨h1, h2⟩ := compactFold_spec blockIdxVec vertOk us
        (vec.set blockIdxVec[u.1].1 false) (steps + (1 + 0))
      refine ⟨fun b ↦ (h1 b).trans ?_, by rw [h2]; simp only [List.length_cons]; omega⟩
      by_cases hbu : blockIdxVec[u.1] = b
      · subst hbu; simp [Vector.getElem_set_self, huf]
      · have hne : blockIdxVec[u.1].1 ≠ b.1 := fun h ↦ hbu (Fin.ext h)
        rw [Vector.getElem_set_ne (blockIdxVec[u.1].isLt) b.isLt hne]
        simp only [List.mem_cons]
        exact ⟨fun ⟨hv, hall⟩ ↦ ⟨hv, fun w hw hbw ↦ by
            rcases hw with rfl | hw
            · exact absurd hbw hbu
            · exact hall w hw hbw⟩,
          fun ⟨hv, hall⟩ ↦ ⟨hv, fun w hw hbw ↦ hall w (Or.inr hw) hbw⟩⟩

/-- Output bundle of Phases 1–3 computing the block partition, `blockTree` adjacency list,
`d`-compactness flags, and total instrumented elementary step count. -/
structure ComputableBlockData (n : ℕ) where
  /-- Number of blocks of the rooted $\mathsf{BFS}$-layering. -/
  numBlocks : ℕ
  /-- Block index assigned to each vertex `u : Fin n`. -/
  blockIdx : Fin n → Fin numBlocks
  /-- Canonical representative vertex in `Fin n` for each block index. -/
  repVertex : Fin numBlocks → Fin n
  /-- Adjacency-list representation of `blockTree G r` on `Fin numBlocks`. -/
  blockTreeAdj : AdjListGraph numBlocks
  /-- Boolean indicator of whether each block is `d`-compact. -/
  isCompact : Fin numBlocks → Bool
  /-- Total instrumented elementary step count across Phases 1–3. -/
  steps : ℕ

/-- Builds `ComputableBlockData n` from precomputed `distMat`, `sameBlkMat`, `repOfVert`, and
nonempty `reps` list while threading `steps` through indexing, `O(n^2 + m)` `blockTreeAdj`
construction, and `O(n^2)` compactness recognition. -/
def buildBlockDataCore {n : ℕ} (A : AdjListGraph n) (d : ℕ)
    (distMat : Vector (Vector ℕ n) n) (sameBlkMat : Vector (Vector Bool n) n)
    (repOfVert : Vector (Fin n) n) (reps : List (Fin n)) (hpos : 0 < reps.length)
    (steps : ℕ) : ComputableBlockData n :=
  let repsVecRes := listToVectorSteps reps steps
  let repsVec := repsVecRes.1
  let k := reps.length
  let initMap := replicateVecSteps n (none : Option (Fin k)) repsVecRes.2
  let idxMapRes := buildIdxMapLoop repsVec k le_rfl initMap.1 initMap.2
  let blockIdxRes := tabulateVec (fun u : Fin n ↦
    ((idxMapRes.1[repOfVert[u.1].1]).getD ⟨0, hpos⟩, 0)) idxMapRes.2
  let treeRes := buildBlockTreeAdj A blockIdxRes.1 blockIdxRes.2
  let vertMaxRes := tabulateVec (fun u : Fin n ↦
    listMaxDistSteps sameBlkMat[u.1] distMat[u.1] (List.finRange n) 0 0) treeRes.2
  let compInit := replicateVecSteps k true vertMaxRes.2
  let compRes := listFoldSteps (fun vec u ↦
    if decide (vertMaxRes.1[u.1] ≤ d) then (vec, 0)
    else (vec.set blockIdxRes.1[u.1].1 false, 0)) (List.finRange n) compInit.1 compInit.2
  { numBlocks := k
    blockIdx := fun u ↦ blockIdxRes.1[u.1]
    repVertex := fun b ↦ repsVec[b.1]
    blockTreeAdj := treeRes.1
    isCompact := fun b ↦ compRes.1[b.1]
    steps := compRes.2 }

/-- Computes `ComputableBlockData n` from an adjacency-list graph `A`, root `r`, and
diameter threshold `d` via materialized APSP, materialized layer-`≥ i` $\mathsf{BFS}$,
`O(n^2 + m)` block-tree construction, and `O(n^2)` pairwise compactness recognition. -/
def computeBlockData {n : ℕ} (A : AdjListGraph n) (r : Fin n) (d : ℕ) :
    ComputableBlockData n :=
  let ap := allPairsDist A
  let distMat := ap.1
  let layerVec := distMat[r.1]
  let sbRes := computeSameBlockTable A layerVec ap.2
  let sameBlkMat := sbRes.1
  let repRes := tabulateVec (fun u ↦
    let res := findSteps (fun v ↦ sameBlkMat[u.1][v.1]) (List.finRange n) 0
    (res.1.getD u, res.2)) sbRes.2
  let repOfVert := repRes.1
  let repsRes := filterSteps (fun u : Fin n ↦ decide (repOfVert[u.1] = u)) (List.finRange n)
    repRes.2
  let reps := repsRes.1
  if hpos : 0 < reps.length then
    buildBlockDataCore A d distMat sameBlkMat repOfVert reps hpos repsRes.2
  else
    { numBlocks := 1
      blockIdx := fun _ ↦ 0
      repVertex := fun _ ↦ r
      blockTreeAdj := ⟨fun _ ↦ []⟩
      isCompact := fun _ ↦ true
      steps := repsRes.2 }

private lemma buildBlockDataCore_spec {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    [Fintype G.edgeSet] (hA : A.Represents G) (hG : G.Connected) (r : Fin n) (d : ℕ)
    (distMat : Vector (Vector ℕ n) n) (sameBlkMat : Vector (Vector Bool n) n)
    (repOfVert : Vector (Fin n) n) (reps : List (Fin n)) (hpos : 0 < reps.length)
    (steps : ℕ)
    (hdist : ∀ u v : Fin n, distMat[u.1][v.1] = G.dist u v)
    (hsame : ∀ u v : Fin n, sameBlkMat[u.1][v.1] = true ↔ blockRel G r u v)
    (hrep_rel : ∀ u : Fin n, blockRel G r u repOfVert[u.1])
    (hrep_of_rel : ∀ {u v : Fin n}, blockRel G r u v → repOfVert[u.1] = repOfVert[v.1])
    (hreps_nd : reps.Nodup) (hreps_len : reps.length ≤ n)
    (hreps_rep : ∀ w ∈ reps, repOfVert[w.1] = w)
    (hmem_reps : ∀ u : Fin n, repOfVert[u.1] ∈ reps) :
    let data := buildBlockDataCore A d distMat sameBlkMat repOfVert reps hpos steps
    ∃ e : Block G r ≃ Fin data.numBlocks,
      (∀ u : Fin n, e (blockOf G r u) = data.blockIdx u) ∧
      (∀ b : Fin data.numBlocks, e.symm b = blockOf G r (data.repVertex b)) ∧
      data.blockTreeAdj.Represents ((blockTree G r).comap e.symm) ∧
      (∀ b : Fin data.numBlocks,
        data.isCompact b = true ↔ IsCompactBlock G r d (e.symm b)) ∧
      data.numBlocks ≤ n ∧
      data.steps ≤ steps + 11 * n + 3 * (n * n) + 2 * G.edgeFinset.card := by
  dsimp only [buildBlockDataCore]
  set repsVecRes := listToVectorSteps reps steps
  set repsVec := repsVecRes.1
  have hrepsVec : ∀ b : Fin reps.length, repsVec[b.1] = reps[b.1] :=
    (listToVectorSteps_spec reps steps).1
  have hreps_rep' : ∀ b : Fin reps.length, repOfVert[repsVec[b.1].1] = repsVec[b.1] := fun b ↦ by
    have hmem : reps[b.1] ∈ reps := List.getElem_mem b.isLt
    have heq := hreps_rep reps[b.1] hmem
    have hcongr := congrArg (fun x : Fin n ↦ repOfVert[x.1]) (hrepsVec b)
    exact hcongr.trans (heq.trans (hrepsVec b).symm)
  have hinj : ∀ ⦃i j : Fin reps.length⦄, repsVec[i.1] = repsVec[j.1] → i = j := fun i j hij ↦ by
    rw [hrepsVec i, hrepsVec j] at hij
    exact Fin.ext ((hreps_nd.getElem_inj_iff).mp hij)
  set initMap := replicateVecSteps n (none : Option (Fin reps.length)) repsVecRes.2
  set idxMapRes := buildIdxMapLoop repsVec reps.length le_rfl initMap.1 initMap.2
  have hidx_spec := buildIdxMapLoop_spec repsVec hinj reps.length le_rfl initMap.1 initMap.2
    (fun w i hi ↦ by simp [initMap] at hi)
  set blockIdxRes := tabulateVec (fun u : Fin n ↦
    ((idxMapRes.1[repOfVert[u.1].1]).getD ⟨0, hpos⟩, 0)) idxMapRes.2
  have hblockIdx_get : ∀ u : Fin n, repsVec[blockIdxRes.1[u.1].1] = repOfVert[u.1] := fun u ↦ by
    obtain ⟨j, hj, hget_j⟩ := List.mem_iff_getElem.mp (hmem_reps u)
    have hm := hidx_spec.1 ⟨j, hj⟩ hj
    have hcongr : idxMapRes.1[repOfVert[u.1].1] = idxMapRes.1[repsVec[j].1] :=
      congrArg (fun x : Fin n ↦ idxMapRes.1[x.1]) (hget_j.symm.trans (hrepsVec ⟨j, hj⟩).symm)
    have hm' : idxMapRes.1[repOfVert[u.1].1] = some ⟨j, hj⟩ := hcongr.trans hm
    have hget : blockIdxRes.1[u.1] = ⟨j, hj⟩ := by
      dsimp only [blockIdxRes]; rw [tabulateVec_get, hm']; rfl
    exact (congrArg (fun b : Fin reps.length ↦ repsVec[b.1]) hget).trans
      ((hrepsVec ⟨j, hj⟩).trans hget_j)
  have hblockIdx_rel : ∀ u v : Fin n,
      blockIdxRes.1[u.1] = blockIdxRes.1[v.1] ↔ blockRel G r u v := fun u v ↦ by
    refine ⟨fun heq ↦ ?_, fun huv ↦ ?_⟩
    · have hr := congrArg (fun b : Fin reps.length ↦ repsVec[b.1]) heq
      rw [hblockIdx_get u, hblockIdx_get v] at hr
      have heqv := blockRel_equivalence G r
      exact heqv.trans (hrep_rel u) (heqv.symm (hr ▸ hrep_rel v))
    · apply hinj; rw [hblockIdx_get u, hblockIdx_get v]; exact hrep_of_rel huv
  let e : Block G r ≃ Fin reps.length :=
    { toFun := Quotient.lift (s := blockSetoid G r) (fun u ↦ blockIdxRes.1[u.1])
        fun _ _ huv ↦ (hblockIdx_rel _ _).mpr huv
      invFun := fun b ↦ blockOf G r repsVec[b.1]
      left_inv := Quotient.ind fun u ↦ by
        change blockOf G r repsVec[blockIdxRes.1[u.1].1] = blockOf G r u
        rw [hblockIdx_get u, blockOf_eq_iff]
        exact (blockRel_equivalence G r).symm (hrep_rel u)
      right_inv := fun b ↦ by
        change blockIdxRes.1[repsVec[b.1].1] = b
        apply hinj; rw [hblockIdx_get, hreps_rep'] }
  have he_blk : ∀ u : Fin n, e (blockOf G r u) = blockIdxRes.1[u.1] := fun _ ↦ rfl
  have he_symm : ∀ b : Fin reps.length, e.symm b = blockOf G r repsVec[b.1] := fun _ ↦ rfl
  set treeRes := buildBlockTreeAdj A blockIdxRes.1 blockIdxRes.2
  obtain ⟨htree_rep, htree_steps⟩ :=
    buildBlockTreeAdj_spec hA r e blockIdxRes.1 he_blk blockIdxRes.2
  have htree_steps' : treeRes.2 ≤ blockIdxRes.2 + reps.length + n +
      (reps.length + 2 * (reps.length * reps.length) + n + ∑ u : Fin n, (A.adj u).length) :=
    htree_steps
  set vertMaxRes := tabulateVec (fun u : Fin n ↦
    listMaxDistSteps sameBlkMat[u.1] distMat[u.1] (List.finRange n) 0 0) treeRes.2
  have hvertMax_iff : ∀ u : Fin n,
      decide (vertMaxRes.1[u.1] ≤ d) = true ↔ ∀ v : Fin n, blockRel G r u v → G.dist u v ≤ d :=
    fun u ↦ by
      rw [decide_eq_true_eq]
      dsimp only [vertMaxRes]; rw [tabulateVec_get]
      rw [(listMaxDistSteps_spec sameBlkMat[u.1] distMat[u.1] d (List.finRange n) 0 0).1]
      simp only [Nat.zero_le, true_and, List.mem_finRange, true_implies]
      exact forall_congr' fun v ↦ by rw [hsame u v, hdist u v]
  set compInit := replicateVecSteps reps.length true vertMaxRes.2
  set compRes := listFoldSteps (fun vec u ↦
    if decide (vertMaxRes.1[u.1] ≤ d) then (vec, 0)
    else (vec.set blockIdxRes.1[u.1].1 false, 0)) (List.finRange n) compInit.1 compInit.2
  have hcomp_spec := compactFold_spec blockIdxRes.1
    (fun u ↦ decide (vertMaxRes.1[u.1] ≤ d)) (List.finRange n) compInit.1 compInit.2
  have hcomp_iff : ∀ b : Fin reps.length,
      compRes.1[b.1] = true ↔ IsCompactBlock G r d (e.symm b) := fun b ↦ by
    rw [hcomp_spec.1 b, isCompactBlock_iff, weakEdiam_le_iff]
    simp only [compInit, replicateVecSteps_get, true_and, List.mem_finRange, true_implies]
    have hmem_b : ∀ u : Fin n, u ∈ blockSupport G r (e.symm b) ↔ blockIdxRes.1[u.1] = b :=
      fun u ↦ by
        rw [mem_blockSupport_iff, ← he_blk u]
        exact ⟨fun h ↦ by rw [h, e.apply_symm_apply], fun h ↦ by rw [← h, e.symm_apply_apply]⟩
    refine ⟨fun h u hu v hv ↦ ?_, fun h u hu ↦ ?_⟩
    · rw [← (hG u v).coe_dist_eq_edist, Nat.cast_le]
      exact (hvertMax_iff u).mp (h u ((hmem_b u).mp hu)) v
        ((hblockIdx_rel u v).mp (((hmem_b u).mp hu).trans ((hmem_b v).mp hv).symm))
    · rw [hvertMax_iff u]; intro v huv
      have hed := h u ((hmem_b u).mpr hu) v
        ((hmem_b v).mpr (((hblockIdx_rel u v).mpr huv).symm.trans hu))
      rwa [← (hG u v).coe_dist_eq_edist, Nat.cast_le] at hed
  refine ⟨e, he_blk, he_symm, htree_rep, hcomp_iff, hreps_len, ?_⟩
  have hvecs_steps : repsVecRes.2 = steps + reps.length :=
    (listToVectorSteps_spec reps steps).2
  have hidx_steps : idxMapRes.2 = repsVecRes.2 + n + reps.length := by
    dsimp only [idxMapRes]; rw [hidx_spec.2.2, replicateVecSteps_steps]
  have hbidx_steps : blockIdxRes.2 = idxMapRes.2 + n := by
    dsimp only [blockIdxRes]; rw [tabulateVec_steps]
    simp [Finset.sum_const, smul_eq_mul]
  have hvertMax_steps : vertMaxRes.2 ≤ treeRes.2 + n + n * n := Nat.le_of_eq <| by
    dsimp only [vertMaxRes]; rw [tabulateVec_steps]
    calc treeRes.2 + ∑ u : Fin n, (1 + (listMaxDistSteps sameBlkMat[u.1] distMat[u.1]
            (List.finRange n) 0 0).2)
        = treeRes.2 + ∑ _u : Fin n, (1 + n) := by
          congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [(listMaxDistSteps_spec sameBlkMat[u.1] distMat[u.1] d (List.finRange n) 0 0).2,
            zero_add, List.length_finRange]
      _ = treeRes.2 + n * (1 + n) := by simp [Finset.sum_const, smul_eq_mul]
      _ = treeRes.2 + n + n * n := by ring
  have hcomp_steps : compRes.2 = vertMaxRes.2 + reps.length + n := by
    dsimp only [compRes]; rw [hcomp_spec.2, replicateVecSteps_steps, List.length_finRange]
  have hadj := sum_adj_length_eq hA
  have hnpos : 1 ≤ n := r.pos
  have hn_sq : n ≤ n * n := Nat.le_mul_of_pos_right n hnpos
  have hk_sq : reps.length * reps.length ≤ n * n := Nat.mul_le_mul hreps_len hreps_len
  omega

/-- Correctness and `O(n(n + m))` instrumented step bound (`≤ 23 * (n * (n + G.edgeFinset.card))`)
for `computeBlockData`. -/
theorem computeBlockData_spec {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    [Fintype G.edgeSet] (hA : A.Represents G) (hG : G.Connected) (r : Fin n) (d : ℕ) :
    let data := computeBlockData A r d
    ∃ e : Block G r ≃ Fin data.numBlocks,
      (∀ u : Fin n, e (blockOf G r u) = data.blockIdx u) ∧
      (∀ b : Fin data.numBlocks, e.symm b = blockOf G r (data.repVertex b)) ∧
      data.blockTreeAdj.Represents ((blockTree G r).comap e.symm) ∧
      (∀ b : Fin data.numBlocks,
        data.isCompact b = true ↔ IsCompactBlock G r d (e.symm b)) ∧
      data.numBlocks ≤ n ∧
      data.steps ≤ 23 * (n * (n + G.edgeFinset.card)) := by
  let ap := allPairsDist A
  let distMat := ap.1
  let layerVec := distMat[r.1]
  have hdist : ∀ u v : Fin n, distMat[u.1][v.1] = G.dist u v := allPairsDist_eq hA hG
  have hlayer : (fun v ↦ layerVec[v.1]) = fun v ↦ G.dist r v := funext fun v ↦ hdist r v
  let sbRes := computeSameBlockTable A layerVec ap.2
  let sameBlkMat := sbRes.1
  have hsame : ∀ u v : Fin n, sameBlkMat[u.1][v.1] = true ↔ blockRel G r u v :=
    computeSameBlockTable_get hA r layerVec hlayer ap.2
  let repRes := tabulateVec (fun u ↦
    let res := findSteps (fun v ↦ sameBlkMat[u.1][v.1]) (List.finRange n) 0
    (res.1.getD u, res.2)) sbRes.2
  let repOfVert := repRes.1
  have hrep_eq : ∀ u : Fin n,
      repOfVert[u.1] = ((List.finRange n).find? (fun v ↦ sameBlkMat[u.1][v.1])).getD u :=
    fun u ↦ by dsimp only [repOfVert, repRes]; rw [tabulateVec_get, (findSteps_spec _ _ 0).1]
  have hrep_rel : ∀ u : Fin n, blockRel G r u repOfVert[u.1] := fun u ↦ by
    have huu : sameBlkMat[u.1][u.1] = true := (hsame u u).mpr ((blockRel_equivalence G r).refl u)
    rw [hrep_eq u]
    cases hfind : (List.finRange n).find? (fun v ↦ sameBlkMat[u.1][v.1]) with
    | none => exact absurd huu (List.find?_eq_none.mp hfind u (List.mem_finRange u))
    | some w =>
      have hw : sameBlkMat[u.1][w.1] = true :=
        List.find?_some (p := fun v : Fin n ↦ sameBlkMat[u.1][v.1]) hfind
      exact (hsame u w).mp hw
  have hrep_of_rel : ∀ {u v : Fin n}, blockRel G r u v → repOfVert[u.1] = repOfVert[v.1] :=
    fun {u v} huv ↦ by
      have heqv := blockRel_equivalence G r
      have hvv : sameBlkMat[v.1][v.1] = true := (hsame v v).mpr (heqv.refl v)
      have hfun : (fun x : Fin n ↦ sameBlkMat[u.1][x.1]) =
          (fun x : Fin n ↦ sameBlkMat[v.1][x.1]) := by
        funext x; rw [Bool.eq_iff_iff, hsame u x, hsame v x]
        exact ⟨fun hux ↦ heqv.trans (heqv.symm huv) hux, fun hvx ↦ heqv.trans huv hvx⟩
      rw [hrep_eq u, hrep_eq v, hfun]
      cases hfind : (List.finRange n).find? (fun x ↦ sameBlkMat[v.1][x.1]) with
      | none => exact absurd hvv (List.find?_eq_none.mp hfind v (List.mem_finRange v))
      | some w => rfl
  let repsRes := filterSteps (fun u : Fin n ↦ decide (repOfVert[u.1] = u)) (List.finRange n)
    repRes.2
  let reps := repsRes.1
  have hreps_eq : reps = (List.finRange n).filter (fun u : Fin n ↦ decide (repOfVert[u.1] = u)) :=
    (filterSteps_spec _ _ _).1
  have hreps_nd : reps.Nodup := hreps_eq ▸ (List.nodup_finRange n).filter _
  have hreps_len : reps.length ≤ n := by
    rw [hreps_eq]; exact (List.length_filter_le _ _).trans_eq List.length_finRange
  have hreps_rep : ∀ w ∈ reps, repOfVert[w.1] = w := fun w hw ↦ by
    rw [hreps_eq, List.mem_filter] at hw
    exact decide_eq_true_eq.mp hw.2
  have hmem_reps : ∀ u : Fin n, repOfVert[u.1] ∈ reps := fun u ↦ by
    rw [hreps_eq, List.mem_filter]
    refine ⟨List.mem_finRange _, decide_eq_true ?_⟩
    exact (hrep_of_rel ((blockRel_equivalence G r).symm (hrep_rel u)))
  have hpos : 0 < reps.length := List.length_pos_of_mem (hmem_reps r)
  obtain ⟨e, he_blk, he_symm, htree_rep, hcomp_iff, hnum, hcore_steps⟩ :=
    buildBlockDataCore_spec hA hG r d distMat sameBlkMat repOfVert reps hpos repsRes.2
      hdist hsame hrep_rel hrep_of_rel hreps_nd hreps_len hreps_rep hmem_reps
  have hap : ap.2 ≤ 2 * (n * (n + G.edgeFinset.card)) := allPairsDist_steps_le hA
  have hsb : sbRes.2 ≤ ap.2 + 4 * (n * (n + G.edgeFinset.card)) :=
    computeSameBlockTable_steps_le hA layerVec ap.2
  have hrep_steps : repRes.2 ≤ sbRes.2 + 2 * (n * n) := by
    dsimp only [repRes]; rw [tabulateVec_steps]
    calc sbRes.2 + ∑ u : Fin n, (1 + (findSteps _ (List.finRange n) 0).2)
        ≤ sbRes.2 + ∑ _u : Fin n, (n + n) :=
          Nat.add_le_add_left (Finset.sum_le_sum fun u _ ↦ by
            have hnpos : 1 ≤ n := u.pos
            have hf := (findSteps_spec (fun v ↦ sameBlkMat[u.1][v.1]) (List.finRange n) 0).2
            rw [zero_add, List.length_finRange] at hf; omega) sbRes.2
      _ = sbRes.2 + n * (n + n) := by simp [Finset.sum_const, smul_eq_mul]
      _ = sbRes.2 + 2 * (n * n) := by ring
  have hreps_steps : repsRes.2 = repRes.2 + n := by
    dsimp only [repsRes]; rw [(filterSteps_spec _ _ _).2, List.length_finRange]
  have h2m := two_mul_card_edges_le G
  have hnpos : 1 ≤ n := r.pos
  have hn_sq : n ≤ n * n := Nat.le_mul_of_pos_right n hnpos
  have hmul : n * (n + G.edgeFinset.card) = n * n + n * G.edgeFinset.card :=
    Nat.mul_add n n _
  have hcore_bnd :
      (buildBlockDataCore A d distMat sameBlkMat repOfVert reps hpos repsRes.2).steps ≤
        23 * (n * (n + G.edgeFinset.card)) := by
    omega
  change ∃ e : Block G r ≃ Fin (computeBlockData A r d).numBlocks, _
  have hcomp_eq : computeBlockData A r d =
      buildBlockDataCore A d distMat sameBlkMat repOfVert reps hpos repsRes.2 := by
    dsimp only [computeBlockData]; exact dite_eq_left_of_eq_true (eq_true hpos)
  rw [hcomp_eq]
  exact ⟨e, he_blk, he_symm, htree_rep, hcomp_iff, hnum, hcore_bnd⟩

end BlockPartitionAndCompact

end Papers.arxiv_2607_07111
