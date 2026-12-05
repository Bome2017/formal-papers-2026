module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoru Iwata, Haruto Konno, "A Unified
   Approach to Minimizing Symmetric Submodular Functions", arXiv:2605.01473,
   https://arxiv.org/abs/2605.01473. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.Bounds
public import Papers.arxiv_2605_01473.OptSet

import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Tactic.Linarith

/-!
# Value-Oracle Query Complexity (`O(n^3)`) of Algorithm `OptSet`

This module formalizes the `O(n^3)` value-oracle query complexity component of **Theorem 3**
from Satoru Iwata and Haruto Konno,
*A Unified Approach to Minimizing Symmetric Submodular Functions* (`arXiv:2605.01473`),
Sections 3–5, in the `Cslib.Query.ValueQuery` model:

- `countQueries_alphaSearchM_eq`: exact quadratic query count `2 * Q + 2 = m^2 + 3 * m` for
  constructing an `α`-ordering on `m` active blocks.
- `countQueries_optSetQuery_eq`: exact cubic query count `6 * Q + n + 24 = n^3 + 6 * n^2` for
  `optSetQuery α vs` when `2 ≤ n = vs.toFinset.card`.
- `countQueries_optSetQuery_le`, `optSetQuery_upperBound`: uniform `Cslib.Query.UpperBound`
  with bound `n^3 + 1 = O(n^3)` against every oracle.
- `countQueries_optSetWithFinderQuery_le`: general `O(n^3)` bound for Algorithm 1 with any
  quadratic-query pair finder.
- `eval_optSetQuery_spec`: combined optimality and `O(n^3)` oracle query bound for every
  `α ∈ [-1, 1]` (including MC-ordering `α = 0`).
-/

public section

open Finset
open Cslib.Query (ValueQuery UpperBound)

namespace Papers.arxiv_2605_01473

section QueryComplexity

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
private theorem countQueries_evalSingletonsM
    (oracle : {ι : Type} → ValueQuery V ℝ ι → ι) (bs : List (Finset V)) :
    (evalSingletonsM (ValueQuery.ask (α := V) (β := ℝ)) bs).countQueries oracle = bs.length := by
  induction bs with
  | nil => simp [evalSingletonsM_nil]
  | cons b bs ih =>
    rw [evalSingletonsM_cons]
    simp [ih, Nat.add_comm]

omit [DecidableEq V] in
private theorem map_fst_eval_evalSingletonsM
    (oracle : {ι : Type} → ValueQuery V ℝ ι → ι) (bs : List (Finset V)) :
    ((evalSingletonsM (ValueQuery.ask (α := V) (β := ℝ)) bs).eval oracle).map Prod.fst = bs := by
  induction bs with
  | nil => simp [evalSingletonsM_nil]
  | cons b bs ih =>
    rw [evalSingletonsM_cons]
    simp [ih]

private theorem countQueries_alphaScanM
    (α : ℝ) (oracle : {ι : Type} → ValueQuery V ℝ ι → ι)
    (A best : Finset V) (bestVal bestKey : ℝ) (cs : List (Finset V × ℝ)) :
    (alphaScanM α ValueQuery.ask A best bestVal bestKey cs).countQueries oracle = cs.length := by
  induction cs generalizing best bestVal bestKey with
  | nil => simp [alphaScanM_nil]
  | cons c cs ih =>
    rcases c with ⟨b, sb⟩
    rw [alphaScanM_cons]
    simp only [Cslib.FreeM.countQueries_bind, ValueQuery.countQueries_ask, ValueQuery.eval_ask]
    by_cases h : oracle (.value (A ∪ b)) + α * sb < bestKey <;> simp [h, ih, Nat.add_comm]

private theorem eval_alphaScanM_mem
    (α : ℝ) (oracle : {ι : Type} → ValueQuery V ℝ ι → ι)
    (A best : Finset V) (bestVal bestKey : ℝ) (cs : List (Finset V × ℝ)) :
    (alphaScanM α ValueQuery.ask A best bestVal bestKey cs).eval oracle ∈
      (best, bestVal) :: cs := by
  induction cs generalizing best bestVal bestKey with
  | nil =>
    rw [alphaScanM_nil]
    exact List.mem_cons_self
  | cons c cs ih =>
    rcases c with ⟨b, sb⟩
    rw [alphaScanM_cons]
    simp only [Cslib.FreeM.eval_bind, ValueQuery.eval_ask]
    by_cases h : oracle (.value (A ∪ b)) + α * sb < bestKey
    · simp only [h, ↓reduceIte]
      exact List.mem_cons_of_mem _ (ih b sb _)
    · simp only [h, ↓reduceIte]
      exact (List.mem_cons.mp (ih best bestVal bestKey)).elim
        (fun h' ↦ h' ▸ List.mem_cons_self)
        (fun h' ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))

private theorem eraseFirstBlock_alphaScan_cons
    (α : ℝ) (oracle : {ι : Type} → ValueQuery V ℝ ι → ι)
    (A : Finset V) (c₀ c₁ : Finset V × ℝ) (cs : List (Finset V × ℝ)) :
    let best := (alphaScanM α ValueQuery.ask A c₀.1 c₀.2
      (oracle (.value (A ∪ c₀.1)) + α * c₀.2) (c₁ :: cs)).eval oracle
    best ∈ c₀ :: c₁ :: cs ∧
      ∃ d₀ ds, eraseFirstBlock best.1 (c₀ :: c₁ :: cs) = d₀ :: ds ∧ ds.length = cs.length := by
  intro best
  have hmem : best ∈ c₀ :: c₁ :: cs :=
    eval_alphaScanM_mem α oracle A c₀.1 c₀.2 _ (c₁ :: cs)
  have hlen := length_eraseFirstBlock (p := best.1) (cs := c₀ :: c₁ :: cs) ⟨best.2, hmem⟩
  cases her : eraseFirstBlock best.1 (c₀ :: c₁ :: cs) with
  | nil => simp [her] at hlen
  | cons d₀ ds =>
    refine ⟨hmem, d₀, ds, rfl, ?_⟩
    simp only [her, List.length_cons] at hlen
    omega

private theorem countQueries_alphaSearchStepsM_eq
    (α : ℝ) (oracle : {ι : Type} → ValueQuery V ℝ ι → ι) :
    ∀ (k : ℕ) (A prev : Finset V) (prevVal : ℝ) (c₀ : Finset V × ℝ) (cs : List (Finset V × ℝ)),
      cs.length = k →
      2 * (alphaSearchStepsM α ValueQuery.ask k A prev prevVal c₀ cs).countQueries oracle =
        k * (k + 3)
  | 0, _, _, _, (t, st), _, _ => by simp [alphaSearchStepsM_zero]
  | _ + 1, _, _, _, _, [], hlen => by simp at hlen
  | k + 1, A, prev, prevVal, c₀, c₁ :: cs, hlen => by
    obtain ⟨-, d₀, ds, her, hds_len⟩ := eraseFirstBlock_alphaScan_cons α oracle A c₀ c₁ cs
    have hds : ds.length = k := by simp only [List.length_cons] at hlen; omega
    rw [alphaSearchStepsM_succ_cons]
    simp only [Cslib.FreeM.countQueries_bind, ValueQuery.countQueries_ask,
      ValueQuery.eval_ask, countQueries_alphaScanM, her, hlen]
    have ih := countQueries_alphaSearchStepsM_eq α oracle k
      (A ∪ ((alphaScanM α ValueQuery.ask A c₀.1 c₀.2
        (oracle (.value (A ∪ c₀.1)) + α * c₀.2) (c₁ :: cs)).eval oracle).1)
      ((alphaScanM α ValueQuery.ask A c₀.1 c₀.2
        (oracle (.value (A ∪ c₀.1)) + α * c₀.2) (c₁ :: cs)).eval oracle).1
      ((alphaScanM α ValueQuery.ask A c₀.1 c₀.2
        (oracle (.value (A ∪ c₀.1)) + α * c₀.2) (c₁ :: cs)).eval oracle).2
      d₀ ds hds
    nlinarith

private theorem eval_alphaSearchStepsM_mem
    (α : ℝ) (oracle : {ι : Type} → ValueQuery V ℝ ι → ι) {blocks : List (Finset V)} :
    ∀ (k : ℕ) (A prev : Finset V) (prevVal : ℝ) (c₀ : Finset V × ℝ) (cs : List (Finset V × ℝ)),
      cs.length = k →
      (k = 0 → prev ∈ blocks ∧ prev ∉ (c₀ :: cs).map Prod.fst) →
      (∀ p ∈ c₀ :: cs, p.1 ∈ blocks) →
      ((c₀ :: cs).map Prod.fst).Nodup →
      let res := (alphaSearchStepsM α ValueQuery.ask k A prev prevVal c₀ cs).eval oracle
      res.fst ∈ blocks ∧ res.snd ∈ blocks ∧ res.fst ≠ res.snd
  | 0, _, prev, prevVal, (t, st), _, _, hprev0, hmem, _ => by
    obtain ⟨hp, hpnot⟩ := hprev0 rfl
    have ht : t ∈ blocks := hmem (t, st) List.mem_cons_self
    have hne : prev ≠ t := fun h ↦ hpnot (by simp [h])
    simpa [alphaSearchStepsM_zero] using ⟨hp, ht, hne⟩
  | _ + 1, _, _, _, _, [], hlen, _, _, _ => by simp at hlen
  | k + 1, A, prev, prevVal, c₀, c₁ :: cs, hlen, _, hmem, hnd => by
    obtain ⟨hbest_mem, d₀, ds, her, hds_len⟩ := eraseFirstBlock_alphaScan_cons α oracle A c₀ c₁ cs
    set best := (alphaScanM α ValueQuery.ask A c₀.1 c₀.2
      (oracle (.value (A ∪ c₀.1)) + α * c₀.2) (c₁ :: cs)).eval oracle
    have hds : ds.length = k := by simp only [List.length_cons] at hlen; omega
    have hnd' : ((d₀ :: ds).map Prod.fst).Nodup := her ▸ nodup_fst_eraseFirstBlock best.1 hnd
    have hbest_not : best.1 ∉ (d₀ :: ds).map Prod.fst := by
      have hperm := map_fst_eraseFirstBlock_perm (p := best.1) (cs := c₀ :: c₁ :: cs)
        ⟨best.2, hbest_mem⟩
      rw [her] at hperm
      intro hin
      exact (notMem_erase_of_nodup hnd) (hperm.subset hin)
    have hmem' : ∀ p ∈ d₀ :: ds, p.1 ∈ blocks := fun p hp ↦
      hmem p (mem_of_mem_eraseFirstBlock (her ▸ hp))
    have ih := eval_alphaSearchStepsM_mem α oracle k (A ∪ best.1) best.1 best.2 d₀ ds hds
      (fun _ ↦ ⟨hmem best hbest_mem, hbest_not⟩) hmem' hnd'
    rw [alphaSearchStepsM_succ_cons]
    simpa [her, best] using ih

omit [DecidableEq V] in
private theorem eval_evalSingletonsM_pair
    (oracle : {ι : Type} → ValueQuery V ℝ ι → ι) (b₀ b₁ : Finset V) (bs : List (Finset V)) :
    ∃ c₀ c₁ cs,
      (evalSingletonsM (ValueQuery.ask (α := V) (β := ℝ)) (b₀ :: b₁ :: bs)).eval oracle =
        c₀ :: c₁ :: cs ∧
      (c₀ :: c₁ :: cs).map Prod.fst = b₀ :: b₁ :: bs ∧
      cs.length = bs.length := by
  have hmap := map_fst_eval_evalSingletonsM oracle (b₀ :: b₁ :: bs)
  cases hc : (evalSingletonsM (ValueQuery.ask (α := V) (β := ℝ)) (b₀ :: b₁ :: bs)).eval oracle with
  | nil => rw [hc] at hmap; simp at hmap
  | cons c₀ rest =>
    cases rest with
    | nil => rw [hc] at hmap; simp at hmap
    | cons c₁ cs =>
      rw [hc] at hmap
      refine ⟨c₀, c₁, cs, rfl, hmap, ?_⟩
      have hl := congrArg List.length hmap
      simp only [List.length_map, List.length_cons] at hl
      omega

/-- Exact value-oracle query count for `alphaSearchM` on `m = bs.length + 2` blocks:
`2 * Q + 2 = m^2 + 3 * m` (in particular, `O(m^2)` oracle calls). -/
theorem countQueries_alphaSearchM_eq (α : ℝ)
    (oracle : {ι : Type} → ValueQuery V ℝ ι → ι) (b₀ b₁ : Finset V) (bs : List (Finset V)) :
    2 * (alphaSearchM α ValueQuery.ask b₀ b₁ bs).countQueries oracle + 2 =
      (bs.length + 2) ^ 2 + 3 * (bs.length + 2) := by
  obtain ⟨c₀, c₁, cs, hc, -, hlen⟩ := eval_evalSingletonsM_pair oracle b₀ b₁ bs
  have hsteps := countQueries_alphaSearchStepsM_eq α oracle (bs.length + 1) ∅ b₀ 0 c₀ (c₁ :: cs)
    (by simp [hlen])
  rw [alphaSearchM_eq]
  simp only [Cslib.FreeM.countQueries_bind, countQueries_evalSingletonsM, List.length_cons, hc]
  nlinarith

private theorem eval_alphaSearchM_mem (α : ℝ)
    (oracle : {ι : Type} → ValueQuery V ℝ ι → ι)
    {b₀ b₁ : Finset V} {bs : List (Finset V)} (hnd : (b₀ :: b₁ :: bs).Nodup) :
    let res := (alphaSearchM α ValueQuery.ask b₀ b₁ bs).eval oracle
    res.fst ∈ b₀ :: b₁ :: bs ∧ res.snd ∈ b₀ :: b₁ :: bs ∧ res.fst ≠ res.snd := by
  obtain ⟨c₀, c₁, cs, hc, hmap, hlen⟩ := eval_evalSingletonsM_pair oracle b₀ b₁ bs
  have hmem : ∀ p ∈ c₀ :: c₁ :: cs, p.1 ∈ b₀ :: b₁ :: bs := fun p hp ↦
    hmap ▸ List.mem_map_of_mem hp
  rw [alphaSearchM_eq]
  simpa only [Cslib.FreeM.eval_bind, hc] using
    eval_alphaSearchStepsM_mem α oracle (bs.length + 1) ∅ b₀ 0 c₀ (c₁ :: cs)
      (by simp [hlen]) (fun h ↦ by omega) hmem (hmap ▸ hnd)

private theorem countQueries_optSetRecM_eq (α : ℝ)
    (oracle : {ι : Type} → ValueQuery V ℝ ι → ι) :
    ∀ (steps : ℕ) (blocks : List (Finset V)),
      (∀ b ∈ blocks, b.Nonempty) → blocks.Pairwise Disjoint →
      blocks.length = steps + 2 →
      6 * (optSetWithFinderRecM (alphaSearchM α ValueQuery.ask)
          ValueQuery.ask steps blocks).countQueries oracle + (steps + 2) + 24 =
        (steps + 2) ^ 3 + 6 * (steps + 2) ^ 2
  | 0, blocks, _, _, hlen => by
    rcases blocks with _ | ⟨b₀, _ | ⟨b₁, bs⟩⟩ <;> simp at hlen
    rw [optSetWithFinderRecM_zero_pair]
    simp
  | steps + 1, blocks, hne, hdisj, hlen => by
    rcases blocks with _ | ⟨b₀, _ | ⟨b₁, bs⟩⟩ <;> simp at hlen
    have hnd := nodup_of_pairwise_disjoint_nonempty hne hdisj
    have hsearch := eval_alphaSearchM_mem α oracle hnd
    set sr := (alphaSearchM α ValueQuery.ask b₀ b₁ bs).eval oracle
    obtain ⟨hne', hdisj', hlen', -⟩ :=
      mergeBlockPair_props hne hdisj hsearch.1 hsearch.2.1 hsearch.2.2
    have hlen_rec : (mergeBlockPair sr.fst sr.snd (b₀ :: b₁ :: bs)).length = steps + 2 := by
      simp only [List.length_cons] at hlen'
      omega
    have ih := countQueries_optSetRecM_eq α oracle steps
      (mergeBlockPair sr.fst sr.snd (b₀ :: b₁ :: bs)) hne' hdisj' hlen_rec
    have hq := countQueries_alphaSearchM_eq α oracle b₀ b₁ bs
    have hbs : bs.length = steps + 1 := by omega
    rw [hbs] at hq
    rw [optSetWithFinderRecM_succ_pair]
    simp only [Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_pure, add_zero]
    nlinarith

private theorem countQueries_optSetWithFinderRecM_le
    (findPair : Finset V → Finset V → List (Finset V) →
      Cslib.FreeM (ValueQuery V ℝ) (PairSearchResult V))
    (oracle : {ι : Type} → ValueQuery V ℝ ι → ι) (c : ℕ)
    (hmem : ∀ b₀ b₁ bs, (b₀ :: b₁ :: bs).Nodup →
      let res := (findPair b₀ b₁ bs).eval oracle
      res.fst ∈ b₀ :: b₁ :: bs ∧ res.snd ∈ b₀ :: b₁ :: bs ∧ res.fst ≠ res.snd)
    (hq : ∀ b₀ b₁ bs,
      (findPair b₀ b₁ bs).countQueries oracle ≤ c * (bs.length + 2) ^ 2) :
    ∀ (steps : ℕ) (blocks : List (Finset V)),
      (∀ b ∈ blocks, b.Nonempty) → blocks.Pairwise Disjoint →
      blocks.length = steps + 2 →
      (optSetWithFinderRecM findPair ValueQuery.ask steps blocks).countQueries oracle ≤
        c * (steps + 2) ^ 3 + 1
  | 0, blocks, _, _, hlen => by
    rcases blocks with _ | ⟨b₀, _ | ⟨b₁, bs⟩⟩ <;> simp at hlen
    rw [optSetWithFinderRecM_zero_pair]
    simp
  | steps + 1, blocks, hne, hdisj, hlen => by
    rcases blocks with _ | ⟨b₀, _ | ⟨b₁, bs⟩⟩ <;> simp at hlen
    have hnd := nodup_of_pairwise_disjoint_nonempty hne hdisj
    have hsearch := hmem b₀ b₁ bs hnd
    set sr := (findPair b₀ b₁ bs).eval oracle
    obtain ⟨hne', hdisj', hlen', -⟩ :=
      mergeBlockPair_props hne hdisj hsearch.1 hsearch.2.1 hsearch.2.2
    have hlen_rec : (mergeBlockPair sr.fst sr.snd (b₀ :: b₁ :: bs)).length = steps + 2 := by
      simp only [List.length_cons] at hlen'
      omega
    have ih := countQueries_optSetWithFinderRecM_le findPair oracle c hmem hq steps
      (mergeBlockPair sr.fst sr.snd (b₀ :: b₁ :: bs)) hne' hdisj' hlen_rec
    have hqstep := hq b₀ b₁ bs
    have hbs : bs.length = steps + 1 := by omega
    rw [hbs] at hqstep
    rw [optSetWithFinderRecM_succ_pair]
    simp only [Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_pure, add_zero]
    have hpoly : (steps + 3) ^ 2 + (steps + 2) ^ 3 ≤ (steps + 3) ^ 3 := by nlinarith
    have hmul := Nat.mul_le_mul_left c hpoly
    linarith

private theorem countQueries_optSetWithFinderRecM_of_lt_two
    (findPair : Finset V → Finset V → List (Finset V) →
      Cslib.FreeM (ValueQuery V ℝ) (PairSearchResult V))
    (oracle : {ι : Type} → ValueQuery V ℝ ι → ι) {vs : List V} (hvs : vs.toFinset.card < 2) :
    (optSetWithFinderRecM findPair ValueQuery.ask
      (vs.eraseDups.length - 2) (vs.eraseDups.map ({·}))).countQueries oracle = 1 := by
  have hlen : vs.eraseDups.length < 2 := (List.length_eraseDups vs).symm ▸ hvs
  rcases hu : vs.eraseDups with _ | ⟨a, _ | ⟨b, bs⟩⟩
  · rw [List.map_nil, optSetWithFinderRecM_nil]
    simp
  · rw [List.map_singleton, optSetWithFinderRecM_singleton]
    simp
  · rw [hu] at hlen; simp at hlen

/-- **Exact value-oracle query count** for `optSetQuery α vs` when `n = vs.toFinset.card ≥ 2`:
`6 * Q + n + 24 = n^3 + 6 * n^2`. -/
theorem countQueries_optSetQuery_eq (α : ℝ)
    (oracle : {ι : Type} → ValueQuery V ℝ ι → ι) {vs : List V} (hvs : 2 ≤ vs.toFinset.card) :
    6 * (optSetQuery α vs).countQueries oracle + vs.toFinset.card + 24 =
      vs.toFinset.card ^ 3 + 6 * vs.toFinset.card ^ 2 := by
  obtain ⟨hne, hdisj, hlen, hu_len⟩ := singletonBlocks_props vs hvs
  have hrec := countQueries_optSetRecM_eq α oracle (vs.eraseDups.length - 2) _ hne hdisj hlen
  have h1 : vs.eraseDups.length - 2 + 2 = vs.toFinset.card := by omega
  rw [optSetQuery_eq_rec]
  simpa only [h1] using hrec

/-- On degenerate inputs with fewer than two distinct elements, `optSetQuery α vs` makes `1`
query (`∅`). -/
theorem countQueries_optSetQuery_eq_one_of_lt_two (α : ℝ)
    (oracle : {ι : Type} → ValueQuery V ℝ ι → ι) {vs : List V} (hvs : vs.toFinset.card < 2) :
    (optSetQuery α vs).countQueries oracle = 1 := by
  rw [optSetQuery_eq_rec]
  exact countQueries_optSetWithFinderRecM_of_lt_two _ oracle hvs

/-- Pointwise cubic upper bound: for every `α : ℝ`, oracle, and input list `vs`,
`(optSetQuery α vs).countQueries oracle ≤ vs.length ^ 3 + 1`. -/
theorem countQueries_optSetQuery_le (α : ℝ)
    (oracle : {ι : Type} → ValueQuery V ℝ ι → ι) (vs : List V) :
    (optSetQuery α vs).countQueries oracle ≤ vs.length ^ 3 + 1 := by
  by_cases hvs : 2 ≤ vs.toFinset.card
  · have heq := countQueries_optSetQuery_eq α oracle hvs
    set n := vs.toFinset.card
    have hcube : (optSetQuery α vs).countQueries oracle ≤ n ^ 3 := by
      have h6 : 6 * (optSetQuery α vs).countQueries oracle ≤ 6 * n ^ 3 := by nlinarith
      omega
    exact (hcube.trans (Nat.pow_le_pow_left (List.toFinset_card_le vs) 3)).trans (Nat.le_succ _)
  · rw [countQueries_optSetQuery_eq_one_of_lt_two α oracle (Nat.lt_of_not_le hvs)]
    exact Nat.le_add_left 1 _

/-- Uniform cubic `Cslib.Query.UpperBound`: for every `α : ℝ`, `optSetQuery α` performs at most
`n^3 + 1 = O(n^3)` value-oracle calls on inputs of length at most `n` against every oracle. -/
theorem optSetQuery_upperBound (α : ℝ) :
    UpperBound (optSetQuery (V := V) α) List.length (fun n ↦ n ^ 3 + 1) :=
  UpperBound.of_pointwise
    (fun _ _ h ↦ Nat.add_le_add_right (Nat.pow_le_pow_left h 3) 1)
    (countQueries_optSetQuery_le α)

/-- General cubic query bound for **Algorithm 1 (`\OptSet(V, f)`)** with any quadratic-query
pair finder (`≤ c * k^2` queries on `k` blocks). -/
theorem countQueries_optSetWithFinderQuery_le
    (findPair : Finset V → Finset V → List (Finset V) →
      Cslib.FreeM (ValueQuery V ℝ) (PairSearchResult V))
    (oracle : {ι : Type} → ValueQuery V ℝ ι → ι) (c : ℕ)
    (hmem : ∀ b₀ b₁ bs, (b₀ :: b₁ :: bs).Nodup →
      let res := (findPair b₀ b₁ bs).eval oracle
      res.fst ∈ b₀ :: b₁ :: bs ∧ res.snd ∈ b₀ :: b₁ :: bs ∧ res.fst ≠ res.snd)
    (hq : ∀ b₀ b₁ bs,
      (findPair b₀ b₁ bs).countQueries oracle ≤ c * (bs.length + 2) ^ 2)
    (vs : List V) :
    (optSetWithFinderQuery findPair vs).countQueries oracle ≤ c * vs.length ^ 3 + 1 := by
  rw [optSetWithFinderQuery_eq_rec]
  by_cases hvs : 2 ≤ vs.toFinset.card
  · obtain ⟨hne, hdisj, hlen, hu_len⟩ := singletonBlocks_props vs hvs
    have hrec := countQueries_optSetWithFinderRecM_le findPair oracle c hmem hq
      (vs.eraseDups.length - 2) _ hne hdisj hlen
    have h1 : vs.eraseDups.length - 2 + 2 = vs.toFinset.card := by omega
    rw [h1] at hrec
    have hcard : vs.toFinset.card ≤ vs.length := List.toFinset_card_le vs
    exact hrec.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hcard 3)) 1)
  · rw [countQueries_optSetWithFinderRecM_of_lt_two _ oracle (Nat.lt_of_not_le hvs)]
    exact Nat.le_add_left 1 _

/-- **Theorem 3 (full value-oracle theorem, `main.tex`, Section 3 & Section 5)**:
for every `α ∈ [-1, 1]` (including MC-ordering `α = 0`), symmetric submodular `f : Finset V → ℝ`
on `|V| ≥ 2`, and covering list `vs`, `optSetQuery α vs` returns a nontrivial minimizer of `f`
and makes at most `Fintype.card V ^ 3` (`O(n^3)`) value-oracle calls. -/
theorem eval_optSetQuery_spec [Fintype V] {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    {f : Finset V → ℝ} (hf : TauCeti.IsSymmSubmodular f)
    (hV : 2 ≤ Fintype.card V) {vs : List V} (hcov : ∀ v : V, v ∈ vs) :
    let res := (optSetQuery α vs).eval (ValueQuery.oracleOf f)
    IsNontrivialMinimizer f res.cut ∧ res.val = f res.cut ∧
      (optSetQuery α vs).countQueries (ValueQuery.oracleOf f) ≤ Fintype.card V ^ 3 := by
  rw [eval_optSetQuery_oracleOf]
  obtain ⟨hmin, hval⟩ := optSet_spec hα hf hV hcov
  refine ⟨hmin, hval, ?_⟩
  have hfin : vs.toFinset = Finset.univ := by ext v; simp [hcov v]
  have hcard : vs.toFinset.card = Fintype.card V := by rw [hfin, Finset.card_univ]
  have hq := countQueries_optSetQuery_eq α (ValueQuery.oracleOf f) (hcard.symm ▸ hV)
  rw [hcard] at hq
  have hdom : 6 * Fintype.card V ^ 2 ≤ 5 * Fintype.card V ^ 3 := by
    have h1 : 6 * Fintype.card V ^ 2 ≤ (5 * Fintype.card V) * Fintype.card V ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  omega

end QueryComplexity

end Papers.arxiv_2605_01473
