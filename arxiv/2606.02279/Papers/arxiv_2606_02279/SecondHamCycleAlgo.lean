module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorik Jooken, Carol T. Zamfirescu,
   "Counting Hamiltonian paths between prescribed vertices in traceable graphs with a forbidden
   induced subgraph", arXiv:2606.02279, https://arxiv.org/abs/2606.02279. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02279.TwoSwitch
public import PaperLib.Combinatorics.SimpleGraph.TwoSweepDiam

/-!
# Linear-Time Second Hamiltonian Cycle Algorithm in $sP_1$-Free Graphs (Section 5)

This module formalizes the algorithmic consequence of Section 5 of Jooken and Zamfirescu
(*Counting Hamiltonian paths between prescribed vertices in traceable graphs with a forbidden
induced subgraph*): given a fixed integer $s \ge 1$, an adjacency-list graph on $n$ vertices,
and a Hamiltonian cycle represented as a vertex list, the algorithm either produces a second
Hamiltonian cycle or certifies uniqueness in $O(n + |E(G)|)$ steps.

## Main declarations

* `Papers.arxiv_2606_02279.cliqueRamsey_lt_four_pow`: the Erdős–Szekeres bound
  `SimpleGraph.cliqueRamsey s (s + 3) < 4 ^ (s + 2)` for `1 ≤ s`.
* `Papers.arxiv_2606_02279.IsHamCycleList`, `Papers.arxiv_2606_02279.cycleListEdges`:
  computable vertex-list encoding of Hamiltonian cycles on `Fin n` and exact conversions
  (`isHamCycleList_walk_support_dropLast`, `IsHamCycleList.exists_walk`,
  `IsHamCycleList.isUniquelyHamiltonian_iff`) to `SimpleGraph.Walk.IsHamiltonianCycle` and
  `SimpleGraph.IsUniquelyHamiltonian`.
* `Papers.arxiv_2606_02279.findSecondHamCycle`: computable algorithm combining exhaustive DFS
  for `n < 4 ^ (s + 2)` with linear-time stamp-array $2$-switch search for `4 ^ (s + 2) ≤ n`.
* `Papers.arxiv_2606_02279.findSecondHamCycle_sound`,
  `Papers.arxiv_2606_02279.findSecondHamCycle_complete`,
  `Papers.arxiv_2606_02279.findSecondHamCycle_steps_le_add`,
  `Papers.arxiv_2606_02279.findSecondHamCycle_steps_le`: full soundness, completeness on
  $sP_1$-free graphs, and explicit linear work bounds in `n + G.edgeFinset.card`.

## Source correspondence

Corresponds to `main__3_.tex`, Section 5:
* Proposition "Second Hamiltonian cycle in $sP_1$-free graphs" (lines 779–784):
  `cliqueRamsey_lt_four_pow`, `findSecondHamCycle`, `findSecondHamCycle_sound`,
  `findSecondHamCycle_complete`, `findSecondHamCycle_steps_le_add`,
  `findSecondHamCycle_steps_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02279

open SimpleGraph Finset
open scoped List

/-! ### 1. Ramsey Upper Bound $R(s, s + 3) < 4^{s + 2}$ -/

section RamseyBound

private lemma choose_le_two_pow (m k : ℕ) : m.choose k ≤ 2 ^ m := by
  by_cases hk : k ≤ m
  · calc
      m.choose k ≤ ∑ i ∈ Finset.range (m + 1), m.choose i :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ m := Nat.sum_range_choose m
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

/-- For every `s ≥ 1`, `SimpleGraph.cliqueRamsey s (s + 3) < 4 ^ (s + 2)`. -/
theorem cliqueRamsey_lt_four_pow {s : ℕ} (hs : 1 ≤ s) :
    SimpleGraph.cliqueRamsey s (s + 3) < 4 ^ (s + 2) := by
  rcases eq_or_lt_of_le hs with rfl | _
  · rw [SimpleGraph.cliqueRamsey_one_left (by omega)]
    decide
  · have hch : SimpleGraph.cliqueRamsey s (s + 3) ≤ (2 * s + 1).choose (s - 1) := by
      have h1 := SimpleGraph.cliqueRamsey_le_choose hs (by omega : 1 ≤ s + 3)
      rwa [show s + (s + 3) - 2 = 2 * s + 1 by omega] at h1
    have hpow : (2 * s + 1).choose (s - 1) ≤ 2 ^ (2 * s + 1) := choose_le_two_pow _ _
    have h24 : 2 ^ (2 * s + 1) < 4 ^ (s + 2) := by
      calc
        2 ^ (2 * s + 1) = 2 * (2 ^ 2) ^ s := by rw [pow_succ', pow_mul]
        _ = 2 * 4 ^ s := rfl
        _ < 16 * 4 ^ s := by
          have : 0 < 4 ^ s := by positivity
          omega
        _ = 4 ^ (s + 2) := by rw [pow_add]; ring
    exact lt_of_le_of_lt (hch.trans hpow) h24

end RamseyBound

/-! ### 2. Computable Hamiltonian Cycle List Representation -/

section HamCycleList

/-- A vertex list `l : List (Fin n)` represents a Hamiltonian cycle in `G : SimpleGraph (Fin n)`
if `3 ≤ n`, `l` has length `n` with no duplicates, adjacent elements of `l` are adjacent in `G`,
and the last vertex of `l` is adjacent to its head. -/
def IsHamCycleList {n : ℕ} (G : SimpleGraph (Fin n)) (l : List (Fin n)) : Prop :=
  3 ≤ n ∧ l.length = n ∧ l.Nodup ∧ l.IsChain G.Adj ∧ ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)

lemma isHamCycleList_def {n : ℕ} (G : SimpleGraph (Fin n)) (l : List (Fin n)) :
    IsHamCycleList G l =
      (3 ≤ n ∧ l.length = n ∧ l.Nodup ∧ l.IsChain G.Adj ∧
        ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) := rfl

@[grind =]
lemma isHamCycleList_iff {n : ℕ} (G : SimpleGraph (Fin n)) (l : List (Fin n)) :
    IsHamCycleList G l ↔
      3 ≤ n ∧ l.length = n ∧ l.Nodup ∧ l.IsChain G.Adj ∧
        ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h) := Iff.rfl

lemma IsHamCycleList.three_le {n : ℕ} {G : SimpleGraph (Fin n)} {l : List (Fin n)}
    (hl : IsHamCycleList G l) : 3 ≤ n := hl.1

lemma IsHamCycleList.length_eq {n : ℕ} {G : SimpleGraph (Fin n)} {l : List (Fin n)}
    (hl : IsHamCycleList G l) : l.length = n := hl.2.1

lemma IsHamCycleList.nodup {n : ℕ} {G : SimpleGraph (Fin n)} {l : List (Fin n)}
    (hl : IsHamCycleList G l) : l.Nodup := hl.2.2.1

lemma IsHamCycleList.isChain {n : ℕ} {G : SimpleGraph (Fin n)} {l : List (Fin n)}
    (hl : IsHamCycleList G l) : l.IsChain G.Adj := hl.2.2.2.1

lemma IsHamCycleList.adj_last_head {n : ℕ} {G : SimpleGraph (Fin n)} {l : List (Fin n)}
    (hl : IsHamCycleList G l) (h : l ≠ []) : G.Adj (l.getLast h) (l.head h) := hl.2.2.2.2 h

lemma IsHamCycleList.ne_nil {n : ℕ} {G : SimpleGraph (Fin n)} {l : List (Fin n)}
    (hl : IsHamCycleList G l) : l ≠ [] :=
  List.ne_nil_of_length_pos (by have := hl.three_le; have := hl.length_eq; omega)

/-- The undirected edge finset of a cycle represented as a vertex list `l : List (Fin n)`. -/
def cycleListEdges {n : ℕ} (l : List (Fin n)) : Finset (Sym2 (Fin n)) :=
  if h : l = [] then ∅
  else insert s(l.getLast h, l.head h) (List.zipWith (s(·, ·)) l l.tail).toFinset

lemma cycleListEdges_def {n : ℕ} (l : List (Fin n)) :
    cycleListEdges l =
      if h : l = [] then ∅
      else insert s(l.getLast h, l.head h) (List.zipWith (s(·, ·)) l l.tail).toFinset := rfl

@[simp]
lemma cycleListEdges_nil (n : ℕ) : cycleListEdges ([] : List (Fin n)) = ∅ := rfl

lemma cycleListEdges_eq_of_ne_nil {n : ℕ} {l : List (Fin n)} (h : l ≠ []) :
    cycleListEdges l =
      insert s(l.getLast h, l.head h) (List.zipWith (s(·, ·)) l l.tail).toFinset := by
  rw [cycleListEdges_def]
  split_ifs with hnil
  · exact absurd hnil h
  · rfl

lemma mem_cycleListEdges_iff {n : ℕ} {l : List (Fin n)} (h : l ≠ []) (e : Sym2 (Fin n)) :
    e ∈ cycleListEdges l ↔
      e = s(l.getLast h, l.head h) ∨ e ∈ List.zipWith (s(·, ·)) l l.tail := by
  rw [cycleListEdges_eq_of_ne_nil h, Finset.mem_insert, List.mem_toFinset]

/-- Dropping the closing endpoint of a Hamiltonian cycle walk `c : G.Walk r r` yields a valid
`IsHamCycleList G c.support.dropLast` with identical undirected edge set. -/
theorem isHamCycleList_walk_support_dropLast {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n}
    {c : G.Walk r r} (hc : c.IsHamiltonianCycle) :
    IsHamCycleList G c.support.dropLast ∧
      cycleListEdges c.support.dropLast = c.edges.toFinset := by
  have hc_len : c.length = n := by simpa [Fintype.card_fin] using hc.length_eq
  have h3 : 3 ≤ n := by rw [← hc_len]; exact hc.isCycle.three_le_length
  have hnotnil : ¬c.Nil := hc.not_nil
  have hconcat : c.dropLast.concat (c.adj_penultimate hnotnil) = c :=
    c.concat_dropLast (c.adj_penultimate hnotnil)
  have hsupp_concat : c.support = c.dropLast.support ++ [r] := by
    conv_lhs => rw [← hconcat]
    exact Walk.support_concat _ _
  have hdl_eq : c.support.dropLast = c.dropLast.support := by
    rw [hsupp_concat, List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
      List.append_nil]
  have hne : c.support.dropLast ≠ [] := by rw [hdl_eq]; exact Walk.support_ne_nil _
  have hhead : c.support.dropLast.head hne = r := by simp only [hdl_eq, Walk.head_support]
  have hlast : c.support.dropLast.getLast hne = c.penultimate := by
    simp only [hdl_eq, Walk.getLast_support]
  have hdl_len : c.support.dropLast.length = n := by
    rw [List.length_dropLast, Walk.length_support, hc_len]; omega
  refine ⟨⟨h3, hdl_len, ?_, ?_, ?_⟩, ?_⟩
  · rw [hdl_eq]; exact hc.isCycle.isPath_dropLast.support_nodup
  · rw [hdl_eq]; exact c.dropLast.isChain_adj_support
  · intro hne'; rw [hhead, hlast]; exact c.adj_penultimate hnotnil
  · rw [cycleListEdges_eq_of_ne_nil hne, hhead, hlast]
    have hedges_concat : c.edges = c.dropLast.edges ++ [s(c.penultimate, r)] := by
      conv_lhs => rw [← hconcat]
      rw [Walk.edges_concat, List.concat_eq_append]
    have hdl_edges :
        List.zipWith (s(·, ·)) c.support.dropLast c.support.dropLast.tail = c.dropLast.edges := by
      rw [hdl_eq, ← Walk.edges_eq_zipWith_support]
    rw [hdl_edges, hedges_concat]
    simp [List.toFinset_append]

private def pathOfHamCycleList {n : ℕ} {G : SimpleGraph (Fin n)} {l : List (Fin n)}
    (hl : IsHamCycleList G l) :
    G.Walk (l.head hl.ne_nil) (l.getLast hl.ne_nil) :=
  walkOfHamList l hl.isChain (List.head?_eq_some_head hl.ne_nil)
    (List.getLast?_eq_some_getLast hl.ne_nil)

private lemma pathOfHamCycleList_isHamiltonian {n : ℕ} {G : SimpleGraph (Fin n)}
    {l : List (Fin n)} (hl : IsHamCycleList G l) :
    (pathOfHamCycleList hl).IsHamiltonian :=
  walkOfHamList_isHamiltonian l hl.nodup (by simpa [Fintype.card_fin] using hl.length_eq)
    hl.isChain _ _

private lemma pathOfHamCycleList_support {n : ℕ} {G : SimpleGraph (Fin n)} {l : List (Fin n)}
    (hl : IsHamCycleList G l) :
    (pathOfHamCycleList hl).support = l :=
  walkOfHamList_support l hl.isChain _ _

/-- Any `IsHamCycleList G l` induces a Hamiltonian cycle walk `c : G.Walk r r` with
`c.edges.toFinset = cycleListEdges l`. -/
theorem IsHamCycleList.exists_walk {n : ℕ} {G : SimpleGraph (Fin n)} {l : List (Fin n)}
    (hl : IsHamCycleList G l) :
    ∃ (r : Fin n) (c : G.Walk r r), c.IsHamiltonianCycle ∧ c.edges.toFinset = cycleListEdges l := by
  let p := pathOfHamCycleList hl
  have hp : p.IsHamiltonian := pathOfHamCycleList_isHamiltonian hl
  have h3 : 3 ≤ Fintype.card (Fin n) := by simpa [Fintype.card_fin] using hl.three_le
  let c : G.Walk (l.getLast hl.ne_nil) (l.getLast hl.ne_nil) :=
    Walk.cons (hl.adj_last_head hl.ne_nil) p
  refine ⟨l.getLast hl.ne_nil, c, hp.cons_of_adj h3 (hl.adj_last_head hl.ne_nil), ?_⟩
  rw [cycleListEdges_eq_of_ne_nil hl.ne_nil]
  change (Walk.cons (hl.adj_last_head hl.ne_nil) p).edges.toFinset = _
  rw [Walk.edges_cons, List.toFinset_cons]
  congr 1
  dsimp only [p, pathOfHamCycleList]
  rw [walkOfHamList_edges]

/-- Equivalence between `G.IsUniquelyHamiltonian` and uniqueness of `cycleListEdges l'` over all
`IsHamCycleList G l'`, given a witness `IsHamCycleList G l`. -/
theorem IsHamCycleList.isUniquelyHamiltonian_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    {l : List (Fin n)} (hl : IsHamCycleList G l) :
    G.IsUniquelyHamiltonian ↔ ∀ l', IsHamCycleList G l' → cycleListEdges l' = cycleListEdges l := by
  obtain ⟨r, c, hc, hce⟩ := hl.exists_walk
  constructor
  · intro hU l' hl'
    obtain ⟨r', c', hc', hc'e⟩ := hl'.exists_walk
    obtain ⟨a, c₀, hc₀, huniq⟩ := SimpleGraph.isUniquelyHamiltonian_iff.mp hU
    rw [← hc'e, ← hce]
    ext e
    simp only [List.mem_toFinset]
    exact (huniq r' c' hc' e).trans (huniq r c hc e).symm
  · intro huniq
    refine SimpleGraph.isUniquelyHamiltonian_iff.mpr ⟨r, c, hc, fun b c' hc' e ↦ ?_⟩
    obtain ⟨hl', hdl_e⟩ := isHamCycleList_walk_support_dropLast hc'
    have heq : c'.edges.toFinset = c.edges.toFinset := by
      rw [← hdl_e, hce]
      exact huniq c'.support.dropLast hl'
    simpa [List.mem_toFinset] using Finset.ext_iff.mp heq e

/-- Two Hamiltonian cycle lists with distinct edge finsets witness `¬ G.IsUniquelyHamiltonian` and
`2 ≤ G.hamCycleCount`. -/
theorem IsHamCycleList.two_le_hamCycleCount_of_ne {n : ℕ} {G : SimpleGraph (Fin n)}
    {l l' : List (Fin n)} (hl : IsHamCycleList G l) (hl' : IsHamCycleList G l')
    (hne : cycleListEdges l' ≠ cycleListEdges l) :
    2 ≤ G.hamCycleCount ∧ ¬ G.IsUniquelyHamiltonian := by
  classical
  obtain ⟨r, c, hc, hce⟩ := hl.exists_walk
  obtain ⟨r', c', hc', hc'e⟩ := hl'.exists_walk
  have hm1 : cycleListEdges l ∈ G.hamCycleEdgeSets := by
    rw [← hce]
    exact mem_hamCycleEdgeSets_iff_isHamiltonianCycle.mpr ⟨r, c, hc, fun _ ↦ List.mem_toFinset⟩
  have hm2 : cycleListEdges l' ∈ G.hamCycleEdgeSets := by
    rw [← hc'e]
    exact mem_hamCycleEdgeSets_iff_isHamiltonianCycle.mpr ⟨r', c', hc', fun _ ↦ List.mem_toFinset⟩
  have hsub : ({cycleListEdges l, cycleListEdges l'} : Finset (Finset (Sym2 (Fin n)))) ⊆
      G.hamCycleEdgeSets := by
    intro S hS
    rw [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl <;> assumption
  have htwo : 2 ≤ G.hamCycleCount := by
    rw [hamCycleCount_def]
    simpa [Finset.card_pair hne.symm] using Finset.card_le_card hsub
  exact ⟨htwo, fun hU ↦ hne (hl.isUniquelyHamiltonian_iff.mp hU l' hl')⟩

end HamCycleList

/-! ### 3. Computable Second Hamiltonian Cycle Algorithm -/

section Algorithm

/-- Total bounds-checked array lookup defaulting to `0`. -/
def getNat (a : Array ℕ) (i : ℕ) : ℕ :=
  if h : i < a.size then a[i] else 0

/-- Helper scanning candidate neighbor vertices `ws` in the DFS branch. -/
def dfsScanList {n : ℕ}
    (go : Fin n → List (Fin n) → ℕ → Option (List (Fin n)) × ℕ)
    (revPath : List (Fin n)) : List (Fin n) → ℕ → Option (List (Fin n)) × ℕ
  | [], steps => (none, steps + 1)
  | w :: ws, steps =>
    let steps1 := steps + 1
    if w ∈ revPath then
      dfsScanList go revPath ws steps1
    else
      let res := go w (w :: revPath) steps1
      match res.1 with
      | some _ => res
      | none => dfsScanList go revPath ws res.2

/-- Exhaustive DFS search over simple Hamiltonian cycles starting at `v₀`, extending `cur`
through unvisited neighbors in `A.adj cur` and testing `cycleListEdges cand ≠ target`. -/
def dfsHamCycle {n : ℕ} (A : SimpleGraph.AdjListGraph n) (v₀ : Fin n)
    (target : Finset (Sym2 (Fin n))) :
    ℕ → Fin n → List (Fin n) → ℕ → Option (List (Fin n)) × ℕ
  | 0, cur, revPath, steps =>
    let cand := revPath.reverse
    let steps' := steps + (A.adj cur).length + 1
    if v₀ ∈ A.adj cur ∧ cycleListEdges cand ≠ target then
      (some cand, steps')
    else
      (none, steps')
  | rem + 1, cur, revPath, steps =>
    dfsScanList (dfsHamCycle A v₀ target rem) revPath (A.adj cur) steps

/-- Fill `posArr` so that `posArr[cyc[k].1] = k` for all `k < cyc.length`, accumulating steps. -/
def buildPosArrAux {n : ℕ} : ℕ → List (Fin n) → Array ℕ → ℕ → Array ℕ × ℕ
  | _, [], pos, steps => (pos, steps)
  | k, v :: vs, pos, steps =>
    buildPosArrAux (k + 1) vs (pos.setIfInBounds v.1 k) (steps + 1)

/-- Stamp every neighbor `u ∈ ws` in `stamp` with `sVal`, accumulating steps. -/
def stampNeighbors {n : ℕ} (sVal : ℕ) :
    List (Fin n) → Array ℕ → ℕ → Array ℕ × ℕ
  | [], stamp, steps => (stamp, steps)
  | u :: us, stamp, steps =>
    stampNeighbors sVal us (stamp.setIfInBounds u.1 sVal) (steps + 1)

/-- Scan neighbors `w ∈ ws` of `cycArr[i + 1]` for `k := posArr[w]` with `i + 2 < k < cycArr.size`
and `stampArr[cycArr[k - 1]] = i + 1`, returning `some (k - 1)` when found. -/
def scanNeighbors {n : ℕ} (i : ℕ) (cycArr : Array (Fin n))
    (posArr stampArr : Array ℕ) : List (Fin n) → ℕ → Option ℕ × ℕ
  | [], steps => (none, steps)
  | w :: ws, steps =>
    let steps' := steps + 1
    let k := getNat posArr w.1
    if h : i + 2 < k ∧ k < cycArr.size then
      let prev := cycArr[k - 1]'(by omega)
      if getNat stampArr prev.1 == i + 1 then
        (some (k - 1), steps')
      else
        scanNeighbors i cycArr posArr stampArr ws steps'
    else
      scanNeighbors i cycArr posArr stampArr ws steps'

/-- Linear-time stamp-array $2$-switch search over `i = 0, ..., n - 2`. -/
def twoSwitchLoop {n : ℕ} (A : SimpleGraph.AdjListGraph n) (cyc : List (Fin n))
    (cycArr : Array (Fin n)) (posArr : Array ℕ) :
    ℕ → ℕ → Array ℕ → ℕ → Option (List (Fin n)) × ℕ
  | 0, _, _, steps => (none, steps)
  | rem + 1, i, stampArr, steps =>
    if h : i + 1 < cycArr.size then
      let u := cycArr[i]'(by omega)
      let v := cycArr[i + 1]'h
      let res1 := stampNeighbors (i + 1) (A.adj u) stampArr (steps + 1)
      let res2 := scanNeighbors i cycArr posArr res1.1 (A.adj v) res1.2
      match res2.1 with
      | some j =>
        let cand :=
          cyc.take (i + 1) ++ ((cyc.drop (i + 1)).take (j - i)).reverse ++ cyc.drop (j + 1)
        (some cand, res2.2 + cyc.length)
      | none => twoSwitchLoop A cyc cycArr posArr rem (i + 1) res1.1 res2.2
    else
      (none, steps)

/-- Linear-time computable algorithm solving `Second Hamiltonian cycle in sP_1-free graphs`:
given `s`, `n`, an adjacency-list graph `A`, and a Hamiltonian cycle `cyc : List (Fin n)`,
returns `(some cyc', steps)` if a second Hamiltonian cycle is found and `(none, steps)` otherwise,
recording the total work count in `.2`. -/
def findSecondHamCycle (s n : ℕ) (A : SimpleGraph.AdjListGraph n) (cyc : List (Fin n)) :
    Option (List (Fin n)) × ℕ :=
  if n < 4 ^ (s + 2) then
    match cyc.head? with
    | none => (none, 1)
    | some v₀ => dfsHamCycle A v₀ (cycleListEdges cyc) (n - 1) v₀ [v₀] 0
  else
    let cycArr := cyc.toArray
    let posRes := buildPosArrAux 0 cyc (Array.replicate n 0) n
    let stampInit := Array.replicate n 0
    twoSwitchLoop A cyc cycArr posRes.1 (n - 1) 0 stampInit posRes.2

lemma findSecondHamCycle_def (s n : ℕ) (A : SimpleGraph.AdjListGraph n) (cyc : List (Fin n)) :
    findSecondHamCycle s n A cyc =
      if n < 4 ^ (s + 2) then
        match cyc.head? with
        | none => (none, 1)
        | some v₀ => dfsHamCycle A v₀ (cycleListEdges cyc) (n - 1) v₀ [v₀] 0
      else
        let cycArr := cyc.toArray
        let posRes := buildPosArrAux 0 cyc (Array.replicate n 0) n
        let stampInit := Array.replicate n 0
        twoSwitchLoop A cyc cycArr posRes.1 (n - 1) 0 stampInit posRes.2 := rfl

end Algorithm

/-! ### 4. Array Invariants and Soundness of `findSecondHamCycle` -/

section Soundness

private lemma getNat_replicate {n i : ℕ} : getNat (Array.replicate n 0) i = 0 := by
  dsimp only [getNat]
  split_ifs <;> simp

private lemma getNat_setIfInBounds {a : Array ℕ} {i x j : ℕ} (hi : i < a.size) :
    getNat (a.setIfInBounds i x) j = if i = j then x else getNat a j := by
  dsimp only [getNat]
  by_cases hj : j < a.size
  · have hj' : j < (a.setIfInBounds i x).size := by simpa [Array.size_setIfInBounds] using hj
    simp only [hj, hj', ↓reduceDIte, Array.getElem_setIfInBounds]
  · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
    simp [hj, hne]

private lemma getNat_setIfInBounds_ne {a : Array ℕ} {i x j : ℕ} (hne : i ≠ j) :
    getNat (a.setIfInBounds i x) j = getNat a j := by
  dsimp only [getNat]
  by_cases hj : j < a.size
  · simp [hj, hne]
  · simp [hj]

private lemma buildPosArrAux_size {n : ℕ} (k : ℕ) (l : List (Fin n)) (pos : Array ℕ)
    (steps : ℕ) : (buildPosArrAux k l pos steps).1.size = pos.size := by
  induction l generalizing k pos steps with
  | nil => rfl
  | cons _ _ ih => dsimp only [buildPosArrAux]; rw [ih, Array.size_setIfInBounds]

private lemma buildPosArrAux_notMem {n : ℕ} {v : Fin n} (k : ℕ) (xs : List (Fin n))
    (hnv : v ∉ xs) (pos : Array ℕ) (steps : ℕ) :
    getNat (buildPosArrAux k xs pos steps).1 v.1 = getNat pos v.1 := by
  induction xs generalizing k pos steps with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [buildPosArrAux]
    have hvx : x ≠ v := fun h ↦ hnv (h ▸ List.mem_cons_self)
    rw [ih (k + 1) (fun h ↦ hnv (List.mem_cons_of_mem x h)),
      getNat_setIfInBounds_ne (Fin.val_ne_of_ne hvx)]

private lemma buildPosArrAux_spec {n : ℕ} (k : ℕ) (l : List (Fin n)) (hnd : l.Nodup)
    (pos : Array ℕ) (hsz : pos.size = n) (steps : ℕ) :
    ∀ t (ht : t < l.length), getNat (buildPosArrAux k l pos steps).1 (l[t]'ht).1 = k + t := by
  induction l generalizing k pos steps with
  | nil => intro t ht; simp at ht
  | cons v vs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hv_vs, hnd_vs⟩
    have hsz1 : (pos.setIfInBounds v.1 k).size = n := by rw [Array.size_setIfInBounds, hsz]
    intro t ht
    cases t with
    | zero =>
      dsimp only [buildPosArrAux]
      rw [List.getElem_cons_zero, buildPosArrAux_notMem (k + 1) vs hv_vs,
        getNat_setIfInBounds (hsz ▸ v.2)]
      simp
    | succ t =>
      have ht' : t < vs.length := by simpa using ht
      simpa [buildPosArrAux, Nat.add_assoc, Nat.add_comm 1 t] using
        ih (k + 1) hnd_vs (pos.setIfInBounds v.1 k) hsz1 (steps + 1) t ht'

private lemma stampNeighbors_size {n : ℕ} (sVal : ℕ) (ws : List (Fin n)) (stamp : Array ℕ)
    (steps : ℕ) : (stampNeighbors sVal ws stamp steps).1.size = stamp.size := by
  induction ws generalizing stamp steps with
  | nil => rfl
  | cons _ _ ih => dsimp only [stampNeighbors]; rw [ih, Array.size_setIfInBounds]

private lemma stampNeighbors_spec {n : ℕ} (sVal : ℕ) (ws : List (Fin n)) (stamp : Array ℕ)
    (hsz : stamp.size = n) (steps : ℕ) (x : Fin n) :
    getNat (stampNeighbors sVal ws stamp steps).1 x.1 =
      if x ∈ ws then sVal else getNat stamp x.1 := by
  induction ws generalizing stamp steps with
  | nil => simp [stampNeighbors]
  | cons u us ih =>
    have hsz1 : (stamp.setIfInBounds u.1 sVal).size = n := by rw [Array.size_setIfInBounds, hsz]
    dsimp only [stampNeighbors]
    rw [ih _ hsz1 (steps + 1), getNat_setIfInBounds (hsz ▸ u.2)]
    by_cases hxu : x = u
    · subst hxu; simp
    · have hne : u.1 ≠ x.1 := fun h ↦ hxu (Fin.ext h.symm)
      simp [List.mem_cons, hxu, hne]

private lemma getNat_posArr_spec {n : ℕ} {cyc : List (Fin n)} (hlen : cyc.length = n)
    (hnd : cyc.Nodup) {posArr : Array ℕ}
    (hpos : ∀ t (ht : t < cyc.length), getNat posArr (cyc[t]'ht).1 = t) (w : Fin n) :
    let k := getNat posArr w.1
    ∃ ht : k < cyc.length, cyc[k]'ht = w ∧ ∀ t (ht' : t < cyc.length), cyc[t]'ht' = w ↔ t = k := by
  have hw_mem : w ∈ cyc := by
    have hcard : cyc.toFinset.card = (Finset.univ : Finset (Fin n)).card := by
      rw [List.toFinset_card_of_nodup hnd, hlen, Finset.card_univ, Fintype.card_fin]
    exact List.mem_toFinset.mp (Finset.eq_univ_of_card _ hcard ▸ Finset.mem_univ w)
  obtain ⟨t₀, ht₀, hwt₀⟩ := List.mem_iff_getElem.mp hw_mem
  have hk_eq : getNat posArr w.1 = t₀ := by simpa [hwt₀] using hpos t₀ ht₀
  refine ⟨hk_eq ▸ ht₀, by simpa [hk_eq] using hwt₀, fun t ht' ↦ ?_⟩
  rw [hk_eq]
  exact ⟨fun htw ↦ hnd.getElem_inj_iff.mp (htw.trans hwt₀.symm), fun h ↦ h ▸ hwt₀⟩

private lemma dfsScanList_sound_aux {n : ℕ}
    {go : Fin n → List (Fin n) → ℕ → Option (List (Fin n)) × ℕ}
    {revPath : List (Fin n)} {ws : List (Fin n)} {steps : ℕ} {cand : List (Fin n)}
    (hsome : (dfsScanList go revPath ws steps).1 = some cand) :
    ∃ w ∈ ws, ∃ s : ℕ, w ∉ revPath ∧ (go w (w :: revPath) s).1 = some cand := by
  induction ws generalizing steps with
  | nil => simp [dfsScanList] at hsome
  | cons w ws ih =>
    dsimp only [dfsScanList] at hsome
    split_ifs at hsome with hw
    · obtain ⟨u, hu, s, hnu, hgo⟩ := ih hsome
      exact ⟨u, List.mem_cons_of_mem w hu, s, hnu, hgo⟩
    · cases hres : go w (w :: revPath) (steps + 1) with
      | mk opt st =>
        rw [hres] at hsome
        cases opt with
        | some c =>
          dsimp only at hsome
          obtain rfl := Option.some.inj hsome
          exact ⟨w, List.mem_cons_self, steps + 1, hw, by simp [hres]⟩
        | none =>
          dsimp only at hsome
          obtain ⟨u, hu, s, hnu, hgo⟩ := ih hsome
          exact ⟨u, List.mem_cons_of_mem w hu, s, hnu, hgo⟩

private lemma dfsHamCycle_sound {n : ℕ} {A : SimpleGraph.AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) (h3 : 3 ≤ n)
    {v₀ : Fin n} {target : Finset (Sym2 (Fin n))} :
    ∀ (rem : ℕ) (cur : Fin n) (revPath : List (Fin n)) (steps : ℕ) (cand : List (Fin n)),
      (hne : revPath ≠ []) → revPath.head hne = cur → revPath.getLast hne = v₀ →
      revPath.Nodup → revPath.IsChain G.Adj → revPath.length + rem = n →
      (dfsHamCycle A v₀ target rem cur revPath steps).1 = some cand →
      IsHamCycleList G cand ∧ cycleListEdges cand ≠ target
  | 0, cur, revPath, steps, cand, hne, hhead, hlast, hnd, hchain, hlen, hsome => by
    dsimp only [dfsHamCycle] at hsome
    split_ifs at hsome with hcond
    obtain rfl := Option.some.inj hsome
    have hadjG : G.Adj cur v₀ := (hA.mem_adj_iff cur v₀).mp hcond.1
    have hrev_ch : revPath.reverse.IsChain G.Adj := by
      rw [List.isChain_reverse]
      have hsym : (fun a b ↦ G.Adj b a) = G.Adj :=
        funext fun a ↦ funext fun b ↦ propext (G.adj_comm b a)
      rwa [hsym]
    refine ⟨⟨h3, by rw [List.length_reverse]; omega, List.nodup_reverse.mpr hnd, hrev_ch,
      fun h ↦ by rw [List.getLast_reverse, List.head_reverse, hhead, hlast]; exact hadjG⟩,
      hcond.2⟩
  | rem + 1, cur, revPath, steps, cand, hne, hhead, hlast, hnd, hchain, hlen, hsome => by
    dsimp only [dfsHamCycle] at hsome
    obtain ⟨w, hw, s, hnw, hgo⟩ := dfsScanList_sound_aux hsome
    have hadjG : G.Adj cur w := (hA.mem_adj_iff cur w).mp hw
    have hchain' : (w :: revPath).IsChain G.Adj := by
      cases revPath with
      | nil => exact absurd rfl hne
      | cons x xs =>
        rw [List.head_cons] at hhead
        subst hhead
        exact List.isChain_cons_cons.mpr ⟨hadjG.symm, hchain⟩
    exact dfsHamCycle_sound hA h3 rem w (w :: revPath) s cand (List.cons_ne_nil w revPath)
      rfl (by simpa [List.getLast_cons hne] using hlast) (List.nodup_cons.mpr ⟨hnw, hnd⟩)
      hchain' (by rw [List.length_cons]; omega) hgo

private lemma scanNeighbors_sound {n : ℕ} {i : ℕ} {cycArr : Array (Fin n)}
    {posArr stampArr : Array ℕ} {ws : List (Fin n)} {steps j : ℕ}
    (hsome : (scanNeighbors i cycArr posArr stampArr ws steps).1 = some j) :
    ∃ w ∈ ws,
      let k := getNat posArr w.1
      i + 2 < k ∧ k < cycArr.size ∧ j = k - 1 ∧
        ∃ hj : j < cycArr.size, getNat stampArr (cycArr[j]'hj).1 = i + 1 := by
  induction ws generalizing steps with
  | nil => simp [scanNeighbors] at hsome
  | cons w ws ih =>
    dsimp only [scanNeighbors] at hsome
    split_ifs at hsome with h1 h2
    · obtain rfl := Option.some.inj hsome
      simp only [beq_iff_eq] at h2
      exact ⟨w, List.mem_cons_self, h1.1, h1.2, rfl, by omega, h2⟩
    · obtain ⟨u, hu, hrest⟩ := ih hsome; exact ⟨u, List.mem_cons_of_mem w hu, hrest⟩
    · obtain ⟨u, hu, hrest⟩ := ih hsome; exact ⟨u, List.mem_cons_of_mem w hu, hrest⟩

private lemma getVert_pathOfHamCycleList {n : ℕ} {G : SimpleGraph (Fin n)} {l : List (Fin n)}
    (hl : IsHamCycleList G l) {t : ℕ} (ht : t < l.length) :
    (pathOfHamCycleList hl).getVert t = l[t]'ht := by
  have hsupp : (pathOfHamCycleList hl).support = l := pathOfHamCycleList_support hl
  have hp_len : t ≤ (pathOfHamCycleList hl).length := by
    have := (pathOfHamCycleList_isHamiltonian hl).length_eq
    rw [Fintype.card_fin] at this
    have := hl.length_eq
    omega
  rw [Walk.getVert_eq_support_getElem _ hp_len]
  simp [hsupp]

private lemma notMem_edges_of_path_lt {V : Type*} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) {i j : ℕ} (hij : i + 1 < j) (hj : j ≤ p.length) :
    s(p.getVert i, p.getVert j) ∉ p.edges := by
  intro hmem
  obtain ⟨k, hk_lt, hk_eq⟩ := (Walk.mk_mem_edges_iff_exists p).mp hmem
  have hinj := hp.getVert_injOn
  rcases Sym2.eq_iff.mp hk_eq with ⟨hki, hkj⟩ | ⟨hkj, hki⟩
  · have := hinj (by omega : k ≤ p.length) (by omega : i ≤ p.length) hki
    have := hinj (by omega : k + 1 ≤ p.length) hj hkj
    omega
  · have := hinj (by omega : k ≤ p.length) hj hkj
    have := hinj (by omega : k + 1 ≤ p.length) (by omega : i ≤ p.length) hki
    omega

private lemma twoSwitchList_isHamCycleList_and_ne {n : ℕ} {G : SimpleGraph (Fin n)}
    {cyc : List (Fin n)} (hcyc : IsHamCycleList G cyc) {i j : ℕ}
    (hij : i + 1 < j) (hj : j + 1 < n)
    (h1 : G.Adj (cyc[i]'(by have := hcyc.length_eq; omega))
      (cyc[j]'(by have := hcyc.length_eq; omega)))
    (h2 : G.Adj (cyc[i + 1]'(by have := hcyc.length_eq; omega))
      (cyc[j + 1]'(by have := hcyc.length_eq; omega))) :
    let cand :=
      cyc.take (i + 1) ++ ((cyc.drop (i + 1)).take (j - i)).reverse ++ cyc.drop (j + 1)
    IsHamCycleList G cand ∧ cycleListEdges cand ≠ cycleListEdges cyc := by
  have hlen : cyc.length = n := hcyc.length_eq
  let p := pathOfHamCycleList hcyc
  have hp : p.IsHamiltonian := pathOfHamCycleList_isHamiltonian hcyc
  have hp_len : p.length = n - 1 := by rw [hp.length_eq, Fintype.card_fin]
  have hp_supp : p.support = cyc := pathOfHamCycleList_support hcyc
  have hj_le : j + 1 ≤ p.length := by rw [hp_len]; omega
  have h1' : G.Adj (p.getVert i) (p.getVert j) := by
    rwa [getVert_pathOfHamCycleList hcyc (by omega), getVert_pathOfHamCycleList hcyc (by omega)]
  have h2' : G.Adj (p.getVert (i + 1)) (p.getVert (j + 1)) := by
    rwa [getVert_pathOfHamCycleList hcyc (by omega), getVert_pathOfHamCycleList hcyc (by omega)]
  let p' := twoSwitchWalk p hp hij hj_le h1' h2'
  have hp'_supp : p'.support =
      cyc.take (i + 1) ++ ((cyc.drop (i + 1)).take (j - i)).reverse ++ cyc.drop (j + 1) := by
    simpa [hp_supp] using twoSwitchWalk_support p hp hij hj_le h1' h2'
  have hp'_ham : p'.IsHamiltonian := twoSwitchWalk_isHamiltonian hp hij hj_le h1' h2'
  have hcand_ne : p'.support ≠ [] := Walk.support_ne_nil p'
  have hcand_len : p'.support.length = n := by
    rw [(twoSwitchWalk_support_perm p hp hij hj_le h1' h2').length_eq, hp_supp, hlen]
  have hcand_isHam : IsHamCycleList G p'.support :=
    ⟨hcyc.three_le, hcand_len, hp'_ham.isPath.support_nodup, p'.isChain_adj_support, fun _ ↦ by
      rw [Walk.getLast_support, Walk.head_support]; exact hcyc.adj_last_head hcyc.ne_nil⟩
  have he_in : s(p.getVert i, p.getVert j) ∈ cycleListEdges p'.support := by
    rw [mem_cycleListEdges_iff hcand_ne, ← Walk.edges_eq_zipWith_support]
    exact Or.inr ((twoSwitchWalk_edges_iff hp hij hj_le h1' h2' _).mpr (Or.inr (Or.inl rfl)))
  have he_not_in : s(p.getVert i, p.getVert j) ∉ cycleListEdges cyc := by
    rw [mem_cycleListEdges_iff hcyc.ne_nil, not_or]
    constructor
    · intro heq
      have hhead0 : cyc.head hcyc.ne_nil = p.getVert 0 := by
        rw [getVert_pathOfHamCycleList hcyc (by omega), List.head_eq_getElem]
      have hlastn : cyc.getLast hcyc.ne_nil = p.getVert (n - 1) := by
        rw [getVert_pathOfHamCycleList hcyc (by omega), List.getLast_eq_getElem]; simp [hlen]
      have hsym2 : s(cyc.getLast hcyc.ne_nil, cyc.head hcyc.ne_nil) =
          s(p.getVert (n - 1), p.getVert 0) := by
        simp only [Sym2.eq_iff]
        exact Or.inl ⟨hlastn, hhead0⟩
      have heq' : s(p.getVert i, p.getVert j) = s(p.getVert (n - 1), p.getVert 0) :=
        heq.trans hsym2
      rcases Sym2.eq_iff.mp heq' with ⟨hi_last, _⟩ | ⟨_, hj_last⟩
      · have := hp.isPath.getVert_injOn (by omega : i ≤ p.length)
          (by omega : n - 1 ≤ p.length) hi_last; omega
      · have := hp.isPath.getVert_injOn (by omega : j ≤ p.length)
          (by omega : n - 1 ≤ p.length) hj_last; omega
    · have hnot := notMem_edges_of_path_lt hp.isPath hij (by rw [hp_len]; omega)
      rwa [Walk.edges_eq_zipWith_support, hp_supp] at hnot
  refine ⟨?_, ?_⟩
  · simpa [hp'_supp] using hcand_isHam
  · intro heq
    rw [hp'_supp, heq] at he_in
    exact he_not_in he_in

private lemma twoSwitchLoop_sound {n : ℕ} {A : SimpleGraph.AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) {cyc : List (Fin n)}
    (hcyc : IsHamCycleList G cyc) {posArr : Array ℕ}
    (hpos : ∀ t (ht : t < cyc.length), getNat posArr (cyc[t]'ht).1 = t) :
    ∀ (rem i : ℕ) (stampArr : Array ℕ) (steps : ℕ) (cand : List (Fin n)),
      stampArr.size = n →
      (∀ x : Fin n, getNat stampArr x.1 ≤ i) →
      (twoSwitchLoop A cyc cyc.toArray posArr rem i stampArr steps).1 = some cand →
      IsHamCycleList G cand ∧ cycleListEdges cand ≠ cycleListEdges cyc
  | 0, _, _, _, _, _, _, hsome => by simp [twoSwitchLoop] at hsome
  | rem + 1, i, stampArr, steps, cand, hst_sz, hst_le, hsome => by
    dsimp only [twoSwitchLoop] at hsome
    have hlen : cyc.length = n := hcyc.length_eq
    split_ifs at hsome with hlt
    have hlt_cyc : i + 1 < cyc.length := by simpa [List.size_toArray] using hlt
    let u := cyc.toArray[i]'(by rw [List.size_toArray]; omega)
    let v := cyc.toArray[i + 1]'hlt
    have hu_eq : u = cyc[i]'(by omega) := List.getElem_toArray _
    have hv_eq : v = cyc[i + 1]'hlt_cyc := List.getElem_toArray _
    let res1 := stampNeighbors (i + 1) (A.adj u) stampArr (steps + 1)
    have hres1_sz : res1.1.size = n := by rw [stampNeighbors_size, hst_sz]
    have hres1_spec : ∀ x : Fin n, getNat res1.1 x.1 = if x ∈ A.adj u then i + 1 else
        getNat stampArr x.1 :=
      stampNeighbors_spec (i + 1) (A.adj u) stampArr hst_sz (steps + 1)
    have hres1_le : ∀ x : Fin n, getNat res1.1 x.1 ≤ i + 1 := fun x ↦ by
      rw [hres1_spec x]; split_ifs; exacts [le_rfl, Nat.le_succ_of_le (hst_le x)]
    let res2 := scanNeighbors i cyc.toArray posArr res1.1 (A.adj v) res1.2
    cases hscan : res2.1 with
    | some j =>
      rw [hscan] at hsome
      dsimp only at hsome
      obtain rfl := Option.some.inj hsome
      obtain ⟨w, hw, hk_gt, hk_lt, rfl, _, hstamp_eq⟩ := scanNeighbors_sound hscan
      have hk_lt_cyc : getNat posArr w.1 < cyc.length := by simpa [List.size_toArray] using hk_lt
      have ⟨_, hcycw, _⟩ := getNat_posArr_spec hlen hcyc.nodup hpos w
      let j₀ := getNat posArr w.1 - 1
      have hj₀_lt : j₀ + 1 < n := by dsimp only [j₀]; omega
      have hij₀ : i + 1 < j₀ := by dsimp only [j₀]; omega
      have h_prev_eq : cyc.toArray[j₀]'(by rw [List.size_toArray, hlen]; omega) =
          cyc[j₀]'(by omega) := List.getElem_toArray _
      have hprev_mem : cyc[j₀]'(by omega) ∈ A.adj u := by
        rw [h_prev_eq, hres1_spec] at hstamp_eq
        split_ifs at hstamp_eq with hmem
        · exact hmem
        · have := hst_le (cyc[j₀]'(by omega)); omega
      have h1 : G.Adj (cyc[i]'(by omega)) (cyc[j₀]'(by omega)) := by
        have h1' : G.Adj u (cyc[j₀]'(by omega)) := (hA.mem_adj_iff u _).mp hprev_mem
        rwa [hu_eq] at h1'
      have h2 : G.Adj (cyc[i + 1]'(by omega)) (cyc[j₀ + 1]'(by omega)) := by
        have heq_w : cyc[j₀ + 1]'(by omega) = w := by
          simpa [j₀, show getNat posArr w.1 - 1 + 1 = getNat posArr w.1 by omega] using hcycw
        have h2' : G.Adj v w := (hA.mem_adj_iff v w).mp hw
        rwa [hv_eq, ← heq_w] at h2'
      exact twoSwitchList_isHamCycleList_and_ne hcyc hij₀ hj₀_lt h1 h2
    | none =>
      rw [hscan] at hsome
      exact twoSwitchLoop_sound hA hcyc hpos rem (i + 1) res1.1 res2.2 cand hres1_sz hres1_le hsome

/-- **Soundness of `findSecondHamCycle`**: whenever `(findSecondHamCycle s n A cyc).1 = some cyc'`,
`cyc'` is a Hamiltonian cycle in `G` whose edge set differs from `cyc`. -/
theorem findSecondHamCycle_sound {s n : ℕ} {A : SimpleGraph.AdjListGraph n}
    {G : SimpleGraph (Fin n)} {cyc cyc' : List (Fin n)}
    (hA : A.Represents G) (hcyc : IsHamCycleList G cyc)
    (hsome : (findSecondHamCycle s n A cyc).1 = some cyc') :
    IsHamCycleList G cyc' ∧ cycleListEdges cyc' ≠ cycleListEdges cyc := by
  rw [findSecondHamCycle_def] at hsome
  split_ifs at hsome with hlt
  · cases hhead : cyc.head? with
    | none => simp [hhead] at hsome
    | some v₀ =>
      rw [hhead] at hsome
      exact dfsHamCycle_sound hA hcyc.three_le (n - 1) v₀ [v₀] 0 cyc'
        (List.cons_ne_nil v₀ []) rfl rfl (List.nodup_singleton v₀)
        (List.isChain_singleton v₀) (by have := hcyc.three_le; simp; omega) hsome
  · have hpos : ∀ t (ht : t < cyc.length),
        getNat (buildPosArrAux 0 cyc (Array.replicate n 0) n).1 (cyc[t]'ht).1 = t := by
      intro t ht
      simpa using buildPosArrAux_spec 0 cyc hcyc.nodup (Array.replicate n 0)
        Array.size_replicate n t ht
    exact twoSwitchLoop_sound hA hcyc hpos (n - 1) 0 (Array.replicate n 0) _ cyc'
      Array.size_replicate (fun x ↦ by simp [getNat_replicate]) hsome

/-- If `findSecondHamCycle` returns `some cyc'`, then `G` is not uniquely Hamiltonian. -/
theorem findSecondHamCycle_not_isUniquelyHamiltonian {s n : ℕ} {A : SimpleGraph.AdjListGraph n}
    {G : SimpleGraph (Fin n)} {cyc cyc' : List (Fin n)}
    (hA : A.Represents G) (hcyc : IsHamCycleList G cyc)
    (hsome : (findSecondHamCycle s n A cyc).1 = some cyc') :
    ¬ G.IsUniquelyHamiltonian :=
  (hcyc.two_le_hamCycleCount_of_ne (findSecondHamCycle_sound hA hcyc hsome).1
    (findSecondHamCycle_sound hA hcyc hsome).2).2

/-- If `findSecondHamCycle` returns `some cyc'`, then `2 ≤ G.hamCycleCount`. -/
theorem findSecondHamCycle_two_le_hamCycleCount {s n : ℕ} {A : SimpleGraph.AdjListGraph n}
    {G : SimpleGraph (Fin n)} {cyc cyc' : List (Fin n)}
    (hA : A.Represents G) (hcyc : IsHamCycleList G cyc)
    (hsome : (findSecondHamCycle s n A cyc).1 = some cyc') :
    2 ≤ G.hamCycleCount :=
  (hcyc.two_le_hamCycleCount_of_ne (findSecondHamCycle_sound hA hcyc hsome).1
    (findSecondHamCycle_sound hA hcyc hsome).2).1

end Soundness

/-! ### 5. Completeness on $sP_1$-Free Graphs -/

section Completeness

private lemma dfsScanList_complete {n : ℕ}
    {go : Fin n → List (Fin n) → ℕ → Option (List (Fin n)) × ℕ}
    {revPath : List (Fin n)} {ws : List (Fin n)} (w : Fin n)
    (hw : w ∈ ws) (hnw : w ∉ revPath)
    (hgo : ∀ s, (go w (w :: revPath) s).1.isSome) :
    ∀ steps, (dfsScanList go revPath ws steps).1.isSome := by
  induction ws with
  | nil => simp at hw
  | cons u us ih =>
    intro steps
    dsimp only [dfsScanList]
    rcases List.mem_cons.mp hw with rfl | hmem
    · simp only [hnw, ↓reduceIte]
      have hres := hgo (steps + 1)
      cases hval : (go w (w :: revPath) (steps + 1)).1 with
      | none => simp [hval] at hres
      | some c => simp [hval]
    · split_ifs with hu
      · exact ih hmem (steps + 1)
      · cases hval : (go u (u :: revPath) (steps + 1)).1 with
        | some c => simp [hval]
        | none => exact ih hmem _

private lemma dfsHamCycle_complete {n : ℕ} {A : SimpleGraph.AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G)
    {v₀ : Fin n} {target : Finset (Sym2 (Fin n))} {cand' : List (Fin n)}
    (hcand' : IsHamCycleList G cand') (hne_t : cycleListEdges cand' ≠ target) :
    ∀ (rem : ℕ) (cur : Fin n) (revPath : List (Fin n)) (steps : ℕ),
      (hne : revPath ≠ []) → revPath.head hne = cur → revPath.getLast hne = v₀ →
      revPath.length + rem = n → revPath.reverse <+: cand' →
      (dfsHamCycle A v₀ target rem cur revPath steps).1.isSome
  | 0, cur, revPath, steps, hne, hhead, hlast, hlen, hpref => by
    dsimp only [dfsHamCycle]
    obtain ⟨suf, hsuf⟩ := hpref
    have hsuf_nil : suf = [] := by
      have hl := congrArg List.length hsuf
      rw [List.length_append, List.length_reverse, hcand'.length_eq] at hl
      exact List.eq_nil_of_length_eq_zero (by omega)
    rw [hsuf_nil, List.append_nil] at hsuf
    have hadjG : G.Adj cur v₀ := by
      have h1 : cand'.getLast hcand'.ne_nil = cur := by
        simpa [← hsuf, List.getLast_reverse] using hhead
      have h2 : cand'.head hcand'.ne_nil = v₀ := by
        simpa [← hsuf, List.head_reverse] using hlast
      rw [← h1, ← h2]
      exact hcand'.adj_last_head hcand'.ne_nil
    have hcond : v₀ ∈ A.adj cur ∧ cycleListEdges revPath.reverse ≠ target :=
      ⟨(hA.mem_adj_iff cur v₀).mpr hadjG, by simpa [hsuf] using hne_t⟩
    simp [hcond]
  | rem + 1, cur, revPath, steps, hne, hhead, hlast, hlen, hpref => by
    dsimp only [dfsHamCycle]
    obtain ⟨suf, hsuf⟩ := hpref
    have hsuf_len : suf.length = rem + 1 := by
      have hl := congrArg List.length hsuf
      rw [List.length_append, List.length_reverse, hcand'.length_eq] at hl
      omega
    cases suf with
    | nil => simp at hsuf_len
    | cons w suf' =>
      have hrev_ne : revPath.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
      have hadjG : G.Adj cur w := by
        have hch : (revPath.reverse ++ (w :: suf')).IsChain G.Adj := hsuf ▸ hcand'.isChain
        have hrel := hch.rel_getLast_head_of_append hrev_ne (List.cons_ne_nil w suf')
        simpa [List.getLast_reverse, hhead] using hrel
      have hnw : w ∉ revPath := by
        have hnd : (revPath.reverse ++ (w :: suf')).Nodup := hsuf ▸ hcand'.nodup
        rw [List.nodup_append] at hnd
        intro hmem
        exact hnd.2.2 w (List.mem_reverse.mpr hmem) w List.mem_cons_self rfl
      have hpref' : (w :: revPath).reverse <+: cand' :=
        ⟨suf', by rw [List.reverse_cons, List.append_assoc, List.singleton_append, hsuf]⟩
      refine dfsScanList_complete w ((hA.mem_adj_iff cur w).mpr hadjG) hnw (fun s ↦ ?_) steps
      exact dfsHamCycle_complete hA hcand' hne_t rem w (w :: revPath) s
        (List.cons_ne_nil w revPath) rfl (by simpa [List.getLast_cons hne] using hlast)
        (by rw [List.length_cons]; omega) hpref'

private lemma exists_hamCycleList_head_eq_of_ne {n : ℕ} {G : SimpleGraph (Fin n)}
    {cyc l' : List (Fin n)} (hcyc : IsHamCycleList G cyc) (hl' : IsHamCycleList G l')
    (hne : cycleListEdges l' ≠ cycleListEdges cyc) :
    ∃ cand' : List (Fin n), IsHamCycleList G cand' ∧
      cand'.head? = cyc.head? ∧ cycleListEdges cand' ≠ cycleListEdges cyc := by
  cases hcyc_eq : cyc with
  | nil => exact absurd hcyc_eq hcyc.ne_nil
  | cons v₀ vs =>
    obtain ⟨r, c, hc, hce⟩ := hl'.exists_walk
    have hv₀_mem : v₀ ∈ c.support := hc.mem_support v₀
    let c' := c.rotate v₀ hv₀_mem
    have hc' : c'.IsHamiltonianCycle := hc.rotate hv₀_mem
    obtain ⟨hcand', hce'⟩ := isHamCycleList_walk_support_dropLast hc'
    have hhead' : c'.support.dropLast.head? = some v₀ := by
      rw [List.head?_eq_some_head hcand'.ne_nil, List.head_eq_getElem, List.getElem_dropLast,
        ← List.head_eq_getElem (Walk.support_ne_nil c'), Walk.head_support]
    have hce_eq : cycleListEdges c'.support.dropLast = cycleListEdges l' := by
      rw [hce', ← hce]
      ext e
      simp only [List.mem_toFinset]
      exact (c.rotate_edges v₀ hv₀_mem).mem_iff
    exact ⟨c'.support.dropLast, hcand', by simp [hhead'], by rw [hce_eq, ← hcyc_eq]; exact hne⟩

private lemma scanNeighbors_isSome_of_exists {n : ℕ} {i : ℕ} {cyc : List (Fin n)}
    (hlen : cyc.length = n) (hnd : cyc.Nodup) {posArr stampArr : Array ℕ}
    (hpos : ∀ t (ht : t < cyc.length), getNat posArr (cyc[t]'ht).1 = t) (ws : List (Fin n))
    (hex : ∃ (j : ℕ) (hj : j + 1 < n), i + 1 < j ∧ (cyc[j + 1]'(by omega)) ∈ ws ∧
      getNat stampArr (cyc[j]'(by omega)).1 = i + 1) (steps : ℕ) :
    (scanNeighbors i cyc.toArray posArr stampArr ws steps).1.isSome := by
  induction ws generalizing steps with
  | nil => obtain ⟨_, _, _, hmem, _⟩ := hex; simp at hmem
  | cons w ws ih =>
    dsimp only [scanNeighbors]
    split_ifs with h1 h2
    · rfl
    · refine ih ?_ (steps + 1)
      obtain ⟨j, hj, hij, hmem, hst⟩ := hex
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exfalso
        have ⟨_, _, huniq⟩ := getNat_posArr_spec hlen hnd hpos (cyc[j + 1]'(by omega))
        have hk_eq : getNat posArr (cyc[j + 1]'(by omega)).1 = j + 1 :=
          ((huniq (j + 1) (by omega)).mp rfl).symm
        have hprev_eq : cyc.toArray[getNat posArr (cyc[j + 1]'(by omega)).1 - 1]'(by omega) =
            cyc[j]'(by omega) := by
          rw [List.getElem_toArray]; congr 1; omega
        simp only [hprev_eq, hst, beq_self_eq_true, not_true_eq_false] at h2
      · exact ⟨j, hj, hij, hmem', hst⟩
    · refine ih ?_ (steps + 1)
      obtain ⟨j, hj, hij, hmem, hst⟩ := hex
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exfalso
        have ⟨_, _, huniq⟩ := getNat_posArr_spec hlen hnd hpos (cyc[j + 1]'(by omega))
        have hk_eq : getNat posArr (cyc[j + 1]'(by omega)).1 = j + 1 :=
          ((huniq (j + 1) (by omega)).mp rfl).symm
        apply h1
        rw [hk_eq, List.size_toArray, hlen]
        omega
      · exact ⟨j, hj, hij, hmem', hst⟩

private lemma twoSwitchLoop_isSome_of_exists {n : ℕ} {A : SimpleGraph.AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) {cyc : List (Fin n)}
    (hcyc : IsHamCycleList G cyc) {posArr : Array ℕ}
    (hpos : ∀ t (ht : t < cyc.length), getNat posArr (cyc[t]'ht).1 = t) :
    ∀ (rem i : ℕ) (stampArr : Array ℕ) (steps : ℕ),
      i + rem = n - 1 → stampArr.size = n → (∀ x : Fin n, getNat stampArr x.1 ≤ i) →
      (∃ (i₀ j₀ : ℕ) (hij : i₀ + 1 < j₀) (hj : j₀ + 1 < n), i ≤ i₀ ∧
        G.Adj (cyc[i₀]'(by rw [hcyc.length_eq]; omega))
          (cyc[j₀]'(by rw [hcyc.length_eq]; omega)) ∧
        G.Adj (cyc[i₀ + 1]'(by rw [hcyc.length_eq]; omega))
          (cyc[j₀ + 1]'(by rw [hcyc.length_eq]; omega))) →
      (twoSwitchLoop A cyc cyc.toArray posArr rem i stampArr steps).1.isSome
  | 0, i, _, _, hrem, _, _, hex => by obtain ⟨i₀, _, _, hj, hi, _, _⟩ := hex; omega
  | rem + 1, i, stampArr, steps, hrem, hst_sz, hst_le, hex => by
    dsimp only [twoSwitchLoop]
    have hlen : cyc.length = n := hcyc.length_eq
    have hlt_arr : i + 1 < cyc.toArray.size := by rw [List.size_toArray, hlen]; omega
    split_ifs
    let u := cyc.toArray[i]'(by omega)
    let v := cyc.toArray[i + 1]'hlt_arr
    have hu_eq : u = cyc[i]'(by omega) := List.getElem_toArray _
    have hv_eq : v = cyc[i + 1]'(by omega) := List.getElem_toArray _
    let res1 := stampNeighbors (i + 1) (A.adj u) stampArr (steps + 1)
    have hres1_sz : res1.1.size = n := by rw [stampNeighbors_size, hst_sz]
    have hres1_spec : ∀ x : Fin n, getNat res1.1 x.1 = if x ∈ A.adj u then i + 1 else
        getNat stampArr x.1 :=
      stampNeighbors_spec (i + 1) (A.adj u) stampArr hst_sz (steps + 1)
    have hres1_le : ∀ x : Fin n, getNat res1.1 x.1 ≤ i + 1 := fun x ↦ by
      rw [hres1_spec x]; split_ifs; exacts [le_rfl, Nat.le_succ_of_le (hst_le x)]
    let res2 := scanNeighbors i cyc.toArray posArr res1.1 (A.adj v) res1.2
    obtain ⟨i₀, j₀, hij, hj, hi, hadj1, hadj2⟩ := hex
    rcases eq_or_lt_of_le hi with rfl | hi_lt
    · have hscan : res2.1.isSome := by
        refine scanNeighbors_isSome_of_exists hlen hcyc.nodup hpos (A.adj v)
          ⟨j₀, hj, hij, ?_, ?_⟩ res1.2
        · rw [hv_eq]; exact (hA.mem_adj_iff (cyc[i + 1]'(by omega)) _).mpr hadj2
        · rw [hres1_spec]
          split_ifs with hmem
          · rfl
          · exact absurd ((hA.mem_adj_iff (cyc[i]'(by omega)) _).mpr hadj1) (hu_eq ▸ hmem)
      cases hval : res2.1 with
      | none =>
        rw [hval] at hscan
        simp at hscan
      | some j => dsimp only; rfl
    · cases hval : res2.1 with
      | some j => dsimp only; rfl
      | none =>
        dsimp only
        exact twoSwitchLoop_isSome_of_exists hA hcyc hpos rem (i + 1) res1.1 res2.2
          (by omega) hres1_sz hres1_le ⟨i₀, j₀, hij, hj, hi_lt, hadj1, hadj2⟩

/-- In the branch `4 ^ (s + 2) ≤ n`, any $sP_1$-free graph (`1 ≤ s`) with a Hamiltonian cycle
`cyc` admits a $2$-switch found by `findSecondHamCycle`. -/
theorem findSecondHamCycle_isSome_of_four_pow_le {s n : ℕ} {A : SimpleGraph.AdjListGraph n}
    {G : SimpleGraph (Fin n)} {cyc : List (Fin n)}
    (hs : 1 ≤ s) (hn : 4 ^ (s + 2) ≤ n) (hA : A.Represents G)
    (hfree : G.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin s)))
    (hcyc : IsHamCycleList G cyc) :
    (findSecondHamCycle s n A cyc).1.isSome := by
  rcases eq_or_lt_of_le hs with rfl | hs2
  · have hbot : (⊥ : SimpleGraph (Fin 1)) ↪g G :=
      { toFun := fun _ ↦ ⟨0, by have := hcyc.three_le; omega⟩
        inj' := fun x y _ ↦ Subsingleton.elim x y
        map_rel_iff' := by simp }
    exact False.elim (hfree hbot.isIndContained)
  · let R := SimpleGraph.cliqueRamsey s (s + 3)
    have hR_lt_n : R < n := lt_of_lt_of_le (cliqueRamsey_lt_four_pow hs) hn
    have hR2 : 2 ≤ R := by
      calc 2 = SimpleGraph.cliqueRamsey 2 2 :=
            (SimpleGraph.cliqueRamsey_two_left (by decide : 1 ≤ 2)).symm
        _ ≤ R := SimpleGraph.cliqueRamsey_mono hs2 (by omega)
    let p := pathOfHamCycleList hcyc
    have hp : p.IsHamiltonian := pathOfHamCycleList_isHamiltonian hcyc
    have hm_pos : 0 < Fintype.card (Fin n) / R := by
      rw [Fintype.card_fin]; exact Nat.div_pos hR_lt_n.le (by omega)
    let blk : Fin (Fintype.card (Fin n) / R) := ⟨0, hm_pos⟩
    obtain ⟨_, _, _, hsw⟩ := th_sP1 hs (card_coe_blockSet hp hR2 blk) (hfree.induce _)
      (blockWalk p hp hR2 blk) (blockWalk_isHamiltonian p hp hR2 blk)
    rcases hsw with ⟨_, _, _, _, i, j, hij, hj, hadj1, hadj2, _⟩
    have hblk_len : (blockWalk p hp hR2 blk).length = R - 1 := by
      rw [(blockWalk_isHamiltonian p hp hR2 blk).length_eq, card_coe_blockSet hp hR2 blk]
    have hj_lt_n : j + 1 < n := by rw [hblk_len] at hj; omega
    have hadj1' : G.Adj (cyc[i]'(by rw [hcyc.length_eq]; omega))
        (cyc[j]'(by rw [hcyc.length_eq]; omega)) := by
      have h1 : G.Adj ((blockWalk p hp hR2 blk).getVert i).1
          ((blockWalk p hp hR2 blk).getVert j).1 := hadj1
      rw [blockWalk_getVert_val p hp hR2 blk (by rw [hblk_len] at hj; omega),
        blockWalk_getVert_val p hp hR2 blk (by rw [hblk_len] at hj; omega),
        Nat.zero_mul, Nat.zero_add, Nat.zero_add,
        getVert_pathOfHamCycleList hcyc (by rw [hcyc.length_eq]; omega),
        getVert_pathOfHamCycleList hcyc (by rw [hcyc.length_eq]; omega)] at h1
      exact h1
    have hadj2' : G.Adj (cyc[i + 1]'(by rw [hcyc.length_eq]; omega))
        (cyc[j + 1]'(by rw [hcyc.length_eq]; omega)) := by
      have h2 : G.Adj ((blockWalk p hp hR2 blk).getVert (i + 1)).1
          ((blockWalk p hp hR2 blk).getVert (j + 1)).1 := hadj2
      rw [blockWalk_getVert_val p hp hR2 blk (by rw [hblk_len] at hj; omega),
        blockWalk_getVert_val p hp hR2 blk (by rw [hblk_len] at hj; exact hj),
        Nat.zero_mul, Nat.zero_add, Nat.zero_add,
        getVert_pathOfHamCycleList hcyc (by rw [hcyc.length_eq]; omega),
        getVert_pathOfHamCycleList hcyc (by rw [hcyc.length_eq]; omega)] at h2
      exact h2
    rw [findSecondHamCycle_def]
    split_ifs with hlt'
    · exact absurd hlt' (Nat.not_lt.mpr hn)
    · have hpos : ∀ t (ht : t < cyc.length),
          getNat (buildPosArrAux 0 cyc (Array.replicate n 0) n).1 (cyc[t]'ht).1 = t := by
        intro t ht
        simpa using buildPosArrAux_spec 0 cyc hcyc.nodup (Array.replicate n 0)
          Array.size_replicate n t ht
      exact twoSwitchLoop_isSome_of_exists hA hcyc hpos (n - 1) 0 (Array.replicate n 0) _
        (by omega) Array.size_replicate (fun x ↦ by rw [getNat_replicate])
        ⟨i, j, hij, hj_lt_n, Nat.zero_le _, hadj1', hadj2'⟩

/-- **Completeness of `findSecondHamCycle`**: on any $sP_1$-free graph (`1 ≤ s`) represented by
`A` with Hamiltonian cycle `cyc`, `findSecondHamCycle s n A cyc` succeeds if and only if `G` is
not uniquely Hamiltonian. -/
theorem findSecondHamCycle_complete {s n : ℕ} {A : SimpleGraph.AdjListGraph n}
    {G : SimpleGraph (Fin n)} {cyc : List (Fin n)}
    (hs : 1 ≤ s) (hA : A.Represents G)
    (hfree : G.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin s)))
    (hcyc : IsHamCycleList G cyc) :
    (findSecondHamCycle s n A cyc).1.isSome ↔ ¬ G.IsUniquelyHamiltonian := by
  constructor
  · intro hsome
    obtain ⟨cyc', hcyc'⟩ := Option.isSome_iff_exists.mp hsome
    exact findSecondHamCycle_not_isUniquelyHamiltonian hA hcyc hcyc'
  · intro hnotU
    by_cases hlt : n < 4 ^ (s + 2)
    · rw [findSecondHamCycle_def]
      simp only [hlt, ↓reduceIte]
      have hl' : ∃ l', IsHamCycleList G l' ∧ cycleListEdges l' ≠ cycleListEdges cyc := by
        by_contra! hall
        exact hnotU (hcyc.isUniquelyHamiltonian_iff.mpr hall)
      obtain ⟨l', hl', hne_edges⟩ := hl'
      obtain ⟨cand', hcand', hhead_eq, hne_cand⟩ :=
        exists_hamCycleList_head_eq_of_ne hcyc hl' hne_edges
      obtain ⟨v₀, vs, hcyc_eq⟩ := List.exists_cons_of_ne_nil hcyc.ne_nil
      have hcyc_head? : cyc.head? = some v₀ := by rw [hcyc_eq, List.head?_cons]
      rw [hcyc_head?]
      dsimp only
      have hhead_cand : cand'.head hcand'.ne_nil = v₀ :=
        Option.some.inj (by rw [← List.head?_eq_some_head hcand'.ne_nil, hhead_eq, hcyc_head?])
      have hpref : ([v₀] : List (Fin n)).reverse <+: cand' := by
        obtain ⟨u, us, hcand_eq⟩ := List.exists_cons_of_ne_nil hcand'.ne_nil
        have hu : u = v₀ := by simpa [hcand_eq] using hhead_cand
        exact ⟨us, by simp [hcand_eq, hu]⟩
      exact dfsHamCycle_complete hA hcand' hne_cand (n - 1) v₀ [v₀] 0
        (List.cons_ne_nil v₀ []) rfl rfl (by have := hcyc.three_le; simp; omega) hpref
    · exact findSecondHamCycle_isSome_of_four_pow_le hs (by omega) hA hfree hcyc

/-- Equivalent formulation of completeness: `(findSecondHamCycle s n A cyc).1 = none ↔
G.IsUniquelyHamiltonian` on $sP_1$-free graphs (`1 ≤ s`). -/
theorem findSecondHamCycle_eq_none_iff {s n : ℕ} {A : SimpleGraph.AdjListGraph n}
    {G : SimpleGraph (Fin n)} {cyc : List (Fin n)}
    (hs : 1 ≤ s) (hA : A.Represents G)
    (hfree : G.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin s)))
    (hcyc : IsHamCycleList G cyc) :
    (findSecondHamCycle s n A cyc).1 = none ↔ G.IsUniquelyHamiltonian := by
  have h := findSecondHamCycle_complete hs hA hfree hcyc
  cases hres : (findSecondHamCycle s n A cyc).1 <;> simp_all

end Completeness

/-! ### 6. Linear-Time Step-Count Bounds -/

section LinearComplexity

private def dfsBound (n : ℕ) : ℕ → ℕ
  | 0 => n + 1
  | rem + 1 => n * (1 + dfsBound n rem) + 1

private lemma dfsBound_mono_left {m n : ℕ} (hmn : m ≤ n) :
    ∀ rem, dfsBound m rem ≤ dfsBound n rem
  | 0 => by simp [dfsBound, hmn]
  | rem + 1 => by
    dsimp only [dfsBound]
    exact Nat.add_le_add_right
      (Nat.mul_le_mul hmn (Nat.add_le_add_left (dfsBound_mono_left hmn rem) 1)) 1

private lemma dfsBound_mono_right (n : ℕ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    dfsBound n r₁ ≤ dfsBound n r₂ := by
  induction hr with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    dsimp only [dfsBound]
    cases n with
    | zero => cases m <;> simp [dfsBound]
    | succ k =>
      have h1 : 1 * (1 + dfsBound (k + 1) m) ≤ (k + 1) * (1 + dfsBound (k + 1) m) :=
        Nat.mul_le_mul_right _ (Nat.succ_pos k)
      omega

private lemma length_adj_le_of_represents {n : ℕ} {A : SimpleGraph.AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) (u : Fin n) :
    (A.adj u).length ≤ n := by
  rw [← List.toFinset_card_of_nodup (hA.nodup u)]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

private lemma dfsScanList_steps_le {n B : ℕ}
    {go : Fin n → List (Fin n) → ℕ → Option (List (Fin n)) × ℕ}
    (hgo : ∀ w p s, (go w p s).2 ≤ s + B)
    (revPath ws : List (Fin n)) (steps : ℕ) :
    (dfsScanList go revPath ws steps).2 ≤ steps + ws.length * (1 + B) + 1 := by
  induction ws generalizing steps with
  | nil => simp [dfsScanList]
  | cons w ws ih =>
    dsimp only [dfsScanList]
    split_ifs with hw
    · have h1 := ih (steps + 1)
      rw [List.length_cons, Nat.succ_mul]
      omega
    · cases hres : (go w (w :: revPath) (steps + 1)).1 with
      | some c =>
        dsimp only
        have h2 := hgo w (w :: revPath) (steps + 1)
        rw [List.length_cons, Nat.succ_mul]
        omega
      | none =>
        dsimp only
        have h1 := ih (go w (w :: revPath) (steps + 1)).2
        have h2 := hgo w (w :: revPath) (steps + 1)
        rw [List.length_cons, Nat.succ_mul]
        omega

private lemma dfsHamCycle_steps_le {n : ℕ} {A : SimpleGraph.AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) (v₀ : Fin n)
    (target : Finset (Sym2 (Fin n))) :
    ∀ (rem : ℕ) (cur : Fin n) (revPath : List (Fin n)) (steps : ℕ),
      (dfsHamCycle A v₀ target rem cur revPath steps).2 ≤ steps + dfsBound n rem
  | 0, cur, revPath, steps => by
    dsimp only [dfsHamCycle, dfsBound]
    have hlen := length_adj_le_of_represents hA cur
    split_ifs <;> omega
  | rem + 1, cur, revPath, steps => by
    dsimp only [dfsHamCycle, dfsBound]
    have hscan := dfsScanList_steps_le (dfsHamCycle_steps_le hA v₀ target rem) revPath
      (A.adj cur) steps
    have hmul : (A.adj cur).length * (1 + dfsBound n rem) ≤ n * (1 + dfsBound n rem) :=
      Nat.mul_le_mul_right _ (length_adj_le_of_represents hA cur)
    omega

private lemma buildPosArrAux_steps {n : ℕ} (k : ℕ) (l : List (Fin n)) (pos : Array ℕ)
    (steps : ℕ) : (buildPosArrAux k l pos steps).2 = steps + l.length := by
  induction l generalizing k pos steps with
  | nil => simp [buildPosArrAux]
  | cons _ _ ih => dsimp only [buildPosArrAux]; rw [ih, List.length_cons]; omega

private lemma stampNeighbors_steps {n : ℕ} (sVal : ℕ) (ws : List (Fin n)) (stamp : Array ℕ)
    (steps : ℕ) : (stampNeighbors sVal ws stamp steps).2 = steps + ws.length := by
  induction ws generalizing stamp steps with
  | nil => simp [stampNeighbors]
  | cons _ _ ih => dsimp only [stampNeighbors]; rw [ih, List.length_cons]; omega

private lemma scanNeighbors_steps_le {n : ℕ} (i : ℕ) (cycArr : Array (Fin n))
    (posArr stampArr : Array ℕ) (ws : List (Fin n)) (steps : ℕ) :
    (scanNeighbors i cycArr posArr stampArr ws steps).2 ≤ steps + ws.length := by
  induction ws generalizing steps with
  | nil => simp [scanNeighbors]
  | cons _ ws ih =>
    dsimp only [scanNeighbors]
    split_ifs
    · simp
    · exact (ih (steps + 1)).trans (by simp; omega)
    · exact (ih (steps + 1)).trans (by simp; omega)

private def adjLen {n : ℕ} (A : SimpleGraph.AdjListGraph n) (cyc : List (Fin n)) (k : ℕ) : ℕ :=
  (cyc[k]?.elim 0 fun v ↦ (A.adj v).length)

private lemma adjLen_eq {n : ℕ} (A : SimpleGraph.AdjListGraph n) {cyc : List (Fin n)} {k : ℕ}
    (hk : k < cyc.length) : adjLen A cyc k = (A.adj (cyc[k]'hk)).length := by
  simp [adjLen, List.getElem?_eq_getElem hk]

private lemma twoSwitchLoop_steps_le {n : ℕ} (A : SimpleGraph.AdjListGraph n)
    (cyc : List (Fin n)) (hlen : cyc.length = n) :
    ∀ (rem i : ℕ) (posArr stampArr : Array ℕ) (steps : ℕ),
      i + rem = n - 1 →
      (twoSwitchLoop A cyc cyc.toArray posArr rem i stampArr steps).2 ≤
        steps + n + rem +
          ∑ k ∈ Finset.Ico i (i + rem), (adjLen A cyc k + adjLen A cyc (k + 1))
  | 0, i, _, _, steps, _ => by simp [twoSwitchLoop]
  | rem + 1, i, posArr, stampArr, steps, hrem => by
    dsimp only [twoSwitchLoop]
    have hlt_arr : i + 1 < cyc.toArray.size := by rw [List.size_toArray, hlen]; omega
    split_ifs
    have hu_eq : cyc.toArray[i]'(by omega) = cyc[i]'(by omega) := List.getElem_toArray _
    have hv_eq : cyc.toArray[i + 1]'hlt_arr = cyc[i + 1]'(by omega) := List.getElem_toArray _
    set res1 := stampNeighbors (i + 1) (A.adj (cyc.toArray[i]'(by omega))) stampArr (steps + 1)
    set res2 := scanNeighbors i cyc.toArray posArr res1.1
      (A.adj (cyc.toArray[i + 1]'hlt_arr)) res1.2
    have h1 : res1.2 = steps + 1 + adjLen A cyc i := by
      rw [adjLen_eq A (by omega : i < cyc.length), ← hu_eq]
      exact stampNeighbors_steps (i + 1) _ stampArr (steps + 1)
    have h2 : res2.2 ≤ res1.2 + adjLen A cyc (i + 1) := by
      rw [adjLen_eq A (by omega : i + 1 < cyc.length), ← hv_eq]
      exact scanNeighbors_steps_le i cyc.toArray posArr res1.1 _ res1.2
    have hsplit : ∑ k ∈ Finset.Ico i (i + (rem + 1)), (adjLen A cyc k + adjLen A cyc (k + 1)) =
        (adjLen A cyc i + adjLen A cyc (i + 1)) +
          ∑ k ∈ Finset.Ico (i + 1) (i + 1 + rem), (adjLen A cyc k + adjLen A cyc (k + 1)) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i < i + (rem + 1))]
      congr 1
      refine Finset.sum_congr (by ext k; simp only [Finset.mem_Ico]; omega) fun k _ ↦ rfl
    cases hscan : res2.1 with
    | some j =>
      dsimp only
      rw [hlen]
      have hle_sum : adjLen A cyc i + adjLen A cyc (i + 1) ≤
          ∑ k ∈ Finset.Ico i (i + (rem + 1)), (adjLen A cyc k + adjLen A cyc (k + 1)) := by
        rw [hsplit]; exact Nat.le_add_right _ _
      omega
    | none =>
      dsimp only
      have ih := twoSwitchLoop_steps_le A cyc hlen rem (i + 1) posArr res1.1 res2.2 (by omega)
      rw [hsplit]
      omega

private lemma sum_Ico_adjLen_le {n : ℕ} {A : SimpleGraph.AdjListGraph n}
    {G : SimpleGraph (Fin n)} {cyc : List (Fin n)} (hcyc : IsHamCycleList G cyc) :
    ∑ k ∈ Finset.Ico 0 (n - 1), (adjLen A cyc k + adjLen A cyc (k + 1)) ≤
      2 * ∑ v : Fin n, (A.adj v).length := by
  have hlen : cyc.length = n := hcyc.length_eq
  rw [Finset.sum_add_distrib]
  have hsum_cyc : ∑ k ∈ Finset.range n, adjLen A cyc k = ∑ v : Fin n, (A.adj v).length := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ adjLen A cyc k) n]
    have hbij : Function.Bijective (fun k : Fin n ↦ cyc[k.1]'(by omega)) :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun a b hab ↦ Fin.ext (hcyc.nodup.getElem_inj_iff.mp hab), rfl⟩
    refine Fintype.sum_bijective _ hbij _ _ fun k ↦ ?_
    exact adjLen_eq A (by omega)
  have h1 : ∑ k ∈ Finset.Ico 0 (n - 1), adjLen A cyc k ≤ ∑ v : Fin n, (A.adj v).length := by
    rw [← hsum_cyc]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hk; omega))
      (fun _ _ _ ↦ Nat.zero_le _)
  have h2 : ∑ k ∈ Finset.Ico 0 (n - 1), adjLen A cyc (k + 1) ≤
      ∑ v : Fin n, (A.adj v).length := by
    rw [← hsum_cyc]
    have hshift : ∑ k ∈ Finset.Ico 0 (n - 1), adjLen A cyc (k + 1) =
        ∑ m ∈ Finset.Ico 1 n, adjLen A cyc m := by
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
      · intro a _ b _ hab; omega
      · intro m hm; rw [Finset.mem_Ico] at hm
        exact ⟨m - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hshift]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun m hm ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hm; omega))
      (fun _ _ _ ↦ Nat.zero_le _)
  omega

private lemma sum_adj_length_eq_twice_ncard {n : ℕ} {A : SimpleGraph.AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) :
    ∑ v : Fin n, (A.adj v).length = 2 * G.edgeSet.ncard := by
  classical
  have hdeg : ∑ v : Fin n, (A.adj v).length = ∑ v : Fin n, G.degree v :=
    Finset.sum_congr rfl fun v _ ↦ hA.length_adj_eq_degree v
  rw [hdeg, G.sum_degrees_eq_twice_card_edges, Set.ncard_eq_toFinset_card' G.edgeSet, edgeFinset]

/-- Explicit additive linear-time bound (without requiring `[DecidableRel G.Adj]`, using
`G.edgeSet.ncard`): for fixed `s`, there is `C : ℕ` such that for every graph `G` represented by
`A` and every Hamiltonian cycle `cyc`, `(findSecondHamCycle s n A cyc).2 ≤ C + 4 * n +
4 * G.edgeSet.ncard`. -/
theorem findSecondHamCycle_steps_le_ncard (s : ℕ) :
    ∃ C : ℕ, ∀ (n : ℕ) (A : SimpleGraph.AdjListGraph n) (G : SimpleGraph (Fin n))
      (cyc : List (Fin n)), A.Represents G → IsHamCycleList G cyc →
      (findSecondHamCycle s n A cyc).2 ≤ C + 4 * n + 4 * G.edgeSet.ncard := by
  refine ⟨max 1 (dfsBound (4 ^ (s + 2)) (4 ^ (s + 2))), fun n A G cyc hA hcyc ↦ ?_⟩
  rw [findSecondHamCycle_def]
  split_ifs with hlt
  · obtain ⟨v₀, vs, hcyc_eq⟩ := List.exists_cons_of_ne_nil hcyc.ne_nil
    rw [hcyc_eq, List.head?_cons]
    dsimp only
    have hdfs := dfsHamCycle_steps_le hA v₀ (cycleListEdges (v₀ :: vs)) (n - 1) v₀ [v₀] 0
    have hb1 : dfsBound n (n - 1) ≤ dfsBound (4 ^ (s + 2)) (n - 1) :=
      dfsBound_mono_left hlt.le _
    have hb2 : dfsBound (4 ^ (s + 2)) (n - 1) ≤ dfsBound (4 ^ (s + 2)) (4 ^ (s + 2)) :=
      dfsBound_mono_right _ (by omega)
    have hb3 : dfsBound (4 ^ (s + 2)) (4 ^ (s + 2)) ≤
        max 1 (dfsBound (4 ^ (s + 2)) (4 ^ (s + 2))) := le_max_right _ _
    omega
  · dsimp only
    have hpos_steps : (buildPosArrAux 0 cyc (Array.replicate n 0) n).2 = 2 * n := by
      rw [buildPosArrAux_steps, hcyc.length_eq]; omega
    have hloop := twoSwitchLoop_steps_le A cyc hcyc.length_eq (n - 1) 0
      (buildPosArrAux 0 cyc (Array.replicate n 0) n).1 (Array.replicate n 0)
      (buildPosArrAux 0 cyc (Array.replicate n 0) n).2 (by omega)
    have hsum1 := sum_Ico_adjLen_le (A := A) hcyc
    have hsum2 := sum_adj_length_eq_twice_ncard hA
    rw [hpos_steps]
    rw [hpos_steps, zero_add] at hloop
    have h3 : 3 ≤ n := hcyc.three_le
    omega

/-- Explicit additive linear-time bound: for fixed `s`, there is `C : ℕ` depending only on `s`
such that `(findSecondHamCycle s n A cyc).2 ≤ C + 4 * n + 4 * G.edgeFinset.card`. -/
theorem findSecondHamCycle_steps_le_add (s : ℕ) :
    ∃ C : ℕ, ∀ (n : ℕ) (A : SimpleGraph.AdjListGraph n) (G : SimpleGraph (Fin n))
      [DecidableRel G.Adj] (cyc : List (Fin n)), A.Represents G → IsHamCycleList G cyc →
      (findSecondHamCycle s n A cyc).2 ≤ C + 4 * n + 4 * G.edgeFinset.card := by
  obtain ⟨C, hC⟩ := findSecondHamCycle_steps_le_ncard s
  refine ⟨C, fun n A G _ cyc hA hcyc ↦ ?_⟩
  have hcard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card' G.edgeSet, edgeFinset]
  simpa [hcard] using hC n A G cyc hA hcyc

/-- **Linear-time step-count bound for `findSecondHamCycle`**: for fixed `s`, there is `C : ℕ`
depending only on `s` such that for every graph `G` on `Fin n` represented by `A` and every
Hamiltonian cycle `cyc`, `(findSecondHamCycle s n A cyc).2 ≤
C * (Fintype.card (Fin n) + G.edgeFinset.card)`. -/
theorem findSecondHamCycle_steps_le (s : ℕ) :
    ∃ C : ℕ, ∀ (n : ℕ) (A : SimpleGraph.AdjListGraph n) (G : SimpleGraph (Fin n))
      [DecidableRel G.Adj] (cyc : List (Fin n)), A.Represents G → IsHamCycleList G cyc →
      (findSecondHamCycle s n A cyc).2 ≤ C * (Fintype.card (Fin n) + G.edgeFinset.card) := by
  obtain ⟨C, hC⟩ := findSecondHamCycle_steps_le_add s
  refine ⟨C + 4, fun n A G _ cyc hA hcyc ↦ ?_⟩
  have hstep := hC n A G cyc hA hcyc
  have hCn : C ≤ C * n := Nat.le_mul_of_pos_right C (by have := hcyc.three_le; omega)
  rw [Fintype.card_fin]
  nlinarith

end LinearComplexity

/-! ### 7. Concrete Sanity-Check Benchmarks -/

section Witnesses

/-- Explicit adjacency-list representation of `cycleGraph 4`. -/
def cycle4Adj : SimpleGraph.AdjListGraph 4 where
  adj
    | 0 => [1, 3]
    | 1 => [0, 2]
    | 2 => [1, 3]
    | 3 => [2, 0]

private lemma cycle4Adj_represents : cycle4Adj.Represents (cycleGraph 4) := by
  intro u
  fin_cases u <;> constructor <;> decide

/-- Explicit adjacency-list representation of `⊤ : SimpleGraph (Fin 4)`. -/
def complete4Adj : SimpleGraph.AdjListGraph 4 where
  adj
    | 0 => [1, 2, 3]
    | 1 => [0, 2, 3]
    | 2 => [0, 1, 3]
    | 3 => [0, 1, 2]

private lemma complete4Adj_represents : complete4Adj.Represents (⊤ : SimpleGraph (Fin 4)) := by
  intro u
  fin_cases u <;> constructor <;> decide

/-- Sanity check: on the uniquely Hamiltonian `(3P_1)`-free graph `C_4`, `findSecondHamCycle`
returns `none`. -/
theorem findSecondHamCycle_cycle4_none :
    (findSecondHamCycle 3 4 cycle4Adj [0, 1, 2, 3]).1 = none := by
  have hcyc : IsHamCycleList (cycleGraph 4) [0, 1, 2, 3] :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hfree : (cycleGraph 4).IsInducedSubgraphFree (⊥ : SimpleGraph (Fin 3)) := by
    rw [isInducedSubgraphFree_iff]
    refine ⟨fun f ↦ ?_⟩
    have hne01 : f 0 ≠ f 1 := f.injective.ne (by decide)
    have hne02 : f 0 ≠ f 2 := f.injective.ne (by decide)
    have hne12 : f 1 ≠ f 2 := f.injective.ne (by decide)
    have hn01 : ¬ (cycleGraph 4).Adj (f 0) (f 1) := by
      intro h; exact absurd ((f.map_rel_iff (a := 0) (b := 1)).mp h) (by simp)
    have hn02 : ¬ (cycleGraph 4).Adj (f 0) (f 2) := by
      intro h; exact absurd ((f.map_rel_iff (a := 0) (b := 2)).mp h) (by simp)
    have hn12 : ¬ (cycleGraph 4).Adj (f 1) (f 2) := by
      intro h; exact absurd ((f.map_rel_iff (a := 1) (b := 2)).mp h) (by simp)
    have h4 : ∀ x0 x1 x2 : Fin 4, x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 →
        ¬ (cycleGraph 4).Adj x0 x1 → ¬ (cycleGraph 4).Adj x0 x2 →
        ¬ (cycleGraph 4).Adj x1 x2 → False := by decide
    exact h4 (f 0) (f 1) (f 2) hne01 hne02 hne12 hn01 hn02 hn12
  exact (findSecondHamCycle_eq_none_iff (by decide : 1 ≤ 3) cycle4Adj_represents
    hfree hcyc).mpr (isUniquelyHamiltonian_cycleGraph (by decide))

/-- Sanity check: on the non-uniquely Hamiltonian `(2P_1)`-free graph `K_4`, `findSecondHamCycle`
returns a second Hamiltonian cycle. -/
theorem findSecondHamCycle_complete4_isSome :
    (findSecondHamCycle 2 4 complete4Adj [0, 1, 2, 3]).1.isSome := by
  have hcyc : IsHamCycleList (⊤ : SimpleGraph (Fin 4)) [0, 1, 2, 3] :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hfree : (⊤ : SimpleGraph (Fin 4)).IsInducedSubgraphFree (⊥ : SimpleGraph (Fin 2)) := by
    rw [isInducedSubgraphFree_iff]
    refine ⟨fun f ↦ ?_⟩
    have hne : f 0 ≠ f 1 := f.injective.ne (by decide)
    have hadj : (⊤ : SimpleGraph (Fin 4)).Adj (f 0) (f 1) := hne
    exact absurd ((f.map_rel_iff (a := 0) (b := 1)).mp hadj) (by simp)
  exact (findSecondHamCycle_complete (by decide : 1 ≤ 2) complete4Adj_represents
    hfree hcyc).mpr not_isUniquelyHamiltonian_top_fin_four.2

end Witnesses

end Papers.arxiv_2606_02279
