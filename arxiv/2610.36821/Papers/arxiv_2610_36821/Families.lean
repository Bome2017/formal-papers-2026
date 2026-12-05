module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Prabha, B. Sandhiya, Paul Manuel, "The
   Edge Geodesic Transversal Problem", arXiv:2610.36821, https://arxiv.org/abs/2610.36821.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_36821/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
public import PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Maximal Geodesics and Geodesic Transversals of Path, Complete, Star, and Cycle Graphs

This module characterizes distances, maximal geodesics, vertex supports, edge sets, and vertex
geodesic transversal numbers $\mathrm{gt}(G)$ under standard Lean axioms for the four standard
graph families studied in R. Prabha, B. Sandhiya, and P. Manuel, *The Edge Geodesic Transversal
Problem* (`arXiv:2610.36821v1`):

1. **Path graphs (`SimpleGraph.pathGraph n`, $P_n$)**: exact distances `dist_pathGraph` and
   `dist_pathGraph_eq_natAbs`, the explicit spanning geodesic `pathGraphSpanWalk`, the endpoint
   characterization `isMaximalGeodesic_pathGraph_iff`, full edge and vertex coverage of every
   maximal geodesic (`mem_edges_of_isMaximalGeodesic_pathGraph`,
   `mem_support_of_isMaximalGeodesic_pathGraph`), edge count `card_edgeFinset_pathGraph`, and
   $\mathrm{gt}(P_n) = 1$ (`geodesicTransversalNum_pathGraph`).
2. **Complete graphs (`⊤ : SimpleGraph V`, $K_n$)**: maximal-geodesic characterization
   `isMaximalGeodesic_top_iff` as single-edge walks between distinct vertices, realization of every
   edge as the unique edge of a maximal geodesic (`exists_isMaximalGeodesic_top_edges_eq`), edge
   count `card_edgeFinset_top_fin`, vertex transversal characterization
   `isGeodesicTransversal_top_iff`, and $\mathrm{gt}(K_n)$ (`geodesicTransversalNum_top_fin`).
3. **Star graphs (`SimpleGraph.starGraph (0 : Fin (n + 1))` and
   `completeBipartiteGraph (Fin 1) (Fin n)`, $K_{1,n}$)**: canonical isomorphism
   `completeBipartiteStarIso`, explicit leaf-to-leaf geodesics `starLeafWalk`, characterization of
   maximal geodesics for $n \ge 2$ (`isMaximalGeodesic_starGraph_iff`,
   `isMaximalGeodesic_starGraph_fin_iff`), edge count `card_edgeFinset_starGraph_fin`, exact vertex
   geodesic transversal evaluations $\mathrm{gt}(K_{1,n}) = 1$, and concrete counterexamples
   refuting $\mathrm{gt}(K_{1,3}) = 2$.
4. **Cycle graphs (`SimpleGraph.cycleGraph k`, $C_k$ for $k \ge 3$)**: modular shifts `cycleShift`
   and `cycleSubShift`, circular distance `cycleDist`, explicit forward and backward geodesic walks
   `cycleAddWalk` and `cycleSubWalk`, exact distance and diameter formulas (`dist_cycleGraph`,
   `diam_cycleGraph`), maximal-geodesic characterization `isMaximalGeodesic_cycleGraph_iff`,
   classification of simple paths and maximal geodesics as contiguous arcs `cycleEdgeArc` of
   $\lfloor k / 2 \rfloor$ cycle edges (`exists_arc_edges_of_isMaximalGeodesic_cycleGraph`,
   `exists_isMaximalGeodesic_cycleGraph_arc_edges`), sharp `2`-edge (even $k \ge 4$) and `3`-edge
   (odd $k \ge 3$) arc-hitting bounds, and $\mathrm{gt}(C_k) = 2$
   (`geodesicTransversalNum_cycleGraph`).

## Main declarations

* **Path graphs**: `Papers.arxiv_2610_36821.dist_pathGraph`,
  `Papers.arxiv_2610_36821.pathGraphSpanWalk`,
  `Papers.arxiv_2610_36821.isMaximalGeodesic_pathGraphSpanWalk`,
  `Papers.arxiv_2610_36821.isMaximalGeodesic_pathGraph_iff`,
  `Papers.arxiv_2610_36821.mem_edges_of_isMaximalGeodesic_pathGraph`,
  `Papers.arxiv_2610_36821.mem_support_of_isMaximalGeodesic_pathGraph`,
  `Papers.arxiv_2610_36821.geodesicTransversalNum_pathGraph`.
* **Complete graphs**: `Papers.arxiv_2610_36821.isMaximalGeodesic_top_iff`,
  `Papers.arxiv_2610_36821.exists_isMaximalGeodesic_top_edges_eq`,
  `Papers.arxiv_2610_36821.card_edgeFinset_top_fin`,
  `Papers.arxiv_2610_36821.isGeodesicTransversal_top_iff`,
  `Papers.arxiv_2610_36821.geodesicTransversalNum_top_fin`.
* **Star graphs**: `Papers.arxiv_2610_36821.completeBipartiteStarIso`,
  `Papers.arxiv_2610_36821.starLeafWalk`,
  `Papers.arxiv_2610_36821.isMaximalGeodesic_starGraph_iff`,
  `Papers.arxiv_2610_36821.isMaximalGeodesic_starGraph_fin_iff`,
  `Papers.arxiv_2610_36821.starGraph_fin_two_eq_top`,
  `Papers.arxiv_2610_36821.geodesicTransversalNum_starGraph_fin`,
  `Papers.arxiv_2610_36821.geodesicTransversalNum_completeBipartiteGraph_one`,
  `Papers.arxiv_2610_36821.geodesicTransversalNum_starGraph_fin_four_ne`.
* **Cycle graphs**: `Papers.arxiv_2610_36821.cycleDist`, `Papers.arxiv_2610_36821.cycleShift`,
  `Papers.arxiv_2610_36821.cycleEdge`, `Papers.arxiv_2610_36821.cycleAddWalk`,
  `Papers.arxiv_2610_36821.cycleSubWalk`, `Papers.arxiv_2610_36821.dist_cycleGraph`,
  `Papers.arxiv_2610_36821.dist_cycleGraph_le_half`,
  `Papers.arxiv_2610_36821.diam_cycleGraph`,
  `Papers.arxiv_2610_36821.isMaximalGeodesic_cycleGraph_iff`,
  `Papers.arxiv_2610_36821.cycleEdgeArc`,
  `Papers.arxiv_2610_36821.exists_arc_edges_of_isMaximalGeodesic_cycleGraph`,
  `Papers.arxiv_2610_36821.exists_isMaximalGeodesic_cycleGraph_arc_edges`,
  `Papers.arxiv_2610_36821.geodesicTransversalNum_cycleGraph`.

## Source correspondence

* Section 3, opening paragraph and Observation 1 (`main.tex` lines 96, 113–125): maximal geodesics
  and transversal structure of $P_n$, $K_n$, $K_{1,n}$, and $C_n$.
* Section 4 (`main.tex` lines 155, 438–443): cycle-factor maximal-geodesic structure underlying
  $SP_{n,k} = P_n \square C_k$.

## Formalization Notes

* Observation 1, item 4 (`arXiv:2610.36821` / `arXiv:2610.36821v1`, `main.tex` line 122) writes
  `$gt(K_{1,n})=n-1$` using vertex geodesic transversal notation $gt$ rather than $gt_e$. In fact
  $\mathrm{gt}(K_{1,n}) = 1$ for every $n \ge 0$ (`geodesicTransversalNum_starGraph_fin`, with
  counterexample `geodesicTransversalNum_starGraph_fin_four_ne` on $K_{1,3}$), whereas under the
  standard nondegeneracy bound $n \ge 2$ the maximal geodesics of $K_{1,n}$ are all two-edge paths
  between distinct leaves (`isMaximalGeodesic_starGraph_fin_iff`), yielding
  $\mathrm{gt}_e(K_{1,n}) = n - 1$.
-/

@[expose] public section

namespace Papers.arxiv_2610_36821

/-! ### 1. Path Graphs (`SimpleGraph.pathGraph n`) -/

section PathGraph

/-- Forward monotone walk of `d` steps from `i` to `j` in `SimpleGraph.pathGraph n` whenever
`i.val + d = j.val`. -/
def pathGraphStepWalk {n : ℕ} :
    ∀ (d : ℕ) (i j : Fin n), i.val + d = j.val → (SimpleGraph.pathGraph n).Walk i j
  | 0, i, j, hij => SimpleGraph.Walk.nil.copy rfl (Fin.ext hij)
  | d + 1, i, j, hij =>
    have hi' : i.val + 1 < n := by omega
    have hadj : (SimpleGraph.pathGraph n).Adj i ⟨i.val + 1, hi'⟩ :=
      SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
    SimpleGraph.Walk.cons hadj (pathGraphStepWalk d ⟨i.val + 1, hi'⟩ j (by dsimp; omega))

private lemma length_pathGraphStepWalk {n : ℕ} :
    ∀ (d : ℕ) (i j : Fin n) (hij : i.val + d = j.val),
      (pathGraphStepWalk d i j hij).length = d
  | 0, _, _, _ => by simp [pathGraphStepWalk]
  | d + 1, i, j, hij => by
    simp [pathGraphStepWalk, length_pathGraphStepWalk d ⟨i.val + 1, by omega⟩ j]

private lemma getVert_pathGraphStepWalk {n : ℕ} :
    ∀ (d : ℕ) (i j : Fin n) (hij : i.val + d = j.val) {m : ℕ} (hm : m ≤ d),
      (pathGraphStepWalk d i j hij).getVert m = ⟨i.val + m, by omega⟩
  | 0, _, _, _, m, hm => by
    have hm0 : m = 0 := by omega
    subst hm0; simp [pathGraphStepWalk]
  | d + 1, i, j, hij, m, hm => by
    cases m with
    | zero => simp [pathGraphStepWalk]
    | succ m' =>
      simp only [pathGraphStepWalk, SimpleGraph.Walk.getVert_cons_succ]
      rw [getVert_pathGraphStepWalk d ⟨i.val + 1, by omega⟩ j (by dsimp; omega) (by omega)]
      ext; dsimp; omega

private lemma mem_edges_pathGraphStepWalk {n : ℕ} :
    ∀ (d : ℕ) (i j : Fin n) (hij : i.val + d = j.val) {m : ℕ} (hm : m < d),
      s((⟨i.val + m, by omega⟩ : Fin n), ⟨i.val + m + 1, by omega⟩) ∈
        (pathGraphStepWalk d i j hij).edges
  | 0, _, _, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | d + 1, i, j, hij, m, hm => by
    cases m with
    | zero => simp [pathGraphStepWalk]
    | succ m' =>
      simp only [pathGraphStepWalk, SimpleGraph.Walk.edges_cons, List.mem_cons]
      refine Or.inr ?_
      have hmem := mem_edges_pathGraphStepWalk d ⟨i.val + 1, by omega⟩ j (by dsimp; omega)
        (m := m') (by omega)
      convert hmem using 2 <;> (ext; dsimp; omega)

/-- Exact natural-number distance between `i` and `j` in `SimpleGraph.pathGraph n` as `|i - j|`. -/
theorem dist_pathGraph_eq_natAbs {n : ℕ} (i j : Fin n) :
    (SimpleGraph.pathGraph n).dist i j = Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) :=
  SimpleGraph.dist_pathGraph i j

/-- Exact natural-number distance between `i` and `j` in `SimpleGraph.pathGraph n`:
`max i.val j.val - min i.val j.val`. -/
theorem dist_pathGraph {n : ℕ} (i j : Fin n) :
    (SimpleGraph.pathGraph n).dist i j = max i.val j.val - min i.val j.val := by
  rw [dist_pathGraph_eq_natAbs]; omega

/-- The forward spanning walk from `0` to `n - 1` in `SimpleGraph.pathGraph n` (`1 ≤ n`). -/
def pathGraphSpanWalk (n : ℕ) (hn : 1 ≤ n) :
    (SimpleGraph.pathGraph n).Walk ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
  pathGraphStepWalk (n - 1) ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ (by simp)

/-- Definitional expansion of `pathGraphSpanWalk`. -/
theorem pathGraphSpanWalk_def (n : ℕ) (hn : 1 ≤ n) :
    pathGraphSpanWalk n hn =
      pathGraphStepWalk (n - 1) ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ (by simp) := rfl

/-- `pathGraphSpanWalk n hn` has length `n - 1`. -/
@[simp, grind =]
theorem length_pathGraphSpanWalk (n : ℕ) (hn : 1 ≤ n) :
    (pathGraphSpanWalk n hn).length = n - 1 := by
  rw [pathGraphSpanWalk_def, length_pathGraphStepWalk]

/-- Vertex `m` along `pathGraphSpanWalk n hn` (`m ≤ n - 1`) is `⟨m, _⟩`. -/
@[simp, grind =]
theorem getVert_pathGraphSpanWalk {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : m ≤ n - 1) :
    (pathGraphSpanWalk n hn).getVert m = ⟨m, by omega⟩ := by
  rw [pathGraphSpanWalk_def, getVert_pathGraphStepWalk (n - 1) _ _ _ hm]
  ext; simp

/-- `pathGraphSpanWalk n hn` visits every vertex of `Fin n`. -/
theorem mem_support_pathGraphSpanWalk {n : ℕ} (hn : 1 ≤ n) (w : Fin n) :
    w ∈ (pathGraphSpanWalk n hn).support := by
  have hw : w = (pathGraphSpanWalk n hn).getVert w.val := by
    rw [getVert_pathGraphSpanWalk hn (by omega)]
  exact hw ▸ SimpleGraph.Walk.getVert_mem_support _ _

/-- Every consecutive pair `s(⟨i, _⟩, ⟨i + 1, _⟩)` (`i : Fin (n - 1)`) lies in
`(pathGraphSpanWalk n hn).edges`. -/
theorem mem_edges_pathGraphSpanWalk {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) :
    s((⟨i.val, by omega⟩ : Fin n), ⟨i.val + 1, by omega⟩) ∈ (pathGraphSpanWalk n hn).edges := by
  rw [pathGraphSpanWalk_def]
  simpa using mem_edges_pathGraphStepWalk (n - 1) ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    (by simp) i.isLt

/-- An unordered pair belongs to `(pathGraphSpanWalk n hn).edges` if and only if it is an edge of
`SimpleGraph.pathGraph n`. -/
theorem mem_edges_pathGraphSpanWalk_iff {n : ℕ} (hn : 1 ≤ n) {e : Sym2 (Fin n)} :
    e ∈ (pathGraphSpanWalk n hn).edges ↔ e ∈ (SimpleGraph.pathGraph n).edgeSet := by
  refine ⟨fun he ↦ (pathGraphSpanWalk n hn).edges_subset_edgeSet he, ?_⟩
  refine Sym2.ind (fun a b he ↦ ?_) e
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at he
  rcases he with hab | hba
  · have hi : a.val < n - 1 := by omega
    have hb_eq : b = ⟨a.val + 1, by omega⟩ := Fin.ext hab.symm
    rw [hb_eq]
    exact mem_edges_pathGraphSpanWalk hn ⟨a.val, hi⟩
  · rw [Sym2.eq_swap]
    have hi : b.val < n - 1 := by omega
    have ha_eq : a = ⟨b.val + 1, by omega⟩ := Fin.ext hba.symm
    rw [ha_eq]
    exact mem_edges_pathGraphSpanWalk hn ⟨b.val, hi⟩

/-- `pathGraphSpanWalk n hn` is a geodesic in `SimpleGraph.pathGraph n`. -/
theorem isGeodesic_pathGraphSpanWalk (n : ℕ) (hn : 1 ≤ n) :
    (pathGraphSpanWalk n hn).IsGeodesic := by
  rw [SimpleGraph.Walk.isGeodesic_iff, length_pathGraphSpanWalk, dist_pathGraph]; simp

/-- `pathGraphSpanWalk n hn` is a maximal geodesic in `SimpleGraph.pathGraph n`. -/
theorem isMaximalGeodesic_pathGraphSpanWalk (n : ℕ) (hn : 1 ≤ n) :
    (pathGraphSpanWalk n hn).IsMaximalGeodesic := by
  rw [SimpleGraph.Walk.isMaximalGeodesic_iff_forall_adj]
  refine ⟨isGeodesic_pathGraphSpanWalk n hn, fun u' _ ↦ ?_, fun v' _ ↦ ?_⟩ <;>
    · rw [dist_pathGraph_eq_natAbs, dist_pathGraph_eq_natAbs]; dsimp; omega

/-- A walk in `SimpleGraph.pathGraph n` (`1 ≤ n`) is a maximal geodesic if and only if it is a
geodesic connecting the two endpoints `0` and `n - 1` (in either order). -/
theorem isMaximalGeodesic_pathGraph_iff {n : ℕ} (hn : 1 ≤ n) {u v : Fin n}
    (p : (SimpleGraph.pathGraph n).Walk u v) :
    p.IsMaximalGeodesic ↔
      p.IsGeodesic ∧
        ((u = ⟨0, hn⟩ ∧ v = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ∨
          (u = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ∧ v = ⟨0, hn⟩)) := by
  rw [SimpleGraph.Walk.isMaximalGeodesic_iff_forall_adj]
  refine ⟨fun ⟨hp, hleft, hright⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hends⟩ ↦ ⟨hp, ?_, ?_⟩⟩
  · rcases le_or_gt u.val v.val with huv | hvu
    · refine Or.inl ⟨Fin.ext ?_, Fin.ext ?_⟩
      · dsimp
        by_contra hu0
        have hu_pos : 0 < u.val := Nat.pos_of_ne_zero hu0
        let u' : Fin n := ⟨u.val - 1, by omega⟩
        have hadj : (SimpleGraph.pathGraph n).Adj u' u :=
          SimpleGraph.pathGraph_adj.mpr (Or.inl (by dsimp [u']; omega))
        have hle := hleft u' hadj
        rw [dist_pathGraph_eq_natAbs, dist_pathGraph_eq_natAbs] at hle
        dsimp [u'] at hle; omega
      · dsimp
        by_contra hvn
        let v' : Fin n := ⟨v.val + 1, by omega⟩
        have hadj : (SimpleGraph.pathGraph n).Adj v v' :=
          SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
        have hle := hright v' hadj
        rw [dist_pathGraph_eq_natAbs, dist_pathGraph_eq_natAbs] at hle
        dsimp [v'] at hle; omega
    · refine Or.inr ⟨Fin.ext ?_, Fin.ext ?_⟩
      · dsimp
        by_contra hun
        let u' : Fin n := ⟨u.val + 1, by omega⟩
        have hadj : (SimpleGraph.pathGraph n).Adj u' u :=
          SimpleGraph.pathGraph_adj.mpr (Or.inr rfl)
        have hle := hleft u' hadj
        rw [dist_pathGraph_eq_natAbs, dist_pathGraph_eq_natAbs] at hle
        dsimp [u'] at hle; omega
      · dsimp
        by_contra hv0
        have hv_pos : 0 < v.val := Nat.pos_of_ne_zero hv0
        let v' : Fin n := ⟨v.val - 1, by omega⟩
        have hadj : (SimpleGraph.pathGraph n).Adj v v' :=
          SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp [v']; omega))
        have hle := hright v' hadj
        rw [dist_pathGraph_eq_natAbs, dist_pathGraph_eq_natAbs] at hle
        dsimp [v'] at hle; omega
  · intro u' _
    rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · rw [dist_pathGraph_eq_natAbs, dist_pathGraph_eq_natAbs]; dsimp; omega
  · intro v' _
    rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · rw [dist_pathGraph_eq_natAbs, dist_pathGraph_eq_natAbs]; dsimp; omega

/-- Every maximal geodesic in `SimpleGraph.pathGraph n` visits every vertex of `Fin n`. -/
theorem mem_support_of_isMaximalGeodesic_pathGraph {n : ℕ} {u v : Fin n}
    {p : (SimpleGraph.pathGraph n).Walk u v} (hp : p.IsMaximalGeodesic) (w : Fin n) :
    w ∈ p.support := by
  have hn : 1 ≤ n := Nat.one_le_of_lt u.isLt
  rcases ((isMaximalGeodesic_pathGraph_iff hn p).mp hp).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact SimpleGraph.Walk.mem_support_hasse_of_ge_of_le (α := Fin n) p
      (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
      (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt w.isLt))
  · have hw : w ∈ p.reverse.support :=
      SimpleGraph.Walk.mem_support_hasse_of_ge_of_le (α := Fin n) p.reverse
        (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
        (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt w.isLt))
    simpa using hw

/-- Every maximal geodesic in `SimpleGraph.pathGraph n` traverses every edge of
`SimpleGraph.pathGraph n`. -/
theorem mem_edges_of_isMaximalGeodesic_pathGraph {n : ℕ} {u v : Fin n}
    {p : (SimpleGraph.pathGraph n).Walk u v} (hp : p.IsMaximalGeodesic) {e : Sym2 (Fin n)}
    (he : e ∈ (SimpleGraph.pathGraph n).edgeSet) : e ∈ p.edges := by
  have hn : 1 ≤ n := Nat.one_le_of_lt u.isLt
  refine Sym2.ind (fun a b hab_mem ↦ ?_) e he
  rw [SimpleGraph.mem_edgeSet] at hab_mem
  have hfwd : ∀ {q : (SimpleGraph.pathGraph n).Walk ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩},
      s(a, b) ∈ q.edges := by
    intro q
    rcases le_total a b with hab | hba
    · let d : (SimpleGraph.hasse (Fin n)).Dart := ⟨(a, b), hab_mem⟩
      have hd : d ∈ q.darts :=
        SimpleGraph.Walk.mem_darts_hasse_of_ge_of_le_of_le (α := Fin n) q
          (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)) hab
          (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt b.isLt))
      have hedge : d.edge = s(a, b) := rfl
      exact hedge ▸ List.mem_map_of_mem (f := SimpleGraph.Dart.edge) hd
    · rw [Sym2.eq_swap]
      let d : (SimpleGraph.hasse (Fin n)).Dart := ⟨(b, a), hab_mem.symm⟩
      have hd : d ∈ q.darts :=
        SimpleGraph.Walk.mem_darts_hasse_of_ge_of_le_of_le (α := Fin n) q
          (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)) hba
          (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt a.isLt))
      have hedge : d.edge = s(b, a) := rfl
      exact hedge ▸ List.mem_map_of_mem (f := SimpleGraph.Dart.edge) hd
  rcases ((isMaximalGeodesic_pathGraph_iff hn p).mp hp).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hfwd
  · simpa using hfwd (q := p.reverse)

/-- `SimpleGraph.pathGraph n` has `n - 1` edges. -/
@[simp, grind =]
theorem card_edgeFinset_pathGraph (n : ℕ) :
    (SimpleGraph.pathGraph n).edgeFinset.card = n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact Sym2.ind fun a _ _ ↦ a.elim0
  · have heq : (pathGraphSpanWalk n hn).edges.toFinset = (SimpleGraph.pathGraph n).edgeFinset := by
      ext e; simp [mem_edges_pathGraphSpanWalk_iff hn]
    rw [← heq, List.toFinset_card_of_nodup
      (SimpleGraph.Walk.edges_nodup_of_support_nodup
        (isGeodesic_pathGraphSpanWalk n hn).isPath.support_nodup),
      SimpleGraph.Walk.length_edges, length_pathGraphSpanWalk]

/-- For every `n ≥ 1`, the vertex geodesic transversal number of `SimpleGraph.pathGraph n` is
`1`. -/
theorem geodesicTransversalNum_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.pathGraph n).geodesicTransversalNum = 1 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine le_antisymm ?_ (SimpleGraph.one_le_geodesicTransversalNum _)
  have htrans : (SimpleGraph.pathGraph n).IsGeodesicTransversal ({⟨0, hn⟩} : Set (Fin n)) :=
    fun _ _ _ hp ↦ ⟨⟨0, hn⟩, mem_support_of_isMaximalGeodesic_pathGraph hp ⟨0, hn⟩, rfl⟩
  simpa using SimpleGraph.geodesicTransversalNum_le_of_isGeodesicTransversal
    (S := {⟨0, hn⟩}) (by simpa using htrans)

end PathGraph

/-! ### 2. Complete Graphs (`⊤ : SimpleGraph V` and `⊤ : SimpleGraph (Fin n)`) -/

section CompleteGraph

private lemma dist_top_le_one {V : Type*} (x y : V) :
    (⊤ : SimpleGraph V).dist x y ≤ 1 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · exact (SimpleGraph.dist_eq_one_iff_adj.mpr ((SimpleGraph.top_adj x y).mpr hxy)).le

/-- On a complete graph `⊤ : SimpleGraph V` over a nontrivial vertex type `V`, a walk `p` from `u`
to `v` is a maximal geodesic if and only if `u ≠ v` and `p.length = 1`. -/
theorem isMaximalGeodesic_top_iff {V : Type*} [Nontrivial V] {u v : V}
    (p : (⊤ : SimpleGraph V).Walk u v) :
    p.IsMaximalGeodesic ↔ u ≠ v ∧ p.length = 1 := by
  rw [SimpleGraph.Walk.isMaximalGeodesic_iff_forall_adj]
  refine ⟨fun ⟨hp, hleft, _⟩ ↦ ?_, fun ⟨huv, hlen⟩ ↦ ?_⟩
  · have huv : u ≠ v := by
      rintro rfl
      obtain ⟨w, hwu⟩ := exists_ne u
      have hadj : (⊤ : SimpleGraph V).Adj w u := (SimpleGraph.top_adj w u).mpr hwu
      have hle := hleft w hadj
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj, SimpleGraph.dist_self] at hle
      omega
    have hdist : (⊤ : SimpleGraph V).dist u v = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr ((SimpleGraph.top_adj u v).mpr huv)
    exact ⟨huv, (SimpleGraph.Walk.isGeodesic_iff.mp hp).trans hdist⟩
  · have hdist : (⊤ : SimpleGraph V).dist u v = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr ((SimpleGraph.top_adj u v).mpr huv)
    refine ⟨SimpleGraph.Walk.isGeodesic_iff.mpr (hlen.trans hdist.symm),
      fun u' _ ↦ hdist ▸ dist_top_le_one u' v,
      fun v' _ ↦ hdist ▸ dist_top_le_one u v'⟩

/-- Every edge `e` of `(⊤ : SimpleGraph V)` is the unique edge of a maximal geodesic walk. -/
theorem exists_isMaximalGeodesic_top_edges_eq {V : Type*} {e : Sym2 V}
    (he : e ∈ (⊤ : SimpleGraph V).edgeSet) :
    ∃ (u v : V) (p : (⊤ : SimpleGraph V).Walk u v),
      p.IsMaximalGeodesic ∧ p.edges = [e] := by
  refine Sym2.ind (fun u v huv_mem ↦ ?_) e he
  rw [SimpleGraph.mem_edgeSet] at huv_mem
  have huv : u ≠ v := huv_mem.ne
  have _ : Nontrivial V := ⟨⟨u, v, huv⟩⟩
  refine ⟨u, v, SimpleGraph.Walk.cons huv_mem SimpleGraph.Walk.nil, ?_, rfl⟩
  rw [isMaximalGeodesic_top_iff]
  exact ⟨huv, rfl⟩

/-- The complete graph `(⊤ : SimpleGraph (Fin n))` has `n * (n - 1) / 2` edges. -/
@[grind =]
theorem card_edgeFinset_top_fin (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n * (n - 1) / 2 := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right]

/-- On `(⊤ : SimpleGraph V)` with `[Nontrivial V]`, a vertex set `S` is a geodesic transversal if
and only if `S` meets every pair of distinct vertices. -/
theorem isGeodesicTransversal_top_iff {V : Type*} [Nontrivial V] (S : Set V) :
    (⊤ : SimpleGraph V).IsGeodesicTransversal S ↔ ∀ u v : V, u ≠ v → u ∈ S ∨ v ∈ S := by
  refine ⟨fun hS u v huv ↦ ?_, fun hS u v p hp ↦ ?_⟩
  · let p : (⊤ : SimpleGraph V).Walk u v :=
      SimpleGraph.Walk.cons ((SimpleGraph.top_adj u v).mpr huv) SimpleGraph.Walk.nil
    have hp : p.IsMaximalGeodesic := (isMaximalGeodesic_top_iff p).mpr ⟨huv, rfl⟩
    obtain ⟨w, hwp, hwS⟩ := hS p hp
    simp only [p, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hwp
    rcases hwp with rfl | rfl
    · exact Or.inl hwS
    · exact Or.inr hwS
  · obtain ⟨huv, -⟩ := (isMaximalGeodesic_top_iff p).mp hp
    rcases hS u v huv with hu | hv
    · exact ⟨u, p.start_mem_support, hu⟩
    · exact ⟨v, p.end_mem_support, hv⟩

/-- For `n ≥ 1`, the vertex geodesic transversal number of `(⊤ : SimpleGraph (Fin n))` equals `1`
when `n = 1` and `n - 1` when `n ≥ 2`. -/
theorem geodesicTransversalNum_top_fin {n : ℕ} (hn : 1 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).geodesicTransversalNum = if n = 1 then 1 else n - 1 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  split_ifs with hn1
  · subst hn1
    exact le_antisymm
      ((SimpleGraph.geodesicTransversalNum_le_card _).trans (by simp))
      (SimpleGraph.one_le_geodesicTransversalNum _)
  · have _ : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
    refine le_antisymm ?_ ?_
    · let S : Finset (Fin n) := Finset.univ.erase ⟨0, hn⟩
      have htrans : (⊤ : SimpleGraph (Fin n)).IsGeodesicTransversal (S : Set (Fin n)) := by
        rw [isGeodesicTransversal_top_iff]
        intro u v huv
        by_cases hu0 : u = ⟨0, hn⟩
        · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hu0 ▸ huv.symm,
            Finset.mem_univ _⟩))
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ _⟩))
      have hcard : S.card = n - 1 := by simp [S]
      exact hcard ▸ SimpleGraph.geodesicTransversalNum_le_of_isGeodesicTransversal htrans
    · obtain ⟨S, hScard, hS⟩ :=
        (⊤ : SimpleGraph (Fin n)).exists_finset_card_eq_geodesicTransversalNum
      rw [← hScard]
      by_contra hlt
      have hcompl : 1 < (Finset.univ \ S).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcompl
      rw [Finset.mem_sdiff] at hu hv
      rcases (isGeodesicTransversal_top_iff (S : Set (Fin n))).mp hS u v huv with huS | hvS
      · exact hu.2 huS
      · exact hv.2 hvS

end CompleteGraph

/-! ### 3. Star Graphs (`SimpleGraph.starGraph` and `completeBipartiteGraph`) -/

section StarGraph

/-- Canonical graph isomorphism identifying `completeBipartiteGraph (Fin 1) (Fin n)`
with `SimpleGraph.starGraph (0 : Fin (n + 1))` by mapping the left vertex to `0` and leaf `i` to
`i.succ`. -/
def completeBipartiteStarIso (n : ℕ) :
    completeBipartiteGraph (Fin 1) (Fin n) ≃g
      SimpleGraph.starGraph (0 : Fin (n + 1)) where
  toFun
    | Sum.inl _ => 0
    | Sum.inr i => i.succ
  invFun x := Fin.cases (Sum.inl 0) Sum.inr x
  left_inv
    | Sum.inl a => by simp [Subsingleton.elim a 0]
    | Sum.inr i => by simp
  right_inv x := Fin.cases (by simp) (fun i ↦ by simp) x
  map_rel_iff' := by
    intro a b
    rcases a with a | i <;> rcases b with b | j <;>
      simp [Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

@[simp, grind =]
theorem completeBipartiteStarIso_inl (n : ℕ) (a : Fin 1) :
    completeBipartiteStarIso n (Sum.inl a) = 0 := rfl

@[simp, grind =]
theorem completeBipartiteStarIso_inr (n : ℕ) (i : Fin n) :
    completeBipartiteStarIso n (Sum.inr i) = i.succ := rfl

@[simp, grind =]
theorem completeBipartiteStarIso_symm_zero (n : ℕ) :
    (completeBipartiteStarIso n).symm 0 = Sum.inl 0 := by simp [completeBipartiteStarIso]

@[simp, grind =]
theorem completeBipartiteStarIso_symm_succ (n : ℕ) (i : Fin n) :
    (completeBipartiteStarIso n).symm i.succ = Sum.inr i := by simp [completeBipartiteStarIso]

/-- The two-edge walk `u — r — v` between two non-center vertices `u ≠ r` and `v ≠ r` in
`SimpleGraph.starGraph r`. -/
def starLeafWalk {V : Type*} {r u v : V} (hur : u ≠ r) (hvr : v ≠ r) :
    (SimpleGraph.starGraph r).Walk u v :=
  SimpleGraph.Walk.cons (SimpleGraph.starGraph_center_adj' hur.symm)
    (SimpleGraph.Walk.cons (SimpleGraph.starGraph_center_adj hvr.symm) SimpleGraph.Walk.nil)

/-- Definitional expansion of `starLeafWalk`. -/
theorem starLeafWalk_def {V : Type*} {r u v : V} (hur : u ≠ r) (hvr : v ≠ r) :
    starLeafWalk hur hvr =
      SimpleGraph.Walk.cons (SimpleGraph.starGraph_center_adj' hur.symm)
        (SimpleGraph.Walk.cons (SimpleGraph.starGraph_center_adj hvr.symm)
          SimpleGraph.Walk.nil) := rfl

@[simp, grind =]
theorem length_starLeafWalk {V : Type*} {r u v : V} (hur : u ≠ r) (hvr : v ≠ r) :
    (starLeafWalk hur hvr).length = 2 := rfl

@[simp, grind =]
theorem support_starLeafWalk {V : Type*} {r u v : V} (hur : u ≠ r) (hvr : v ≠ r) :
    (starLeafWalk hur hvr).support = [u, r, v] := rfl

@[simp, grind =]
theorem edges_starLeafWalk {V : Type*} {r u v : V} (hur : u ≠ r) (hvr : v ≠ r) :
    (starLeafWalk hur hvr).edges = [s(u, r), s(r, v)] := rfl

/-- For any two distinct leaves `u ≠ v` (`u ≠ r`, `v ≠ r`), `starLeafWalk hur hvr` is a maximal
geodesic in `SimpleGraph.starGraph r`. -/
theorem isMaximalGeodesic_starLeafWalk {V : Type*} {r u v : V} (hur : u ≠ r) (hvr : v ≠ r)
    (huv : u ≠ v) : (starLeafWalk hur hvr).IsMaximalGeodesic := by
  classical
  rw [SimpleGraph.Walk.isMaximalGeodesic_iff_forall_adj]
  have hdist : (SimpleGraph.starGraph r).dist u v = 2 := by
    simp [SimpleGraph.dist_starGraph, huv, hur, hvr]
  refine ⟨SimpleGraph.Walk.isGeodesic_iff.mpr hdist.symm, fun u' _ ↦ ?_, fun v' _ ↦ ?_⟩ <;>
    · rw [hdist, SimpleGraph.dist_starGraph]; split_ifs <;> omega

/-- When `SimpleGraph.starGraph r` has at least two distinct leaves, a walk `p : Walk u v` is a
maximal geodesic if and only if `u` and `v` are distinct leaves and `p.length = 2`. -/
theorem isMaximalGeodesic_starGraph_iff {V : Type*} {r : V}
    (hleaves : ∃ x y : V, x ≠ r ∧ y ≠ r ∧ x ≠ y) {u v : V}
    (p : (SimpleGraph.starGraph r).Walk u v) :
    p.IsMaximalGeodesic ↔ u ≠ r ∧ v ≠ r ∧ u ≠ v ∧ p.length = 2 := by
  classical
  obtain ⟨x, y, hxr, hyr, hxy⟩ := hleaves
  rw [SimpleGraph.Walk.isMaximalGeodesic_iff_forall_adj]
  refine ⟨fun ⟨hp, hleft, hright⟩ ↦ ?_, fun ⟨hur, hvr, huv, hlen⟩ ↦ ?_⟩
  · have hur : u ≠ r := by
      intro hur_eq
      subst hur_eq
      let z : V := if v = x then y else x
      have hzr : z ≠ u := by dsimp [z]; split_ifs <;> assumption
      have hzv : z ≠ v := by
        dsimp [z]; split_ifs with hvx
        · subst hvx; exact hxy.symm
        · exact Ne.symm hvx
      have hadj : (SimpleGraph.starGraph u).Adj z u := SimpleGraph.starGraph_center_adj' hzr.symm
      have hle := hleft z hadj
      rw [SimpleGraph.dist_starGraph, SimpleGraph.dist_starGraph] at hle
      split_ifs at hle <;> simp_all
    have hvr : v ≠ r := by
      intro hvr_eq
      subst hvr_eq
      let z : V := if u = x then y else x
      have hzr : z ≠ v := by dsimp [z]; split_ifs <;> assumption
      have hzu : u ≠ z := by
        dsimp [z]; split_ifs with hux
        · subst hux; exact hxy
        · exact hux
      have hadj : (SimpleGraph.starGraph v).Adj v z := SimpleGraph.starGraph_center_adj hzr.symm
      have hle := hright z hadj
      rw [SimpleGraph.dist_starGraph, SimpleGraph.dist_starGraph] at hle
      split_ifs at hle <;> simp_all
    have huv : u ≠ v := by
      rintro rfl
      have hadj : (SimpleGraph.starGraph r).Adj r u := SimpleGraph.starGraph_center_adj hur.symm
      have hle := hleft r hadj
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj, SimpleGraph.dist_self] at hle
      omega
    have hdist : (SimpleGraph.starGraph r).dist u v = 2 := by
      simp [SimpleGraph.dist_starGraph, huv, hur, hvr]
    exact ⟨hur, hvr, huv, (SimpleGraph.Walk.isGeodesic_iff.mp hp).trans hdist⟩
  · have hdist : (SimpleGraph.starGraph r).dist u v = 2 := by
      simp [SimpleGraph.dist_starGraph, huv, hur, hvr]
    refine ⟨SimpleGraph.Walk.isGeodesic_iff.mpr (hlen.trans hdist.symm),
      fun u' _ ↦ ?_, fun v' _ ↦ ?_⟩ <;>
      · rw [hdist, SimpleGraph.dist_starGraph]; split_ifs <;> omega

/-- Every walk of length `2` starting at a non-center vertex `u ≠ r` and ending at `v ≠ r` in
`SimpleGraph.starGraph r` equals `starLeafWalk hur hvr`. -/
theorem eq_starLeafWalk_of_length_eq_two {V : Type*} {r u v : V} (hur : u ≠ r) (hvr : v ≠ r)
    (p : (SimpleGraph.starGraph r).Walk u v) (hlen : p.length = 2) :
    p = starLeafWalk hur hvr := by
  cases p with
  | nil => simp at hlen
  | @cons _ w _ h1 q =>
    have hwr : w = r := ((SimpleGraph.starGraph_adj.mp h1).2).resolve_left hur
    subst hwr
    cases q with
    | nil => simp at hlen
    | @cons _ _ _ _ q' =>
      cases q' with
      | nil => rfl
      | cons _ _ => simp at hlen

/-- For `n ≥ 2`, a walk `p` in `SimpleGraph.starGraph (0 : Fin (n + 1))` is a maximal geodesic if
and only if its endpoints are distinct nonzero leaves and `p = starLeafWalk hu hv`. -/
theorem isMaximalGeodesic_starGraph_fin_iff {n : ℕ} (hn : 2 ≤ n) {u v : Fin (n + 1)}
    (p : (SimpleGraph.starGraph (0 : Fin (n + 1))).Walk u v) :
    p.IsMaximalGeodesic ↔ ∃ (hu : u ≠ 0) (hv : v ≠ 0), u ≠ v ∧ p = starLeafWalk hu hv := by
  have hleaves : ∃ x y : Fin (n + 1), x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y :=
    ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff],
      by simp [Fin.ext_iff]⟩
  rw [isMaximalGeodesic_starGraph_iff hleaves]
  refine ⟨fun ⟨hu, hv, huv, hlen⟩ ↦ ⟨hu, hv, huv, eq_starLeafWalk_of_length_eq_two hu hv p hlen⟩,
    fun ⟨hu, hv, huv, hp⟩ ↦ ⟨hu, hv, huv, hp ▸ length_starLeafWalk hu hv⟩⟩

/-- On two vertices (`n = 1`), `SimpleGraph.starGraph (0 : Fin 2)` equals `⊤`. -/
theorem starGraph_fin_two_eq_top : SimpleGraph.starGraph (0 : Fin 2) = ⊤ := by
  ext u v; fin_cases u <;> fin_cases v <;> simp

/-- `SimpleGraph.starGraph (0 : Fin (n + 1))` has `n` edges. -/
theorem card_edgeFinset_starGraph_fin (n : ℕ) :
    (SimpleGraph.starGraph (0 : Fin (n + 1))).edgeFinset.card = n := by
  let emb : Fin n ↪ Sym2 (Fin (n + 1)) :=
    ⟨fun i ↦ s(0, i.succ), fun i j hij ↦ by
      rcases Sym2.eq_iff.mp hij with ⟨-, h⟩ | ⟨h0, -⟩
      · exact Fin.succ_injective _ h
      · exact absurd h0.symm (Fin.succ_ne_zero j)⟩
  have heq : Finset.univ.map emb = (SimpleGraph.starGraph (0 : Fin (n + 1))).edgeFinset := by
    ext e
    simp only [Finset.mem_map, Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset]
    refine Sym2.ind (fun a b ↦ ?_) e
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.starGraph_adj]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      change s(0, i.succ) = s(a, b) at hi
      rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(Fin.succ_ne_zero i).symm, Or.inl rfl⟩
      · exact ⟨Fin.succ_ne_zero i, Or.inr rfl⟩
    · rintro ⟨hab, rfl | rfl⟩
      · exact ⟨b.pred hab.symm, congrArg (fun z ↦ s(0, z)) (Fin.succ_pred b hab.symm)⟩
      · refine ⟨a.pred hab, ?_⟩
        rw [Sym2.eq_swap]
        exact congrArg (fun z ↦ s(0, z)) (Fin.succ_pred a hab)
  rw [← heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- For every `n : ℕ`, the vertex geodesic transversal number of
`SimpleGraph.starGraph (0 : Fin (n + 1))` equals `1`. -/
theorem geodesicTransversalNum_starGraph_fin (n : ℕ) :
    (SimpleGraph.starGraph (0 : Fin (n + 1))).geodesicTransversalNum = 1 :=
  SimpleGraph.geodesicTransversalNum_starGraph (0 : Fin (n + 1))

/-- For every `n : ℕ`, the vertex geodesic transversal number of
`completeBipartiteGraph (Fin 1) (Fin n)` equals `1`. -/
@[simp, grind =]
theorem geodesicTransversalNum_completeBipartiteGraph_one (n : ℕ) :
    (completeBipartiteGraph (Fin 1) (Fin n)).geodesicTransversalNum = 1 :=
  (completeBipartiteStarIso n).geodesicTransversalNum_eq.trans
    (geodesicTransversalNum_starGraph_fin n)

/-- Concrete counterexample for $K_{1,3}$: the vertex geodesic transversal number of
`SimpleGraph.starGraph (0 : Fin 4)` is `1`, hence not `3 - 1 = 2`. -/
theorem geodesicTransversalNum_starGraph_fin_four_ne :
    (SimpleGraph.starGraph (0 : Fin 4)).geodesicTransversalNum ≠ 3 - 1 := by
  rw [geodesicTransversalNum_starGraph_fin (n := 3)]; decide

/-- Concrete counterexample for `completeBipartiteGraph (Fin 1) (Fin 3)`: its vertex
geodesic transversal number is `1`, hence not `3 - 1 = 2`. -/
theorem geodesicTransversalNum_completeBipartiteGraph_one_three_ne :
    (completeBipartiteGraph (Fin 1) (Fin 3)).geodesicTransversalNum ≠ 3 - 1 := by
  rw [geodesicTransversalNum_completeBipartiteGraph_one]; decide

end StarGraph

/-! ### 4. Cycle Graphs (`SimpleGraph.cycleGraph k` for `3 ≤ k`) -/

section CycleGraph

/-- Circular step count `min (v - u).val (u - v).val` between vertices `u, v : Fin k`. -/
def cycleDist {k : ℕ} (u v : Fin k) : ℕ :=
  min (v - u).val (u - v).val

/-- Definitional expansion of `cycleDist`. -/
theorem cycleDist_def {k : ℕ} (u v : Fin k) :
    cycleDist u v = min (v - u).val (u - v).val := rfl

private lemma val_sub_add_val_sub_of_ne {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    (a - b).val + (b - a).val = k := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have h1 := Fin.coe_sub_iff_lt.mpr hlt; have h2 := Fin.coe_sub_iff_le.mpr hlt.le; omega
  · have h1 := Fin.coe_sub_iff_le.mpr hgt.le; have h2 := Fin.coe_sub_iff_lt.mpr hgt; omega

@[simp, grind =]
theorem cycleDist_self {k : ℕ} (u : Fin k) : cycleDist u u = 0 :=
  SimpleGraph.cycleDist_self u

/-- Symmetry of circular distance on `Fin k`. -/
theorem cycleDist_comm {k : ℕ} (u v : Fin k) : cycleDist u v = cycleDist v u :=
  min_comm _ _

/-- Circular distance on `Fin k` never exceeds `k / 2`. -/
theorem cycleDist_le_half {k : ℕ} (u v : Fin k) : cycleDist u v ≤ k / 2 :=
  SimpleGraph.cycleDist_le_half u v

/-- Cyclic forward shift of `u : Fin k` by `m : ℕ` steps modulo `k`. -/
def cycleShift {k : ℕ} (u : Fin k) (m : ℕ) : Fin k :=
  ⟨(u.val + m) % k, Nat.mod_lt _ u.pos⟩

/-- Definitional expansion of `cycleShift`. -/
theorem cycleShift_def {k : ℕ} (u : Fin k) (m : ℕ) :
    cycleShift u m = ⟨(u.val + m) % k, Nat.mod_lt _ u.pos⟩ := rfl

/-- Cyclic backward shift of `u : Fin k` by `m : ℕ` steps modulo `k`. -/
def cycleSubShift {k : ℕ} (u : Fin k) (m : ℕ) : Fin k :=
  ⟨(u.val + (k - m % k)) % k, Nat.mod_lt _ u.pos⟩

/-- Definitional expansion of `cycleSubShift`. -/
theorem cycleSubShift_def {k : ℕ} (u : Fin k) (m : ℕ) :
    cycleSubShift u m = ⟨(u.val + (k - m % k)) % k, Nat.mod_lt _ u.pos⟩ := rfl

/-- Over `Fin k` (`NeZero k`), `cycleShift u m` equals `u + Fin.ofNat k m`. -/
theorem cycleShift_eq_add_ofNat {k : ℕ} [NeZero k] (u : Fin k) (m : ℕ) :
    cycleShift u m = u + Fin.ofNat k m :=
  Fin.ext (by simp [cycleShift, Fin.val_add])

/-- Over `Fin k` (`NeZero k`), `cycleSubShift u m` equals `u - Fin.ofNat k m`. -/
theorem cycleSubShift_eq_sub_ofNat {k : ℕ} [NeZero k] (u : Fin k) (m : ℕ) :
    cycleSubShift u m = u - Fin.ofNat k m := by
  ext; simp only [cycleSubShift, Fin.sub_def, Fin.val_ofNat]; rw [Nat.add_comm (k - m % k) u.val]

private lemma ofNat_add_eq {k : ℕ} [NeZero k] (a b : ℕ) :
    Fin.ofNat k (a + b) = Fin.ofNat k a + Fin.ofNat k b := by
  ext; simp [Fin.val_add, Nat.add_mod]

private lemma ofNat_one_eq {k : ℕ} [NeZero k] : Fin.ofNat k 1 = 1 := rfl

@[simp, grind =]
theorem cycleShift_zero {k : ℕ} (u : Fin k) : cycleShift u 0 = u :=
  Fin.ext (by simp [cycleShift, Nat.mod_eq_of_lt u.isLt])

@[simp, grind =]
theorem cycleShift_cycleShift {k : ℕ} (u : Fin k) (a b : ℕ) :
    cycleShift (cycleShift u a) b = cycleShift u (a + b) :=
  Fin.ext (by simp [cycleShift, Nat.add_assoc])

@[simp, grind =]
theorem cycleSubShift_zero {k : ℕ} (u : Fin k) : cycleSubShift u 0 = u :=
  Fin.ext (by simp [cycleSubShift, Nat.mod_eq_of_lt u.isLt])

@[simp, grind =]
theorem cycleSubShift_cycleSubShift {k : ℕ} (u : Fin k) (a b : ℕ) :
    cycleSubShift (cycleSubShift u a) b = cycleSubShift u (a + b) := by
  have _ : NeZero k := u.neZero
  rw [cycleSubShift_eq_sub_ofNat, cycleSubShift_eq_sub_ofNat, cycleSubShift_eq_sub_ofNat,
    ofNat_add_eq]
  abel

@[simp, grind =]
theorem cycleShift_cycleSubShift_cancel {k : ℕ} (u : Fin k) (m : ℕ) :
    cycleShift (cycleSubShift u m) m = u := by
  have _ : NeZero k := u.neZero
  rw [cycleSubShift_eq_sub_ofNat, cycleShift_eq_add_ofNat, sub_add_cancel]

@[simp, grind =]
theorem cycleSubShift_cycleShift_cancel {k : ℕ} (u : Fin k) (m : ℕ) :
    cycleSubShift (cycleShift u m) m = u := by
  have _ : NeZero k := u.neZero
  rw [cycleShift_eq_add_ofNat, cycleSubShift_eq_sub_ofNat, add_sub_cancel_right]

private lemma cycleShift_val_sub {k : ℕ} (u v : Fin k) :
    cycleShift u (v - u).val = v := by
  have _ : NeZero k := u.neZero
  have hfin : Fin.ofNat k (v - u).val = v - u := by ext; simp
  rw [cycleShift_eq_add_ofNat, hfin, add_sub_cancel]

private lemma cycleSubShift_val_sub {k : ℕ} (u v : Fin k) :
    cycleSubShift u (u - v).val = v := by
  have _ : NeZero k := u.neZero
  have hfin : Fin.ofNat k (u - v).val = u - v := by ext; simp
  rw [cycleSubShift_eq_sub_ofNat, hfin, sub_sub_cancel]

private lemma cycleShift_injective_of_lt {k : ℕ} (u : Fin k) {i j : ℕ} (hi : i < k) (hj : j < k)
    (h : cycleShift u i = cycleShift u j) : i = j := by
  have _ : NeZero k := u.neZero
  rw [cycleShift_eq_add_ofNat, cycleShift_eq_add_ofNat] at h
  have hval := congrArg Fin.val (add_left_cancel h)
  simpa [Fin.val_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hval

/-- The cycle edge joining `x : Fin k` to its cyclic successor `cycleShift x 1`. -/
def cycleEdge {k : ℕ} (x : Fin k) : Sym2 (Fin k) := s(x, cycleShift x 1)

/-- Definitional expansion of `cycleEdge`. -/
theorem cycleEdge_def {k : ℕ} (x : Fin k) : cycleEdge x = s(x, cycleShift x 1) := rfl

/-- Over `Fin k` (`NeZero k`), `cycleEdge x` equals `s(x, x + 1)`. -/
theorem cycleEdge_eq {k : ℕ} [NeZero k] (x : Fin k) : cycleEdge x = s(x, x + 1) := by
  rw [cycleEdge, cycleShift_eq_add_ofNat, ofNat_one_eq]

/-- For `k ≥ 3`, `u` is adjacent to `cycleShift u 1` in `SimpleGraph.cycleGraph k`. -/
theorem cycleGraph_adj_cycleShift_one {k : ℕ} (hk : 3 ≤ k) (u : Fin k) :
    (SimpleGraph.cycleGraph k).Adj u (cycleShift u 1) := by
  have _ : NeZero k := ⟨by omega⟩
  rw [cycleShift_eq_add_ofNat, ofNat_one_eq]
  exact TauCeti.cycleGraph_adj_add_one hk u

/-- For `k ≥ 3`, `u` is adjacent to `cycleSubShift u 1` in `SimpleGraph.cycleGraph k`. -/
theorem cycleGraph_adj_cycleSubShift_one {k : ℕ} (hk : 3 ≤ k) (u : Fin k) :
    (SimpleGraph.cycleGraph k).Adj u (cycleSubShift u 1) := by
  have hadj := cycleGraph_adj_cycleShift_one hk (cycleSubShift u 1)
  rw [cycleShift_cycleSubShift_cancel] at hadj
  exact hadj.symm

private lemma cycleGraph_adj_iff_cycleShift {k : ℕ} (hk : 3 ≤ k) {u v : Fin k} :
    (SimpleGraph.cycleGraph k).Adj u v ↔ v = cycleShift u 1 ∨ u = cycleShift v 1 := by
  have _ : NeZero k := ⟨by omega⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with rfl | rfl
    · exact Or.inl (by rw [cycleShift_eq_add_ofNat, ofNat_one_eq])
    · exact Or.inr (by rw [cycleShift_eq_add_ofNat, ofNat_one_eq])
  · rcases h with rfl | rfl
    · exact cycleGraph_adj_cycleShift_one hk u
    · exact (cycleGraph_adj_cycleShift_one hk v).symm

/-- For `k ≥ 3`, `cycleEdge : Fin k → Sym2 (Fin k)` is injective. -/
theorem cycleEdge_injective {k : ℕ} (hk : 3 ≤ k) :
    Function.Injective (cycleEdge (k := k)) := by
  intro x y hxy
  rcases Sym2.eq_iff.mp hxy with ⟨h, -⟩ | ⟨h1, h2⟩
  · exact h
  · exfalso
    have hy : cycleShift y 0 = cycleShift y 2 := by
      calc cycleShift y 0 = y := cycleShift_zero y
        _ = cycleShift x 1 := h2.symm
        _ = cycleShift (cycleShift y 1) 1 := by rw [h1]
        _ = cycleShift y 2 := cycleShift_cycleShift y 1 1
    have h02 := cycleShift_injective_of_lt y (by omega) (by omega) hy
    omega

/-- For `k ≥ 3`, an unordered vertex pair belongs to `(SimpleGraph.cycleGraph k).edgeSet` if and
only if it has the form `cycleEdge x` for some `x : Fin k`. -/
theorem mem_edgeSet_cycleGraph_iff {k : ℕ} (hk : 3 ≤ k) {e : Sym2 (Fin k)} :
    e ∈ (SimpleGraph.cycleGraph k).edgeSet ↔ ∃ x : Fin k, e = cycleEdge x := by
  refine Sym2.ind (fun u v ↦ ?_) e
  rw [SimpleGraph.mem_edgeSet, cycleGraph_adj_iff_cycleShift hk]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl)
    · exact ⟨u, rfl⟩
    · exact ⟨v, Sym2.eq_swap⟩
  · rintro ⟨x, hx⟩
    rcases Sym2.eq_iff.mp hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- For `k ≥ 3`, `SimpleGraph.cycleGraph k` has `k` edges. -/
@[simp, grind =]
theorem card_edgeFinset_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    (SimpleGraph.cycleGraph k).edgeFinset.card = k := by
  let emb : Fin k ↪ Sym2 (Fin k) := ⟨cycleEdge, cycleEdge_injective hk⟩
  have heq : Finset.univ.map emb = (SimpleGraph.cycleGraph k).edgeFinset := by
    ext e; simp [emb, mem_edgeSet_cycleGraph_iff hk, eq_comm]
  rw [← heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Forward walk of length `m` in `SimpleGraph.cycleGraph k` (`3 ≤ k`) starting at `u` and
stepping `x ↦ cycleShift x 1` at each step. -/
def cycleAddWalk {k : ℕ} (hk : 3 ≤ k) :
    ∀ (u : Fin k) (m : ℕ), (SimpleGraph.cycleGraph k).Walk u (cycleShift u m)
  | u, 0 => SimpleGraph.Walk.nil.copy rfl (cycleShift_zero u).symm
  | u, m + 1 =>
    (SimpleGraph.Walk.cons (cycleGraph_adj_cycleShift_one hk u)
      (cycleAddWalk hk (cycleShift u 1) m)).copy rfl
        (by rw [cycleShift_cycleShift, Nat.add_comm 1 m])

/-- Backward walk of length `m` in `SimpleGraph.cycleGraph k` (`3 ≤ k`) starting at `u` and
stepping `x ↦ cycleSubShift x 1` at each step. -/
def cycleSubWalk {k : ℕ} (hk : 3 ≤ k) :
    ∀ (u : Fin k) (m : ℕ), (SimpleGraph.cycleGraph k).Walk u (cycleSubShift u m)
  | u, 0 => SimpleGraph.Walk.nil.copy rfl (cycleSubShift_zero u).symm
  | u, m + 1 =>
    (SimpleGraph.Walk.cons (cycleGraph_adj_cycleSubShift_one hk u)
      (cycleSubWalk hk (cycleSubShift u 1) m)).copy rfl
        (by rw [cycleSubShift_cycleSubShift, Nat.add_comm 1 m])

@[simp, grind =]
theorem length_cycleAddWalk {k : ℕ} (hk : 3 ≤ k) (u : Fin k) (m : ℕ) :
    (cycleAddWalk hk u m).length = m := by
  induction m generalizing u with
  | zero => simp [cycleAddWalk]
  | succ m ih => simp [cycleAddWalk, ih]

@[simp, grind =]
theorem length_cycleSubWalk {k : ℕ} (hk : 3 ≤ k) (u : Fin k) (m : ℕ) :
    (cycleSubWalk hk u m).length = m := by
  induction m generalizing u with
  | zero => simp [cycleSubWalk]
  | succ m ih => simp [cycleSubWalk, ih]

@[simp, grind =]
theorem getVert_cycleAddWalk {k : ℕ} (hk : 3 ≤ k) (u : Fin k) {m i : ℕ} (hi : i ≤ m) :
    (cycleAddWalk hk u m).getVert i = cycleShift u i := by
  induction m generalizing u i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; simp [cycleAddWalk]
  | succ m ih =>
    cases i with
    | zero => simp [cycleAddWalk]
    | succ j =>
      simp only [cycleAddWalk, SimpleGraph.Walk.getVert_copy,
        SimpleGraph.Walk.getVert_cons_succ]
      rw [ih (cycleShift u 1) (by omega), cycleShift_cycleShift, Nat.add_comm 1 j]

@[simp, grind =]
theorem getVert_cycleSubWalk {k : ℕ} (hk : 3 ≤ k) (u : Fin k) {m i : ℕ} (hi : i ≤ m) :
    (cycleSubWalk hk u m).getVert i = cycleSubShift u i := by
  induction m generalizing u i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; simp [cycleSubWalk]
  | succ m ih =>
    cases i with
    | zero => simp [cycleSubWalk]
    | succ j =>
      simp only [cycleSubWalk, SimpleGraph.Walk.getVert_copy,
        SimpleGraph.Walk.getVert_cons_succ]
      rw [ih (cycleSubShift u 1) (by omega), cycleSubShift_cycleSubShift, Nat.add_comm 1 j]

/-- Vertex membership in `(cycleAddWalk hk u m).support`. -/
theorem mem_support_cycleAddWalk_iff {k : ℕ} (hk : 3 ≤ k) (u : Fin k) (m : ℕ) (x : Fin k) :
    x ∈ (cycleAddWalk hk u m).support ↔ ∃ j ≤ m, x = cycleShift u j := by
  rw [SimpleGraph.Walk.mem_support_iff_exists_getVert]
  refine ⟨fun ⟨j, hjx, hjm⟩ ↦ ⟨j, by simpa using hjm, ?_⟩, fun ⟨j, hjm, hjx⟩ ↦ ⟨j, ?_, ?_⟩⟩
  · rw [← hjx, getVert_cycleAddWalk hk u (by simpa using hjm)]
  · rw [getVert_cycleAddWalk hk u hjm, hjx]
  · simpa using hjm

/-- Edge membership in `(cycleAddWalk hk u m).edges`. -/
theorem mem_edges_cycleAddWalk_iff {k : ℕ} (hk : 3 ≤ k) (u : Fin k) (m : ℕ) (e : Sym2 (Fin k)) :
    e ∈ (cycleAddWalk hk u m).edges ↔ ∃ j < m, e = cycleEdge (cycleShift u j) := by
  induction m generalizing u with
  | zero => simp [cycleAddWalk]
  | succ m ih =>
    simp only [cycleAddWalk, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_cons,
      List.mem_cons, ih (cycleShift u 1)]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨j, hjm, rfl⟩)
      · exact ⟨0, Nat.zero_lt_succ m, by simp [cycleEdge]⟩
      · exact ⟨j + 1, Nat.succ_lt_succ hjm, by rw [cycleShift_cycleShift, Nat.add_comm 1 j]⟩
    · rintro ⟨j, hjm, rfl⟩
      cases j with
      | zero => exact Or.inl (by simp [cycleEdge])
      | succ j' =>
        exact Or.inr ⟨j', Nat.lt_of_succ_lt_succ hjm,
          by rw [cycleShift_cycleShift, Nat.add_comm 1 j']⟩

/-- Exact natural-number distance on `SimpleGraph.cycleGraph k`:
`(cycleGraph k).dist u v = min (v - u).val (u - v).val`. -/
theorem dist_cycleGraph {k : ℕ} (u v : Fin k) :
    (SimpleGraph.cycleGraph k).dist u v = min (v - u).val (u - v).val := by
  rw [SimpleGraph.dist_cycleGraph, SimpleGraph.cycleDist_def]

/-- Every pair of vertices in `SimpleGraph.cycleGraph k` has distance at most `k / 2`. -/
theorem dist_cycleGraph_le_half {k : ℕ} (u v : Fin k) :
    (SimpleGraph.cycleGraph k).dist u v ≤ k / 2 := by
  rw [dist_cycleGraph, ← cycleDist_def]; exact cycleDist_le_half u v

/-- For `m ≤ k / 2` in `SimpleGraph.cycleGraph k` (`3 ≤ k`), `cycleShift u m` lies at exact
distance `m` from `u`. -/
@[grind =]
theorem dist_cycleGraph_cycleShift {k : ℕ} (hk : 3 ≤ k) (u : Fin k) {m : ℕ} (hm : m ≤ k / 2) :
    (SimpleGraph.cycleGraph k).dist u (cycleShift u m) = m := by
  rcases Nat.eq_zero_or_pos m with rfl | _
  · simp
  · have hm_lt : m < k := by omega
    have hne : u ≠ cycleShift u m := fun h ↦ by
      have h0m := cycleShift_injective_of_lt u (by omega) hm_lt ((cycleShift_zero u).trans h)
      omega
    have hval : (cycleShift u m - u).val = m := by
      have _ : NeZero k := ⟨by omega⟩
      rw [cycleShift_eq_add_ofNat, add_sub_cancel_left, Fin.val_ofNat, Nat.mod_eq_of_lt hm_lt]
    have hsum := val_sub_add_val_sub_of_ne hne.symm
    rw [dist_cycleGraph, hval]; omega

/-- For `m ≤ k / 2` in `SimpleGraph.cycleGraph k` (`3 ≤ k`), `cycleSubShift u m` lies at exact
distance `m` from `u`. -/
@[grind =]
theorem dist_cycleGraph_cycleSubShift {k : ℕ} (hk : 3 ≤ k) (u : Fin k) {m : ℕ} (hm : m ≤ k / 2) :
    (SimpleGraph.cycleGraph k).dist u (cycleSubShift u m) = m := by
  have heq : SimpleGraph.dist (SimpleGraph.cycleGraph k) u (cycleSubShift u m) =
      SimpleGraph.dist (SimpleGraph.cycleGraph k)
        (cycleSubShift u m) (cycleShift (cycleSubShift u m) m) := by
    rw [cycleShift_cycleSubShift_cancel, SimpleGraph.dist_comm]
  rw [heq]; exact dist_cycleGraph_cycleShift hk (cycleSubShift u m) hm

/-- `cycleAddWalk hk u m` is a geodesic whenever `m ≤ k / 2`. -/
theorem isGeodesic_cycleAddWalk {k : ℕ} (hk : 3 ≤ k) (u : Fin k) {m : ℕ} (hm : m ≤ k / 2) :
    (cycleAddWalk hk u m).IsGeodesic := by
  rw [SimpleGraph.Walk.isGeodesic_iff, length_cycleAddWalk, dist_cycleGraph_cycleShift hk u hm]

/-- `cycleSubWalk hk u m` is a geodesic whenever `m ≤ k / 2`. -/
theorem isGeodesic_cycleSubWalk {k : ℕ} (hk : 3 ≤ k) (u : Fin k) {m : ℕ} (hm : m ≤ k / 2) :
    (cycleSubWalk hk u m).IsGeodesic := by
  rw [SimpleGraph.Walk.isGeodesic_iff, length_cycleSubWalk, dist_cycleGraph_cycleSubShift hk u hm]

/-- Exact finite diameter of `SimpleGraph.cycleGraph k` (`3 ≤ k`): equals `k / 2`. -/
@[simp, grind =]
theorem diam_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    (SimpleGraph.cycleGraph k).diam = k / 2 := by
  have u₀ : Fin k := ⟨0, by omega⟩
  have hconn : (SimpleGraph.cycleGraph k).Connected := by
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    exact SimpleGraph.connected_cycleGraph_add_one
  have _ : Nonempty (Fin k) := ⟨u₀⟩
  have hfin : (SimpleGraph.cycleGraph k).ediam ≠ ⊤ :=
    SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  obtain ⟨x, y, hxy⟩ := (SimpleGraph.cycleGraph k).exists_dist_eq_diam
  refine le_antisymm (hxy ▸ dist_cycleGraph_le_half x y) ?_
  calc k / 2 = (SimpleGraph.cycleGraph k).dist u₀ (cycleShift u₀ (k / 2)) :=
        (dist_cycleGraph_cycleShift hk u₀ le_rfl).symm
    _ ≤ (SimpleGraph.cycleGraph k).diam := SimpleGraph.dist_le_diam hfin

/-- A walk `p` in `SimpleGraph.cycleGraph k` (`3 ≤ k`) is a maximal geodesic if and only if it is
a geodesic whose endpoints lie at distance `k / 2`. -/
theorem isMaximalGeodesic_cycleGraph_iff {k : ℕ} (hk : 3 ≤ k) {u v : Fin k}
    (p : (SimpleGraph.cycleGraph k).Walk u v) :
    p.IsMaximalGeodesic ↔ p.IsGeodesic ∧ (SimpleGraph.cycleGraph k).dist u v = k / 2 := by
  rw [SimpleGraph.Walk.isMaximalGeodesic_iff_forall_adj]
  refine ⟨fun ⟨hp, hleft, hright⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hdist⟩ ↦ ⟨hp, ?_, ?_⟩⟩
  · have hle := dist_cycleGraph_le_half u v
    by_contra hne
    have hlt : (SimpleGraph.cycleGraph k).dist u v < k / 2 := lt_of_le_of_ne hle hne
    rcases le_or_gt (v - u).val (u - v).val with hvu | huv
    · set m := (v - u).val
      have hm_eq : (SimpleGraph.cycleGraph k).dist u v = m := by
        rw [dist_cycleGraph, min_eq_left hvu]
      have hv_eq : v = cycleShift u m := (cycleShift_val_sub u v).symm
      let v' : Fin k := cycleShift v 1
      have hadj : (SimpleGraph.cycleGraph k).Adj v v' := cycleGraph_adj_cycleShift_one hk v
      have hv'_eq : v' = cycleShift u (m + 1) := by dsimp [v']; rw [hv_eq, cycleShift_cycleShift]
      have hdist' : (SimpleGraph.cycleGraph k).dist u v' = m + 1 := by
        rw [hv'_eq]; exact dist_cycleGraph_cycleShift hk u (by omega)
      have hbad := hright v' hadj; omega
    · set m := (u - v).val
      have hm_eq : (SimpleGraph.cycleGraph k).dist u v = m := by
        rw [dist_cycleGraph, min_eq_right huv.le]
      have hu_eq : u = cycleShift v m := (cycleShift_val_sub v u).symm
      let u' : Fin k := cycleShift u 1
      have hadj : (SimpleGraph.cycleGraph k).Adj u' u :=
        (cycleGraph_adj_cycleShift_one hk u).symm
      have hu'_eq : u' = cycleShift v (m + 1) := by dsimp [u']; rw [hu_eq, cycleShift_cycleShift]
      have hdist' : (SimpleGraph.cycleGraph k).dist u' v = m + 1 := by
        rw [SimpleGraph.dist_comm, hu'_eq]; exact dist_cycleGraph_cycleShift hk v (by omega)
      have hbad := hleft u' hadj; omega
  · intro u' _; rw [hdist]; exact dist_cycleGraph_le_half u' v
  · intro v' _; rw [hdist]; exact dist_cycleGraph_le_half u v'

/-- `cycleAddWalk hk u (k / 2)` is a maximal geodesic in `SimpleGraph.cycleGraph k` (`3 ≤ k`). -/
theorem isMaximalGeodesic_cycleAddWalk_half {k : ℕ} (hk : 3 ≤ k) (u : Fin k) :
    (cycleAddWalk hk u (k / 2)).IsMaximalGeodesic :=
  (isMaximalGeodesic_cycleGraph_iff hk _).mpr
    ⟨isGeodesic_cycleAddWalk hk u le_rfl, dist_cycleGraph_cycleShift hk u le_rfl⟩

/-- `cycleSubWalk hk u (k / 2)` is a maximal geodesic in `SimpleGraph.cycleGraph k` (`3 ≤ k`). -/
theorem isMaximalGeodesic_cycleSubWalk_half {k : ℕ} (hk : 3 ≤ k) (u : Fin k) :
    (cycleSubWalk hk u (k / 2)).IsMaximalGeodesic :=
  (isMaximalGeodesic_cycleGraph_iff hk _).mpr
    ⟨isGeodesic_cycleSubWalk hk u le_rfl, dist_cycleGraph_cycleSubShift hk u le_rfl⟩

/-- The contiguous arc of `L` cycle edges `{cycleEdge (cycleShift a j) | j < L}` starting at
vertex `a : Fin k`. -/
def cycleEdgeArc {k : ℕ} (a : Fin k) (L : ℕ) : Finset (Sym2 (Fin k)) :=
  (Finset.range L).image fun j ↦ cycleEdge (cycleShift a j)

/-- Definitional expansion of `cycleEdgeArc`. -/
theorem cycleEdgeArc_def {k : ℕ} (a : Fin k) (L : ℕ) :
    cycleEdgeArc a L = (Finset.range L).image fun j ↦ cycleEdge (cycleShift a j) := rfl

@[simp, grind =]
theorem mem_cycleEdgeArc {k : ℕ} {a : Fin k} {L : ℕ} {e : Sym2 (Fin k)} :
    e ∈ cycleEdgeArc a L ↔ ∃ j < L, e = cycleEdge (cycleShift a j) := by
  simp [cycleEdgeArc, eq_comm]

/-- Additive characterization of membership in `cycleEdgeArc a L` over `Fin k` (`NeZero k`). -/
theorem mem_cycleEdgeArc_iff_ofNat {k : ℕ} [NeZero k] {a : Fin k} {L : ℕ}
    {e : Sym2 (Fin k)} :
    e ∈ cycleEdgeArc a L ↔ ∃ j < L, e = s(a + Fin.ofNat k j, a + Fin.ofNat k j + 1) := by
  simp [mem_cycleEdgeArc, cycleEdge_eq, cycleShift_eq_add_ofNat]

/-- For `k ≥ 3` and `L ≤ k`, `cycleEdgeArc a L` contains `L` distinct cycle edges. -/
@[simp, grind =]
theorem card_cycleEdgeArc {k : ℕ} (hk : 3 ≤ k) (a : Fin k) {L : ℕ} (hL : L ≤ k) :
    (cycleEdgeArc a L).card = L := by
  rw [cycleEdgeArc, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  exact cycleShift_injective_of_lt a (hi.trans_le hL) (hj.trans_le hL)
    (cycleEdge_injective hk hij)

/-- The edge set of `cycleAddWalk hk a L` coincides with `cycleEdgeArc a L`. -/
@[simp, grind =]
theorem edges_toFinset_cycleAddWalk {k : ℕ} (hk : 3 ≤ k) (a : Fin k) (L : ℕ) :
    (cycleAddWalk hk a L).edges.toFinset = cycleEdgeArc a L := by
  ext e; simp [mem_edges_cycleAddWalk_iff hk]

private lemma eq_cycleAddWalk_of_isPath_cons_shift {k : ℕ} (hk : 3 ≤ k) :
    ∀ (m : ℕ) {u v : Fin k} (hadj : (SimpleGraph.cycleGraph k).Adj u (cycleShift u 1))
      (q : (SimpleGraph.cycleGraph k).Walk (cycleShift u 1) v),
      (SimpleGraph.Walk.cons hadj q).IsPath → q.length = m →
      ∃ hv : v = cycleShift u (m + 1),
        SimpleGraph.Walk.cons hadj q = (cycleAddWalk hk u (m + 1)).copy rfl hv.symm
  | 0, _, _, _, q, _, hlen => by
    cases q with
    | nil => exact ⟨rfl, by simp [cycleAddWalk]⟩
    | cons _ _ => simp at hlen
  | m + 1, u, _, hadj, q, hpath, hlen => by
    cases q with
    | nil => simp at hlen
    | @cons _ x _ hadj₂ r =>
      have hnodup := hpath.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
      have hxu : x ≠ u := fun h ↦ hnodup.1 (List.mem_cons_of_mem _ (h ▸ r.start_mem_support))
      have hx : x = cycleShift (cycleShift u 1) 1 := by
        rcases (cycleGraph_adj_iff_cycleShift hk).mp hadj₂ with hx | hu'
        · exact hx
        · exfalso
          have h2 := congrArg (fun z ↦ cycleSubShift z 1) hu'
          rw [cycleSubShift_cycleShift_cancel, cycleSubShift_cycleShift_cancel] at h2
          exact hxu h2.symm
      subst hx
      have hq_path : (SimpleGraph.Walk.cons hadj₂ r).IsPath :=
        SimpleGraph.Walk.IsPath.of_cons hpath
      obtain ⟨hv, hr_eq⟩ :=
        eq_cycleAddWalk_of_isPath_cons_shift hk m hadj₂ r hq_path (by simpa using hlen)
      subst hv
      refine ⟨by rw [cycleShift_cycleShift, Nat.add_comm 1 (m + 1)], ?_⟩
      simp only [cycleAddWalk, SimpleGraph.Walk.copy_copy]
      rw [hr_eq, SimpleGraph.Walk.copy_rfl_rfl]
      exact (SimpleGraph.Walk.copy_rfl_rfl _).symm

private lemma eq_cycleSubWalk_of_isPath_cons_subShift {k : ℕ} (hk : 3 ≤ k) :
    ∀ (m : ℕ) {u v : Fin k} (hadj : (SimpleGraph.cycleGraph k).Adj u (cycleSubShift u 1))
      (q : (SimpleGraph.cycleGraph k).Walk (cycleSubShift u 1) v),
      (SimpleGraph.Walk.cons hadj q).IsPath → q.length = m →
      ∃ hv : v = cycleSubShift u (m + 1),
        SimpleGraph.Walk.cons hadj q = (cycleSubWalk hk u (m + 1)).copy rfl hv.symm
  | 0, _, _, _, q, _, hlen => by
    cases q with
    | nil => exact ⟨rfl, by simp [cycleSubWalk]⟩
    | cons _ _ => simp at hlen
  | m + 1, u, _, hadj, q, hpath, hlen => by
    cases q with
    | nil => simp at hlen
    | @cons _ x _ hadj₂ r =>
      have hnodup := hpath.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
      have hxu : x ≠ u := fun h ↦ hnodup.1 (List.mem_cons_of_mem _ (h ▸ r.start_mem_support))
      have hx : x = cycleSubShift (cycleSubShift u 1) 1 := by
        rcases (cycleGraph_adj_iff_cycleShift hk).mp hadj₂ with hx | hu'
        · exfalso; rw [cycleShift_cycleSubShift_cancel] at hx; exact hxu hx
        · have h2 := congrArg (fun z ↦ cycleSubShift z 1) hu'
          rw [cycleSubShift_cycleShift_cancel] at h2
          exact h2.symm
      subst hx
      have hq_path : (SimpleGraph.Walk.cons hadj₂ r).IsPath :=
        SimpleGraph.Walk.IsPath.of_cons hpath
      obtain ⟨hv, hr_eq⟩ :=
        eq_cycleSubWalk_of_isPath_cons_subShift hk m hadj₂ r hq_path (by simpa using hlen)
      subst hv
      refine ⟨by rw [cycleSubShift_cycleSubShift, Nat.add_comm 1 (m + 1)], ?_⟩
      simp only [cycleSubWalk, SimpleGraph.Walk.copy_copy]
      rw [hr_eq, SimpleGraph.Walk.copy_rfl_rfl]
      exact (SimpleGraph.Walk.copy_rfl_rfl _).symm

/-- Every simple path `p` in `SimpleGraph.cycleGraph k` (`3 ≤ k`) is equal (up to endpoint cast)
either to `cycleAddWalk hk u p.length` or to `cycleSubWalk hk u p.length`. -/
theorem eq_cycleAddWalk_or_cycleSubWalk_of_isPath {k : ℕ} (hk : 3 ≤ k) {u v : Fin k}
    {p : (SimpleGraph.cycleGraph k).Walk u v} (hp : p.IsPath) :
    (∃ hv : v = cycleShift u p.length, p = (cycleAddWalk hk u p.length).copy rfl hv.symm) ∨
      (∃ hv : v = cycleSubShift u p.length, p = (cycleSubWalk hk u p.length).copy rfl hv.symm) := by
  cases p with
  | nil =>
    refine Or.inl ?_
    change ∃ hv : u = cycleShift u 0,
      (SimpleGraph.Walk.nil : (SimpleGraph.cycleGraph k).Walk u u) =
        (cycleAddWalk hk u 0).copy rfl hv.symm
    exact ⟨(cycleShift_zero u).symm, by
      dsimp [cycleAddWalk]
      rw [SimpleGraph.Walk.copy_copy, SimpleGraph.Walk.copy_rfl_rfl]⟩
  | @cons _ w _ hadj q =>
    rcases (cycleGraph_adj_iff_cycleShift hk).mp hadj with rfl | huw
    · obtain ⟨hv, hq⟩ := eq_cycleAddWalk_of_isPath_cons_shift hk q.length hadj q hp rfl
      exact Or.inl ⟨hv, hq⟩
    · have hw : w = cycleSubShift u 1 := by
        have h := congrArg (fun z ↦ cycleSubShift z 1) huw
        rw [cycleSubShift_cycleShift_cancel] at h
        exact h.symm
      subst hw
      obtain ⟨hv, hq⟩ := eq_cycleSubWalk_of_isPath_cons_subShift hk q.length hadj q hp rfl
      exact Or.inr ⟨hv, hq⟩

private lemma cycleShift_cycleSubShift_succ {k : ℕ} (u : Fin k) (m : ℕ) :
    cycleShift (cycleSubShift u (m + 1)) m = cycleSubShift u 1 := by
  have _ : NeZero k := u.neZero
  rw [cycleSubShift_eq_sub_ofNat, cycleSubShift_eq_sub_ofNat, cycleShift_eq_add_ofNat,
    ofNat_add_eq]
  abel

private lemma cycleSubShift_sub_eq {k : ℕ} (u : Fin k) {L i : ℕ} (hi : i ≤ L) :
    cycleSubShift u i = cycleShift (cycleSubShift u L) (L - i) := by
  have _ : NeZero k := u.neZero
  have hadd : Fin.ofNat k L = Fin.ofNat k (L - i) + Fin.ofNat k i := by
    rw [← ofNat_add_eq, Nat.sub_add_cancel hi]
  rw [cycleSubShift_eq_sub_ofNat, cycleSubShift_eq_sub_ofNat, cycleShift_eq_add_ofNat, hadd]
  abel

private lemma edges_toFinset_cycleSubWalk {k : ℕ} (hk : 3 ≤ k) (u : Fin k) (L : ℕ) :
    (cycleSubWalk hk u L).edges.toFinset = cycleEdgeArc (cycleSubShift u L) L := by
  induction L generalizing u with
  | zero => simp [cycleSubWalk, cycleEdgeArc]
  | succ m ih =>
    ext e
    simp only [cycleSubWalk, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_cons,
      List.toFinset_cons, Finset.mem_insert, ih (cycleSubShift u 1),
      cycleSubShift_cycleSubShift, Nat.add_comm 1 m, mem_cycleEdgeArc]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨j, hjm, rfl⟩)
      · refine ⟨m, Nat.lt_succ_self m, ?_⟩
        rw [Sym2.eq_swap, cycleEdge, cycleShift_cycleSubShift_succ, cycleShift_cycleSubShift_cancel]
      · exact ⟨j, Nat.lt_succ_of_lt hjm, rfl⟩
    · rintro ⟨j, hjm, rfl⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hjm) with rfl | hjlt
      · refine Or.inl ?_
        rw [Sym2.eq_swap, cycleEdge, cycleShift_cycleSubShift_succ, cycleShift_cycleSubShift_cancel]
      · exact Or.inr ⟨j, hjlt, rfl⟩

private lemma mem_support_cycleSubWalk_iff {k : ℕ} (hk : 3 ≤ k) (u : Fin k) (L : ℕ) (x : Fin k) :
    x ∈ (cycleSubWalk hk u L).support ↔ ∃ j ≤ L, x = cycleShift (cycleSubShift u L) j := by
  rw [SimpleGraph.Walk.mem_support_iff_exists_getVert]
  refine ⟨fun ⟨i, hix, hiL⟩ ↦ ?_, fun ⟨j, hjL, hjx⟩ ↦ ?_⟩
  · have hiL' : i ≤ L := by simpa using hiL
    exact ⟨L - i, by omega, by rw [← hix, getVert_cycleSubWalk hk u hiL', cycleSubShift_sub_eq u
      hiL']⟩
  · refine ⟨L - j, ?_, by rw [length_cycleSubWalk]; omega⟩
    rw [getVert_cycleSubWalk hk u (by omega), hjx, cycleSubShift_sub_eq u (by omega : L - j ≤ L),
      Nat.sub_sub_self hjL]

/-- Every maximal geodesic `p` in `SimpleGraph.cycleGraph k` (`3 ≤ k`) has edge set equal to a
contiguous arc `cycleEdgeArc a (k / 2)` of `k / 2` cycle edges. -/
theorem exists_arc_edges_of_isMaximalGeodesic_cycleGraph {k : ℕ} (hk : 3 ≤ k) {u v : Fin k}
    {p : (SimpleGraph.cycleGraph k).Walk u v} (hp : p.IsMaximalGeodesic) :
    ∃ a : Fin k, p.edges.toFinset = cycleEdgeArc a (k / 2) := by
  obtain ⟨hgeo, hdist⟩ := (isMaximalGeodesic_cycleGraph_iff hk p).mp hp
  have hlen : p.length = k / 2 := (SimpleGraph.Walk.isGeodesic_iff.mp hgeo).trans hdist
  rcases eq_cycleAddWalk_or_cycleSubWalk_of_isPath hk hp.isPath with ⟨_, hp_eq⟩ | ⟨_, hp_eq⟩
  · exact ⟨u, by rw [hp_eq, SimpleGraph.Walk.edges_copy, edges_toFinset_cycleAddWalk, hlen]⟩
  · exact ⟨cycleSubShift u (k / 2),
      by rw [hp_eq, SimpleGraph.Walk.edges_copy, edges_toFinset_cycleSubWalk, hlen]⟩

/-- Conversely, for every `a : Fin k`, `cycleEdgeArc a (k / 2)` is the edge set of a maximal
geodesic in `SimpleGraph.cycleGraph k` (`3 ≤ k`). -/
theorem exists_isMaximalGeodesic_cycleGraph_arc_edges {k : ℕ} (hk : 3 ≤ k) (a : Fin k) :
    ∃ (u v : Fin k) (p : (SimpleGraph.cycleGraph k).Walk u v),
      p.IsMaximalGeodesic ∧ p.edges.toFinset = cycleEdgeArc a (k / 2) :=
  ⟨a, cycleShift a (k / 2), cycleAddWalk hk a (k / 2),
    isMaximalGeodesic_cycleAddWalk_half hk a, edges_toFinset_cycleAddWalk hk a (k / 2)⟩

/-- Every maximal geodesic `p` in `SimpleGraph.cycleGraph k` (`3 ≤ k`) visits a contiguous vertex
arc `{cycleShift a j | j ≤ k / 2}` of `k / 2 + 1` vertices. -/
theorem exists_arc_support_of_isMaximalGeodesic_cycleGraph {k : ℕ} (hk : 3 ≤ k) {u v : Fin k}
    {p : (SimpleGraph.cycleGraph k).Walk u v} (hp : p.IsMaximalGeodesic) :
    ∃ a : Fin k, ∀ x : Fin k, x ∈ p.support ↔ ∃ j ≤ k / 2, x = cycleShift a j := by
  obtain ⟨hgeo, hdist⟩ := (isMaximalGeodesic_cycleGraph_iff hk p).mp hp
  have hlen : p.length = k / 2 := (SimpleGraph.Walk.isGeodesic_iff.mp hgeo).trans hdist
  rcases eq_cycleAddWalk_or_cycleSubWalk_of_isPath hk hp.isPath with ⟨_, hp_eq⟩ | ⟨_, hp_eq⟩
  · refine ⟨u, fun x ↦ ?_⟩
    rw [hp_eq, SimpleGraph.Walk.support_copy, hlen, mem_support_cycleAddWalk_iff hk]
  · refine ⟨cycleSubShift u (k / 2), fun x ↦ ?_⟩
    rw [hp_eq, SimpleGraph.Walk.support_copy, hlen, mem_support_cycleSubWalk_iff hk]

/-- For every `k ≥ 3`, the vertex geodesic transversal number of `SimpleGraph.cycleGraph k` is
`2`. -/
theorem geodesicTransversalNum_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    (SimpleGraph.cycleGraph k).geodesicTransversalNum = 2 := by
  let v₀ : Fin k := ⟨0, by omega⟩
  let v₁ : Fin k := ⟨k / 2, by omega⟩
  have _ : Nonempty (Fin k) := ⟨v₀⟩
  refine le_antisymm ?_ ?_
  · let S : Finset (Fin k) := {v₀, v₁}
    have htrans : (SimpleGraph.cycleGraph k).IsGeodesicTransversal (S : Set (Fin k)) := by
      intro u v p hp
      obtain ⟨a, ha⟩ := exists_arc_support_of_isMaximalGeodesic_cycleGraph hk hp
      by_cases ha0 : a.val ≤ k / 2
      · refine ⟨v₁, (ha v₁).mpr ⟨k / 2 - a.val, by omega, ?_⟩, by simp [S]⟩
        ext; simp only [cycleShift, v₁]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · refine ⟨v₀, (ha v₀).mpr ⟨k - a.val, by omega, ?_⟩, by simp [S]⟩
        ext; simp only [cycleShift, v₀]
        have heq : a.val + (k - a.val) = k := by omega
        rw [heq, Nat.mod_self]
    exact (SimpleGraph.geodesicTransversalNum_le_of_isGeodesicTransversal htrans).trans
      Finset.card_le_two
  · obtain ⟨S, hScard, hS⟩ :=
      (SimpleGraph.cycleGraph k).exists_finset_card_eq_geodesicTransversalNum
    rw [← hScard]
    by_contra hlt
    have h1 : 1 ≤ S.card := hScard ▸ SimpleGraph.one_le_geodesicTransversalNum _
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
    let a : Fin k := cycleShift x 1
    obtain ⟨w, hwp, hwS⟩ := hS (cycleAddWalk hk a (k / 2))
      (isMaximalGeodesic_cycleAddWalk_half hk a)
    have hwx : w = x := by simpa using hwS
    rw [hwx] at hwp
    obtain ⟨j, hj, hjx⟩ := (mem_support_cycleAddWalk_iff hk a (k / 2) x).mp hwp
    rw [cycleShift_cycleShift] at hjx
    have h0 := cycleShift_injective_of_lt x (by omega) (by omega)
      ((cycleShift_zero x).trans hjx)
    omega

/-- For every `k ≥ 3`, no set of fewer than `2` edges hits `cycleEdgeArc a (k / 2)` for all
`a : Fin k`. -/
theorem not_exists_card_lt_two_hitting_cycleEdgeArc {k : ℕ} (hk : 3 ≤ k)
    {S : Finset (Sym2 (Fin k))} (hS : S.card < 2) :
    ¬ ∀ a : Fin k, ∃ e ∈ cycleEdgeArc a (k / 2), e ∈ S := by
  intro hall
  let A : Finset (Fin k) := Finset.univ.filter fun x : Fin k ↦ cycleEdge x ∈ S
  have hAcard : A.card ≤ 1 := by
    have hinj : Set.InjOn (cycleEdge (k := k)) (A : Set (Fin k)) := (cycleEdge_injective hk).injOn
    have hmaps : Set.MapsTo (cycleEdge (k := k)) (A : Set (Fin k)) (S : Set (Sym2 (Fin k))) :=
      fun x hx ↦ by simpa [A] using hx
    have hle := Finset.card_le_card_of_injOn cycleEdge hmaps hinj
    omega
  rcases Nat.eq_zero_or_pos A.card with hA0 | _
  · have hAempty : A = ∅ := Finset.card_eq_zero.mp hA0
    obtain ⟨e, he_arc, heS⟩ := hall ⟨0, by omega⟩
    obtain ⟨j, -, rfl⟩ := mem_cycleEdgeArc.mp he_arc
    have hmem : cycleShift ⟨0, by omega⟩ j ∈ A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, heS⟩
    simp [hAempty] at hmem
  · obtain ⟨x, hxA⟩ := Finset.card_eq_one.mp (by omega : A.card = 1)
    let a : Fin k := cycleShift x 1
    obtain ⟨e, he_arc, heS⟩ := hall a
    obtain ⟨j, hj, rfl⟩ := mem_cycleEdgeArc.mp he_arc
    have hmem : cycleShift a j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heS⟩
    rw [hxA, Finset.mem_singleton, cycleShift_cycleShift] at hmem
    have h0 := cycleShift_injective_of_lt x (by omega) (by omega)
      (hmem.trans (cycleShift_zero x).symm)
    omega

/-- For even `k ≥ 4`, there exists a subset `S ⊆ (SimpleGraph.cycleGraph k).edgeFinset` of
cardinality `2` hitting `cycleEdgeArc a (k / 2)` for every `a : Fin k`. -/
theorem exists_edgeFinset_card_two_hitting_cycleEdgeArc_of_even {k : ℕ} (hk : 4 ≤ k)
    (heven : Even k) :
    ∃ S ⊆ (SimpleGraph.cycleGraph k).edgeFinset,
      S.card = 2 ∧ ∀ a : Fin k, ∃ e ∈ cycleEdgeArc a (k / 2), e ∈ S := by
  have hk3 : 3 ≤ k := by omega
  obtain ⟨m, hm_eq⟩ := heven
  have h2m : k = 2 * m := by omega
  subst h2m
  let x₀ : Fin (2 * m) := ⟨0, by omega⟩
  let x₁ : Fin (2 * m) := ⟨m, by omega⟩
  have hne : cycleEdge x₀ ≠ cycleEdge x₁ := fun h ↦ by
    have hx := cycleEdge_injective hk3 h; simp [x₀, x₁, Fin.ext_iff] at hx; omega
  refine ⟨{cycleEdge x₀, cycleEdge x₁}, ?_, Finset.card_pair hne, ?_⟩
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rw [SimpleGraph.mem_edgeFinset, mem_edgeSet_cycleGraph_iff hk3]
    exact he.elim (fun h ↦ ⟨x₀, h⟩) (fun h ↦ ⟨x₁, h⟩)
  · intro a
    rw [show 2 * m / 2 = m by omega]
    rcases eq_or_ne a.val 0 with ha0 | ha0
    · refine ⟨cycleEdge x₀, mem_cycleEdgeArc.mpr ⟨0, by omega, ?_⟩, by simp⟩
      congr 1; ext; simp [x₀, ha0]
    · by_cases ham : a.val ≤ m
      · refine ⟨cycleEdge x₁, mem_cycleEdgeArc.mpr ⟨m - a.val, by omega, ?_⟩, by simp⟩
        congr 1; ext; simp only [x₁, cycleShift]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · refine ⟨cycleEdge x₀, mem_cycleEdgeArc.mpr ⟨2 * m - a.val, by omega, ?_⟩, by simp⟩
        congr 1; ext; simp only [x₀, cycleShift]
        rw [show a.val + (2 * m - a.val) = 2 * m by omega, Nat.mod_self]

/-- For odd `k ≥ 3`, no set of fewer than `3` edges hits `cycleEdgeArc a (k / 2)` for all
`a : Fin k`. -/
theorem not_exists_card_lt_three_hitting_cycleEdgeArc_of_odd {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k)
    {S : Finset (Sym2 (Fin k))} (hS : S.card < 3) :
    ¬ ∀ a : Fin k, ∃ e ∈ cycleEdgeArc a (k / 2), e ∈ S := by
  intro hall
  rcases lt_or_ge S.card 2 with hlt2 | _
  · exact not_exists_card_lt_two_hitting_cycleEdgeArc hk hlt2 hall
  · obtain ⟨m, rfl⟩ := hodd
    let A : Finset (Fin (2 * m + 1)) :=
      Finset.univ.filter fun x : Fin (2 * m + 1) ↦ cycleEdge x ∈ S
    have hinj : Set.InjOn (cycleEdge (k := 2 * m + 1)) (A : Set (Fin (2 * m + 1))) :=
      (cycleEdge_injective hk).injOn
    have hmaps : Set.MapsTo (cycleEdge (k := 2 * m + 1))
        (A : Set (Fin (2 * m + 1))) (S : Set (Sym2 (Fin (2 * m + 1)))) :=
      fun x hx ↦ by simpa [A] using hx
    have hAle : A.card ≤ 2 := (Finset.card_le_card_of_injOn cycleEdge hmaps hinj).trans (by omega)
    rcases lt_or_eq_of_le hAle with hAlt2 | hAeq2
    · refine not_exists_card_lt_two_hitting_cycleEdgeArc hk
        (Finset.card_image_le.trans_lt hAlt2 : (A.image cycleEdge).card < 2) fun a ↦ ?_
      obtain ⟨e, he_arc, heS⟩ := hall a
      obtain ⟨j, hj, rfl⟩ := mem_cycleEdgeArc.mp he_arc
      exact ⟨cycleEdge (cycleShift a j), mem_cycleEdgeArc.mpr ⟨j, hj, rfl⟩,
        Finset.mem_image.mpr ⟨cycleShift a j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heS⟩, rfl⟩⟩
    · obtain ⟨x, y, hxy, hA⟩ := Finset.card_eq_two.mp hAeq2
      have hsum := val_sub_add_val_sub_of_ne hxy.symm
      have hdiv : (2 * m + 1) / 2 = m := by omega
      have avoid_pair : ∀ u v : Fin (2 * m + 1), m + 1 ≤ (v - u).val →
          ∀ j < m, cycleShift (cycleShift u 1) j ≠ u ∧ cycleShift (cycleShift u 1) j ≠ v := by
        intro u v hvu j hj
        rw [cycleShift_cycleShift]
        refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
        · have h0 := cycleShift_injective_of_lt u (by omega) (by omega)
            (h1.trans (cycleShift_zero u).symm); omega
        · rw [(cycleShift_val_sub u v).symm] at h2
          have h0 := cycleShift_injective_of_lt u (by omega) (by omega) h2; omega
      rcases le_or_gt (m + 1) (y - x).val with hyx | hyx
      · obtain ⟨e, he_arc, heS⟩ := hall (cycleShift x 1)
        rw [hdiv] at he_arc; obtain ⟨j, hj, rfl⟩ := mem_cycleEdgeArc.mp he_arc
        have hmem : cycleShift (cycleShift x 1) j ∈ A :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heS⟩
        rw [hA, Finset.mem_insert, Finset.mem_singleton] at hmem
        have ⟨h1, h2⟩ := avoid_pair x y hyx j hj
        exact hmem.elim h1 h2
      · obtain ⟨e, he_arc, heS⟩ := hall (cycleShift y 1)
        rw [hdiv] at he_arc; obtain ⟨j, hj, rfl⟩ := mem_cycleEdgeArc.mp he_arc
        have hmem : cycleShift (cycleShift y 1) j ∈ A :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heS⟩
        rw [hA, Finset.mem_insert, Finset.mem_singleton] at hmem
        have ⟨h1, h2⟩ := avoid_pair y x (by omega) j hj
        exact hmem.elim h2 h1

/-- For odd `k ≥ 3`, there exists a subset `S ⊆ (SimpleGraph.cycleGraph k).edgeFinset` of
cardinality `3` hitting `cycleEdgeArc a (k / 2)` for every `a : Fin k`. -/
theorem exists_edgeFinset_card_three_hitting_cycleEdgeArc_of_odd {k : ℕ} (hk : 3 ≤ k)
    (hodd : Odd k) :
    ∃ S ⊆ (SimpleGraph.cycleGraph k).edgeFinset,
      S.card = 3 ∧ ∀ a : Fin k, ∃ e ∈ cycleEdgeArc a (k / 2), e ∈ S := by
  obtain ⟨m, rfl⟩ := hodd
  let x₀ : Fin (2 * m + 1) := ⟨0, by omega⟩
  let x₁ : Fin (2 * m + 1) := ⟨m, by omega⟩
  let x₂ : Fin (2 * m + 1) := ⟨2 * m, by omega⟩
  have h01 : cycleEdge x₀ ≠ cycleEdge x₁ := fun h ↦ by
    have hx := cycleEdge_injective hk h; simp [x₀, x₁, Fin.ext_iff] at hx; omega
  have h02 : cycleEdge x₀ ≠ cycleEdge x₂ := fun h ↦ by
    have hx := cycleEdge_injective hk h; simp [x₀, x₂, Fin.ext_iff] at hx; omega
  have h12 : cycleEdge x₁ ≠ cycleEdge x₂ := fun h ↦ by
    have hx := cycleEdge_injective hk h; simp [x₁, x₂, Fin.ext_iff] at hx; omega
  refine ⟨{cycleEdge x₀, cycleEdge x₁, cycleEdge x₂}, ?_, ?_, ?_⟩
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rw [SimpleGraph.mem_edgeFinset, mem_edgeSet_cycleGraph_iff hk]
    rcases he with rfl | rfl | rfl
    · exact ⟨x₀, rfl⟩
    · exact ⟨x₁, rfl⟩
    · exact ⟨x₂, rfl⟩
  · rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  · intro a
    rw [show (2 * m + 1) / 2 = m by omega]
    rcases eq_or_ne a.val 0 with ha0 | ha0
    · refine ⟨cycleEdge x₀, mem_cycleEdgeArc.mpr ⟨0, by omega, ?_⟩, by simp⟩
      congr 1; ext; simp [x₀, ha0]
    · by_cases ham : a.val ≤ m
      · refine ⟨cycleEdge x₁, mem_cycleEdgeArc.mpr ⟨m - a.val, by omega, ?_⟩, by simp⟩
        congr 1; ext; simp only [x₁, cycleShift]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · refine ⟨cycleEdge x₂, mem_cycleEdgeArc.mpr ⟨2 * m - a.val, by omega, ?_⟩, by simp⟩
        congr 1; ext; simp only [x₂, cycleShift]; rw [Nat.mod_eq_of_lt (by omega)]; omega

end CycleGraph

end Papers.arxiv_2610_36821
