module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyi Zhang, Yixin Cao, "Minimum Sum Set
   Cover: Structures and Algorithm", arXiv:2605.21920, https://arxiv.org/abs/2605.21920.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2605_21920.FigureAlgCounterexample
public import Papers.arxiv_2605_21920.GraphLowerBound.Asymptotics
public import Papers.arxiv_2605_21920.HypergraphLowerBound
public import Papers.arxiv_2605_21920.MisraGries
public import Papers.arxiv_2605_21920.Sunflower
public import Papers.arxiv_2605_21920.UpperBounds

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5c: Repaired Executable FPT Algorithm for MSSC and Headline Witnesses

Because `Figure alg:main` (`main.tex:885-920`) is incomplete on 3-uniform hypergraphs (refuted by
`figure_alg_main_counterexample`), this module constructs a fully executable, verified
fixed-parameter tractable algorithm `msscFPT` in `Cslib.Algorithms.Lean.TimeM ℕ` for the decision
version of minimum sum set cover on bounded-rank hypergraphs (`main.tex:169-174, 864-943`).

Instead of guessing an unordered vertex set `S` and discarding isolated vertices of `H - S`,
`msscFPT` exploits the antitone effective-coverage property of optimal MSSC sequences: the first
vertex `v` of any minimum-cost covering sequence of length at most `k` satisfies
`k * deg(H, v) ≥ |E(H)|`. Running the executable Misra–Gries heavy-hitter scan with capacity
`r * k` over the edge incidence stream identifies a candidate set of size at most `r * k`
containing `v` in `O(r^2 k |E(H)|)` steps with zero dependence on `|V(H)|`, yielding exact
soundness, completeness, and FPT running time `O(r^{k+1} (k+1)! |E(H)|)`.

## Main definitions

- `Papers.«arxiv-2605.21920».seqCovers`, `Papers.«arxiv-2605.21920».seqCoverCost`,
  `Papers.«arxiv-2605.21920».IsFeasibleMSSCList`: list-encoded MSSC decision problem.
- `Papers.«arxiv-2605.21920».RepresentsHypergraph`: exact correspondence between a finite
  hypergraph `H` and an executable list representation `edges : List (List V)`.
- `Papers.«arxiv-2605.21920».misraGriesM`: executable Misra–Gries heavy-hitter finder in
  `Cslib.Algorithms.Lean.TimeM ℕ`.
- `Papers.«arxiv-2605.21920».msscFPT`: repaired executable FPT solver for bounded-rank MSSC.
- `Papers.«arxiv-2605.21920».msscRankOneM`: exact linear-time solver for rank-1 hypergraphs.

## Main results

- `Papers.«arxiv-2605.21920».isFeasibleMSSC_iff_list`: exact equivalence between `IsFeasibleMSSC`
  and `IsFeasibleMSSCList` under `RepresentsHypergraph`.
- `Papers.«arxiv-2605.21920».misraGriesM_spec`: soundness, cardinality bound `≤ cap`, and linear
  step bound for `misraGriesM`.
- `Papers.«arxiv-2605.21920».thm_alg`: exact soundness, completeness, and verified FPT time bound
  `≤ 10 * r^{k+1} * (k+1)! * (|E(H)| + 1)` for `msscFPT` on every finite hypergraph of rank `≤ r`.
- `Papers.«arxiv-2605.21920».thm_alg_within_paper_bound`: explicit comparison showing `msscFPT`
  also satisfies the paper's `O(r^{r+k} k^r |E(H)| + (rk)^{rk})` expression whenever `k ≤ r` or
  `|E(H)| ≤ r^{k-1} k^k`.
- `Papers.«arxiv-2605.21920».thm_alg_rank_one`: exact `O(|E(H)|)` solver when `r = 1`.
- Joint non-vacuity witnesses for the headline theorems of Sections 1–5.
-/

public section

namespace Papers.arxiv_2605_21920

open Cslib.Algorithms.Lean
open scoped Hypergraph

private lemma ret_tbind' {T γ δ : Type*} [Add T] (m : TimeM T γ) (f : γ → TimeM T δ) :
    (TimeM.bind m f).ret = (f m.ret).ret := rfl

private lemma time_tbind' {T γ δ : Type*} [Add T] (m : TimeM T γ) (f : γ → TimeM T δ) :
    (TimeM.bind m f).time = m.time + (f m.ret).time := rfl

section ListRepresentation

variable {V : Type*} [DecidableEq V]

/-- Predicate asserting that vertex sequence `seq` hits every hyperedge in `edges`. -/
def seqCovers (seq : List V) (edges : List (List V)) : Prop :=
  ∀ e ∈ edges, ∃ v ∈ seq, v ∈ e

/-- Exact sum-cover cost of vertex sequence `seq` on hyperedge list `edges`. -/
def seqCoverCost : List V → List (List V) → ℕ
  | [], _ => 0
  | v :: rest, edges =>
    edges.length + seqCoverCost rest (edges.filter (fun e => decide (v ∉ e)))

/-- List-encoded feasibility predicate for the decision version of MSSC. -/
def IsFeasibleMSSCList (edges : List (List V)) (k w : ℕ) : Prop :=
  ∃ seq : List V, seq.length ≤ k ∧ seqCovers seq edges ∧ seqCoverCost seq edges ≤ w

/-- Exact correspondence between a hypergraph `H` and a duplicate-free list `edges : List (List V)`
of vertex lists representing its hyperedges. -/
def RepresentsHypergraph (H : Hypergraph V) (edges : List (List V)) : Prop :=
  (edges.map (fun e => (e.toFinset : Set V))).Nodup ∧
  (∀ e ∈ edges, e.Nodup) ∧
  ∀ s : Set V, s ∈ E(H) ↔ ∃ e ∈ edges, (e.toFinset : Set V) = s

/-- The `1`-indexed position of the first vertex of `seq` belonging to `e`. -/
private def listEdgePos : List V → List V → ℕ
  | [], _ => 0
  | v :: rest, e => if v ∈ e then 1 else 1 + listEdgePos rest e

private lemma listEdgePos_pos_of_mem {seq e : List V} (h : ∃ v ∈ seq, v ∈ e) :
    1 ≤ listEdgePos seq e := by
  induction seq with
  | nil => rcases h with ⟨_, hnil, _⟩; simp at hnil
  | cons v rest ih =>
    unfold listEdgePos
    by_cases hv : v ∈ e
    · simp [hv]
    · simp only [hv, ↓reduceIte]
      omega

private lemma listEdgePos_eq_iff {seq e : List V} (hcov : ∃ v ∈ seq, v ∈ e)
    {i : ℕ} (hi : i < seq.length) :
    listEdgePos seq e = i + 1 ↔
      seq[i] ∈ e ∧ ∀ j (hj : j < i), seq[j]'(lt_trans hj hi) ∉ e := by
  induction seq generalizing i with
  | nil => simp at hi
  | cons v rest ih =>
    cases i with
    | zero =>
      simp only [listEdgePos, List.getElem_cons_zero, zero_add]
      by_cases hv : v ∈ e
      · simp [hv]
      · have hrest : ∃ u ∈ rest, u ∈ e := by
          rcases hcov with ⟨u, hu, hue⟩
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact absurd hue hv
          · exact ⟨u, hu', hue⟩
        have hpos := listEdgePos_pos_of_mem hrest
        simp only [hv, ↓reduceIte, false_and, iff_false]
        omega
    | succ i' =>
      simp only [listEdgePos, List.getElem_cons_succ]
      by_cases hv : v ∈ e
      · simp only [hv, ↓reduceIte]
        constructor
        · intro h; omega
        · rintro ⟨_, hprev⟩
          exact absurd hv (hprev 0 (Nat.succ_pos i'))
      · have hrest : ∃ u ∈ rest, u ∈ e := by
          rcases hcov with ⟨u, hu, hue⟩
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact absurd hue hv
          · exact ⟨u, hu', hue⟩
        simp only [hv, ↓reduceIte]
        have hadd : 1 + listEdgePos rest e = i' + 1 + 1 ↔ listEdgePos rest e = i' + 1 := by omega
        rw [hadd, ih hrest (by simp at hi; omega)]
        constructor
        · rintro ⟨hmem, hprev⟩
          refine ⟨hmem, fun j hj => ?_⟩
          cases j with
          | zero => exact hv
          | succ j' => exact hprev j' (Nat.lt_of_succ_lt_succ hj)
        · rintro ⟨hmem, hprev⟩
          refine ⟨hmem, fun j hj => ?_⟩
          exact hprev (j + 1) (Nat.succ_lt_succ hj)

private lemma seqCoverCost_eq_sum_listEdgePos (seq : List V) :
    ∀ edges : List (List V), seqCoverCost seq edges = (edges.map (listEdgePos seq)).sum := by
  induction seq with
  | nil =>
    intro edges
    induction edges with
    | nil => simp [seqCoverCost]
    | cons e es ih => simp [seqCoverCost, listEdgePos] at ih ⊢
  | cons v rest ih =>
    intro edges
    simp only [seqCoverCost, ih]
    induction edges with
    | nil => simp
    | cons e es ihe =>
      simp only [List.length_cons, List.filter_cons, List.map_cons, List.sum_cons]
      have hhd : listEdgePos (v :: rest) e = if v ∈ e then 1 else 1 + listEdgePos rest e := rfl
      rw [hhd]
      by_cases hv : v ∈ e
      · simp only [hv, ↓reduceIte, not_true_eq_false, decide_false, Bool.false_eq_true]
        omega
      · simp only [hv, ↓reduceIte, not_false_eq_true, decide_true, List.map_cons, List.sum_cons]
        omega

/-- Remove vertices from `seq` that cover no remaining hyperedge in `edges`. -/
private def pruneSeq : List V → List (List V) → List V
  | [], _ => []
  | v :: rest, edges =>
    if (edges.filter (fun e => decide (v ∈ e))).isEmpty then
      pruneSeq rest edges
    else
      v :: pruneSeq rest (edges.filter (fun e => decide (v ∉ e)))

private lemma pruneSeq_spec (seq : List V) :
    ∀ edges : List (List V),
      (pruneSeq seq edges).length ≤ seq.length ∧
      (seqCovers seq edges → seqCovers (pruneSeq seq edges) edges) ∧
      seqCoverCost (pruneSeq seq edges) edges ≤ seqCoverCost seq edges ∧
      (pruneSeq seq edges).Nodup ∧
      ∀ v ∈ pruneSeq seq edges, ∃ e ∈ edges, v ∈ e := by
  induction seq with
  | nil =>
    intro edges
    simp [pruneSeq]
  | cons v rest ih =>
    intro edges
    unfold pruneSeq
    by_cases hemp : (edges.filter (fun e => decide (v ∈ e))).isEmpty
    · simp only [hemp, ↓reduceIte]
      have hnone : ∀ e ∈ edges, v ∉ e := by
        intro e he hve
        have hmem : e ∈ edges.filter (fun e => decide (v ∈ e)) :=
          List.mem_filter.mpr ⟨he, decide_eq_true hve⟩
        rw [List.isEmpty_iff.mp hemp] at hmem
        simp at hmem
      have hfilt_eq : edges.filter (fun e => decide (v ∉ e)) = edges := by
        rw [List.filter_eq_self]
        intro e he
        exact decide_eq_true (hnone e he)
      obtain ⟨hlen, hcov, hcost, hnd, hinc⟩ := ih edges
      refine ⟨by simp; omega, ?_, ?_, hnd, hinc⟩
      · intro hsc
        refine hcov (fun e he => ?_)
        obtain ⟨u, hu, hue⟩ := hsc e he
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact absurd hue (hnone e he)
        · exact ⟨u, hu', hue⟩
      · rw [seqCoverCost, hfilt_eq]
        omega
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      set edges' := edges.filter (fun e => decide (v ∉ e))
      obtain ⟨hlen, hcov, hcost, hnd, hinc⟩ := ih edges'
      have hv_in : ∃ e ∈ edges, v ∈ e := by
        cases hf : edges.filter (fun e => decide (v ∈ e)) with
        | nil => exfalso; exact hemp (by simp [hf])
        | cons e _ =>
          have hmem : e ∈ edges.filter (fun e => decide (v ∈ e)) := by
            rw [hf]; exact List.mem_cons_self ..
          obtain ⟨he, hve⟩ := List.mem_filter.mp hmem
          exact ⟨e, he, of_decide_eq_true hve⟩
      refine ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
      · intro hsc e he
        by_cases hve : v ∈ e
        · exact ⟨v, List.mem_cons_self .., hve⟩
        · have he' : e ∈ edges' := List.mem_filter.mpr ⟨he, decide_eq_true hve⟩
          have hsc' : seqCovers rest edges' := by
            intro e₁ he₁
            obtain ⟨he₁_in, hv_not⟩ := List.mem_filter.mp he₁
            obtain ⟨u, hu, hue₁⟩ := hsc e₁ he₁_in
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact absurd hue₁ (of_decide_eq_true hv_not)
            · exact ⟨u, hu', hue₁⟩
          obtain ⟨u, hu, hue⟩ := hcov hsc' e he'
          exact ⟨u, List.mem_cons_of_mem v hu, hue⟩
      · simp only [seqCoverCost]
        change edges.length + seqCoverCost (pruneSeq rest edges') edges' ≤
          edges.length + seqCoverCost rest edges'
        omega
      · rw [List.nodup_cons]
        refine ⟨fun hv_mem => ?_, hnd⟩
        obtain ⟨e, he', hve⟩ := hinc v hv_mem
        have hv_not : v ∉ e := of_decide_eq_true (List.mem_filter.mp he').2
        exact hv_not hve
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hv_in
        · obtain ⟨e, he', hue⟩ := hinc u hu'
          exact ⟨e, (List.mem_filter.mp he').1, hue⟩

/-- If `edges` represents a finite hypergraph `H`, then `edges.length = H.size`. -/
theorem representsHypergraph_length {H : Hypergraph V} (hV : V(H).Finite)
    {edges : List (List V)} (hrep : RepresentsHypergraph H edges) :
    edges.length = H.size := by
  classical
  have hEfin := H.finite_edgeSet_of_finite_vertexSet hV
  have hfin_eq : (edges.map (fun e => (e.toFinset : Set V))).toFinset = hEfin.toFinset := by
    ext s
    simp only [List.mem_toFinset, List.mem_map, Set.Finite.mem_toFinset]
    exact (hrep.2.2 s).symm
  rw [Hypergraph.size_def, Set.ncard_eq_toFinset_card E(H) hEfin, ← hfin_eq,
    List.toFinset_card_of_nodup hrep.1, List.length_map]

/-- If `edges` represents `H` and every edge of `H` has size at most `r`, then every list in
`edges` has length at most `r`. -/
theorem representsHypergraph_length_le {H : Hypergraph V} {edges : List (List V)} {r : ℕ}
    (hrep : RepresentsHypergraph H edges) (hrank : ∀ e ∈ E(H), e.ncard ≤ r) :
    ∀ e ∈ edges, e.length ≤ r := by
  intro e he
  have hmem : (e.toFinset : Set V) ∈ E(H) := (hrep.2.2 _).mpr ⟨e, he, rfl⟩
  have hle := hrank _ hmem
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup (hrep.2.1 e he)] at hle
  exact hle

/-- Exact bridge between the hypergraph feasibility predicate `IsFeasibleMSSC` and the executable
list feasibility predicate `IsFeasibleMSSCList`. -/
theorem isFeasibleMSSC_iff_list {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) {edges : List (List V)} (hrep : RepresentsHypergraph H edges)
    (k w : ℕ) :
    IsFeasibleMSSC H k w ↔ IsFeasibleMSSCList edges k w := by
  classical
  have hEfin := H.finite_edgeSet_of_finite_vertexSet hV
  have hfin_eq : (edges.map (fun e => (e.toFinset : Set V))).toFinset = hEfin.toFinset := by
    ext s
    simp only [List.mem_toFinset, List.mem_map, Set.Finite.mem_toFinset]
    exact (hrep.2.2 s).symm
  constructor
  · rintro ⟨σ, hcov_le, hcost_le⟩
    have hcs_ord : coverSize H σ ≤ H.order := coverSize_le_order hne σ
    let seq : List V :=
      (List.finRange (coverSize H σ)).map
        (fun i => (σ.symm ⟨i.1, lt_of_lt_of_le i.2 hcs_ord⟩ : V))
    have hseq_len : seq.length = coverSize H σ := by simp [seq]
    have hseq_get : ∀ (j : ℕ) (hj : j < seq.length),
        seq[j] = (σ.symm ⟨j, lt_of_lt_of_le (by omega) hcs_ord⟩ : V) := by
      intro j hj
      simp [seq]
    have hseq_cov : seqCovers seq edges := by
      intro e he
      have heE : (e.toFinset : Set V) ∈ E(H) := (hrep.2.2 _).mpr ⟨e, he, rfl⟩
      obtain ⟨v, hve, hvpos⟩ := exists_mem_edgeCoverPos_eq hne σ heE
      have hle := edgeCoverPos_le_coverSize hV σ heE
      have hv_lt : (σ v).1 < coverSize H σ := by omega
      refine ⟨(v : V), ?_, List.mem_toFinset.mp hve⟩
      rw [List.mem_map]
      refine ⟨⟨(σ v).1, hv_lt⟩, List.mem_finRange _, ?_⟩
      have hfin : (⟨(σ v).1, lt_of_lt_of_le hv_lt hcs_ord⟩ : Fin H.order) = σ v := Fin.ext rfl
      rw [hfin, Equiv.symm_apply_apply]
    have hpos_eq : ∀ e ∈ edges, listEdgePos seq e = edgeCoverPos H σ (e.toFinset : Set V) := by
      intro e he
      have heE : (e.toFinset : Set V) ∈ E(H) := (hrep.2.2 _).mpr ⟨e, he, rfl⟩
      have h1 := edgeCoverPos_pos hne σ heE
      have hle := edgeCoverPos_le_coverSize hV σ heE
      set p := edgeCoverPos H σ (e.toFinset : Set V) - 1
      have hp_lt : p < seq.length := by omega
      have hpeq : edgeCoverPos H σ (e.toFinset : Set V) = p + 1 := by omega
      rw [hpeq, listEdgePos_eq_iff (hseq_cov e he) hp_lt]
      have hiff := (edgeCoverPos_eq_iff hne σ heE ⟨p, lt_of_lt_of_le (by omega) hcs_ord⟩).mp hpeq
      refine ⟨?_, fun j hj => ?_⟩
      · rw [hseq_get p hp_lt]
        exact List.mem_toFinset.mp hiff.1
      · rw [hseq_get j (lt_trans hj hp_lt)]
        intro hmem
        exact hiff.2 ⟨j, lt_of_lt_of_le (by omega) hcs_ord⟩ hj (List.mem_toFinset.mpr hmem)
    refine ⟨seq, by omega, hseq_cov, ?_⟩
    rw [seqCoverCost_eq_sum_listEdgePos]
    have hsum1 : (edges.map (listEdgePos seq)).sum =
        (edges.map (edgeCoverPos H σ ∘ fun e : List V => (e.toFinset : Set V))).sum := by
      congr 1
      exact List.map_congr_left hpos_eq
    rw [hsum1, ← List.map_map (g := edgeCoverPos H σ) (f := fun e : List V => (e.toFinset : Set V)),
      ← List.sum_toFinset _ hrep.1, hfin_eq, ← sumCoverCost_eq_sum_edgeCoverPos hV hne σ]
    exact hcost_le
  · rintro ⟨seq, hlen, hcov, hcost⟩
    rw [isFeasibleMSSC_iff_exists_setCover_ordering hV hne]
    obtain ⟨hlen', hcov', hcost', hnd', hinc'⟩ := pruneSeq_spec seq edges
    set seq' := pruneSeq seq edges
    have hsc' : seqCovers seq' edges := hcov' hcov
    let S : Set V := (seq'.toFinset : Set V)
    have hS_sub : S ⊆ V(H) := by
      intro v hv
      have hv_mem : v ∈ seq' := List.mem_toFinset.mp hv
      obtain ⟨e, he, hve⟩ := hinc' v hv_mem
      have heE : (e.toFinset : Set V) ∈ E(H) := (hrep.2.2 _).mpr ⟨e, he, rfl⟩
      exact H.mem_vertexSet_of_mem_edgeSet heE (List.mem_toFinset.mpr hve)
    have hS_card : S.ncard = seq'.length := by
      rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd']
    have hS_cov : H.IsVertexCover S := by
      intro s hs
      obtain ⟨e, he, rfl⟩ := (hrep.2.2 s).mp hs
      obtain ⟨v, hv, hve⟩ := hsc' e he
      exact ⟨v, List.mem_toFinset.mpr hve, List.mem_toFinset.mpr hv⟩
    let π : ↥S ≃ Fin S.ncard :=
      { toFun := fun v => ⟨seq'.idxOf v.1, by
          have hv : v.1 ∈ seq' := List.mem_toFinset.mp v.2
          have := List.idxOf_lt_length_of_mem hv
          omega⟩
        invFun := fun i => ⟨seq'[i.1]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩
        left_inv := fun v => Subtype.ext (by
          have hv : v.1 ∈ seq' := List.mem_toFinset.mp v.2
          exact List.getElem_idxOf _)
        right_inv := fun i => Fin.ext (by
          exact List.Nodup.idxOf_getElem hnd' i.1 (by omega)) }
    have hpos_eq : ∀ e ∈ edges, subsetOrderingEdgePos S π (e.toFinset : Set V) =
        listEdgePos seq' e := by
      intro e he
      obtain ⟨v₀, hv₀, hv₀e⟩ := hsc' e he
      have hpos1 : 1 ≤ listEdgePos seq' e := listEdgePos_pos_of_mem ⟨v₀, hv₀, hv₀e⟩
      have hpos_le : listEdgePos seq' e ≤ seq'.length := by
        have hidx : seq'.idxOf v₀ < seq'.length := List.idxOf_lt_length_of_mem hv₀
        have : ∀ (xs : List V), (∃ u ∈ xs, u ∈ e) → listEdgePos xs e ≤ xs.length := by
          intro xs
          induction xs with
          | nil => rintro ⟨_, h, _⟩; simp at h
          | cons a as iha =>
            intro h
            unfold listEdgePos
            by_cases ha : a ∈ e
            · simp [ha]
            · simp only [ha, ↓reduceIte, List.length_cons]
              have h' : ∃ u ∈ as, u ∈ e := by
                rcases h with ⟨u, hu, hue⟩
                rcases List.mem_cons.mp hu with rfl | hu'
                · exact absurd hue ha
                · exact ⟨u, hu', hue⟩
              have := iha h'
              omega
        exact this seq' ⟨v₀, hv₀, hv₀e⟩
      set p := listEdgePos seq' e - 1
      have hp_lt : p < seq'.length := by omega
      have hpeq : listEdgePos seq' e = p + 1 := by omega
      obtain ⟨hp_mem, hp_prev⟩ := (listEdgePos_eq_iff ⟨v₀, hv₀, hv₀e⟩ hp_lt).mp hpeq
      rw [hpeq]
      apply le_antisymm
      · have hle := subsetOrderingEdgePos_le_of_mem (S := S) (π := π)
          (v := ⟨seq'[p], List.mem_toFinset.mpr (List.getElem_mem hp_lt)⟩)
          (List.mem_toFinset.mpr hp_mem)
        have hidx : (π ⟨seq'[p], List.mem_toFinset.mpr (List.getElem_mem hp_lt)⟩).1 = p := by
          change seq'.idxOf seq'[p] = p
          exact List.Nodup.idxOf_getElem hnd' p hp_lt
        omega
      · refine le_subsetOrderingEdgePos_of_forall
          ⟨⟨seq'[p], List.mem_toFinset.mpr (List.getElem_mem hp_lt)⟩,
            List.mem_toFinset.mpr hp_mem⟩ ?_
        intro u hue
        change p + 1 ≤ seq'.idxOf u.1 + 1
        by_contra hlt
        have hidx_lt : seq'.idxOf u.1 < p := by omega
        have hget : seq'[seq'.idxOf u.1]'(lt_trans hidx_lt hp_lt) = u.1 := List.getElem_idxOf _
        have hnot := hp_prev (seq'.idxOf u.1) hidx_lt
        rw [hget] at hnot
        exact hnot (List.mem_toFinset.mp hue)
    refine ⟨S, hS_sub, π, hS_cov, by omega, ?_⟩
    rw [subsetOrderingCost_eq_sum, ← hfin_eq, List.sum_toFinset _ hrep.1, List.map_map]
    have hsum_eq : (edges.map ((subsetOrderingEdgePos S π) ∘
        (fun e : List V => (e.toFinset : Set V)))).sum = (edges.map (listEdgePos seq')).sum := by
      congr 1
      exact List.map_congr_left fun e he => hpos_eq e he
    rw [hsum_eq, ← seqCoverCost_eq_sum_listEdgePos]
    omega

end ListRepresentation

section HeavyFirstVertex

variable {V : Type*} [DecidableEq V]

/-- List degree of vertex `v` in `edges`: number of edges containing `v`. -/
def listDeg (edges : List (List V)) (v : V) : ℕ :=
  (edges.filter (fun e => decide (v ∈ e))).length

private lemma length_eq_listDeg_add_notMem (edges : List (List V)) (v : V) :
    listDeg edges v + (edges.filter (fun e => decide (v ∉ e))).length = edges.length := by
  have h := (List.length_eq_length_filter_add (fun e : List V => decide (v ∈ e)) (l := edges)).symm
  have hnot : edges.filter (fun e => !decide (v ∈ e)) =
      edges.filter (fun e => decide (v ∉ e)) :=
    List.filter_congr fun e _ => by by_cases hv : v ∈ e <;> simp [hv]
  rw [hnot] at h
  exact h

private lemma filter_notMem_comm (edges : List (List V)) (u v : V) :
    (edges.filter (fun e => decide (u ∉ e))).filter (fun e => decide (v ∉ e)) =
    (edges.filter (fun e => decide (v ∉ e))).filter (fun e => decide (u ∉ e)) := by
  rw [List.filter_filter, List.filter_filter]
  congr 1; funext e; exact Bool.and_comm _ _

private lemma seqCoverCost_swap (u v : V) (rest : List V) (edges : List (List V)) :
    seqCoverCost (u :: v :: rest) edges + listDeg edges u =
    seqCoverCost (v :: u :: rest) edges + listDeg edges v := by
  simp only [seqCoverCost]
  rw [filter_notMem_comm]
  have hu := length_eq_listDeg_add_notMem edges u
  have hv := length_eq_listDeg_add_notMem edges v
  omega

private lemma exists_min_cost_seq {edges : List (List V)} {k w : ℕ}
    (h : IsFeasibleMSSCList edges k w) :
    ∃ seq : List V, seq.length ≤ k ∧ seqCovers seq edges ∧ seqCoverCost seq edges ≤ w ∧
      ∀ seq' : List V, seq'.length ≤ k → seqCovers seq' edges →
        seqCoverCost seq edges ≤ seqCoverCost seq' edges := by
  classical
  let P : ℕ → Prop := fun c =>
    ∃ seq : List V, seq.length ≤ k ∧ seqCovers seq edges ∧ seqCoverCost seq edges = c
  have hne : ∃ c, P c := by
    obtain ⟨seq, hlen, hcov, _⟩ := h
    exact ⟨seqCoverCost seq edges, seq, hlen, hcov, rfl⟩
  let cmin := Nat.find hne
  obtain ⟨seq, hlen, hcov, hcost⟩ := Nat.find_spec hne
  obtain ⟨seq₀, hlen₀, hcov₀, hcost₀⟩ := h
  have hle_w : cmin ≤ w := (Nat.find_min' hne ⟨seq₀, hlen₀, hcov₀, rfl⟩).trans hcost₀
  refine ⟨seq, hlen, hcov, by omega, fun seq' hlen' hcov' => ?_⟩
  rw [hcost]
  exact Nat.find_min' hne ⟨seq', hlen', hcov', rfl⟩

/-- **Heavy-first-vertex lemma**: in any minimum-cost covering sequence `v :: rest` of length at
most `k` for a nonempty edge list `edges`, the first vertex `v` covers at least `edges.length / k`
edges, i.e., `edges.length ≤ k * listDeg edges v`. -/
theorem heavy_first_vertex {edges : List (List V)} {v : V} {rest : List V} {k : ℕ}
    (hne : edges ≠ []) (hlen : (v :: rest).length ≤ k)
    (hcov : seqCovers (v :: rest) edges)
    (hopt : ∀ seq' : List V, seq'.length ≤ k → seqCovers seq' edges →
      seqCoverCost (v :: rest) edges ≤ seqCoverCost seq' edges) :
    edges.length ≤ k * listDeg edges v := by
  induction rest generalizing v edges k with
  | nil =>
    have hall : edges.filter (fun e => decide (v ∈ e)) = edges := by
      rw [List.filter_eq_self]
      intro e he
      obtain ⟨u, hu, hue⟩ := hcov e he
      have huv : u = v := by simpa using hu
      subst huv
      exact decide_eq_true hue
    have hdeg : listDeg edges v = edges.length := by rw [listDeg, hall]
    rw [hdeg]
    have hk1 : 1 ≤ k := by simp at hlen; omega
    exact Nat.le_mul_of_pos_left _ (by omega)
  | cons u tl ih =>
    have hswap_cov : seqCovers (u :: v :: tl) edges := by
      intro e he
      obtain ⟨x, hx, hxe⟩ := hcov e he
      rcases List.mem_cons.mp hx with hxv | hx'
      · exact ⟨x, hxv ▸ List.mem_cons_of_mem u (List.mem_cons_self ..), hxe⟩
      · rcases List.mem_cons.mp hx' with hxu | hx''
        · exact ⟨x, hxu ▸ List.mem_cons_self .., hxe⟩
        · exact ⟨x, List.mem_cons_of_mem u (List.mem_cons_of_mem v hx''), hxe⟩
    have hle_swap := hopt (u :: v :: tl) (by simpa using hlen) hswap_cov
    have hsw := seqCoverCost_swap v u tl edges
    have hdeg_le : listDeg edges u ≤ listDeg edges v := by omega
    have hsplit := length_eq_listDeg_add_notMem edges v
    set edges₁ := edges.filter (fun e => decide (v ∉ e))
    have hdeg1_le : listDeg edges₁ u ≤ listDeg edges u := by
      have hsub : (edges₁.filter (fun e => decide (u ∈ e))).Sublist
          (edges.filter (fun e => decide (u ∈ e))) :=
        (List.filter_sublist (l := edges)).filter _
      exact hsub.length_le
    by_cases h1 : edges₁ = []
    · have hlen1 : edges₁.length = 0 := by simp [h1]
      have hk1 : 1 ≤ k := by simp at hlen; omega
      have : listDeg edges v = edges.length := by omega
      rw [this]
      exact Nat.le_mul_of_pos_left _ (by omega)
    · have hcov1 : seqCovers (u :: tl) edges₁ := by
        intro e he
        obtain ⟨he_in, hv_not⟩ := List.mem_filter.mp he
        obtain ⟨x, hx, hxe⟩ := hcov e he_in
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd hxe (of_decide_eq_true hv_not)
        · exact ⟨x, hx', hxe⟩
      have hopt1 : ∀ seq' : List V, seq'.length ≤ k - 1 → seqCovers seq' edges₁ →
          seqCoverCost (u :: tl) edges₁ ≤ seqCoverCost seq' edges₁ := by
        intro seq' hlen' hcov'
        have hv_cov : seqCovers (v :: seq') edges := by
          intro e he
          by_cases hve : v ∈ e
          · exact ⟨v, List.mem_cons_self .., hve⟩
          · obtain ⟨x, hx, hxe⟩ := hcov' e (List.mem_filter.mpr ⟨he, decide_eq_true hve⟩)
            exact ⟨x, List.mem_cons_of_mem v hx, hxe⟩
        have hle := hopt (v :: seq') (by simp at hlen ⊢; omega) hv_cov
        change edges.length + seqCoverCost (u :: tl) edges₁ ≤
          edges.length + seqCoverCost seq' edges₁ at hle
        omega
      have hrec := ih h1 (by simp at hlen ⊢; omega) hcov1 hopt1
      have hbound : edges₁.length ≤ (k - 1) * listDeg edges v :=
        hrec.trans (Nat.mul_le_mul_left _ (hdeg1_le.trans hdeg_le))
      have hk1 : 1 ≤ k := by simp at hlen; omega
      have hmul : listDeg edges v + (k - 1) * listDeg edges v = k * listDeg edges v := by
        calc listDeg edges v + (k - 1) * listDeg edges v
            = (1 + (k - 1)) * listDeg edges v := by ring
          _ = k * listDeg edges v := by rw [show 1 + (k - 1) = k by omega]
      omega

end HeavyFirstVertex

section StreamHelpers

variable {V : Type*} [DecidableEq V]

private lemma count_flatten_eq_listDeg (edges : List (List V)) (hnd : ∀ e ∈ edges, e.Nodup)
    (v : V) : edges.flatten.count v = listDeg edges v := by
  induction edges with
  | nil => simp [listDeg]
  | cons e es ih =>
    have he_nd : e.Nodup := hnd e (List.mem_cons_self ..)
    have hes_nd : ∀ e' ∈ es, e'.Nodup := fun e' he' => hnd e' (List.mem_cons_of_mem e he')
    simp only [List.flatten_cons, List.count_append, ih hes_nd, listDeg, List.filter_cons]
    by_cases hv : v ∈ e
    · have h1 : e.count v = 1 := by
        have := List.Nodup.count (a := v) he_nd
        simpa [hv] using this
      simp [hv, h1]; omega
    · have h0 : e.count v = 0 := List.count_eq_zero.mpr hv
      simp [hv, h0]

omit [DecidableEq V] in
private lemma length_flatten_le {r : ℕ} (edges : List (List V))
    (hlen : ∀ e ∈ edges, e.length ≤ r) : edges.flatten.length ≤ r * edges.length := by
  induction edges with
  | nil => simp
  | cons e es ih =>
    have h1 := hlen e (List.mem_cons_self ..)
    have h2 := ih (fun e' he' => hlen e' (List.mem_cons_of_mem e he'))
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    nlinarith

end StreamHelpers

section RepairedFPTAlgorithm

variable {V : Type*} [DecidableEq V]

/-- Timed flattening of a list of edges into its vertex-incidence stream. -/
def flattenEdgesM : List (List V) → TimeM ℕ (List V)
  | [] => pure []
  | e :: es =>
    TimeM.bind (TimeM.tick.{0, 0} (e.length + 1 : ℕ)) fun _ =>
      TimeM.bind (flattenEdgesM es) fun rest =>
        pure (e ++ rest)

omit [DecidableEq V] in
private lemma flattenEdgesM_ret (edges : List (List V)) :
    (flattenEdgesM edges).ret = edges.flatten := by
  induction edges with
  | nil => simp [flattenEdgesM]
  | cons e es ih =>
    unfold flattenEdgesM
    rw [ret_tbind', ret_tbind', TimeM.ret_pure, ih]
    rfl

omit [DecidableEq V] in
private lemma flattenEdgesM_time_le {r : ℕ} (edges : List (List V))
    (hlen : ∀ e ∈ edges, e.length ≤ r) :
    (flattenEdgesM edges).time ≤ (r + 1) * edges.length := by
  induction edges with
  | nil => simp [flattenEdgesM]
  | cons e es ih =>
    unfold flattenEdgesM
    rw [time_tbind', TimeM.time_tick, time_tbind', TimeM.time_pure, add_zero]
    have h1 := hlen e (List.mem_cons_self ..)
    have h2 := ih (fun e' he' => hlen e' (List.mem_cons_of_mem e he'))
    simp only [List.length_cons]
    nlinarith

/-- Timed edge filtering removing all hyperedges containing vertex `v`. -/
def filterNotMemM (v : V) : List (List V) → TimeM ℕ (List (List V))
  | [] => pure []
  | e :: es =>
    TimeM.bind (TimeM.tick.{0, 0} (1 : ℕ)) fun _ =>
      TimeM.bind (memM v e) fun hit =>
        TimeM.bind (filterNotMemM v es) fun rest =>
          if hit then pure rest else pure (e :: rest)

private lemma filterNotMemM_ret (v : V) (edges : List (List V)) :
    (filterNotMemM v edges).ret = edges.filter (fun e => decide (v ∉ e)) := by
  induction edges with
  | nil => simp [filterNotMemM]
  | cons e es ih =>
    unfold filterNotMemM
    rw [ret_tbind', ret_tbind', memM_ret, ret_tbind', ih]
    simp only [List.filter_cons]
    by_cases hv : v ∈ e
    · simp [hv]
    · simp [hv]

private lemma filterNotMemM_time_le {r : ℕ} (v : V) (edges : List (List V))
    (hlen : ∀ e ∈ edges, e.length ≤ r) :
    (filterNotMemM v edges).time ≤ (r + 1) * edges.length := by
  induction edges with
  | nil => simp [filterNotMemM]
  | cons e es ih =>
    unfold filterNotMemM
    rw [time_tbind', TimeM.time_tick, time_tbind', time_tbind']
    have h1 := (memM_time_le v e).trans (hlen e (List.mem_cons_self ..))
    have h2 := ih (fun e' he' => hlen e' (List.mem_cons_of_mem e he'))
    cases (memM v e).ret <;> simp [List.length_cons] <;> nlinarith

/-- Iterate over candidate first vertices `cands`, branching into `solve` on the uncovered
hyperedges `edges.filter (v ∉ ·)`. -/
def tryCandsM (solve : List (List V) → TimeM ℕ Bool) (edges : List (List V)) :
    List V → TimeM ℕ Bool
  | [] => pure false
  | v :: vs =>
    TimeM.bind (filterNotMemM v edges) fun rem =>
      TimeM.bind (solve rem) fun ok =>
        if ok then pure true else tryCandsM solve edges vs

private lemma tryCandsM_ret (solve : List (List V) → TimeM ℕ Bool)
    (edges : List (List V)) (cands : List V) :
    (tryCandsM solve edges cands).ret = true ↔
      ∃ v ∈ cands, (solve (edges.filter (fun e => decide (v ∉ e)))).ret = true := by
  induction cands with
  | nil => simp [tryCandsM]
  | cons v vs ih =>
    unfold tryCandsM
    rw [ret_tbind', filterNotMemM_ret, ret_tbind']
    cases h : (solve (edges.filter (fun e => decide (v ∉ e)))).ret with
    | true =>
      simp only [↓reduceIte, TimeM.ret_pure, true_iff]
      exact ⟨v, List.mem_cons_self .., h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨u, hu, hok⟩
        exact ⟨u, List.mem_cons_of_mem v hu, hok⟩
      · rintro ⟨u, hu, hok⟩
        rcases List.mem_cons.mp hu with rfl | hu'
        · rw [h] at hok; cases hok
        · exact ⟨u, hu', hok⟩

private lemma tryCandsM_time_le {r B : ℕ} (solve : List (List V) → TimeM ℕ Bool)
    (edges : List (List V)) (cands : List V)
    (hlen : ∀ e ∈ edges, e.length ≤ r)
    (hsolve : ∀ rem : List (List V), rem.length ≤ edges.length →
      (∀ e ∈ rem, e.length ≤ r) → (solve rem).time ≤ B) :
    (tryCandsM solve edges cands).time ≤ cands.length * ((r + 1) * edges.length + B) := by
  induction cands with
  | nil => simp [tryCandsM]
  | cons v vs ih =>
    unfold tryCandsM
    rw [time_tbind', time_tbind', filterNotMemM_ret]
    have hf := filterNotMemM_time_le v edges hlen
    have hrem_len : (edges.filter (fun e => decide (v ∉ e))).length ≤ edges.length :=
      List.length_filter_le ..
    have hrem_el : ∀ e ∈ edges.filter (fun e => decide (v ∉ e)), e.length ≤ r :=
      fun e he => hlen e (List.mem_filter.mp he).1
    have hs := hsolve _ hrem_len hrem_el
    cases (solve (edges.filter (fun e => decide (v ∉ e)))).ret
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      nlinarith
    · simp only [↓reduceIte, TimeM.time_pure, add_zero, List.length_cons]
      nlinarith

/-- **Repaired executable FPT algorithm for MSSC (`msscFPT`)**: given rank bound `r`, vertex
budget `k`, cost bound `w`, and edge list `edges`, decides `IsFeasibleMSSCList edges k w` by
running Misra–Gries with capacity `r * k` and branching on the `≤ r * k` candidate first
vertices. -/
def msscFPT (r : ℕ) : ℕ → ℕ → List (List V) → TimeM ℕ Bool
  | 0, _, edges =>
    TimeM.bind (TimeM.tick.{0, 0} (1 : ℕ)) fun _ => pure edges.isEmpty
  | k + 1, w, edges =>
    TimeM.bind (TimeM.tick.{0, 0} (1 : ℕ)) fun _ =>
      if edges.isEmpty then pure true
      else if w < edges.length then pure false
      else
        TimeM.bind (flattenEdgesM edges) fun stream =>
          TimeM.bind (misraGriesM (r * (k + 1)) stream) fun cands =>
            tryCandsM (msscFPT r k (w - edges.length)) edges cands

/-- Exact soundness and completeness of `msscFPT` for every rank bound `r` and nodup edge list of
rank at most `r`. -/
theorem msscFPT_correct (r : ℕ) :
    ∀ (k w : ℕ) (edges : List (List V)),
      (∀ e ∈ edges, e.Nodup ∧ e.length ≤ r) →
      ((msscFPT r k w edges).ret = true ↔ IsFeasibleMSSCList edges k w) := by
  intro k
  induction k with
  | zero =>
    intro w edges _
    unfold msscFPT
    rw [ret_tbind', TimeM.ret_pure]
    constructor
    · intro hemp
      have hnil : edges = [] := List.isEmpty_iff.mp hemp
      subst hnil
      exact ⟨[], le_rfl, fun _ h => by simp at h, by simp [seqCoverCost]⟩
    · rintro ⟨seq, hlen, hcov, _⟩
      have hseq : seq = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
      subst hseq
      cases edges with
      | nil => simp
      | cons e _ =>
        obtain ⟨_, hv, _⟩ := hcov e (List.mem_cons_self ..)
        simp at hv
  | succ k ih =>
    intro w edges hedges
    unfold msscFPT
    rw [ret_tbind']
    by_cases hemp : edges.isEmpty
    · simp only [hemp, ↓reduceIte, TimeM.ret_pure, true_iff]
      have hnil : edges = [] := List.isEmpty_iff.mp hemp
      subst hnil
      exact ⟨[], Nat.zero_le _, fun _ h => by simp at h, by simp [seqCoverCost]⟩
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      have hne : edges ≠ [] := fun h => hemp (by simp [h])
      by_cases hw : w < edges.length
      · simp only [hw, ↓reduceIte, TimeM.ret_pure, Bool.false_eq_true, false_iff]
        rintro ⟨seq, _, hcov, hcost⟩
        cases seq with
        | nil =>
          cases edges with
          | nil => exact hne rfl
          | cons e _ =>
            obtain ⟨_, hv, _⟩ := hcov e (List.mem_cons_self ..)
            simp at hv
        | cons v rest =>
          simp only [seqCoverCost] at hcost
          omega
      · simp only [hw, ↓reduceIte, ret_tbind', flattenEdgesM_ret, tryCandsM_ret]
        have hedges_filt : ∀ v : V,
            ∀ e ∈ edges.filter (fun e => decide (v ∉ e)), e.Nodup ∧ e.length ≤ r :=
          fun v e he => hedges e (List.mem_filter.mp he).1
        constructor
        · rintro ⟨v, _, hok⟩
          rw [ih (w - edges.length) _ (hedges_filt v)] at hok
          obtain ⟨rest, hlen, hcov, hcost⟩ := hok
          refine ⟨v :: rest, by simp; omega, ?_, ?_⟩
          · intro e he
            by_cases hv : v ∈ e
            · exact ⟨v, List.mem_cons_self .., hv⟩
            · obtain ⟨u, hu, hue⟩ := hcov e (List.mem_filter.mpr ⟨he, decide_eq_true hv⟩)
              exact ⟨u, List.mem_cons_of_mem v hu, hue⟩
          · simp only [seqCoverCost]
            omega
        · intro hfeas
          obtain ⟨seq, hlen, hcov, hcost, hopt⟩ := exists_min_cost_seq hfeas
          cases seq with
          | nil =>
            cases edges with
            | nil => exact absurd rfl hne
            | cons e _ =>
              obtain ⟨_, hv, _⟩ := hcov e (List.mem_cons_self ..)
              simp at hv
          | cons v rest =>
            have hheavy := heavy_first_vertex hne hlen hcov hopt
            have hdeg_pos : 1 ≤ listDeg edges v := by
              have hm_pos : 1 ≤ edges.length := List.length_pos_of_ne_nil hne
              by_contra h0
              have : listDeg edges v = 0 := by omega
              rw [this, mul_zero] at hheavy
              omega
            have hflat_len : edges.flatten.length ≤ r * edges.length :=
              length_flatten_le edges (fun e he => (hedges e he).2)
            have hflat_cnt : edges.flatten.count v = listDeg edges v :=
              count_flatten_eq_listDeg edges (fun e he => (hedges e he).1) v
            have hgt : edges.flatten.length <
                (r * (k + 1) + 1) * edges.flatten.count v := by
              rw [hflat_cnt]
              have h1 : r * edges.length ≤ r * ((k + 1) * listDeg edges v) :=
                Nat.mul_le_mul_left r hheavy
              have h2 : (r * (k + 1) + 1) * listDeg edges v =
                  r * ((k + 1) * listDeg edges v) + listDeg edges v := by ring
              omega
            have hv_cand : v ∈ (misraGriesM (r * (k + 1)) edges.flatten).ret :=
              (misraGriesM_spec (r * (k + 1)) edges.flatten).2.1 v hgt
            refine ⟨v, hv_cand, ?_⟩
            rw [ih (w - edges.length) _ (hedges_filt v)]
            refine ⟨rest, by simp at hlen; omega, ?_, ?_⟩
            · intro e he
              obtain ⟨he_in, hv_not⟩ := List.mem_filter.mp he
              obtain ⟨u, hu, hue⟩ := hcov e he_in
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact absurd hue (of_decide_eq_true hv_not)
              · exact ⟨u, hu', hue⟩
            · simp only [seqCoverCost] at hcost
              omega

/-- Verified FPT running-time bound for `msscFPT`: for every `r ≥ 1`, `k ≥ 0`, `w ≥ 0`, and edge
list `edges` of rank at most `r`,
`(msscFPT r k w edges).time ≤ 10 * r ^ (k + 1) * (k + 1)! * (edges.length + 1)`. -/
theorem msscFPT_time_le {r : ℕ} (hr : 1 ≤ r) :
    ∀ (k w : ℕ) (edges : List (List V)),
      (∀ e ∈ edges, e.length ≤ r) →
      (msscFPT r k w edges).time ≤ 10 * r ^ (k + 1) * (k + 1).factorial * (edges.length + 1) := by
  intro k
  induction k with
  | zero =>
    intro w edges _
    unfold msscFPT
    rw [time_tbind', TimeM.time_tick, TimeM.time_pure, add_zero]
    have : 1 ≤ 10 * r ^ 1 * Nat.factorial 1 * (edges.length + 1) := by
      simp only [pow_one, Nat.factorial_one, mul_one]; nlinarith
    exact this
  | succ k ih =>
    intro w edges hlen
    unfold msscFPT
    rw [time_tbind', TimeM.time_tick]
    by_cases hemp : edges.isEmpty
    · simp only [hemp, ↓reduceIte, TimeM.time_pure, add_zero]
      have : 1 ≤ 10 * r ^ (k + 2) * (k + 2).factorial * (edges.length + 1) := by
        have h1 : 1 ≤ r ^ (k + 2) := Nat.one_le_pow _ _ hr
        have h2 : 1 ≤ (k + 2).factorial := Nat.factorial_pos _
        have h3 : 1 ≤ r ^ (k + 2) * (k + 2).factorial := Nat.mul_pos h1 h2
        nlinarith
      exact this
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      by_cases hw : w < edges.length
      · simp only [hw, ↓reduceIte, TimeM.time_pure, add_zero]
        have : 1 ≤ 10 * r ^ (k + 2) * (k + 2).factorial * (edges.length + 1) := by
          have h1 : 1 ≤ r ^ (k + 2) := Nat.one_le_pow _ _ hr
          have h2 : 1 ≤ (k + 2).factorial := Nat.factorial_pos _
          have h3 : 1 ≤ r ^ (k + 2) * (k + 2).factorial := Nat.mul_pos h1 h2
          nlinarith
        exact this
      · simp only [hw, ↓reduceIte, time_tbind', flattenEdgesM_ret]
        set K := k + 1
        set m := edges.length
        have hK : 1 ≤ K := Nat.succ_pos k
        have hfl : (flattenEdgesM edges).time ≤ (r + 1) * m := flattenEdgesM_time_le edges hlen
        have hmg := misraGriesM_spec (r * K) edges.flatten
        have hflat_len : edges.flatten.length ≤ r * m := length_flatten_le edges hlen
        have hmg_t : (misraGriesM (r * K) edges.flatten).time ≤
            (2 * (r * K) + 1) * (r * m + 1) :=
          hmg.2.2.trans (Nat.mul_le_mul_left _ (by omega))
        have htry := tryCandsM_time_le (r := r)
          (B := 10 * r ^ K * K.factorial * (m + 1))
          (msscFPT r k (w - m)) edges (misraGriesM (r * K) edges.flatten).ret hlen
          (fun rem hrem_le hrem_el =>
            (ih (w - m) rem hrem_el).trans (Nat.mul_le_mul_left _ (by omega)))
        have htry' : (tryCandsM (msscFPT r k (w - m)) edges
            (misraGriesM (r * K) edges.flatten).ret).time ≤
            (r * K) * ((r + 1) * m + 10 * r ^ K * K.factorial * (m + 1)) :=
          htry.trans (Nat.mul_le_mul_right _ hmg.1)
        have hoverhead : 1 + (r + 1) * m + (2 * (r * K) + 1) * (r * m + 1) +
            (r * K) * ((r + 1) * m) ≤ 9 * r ^ 2 * K * (m + 1) := by
          have h1 : r + 1 ≤ 2 * r := by omega
          have h2 : 2 * (r * K) + 1 ≤ 3 * (r * K) := by
            have : 1 ≤ r * K := Nat.mul_pos hr hK; omega
          have h3 : r * m + 1 ≤ r * (m + 1) := by nlinarith
          have h4 : (2 * (r * K) + 1) * (r * m + 1) ≤ 3 * r ^ 2 * K * (m + 1) := by
            calc (2 * (r * K) + 1) * (r * m + 1)
                ≤ (3 * (r * K)) * (r * (m + 1)) := Nat.mul_le_mul h2 h3
              _ = 3 * r ^ 2 * K * (m + 1) := by ring
          have h5 : (r * K) * ((r + 1) * m) ≤ 2 * r ^ 2 * K * (m + 1) := by
            have ha : (r + 1) * m ≤ 2 * r * (m + 1) := by nlinarith
            calc (r * K) * ((r + 1) * m)
                ≤ (r * K) * (2 * r * (m + 1)) := Nat.mul_le_mul_left _ ha
              _ = 2 * r ^ 2 * K * (m + 1) := by ring
          have h6 : 1 + (r + 1) * m ≤ 2 * r * (m + 1) := by nlinarith
          have h7 : 2 * r * (m + 1) ≤ 2 * r ^ 2 * K * (m + 1) := by
            have : 1 ≤ r * K := Nat.mul_pos hr hK
            calc 2 * r * (m + 1) = 1 * (2 * r * (m + 1)) := by ring
              _ ≤ (r * K) * (2 * r * (m + 1)) := Nat.mul_le_mul_right _ this
              _ = 2 * r ^ 2 * K * (m + 1) := by ring
          linarith
        have hpow_le : r ^ 2 ≤ r ^ (K + 1) := Nat.pow_le_pow_right hr (by omega)
        have hfac_le : 9 * K ≤ 10 * K.factorial := by
          rcases k with _ | _ | k''
          · simp [K]
          · simp [K]
          · have hkf : K ≤ K.factorial := Nat.self_le_factorial K
            omega
        have hterm1 : 9 * r ^ 2 * K * (m + 1) ≤ 10 * r ^ (K + 1) * K.factorial * (m + 1) := by
          have ha : 9 * r ^ 2 * K ≤ 10 * r ^ (K + 1) * K.factorial := by
            calc 9 * r ^ 2 * K
                = r ^ 2 * (9 * K) := by ring
              _ ≤ r ^ (K + 1) * (10 * K.factorial) := Nat.mul_le_mul hpow_le hfac_le
              _ = 10 * r ^ (K + 1) * K.factorial := by ring
          exact Nat.mul_le_mul_right (m + 1) ha
        have hterm2 : (r * K) * (10 * r ^ K * K.factorial * (m + 1)) =
            10 * r ^ (K + 1) * (K * K.factorial) * (m + 1) := by
          rw [pow_succ]; ring
        have hsum_eq : 10 * r ^ (K + 1) * K.factorial * (m + 1) +
            10 * r ^ (K + 1) * (K * K.factorial) * (m + 1) =
            10 * r ^ (K + 1) * (K + 1).factorial * (m + 1) := by
          conv_rhs => rw [Nat.factorial_succ]
          ring
        have hdist : (r * K) * ((r + 1) * m + 10 * r ^ K * K.factorial * (m + 1)) =
            (r * K) * ((r + 1) * m) + (r * K) * (10 * r ^ K * K.factorial * (m + 1)) := by ring
        linarith

/-- **Theorem 1.4 (repaired FPT algorithm, `main.tex:169-174`)**: for every finite hypergraph `H`
with nonempty edges of rank at most `r ≥ 1` represented by `edges`, and all parameters `k, w : ℕ`,
the executable algorithm `msscFPT r k w edges` decides `IsFeasibleMSSC H k w` in verified FPT
time `≤ 10 * r ^ (k + 1) * (k + 1)! * (|E(H)| + 1)` (linear in `|E(H)|` and independent of
`|V(H)|`). -/
theorem thm_alg {H : Hypergraph V} (hV : V(H).Finite) (hne : H.HasNonemptyEdges)
    {edges : List (List V)} (hrep : RepresentsHypergraph H edges)
    {r : ℕ} (hr : 1 ≤ r) (hrank : ∀ e ∈ E(H), e.ncard ≤ r) (k w : ℕ) :
    ((msscFPT r k w edges).ret = true ↔ IsFeasibleMSSC H k w) ∧
    (msscFPT r k w edges).time ≤ 10 * r ^ (k + 1) * (k + 1).factorial * (H.size + 1) := by
  have hedges : ∀ e ∈ edges, e.Nodup ∧ e.length ≤ r :=
    fun e he => ⟨hrep.2.1 e he, representsHypergraph_length_le hrep hrank e he⟩
  refine ⟨?_, ?_⟩
  · rw [msscFPT_correct r k w edges hedges, isFeasibleMSSC_iff_list hV hne hrep]
  · rw [← representsHypergraph_length hV hrep]
    exact msscFPT_time_le hr k w edges (fun e he => (hedges e he).2)

private lemma factorial_le_pow_pred {k : ℕ} (hk : 1 ≤ k) :
    k.factorial ≤ k ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hih := ih (Nat.succ_pos m)
      have hpow : (m + 1) ^ m ≤ (m + 2) ^ m := Nat.pow_le_pow_left (by omega) m
      rw [Nat.factorial_succ]
      change (m + 2) * (m + 1).factorial ≤ (m + 2) ^ (m + 1)
      rw [pow_succ']
      exact Nat.mul_le_mul_left (m + 2) (hih.trans hpow)

private lemma factorial_succ_le_two_mul_pow {k : ℕ} (hk : 1 ≤ k) :
    (k + 1).factorial ≤ 2 * k ^ k := by
  have h1 := factorial_le_pow_pred hk
  rw [Nat.factorial_succ]
  have h2 : k + 1 ≤ 2 * k := by omega
  calc (k + 1) * k.factorial
      ≤ (2 * k) * k ^ (k - 1) := Nat.mul_le_mul h2 h1
    _ = 2 * (k * k ^ (k - 1)) := by ring
    _ = 2 * k ^ k := by
        have hkp : k * k ^ (k - 1) = k ^ k := by
          conv_rhs => arg 2; rw [← Nat.sub_add_cancel hk]
          rw [pow_succ']
        rw [hkp]

/-- Comparison with the expression in Theorem 1.4 (`main.tex:172`): whenever `2 ≤ r`, `1 ≤ k`,
and either `k ≤ r` or `H.size ≤ r ^ (k - 1) * k ^ k`, the verified step count of `msscFPT`
satisfies
`(msscFPT r k w edges).time ≤ 40 * (r ^ (r + k) * k ^ r * (H.size + 1) + (r * k) ^ (r * k))`. -/
theorem thm_alg_within_paper_bound {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) {edges : List (List V)} (hrep : RepresentsHypergraph H edges)
    {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hrank : ∀ e ∈ E(H), e.ncard ≤ r) (w : ℕ)
    (hreg : k ≤ r ∨ H.size ≤ r ^ (k - 1) * k ^ k) :
    (msscFPT r k w edges).time ≤
      40 * (r ^ (r + k) * k ^ r * (H.size + 1) + (r * k) ^ (r * k)) := by
  have htime := (thm_alg hV hne hrep (by omega) hrank k w).2
  have hfac : (k + 1).factorial ≤ 2 * k ^ k := factorial_succ_le_two_mul_pow hk
  rcases hreg with hkr | hm
  · have hpow_r : r ^ (k + 1) ≤ r ^ (r + k) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow_k : k ^ k ≤ k ^ r := Nat.pow_le_pow_right hk hkr
    have h1 : 10 * r ^ (k + 1) * (k + 1).factorial * (H.size + 1) ≤
        20 * (r ^ (r + k) * k ^ r * (H.size + 1)) := by
      have ha : r ^ (k + 1) * (k + 1).factorial ≤ r ^ (r + k) * (2 * k ^ r) :=
        Nat.mul_le_mul hpow_r (hfac.trans (Nat.mul_le_mul_left 2 hpow_k))
      calc 10 * r ^ (k + 1) * (k + 1).factorial * (H.size + 1)
          = 10 * (r ^ (k + 1) * (k + 1).factorial) * (H.size + 1) := by ring
        _ ≤ 10 * (r ^ (r + k) * (2 * k ^ r)) * (H.size + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 ha)
        _ = 20 * (r ^ (r + k) * k ^ r * (H.size + 1)) := by ring
    omega
  · have hm1 : H.size + 1 ≤ 2 * (r ^ (k - 1) * k ^ k) := by
      have hpos : 1 ≤ r ^ (k - 1) * k ^ k :=
        Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ hk)
      omega
    have hpow_rk : r ^ (2 * k) * k ^ (2 * k) ≤ (r * k) ^ (r * k) := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_right (Nat.mul_pos (by omega) hk) (Nat.mul_le_mul_right k hr)
    have hmul_r : r ^ (k + 1) * r ^ (k - 1) = r ^ (2 * k) := by
      rw [← pow_add, show k + 1 + (k - 1) = 2 * k by omega]
    have hmul_k : k ^ k * k ^ k = k ^ (2 * k) := by
      rw [← pow_add, show k + k = 2 * k by omega]
    have h1 : 10 * r ^ (k + 1) * (k + 1).factorial * (H.size + 1) ≤ 40 * (r * k) ^ (r * k) := by
      calc 10 * r ^ (k + 1) * (k + 1).factorial * (H.size + 1)
          ≤ 10 * r ^ (k + 1) * (2 * k ^ k) * (2 * (r ^ (k - 1) * k ^ k)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hfac) hm1
        _ = 40 * ((r ^ (k + 1) * r ^ (k - 1)) * (k ^ k * k ^ k)) := by ring
        _ = 40 * (r ^ (2 * k) * k ^ (2 * k)) := by rw [hmul_r, hmul_k]
        _ ≤ 40 * (r * k) ^ (r * k) := Nat.mul_le_mul_left 40 hpow_rk
    omega

/-- Exact linear-time solver for rank-1 hypergraphs (every edge is a singleton): a hypergraph with
`m` distinct singleton edges is feasible for `(k, w)` iff `m ≤ k` and `m * (m + 1) / 2 ≤ w`. -/
def msscRankOneM (k w : ℕ) (edges : List (List V)) : TimeM ℕ Bool :=
  TimeM.bind (TimeM.tick.{0, 0} (edges.length + 1 : ℕ)) fun _ =>
    pure (decide (edges.length ≤ k ∧ edges.length * (edges.length + 1) / 2 ≤ w))

/-- **Rank-1 exact linear-time theorem**: on any finite 1-uniform hypergraph `H` (`∀ e ∈ E(H),
e.ncard = 1`) represented by `edges`, `msscRankOneM k w edges` decides `IsFeasibleMSSC H k w` in
`H.size + 1` steps. -/
theorem thm_alg_rank_one {H : Hypergraph V} (hV : V(H).Finite) (hne : H.HasNonemptyEdges)
    {edges : List (List V)} (hrep : RepresentsHypergraph H edges)
    (hrank1 : ∀ e ∈ E(H), e.ncard = 1) (k w : ℕ) :
    ((msscRankOneM k w edges).ret = true ↔ IsFeasibleMSSC H k w) ∧
    (msscRankOneM k w edges).time = H.size + 1 := by
  have hlen1 : ∀ e ∈ edges, e.length = 1 := by
    intro e he
    have hmem : (e.toFinset : Set V) ∈ E(H) := (hrep.2.2 _).mpr ⟨e, he, rfl⟩
    have h1 := hrank1 _ hmem
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup (hrep.2.1 e he)] at h1
    exact h1
  have hsing_deg : ∀ v : V, listDeg edges v ≤ 1 := by
    intro v
    by_contra hgt
    unfold listDeg at hgt
    have h2 : 2 ≤ (edges.filter (fun e => decide (v ∈ e))).length := by omega
    cases hf : edges.filter (fun e => decide (v ∈ e)) with
    | nil => simp [hf] at h2
    | cons e₁ rest =>
      cases rest with
      | nil => simp [hf] at h2
      | cons e₂ tl =>
        have hsub : (edges.filter (fun e => decide (v ∈ e))).Sublist edges := List.filter_sublist
        have hnd : ((edges.filter (fun e => decide (v ∈ e))).map
            (fun e => (e.toFinset : Set V))).Nodup := hrep.1.sublist (hsub.map _)
        rw [hf] at hnd
        have he1_in : e₁ ∈ edges.filter (fun e => decide (v ∈ e)) := by
          rw [hf]; exact List.mem_cons_self ..
        have he2_in : e₂ ∈ edges.filter (fun e => decide (v ∈ e)) := by
          rw [hf]; exact List.mem_cons_of_mem e₁ (List.mem_cons_self ..)
        have hv1 : v ∈ e₁ := of_decide_eq_true (List.mem_filter.mp he1_in).2
        have hv2 : v ∈ e₂ := of_decide_eq_true (List.mem_filter.mp he2_in).2
        have hl1 : e₁.length = 1 := hlen1 e₁ (List.mem_filter.mp he1_in).1
        have hl2 : e₂.length = 1 := hlen1 e₂ (List.mem_filter.mp he2_in).1
        have heq1 : e₁ = [v] := by
          cases e₁ with
          | nil => simp at hl1
          | cons a as =>
            have has : as = [] :=
              List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl1; omega)
            subst has
            have hav : v = a := by simpa using hv1
            subst hav; rfl
        have heq2 : e₂ = [v] := by
          cases e₂ with
          | nil => simp at hl2
          | cons a as =>
            have has : as = [] :=
              List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl2; omega)
            subst has
            have hav : v = a := by simpa using hv2
            subst hav; rfl
        have hnd1 := List.nodup_cons.mp hnd
        exact hnd1.1 (List.mem_map.mpr ⟨e₂, List.mem_cons_self .., by simp [heq1, heq2]⟩)
  have hcost_ge : ∀ (seq : List V) (es : List (List V)),
      (∀ v, listDeg es v ≤ 1) → seqCovers seq es →
      es.length ≤ seq.length ∧ es.length * (es.length + 1) / 2 ≤ seqCoverCost seq es := by
    intro seq
    induction seq with
    | nil =>
      intro es _ hcov
      cases es with
      | nil => simp [seqCoverCost]
      | cons e _ =>
        obtain ⟨_, hv, _⟩ := hcov e (List.mem_cons_self ..)
        simp at hv
    | cons v rest ih =>
      intro es hdeg hcov
      have hsplit := length_eq_listDeg_add_notMem es v
      set es' := es.filter (fun e => decide (v ∉ e))
      have hdeg' : ∀ u, listDeg es' u ≤ 1 := by
        intro u
        have hsub : (es'.filter (fun e => decide (u ∈ e))).Sublist
            (es.filter (fun e => decide (u ∈ e))) := (List.filter_sublist (l := es)).filter _
        exact hsub.length_le.trans (hdeg u)
      have hcov' : seqCovers rest es' := by
        intro e he
        obtain ⟨he_in, hv_not⟩ := List.mem_filter.mp he
        obtain ⟨u, hu, hue⟩ := hcov e he_in
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact absurd hue (of_decide_eq_true hv_not)
        · exact ⟨u, hu', hue⟩
      obtain ⟨hl', hc'⟩ := ih es' hdeg' hcov'
      have hdv := hdeg v
      have hlen_ge : es.length ≤ es'.length + 1 := by omega
      have htri : es.length * (es.length + 1) / 2 ≤
          es.length + es'.length * (es'.length + 1) / 2 := by
        by_cases h0 : es.length = 0
        · simp [h0]
        · have heq_tri : ∀ n : ℕ, n * (n + 1) / 2 + (n + 1) = (n + 1) * (n + 2) / 2 := by
            intro n
            have heven : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
            obtain ⟨t, ht⟩ := heven
            have h2 : (n + 1) * (n + 2) = 2 * (t + n + 1) := by linarith
            rw [ht, h2]; omega
          have hmono : ∀ a b : ℕ, a ≤ b → a * (a + 1) / 2 ≤ b * (b + 1) / 2 := fun a b hab =>
            Nat.div_le_div_right (Nat.mul_le_mul hab (by omega))
          have h1 := hmono (es.length - 1) es'.length (by omega)
          have h2 := heq_tri (es.length - 1)
          have h3 : es.length - 1 + 1 = es.length := by omega
          have h4 : es.length - 1 + 2 = es.length + 1 := by omega
          rw [h3] at h1
          rw [h3, h4] at h2
          omega
      refine ⟨by simp; omega, ?_⟩
      change es.length * (es.length + 1) / 2 ≤ es.length + seqCoverCost rest es'
      omega
  have hlen_eq := representsHypergraph_length hV hrep
  unfold msscRankOneM
  rw [ret_tbind', TimeM.ret_pure, time_tbind', TimeM.time_tick, TimeM.time_pure, add_zero]
  refine ⟨?_, by rw [hlen_eq]⟩
  rw [isFeasibleMSSC_iff_list hV hne hrep, decide_eq_true_eq]
  constructor
  · rintro ⟨hle_k, hle_w⟩
    have hbuild : ∀ (es : List (List V)),
        (∀ e ∈ es, e.length = 1) →
        (es.map (fun e => (e.toFinset : Set V))).Nodup →
        ∃ seq : List V, seq.length = es.length ∧ seqCovers seq es ∧
          seqCoverCost seq es = es.length * (es.length + 1) / 2 := by
      intro es
      induction es with
      | nil => intro _ _; exact ⟨[], rfl, fun _ h => by simp at h, by simp [seqCoverCost]⟩
      | cons e rest ih =>
        intro hl hnd
        have he1 := hl e (List.mem_cons_self ..)
        cases e with
        | nil => simp at he1
        | cons v tl =>
          have htl : tl = [] :=
            List.length_eq_zero_iff.mp (by simp only [List.length_cons] at he1; omega)
          subst htl
          have hnd_r := (List.nodup_cons.mp hnd).2
          have hv_not_rest : ∀ e' ∈ rest, v ∉ e' := by
            intro e' he' hve'
            have hl' := hl e' (List.mem_cons_of_mem _ he')
            cases e' with
            | nil => simp at hl'
            | cons u us =>
              have hus : us = [] :=
                List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl'; omega)
              subst hus
              have huv : v = u := by simpa using hve'
              subst huv
              exact (List.nodup_cons.mp hnd).1 (List.mem_map.mpr ⟨[v], he', rfl⟩)
          have hfilt : ([v] :: rest).filter (fun e => decide (v ∉ e)) = rest := by
            simp only [List.filter_cons, List.mem_singleton, not_true_eq_false, decide_false,
              Bool.false_eq_true, ↓reduceIte]
            rw [List.filter_eq_self]
            intro e' he'; exact decide_eq_true (hv_not_rest e' he')
          obtain ⟨seq_r, hsr_len, hsr_cov, hsr_cost⟩ :=
            ih (fun e' he' => hl e' (List.mem_cons_of_mem _ he')) hnd_r
          refine ⟨v :: seq_r, by simp [hsr_len], ?_, ?_⟩
          · intro e' he'
            rcases List.mem_cons.mp he' with rfl | he''
            · exact ⟨v, List.mem_cons_self .., List.mem_cons_self ..⟩
            · obtain ⟨u, hu, hue⟩ := hsr_cov e' he''
              exact ⟨u, List.mem_cons_of_mem v hu, hue⟩
          · rw [seqCoverCost, hfilt, hsr_cost, List.length_cons]
            have heven : 2 ∣ rest.length * (rest.length + 1) :=
              Nat.even_mul_succ_self rest.length |>.two_dvd
            obtain ⟨t, ht⟩ := heven
            have h2 : (rest.length + 1) * (rest.length + 1 + 1) = 2 * (t + rest.length + 1) := by
              linarith
            rw [ht, h2]; omega
    obtain ⟨seq, hsl, hsc, hscost⟩ := hbuild edges hlen1 hrep.1
    exact ⟨seq, by omega, hsc, by omega⟩
  · rintro ⟨seq, hlen, hcov, hcost⟩
    obtain ⟨hl, hc⟩ := hcost_ge seq edges hsing_deg hcov
    exact ⟨hl.trans hlen, hc.trans hcost⟩

end RepairedFPTAlgorithm

section NonVacuityWitnesses

private lemma K3_tau_eq_two : tau ((⊤ : SimpleGraph (Fin 3)).toHypergraph) = 2 := by
  let G : SimpleGraph (Fin 3) := ⊤
  have hV : V(G.toHypergraph).Finite := toHypergraph_finite_vertexSet G
  have hne : G.toHypergraph.HasNonemptyEdges := toHypergraph_hasNonemptyEdges G
  have hle : tau G.toHypergraph ≤ 2 := by
    have hcov : G.toHypergraph.IsVertexCover ({(0 : Fin 3), 1} : Set (Fin 3)) := by
      rw [toHypergraph_isVertexCover_iff]
      intro u v huv
      fin_cases u <;> fin_cases v <;> simp_all [G]
    have h1 := tau_le_ncard_of_isVertexCover hV hne hcov (Set.toFinite _)
    have hcard : ({(0 : Fin 3), 1} : Set (Fin 3)).ncard ≤ 2 := by
      calc ({(0 : Fin 3), 1} : Set (Fin 3)).ncard
          ≤ ({(1 : Fin 3)} : Set (Fin 3)).ncard + 1 := Set.ncard_insert_le _ _
        _ = 2 := by rw [Set.ncard_singleton]
    omega
  have hge : 2 ≤ tau G.toHypergraph := by
    obtain ⟨S, -, hSf, hScov, hScard⟩ := exists_min_isVertexCover hV hne
    rw [toHypergraph_isVertexCover_iff] at hScov
    by_contra hlt
    have hcard_le : S.ncard ≤ 1 := by omega
    have hcov_pair : ∀ u v : Fin 3, u ≠ v → u ∈ S ∨ v ∈ S := fun u v huv => hScov huv
    have h01 := hcov_pair 0 1 (by decide)
    have h02 := hcov_pair 0 2 (by decide)
    have h12 := hcov_pair 1 2 (by decide)
    have htwo : ∀ a b : Fin 3, a ≠ b → a ∈ S → b ∈ S → False := by
      intro a b hab ha hb
      have hsub : ({a, b} : Set (Fin 3)) ⊆ S := Set.pair_subset ha hb
      have hle2 := Set.ncard_le_ncard hsub hSf
      rw [Set.ncard_pair hab] at hle2
      omega
    rcases h01 with h0 | h1
    · rcases h12 with h1' | h2'
      · exact htwo 0 1 (by decide) h0 h1'
      · exact htwo 0 2 (by decide) h0 h2'
    · rcases h02 with h0' | h2'
      · exact htwo 0 1 (by decide) h0' h1
      · exact htwo 1 2 (by decide) h1 h2'
  change tau G.toHypergraph = 2
  omega

private lemma K3_size_eq_three : ((⊤ : SimpleGraph (Fin 3)).toHypergraph).size = 3 := by
  let G : SimpleGraph (Fin 3) := ⊤
  rw [toHypergraph_size_eq]
  decide

private lemma K3_represents :
    RepresentsHypergraph (⊤ : SimpleGraph (Fin 3)).toHypergraph [[0, 1], [0, 2], [1, 2]] := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro h
      have hmem : (1 : Fin 3) ∈ (([0, 1] : List (Fin 3)).toFinset : Set (Fin 3)) := by simp
      rw [h] at hmem; simp at hmem
    · intro h
      have hmem : (0 : Fin 3) ∈ (([0, 1] : List (Fin 3)).toFinset : Set (Fin 3)) := by simp
      rw [h] at hmem; simp at hmem
    · intro h
      have hmem : (0 : Fin 3) ∈ (([0, 2] : List (Fin 3)).toFinset : Set (Fin 3)) := by simp
      rw [h] at hmem; simp at hmem
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide
  · intro s
    simp only [SimpleGraph.toHypergraph_edgeSet, Set.mem_ofPred_eq, SimpleGraph.top_adj,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨u, v, huv, rfl⟩
      fin_cases u <;> fin_cases v
      · exact absurd rfl huv
      · exact ⟨[0, 1], Or.inl rfl, by ext x; simp⟩
      · exact ⟨[0, 2], Or.inr (Or.inl rfl), by ext x; simp⟩
      · exact ⟨[0, 1], Or.inl rfl, by ext x; simp; tauto⟩
      · exact absurd rfl huv
      · exact ⟨[1, 2], Or.inr (Or.inr rfl), by ext x; simp⟩
      · exact ⟨[0, 2], Or.inr (Or.inl rfl), by ext x; simp; tauto⟩
      · exact ⟨[1, 2], Or.inr (Or.inr rfl), by ext x; simp; tauto⟩
      · exact absurd rfl huv
    · rintro ⟨e, rfl | rfl | rfl, rfl⟩
      · exact ⟨0, 1, by decide, by ext x; simp⟩
      · exact ⟨0, 2, by decide, by ext x; simp⟩
      · exact ⟨1, 2, by decide, by ext x; simp⟩

/-- Joint non-vacuity witness for **Theorem 1.1** (`thm_mssc_rank_hypergraph_le`,
`thm_mssc_rank_hypergraph_lt`, `thm_mssc_rank_graph`) on the complete graph `K_3` (`3` vertices,
`3` edges, `τ(K_3) = 2`). -/
theorem witness_thm_mssc_rank_K3 :
    let G : SimpleGraph (Fin 3) := ⊤
    V(G.toHypergraph).Finite ∧
    G.toHypergraph.HasNonemptyEdges ∧
    2 ≤ tau G.toHypergraph ∧
    3 ≤ G.toHypergraph.size ∧
    (tauPlus G.toHypergraph : ℝ) <
      (tau G.toHypergraph : ℝ) * Real.logb 2 (G.toHypergraph.size : ℝ) ∧
    (tauPlus G.toHypergraph : ℝ) ≤
      2 * (tau G.toHypergraph : ℝ) * Real.logb 2 (tau G.toHypergraph : ℝ) := by
  let G : SimpleGraph (Fin 3) := ⊤
  have hV : V(G.toHypergraph).Finite := toHypergraph_finite_vertexSet G
  have hne : G.toHypergraph.HasNonemptyEdges := toHypergraph_hasNonemptyEdges G
  have hτ : 2 ≤ tau G.toHypergraph := by rw [K3_tau_eq_two]
  have hsz : 3 ≤ G.toHypergraph.size := by rw [K3_size_eq_three]
  exact ⟨hV, hne, hτ, hsz,
    thm_mssc_rank_hypergraph_lt hV hne hτ hsz,
    thm_mssc_rank_graph G hτ⟩

/-- Joint non-vacuity witness for **Theorem 1.2** (`thm_main_1`) at `n = 4`. -/
theorem witness_thm_main_1 :
    ∃ (H : Hypergraph (Fin 4 ⊕ Fin 3)),
      V(H).Finite ∧ H.HasNonemptyEdges ∧ H.order = 7 ∧ tau H = 3 ∧ tauPlus H = 4 :=
  thm_main_1 (n := 4) (by omega)

/-- Joint non-vacuity witness for **Theorem 1.3** (`thm_msvc`) on the bipartite graph
`BGraph 7 7`. -/
theorem witness_thm_msvc :
    (BGraph 7 7).IsBipartite ∧
    tau (BGraph 7 7).toHypergraph = 2 * 7 ^ 7 ∧
    (1 / 40 : ℝ) * ((tau (BGraph 7 7).toHypergraph : ℝ) *
      Real.log (tau (BGraph 7 7).toHypergraph : ℝ) /
      Real.log (Real.log (tau (BGraph 7 7).toHypergraph : ℝ))) ≤
      (tauPlus (BGraph 7 7).toHypergraph : ℝ) := by
  exact ⟨BGraph_isBipartite 7 7, BGraph_tau 7 7,
    BGraph_tauPlus_ge_const_tau_log_div_log_log le_rfl⟩

/-- Joint non-vacuity witness for **Theorem 1.4** (`thm_alg`, `msscFPT`) on the complete graph
`K_3` (`Fin 3`, `r = 2`, `k = 2`, `w = 4`, verified YES-instance since `⟨0, 1⟩` covers 2 edges at
position 1 and 1 edge at position 2 for cost `2 * 1 + 1 * 2 = 4`). -/
theorem witness_thm_alg_K3 :
    let G : SimpleGraph (Fin 3) := ⊤
    let edges : List (List (Fin 3)) := [[0, 1], [0, 2], [1, 2]]
    V(G.toHypergraph).Finite ∧
    G.toHypergraph.HasNonemptyEdges ∧
    RepresentsHypergraph G.toHypergraph edges ∧
    (∀ e ∈ E(G.toHypergraph), e.ncard ≤ 2) ∧
    IsFeasibleMSSC G.toHypergraph 2 4 ∧
    (msscFPT 2 2 4 edges).ret = true ∧
    (msscFPT 2 2 4 edges).time ≤ 10 * 2 ^ 3 * Nat.factorial 3 * (G.toHypergraph.size + 1) := by
  let G : SimpleGraph (Fin 3) := ⊤
  let edges : List (List (Fin 3)) := [[0, 1], [0, 2], [1, 2]]
  have hV : V(G.toHypergraph).Finite := toHypergraph_finite_vertexSet G
  have hne : G.toHypergraph.HasNonemptyEdges := toHypergraph_hasNonemptyEdges G
  have hrep : RepresentsHypergraph G.toHypergraph edges := K3_represents
  have hrank : ∀ e ∈ E(G.toHypergraph), e.ncard ≤ 2 := by
    rintro e ⟨u, v, _, rfl⟩
    calc ({u, v} : Set (Fin 3)).ncard ≤ ({v} : Set (Fin 3)).ncard + 1 := Set.ncard_insert_le u {v}
      _ = 2 := by rw [Set.ncard_singleton]
  have hfeas_list : IsFeasibleMSSCList edges 2 4 :=
    ⟨[0, 1], by decide, by
      intro e he
      simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩,
      by decide⟩
  have hfeas : IsFeasibleMSSC G.toHypergraph 2 4 :=
    (isFeasibleMSSC_iff_list hV hne hrep 2 4).mpr hfeas_list
  have halg := thm_alg hV hne hrep (r := 2) (by omega) hrank 2 4
  exact ⟨hV, hne, hrep, hrank, hfeas, halg.1.mpr hfeas, halg.2⟩

end NonVacuityWitnesses

end Papers.arxiv_2605_21920
