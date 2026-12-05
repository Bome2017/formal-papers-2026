module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Arun Jambulapati,
   Thatchaphol Saranurak, "Expander Decomposition with Almost Optimal Overhead",
   arXiv:2602.15015, https://arxiv.org/abs/2602.15015. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15015.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Neighborhood Cover (Ball-Growing Clustering)

This module proves **Lemma 3.2** (`\label{lemma:clustering}`, Lemma 6 of
Bansal–Jambulapati–Saranurak 2024) from Nikhil Bansal, Arun Jambulapati, and Thatchaphol Saranurak,
*Expander Decomposition with Almost Optimal Overhead* (`arXiv:2602.15015`) unconditionally under
standard Lean axioms via deterministic Garg–Vazirani–Yannakakis ball-growing.

Given a finite graph `G = (V, E)` with nonnegative edge lengths `ℓ`, a terminal set
`T = {v₁, ..., v_k} ⊆ V`, and a radius parameter `R > 0`, the deterministic procedure carves out
pairwise disjoint clusters `S₁, ..., S_k` sequentially from the remaining uncovered vertices by
minimizing the induced boundary-to-volume ratio over the at most `|V| + 1` candidate radii in
`[R, 2R)`. It guarantees:

1. **Cut size**: `∑_{i} |δ_G(S_i)| ≤ 4 * log₂(2 |T|) * (∑_e ℓ_e) / R` (and
   `≤ 8 * log₂(|T|) * (∑_e ℓ_e) / R` whenever `|T| ≥ 2`).
2. **Covering**: `⋃_i S_i ⊇ ⋃_{v ∈ T} B(v, R)`.
3. **Diameter**: `S_i ⊆ B(v_i, 2R)` for each terminal `v_i ∈ T`.
4. **Disjointness**: `S_i` and `S_j` are disjoint for `i ≠ j`.

## Main results

- `Papers.arxiv_2602_15015.exists_ball_radius_cut_bound`: single-step deterministic ball-growing
  guarantee over candidate radii `{R} ∪ {dist_ℓ(v, u) | u ∈ U, R < dist_ℓ(v, u) < 2R}`.
- `Papers.arxiv_2602_15015.sparse_neighborhood_cover_list`: list-indexed sparse neighborhood
  cover with exact constants.
- `Papers.arxiv_2602_15015.sparse_neighborhood_cover`: **Lemma 3.2**
  indexed by a terminal finset `T`.
-/

public section

namespace Papers.arxiv_2602_15015

open Finset

section RemBallBasic

variable {V : Type*}

/-- Vertices in `U` within weighted distance `r` of `v`: `U ∩ B_ℓ(v, r)`. -/
noncomputable def remBall (G : SimpleGraph V) (ℓ : EdgeLength G) (U : Finset V) (v : V) (r : ℝ) :
    Finset V := by
  classical
  exact U.filter fun u => weightedDist G ℓ v u ≤ ENNReal.ofReal r

theorem mem_remBall_iff {G : SimpleGraph V} {ℓ : EdgeLength G} {U : Finset V} {v u : V} {r : ℝ} :
    u ∈ remBall G ℓ U v r ↔ u ∈ U ∧ weightedDist G ℓ v u ≤ ENNReal.ofReal r := by
  classical
  simp [remBall]

theorem remBall_subset_left (G : SimpleGraph V) (ℓ : EdgeLength G) (U : Finset V) (v : V)
    (r : ℝ) : remBall G ℓ U v r ⊆ U := by
  intro u hu
  exact (mem_remBall_iff.mp hu).1

theorem remBall_subset_ball [Fintype V] (G : SimpleGraph V) (ℓ : EdgeLength G) (U : Finset V)
    (v : V) (r : ℝ) : remBall G ℓ U v r ⊆ ball G ℓ v r := by
  intro u hu
  rw [mem_ball_iff]
  exact (mem_remBall_iff.mp hu).2

theorem remBall_mono (G : SimpleGraph V) (ℓ : EdgeLength G) (U : Finset V) (v : V)
    {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : remBall G ℓ U v r₁ ⊆ remBall G ℓ U v r₂ := by
  intro u hu
  rw [mem_remBall_iff] at hu ⊢
  exact ⟨hu.1, hu.2.trans (ENNReal.ofReal_le_ofReal h)⟩

end RemBallBasic

section Clustering

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of edges in `G[U]` crossing between `S` and `U \ S`. -/
def remCutSize (G : SimpleGraph V) [DecidableRel G.Adj] (U S : Finset V) : ℕ :=
  #(G.interedges S (U \ S))

/-- Edges of `G` with both endpoints in `U`. -/
def edgesIn (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∀ w ∈ e, w ∈ U

/-- Edges of `G[U]` with at least one endpoint in `S`. -/
def touchedEdges (G : SimpleGraph V) [DecidableRel G.Adj] (U S : Finset V) : Finset (Sym2 V) :=
  (edgesIn G U).filter fun e => ∃ w ∈ e, w ∈ S

/-- Total length of edges in `G[U]` having at least one endpoint in `S`. -/
def touchWeight (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : EdgeLength G)
    (U S : Finset V) : ℝ :=
  ∑ e ∈ touchedEdges G U S, ℓ.len e

/-- Candidate ball-growing radii in `[R, 2R)`: `R` together with all finite distances
`dist_ℓ(v, u) ∈ (R, 2R)` for `u ∈ U`. -/
noncomputable def candidateRadii (G : SimpleGraph V) (ℓ : EdgeLength G)
    (U : Finset V) (v : V) (R : ℝ) : Finset ℝ := by
  classical
  exact insert R ((U.filter fun u =>
    G.Reachable v u ∧ R < weightedDistReal G ℓ v u ∧ weightedDistReal G ℓ v u < 2 * R).image
    (weightedDistReal G ℓ v))

/-- Sequential sum of induced cut sizes `∑_i |δ_{G[U_{i-1}]}(S_i)|` as clusters are carved out. -/
def remCutSum (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    List (Finset V) → ℕ
  | [] => 0
  | S :: rest => remCutSize G U S + remCutSum G (U \ S) rest

omit [Fintype V] in
theorem remCutSize_eq_card_interedges (G : SimpleGraph V) [DecidableRel G.Adj] (U S : Finset V) :
    remCutSize G U S = #(G.interedges S (U \ S)) := by
  unfold remCutSize; rfl

theorem mem_edgesIn_iff {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {e : Sym2 V} :
    e ∈ edgesIn G U ↔ e ∈ G.edgeFinset ∧ ∀ w ∈ e, w ∈ U := by
  simp [edgesIn]

theorem mem_touchedEdges_iff {G : SimpleGraph V} [DecidableRel G.Adj] {U S : Finset V}
    {e : Sym2 V} :
    e ∈ touchedEdges G U S ↔ e ∈ edgesIn G U ∧ ∃ w ∈ e, w ∈ S := by
  simp [touchedEdges]

theorem touchWeight_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : EdgeLength G)
    (U S : Finset V) :
    touchWeight G ℓ U S = ∑ e ∈ touchedEdges G U S, ℓ.len e := by
  unfold touchWeight; rfl

theorem mem_candidateRadii_iff {G : SimpleGraph V} {ℓ : EdgeLength G} {U : Finset V} {v : V}
    {R r : ℝ} :
    r ∈ candidateRadii G ℓ U v R ↔
      r = R ∨ ∃ u ∈ U, G.Reachable v u ∧ R < weightedDistReal G ℓ v u ∧
        weightedDistReal G ℓ v u < 2 * R ∧ weightedDistReal G ℓ v u = r := by
  classical
  simp only [candidateRadii, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, and_assoc]

omit [Fintype V] in
theorem remCutSum_nil (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    remCutSum G U [] = 0 := by rfl

omit [Fintype V] in
theorem remCutSum_cons (G : SimpleGraph V) [DecidableRel G.Adj] (U S : Finset V)
    (rest : List (Finset V)) :
    remCutSum G U (S :: rest) = remCutSize G U S + remCutSum G (U \ S) rest := by rfl

/-- Sequential zero-edge-length carving of radius-`R` balls. -/
private noncomputable def carveZero (G : SimpleGraph V) (ℓ : EdgeLength G) (R : ℝ)
    (U : Finset V) : List V → List (Finset V)
  | [] => []
  | v :: vs =>
    let S := remBall G ℓ U v R
    S :: carveZero G ℓ R (U \ S) vs

theorem touchWeight_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : EdgeLength G)
    (U S : Finset V) : 0 ≤ touchWeight G ℓ U S := by
  unfold touchWeight
  exact Finset.sum_nonneg fun e _ => ℓ.nonneg e

theorem touchWeight_add_rem_le (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : EdgeLength G)
    (U S : Finset V) :
    touchWeight G ℓ U S + ∑ e ∈ edgesIn G (U \ S), ℓ.len e ≤ ∑ e ∈ edgesIn G U, ℓ.len e := by
  unfold touchWeight
  have hdisj : Disjoint (touchedEdges G U S) (edgesIn G (U \ S)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [touchedEdges, edgesIn, Finset.mem_filter, Finset.mem_sdiff] at he1 he2
    rcases he1.2 with ⟨w, hwe, hwS⟩
    exact (he2.2 w hwe).2 hwS
  have hsub : touchedEdges G U S ∪ edgesIn G (U \ S) ⊆ edgesIn G U := by
    intro e he
    simp only [Finset.mem_union, touchedEdges, edgesIn, Finset.mem_filter, Finset.mem_sdiff] at he ⊢
    rcases he with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exact ⟨h1, fun w hw => (h2 w hw).1⟩
  rw [← Finset.sum_union hdisj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => ℓ.nonneg e

theorem sum_edgesIn_univ (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : EdgeLength G) :
    ∑ e ∈ edgesIn G Finset.univ, ℓ.len e = ℓ.totalLength := by
  rw [ℓ.totalLength_eq_sum]
  congr 1
  ext e
  simp [edgesIn]

/-- Symmetric endpoints' minimum distance from `v` for an edge `e : Sym2 V`. -/
private noncomputable def edgeMinDist (G : SimpleGraph V) (ℓ : EdgeLength G) (v : V) :
    Sym2 V → ENNReal :=
  Sym2.lift ⟨fun a b => min (weightedDist G ℓ v a) (weightedDist G ℓ v b),
    fun _ _ => min_comm _ _⟩

/-- Symmetric endpoints' maximum distance from `v` for an edge `e : Sym2 V`. -/
private noncomputable def edgeMaxDist (G : SimpleGraph V) (ℓ : EdgeLength G) (v : V) :
    Sym2 V → ENNReal :=
  Sym2.lift ⟨fun a b => max (weightedDist G ℓ v a) (weightedDist G ℓ v b),
    fun _ _ => max_comm _ _⟩

omit [DecidableEq V] in
private lemma edgeMaxDist_le_edgeMinDist_add {G : SimpleGraph V} [DecidableRel G.Adj]
    (ℓ : EdgeLength G) (v : V) {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    edgeMaxDist G ℓ v e ≤ edgeMinDist G ℓ v e + ENNReal.ofReal (ℓ.len e) := by
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : G.Adj a b := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
    simp only [edgeMaxDist, edgeMinDist, Sym2.lift_mk]
    have h1 : weightedDist G ℓ v a ≤ weightedDist G ℓ v b + ENNReal.ofReal (ℓ.len s(a, b)) :=
      (weightedDist_triangle G ℓ v b a).trans
        (add_le_add le_rfl (by rw [Sym2.eq_swap]; exact weightedDist_le_adj ℓ hadj.symm))
    have h2 : weightedDist G ℓ v b ≤ weightedDist G ℓ v a + ENNReal.ofReal (ℓ.len s(a, b)) :=
      (weightedDist_triangle G ℓ v a b).trans
        (add_le_add le_rfl (weightedDist_le_adj ℓ hadj))
    rcases le_total (weightedDist G ℓ v a) (weightedDist G ℓ v b) with h | h
    · rw [max_eq_right h, min_eq_left h]; exact h2
    · rw [max_eq_left h, min_eq_right h]; exact h1

private lemma card_crossing_edgesIn_eq_remCutSize (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : EdgeLength G) (U : Finset V) (v : V) (r : ℝ) :
    #((edgesIn G U).filter fun e =>
        edgeMinDist G ℓ v e ≤ ENNReal.ofReal r ∧ ¬(edgeMaxDist G ℓ v e ≤ ENNReal.ofReal r)) =
      remCutSize G U (remBall G ℓ U v r) := by
  classical
  unfold remCutSize
  symm
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [SimpleGraph.mem_interedges_iff, Finset.mem_sdiff, mem_remBall_iff] at hp
    rcases hp with ⟨⟨hp1U, hp1d⟩, ⟨hp2U, hp2not⟩, hadj⟩
    have hp2gt : ¬(weightedDist G ℓ v p.2 ≤ ENNReal.ofReal r) := fun h => hp2not ⟨hp2U, h⟩
    rw [Finset.mem_filter, edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    simp only [edgeMinDist, edgeMaxDist, Sym2.lift_mk]
    refine ⟨⟨hadj, ?_⟩, ?_, ?_⟩
    · intro w hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hp1U
      · exact hp2U
    · exact le_trans (min_le_left _ _) hp1d
    · intro hmax
      exact hp2gt (le_trans (le_max_right _ _) hmax)
  · intro p hp q hq heq
    simp only [SimpleGraph.mem_interedges_iff, Finset.mem_sdiff] at hp hq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hp.1) hq.2.1.2
  · intro e he
    simp only [Finset.mem_filter, edgesIn, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      rcases he with ⟨⟨hadj, hU⟩, hmin, hmax⟩
      simp only [edgeMinDist, edgeMaxDist, Sym2.lift_mk] at hmin hmax
      have haU : a ∈ U := hU a (Sym2.mem_mk_left a b)
      have hbU : b ∈ U := hU b (Sym2.mem_mk_right a b)
      by_cases ha : weightedDist G ℓ v a ≤ ENNReal.ofReal r
      · have hb : ¬(weightedDist G ℓ v b ≤ ENNReal.ofReal r) := fun hb => hmax (max_le ha hb)
        refine ⟨(a, b), ?_, rfl⟩
        simp only [SimpleGraph.mem_interedges_iff, Finset.mem_sdiff, mem_remBall_iff]
        exact ⟨⟨haU, ha⟩, ⟨hbU, fun h => hb h.2⟩, hadj⟩
      · have hb : weightedDist G ℓ v b ≤ ENNReal.ofReal r := by
          rcases min_le_iff.mp hmin with h | h
          · exact absurd h ha
          · exact h
        refine ⟨(b, a), ?_, Sym2.eq_swap⟩
        simp only [SimpleGraph.mem_interedges_iff, Finset.mem_sdiff, mem_remBall_iff]
        exact ⟨⟨hbU, hb⟩, ⟨haU, fun h => ha h.2⟩, hadj.symm⟩

/-- Elementary log bound `(b - a) / b ≤ log b - log a` for `0 < a ≤ b`. -/
private lemma sub_div_le_log_sub {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ≤ Real.log b - Real.log a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h1
  have h2 : (b - a) / b = 1 - a / b := by field_simp [hb.ne']
  linarith

/-- **Single-step deterministic ball-growing theorem**: for any remaining set `U`, terminal `v`,
radius `R > 0`, and seed volume `σ > 0`, there exists a candidate radius
`r ∈ candidateRadii G ℓ U v R` (so `r ∈ [R, 2R)`) whose ball `S = remBall G ℓ U v r` satisfies
`|δ_{G[U]}(S)| ≤ (ln((σ + ∑_{e ∈ E(G[U])} ℓ_e) / σ) / R) * (σ + touchWeight G ℓ U S)`. -/
theorem exists_ball_radius_cut_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : EdgeLength G) (U : Finset V) (v : V) {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) :
    ∃ r ∈ candidateRadii G ℓ U v R,
      R ≤ r ∧ r < 2 * R ∧
      (remCutSize G U (remBall G ℓ U v r) : ℝ) ≤
        (Real.log ((σ + ∑ e ∈ edgesIn G U, ℓ.len e) / σ) / R) *
          (σ + touchWeight G ℓ U (remBall G ℓ U v r)) := by
  classical
  -- Sorted breakpoints `R = t₀ < t₁ < ... < t_s = 2R`.
  let tsSet : Finset ℝ := insert (2 * R) (candidateRadii G ℓ U v R)
  let ts : List ℝ := tsSet.sort (· ≤ ·)
  have hmem_ts : ∀ x, x ∈ ts ↔ x ∈ tsSet := fun x => Finset.mem_sort (· ≤ ·)
  have hts_sorted : ts.Pairwise (· < ·) := by
    have hp := Finset.pairwise_sort tsSet (· ≤ ·)
    have hnd : ts.Pairwise (· ≠ ·) := tsSet.sort_nodup (· ≤ ·)
    rw [List.pairwise_iff_getElem] at hp hnd ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hp i j hi hj hij) (hnd i j hi hj hij)
  have hR_mem : R ∈ ts := (hmem_ts R).mpr (Finset.mem_insert_of_mem (by simp [candidateRadii]))
  have h2R_mem : 2 * R ∈ ts := (hmem_ts (2 * R)).mpr (Finset.mem_insert_self _ _)
  have hbounds : ∀ x ∈ ts, R ≤ x ∧ x ≤ 2 * R := by
    intro x hx
    rw [hmem_ts] at hx
    simp only [tsSet, candidateRadii, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hx
    rcases hx with rfl | rfl | ⟨u, ⟨_, _, hlt1, hlt2⟩, rfl⟩
    · exact ⟨by linarith, le_rfl⟩
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨hlt1.le, hlt2.le⟩
  have hts_len : 2 ≤ ts.length := by
    have hcard : 2 ≤ tsSet.card := by
      have hsub : ({R, 2 * R} : Finset ℝ) ⊆ tsSet := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx
        · rw [hx]; exact (hmem_ts R).mp hR_mem
        · rw [hx]; exact (hmem_ts (2 * R)).mp h2R_mem
      calc 2 = ({R, 2 * R} : Finset ℝ).card := (Finset.card_pair (by linarith)).symm
        _ ≤ tsSet.card := Finset.card_le_card hsub
    simpa [ts] using hcard
  have hts_head : ts[0]'(by omega) = R := by
    have hmem0 : ts[0]'(by omega) ∈ ts := List.getElem_mem _
    have hge : R ≤ ts[0]'(by omega) := (hbounds _ hmem0).1
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hR_mem
    have hle : ts[0]'(by omega) ≤ ts[j]'hj := by
      by_cases hj0 : j = 0
      · subst hj0; exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hts_sorted 0 j (by omega) hj (by omega)).le
    linarith
  have hts_last : ts[ts.length - 1]'(by omega) = 2 * R := by
    have hmemL : ts[ts.length - 1]'(by omega) ∈ ts := List.getElem_mem _
    have hle : ts[ts.length - 1]'(by omega) ≤ 2 * R := (hbounds _ hmemL).2
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp h2R_mem
    have hge : ts[j]'hj ≤ ts[ts.length - 1]'(by omega) := by
      by_cases hjL : j = ts.length - 1
      · subst hjL; exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hts_sorted j (ts.length - 1) hj (by omega)
          (by omega)).le
    linarith
  -- Consecutive breakpoints contain no vertex distances of `U` strictly between them.
  have hno_between : ∀ (m : ℕ) (hm : m + 1 < ts.length) (u : V), u ∈ U →
      ENNReal.ofReal (ts[m]'(by omega)) < weightedDist G ℓ v u →
      ENNReal.ofReal (ts[m + 1]'hm) ≤ weightedDist G ℓ v u := by
    intro m hm u hu hgt
    by_contra hlt
    push Not at hlt
    have hne_top : weightedDist G ℓ v u ≠ ⊤ :=
      ne_top_of_lt (lt_of_lt_of_le hlt le_top |>.trans_eq rfl |> fun _ =>
        lt_of_lt_of_le hlt (le_of_lt ENNReal.ofReal_lt_top))
    have hreach : G.Reachable v u := (weightedDist_ne_top_iff_reachable G ℓ v u).mp hne_top
    have hm_nonneg : 0 ≤ ts[m]'(by omega) := le_trans hR.le (hbounds _ (List.getElem_mem _)).1
    have hm1_nonneg : 0 ≤ ts[m + 1]'hm := le_trans hR.le (hbounds _ (List.getElem_mem _)).1
    have hd_gt : ts[m]'(by omega) < weightedDistReal G ℓ v u := by
      rw [weightedDistReal_eq_toReal]
      have h := ENNReal.toReal_strict_mono hne_top hgt
      rwa [ENNReal.toReal_ofReal hm_nonneg] at h
    have hd_lt : weightedDistReal G ℓ v u < ts[m + 1]'hm := by
      rw [weightedDistReal_eq_toReal]
      have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
      rwa [ENNReal.toReal_ofReal hm1_nonneg] at h
    have hR_lt : R < weightedDistReal G ℓ v u :=
      lt_of_le_of_lt (hbounds _ (List.getElem_mem _)).1 hd_gt
    have h2R_gt : weightedDistReal G ℓ v u < 2 * R :=
      lt_of_lt_of_le hd_lt (hbounds _ (List.getElem_mem _)).2
    have hmem_d : weightedDistReal G ℓ v u ∈ ts := by
      rw [hmem_ts]
      simp only [tsSet, candidateRadii, Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
      exact Or.inr (Or.inr ⟨u, ⟨hu, hreach, hR_lt, h2R_gt⟩, rfl⟩)
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem_d
    by_cases hjm : j ≤ m
    · have hle : ts[j]'hj ≤ ts[m]'(by omega) := by
        rcases eq_or_lt_of_le hjm with rfl | hlt'
        · exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hts_sorted j m hj (by omega) hlt').le
      linarith
    · have hge : ts[m + 1]'hm ≤ ts[j]'hj := by
        rcases eq_or_lt_of_le (show m + 1 ≤ j by omega) with rfl | hlt'
        · exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hts_sorted (m + 1) j hm hj hlt').le
      linarith
  -- Define continuous piecewise-linear volume `vol r` and left-limit `volLeft r₁ r₂`.
  let edgeTerm : ℝ → Sym2 V → ℝ := fun r e =>
    if edgeMaxDist G ℓ v e ≤ ENNReal.ofReal r then ℓ.len e
    else if edgeMinDist G ℓ v e ≤ ENNReal.ofReal r then r - (edgeMinDist G ℓ v e).toReal
    else 0
  let edgeTermLeft : ℝ → ℝ → Sym2 V → ℝ := fun r₁ r₂ e =>
    if edgeMaxDist G ℓ v e ≤ ENNReal.ofReal r₁ then ℓ.len e
    else if edgeMinDist G ℓ v e ≤ ENNReal.ofReal r₁ then r₂ - (edgeMinDist G ℓ v e).toReal
    else 0
  let vol : ℝ → ℝ := fun r => σ + ∑ e ∈ edgesIn G U, edgeTerm r e
  let volLeft : ℝ → ℝ → ℝ := fun r₁ r₂ => σ + ∑ e ∈ edgesIn G U, edgeTermLeft r₁ r₂ e
  have hedgeTerm_nonneg : ∀ r ≥ 0, ∀ e, 0 ≤ edgeTerm r e := by
    intro r hr e
    dsimp only [edgeTerm]
    split_ifs with h1 h2
    · exact ℓ.nonneg e
    · have hle : (edgeMinDist G ℓ v e).toReal ≤ r := by
        calc (edgeMinDist G ℓ v e).toReal
            ≤ (ENNReal.ofReal r).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
          _ = r := ENNReal.toReal_ofReal hr
      linarith
    · exact le_rfl
  have hedgeTerm_le_len : ∀ r ≥ 0, ∀ e ∈ edgesIn G U, edgeTerm r e ≤ ℓ.len e := by
    intro r hr e he
    have heG : e ∈ G.edgeFinset := (Finset.mem_filter.mp he).1
    dsimp only [edgeTerm]
    split_ifs with h1 h2
    · exact le_rfl
    · have hmin_ne : edgeMinDist G ℓ v e ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
      have hmax_le := edgeMaxDist_le_edgeMinDist_add ℓ v heG
      have hgt : ENNReal.ofReal r < edgeMaxDist G ℓ v e := lt_of_not_ge h1
      have hlt_add : ENNReal.ofReal r < edgeMinDist G ℓ v e + ENNReal.ofReal (ℓ.len e) :=
        lt_of_lt_of_le hgt hmax_le
      have hadd_ne : edgeMinDist G ℓ v e + ENNReal.ofReal (ℓ.len e) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hmin_ne, ENNReal.ofReal_ne_top⟩
      have hreal := ENNReal.toReal_strict_mono hadd_ne hlt_add
      rw [ENNReal.toReal_ofReal hr, ENNReal.toReal_add hmin_ne ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (ℓ.nonneg e)] at hreal
      linarith
    · exact ℓ.nonneg e
  have hvol_pos : ∀ r ≥ 0, 0 < vol r := fun r hr => by
    dsimp only [vol]
    have hsum : 0 ≤ ∑ e ∈ edgesIn G U, edgeTerm r e :=
      Finset.sum_nonneg fun e _ => hedgeTerm_nonneg r hr e
    linarith
  have hvol_R_ge : σ ≤ vol R := by
    dsimp only [vol]
    have hsum : 0 ≤ ∑ e ∈ edgesIn G U, edgeTerm R e :=
      Finset.sum_nonneg fun e _ => hedgeTerm_nonneg R hR.le e
    linarith
  have hvol_2R_le : vol (2 * R) ≤ σ + ∑ e ∈ edgesIn G U, ℓ.len e := by
    dsimp only [vol]
    have hsum : ∑ e ∈ edgesIn G U, edgeTerm (2 * R) e ≤ ∑ e ∈ edgesIn G U, ℓ.len e :=
      Finset.sum_le_sum fun e he => hedgeTerm_le_len (2 * R) (by linarith) e he
    linarith
  -- Per-interval properties for every `m < ts.length - 1`:
  let S_cnt : ℕ := ts.length - 1
  have hinterval_diff : ∀ (m : ℕ) (hm : m < S_cnt),
      volLeft (ts[m]'(by omega)) (ts[m + 1]'(by omega)) - vol (ts[m]'(by omega)) =
        (remCutSize G U (remBall G ℓ U v (ts[m]'(by omega))) : ℝ) *
          (ts[m + 1]'(by omega) - ts[m]'(by omega)) := by
    intro m hm
    dsimp only [volLeft, vol]
    have hsub :
        (σ + ∑ e ∈ edgesIn G U, edgeTermLeft (ts[m]'(by omega)) (ts[m + 1]'(by omega)) e) -
        (σ + ∑ e ∈ edgesIn G U, edgeTerm (ts[m]'(by omega)) e) =
        ∑ e ∈ edgesIn G U,
          (edgeTermLeft (ts[m]'(by omega)) (ts[m + 1]'(by omega)) e -
            edgeTerm (ts[m]'(by omega)) e) := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    rw [hsub]
    have hterm : ∀ e ∈ edgesIn G U,
        edgeTermLeft (ts[m]'(by omega)) (ts[m + 1]'(by omega)) e -
          edgeTerm (ts[m]'(by omega)) e =
        if edgeMinDist G ℓ v e ≤ ENNReal.ofReal (ts[m]'(by omega)) ∧
            ¬(edgeMaxDist G ℓ v e ≤ ENNReal.ofReal (ts[m]'(by omega)))
        then ts[m + 1]'(by omega) - ts[m]'(by omega) else 0 := by
      intro e _
      dsimp only [edgeTermLeft, edgeTerm]
      by_cases h1 : edgeMaxDist G ℓ v e ≤ ENNReal.ofReal (ts[m]'(by omega))
      · simp [h1]
      · by_cases h2 : edgeMinDist G ℓ v e ≤ ENNReal.ofReal (ts[m]'(by omega))
        · simp only [h1, h2, ↓reduceIte, not_false_eq_true, and_self]
          ring
        · simp [h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, card_crossing_edgesIn_eq_remCutSize]
  have hinterval_le_next : ∀ (m : ℕ) (hm : m < S_cnt),
      volLeft (ts[m]'(by omega)) (ts[m + 1]'(by omega)) ≤ vol (ts[m + 1]'(by omega)) := by
    intro m hm
    have hm_lt : ts[m]'(by omega) < ts[m + 1]'(by omega) :=
      List.pairwise_iff_getElem.mp hts_sorted m (m + 1) (by omega) (by omega) (by omega)
    have hm1_nonneg : 0 ≤ ts[m + 1]'(by omega) :=
      le_trans hR.le (hbounds _ (List.getElem_mem _)).1
    dsimp only [volLeft, vol]
    gcongr with e he
    have heG : e ∈ G.edgeFinset := (Finset.mem_filter.mp he).1
    have heU : ∀ w ∈ e, w ∈ U := (Finset.mem_filter.mp he).2
    dsimp only [edgeTermLeft, edgeTerm]
    by_cases h1 : edgeMaxDist G ℓ v e ≤ ENNReal.ofReal (ts[m]'(by omega))
    · have h1' : edgeMaxDist G ℓ v e ≤ ENNReal.ofReal (ts[m + 1]'(by omega)) :=
        h1.trans (ENNReal.ofReal_le_ofReal hm_lt.le)
      simp [h1, h1']
    · by_cases h2 : edgeMinDist G ℓ v e ≤ ENNReal.ofReal (ts[m]'(by omega))
      · have h2' : edgeMinDist G ℓ v e ≤ ENNReal.ofReal (ts[m + 1]'(by omega)) :=
          h2.trans (ENNReal.ofReal_le_ofReal hm_lt.le)
        simp only [h1, h2, ↓reduceIte]
        by_cases h1' : edgeMaxDist G ℓ v e ≤ ENNReal.ofReal (ts[m + 1]'(by omega))
        · simp only [h1', ↓reduceIte]
          -- Since `edgeMaxDist > ofReal ts[m]`, the farther endpoint `w ∈ U` satisfies
          -- `ofReal ts[m+1] ≤ weightedDist v w = edgeMaxDist`, so `edgeMaxDist = ofReal ts[m+1]`.
          have hge_next : ENNReal.ofReal (ts[m + 1]'(by omega)) ≤ edgeMaxDist G ℓ v e := by
            induction e using Sym2.ind with
            | _ a b =>
              simp only [edgeMaxDist, Sym2.lift_mk] at h1 ⊢
              rcases le_total (weightedDist G ℓ v a) (weightedDist G ℓ v b) with hab | hba
              · rw [max_eq_right hab] at h1 ⊢
                exact hno_between m (by omega) b (heU b (Sym2.mem_mk_right a b)) (lt_of_not_ge h1)
              · rw [max_eq_left hba] at h1 ⊢
                exact hno_between m (by omega) a (heU a (Sym2.mem_mk_left a b)) (lt_of_not_ge h1)
          have hmin_ne : edgeMinDist G ℓ v e ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
          have hmax_le := edgeMaxDist_le_edgeMinDist_add ℓ v heG
          have hle_add : ENNReal.ofReal (ts[m + 1]'(by omega)) ≤
              edgeMinDist G ℓ v e + ENNReal.ofReal (ℓ.len e) := hge_next.trans hmax_le
          have hadd_ne : edgeMinDist G ℓ v e + ENNReal.ofReal (ℓ.len e) ≠ ⊤ :=
            ENNReal.add_ne_top.mpr ⟨hmin_ne, ENNReal.ofReal_ne_top⟩
          have hreal := ENNReal.toReal_mono hadd_ne hle_add
          rw [ENNReal.toReal_ofReal hm1_nonneg,
            ENNReal.toReal_add hmin_ne ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal (ℓ.nonneg e)] at hreal
          linarith
        · simp only [h1', h2', ↓reduceIte]
          exact le_rfl
      · simp only [h1, h2, ↓reduceIte]
        exact hedgeTerm_nonneg (ts[m + 1]'(by omega)) hm1_nonneg e
  have hinterval_le_touch : ∀ (m : ℕ) (hm : m < S_cnt),
      volLeft (ts[m]'(by omega)) (ts[m + 1]'(by omega)) ≤
        σ + touchWeight G ℓ U (remBall G ℓ U v (ts[m]'(by omega))) := by
    intro m hm
    have hm1_nonneg : 0 ≤ ts[m + 1]'(by omega) :=
      le_trans hR.le (hbounds _ (List.getElem_mem _)).1
    dsimp only [volLeft, touchWeight]
    gcongr
    have hterm_le : ∀ e ∈ edgesIn G U,
        edgeTermLeft (ts[m]'(by omega)) (ts[m + 1]'(by omega)) e ≤
          if e ∈ touchedEdges G U (remBall G ℓ U v (ts[m]'(by omega))) then ℓ.len e else 0 := by
      intro e he
      have heG : e ∈ G.edgeFinset := (Finset.mem_filter.mp he).1
      have heU : ∀ w ∈ e, w ∈ U := (Finset.mem_filter.mp he).2
      dsimp only [edgeTermLeft]
      by_cases h1 : edgeMaxDist G ℓ v e ≤ ENNReal.ofReal (ts[m]'(by omega))
      · have htouch : e ∈ touchedEdges G U (remBall G ℓ U v (ts[m]'(by omega))) := by
          simp only [touchedEdges, Finset.mem_filter]
          refine ⟨he, ?_⟩
          induction e using Sym2.ind with
          | _ a b =>
            simp only [edgeMaxDist, Sym2.lift_mk] at h1
            exact ⟨a, Sym2.mem_mk_left a b, mem_remBall_iff.mpr
              ⟨heU a (Sym2.mem_mk_left a b), le_trans (le_max_left _ _) h1⟩⟩
        simp [h1, htouch]
      · by_cases h2 : edgeMinDist G ℓ v e ≤ ENNReal.ofReal (ts[m]'(by omega))
        · have htouch : e ∈ touchedEdges G U (remBall G ℓ U v (ts[m]'(by omega))) := by
            simp only [touchedEdges, Finset.mem_filter]
            refine ⟨he, ?_⟩
            induction e using Sym2.ind with
            | _ a b =>
              simp only [edgeMinDist, Sym2.lift_mk] at h2
              rcases min_le_iff.mp h2 with ha | hb
              · exact ⟨a, Sym2.mem_mk_left a b,
                  mem_remBall_iff.mpr ⟨heU a (Sym2.mem_mk_left a b), ha⟩⟩
              · exact ⟨b, Sym2.mem_mk_right a b,
                  mem_remBall_iff.mpr ⟨heU b (Sym2.mem_mk_right a b), hb⟩⟩
          simp only [h1, h2, htouch, ↓reduceIte]
          have hge_next : ENNReal.ofReal (ts[m + 1]'(by omega)) ≤ edgeMaxDist G ℓ v e := by
            induction e using Sym2.ind with
            | _ a b =>
              simp only [edgeMaxDist, Sym2.lift_mk] at h1 ⊢
              rcases le_total (weightedDist G ℓ v a) (weightedDist G ℓ v b) with hab | hba
              · rw [max_eq_right hab] at h1 ⊢
                exact hno_between m (by omega) b (heU b (Sym2.mem_mk_right a b)) (lt_of_not_ge h1)
              · rw [max_eq_left hba] at h1 ⊢
                exact hno_between m (by omega) a (heU a (Sym2.mem_mk_left a b)) (lt_of_not_ge h1)
          have hmin_ne : edgeMinDist G ℓ v e ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
          have hmax_le := edgeMaxDist_le_edgeMinDist_add ℓ v heG
          have hle_add : ENNReal.ofReal (ts[m + 1]'(by omega)) ≤
              edgeMinDist G ℓ v e + ENNReal.ofReal (ℓ.len e) := hge_next.trans hmax_le
          have hadd_ne : edgeMinDist G ℓ v e + ENNReal.ofReal (ℓ.len e) ≠ ⊤ :=
            ENNReal.add_ne_top.mpr ⟨hmin_ne, ENNReal.ofReal_ne_top⟩
          have hreal := ENNReal.toReal_mono hadd_ne hle_add
          rw [ENNReal.toReal_ofReal hm1_nonneg,
            ENNReal.toReal_add hmin_ne ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal (ℓ.nonneg e)] at hreal
          linarith
        · simp only [h1, h2, ↓reduceIte]
          split_ifs
          · exact ℓ.nonneg e
          · exact le_rfl
    calc ∑ e ∈ edgesIn G U, edgeTermLeft (ts[m]'(by omega)) (ts[m + 1]'(by omega)) e
        ≤ ∑ e ∈ edgesIn G U,
            if e ∈ touchedEdges G U (remBall G ℓ U v (ts[m]'(by omega))) then ℓ.len e else 0 :=
          Finset.sum_le_sum hterm_le
      _ = ∑ e ∈ touchedEdges G U (remBall G ℓ U v (ts[m]'(by omega))), ℓ.len e := by
          have hsub_t :
              touchedEdges G U (remBall G ℓ U v (ts[m]'(by omega))) ⊆ edgesIn G U :=
            Finset.filter_subset _ _
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub_t]
  -- Telescoping log sum over `m : Fin S_cnt`.
  have hlog_sum :
      ∑ m : Fin S_cnt,
        ((remCutSize G U (remBall G ℓ U v (ts[m.1]'(by omega))) : ℝ) /
          volLeft (ts[m.1]'(by omega)) (ts[m.1 + 1]'(by omega))) *
        (ts[m.1 + 1]'(by omega) - ts[m.1]'(by omega)) ≤
      Real.log ((σ + ∑ e ∈ edgesIn G U, ℓ.len e) / σ) := by
    have hstep : ∀ m : Fin S_cnt,
        ((remCutSize G U (remBall G ℓ U v (ts[m.1]'(by omega))) : ℝ) /
          volLeft (ts[m.1]'(by omega)) (ts[m.1 + 1]'(by omega))) *
        (ts[m.1 + 1]'(by omega) - ts[m.1]'(by omega)) ≤
        Real.log (vol (ts[m.1 + 1]'(by omega))) - Real.log (vol (ts[m.1]'(by omega))) := by
      intro m
      have hm_nonneg : 0 ≤ ts[m.1]'(by omega) :=
        le_trans hR.le (hbounds _ (List.getElem_mem _)).1
      have hm_lt : ts[m.1]'(by omega) < ts[m.1 + 1]'(by omega) :=
        List.pairwise_iff_getElem.mp hts_sorted m.1 (m.1 + 1) (by omega) (by omega) (by omega)
      have ha_pos : 0 < vol (ts[m.1]'(by omega)) := hvol_pos _ hm_nonneg
      have hdiff := hinterval_diff m.1 m.2
      have hab : vol (ts[m.1]'(by omega)) ≤
          volLeft (ts[m.1]'(by omega)) (ts[m.1 + 1]'(by omega)) := by
        have hnn : 0 ≤ (remCutSize G U (remBall G ℓ U v (ts[m.1]'(by omega))) : ℝ) *
            (ts[m.1 + 1]'(by omega) - ts[m.1]'(by omega)) :=
          mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hm_lt.le)
        linarith
      have hb_pos : 0 < volLeft (ts[m.1]'(by omega)) (ts[m.1 + 1]'(by omega)) :=
        lt_of_lt_of_le ha_pos hab
      have hsub_log := sub_div_le_log_sub ha_pos hab
      have hle_next := hinterval_le_next m.1 m.2
      have hlog_mono : Real.log (volLeft (ts[m.1]'(by omega)) (ts[m.1 + 1]'(by omega))) ≤
          Real.log (vol (ts[m.1 + 1]'(by omega))) :=
        Real.log_le_log hb_pos hle_next
      have hmul_eq :
          ((remCutSize G U (remBall G ℓ U v (ts[m.1]'(by omega))) : ℝ) /
            volLeft (ts[m.1]'(by omega)) (ts[m.1 + 1]'(by omega))) *
          (ts[m.1 + 1]'(by omega) - ts[m.1]'(by omega)) =
          (volLeft (ts[m.1]'(by omega)) (ts[m.1 + 1]'(by omega)) - vol (ts[m.1]'(by omega))) /
            volLeft (ts[m.1]'(by omega)) (ts[m.1 + 1]'(by omega)) := by
        rw [hdiff, div_mul_eq_mul_div]
      rw [hmul_eq]
      linarith
    have htelesc :
        ∑ m : Fin S_cnt,
          (Real.log (vol (ts[m.1 + 1]'(by omega))) - Real.log (vol (ts[m.1]'(by omega)))) =
        Real.log (vol (2 * R)) - Real.log (vol R) := by
      let f : ℕ → ℝ := fun k =>
        if hk : k < ts.length then Real.log (vol (ts[k]'hk)) else 0
      have hEq :
          ∑ m : Fin S_cnt,
            (Real.log (vol (ts[m.1 + 1]'(by omega))) - Real.log (vol (ts[m.1]'(by omega)))) =
          ∑ m ∈ Finset.range S_cnt, (f (m + 1) - f m) := by
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro m _
        simp [f, show m.1 + 1 < ts.length by omega, show m.1 < ts.length by omega]
      rw [hEq, Finset.sum_range_sub f S_cnt]
      simp [f, S_cnt, show ts.length - 1 < ts.length by omega, show 0 < ts.length by omega,
        hts_head, hts_last]
    have hlog_end :
        Real.log (vol (2 * R)) - Real.log (vol R) ≤
          Real.log ((σ + ∑ e ∈ edgesIn G U, ℓ.len e) / σ) := by
      rw [Real.log_div (by
        have hsum : 0 ≤ ∑ e ∈ edgesIn G U, ℓ.len e := Finset.sum_nonneg fun e _ => ℓ.nonneg e
        linarith) hσ.ne']
      have h1 : Real.log (vol (2 * R)) ≤ Real.log (σ + ∑ e ∈ edgesIn G U, ℓ.len e) :=
        Real.log_le_log (hvol_pos (2 * R) (by linarith)) hvol_2R_le
      have h2 : Real.log σ ≤ Real.log (vol R) := Real.log_le_log hσ hvol_R_ge
      linarith
    calc ∑ m : Fin S_cnt,
          ((remCutSize G U (remBall G ℓ U v (ts[m.1]'(by omega))) : ℝ) /
            volLeft (ts[m.1]'(by omega)) (ts[m.1 + 1]'(by omega))) *
          (ts[m.1 + 1]'(by omega) - ts[m.1]'(by omega))
        ≤ ∑ m : Fin S_cnt,
            (Real.log (vol (ts[m.1 + 1]'(by omega))) - Real.log (vol (ts[m.1]'(by omega)))) :=
          Finset.sum_le_sum fun m _ => hstep m
      _ = Real.log (vol (2 * R)) - Real.log (vol R) := htelesc
      _ ≤ Real.log ((σ + ∑ e ∈ edgesIn G U, ℓ.len e) / σ) := hlog_end
  -- Total interval width equals `2R - R = R`.
  have hwidth_sum :
      ∑ m : Fin S_cnt, (ts[m.1 + 1]'(by omega) - ts[m.1]'(by omega)) = R := by
    let f : ℕ → ℝ := fun k => if hk : k < ts.length then ts[k]'hk else 0
    have hEq :
        ∑ m : Fin S_cnt, (ts[m.1 + 1]'(by omega) - ts[m.1]'(by omega)) =
        ∑ m ∈ Finset.range S_cnt, (f (m + 1) - f m) := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro m _
      simp [f, show m.1 + 1 < ts.length by omega, show m.1 < ts.length by omega]
    rw [hEq, Finset.sum_range_sub f S_cnt]
    simp only [f, S_cnt, show ts.length - 1 < ts.length by omega, show 0 < ts.length by omega,
      ↓reduceDIte, hts_head, hts_last]
    ring
  -- Averaging: there exists `m : Fin S_cnt` achieving ratio `≤ log((σ + W_U)/σ) / R`.
  have hex : ∃ m : Fin S_cnt,
      (remCutSize G U (remBall G ℓ U v (ts[m.1]'(by omega))) : ℝ) /
        volLeft (ts[m.1]'(by omega)) (ts[m.1 + 1]'(by omega)) ≤
      Real.log ((σ + ∑ e ∈ edgesIn G U, ℓ.len e) / σ) / R := by
    by_contra hall
    push Not at hall
    have hstrict :
        ∑ m : Fin S_cnt,
          (Real.log ((σ + ∑ e ∈ edgesIn G U, ℓ.len e) / σ) / R) *
            (ts[m.1 + 1]'(by omega) - ts[m.1]'(by omega)) <
        ∑ m : Fin S_cnt,
          ((remCutSize G U (remBall G ℓ U v (ts[m.1]'(by omega))) : ℝ) /
            volLeft (ts[m.1]'(by omega)) (ts[m.1 + 1]'(by omega))) *
          (ts[m.1 + 1]'(by omega) - ts[m.1]'(by omega)) := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      · intro m _
        have hpos_w : 0 < ts[m.1 + 1]'(by omega) - ts[m.1]'(by omega) := sub_pos.mpr
          (List.pairwise_iff_getElem.mp hts_sorted m.1 (m.1 + 1) (by omega) (by omega) (by omega))
        exact mul_lt_mul_of_pos_right (hall m) hpos_w
    rw [← Finset.mul_sum, hwidth_sum, div_mul_cancel₀ _ hR.ne'] at hstrict
    linarith
  rcases hex with ⟨m, hm⟩
  have hm_lt_last : ts[m.1]'(by omega) < 2 * R := by
    rw [← hts_last]
    exact List.pairwise_iff_getElem.mp hts_sorted m.1 (ts.length - 1) (by omega) (by omega)
      (by omega)
  have hm_ge_R : R ≤ ts[m.1]'(by omega) := (hbounds _ (List.getElem_mem _)).1
  have hm_cand : ts[m.1]'(by omega) ∈ candidateRadii G ℓ U v R := by
    have hmem : ts[m.1]'(by omega) ∈ tsSet := (hmem_ts _).mp (List.getElem_mem _)
    rcases Finset.mem_insert.mp hmem with heq | hcand
    · linarith
    · exact hcand
  have hvolL_pos : 0 < volLeft (ts[m.1]'(by omega)) (ts[m.1 + 1]'(by omega)) := by
    have ha := hvol_pos (ts[m.1]'(by omega)) (le_trans hR.le hm_ge_R)
    have hdiff := hinterval_diff m.1 m.2
    have hnn : 0 ≤ (remCutSize G U (remBall G ℓ U v (ts[m.1]'(by omega))) : ℝ) *
        (ts[m.1 + 1]'(by omega) - ts[m.1]'(by omega)) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr
        (List.pairwise_iff_getElem.mp hts_sorted m.1 (m.1 + 1) (by omega) (by omega) (by omega)).le)
    linarith
  have hlog_nonneg : 0 ≤ Real.log ((σ + ∑ e ∈ edgesIn G U, ℓ.len e) / σ) / R := by
    apply div_nonneg _ hR.le
    apply Real.log_nonneg
    rw [one_le_div hσ]
    have hsum : 0 ≤ ∑ e ∈ edgesIn G U, ℓ.len e := Finset.sum_nonneg fun e _ => ℓ.nonneg e
    linarith
  refine ⟨ts[m.1]'(by omega), hm_cand, hm_ge_R, hm_lt_last, ?_⟩
  have h1 := (div_le_iff₀ hvolL_pos).mp hm
  exact h1.trans (mul_le_mul_of_nonneg_left (hinterval_le_touch m.1 m.2) hlog_nonneg)

/-- Partition cut-counting lemma: for any sequence of pairwise disjoint sets `S₁, ..., S_k` carved
sequentially from `U₀ = V, U_i = U_{i-1} \ S_i`, the sum of full-graph cut sizes `∑ |δ_G(S_i)|` is
at most twice the sum of induced remaining cut sizes `∑ |δ_{G[U_{i-1}]}(S_i)|`. -/
theorem sum_cutSize_le_two_mul_remCutSize (G : SimpleGraph V) [DecidableRel G.Adj]
    (Ss : List (Finset V)) (hdisj : Ss.Pairwise Disjoint) :
    (Ss.map fun S => cutSize G S).sum ≤ 2 * remCutSum G Finset.univ Ss := by
  classical
  -- Prove a stronger invariant: for any `U` containing all sets in `Ss`,
  -- `∑ S ∈ Ss, #(G.interedges S (U \ S))` counts edges inside `U` between different `S_i`'s twice
  -- and edges from `S_i` to `U \ ⋃ S_j` once; generalizing to full `V` immediately yields `≤ 2 *`.
  suffices hgen : ∀ (U : Finset V) (L : List (Finset V)),
      L.Pairwise Disjoint → (∀ S ∈ L, S ⊆ U) →
      (L.map fun S => #(G.interedges S (U \ S))).sum ≤ 2 * remCutSum G U L by
    have h := hgen Finset.univ Ss hdisj (fun S _ => Finset.subset_univ S)
    have hEq :
        (Ss.map fun S => cutSize G S) =
          Ss.map fun S => #(G.interedges S (Finset.univ \ S)) := by
      apply List.map_congr_left
      intro S _
      rw [cutSize_eq_card_interedges, Finset.sdiff_eq_inter_compl, Finset.univ_inter]
    rwa [hEq]
  intro U L
  induction L generalizing U with
  | nil => intro _ _; simp [remCutSum]
  | cons S rest ih =>
    intro hpw hsubU
    rcases List.pairwise_cons.mp hpw with ⟨hS_disj, hrest_pw⟩
    have hS_U : S ⊆ U := hsubU S (List.mem_cons_self ..)
    have hrest_U' : ∀ T ∈ rest, T ⊆ U \ S := fun T hT => by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨hsubU T (List.mem_cons_of_mem _ hT) hx, ?_⟩
      exact Finset.disjoint_left.mp (hS_disj T hT).symm hx
    have hih := ih (U \ S) hrest_pw hrest_U'
    -- Split `G.interedges T (U \ T)` for `T ∈ rest` into edges to `S` and to `(U \ S) \ T`.
    have hsplit_rest :
        (rest.map fun T => #(G.interedges T (U \ T))).sum =
        (rest.map fun T => #(G.interedges T S)).sum +
        (rest.map fun T => #(G.interedges T ((U \ S) \ T))).sum := by
      have hterm : ∀ T ∈ rest,
          #(G.interedges T (U \ T)) =
            #(G.interedges T S) + #(G.interedges T ((U \ S) \ T)) := by
        intro T hT
        have hdisjTS : Disjoint S T := hS_disj T hT
        have hunion : U \ T = S ∪ ((U \ S) \ T) := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hxU, hxT⟩
            by_cases hxS : x ∈ S
            · exact Or.inl hxS
            · exact Or.inr ⟨⟨hxU, hxS⟩, hxT⟩
          · rintro (hxS | ⟨⟨hxU, _⟩, hxT⟩)
            · exact ⟨hS_U hxS, Finset.disjoint_left.mp hdisjTS hxS⟩
            · exact ⟨hxU, hxT⟩
        have hdisj_rhs : Disjoint S ((U \ S) \ T) := by
          rw [Finset.disjoint_left]
          intro x hxS hx
          exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2 hxS
        rw [hunion]
        have hbi : G.interedges T (S ∪ ((U \ S) \ T)) =
            G.interedges T S ∪ G.interedges T ((U \ S) \ T) := by
          ext ⟨a, b⟩
          simp only [SimpleGraph.mem_interedges_iff, Finset.mem_union]
          tauto
        rw [hbi, Finset.card_union_of_disjoint (G.interedges_disjoint_right T hdisj_rhs)]
      have hsum_add : ∀ (L' : List (Finset V)),
          (∀ T ∈ L', #(G.interedges T (U \ T)) =
            #(G.interedges T S) + #(G.interedges T ((U \ S) \ T))) →
          (L'.map fun T => #(G.interedges T (U \ T))).sum =
          (L'.map fun T => #(G.interedges T S)).sum +
          (L'.map fun T => #(G.interedges T ((U \ S) \ T))).sum := by
        intro L'
        induction L' with
        | nil => intro _; simp
        | cons T ts iht =>
          intro hT'
          have hT := hT' T (List.mem_cons_self ..)
          have hts := iht fun X hX => hT' X (List.mem_cons_of_mem _ hX)
          simp only [List.map_cons, List.sum_cons]
          omega
      exact hsum_add rest hterm
    -- Sum of `#(G.interedges T S)` over disjoint `T ∈ rest` (`⊆ U \ S`) is `≤ cut(S, U \ S)`.
    have hback_le :
        (rest.map fun T => #(G.interedges T S)).sum ≤ #(G.interedges S (U \ S)) := by
      have hswap : ∀ T ∈ rest, #(G.interedges T S) = #(G.interedges S T) := fun T _ => by
        apply Finset.card_bij (fun p _ => p.swap)
        · intro p hp
          rw [SimpleGraph.mem_interedges_iff] at hp ⊢
          exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
        · intro _ _ _ _ h; exact Prod.swap_injective h
        · intro p hp
          refine ⟨p.swap, ?_, Prod.swap_swap p⟩
          rw [SimpleGraph.mem_interedges_iff] at hp ⊢
          exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
      rw [List.map_congr_left hswap]
      have hcard_union : ∀ (L' : List (Finset V)), L'.Pairwise Disjoint →
          (∀ T ∈ L', T ⊆ U \ S) →
          (L'.map fun T => #(G.interedges S T)).sum ≤ #(G.interedges S (U \ S)) := by
        intro L'
        induction L' with
        | nil => intro _ _; simp
        | cons T ts iht =>
          intro hpw' hsub'
          rcases List.pairwise_cons.mp hpw' with ⟨hTd, hts_pw⟩
          have hT_sub : T ⊆ U \ S := hsub' T (List.mem_cons_self ..)
          -- Compare `G.interedges S T` and `G.interedges S (U \ S \ T)`!
          have hbi_le :
              #(G.interedges S T) + (ts.map fun X => #(G.interedges S X)).sum ≤
                #(G.interedges S (U \ S)) := by
            have hts_bi :
                (ts.map fun X => #(G.interedges S X)).sum ≤
                  #(G.interedges S ((U \ S) \ T)) := by
              have hgen2 : ∀ (W : Finset V) (M : List (Finset V)), M.Pairwise Disjoint →
                  (∀ X ∈ M, X ⊆ W) →
                  (M.map fun X => #(G.interedges S X)).sum ≤ #(G.interedges S W) := by
                intro W M
                induction M generalizing W with
                | nil => intro _ _; simp
                | cons X xs ihM =>
                  intro hM hXW
                  rcases List.pairwise_cons.mp hM with ⟨hXd, hxs⟩
                  have hX_sub : X ⊆ W := hXW X (List.mem_cons_self ..)
                  have hxs_sub : ∀ Y ∈ xs, Y ⊆ W \ X := fun Y hY => fun a ha =>
                    Finset.mem_sdiff.mpr ⟨hXW Y (List.mem_cons_of_mem _ hY) ha,
                      Finset.disjoint_left.mp (hXd Y hY).symm ha⟩
                  have h1 := ihM (W \ X) hxs hxs_sub
                  have hdisj' : Disjoint (G.interedges S X) (G.interedges S (W \ X)) :=
                    G.interedges_disjoint_right S Finset.disjoint_sdiff
                  have hsub_u : G.interedges S X ∪ G.interedges S (W \ X) ⊆ G.interedges S W := by
                    intro p hp
                    rcases Finset.mem_union.mp hp with h | h
                    · exact G.interedges_mono Subset.rfl hX_sub h
                    · exact G.interedges_mono Subset.rfl Finset.sdiff_subset h
                  have h2 : #(G.interedges S X) + #(G.interedges S (W \ X)) ≤
                      #(G.interedges S W) := by
                    rw [← Finset.card_union_of_disjoint hdisj']
                    exact Finset.card_le_card hsub_u
                  simp only [List.map_cons, List.sum_cons]
                  omega
              exact hgen2 ((U \ S) \ T) ts hts_pw fun X hX => fun a ha =>
                Finset.mem_sdiff.mpr ⟨hsub' X (List.mem_cons_of_mem _ hX) ha,
                  Finset.disjoint_left.mp (hTd X hX).symm ha⟩
            have hdisj' : Disjoint (G.interedges S T) (G.interedges S ((U \ S) \ T)) :=
              G.interedges_disjoint_right S Finset.disjoint_sdiff
            have hsub_u : G.interedges S T ∪ G.interedges S ((U \ S) \ T) ⊆
                G.interedges S (U \ S) := by
              intro p hp
              rcases Finset.mem_union.mp hp with h | h
              · exact G.interedges_mono Subset.rfl hT_sub h
              · exact G.interedges_mono Subset.rfl Finset.sdiff_subset h
            have h2 : #(G.interedges S T) + #(G.interedges S ((U \ S) \ T)) ≤
                #(G.interedges S (U \ S)) := by
              rw [← Finset.card_union_of_disjoint hdisj']
              exact Finset.card_le_card hsub_u
            omega
          simpa [List.map_cons, List.sum_cons] using hbi_le
      exact hcard_union rest hrest_pw hrest_U'
    simp only [List.map_cons, List.sum_cons, remCutSum, remCutSize] at hih ⊢
    omega

/-- **Sparse Neighborhood Cover (list version)** (`Lemma 3.2`,
Lemma 6 of Bansal–Jambulapati–Saranurak 2024): given a graph `G` with nonnegative edge lengths `ℓ`,
a list of terminals `T`, and `R > 0`, there exists a list of pairwise disjoint clusters
`Ss : List (Finset V)` aligned 1-to-1 with `T` satisfying:
1. `(Cut size)`: `∑ S ∈ Ss, |δ_G(S)| ≤ 4 * log₂(2 * T.length) * (ℓ.totalLength / R)` (`T ≠ []`),
2. `(Covering)`: `⋃ S ∈ Ss, S ⊇ ⋃ v ∈ T, B_ℓ(v, R)`,
3. `(Diameter)`: `S_i ⊆ B_ℓ(v_i, 2R)` for each terminal `v_i`. -/
theorem sparse_neighborhood_cover_list (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : EdgeLength G) (T : List V) {R : ℝ} (hR : 0 < R) :
    ∃ Ss : List (Finset V),
      Ss.length = T.length ∧
      Ss.Pairwise Disjoint ∧
      (∀ (i : ℕ) (hi : i < T.length) (hi' : i < Ss.length),
        Ss[i]'hi' ⊆ ball G ℓ (T[i]'hi) (2 * R)) ∧
      (∀ v ∈ T, ∀ u ∈ ball G ℓ v R, ∃ S ∈ Ss, u ∈ S) ∧
      ((Ss.map fun S => (cutSize G S : ℝ)).sum ≤
        if T.length = 0 then 0
        else 4 * Real.logb 2 (2 * (T.length : ℝ)) * (ℓ.totalLength / R)) := by
  classical
  by_cases hT0 : T.length = 0
  · have hTnil : T = [] := List.eq_nil_of_length_eq_zero hT0
    subst hTnil
    exact ⟨[], rfl, List.Pairwise.nil, fun i hi _ => absurd hi (Nat.not_lt_zero i),
      fun v hv => by simp at hv, by simp⟩
  · have hTpos : 0 < T.length := Nat.pos_of_ne_zero hT0
    have hTR_pos : (0 : ℝ) < (T.length : ℝ) := by exact_mod_cast hTpos
    by_cases hW0 : ℓ.totalLength = 0
    · -- When total edge length is `0`, every edge has length `0`, so every ball of radius `R`
      -- has zero crossing edges!
      have hlen0 : ∀ e ∈ G.edgeFinset, ℓ.len e = 0 := by
        rw [ℓ.totalLength_eq_sum] at hW0
        exact (Finset.sum_eq_zero_iff_of_nonneg fun e _ => ℓ.nonneg e).mp hW0
      have hzero_props : ∀ (U : Finset V) (L : List V),
          (carveZero G ℓ R U L).length = L.length ∧
          (carveZero G ℓ R U L).Pairwise Disjoint ∧
          (∀ S ∈ carveZero G ℓ R U L, S ⊆ U) ∧
          (∀ (i : ℕ) (hi : i < L.length) (hi' : i < (carveZero G ℓ R U L).length),
            (carveZero G ℓ R U L)[i]'hi' ⊆ ball G ℓ (L[i]'hi) (2 * R)) ∧
          (∀ v ∈ L, ∀ u ∈ U, u ∈ ball G ℓ v R → ∃ S ∈ carveZero G ℓ R U L, u ∈ S) := by
        intro U L
        induction L generalizing U with
        | nil =>
          refine ⟨rfl, List.Pairwise.nil, fun _ h => by simp [carveZero] at h,
            fun i hi _ => absurd hi (Nat.not_lt_zero i), fun _ h => by simp at h⟩
        | cons v vs ih =>
          let S := remBall G ℓ U v R
          obtain ⟨hlen, hpw, hsub, hdiam, hcov⟩ := ih (U \ S)
          refine ⟨by simp [carveZero, S, hlen], ?_, ?_, ?_, ?_⟩
          · rw [carveZero, List.pairwise_cons]
            refine ⟨fun X hX => ?_, hpw⟩
            exact Disjoint.mono_right (hsub X hX) Finset.disjoint_sdiff
          · intro X hX
            simp only [carveZero, List.mem_cons] at hX
            rcases hX with rfl | hX'
            · exact remBall_subset_left G ℓ U v R
            · exact (hsub X hX').trans Finset.sdiff_subset
          · intro i hi hi'
            cases i with
            | zero =>
              simp only [carveZero, List.getElem_cons_zero]
              exact (remBall_subset_ball G ℓ U v R).trans (ball_mono G ℓ v (by linarith))
            | succ j =>
              simp only [carveZero, List.getElem_cons_succ]
              have hj' : j < (carveZero G ℓ R (U \ S) vs).length := by
                simp only [carveZero, List.length_cons] at hi'
                simpa [S] using Nat.lt_of_succ_lt_succ hi'
              exact hdiam j (Nat.lt_of_succ_lt_succ hi) hj'
          · intro w hw u huU huball
            simp only [List.mem_cons] at hw
            by_cases huS : u ∈ S
            · exact ⟨S, by simp [carveZero, S], huS⟩
            · rcases hw with rfl | hw'
              · exact absurd (mem_remBall_iff.mpr ⟨huU, mem_ball_iff.mp huball⟩) huS
              · obtain ⟨X, hX, huX⟩ := hcov w hw' u (Finset.mem_sdiff.mpr ⟨huU, huS⟩) huball
                exact ⟨X, by simp [carveZero, S, hX], huX⟩
      obtain ⟨hlen, hpw, _, hdiam, hcov⟩ := hzero_props Finset.univ T
      refine ⟨carveZero G ℓ R Finset.univ T, hlen, hpw, ?_, ?_, ?_⟩
      · intro i hi hi'
        exact hdiam i hi hi'
      · intro v hv u hu
        exact hcov v hv u (Finset.mem_univ u) hu
      · simp only [hT0, ↓reduceIte, hW0, zero_div, mul_zero]
        have hcut0 : ∀ S ∈ carveZero G ℓ R Finset.univ T, cutSize G S = 0 := by
          -- Every edge of `G` has length `0`, so if `a ~ b` then `dist(v, a) = dist(v, b)`.
          have hsame_comp : ∀ (U : Finset V) (L : List V),
              (∀ a b, G.Adj a b → (a ∈ U ↔ b ∈ U)) →
              ∀ S ∈ carveZero G ℓ R U L, ∀ a b, G.Adj a b → (a ∈ S ↔ b ∈ S) := by
            intro U L
            induction L generalizing U with
            | nil => intro _ _ h; simp [carveZero] at h
            | cons v vs ih =>
              intro hU_inv S hS
              have hS0_inv : ∀ a b, G.Adj a b →
                  (a ∈ remBall G ℓ U v R ↔ b ∈ remBall G ℓ U v R) := by
                intro a b hadj
                have hlen_ab : ℓ.len s(a, b) = 0 :=
                  hlen0 s(a, b) (SimpleGraph.mem_edgeFinset.mpr hadj)
                have hd_eq : weightedDist G ℓ v a = weightedDist G ℓ v b := by
                  apply le_antisymm
                  · calc weightedDist G ℓ v a
                        ≤ weightedDist G ℓ v b + weightedDist G ℓ b a :=
                          weightedDist_triangle G ℓ v b a
                      _ ≤ weightedDist G ℓ v b + ENNReal.ofReal (ℓ.len s(b, a)) :=
                          add_le_add le_rfl (weightedDist_le_adj ℓ hadj.symm)
                      _ = weightedDist G ℓ v b := by rw [Sym2.eq_swap, hlen_ab]; simp
                  · calc weightedDist G ℓ v b
                        ≤ weightedDist G ℓ v a + weightedDist G ℓ a b :=
                          weightedDist_triangle G ℓ v a b
                      _ ≤ weightedDist G ℓ v a + ENNReal.ofReal (ℓ.len s(a, b)) :=
                          add_le_add le_rfl (weightedDist_le_adj ℓ hadj)
                      _ = weightedDist G ℓ v a := by rw [hlen_ab]; simp
                simp only [mem_remBall_iff, hU_inv a b hadj, hd_eq]
              simp only [carveZero, List.mem_cons] at hS
              rcases hS with rfl | hS'
              · exact hS0_inv
              · refine ih (U \ remBall G ℓ U v R) ?_ S hS'
                intro a b hadj
                simp only [Finset.mem_sdiff, hU_inv a b hadj, hS0_inv a b hadj]
          intro S hS
          have hinv := hsame_comp Finset.univ T (fun _ _ _ => by simp) S hS
          rw [cutSize_eq_card_interedges, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro ⟨a, b⟩ hab
          rw [SimpleGraph.mem_interedges_iff, Finset.mem_compl] at hab
          exact hab.2.1 ((hinv a b hab.2.2).mp hab.1)
        have hsum0 : ((carveZero G ℓ R Finset.univ T).map fun S => (cutSize G S : ℝ)).sum = 0 := by
          apply List.sum_eq_zero
          intro x hx
          rcases List.mem_map.mp hx with ⟨S, hS, rfl⟩
          simp [hcut0 S hS]
        linarith
    · -- Main case: `ℓ.totalLength > 0` and `T.length ≥ 1`.
      have hW_pos : 0 < ℓ.totalLength := lt_of_le_of_ne ℓ.totalLength_nonneg (Ne.symm hW0)
      let σ : ℝ := ℓ.totalLength / (T.length : ℝ)
      have hσ_pos : 0 < σ := div_pos hW_pos hTR_pos
      -- Build clusters sequentially using `exists_ball_radius_cut_bound` with seed `σ`.
      have hbuild : ∀ (U : Finset V) (L : List V),
          ∃ Ss : List (Finset V),
            Ss.length = L.length ∧
            Ss.Pairwise Disjoint ∧
            (∀ S ∈ Ss, S ⊆ U) ∧
            (∀ (i : ℕ) (hi : i < L.length) (hi' : i < Ss.length),
              Ss[i]'hi' ⊆ ball G ℓ (L[i]'hi) (2 * R)) ∧
            (∀ v ∈ L, ∀ u ∈ U, u ∈ ball G ℓ v R → ∃ S ∈ Ss, u ∈ S) ∧
            ((remCutSum G U Ss : ℝ) ≤
              (Real.log ((T.length : ℝ) + 1) / R) *
                ((L.length : ℝ) * σ + ∑ e ∈ edgesIn G U, ℓ.len e)) := by
        intro U L
        induction L generalizing U with
        | nil =>
          refine ⟨[], rfl, List.Pairwise.nil, fun _ h => by simp at h,
            fun i hi _ => absurd hi (Nat.not_lt_zero i), fun _ h => by simp at h, ?_⟩
          simp only [remCutSum, List.length_nil, Nat.cast_zero, zero_mul, zero_add]
          apply mul_nonneg
          · apply div_nonneg _ hR.le
            exact Real.log_nonneg (by linarith)
          · exact Finset.sum_nonneg fun e _ => ℓ.nonneg e
        | cons v vs ih =>
          obtain ⟨r, _, hr_ge, hr_lt, hcut_step⟩ :=
            exists_ball_radius_cut_bound G ℓ U v hR hσ_pos
          let S := remBall G ℓ U v r
          obtain ⟨rest, hlen, hpw, hsub, hdiam, hcov, hrem_bound⟩ := ih (U \ S)
          refine ⟨S :: rest, by simp [hlen], ?_, ?_, ?_, ?_, ?_⟩
          · rw [List.pairwise_cons]
            exact ⟨fun X hX => Disjoint.mono_right (hsub X hX) Finset.disjoint_sdiff, hpw⟩
          · intro X hX
            rcases List.mem_cons.mp hX with rfl | hX'
            · exact remBall_subset_left G ℓ U v r
            · exact (hsub X hX').trans Finset.sdiff_subset
          · intro i hi hi'
            cases i with
            | zero =>
              simp only [List.getElem_cons_zero]
              exact (remBall_subset_ball G ℓ U v r).trans (ball_mono G ℓ v hr_lt.le)
            | succ j =>
              simp only [List.getElem_cons_succ]
              exact hdiam j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')
          · intro w hw u huU huball
            rcases List.mem_cons.mp hw with rfl | hw'
            · by_cases huS : u ∈ S
              · exact ⟨S, List.mem_cons_self .., huS⟩
              · exact absurd
                  (mem_remBall_iff.mpr ⟨huU, (mem_ball_iff.mp huball).trans
                    (ENNReal.ofReal_le_ofReal hr_ge)⟩) huS
            · by_cases huS : u ∈ S
              · exact ⟨S, List.mem_cons_self .., huS⟩
              · obtain ⟨X, hX, huX⟩ := hcov w hw' u (Finset.mem_sdiff.mpr ⟨huU, huS⟩) huball
                exact ⟨X, List.mem_cons_of_mem _ hX, huX⟩
          · -- Bound `log((σ + W_U)/σ) ≤ log(k + 1)` and combine with `touchWeight_add_rem_le`.
            have hWU_le : ∑ e ∈ edgesIn G U, ℓ.len e ≤ ℓ.totalLength := by
              rw [← sum_edgesIn_univ G ℓ]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => ℓ.nonneg e)
              intro e he
              simp only [edgesIn, Finset.mem_filter] at he ⊢
              exact ⟨he.1, fun _ _ => Finset.mem_univ _⟩
            have hlog_le :
                Real.log ((σ + ∑ e ∈ edgesIn G U, ℓ.len e) / σ) ≤
                  Real.log ((T.length : ℝ) + 1) := by
              apply Real.log_le_log
              · apply div_pos _ hσ_pos
                have hnn : 0 ≤ ∑ e ∈ edgesIn G U, ℓ.len e :=
                  Finset.sum_nonneg fun e _ => ℓ.nonneg e
                linarith
              · rw [div_le_iff₀ hσ_pos]
                have hmul : ((T.length : ℝ) + 1) * σ = ℓ.totalLength + σ := by
                  dsimp only [σ]
                  field_simp [hTR_pos.ne']
                linarith
            have hstep1 :
                (remCutSize G U S : ℝ) ≤
                  (Real.log ((T.length : ℝ) + 1) / R) * (σ + touchWeight G ℓ U S) := by
              calc (remCutSize G U S : ℝ)
                  ≤ (Real.log ((σ + ∑ e ∈ edgesIn G U, ℓ.len e) / σ) / R) *
                      (σ + touchWeight G ℓ U S) := hcut_step
                _ ≤ (Real.log ((T.length : ℝ) + 1) / R) * (σ + touchWeight G ℓ U S) := by
                    apply mul_le_mul_of_nonneg_right
                    · exact div_le_div_of_nonneg_right hlog_le hR.le
                    · linarith [touchWeight_nonneg G ℓ U S]
            have hlog_nn : 0 ≤ Real.log ((T.length : ℝ) + 1) / R :=
              div_nonneg (Real.log_nonneg (by linarith)) hR.le
            have htouch := touchWeight_add_rem_le G ℓ U S
            simp only [remCutSum, List.length_cons, Nat.cast_add, Nat.cast_one]
            calc (remCutSize G U S : ℝ) + (remCutSum G (U \ S) rest : ℝ)
                ≤ (Real.log ((T.length : ℝ) + 1) / R) * (σ + touchWeight G ℓ U S) +
                  (Real.log ((T.length : ℝ) + 1) / R) *
                    ((vs.length : ℝ) * σ + ∑ e ∈ edgesIn G (U \ S), ℓ.len e) :=
                  add_le_add hstep1 hrem_bound
              _ = (Real.log ((T.length : ℝ) + 1) / R) *
                    (((vs.length : ℝ) + 1) * σ +
                      (touchWeight G ℓ U S + ∑ e ∈ edgesIn G (U \ S), ℓ.len e)) := by ring
              _ ≤ (Real.log ((T.length : ℝ) + 1) / R) *
                    (((vs.length : ℝ) + 1) * σ + ∑ e ∈ edgesIn G U, ℓ.len e) :=
                  mul_le_mul_of_nonneg_left (by linarith) hlog_nn
      obtain ⟨Ss, hlen, hpw, _, hdiam, hcov, hrem⟩ := hbuild Finset.univ T
      refine ⟨Ss, hlen, hpw, hdiam, fun v hv u hu => hcov v hv u (Finset.mem_univ u) hu, ?_⟩
      simp only [hT0, ↓reduceIte]
      have htwo := sum_cutSize_le_two_mul_remCutSize G Ss hpw
      have htwoR :
          (Ss.map fun S => (cutSize G S : ℝ)).sum ≤ 2 * (remCutSum G Finset.univ Ss : ℝ) := by
        have hcast :
            (Ss.map fun S => (cutSize G S : ℝ)).sum =
              ((Ss.map fun S => cutSize G S).sum : ℝ) := by
          clear hlen hpw hdiam hcov hrem htwo
          induction Ss with
          | nil => simp
          | cons S rest ih => simp [ih]
        rw [hcast]
        exact_mod_cast htwo
      rw [sum_edgesIn_univ G ℓ] at hrem
      have hTσ : (T.length : ℝ) * σ = ℓ.totalLength := mul_div_cancel₀ _ hTR_pos.ne'
      rw [hTσ] at hrem
      have hlog_to_logb : Real.log ((T.length : ℝ) + 1) ≤ Real.logb 2 (2 * (T.length : ℝ)) := by
        have hlog2_le : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
          linarith
        have hk1 : (T.length : ℝ) + 1 ≤ 2 * (T.length : ℝ) := by
          have h1 : (1 : ℝ) ≤ (T.length : ℝ) := by exact_mod_cast hTpos
          linarith
        have hlog_mono : Real.log ((T.length : ℝ) + 1) ≤ Real.log (2 * (T.length : ℝ)) :=
          Real.log_le_log (by linarith) hk1
        have hlogb_eq : Real.log (2 * (T.length : ℝ)) =
            Real.log 2 * Real.logb 2 (2 * (T.length : ℝ)) := by
          rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne']
        have hlogb_nn : 0 ≤ Real.logb 2 (2 * (T.length : ℝ)) :=
          Real.logb_nonneg (by norm_num) (by
            have h1 : (1 : ℝ) ≤ (T.length : ℝ) := by exact_mod_cast hTpos
            linarith)
        calc Real.log ((T.length : ℝ) + 1)
            ≤ Real.log (2 * (T.length : ℝ)) := hlog_mono
          _ = Real.log 2 * Real.logb 2 (2 * (T.length : ℝ)) := hlogb_eq
          _ ≤ 1 * Real.logb 2 (2 * (T.length : ℝ)) :=
              mul_le_mul_of_nonneg_right hlog2_le hlogb_nn
          _ = Real.logb 2 (2 * (T.length : ℝ)) := one_mul _
      calc (Ss.map fun S => (cutSize G S : ℝ)).sum
          ≤ 2 * ((Real.log ((T.length : ℝ) + 1) / R) * (ℓ.totalLength + ℓ.totalLength)) := by
            linarith
        _ = 4 * Real.log ((T.length : ℝ) + 1) * (ℓ.totalLength / R) := by ring
        _ ≤ 4 * Real.logb 2 (2 * (T.length : ℝ)) * (ℓ.totalLength / R) := by
            have hWR : 0 ≤ ℓ.totalLength / R := div_nonneg ℓ.totalLength_nonneg hR.le
            nlinarith

/-- **Lemma 3.2 (`\label{lemma:clustering}`, Lemma 6 of Bansal et al.
2024)**: for any weighted graph `(G, ℓ)`, terminal finset `T ⊆ V`, and radius `R > 0`, there
exists a family of pairwise disjoint clusters `{S_v}_{v ∈ T}` satisfying:
1. **(Cut size)**: `∑_{v ∈ T} |δ_G(S_v)| ≤ 4 * log₂(2 |T|) * (∑_e ℓ_e) / R` (for `T.Nonempty`),
   and when `2 ≤ #T`, `∑_{v ∈ T} |δ_G(S_v)| ≤ 8 * log₂(|T|) * (∑_e ℓ_e) / R`,
2. **(Covering)**: `⋃_{v ∈ T} S_v ⊇ ⋃_{v ∈ T} B_ℓ(v, R)`,
3. **(Diameter)**: `S_v ⊆ B_ℓ(v, 2R)` for every `v ∈ T`. -/
theorem sparse_neighborhood_cover (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : EdgeLength G) (T : Finset V) {R : ℝ} (hR : 0 < R) :
    ∃ clusterOf : V → Finset V,
      (∀ u ∈ T, ∀ v ∈ T, u ≠ v → Disjoint (clusterOf u) (clusterOf v)) ∧
      (∀ v ∈ T, clusterOf v ⊆ ball G ℓ v (2 * R)) ∧
      (∀ v ∈ T, ball G ℓ v R ⊆ T.biUnion clusterOf) ∧
      (T.Nonempty →
        ∑ v ∈ T, (cutSize G (clusterOf v) : ℝ) ≤
          4 * Real.logb 2 (2 * (#T : ℝ)) * (ℓ.totalLength / R)) ∧
      (2 ≤ #T →
        ∑ v ∈ T, (cutSize G (clusterOf v) : ℝ) ≤
          8 * Real.logb 2 (#T : ℝ) * (ℓ.totalLength / R)) := by
  classical
  let L : List V := T.toList
  have hL_nodup : L.Nodup := Finset.nodup_toList T
  have hL_len : L.length = #T := Finset.length_toList T
  have hL_mem : ∀ v, v ∈ L ↔ v ∈ T := fun v => Finset.mem_toList
  obtain ⟨Ss, hlen, hpw, hdiam, hcov, hcut⟩ := sparse_neighborhood_cover_list G ℓ L hR
  -- Map each `v ∈ T` to `Ss[L.idxOf v]`.
  let clusterOf : V → Finset V := fun v =>
    if hv : v ∈ L then Ss[L.idxOf v]'(by rw [hlen]; exact List.idxOf_lt_length_iff.mpr hv)
    else ∅
  have hdisj : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → Disjoint (clusterOf u) (clusterOf v) := by
    intro u hu v hv huv
    have huL : u ∈ L := (hL_mem u).mpr hu
    have hvL : v ∈ L := (hL_mem v).mpr hv
    have hi : L.idxOf u < L.length := List.idxOf_lt_length_iff.mpr huL
    have hj : L.idxOf v < L.length := List.idxOf_lt_length_iff.mpr hvL
    have hne : L.idxOf u ≠ L.idxOf v := fun h => by
      have hu' : L[L.idxOf u]'hi = u := List.getElem_idxOf hi
      have hv' : L[L.idxOf v]'hj = v := List.getElem_idxOf hj
      exact huv (by rw [← hu', ← hv']; congr 1)
    simp only [clusterOf, huL, hvL, ↓reduceDIte]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hpw _ _ (by omega) (by omega) hlt
    · exact (List.pairwise_iff_getElem.mp hpw _ _ (by omega) (by omega) hgt).symm
  have hdiam' : ∀ v ∈ T, clusterOf v ⊆ ball G ℓ v (2 * R) := by
    intro v hv
    have hvL : v ∈ L := (hL_mem v).mpr hv
    have hi : L.idxOf v < L.length := List.idxOf_lt_length_iff.mpr hvL
    simp only [clusterOf, hvL, ↓reduceDIte]
    have hget : L[L.idxOf v]'hi = v := List.getElem_idxOf hi
    simpa [hget] using hdiam (L.idxOf v) hi (by omega)
  have hcov' : ∀ v ∈ T, ball G ℓ v R ⊆ T.biUnion clusterOf := by
    intro v hv u hu
    obtain ⟨S, hS, huS⟩ := hcov v ((hL_mem v).mpr hv) u hu
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hS
    have hiL : i < L.length := by omega
    let w := L[i]'hiL
    have hwL : w ∈ L := List.getElem_mem hiL
    have hidx : L.idxOf w = i := List.Nodup.idxOf_getElem hL_nodup i hiL
    refine Finset.mem_biUnion.mpr ⟨w, (hL_mem w).mp hwL, ?_⟩
    simp only [clusterOf, hwL, ↓reduceDIte, hidx]
    exact huS
  have hsum_eq :
      ∑ v ∈ T, (cutSize G (clusterOf v) : ℝ) = (Ss.map fun S => (cutSize G S : ℝ)).sum := by
    have hT_eq : T = L.toFinset := by
      ext v; simp [hL_mem]
    rw [hT_eq, List.sum_toFinset _ hL_nodup]
    congr 1
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simp only [List.getElem_map]
    have hiL : i < L.length := by simpa using h1
    have hwL : L[i]'hiL ∈ L := List.getElem_mem hiL
    have hidx : L.idxOf (L[i]'hiL) = i := List.Nodup.idxOf_getElem hL_nodup i hiL
    simp only [clusterOf, hwL, ↓reduceDIte, hidx]
  have hbound1 : T.Nonempty →
      ∑ v ∈ T, (cutSize G (clusterOf v) : ℝ) ≤
        4 * Real.logb 2 (2 * (#T : ℝ)) * (ℓ.totalLength / R) := by
    intro hne
    have hne0 : L.length ≠ 0 := by rw [hL_len]; exact Finset.card_ne_zero.mpr hne
    rw [hsum_eq]
    simpa [hne0, hL_len, hne.ne_empty] using hcut
  have hbound2 : 2 ≤ #T →
      ∑ v ∈ T, (cutSize G (clusterOf v) : ℝ) ≤
        8 * Real.logb 2 (#T : ℝ) * (ℓ.totalLength / R) := by
    intro hge2
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    have h1 := hbound1 hne
    have hT2 : (2 : ℝ) ≤ (#T : ℝ) := by exact_mod_cast hge2
    have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (#T : ℝ) := by
      rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hT2
    have hlog2T : Real.logb 2 (2 * (#T : ℝ)) ≤ 2 * Real.logb 2 (#T : ℝ) := by
      rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
      linarith
    have hWR : 0 ≤ ℓ.totalLength / R := div_nonneg ℓ.totalLength_nonneg hR.le
    calc ∑ v ∈ T, (cutSize G (clusterOf v) : ℝ)
        ≤ 4 * Real.logb 2 (2 * (#T : ℝ)) * (ℓ.totalLength / R) := h1
      _ ≤ 4 * (2 * Real.logb 2 (#T : ℝ)) * (ℓ.totalLength / R) := by nlinarith
      _ = 8 * Real.logb 2 (#T : ℝ) * (ℓ.totalLength / R) := by ring
  exact ⟨clusterOf, hdisj, hdiam', hcov', hbound1, hbound2⟩

end Clustering

end Papers.arxiv_2602_15015
