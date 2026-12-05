module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Nir Petruschka,
   "Towards Lower Bounds for Geometric Spanners in High Dimension", arXiv:2608.08706,
   https://arxiv.org/abs/2608.08706. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2608_08706.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy Spanner Lower Bound in High Dimension (`arXiv:2608.08706`, Appendix B / Theorem B.1)

This module formalizes **Appendix B** (`main.tex:692-710`):

* `greedySpannerStep`, `greedySpanner`, `IsValidGreedyOrder`:
  The classical greedy `t`-spanner algorithm (`[ADDJS93]`, `main.tex:696`), together with
  `greedySpanner_isGeometricSpanner` verifying that every valid ordering produces a genuine
  geometric `t`-spanner.
* `HasGirthGt`, `maxGirthEdges`:
  Simple graphs of girth strictly greater than `g` and the extremal edge count `|E(G_{n,t})|`.
* `stdBasisLp`:
  The standard basis vectors `e_1, …, e_n ∈ ℓ_p^n` (`1 ≤ p ≤ ∞`), verified equidistant with
  explicit positive distance `c_p > 0` (`dist_stdBasisLp_eq`).
* **Theorem B.1** (`greedy_spanner_lower_bound_of_girth`, `greedy_spanner_not_optimal`,
  `main.tex:700-710`):
  For every `1 ≤ p ≤ ∞`, `n : ℕ`, and `t ≥ 1`, there exists a valid nondecreasing-weight ordering
  of the pairs of `{e_1, …, e_n} ⊂ ℓ_p^n` for which the greedy `t`-spanner outputs a `t`-spanner
  with at least `maxGirthEdges n (⌊t⌋₊ + 1)` edges.
* **Classical Greedy Spanner Girth & Moore Upper Bound** (`greedySpanner_hasGirthGt`,
  `edgeSet_ncard_le_moore`, `exists_greedy_spanner_moore`):
  Every finite metric space `Y` admits a greedy `(2 ⌈t⌉₊ + 1)`-spanner with at most
  `2 |Y|^{1 + 1 / t}` edges for every `t ≥ 1`.
-/

public section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2608_08706

/-! ### 1. The Greedy Spanner Algorithm -/

section GreedyAlgorithm

/-- One step of the greedy `t`-spanner algorithm (`main.tex:696`): given current graph `H` and
candidate pair `(u, v)`, add edge `{u, v}` whenever `u ≠ v` and every walk between `u` and `v` in
`H` has weight strictly greater than `t * w u v` (in particular whenever `u` and `v` are
disconnected in `H`). -/
noncomputable def greedySpannerStep {V : Type*} (w : V → V → ℝ) (t : ℝ)
    (H : SimpleGraph V) (e : V × V) : SimpleGraph V := by
  classical
  exact if e.1 ≠ e.2 ∧ ∀ p : H.Walk e.1 e.2, t * w e.1 e.2 < walkWeight w p then
    H ⊔ SimpleGraph.fromEdgeSet {s(e.1, e.2)}
  else H

/-- Greedy `t`-spanner constructed by starting from the empty graph `⊥` and scanning `order`
sequentially (`main.tex:696`). -/
noncomputable def greedySpanner {V : Type*} (w : V → V → ℝ) (t : ℝ)
    (order : List (V × V)) : SimpleGraph V :=
  order.foldl (greedySpannerStep w t) ⊥

/-- A valid edge-examination ordering for the greedy spanner on complete weighted graph `(V, w)`:
all listed pairs are distinct vertices, sorted in nondecreasing order of `w`, and covering every
unordered pair `{u, v}` (`u ≠ v`). -/
def IsValidGreedyOrder {V : Type*} (w : V → V → ℝ) (order : List (V × V)) : Prop :=
  (∀ e ∈ order, e.1 ≠ e.2) ∧
  order.Pairwise (fun e₁ e₂ ↦ w e₁.1 e₁.2 ≤ w e₂.1 e₂.2) ∧
  (∀ u v : V, u ≠ v → (u, v) ∈ order ∨ (v, u) ∈ order)

theorem isValidGreedyOrder_iff {V : Type*} {w : V → V → ℝ} {order : List (V × V)} :
    IsValidGreedyOrder w order ↔
      (∀ e ∈ order, e.1 ≠ e.2) ∧
      order.Pairwise (fun e₁ e₂ ↦ w e₁.1 e₁.2 ≤ w e₂.1 e₂.2) ∧
      (∀ u v : V, u ≠ v → (u, v) ∈ order ∨ (v, u) ∈ order) := by
  rw [IsValidGreedyOrder]

lemma le_greedySpannerStep {V : Type*} (w : V → V → ℝ) (t : ℝ)
    (H : SimpleGraph V) (e : V × V) : H ≤ greedySpannerStep w t H e := by
  classical
  dsimp only [greedySpannerStep]
  split_ifs
  · exact le_sup_left
  · exact le_rfl

lemma le_foldl_greedySpannerStep {V : Type*} (w : V → V → ℝ) (t : ℝ)
    (order : List (V × V)) (H : SimpleGraph V) :
    H ≤ order.foldl (greedySpannerStep w t) H := by
  induction order generalizing H with
  | nil => exact le_rfl
  | cons e rest ih =>
    exact (le_greedySpannerStep w t H e).trans (ih _)

private lemma exists_walk_foldl_greedySpannerStep {X : Type*} [PseudoMetricSpace X]
    {t : ℝ} (ht : 1 ≤ t) (order : List (X × X)) (H : SimpleGraph X)
    {u v : X} (huv : u ≠ v) (hmem : (u, v) ∈ order) :
    ∃ p : (order.foldl (greedySpannerStep dist t) H).Walk u v,
      walkWeight dist p ≤ t * dist u v := by
  classical
  induction order generalizing H with
  | nil => simp at hmem
  | cons e rest ih =>
    simp only [List.mem_cons] at hmem
    simp only [List.foldl_cons]
    rcases hmem with rfl | hrest
    · have hH1_le : greedySpannerStep dist t H (u, v) ≤
          rest.foldl (greedySpannerStep dist t) (greedySpannerStep dist t H (u, v)) :=
        le_foldl_greedySpannerStep dist t rest _
      by_cases hcond : ∀ p : H.Walk u v, t * dist u v < walkWeight dist p
      · have hstep : greedySpannerStep dist t H (u, v) =
            H ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := by
          dsimp only [greedySpannerStep]
          split_ifs with h
          · rfl
          · exact (h ⟨huv, hcond⟩).elim
        have hadj1 : (greedySpannerStep dist t H (u, v)).Adj u v := by
          rw [hstep]
          exact Or.inr ⟨Set.mem_singleton _, huv⟩
        refine ⟨SimpleGraph.Walk.cons (hH1_le hadj1) .nil, ?_⟩
        simp only [walkWeight_cons, walkWeight_nil, add_zero]
        have hnn : 0 ≤ dist u v := dist_nonneg
        nlinarith only [ht, hnn]
      · push Not at hcond
        obtain ⟨p, hpw⟩ := hcond
        have hH_le :
            H ≤ rest.foldl (greedySpannerStep dist t) (greedySpannerStep dist t H (u, v)) :=
          (le_greedySpannerStep dist t H (u, v)).trans hH1_le
        exact ⟨p.mapLe hH_le, by rwa [walkWeight_mapLe]⟩
    · exact ih (greedySpannerStep dist t H e) hrest

/-- Every valid ordering produces a genuine geometric `t`-spanner for `t ≥ 1`. -/
theorem greedySpanner_isGeometricSpanner {X : Type*} [PseudoMetricSpace X]
    {t : ℝ} (ht : 1 ≤ t) {order : List (X × X)} (hord : IsValidGreedyOrder dist order) :
    IsGeometricSpanner (greedySpanner dist t order) t := by
  rw [isGeometricSpanner_iff_walk]
  intro u v
  by_cases huv : u = v
  · subst huv
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  · rcases (isValidGreedyOrder_iff.mp hord).2.2 u v huv with h1 | h2
    · exact exists_walk_foldl_greedySpannerStep ht order ⊥ huv h1
    · obtain ⟨p, hpw⟩ := exists_walk_foldl_greedySpannerStep ht order ⊥ (Ne.symm huv) h2
      dsimp only [greedySpanner]
      refine ⟨p.reverse, ?_⟩
      rw [walkWeight_reverse (fun _ _ ↦ dist_comm _ _), dist_comm]
      exact hpw

end GreedyAlgorithm

/-! ### 2. High-Girth Extremal Graphs -/

section HighGirth

/-- A simple graph has girth strictly greater than `g` if every simple cycle has length `> g`. -/
def HasGirthGt {V : Type*} (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ (u : V) (p : G.Walk u u), p.IsCycle → g < p.length

theorem hasGirthGt_iff {V : Type*} {G : SimpleGraph V} {g : ℕ} :
    HasGirthGt G g ↔ ∀ (u : V) (p : G.Walk u u), p.IsCycle → g < p.length := by
  rw [HasGirthGt]

lemma hasGirthGt_bot {V : Type*} (g : ℕ) : HasGirthGt (⊥ : SimpleGraph V) g := by
  rw [hasGirthGt_iff]
  intro u p hp
  cases p with
  | nil => exact (hp.ne_nil rfl).elim
  | cons hadj _ => exact False.elim hadj

/-- Extremal edge count `|E(G_{n,g})|`: maximum number of edges among `n`-vertex simple graphs of
girth strictly greater than `g` (`main.tex:698`). -/
noncomputable def maxGirthEdges (n g : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun H : SimpleGraph (Fin n) ↦ HasGirthGt H g).sup
    fun H ↦ H.edgeSet.ncard

lemma edgeSet_ncard_le_maxGirthEdges {n g : ℕ} {G : SimpleGraph (Fin n)}
    (hG : HasGirthGt G g) : G.edgeSet.ncard ≤ maxGirthEdges n g := by
  classical
  dsimp only [maxGirthEdges]
  exact Finset.le_sup (f := fun H : SimpleGraph (Fin n) ↦ H.edgeSet.ncard)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ G, hG⟩)

/-- There exists an `n`-vertex simple graph of girth strictly greater than `g` achieving
`maxGirthEdges n g` edges. -/
theorem exists_graph_hasGirthGt_edgeSet_ncard_eq (n g : ℕ) :
    ∃ G : SimpleGraph (Fin n), HasGirthGt G g ∧ G.edgeSet.ncard = maxGirthEdges n g := by
  classical
  let S : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter fun H : SimpleGraph (Fin n) ↦ HasGirthGt H g
  have hSne : S.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hasGirthGt_bot g⟩⟩
  obtain ⟨G, hGS, hGmax⟩ :=
    Finset.exists_max_image S (fun H : SimpleGraph (Fin n) ↦ H.edgeSet.ncard) hSne
  have hGg : HasGirthGt G g := (Finset.mem_filter.mp hGS).2
  refine ⟨G, hGg, le_antisymm (edgeSet_ncard_le_maxGirthEdges hGg) ?_⟩
  dsimp only [maxGirthEdges]
  exact Finset.sup_le fun H hH ↦ hGmax H hH

end HighGirth

/-! ### 3. Standard Basis Vectors in `ℓ_p^n` (`1 ≤ p ≤ ∞`) -/

section StandardBasisLp

/-- The `i`-th standard basis vector `e_i ∈ ℓ_p^n` (`1 ≤ p ≤ ∞`). -/
noncomputable def stdBasisLp (p : ℝ≥0∞) (n : ℕ) (i : Fin n) :
    PiLp p (fun _ : Fin n ↦ ℝ) :=
  PiLp.single p i (1 : ℝ)

/-- Pairwise distance between distinct standard basis vectors `e_i, e_j ∈ ℓ_p^n` (`1 ≤ p ≤ ∞`) is
a single positive constant `c_p > 0` (`2^{1/p}` for `1 ≤ p < ∞`, and `1` for `p = ∞`). -/
theorem dist_stdBasisLp_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ) :
    ∃ c > (0 : ℝ), ∀ i j : Fin n, i ≠ j →
      dist (stdBasisLp p n i) (stdBasisLp p n j) = c := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    refine ⟨1, by norm_num, fun i j hij ↦ ?_⟩
    rw [dist_eq_norm, PiLp.norm_eq_ciSup]
    have hcoord : ∀ k : Fin n,
        ‖(stdBasisLp ⊤ n i - stdBasisLp ⊤ n j) k‖ =
          if k = i ∨ k = j then (1 : ℝ) else 0 := fun k ↦ by
      simp only [PiLp.sub_apply, stdBasisLp, PiLp.single_apply, Real.norm_eq_abs]
      by_cases hki : k = i
      · subst hki; simp [hij]
      · by_cases hkj : k = j
        · subst hkj; simp [Ne.symm hij]
        · simp [hki, hkj]
    have : Nonempty (Fin n) := ⟨i⟩
    refine le_antisymm (ciSup_le fun k ↦ ?_) ?_
    · rw [hcoord k]; split_ifs <;> norm_num
    · have hle := le_ciSup (f := fun k : Fin n ↦ ‖(stdBasisLp ⊤ n i - stdBasisLp ⊤ n j) k‖)
        (Set.finite_range _).bddAbove i
      rw [hcoord i] at hle
      simpa using hle
  · have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
    have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)) hp_top
    refine ⟨(2 : ℝ) ^ (1 / p.toReal), by positivity, fun i j hij ↦ ?_⟩
    rw [dist_eq_norm, PiLp.norm_eq_sum hp_pos]
    have hsum : ∑ k : Fin n, ‖(stdBasisLp p n i - stdBasisLp p n j) k‖ ^ p.toReal = 2 := by
      have hterm : ∀ k : Fin n,
          ‖(stdBasisLp p n i - stdBasisLp p n j) k‖ ^ p.toReal =
            if k = i ∨ k = j then (1 : ℝ) else 0 := fun k ↦ by
        simp only [PiLp.sub_apply, stdBasisLp, PiLp.single_apply, Real.norm_eq_abs]
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j
          · subst hkj; simp [Ne.symm hij]
          · simp [hki, hkj, Real.zero_rpow hp_pos.ne']
      simp_rw [hterm]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
          (if k = i ∨ k = j then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hki, hkj]
      simp [hrest]
      norm_num
    rw [hsum]

lemma stdBasisLp_injective {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ) :
    Function.Injective (stdBasisLp p n) := by
  obtain ⟨c, hc, hdist⟩ := dist_stdBasisLp_eq (p := p) n
  intro i j hEq
  by_contra hij
  have h1 := hdist i j hij
  rw [hEq, dist_self] at h1
  linarith

end StandardBasisLp

/-! ### 4. Theorem B.1: Greedy Spanner Lower Bound via High-Girth Graphs -/

section GreedyLowerBound

private lemma foldl_greedySpannerStep_eq_of_high_girth {V : Type*} [PseudoMetricSpace V]
    {c t : ℝ} (hc : 0 < c)
    (hequidist : ∀ u v : V, u ≠ v → dist u v = c)
    (G : SimpleGraph V) (hG : HasGirthGt G (⌊t⌋₊ + 1)) :
    ∀ (L : List (V × V)) (H : SimpleGraph V),
      H ≤ G →
      (∀ e ∈ L, G.Adj e.1 e.2) →
      (∀ e ∈ L, ¬ H.Adj e.1 e.2) →
      L.Pairwise (fun e₁ e₂ ↦ s(e₁.1, e₁.2) ≠ s(e₂.1, e₂.2)) →
      let H' := L.foldl (greedySpannerStep dist t) H
      H' ≤ G ∧ ∀ e ∈ L, H'.Adj e.1 e.2 := by
  classical
  intro L
  induction L with
  | nil =>
    intro H hHG _ _ _
    exact ⟨hHG, fun _ h ↦ by simp at h⟩
  | cons e rest ih =>
    intro H hHG hLG hHnot hpw
    have heG : G.Adj e.1 e.2 := hLG e (by simp)
    have he_ne : e.1 ≠ e.2 := G.ne_of_adj heG
    have he_notH : ¬ H.Adj e.1 e.2 := hHnot e (by simp)
    -- No walk in `H` between `e.1` and `e.2` can have weight `≤ t * dist e.1 e.2`.
    have hno_short : ∀ p : H.Walk e.1 e.2, t * dist e.1 e.2 < walkWeight dist p := by
      intro p
      by_contra hle
      push Not at hle
      obtain ⟨q, hqpath, -, hqw⟩ :=
        exists_isPath_le_of_walk (fun (a b : V) ↦ dist_nonneg (x := a) (y := b)) p
      have hq_dist : walkWeight (dist : V → V → ℝ) q = (q.length : ℝ) * c := by
        have hconst : ∀ {a b : V} (r : H.Walk a b),
            walkWeight (dist : V → V → ℝ) r = walkWeight (G := H) (fun _ _ ↦ c) r := by
          intro a b r
          induction r with
          | nil => simp
          | cons hadj r' ihr =>
            simp only [walkWeight_cons, hequidist _ _ (H.ne_of_adj hadj), ihr]
        rw [hconst q, walkWeight_const]
      have hq_le_t : (q.length : ℝ) ≤ t := by
        rw [hq_dist] at hqw
        rw [hequidist e.1 e.2 he_ne] at hle
        nlinarith only [hqw, hle, hc]
      have hq_len_le : q.length ≤ ⌊t⌋₊ := Nat.le_floor hq_le_t
      -- Lift `q` to `G` and close it with edge `{e.2, e.1}` to form a short cycle in `G`.
      let qG : G.Walk e.1 e.2 := q.mapLe hHG
      have hqG_path : qG.IsPath := by
        refine SimpleGraph.Walk.IsPath.mk' ?_
        simpa [qG, SimpleGraph.Walk.mapLe, SimpleGraph.Walk.support_map] using hqpath.support_nodup
      have he_not_edges : s(e.2, e.1) ∉ qG.edges := by
        intro hmem
        have hmem_q : s(e.2, e.1) ∈ q.edges := by
          simpa [qG, SimpleGraph.Walk.mapLe, SimpleGraph.Walk.edges_map] using hmem
        have hadj_H : H.Adj e.2 e.1 := q.adj_of_mem_edges hmem_q
        exact he_notH hadj_H.symm
      let cyc : G.Walk e.2 e.2 := SimpleGraph.Walk.cons heG.symm qG
      have hcyc : cyc.IsCycle :=
        (SimpleGraph.Walk.cons_isCycle_iff qG heG.symm).mpr ⟨hqG_path, he_not_edges⟩
      have hgt := (hasGirthGt_iff.mp hG) e.2 cyc hcyc
      have hlen_cyc : cyc.length = q.length + 1 := by
        simp [cyc, qG]
      omega
    -- Therefore `greedySpannerStep` adds `{e.1, e.2}` to `H`.
    let H₁ : SimpleGraph V := H ⊔ SimpleGraph.fromEdgeSet {s(e.1, e.2)}
    have hstep_eq : greedySpannerStep dist t H e = H₁ := by
      dsimp only [greedySpannerStep]
      split_ifs with h
      · rfl
      · exact (h ⟨he_ne, hno_short⟩).elim
    have hH₁_le_G : H₁ ≤ G := by
      refine sup_le hHG ?_
      intro u v huv
      rcases huv with ⟨hmem, hne⟩
      change s(u, v) ∈ ({s(e.1, e.2)} : Set (Sym2 V)) at hmem
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact heG
      · exact heG.symm
    have hH₁_not : ∀ e' ∈ rest, ¬ H₁.Adj e'.1 e'.2 := by
      intro e' he' hadj
      rcases hadj with hHadj | ⟨hmem, -⟩
      · exact hHnot e' (by simp [he']) hHadj
      · change s(e'.1, e'.2) ∈ ({s(e.1, e.2)} : Set (Sym2 V)) at hmem
        rw [Set.mem_singleton_iff] at hmem
        exact (List.pairwise_cons.mp hpw).1 e' he' hmem.symm
    obtain ⟨hfinal_le, hfinal_rest⟩ := ih H₁ hH₁_le_G
      (fun e' he' ↦ hLG e' (by simp [he'])) hH₁_not (List.pairwise_cons.mp hpw).2
    rw [List.foldl_cons, hstep_eq]
    refine ⟨hfinal_le, fun e' he' ↦ ?_⟩
    simp only [List.mem_cons] at he'
    rcases he' with rfl | hrest'
    · exact le_foldl_greedySpannerStep dist t rest H₁ (Or.inr ⟨Set.mem_singleton _, he_ne⟩)
    · exact hfinal_rest e' hrest'

/-- **Theorem B.1 (Arbitrary High-Girth Graph Form)** (`main.tex:698-710`):
For every `1 ≤ p ≤ ∞`, `n : ℕ`, `t ≥ 1`, and every `n`-vertex simple graph `G` of girth strictly
greater than `⌊t⌋₊ + 1`, on the standard-basis point set `X = {e_1, …, e_n} ⊂ ℓ_p^n` there exists
a valid nondecreasing-weight ordering `order` for which the greedy `t`-spanner is a genuine
`t`-spanner containing at least `|E(G)|` edges. -/
theorem greedy_spanner_lower_bound_of_girth {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n : ℕ} {t : ℝ} (ht : 1 ≤ t)
    (G : SimpleGraph (Fin n)) (hG : HasGirthGt G (⌊t⌋₊ + 1)) :
    let X : Finset (PiLp p (fun _ : Fin n ↦ ℝ)) := Finset.univ.image (stdBasisLp p n)
    ∃ order : List (X × X),
      IsValidGreedyOrder dist order ∧
      IsGeometricSpanner (greedySpanner dist t order) t ∧
      G.edgeSet.ncard ≤ (greedySpanner dist t order).edgeSet.ncard := by
  classical
  intro X
  obtain ⟨c, hc, hdist⟩ := dist_stdBasisLp_eq (p := p) n
  have hinj : Function.Injective (stdBasisLp p n) := stdBasisLp_injective n
  let emb : Fin n ≃ X :=
    Equiv.ofBijective (fun i ↦ ⟨stdBasisLp p n i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      ⟨fun i j h ↦ hinj (congrArg Subtype.val h), fun ⟨v, hv⟩ ↦ by
        rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩
        exact ⟨i, rfl⟩⟩
  have hequidist : ∀ u v : X, u ≠ v → dist u v = c := fun u v huv ↦ by
    have hne : emb.symm u ≠ emb.symm v := fun h ↦ huv (emb.symm.injective h)
    have hu : stdBasisLp p n (emb.symm u) = u.val := congrArg Subtype.val (emb.apply_symm_apply u)
    have hv : stdBasisLp p n (emb.symm v) = v.val := congrArg Subtype.val (emb.apply_symm_apply v)
    change dist u.val v.val = c
    rw [← hu, ← hv]
    exact hdist _ _ hne
  -- Transport `G` onto `X` via `emb`.
  let GX : SimpleGraph X := SimpleGraph.comap emb.symm G
  have hGX_girth : HasGirthGt GX (⌊t⌋₊ + 1) := by
    rw [hasGirthGt_iff]
    intro u cyc hcyc
    let f : GX →g G := ⟨emb.symm, fun h ↦ h⟩
    have hmap : (cyc.map f).IsCycle :=
      hcyc.map (show Function.Injective f from emb.symm.injective)
    have hgt := (hasGirthGt_iff.mp hG) (emb.symm u) (cyc.map f) hmap
    simpa [SimpleGraph.Walk.length_map] using hgt
  -- Build a deduplicated list `L₁` of edges of `GX` (one orientation per unordered edge).
  let edgePairs : Finset (X × X) :=
    (Finset.univ.product Finset.univ).filter fun q : X × X ↦
      (emb.symm q.1).val < (emb.symm q.2).val ∧ GX.Adj q.1 q.2
  let restPairs : Finset (X × X) :=
    (Finset.univ.product Finset.univ).filter fun q : X × X ↦
      (emb.symm q.1).val < (emb.symm q.2).val ∧ ¬ GX.Adj q.1 q.2
  let L₁ : List (X × X) := edgePairs.toList
  let L₂ : List (X × X) := restPairs.toList
  let order : List (X × X) := L₁ ++ L₂
  have hL₁_adj : ∀ e ∈ L₁, GX.Adj e.1 e.2 := fun e he ↦
    (Finset.mem_filter.mp (Finset.mem_toList.mp he)).2.2
  have hL₁_pw : L₁.Pairwise (fun e₁ e₂ ↦ s(e₁.1, e₁.2) ≠ s(e₂.1, e₂.2)) := by
    have hnd : L₁.Nodup := Finset.nodup_toList edgePairs
    refine hnd.pairwise_of_forall_ne fun e₁ he₁ e₂ he₂ hne hEq ↦ hne ?_
    have h1 := (Finset.mem_filter.mp (Finset.mem_toList.mp he₁)).2.1
    have h2 := (Finset.mem_filter.mp (Finset.mem_toList.mp he₂)).2.1
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h11, h22⟩ | ⟨h12, h21⟩
    · exact Prod.ext h11 h22
    · rw [h12, h21] at h1; omega
  have horder_ne : ∀ e ∈ order, e.1 ≠ e.2 := by
    intro e he
    simp only [order, List.mem_append, L₁, L₂, Finset.mem_toList, edgePairs, restPairs,
      Finset.mem_filter] at he
    have hlt : (emb.symm e.1).val < (emb.symm e.2).val := by
      rcases he with ⟨-, hlt, -⟩ | ⟨-, hlt, -⟩ <;> exact hlt
    intro hEq
    rw [hEq] at hlt
    exact lt_irrefl _ hlt
  have hvalid : IsValidGreedyOrder dist order := by
    rw [isValidGreedyOrder_iff]
    refine ⟨horder_ne, ?_, ?_⟩
    · refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
      rw [hequidist _ _ (horder_ne _ (List.getElem_mem hi)),
        hequidist _ _ (horder_ne _ (List.getElem_mem hj))]
    · intro u v huv
      have hne : emb.symm u ≠ emb.symm v := fun h ↦ huv (emb.symm.injective h)
      have hlt_or : (emb.symm u).val < (emb.symm v).val ∨ (emb.symm v).val < (emb.symm u).val :=
        lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h))
      rcases hlt_or with hlt | hlt
      · left
        by_cases hadj : GX.Adj u v
        · exact List.mem_append_left _ (Finset.mem_toList.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt, hadj⟩))
        · exact List.mem_append_right _ (Finset.mem_toList.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt, hadj⟩))
      · right
        by_cases hadj : GX.Adj v u
        · exact List.mem_append_left _ (Finset.mem_toList.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt, hadj⟩))
        · exact List.mem_append_right _ (Finset.mem_toList.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt, hadj⟩))
  -- Every edge of `GX` is added during the prefix `L₁`.
  obtain ⟨-, hmid_adj⟩ := foldl_greedySpannerStep_eq_of_high_girth hc hequidist GX hGX_girth
    L₁ ⊥ bot_le hL₁_adj (fun _ _ h ↦ h) hL₁_pw
  have hGX_le : GX ≤ greedySpanner dist t order := by
    intro u v huv
    have hne : u ≠ v := GX.ne_of_adj huv
    have hne' : emb.symm u ≠ emb.symm v := fun h ↦ hne (emb.symm.injective h)
    have hmid_le : L₁.foldl (greedySpannerStep dist t) ⊥ ≤ greedySpanner dist t order := by
      dsimp only [greedySpanner, order]
      rw [List.foldl_append]
      exact le_foldl_greedySpannerStep dist t L₂ _
    rcases lt_or_gt_of_ne (fun h ↦ hne' (Fin.ext h)) with hlt | hlt
    · have hmem : (u, v) ∈ L₁ := Finset.mem_toList.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt, huv⟩)
      exact hmid_le (hmid_adj (u, v) hmem)
    · have hmem : (v, u) ∈ L₁ := Finset.mem_toList.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt, huv.symm⟩)
      exact (hmid_le (hmid_adj (v, u) hmem)).symm
  have hcard_eq : G.edgeSet.ncard = GX.edgeSet.ncard := by
    let eSym : Sym2 (Fin n) ≃ Sym2 X :=
      { toFun := Sym2.map emb
        invFun := Sym2.map emb.symm
        left_inv := fun s ↦ by
          induction s using Sym2.ind with
          | _ a b => change s(emb.symm (emb a), emb.symm (emb b)) = s(a, b); simp
        right_inv := fun s ↦ by
          induction s using Sym2.ind with
          | _ a b => change s(emb (emb.symm a), emb (emb.symm b)) = s(a, b); simp }
    have hImg : eSym '' G.edgeSet = GX.edgeSet := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Set.mem_image, SimpleGraph.mem_edgeSet, eSym]
        constructor
        · rintro ⟨e', he', hEq⟩
          induction e' using Sym2.ind with
          | _ i j =>
            simp only [SimpleGraph.mem_edgeSet] at he'
            change s(emb i, emb j) = s(u, v) at hEq
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simpa [GX] using he'
            · simpa [GX] using he'.symm
        · intro huv
          refine ⟨s(emb.symm u, emb.symm v), huv, ?_⟩
          change s(emb (emb.symm u), emb (emb.symm v)) = s(u, v)
          simp
    rw [← hImg, Set.ncard_image_of_injective _ eSym.injective]
  refine ⟨order, hvalid, greedySpanner_isGeometricSpanner ht hvalid, ?_⟩
  rw [hcard_eq]
  exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hGX_le) (Set.toFinite _)

/-- **Theorem B.1** (`main.tex:700-710`):
For every `1 ≤ p ≤ ∞`, `n : ℕ`, and `t ≥ 1`, on the standard basis vectors
`{e_1, …, e_n} ⊂ ℓ_p^n`, there exists a valid ordering for which the greedy `t`-spanner outputs
a `t`-spanner with at least `maxGirthEdges n (⌊t⌋₊ + 1)` edges. -/
theorem greedy_spanner_not_optimal {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n : ℕ} {t : ℝ} (ht : 1 ≤ t) :
    let X : Finset (PiLp p (fun _ : Fin n ↦ ℝ)) := Finset.univ.image (stdBasisLp p n)
    ∃ order : List (X × X),
      IsValidGreedyOrder dist order ∧
      IsGeometricSpanner (greedySpanner dist t order) t ∧
      maxGirthEdges n (⌊t⌋₊ + 1) ≤ (greedySpanner dist t order).edgeSet.ncard := by
  obtain ⟨G, hG, hGcard⟩ := exists_graph_hasGirthGt_edgeSet_ncard_eq n (⌊t⌋₊ + 1)
  have hres := greedy_spanner_lower_bound_of_girth (p := p) ht G hG
  rwa [hGcard] at hres

/-- Non-vacuity witness for **Theorem B.1** on `n = 4`, `p = 2`, `t = 2`: the `4`-cycle `C_4` has
girth `4 > ⌊2⌋₊ + 1 = 3` and `4` edges, so `greedy_spanner_not_optimal` produces a greedy
`2`-spanner on `{e_1, …, e_4} ⊂ ℓ_2^4` with at least `4` edges. -/
theorem nonvacuity_greedy_spanner :
    let X : Finset (PiLp (2 : ℝ≥0∞) (fun _ : Fin 4 ↦ ℝ)) :=
      Finset.univ.image (stdBasisLp 2 4)
    ∃ order : List (X × X),
      IsValidGreedyOrder dist order ∧
      IsGeometricSpanner (greedySpanner dist 2 order) 2 ∧
      4 ≤ (greedySpanner dist 2 order).edgeSet.ncard := by
  intro X
  obtain ⟨order, hvalid, hspan, hcard⟩ :=
    greedy_spanner_not_optimal (p := 2) (n := 4) (by norm_num : (1 : ℝ) ≤ 2)
  refine ⟨order, hvalid, hspan, le_trans ?_ hcard⟩
  -- The 4-cycle `0 - 1 - 2 - 3 - 0` has girth `4 > 3` and `4` edges.
  let C4 : SimpleGraph (Fin 4) :=
    { Adj := fun i j ↦ (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val
      symm := ⟨fun _ _ h ↦ Or.symm h⟩
      loopless := ⟨fun i h ↦ by rcases h with h | h <;> omega⟩ }
  have hC4_girth : HasGirthGt C4 (⌊(2 : ℝ)⌋₊ + 1) := by
    rw [hasGirthGt_iff]
    have hfl : ⌊(2 : ℝ)⌋₊ + 1 = 3 := by norm_num
    rw [hfl]
    intro u cyc hcyc
    have hlen3 : 3 ≤ cyc.length := hcyc.three_le_length
    by_contra hle
    have hlen_eq : cyc.length = 3 := by omega
    cases cyc with
    | nil => simp at hlen_eq
    | @cons _ b _ h1 p1 =>
      cases p1 with
      | nil => simp at hlen_eq
      | @cons _ c _ h2 p2 =>
        cases p2 with
        | nil => simp at hlen_eq
        | @cons _ d _ h3 p3 =>
          cases p3 with
          | nil =>
            dsimp only [C4] at h1 h2 h3
            omega
          | cons _ _ => simp at hlen_eq
  have hC4_card : 4 ≤ C4.edgeSet.ncard := by
    have hsub : ({s((0 : Fin 4), 1), s(1, 2), s(2, 3), s(3, 0)} : Finset (Sym2 (Fin 4))) ⊆
        C4.edgeFinset := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rw [SimpleGraph.mem_edgeFinset]
      rcases he with rfl | rfl | rfl | rfl <;> simp [C4]
    have hcard4 : ({s((0 : Fin 4), 1), s(1, 2), s(2, 3), s(3, 0)} : Finset (Sym2 (Fin 4))).card =
        4 := by
      decide
    have hle := Finset.card_le_card hsub
    rw [hcard4] at hle
    rwa [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  exact hC4_card.trans (edgeSet_ncard_le_maxGirthEdges hC4_girth)

end GreedyLowerBound

/-! ### 5. Classical Greedy Spanner Girth & Moore Upper Bound (`[ADDJS93]`) -/

section GreedyMooreUpperBound

private lemma comap_equiv_edgeSet_ncard' {α β : Type*}
    (e : α ≃ β) (G : SimpleGraph β) :
    (SimpleGraph.comap e G).edgeSet.ncard = G.edgeSet.ncard := by
  let eSym : Sym2 α ≃ Sym2 β :=
    { toFun := Sym2.map e
      invFun := Sym2.map e.symm
      left_inv := fun s ↦ by
        induction s using Sym2.ind with
        | _ a b => change s(e.symm (e a), e.symm (e b)) = s(a, b); simp
      right_inv := fun s ↦ by
        induction s using Sym2.ind with
        | _ a b => change s(e (e.symm a), e (e.symm b)) = s(a, b); simp }
  have hImg : eSym '' (SimpleGraph.comap e G).edgeSet = G.edgeSet := by
    ext s
    induction s using Sym2.ind with
    | _ u v =>
      simp only [Set.mem_image, SimpleGraph.mem_edgeSet, eSym]
      constructor
      · rintro ⟨s', hs', hEq⟩
        induction s' using Sym2.ind with
        | _ a b =>
          simp only [SimpleGraph.mem_edgeSet, SimpleGraph.comap_adj] at hs'
          change s(e a, e b) = s(u, v) at hEq
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hs'
          · exact hs'.symm
      · intro huv
        refine ⟨s(e.symm u, e.symm v), by simpa using huv, ?_⟩
        change s(e (e.symm u), e (e.symm v)) = s(u, v)
        simp
  rw [← hImg, Set.ncard_image_of_injective _ eSym.injective]

/-- Splitting a trail in `H₀ ⊔ {a, b}` at its unique occurrence of `{a, b}` into two walks in `H₀`.
-/
private lemma split_trail_at_added_edge {V : Type*} {H₀ : SimpleGraph V} {a b : V}
    (hab : a ≠ b) (hnot : ¬ H₀.Adj a b) :
    ∀ {x y : V} (w : (H₀ ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).Walk x y),
      w.IsTrail → s(a, b) ∈ w.edges →
      (∃ (p₁ : H₀.Walk x a) (p₂ : H₀.Walk b y), p₁.length + p₂.length + 1 = w.length) ∨
      (∃ (p₁ : H₀.Walk x b) (p₂ : H₀.Walk a y), p₁.length + p₂.length + 1 = w.length)
  | _, _, .nil, _, hmem => by simp at hmem
  | x, y, .cons (v := z) h r, htr, hmem => by
    have hr_tr : r.IsTrail := htr.of_cons
    have hne_edges : s(x, z) ∉ r.edges := by
      have hnd := htr.edges_nodup
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hlift : ∀ {u v : V} (q : (H₀ ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).Walk u v),
        s(a, b) ∉ q.edges → ∃ q₀ : H₀.Walk u v, q₀.length = q.length := by
      intro u v q
      induction q with
      | nil => intro _; exact ⟨.nil, rfl⟩
      | @cons u₁ v₁ w₁ h₁ q' ih =>
        intro hnot'
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot'
        have h₁0 : H₀.Adj u₁ v₁ := by
          rcases h₁ with hH | ⟨hsing, -⟩
          · exact hH
          · change s(u₁, v₁) ∈ ({s(a, b)} : Set (Sym2 V)) at hsing
            rw [Set.mem_singleton_iff] at hsing
            exact (hnot'.1 hsing.symm).elim
        obtain ⟨q₀, hlen⟩ := ih hnot'.2
        exact ⟨.cons h₁0 q₀, by simp [hlen]⟩
    by_cases hEq : s(x, z) = s(a, b)
    · have hnot_r : s(a, b) ∉ r.edges :=
        fun h' ↦ hne_edges (Eq.mp (congrArg (· ∈ r.edges) hEq.symm) h')
      obtain ⟨r₀, hr₀_len⟩ := hlift r hnot_r
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨.nil, r₀, by simp [hr₀_len]⟩
      · exact Or.inr ⟨.nil, r₀, by simp [hr₀_len]⟩
    · have h0 : H₀.Adj x z := by
        rcases h with hH | ⟨hsing, -⟩
        · exact hH
        · change s(x, z) ∈ ({s(a, b)} : Set (Sym2 V)) at hsing
          rw [Set.mem_singleton_iff] at hsing
          exact (hEq hsing).elim
      have hmem_r : s(a, b) ∈ r.edges := by
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
        exact hmem.resolve_left (Ne.symm hEq)
      rcases split_trail_at_added_edge hab hnot r hr_tr hmem_r with
        ⟨p₁, p₂, hlen⟩ | ⟨p₁, p₂, hlen⟩
      · exact Or.inl ⟨.cons h0 p₁, p₂, by simp only [SimpleGraph.Walk.length_cons]; omega⟩
      · exact Or.inr ⟨.cons h0 p₁, p₂, by simp only [SimpleGraph.Walk.length_cons]; omega⟩

/-- The greedy `s`-spanner (`s ≥ 1`) produced by any valid nondecreasing-weight ordering has girth
strictly greater than `⌊s⌋₊ + 1` (`[ADDJS93]`). -/
theorem greedySpanner_hasGirthGt {V : Type*} [PseudoMetricSpace V]
    {s : ℝ} (hs : 1 ≤ s) {order : List (V × V)} (hord : IsValidGreedyOrder dist order) :
    HasGirthGt (greedySpanner dist s order) (⌊s⌋₊ + 1) := by
  classical
  have hsorted := (isValidGreedyOrder_iff.mp hord).2.1
  have hinv : ∀ (L : List (V × V)), L.Pairwise (fun e₁ e₂ ↦ dist e₁.1 e₁.2 ≤ dist e₂.1 e₂.2) →
      let H := L.foldl (greedySpannerStep dist s) ⊥
      HasGirthGt H (⌊s⌋₊ + 1) ∧
      (∀ u v : V, H.Adj u v → ∃ e ∈ L, s(u, v) = s(e.1, e.2)) := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _
      refine ⟨?_, fun _ _ h ↦ h.elim⟩
      rw [hasGirthGt_iff]
      intro v c hc
      cases c with
      | nil => exact (hc.ne_nil rfl).elim
      | cons h _ => exact h.elim
    | append_singleton pref e ih =>
      intro hpw
      have hpw_pref : pref.Pairwise (fun e₁ e₂ ↦ dist e₁.1 e₁.2 ≤ dist e₂.1 e₂.2) :=
        (List.pairwise_append.mp hpw).1
      have hle_e : ∀ e' ∈ pref, dist e'.1 e'.2 ≤ dist e.1 e.2 :=
        fun e' he' ↦ (List.pairwise_append.mp hpw).2.2 e' he' e (by simp)
      obtain ⟨hG₀, hE₀⟩ := ih hpw_pref
      let H₀ := pref.foldl (greedySpannerStep dist s) ⊥
      have hfold : (pref ++ [e]).foldl (greedySpannerStep dist s) ⊥ =
          greedySpannerStep dist s H₀ e := by
        rw [List.foldl_append]; rfl
      rw [hfold]
      dsimp only [greedySpannerStep]
      split_ifs with hadd
      · rcases hadd with ⟨hne, hno_short⟩
        have hnotH₀ : ¬ H₀.Adj e.1 e.2 := by
          intro hadj
          have hlt := hno_short (SimpleGraph.Walk.cons hadj .nil)
          simp only [walkWeight_cons, walkWeight_nil, add_zero] at hlt
          have hnn : 0 ≤ dist e.1 e.2 := dist_nonneg
          nlinarith only [hlt, hs, hnn]
        have hedge_le : ∀ u v : V, H₀.Adj u v → dist u v ≤ dist e.1 e.2 := by
          intro u v huv
          obtain ⟨e', he', hEq⟩ := hE₀ u v huv
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hle_e e' he'
          · rw [dist_comm]; exact hle_e e' he'
        refine ⟨?_, ?_⟩
        · rw [hasGirthGt_iff]
          intro v c hc
          by_contra hle
          push Not at hle
          by_cases hmem : s(e.1, e.2) ∈ c.edges
          · have hex_q : ∃ q : H₀.Walk e.1 e.2, q.length + 1 = c.length := by
              rcases split_trail_at_added_edge hne hnotH₀ c hc.isTrail hmem with
                ⟨p₁, p₂, hlen⟩ | ⟨p₁, p₂, hlen⟩
              · exact ⟨(p₂.append p₁).reverse, by
                  simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_append]
                  omega⟩
              · exact ⟨p₂.append p₁, by
                  simp only [SimpleGraph.Walk.length_append]; omega⟩
            obtain ⟨q, hqlen⟩ := hex_q
            have hq_weight : walkWeight dist q ≤ (q.length : ℝ) * dist e.1 e.2 := by
              have hrec : ∀ {a b : V} (r : H₀.Walk a b),
                  walkWeight dist r ≤ (r.length : ℝ) * dist e.1 e.2 := by
                intro a b r
                induction r with
                | nil => simp
                | @cons u₁ v₁ w₁ hadj r' ihr =>
                  simp only [walkWeight_cons, SimpleGraph.Walk.length_cons, Nat.cast_add,
                    Nat.cast_one]
                  have := hedge_le u₁ v₁ hadj
                  linarith only [this, ihr]
              exact hrec q
            have hq_le_s : (q.length : ℝ) ≤ s := by
              have h1 : q.length ≤ ⌊s⌋₊ := by omega
              exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith only [hs]))
            have hlt := hno_short q
            have hnn : 0 ≤ dist e.1 e.2 := dist_nonneg
            nlinarith only [hq_weight, hq_le_s, hlt, hnn]
          · have hlift_cyc :
                ∀ {u w : V} (q : (H₀ ⊔ SimpleGraph.fromEdgeSet {s(e.1, e.2)}).Walk u w),
                s(e.1, e.2) ∉ q.edges →
                ∃ q₀ : H₀.Walk u w, q₀.mapLe le_sup_left = q := by
              intro u w q
              induction q with
              | nil => intro _; exact ⟨.nil, rfl⟩
              | @cons u₁ v₁ w₁ h₁ r ih =>
                intro hnot'
                simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot'
                have h₁0 : H₀.Adj u₁ v₁ := by
                  rcases h₁ with hH | ⟨hsing, -⟩
                  · exact hH
                  · change s(u₁, v₁) ∈ ({s(e.1, e.2)} : Set (Sym2 V)) at hsing
                    rw [Set.mem_singleton_iff] at hsing
                    exact (hnot'.1 hsing.symm).elim
                obtain ⟨r₀, hr₀⟩ := ih hnot'.2
                exact ⟨.cons h₁0 r₀, by simp [hr₀]⟩
            obtain ⟨c₀, hc₀⟩ := hlift_cyc c hmem
            have hc₀_cyc : c₀.IsCycle := by
              have hle_sup : H₀ ≤ H₀ ⊔ SimpleGraph.fromEdgeSet {s(e.1, e.2)} := le_sup_left
              have hmap : (c₀.map (SimpleGraph.Hom.ofLE hle_sup)).IsCycle := by
                have h1 : (c₀.mapLe hle_sup).IsCycle := by rwa [hc₀]
                simpa [SimpleGraph.Walk.mapLe] using h1
              exact SimpleGraph.Walk.IsCycle.of_map hmap
            have hc₀_len : c₀.length = c.length := by
              have := congrArg SimpleGraph.Walk.length hc₀
              simpa using this
            have hgt := (hasGirthGt_iff.mp hG₀) v c₀ hc₀_cyc
            omega
        · intro u v huv
          rcases huv with hH | ⟨hsing, -⟩
          · obtain ⟨e', he', hEq⟩ := hE₀ u v hH
            exact ⟨e', List.mem_append_left _ he', hEq⟩
          · change s(u, v) ∈ ({s(e.1, e.2)} : Set (Sym2 V)) at hsing
            rw [Set.mem_singleton_iff] at hsing
            exact ⟨e, by simp, hsing⟩
      · refine ⟨hG₀, fun u v huv ↦ ?_⟩
        obtain ⟨e', he', hEq⟩ := hE₀ u v huv
        exact ⟨e', List.mem_append_left _ he', hEq⟩
  exact (hinv order hsorted).1

/-- A walk is non-backtracking if no two consecutive edges return to the previous vertex. -/
private def NoBacktrack {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V}, G.Walk u v → Prop
  | _, _, .nil => True
  | _, _, .cons _ .nil => True
  | u, _, .cons _ (.cons (v := w) _ r) => u ≠ w ∧ NoBacktrack (.cons ‹_› r)

private lemma isPath_of_noBacktrack {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (hG : HasGirthGt G (2 * r + 1)) :
    ∀ {u v : V} (w : G.Walk u v), NoBacktrack w → w.length ≤ r → w.IsPath
  | _, _, .nil, _, _ => SimpleGraph.Walk.IsPath.nil
  | _, _, .cons h .nil, _, _ =>
    SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [G.ne_of_adj h])
  | u, _, .cons (v := v₁) h₁ (.cons (v := v₂) h₂ q), hnb_all, hlen => by
    classical
    rcases hnb_all with ⟨hne, hnb⟩
    have htail_path : (SimpleGraph.Walk.cons h₂ q).IsPath :=
      isPath_of_noBacktrack hG (.cons h₂ q) hnb
        (by simp only [SimpleGraph.Walk.length_cons] at hlen ⊢; omega)
    refine SimpleGraph.Walk.IsPath.cons htail_path ?_
    intro hmem
    let p := (SimpleGraph.Walk.cons h₂ q).takeUntil u hmem
    have hp_path : p.IsPath := htail_path.takeUntil hmem
    have hp_len : p.length ≤ (SimpleGraph.Walk.cons h₂ q).length :=
      SimpleGraph.Walk.length_takeUntil_le_length _ _
    have hp_edge : s(u, v₁) ∉ p.edges := by
      have hp_eq : p = SimpleGraph.Walk.cons h₂ (q.takeUntil u (by
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
          exact hmem.resolve_left (G.ne_of_adj h₁))) :=
        SimpleGraph.Walk.takeUntil_cons _ (G.ne_of_adj h₁).symm h₂
      rw [hp_eq, SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
      refine ⟨?_, ?_⟩
      · intro hEq
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact G.ne_of_adj h₁ h1
        · exact hne h2
      · intro hmem_e
        have hv1_in : v₁ ∈ (q.takeUntil u _).support :=
          SimpleGraph.Walk.fst_mem_support_of_mem_edges _ (by rwa [Sym2.eq_swap])
        have hv1_q : v₁ ∈ q.support :=
          SimpleGraph.Walk.support_takeUntil_subset_support _ _ hv1_in
        have hnd := htail_path.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 hv1_q
    have hcyc : (SimpleGraph.Walk.cons h₁ p).IsCycle :=
      (SimpleGraph.Walk.cons_isCycle_iff p h₁).mpr ⟨hp_path, hp_edge⟩
    have hgt := (hasGirthGt_iff.mp hG) u (.cons h₁ p) hcyc
    simp only [SimpleGraph.Walk.length_cons] at hgt hlen hp_len
    omega

/-- Recursive construction of non-backtracking walks of length `j` staying inside `S` using a
choice function `next : (u : V) → u ∈ S → Option V → Fin k → V`. -/
private def buildNBWalk {V : Type*} {H : SimpleGraph V} {k : ℕ} {S : Finset V}
    (next : (u : V) → u ∈ S → Option V → Fin k → V)
    (hnext : ∀ u hu prev j,
      next u hu prev j ∈ S ∧ H.Adj u (next u hu prev j) ∧ some (next u hu prev j) ≠ prev) :
    ∀ (j : ℕ) (u : V), u ∈ S → Option V → (Fin j → Fin k) → Σ v : V, H.Walk u v
  | 0, u, _, _, _ => ⟨u, .nil⟩
  | j + 1, u, hu, prev, f =>
    let u₁ := next u hu prev (f 0)
    have hspec := hnext u hu prev (f 0)
    let res := buildNBWalk next hnext j u₁ hspec.1 (some u) (fun i ↦ f i.succ)
    ⟨res.1, SimpleGraph.Walk.cons hspec.2.1 res.2⟩

private lemma buildNBWalk_spec {V : Type*} {H : SimpleGraph V} {k : ℕ} {S : Finset V}
    (next : (u : V) → u ∈ S → Option V → Fin k → V)
    (hnext : ∀ u hu prev j,
      next u hu prev j ∈ S ∧ H.Adj u (next u hu prev j) ∧ some (next u hu prev j) ≠ prev) :
    ∀ (j : ℕ) (u : V) (hu : u ∈ S) (prev : Option V) (f : Fin j → Fin k),
      (buildNBWalk next hnext j u hu prev f).1 ∈ S ∧
      (buildNBWalk next hnext j u hu prev f).2.length = j ∧
      NoBacktrack (buildNBWalk next hnext j u hu prev f).2 ∧
      (0 < j → some ((buildNBWalk next hnext j u hu prev f).2.getVert 1) ≠ prev)
  | 0, _, hu, _, _ => ⟨hu, rfl, trivial, fun h ↦ (Nat.lt_irrefl 0 h).elim⟩
  | j + 1, u, hu, prev, f => by
    have hspec := hnext u hu prev (f 0)
    have hih := buildNBWalk_spec next hnext j (next u hu prev (f 0)) hspec.1 (some u)
      (fun i ↦ f i.succ)
    dsimp only [buildNBWalk]
    refine ⟨hih.1, by simp [hih.2.1], ?_,
      fun _ ↦ by
        simpa [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero] using hspec.2.2⟩
    rcases hres : buildNBWalk next hnext j (next u hu prev (f 0)) hspec.1 (some u)
        (fun i ↦ f i.succ) with ⟨v_end, w_end⟩
    rw [hres] at hih
    cases w_end with
    | nil => trivial
    | cons h₂ r₂ =>
      have hpos : 0 < j := by rw [← hih.2.1]; simp
      have hne_u := hih.2.2.2 hpos
      simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero,
        ne_eq, Option.some.injEq] at hne_u
      exact ⟨Ne.symm hne_u, hih.2.2.1⟩

/-- **Moore Bound**: Any finite graph `H` on `m` vertices with girth strictly greater than
`2 * r + 1` (`r ≥ 1`) has at most `2 * m ^ (1 + 1 / r)` edges. -/
theorem edgeSet_ncard_le_moore {V : Type*} [Fintype V]
    (H : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r) (hG : HasGirthGt H (2 * r + 1)) :
    (H.edgeSet.ncard : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ (1 + 1 / (r : ℝ)) := by
  classical
  let m : ℕ := Fintype.card V
  by_cases hm0 : m = 0
  · have hV : IsEmpty V := Fintype.card_eq_zero_iff.mp hm0
    have hE0 : H.edgeSet = ∅ := Set.eq_empty_of_forall_notMem fun e ↦
      Sym2.ind (fun u _ ↦ hV.elim u) e
    rw [hE0, Set.ncard_empty, Nat.cast_zero]
    positivity
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  let k : ℕ := ⌊(m : ℝ) ^ (1 / (r : ℝ))⌋₊ + 1
  have hk_gt : (m : ℝ) ^ (1 / (r : ℝ)) < (k : ℝ) := by
    dsimp only [k]; push_cast; exact Nat.lt_floor_add_one _
  have hk_pow_gt : m < k ^ r := by
    have h1 : ((m : ℝ) ^ (1 / (r : ℝ))) ^ r < (k : ℝ) ^ r :=
      pow_lt_pow_left₀ hk_gt (by positivity) (by omega)
    rw [← Real.rpow_natCast ((m : ℝ) ^ (1 / (r : ℝ))) r, ← Real.rpow_mul hm_pos.le,
      one_div_mul_cancel (by exact_mod_cast (by omega : r ≠ 0)), Real.rpow_one] at h1
    exact_mod_cast h1
  have hle_km : H.edgeSet.ncard ≤ k * m := by
    by_contra hgt
    push Not at hgt
    let Bad : Finset (Finset V) :=
      Finset.univ.filter fun S : Finset V ↦ k * S.card < (H.induce (S : Set V)).edgeSet.ncard
    have huniv_bad : (Finset.univ : Finset V) ∈ Bad := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      let eU : ((Finset.univ : Finset V) : Set V) ≃ V :=
        Equiv.ofBijective Subtype.val
          ⟨fun _ _ h ↦ Subtype.ext h, fun x ↦ ⟨⟨x, Finset.mem_univ x⟩, rfl⟩⟩
      have hcard_eq : (H.induce ((Finset.univ : Finset V) : Set V)).edgeSet.ncard =
          H.edgeSet.ncard := comap_equiv_edgeSet_ncard' eU H
      rw [hcard_eq, Finset.card_univ]
      exact hgt
    obtain ⟨S, hSbad, hSmin⟩ := Bad.exists_min_image Finset.card ⟨Finset.univ, huniv_bad⟩
    have hSk : k * S.card < (H.induce (S : Set V)).edgeSet.ncard := (Finset.mem_filter.mp hSbad).2
    have hSne : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      subst hemp
      have h0 : (H.induce ((∅ : Finset V) : Set V)).edgeSet = ∅ :=
        Set.eq_empty_of_forall_notMem fun e ↦
          Sym2.ind (fun u _ ↦ (Finset.notMem_empty u.val u.property).elim) e
      rw [h0, Set.ncard_empty] at hSk
      omega
    have hmindeg : ∀ u ∈ S, k + 1 ≤ (S.filter fun w ↦ H.Adj u w).card := by
      intro u hu
      by_contra hlt_deg
      push Not at hlt_deg
      let S' : Finset V := S.erase u
      have hdiff_edges : (H.induce (S : Set V)).edgeSet.ncard ≤
          (H.induce (S' : Set V)).edgeSet.ncard + (S.filter fun w ↦ H.Adj u w).card := by
        let E_u : Set (Sym2 (S : Set V)) :=
          (fun w : V ↦ if hw : w ∈ S then s((⟨u, hu⟩ : (S : Set V)), ⟨w, hw⟩)
            else s(⟨u, hu⟩, ⟨u, hu⟩)) '' ((S.filter fun w ↦ H.Adj u w) : Set V)
        let E_rest : Set (Sym2 (S : Set V)) :=
          Sym2.map (fun x : (S' : Set V) ↦
            (⟨x.val, Finset.mem_of_mem_erase x.property⟩ : (S : Set V))) ''
            (H.induce (S' : Set V)).edgeSet
        have hsub : (H.induce (S : Set V)).edgeSet ⊆ E_rest ∪ E_u := by
          intro e he
          induction e using Sym2.ind with
          | _ a b =>
            simp only [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he
            by_cases ha : a.val = u
            · right
              have hbS : b.val ∈ S := Finset.mem_coe.mp b.property
              refine ⟨b.val, Finset.mem_filter.mpr ⟨hbS, ha ▸ he⟩, ?_⟩
              dsimp only
              rw [dite_eq_left_of_eq_true (eq_true hbS)]
              have ha' : a = ⟨u, hu⟩ := Subtype.ext ha
              rw [ha']
            · by_cases hb : b.val = u
              · right
                have haS : a.val ∈ S := Finset.mem_coe.mp a.property
                refine ⟨a.val, Finset.mem_filter.mpr ⟨haS, (hb ▸ he).symm⟩, ?_⟩
                dsimp only
                rw [dite_eq_left_of_eq_true (eq_true haS)]
                have hb' : b = ⟨u, hu⟩ := Subtype.ext hb
                rw [hb', Sym2.eq_swap]
              · left
                refine ⟨s(⟨a.val, Finset.mem_erase.mpr ⟨ha, a.property⟩⟩,
                  ⟨b.val, Finset.mem_erase.mpr ⟨hb, b.property⟩⟩), he, rfl⟩
        calc
          (H.induce (S : Set V)).edgeSet.ncard ≤ (E_rest ∪ E_u).ncard :=
            Set.ncard_le_ncard hsub ((Set.toFinite _).union (Set.toFinite _))
          _ ≤ E_rest.ncard + E_u.ncard := Set.ncard_union_le E_rest E_u
          _ ≤ (H.induce (S' : Set V)).edgeSet.ncard +
                ((S.filter fun w ↦ H.Adj u w) : Set V).ncard :=
            Nat.add_le_add (Set.ncard_image_le (Set.toFinite _))
              (Set.ncard_image_le (Set.toFinite _))
          _ = (H.induce (S' : Set V)).edgeSet.ncard + (S.filter fun w ↦ H.Adj u w).card := by
            rw [Set.ncard_coe_finset]
      have hS'_bad : S' ∈ Bad := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hS'card : S'.card + 1 = S.card := Finset.card_erase_add_one hu
        have hkm : k * S'.card + k = k * S.card := by rw [← hS'card, Nat.mul_succ]
        omega
      have hmin_le := hSmin S' hS'_bad
      have hS'lt : S'.card < S.card := Finset.card_erase_lt_of_mem hu
      omega
    have hnext_ex : ∀ (u : V) (_hu : u ∈ S) (prev : Option V),
        ∃ g : Fin k → V, Function.Injective g ∧
          ∀ j : Fin k, g j ∈ S ∧ H.Adj u (g j) ∧ some (g j) ≠ prev := by
      intro u hu prev
      let avail : Finset V :=
        match prev with
        | none => S.filter fun w ↦ H.Adj u w
        | some p => (S.filter fun w ↦ H.Adj u w).erase p
      have havail_card : k ≤ avail.card := by
        have h1 := hmindeg u hu
        cases prev with
        | none => dsimp only [avail]; omega
        | some p =>
          dsimp only [avail]
          have h2 := Finset.pred_card_le_card_erase (s := S.filter fun w ↦ H.Adj u w) (a := p)
          omega
      let eA : Fin avail.card ≃ avail := (Fintype.equivFinOfCardEq (Fintype.card_coe avail)).symm
      refine ⟨fun j ↦ (eA ⟨j.val, lt_of_lt_of_le j.isLt havail_card⟩).val, ?_, ?_⟩
      · intro j₁ j₂ hEq
        have hfin : (⟨j₁.val, lt_of_lt_of_le j₁.isLt havail_card⟩ : Fin avail.card) =
            ⟨j₂.val, lt_of_lt_of_le j₂.isLt havail_card⟩ := eA.injective (Subtype.ext hEq)
        exact Fin.ext (congrArg (Fin.val : Fin avail.card → ℕ) hfin)
      · intro j
        have hmem := (eA ⟨j.val, lt_of_lt_of_le j.isLt havail_card⟩).property
        cases prev with
        | none =>
          have hmem' := Finset.mem_filter.mp hmem
          exact ⟨hmem'.1, hmem'.2, by simp⟩
        | some p =>
          have hne := (Finset.mem_erase.mp hmem).1
          have hmem' := Finset.mem_filter.mp (Finset.mem_erase.mp hmem).2
          exact ⟨hmem'.1, hmem'.2, by simp [hne]⟩
    let next : (u : V) → u ∈ S → Option V → Fin k → V :=
      fun u hu prev ↦ (hnext_ex u hu prev).choose
    have hnext_inj : ∀ u hu prev, Function.Injective (next u hu prev) :=
      fun u hu prev ↦ (hnext_ex u hu prev).choose_spec.1
    have hnext_spec : ∀ u hu prev j,
        next u hu prev j ∈ S ∧ H.Adj u (next u hu prev j) ∧ some (next u hu prev j) ≠ prev :=
      fun u hu prev j ↦ (hnext_ex u hu prev).choose_spec.2 j
    obtain ⟨v₀, hv₀⟩ := hSne
    have hwalk_inj : ∀ (j : ℕ) (u : V) (hu : u ∈ S) (prev : Option V) (f g : Fin j → Fin k),
        f ≠ g →
        (buildNBWalk next hnext_spec j u hu prev f).2.support ≠
          (buildNBWalk next hnext_spec j u hu prev g).2.support := by
      intro j
      induction j with
      | zero => intro _ _ _ f g hne; exact (hne (funext fun i ↦ i.elim0)).elim
      | succ j ih =>
        intro u hu prev f g hne hsup
        dsimp only [buildNBWalk] at hsup
        simp only [SimpleGraph.Walk.support_cons, List.cons.injEq, true_and] at hsup
        have hhead : next u hu prev (f 0) = next u hu prev (g 0) := by
          have hhead_sup : ∀ {a b : V} (w : H.Walk a b), w.support.head? = some a :=
            fun w ↦ by cases w <;> rfl
          have h1 := congrArg List.head? hsup
          rw [hhead_sup, hhead_sup] at h1
          exact Option.some.inj h1
        have hf0 : f 0 = g 0 := hnext_inj u hu prev hhead
        have htail_ne : (fun i : Fin j ↦ f i.succ) ≠ (fun i : Fin j ↦ g i.succ) := by
          intro hEq
          apply hne
          funext i
          refine Fin.cases hf0 (fun i' ↦ congrFun hEq i') i
        have hcongr : ∀ {a b : Fin k}, a = b →
            (buildNBWalk next hnext_spec j (next u hu prev a)
              (hnext_spec u hu prev a).1 (some u) (fun i ↦ g i.succ)).2.support =
            (buildNBWalk next hnext_spec j (next u hu prev b)
              (hnext_spec u hu prev b).1 (some u) (fun i ↦ g i.succ)).2.support := by
          rintro a b rfl; rfl
        exact ih _ _ _ _ _ htail_ne (hsup.trans (hcongr hf0.symm))
    let φ : (Fin r → Fin k) → S := fun f ↦
      ⟨(buildNBWalk next hnext_spec r v₀ hv₀ none f).1,
        (buildNBWalk_spec next hnext_spec r v₀ hv₀ none f).1⟩
    have hφ_inj : Function.Injective φ := by
      intro f g hEq
      by_contra hne
      have hv_eq : (buildNBWalk next hnext_spec r v₀ hv₀ none f).1 =
          (buildNBWalk next hnext_spec r v₀ hv₀ none g).1 :=
        congrArg Subtype.val hEq
      have hsf := buildNBWalk_spec next hnext_spec r v₀ hv₀ none f
      have hsg := buildNBWalk_spec next hnext_spec r v₀ hv₀ none g
      let wf := (buildNBWalk next hnext_spec r v₀ hv₀ none f).2
      let wg := (buildNBWalk next hnext_spec r v₀ hv₀ none g).2.copy rfl hv_eq.symm
      have hwf_path : wf.IsPath := isPath_of_noBacktrack hG wf hsf.2.2.1 hsf.2.1.le
      have hwg_path : wg.IsPath := by
        simpa [wg] using isPath_of_noBacktrack hG (buildNBWalk next hnext_spec r v₀ hv₀ none g).2
          hsg.2.2.1 hsg.2.1.le
      have hw_ne : wf ≠ wg := by
        intro hweq
        apply hwalk_inj r v₀ hv₀ none f g hne
        have := congrArg SimpleGraph.Walk.support hweq
        simpa [wf, wg] using this
      obtain ⟨w, -, -, c, hc_cyc, hc_len⟩ :=
        SimpleGraph.Walk.IsPath.exists_isCycle_length_le_add_of_ne hwf_path hwg_path hw_ne
      have hgt_cyc := (hasGirthGt_iff.mp hG) w c hc_cyc
      have hlen_f : wf.length = r := hsf.2.1
      have hlen_g : wg.length = r := by simpa [wg] using hsg.2.1
      omega
    have hcard_le : Fintype.card (Fin r → Fin k) ≤ Fintype.card S :=
      Fintype.card_le_of_injective φ hφ_inj
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe] at hcard_le
    have hS_le_m : S.card ≤ m := Finset.card_le_univ S
    omega
  have hk_le : (k : ℝ) ≤ 2 * (m : ℝ) ^ (1 / (r : ℝ)) := by
    have hfl : (⌊(m : ℝ) ^ (1 / (r : ℝ))⌋₊ : ℝ) ≤ (m : ℝ) ^ (1 / (r : ℝ)) :=
      Nat.floor_le (by positivity)
    have hge1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / (r : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hm1) (by positivity)
    dsimp only [k]; push_cast; linarith only [hfl, hge1]
  have hpow_comb : (m : ℝ) ^ (1 / (r : ℝ)) * (m : ℝ) = (m : ℝ) ^ (1 + 1 / (r : ℝ)) := by
    rw [Real.rpow_add hm_pos, Real.rpow_one]; ring
  calc
    (H.edgeSet.ncard : ℝ) ≤ (k : ℝ) * (m : ℝ) := by exact_mod_cast hle_km
    _ ≤ (2 * (m : ℝ) ^ (1 / (r : ℝ))) * (m : ℝ) := mul_le_mul_of_nonneg_right hk_le hm_pos.le
    _ = 2 * ((m : ℝ) ^ (1 / (r : ℝ)) * (m : ℝ)) := by ring
    _ = 2 * (m : ℝ) ^ (1 + 1 / (r : ℝ)) := by rw [hpow_comb]

/-- Classical `[ADDJS93]` greedy `(2 ⌈t⌉₊ + 1)`-spanner with at most `2 |Y|^{1 + 1 / t}` edges
on any finite metric space `Y`. -/
theorem exists_greedy_spanner_moore {X : Type*} [PseudoMetricSpace X]
    (Y : Finset X) {t : ℝ} (ht : 1 ≤ t) :
    ∃ G : SimpleGraph Y,
      IsGeometricSpanner G (2 * (⌈t⌉₊ : ℝ) + 1) ∧
      (G.edgeSet.ncard : ℝ) ≤ 2 * (Y.card : ℝ) ^ (1 + 1 / t) := by
  classical
  let pairs : List (Y × Y) := (Finset.univ.filter fun p : Y × Y ↦ p.1 ≠ p.2).toList
  let order : List (Y × Y) := pairs.mergeSort (fun p q ↦ decide (dist p.1 p.2 ≤ dist q.1 q.2))
  have hord : IsValidGreedyOrder dist order := by
    rw [isValidGreedyOrder_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      have hmem : e ∈ pairs := (List.mem_mergeSort.mp he)
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2
    · have hpw := List.pairwise_mergeSort (l := pairs)
        (le := fun p q : Y × Y ↦ decide (dist p.1 p.2 ≤ dist q.1 q.2))
        (by intro a b c h1 h2; simp only [decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2)
        (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      exact hpw.imp fun h ↦ of_decide_eq_true h
    · intro u v huv
      left
      exact List.mem_mergeSort.mpr
        (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩))
  let r : ℕ := ⌈t⌉₊
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have h1 := Nat.le_ceil t
    dsimp only [r] at h0
    rw [h0, Nat.cast_zero] at h1
    linarith)
  let s : ℝ := 2 * (r : ℝ) + 1
  have hs1 : 1 ≤ s := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    dsimp only [s]; linarith
  have hfl : ⌊s⌋₊ = 2 * r + 1 := by
    have hs_eq : s = ((2 * r + 1 : ℕ) : ℝ) := by dsimp only [s]; push_cast; ring
    rw [hs_eq, Nat.floor_natCast]
  have hG_girth : HasGirthGt (greedySpanner dist s order) (2 * r + 1) := by
    have h1 := greedySpanner_hasGirthGt hs1 hord
    rw [hfl] at h1
    rw [hasGirthGt_iff] at h1 ⊢
    intro v c hc
    have := h1 v c hc
    omega
  refine ⟨greedySpanner dist s order, greedySpanner_isGeometricSpanner hs1 hord, ?_⟩
  have hmoore := edgeSet_ncard_le_moore (greedySpanner dist s order) hr1 hG_girth
  rw [Fintype.card_coe] at hmoore
  refine hmoore.trans ?_
  by_cases hY0 : Y.card = 0
  · have h1 : (1 + 1 / (r : ℝ)) ≠ 0 := by positivity
    have h2 : (1 + 1 / t) ≠ 0 := by positivity
    rw [hY0, Nat.cast_zero, Real.zero_rpow h1, Real.zero_rpow h2]
  · have hY1 : (1 : ℝ) ≤ (Y.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hY0
    have hexp_le : 1 + 1 / (r : ℝ) ≤ 1 + 1 / t := by
      have ht_le_r : t ≤ (r : ℝ) := Nat.le_ceil t
      have hdiv : 1 / (r : ℝ) ≤ 1 / t :=
        one_div_le_one_div_of_le (by linarith only [ht]) ht_le_r
      linarith only [hdiv]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY1 hexp_le) (by norm_num)

end GreedyMooreUpperBound

end Papers.arxiv_2608_08706
