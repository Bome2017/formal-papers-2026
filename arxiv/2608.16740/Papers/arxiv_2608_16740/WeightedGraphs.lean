module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunqiu Fang, Rongxing Xu, "Codegree
   Thresholds for $\lambda$-Choosability of Graphs", arXiv:2608.16740 (v1),
   https://arxiv.org/abs/2608.16740. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2608_16740.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edge-Weighted Graph Invariants and Auxiliary $(q + 1)$-Clique Weighted Graphs

This module develops under standard Lean axioms the edge-weighted graph invariants, normalized
degree measures, and the $(q + 1)$-clique auxiliary weighted graph $(H, w)$ used in the container
proof of the equal-part codegree threshold upper bound:

- **Edge-weighted graph invariants**: weighted vertex degrees $d_{(H, w)}(v)$ (`weightedDeg`),
  induced edge-weight sums $e_w(S)$ (`weightedEdgeSum`), total edge weight $e_w(H)$
  (`totalEdgeWeight`), oriented index-ordered edge sums (`weightedEdgeSum_eq_sum_lt`), the weighted
  handshaking identity (`sum_weightedDeg_eq_two_mul_totalEdgeWeight`), and normalized degree
  measures (`vertexMeasure`, `setMeasure`, `multisetMeasure`).
- **Auxiliary $(q + 1)$-clique weighted graph**: vertex clique families
  (`vertexCliqueFinset`), the $(q + 1)$-clique spanning subgraph and edge weights (`cliqueAuxGraph`,
  `cliqueEdgeWeight`), nonemptiness and positive total weight under $\delta_q(G) \ge d > 1$, exact
  degree/weight/measure identities, induced clique-pair counting, and codegree double-counting
  bounds $(d - 1) w(uv) \le d_{(H, w)}(v)$ and $\mu_w(v) \le 1 / (d - 1)$.

## Main declarations

- `Papers.arxiv_2608_16740.weightedDeg`, `Papers.arxiv_2608_16740.weightedEdgeSum`,
  `Papers.arxiv_2608_16740.totalEdgeWeight`,
  `Papers.arxiv_2608_16740.weightedEdgeSum_eq_sum_lt`,
  `Papers.arxiv_2608_16740.sum_weightedDeg_eq_two_mul_totalEdgeWeight`,
  `Papers.arxiv_2608_16740.vertexMeasure`, `Papers.arxiv_2608_16740.setMeasure`,
  `Papers.arxiv_2608_16740.multisetMeasure`.
- `Papers.arxiv_2608_16740.vertexCliqueFinset`,
  `Papers.arxiv_2608_16740.cliqueAuxGraph`, `Papers.arxiv_2608_16740.cliqueEdgeWeight`,
  `Papers.arxiv_2608_16740.cliqueFinset_nonempty`,
  `Papers.arxiv_2608_16740.totalEdgeWeight_cliqueAuxGraph_pos`,
  `Papers.arxiv_2608_16740.weightedDeg_cliqueAuxGraph`,
  `Papers.arxiv_2608_16740.totalEdgeWeight_cliqueAuxGraph`,
  `Papers.arxiv_2608_16740.vertexMeasure_cliqueAuxGraph`,
  `Papers.arxiv_2608_16740.sum_choose_two_inter_cliqueFinset_eq_weightedEdgeSum`,
  `Papers.arxiv_2608_16740.weightedDeg_cliqueAuxGraph_ge_sub_one_mul`,
  `Papers.arxiv_2608_16740.cliqueEdgeWeight_le_min_weightedDeg_div`,
  `Papers.arxiv_2608_16740.vertexMeasure_cliqueAuxGraph_le`.

## Source correspondence

- `20260818.tex`:
  - Section 4.1 (lines 1192–1256) and Section 4.3.1 (lines 1652–1660, 1726–1740): auxiliary
    weighted graph $(H, w)$, Identities `\eqref{eq:clique-loads}`, induced clique-pair sum, and
    Inequalities `\eqref{eq:clique-edge-weight}` and `\eqref{eq:clique-vertex-measure}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_16740

open Finset Function

/-! ### Edge-weighted graph invariants and normalized degree measures -/

/-- The weighted degree $d_{(H, w)}(v) = \sum_{u \in N_H(v)} w(uv)$ of a vertex `v` in `(H, w)`. -/
noncomputable def weightedDeg {V : Type*} [Fintype V] (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (v : V) : ℝ := by
  classical
  exact ∑ u ∈ H.neighborFinset v, w s(v, u)

theorem weightedDeg_def {V : Type*} [Fintype V] (H : SimpleGraph V) (w : Sym2 V → ℝ) (v : V) :
    weightedDeg H w v = by classical exact ∑ u ∈ H.neighborFinset v, w s(v, u) := by
  unfold weightedDeg; rfl

theorem weightedDeg_eq_sum_neighborFinset {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (w : Sym2 V → ℝ) (v : V) :
    weightedDeg H w v = ∑ u ∈ H.neighborFinset v, w s(v, u) := by
  classical
  rw [weightedDeg_def]
  exact Finset.sum_congr (by ext u; simp) fun _ _ ↦ rfl

theorem weightedDeg_nonneg {V : Type*} [Fintype V] {H : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) (v : V) : 0 ≤ weightedDeg H w v := by
  classical
  rw [weightedDeg_def]
  exact Finset.sum_nonneg fun u hu ↦ hw s(v, u) (by simpa using hu)

/-- The induced edge-weight sum $e_w(S) = \sum_{e \in E(H),\, e \subseteq S} w(e)$ of `S`. -/
noncomputable def weightedEdgeSum {V : Type*} [Fintype V] (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (S : Finset V) : ℝ := by
  classical
  exact ∑ e ∈ H.edgeFinset with ∀ u ∈ e, u ∈ S, w e

theorem weightedEdgeSum_def {V : Type*} [Fintype V] (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (S : Finset V) :
    weightedEdgeSum H w S = by classical exact ∑ e ∈ H.edgeFinset with ∀ u ∈ e, u ∈ S, w e := by
  unfold weightedEdgeSum
  rfl

/-- Total edge weight $e_w(H) = e_w(V(H))$ of `(H, w)`. -/
noncomputable abbrev totalEdgeWeight {V : Type*} [Fintype V] (H : SimpleGraph V)
    (w : Sym2 V → ℝ) : ℝ := weightedEdgeSum H w Finset.univ

theorem totalEdgeWeight_def {V : Type*} [Fintype V] (H : SimpleGraph V) (w : Sym2 V → ℝ) :
    totalEdgeWeight H w = weightedEdgeSum H w Finset.univ := rfl

theorem totalEdgeWeight_eq_sum_edgeFinset {V : Type*} [Fintype V] (H : SimpleGraph V)
    (w : Sym2 V → ℝ) : totalEdgeWeight H w = by classical exact ∑ e ∈ H.edgeFinset, w e := by
  classical
  unfold totalEdgeWeight weightedEdgeSum
  exact Finset.sum_congr (by ext e; simp) fun _ _ ↦ rfl

@[simp]
theorem weightedEdgeSum_empty {V : Type*} [Fintype V] (H : SimpleGraph V) (w : Sym2 V → ℝ) :
    weightedEdgeSum H w ∅ = 0 := by
  classical
  unfold weightedEdgeSum
  refine Finset.sum_eq_zero fun e he ↦ False.elim ?_
  have hall := (Finset.mem_filter.mp he).2
  exact Sym2.ind (fun u v h ↦ Finset.notMem_empty u (h u (Sym2.mem_mk_left u v))) e hall

theorem weightedEdgeSum_nonneg {V : Type*} [Fintype V] {H : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) (S : Finset V) : 0 ≤ weightedEdgeSum H w S := by
  classical
  unfold weightedEdgeSum
  exact Finset.sum_nonneg fun e he ↦ hw e (SimpleGraph.mem_edgeFinset.mp (mem_filter.mp he).1)

theorem totalEdgeWeight_nonneg {V : Type*} [Fintype V] {H : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) : 0 ≤ totalEdgeWeight H w :=
  weightedEdgeSum_nonneg hw Finset.univ

theorem weightedEdgeSum_mono {V : Type*} [Fintype V] {H : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) {S S' : Finset V} (hsub : S ⊆ S') :
    weightedEdgeSum H w S ≤ weightedEdgeSum H w S' := by
  classical
  unfold weightedEdgeSum
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) fun e he _ ↦
    hw e (SimpleGraph.mem_edgeFinset.mp (mem_filter.mp he).1)
  exact mem_filter.mpr ⟨(mem_filter.mp he).1, fun u hu ↦ hsub ((mem_filter.mp he).2 u hu)⟩

private theorem sum_div_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i / c) = (∑ i ∈ s, f i) / c := by
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]

private theorem two_mul_weightedEdgeSum_eq_sum {V : Type*} [Fintype V] (H : SimpleGraph V)
    (w : Sym2 V → ℝ) (S : Finset V) :
    2 * weightedEdgeSum H w S =
      by classical exact ∑ u ∈ S, ∑ v ∈ S with H.Adj u v, w s(u, v) := by
  classical
  let E_S := H.edgeFinset.filter (fun e ↦ ∀ z ∈ e, z ∈ S)
  let P_S := (S ×ˢ S).filter (fun p ↦ H.Adj p.1 p.2)
  have hmaps : ∀ p ∈ P_S, s(p.1, p.2) ∈ E_S := by
    rintro ⟨u, v⟩ hp
    simp only [P_S, mem_filter, mem_product] at hp
    simp only [E_S, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨hp.2, fun z hz ↦ (Sym2.mem_iff.mp hz).elim (· ▸ hp.1.1) (· ▸ hp.1.2)⟩
  have hfib : ∀ e ∈ E_S, (∑ p ∈ P_S with s(p.1, p.2) = e, w s(p.1, p.2)) = 2 * w e := by
    refine Sym2.ind fun x y he ↦ ?_
    simp only [E_S, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    have hset : P_S.filter (fun p ↦ s(p.1, p.2) = s(x, y)) = {(x, y), (y, x)} := by
      ext ⟨u, v⟩
      simp only [P_S, mem_filter, mem_product, Sym2.eq_iff, mem_insert, mem_singleton,
        Prod.mk.injEq]
      refine ⟨fun ⟨_, huv⟩ ↦ huv, ?_⟩
      rintro (⟨hu, hv⟩ | ⟨hu, hv⟩) <;> rw [hu, hv]
      · exact ⟨⟨⟨he.2 x (Sym2.mem_mk_left x y), he.2 y (Sym2.mem_mk_right x y)⟩, he.1⟩,
          Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨⟨he.2 y (Sym2.mem_mk_right x y), he.2 x (Sym2.mem_mk_left x y)⟩, he.1.symm⟩,
          Or.inr ⟨rfl, rfl⟩⟩
    rw [hset, Finset.sum_pair (fun h ↦ H.ne_of_adj he.1 (Prod.mk.inj h).1), Sym2.eq_swap]
    ring
  have htotal := (Finset.sum_fiberwise_of_maps_to hmaps (fun p ↦ w s(p.1, p.2))).symm
  have hlhs : (∑ e ∈ E_S, ∑ p ∈ P_S with s(p.1, p.2) = e, w s(p.1, p.2)) =
      2 * weightedEdgeSum H w S := by
    rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum, weightedEdgeSum_def]
  rw [← hlhs, ← htotal]
  simp only [P_S, Finset.sum_filter, Finset.sum_product]

/-- Oriented vertex-order formula for `weightedEdgeSum H w S` along `v : Fin n ≃ V`. -/
theorem weightedEdgeSum_eq_sum_lt {V : Type*} [Fintype V] {n : ℕ}
    (H : SimpleGraph V) (w : Sym2 V → ℝ) (v : Fin n ≃ V) (S : Finset V) :
    weightedEdgeSum H w S =
      by
        classical
        exact ∑ i : Fin n with v i ∈ S,
          ∑ j : Fin n with i < j ∧ v j ∈ S ∧ H.Adj (v i) (v j), w s(v i, v j) := by
  classical
  let f : Fin n → Fin n → ℝ := fun i j ↦
    if v i ∈ S ∧ v j ∈ S ∧ H.Adj (v i) (v j) then w s(v i, v j) else 0
  have hsum_S : ∀ g : V → ℝ, (∑ u ∈ S, g u) = ∑ i : Fin n, if v i ∈ S then g (v i) else 0 := by
    intro g; rw [← Finset.sum_filter]
    exact Finset.sum_nbij' (v.symm ·) (v ·) (by intro u hu; simp [hu])
      (by intro i hi; exact (mem_filter.mp hi).2) (by simp) (by simp) (by simp)
  have h2 : 2 * weightedEdgeSum H w S = ∑ i : Fin n, ∑ j : Fin n, f i j := by
    rw [two_mul_weightedEdgeSum_eq_sum]; simp only [Finset.sum_filter, hsum_S]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : v i ∈ S
    · simp only [hi, ↓reduceIte, f, true_and]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : v j ∈ S <;> simp [hj]
    · simp [hi, f]
  have hsymm : ∀ i j : Fin n, f j i = f i j := by
    intro i j
    have hiff : (v j ∈ S ∧ v i ∈ S ∧ H.Adj (v j) (v i)) ↔
        (v i ∈ S ∧ v j ∈ S ∧ H.Adj (v i) (v j)) := by rw [H.adj_comm]; tauto
    by_cases h : v i ∈ S ∧ v j ∈ S ∧ H.Adj (v i) (v j)
    · simp [f, h, hiff.mpr h, Sym2.eq_swap]
    · simp [f, h, mt hiff.mp h]
  let L : ℝ := ∑ i : Fin n, ∑ j : Fin n with i < j, f i j
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, f i j) = 2 * L := by
    have hrow : ∀ i : Fin n, (∑ j : Fin n, f i j) =
        (∑ j : Fin n with i < j, f i j) + (∑ j : Fin n with j < i, f i j) := by
      intro i; rw [← Finset.sum_union]
      · refine (Finset.sum_subset (subset_univ _) fun j _ hj ↦ ?_).symm
        simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_lt] at hj
        obtain rfl : i = j := le_antisymm hj.2 hj.1
        simp [f]
      · exact Finset.disjoint_left.mpr fun _ h1 h2 ↦
          lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
    simp_rw [hrow, Finset.sum_add_distrib]
    have hswap : (∑ i : Fin n, ∑ j : Fin n with j < i, f i j) = L := by
      simp only [L, Finset.sum_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [hsymm]
    rw [hswap]; ring
  have hL_eq : L = ∑ i : Fin n with v i ∈ S,
      ∑ j : Fin n with i < j ∧ v j ∈ S ∧ H.Adj (v i) (v j), w s(v i, v j) := by
    simp only [L, f, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : v i ∈ S
    · simp only [hi, ↓reduceIte, true_and]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases hij : i < j <;> simp [hij]
    · simp [hi]
  linarith

/-- Weighted handshaking identity: $\sum_{v \in V} d_{(H, w)}(v) = 2 e_w(H)$. -/
theorem sum_weightedDeg_eq_two_mul_totalEdgeWeight {V : Type*} [Fintype V] (H : SimpleGraph V)
    (w : Sym2 V → ℝ) : (∑ v : V, weightedDeg H w v) = 2 * totalEdgeWeight H w := by
  classical
  rw [totalEdgeWeight_def, two_mul_weightedEdgeSum_eq_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [weightedDeg_eq_sum_neighborFinset]
  exact Finset.sum_congr (by ext u; simp) fun _ _ ↦ rfl

/-- Normalized degree measure $\mu_w(v) = d_{(H, w)}(v) / (2 e_w(H))$ of a vertex `v`. -/
noncomputable def vertexMeasure {V : Type*} [Fintype V] (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (v : V) : ℝ := weightedDeg H w v / (2 * totalEdgeWeight H w)

theorem vertexMeasure_def {V : Type*} [Fintype V] (H : SimpleGraph V) (w : Sym2 V → ℝ) (v : V) :
    vertexMeasure H w v = weightedDeg H w v / (2 * totalEdgeWeight H w) := by
  unfold vertexMeasure; rfl

/-- Normalized degree measure $\mu_w(S) = \sum_{v \in S} \mu_w(v)$ of a vertex subset `S`. -/
noncomputable def setMeasure {V : Type*} [Fintype V] (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (S : Finset V) : ℝ := ∑ v ∈ S, vertexMeasure H w v

theorem setMeasure_def {V : Type*} [Fintype V] (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (S : Finset V) : setMeasure H w S = ∑ v ∈ S, vertexMeasure H w v := by
  unfold setMeasure; rfl

/-- Normalized degree measure $\mu_w(M) = \sum_{v \in M} \mu_w(v)$ of a vertex multiset `M`. -/
noncomputable def multisetMeasure {V : Type*} [Fintype V] (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (M : Multiset V) : ℝ := (M.map (vertexMeasure H w)).sum

theorem multisetMeasure_def {V : Type*} [Fintype V] (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (M : Multiset V) : multisetMeasure H w M = (M.map (vertexMeasure H w)).sum := by
  unfold multisetMeasure; rfl

theorem setMeasure_eq_div {V : Type*} [Fintype V] (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (S : Finset V) :
    setMeasure H w S = (∑ v ∈ S, weightedDeg H w v) / (2 * totalEdgeWeight H w) := by
  simp_rw [setMeasure_def, vertexMeasure_def, sum_div_eq]

@[simp]
theorem setMeasure_empty {V : Type*} [Fintype V] (H : SimpleGraph V) (w : Sym2 V → ℝ) :
    setMeasure H w ∅ = 0 := by simp [setMeasure_def]

@[simp]
theorem setMeasure_singleton {V : Type*} [Fintype V] (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (v : V) : setMeasure H w {v} = vertexMeasure H w v := by simp [setMeasure_def]

@[simp]
theorem multisetMeasure_zero {V : Type*} [Fintype V] (H : SimpleGraph V) (w : Sym2 V → ℝ) :
    multisetMeasure H w 0 = 0 := by simp [multisetMeasure_def]

@[simp]
theorem multisetMeasure_singleton {V : Type*} [Fintype V] (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (v : V) : multisetMeasure H w {v} = vertexMeasure H w v := by simp [multisetMeasure_def]

@[simp]
theorem multisetMeasure_add {V : Type*} [Fintype V] (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (M₁ M₂ : Multiset V) :
    multisetMeasure H w (M₁ + M₂) = multisetMeasure H w M₁ + multisetMeasure H w M₂ := by
  simp [multisetMeasure_def]

@[simp]
theorem multisetMeasure_coe_finset {V : Type*} [Fintype V] (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (S : Finset V) : multisetMeasure H w S.val = setMeasure H w S := by
  rw [multisetMeasure_def, setMeasure_def]; rfl

theorem vertexMeasure_nonneg {V : Type*} [Fintype V] {H : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) (v : V) : 0 ≤ vertexMeasure H w v := by
  rw [vertexMeasure_def]
  exact div_nonneg (weightedDeg_nonneg hw v) (mul_nonneg zero_le_two (totalEdgeWeight_nonneg hw))

theorem setMeasure_nonneg {V : Type*} [Fintype V] {H : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) (S : Finset V) : 0 ≤ setMeasure H w S := by
  rw [setMeasure_def]; exact Finset.sum_nonneg fun v _ ↦ vertexMeasure_nonneg hw v

theorem multisetMeasure_nonneg {V : Type*} [Fintype V] {H : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) (M : Multiset V) : 0 ≤ multisetMeasure H w M := by
  rw [multisetMeasure_def]
  refine Multiset.sum_nonneg fun x hx ↦ ?_
  obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hx
  exact vertexMeasure_nonneg hw v

theorem setMeasure_mono {V : Type*} [Fintype V] {H : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) {S T : Finset V} (hST : S ⊆ T) :
    setMeasure H w S ≤ setMeasure H w T := by
  rw [setMeasure_def, setMeasure_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg hST fun v _ _ ↦ vertexMeasure_nonneg hw v

theorem setMeasure_univ {V : Type*} [Fintype V] {H : SimpleGraph V} {w : Sym2 V → ℝ}
    (he : 0 < totalEdgeWeight H w) : setMeasure H w Finset.univ = 1 := by
  rw [setMeasure_eq_div, sum_weightedDeg_eq_two_mul_totalEdgeWeight]
  exact div_self (by positivity)

theorem setMeasure_union_le {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) (S T : Finset V) :
    setMeasure H w (S ∪ T) ≤ setMeasure H w S + setMeasure H w T := by
  rw [setMeasure_def, setMeasure_def, setMeasure_def, ← Finset.sum_union_inter]
  have hnn : 0 ≤ ∑ x ∈ S ∩ T, vertexMeasure H w x :=
    Finset.sum_nonneg fun v _ ↦ vertexMeasure_nonneg hw v
  linarith

theorem setMeasure_sdiff {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {w : Sym2 V → ℝ} (he : 0 < totalEdgeWeight H w) (R : Finset V) :
    setMeasure H w (Finset.univ \ R) = 1 - setMeasure H w R := by
  have hsum : setMeasure H w ((Finset.univ \ R) ∪ R) =
      setMeasure H w (Finset.univ \ R) + setMeasure H w R := by
    simp only [setMeasure_def, Finset.sum_union Finset.sdiff_disjoint]
  rw [Finset.sdiff_union_of_subset (subset_univ R), setMeasure_univ he] at hsum
  linarith

/-! ### Auxiliary $(q + 1)$-clique weighted graph and double-counting estimates -/

/-- The finite family of $r$-cliques in `G` containing `v` (denoted $\mathcal{Q}(v)$ for
$r = q + 1$). -/
def vertexCliqueFinset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) (v : V) : Finset (Finset V) :=
  (G.cliqueFinset r).filter (fun K ↦ v ∈ K)

theorem vertexCliqueFinset_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) (v : V) :
    vertexCliqueFinset G r v = (G.cliqueFinset r).filter (fun K ↦ v ∈ K) := by
  unfold vertexCliqueFinset; rfl

@[simp, grind =]
theorem mem_vertexCliqueFinset {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} {v : V} {K : Finset V} :
    K ∈ vertexCliqueFinset G r v ↔ G.IsNClique r K ∧ v ∈ K := by
  simp [vertexCliqueFinset_def, SimpleGraph.mem_cliqueFinset_iff]

theorem vertexCliqueFinset_subset_cliqueFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (v : V) :
    vertexCliqueFinset G r v ⊆ G.cliqueFinset r :=
  fun _ hK ↦ SimpleGraph.mem_cliqueFinset_iff.mpr (mem_vertexCliqueFinset.mp hK).1

/-- The auxiliary spanning subgraph $H \le G$ whose edges are pairs of distinct vertices contained
together in at least one $(q + 1)$-clique of `G`. -/
def cliqueAuxGraph {V : Type*} (G : SimpleGraph V) (q : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ K : Finset V, G.IsNClique (q + 1) K ∧ u ∈ K ∧ v ∈ K
  symm.symm _ _ := fun ⟨hne, K, hK, hu, hv⟩ ↦ ⟨hne.symm, K, hK, hv, hu⟩
  loopless.irrefl _ h := h.1 rfl

@[simp, grind =]
theorem cliqueAuxGraph_adj {V : Type*} {G : SimpleGraph V} {q : ℕ} {u v : V} :
    (cliqueAuxGraph G q).Adj u v ↔
      u ≠ v ∧ ∃ K : Finset V, G.IsNClique (q + 1) K ∧ u ∈ K ∧ v ∈ K := by
  unfold cliqueAuxGraph; rfl

/-- Every edge of `cliqueAuxGraph G q` is an edge of `G`. -/
theorem cliqueAuxGraph_le {V : Type*} (G : SimpleGraph V) (q : ℕ) : cliqueAuxGraph G q ≤ G :=
  fun _ _ hadj ↦
    let ⟨hne, _, hK, hu, hv⟩ := cliqueAuxGraph_adj.mp hadj
    hK.isClique hu hv hne

/-- Every independent set of `G` is also an independent set of `cliqueAuxGraph G q`. -/
theorem isIndepSet_cliqueAuxGraph_of_isIndepSet {V : Type*} {G : SimpleGraph V} {q : ℕ}
    {s : Set V} (hs : G.IsIndepSet s) : (cliqueAuxGraph G q).IsIndepSet s :=
  fun _ hu _ hv hne hadj ↦ hs hu hv hne (cliqueAuxGraph_le G q hadj)

/-- Edge weight function $w(e)$ on `cliqueAuxGraph G q` counting $(q + 1)$-cliques of `G`
containing `e` (`0` on non-edges and loops). -/
noncomputable def cliqueEdgeWeight {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ)
    (e : Sym2 V) : ℝ := by
  classical
  exact if e ∈ (cliqueAuxGraph G q).edgeSet then
    (((G.cliqueFinset (q + 1)).filter (fun K ↦ ∀ u ∈ e, u ∈ K)).card : ℝ)
  else 0

theorem cliqueEdgeWeight_def {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ) (e : Sym2 V) :
    cliqueEdgeWeight G q e =
      by
        classical
        exact if e ∈ (cliqueAuxGraph G q).edgeSet then
          (((G.cliqueFinset (q + 1)).filter (fun K ↦ ∀ u ∈ e, u ∈ K)).card : ℝ)
        else 0 := by
  unfold cliqueEdgeWeight; rfl

theorem cliqueEdgeWeight_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ)
    (e : Sym2 V) : 0 ≤ cliqueEdgeWeight G q e := by
  classical
  unfold cliqueEdgeWeight
  split_ifs <;> positivity

@[simp]
theorem cliqueEdgeWeight_diag {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ) (v : V) :
    cliqueEdgeWeight G q s(v, v) = 0 := by simp [cliqueEdgeWeight]

/-- For distinct `u ≠ v`, `cliqueEdgeWeight G q s(u, v)` counts $(q + 1)$-cliques containing both
`u` and `v`. -/
theorem cliqueEdgeWeight_mk_of_ne {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : ℕ) {u v : V} (hne : u ≠ v) :
    cliqueEdgeWeight G q s(u, v) =
      ((((G.cliqueFinset (q + 1)).filter (fun K ↦ u ∈ K ∧ v ∈ K)).card : ℕ) : ℝ) := by
  classical
  unfold cliqueEdgeWeight
  split_ifs with he
  · congr 1
    refine congr_arg Finset.card ?_
    ext K
    simp [SimpleGraph.mem_cliqueFinset_iff, and_comm]
  · rw [SimpleGraph.mem_edgeSet, cliqueAuxGraph_adj] at he
    have hemp : (G.cliqueFinset (q + 1)).filter (fun K ↦ u ∈ K ∧ v ∈ K) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun K hK ⟨hu, hv⟩ ↦
        he ⟨hne, K, SimpleGraph.mem_cliqueFinset_iff.mp hK, hu, hv⟩
    simp [hemp]

theorem cliqueEdgeWeight_pos_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ}
    {u v : V} (hadj : (cliqueAuxGraph G q).Adj u v) :
    0 < cliqueEdgeWeight G q s(u, v) := by
  classical
  rcases cliqueAuxGraph_adj.mp hadj with ⟨hne, K, hK, hu, hv⟩
  rw [cliqueEdgeWeight_mk_of_ne G q hne]
  exact Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨K, by simp [SimpleGraph.mem_cliqueFinset_iff, hK, hu, hv]⟩)

private theorem isNClique_insert_of_mem_commonNeighborsFinset {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {m : ℕ} {x : V}
    (hS : G.IsClique (S : Set V)) (hcard : S.card = m) (hx : x ∈ G.commonNeighborsFinset S) :
    G.IsNClique (m + 1) (insert x S) := by
  have hxS : x ∉ S := fun hxS ↦
    notMem_commonNeighborsOf_of_mem hxS (G.coe_commonNeighborsFinset S ▸ Finset.mem_coe.mpr hx)
  rw [SimpleGraph.isNClique_iff, Finset.coe_insert, SimpleGraph.isClique_insert_of_notMem hxS,
    Finset.card_insert_of_notMem hxS, hcard]
  exact ⟨⟨hS, fun z hz ↦ ((G.mem_commonNeighborsFinset.mp hx) z hz).symm⟩, rfl⟩

private theorem exists_isNClique_of_one_le_minCodegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} {q : ℕ} (hd : 1 ≤ minCodegree G q) :
    ∀ m ≤ q + 1, ∃ K : Finset V, G.IsNClique m K
  | 0, _ => ⟨∅, by simp⟩
  | m + 1, hm => by
      classical
      have hm_le_q : m ≤ q := Nat.le_of_succ_le_succ hm
      obtain ⟨A, hA⟩ := exists_isNClique_of_one_le_minCodegree hd m (Nat.le_succ_of_le hm_le_q)
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (hd.trans
        (minCodegree_le_card_commonNeighborsFinset_of_card_le
          (lt_card_of_one_le_minCodegree hd).le (hA.card_eq.trans_le hm_le_q)))
      exact ⟨insert x A,
        isNClique_insert_of_mem_commonNeighborsFinset hA.isClique hA.card_eq hx⟩

/-- When $\delta_q(G) \ge d$ with $d > 1$, the family of $(q + 1)$-cliques of `G` is nonempty. -/
theorem cliqueFinset_nonempty {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q d : ℕ} (hd_le : d ≤ minCodegree G q) (hd : 1 < d) :
    (G.cliqueFinset (q + 1)).Nonempty := by
  obtain ⟨K, hK⟩ := exists_isNClique_of_one_le_minCodegree
    ((Nat.one_le_of_lt hd).trans hd_le) (q + 1) le_rfl
  exact ⟨K, SimpleGraph.mem_cliqueFinset_iff.mpr hK⟩

/-- When $q \ge 1$ and $\delta_q(G) \ge d > 1$, `(cliqueAuxGraph G q, cliqueEdgeWeight G q)` has
strictly positive total edge weight. -/
theorem totalEdgeWeight_cliqueAuxGraph_pos {V : Type*} [Fintype V] {G : SimpleGraph V} {q d : ℕ}
    (hq : 1 ≤ q) (hd_le : d ≤ minCodegree G q) (hd : 1 < d) :
    0 < totalEdgeWeight (cliqueAuxGraph G q) (cliqueEdgeWeight G q) := by
  classical
  obtain ⟨K, hK_mem⟩ := cliqueFinset_nonempty hd_le hd
  have hK : G.IsNClique (q + 1) K := SimpleGraph.mem_cliqueFinset_iff.mp hK_mem
  obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp (by rw [hK.card_eq]; omega)
  have hadj : (cliqueAuxGraph G q).Adj u v := cliqueAuxGraph_adj.mpr ⟨hne, K, hK, hu, hv⟩
  rw [totalEdgeWeight_eq_sum_edgeFinset]
  exact lt_of_lt_of_le (cliqueEdgeWeight_pos_of_adj hadj)
    (Finset.single_le_sum (fun e _ ↦ cliqueEdgeWeight_nonneg G q e)
      (SimpleGraph.mem_edgeFinset.mpr hadj))

/-- Every vertex `v` in `(cliqueAuxGraph G q, cliqueEdgeWeight G q)` has weighted degree
$d_{(H, w)}(v) = q |\mathcal{Q}(v)|$. -/
theorem weightedDeg_cliqueAuxGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : ℕ) (v : V) :
    weightedDeg (cliqueAuxGraph G q) (cliqueEdgeWeight G q) v =
      (q : ℝ) * ((vertexCliqueFinset G (q + 1) v).card : ℝ) := by
  classical
  rw [weightedDeg_eq_sum_neighborFinset]
  let U : Finset V := Finset.univ.erase v
  have hsub : (cliqueAuxGraph G q).neighborFinset v ⊆ U := fun u hu ↦
    Finset.mem_erase.mpr ⟨(by simpa using hu : (cliqueAuxGraph G q).Adj v u).ne.symm, mem_univ u⟩
  have hsum_U : (∑ u ∈ (cliqueAuxGraph G q).neighborFinset v, cliqueEdgeWeight G q s(v, u)) =
      ∑ u ∈ U, cliqueEdgeWeight G q s(v, u) := by
    refine Finset.sum_subset hsub fun u hu hnot ↦ ?_
    have hvu : v ≠ u := (Finset.mem_erase.mp hu).1.symm
    rw [SimpleGraph.mem_neighborFinset, cliqueAuxGraph_adj] at hnot
    rw [cliqueEdgeWeight_mk_of_ne G q hvu]
    have hemp : (G.cliqueFinset (q + 1)).filter (fun K ↦ v ∈ K ∧ u ∈ K) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun K hK ⟨hv, huK⟩ ↦
        hnot ⟨hvu, K, SimpleGraph.mem_cliqueFinset_iff.mp hK, hv, huK⟩
    simp [hemp]
  have hterm : ∀ u ∈ U, cliqueEdgeWeight G q s(v, u) =
      ∑ K ∈ vertexCliqueFinset G (q + 1) v, (if u ∈ K then (1 : ℝ) else 0) := by
    intro u hu
    have hfeq : (G.cliqueFinset (q + 1)).filter (fun K ↦ v ∈ K ∧ u ∈ K) =
        (vertexCliqueFinset G (q + 1) v).filter (fun K ↦ u ∈ K) := by
      ext K; simp [vertexCliqueFinset_def, and_assoc]
    rw [cliqueEdgeWeight_mk_of_ne G q (Finset.mem_erase.mp hu).1.symm, hfeq, ← Finset.sum_boole]
  rw [hsum_U, Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hinner : ∀ K ∈ vertexCliqueFinset G (q + 1) v,
      (∑ u ∈ U, if u ∈ K then (1 : ℝ) else 0) = (q : ℝ) := by
    intro K hK
    rcases mem_vertexCliqueFinset.mp hK with ⟨hK_clq, hvK⟩
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : U.filter (fun u ↦ u ∈ K) = K.erase v := by ext u; simp [U]
    rw [hfilt, Finset.card_erase_of_mem hvK, hK_clq.card_eq]; simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Induced clique-pair sum identity: $\sum_{K \in \mathcal{Q}} \binom{|K \cap S|}{2} = e_w(S)$. -/
theorem sum_choose_two_inter_cliqueFinset_eq_weightedEdgeSum {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (S : Finset V) :
    (∑ K ∈ G.cliqueFinset (q + 1), (Nat.choose (K ∩ S).card 2 : ℝ)) =
      weightedEdgeSum (cliqueAuxGraph G q) (cliqueEdgeWeight G q) S := by
  classical
  have hchoose_two : ∀ m : ℕ, 2 * (Nat.choose m 2 : ℝ) = ((m * m - m : ℕ) : ℝ) := fun m ↦ by
    have hnat : 2 * m.choose 2 = m * m - m := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
      rcases m with _ | m
      · rfl
      · simp [Nat.mul_add]
    exact_mod_cast hnat
  have hprod :
      (∑ u ∈ S, ∑ v ∈ S with (cliqueAuxGraph G q).Adj u v, cliqueEdgeWeight G q s(u, v)) =
        ∑ p ∈ S.offDiag,
          (((G.cliqueFinset (q + 1)).filter (fun K ↦ p.1 ∈ K ∧ p.2 ∈ K)).card : ℝ) := by
    let g : V × V → ℝ := fun p ↦
      if (cliqueAuxGraph G q).Adj p.1 p.2 then cliqueEdgeWeight G q s(p.1, p.2) else 0
    have h1 : (∑ u ∈ S, ∑ v ∈ S with (cliqueAuxGraph G q).Adj u v, cliqueEdgeWeight G q s(u, v)) =
        ∑ p ∈ S ×ˢ S, g p := by simp only [g, Finset.sum_filter, Finset.sum_product]
    have h2 : (∑ p ∈ S ×ˢ S, g p) = ∑ p ∈ S.offDiag, g p := by
      refine (Finset.sum_subset (fun p hp ↦ ?_) fun p hp hnot ↦ ?_).symm
      · exact mem_product.mpr ⟨(mem_offDiag.mp hp).1, (mem_offDiag.mp hp).2.1⟩
      · have heq : p.1 = p.2 := by
          by_contra hne
          exact hnot (mem_offDiag.mpr ⟨(mem_product.mp hp).1, (mem_product.mp hp).2, hne⟩)
        simp [g, heq]
    rw [h1, h2]
    refine Finset.sum_congr rfl fun ⟨u, v⟩ hp ↦ ?_
    have hne : u ≠ v := (mem_offDiag.mp hp).2.2
    by_cases hadj : (cliqueAuxGraph G q).Adj u v
    · simp only [g, hadj, ↓reduceIte, cliqueEdgeWeight_mk_of_ne G q hne]
    · have hemp : (G.cliqueFinset (q + 1)).filter (fun K ↦ u ∈ K ∧ v ∈ K) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun K hK ⟨hu, hv⟩ ↦
          hadj (cliqueAuxGraph_adj.mpr ⟨hne, K, SimpleGraph.mem_cliqueFinset_iff.mp hK, hu, hv⟩)
      simp only [g, hadj, ↓reduceIte, hemp, Finset.card_empty, Nat.cast_zero]
  have h2_rhs : 2 * weightedEdgeSum (cliqueAuxGraph G q) (cliqueEdgeWeight G q) S =
      ∑ p ∈ S.offDiag,
        (((G.cliqueFinset (q + 1)).filter (fun K ↦ p.1 ∈ K ∧ p.2 ∈ K)).card : ℝ) := by
    rw [two_mul_weightedEdgeSum_eq_sum]; exact hprod
  have hswap : (∑ p ∈ S.offDiag,
      (((G.cliqueFinset (q + 1)).filter (fun K ↦ p.1 ∈ K ∧ p.2 ∈ K)).card : ℝ)) =
      ∑ K ∈ G.cliqueFinset (q + 1), 2 * (Nat.choose (K ∩ S).card 2 : ℝ) := by
    have hboole : ∀ p ∈ S.offDiag,
        (((G.cliqueFinset (q + 1)).filter (fun K ↦ p.1 ∈ K ∧ p.2 ∈ K)).card : ℝ) =
          ∑ K ∈ G.cliqueFinset (q + 1), if p.1 ∈ K ∧ p.2 ∈ K then (1 : ℝ) else 0 := by
      intro p _
      simp [Finset.sum_boole]
    rw [Finset.sum_congr rfl hboole, Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hoff : S.offDiag.filter (fun p ↦ p.1 ∈ K ∧ p.2 ∈ K) = (K ∩ S).offDiag := by
      ext ⟨u, v⟩; simp only [mem_filter, mem_offDiag, mem_inter]; tauto
    rw [hoff, Finset.offDiag_card, hchoose_two]
  rw [← Finset.mul_sum] at hswap
  linarith

/-- Total edge weight of `(cliqueAuxGraph G q, cliqueEdgeWeight G q)`:
$e_w(H) = \binom{q + 1}{2} |\mathcal{Q}|$. -/
theorem totalEdgeWeight_cliqueAuxGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : ℕ) :
    totalEdgeWeight (cliqueAuxGraph G q) (cliqueEdgeWeight G q) =
      (Nat.choose (q + 1) 2 : ℝ) * ((G.cliqueFinset (q + 1)).card : ℝ) := by
  classical
  rw [totalEdgeWeight_def, ← sum_choose_two_inter_cliqueFinset_eq_weightedEdgeSum G q Finset.univ]
  have hterm : ∀ K ∈ G.cliqueFinset (q + 1),
      (Nat.choose (K ∩ Finset.univ).card 2 : ℝ) = (Nat.choose (q + 1) 2 : ℝ) :=
    fun K hK ↦ by rw [Finset.inter_univ, (SimpleGraph.mem_cliqueFinset_iff.mp hK).card_eq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Vertex measure in `(cliqueAuxGraph G q, cliqueEdgeWeight G q)` for $q \ge 1$:
$\mu_w(v) = |\mathcal{Q}(v)| / ((q + 1) |\mathcal{Q}|)$. -/
theorem vertexMeasure_cliqueAuxGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {q : ℕ} (hq : 1 ≤ q) (v : V) :
    vertexMeasure (cliqueAuxGraph G q) (cliqueEdgeWeight G q) v =
      ((vertexCliqueFinset G (q + 1) v).card : ℝ) /
        (((q : ℝ) + 1) * ((G.cliqueFinset (q + 1)).card : ℝ)) := by
  rw [vertexMeasure_def, weightedDeg_cliqueAuxGraph, totalEdgeWeight_cliqueAuxGraph]
  have h2choose : 2 * (Nat.choose (q + 1) 2 : ℝ) = (q : ℝ) * ((q : ℝ) + 1) := by
    have hnat : 2 * (q + 1).choose 2 = q * (q + 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (q + 1)).two_dvd,
        Nat.add_sub_cancel, mul_comm]
    exact_mod_cast hnat
  have hden : 2 * ((Nat.choose (q + 1) 2 : ℝ) * ((G.cliqueFinset (q + 1)).card : ℝ)) =
      (q : ℝ) * (((q : ℝ) + 1) * ((G.cliqueFinset (q + 1)).card : ℝ)) := by
    calc
      2 * ((Nat.choose (q + 1) 2 : ℝ) * ((G.cliqueFinset (q + 1)).card : ℝ))
        = (2 * (Nat.choose (q + 1) 2 : ℝ)) * ((G.cliqueFinset (q + 1)).card : ℝ) := by ring
      _ = (q : ℝ) * (((q : ℝ) + 1) * ((G.cliqueFinset (q + 1)).card : ℝ)) := by
          rw [h2choose]; ring
  rw [hden, mul_div_mul_left _ _ (by positivity : (q : ℝ) ≠ 0)]

/-- Double-counting incidence between vertices in `S` and $r$-cliques:
$\sum_{u \in S} |\mathcal{Q}_r(u)| = \sum_{K \in \mathcal{Q}_r} |K \cap S|$. -/
theorem sum_card_vertexCliqueFinset_eq_sum_card_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (S : Finset V) :
    (∑ u ∈ S, (vertexCliqueFinset G r u).card) =
      ∑ K ∈ G.cliqueFinset r, (K ∩ S).card := by
  classical
  have hlhs : ∀ u ∈ S, (vertexCliqueFinset G r u).card =
      ∑ K ∈ G.cliqueFinset r, if u ∈ K then 1 else 0 := by
    intro u _; rw [vertexCliqueFinset_def, Finset.card_filter]
  rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [← Finset.card_filter]; congr 1; ext u; simp [and_comm]

/-- Subset measure in `(cliqueAuxGraph G q, cliqueEdgeWeight G q)` for $q \ge 1$:
$\mu_w(S) = (\sum_{u \in S} |\mathcal{Q}(u)|) / ((q + 1) |\mathcal{Q}|)$. -/
theorem setMeasure_cliqueAuxGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {q : ℕ} (hq : 1 ≤ q) (S : Finset V) :
    setMeasure (cliqueAuxGraph G q) (cliqueEdgeWeight G q) S =
      (∑ u ∈ S, ((vertexCliqueFinset G (q + 1) u).card : ℝ)) /
        (((q : ℝ) + 1) * ((G.cliqueFinset (q + 1)).card : ℝ)) := by
  rw [setMeasure_def, ← sum_div_eq]
  exact Finset.sum_congr rfl fun u _ ↦ vertexMeasure_cliqueAuxGraph G hq u

private theorem mul_card_le_mul_card_of_forall_filter {α β : Type*}
    (A : Finset α) (B : Finset β) (R : α → β → Prop) [∀ a b, Decidable (R a b)] {k m : ℕ}
    (hA : ∀ a ∈ A, k ≤ (B.filter (R a ·)).card)
    (hB : ∀ b ∈ B, (A.filter (R · b)).card ≤ m) : k * A.card ≤ m * B.card := by
  calc
    k * A.card = ∑ _ ∈ A, k := by simp [mul_comm]
    _ ≤ ∑ a ∈ A, (B.filter (R a ·)).card := Finset.sum_le_sum hA
    _ = ∑ b ∈ B, (A.filter (R · b)).card := by simp_rw [Finset.card_filter]; exact Finset.sum_comm
    _ ≤ ∑ _ ∈ B, m := Finset.sum_le_sum hB
    _ = m * B.card := by simp [mul_comm]

private theorem card_clique_replacements_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q d : ℕ} (hd_le : d ≤ minCodegree G q)
    {K : Finset V} (hK : G.IsNClique (q + 1) K) {w₀ : V} (hw₀ : w₀ ∈ K) :
    d - 1 ≤ ((G.cliqueFinset (q + 1)).filter (fun K' ↦ w₀ ∉ K' ∧ K.erase w₀ ⊆ K')).card := by
  let S : Finset V := K.erase w₀
  have hS_card : S.card = q := by
    rw [Finset.card_erase_of_mem hw₀, hK.card_eq, Nat.add_sub_cancel]
  have hd_cn : d ≤ (G.commonNeighborsFinset S).card :=
    hd_le.trans (minCodegree_le_card_commonNeighborsFinset hS_card)
  have hw₀_cn : w₀ ∈ G.commonNeighborsFinset S := G.mem_commonNeighborsFinset.mpr
    fun z hz ↦ hK.isClique (Finset.mem_of_mem_erase hz) hw₀ (Finset.ne_of_mem_erase hz)
  let N' : Finset V := (G.commonNeighborsFinset S).erase w₀
  have hN'_card : d - 1 ≤ N'.card := by rw [Finset.card_erase_of_mem hw₀_cn]; omega
  let emb : V → Finset V := fun x ↦ insert x S
  have hinj : Set.InjOn emb (N' : Set V) := by
    intro x hx y _ hxy
    have hxS : x ∉ S := fun hxS ↦ notMem_commonNeighborsOf_of_mem hxS
      (G.coe_commonNeighborsFinset S ▸ Finset.mem_coe.mpr (Finset.mem_of_mem_erase hx))
    have hmem : x ∈ insert y S := by
      change insert x S = insert y S at hxy; rw [← hxy]; exact mem_insert_self x S
    rcases Finset.mem_insert.mp hmem with h_eq | hx_in
    · exact h_eq
    · exact False.elim (hxS hx_in)
  have hsub : N'.image emb ⊆
      (G.cliqueFinset (q + 1)).filter (fun K' ↦ w₀ ∉ K' ∧ S ⊆ K') := by
    intro K' hK'
    obtain ⟨x, hxN', rfl⟩ := Finset.mem_image.mp hK'
    rcases Finset.mem_erase.mp hxN' with ⟨hxw, hx_cn⟩
    have hclq := isNClique_insert_of_mem_commonNeighborsFinset
      (hK.isClique.subset (Finset.erase_subset w₀ K)) hS_card hx_cn
    have hw₀_not : w₀ ∉ insert x S := fun hw ↦
      (mem_insert.mp hw).elim (fun h ↦ hxw h.symm) (fun h ↦ (mem_erase.mp h).1 rfl)
    exact Finset.mem_filter.mpr
      ⟨SimpleGraph.mem_cliqueFinset_iff.mpr hclq, hw₀_not, Finset.subset_insert x S⟩
  exact hN'_card.trans ((Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub))

private theorem exists_eq_insert_erase_of_erase_subset {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {q : ℕ} {K K' : Finset V} (hK : G.IsNClique (q + 1) K)
    (hK' : G.IsNClique (q + 1) K') {w₀ : V} (hw₀ : w₀ ∈ K) (hsub : K.erase w₀ ⊆ K') :
    ∃ y ∈ K', y ∉ K.erase w₀ ∧ insert w₀ (K'.erase y) = K := by
  have hlt : (K.erase w₀).card < K'.card := by
    rw [Finset.card_erase_of_mem hw₀, hK.card_eq, hK'.card_eq]; omega
  obtain ⟨y, hyK', hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hsub_erase : K.erase w₀ ⊆ K'.erase y :=
    fun z hz ↦ Finset.mem_erase.mpr ⟨fun hzy ↦ hy_not (hzy ▸ hz), hsub hz⟩
  have heq : K.erase w₀ = K'.erase y := Finset.eq_of_subset_of_card_le hsub_erase
    (by rw [Finset.card_erase_of_mem hyK', Finset.card_erase_of_mem hw₀, hK'.card_eq, hK.card_eq])
  exact ⟨y, hyK', hy_not, by rw [← heq, Finset.insert_erase hw₀]⟩

/-- Double-counting codegree lower bound on weighted degrees: for every edge $uv \in E(H)$ and
every $d \le \delta_q(G)$, $(d - 1) w(uv) \le d_{(H, w)}(v)$. -/
theorem weightedDeg_cliqueAuxGraph_ge_sub_one_mul {V : Type*} [Fintype V]
    {G : SimpleGraph V} {q d : ℕ} (hd_le : d ≤ minCodegree G q) {u v : V}
    (hadj : (cliqueAuxGraph G q).Adj u v) :
    ((d : ℝ) - 1) * cliqueEdgeWeight G q s(u, v) ≤
      weightedDeg (cliqueAuxGraph G q) (cliqueEdgeWeight G q) v := by
  classical
  rcases eq_or_ne d 0 with rfl | hd_pos
  · have hnonneg := cliqueEdgeWeight_nonneg G q s(u, v)
    have hdeg := weightedDeg_nonneg (H := cliqueAuxGraph G q)
      (fun e _ ↦ cliqueEdgeWeight_nonneg G q e) v
    push_cast
    linarith
  have huv : u ≠ v := hadj.ne
  let Q_uv := (G.cliqueFinset (q + 1)).filter (fun K ↦ u ∈ K ∧ v ∈ K)
  let Q_v := vertexCliqueFinset G (q + 1) v
  have hnat : (d - 1) * Q_uv.card ≤ q * Q_v.card := by
    refine mul_card_le_mul_card_of_forall_filter Q_uv Q_v (fun K K' ↦ u ∉ K' ∧ K.erase u ⊆ K')
      (fun K hK ↦ ?_) (fun K' hK' ↦ ?_)
    · rcases mem_filter.mp hK with ⟨hK_mem, huK, hvK⟩
      have hvS : v ∈ K.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvK⟩
      have hfeq : Q_v.filter (fun K' ↦ u ∉ K' ∧ K.erase u ⊆ K') =
          (G.cliqueFinset (q + 1)).filter (fun K' ↦ u ∉ K' ∧ K.erase u ⊆ K') := by
        ext K'
        simp only [Q_v, mem_filter, mem_vertexCliqueFinset, SimpleGraph.mem_cliqueFinset_iff]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3 hvS⟩, h2, h3⟩⟩
      rw [hfeq]
      exact card_clique_replacements_ge hd_le (SimpleGraph.mem_cliqueFinset_iff.mp hK_mem) huK
    · rcases mem_vertexCliqueFinset.mp hK' with ⟨hK'_clq, hvK'⟩
      by_cases huK' : u ∈ K'
      · simp [huK']
      · have hsub : Q_uv.filter (fun K ↦ u ∉ K' ∧ K.erase u ⊆ K') ⊆
            (K'.erase v).image (fun y ↦ insert u (K'.erase y)) := by
          intro K hK
          rcases mem_filter.mp hK with ⟨hK_uv, -, hsubK'⟩
          rcases mem_filter.mp hK_uv with ⟨hK_mem, huK, hvK⟩
          obtain ⟨y, hyK', hy_not, hK_eq⟩ := exists_eq_insert_erase_of_erase_subset
            (SimpleGraph.mem_cliqueFinset_iff.mp hK_mem) hK'_clq huK hsubK'
          have hyv : y ≠ v := fun h ↦ hy_not (h ▸ Finset.mem_erase.mpr ⟨huv.symm, hvK⟩)
          exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hyv, hyK'⟩, hK_eq⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq
          (by rw [Finset.card_erase_of_mem hvK', hK'_clq.card_eq, Nat.add_sub_cancel]))
  have hreal : (((d - 1 : ℕ) : ℝ)) * (Q_uv.card : ℝ) ≤ (q : ℝ) * (Q_v.card : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_sub (Nat.pos_of_ne_zero hd_pos), Nat.cast_one] at hreal
  rwa [cliqueEdgeWeight_mk_of_ne G q huv, weightedDeg_cliqueAuxGraph]

/-- Edge weight upper bound in `(cliqueAuxGraph G q, cliqueEdgeWeight G q)` for $\delta_q(G) \ge d$
and $d > 1$: $w(uv) \le \min\{d_{(H, w)}(u), d_{(H, w)}(v)\} / (d - 1)$. -/
theorem cliqueEdgeWeight_le_min_weightedDeg_div {V : Type*} [Fintype V]
    {G : SimpleGraph V} {q d : ℕ} (hd_le : d ≤ minCodegree G q) (hd : 1 < d) {u v : V}
    (hadj : (cliqueAuxGraph G q).Adj u v) :
    cliqueEdgeWeight G q s(u, v) ≤
      min (weightedDeg (cliqueAuxGraph G q) (cliqueEdgeWeight G q) u)
        (weightedDeg (cliqueAuxGraph G q) (cliqueEdgeWeight G q) v) / ((d : ℝ) - 1) := by
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [le_div_iff₀ hd_sub_pos, mul_comm]
  refine le_min ?_ (weightedDeg_cliqueAuxGraph_ge_sub_one_mul hd_le hadj)
  simpa [Sym2.eq_swap] using weightedDeg_cliqueAuxGraph_ge_sub_one_mul hd_le hadj.symm

/-- Vertex measure upper bound in `(cliqueAuxGraph G q, cliqueEdgeWeight G q)` for $q \ge 1$ and
$\delta_q(G) \ge d > 1$: $\mu_w(v) \le 1 / (d - 1)$ for every vertex `v`. -/
theorem vertexMeasure_cliqueAuxGraph_le {V : Type*} [Fintype V] {G : SimpleGraph V} {q d : ℕ}
    (hq : 1 ≤ q) (hd_le : d ≤ minCodegree G q) (hd : 1 < d) (v : V) :
    vertexMeasure (cliqueAuxGraph G q) (cliqueEdgeWeight G q) v ≤ 1 / ((d : ℝ) - 1) := by
  classical
  let Q := G.cliqueFinset (q + 1)
  let Q_v := vertexCliqueFinset G (q + 1) v
  have hnat : (d - 1) * Q_v.card ≤ (q + 1) * Q.card := by
    refine mul_card_le_mul_card_of_forall_filter Q_v Q (fun K K' ↦ v ∉ K' ∧ K.erase v ⊆ K')
      (fun K hK ↦ card_clique_replacements_ge hd_le (mem_vertexCliqueFinset.mp hK).1
        (mem_vertexCliqueFinset.mp hK).2)
      (fun K' hK' ↦ ?_)
    have hK'_clq := SimpleGraph.mem_cliqueFinset_iff.mp hK'
    by_cases hvK' : v ∈ K'
    · simp [hvK']
    · have hsub : Q_v.filter (fun K ↦ v ∉ K' ∧ K.erase v ⊆ K') ⊆
          K'.image (fun y ↦ insert v (K'.erase y)) := by
        intro K hK
        rcases mem_filter.mp hK with ⟨hK_v, -, hsubK'⟩
        rcases mem_vertexCliqueFinset.mp hK_v with ⟨hK_clq, hvK⟩
        obtain ⟨y, hyK', -, hK_eq⟩ :=
          exists_eq_insert_erase_of_erase_subset hK_clq hK'_clq hvK hsubK'
        exact Finset.mem_image.mpr ⟨y, hyK', hK_eq⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq hK'_clq.card_eq)
  have hQ_pos : 0 < (Q.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.Nonempty.card_pos (cliqueFinset_nonempty hd_le hd))
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    linarith
  have hreal : ((d : ℝ) - 1) * (Q_v.card : ℝ) ≤ ((q : ℝ) + 1) * (Q.card : ℝ) := by
    have hcast : (((d - 1 : ℕ) : ℝ)) * (Q_v.card : ℝ) ≤ (((q + 1 : ℕ) : ℝ)) * (Q.card : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub (Nat.one_le_of_lt hd), Nat.cast_one, Nat.cast_add, Nat.cast_one] at hcast
  rw [vertexMeasure_cliqueAuxGraph G hq v, div_le_div_iff₀ (by positivity) hd_sub_pos]
  linarith

end Papers.arxiv_2608_16740
