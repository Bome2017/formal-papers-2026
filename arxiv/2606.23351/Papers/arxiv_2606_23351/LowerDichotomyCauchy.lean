module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinghua Deng, Jianfeng Hou, "Fixed-density
   profiles for the semi-induced 4-vertex star", arXiv:2606.23351,
   https://arxiv.org/abs/2606.23351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2606_23351.Preliminary

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Filter.IsBounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Lower Structural Dichotomy and Cauchy Degree-Square Branch

Complete formalization under standard Lean axioms of the lower extremal structural dichotomy and
the Cauchy degree-square lower bound branch for `arXiv:2606.23351` (*Fixed-density profiles for
the semi-induced 4-vertex star* by Jinghua Deng and Jianfeng Hou).

## Main declarations

* `Papers.arxiv_2606_23351.lowerLowSet`, `lowerHighSet`, `mem_lowerLowSet_iff`,
  `mem_lowerHighSet_iff`, `card_lowerLowSet_add_card_lowerHighSet`: the low-degree vertex set
  $S(G) = \{v \in V : d(v) \le \delta(G) + 1\}$ and high-degree complement
  $L(G) = \{v \in V : \delta(G) + 2 \le d(v)\} = V \setminus S(G)$.
* `Papers.arxiv_2606_23351.lower_transfer_degree_le_succ_nat`,
  `lower_transfer_degree_sub_le_one_nat`, `lower_transfer_degree_le_succ`,
  `lower_transfer_degree_sub_le_one`, `lower_transfer_dominates_nat`,
  `lower_transfer_dominates`, `lower_transfer_neighborSet_sdiff_subset`,
  `lemma_lower_transfer`: single-edge lower transfer rules forcing $|d(u) - d(v)| \le 1$ when
  $d(u) + d(v) < 2|V|/3$ and neighborhood domination when $d(u) \le d(v)$ and
  $d(u) + d(v) \ge 2|V|/3$.
* `Papers.arxiv_2606_23351.lowerHighSet_degree_add_minDegree_ge_nat`,
  `lowerHighSet_degree_add_minDegree_ge`, `lowerLowSet_isIndepSet_of_card_lowerHighSet`,
  `lower_dichotomy`: every chosen lower-extremal graph either satisfies
  $|L(G)| \le \delta(G) + 1$ or is a threshold graph.
* `Papers.arxiv_2606_23351.s21Density_ge_cauchy_sub`, `lemma_cauchy_of_forall_pos`,
  `lemma_cauchy`, `lemma_cauchy_limit`: exact finite-$n$ Cauchy–Schwarz lower bound on
  $p(S_{2,1}, G)$ and asymptotic quasi-star lower bound $\mathrm{cc}(\beta)$ under
  $\sigma(G_n) \le \sigma_*(\beta) + o(1)$.
* `Papers.arxiv_2606_23351.sigmaNorm_le_edgeDensity_sub_minDegree`,
  `one_sub_sqrt_sub_inv_le_minDegree_div`, `sigmaNorm_le_sigmaStar_add`,
  `quasiStarProfile_sub_three_div_le_s21Density`, `mBeta_sub_three_div_le_s21Density`,
  `cauchy_branch_liminf_ge_of_eventually`, `cauchy_branch_liminf_ge`,
  `cauchy_branch_limit_ge`, `cauchy_branch_liminf_ge_of_edgeDensityNormalized`,
  `cauchy_branch_limit_ge_of_edgeDensityNormalized`: quantitative finite-$n$ bounds and asymptotic
  $M(\beta)$ lower bound when $|L(G_n)| \le \delta(G_n) + 1$.

## Source correspondence

* `main.tex`:
  * Section 4, Lemma 4.1 (`\label{prop:lower-dichotomy}`, lines 1747–1758, 1889–1935,
    `\eqref{eq:L-low}`): `lowerLowSet`, `lowerHighSet`, `lowerHighSet_degree_add_minDegree_ge`,
    `lowerLowSet_isIndepSet_of_card_lowerHighSet`, `lower_dichotomy`.
  * Section 4, Lemma 4.2 (`\label{lem:cauchy-branch}`, lines 1763–1773, 2015–2121,
    `\eqref{eq:sigma-bound-alpha}`, `\eqref{eq:alpha-beta-bound}`, `\eqref{eq:sigma-upper-Gn}`,
    `\eqref{eq:cauchy-branch-estimate}`): `sigmaNorm_le_edgeDensity_sub_minDegree`,
    `one_sub_sqrt_sub_inv_le_minDegree_div`, `sigmaNorm_le_sigmaStar_add`,
    `quasiStarProfile_sub_three_div_le_s21Density`, `mBeta_sub_three_div_le_s21Density`,
    `cauchy_branch_liminf_ge`, `cauchy_branch_limit_ge`.
  * Section 4.1, Lemma 4.4 (`\label{lem:lower-transfer}`, lines 1860–1887):
    `lower_transfer_degree_sub_le_one`, `lower_transfer_dominates`, `lemma_lower_transfer`.
  * Section 4.2, Lemma 4.5 (`\label{lem:cauchy}`, lines 1953–2013,
    `\eqref{eq:cauchy-lower-l45}`, `\eqref{eq:denom-l45}`, `\eqref{eq:num-l45}`,
    `\eqref{eq:sigma-star-gap}`): `s21Density_ge_cauchy_sub`, `lemma_cauchy`,
    `lemma_cauchy_of_forall_pos`, `lemma_cauchy_limit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23351

open Filter Topology

/-! ### 1. Low-Degree and High-Degree Vertex Partition Sets -/

/-- Low-degree vertex set $S(G) = \{v \in V : d(v) \le \delta(G) + 1\}$ of vertices whose degree
exceeds the minimum degree by at most $1$. -/
def lowerLowSet {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  Finset.univ.filter fun v ↦ G.degree v ≤ G.minDegree + 1

theorem lowerLowSet_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    lowerLowSet G = Finset.univ.filter fun v ↦ G.degree v ≤ G.minDegree + 1 := by rfl

/-- Membership characterization for `lowerLowSet`. -/
@[simp, grind =]
theorem mem_lowerLowSet_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} :
    v ∈ lowerLowSet G ↔ G.degree v ≤ G.minDegree + 1 := by
  simp [lowerLowSet]

/-- High-degree vertex set $L(G) = \{v \in V : \delta(G) + 2 \le d(v)\} = V \setminus S(G)$ of
vertices whose degree exceeds the minimum degree by at least $2$. -/
def lowerHighSet {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  Finset.univ.filter fun v ↦ G.minDegree + 2 ≤ G.degree v

theorem lowerHighSet_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    lowerHighSet G = Finset.univ.filter fun v ↦ G.minDegree + 2 ≤ G.degree v := by rfl

/-- Membership characterization for `lowerHighSet`. -/
@[simp, grind =]
theorem mem_lowerHighSet_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} :
    v ∈ lowerHighSet G ↔ G.minDegree + 2 ≤ G.degree v := by
  simp [lowerHighSet]

/-- Complementarity between `lowerHighSet` and `lowerLowSet`. -/
theorem mem_lowerHighSet_iff_notMem_lowerLowSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} :
    v ∈ lowerHighSet G ↔ v ∉ lowerLowSet G := by
  rw [mem_lowerHighSet_iff, mem_lowerLowSet_iff]
  omega

/-- Disjointness of `lowerLowSet` and `lowerHighSet`. -/
theorem disjoint_lowerLowSet_lowerHighSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Disjoint (lowerLowSet G) (lowerHighSet G) := by
  rw [Finset.disjoint_left]
  intro v hvS hvL
  have h1 := mem_lowerLowSet_iff.mp hvS
  have h2 := mem_lowerHighSet_iff.mp hvL
  omega

/-- Exact vertex-count partition identity $|S(G)| + |L(G)| = |V|$. -/
theorem card_lowerLowSet_add_card_lowerHighSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (lowerLowSet G).card + (lowerHighSet G).card = Fintype.card V := by
  classical
  have hunion : lowerLowSet G ∪ lowerHighSet G = Finset.univ := by
    ext v
    simp only [Finset.mem_union, mem_lowerLowSet_iff, mem_lowerHighSet_iff, Finset.mem_univ,
      iff_true]
    omega
  rw [← Finset.card_union_of_disjoint (disjoint_lowerLowSet_lowerHighSet G), hunion,
    Finset.card_univ]

/-! ### 2. Single-Edge Lower Transfer Rules -/

/-- Natural-number one-sided lower transfer rule: in a chosen lower-extremal graph $G$, if
$3(d(u) + d(v)) < 2|V|$, then $d(u) \le d(v) + 1$. -/
theorem lower_transfer_degree_le_succ_nat {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsChosenLowerExtremal G) {u v : V}
    (hsum : 3 * (G.degree u + G.degree v) < 2 * Fintype.card V) :
    G.degree u ≤ G.degree v + 1 := by
  classical
  by_contra hgt
  have hnot_dom : ¬ G.Dominates u v := fun hdom ↦ by have := hdom.degree_le; omega
  rw [SimpleGraph.dominates_iff] at hnot_dom
  push Not at hnot_dom
  obtain ⟨w, hwv, huw, hnvw⟩ := hnot_dom
  have huv : u ≠ v := fun heq ↦ by subst heq; omega
  have hvw : v ≠ w := hwv.symm
  obtain ⟨hmin_cnt, _⟩ := (isChosenLowerExtremal_iff G).mp hG
  obtain ⟨hcard, hcnt_sub, _⟩ := lemma_transfer G huv hvw huw hnvw
  have hfac1 : 1 ≤ (G.degree u : ℤ) - (G.degree v : ℤ) - 1 := by omega
  have hfac2 : 3 * (G.degree u : ℤ) + 3 * (G.degree v : ℤ) - 2 * (Fintype.card V : ℤ) ≤ -1 := by
    omega
  have hprod_neg : ((G.degree u : ℤ) - (G.degree v : ℤ) - 1) *
      (3 * (G.degree u : ℤ) + 3 * (G.degree v : ℤ) - 2 * (Fintype.card V : ℤ)) ≤ -1 := by
    nlinarith
  have hcnt_ge : s21Count G ≤ s21Count (swapEdge G u v w hvw) := hmin_cnt _ hcard
  omega

/-- Natural-number symmetric lower transfer rule: in a chosen lower-extremal graph $G$, if
$3(d(u) + d(v)) < 2|V|$, then $|d(u) - d(v)| \le 1$. -/
theorem lower_transfer_degree_sub_le_one_nat {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsChosenLowerExtremal G) {u v : V}
    (hsum : 3 * (G.degree u + G.degree v) < 2 * Fintype.card V) :
    |(G.degree u : ℤ) - (G.degree v : ℤ)| ≤ 1 := by
  have h1 := lower_transfer_degree_le_succ_nat G hG hsum
  have h2 := lower_transfer_degree_le_succ_nat G hG (u := v) (v := u) (by omega)
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- Real-cast one-sided lower transfer rule: in a chosen lower-extremal graph $G$, if
$d(u) + d(v) < 2|V|/3$, then $d(u) \le d(v) + 1$. -/
theorem lower_transfer_degree_le_succ {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsChosenLowerExtremal G) {u v : V}
    (hsum : (G.degree u : ℝ) + (G.degree v : ℝ) < 2 * (Fintype.card V : ℝ) / 3) :
    G.degree u ≤ G.degree v + 1 := by
  refine lower_transfer_degree_le_succ_nat G hG ?_
  have hsum' : (3 * (G.degree u + G.degree v) : ℝ) < (2 * Fintype.card V : ℝ) := by linarith
  exact_mod_cast hsum'

/-- Real-cast symmetric lower transfer rule: in a chosen lower-extremal graph $G$, if
$d(u) + d(v) < 2|V|/3$, then $|d(u) - d(v)| \le 1$. -/
theorem lower_transfer_degree_sub_le_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsChosenLowerExtremal G) {u v : V}
    (hsum : (G.degree u : ℝ) + (G.degree v : ℝ) < 2 * (Fintype.card V : ℝ) / 3) :
    |(G.degree u : ℤ) - (G.degree v : ℤ)| ≤ 1 := by
  refine lower_transfer_degree_sub_le_one_nat G hG ?_
  have hsum' : (3 * (G.degree u + G.degree v) : ℝ) < (2 * Fintype.card V : ℝ) := by linarith
  exact_mod_cast hsum'

/-- Natural-number domination lower transfer rule: in a chosen lower-extremal graph $G$, if
$d(u) \le d(v)$ and $2|V| \le 3(d(u) + d(v))$, then $v$ dominates $u$. -/
theorem lower_transfer_dominates_nat {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsChosenLowerExtremal G) {u v : V}
    (hdeg : G.degree u ≤ G.degree v)
    (hsum : 2 * Fintype.card V ≤ 3 * (G.degree u + G.degree v)) :
    G.Dominates u v := by
  classical
  rw [SimpleGraph.dominates_iff]
  intro w hwv huw
  by_contra hnvw
  have huv : u ≠ v := fun heq ↦ hnvw (heq ▸ huw)
  have hvw : v ≠ w := hwv.symm
  obtain ⟨hmin_cnt, hmax_sq⟩ := (isChosenLowerExtremal_iff G).mp hG
  obtain ⟨hcard, hcnt_sub, hsq_sub⟩ := lemma_transfer G huv hvw huw hnvw
  let G' := swapEdge G u v w hvw
  have hfac1 : (G.degree u : ℤ) - (G.degree v : ℤ) - 1 < 0 := by omega
  have hfac2 : 0 ≤ 3 * (G.degree u : ℤ) + 3 * (G.degree v : ℤ) - 2 * (Fintype.card V : ℤ) := by
    omega
  have hprod_np := mul_nonpos_of_nonpos_of_nonneg hfac1.le hfac2
  have hcnt_le : s21Count G' ≤ s21Count G := by
    change (s21Count G' : ℤ) - (s21Count G : ℤ) = _ at hcnt_sub; omega
  have hcnt_eq : s21Count G' = s21Count G := le_antisymm hcnt_le (hmin_cnt G' hcard)
  have hsq_le : degreeSqSum G' ≤ degreeSqSum G := hmax_sq G' hcard hcnt_eq
  change (degreeSqSum G' : ℤ) - (degreeSqSum G : ℤ) = _ at hsq_sub
  omega

/-- Real-cast domination lower transfer rule: in a chosen lower-extremal graph $G$, if
$d(u) \le d(v)$ and $2|V|/3 \le d(u) + d(v)$, then $v$ dominates $u$. -/
theorem lower_transfer_dominates {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsChosenLowerExtremal G) {u v : V}
    (hdeg : G.degree u ≤ G.degree v)
    (hsum : 2 * (Fintype.card V : ℝ) / 3 ≤ (G.degree u : ℝ) + (G.degree v : ℝ)) :
    G.Dominates u v := by
  refine lower_transfer_dominates_nat G hG hdeg ?_
  have hsum' : (2 * Fintype.card V : ℝ) ≤ (3 * (G.degree u + G.degree v) : ℝ) := by linarith
  exact_mod_cast hsum'

/-- Deleted-neighborhood inclusion form of the domination lower transfer rule: in a chosen
lower-extremal graph $G$, if $d(u) \le d(v)$ and $2|V|/3 \le d(u) + d(v)$, then
$N(u) \setminus \{v\} \subseteq N(v) \setminus \{u\}$. -/
theorem lower_transfer_neighborSet_sdiff_subset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsChosenLowerExtremal G) {u v : V}
    (hdeg : G.degree u ≤ G.degree v)
    (hsum : 2 * (Fintype.card V : ℝ) / 3 ≤ (G.degree u : ℝ) + (G.degree v : ℝ)) :
    G.neighborSet u \ {v} ⊆ G.neighborSet v \ {u} :=
  SimpleGraph.dominates_iff_neighborSet_sdiff_subset.mp
    (lower_transfer_dominates G hG hdeg hsum)

/-- Bundled lower transfer rules for a chosen lower-extremal graph $G$: if $d(u) + d(v) < 2|V|/3$
then $|d(u) - d(v)| \le 1$, whereas if $d(u) \le d(v)$ and $2|V|/3 \le d(u) + d(v)$ then $v$
dominates $u$ and $N(u) \setminus \{v\} \subseteq N(v) \setminus \{u\}$. -/
theorem lemma_lower_transfer {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsChosenLowerExtremal G) {u v : V} :
    ((G.degree u : ℝ) + (G.degree v : ℝ) < 2 * (Fintype.card V : ℝ) / 3 →
      |(G.degree u : ℤ) - (G.degree v : ℤ)| ≤ 1) ∧
    (G.degree u ≤ G.degree v →
      2 * (Fintype.card V : ℝ) / 3 ≤ (G.degree u : ℝ) + (G.degree v : ℝ) →
      G.Dominates u v ∧ G.neighborSet u \ {v} ⊆ G.neighborSet v \ {u}) :=
  ⟨lower_transfer_degree_sub_le_one G hG, fun hdeg hsum ↦
    ⟨lower_transfer_dominates G hG hdeg hsum,
     lower_transfer_neighborSet_sdiff_subset G hG hdeg hsum⟩⟩

/-! ### 3. Structural Dichotomy for Chosen Lower-Extremal Graphs -/

private lemma dominates_of_degree_le_of_or {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x y : V} (hdeg : G.degree x ≤ G.degree y)
    (hor : G.Dominates x y ∨ G.Dominates y x) :
    G.Dominates x y := by
  rcases hor with hxy | hyx
  · exact hxy
  · classical
    have hdeg_eq : G.degree x = G.degree y := le_antisymm hdeg hyx.degree_le
    have hsplit (a b : V) : G.degree a =
        (G.neighborFinset a \ {b}).card + (if G.Adj a b then 1 else 0) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.sdiff_singleton_eq_erase]
      split_ifs with hadj
      · exact (Finset.card_erase_add_one ((SimpleGraph.mem_neighborFinset G a b).mpr hadj)).symm
      · have hm : b ∉ G.neighborFinset a :=
          fun h ↦ hadj ((SimpleGraph.mem_neighborFinset G a b).mp h)
        rw [Finset.erase_eq_of_notMem hm, add_zero]
    have hcard : (G.neighborFinset x \ {y}).card = (G.neighborFinset y \ {x}).card := by
      have h1 := hsplit x y
      have h2 := hsplit y x
      have hadj_eq : (if G.Adj x y then 1 else 0) = (if G.Adj y x then 1 else 0) := by
        simp [G.adj_comm]
      omega
    have hsub : G.neighborFinset y \ {x} ⊆ G.neighborFinset x \ {y} := by
      intro w hw
      simp only [Finset.mem_sdiff, Finset.mem_singleton, SimpleGraph.mem_neighborFinset] at hw ⊢
      exact ⟨hyx w hw.2 hw.1, fun hwy ↦ G.loopless.irrefl y (hwy ▸ hw.1)⟩
    have heq := Finset.eq_of_subset_of_card_le hsub hcard.le
    rw [SimpleGraph.dominates_iff]
    intro w hwy hxw
    have hw_mem : w ∈ G.neighborFinset x \ {y} :=
      Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G x w).mpr hxw,
        Finset.notMem_singleton.mpr hwy⟩
    rw [← heq] at hw_mem
    exact (SimpleGraph.mem_neighborFinset G y w).mp (Finset.mem_sdiff.mp hw_mem).1

private lemma isThresholdGraph_of_forall_dominates_or {V : Type*} [Finite V] {G : SimpleGraph V}
    (htot : ∀ x y : V, G.Dominates x y ∨ G.Dominates y x) :
    G.IsThresholdGraph := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let σ : Equiv.Perm (Fin (Fintype.card V)) := Tuple.sort (fun i ↦ G.degree (e i))
  refine SimpleGraph.isThresholdGraph_iff_exists_dominates_ordering.mpr ⟨σ.trans e, ?_⟩
  intro i j hij
  have hdeg : G.degree (e (σ i)) ≤ G.degree (e (σ j)) :=
    Tuple.monotone_sort (fun k ↦ G.degree (e k)) hij.le
  exact dominates_of_degree_le_of_or hdeg (htot (e (σ i)) (e (σ j)))

/-- Natural-number degree-sum lower bound for vertices in `lowerHighSet G`: in a chosen
lower-extremal graph $G$, every $u \in L(G)$ satisfies $2|V| \le 3(d(u) + \delta(G))$. -/
theorem lowerHighSet_degree_add_minDegree_ge_nat {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsChosenLowerExtremal G) {u : V}
    (hu : u ∈ lowerHighSet G) :
    2 * Fintype.card V ≤ 3 * (G.degree u + G.minDegree) := by
  have hne : Nonempty V := ⟨u⟩
  obtain ⟨x₀, hx₀⟩ := G.exists_minimal_degree_vertex
  have hu_ge : G.minDegree + 2 ≤ G.degree u := mem_lowerHighSet_iff.mp hu
  by_contra hlt
  have hle := lower_transfer_degree_le_succ_nat G hG (u := u) (v := x₀) (by omega)
  omega

/-- Real-cast degree-sum lower bound for vertices in `lowerHighSet G`: in a chosen lower-extremal
graph $G$, every $u \in L(G)$ satisfies $2|V|/3 \le d(u) + \delta(G)$. -/
theorem lowerHighSet_degree_add_minDegree_ge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsChosenLowerExtremal G) {u : V}
    (hu : u ∈ lowerHighSet G) :
    2 * (Fintype.card V : ℝ) / 3 ≤ (G.degree u : ℝ) + (G.minDegree : ℝ) := by
  have hreal : (2 * Fintype.card V : ℝ) ≤ (3 * (G.degree u + G.minDegree) : ℝ) := by
    exact_mod_cast lowerHighSet_degree_add_minDegree_ge_nat G hG hu
  linarith

private lemma dominates_of_mem_lowerHighSet_right {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsChosenLowerExtremal G) {x u : V}
    (hu : u ∈ lowerHighSet G) (hdeg : G.degree x ≤ G.degree u) :
    G.Dominates x u := by
  have hu_sum := lowerHighSet_degree_add_minDegree_ge_nat G hG hu
  have hx_min : G.minDegree ≤ G.degree x := G.minDegree_le_degree x
  exact lower_transfer_dominates_nat G hG hdeg (by omega)

/-- In a chosen lower-extremal graph $G$ with $\delta(G) + 2 \le |L(G)|$, the low-degree vertex set
$S(G) = \{v \in V : d(v) \le \delta(G) + 1\}$ is an independent set. -/
theorem lowerLowSet_isIndepSet_of_card_lowerHighSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsChosenLowerExtremal G)
    (hL : G.minDegree + 2 ≤ (lowerHighSet G).card) :
    G.IsIndepSet (lowerLowSet G : Set V) := by
  intro x hxS y hyS _ hxy
  have hx_le : G.degree x ≤ G.minDegree + 1 := mem_lowerLowSet_iff.mp hxS
  have hy_le : G.degree y ≤ G.minDegree + 1 := mem_lowerLowSet_iff.mp hyS
  have hsub : lowerHighSet G ⊆ G.neighborFinset y := by
    intro u huL
    have hu_ge : G.minDegree + 2 ≤ G.degree u := mem_lowerHighSet_iff.mp huL
    have hyu : y ≠ u := fun heq ↦ by subst heq; omega
    have hdom := dominates_of_mem_lowerHighSet_right G hG huL (x := x) (by omega)
    exact (SimpleGraph.mem_neighborFinset G y u).mpr (hdom y hyu hxy).symm
  have hcard : (lowerHighSet G).card ≤ G.degree y := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card hsub
  omega

/-- Lower extremal structural dichotomy: every chosen lower-extremal finite graph $G$ either
satisfies $|L(G)| \le \delta(G) + 1$ or is a threshold graph. -/
theorem lower_dichotomy {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsChosenLowerExtremal G) :
    (lowerHighSet G).card ≤ G.minDegree + 1 ∨ G.IsThresholdGraph := by
  rcases le_or_gt (lowerHighSet G).card (G.minDegree + 1) with hle | hgt
  · exact Or.inl hle
  · have hindep := lowerLowSet_isIndepSet_of_card_lowerHighSet G hG (by omega)
    have hmemS {z : V} (hz : z ∉ lowerHighSet G) : z ∈ lowerLowSet G := by
      by_contra hnS; exact hz (mem_lowerHighSet_iff_notMem_lowerLowSet.mpr hnS)
    refine Or.inr (isThresholdGraph_of_forall_dominates_or fun x y ↦ ?_)
    by_cases hxL : x ∈ lowerHighSet G
    · by_cases hyL : y ∈ lowerHighSet G
      · rcases le_total (G.degree x) (G.degree y) with hdeg | hdeg
        · exact Or.inl (dominates_of_mem_lowerHighSet_right G hG hyL hdeg)
        · exact Or.inr (dominates_of_mem_lowerHighSet_right G hG hxL hdeg)
      · have hy_le := mem_lowerLowSet_iff.mp (hmemS hyL)
        have hx_ge := mem_lowerHighSet_iff.mp hxL
        exact Or.inr (dominates_of_mem_lowerHighSet_right G hG hxL (by omega))
    · by_cases hyL : y ∈ lowerHighSet G
      · have hx_le := mem_lowerLowSet_iff.mp (hmemS hxL)
        have hy_ge := mem_lowerHighSet_iff.mp hyL
        exact Or.inl (dominates_of_mem_lowerHighSet_right G hG hyL (by omega))
      · have hxS := hmemS hxL
        have hyS := hmemS hyL
        by_contra hnot
        rw [not_or] at hnot
        obtain ⟨hnxy, hnyx⟩ := hnot
        rw [SimpleGraph.dominates_iff] at hnxy hnyx
        push Not at hnxy hnyx
        obtain ⟨u₁, hu₁_ne_y, hxu₁, hnyu₁⟩ := hnxy
        obtain ⟨u₂, hu₂_ne_x, hyu₂, hnxu₂⟩ := hnyx
        have hu₁L : u₁ ∈ lowerHighSet G := mem_lowerHighSet_iff_notMem_lowerLowSet.mpr
          fun hu₁S ↦ hindep hxS hu₁S (G.ne_of_adj hxu₁) hxu₁
        have hu₂L : u₂ ∈ lowerHighSet G := mem_lowerHighSet_iff_notMem_lowerLowSet.mpr
          fun hu₂S ↦ hindep hyS hu₂S (G.ne_of_adj hyu₂) hyu₂
        rcases le_total (G.degree u₁) (G.degree u₂) with hdeg_u | hdeg_u
        · have hdom12 := dominates_of_mem_lowerHighSet_right G hG hu₂L hdeg_u
          exact hnxu₂ (hdom12 x hu₂_ne_x.symm hxu₁.symm).symm
        · have hdom21 := dominates_of_mem_lowerHighSet_right G hG hu₁L hdeg_u
          exact hnyu₁ (hdom21 y hu₁_ne_y.symm hyu₂.symm).symm

/-! ### 4. Exact Finite-$n$ Cauchy Estimate and Asymptotic Cauchy Lemma -/

private lemma two_mul_edges_le_card_mul_pred {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc
    ∑ v : V, G.degree v ≤ ∑ _v : V, (Fintype.card V - 1) :=
      Finset.sum_le_sum fun v _ ↦ Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
    _ = Fintype.card V * (Fintype.card V - 1) := by simp

private lemma edge_ratio_bounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) :
    let n : ℝ := (Fintype.card V : ℝ)
    let βG : ℝ := 2 * (G.edgeFinset.card : ℝ) / n ^ 2
    0 ≤ βG ∧ βG ≤ 1 - 1 / n ∧ 1 / n ≤ 1 - βG ∧ 0 < 1 - βG := by
  intro n βG
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have h1_pos : 0 < 1 / n := by positivity
  have h2m_real : 2 * (G.edgeFinset.card : ℝ) ≤ n * (n - 1) := by
    have hcast : (2 * G.edgeFinset.card : ℝ) ≤
        ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := by
      exact_mod_cast two_mul_edges_le_card_mul_pred G
    rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one] at hcast
    simpa only [Nat.cast_mul, Nat.cast_ofNat, n] using hcast
  have hβ_le : βG ≤ 1 - 1 / n := by
    dsimp only [βG]
    calc
      2 * (G.edgeFinset.card : ℝ) / n ^ 2 ≤ (n * (n - 1)) / n ^ 2 :=
        div_le_div_of_nonneg_right h2m_real (by positivity)
      _ = 1 - 1 / n := by have : n ≠ 0 := hn_pos.ne'; field_simp
  exact ⟨by positivity, hβ_le, by linarith, by linarith⟩

private lemma edge_ratio_mem_Icc {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn
  · simp [h0]
  · obtain ⟨h0, hle, _, _⟩ := edge_ratio_bounds G hn
    have hinv_nn : (0 : ℝ) ≤ 1 / (Fintype.card V : ℝ) := by positivity
    exact ⟨h0, by linarith⟩

private lemma sigmaNorm_le_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    sigmaNorm G ≤ 1 := by
  rw [sigmaNorm_apply]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn
  · simp [h0]
  · set n : ℝ := (Fintype.card V : ℝ) with hn_def
    have hn_pos : 0 < n := Nat.cast_pos.mpr hn
    have hsum_le : ∑ v : V, ((G.degree v : ℝ) / n) ^ 2 ≤ n := by
      calc
        ∑ v : V, ((G.degree v : ℝ) / n) ^ 2 ≤ ∑ _v : V, (1 : ℝ) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          have hd_le : (G.degree v : ℝ) ≤ n :=
            hn_def ▸ Nat.cast_le.mpr (G.degree_lt_card_verts v).le
          have hdiv_le : (G.degree v : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr hd_le
          nlinarith [show 0 ≤ (G.degree v : ℝ) / n by positivity]
        _ = n := by simp [hn_def]
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
      (one_div_mul_cancel hn_pos.ne')

private lemma phiNat_cast_real_eq {n d : ℕ} (hn : 0 < n) (hd : d < n) :
    (phiNat n d : ℝ) = (d : ℝ) ^ 2 * ((n : ℝ) - (d : ℝ)) - (d : ℝ) * ((n : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp [phiNat_apply]
  · rw [phiNat_apply, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hd_pos,
      Nat.cast_sub (by omega : d ≤ n - 1), Nat.cast_sub hn, Nat.cast_one]
    ring

private lemma sum_sub_degree_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) :
    let n : ℝ := (Fintype.card V : ℝ)
    let βG : ℝ := 2 * (G.edgeFinset.card : ℝ) / n ^ 2
    ∑ v : V, (n - (G.degree v : ℝ)) = (1 - βG) * n ^ 2 := by
  intro n βG
  have hn_ne : n ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hsum_deg : ∑ v : V, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_deg]
  dsimp only [βG, n]
  field_simp

private lemma sum_degree_mul_sub_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) :
    let n : ℝ := (Fintype.card V : ℝ)
    let βG : ℝ := 2 * (G.edgeFinset.card : ℝ) / n ^ 2
    ∑ v : V, (G.degree v : ℝ) * (n - (G.degree v : ℝ)) = (βG - sigmaNorm G) * n ^ 3 := by
  intro n βG
  have hn_ne : n ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hsum_deg : ∑ v : V, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hsum_sq : ∑ v : V, (G.degree v : ℝ) ^ 2 = sigmaNorm G * n ^ 3 := by
    rw [sigmaNorm_apply]
    have hdiv : ∑ v : V, ((G.degree v : ℝ) / n) ^ 2 =
        (∑ v : V, (G.degree v : ℝ) ^ 2) * (n ^ 2)⁻¹ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [div_pow, div_eq_mul_inv]
    dsimp only [n] at hdiv ⊢
    rw [hdiv]
    field_simp
  have hexp : ∑ v : V, (G.degree v : ℝ) * (n - (G.degree v : ℝ)) =
      n * (∑ v : V, (G.degree v : ℝ)) - ∑ v : V, (G.degree v : ℝ) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hexp, hsum_deg, hsum_sq]
  dsimp only [βG]
  field_simp

private lemma sigmaNorm_le_edge_ratio {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) :
    sigmaNorm G ≤ 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ^ 2 := by
  set n : ℝ := (Fintype.card V : ℝ)
  set βG : ℝ := 2 * (G.edgeFinset.card : ℝ) / n ^ 2
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hsum_nn : 0 ≤ ∑ v : V, (G.degree v : ℝ) * (n - (G.degree v : ℝ)) :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (sub_nonneg.mpr (Nat.cast_le.mpr (G.degree_lt_card_verts v).le))
  have heq := sum_degree_mul_sub_eq G hn
  dsimp only at heq
  rw [heq] at hsum_nn
  linarith [nonneg_of_mul_nonneg_left hsum_nn (by positivity : 0 < n ^ 3)]

/-- Quantitative finite-$n$ Cauchy–Schwarz lower bound on $p(S_{2,1}, G)$ for any nonempty finite
simple graph $G$: with $\beta_G = 2 e(G) / |V|^2$,
$\frac{(\beta_G - \sigma(G))^2}{1 - \beta_G} - \frac{1}{|V|} \le p(S_{2,1}, G)$. -/
theorem s21Density_ge_cauchy_sub {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) :
    let n : ℝ := (Fintype.card V : ℝ)
    let βG : ℝ := 2 * (G.edgeFinset.card : ℝ) / n ^ 2
    (βG - sigmaNorm G) ^ 2 / (1 - βG) - 1 / n ≤ s21Density G := by
  intro n βG
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hn_ne : n ≠ 0 := hn_pos.ne'
  obtain ⟨_, _, _, h1β_pos⟩ := edge_ratio_bounds G hn
  have hcnt_eq : (s21Count G : ℝ) =
      (∑ v : V, (G.degree v : ℝ) ^ 2 * (n - (G.degree v : ℝ))) -
        2 * (G.edgeFinset.card : ℝ) * (n - 1) := by
    rw [s21Count_eq_sum_phiNat, Nat.cast_sum]
    have hcongr : ∑ v : V, (phiNat (Fintype.card V) (G.degree v) : ℝ) =
        ∑ v : V, ((G.degree v : ℝ) ^ 2 * (n - (G.degree v : ℝ)) -
          (G.degree v : ℝ) * (n - 1)) :=
      Finset.sum_congr rfl fun v _ ↦ phiNat_cast_real_eq hn (G.degree_lt_card_verts v)
    have hsum_deg : ∑ v : V, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_deg]
  have hd_nn (v : V) : 0 ≤ n - (G.degree v : ℝ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr (G.degree_lt_card_verts v).le)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun v : V ↦ (G.degree v : ℝ) * √(n - (G.degree v : ℝ)))
    (fun v : V ↦ √(n - (G.degree v : ℝ)))
  have hfg : ∑ v : V, (G.degree v : ℝ) * √(n - (G.degree v : ℝ)) * √(n - (G.degree v : ℝ)) =
      ∑ v : V, (G.degree v : ℝ) * (n - (G.degree v : ℝ)) :=
    Finset.sum_congr rfl fun v _ ↦ by
      rw [mul_assoc, ← sq, Real.sq_sqrt (hd_nn v)]
  have hf2 : ∑ v : V, ((G.degree v : ℝ) * √(n - (G.degree v : ℝ))) ^ 2 =
      ∑ v : V, (G.degree v : ℝ) ^ 2 * (n - (G.degree v : ℝ)) :=
    Finset.sum_congr rfl fun v _ ↦ by rw [mul_pow, Real.sq_sqrt (hd_nn v)]
  have hg2 : ∑ v : V, √(n - (G.degree v : ℝ)) ^ 2 = ∑ v : V, (n - (G.degree v : ℝ)) :=
    Finset.sum_congr rfl fun v _ ↦ Real.sq_sqrt (hd_nn v)
  rw [hfg, hf2, hg2, sum_degree_mul_sub_eq G hn, sum_sub_degree_eq G hn] at hcs
  have hsum_ge : (βG - sigmaNorm G) ^ 2 / (1 - βG) * n ^ 4 ≤
      ∑ v : V, (G.degree v : ℝ) ^ 2 * (n - (G.degree v : ℝ)) := by
    have hdiv := (div_le_iff₀ (mul_pos h1β_pos (sq_pos_of_pos hn_pos))).mpr hcs
    have halg : (((βG - sigmaNorm G) * n ^ 3) ^ 2) / ((1 - βG) * n ^ 2) =
        (βG - sigmaNorm G) ^ 2 / (1 - βG) * n ^ 4 := by
      have : 1 - βG ≠ 0 := h1β_pos.ne'; field_simp
    rwa [halg] at hdiv
  have herr_le : 2 * (G.edgeFinset.card : ℝ) * (n - 1) ≤ n ^ 3 := by
    have h2m_le : 2 * (G.edgeFinset.card : ℝ) ≤ n ^ 2 :=
      (div_le_one (sq_pos_of_pos hn_pos)).mp (edge_ratio_mem_Icc G).2
    have hn_ge1 : 1 ≤ n := Nat.one_le_cast.mpr hn
    calc
      2 * (G.edgeFinset.card : ℝ) * (n - 1) ≤ n ^ 2 * n :=
        mul_le_mul h2m_le (by linarith) (by linarith) (by positivity)
      _ = n ^ 3 := by ring
  rw [s21Density_eq_div, hcnt_eq]
  change (βG - sigmaNorm G) ^ 2 / (1 - βG) - 1 / n ≤ _ / n ^ 4
  rw [le_div_iff₀ (by positivity)]
  have hlhs : ((βG - sigmaNorm G) ^ 2 / (1 - βG) - 1 / n) * n ^ 4 =
      (βG - sigmaNorm G) ^ 2 / (1 - βG) * n ^ 4 - n ^ 3 := by field_simp
  linarith

private lemma beta_sub_sigmaStar_eq {β : ℝ} (hβ1 : β ≤ 1) :
    β - sigmaStar β = (1 - β) * (1 - √(1 - β)) := by
  rw [sigmaStar_apply]
  have hs_sq : √(1 - β) ^ 2 = 1 - β := Real.sq_sqrt (by linarith)
  calc
    β - (2 * β - 1 + √(1 - β) ^ 3) = (1 - β) - √(1 - β) ^ 2 * √(1 - β) := by ring
    _ = (1 - β) * (1 - √(1 - β)) := by rw [hs_sq]; ring

private lemma beta_sub_sigmaStar_nonneg {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ β - sigmaStar β := by
  rw [beta_sub_sigmaStar_eq hβ.2]
  have hs_nn : 0 ≤ √(1 - β) := Real.sqrt_nonneg (1 - β)
  have hs_sq : √(1 - β) ^ 2 = 1 - β := Real.sq_sqrt (by linarith [hβ.2])
  have hs_le1 : √(1 - β) ≤ 1 := by nlinarith [hβ.1]
  exact mul_nonneg (by linarith [hβ.2]) (by linarith)

private lemma sq_beta_sub_sigmaStar_div_eq {β : ℝ} (hβ1 : β < 1) :
    (β - sigmaStar β) ^ 2 / (1 - β) = quasiStarProfile β := by
  rw [beta_sub_sigmaStar_eq hβ1.le, quasiStarProfile_apply]
  have : 1 - β ≠ 0 := by linarith
  field_simp

/-- Epsilon-eventual form of the asymptotic Cauchy degree-square bound: if $2 e(G_n) / n^2 \to
\beta$ and $\sigma(G_n) \le \sigma_*(\beta) + \varepsilon$ eventually for every $\varepsilon > 0$,
then $\mathrm{cc}(\beta) \le \liminf_{n \to \infty} p(S_{2,1}, G_n)$. -/
theorem lemma_cauchy_of_forall_pos {β : ℝ} (G : ∀ n : ℕ, SimpleGraph (Fin n))
    [∀ n, DecidableRel (G n).Adj]
    (hβ : Tendsto (fun n : ℕ ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 β))
    (hσ : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, sigmaNorm (G n) ≤ sigmaStar β + ε) :
    quasiStarProfile β ≤ Filter.liminf (fun n : ℕ ↦ s21Density (G n)) atTop := by
  let βn : ℕ → ℝ := fun n ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2
  have hβn_mem : ∀ n : ℕ, βn n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    simpa only [Fintype.card_fin, βn] using edge_ratio_mem_Icc (G n)
  have hβ_mem : β ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto hβ (Filter.Eventually.of_forall hβn_mem)
  have hcobu : IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ s21Density (G n)) :=
    Filter.isCoboundedUnder_ge_of_eventually_le atTop (x := 1) (Filter.Eventually.of_forall
      fun n ↦ by rw [s21Density_def]; exact SimpleGraph.semiInducedDensity_le_one s21Star (G n))
  rcases eq_or_lt_of_le hβ_mem.2 with rfl | hβ1
  · rw [show quasiStarProfile 1 = 0 by simp [quasiStarProfile_apply]]
    refine Filter.le_liminf_of_le hcobu (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [s21Density_def]
    exact SimpleGraph.semiInducedDensity_nonneg s21Star (G n)
  · let e : ℕ → ℝ := fun n ↦ max 0 (sigmaNorm (G n) - sigmaStar β)
    have he_lim : Tendsto e atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hσ (ε / 2) (half_pos hε))
      refine ⟨N, fun n hn ↦ ?_⟩
      have he_le : e n ≤ ε / 2 := max_le (half_pos hε).le (by linarith [hN n hn])
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left 0 _)]
      linarith
    let u : ℕ → ℝ := fun n ↦ max 0 (βn n - sigmaStar β - e n)
    let lhs : ℕ → ℝ := fun n ↦ u n ^ 2 / (1 - βn n) - 1 / (n : ℝ)
    have hev : lhs ≤ᶠ[atTop] fun n : ℕ ↦ s21Density (G n) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
      have hn_pos : 0 < Fintype.card (Fin n) := by omega
      have h1βn_pos : 0 < 1 - βn n := by
        simpa only [hcard, βn] using (edge_ratio_bounds (G n) hn_pos).2.2.2
      have hσ_le_βn : sigmaNorm (G n) ≤ βn n := by
        simpa only [hcard, βn] using sigmaNorm_le_edge_ratio (G n) hn_pos
      have hu_nn : 0 ≤ u n := le_max_left 0 _
      have hu_le : u n ≤ βn n - sigmaNorm (G n) :=
        max_le (by linarith) (by linarith [le_max_right 0 (sigmaNorm (G n) - sigmaStar β)])
      have hdiv_le : u n ^ 2 / (1 - βn n) ≤ (βn n - sigmaNorm (G n)) ^ 2 / (1 - βn n) :=
        div_le_div_of_nonneg_right (by nlinarith) h1βn_pos.le
      have hcauchy : (βn n - sigmaNorm (G n)) ^ 2 / (1 - βn n) - 1 / (n : ℝ) ≤
          s21Density (G n) := by
        have hc := s21Density_ge_cauchy_sub (G n) hn_pos
        dsimp only at hc
        simpa only [hcard, βn] using hc
      dsimp only [lhs]
      linarith
    have hu_lim : Tendsto u atTop (𝓝 (β - sigmaStar β)) := by
      have hmax : Tendsto u atTop (𝓝 (max 0 (β - sigmaStar β - 0))) :=
        tendsto_const_nhds.max ((hβ.sub tendsto_const_nhds).sub he_lim)
      rwa [sub_zero, max_eq_right (beta_sub_sigmaStar_nonneg hβ_mem)] at hmax
    have hdiv_lim : Tendsto (fun n ↦ u n ^ 2 / (1 - βn n)) atTop
        (𝓝 ((β - sigmaStar β) ^ 2 / (1 - β))) :=
      (hu_lim.pow 2).div (tendsto_const_nhds.sub hβ) (by linarith)
    have hlhs_lim : Tendsto lhs atTop (𝓝 (quasiStarProfile β)) := by
      have herr_lim : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hsub := hdiv_lim.sub herr_lim
      rwa [sub_zero, sq_beta_sub_sigmaStar_div_eq hβ1] at hsub
    exact hlhs_lim.liminf_eq.symm.le.trans
      (Filter.liminf_le_liminf hev hlhs_lim.isBoundedUnder_ge hcobu)

/-- Asymptotic Cauchy degree-square bound: if $2 e(G_n) / n^2 \to \beta$ and
$\limsup_{n \to \infty} \sigma(G_n) \le \sigma_*(\beta)$, then
$\mathrm{cc}(\beta) \le \liminf_{n \to \infty} p(S_{2,1}, G_n)$. -/
theorem lemma_cauchy {β : ℝ} (G : ∀ n : ℕ, SimpleGraph (Fin n))
    [∀ n, DecidableRel (G n).Adj]
    (hβ : Tendsto (fun n : ℕ ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 β))
    (hσ : Filter.limsup (fun n : ℕ ↦ sigmaNorm (G n)) atTop ≤ sigmaStar β) :
    quasiStarProfile β ≤ Filter.liminf (fun n : ℕ ↦ s21Density (G n)) atTop := by
  refine lemma_cauchy_of_forall_pos G hβ fun ε hε ↦ ?_
  have hbnd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ sigmaNorm (G n)) :=
    Filter.isBoundedUnder_of ⟨1, fun n ↦ sigmaNorm_le_one (G n)⟩
  have hlt : Filter.limsup (fun n : ℕ ↦ sigmaNorm (G n)) atTop < sigmaStar β + ε := by linarith
  filter_upwards [Filter.eventually_lt_of_limsup_lt hlt hbnd] with n hn
  exact hn.le

/-- Convergent-limit corollary of `lemma_cauchy`: if $2 e(G_n) / n^2 \to \beta$,
$\limsup_{n \to \infty} \sigma(G_n) \le \sigma_*(\beta)$, and $p(S_{2,1}, G_n) \to L$, then
$\mathrm{cc}(\beta) \le L$. -/
theorem lemma_cauchy_limit {β L : ℝ} (G : ∀ n : ℕ, SimpleGraph (Fin n))
    [∀ n, DecidableRel (G n).Adj]
    (hβ : Tendsto (fun n : ℕ ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 β))
    (hσ : Filter.limsup (fun n : ℕ ↦ sigmaNorm (G n)) atTop ≤ sigmaStar β)
    (hlim : Tendsto (fun n : ℕ ↦ s21Density (G n)) atTop (𝓝 L)) :
    quasiStarProfile β ≤ L :=
  hlim.liminf_eq ▸ lemma_cauchy G hβ hσ

/-! ### 5. Quantitative Finite-$n$ and Asymptotic Cauchy-Branch Bounds -/

/-- Chord-inequality upper bound on the normalized second degree moment $\sigma(G)$ for any
nonempty finite graph $G$: with $\alpha = \delta(G) / |V|$ and $\beta_G = 2 e(G) / |V|^2$,
$\sigma(G) \le \beta_G - \alpha (1 - \beta_G)$. -/
theorem sigmaNorm_le_edgeDensity_sub_minDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) :
    let n : ℝ := (Fintype.card V : ℝ)
    let α : ℝ := (G.minDegree : ℝ) / n
    let βG : ℝ := 2 * (G.edgeFinset.card : ℝ) / n ^ 2
    sigmaNorm G ≤ βG - α * (1 - βG) := by
  intro n α βG
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hsum_div : ∑ v : V, (G.degree v : ℝ) / n = n * βG := by
    have hsum_deg : ∑ v : V, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hmul : ∑ v : V, (G.degree v : ℝ) / n = (∑ v : V, (G.degree v : ℝ)) * n⁻¹ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ div_eq_mul_inv _ _
    rw [hmul, hsum_deg]
    dsimp only [βG]
    field_simp
  have hchord : ∑ v : V, ((G.degree v : ℝ) / n) ^ 2 ≤
      ∑ v : V, (α ^ 2 + (1 + α) * ((G.degree v : ℝ) / n - α)) := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    let y : ℝ := (G.degree v : ℝ) / n
    have hy_lo : α ≤ y :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (G.minDegree_le_degree v)) hn_pos.le
    have hy_hi : y ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr (G.degree_lt_card_verts v).le)
    have hnn : 0 ≤ (y - α) * (1 - y) := mul_nonneg (by linarith) (by linarith)
    change y ^ 2 ≤ α ^ 2 + (1 + α) * (y - α)
    linarith [show α ^ 2 + (1 + α) * (y - α) - y ^ 2 = (y - α) * (1 - y) by ring]
  have hrhs_eq : (1 / n) * ∑ v : V, (α ^ 2 + (1 + α) * ((G.degree v : ℝ) / n - α)) =
      βG - α * (1 - βG) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hsum_div]
    change (1 / n) * (n * α ^ 2 + (1 + α) * (n * βG - n * α)) = βG - α * (1 - βG)
    field_simp
    ring
  rw [sigmaNorm_apply]
  exact (mul_le_mul_of_nonneg_left hchord (by positivity)).trans_eq hrhs_eq

/-- Minimum-degree ratio lower bound when $|L(G)| \le \delta(G) + 1$: for any nonempty finite
graph $G$ with $\beta_G = 2 e(G) / |V|^2$,
$1 - \sqrt{1 - \beta_G} - \frac{1}{|V|} \le \frac{\delta(G)}{|V|}$. -/
theorem one_sub_sqrt_sub_inv_le_minDegree_div {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V)
    (hL : (lowerHighSet G).card ≤ G.minDegree + 1) :
    let n : ℝ := (Fintype.card V : ℝ)
    let βG : ℝ := 2 * (G.edgeFinset.card : ℝ) / n ^ 2
    1 - √(1 - βG) - 1 / n ≤ (G.minDegree : ℝ) / n := by
  intro n βG
  classical
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hne : Nonempty V := Fintype.card_pos_iff.mp hn
  have hmin_succ_le : G.minDegree + 1 ≤ Fintype.card V := G.minDegree_lt_card
  have hunion : lowerLowSet G ∪ lowerHighSet G = Finset.univ := by
    ext v
    simp only [Finset.mem_union, mem_lowerLowSet_iff, mem_lowerHighSet_iff, Finset.mem_univ,
      iff_true]
    omega
  have h2m_split : 2 * G.edgeFinset.card =
      (∑ v ∈ lowerLowSet G, G.degree v) + ∑ v ∈ lowerHighSet G, G.degree v := by
    rw [← G.sum_degrees_eq_twice_card_edges, ← hunion,
      Finset.sum_union (disjoint_lowerLowSet_lowerHighSet G)]
  have hsum_S : ∑ v ∈ lowerLowSet G, G.degree v ≤
      (lowerLowSet G).card * (G.minDegree + 1) :=
    (Finset.sum_le_sum fun v hv ↦ mem_lowerLowSet_iff.mp hv).trans_eq (by simp)
  have hsum_L : ∑ v ∈ lowerHighSet G, G.degree v ≤
      (lowerHighSet G).card * Fintype.card V :=
    (Finset.sum_le_sum fun v _ ↦ (G.degree_lt_card_verts v).le).trans_eq (by simp)
  have hcard_part := card_lowerLowSet_add_card_lowerHighSet G
  set δR : ℝ := (G.minDegree : ℝ)
  set sR : ℝ := ((lowerLowSet G).card : ℝ)
  set lR : ℝ := ((lowerHighSet G).card : ℝ)
  have hpart_R : sR + lR = n := by dsimp only [sR, lR, n]; exact_mod_cast hcard_part
  have hl_le_R : lR ≤ δR + 1 := by dsimp only [lR, δR]; exact_mod_cast hL
  have hδ_le_R : δR + 1 ≤ n := by dsimp only [δR, n]; exact_mod_cast hmin_succ_le
  have h2m_R : 2 * (G.edgeFinset.card : ℝ) ≤ sR * (δR + 1) + lR * n := by
    have hnat : 2 * G.edgeFinset.card ≤
        (lowerLowSet G).card * (G.minDegree + 1) + (lowerHighSet G).card * Fintype.card V := by
      omega
    dsimp only [sR, lR, δR, n]
    exact_mod_cast hnat
  have h2m_quad : 2 * (G.edgeFinset.card : ℝ) ≤ n ^ 2 - (n - δR - 1) ^ 2 := by
    calc
      2 * (G.edgeFinset.card : ℝ) ≤ (n - lR) * (δR + 1) + lR * n := by
        rwa [show n - lR = sR by linarith]
      _ = n * (δR + 1) + lR * (n - δR - 1) := by ring
      _ ≤ n * (δR + 1) + (δR + 1) * (n - δR - 1) :=
        add_le_add_right (mul_le_mul_of_nonneg_right hl_le_R (by linarith)) _
      _ = n ^ 2 - (n - δR - 1) ^ 2 := by ring
  let α : ℝ := δR / n
  have hsq_le : (1 - α - 1 / n) ^ 2 ≤ 1 - βG := by
    have hdiv := div_le_div_of_nonneg_right h2m_quad (sq_pos_of_pos hn_pos).le
    have hrhs : (n ^ 2 - (n - δR - 1) ^ 2) / n ^ 2 = 1 - (1 - α - 1 / n) ^ 2 := by
      dsimp only [α]; field_simp
    rw [hrhs] at hdiv
    dsimp only [βG]
    linarith
  have hsqrt_ge : 1 - α - 1 / n ≤ √(1 - βG) := Real.le_sqrt_of_sq_le hsq_le
  change 1 - √(1 - βG) - 1 / n ≤ α
  linarith

/-- Quantitative finite-$n$ upper bound $\sigma(G) \le \sigma_*(\beta_G) + 1 / |V|$ when
$|L(G)| \le \delta(G) + 1$. -/
theorem sigmaNorm_le_sigmaStar_add {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V)
    (hL : (lowerHighSet G).card ≤ G.minDegree + 1) :
    let n : ℝ := (Fintype.card V : ℝ)
    let βG : ℝ := 2 * (G.edgeFinset.card : ℝ) / n ^ 2
    sigmaNorm G ≤ sigmaStar βG + 1 / n := by
  intro n βG
  obtain ⟨hβ_nn, hβ_le, _, h1β_pos⟩ := edge_ratio_bounds G hn
  have h1β_le1 : 1 - βG ≤ 1 := by linarith
  have hσ_le := sigmaNorm_le_edgeDensity_sub_minDegree G hn
  dsimp only at hσ_le
  have hα_ge := one_sub_sqrt_sub_inv_le_minDegree_div G hn hL
  dsimp only at hα_ge
  have hmul := mul_le_mul_of_nonneg_right hα_ge h1β_pos.le
  have herr : (1 / n) * (1 - βG) ≤ 1 / n := by
    have hn_pos : 0 < n := Nat.cast_pos.mpr hn
    exact (mul_le_mul_of_nonneg_left h1β_le1 (by positivity)).trans_eq (mul_one _)
  have hgap : βG - sigmaStar βG = (1 - βG) * (1 - √(1 - βG)) :=
    beta_sub_sigmaStar_eq (edge_ratio_mem_Icc G).2
  linarith

/-- Quantitative finite-$n$ lower bound $\mathrm{cc}(\beta_G) - 3 / |V| \le p(S_{2,1}, G)$ for any
nonempty finite graph $G$ satisfying $|L(G)| \le \delta(G) + 1$. -/
theorem quasiStarProfile_sub_three_div_le_s21Density {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V)
    (hL : (lowerHighSet G).card ≤ G.minDegree + 1) :
    let n : ℝ := (Fintype.card V : ℝ)
    let βG : ℝ := 2 * (G.edgeFinset.card : ℝ) / n ^ 2
    quasiStarProfile βG - 3 / n ≤ s21Density G := by
  intro n βG
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hne : Nonempty V := Fintype.card_pos_iff.mp hn
  obtain ⟨hβ_nn, _, _, h1β_pos⟩ := edge_ratio_bounds G hn
  have h1β_ne : 1 - βG ≠ 0 := h1β_pos.ne'
  have h1β_le1 : 1 - βG ≤ 1 := by linarith
  let α : ℝ := (G.minDegree : ℝ) / n
  have hα_nn : 0 ≤ α := by positivity
  have hα_le1 : α ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr G.minDegree_lt_card.le)
  have hσ_le := sigmaNorm_le_edgeDensity_sub_minDegree G hn
  dsimp only at hσ_le
  have hgap_ge : α * (1 - βG) ≤ βG - sigmaNorm G := by linarith
  have hsq_ge : (α * (1 - βG)) ^ 2 ≤ (βG - sigmaNorm G) ^ 2 :=
    by nlinarith [mul_nonneg hα_nn h1β_pos.le]
  have hdiv_ge : α ^ 2 * (1 - βG) ≤ (βG - sigmaNorm G) ^ 2 / (1 - βG) := by
    calc
      α ^ 2 * (1 - βG) = (α * (1 - βG)) ^ 2 / (1 - βG) := by field_simp
      _ ≤ (βG - sigmaNorm G) ^ 2 / (1 - βG) := div_le_div_of_nonneg_right hsq_ge h1β_pos.le
  have hcauchy := s21Density_ge_cauchy_sub G hn
  dsimp only at hcauchy
  let z : ℝ := 1 - √(1 - βG)
  have hs_le1 : √(1 - βG) ≤ 1 := by
    nlinarith [Real.sqrt_nonneg (1 - βG), Real.sq_sqrt h1β_pos.le, hβ_nn]
  have hz_nn : 0 ≤ z := by dsimp only [z]; linarith
  have hz_le1 : z ≤ 1 := by dsimp only [z]; linarith [Real.sqrt_nonneg (1 - βG)]
  have hz_le_α : z - α ≤ 1 / n := by
    have hα_ge := one_sub_sqrt_sub_inv_le_minDegree_div G hn hL
    dsimp only at hα_ge
    dsimp only [z, α]; linarith
  have hz_sq_sub : z ^ 2 - α ^ 2 ≤ 2 / n := by
    rcases le_or_gt z α with hle | hgt
    · exact (by nlinarith : z ^ 2 - α ^ 2 ≤ 0).trans (by positivity)
    · calc
        z ^ 2 - α ^ 2 = (z - α) * (z + α) := by ring
        _ ≤ (1 / n) * 2 := mul_le_mul hz_le_α (by linarith) (by linarith) (by positivity)
        _ = 2 / n := by ring
  have hqs_sub : quasiStarProfile βG - α ^ 2 * (1 - βG) ≤ 2 / n := by
    rw [quasiStarProfile_apply]
    change (1 - βG) * z ^ 2 - α ^ 2 * (1 - βG) ≤ 2 / n
    rcases le_or_gt (z ^ 2 - α ^ 2) 0 with hnp | hpos
    · have : (1 - βG) * (z ^ 2 - α ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1β_pos.le hnp
      linarith [show (0 : ℝ) ≤ 2 / n by positivity,
        show (1 - βG) * z ^ 2 - α ^ 2 * (1 - βG) = (1 - βG) * (z ^ 2 - α ^ 2) by ring]
    · calc
        (1 - βG) * z ^ 2 - α ^ 2 * (1 - βG) = (1 - βG) * (z ^ 2 - α ^ 2) := by ring
        _ ≤ 1 * (2 / n) := mul_le_mul h1β_le1 hz_sq_sub hpos.le zero_le_one
        _ = 2 / n := one_mul _
  linarith [show 3 / n = 2 / n + 1 / n by ring]

/-- Quantitative finite-$n$ lower bound $M(\beta_G) - 3 / |V| \le p(S_{2,1}, G)$ for any nonempty
finite graph $G$ satisfying $|L(G)| \le \delta(G) + 1$. -/
theorem mBeta_sub_three_div_le_s21Density {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V)
    (hL : (lowerHighSet G).card ≤ G.minDegree + 1) :
    let n : ℝ := (Fintype.card V : ℝ)
    let βG : ℝ := 2 * (G.edgeFinset.card : ℝ) / n ^ 2
    mBeta βG - 3 / n ≤ s21Density G := by
  intro n βG
  have hm_le := mBeta_le_quasiStarProfile (edge_ratio_mem_Icc G)
  have hqs := quasiStarProfile_sub_three_div_le_s21Density G hn hL
  dsimp only at hqs
  linarith

/-- Eventual-hypothesis form of the asymptotic Cauchy-branch lower bound: if
$2 e(G_n) / n^2 \to \beta$ and eventually $|L(G_n)| \le \delta(G_n) + 1$, then
$M(\beta) \le \liminf_{n \to \infty} p(S_{2,1}, G_n)$. -/
theorem cauchy_branch_liminf_ge_of_eventually {β : ℝ} (G : ∀ n : ℕ, SimpleGraph (Fin n))
    [∀ n, DecidableRel (G n).Adj]
    (hβ : Tendsto (fun n : ℕ ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 β))
    (hL : ∀ᶠ n : ℕ in atTop, (lowerHighSet (G n)).card ≤ (G n).minDegree + 1) :
    mBeta β ≤ Filter.liminf (fun n : ℕ ↦ s21Density (G n)) atTop := by
  let βn : ℕ → ℝ := fun n ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2
  have hβn_mem : ∀ n : ℕ, βn n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    simpa only [Fintype.card_fin, βn] using edge_ratio_mem_Icc (G n)
  have hβ_mem : β ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto hβ (Filter.Eventually.of_forall hβn_mem)
  have hm_lim : Tendsto (fun n : ℕ ↦ mBeta (βn n)) atTop (𝓝 (mBeta β)) :=
    (continuousOn_mBeta β hβ_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within βn hβ
        (Filter.Eventually.of_forall hβn_mem))
  let lhs : ℕ → ℝ := fun n ↦ mBeta (βn n) - 3 / (n : ℝ)
  have hlhs_lim : Tendsto lhs atTop (𝓝 (mBeta β)) := by
    simpa only [sub_zero, lhs] using
      hm_lim.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hev : lhs ≤ᶠ[atTop] fun n : ℕ ↦ s21Density (G n) := by
    filter_upwards [eventually_ge_atTop 1, hL] with n hn hLn
    have hn_pos : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
    have hbd := mBeta_sub_three_div_le_s21Density (G n) hn_pos hLn
    dsimp only at hbd
    simpa only [Fintype.card_fin, βn, lhs] using hbd
  have hcobu : IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ s21Density (G n)) :=
    Filter.isCoboundedUnder_ge_of_eventually_le atTop (x := 1) (Filter.Eventually.of_forall
      fun n ↦ by rw [s21Density_def]; exact SimpleGraph.semiInducedDensity_le_one s21Star (G n))
  exact hlhs_lim.liminf_eq.symm.le.trans
    (Filter.liminf_le_liminf hev hlhs_lim.isBoundedUnder_ge hcobu)

/-- Asymptotic Cauchy-branch lower bound: if $2 e(G_n) / n^2 \to \beta$ and
$|L(G_n)| \le \delta(G_n) + 1$ for every $n$, then
$M(\beta) \le \liminf_{n \to \infty} p(S_{2,1}, G_n)$. -/
theorem cauchy_branch_liminf_ge {β : ℝ} (G : ∀ n : ℕ, SimpleGraph (Fin n))
    [∀ n, DecidableRel (G n).Adj]
    (hβ : Tendsto (fun n : ℕ ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 β))
    (hL : ∀ n : ℕ, (lowerHighSet (G n)).card ≤ (G n).minDegree + 1) :
    mBeta β ≤ Filter.liminf (fun n : ℕ ↦ s21Density (G n)) atTop :=
  cauchy_branch_liminf_ge_of_eventually G hβ (Filter.Eventually.of_forall hL)

/-- Convergent-limit corollary of `cauchy_branch_liminf_ge`: if $2 e(G_n) / n^2 \to \beta$,
$|L(G_n)| \le \delta(G_n) + 1$ for every $n$, and $p(S_{2,1}, G_n) \to L$, then
$M(\beta) \le L$. -/
theorem cauchy_branch_limit_ge {β L : ℝ} (G : ∀ n : ℕ, SimpleGraph (Fin n))
    [∀ n, DecidableRel (G n).Adj]
    (hβ : Tendsto (fun n : ℕ ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 β))
    (hL : ∀ n : ℕ, (lowerHighSet (G n)).card ≤ (G n).minDegree + 1)
    (hlim : Tendsto (fun n : ℕ ↦ s21Density (G n)) atTop (𝓝 L)) :
    mBeta β ≤ L :=
  hlim.liminf_eq ▸ cauchy_branch_liminf_ge G hβ hL

/-- Normalized edge-density form of `cauchy_branch_liminf_ge` when
`SimpleGraph.edgeDensityNormalized (G n)` converges to $\beta$. -/
theorem cauchy_branch_liminf_ge_of_edgeDensityNormalized {β : ℝ}
    (G : ∀ n : ℕ, SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj]
    (hβ : Tendsto (fun n : ℕ ↦ SimpleGraph.edgeDensityNormalized (G n)) atTop (𝓝 β))
    (hL : ∀ n : ℕ, (lowerHighSet (G n)).card ≤ (G n).minDegree + 1) :
    mBeta β ≤ Filter.liminf (fun n : ℕ ↦ s21Density (G n)) atTop := by
  have hcard : Tendsto (fun n : ℕ ↦ Fintype.card (Fin n)) atTop atTop :=
    (funext Fintype.card_fin : (fun n : ℕ ↦ Fintype.card (Fin n)) = id) ▸ tendsto_id
  have hβ' := (SimpleGraph.tendsto_edgeDensityNormalized_iff_two_mul_div_sq G hcard).mp hβ
  refine cauchy_branch_liminf_ge G ?_ hL
  simpa only [Fintype.card_fin] using hβ'

/-- Normalized edge-density form of `cauchy_branch_limit_ge` when
`SimpleGraph.edgeDensityNormalized (G n)` converges to $\beta$ and $p(S_{2,1}, G_n) \to L$. -/
theorem cauchy_branch_limit_ge_of_edgeDensityNormalized {β L : ℝ}
    (G : ∀ n : ℕ, SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj]
    (hβ : Tendsto (fun n : ℕ ↦ SimpleGraph.edgeDensityNormalized (G n)) atTop (𝓝 β))
    (hL : ∀ n : ℕ, (lowerHighSet (G n)).card ≤ (G n).minDegree + 1)
    (hlim : Tendsto (fun n : ℕ ↦ s21Density (G n)) atTop (𝓝 L)) :
    mBeta β ≤ L :=
  hlim.liminf_eq ▸ cauchy_branch_liminf_ge_of_edgeDensityNormalized G hβ hL

end Papers.arxiv_2606_23351

end
