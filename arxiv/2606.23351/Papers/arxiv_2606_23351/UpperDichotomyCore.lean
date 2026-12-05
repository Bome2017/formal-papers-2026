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
# Upper Structural Dichotomy and Almost-Regular Core Asymptotics

Complete formalization under standard Lean axioms of the structural dichotomy for chosen
upper-extremal graphs and the asymptotic $S_{2,1}$-density bound for sequences of almost-regular
cores with isolated vertices in `arXiv:2606.23351` (*Fixed-density profiles for the semi-induced
4-vertex star* by Jinghua Deng and Jianfeng Hou).

## Main declarations

* `Papers.arxiv_2606_23351.IsAlmostRegularPlusIsolated`, `isAlmostRegularPlusIsolated_iff`,
  `isAlmostRegularPlusIsolated_iff_exists_bipartition`: finite graphs of the form $L \sqcup I$,
  where $I$ consists of isolated vertices and all degrees inside $L$ differ by at most $1$.
* `Papers.arxiv_2606_23351.upper_transfer_dominates_nat`, `upper_transfer_dominates`,
  `upper_transfer_degree_le_succ_nat`, `upper_transfer_degree_sub_le_one`,
  `lemma_upper_transfer`: single-edge upper transfer rules forcing neighborhood domination when
  $d(u) + d(v) \le 2n/3$ and degree gap at most $1$ when $d(u) + d(v) > 2n/3$.
* `Papers.arxiv_2606_23351.isThresholdGraph_of_forall_dominates_or`: finite graphs whose
  vertices are pairwise comparable under `SimpleGraph.Dominates` are threshold graphs.
* `Papers.arxiv_2606_23351.upper_noncore_degree_bounds`, `upper_threshold_of_core_compl_edges`,
  `upper_dichotomy`: every chosen upper-extremal graph is either a threshold graph or satisfies
  `IsAlmostRegularPlusIsolated`.
* `Papers.arxiv_2606_23351.s21Density_le_quasiCliqueProfile_add`, `upper_core_limsup_le`,
  `upper_core_limit_le`, `upper_core_limsup_le_of_edgeDensityNormalized`,
  `upper_core_limit_le_of_edgeDensityNormalized`: quantitative finite-$n$ bound and asymptotic
  quasi-clique upper bound $c(\beta)$ for almost-regular cores plus isolated vertices on
  $\beta \in [0, 1/4]$.

## Source correspondence

* `main.tex`:
  * Section 3, Lemma 3.1: `IsAlmostRegularPlusIsolated`,
    `upper_dichotomy`.
  * Section 3, Lemma 3.2: `s21Density_le_quasiCliqueProfile_add`,
    `upper_core_limsup_le`, `upper_core_limit_le`.
  * Section 3.1, Lemma 3.4: `upper_transfer_dominates`,
    `upper_transfer_degree_sub_le_one`, `lemma_upper_transfer`.
  * Section 3.1, Claim 3.5 (`\label{claim-G-threshold-R-nonemptyset}` and
    `\eqref{EQ:bound-d(v)-S-Lemma}`): `upper_noncore_degree_bounds`,
    `upper_threshold_of_core_compl_edges`.
  * Section 3.2 (`\eqref{eq:Gn-d(v)-beta-sigma}`, `\eqref{eq:bound-beta-sigma}`,
    `\eqref{eq:Gn-S21-density}`): `s21Density_le_quasiCliqueProfile_add`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23351

open Filter Topology

/-! ### 1. Almost-Regular Core Plus Isolated Vertices -/

/-- A finite graph $G$ has the form $L \sqcup I$ where $I = V \setminus L$ consists of isolated
vertices and all degrees inside $L$ differ by at most $1$. -/
def IsAlmostRegularPlusIsolated {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∃ L : Finset V, (∀ v ∉ L, G.degree v = 0) ∧
    ∀ u ∈ L, ∀ v ∈ L, G.degree u ≤ G.degree v + 1

theorem isAlmostRegularPlusIsolated_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsAlmostRegularPlusIsolated G =
      (∃ L : Finset V, (∀ v ∉ L, G.degree v = 0) ∧
        ∀ u ∈ L, ∀ v ∈ L, G.degree u ≤ G.degree v + 1) := by rfl

/-- Definitional characterization of `IsAlmostRegularPlusIsolated`. -/
@[simp, grind =]
theorem isAlmostRegularPlusIsolated_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsAlmostRegularPlusIsolated G ↔
      ∃ L : Finset V, (∀ v ∉ L, G.degree v = 0) ∧
        ∀ u ∈ L, ∀ v ∈ L, G.degree u ≤ G.degree v + 1 := Iff.rfl

/-- Explicit vertex-bipartition characterization of `IsAlmostRegularPlusIsolated` into a core $L$
whose degrees differ by at most $1$ and a complementary set $I$ of isolated vertices. -/
theorem isAlmostRegularPlusIsolated_iff_exists_bipartition {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsAlmostRegularPlusIsolated G ↔
      ∃ L I : Finset V, Disjoint L I ∧ L ∪ I = Finset.univ ∧
        (∀ v ∈ I, G.degree v = 0) ∧
        (∀ w₁ ∈ L, ∀ w₂ ∈ I, ¬ G.Adj w₁ w₂) ∧
        ∀ u ∈ L, ∀ v ∈ L, G.degree u ≤ G.degree v + 1 := by
  rw [isAlmostRegularPlusIsolated_iff]
  constructor
  · rintro ⟨L, hiso, hdiff⟩
    refine ⟨L, Lᶜ, disjoint_compl_right, Finset.union_compl L, ?_, ?_, hdiff⟩
    · intro v hv
      exact hiso v (Finset.mem_compl.mp hv)
    · intro w₁ _ w₂ hw₂ hadj
      have hdeg0 : G.degree w₂ = 0 := hiso w₂ (Finset.mem_compl.mp hw₂)
      have hpos : 0 < G.degree w₂ := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w₁, (SimpleGraph.mem_neighborFinset G w₂ w₁).mpr hadj.symm⟩
      omega
  · rintro ⟨L, I, _, hunion, hiso, _, hdiff⟩
    refine ⟨L, fun v hvL ↦ ?_, hdiff⟩
    have hv : v ∈ L ∪ I := hunion ▸ Finset.mem_univ v
    rcases Finset.mem_union.mp hv with hvL' | hvI
    · exact False.elim (hvL hvL')
    · exact hiso v hvI

/-! ### 2. Single-Edge Upper Transfer Rules -/

/-- Natural-number form of the first upper transfer rule: in a chosen upper-extremal graph $G$,
if $d(u) \le d(v)$ and $3(d(u) + d(v)) \le 2|V|$, then $v$ dominates $u$. -/
theorem upper_transfer_dominates_nat {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsChosenUpperExtremal G) {u v : V}
    (hdeg : G.degree u ≤ G.degree v)
    (hsum : 3 * (G.degree u + G.degree v) ≤ 2 * Fintype.card V) :
    G.Dominates u v := by
  classical
  rw [SimpleGraph.dominates_iff]
  intro w hwv huw
  by_contra hnvw
  have huv : u ≠ v := fun heq ↦ hnvw (heq ▸ huw)
  have hvw : v ≠ w := hwv.symm
  obtain ⟨hmax_cnt, hmax_sq⟩ := (isChosenUpperExtremal_iff G).mp hG
  obtain ⟨hcard, hcnt_sub, hsq_sub⟩ := lemma_transfer G huv hvw huw hnvw
  let G' := swapEdge G u v w hvw
  have hfac1 : (G.degree u : ℤ) - (G.degree v : ℤ) - 1 < 0 := by omega
  have hfac2 : 3 * (G.degree u : ℤ) + 3 * (G.degree v : ℤ) - 2 * (Fintype.card V : ℤ) ≤ 0 := by
    omega
  have hprod_nn :
      0 ≤ ((G.degree u : ℤ) - (G.degree v : ℤ) - 1) *
        (3 * (G.degree u : ℤ) + 3 * (G.degree v : ℤ) - 2 * (Fintype.card V : ℤ)) :=
    mul_nonneg_of_nonpos_of_nonpos hfac1.le hfac2
  have hcnt_ge : s21Count G ≤ s21Count G' := by
    change (s21Count G' : ℤ) - (s21Count G : ℤ) = _ at hcnt_sub
    omega
  have hcnt_le : s21Count G' ≤ s21Count G := hmax_cnt G' hcard
  have hcnt_eq : s21Count G' = s21Count G := le_antisymm hcnt_le hcnt_ge
  have hsq_le : degreeSqSum G' ≤ degreeSqSum G := hmax_sq G' hcard hcnt_eq
  change (degreeSqSum G' : ℤ) - (degreeSqSum G : ℤ) = _ at hsq_sub
  omega

/-- Real-cast form of the first upper transfer rule: in a chosen upper-extremal graph $G$,
if $d(u) \le d(v)$ and $d(u) + d(v) \le 2|V|/3$, then $v$ dominates $u$. -/
theorem upper_transfer_dominates {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsChosenUpperExtremal G) {u v : V}
    (hdeg : G.degree u ≤ G.degree v)
    (hsum : (G.degree u : ℝ) + (G.degree v : ℝ) ≤ 2 * (Fintype.card V : ℝ) / 3) :
    G.Dominates u v := by
  refine upper_transfer_dominates_nat G hG hdeg ?_
  have hsum' : (3 * (G.degree u + G.degree v) : ℝ) ≤ (2 * Fintype.card V : ℝ) := by linarith
  exact_mod_cast hsum'

/-- Natural-number form of the second upper transfer rule: in a chosen upper-extremal graph $G$,
if $d(u) \le d(v)$ and $2|V| < 3(d(u) + d(v))$, then $d(v) \le d(u) + 1$. -/
theorem upper_transfer_degree_le_succ_nat {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsChosenUpperExtremal G) {u v : V}
    (_ : G.degree u ≤ G.degree v)
    (hsum : 2 * Fintype.card V < 3 * (G.degree u + G.degree v)) :
    G.degree v ≤ G.degree u + 1 := by
  classical
  by_contra hlt
  have hgap : G.degree u + 2 ≤ G.degree v := by omega
  have hnot_dom : ¬ G.Dominates v u := fun hdom ↦ by
    have := hdom.degree_le
    omega
  rw [SimpleGraph.dominates_iff] at hnot_dom
  push Not at hnot_dom
  obtain ⟨w, hwu, hvw, hnuw⟩ := hnot_dom
  have hvu : v ≠ u := fun heq ↦ by subst heq; omega
  have huw_ne : u ≠ w := hwu.symm
  obtain ⟨hmax_cnt, _⟩ := (isChosenUpperExtremal_iff G).mp hG
  obtain ⟨hcard, hcnt_sub, _⟩ := lemma_transfer G hvu huw_ne hvw hnuw
  let G' := swapEdge G v u w huw_ne
  have hfac1 : 1 ≤ (G.degree v : ℤ) - (G.degree u : ℤ) - 1 := by omega
  have hfac2 : 1 ≤ 3 * (G.degree v : ℤ) + 3 * (G.degree u : ℤ) - 2 * (Fintype.card V : ℤ) := by
    omega
  have hprod_pos :
      1 ≤ ((G.degree v : ℤ) - (G.degree u : ℤ) - 1) *
        (3 * (G.degree v : ℤ) + 3 * (G.degree u : ℤ) - 2 * (Fintype.card V : ℤ)) := by
    nlinarith
  have hcnt_le : s21Count G' ≤ s21Count G := hmax_cnt G' hcard
  change (s21Count G' : ℤ) - (s21Count G : ℤ) = _ at hcnt_sub
  omega

/-- Natural-number difference form of the second upper transfer rule: if $d(u) \le d(v)$ and
$2|V| < 3(d(u) + d(v))$, then $d(v) - d(u) \le 1$. -/
theorem upper_transfer_degree_sub_le_one_nat {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsChosenUpperExtremal G) {u v : V}
    (hdeg : G.degree u ≤ G.degree v)
    (hsum : 2 * Fintype.card V < 3 * (G.degree u + G.degree v)) :
    G.degree v - G.degree u ≤ 1 := by
  have h := upper_transfer_degree_le_succ_nat G hG hdeg hsum
  omega

/-- Real-cast upper bound $d(v) \le d(u) + 1$ when $d(u) \le d(v)$ and
$d(u) + d(v) > 2|V|/3$ in a chosen upper-extremal graph. -/
theorem upper_transfer_degree_le_succ {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsChosenUpperExtremal G) {u v : V}
    (hdeg : G.degree u ≤ G.degree v)
    (hsum : 2 * (Fintype.card V : ℝ) / 3 < (G.degree u : ℝ) + (G.degree v : ℝ)) :
    G.degree v ≤ G.degree u + 1 := by
  refine upper_transfer_degree_le_succ_nat G hG hdeg ?_
  have hsum' : (2 * Fintype.card V : ℝ) < (3 * (G.degree u + G.degree v) : ℝ) := by linarith
  exact_mod_cast hsum'

/-- Real-cast difference form of the second upper transfer rule: in a chosen upper-extremal graph
$G$, if $d(u) \le d(v)$ and $d(u) + d(v) > 2|V|/3$, then $d(v) - d(u) \le 1$. -/
theorem upper_transfer_degree_sub_le_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsChosenUpperExtremal G) {u v : V}
    (hdeg : G.degree u ≤ G.degree v)
    (hsum : 2 * (Fintype.card V : ℝ) / 3 < (G.degree u : ℝ) + (G.degree v : ℝ)) :
    G.degree v - G.degree u ≤ 1 := by
  have h := upper_transfer_degree_le_succ G hG hdeg hsum
  omega

/-- Combined upper transfer rules for a chosen upper-extremal graph $G$ and vertices $u, v$ with
$d(u) \le d(v)$: either $d(u) + d(v) \le 2|V|/3$ forces $v$ to dominate $u$, or
$d(u) + d(v) > 2|V|/3$ forces $d(v) - d(u) \le 1$. -/
theorem lemma_upper_transfer {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsChosenUpperExtremal G) {u v : V}
    (hdeg : G.degree u ≤ G.degree v) :
    ((G.degree u : ℝ) + (G.degree v : ℝ) ≤ 2 * (Fintype.card V : ℝ) / 3 →
      G.Dominates u v) ∧
    (2 * (Fintype.card V : ℝ) / 3 < (G.degree u : ℝ) + (G.degree v : ℝ) →
      G.degree v - G.degree u ≤ 1) :=
  ⟨upper_transfer_dominates G hG hdeg, upper_transfer_degree_sub_le_one G hG hdeg⟩

/-! ### 3. Totality of Neighborhood Domination Implies Thresholdness -/

private lemma dominates_of_degree_le_of_or {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x y : V} (hdeg : G.degree x ≤ G.degree y)
    (hor : G.Dominates x y ∨ G.Dominates y x) :
    G.Dominates x y := by
  rcases hor with hxy | hyx
  · exact hxy
  · classical
    have hdeg_eq : G.degree x = G.degree y := le_antisymm hdeg hyx.degree_le
    have hcard : (G.neighborFinset x \ {y}).card = (G.neighborFinset y \ {x}).card := by
      have h1 : (G.neighborFinset x).card =
          (G.neighborFinset x \ {y}).card + (if G.Adj x y then 1 else 0) := by
        split_ifs with hadj
        · have hm : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x y).mpr hadj
          rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_add_one hm]
        · have hm : y ∉ G.neighborFinset x :=
            fun h ↦ hadj ((SimpleGraph.mem_neighborFinset G x y).mp h)
          rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hm, add_zero]
      have h2 : (G.neighborFinset y).card =
          (G.neighborFinset y \ {x}).card + (if G.Adj y x then 1 else 0) := by
        split_ifs with hadj
        · have hm : x ∈ G.neighborFinset y := (SimpleGraph.mem_neighborFinset G y x).mpr hadj
          rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_add_one hm]
        · have hm : x ∉ G.neighborFinset y :=
            fun h ↦ hadj ((SimpleGraph.mem_neighborFinset G y x).mp h)
          rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hm, add_zero]
      simp only [SimpleGraph.card_neighborFinset_eq_degree] at h1 h2
      have hadj_eq : (if G.Adj x y then 1 else 0) = (if G.Adj y x then 1 else 0) := by
        simp [G.adj_comm]
      omega
    have hsub : G.neighborFinset y \ {x} ⊆ G.neighborFinset x \ {y} := by
      intro w hw
      simp only [Finset.mem_sdiff, Finset.mem_singleton, SimpleGraph.mem_neighborFinset] at hw ⊢
      exact ⟨hyx w hw.2 hw.1, fun hwy ↦ G.loopless.irrefl y (hwy ▸ hw.1)⟩
    have heq : G.neighborFinset y \ {x} = G.neighborFinset x \ {y} :=
      Finset.eq_of_subset_of_card_le hsub hcard.le
    rw [SimpleGraph.dominates_iff]
    intro w hwy hxw
    have hw_mem : w ∈ G.neighborFinset x \ {y} :=
      Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G x w).mpr hxw,
        Finset.notMem_singleton.mpr hwy⟩
    rw [← heq] at hw_mem
    exact (SimpleGraph.mem_neighborFinset G y w).mp (Finset.mem_sdiff.mp hw_mem).1

/-- Any finite graph whose vertices are pairwise comparable under `SimpleGraph.Dominates` is a
threshold graph. -/
theorem isThresholdGraph_of_forall_dominates_or {V : Type*} [Finite V] {G : SimpleGraph V}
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

/-! ### 4. Structural Dichotomy for Chosen Upper-Extremal Graphs -/

/-- Degree bounds for vertices outside the top-two-degree core $L = \{w : d(w) \ge \Delta - 1\}$
when $|V| < 3\Delta(G)$: every vertex $v$ with $d(v) < \Delta(G) - 1$ satisfies
$3(d(v) + \Delta(G)) \le 2|V|$ and $3 d(v) < |V|$. -/
theorem upper_noncore_degree_bounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsChosenUpperExtremal G)
    (hΔ : Fintype.card V < 3 * G.maxDegree) {v : V} (hv : G.degree v < G.maxDegree - 1) :
    3 * (G.degree v + G.maxDegree) ≤ 2 * Fintype.card V ∧
      3 * G.degree v < Fintype.card V := by
  have hΔ_pos : 1 ≤ G.maxDegree := by omega
  have hne : Nonempty V := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h0 : G.maxDegree = 0 := SimpleGraph.maxDegree_of_subsingleton G
    omega
  obtain ⟨v_max, hv_max⟩ := G.exists_maximal_degree_vertex
  have hdeg_le : G.degree v ≤ G.degree v_max := by omega
  have hsum_le : 3 * (G.degree v + G.maxDegree) ≤ 2 * Fintype.card V := by
    by_contra hgt
    push Not at hgt
    have hgt' : 2 * Fintype.card V < 3 * (G.degree v + G.degree v_max) := by omega
    have hle1 := upper_transfer_degree_le_succ_nat G hG hdeg_le hgt'
    omega
  exact ⟨hsum_le, by omega⟩

private lemma dominates_core_of_noncore {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsChosenUpperExtremal G)
    (hΔ : Fintype.card V < 3 * G.maxDegree) {v ω : V}
    (hv : G.degree v < G.maxDegree - 1) (hω : G.maxDegree - 1 ≤ G.degree ω) :
    G.Dominates v ω := by
  have hbd := (upper_noncore_degree_bounds G hG hΔ hv).1
  have hω_le : G.degree ω ≤ G.maxDegree := G.degree_le_maxDegree ω
  exact upper_transfer_dominates_nat G hG (by omega) (by omega)

private lemma dominates_or_of_noncore {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsChosenUpperExtremal G)
    (hΔ : Fintype.card V < 3 * G.maxDegree) {v₁ v₂ : V}
    (hv₁ : G.degree v₁ < G.maxDegree - 1) (hv₂ : G.degree v₂ < G.maxDegree - 1) :
    G.Dominates v₁ v₂ ∨ G.Dominates v₂ v₁ := by
  have h1 := (upper_noncore_degree_bounds G hG hΔ hv₁).2
  have h2 := (upper_noncore_degree_bounds G hG hΔ hv₂).2
  rcases le_total (G.degree v₁) (G.degree v₂) with hle | hle
  · exact Or.inl (upper_transfer_dominates_nat G hG hle (by omega))
  · exact Or.inr (upper_transfer_dominates_nat G hG hle (by omega))

private lemma isThresholdGraph_of_core_clique {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsChosenUpperExtremal G)
    (hΔ : Fintype.card V < 3 * G.maxDegree)
    (hclique : ∀ ⦃ω₁ ω₂ : V⦄,
      G.maxDegree - 1 ≤ G.degree ω₁ → G.maxDegree - 1 ≤ G.degree ω₂ →
      ω₁ ≠ ω₂ → G.Adj ω₁ ω₂) :
    G.IsThresholdGraph := by
  refine isThresholdGraph_of_forall_dominates_or fun x y ↦ ?_
  by_cases hx : G.maxDegree - 1 ≤ G.degree x
  · by_cases hy : G.maxDegree - 1 ≤ G.degree y
    · by_cases hxy : x = y
      · exact Or.inl (hxy ▸ G.dominates_refl x)
      · by_contra hnot
        rw [not_or] at hnot
        obtain ⟨hnxy, hnyx⟩ := hnot
        rw [SimpleGraph.dominates_iff] at hnxy hnyx
        push Not at hnxy hnyx
        obtain ⟨s₁, hs₁_ne, hxs₁, hnys₁⟩ := hnxy
        obtain ⟨s₂, hs₂_ne, hys₂, hnxs₂⟩ := hnyx
        have hs₁_lt : G.degree s₁ < G.maxDegree - 1 := by
          by_contra hs₁_ge
          push Not at hs₁_ge
          exact hnys₁ (hclique hy hs₁_ge hs₁_ne.symm)
        have hs₂_lt : G.degree s₂ < G.maxDegree - 1 := by
          by_contra hs₂_ge
          push Not at hs₂_ge
          exact hnxs₂ (hclique hx hs₂_ge hs₂_ne.symm)
        rcases dominates_or_of_noncore G hG hΔ hs₁_lt hs₂_lt with hdom12 | hdom21
        · have hne_xs₂ : x ≠ s₂ := fun heq ↦ by subst heq; omega
          exact hnxs₂ (hdom12 x hne_xs₂ hxs₁.symm).symm
        · have hne_ys₁ : y ≠ s₁ := fun heq ↦ by subst heq; omega
          exact hnys₁ (hdom21 y hne_ys₁ hys₂.symm).symm
    · push Not at hy
      exact Or.inr (dominates_core_of_noncore G hG hΔ hy hx)
  · push Not at hx
    by_cases hy : G.maxDegree - 1 ≤ G.degree y
    · exact Or.inl (dominates_core_of_noncore G hG hΔ hx hy)
    · push Not at hy
      exact dominates_or_of_noncore G hG hΔ hx hy

/-- In a chosen upper-extremal graph $G$ with $|V| < 3\Delta(G)$, if the complement of the core
$L = \{w : d(w) \ge \Delta(G) - 1\}$ contains at least one edge, then $G$ is a threshold graph. -/
theorem upper_threshold_of_core_compl_edges {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsChosenUpperExtremal G)
    (hΔ : Fintype.card V < 3 * G.maxDegree)
    {u v : V} (hu : G.degree u < G.maxDegree - 1) (hv : G.degree v < G.maxDegree - 1)
    (huv : G.Adj u v) :
    G.IsThresholdGraph := by
  have hu_complete : ∀ ω : V, G.maxDegree - 1 ≤ G.degree ω → G.Adj u ω := by
    intro ω hω
    have hvw_ne : v ≠ ω := fun heq ↦ by subst heq; omega
    have huw_ne : u ≠ ω := fun heq ↦ by subst heq; omega
    have hdom_u : G.Dominates u ω := dominates_core_of_noncore G hG hΔ hu hω
    have hωv : G.Adj ω v := hdom_u v hvw_ne huv
    have hdom_v : G.Dominates v ω := dominates_core_of_noncore G hG hΔ hv hω
    exact (hdom_v u huw_ne huv.symm).symm
  refine isThresholdGraph_of_core_clique G hG hΔ fun ω₁ ω₂ hω₁ hω₂ hne ↦ ?_
  have hdom₁ : G.Dominates u ω₁ := dominates_core_of_noncore G hG hΔ hu hω₁
  exact hdom₁ ω₂ hne.symm (hu_complete ω₂ hω₂)

/-- Structural dichotomy for chosen upper-extremal graphs: every chosen upper-extremal graph is
either a threshold graph or has the form $L \sqcup I$, where $I$ consists of isolated vertices and
all degrees inside $L$ differ by at most $1$. -/
theorem upper_dichotomy {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsChosenUpperExtremal G) :
    G.IsThresholdGraph ∨ IsAlmostRegularPlusIsolated G := by
  classical
  by_cases hΔ_small : 3 * G.maxDegree ≤ Fintype.card V
  · refine Or.inl (isThresholdGraph_of_forall_dominates_or fun x y ↦ ?_)
    have hx : G.degree x ≤ G.maxDegree := G.degree_le_maxDegree x
    have hy : G.degree y ≤ G.maxDegree := G.degree_le_maxDegree y
    rcases le_total (G.degree x) (G.degree y) with hle | hle
    · exact Or.inl (upper_transfer_dominates_nat G hG hle (by omega))
    · exact Or.inr (upper_transfer_dominates_nat G hG hle (by omega))
  · push Not at hΔ_small
    have hΔ_pos : 1 ≤ G.maxDegree := by omega
    let L : Finset V := Finset.univ.filter fun w : V ↦ G.maxDegree - 1 ≤ G.degree w
    let S : Finset V := Finset.univ.filter fun w : V ↦ G.degree w < G.maxDegree - 1
    by_cases hR : ∃ u ∈ S, ∃ v ∈ S, G.Adj u v
    · obtain ⟨u, huS, v, hvS, huv⟩ := hR
      have hu : G.degree u < G.maxDegree - 1 := (Finset.mem_filter.mp huS).2
      have hv : G.degree v < G.maxDegree - 1 := (Finset.mem_filter.mp hvS).2
      exact Or.inl (upper_threshold_of_core_compl_edges G hG hΔ_small hu hv huv)
    · push Not at hR
      by_cases hiso : ∀ z ∈ S, G.degree z = 0
      · refine Or.inr ⟨L, fun v hvL ↦ ?_, fun u huL v hvL ↦ ?_⟩
        · have hv_lt : G.degree v < G.maxDegree - 1 := by
            simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hvL
            exact hvL
          exact hiso v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_lt⟩)
        · have hu_le : G.degree u ≤ G.maxDegree := G.degree_le_maxDegree u
          have hv_ge : G.maxDegree - 1 ≤ G.degree v := (Finset.mem_filter.mp hvL).2
          omega
      · push Not at hiso
        obtain ⟨z₀, hz₀S, hz₀_ne⟩ := hiso
        have hz₀_pos : 0 < G.degree z₀ := Nat.pos_of_ne_zero hz₀_ne
        obtain ⟨zStar, hzStarS, hzStar_max⟩ :=
          Finset.exists_max_image S (fun z ↦ G.degree z) ⟨z₀, hz₀S⟩
        have hzStar_lt : G.degree zStar < G.maxDegree - 1 := (Finset.mem_filter.mp hzStarS).2
        have hzStar_pos : 0 < G.degree zStar := lt_of_lt_of_le hz₀_pos (hzStar_max z₀ hz₀S)
        have hS_sub_L : ∀ z ∈ S, G.neighborFinset z ⊆ L := by
          intro z hzS w hw
          have hzw : G.Adj z w := (SimpleGraph.mem_neighborFinset G z w).mp hw
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
          by_contra hw_not
          push Not at hw_not
          exact hR z hzS w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_not⟩) hzw
        have hS_nested : ∀ z ∈ S, G.neighborFinset z ⊆ G.neighborFinset zStar := by
          intro z hzS w hw
          have hzw : G.Adj z w := (SimpleGraph.mem_neighborFinset G z w).mp hw
          have hz_lt : G.degree z < G.maxDegree - 1 := (Finset.mem_filter.mp hzS).2
          have hwL : w ∈ L := hS_sub_L z hzS hw
          have hw_ge : G.maxDegree - 1 ≤ G.degree w := (Finset.mem_filter.mp hwL).2
          have hw_ne : w ≠ zStar := fun heq ↦ by subst heq; omega
          have hdom : G.Dominates z zStar := upper_transfer_dominates_nat G hG
            (hzStar_max z hzS)
            (by
              have h1 := (upper_noncore_degree_bounds G hG hΔ_small hz_lt).2
              have h2 := (upper_noncore_degree_bounds G hG hΔ_small hzStar_lt).2
              omega)
          exact (SimpleGraph.mem_neighborFinset G zStar w).mpr (hdom w hw_ne hzw)
        have hy_complete : ∀ y ∈ G.neighborFinset zStar, ∀ ω ∈ L, y ≠ ω → G.Adj y ω := by
          intro y hy ω hω hyω
          have hzSy : G.Adj zStar y := (SimpleGraph.mem_neighborFinset G zStar y).mp hy
          have hω_ge : G.maxDegree - 1 ≤ G.degree ω := (Finset.mem_filter.mp hω).2
          have hdom : G.Dominates zStar ω :=
            dominates_core_of_noncore G hG hΔ_small hzStar_lt hω_ge
          exact (hdom y hyω hzSy).symm
        refine Or.inl (isThresholdGraph_of_core_clique G hG hΔ_small fun ω₁ ω₂ hω₁ hω₂ hne ↦ ?_)
        have hω₁L : ω₁ ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ ω₁, hω₁⟩
        have hω₂L : ω₂ ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ ω₂, hω₂⟩
        by_cases hω₁N : ω₁ ∈ G.neighborFinset zStar
        · exact hy_complete ω₁ hω₁N ω₂ hω₂L hne
        · have hN_nonempty : (G.neighborFinset zStar).Nonempty := by
            rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]
            exact hzStar_pos
          obtain ⟨y₀, hy₀N⟩ := hN_nonempty
          have hy₀L : y₀ ∈ L := hS_sub_L zStar hzStarS hy₀N
          have hL_pos : 1 ≤ L.card := Finset.card_pos.mpr ⟨y₀, hy₀L⟩
          have hy₀_sub : insert zStar (L.erase y₀) ⊆ G.neighborFinset y₀ := by
            intro w hw
            rw [SimpleGraph.mem_neighborFinset]
            rcases Finset.mem_insert.mp hw with hw_eq | hw_er
            · rw [hw_eq]
              exact ((SimpleGraph.mem_neighborFinset G zStar y₀).mp hy₀N).symm
            · obtain ⟨hw_ne, hwL⟩ := Finset.mem_erase.mp hw_er
              exact hy_complete y₀ hy₀N w hwL hw_ne.symm
          have hzStar_notMem : zStar ∉ L.erase y₀ := by
            rw [Finset.mem_erase]
            rintro ⟨_, hzL⟩
            have hz_ge : G.maxDegree - 1 ≤ G.degree zStar := (Finset.mem_filter.mp hzL).2
            omega
          have hcard_ins : (insert zStar (L.erase y₀)).card = L.card := by
            rw [Finset.card_insert_of_notMem hzStar_notMem, Finset.card_erase_of_mem hy₀L]
            omega
          have hL_le_Δ : L.card ≤ G.maxDegree := by
            have hle1 : (insert zStar (L.erase y₀)).card ≤ (G.neighborFinset y₀).card :=
              Finset.card_le_card hy₀_sub
            rw [hcard_ins, SimpleGraph.card_neighborFinset_eq_degree] at hle1
            exact hle1.trans (G.degree_le_maxDegree y₀)
          have hω₁_sub : G.neighborFinset ω₁ ⊆ L.erase ω₁ := by
            intro w hw
            have hω₁w : G.Adj ω₁ w := (SimpleGraph.mem_neighborFinset G ω₁ w).mp hw
            refine Finset.mem_erase.mpr ⟨hω₁w.ne.symm, ?_⟩
            by_contra hw_notL
            have hw_lt : G.degree w < G.maxDegree - 1 := by
              simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hw_notL
              exact hw_notL
            have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_lt⟩
            have hω₁_in_w : ω₁ ∈ G.neighborFinset w :=
              (SimpleGraph.mem_neighborFinset G w ω₁).mpr hω₁w.symm
            exact hω₁N (hS_nested w hwS hω₁_in_w)
          have hcard_er : (L.erase ω₁).card = L.card - 1 := Finset.card_erase_of_mem hω₁L
          have hcard_le : (G.neighborFinset ω₁).card ≤ L.card - 1 :=
            hcard_er ▸ Finset.card_le_card hω₁_sub
          rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard_le
          have hcard_eq : (L.erase ω₁).card ≤ (G.neighborFinset ω₁).card := by
            rw [hcard_er, SimpleGraph.card_neighborFinset_eq_degree]
            omega
          have heq_nbhd : G.neighborFinset ω₁ = L.erase ω₁ :=
            Finset.eq_of_subset_of_card_le hω₁_sub hcard_eq
          have hω₂_mem : ω₂ ∈ G.neighborFinset ω₁ := by
            rw [heq_nbhd]
            exact Finset.mem_erase.mpr ⟨hne.symm, hω₂L⟩
          exact (SimpleGraph.mem_neighborFinset G ω₁ ω₂).mp hω₂_mem

/-! ### 5. Quantitative Finite-$n$ and Asymptotic Core Upper Bounds -/

private lemma abs_phiNat_div_cube_sub_psi_le {n d : ℕ} (hn : 0 < n) (hd : d < n) :
    |(phiNat n d : ℝ) / (n : ℝ) ^ 3 - psi ((d : ℝ) / (n : ℝ))| ≤ 1 / (n : ℝ) := by
  set nR : ℝ := (n : ℝ) with hnR_def
  have hn_pos : 0 < nR := Nat.cast_pos.mpr hn
  have hn_ne : nR ≠ 0 := hn_pos.ne'
  have hn_ge1 : (1 : ℝ) ≤ nR := by
    rw [hnR_def]
    exact Nat.one_le_cast.mpr hn
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp only [phiNat_apply, zero_mul, Nat.cast_zero, zero_div, psi_apply, zero_pow two_ne_zero,
      sub_zero, abs_zero]
    positivity
  · let y : ℝ := (d : ℝ) / nR
    have hy0 : 0 ≤ y := by positivity
    have hy1 : y ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hd.le)
    have hd_le_pred : d ≤ n - 1 := by omega
    have hphi_cast : (phiNat n d : ℝ) = (d : ℝ) * ((d : ℝ) - 1) * (nR - 1 - (d : ℝ)) := by
      rw [phiNat_apply, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hd_pos,
        Nat.cast_sub hd_le_pred, Nat.cast_sub hn, ← hnR_def, Nat.cast_one]
    have hphi_div : (phiNat n d : ℝ) / nR ^ 3 = y * (y - 1 / nR) * (1 - 1 / nR - y) := by
      rw [hphi_cast]
      dsimp only [y]
      field_simp
    have hid : psi y - y * (y - 1 / nR) * (1 - 1 / nR - y) = y * (1 / nR) * (1 - 1 / nR) := by
      rw [psi_apply]
      ring
    have hinv_nn : 0 ≤ 1 / nR := by positivity
    have hinv_le1 : 1 / nR ≤ 1 := div_le_one_of_le₀ hn_ge1 hn_pos.le
    have h1_nn : 0 ≤ 1 - 1 / nR := sub_nonneg.mpr hinv_le1
    have hprod_nn : 0 ≤ y * (1 / nR) * (1 - 1 / nR) :=
      mul_nonneg (mul_nonneg hy0 hinv_nn) h1_nn
    have hy1_mul : y * (1 - 1 / nR) ≤ 1 := by nlinarith
    rw [hphi_div, abs_sub_comm, hid, abs_of_nonneg hprod_nn]
    calc
      y * (1 / nR) * (1 - 1 / nR) = (y * (1 - 1 / nR)) * (1 / nR) := by ring
      _ ≤ 1 * (1 / nR) := mul_le_mul_of_nonneg_right hy1_mul hinv_nn
      _ = 1 / nR := one_mul _

private lemma abs_psi_sub_psi_le {y μ : ℝ} (hy : y ∈ Set.Icc 0 1) (hμ : μ ∈ Set.Icc 0 1) :
    |psi y - psi μ| ≤ |y - μ| := by
  obtain ⟨hy0, hy1⟩ := hy
  obtain ⟨hμ0, hμ1⟩ := hμ
  rw [abs_sub_comm, psi_sub_psi, abs_mul, abs_sub_comm μ y]
  have hsec_lo : -1 ≤ secantA y μ := by
    rw [secantA_apply]
    have hy_prod : 0 ≤ y * (1 - y) := by nlinarith
    have hμ_prod : 0 ≤ μ * (1 - μ) := by nlinarith
    have hyμ_le1 : y * μ ≤ 1 := by nlinarith
    linarith
  have hsec_hi : secantA y μ ≤ 1 := by
    rw [secantA_apply]
    have h1yμ : 0 ≤ (1 - y) * (1 - μ) := by nlinarith
    nlinarith [sq_nonneg y, sq_nonneg μ]
  have hsec_abs : |secantA y μ| ≤ 1 := abs_le.mpr ⟨hsec_lo, hsec_hi⟩
  nlinarith [abs_nonneg (y - μ)]

/-- Quantitative finite-$n$ upper bound on $p(S_{2,1}, G)$ for any nonempty finite graph $G$
satisfying `IsAlmostRegularPlusIsolated G`: with $\beta_G = 2 e(G) / |V|^2$,
$p(S_{2,1}, G) \le c(\beta_G) + \max(0, 2\sqrt{\beta_G} - 1) + 2 / |V|$. -/
theorem s21Density_le_quasiCliqueProfile_add {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) (hcore : IsAlmostRegularPlusIsolated G) :
    let n : ℝ := (Fintype.card V : ℝ)
    let βG : ℝ := 2 * (G.edgeFinset.card : ℝ) / n ^ 2
    s21Density G ≤ quasiCliqueProfile βG + max 0 (2 * √βG - 1) + 2 / n := by
  intro n βG
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hn_ne : n ≠ 0 := hn_pos.ne'
  obtain ⟨L, hiso, hdiff⟩ := (isAlmostRegularPlusIsolated_iff G).mp hcore
  rcases Nat.eq_zero_or_pos G.edgeFinset.card with hm0 | hm_pos
  · have hsum0 : ∑ v : V, G.degree v = 0 := by
      rw [G.sum_degrees_eq_twice_card_edges, hm0, mul_zero]
    have hdeg0 : ∀ v : V, G.degree v = 0 :=
      fun v ↦ (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp hsum0 v
        (Finset.mem_univ v)
    have hcnt0 : s21Count G = 0 := by
      rw [s21Count_eq_sum_phiNat]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      simp [phiNat_apply, hdeg0 v]
    have hβ0 : βG = 0 := by simp [βG, hm0]
    rw [s21Density_eq_div, hcnt0, Nat.cast_zero, zero_div, hβ0, quasiCliqueProfile_apply]
    have hmax0 : max (0 : ℝ) (2 * √0 - 1) = 0 := by simp
    rw [hmax0]
    simp only [Real.sqrt_zero, zero_pow (by decide : 3 ≠ 0), zero_mul, add_zero]
    positivity
  · let s : ℕ := L.card
    let σ : ℝ := (s : ℝ) / n
    have hsum_L : ∑ v ∈ L, G.degree v = 2 * G.edgeFinset.card := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      exact Finset.sum_subset (Finset.subset_univ L) fun v _ hvL ↦ hiso v hvL
    have hs_pos : 0 < s := by
      by_contra hs0
      have hL_empty : L = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hs0)
      rw [hL_empty, Finset.sum_empty] at hsum_L
      omega
    have hs_pos_R : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
    have hσ_pos : 0 < σ := div_pos hs_pos_R hn_pos
    have hσ_ne : σ ≠ 0 := hσ_pos.ne'
    have hs_le_n : s ≤ Fintype.card V := Finset.card_le_univ L
    have hs_le_nR : (s : ℝ) ≤ n := Nat.cast_le.mpr hs_le_n
    have hσ_le1 : σ ≤ 1 := (div_le_one hn_pos).mpr hs_le_nR
    have hdeg_le_s : ∀ v ∈ L, G.degree v ≤ s := by
      intro v _
      classical
      have hsub : G.neighborFinset v ⊆ L := by
        intro w hw
        have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
        by_contra hwL
        have hw0 : G.degree w = 0 := hiso w hwL
        have hw_pos : 0 < G.degree w := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset G w v).mpr hvw.symm⟩
        omega
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card hsub
    have h2m_le_sq : 2 * G.edgeFinset.card ≤ s ^ 2 := by
      calc
        2 * G.edgeFinset.card = ∑ v ∈ L, G.degree v := hsum_L.symm
        _ ≤ ∑ _v ∈ L, s := Finset.sum_le_sum hdeg_le_s
        _ = s ^ 2 := by simp [s, sq]
    have hβ_pos : 0 < βG := by
      dsimp only [βG]
      have hm_pos_R : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hm_pos
      positivity
    have hβ_le_σ_sq : βG ≤ σ ^ 2 := by
      dsimp only [βG, σ]
      rw [div_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast h2m_le_sq
    set t : ℝ := √βG with ht_def
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hβ_pos
    have ht_sq : t ^ 2 = βG := Real.sq_sqrt hβ_pos.le
    have ht_le_σ : t ≤ σ := by nlinarith [ht_sq, hβ_le_σ_sq, ht_pos, hσ_pos]
    have ht_le1 : t ≤ 1 := ht_le_σ.trans hσ_le1
    let μ : ℝ := βG / σ
    have hμ_nn : 0 ≤ μ := div_nonneg hβ_pos.le hσ_pos.le
    have hμ_le1 : μ ≤ 1 := by
      have hμ_le_σ : μ ≤ σ := by
        dsimp only [μ]
        rw [div_le_iff₀ hσ_pos]
        nlinarith [hβ_le_σ_sq]
      exact hμ_le_σ.trans hσ_le1
    have hdeg_conc : ∀ v ∈ L, |(G.degree v : ℝ) / n - μ| ≤ 1 / n := by
      intro v hvL
      have hsum_R : ∑ u ∈ L, (G.degree u : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
        exact_mod_cast hsum_L
      have hdiff_sum :
          (s : ℝ) * (G.degree v : ℝ) - 2 * (G.edgeFinset.card : ℝ) =
            ∑ u ∈ L, ((G.degree v : ℝ) - (G.degree u : ℝ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum_R]
      have habs_sum :
          |(s : ℝ) * (G.degree v : ℝ) - 2 * (G.edgeFinset.card : ℝ)| ≤ (s : ℝ) := by
        rw [hdiff_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          ∑ u ∈ L, |(G.degree v : ℝ) - (G.degree u : ℝ)|
            ≤ ∑ _u ∈ L, (1 : ℝ) := by
              refine Finset.sum_le_sum fun u huL ↦ abs_le.mpr ⟨?_, ?_⟩
              · have h1 : (G.degree u : ℝ) ≤ (G.degree v : ℝ) + 1 := by
                  exact_mod_cast hdiff u huL v hvL
                linarith
              · have h2 : (G.degree v : ℝ) ≤ (G.degree u : ℝ) + 1 := by
                  exact_mod_cast hdiff v hvL u huL
                linarith
          _ = (s : ℝ) := by simp [s]
      have hquot :
          (G.degree v : ℝ) / n - μ =
            ((s : ℝ) * (G.degree v : ℝ) - 2 * (G.edgeFinset.card : ℝ)) / ((s : ℝ) * n) := by
        dsimp only [μ, βG, σ]
        have hs_ne : (s : ℝ) ≠ 0 := hs_pos_R.ne'
        field_simp
      rw [hquot, abs_div, abs_of_pos (mul_pos hs_pos_R hn_pos)]
      calc
        |(s : ℝ) * (G.degree v : ℝ) - 2 * (G.edgeFinset.card : ℝ)| / ((s : ℝ) * n)
          ≤ (s : ℝ) / ((s : ℝ) * n) :=
            div_le_div_of_nonneg_right habs_sum (mul_pos hs_pos_R hn_pos).le
        _ = 1 / n := by
            have hs_ne : (s : ℝ) ≠ 0 := hs_pos_R.ne'
            field_simp
    have hdens_eq :
        s21Density G =
          ∑ v ∈ L, (1 / n) * ((phiNat (Fintype.card V) (G.degree v) : ℝ) / n ^ 3) := by
      rw [s21Density_eq_div, s21Count_eq_sum_phiNat, Nat.cast_sum]
      have hsub_sum :
          (∑ v : V, (phiNat (Fintype.card V) (G.degree v) : ℝ)) =
            ∑ v ∈ L, (phiNat (Fintype.card V) (G.degree v) : ℝ) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ L) fun v _ hvL ↦ ?_
        simp [phiNat_apply, hiso v hvL]
      rw [hsub_sum, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    have hσ_psi_eq : σ * psi μ = ∑ _v ∈ L, (1 / n) * psi μ := by
      simp only [Finset.sum_const, nsmul_eq_mul, s, σ]
      ring
    have hdens_approx : |s21Density G - σ * psi μ| ≤ 2 / n := by
      rw [hdens_eq, hσ_psi_eq, ← Finset.sum_sub_distrib]
      calc
        |∑ v ∈ L, ((1 / n) * ((phiNat (Fintype.card V) (G.degree v) : ℝ) / n ^ 3) -
            (1 / n) * psi μ)|
          ≤ ∑ v ∈ L, |(1 / n) * ((phiNat (Fintype.card V) (G.degree v) : ℝ) / n ^ 3) -
              (1 / n) * psi μ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _v ∈ L, (1 / n) * (2 / n) := by
            refine Finset.sum_le_sum fun v hvL ↦ ?_
            have hmul :
                (1 / n) * ((phiNat (Fintype.card V) (G.degree v) : ℝ) / n ^ 3) -
                  (1 / n) * psi μ =
                (1 / n) * (((phiNat (Fintype.card V) (G.degree v) : ℝ) / n ^ 3) - psi μ) := by
              ring
            rw [hmul, abs_mul, abs_of_nonneg (by positivity)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hd_lt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
            have h1 := abs_phiNat_div_cube_sub_psi_le hn hd_lt
            have hy_mem : (G.degree v : ℝ) / n ∈ Set.Icc 0 1 :=
              ⟨by positivity, (div_le_one hn_pos).mpr (Nat.cast_le.mpr hd_lt.le)⟩
            have h2 := (abs_psi_sub_psi_le hy_mem ⟨hμ_nn, hμ_le1⟩).trans (hdeg_conc v hvL)
            calc
              |(phiNat (Fintype.card V) (G.degree v) : ℝ) / n ^ 3 - psi μ|
                ≤ |(phiNat (Fintype.card V) (G.degree v) : ℝ) / n ^ 3 -
                    psi ((G.degree v : ℝ) / n)| +
                  |psi ((G.degree v : ℝ) / n) - psi μ| := abs_sub_le _ _ _
              _ ≤ 1 / n + 1 / n := add_le_add h1 h2
              _ = 2 / n := by ring
        _ = (s : ℝ) * (2 / n ^ 2) := by
            simp only [Finset.sum_const, nsmul_eq_mul, s]
            ring
        _ ≤ n * (2 / n ^ 2) := mul_le_mul_of_nonneg_right hs_le_nR (by positivity)
        _ = 2 / n := by field_simp
    have hdens_le : s21Density G ≤ σ * psi μ + 2 / n := by
      linarith [(abs_le.mp hdens_approx).2]
    have halg :
        σ * psi μ - quasiCliqueProfile βG =
          (t ^ 3 * (σ - t) / σ ^ 2) * (t ^ 2 - σ * (1 - t)) := by
      rw [quasiCliqueProfile_apply, psi_apply, ← ht_def]
      dsimp only [μ]
      rw [← ht_sq]
      field_simp
      ring
    set A : ℝ := t ^ 3 * (σ - t) / σ ^ 2
    have hA_nn : 0 ≤ A := by
      dsimp only [A]
      have hst : 0 ≤ σ - t := sub_nonneg.mpr ht_le_σ
      positivity
    have hA_le1 : A ≤ 1 := by
      dsimp only [A]
      rw [div_le_one (sq_pos_of_pos hσ_pos)]
      have ht3_le : t ^ 3 ≤ σ ^ 2 := by
        calc
          t ^ 3 = t ^ 2 * t := by ring
          _ ≤ σ ^ 2 * 1 := mul_le_mul (by nlinarith [ht_le_σ, ht_pos]) ht_le1 ht_pos.le
              (sq_nonneg σ)
          _ = σ ^ 2 := mul_one _
      have hst_le1 : σ - t ≤ 1 := by linarith
      have hst_nn : 0 ≤ σ - t := sub_nonneg.mpr ht_le_σ
      calc
        t ^ 3 * (σ - t) ≤ σ ^ 2 * 1 := mul_le_mul ht3_le hst_le1 hst_nn (sq_nonneg σ)
        _ = σ ^ 2 := mul_one _
    have hfac_le : t ^ 2 - σ * (1 - t) ≤ max 0 (2 * t - 1) := by
      have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht_le1
      have hσ_mul : t * (1 - t) ≤ σ * (1 - t) := mul_le_mul_of_nonneg_right ht_le_σ h1t_nn
      have hstep1 : t ^ 2 - σ * (1 - t) ≤ t * (2 * t - 1) := by nlinarith
      have hmax_nn : 0 ≤ max 0 (2 * t - 1) := le_max_left 0 (2 * t - 1)
      have hmax_ge : 2 * t - 1 ≤ max 0 (2 * t - 1) := le_max_right 0 (2 * t - 1)
      have hstep2 : t * (2 * t - 1) ≤ max 0 (2 * t - 1) := by
        calc
          t * (2 * t - 1) ≤ t * max 0 (2 * t - 1) :=
            mul_le_mul_of_nonneg_left hmax_ge ht_pos.le
          _ ≤ 1 * max 0 (2 * t - 1) := mul_le_mul_of_nonneg_right ht_le1 hmax_nn
          _ = max 0 (2 * t - 1) := one_mul _
      exact hstep1.trans hstep2
    have hdiff_le : σ * psi μ - quasiCliqueProfile βG ≤ max 0 (2 * t - 1) := by
      rw [halg]
      have hmax_nn : 0 ≤ max 0 (2 * t - 1) := le_max_left 0 (2 * t - 1)
      calc
        A * (t ^ 2 - σ * (1 - t)) ≤ A * max 0 (2 * t - 1) :=
          mul_le_mul_of_nonneg_left hfac_le hA_nn
        _ ≤ 1 * max 0 (2 * t - 1) := mul_le_mul_of_nonneg_right hA_le1 hmax_nn
        _ = max 0 (2 * t - 1) := one_mul _
    linarith

private lemma continuous_quasiCliqueProfile : Continuous quasiCliqueProfile := by
  have heq : quasiCliqueProfile = fun x : ℝ ↦ (√x) ^ 3 * (1 - √x) := by
    funext x
    exact quasiCliqueProfile_apply x
  rw [heq]
  fun_prop

private lemma max_two_mul_sqrt_sub_one_eq_zero {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    max (0 : ℝ) (2 * √β - 1) = 0 := by
  refine max_eq_left ?_
  have hs0 : 0 ≤ √β := Real.sqrt_nonneg β
  have hsq : (√β) ^ 2 = β := Real.sq_sqrt hβ.1
  have hs_le : √β ≤ 1 / 2 := by nlinarith [hβ.2]
  linarith

/-- For $\beta \in [0, 1/4]$ and any sequence $(G_n)$ of graphs on `Fin n` satisfying
`IsAlmostRegularPlusIsolated (G n)` with $2 e(G_n) / n^2 \to \beta$, the upper limit of
$p(S_{2,1}, G_n)$ is at most the quasi-clique profile $c(\beta)$. -/
theorem upper_core_limsup_le {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 4))
    (G : ∀ n : ℕ, SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj]
    (hcore : ∀ n : ℕ, IsAlmostRegularPlusIsolated (G n))
    (hedges : Tendsto (fun n : ℕ ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 β)) :
    Filter.limsup (fun n : ℕ ↦ s21Density (G n)) atTop ≤ quasiCliqueProfile β := by
  let βn : ℕ → ℝ := fun n ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2
  let rhs : ℕ → ℝ := fun n ↦
    quasiCliqueProfile (βn n) + max 0 (2 * √(βn n) - 1) + 2 / (n : ℝ)
  have hev : (fun n : ℕ ↦ s21Density (G n)) ≤ᶠ[atTop] rhs := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
    have hn_pos : 0 < Fintype.card (Fin n) := by omega
    have hbd := s21Density_le_quasiCliqueProfile_add (G n) hn_pos (hcore n)
    dsimp only at hbd
    simpa only [hcard, βn, rhs] using hbd
  have hcont_pen : Continuous (fun x : ℝ ↦ max (0 : ℝ) (2 * √x - 1)) := by fun_prop
  have hlim_qc : Tendsto (fun n : ℕ ↦ quasiCliqueProfile (βn n)) atTop
      (𝓝 (quasiCliqueProfile β)) :=
    (continuous_quasiCliqueProfile.tendsto β).comp hedges
  have hlim_pen : Tendsto (fun n : ℕ ↦ max (0 : ℝ) (2 * √(βn n) - 1)) atTop (𝓝 0) := by
    have hpen := (hcont_pen.tendsto β).comp hedges
    rwa [max_two_mul_sqrt_sub_one_eq_zero hβ] at hpen
  have hlim_err : Tendsto (fun n : ℕ ↦ 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hrhs : Tendsto rhs atTop (𝓝 (quasiCliqueProfile β)) := by
    have hadd := (hlim_qc.add hlim_pen).add hlim_err
    simpa only [add_zero, rhs] using hadd
  have hcobu : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ s21Density (G n)) := by
    refine Filter.isCoboundedUnder_le_of_eventually_le atTop (x := 0) ?_
    exact Filter.Eventually.of_forall fun n ↦ by
      rw [s21Density_def]
      exact SimpleGraph.semiInducedDensity_nonneg s21Star (G n)
  exact (Filter.limsup_le_limsup hev hcobu hrhs.isBoundedUnder_le).trans_eq hrhs.limsup_eq

/-- Convergent-limit corollary of `upper_core_limsup_le`: if $p(S_{2,1}, G_n) \to L$ and
$2 e(G_n) / n^2 \to \beta \in [0, 1/4]$ for a sequence of almost-regular cores plus isolated
vertices, then $L \le c(\beta)$. -/
theorem upper_core_limit_le {β L : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 4))
    (G : ∀ n : ℕ, SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj]
    (hcore : ∀ n : ℕ, IsAlmostRegularPlusIsolated (G n))
    (hedges : Tendsto (fun n : ℕ ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 β))
    (hlim : Tendsto (fun n : ℕ ↦ s21Density (G n)) atTop (𝓝 L)) :
    L ≤ quasiCliqueProfile β :=
  hlim.limsup_eq ▸ upper_core_limsup_le hβ G hcore hedges

/-- Normalized edge-density form of `upper_core_limsup_le` when
`SimpleGraph.edgeDensityNormalized (G n)` converges to $\beta \in [0, 1/4]$. -/
theorem upper_core_limsup_le_of_edgeDensityNormalized {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 4))
    (G : ∀ n : ℕ, SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj]
    (hcore : ∀ n : ℕ, IsAlmostRegularPlusIsolated (G n))
    (hedges : Tendsto (fun n : ℕ ↦ SimpleGraph.edgeDensityNormalized (G n)) atTop (𝓝 β)) :
    Filter.limsup (fun n : ℕ ↦ s21Density (G n)) atTop ≤ quasiCliqueProfile β := by
  have hcard : Tendsto (fun n : ℕ ↦ Fintype.card (Fin n)) atTop atTop := by
    have heq : (fun n : ℕ ↦ Fintype.card (Fin n)) = id := funext Fintype.card_fin
    rw [heq]
    exact tendsto_id
  have hedges' :=
    (SimpleGraph.tendsto_edgeDensityNormalized_iff_two_mul_div_sq G hcard).mp hedges
  refine upper_core_limsup_le hβ G hcore ?_
  simpa only [Fintype.card_fin] using hedges'

/-- Normalized edge-density form of `upper_core_limit_le` when
`SimpleGraph.edgeDensityNormalized (G n)` converges to $\beta \in [0, 1/4]$ and
$p(S_{2,1}, G_n) \to L$. -/
theorem upper_core_limit_le_of_edgeDensityNormalized {β L : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 4))
    (G : ∀ n : ℕ, SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj]
    (hcore : ∀ n : ℕ, IsAlmostRegularPlusIsolated (G n))
    (hedges : Tendsto (fun n : ℕ ↦ SimpleGraph.edgeDensityNormalized (G n)) atTop (𝓝 β))
    (hlim : Tendsto (fun n : ℕ ↦ s21Density (G n)) atTop (𝓝 L)) :
    L ≤ quasiCliqueProfile β :=
  hlim.limsup_eq ▸ upper_core_limsup_le_of_edgeDensityNormalized hβ G hcore hedges

end Papers.arxiv_2606_23351

end
