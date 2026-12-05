module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian M. Cioabă, LeLe Liu, Yi Wang,
   "Two-place Laplacian matching root integral variations are impossible", arXiv:2605.01760 (v1),
   https://arxiv.org/abs/2605.01760v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.RingTheory.Polynomial.Vieta
public import Papers.arxiv_2605_01760.LaplacianMatching

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Power-Sum Identities for Laplacian Matching Roots and Changed-Root Relations

This module formalizes the degree-sequence invariants, elementary symmetric root expansions,
fourth and fifth power-sum identities for Laplacian matching roots, one-place and two-place
Laplacian matching root integral variation (LMRIV) predicates, and the changed-root sum and
product formulas of Cioabă, Liu, and Wang (`arXiv:2605.01760v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_01760.laplacianMatchingPowerSum`,
  `Papers.arxiv_2605_01760.degPowerSum`,
  `Papers.arxiv_2605_01760.edgeDegProdSum`,
  `Papers.arxiv_2605_01760.edgeDegCubicSum`:
  power sums `p_r(G)` of Laplacian matching roots and the degree invariants `A_r(G)`, `B(G)`,
  and `C(G)` of a finite simple graph `G`, together with neighbor double-sum identities.
* `Papers.arxiv_2605_01760.two_mul_sum_edgeFinset_sym2Lift`,
  `Papers.arxiv_2605_01760.sum_edgeFinset_degree_pow_add`,
  `Papers.arxiv_2605_01760.two_mul_edgeMatchingCount_two_eq`,
  `Papers.arxiv_2605_01760.sum_edgeMatchings_two_biUnion_degree`:
  combinatorial edge-sum and `2`-matching degree identities.
* `Papers.arxiv_2605_01760.esymm_roots_laplacianMatchingPoly`,
  `Papers.arxiv_2605_01760.laplacianMatchingPowerSum_two`,
  `Papers.arxiv_2605_01760.laplacianMatchingPowerSum_three`,
  `Papers.arxiv_2605_01760.laplacianMatchingPowerSum_four`,
  `Papers.arxiv_2605_01760.laplacianMatchingPowerSum_five`,
  `Papers.arxiv_2605_01760.laplacianMatchingPowerSum_four_and_five`:
  uniform elementary symmetric root expansion and closed-form identities for `p_2(G)`, `p_3(G)`,
  `p_4(G)`, and `p_5(G)`.
* `Papers.arxiv_2605_01760.IsOnePlaceLMRIV`,
  `Papers.arxiv_2605_01760.IsTwoPlaceLMRIV`,
  `Papers.arxiv_2605_01760.IsTwoPlaceLMRIVEdge`,
  `Papers.arxiv_2605_01760.IsTwoPlaceLMRIVOrdered`:
  one-place and two-place Laplacian matching root integral variation predicates and their multiset
  and zero-one shift-pattern characterizations.
* `Papers.arxiv_2605_01760.degPowerSum_sup_edge_sub`,
  `Papers.arxiv_2605_01760.sum_and_mul_of_roots_twoPlace_shift`,
  `Papers.arxiv_2605_01760.sum_and_mul_of_twoPlaceLMRIV_at`,
  `Papers.arxiv_2605_01760.changed_roots_sum_and_mul_of_twoPlaceLMRIV`:
  degree power-sum variation under non-edge addition and the changed-root sum and product formulas
  under two-place LMRIV.

## Source correspondence

`LMRIV-wang0503.tex`, Sections 1–3:
* Section 1 definitions (lines 106–108): `IsOnePlaceLMRIV`, `isOnePlaceLMRIV_iff_exists_multiset`,
  `IsTwoPlaceLMRIV`, `isTwoPlaceLMRIV_iff_exists_multiset`, `isTwoPlaceLMRIV_iff_exists_pattern`,
  `IsTwoPlaceLMRIVEdge`, `IsTwoPlaceLMRIVOrdered`.
* `\label{prop:powersums}`: `laplacianMatchingPowerSum_four`, `laplacianMatchingPowerSum_five`,
  `laplacianMatchingPowerSum_four_and_five` (with proof steps `sum_edgeFinset_degree_pow_add`,
  `sum_edgeMatchings_two_biUnion_degree`, `two_mul_edgeMatchingCount_two_eq`,
  `esymm_roots_laplacianMatchingPoly`, `esymm_roots_laplacianMatchingPoly_one` through
  `esymm_roots_laplacianMatchingPoly_five`).
* `\label{lem:WCC}`, `\label{eq:sumprod}`: `changed_roots_sum_and_mul_of_twoPlaceLMRIV`,
  `sum_and_mul_of_twoPlaceLMRIV_at`, `sum_and_mul_of_roots_twoPlace_shift`.
* `\label{eq:DeltaAr}`: `degPowerSum_sup_edge_sub`.

## Formalization Notes

None.
-/

public section

open scoped Finset Polynomial

namespace Papers.arxiv_2605_01760

/-! ### 1. Power Sums of Laplacian Matching Roots and Degree Invariants -/

section Invariants

private lemma degree_eq_of_fintype {V : Type*} (G : SimpleGraph V) (v : V)
    (inst₁ inst₂ : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v inst₁ = @SimpleGraph.degree V G v inst₂ := by
  congr 1; exact Subsingleton.elim inst₁ inst₂

private lemma edgeFinset_eq_of_fintype {V : Type*} (G : SimpleGraph V)
    (inst₁ inst₂ : Fintype G.edgeSet) :
    @SimpleGraph.edgeFinset V G inst₁ = @SimpleGraph.edgeFinset V G inst₂ := by
  congr 1; exact Subsingleton.elim inst₁ inst₂

/-- The `r`-th power sum `p_r(G) = ∑_{i=1}^n \lambda_i(G)^r` of the Laplacian matching roots of a
finite simple graph `G`. -/
noncomputable def laplacianMatchingPowerSum {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r : ℕ) : ℝ :=
  ∑ i : Fin (Fintype.card V), laplacianMatchingRoot G i ^ r

theorem laplacianMatchingPowerSum_def {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    laplacianMatchingPowerSum G r =
      ∑ i : Fin (Fintype.card V), laplacianMatchingRoot G i ^ r := by rfl

/-- `laplacianMatchingPowerSum G r` equals the sum of `x ↦ x ^ r` over the root multiset
`(laplacianMatchingPoly G).roots`. -/
theorem laplacianMatchingPowerSum_eq_sum_roots {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r : ℕ) :
    laplacianMatchingPowerSum G r = ((laplacianMatchingPoly G).roots.map (· ^ r)).sum :=
  sum_laplacianMatchingRoot_comp G (· ^ r)

@[simp]
theorem laplacianMatchingPowerSum_zero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    laplacianMatchingPowerSum G 0 = (Fintype.card V : ℝ) := by
  simp [laplacianMatchingPowerSum_def]

/-- First power sum of Laplacian matching roots: `p_1(G) = 2 * |E(G)|`. -/
theorem laplacianMatchingPowerSum_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    laplacianMatchingPowerSum G 1 = 2 * (#G.edgeFinset : ℝ) := by
  simpa [laplacianMatchingPowerSum_def] using
    sum_laplacianMatchingRoot_eq_two_mul_card_edgeFinset G

/-- The `r`-th degree power sum `A_r(G) = ∑_{v ∈ V(G)} d_G(v)^r` of a finite simple graph `G`,
defined without requiring decidable adjacency on `G`. -/
noncomputable def degPowerSum {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) : ℝ :=
  let _ := Classical.decRel G.Adj
  ∑ v : V, (G.degree v : ℝ) ^ r

theorem degPowerSum_def {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    degPowerSum G r =
      (let _ := Classical.decRel G.Adj
      ∑ v : V, (G.degree v : ℝ) ^ r) := by rfl

/-- Explicit sum formula for `degPowerSum G r` given `[DecidableRel G.Adj]`. -/
theorem degPowerSum_eq_sum_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) :
    degPowerSum G r = ∑ v : V, (G.degree v : ℝ) ^ r := by
  rw [degPowerSum_def]
  exact Finset.sum_congr rfl fun v _ ↦ by
    rw [degree_eq_of_fintype G v _ _]

@[simp]
theorem degPowerSum_zero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    degPowerSum G 0 = (Fintype.card V : ℝ) := by
  simp [degPowerSum_def]

/-- Handshaking formula for `degPowerSum G 1`: `A_1(G) = 2 * |E(G)|`. -/
theorem degPowerSum_one {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    degPowerSum G 1 = 2 * (#G.edgeFinset : ℝ) := by
  rw [degPowerSum_eq_sum_degree]
  simp only [pow_one]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- The edge degree-product sum `B(G) = ∑_{xy ∈ E(G)} d_G(x) d_G(y)` of a finite simple graph `G`,
defined without requiring decidable adjacency on `G`. -/
noncomputable def edgeDegProdSum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  let _ := Classical.decRel G.Adj
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun x y : V ↦ (G.degree x : ℝ) * (G.degree y : ℝ), fun _ _ ↦ mul_comm _ _⟩ e

theorem edgeDegProdSum_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    edgeDegProdSum G =
      (let _ := Classical.decRel G.Adj
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun x y : V ↦ (G.degree x : ℝ) * (G.degree y : ℝ),
          fun _ _ ↦ mul_comm _ _⟩ e) := by rfl

/-- Explicit `G.edgeFinset` formula for `edgeDegProdSum G` given `[DecidableRel G.Adj]`. -/
theorem edgeDegProdSum_eq_sum_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    edgeDegProdSum G =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun x y : V ↦ (G.degree x : ℝ) * (G.degree y : ℝ),
          fun _ _ ↦ mul_comm _ _⟩ e := by
  rw [edgeDegProdSum_def, edgeFinset_eq_of_fintype G _ _]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ x y =>
    simp only [Sym2.lift_mk]
    rw [degree_eq_of_fintype G x _ _, degree_eq_of_fintype G y _ _]

/-- The cubic edge-degree sum `C(G) = ∑_{xy ∈ E(G)} (d_G(x)^2 d_G(y) + d_G(x) d_G(y)^2)` of a
finite simple graph `G`, defined without requiring decidable adjacency on `G`. -/
noncomputable def edgeDegCubicSum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  let _ := Classical.decRel G.Adj
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun x y : V ↦
      (G.degree x : ℝ) ^ 2 * (G.degree y : ℝ) + (G.degree x : ℝ) * (G.degree y : ℝ) ^ 2,
      fun _ _ ↦ by ring⟩ e

theorem edgeDegCubicSum_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    edgeDegCubicSum G =
      (let _ := Classical.decRel G.Adj
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun x y : V ↦
          (G.degree x : ℝ) ^ 2 * (G.degree y : ℝ) + (G.degree x : ℝ) * (G.degree y : ℝ) ^ 2,
          fun _ _ ↦ by ring⟩ e) := by rfl

/-- Explicit `G.edgeFinset` formula for `edgeDegCubicSum G` given `[DecidableRel G.Adj]`. -/
theorem edgeDegCubicSum_eq_sum_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    edgeDegCubicSum G =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun x y : V ↦
          (G.degree x : ℝ) ^ 2 * (G.degree y : ℝ) + (G.degree x : ℝ) * (G.degree y : ℝ) ^ 2,
          fun _ _ ↦ by ring⟩ e := by
  rw [edgeDegCubicSum_def, edgeFinset_eq_of_fintype G _ _]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ x y =>
    simp only [Sym2.lift_mk]
    rw [degree_eq_of_fintype G x _ _, degree_eq_of_fintype G y _ _]

/-! ### 2. Combinatorial Edge-Sum and `2`-Matching Identities -/

/-- Double-counting a symmetric vertex-pair function over `G.edgeFinset` equals summing over all
ordered adjacent pairs `(x, y)` with `y ∈ G.neighborFinset x`. -/
theorem two_mul_sum_edgeFinset_sym2Lift {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x) :
    2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e =
      ∑ x : V, ∑ y ∈ G.neighborFinset x, f x y := by
  classical
  have hedge : 2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e =
      ∑ d : G.Dart, f d.fst d.snd := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := SimpleGraph.Dart.edge)
        (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with | _ x y =>
      let d₀ : G.Dart := ⟨(x, y), G.mem_edgeFinset.mp he⟩
      have hfib : Finset.univ.filter (fun d : G.Dart ↦ d.edge = s(x, y)) = {d₀, d₀.symm} :=
        d₀.edge_fiber
      rw [hfib, Finset.sum_pair d₀.symm_ne.symm]
      change 2 * f x y = f x y + f y x
      rw [hf y x, two_mul]
  have hvert : (∑ d : G.Dart, f d.fst d.snd) =
      ∑ x : V, ∑ y ∈ G.neighborFinset x, f x y := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.fst)
        (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    refine Finset.sum_bij (fun d _ ↦ d.snd)
      (fun d hd ↦ (Finset.mem_filter.mp hd).2 ▸ (G.mem_neighborFinset d.fst d.snd).mpr d.adj)
      (fun d₁ hd₁ d₂ hd₂ hsnd ↦ SimpleGraph.Dart.ext _ _
        (Prod.ext ((Finset.mem_filter.mp hd₁).2.trans (Finset.mem_filter.mp hd₂).2.symm) hsnd))
      (fun y hy ↦ ⟨⟨(x, y), (G.mem_neighborFinset x y).mp hy⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2])
  exact hedge.trans hvert

/-- Ordered-neighbor double-sum formula for `2 * edgeDegProdSum G`. -/
theorem two_mul_edgeDegProdSum_eq_sum_neighbors {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * edgeDegProdSum G =
      ∑ x : V, ∑ y ∈ G.neighborFinset x, (G.degree x : ℝ) * (G.degree y : ℝ) := by
  rw [edgeDegProdSum_eq_sum_edgeFinset]
  exact two_mul_sum_edgeFinset_sym2Lift G _ _

/-- Ordered-neighbor double-sum formula for `2 * edgeDegCubicSum G`. -/
theorem two_mul_edgeDegCubicSum_eq_sum_neighbors {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * edgeDegCubicSum G =
      ∑ x : V, ∑ y ∈ G.neighborFinset x,
        ((G.degree x : ℝ) ^ 2 * (G.degree y : ℝ) + (G.degree x : ℝ) * (G.degree y : ℝ) ^ 2) := by
  rw [edgeDegCubicSum_eq_sum_edgeFinset]
  exact two_mul_sum_edgeFinset_sym2Lift G _ _

/-- Summing `d_G(x)^k + d_G(y)^k` over all edges `xy ∈ G.edgeFinset` recovers
`degPowerSum G (k + 1)`. -/
theorem sum_edgeFinset_degree_pow_add {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    (∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun x y : V ↦ (G.degree x : ℝ) ^ k + (G.degree y : ℝ) ^ k,
        fun _ _ ↦ add_comm _ _⟩ e) = degPowerSum G (k + 1) := by
  classical
  have h2 := two_mul_sum_edgeFinset_sym2Lift G
    (fun x y : V ↦ (G.degree x : ℝ) ^ k + (G.degree y : ℝ) ^ k) (fun _ _ ↦ add_comm _ _)
  have hleft : (∑ x : V, ∑ _y ∈ G.neighborFinset x, (G.degree x : ℝ) ^ k) =
      degPowerSum G (k + 1) := by
    rw [degPowerSum_eq_sum_degree]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, pow_succ']
  have hright : (∑ x : V, ∑ y ∈ G.neighborFinset x, (G.degree y : ℝ) ^ k) =
      degPowerSum G (k + 1) := by
    have hswap : (∑ x : V, ∑ y ∈ G.neighborFinset x, (G.degree y : ℝ) ^ k) =
        ∑ y : V, ∑ _x ∈ G.neighborFinset y, (G.degree y : ℝ) ^ k := by
      have hexp : ∀ x : V, (∑ y ∈ G.neighborFinset x, (G.degree y : ℝ) ^ k) =
          ∑ y : V, if G.Adj x y then (G.degree y : ℝ) ^ k else 0 := fun x ↦ by
        rw [← Finset.sum_filter]
        congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
      have hexp' : ∀ y : V, (∑ _x ∈ G.neighborFinset y, (G.degree y : ℝ) ^ k) =
          ∑ x : V, if G.Adj y x then (G.degree y : ℝ) ^ k else 0 := fun y ↦ by
        rw [← Finset.sum_filter]
        congr 1; ext x; simp [SimpleGraph.mem_neighborFinset]
      simp_rw [hexp, hexp']
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
        simp only [G.adj_comm x y]
    rw [hswap, hleft]
  have hrhs : (∑ x : V, ∑ y ∈ G.neighborFinset x, ((G.degree x : ℝ) ^ k + (G.degree y : ℝ) ^ k)) =
      2 * degPowerSum G (k + 1) := by
    simp_rw [Finset.sum_add_distrib]
    rw [hleft, hright, two_mul]
  linarith

private lemma sum_edgeFinset_degree_add {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun x y : V ↦ (G.degree x : ℝ) + (G.degree y : ℝ),
        fun _ _ ↦ add_comm _ _⟩ e) = degPowerSum G 2 := by
  simpa only [pow_one] using sum_edgeFinset_degree_pow_add G 1

private lemma two_mul_choose_two_add_self (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    linarith

/-- Closed-form degree-square expression for twice the `2`-matching count:
`2 * \phi_2(G) = |E(G)|^2 + |E(G)| - A_2(G)`. -/
theorem two_mul_edgeMatchingCount_two_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * (G.edgeMatchingCount 2 : ℝ) =
      (#G.edgeFinset : ℝ) ^ 2 + (#G.edgeFinset : ℝ) - degPowerSum G 2 := by
  have hmatch := G.edgeMatchingCount_two
  have hm := two_mul_choose_two_add_self #G.edgeFinset
  have hdeg_sq : 2 * (∑ v : V, (G.degree v).choose 2) + ∑ v : V, G.degree v =
      ∑ v : V, G.degree v ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ two_mul_choose_two_add_self (G.degree v)
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hnat : 2 * G.edgeMatchingCount 2 + ∑ v : V, G.degree v ^ 2 =
      #G.edgeFinset ^ 2 + #G.edgeFinset := by
    linarith
  have hreal : 2 * (G.edgeMatchingCount 2 : ℝ) + ∑ v : V, (G.degree v : ℝ) ^ 2 =
      (#G.edgeFinset : ℝ) ^ 2 + (#G.edgeFinset : ℝ) := by
    exact_mod_cast hnat
  rw [degPowerSum_eq_sum_degree]
  linarith

private lemma incidenceFinset_inter_eq_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (hadj : G.Adj x y) :
    G.incidenceFinset x ∩ G.incidenceFinset y = {s(x, y)} := by
  ext e
  simp only [Finset.mem_inter, G.mem_incidenceFinset, Finset.mem_singleton]
  refine ⟨fun ⟨⟨_, hx⟩, ⟨_, hy⟩⟩ ↦ (Sym2.mem_and_mem_iff hadj.ne).mp ⟨hx, hy⟩, ?_⟩
  rintro rfl
  exact ⟨⟨hadj, Sym2.mem_mk_left x y⟩, ⟨hadj, Sym2.mem_mk_right x y⟩⟩

private lemma card_filter_mem_edgeMatchings_two_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (hadj : G.Adj x y) :
    #((G.edgeMatchings 2).filter (fun M ↦ s(x, y) ∈ M)) + (G.degree x + G.degree y) =
      #G.edgeFinset + 1 := by
  let U := G.incidenceFinset x ∪ G.incidenceFinset y
  let D := G.edgeFinset \ U
  have hbij : #((G.edgeMatchings 2).filter (fun M ↦ s(x, y) ∈ M)) = #D := by
    refine (Finset.card_bij (fun e' _ ↦ ({s(x, y), e'} : Finset (Sym2 V))) ?_ ?_ ?_).symm
    · intro e' he'
      obtain ⟨he'_edge, he'_notU⟩ := Finset.mem_sdiff.mp he'
      have he'_set : e' ∈ G.edgeSet := G.mem_edgeFinset.mp he'_edge
      have hx_not : x ∉ e' := fun hx ↦ he'_notU (Finset.mem_union_left _
        (G.mem_incidenceFinset.mpr ⟨he'_set, hx⟩))
      have hy_not : y ∉ e' := fun hy ↦ he'_notU (Finset.mem_union_right _
        (G.mem_incidenceFinset.mpr ⟨he'_set, hy⟩))
      have hne : s(x, y) ≠ e' := fun h ↦ hx_not (h ▸ Sym2.mem_mk_left x y)
      have hdisj : Disjoint (s(x, y)).toFinset e'.toFinset :=
        Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
          rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hz₁) with rfl | rfl
          · exact hx_not (Sym2.mem_toFinset.mp hz₂)
          · exact hy_not (Sym2.mem_toFinset.mp hz₂)
      refine Finset.mem_filter.mpr ⟨G.mem_edgeMatchings_iff.mpr (G.isEdgeMatching_iff_card.mpr
        ⟨?_, ?_, Finset.card_pair hne⟩), Finset.mem_insert_self _ _⟩
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact hadj
        · exact Finset.mem_singleton.mp ha' ▸ he'_set
      · intro a₁ ha₁ a₂ ha₂ ha_ne
        rcases Finset.mem_insert.mp ha₁ with rfl | ha₁ <;>
          rcases Finset.mem_insert.mp ha₂ with rfl | ha₂
        · exact (ha_ne rfl).elim
        · exact Finset.mem_singleton.mp ha₂ ▸ hdisj
        · exact Finset.mem_singleton.mp ha₁ ▸ hdisj.symm
        · exact (ha_ne ((Finset.mem_singleton.mp ha₁).trans
            (Finset.mem_singleton.mp ha₂).symm)).elim
    · intro e₁ he₁ e₂ _ heq
      obtain ⟨he₁_edge, he₁_notU⟩ := Finset.mem_sdiff.mp he₁
      have hx_not : x ∉ e₁ := fun hx ↦ he₁_notU (Finset.mem_union_left _
        (G.mem_incidenceFinset.mpr ⟨G.mem_edgeFinset.mp he₁_edge, hx⟩))
      have hne₁ : e₁ ≠ s(x, y) := fun h ↦ hx_not (h ▸ Sym2.mem_mk_left x y)
      have hmem : e₁ ∈ ({s(x, y), e₂} : Finset (Sym2 V)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e₁)
      exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hmem).resolve_left hne₁)
    · intro M hM
      obtain ⟨hM_match, hxy_mem⟩ := Finset.mem_filter.mp hM
      obtain ⟨hM_edges, hM_disj, hM_card⟩ :=
        G.isEdgeMatching_iff_card.mp (G.mem_edgeMatchings_iff.mp hM_match)
      have herase_card : #(M.erase s(x, y)) = 1 := by
        rw [Finset.card_erase_of_mem hxy_mem, hM_card]
      obtain ⟨e', he'_eq⟩ := Finset.card_eq_one.mp herase_card
      have he'_mem_erase : e' ∈ M.erase s(x, y) := he'_eq ▸ Finset.mem_singleton_self e'
      obtain ⟨hne, he'_M⟩ := Finset.mem_erase.mp he'_mem_erase
      have hd := hM_disj hxy_mem he'_M hne.symm
      refine ⟨e', Finset.mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr (hM_edges e' he'_M), fun hu ↦ ?_⟩, ?_⟩
      · rcases Finset.mem_union.mp hu with hx_inc | hy_inc
        · exact Finset.disjoint_left.mp hd (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y))
            (Sym2.mem_toFinset.mpr (G.mem_incidenceFinset.mp hx_inc).2)
        · exact Finset.disjoint_left.mp hd (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right x y))
            (Sym2.mem_toFinset.mpr (G.mem_incidenceFinset.mp hy_inc).2)
      · rw [← Finset.insert_erase hxy_mem, he'_eq]
  have hsub : U ⊆ G.edgeFinset :=
    Finset.union_subset (G.incidenceFinset_subset x) (G.incidenceFinset_subset y)
  have hsdiff : #D + #U = #G.edgeFinset := Finset.card_sdiff_add_card_eq_card hsub
  have hunion : #U + 1 = G.degree x + G.degree y := by
    have h := Finset.card_union_add_card_inter (G.incidenceFinset x) (G.incidenceFinset y)
    rw [incidenceFinset_inter_eq_singleton G hadj, Finset.card_singleton,
      G.card_incidenceFinset_eq_degree, G.card_incidenceFinset_eq_degree] at h
    exact h
  rw [hbij]
  omega

/-- Sum of vertex degrees covered by all `2`-edge matchings of `G`:
`∑_{M ∈ \mathcal{M}_2(G)} ∑_{z ∈ V(M)} d_G(z) = (|E(G)| + 1) A_2(G) - A_3(G) - 2 B(G)`. -/
theorem sum_edgeMatchings_two_biUnion_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ M ∈ G.edgeMatchings 2, ∑ z ∈ M.biUnion Sym2.toFinset, (G.degree z : ℝ)) =
      ((#G.edgeFinset : ℝ) + 1) * degPowerSum G 2 - degPowerSum G 3 - 2 * edgeDegProdSum G := by
  let w : Sym2 V → ℝ :=
    Sym2.lift ⟨fun x y : V ↦ (G.degree x : ℝ) + (G.degree y : ℝ), fun _ _ ↦ add_comm _ _⟩
  have hinner : ∀ M ∈ G.edgeMatchings 2,
      (∑ z ∈ M.biUnion Sym2.toFinset, (G.degree z : ℝ)) = ∑ e ∈ M, w e := by
    intro M hM
    obtain ⟨hM_edges, hM_disj, _⟩ :=
      G.isEdgeMatching_iff_card.mp (G.mem_edgeMatchings_iff.mp hM)
    rw [Finset.sum_biUnion fun e₁ h₁ e₂ h₂ hne ↦ hM_disj h₁ h₂ hne]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hadj := hM_edges e he
    induction e using Sym2.ind with | _ x y =>
      have htf : s(x, y).toFinset = {x, y} := by ext z; simp
      rw [htf, Finset.sum_pair hadj.ne]
      rfl
  have hswap : (∑ M ∈ G.edgeMatchings 2, ∑ e ∈ M, w e) =
      ∑ e ∈ G.edgeFinset,
        (#((G.edgeMatchings 2).filter (fun M ↦ e ∈ M)) : ℝ) * w e := by
    have hexpand : ∀ M ∈ G.edgeMatchings 2,
        (∑ e ∈ M, w e) = ∑ e ∈ G.edgeFinset, if e ∈ M then w e else 0 := by
      intro M hM
      obtain ⟨hM_edges, _, _⟩ :=
        G.isEdgeMatching_iff_card.mp (G.mem_edgeMatchings_iff.mp hM)
      rw [← Finset.sum_filter]
      congr 1; ext e
      simp only [Finset.mem_filter, G.mem_edgeFinset]
      exact ⟨fun h ↦ ⟨hM_edges e h, h⟩, And.right⟩
    rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hterm : ∀ e ∈ G.edgeFinset,
      (#((G.edgeMatchings 2).filter (fun M ↦ e ∈ M)) : ℝ) * w e =
        ((#G.edgeFinset : ℝ) + 1) * w e -
          Sym2.lift ⟨fun x y : V ↦ (G.degree x : ℝ) ^ 2 + (G.degree y : ℝ) ^ 2,
            fun _ _ ↦ add_comm _ _⟩ e -
          2 * Sym2.lift ⟨fun x y : V ↦ (G.degree x : ℝ) * (G.degree y : ℝ),
            fun _ _ ↦ mul_comm _ _⟩ e := by
    intro e he
    have hadj := G.mem_edgeFinset.mp he
    induction e using Sym2.ind with | _ x y =>
      have hcard_nat := card_filter_mem_edgeMatchings_two_add G hadj
      have hcard : (#((G.edgeMatchings 2).filter (fun M ↦ s(x, y) ∈ M)) : ℝ) =
          (#G.edgeFinset : ℝ) + 1 - (G.degree x : ℝ) - (G.degree y : ℝ) := by
        have hcast : (#((G.edgeMatchings 2).filter (fun M ↦ s(x, y) ∈ M)) : ℝ) +
            ((G.degree x : ℝ) + (G.degree y : ℝ)) = (#G.edgeFinset : ℝ) + 1 := by
          exact_mod_cast hcard_nat
        linarith
      rw [hcard]
      dsimp only [w, Sym2.lift_mk]
      ring
  rw [Finset.sum_congr rfl hinner, hswap, Finset.sum_congr rfl hterm,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  dsimp only [w]
  rw [sum_edgeFinset_degree_add G, sum_edgeFinset_degree_pow_add G 2,
    ← edgeDegProdSum_eq_sum_edgeFinset]

end Invariants

/-! ### 3. Elementary Symmetric Root Coefficients, Newton's Identities, and `p_2..p_5` -/

section PowerSumIdentities

private lemma multiset_esymm_cons (a : ℝ) (s : Multiset ℝ) (n : ℕ) :
    (a ::ₘ s).esymm (n + 1) = s.esymm (n + 1) + a * s.esymm n := by
  rw [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    ← Multiset.esymm, Multiset.map_map]
  congr 1
  have hcongr : (Multiset.powersetCard n s).map (Multiset.prod ∘ Multiset.cons a) =
      (Multiset.powersetCard n s).map (fun t ↦ a * t.prod) :=
    Multiset.map_congr rfl fun t _ ↦ Multiset.prod_cons a t
  rw [hcongr, Multiset.sum_map_mul_left, ← Multiset.esymm]

private lemma esymm_empty_succ (n : ℕ) : (0 : Multiset ℝ).esymm (n + 1) = 0 :=
  Multiset.esymm_of_card_lt (by simp)

private lemma multiset_esymm_one (s : Multiset ℝ) : s.esymm 1 = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [esymm_empty_succ]
  | cons a s ih => rw [multiset_esymm_cons, Multiset.esymm_zero, ih, Multiset.sum_cons]; ring

private lemma esymm_erase_two_one (a b : ℝ) (T : Multiset ℝ) :
    T.esymm 1 = (a ::ₘ b ::ₘ T).esymm 1 - a - b := by
  simp only [multiset_esymm_cons, Multiset.esymm_zero]
  ring

private lemma esymm_erase_two_two (a b : ℝ) (T : Multiset ℝ) :
    T.esymm 2 = (a ::ₘ b ::ₘ T).esymm 2 - (a ::ₘ b ::ₘ T).esymm 1 * (a + b) +
      a ^ 2 + b ^ 2 + a * b := by
  simp only [multiset_esymm_cons, Multiset.esymm_zero]
  ring

private lemma esymm_erase_two_three (a b : ℝ) (T : Multiset ℝ) :
    T.esymm 3 = (a ::ₘ b ::ₘ T).esymm 3 - (a ::ₘ b ::ₘ T).esymm 2 * (a + b) +
      (a ::ₘ b ::ₘ T).esymm 1 * (a ^ 2 + a * b + b ^ 2) -
      (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by
  simp only [multiset_esymm_cons, Multiset.esymm_zero]
  ring

/-- Multiset Newton identity of order `1`: `∑ x ∈ s, x^1 = e_1(s)`. -/
theorem multiset_sum_pow_one_eq_esymm (s : Multiset ℝ) :
    (s.map (· ^ 1)).sum = s.esymm 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [esymm_empty_succ]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, multiset_esymm_cons, Multiset.esymm_zero, ih]
    ring

/-- Multiset Newton identity of order `2`: `∑ x ∈ s, x^2 = e_1(s)^2 - 2 e_2(s)`. -/
theorem multiset_sum_pow_two_eq_esymm (s : Multiset ℝ) :
    (s.map (· ^ 2)).sum = s.esymm 1 ^ 2 - 2 * s.esymm 2 := by
  induction s using Multiset.induction_on with
  | empty => simp [esymm_empty_succ]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, multiset_esymm_cons, Multiset.esymm_zero, ih]
    ring

/-- Multiset Newton identity of order `3`:
`∑ x ∈ s, x^3 = e_1(s)^3 - 3 e_1(s) e_2(s) + 3 e_3(s)`. -/
theorem multiset_sum_pow_three_eq_esymm (s : Multiset ℝ) :
    (s.map (· ^ 3)).sum = s.esymm 1 ^ 3 - 3 * s.esymm 1 * s.esymm 2 + 3 * s.esymm 3 := by
  induction s using Multiset.induction_on with
  | empty => simp [esymm_empty_succ]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, multiset_esymm_cons, Multiset.esymm_zero, ih]
    ring

/-- Multiset Newton identity of order `4`:
`∑ x ∈ s, x^4 = e_1(s)^4 - 4 e_1(s)^2 e_2(s) + 2 e_2(s)^2 + 4 e_1(s) e_3(s) - 4 e_4(s)`. -/
theorem multiset_sum_pow_four_eq_esymm (s : Multiset ℝ) :
    (s.map (· ^ 4)).sum =
      s.esymm 1 ^ 4 - 4 * s.esymm 1 ^ 2 * s.esymm 2 + 2 * s.esymm 2 ^ 2 +
        4 * s.esymm 1 * s.esymm 3 - 4 * s.esymm 4 := by
  induction s using Multiset.induction_on with
  | empty => simp [esymm_empty_succ]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, multiset_esymm_cons, Multiset.esymm_zero, ih]
    ring

/-- Multiset Newton identity of order `5`:
`∑ x ∈ s, x^5 = e_1^5 - 5 e_1^3 e_2 + 5 e_1 e_2^2 + 5 e_1^2 e_3 - 5 e_2 e_3 - 5 e_1 e_4 + 5 e_5`. -/
theorem multiset_sum_pow_five_eq_esymm (s : Multiset ℝ) :
    (s.map (· ^ 5)).sum =
      s.esymm 1 ^ 5 - 5 * s.esymm 1 ^ 3 * s.esymm 2 + 5 * s.esymm 1 * s.esymm 2 ^ 2 +
        5 * s.esymm 1 ^ 2 * s.esymm 3 - 5 * s.esymm 2 * s.esymm 3 -
        5 * s.esymm 1 * s.esymm 4 + 5 * s.esymm 5 := by
  induction s using Multiset.induction_on with
  | empty => simp [esymm_empty_succ]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, multiset_esymm_cons, Multiset.esymm_zero, ih]
    ring

private lemma neg_one_pow_sub_two_mul {j k : ℕ} (hk : 2 * k ≤ j) :
    (-1 : ℝ) ^ (j - 2 * k) = (-1 : ℝ) ^ j := by
  have hj : j = (j - 2 * k) + 2 * k := by omega
  conv_rhs => rw [hj, pow_add, pow_mul]
  norm_num

/-- Uniform expansion of the `j`-th elementary symmetric polynomial of the roots of
`laplacianMatchingPoly G` over matchings of size `k ≤ j / 2`, valid for all `j : ℕ` and all
vertex-set cardinalities `Fintype.card V`. -/
theorem esymm_roots_laplacianMatchingPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j : ℕ) :
    (laplacianMatchingPoly G).roots.esymm j =
      ∑ k ∈ Finset.range (j / 2 + 1), (-1 : ℝ) ^ k *
        ∑ M ∈ G.edgeMatchings k,
          ((uncoveredFinset M).val.map fun v ↦ (G.degree v : ℝ)).esymm (j - 2 * k) := by
  set n := Fintype.card V
  by_cases hjn : j ≤ n
  · have hlhs : (laplacianMatchingPoly G).coeff (n - j) =
        (-1 : ℝ) ^ j * (laplacianMatchingPoly G).roots.esymm j := by
      have hv := Polynomial.coeff_eq_esymm_roots_of_splits (splits_laplacianMatchingPoly G)
        (k := n - j) (by rw [natDegree_laplacianMatchingPoly]; omega)
      rw [natDegree_laplacianMatchingPoly, (monic_laplacianMatchingPoly G).leadingCoeff,
        one_mul, show n - (n - j) = j by omega] at hv
      exact hv
    have hrhs_poly : (laplacianMatchingPoly G).coeff (n - j) =
        (-1 : ℝ) ^ j *
          ∑ k ∈ Finset.range (j / 2 + 1), (-1 : ℝ) ^ k *
            ∑ M ∈ G.edgeMatchings k,
              ((uncoveredFinset M).val.map fun v ↦ (G.degree v : ℝ)).esymm (j - 2 * k) := by
      rw [laplacianMatchingPoly_eq_sum_allMatchings, sum_allMatchings_eq_sum_range_edgeMatchings,
        Polynomial.finsetSum_coeff]
      have hterm : ∀ k ∈ Finset.range (n / 2 + 1),
          (∑ M ∈ G.edgeMatchings k,
            Polynomial.C ((-1 : ℝ) ^ #M) *
              ∏ v ∈ uncoveredFinset M,
                (Polynomial.X - Polynomial.C (G.degree v : ℝ))).coeff (n - j) =
            if k < j / 2 + 1 then
              (-1 : ℝ) ^ j * ((-1 : ℝ) ^ k *
                ∑ M ∈ G.edgeMatchings k,
                  ((uncoveredFinset M).val.map fun v ↦ (G.degree v : ℝ)).esymm (j - 2 * k))
            else 0 := by
        intro k _
        rw [Polynomial.finsetSum_coeff]
        split_ifs with hkj
        · have hk2 : 2 * k ≤ j := by omega
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun M hM ↦ ?_
          obtain ⟨hMset, hMcard⟩ :=
            (G.isEdgeMatching_iff_isMatchingSet k M).mp (G.mem_edgeMatchings_iff.mp hM)
          have hunc := card_uncoveredFinset_eq (mem_allMatchings_iff.mpr hMset)
          rw [hMcard] at hunc ⊢
          rw [Polynomial.coeff_C_mul]
          let sM := (uncoveredFinset M).val.map fun v ↦ (G.degree v : ℝ)
          have hprod_eq : (∏ v ∈ uncoveredFinset M,
              (Polynomial.X - Polynomial.C (G.degree v : ℝ))) =
              (sM.map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
            rw [Finset.prod_eq_multiset_prod]; dsimp only [sM]; rw [Multiset.map_map]; rfl
          have hcard_sM : sM.card = n - 2 * k := by
            dsimp only [sM]; rw [Multiset.card_map, Finset.card_val, hunc]
          rw [hprod_eq, Multiset.prod_X_sub_C_coeff sM (by rw [hcard_sM]; omega), hcard_sM,
            show n - 2 * k - (n - j) = j - 2 * k by omega, neg_one_pow_sub_two_mul hk2]
          ring
        · refine Finset.sum_eq_zero fun M hM ↦ ?_
          obtain ⟨hMset, hMcard⟩ :=
            (G.isEdgeMatching_iff_isMatchingSet k M).mp (G.mem_edgeMatchings_iff.mp hM)
          have hunc := card_uncoveredFinset_eq (mem_allMatchings_iff.mpr hMset)
          have h2kn := two_mul_card_le_of_mem_allMatchings (mem_allMatchings_iff.mpr hMset)
          rw [hMcard] at hunc h2kn
          have hdeg : (∏ v ∈ uncoveredFinset M,
              (Polynomial.X - Polynomial.C (G.degree v : ℝ))).natDegree < n - j := by
            rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, hunc]; omega
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : (Finset.range (n / 2 + 1)).filter (fun k ↦ k < j / 2 + 1) =
          Finset.range (j / 2 + 1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, ← Finset.mul_sum]
    have heq := hlhs.symm.trans hrhs_poly
    have hmul := congrArg ((-1 : ℝ) ^ j * ·) heq
    have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
    simpa only [← mul_assoc, hsq, one_mul] using hmul
  · push Not at hjn
    rw [Multiset.esymm_of_card_lt (by rw [card_roots_laplacianMatchingPoly]; exact hjn)]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    suffices h0 : (∑ M ∈ G.edgeMatchings k,
        ((uncoveredFinset M).val.map fun v ↦ (G.degree v : ℝ)).esymm (j - 2 * k)) = 0 by
      rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun M hM ↦ ?_
    obtain ⟨hMset, hMcard⟩ :=
      (G.isEdgeMatching_iff_isMatchingSet k M).mp (G.mem_edgeMatchings_iff.mp hM)
    have hunc := card_uncoveredFinset_eq (mem_allMatchings_iff.mpr hMset)
    have h2kn := two_mul_card_le_of_mem_allMatchings (mem_allMatchings_iff.mpr hMset)
    rw [hMcard] at hunc h2kn
    exact Multiset.esymm_of_card_lt (by simp [hunc]; omega)

private lemma edgeMatchings_zero_eq_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : G.edgeMatchings 0 = {∅} := by
  ext M; simp

private lemma sum_edgeMatchings_one_eq_sum_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : Finset (Sym2 V) → ℝ) :
    ∑ M ∈ G.edgeMatchings 1, f M = ∑ e ∈ G.edgeFinset, f {e} := by
  refine (Finset.sum_bij (fun e _ ↦ ({e} : Finset (Sym2 V)))
    (fun e he ↦ G.mem_edgeMatchings_iff.mpr
      (SimpleGraph.isEdgeMatching_one_singleton_iff.mpr (G.mem_edgeFinset.mp he)))
    (fun _ _ _ _ h ↦ Finset.singleton_injective h)
    (fun M hM ↦ ?_) (fun _ _ ↦ rfl)).symm
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (G.mem_edgeMatchings_iff.mp hM).2
  exact ⟨e, G.mem_edgeFinset.mpr
    ((G.mem_edgeMatchings_iff.mp hM).1.1 (Finset.mem_singleton_self e)), rfl⟩

private lemma univ_val_map_eq_cons_cons_uncovered_singleton {V : Type*} [Fintype V]
    {x y : V} (hxy : x ≠ y) (f : V → ℝ) :
    Finset.univ.val.map f =
      f x ::ₘ f y ::ₘ ((uncoveredFinset ({s(x, y)} : Finset (Sym2 V))).val.map f) := by
  classical
  let U := uncoveredFinset ({s(x, y)} : Finset (Sym2 V))
  have hxU : x ∉ U := by simp [U]
  have hyU : y ∉ U := by simp [U]
  have hx_ins : x ∉ insert y U := by simp [hxy, hxU]
  have huniv : (Finset.univ : Finset V) = insert x (insert y U) := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_insert, U, mem_uncoveredFinset_iff,
      Finset.mem_singleton, forall_eq, Sym2.mem_iff, not_or, true_iff]
    tauto
  rw [huniv, Finset.insert_val_of_notMem hx_ins, Finset.insert_val_of_notMem hyU,
    Multiset.map_cons, Multiset.map_cons]

/-- First elementary symmetric root coefficient: `b_1 = E_1`. -/
theorem esymm_roots_laplacianMatchingPoly_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (laplacianMatchingPoly G).roots.esymm 1 =
      (Finset.univ.val.map fun v : V ↦ (G.degree v : ℝ)).esymm 1 := by
  classical
  rw [esymm_roots_laplacianMatchingPoly G 1]
  simp [edgeMatchings_zero_eq_singleton]

/-- Second elementary symmetric root coefficient: `b_2 = E_2 - |E(G)|`. -/
theorem esymm_roots_laplacianMatchingPoly_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (laplacianMatchingPoly G).roots.esymm 2 =
      (Finset.univ.val.map fun v : V ↦ (G.degree v : ℝ)).esymm 2 - (#G.edgeFinset : ℝ) := by
  classical
  rw [esymm_roots_laplacianMatchingPoly G 2]
  simp only [show 2 / 2 + 1 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, one_mul, pow_one, Nat.sub_self, Multiset.esymm_zero,
    edgeMatchings_zero_eq_singleton, Finset.sum_singleton, uncoveredFinset_empty,
    Finset.sum_const, ← G.edgeMatchingCount_eq_card_edgeMatchings, G.edgeMatchingCount_one,
    nsmul_eq_mul, mul_one]
  ring

/-- Third elementary symmetric root coefficient: `b_3 = E_3 - |E(G)| E_1 + A_2(G)`. -/
theorem esymm_roots_laplacianMatchingPoly_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (laplacianMatchingPoly G).roots.esymm 3 =
      (Finset.univ.val.map fun v : V ↦ (G.degree v : ℝ)).esymm 3 -
        (#G.edgeFinset : ℝ) * (Finset.univ.val.map fun v : V ↦ (G.degree v : ℝ)).esymm 1 +
        degPowerSum G 2 := by
  classical
  let d : V → ℝ := fun v ↦ (G.degree v : ℝ)
  let D : Multiset ℝ := Finset.univ.val.map d
  rw [esymm_roots_laplacianMatchingPoly G 3]
  simp only [show 3 / 2 + 1 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, one_mul, pow_one, show 3 - 2 * 1 = 1 by decide,
    edgeMatchings_zero_eq_singleton, Finset.sum_singleton, uncoveredFinset_empty]
  rw [sum_edgeMatchings_one_eq_sum_edgeFinset]
  have h1 : ∀ e ∈ G.edgeFinset,
      ((uncoveredFinset ({e} : Finset (Sym2 V))).val.map d).esymm 1 =
        D.esymm 1 - Sym2.lift ⟨fun x y : V ↦ d x + d y, fun _ _ ↦ add_comm _ _⟩ e := by
    intro e he
    have hadj := G.mem_edgeFinset.mp he
    induction e using Sym2.ind with | _ x y =>
      have hD := univ_val_map_eq_cons_cons_uncovered_singleton hadj.ne d
      have her := esymm_erase_two_one (d x) (d y)
        ((uncoveredFinset ({s(x, y)} : Finset (Sym2 V))).val.map d)
      rw [← hD] at her
      change _ = D.esymm 1 - (d x + d y)
      linarith
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  dsimp only [d]
  rw [sum_edgeFinset_degree_add G]
  change D.esymm 3 + -1 * ((#G.edgeFinset : ℝ) * D.esymm 1 - degPowerSum G 2) =
    D.esymm 3 - (#G.edgeFinset : ℝ) * D.esymm 1 + degPowerSum G 2
  ring

/-- Fourth elementary symmetric root coefficient:
`b_4 = E_4 - |E(G)| E_2 + E_1 A_2(G) - A_3(G) - B(G) + \phi_2(G)`. -/
theorem esymm_roots_laplacianMatchingPoly_four {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (laplacianMatchingPoly G).roots.esymm 4 =
      (Finset.univ.val.map fun v : V ↦ (G.degree v : ℝ)).esymm 4 -
        (#G.edgeFinset : ℝ) * (Finset.univ.val.map fun v : V ↦ (G.degree v : ℝ)).esymm 2 +
        (Finset.univ.val.map fun v : V ↦ (G.degree v : ℝ)).esymm 1 * degPowerSum G 2 -
        degPowerSum G 3 - edgeDegProdSum G + (G.edgeMatchingCount 2 : ℝ) := by
  classical
  let d : V → ℝ := fun v ↦ (G.degree v : ℝ)
  let D : Multiset ℝ := Finset.univ.val.map d
  rw [esymm_roots_laplacianMatchingPoly G 4]
  simp only [show 4 / 2 + 1 = 3 by decide, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, one_mul, pow_one, show (-1 : ℝ) ^ 2 = 1 by norm_num,
    show 4 - 2 * 1 = 2 by decide, Nat.sub_self, Multiset.esymm_zero,
    edgeMatchings_zero_eq_singleton, Finset.sum_singleton, uncoveredFinset_empty,
    Finset.sum_const, ← G.edgeMatchingCount_eq_card_edgeMatchings, nsmul_eq_mul, mul_one]
  rw [sum_edgeMatchings_one_eq_sum_edgeFinset]
  have h1 : ∀ e ∈ G.edgeFinset,
      ((uncoveredFinset ({e} : Finset (Sym2 V))).val.map d).esymm 2 =
        D.esymm 2 -
          D.esymm 1 * Sym2.lift ⟨fun x y : V ↦ d x + d y, fun _ _ ↦ add_comm _ _⟩ e +
          Sym2.lift ⟨fun x y : V ↦ d x ^ 2 + d y ^ 2, fun _ _ ↦ add_comm _ _⟩ e +
          Sym2.lift ⟨fun x y : V ↦ d x * d y, fun _ _ ↦ mul_comm _ _⟩ e := by
    intro e he
    have hadj := G.mem_edgeFinset.mp he
    induction e using Sym2.ind with | _ x y =>
      have hD := univ_val_map_eq_cons_cons_uncovered_singleton hadj.ne d
      have her := esymm_erase_two_two (d x) (d y)
        ((uncoveredFinset ({s(x, y)} : Finset (Sym2 V))).val.map d)
      rw [← hD] at her
      simp only [Sym2.lift_mk]
      change _ = D.esymm 2 - D.esymm 1 * (d x + d y) + (d x ^ 2 + d y ^ 2) + d x * d y
      linarith
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  dsimp only [d]
  rw [sum_edgeFinset_degree_add G, sum_edgeFinset_degree_pow_add G 2,
    ← edgeDegProdSum_eq_sum_edgeFinset]
  change D.esymm 4 + -1 * ((#G.edgeFinset : ℝ) * D.esymm 2 - D.esymm 1 * degPowerSum G 2 +
      degPowerSum G 3 + edgeDegProdSum G) + (G.edgeMatchingCount 2 : ℝ) =
    D.esymm 4 - (#G.edgeFinset : ℝ) * D.esymm 2 + D.esymm 1 * degPowerSum G 2 -
      degPowerSum G 3 - edgeDegProdSum G + (G.edgeMatchingCount 2 : ℝ)
  ring

/-- Fifth elementary symmetric root coefficient `b_5` in terms of `E_1..E_5`, `A_2..A_4`, `B`, `C`,
`|E(G)|`, and `\phi_2(G)`. -/
theorem esymm_roots_laplacianMatchingPoly_five {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (laplacianMatchingPoly G).roots.esymm 5 =
      (Finset.univ.val.map fun v : V ↦ (G.degree v : ℝ)).esymm 5 -
        (#G.edgeFinset : ℝ) * (Finset.univ.val.map fun v : V ↦ (G.degree v : ℝ)).esymm 3 +
        (Finset.univ.val.map fun v : V ↦ (G.degree v : ℝ)).esymm 2 * degPowerSum G 2 -
        (Finset.univ.val.map fun v : V ↦ (G.degree v : ℝ)).esymm 1 *
          (degPowerSum G 3 + edgeDegProdSum G) +
        degPowerSum G 4 + edgeDegCubicSum G +
        (Finset.univ.val.map fun v : V ↦ (G.degree v : ℝ)).esymm 1 * (G.edgeMatchingCount 2 : ℝ) -
        ((#G.edgeFinset : ℝ) + 1) * degPowerSum G 2 + degPowerSum G 3 +
        2 * edgeDegProdSum G := by
  classical
  let d : V → ℝ := fun v ↦ (G.degree v : ℝ)
  let D : Multiset ℝ := Finset.univ.val.map d
  rw [esymm_roots_laplacianMatchingPoly G 5]
  simp only [show 5 / 2 + 1 = 3 by decide, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, one_mul, pow_one, show (-1 : ℝ) ^ 2 = 1 by norm_num,
    show 5 - 2 * 1 = 3 by decide, show 5 - 2 * 2 = 1 by decide,
    edgeMatchings_zero_eq_singleton, Finset.sum_singleton, uncoveredFinset_empty]
  rw [sum_edgeMatchings_one_eq_sum_edgeFinset]
  have h1 : ∀ e ∈ G.edgeFinset,
      ((uncoveredFinset ({e} : Finset (Sym2 V))).val.map d).esymm 3 =
        D.esymm 3 -
          D.esymm 2 * Sym2.lift ⟨fun x y : V ↦ d x + d y, fun _ _ ↦ add_comm _ _⟩ e +
          D.esymm 1 * (Sym2.lift ⟨fun x y : V ↦ d x ^ 2 + d y ^ 2, fun _ _ ↦ add_comm _ _⟩ e +
            Sym2.lift ⟨fun x y : V ↦ d x * d y, fun _ _ ↦ mul_comm _ _⟩ e) -
          (Sym2.lift ⟨fun x y : V ↦ d x ^ 3 + d y ^ 3, fun _ _ ↦ add_comm _ _⟩ e +
            Sym2.lift ⟨fun x y : V ↦ d x ^ 2 * d y + d x * d y ^ 2, fun _ _ ↦ by ring⟩ e) := by
    intro e he
    have hadj := G.mem_edgeFinset.mp he
    induction e using Sym2.ind with | _ x y =>
      have hD := univ_val_map_eq_cons_cons_uncovered_singleton hadj.ne d
      have her := esymm_erase_two_three (d x) (d y)
        ((uncoveredFinset ({s(x, y)} : Finset (Sym2 V))).val.map d)
      rw [← hD] at her
      simp only [Sym2.lift_mk]
      change _ = D.esymm 3 - D.esymm 2 * (d x + d y) +
        D.esymm 1 * ((d x ^ 2 + d y ^ 2) + d x * d y) -
        ((d x ^ 3 + d y ^ 3) + (d x ^ 2 * d y + d x * d y ^ 2))
      linarith
  have h2 : ∀ M ∈ G.edgeMatchings 2,
      ((uncoveredFinset M).val.map d).esymm 1 =
        D.esymm 1 - ∑ z ∈ M.biUnion Sym2.toFinset, d z := by
    intro M _
    rw [multiset_esymm_one]
    change ∑ z ∈ uncoveredFinset M, d z = D.esymm 1 - ∑ z ∈ M.biUnion Sym2.toFinset, d z
    have hD1 : D.esymm 1 = ∑ z : V, d z := multiset_esymm_one D
    have hsdiff : uncoveredFinset M = Finset.univ \ M.biUnion Sym2.toFinset := by
      ext z
      simp only [mem_uncoveredFinset_iff, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Sym2.mem_toFinset, not_exists, not_and]
    have hpart := Finset.sum_sdiff (s₁ := M.biUnion Sym2.toFinset) (s₂ := Finset.univ)
      (f := d) (Finset.subset_univ _)
    rw [hD1, hsdiff]
    linarith
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
  dsimp only [d]
  rw [sum_edgeFinset_degree_add G, sum_edgeFinset_degree_pow_add G 2,
    sum_edgeFinset_degree_pow_add G 3, ← edgeDegProdSum_eq_sum_edgeFinset,
    ← edgeDegCubicSum_eq_sum_edgeFinset,
    Finset.sum_sub_distrib, Finset.sum_const, ← G.edgeMatchingCount_eq_card_edgeMatchings,
    nsmul_eq_mul, sum_edgeMatchings_two_biUnion_degree]
  change D.esymm 5 +
      -1 * ((#G.edgeFinset : ℝ) * D.esymm 3 - D.esymm 2 * degPowerSum G 2 +
        D.esymm 1 * (degPowerSum G 3 + edgeDegProdSum G) -
        (degPowerSum G 4 + edgeDegCubicSum G)) +
      ((G.edgeMatchingCount 2 : ℝ) * D.esymm 1 -
        (((#G.edgeFinset : ℝ) + 1) * degPowerSum G 2 - degPowerSum G 3 - 2 * edgeDegProdSum G)) =
    D.esymm 5 - (#G.edgeFinset : ℝ) * D.esymm 3 + D.esymm 2 * degPowerSum G 2 -
      D.esymm 1 * (degPowerSum G 3 + edgeDegProdSum G) + degPowerSum G 4 + edgeDegCubicSum G +
      D.esymm 1 * (G.edgeMatchingCount 2 : ℝ) -
      ((#G.edgeFinset : ℝ) + 1) * degPowerSum G 2 + degPowerSum G 3 + 2 * edgeDegProdSum G
  ring

private lemma degPowerSum_eq_multiset_sum_pow {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) :
    degPowerSum G r = ((Finset.univ.val.map fun v : V ↦ (G.degree v : ℝ)).map (· ^ r)).sum := by
  rw [degPowerSum_eq_sum_degree, Multiset.map_map]; rfl

/-- Second power-sum identity for Laplacian matching roots:
`p_2(G) = A_2(G) + 2 |E(G)|`. -/
theorem laplacianMatchingPowerSum_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    laplacianMatchingPowerSum G 2 = degPowerSum G 2 + 2 * (#G.edgeFinset : ℝ) := by
  rw [laplacianMatchingPowerSum_eq_sum_roots, multiset_sum_pow_two_eq_esymm,
    esymm_roots_laplacianMatchingPoly_one, esymm_roots_laplacianMatchingPoly_two,
    degPowerSum_eq_multiset_sum_pow G 2, multiset_sum_pow_two_eq_esymm]
  ring

/-- Third power-sum identity for Laplacian matching roots:
`p_3(G) = A_3(G) + 3 A_2(G)`. -/
theorem laplacianMatchingPowerSum_three {V : Type*} [Fintype V] (G : SimpleGraph V) :
    laplacianMatchingPowerSum G 3 = degPowerSum G 3 + 3 * degPowerSum G 2 := by
  classical
  rw [laplacianMatchingPowerSum_eq_sum_roots, multiset_sum_pow_three_eq_esymm,
    esymm_roots_laplacianMatchingPoly_one, esymm_roots_laplacianMatchingPoly_two,
    esymm_roots_laplacianMatchingPoly_three,
    degPowerSum_eq_multiset_sum_pow G 3, multiset_sum_pow_three_eq_esymm]
  ring

/-- Fourth power-sum identity for Laplacian matching roots:
`p_4(G) = A_4(G) + 4 A_3(G) + 2 A_2(G) + 4 B(G) - 2 |E(G)|`. -/
theorem laplacianMatchingPowerSum_four {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    laplacianMatchingPowerSum G 4 =
      degPowerSum G 4 + 4 * degPowerSum G 3 + 2 * degPowerSum G 2 +
        4 * edgeDegProdSum G - 2 * (#G.edgeFinset : ℝ) := by
  have hphi2 := two_mul_edgeMatchingCount_two_eq G
  have hp4 : laplacianMatchingPowerSum G 4 =
      degPowerSum G 4 + 4 * degPowerSum G 3 + 4 * edgeDegProdSum G +
        2 * (#G.edgeFinset : ℝ) ^ 2 - 4 * (G.edgeMatchingCount 2 : ℝ) := by
    rw [laplacianMatchingPowerSum_eq_sum_roots, multiset_sum_pow_four_eq_esymm,
      esymm_roots_laplacianMatchingPoly_one, esymm_roots_laplacianMatchingPoly_two,
      esymm_roots_laplacianMatchingPoly_three, esymm_roots_laplacianMatchingPoly_four,
      degPowerSum_eq_multiset_sum_pow G 4, multiset_sum_pow_four_eq_esymm]
    ring
  linarith

/-- Fifth power-sum identity for Laplacian matching roots:
`p_5(G) = A_5(G) + 5 A_4(G) + 5 A_3(G) - 5 A_2(G) + 5 C(G) + 10 B(G)`. -/
theorem laplacianMatchingPowerSum_five {V : Type*} [Fintype V] (G : SimpleGraph V) :
    laplacianMatchingPowerSum G 5 =
      degPowerSum G 5 + 5 * degPowerSum G 4 + 5 * degPowerSum G 3 -
        5 * degPowerSum G 2 + 5 * edgeDegCubicSum G + 10 * edgeDegProdSum G := by
  classical
  rw [laplacianMatchingPowerSum_eq_sum_roots, multiset_sum_pow_five_eq_esymm,
    esymm_roots_laplacianMatchingPoly_one, esymm_roots_laplacianMatchingPoly_two,
    esymm_roots_laplacianMatchingPoly_three, esymm_roots_laplacianMatchingPoly_four,
    esymm_roots_laplacianMatchingPoly_five,
    degPowerSum_eq_multiset_sum_pow G 5, multiset_sum_pow_five_eq_esymm]
  ring

/-- Combined fourth and fifth power-sum identities for the Laplacian matching roots of any finite
simple graph `G`. -/
theorem laplacianMatchingPowerSum_four_and_five {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    laplacianMatchingPowerSum G 4 =
      degPowerSum G 4 + 4 * degPowerSum G 3 + 2 * degPowerSum G 2 +
        4 * edgeDegProdSum G - 2 * (#G.edgeFinset : ℝ) ∧
    laplacianMatchingPowerSum G 5 =
      degPowerSum G 5 + 5 * degPowerSum G 4 + 5 * degPowerSum G 3 -
        5 * degPowerSum G 2 + 5 * edgeDegCubicSum G + 10 * edgeDegProdSum G :=
  ⟨laplacianMatchingPowerSum_four G, laplacianMatchingPowerSum_five G⟩

end PowerSumIdentities

/-! ### 4. LMRIV Predicates, `\Delta A_r`, and Changed-Root Sum & Product Formulas -/

section LMRIV

/-- One-place Laplacian matching root integral variation (LMRIV) upon adding `u v` to `G`:
there exists an index `i` such that the Laplacian matching root multiset of
`G ⊔ SimpleGraph.edge u v` is obtained from that of `G` by increasing `\lambda_i(G)` by `2` while
leaving all remaining roots unchanged. -/
def IsOnePlaceLMRIV {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) : Prop :=
  let _ := Classical.decEq (Fin (Fintype.card V))
  ∃ i : Fin (Fintype.card V),
    (laplacianMatchingPoly (G ⊔ SimpleGraph.edge u v)).roots =
      (laplacianMatchingRoot G i + 2) ::ₘ
        ((Finset.univ.erase i).val.map (laplacianMatchingRoot G))

theorem isOnePlaceLMRIV_def {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    IsOnePlaceLMRIV G u v =
      (let _ := Classical.decEq (Fin (Fintype.card V))
      ∃ i : Fin (Fintype.card V),
        (laplacianMatchingPoly (G ⊔ SimpleGraph.edge u v)).roots =
          (laplacianMatchingRoot G i + 2) ::ₘ
            ((Finset.univ.erase i).val.map (laplacianMatchingRoot G))) := by rfl

private lemma fin_erase_eq_of_decidableEq {n : ℕ} (inst₁ inst₂ : DecidableEq (Fin n))
    (s : Finset (Fin n)) (i : Fin n) :
    @Finset.erase (Fin n) inst₁ s i = @Finset.erase (Fin n) inst₂ s i := by
  congr 1; exact Subsingleton.elim inst₁ inst₂

private lemma univ_val_eq_cons_erase {n : ℕ} (i : Fin n) :
    (Finset.univ : Finset (Fin n)).val = i ::ₘ (Finset.univ.erase i).val := by
  rw [Finset.erase_val, Multiset.cons_erase (Finset.mem_univ i)]

/-- Multiset characterization of `IsOnePlaceLMRIV G u v`: the root multiset of `G` decomposes as
`\alpha ::ₘ R` and that of `G ⊔ SimpleGraph.edge u v` as `(\alpha + 2) ::ₘ R`. -/
theorem isOnePlaceLMRIV_iff_exists_multiset {V : Type*} [Fintype V] (G : SimpleGraph V)
    (u v : V) :
    IsOnePlaceLMRIV G u v ↔
      ∃ α : ℝ, ∃ R : Multiset ℝ,
        (laplacianMatchingPoly G).roots = α ::ₘ R ∧
          (laplacianMatchingPoly (G ⊔ SimpleGraph.edge u v)).roots = (α + 2) ::ₘ R := by
  rw [isOnePlaceLMRIV_def]
  simp_rw [fin_erase_eq_of_decidableEq (Classical.decEq _) inferInstance]
  constructor
  · rintro ⟨i, hG'⟩
    refine ⟨laplacianMatchingRoot G i, (Finset.univ.erase i).val.map (laplacianMatchingRoot G),
      ?_, hG'⟩
    rw [← multiset_map_laplacianMatchingRoot_eq_roots G, univ_val_eq_cons_erase i,
      Multiset.map_cons]
  · rintro ⟨α, R, hG, hG'⟩
    have hmem : α ∈ Finset.univ.val.map (laplacianMatchingRoot G) := by
      rw [multiset_map_laplacianMatchingRoot_eq_roots G, hG]
      exact Multiset.mem_cons_self α R
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hmem
    have hcons : laplacianMatchingRoot G i ::ₘ
        ((Finset.univ.erase i).val.map (laplacianMatchingRoot G)) =
        laplacianMatchingRoot G i ::ₘ R := by
      rw [← Multiset.map_cons, ← univ_val_eq_cons_erase i,
        multiset_map_laplacianMatchingRoot_eq_roots G, hG]
    rw [← (Multiset.cons_inj_right _).mp hcons] at hG'
    exact ⟨i, hG'⟩

/-- Two-place Laplacian matching root integral variation (LMRIV) upon adding `u v` to `G`:
there exist distinct indices `i ≠ k` such that the Laplacian matching root multiset of
`G ⊔ SimpleGraph.edge u v` is obtained from that of `G` by increasing `\lambda_i(G)` and
`\lambda_k(G)` each by `1` while leaving all remaining roots unchanged. -/
def IsTwoPlaceLMRIV {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) : Prop :=
  let _ := Classical.decEq (Fin (Fintype.card V))
  ∃ i k : Fin (Fintype.card V), i ≠ k ∧
    (laplacianMatchingPoly (G ⊔ SimpleGraph.edge u v)).roots =
      (laplacianMatchingRoot G i + 1) ::ₘ (laplacianMatchingRoot G k + 1) ::ₘ
        (((Finset.univ.erase i).erase k).val.map (laplacianMatchingRoot G))

theorem isTwoPlaceLMRIV_def {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    IsTwoPlaceLMRIV G u v =
      (let _ := Classical.decEq (Fin (Fintype.card V))
      ∃ i k : Fin (Fintype.card V), i ≠ k ∧
        (laplacianMatchingPoly (G ⊔ SimpleGraph.edge u v)).roots =
          (laplacianMatchingRoot G i + 1) ::ₘ (laplacianMatchingRoot G k + 1) ::ₘ
            (((Finset.univ.erase i).erase k).val.map (laplacianMatchingRoot G))) := by rfl

private lemma univ_val_eq_cons_cons_erase_erase {n : ℕ} {i k : Fin n} (hik : i ≠ k) :
    (Finset.univ : Finset (Fin n)).val = i ::ₘ k ::ₘ ((Finset.univ.erase i).erase k).val := by
  have hk_mem : k ∈ (Finset.univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
  rw [Finset.erase_val, Multiset.cons_erase hk_mem, univ_val_eq_cons_erase i]

private lemma ne_of_mem_erase_erase_val {n : ℕ} {i k j : Fin n}
    (hj : j ∈ ((Finset.univ.erase i).erase k).val) : j ≠ i ∧ j ≠ k := by
  obtain ⟨hjk, hji⟩ := Finset.mem_erase.mp (Finset.mem_def.mpr hj)
  exact ⟨(Finset.mem_erase.mp hji).1, hjk⟩

/-- Multiset characterization of `IsTwoPlaceLMRIV G u v`: the root multiset of `G` decomposes as
`\alpha ::ₘ \beta ::ₘ R` and that of `G ⊔ SimpleGraph.edge u v` as
`(\alpha + 1) ::ₘ (\beta + 1) ::ₘ R`. -/
theorem isTwoPlaceLMRIV_iff_exists_multiset {V : Type*} [Fintype V] (G : SimpleGraph V)
    (u v : V) :
    IsTwoPlaceLMRIV G u v ↔
      ∃ α β : ℝ, ∃ R : Multiset ℝ,
        (laplacianMatchingPoly G).roots = α ::ₘ β ::ₘ R ∧
          (laplacianMatchingPoly (G ⊔ SimpleGraph.edge u v)).roots =
            (α + 1) ::ₘ (β + 1) ::ₘ R := by
  rw [isTwoPlaceLMRIV_def]
  simp_rw [fin_erase_eq_of_decidableEq (Classical.decEq _) inferInstance]
  constructor
  · rintro ⟨i, k, hik, hG'⟩
    refine ⟨laplacianMatchingRoot G i, laplacianMatchingRoot G k,
      ((Finset.univ.erase i).erase k).val.map (laplacianMatchingRoot G), ?_, hG'⟩
    rw [← multiset_map_laplacianMatchingRoot_eq_roots G, univ_val_eq_cons_cons_erase_erase hik,
      Multiset.map_cons, Multiset.map_cons]
  · rintro ⟨α, β, R, hG, hG'⟩
    have hmem₁ : α ∈ Finset.univ.val.map (laplacianMatchingRoot G) := by
      rw [multiset_map_laplacianMatchingRoot_eq_roots G, hG]; exact Multiset.mem_cons_self α _
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hmem₁
    have herase₁ : (Finset.univ.erase i).val.map (laplacianMatchingRoot G) = β ::ₘ R := by
      apply (Multiset.cons_inj_right (laplacianMatchingRoot G i)).mp
      rw [← Multiset.map_cons, ← univ_val_eq_cons_erase i,
        multiset_map_laplacianMatchingRoot_eq_roots G, hG]
    have hmem₂ : β ∈ (Finset.univ.erase i).val.map (laplacianMatchingRoot G) := by
      rw [herase₁]; exact Multiset.mem_cons_self β R
    obtain ⟨k, hk_mem, rfl⟩ := Multiset.mem_map.mp hmem₂
    have hk_fin : k ∈ Finset.univ.erase i := Finset.mem_def.mpr hk_mem
    have hik : i ≠ k := (Finset.mem_erase.mp hk_fin).1.symm
    have herase₂ : ((Finset.univ.erase i).erase k).val.map (laplacianMatchingRoot G) = R := by
      apply (Multiset.cons_inj_right (laplacianMatchingRoot G k)).mp
      rw [← Multiset.map_cons, Finset.erase_val, Multiset.cons_erase hk_fin, herase₁]
    rw [← herase₂] at hG'
    exact ⟨i, k, hik, hG'⟩

/-- Zero-one shift-pattern characterization of `IsTwoPlaceLMRIV G u v`: there exists a shift vector
`t : Fin (Fintype.card V) → ℕ` with `t_j ≤ 1` and `∑_j t_j = 2` such that the root multiset of
`G ⊔ SimpleGraph.edge u v` equals `{\lambda_j(G) + t_j}`. -/
theorem isTwoPlaceLMRIV_iff_exists_pattern {V : Type*} [Fintype V] (G : SimpleGraph V)
    (u v : V) :
    IsTwoPlaceLMRIV G u v ↔
      ∃ t : Fin (Fintype.card V) → ℕ,
        (∀ j, t j ≤ 1) ∧ ∑ j, t j = 2 ∧
          (laplacianMatchingPoly (G ⊔ SimpleGraph.edge u v)).roots =
            Finset.univ.val.map fun j ↦ laplacianMatchingRoot G j + (t j : ℝ) := by
  rw [isTwoPlaceLMRIV_def]
  simp_rw [fin_erase_eq_of_decidableEq (Classical.decEq _) inferInstance]
  constructor
  · rintro ⟨i, k, hik, hG'⟩
    let t : Fin (Fintype.card V) → ℕ := fun j ↦ if j = i ∨ j = k then 1 else 0
    refine ⟨t, fun j ↦ by dsimp [t]; split_ifs <;> omega, ?_, ?_⟩
    · rw [Finset.sum_eq_multiset_sum, univ_val_eq_cons_cons_erase_erase hik,
        Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
      have hrest : ((((Finset.univ.erase i).erase k).val).map t).sum = 0 :=
        Multiset.sum_eq_zero fun x hx ↦ by
          obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hx
          obtain ⟨hji, hjk⟩ := ne_of_mem_erase_erase_val hj
          simp [t, hji, hjk]
      rw [hrest]; simp [t]
    · rw [hG', univ_val_eq_cons_cons_erase_erase hik, Multiset.map_cons, Multiset.map_cons]
      have hti : (t i : ℝ) = 1 := by simp [t]
      have htk : (t k : ℝ) = 1 := by simp [t]
      rw [hti, htk]
      congr 2
      refine Multiset.map_congr rfl fun j hj ↦ ?_
      obtain ⟨hji, hjk⟩ := ne_of_mem_erase_erase_val hj
      simp [t, hji, hjk]
  · rintro ⟨t, ht_le, ht_sum, hG'⟩
    let S := Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ t j = 1)
    have ht_ite : ∀ j, t j = if j ∈ S then 1 else 0 := fun j ↦ by
      have hj := ht_le j
      by_cases h1 : t j = 1
      · simp [S, h1]
      · have h0 : t j = 0 := by omega
        simp [S, h0]
    have hcardS : #S = 2 := by
      have hsumS : ∑ j : Fin (Fintype.card V), t j = #S := by
        conv_lhs => arg 2; ext j; rw [ht_ite j]
        simp [S]
      omega
    obtain ⟨i, k, hik, hS_eq⟩ := Finset.card_eq_two.mp hcardS
    have hiS : i ∈ S := hS_eq.symm ▸ Finset.mem_insert_self i {k}
    have hkS : k ∈ S := hS_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
    have hti : t i = 1 := (Finset.mem_filter.mp hiS).2
    have htk : t k = 1 := (Finset.mem_filter.mp hkS).2
    refine ⟨i, k, hik, ?_⟩
    rw [hG', univ_val_eq_cons_cons_erase_erase hik, Multiset.map_cons, Multiset.map_cons,
      hti, htk, Nat.cast_one]
    congr 2
    refine Multiset.map_congr rfl fun j hj ↦ ?_
    obtain ⟨hji, hjk⟩ := ne_of_mem_erase_erase_val hj
    have hj_notS : j ∉ S := by simp [hS_eq, hji, hjk]
    rw [ht_ite j, ite_eq_right_iff.mpr fun h ↦ (hj_notS h).elim, Nat.cast_zero, add_zero]

/-- Edge-indexed two-place LMRIV predicate upon adding `e : Sym2 V` via
`G ⊔ SimpleGraph.fromEdgeSet {e}`. -/
def IsTwoPlaceLMRIVEdge {V : Type*} [Fintype V] (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  let _ := Classical.decEq (Fin (Fintype.card V))
  ∃ i k : Fin (Fintype.card V), i ≠ k ∧
    (laplacianMatchingPoly (G ⊔ SimpleGraph.fromEdgeSet {e})).roots =
      (laplacianMatchingRoot G i + 1) ::ₘ (laplacianMatchingRoot G k + 1) ::ₘ
        (((Finset.univ.erase i).erase k).val.map (laplacianMatchingRoot G))

theorem isTwoPlaceLMRIVEdge_def {V : Type*} [Fintype V] (G : SimpleGraph V) (e : Sym2 V) :
    IsTwoPlaceLMRIVEdge G e =
      (let _ := Classical.decEq (Fin (Fintype.card V))
      ∃ i k : Fin (Fintype.card V), i ≠ k ∧
        (laplacianMatchingPoly (G ⊔ SimpleGraph.fromEdgeSet {e})).roots =
          (laplacianMatchingRoot G i + 1) ::ₘ (laplacianMatchingRoot G k + 1) ::ₘ
            (((Finset.univ.erase i).erase k).val.map (laplacianMatchingRoot G))) := by rfl

@[simp]
theorem isTwoPlaceLMRIVEdge_mk {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    IsTwoPlaceLMRIVEdge G s(u, v) ↔ IsTwoPlaceLMRIV G u v := by rfl

/-- Ordered-root formulation of two-place LMRIV: two distinct sorted root positions `i ≠ k`
increase by `1` while every other sorted root position remains unchanged. -/
def IsTwoPlaceLMRIVOrdered {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ i k : Fin (Fintype.card V), i ≠ k ∧
    laplacianMatchingRoot (G ⊔ SimpleGraph.edge u v) i = laplacianMatchingRoot G i + 1 ∧
    laplacianMatchingRoot (G ⊔ SimpleGraph.edge u v) k = laplacianMatchingRoot G k + 1 ∧
    ∀ j, j ≠ i → j ≠ k →
      laplacianMatchingRoot (G ⊔ SimpleGraph.edge u v) j = laplacianMatchingRoot G j

theorem isTwoPlaceLMRIVOrdered_def {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    IsTwoPlaceLMRIVOrdered G u v =
      (∃ i k : Fin (Fintype.card V), i ≠ k ∧
        laplacianMatchingRoot (G ⊔ SimpleGraph.edge u v) i = laplacianMatchingRoot G i + 1 ∧
        laplacianMatchingRoot (G ⊔ SimpleGraph.edge u v) k = laplacianMatchingRoot G k + 1 ∧
        ∀ j, j ≠ i → j ≠ k →
          laplacianMatchingRoot (G ⊔ SimpleGraph.edge u v) j = laplacianMatchingRoot G j) := by
  rfl

/-- Ordered two-place LMRIV implies multiset two-place LMRIV (`IsTwoPlaceLMRIV`). -/
theorem IsTwoPlaceLMRIVOrdered.isTwoPlaceLMRIV {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} (h : IsTwoPlaceLMRIVOrdered G u v) :
    IsTwoPlaceLMRIV G u v := by
  obtain ⟨i, k, hik, hi, hk, hj⟩ := h
  rw [isTwoPlaceLMRIV_def]
  simp_rw [fin_erase_eq_of_decidableEq (Classical.decEq _) inferInstance]
  refine ⟨i, k, hik, ?_⟩
  rw [← multiset_map_laplacianMatchingRoot_eq_roots (G ⊔ SimpleGraph.edge u v),
    univ_val_eq_cons_cons_erase_erase hik, Multiset.map_cons, Multiset.map_cons, hi, hk]
  congr 2
  refine Multiset.map_congr rfl fun j hmem ↦ ?_
  obtain ⟨hji, hjk⟩ := ne_of_mem_erase_erase_val hmem
  exact hj j hji hjk

private lemma degree_sup_edge_left {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    [DecidableRel (G ⊔ SimpleGraph.edge u v).Adj] :
    (G ⊔ SimpleGraph.edge u v).degree u = G.degree u + 1 := by
  classical
  let G' := G ⊔ SimpleGraph.edge u v
  rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  have hnb : G'.neighborFinset u = insert v (G.neighborFinset u) := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, G', SimpleGraph.sup_adj,
      SimpleGraph.edge_adj]
    refine ⟨fun h ↦ h.elim Or.inr fun ⟨h1, _⟩ ↦
        h1.elim (fun ⟨_, hyv⟩ ↦ Or.inl hyv) (fun ⟨huv', _⟩ ↦ (huv huv').elim),
      fun h ↦ h.elim (fun hyv ↦ ?_) Or.inl⟩
    exact Or.inr ⟨Or.inl ⟨trivial, hyv⟩, hyv ▸ huv⟩
  have hnv : v ∉ G.neighborFinset u := fun hm ↦ hnadj ((G.mem_neighborFinset u v).mp hm)
  rw [hnb, Finset.card_insert_of_notMem hnv]

private lemma degree_sup_edge_right {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    [DecidableRel (G ⊔ SimpleGraph.edge u v).Adj] :
    (G ⊔ SimpleGraph.edge u v).degree v = G.degree v + 1 := by
  classical
  let G' := G ⊔ SimpleGraph.edge u v
  rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  have hnb : G'.neighborFinset v = insert u (G.neighborFinset v) := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, G', SimpleGraph.sup_adj,
      SimpleGraph.edge_adj]
    refine ⟨fun h ↦ h.elim Or.inr fun ⟨h1, _⟩ ↦
        h1.elim (fun ⟨hvu, _⟩ ↦ (huv.symm hvu).elim) (fun ⟨_, hyu⟩ ↦ Or.inl hyu),
      fun h ↦ h.elim (fun hyu ↦ ?_) Or.inl⟩
    exact Or.inr ⟨Or.inr ⟨trivial, hyu⟩, hyu ▸ huv.symm⟩
  have hnu : u ∉ G.neighborFinset v := fun hm ↦
    hnadj ((G.mem_neighborFinset v u).mp hm).symm
  rw [hnb, Finset.card_insert_of_notMem hnu]

private lemma degree_sup_edge_of_ne {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v x : V} (hxu : x ≠ u) (hxv : x ≠ v)
    [DecidableRel (G ⊔ SimpleGraph.edge u v).Adj] :
    (G ⊔ SimpleGraph.edge u v).degree x = G.degree x := by
  let G' := G ⊔ SimpleGraph.edge u v
  rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  congr 1; ext y
  simp only [SimpleGraph.mem_neighborFinset, G', SimpleGraph.sup_adj, SimpleGraph.edge_adj,
    or_iff_left_iff_imp]
  rintro ⟨⟨rfl, _⟩ | ⟨rfl, _⟩, _⟩ <;> [exact (hxu rfl).elim; exact (hxv rfl).elim]

/-- Variation `\Delta A_r = A_r(G + uv) - A_r(G)` of the `r`-th degree power sum upon adding a
non-edge `uv`, valid for all `r : ℕ`. -/
theorem degPowerSum_sup_edge_sub {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) (r : ℕ) :
    degPowerSum (G ⊔ SimpleGraph.edge u v) r - degPowerSum G r =
      ((G.degree u : ℝ) + 1) ^ r - (G.degree u : ℝ) ^ r +
        ((G.degree v : ℝ) + 1) ^ r - (G.degree v : ℝ) ^ r := by
  classical
  let G' := G ⊔ SimpleGraph.edge u v
  rw [degPowerSum_eq_sum_degree G' r, degPowerSum_eq_sum_degree G r, ← Finset.sum_sub_distrib]
  let g : V → ℝ := fun x ↦ (G'.degree x : ℝ) ^ r - (G.degree x : ℝ) ^ r
  have hdu : G'.degree u = G.degree u + 1 := degree_sup_edge_left G huv hnadj
  have hdv : G'.degree v = G.degree v + 1 := degree_sup_edge_right G huv hnadj
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ u),
    ← Finset.add_sum_erase (Finset.univ.erase u) g
      (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase u).erase v, g x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      obtain ⟨hxv, hxu⟩ := Finset.mem_erase.mp hx
      dsimp only [g]
      rw [degree_sup_edge_of_ne G (Finset.mem_erase.mp hxu).1 hxv, sub_self]
  rw [hrest]
  simp only [g, hdu, hdv, Nat.cast_add, Nat.cast_one]
  ring

/-- General changed-root sum and product theorem under a two-place unit shift of the Laplacian
matching root multiset upon adding a non-edge `uv`: if `(laplacianMatchingPoly G).roots =
\alpha ::ₘ \beta ::ₘ R` and `(laplacianMatchingPoly (G ⊔ SimpleGraph.edge u v)).roots =
(\alpha + 1) ::ₘ (\beta + 1) ::ₘ R`, then `\alpha + \beta = d_G(u) + d_G(v) + 1` and
`\alpha \beta = d_G(u) d_G(v)`. -/
theorem sum_and_mul_of_roots_twoPlace_shift {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    {α β : ℝ} {R : Multiset ℝ}
    (hG : (laplacianMatchingPoly G).roots = α ::ₘ β ::ₘ R)
    (hG' : (laplacianMatchingPoly (G ⊔ SimpleGraph.edge u v)).roots =
      (α + 1) ::ₘ (β + 1) ::ₘ R) :
    α + β = (G.degree u : ℝ) + (G.degree v : ℝ) + 1 ∧
      α * β = (G.degree u : ℝ) * (G.degree v : ℝ) := by
  classical
  have hp2_roots :
      laplacianMatchingPowerSum (G ⊔ SimpleGraph.edge u v) 2 - laplacianMatchingPowerSum G 2 =
        2 * (α + β) + 2 := by
    rw [laplacianMatchingPowerSum_eq_sum_roots, laplacianMatchingPowerSum_eq_sum_roots, hG', hG]
    simp only [Multiset.map_cons, Multiset.sum_cons]
    ring
  have hp2_comb :
      laplacianMatchingPowerSum (G ⊔ SimpleGraph.edge u v) 2 - laplacianMatchingPowerSum G 2 =
        2 * ((G.degree u : ℝ) + (G.degree v : ℝ)) + 4 := by
    have hd2 := degPowerSum_sup_edge_sub G huv hnadj 2
    have hedge : (#(@SimpleGraph.edgeFinset V (G ⊔ SimpleGraph.edge u v)
        (G ⊔ SimpleGraph.edge u v).fintypeEdgeSet) : ℝ) =
        (#(@SimpleGraph.edgeFinset V G G.fintypeEdgeSet) : ℝ) + 1 := by
      have hc := @SimpleGraph.card_edgeFinset_sup_edge V G u v _ _
        (G ⊔ SimpleGraph.edge u v).fintypeEdgeSet hnadj huv
      exact_mod_cast hc
    rw [laplacianMatchingPowerSum_two (G ⊔ SimpleGraph.edge u v), laplacianMatchingPowerSum_two G,
      hedge]
    linarith
  have hsum : α + β = (G.degree u : ℝ) + (G.degree v : ℝ) + 1 := by linarith
  have hp3_roots :
      laplacianMatchingPowerSum (G ⊔ SimpleGraph.edge u v) 3 - laplacianMatchingPowerSum G 3 =
        3 * (α + β) ^ 2 - 6 * (α * β) + 3 * (α + β) + 2 := by
    rw [laplacianMatchingPowerSum_eq_sum_roots, laplacianMatchingPowerSum_eq_sum_roots, hG', hG]
    simp only [Multiset.map_cons, Multiset.sum_cons]
    ring
  have hp3_comb :
      laplacianMatchingPowerSum (G ⊔ SimpleGraph.edge u v) 3 - laplacianMatchingPowerSum G 3 =
        3 * (G.degree u : ℝ) ^ 2 + 3 * (G.degree v : ℝ) ^ 2 +
          9 * (G.degree u : ℝ) + 9 * (G.degree v : ℝ) + 8 := by
    have hd2 := degPowerSum_sup_edge_sub G huv hnadj 2
    have hd3 := degPowerSum_sup_edge_sub G huv hnadj 3
    rw [laplacianMatchingPowerSum_three, laplacianMatchingPowerSum_three]
    linarith
  have hmul : α * β = (G.degree u : ℝ) * (G.degree v : ℝ) := by rw [hsum] at hp3_roots; linarith
  exact ⟨hsum, hmul⟩

/-- Indexed two-place LMRIV changed-root sum and product formula (without requiring `G.Connected`
or `i.val = 0`): if distinct indices `i ≠ k` carry the two unit-shifted roots upon adding non-edge
`uv`, then `\lambda_i(G) + \lambda_k(G) = d_G(u) + d_G(v) + 1` and
`\lambda_i(G) \lambda_k(G) = d_G(u) d_G(v)`. -/
theorem sum_and_mul_of_twoPlaceLMRIV_at {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    {i k : Fin (Fintype.card V)} (hik : i ≠ k)
    (hroots : (laplacianMatchingPoly (G ⊔ SimpleGraph.edge u v)).roots =
      (laplacianMatchingRoot G i + 1) ::ₘ (laplacianMatchingRoot G k + 1) ::ₘ
        (((Finset.univ.erase i).erase k).val.map (laplacianMatchingRoot G))) :
    laplacianMatchingRoot G i + laplacianMatchingRoot G k =
      (G.degree u : ℝ) + (G.degree v : ℝ) + 1 ∧
    laplacianMatchingRoot G i * laplacianMatchingRoot G k =
      (G.degree u : ℝ) * (G.degree v : ℝ) := by
  have hG : (laplacianMatchingPoly G).roots =
      laplacianMatchingRoot G i ::ₘ laplacianMatchingRoot G k ::ₘ
        (((Finset.univ.erase i).erase k).val.map (laplacianMatchingRoot G)) := by
    rw [← multiset_map_laplacianMatchingRoot_eq_roots G, univ_val_eq_cons_cons_erase_erase hik,
      Multiset.map_cons, Multiset.map_cons]
  exact sum_and_mul_of_roots_twoPlace_shift G huv hnadj hG hroots

/-- Changed-root sum and product formula for two-place LMRIV on a connected graph `G` with changed
roots `\lambda_1(G)` (`i₀.val = 0`) and `\lambda_k(G)` (`k ≠ i₀`):
`\lambda_1(G) + \lambda_k(G) = d_G(u) + d_G(v) + 1` and
`\lambda_1(G) \lambda_k(G) = d_G(u) d_G(v)`. -/
theorem changed_roots_sum_and_mul_of_twoPlaceLMRIV {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    {i₀ k : Fin (Fintype.card V)} (hi₀ : i₀.val = 0) (hk : k ≠ i₀)
    (hroots : (laplacianMatchingPoly (G ⊔ SimpleGraph.edge u v)).roots =
      (laplacianMatchingRoot G i₀ + 1) ::ₘ (laplacianMatchingRoot G k + 1) ::ₘ
        (((Finset.univ.erase i₀).erase k).val.map (laplacianMatchingRoot G))) :
    laplacianMatchingRoot G i₀ + laplacianMatchingRoot G k =
      (G.degree u : ℝ) + (G.degree v : ℝ) + 1 ∧
    laplacianMatchingRoot G i₀ * laplacianMatchingRoot G k =
      (G.degree u : ℝ) * (G.degree v : ℝ) := by
  obtain rfl : i₀ = ⟨0, Fintype.card_pos_iff.mpr hconn.nonempty⟩ := Fin.ext hi₀
  exact sum_and_mul_of_twoPlaceLMRIV_at G huv hnadj hk.symm hroots

end LMRIV

/-! ### 5. Concrete Non-Vacuity and Disconnected Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness for `IsOnePlaceLMRIV` on a disconnected graph: adding the edge `(0, 1)` to
the edgeless graph `⊥` on `Fin 2` shifts `{0, 0}` to `{2, 0}`. -/
theorem isOnePlaceLMRIV_bot_fin_two :
    IsOnePlaceLMRIV (⊥ : SimpleGraph (Fin 2)) 0 1 := by
  rw [isOnePlaceLMRIV_iff_exists_multiset]
  have htop : (⊥ : SimpleGraph (Fin 2)) ⊔ SimpleGraph.edge 0 1 = ⊤ := by
    ext x y; fin_cases x <;> fin_cases y <;> simp [SimpleGraph.edge_adj]
  refine ⟨0, {0}, roots_laplacianMatchingPoly_bot_fin_two, ?_⟩
  rw [htop, zero_add]
  exact roots_laplacianMatchingPoly_top_fin_two

private lemma laplacianMatchingPoly_fin_three_eq (H : SimpleGraph (Fin 3)) :
    laplacianMatchingPoly H =
      Polynomial.X ^ 3 -
        Polynomial.C ((laplacianMatchingPoly H).roots.esymm 1) * Polynomial.X ^ 2 +
        Polynomial.C ((laplacianMatchingPoly H).roots.esymm 2) * Polynomial.X -
        Polynomial.C ((laplacianMatchingPoly H).roots.esymm 3) := by
  have hprod := (splits_laplacianMatchingPoly H).eq_prod_roots
  rw [(monic_laplacianMatchingPoly H).leadingCoeff, map_one, one_mul] at hprod
  conv_lhs =>
    rw [hprod, Multiset.prod_X_sub_X_eq_sum_esymm, card_roots_laplacianMatchingPoly,
      Fintype.card_fin]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Multiset.esymm_zero,
    pow_zero, map_one, one_mul]
  ring

private lemma univ_fin_three_val_map (f : Fin 3 → ℝ) :
    (Finset.univ : Finset (Fin 3)).val.map f = f 0 ::ₘ f 1 ::ₘ f 2 ::ₘ 0 := by
  have h : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [h]; rfl

/-- Non-vacuity and connectedness-sharpness witness on `Fin 3`: adding the non-edge `(1, 2)` to the
disconnected graph `K_2 ⊔ K_1` (`SimpleGraph.edge 0 1` on `Fin 3`) shifts the Laplacian matching
roots `{2, 0, 0}` to `{3, 1, 0}`, exhibiting genuine two-place LMRIV on a disconnected graph. -/
theorem isTwoPlaceLMRIV_edge_fin_three :
    IsTwoPlaceLMRIV (SimpleGraph.edge (0 : Fin 3) 1) 1 2 := by
  rw [isTwoPlaceLMRIV_iff_exists_multiset]
  let G := SimpleGraph.edge (0 : Fin 3) 1
  let G' := G ⊔ SimpleGraph.edge 1 2
  have hnadj : ¬ G.Adj 1 2 := by simp [G, SimpleGraph.edge_adj]
  have hd0 : (G.degree 0 : ℝ) = 1 := by
    have h : G.neighborFinset 0 = {1} := by ext x; fin_cases x <;> simp [G, SimpleGraph.edge_adj]
    rw [← G.card_neighborFinset_eq_degree, h]; simp
  have hd1 : (G.degree 1 : ℝ) = 1 := by
    have h : G.neighborFinset 1 = {0} := by ext x; fin_cases x <;> simp [G, SimpleGraph.edge_adj]
    rw [← G.card_neighborFinset_eq_degree, h]; simp
  have hd2 : (G.degree 2 : ℝ) = 0 := by
    have h : G.neighborFinset 2 = ∅ := by ext x; fin_cases x <;> simp [G, SimpleGraph.edge_adj]
    rw [← G.card_neighborFinset_eq_degree, h]; simp
  have hmG : (#(@SimpleGraph.edgeFinset (Fin 3) G G.fintypeEdgeSet) : ℝ) = 1 := by
    have h := G.sum_degrees_eq_twice_card_edges
    have hreal : (∑ v : Fin 3, (G.degree v : ℝ)) =
        2 * (#(@SimpleGraph.edgeFinset (Fin 3) G G.fintypeEdgeSet) : ℝ) := by exact_mod_cast h
    rw [Fin.sum_univ_three, hd0, hd1, hd2] at hreal; linarith
  have hmG' : (#(@SimpleGraph.edgeFinset (Fin 3) G' G'.fintypeEdgeSet) : ℝ) = 2 := by
    have hc : (#(@SimpleGraph.edgeFinset (Fin 3) G' G'.fintypeEdgeSet) : ℝ) =
        (#(@SimpleGraph.edgeFinset (Fin 3) G G.fintypeEdgeSet) : ℝ) + 1 := by
      have h := @SimpleGraph.card_edgeFinset_sup_edge (Fin 3) G 1 2 _ _ G'.fintypeEdgeSet
        hnadj (by decide)
      exact_mod_cast h
    linarith
  have hd'0 : (G'.degree 0 : ℝ) = 1 := by
    rw [degree_sup_edge_of_ne G (by decide) (by decide), hd0]
  have hd'1 : (G'.degree 1 : ℝ) = 2 := by
    rw [degree_sup_edge_left G (by decide) hnadj, Nat.cast_add, Nat.cast_one, hd1]; norm_num
  have hd'2 : (G'.degree 2 : ℝ) = 1 := by
    rw [degree_sup_edge_right G (by decide) hnadj, Nat.cast_add, Nat.cast_one, hd2]; norm_num
  have hpG : laplacianMatchingPoly G =
      (Polynomial.X - Polynomial.C (2 : ℝ)) *
        (Polynomial.X - Polynomial.C (0 : ℝ)) * (Polynomial.X - Polynomial.C (0 : ℝ)) := by
    rw [laplacianMatchingPoly_fin_three_eq G, esymm_roots_laplacianMatchingPoly_one,
      esymm_roots_laplacianMatchingPoly_two, esymm_roots_laplacianMatchingPoly_three,
      degPowerSum_eq_sum_degree, Fin.sum_univ_three, univ_fin_three_val_map,
      hd0, hd1, hd2, hmG]
    simp only [multiset_esymm_cons, Multiset.esymm_zero,
      esymm_empty_succ, map_add, map_sub, map_mul, map_pow, map_one, map_zero, map_ofNat]
    ring
  have hpG' : laplacianMatchingPoly G' =
      (Polynomial.X - Polynomial.C (3 : ℝ)) *
        (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (0 : ℝ)) := by
    rw [laplacianMatchingPoly_fin_three_eq G', esymm_roots_laplacianMatchingPoly_one,
      esymm_roots_laplacianMatchingPoly_two, esymm_roots_laplacianMatchingPoly_three,
      degPowerSum_eq_sum_degree, Fin.sum_univ_three, univ_fin_three_val_map,
      hd'0, hd'1, hd'2, hmG']
    simp only [multiset_esymm_cons, Multiset.esymm_zero,
      esymm_empty_succ, map_add, map_sub, map_mul, map_pow, map_one, map_zero, map_ofNat]
    ring
  have hroots₁ : (laplacianMatchingPoly G).roots = 2 ::ₘ 0 ::ₘ {0} := by
    have hne : (Polynomial.X - Polynomial.C (2 : ℝ)) * (Polynomial.X - Polynomial.C (0 : ℝ)) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    rw [hpG, Polynomial.roots_mul (mul_ne_zero hne (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_mul hne, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have hroots₂ : (laplacianMatchingPoly G').roots = 3 ::ₘ 1 ::ₘ {0} := by
    have hne : (Polynomial.X - Polynomial.C (3 : ℝ)) * (Polynomial.X - Polynomial.C (1 : ℝ)) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    rw [hpG', Polynomial.roots_mul (mul_ne_zero hne (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_mul hne, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C]
    rfl
  refine ⟨2, 0, {0}, hroots₁, ?_⟩
  rw [show (2 : ℝ) + 1 = 3 by norm_num, show (0 : ℝ) + 1 = 1 by norm_num]
  exact hroots₂

end Witnesses

end Papers.arxiv_2605_01760
