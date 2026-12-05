module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksa Milojević, Benny Sudakov, "Perfect
   matchings in hypergraphs and Feige's inequality", arXiv:2610.10380,
   https://arxiv.org/abs/2610.10380. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.InformationTheory.Coding.ServiceRate.HypergraphLP
public import Mathlib.Data.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity

/-!
# Shared Definitions and Helper API for `arxiv-2610.10380`

Foundational definitions and reusable auxiliary lemmas for the formalization of Aleksa Milojević
and Benny Sudakov, *Perfect matchings in hypergraphs and Feige's inequality* (`arXiv:2610.10380`):

1. **Uniform hypergraph minimum $d$-degree and fractional matchings**: `minCodegree`,
   `IsFracMatching`, `fracMatchingWeight`, `IsPerfectFracMatching`, `HasPerfectFracMatching`,
   `IsFracVertexCover`, `toMultiHypergraph`, and the LP strong duality consequence
   `exists_isFracVertexCover_lt_of_not_hasPerfectFracMatching`.
2. **Conditional expectations below a threshold**: `condExpBelow`, `slackRadius` ($r(S)$), and
   `condGap` ($b(S)$), together with Markov positivity of `{ω | S ω < lam}` and positivity/bounds
   on `slackRadius` and `condGap`.
3. **Bernoulli and product inequalities**: real-power Bernoulli inequalities and the finite-product
   Weierstrass lower bound `prod_one_sub_ge_one_sub_sum`.

## Main declarations

- `Papers.arxiv_2610_10380.minCodegree`, `IsFracMatching`, `fracMatchingWeight`,
  `IsPerfectFracMatching`, `HasPerfectFracMatching`, `IsFracVertexCover`, `toMultiHypergraph`,
  `exists_isFracVertexCover_lt_of_not_hasPerfectFracMatching`.
- `Papers.arxiv_2610_10380.condExpBelow`, `slackRadius`, `condGap`,
  `measureReal_lt_pos_of_integral_lt`, `slackRadius_pos`, `condGap_nonneg`,
  `condGap_le_integral`.
- `Papers.arxiv_2610_10380.one_sub_mul_ge_one_sub_rpow`, `one_add_rpow_ge_one_add_mul`,
  `one_sub_div_rpow_ge_end`, `prod_one_sub_ge_one_sub_sum`.

## Source correspondence

- `Feige-short-with-applications.tex` (`arXiv:2610.10380`):
  - Introduction (L33–40): `minCodegree`, `IsFracMatching`, `fracMatchingWeight`,
    `IsPerfectFracMatching`, `HasPerfectFracMatching`.
  - Section 1 (L64–66): `exists_isFracVertexCover_lt_of_not_hasPerfectFracMatching`.
  - Section 2 (L104, L126–137): `condExpBelow`, `slackRadius`, `condGap`,
    `one_sub_mul_ge_one_sub_rpow`, `one_add_rpow_ge_one_add_mul`, `one_sub_div_rpow_ge_end`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace Papers.arxiv_2610_10380

/-! ### Uniform hypergraph minimum $d$-degree and fractional matchings -/

section HypergraphMatchingDefs

variable {k : ℕ} {V : Type*}

/-- Minimum $d$-degree $\delta_d(\mathcal{H}) = \min_{T \subseteq V(\mathcal{H}), |T| = d}
\deg_{\mathcal{H}} T$ of a `k`-uniform hypergraph `H` on a finite vertex type `V` (returning `0`
when `Fintype.card V < d`). -/
def minCodegree [Fintype V] [DecidableEq V] (H : TauCeti.UniformHypergraph k V) (d : ℕ) : ℕ :=
  if h : d ≤ Fintype.card V then
    (((Finset.univ : Finset V).powersetCard d).image H.codegree).min'
      ((Finset.powersetCard_nonempty.mpr h).image H.codegree)
  else 0

/-- Definitional unfolding of `minCodegree`. -/
lemma minCodegree_def [Fintype V] [DecidableEq V] (H : TauCeti.UniformHypergraph k V) (d : ℕ) :
    minCodegree H d =
      if h : d ≤ Fintype.card V then
        (((Finset.univ : Finset V).powersetCard d).image H.codegree).min'
          ((Finset.powersetCard_nonempty.mpr h).image H.codegree)
      else 0 := by rfl

/-- When `Fintype.card V < d`, there are no `d`-element vertex subsets and `minCodegree H d = 0`. -/
@[simp]
lemma minCodegree_eq_zero_of_card_lt [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph k V) {d : ℕ} (hd : Fintype.card V < d) :
    minCodegree H d = 0 := by
  rw [minCodegree_def, dite_eq_right_iff]
  intro hle
  exact absurd (hle.trans_lt hd) (lt_irrefl d)

/-- When `d ≤ Fintype.card V`, every `d`-element subset `T` has codegree at least `minCodegree H d`.
-/
lemma minCodegree_le_codegree [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph k V) {d : ℕ} {T : Finset V} (hT : T.card = d) :
    minCodegree H d ≤ H.codegree T := by
  have hd : d ≤ Fintype.card V := hT ▸ Finset.card_le_univ T
  rw [minCodegree_def, dite_eq_left_of_eq_true (eq_true hd)]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem H.codegree
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩))

/-- If every `d`-element subset of `V` has codegree at least `m` (and `d ≤ Fintype.card V`), then
`m ≤ minCodegree H d`. -/
lemma le_minCodegree_of_forall_le_codegree [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph k V} {d m : ℕ} (hd : d ≤ Fintype.card V)
    (h : ∀ T : Finset V, T.card = d → m ≤ H.codegree T) :
    m ≤ minCodegree H d := by
  rw [minCodegree_def, dite_eq_left_of_eq_true (eq_true hd)]
  refine Finset.le_min' _ _ _ fun c hc ↦ ?_
  rcases Finset.mem_image.mp hc with ⟨T, hT, rfl⟩
  exact h T (Finset.mem_powersetCard.mp hT).2

/-- Strict positivity of `minCodegree H d` implies `d ≤ Fintype.card V`. -/
lemma card_ge_of_minCodegree_pos [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph k V} {d : ℕ} (hpos : 0 < minCodegree H d) :
    d ≤ Fintype.card V := by
  by_contra hlt
  have h0 := minCodegree_eq_zero_of_card_lt H (not_le.mp hlt)
  omega

/-- A **fractional matching** of a `k`-uniform hypergraph `H` is a weight function
`ν : Finset V → ℝ` assigning weights in `[0, 1]` to edges of `H` such that the total weight
incident to each vertex is at most `1`. -/
def IsFracMatching [DecidableEq V] (H : TauCeti.UniformHypergraph k V)
    (ν : Finset V → ℝ) : Prop :=
  (∀ e ∈ H.edges, 0 ≤ ν e ∧ ν e ≤ 1) ∧ ∀ v : V, ∑ e ∈ H.incEdges v, ν e ≤ 1

/-- Definitional unfolding of `IsFracMatching`. -/
lemma isFracMatching_def [DecidableEq V] (H : TauCeti.UniformHypergraph k V)
    (ν : Finset V → ℝ) :
    IsFracMatching H ν =
      ((∀ e ∈ H.edges, 0 ≤ ν e ∧ ν e ≤ 1) ∧ ∀ v : V, ∑ e ∈ H.incEdges v, ν e ≤ 1) := by rfl

/-- Characterization of `IsFracMatching`. -/
@[simp, grind =]
lemma isFracMatching_iff [DecidableEq V] (H : TauCeti.UniformHypergraph k V)
    (ν : Finset V → ℝ) :
    IsFracMatching H ν ↔
      (∀ e ∈ H.edges, 0 ≤ ν e ∧ ν e ≤ 1) ∧ ∀ v : V, ∑ e ∈ H.incEdges v, ν e ≤ 1 := Iff.rfl

/-- Every fractional matching assigns nonnegative weight to each edge. -/
lemma IsFracMatching.nonneg [DecidableEq V] {H : TauCeti.UniformHypergraph k V}
    {ν : Finset V → ℝ} (hν : IsFracMatching H ν) {e : Finset V} (he : e ∈ H.edges) :
    0 ≤ ν e := (hν.1 e he).1

/-- Every fractional matching assigns weight at most `1` to each edge. -/
lemma IsFracMatching.le_one [DecidableEq V] {H : TauCeti.UniformHypergraph k V}
    {ν : Finset V → ℝ} (hν : IsFracMatching H ν) {e : Finset V} (he : e ∈ H.edges) :
    ν e ≤ 1 := (hν.1 e he).2

/-- In a fractional matching, the incident edge weight sum at each vertex is at most `1`. -/
lemma IsFracMatching.sum_incEdges_le [DecidableEq V]
    {H : TauCeti.UniformHypergraph k V} {ν : Finset V → ℝ} (hν : IsFracMatching H ν) (v : V) :
    ∑ e ∈ H.incEdges v, ν e ≤ 1 := hν.2 v

/-- Total weight $\sum_{e \in E(\mathcal{H})} \nu(e)$ of a fractional matching `ν`. -/
def fracMatchingWeight (H : TauCeti.UniformHypergraph k V) (ν : Finset V → ℝ) : ℝ :=
  ∑ e ∈ H.edges, ν e

/-- Definitional unfolding of `fracMatchingWeight`. -/
lemma fracMatchingWeight_def (H : TauCeti.UniformHypergraph k V) (ν : Finset V → ℝ) :
    fracMatchingWeight H ν = ∑ e ∈ H.edges, ν e := by rfl

/-- A fractional matching of a `k`-uniform hypergraph on `n` vertices is **perfect** if its total
weight equals `n / k`. -/
def IsPerfectFracMatching [Fintype V] [DecidableEq V] (H : TauCeti.UniformHypergraph k V)
    (ν : Finset V → ℝ) : Prop :=
  IsFracMatching H ν ∧ fracMatchingWeight H ν = (Fintype.card V : ℝ) / (k : ℝ)

/-- Definitional unfolding of `IsPerfectFracMatching`. -/
lemma isPerfectFracMatching_def [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph k V) (ν : Finset V → ℝ) :
    IsPerfectFracMatching H ν =
      (IsFracMatching H ν ∧ fracMatchingWeight H ν = (Fintype.card V : ℝ) / (k : ℝ)) := by rfl

/-- Characterization of `IsPerfectFracMatching`. -/
@[simp, grind =]
lemma isPerfectFracMatching_iff [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph k V) (ν : Finset V → ℝ) :
    IsPerfectFracMatching H ν ↔
      IsFracMatching H ν ∧ fracMatchingWeight H ν = (Fintype.card V : ℝ) / (k : ℝ) := Iff.rfl

/-- `H` admits a perfect fractional matching. -/
def HasPerfectFracMatching [Fintype V] [DecidableEq V] (H : TauCeti.UniformHypergraph k V) :
    Prop :=
  ∃ ν : Finset V → ℝ, IsPerfectFracMatching H ν

/-- Definitional unfolding of `HasPerfectFracMatching`. -/
lemma hasPerfectFracMatching_def [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph k V) :
    HasPerfectFracMatching H = ∃ ν : Finset V → ℝ, IsPerfectFracMatching H ν := by rfl

/-- Characterization of `HasPerfectFracMatching`. -/
@[simp, grind =]
lemma hasPerfectFracMatching_iff [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph k V) :
    HasPerfectFracMatching H ↔ ∃ ν : Finset V → ℝ, IsPerfectFracMatching H ν := Iff.rfl

/-- A **fractional vertex cover** of a `k`-uniform hypergraph `H` is a nonnegative vertex weight
`w : V → ℝ` whose sum over every hyperedge is at least `1`. -/
def IsFracVertexCover (H : TauCeti.UniformHypergraph k V) (w : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ w v) ∧ ∀ e ∈ H.edges, 1 ≤ ∑ v ∈ e, w v

/-- Definitional unfolding of `IsFracVertexCover`. -/
lemma isFracVertexCover_def (H : TauCeti.UniformHypergraph k V) (w : V → ℝ) :
    IsFracVertexCover H w = ((∀ v : V, 0 ≤ w v) ∧ ∀ e ∈ H.edges, 1 ≤ ∑ v ∈ e, w v) := by rfl

/-- Characterization of `IsFracVertexCover`. -/
@[simp, grind =]
lemma isFracVertexCover_iff (H : TauCeti.UniformHypergraph k V) (w : V → ℝ) :
    IsFracVertexCover H w ↔ (∀ v : V, 0 ≤ w v) ∧ ∀ e ∈ H.edges, 1 ≤ ∑ v ∈ e, w v := Iff.rfl

/-- Double-counting upper bound: for `1 ≤ k`, every fractional matching of `H` has weight at most
`n / k`. -/
theorem IsFracMatching.fracMatchingWeight_le_card_div [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph k V} {ν : Finset V → ℝ} (hk : 1 ≤ k)
    (hν : IsFracMatching H ν) :
    fracMatchingWeight H ν ≤ (Fintype.card V : ℝ) / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum : (k : ℝ) * fracMatchingWeight H ν = ∑ v : V, ∑ e ∈ H.incEdges v, ν e := by
    rw [fracMatchingWeight_def]
    calc (k : ℝ) * ∑ e ∈ H.edges, ν e
        = ∑ e ∈ H.edges, (k : ℝ) * ν e := Finset.mul_sum _ _ _
      _ = ∑ e ∈ H.edges, ∑ _v ∈ e, ν e := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          rw [Finset.sum_const, H.edge_card e he, nsmul_eq_mul]
      _ = ∑ e ∈ H.edges, ∑ v : V, (if v ∈ e then ν e else 0) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ v : V, ∑ e ∈ H.edges, (if v ∈ e then ν e else 0) := Finset.sum_comm
      _ = ∑ v : V, ∑ e ∈ H.incEdges v, ν e := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [TauCeti.UniformHypergraph.incEdges_def, Finset.sum_filter]
  have hle : (k : ℝ) * fracMatchingWeight H ν ≤ (Fintype.card V : ℝ) := by
    rw [hsum]
    calc ∑ v : V, ∑ e ∈ H.incEdges v, ν e
        ≤ ∑ _v : V, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ hν.sum_incEdges_le v
      _ = (Fintype.card V : ℝ) := by simp
  exact (le_div_iff₀' hkpos).mpr hle

/-- Canonical view of a `TauCeti.UniformHypergraph k V` on a finite vertex type as a
`MultiHypergraph V (Finset V)`, preserving vertices, edges, and incidences. -/
def toMultiHypergraph [Fintype V] [DecidableEq V] (H : TauCeti.UniformHypergraph k V) :
    MultiHypergraph V (Finset V) where
  verts := Finset.univ
  edges := H.edges
  inc e := if e ∈ H.edges then e else ∅
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ he := ite_eq_right_iff.mpr fun h ↦ absurd h he

@[simp]
lemma toMultiHypergraph_verts [Fintype V] [DecidableEq V] (H : TauCeti.UniformHypergraph k V) :
    (toMultiHypergraph H).verts = Finset.univ := by rfl

@[simp]
lemma toMultiHypergraph_edges [Fintype V] [DecidableEq V] (H : TauCeti.UniformHypergraph k V) :
    (toMultiHypergraph H).edges = H.edges := by rfl

@[simp]
lemma toMultiHypergraph_inc_of_mem [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph k V} {e : Finset V} (he : e ∈ H.edges) :
    (toMultiHypergraph H).inc e = e := by
  change (if e ∈ H.edges then e else ∅) = e
  exact ite_eq_left_iff.mpr fun h ↦ absurd he h

/-- Incident edge finsets of `toMultiHypergraph H` coincide with those of `H`. -/
lemma toMultiHypergraph_incEdges [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph k V) (v : V) :
    (toMultiHypergraph H).incEdges v = H.incEdges v := by
  ext e
  rw [MultiHypergraph.mem_incEdges_iff, TauCeti.UniformHypergraph.mem_incEdges_iff,
    toMultiHypergraph_edges]
  refine and_congr_right fun he ↦ ?_
  rw [toMultiHypergraph_inc_of_mem he]

/-- For `1 ≤ k`, fractional matchings of `H` coincide with fractional matchings of
`toMultiHypergraph H`. -/
lemma isFracMatching_iff_toMultiHypergraph [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph k V} (hk : 1 ≤ k) {ν : Finset V → ℝ} :
    IsFracMatching H ν ↔ (toMultiHypergraph H).IsFracMatching ν := by
  rw [isFracMatching_iff, MultiHypergraph.isFracMatching_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun e he ↦ (h1 e he).1, fun v _ ↦ ?_⟩
    rw [toMultiHypergraph_incEdges]
    exact h2 v
  · rintro ⟨h1, h2⟩
    refine ⟨fun e he ↦ ⟨h1 e he, ?_⟩, fun v ↦ ?_⟩
    · have hcard : e.card = k := H.edge_card e he
      have hne : e.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hne
      have hinc : e ∈ (toMultiHypergraph H).incEdges v := by
        rw [toMultiHypergraph_incEdges, TauCeti.UniformHypergraph.mem_incEdges_iff]
        exact ⟨he, hv⟩
      have hle := Finset.single_le_sum (f := ν) (fun e' he' ↦ by
        rw [toMultiHypergraph_incEdges, TauCeti.UniformHypergraph.mem_incEdges_iff] at he'
        exact h1 e' he'.1) hinc
      exact hle.trans (h2 v (Finset.mem_univ v))
    · rw [← toMultiHypergraph_incEdges]
      exact h2 v (Finset.mem_univ v)

/-- Fractional vertex covers of `H` coincide with fractional vertex covers of
`toMultiHypergraph H`. -/
lemma isFracVertexCover_iff_toMultiHypergraph [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph k V} {w : V → ℝ} :
    IsFracVertexCover H w ↔ (toMultiHypergraph H).IsFracVertexCover w := by
  rw [isFracVertexCover_iff, MultiHypergraph.isFracVertexCover_iff]
  simp only [toMultiHypergraph_verts, Finset.mem_univ, forall_true_left,
    toMultiHypergraph_edges]
  refine and_congr_right' (forall₂_congr fun e he ↦ ?_)
  rw [toMultiHypergraph_inc_of_mem he]

/-- **LP duality for uniform hypergraphs**: for `1 ≤ k`, if `H` has no perfect fractional matching,
then `H` admits a fractional vertex cover `w` with total weight `< n / k`. -/
theorem exists_isFracVertexCover_lt_of_not_hasPerfectFracMatching [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph k V} (hk : 1 ≤ k) (hno : ¬ HasPerfectFracMatching H) :
    ∃ w : V → ℝ, IsFracVertexCover H w ∧ ∑ v : V, w v < (Fintype.card V : ℝ) / (k : ℝ) := by
  have hinc : ∀ e ∈ (toMultiHypergraph H).edges, ((toMultiHypergraph H).inc e).Nonempty := by
    intro e he
    rw [toMultiHypergraph_edges] at he
    rw [toMultiHypergraph_inc_of_mem he]
    exact Finset.card_pos.mp ((H.edge_card e he).symm ▸ hk)
  obtain ⟨y, ν, hy, hν, hν_num, hy_num, hnum_eq⟩ :=
    MultiHypergraph.exists_isFracVertexCover_and_isFracMatching_eq_of_nonempty_inc hinc
  have hν_H : IsFracMatching H ν := (isFracMatching_iff_toMultiHypergraph hk).mpr hν
  have hle : fracMatchingWeight H ν ≤ (Fintype.card V : ℝ) / (k : ℝ) :=
    hν_H.fracMatchingWeight_le_card_div hk
  have hne : fracMatchingWeight H ν ≠ (Fintype.card V : ℝ) / (k : ℝ) := by
    intro heq
    exact hno ⟨ν, hν_H, heq⟩
  have hlt : fracMatchingWeight H ν < (Fintype.card V : ℝ) / (k : ℝ) := lt_of_le_of_ne hle hne
  have hsum_eq : ∑ v : V, y v = fracMatchingWeight H ν := by
    calc ∑ v : V, y v
        = (toMultiHypergraph H).vertexCoverSize y := by
          rw [MultiHypergraph.vertexCoverSize_def, toMultiHypergraph_verts]
      _ = (toMultiHypergraph H).vertexCoverNumber := hy_num
      _ = (toMultiHypergraph H).matchingNumber := hnum_eq.symm
      _ = (toMultiHypergraph H).matchingSize ν := hν_num.symm
      _ = fracMatchingWeight H ν := by
          rw [MultiHypergraph.matchingSize_def, toMultiHypergraph_edges, fracMatchingWeight_def]
  exact ⟨y, isFracVertexCover_iff_toMultiHypergraph.mpr hy, hsum_eq ▸ hlt⟩

end HypergraphMatchingDefs

/-! ### Conditional expectations below a threshold and Feige's quantities $r(S), b(S)$ -/

section ConditionalQuantities

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Conditional expectation $\mathbb{E}[S \mid S < \lambda]$ of a real-valued random variable `S`
given the event `{ω | S ω < lam}`. -/
noncomputable def condExpBelow (μ : Measure Ω) (S : Ω → ℝ) (lam : ℝ) : ℝ :=
  ∫ ω, S ω ∂μ[|{ω | S ω < lam}]

/-- Definitional unfolding of `condExpBelow`. -/
lemma condExpBelow_def (μ : Measure Ω) (S : Ω → ℝ) (lam : ℝ) :
    condExpBelow μ S lam = ∫ ω, S ω ∂μ[|{ω | S ω < lam}] := by rfl

/-- The conditional slack $r(S) = \lambda - \mathbb{E}[S \mid S < \lambda]$. -/
noncomputable def slackRadius (μ : Measure Ω) (S : Ω → ℝ) (lam : ℝ) : ℝ :=
  lam - condExpBelow μ S lam

/-- Definitional unfolding of `slackRadius`. -/
lemma slackRadius_def (μ : Measure Ω) (S : Ω → ℝ) (lam : ℝ) :
    slackRadius μ S lam = lam - condExpBelow μ S lam := by rfl

/-- The conditional deficit $b(S) = \mathbb{E}[S] - \mathbb{E}[S \mid S < \lambda]$. -/
noncomputable def condGap (μ : Measure Ω) (S : Ω → ℝ) (lam : ℝ) : ℝ :=
  (∫ ω, S ω ∂μ) - condExpBelow μ S lam

/-- Definitional unfolding of `condGap`. -/
lemma condGap_def (μ : Measure Ω) (S : Ω → ℝ) (lam : ℝ) :
    condGap μ S lam = (∫ ω, S ω ∂μ) - condExpBelow μ S lam := by rfl

/-- Fundamental relation $r(S) = (\lambda - \mathbb{E}[S]) + b(S)$. -/
lemma slackRadius_eq_add_condGap (μ : Measure Ω) (S : Ω → ℝ) (lam : ℝ) :
    slackRadius μ S lam = (lam - ∫ ω, S ω ∂μ) + condGap μ S lam := by
  rw [slackRadius_def, condGap_def]
  ring

/-- Rearranged identity $r(S) - b(S) = \lambda - \mathbb{E}[S]$. -/
lemma slackRadius_sub_condGap (μ : Measure Ω) (S : Ω → ℝ) (lam : ℝ) :
    slackRadius μ S lam - condGap μ S lam = lam - ∫ ω, S ω ∂μ := by
  rw [slackRadius_def, condGap_def]
  ring

/-- Expression for `condExpBelow` as `(μ.real {S < lam})⁻¹ * ∫ ω in {S < lam}, S ω ∂μ`. -/
lemma condExpBelow_eq_inv_mul_setIntegral (μ : Measure Ω) (S : Ω → ℝ) (lam : ℝ) :
    condExpBelow μ S lam = (μ.real {ω | S ω < lam})⁻¹ * ∫ ω in {ω | S ω < lam}, S ω ∂μ := by
  rw [condExpBelow_def, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
    Measure.real_def, ENNReal.toReal_inv]

/-- Markov-type positivity: if `S` is integrable, and `𝔼[S] < lam`, then `μ {ω | S ω < lam} ≠ 0`
and `0 < μ.real {ω | S ω < lam}`. -/
lemma measure_lt_ne_zero_of_integral_lt {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Ω → ℝ} {lam : ℝ} (hS_int : Integrable S μ) (hlt : ∫ ω, S ω ∂μ < lam) :
    μ {ω | S ω < lam} ≠ 0 := by
  intro hzero
  have hge_ae : ∀ᵐ ω ∂μ, lam ≤ S ω := by
    rw [ae_iff]
    have hsub : {a | ¬ lam ≤ S a} = {ω | S ω < lam} := by
      ext ω
      simp
    rwa [hsub]
  have hle : lam ≤ ∫ ω, S ω ∂μ := by
    have hconst : Integrable (fun _ : Ω ↦ lam) μ := integrable_const lam
    simpa [integral_const] using integral_mono_ae hconst hS_int hge_ae
  linarith

/-- Real probability positivity variant of `measure_lt_ne_zero_of_integral_lt`. -/
lemma measureReal_lt_pos_of_integral_lt {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Ω → ℝ} {lam : ℝ} (hS_int : Integrable S μ) (hlt : ∫ ω, S ω ∂μ < lam) :
    0 < μ.real {ω | S ω < lam} := by
  have hne := measure_lt_ne_zero_of_integral_lt hS_int hlt
  exact ENNReal.toReal_pos hne (measure_ne_top μ _)

/-- Integrability of `S` under the conditional measure `μ[|s]`. -/
lemma integrable_cond {μ : Measure Ω} {S : Ω → ℝ}
    (hS : Integrable S μ) (s : Set Ω) :
    Integrable S μ[|s] := by
  by_cases h0 : μ s = 0
  · rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h0]
    exact integrable_zero_measure
  · rw [ProbabilityTheory.cond]
    exact hS.restrict.smul_measure (ENNReal.inv_ne_top.mpr h0)

/-- Whenever `μ {ω | S ω < lam} ≠ 0` and `S` is integrable on a probability space,
`slackRadius μ S lam > 0`. -/
theorem slackRadius_pos {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → ℝ} {lam : ℝ}
    (hS_int : Integrable S μ) (hne : μ {ω | S ω < lam} ≠ 0) :
    0 < slackRadius μ S lam := by
  have hprob : IsProbabilityMeasure μ[|{ω | S ω < lam}] :=
    ProbabilityTheory.cond_isProbabilityMeasure hne
  have hcond_int : Integrable S μ[|{ω | S ω < lam}] := integrable_cond hS_int _
  have hns : NullMeasurableSet {ω | S ω < lam} μ :=
    hS_int.aemeasurable.nullMeasurable measurableSet_Iio
  have hae : ∀ᵐ ω ∂μ[|{ω | S ω < lam}], S ω < lam := by
    filter_upwards [ProbabilityTheory.ae_cond_mem₀ hns] with ω hω
    exact hω
  have hdiff_nn : 0 ≤ᵐ[μ[|{ω | S ω < lam}]] fun ω ↦ lam - S ω := by
    filter_upwards [hae] with ω hω
    exact sub_nonneg.mpr hω.le
  have hdiff_int : Integrable (fun ω ↦ lam - S ω) μ[|{ω | S ω < lam}] :=
    (integrable_const lam).sub hcond_int
  have hdiff_nonneg : 0 ≤ ∫ ω, lam - S ω ∂μ[|{ω | S ω < lam}] :=
    integral_nonneg_of_ae hdiff_nn
  have hdiff_ne : ∫ ω, lam - S ω ∂μ[|{ω | S ω < lam}] ≠ 0 := by
    intro h0
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp h0
    have hfalse : ∀ᵐ _ω ∂μ[|{ω | S ω < lam}], False := by
      filter_upwards [hae, hae0] with ω hlt heq
      dsimp only [Pi.zero_apply] at heq
      linarith
    exact absurd (ae_iff.mp hfalse) (by simp)
  have hpos : 0 < ∫ ω, lam - S ω ∂μ[|{ω | S ω < lam}] :=
    lt_of_le_of_ne hdiff_nonneg (Ne.symm hdiff_ne)
  rw [integral_sub (integrable_const lam) hcond_int, integral_const, probReal_univ,
    one_smul] at hpos
  rwa [slackRadius_def, condExpBelow_def]

/-- If `S` is integrable with `∫ ω, S ω ∂μ ≤ lam` and `0 < μ {S < lam}`, then `0 ≤ condGap μ S lam`
(because on `{S ≥ lam}`, `S ≥ ∫ S`). -/
theorem condGap_nonneg {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → ℝ} {lam : ℝ}
    (hS_int : Integrable S μ) (hle : ∫ ω, S ω ∂μ ≤ lam)
    (hne : μ {ω | S ω < lam} ≠ 0) :
    0 ≤ condGap μ S lam := by
  have hs : NullMeasurableSet {ω | S ω < lam} μ :=
    hS_int.aemeasurable.nullMeasurable measurableSet_Iio
  set E := {ω | S ω < lam}
  have hE_pos : 0 < μ.real E := ENNReal.toReal_pos hne (measure_ne_top μ E)
  have hsplit : ∫ ω, S ω ∂μ = ∫ ω in E, S ω ∂μ + ∫ ω in Eᶜ, S ω ∂μ :=
    (integral_add_compl₀ hs hS_int).symm
  have hcompl_ge : (μ.real Eᶜ) * (∫ ω, S ω ∂μ) ≤ ∫ ω in Eᶜ, S ω ∂μ := by
    have hconst : IntegrableOn (fun _ : Ω ↦ ∫ ω, S ω ∂μ) Eᶜ μ :=
      integrableOn_const (hs := measure_ne_top μ Eᶜ)
    have hle_ae : ∀ᵐ ω ∂(μ.restrict Eᶜ), (∫ ω', S ω' ∂μ) ≤ S ω := by
      filter_upwards [ae_restrict_mem₀ hs.compl] with ω hω
      exact hle.trans (not_lt.mp hω)
    simpa [setIntegral_const, smul_eq_mul] using
      setIntegral_mono_ae_restrict hconst hS_int.integrableOn hle_ae
  have hmeas_sum : μ.real E + μ.real Eᶜ = 1 := by
    rw [measureReal_add_measureReal_compl₀ hs, probReal_univ]
  have hsum_eq : μ.real E * ∫ ω, S ω ∂μ + μ.real Eᶜ * ∫ ω, S ω ∂μ = ∫ ω, S ω ∂μ := by
    rw [← add_mul, hmeas_sum, one_mul]
  have hmul : ∫ ω in E, S ω ∂μ ≤ (μ.real E) * (∫ ω, S ω ∂μ) := by
    linarith
  rw [condGap_def, condExpBelow_eq_inv_mul_setIntegral]
  have hdiv : (μ.real E)⁻¹ * ∫ ω in E, S ω ∂μ ≤ ∫ ω, S ω ∂μ :=
    (inv_mul_le_iff₀ hE_pos).mpr hmul
  linarith

/-- If `0 ≤ᵐ[μ] S` and `μ {S < lam} ≠ 0`, then `0 ≤ condExpBelow μ S lam`
and therefore `condGap μ S lam ≤ ∫ ω, S ω ∂μ`. -/
theorem condGap_le_integral {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → ℝ} {lam : ℝ}
    (hS_nn : 0 ≤ᵐ[μ] S) (hne : μ {ω | S ω < lam} ≠ 0) :
    condGap μ S lam ≤ ∫ ω, S ω ∂μ := by
  have hprob : IsProbabilityMeasure μ[|{ω | S ω < lam}] :=
    ProbabilityTheory.cond_isProbabilityMeasure hne
  have hae : 0 ≤ᵐ[μ[|{ω | S ω < lam}]] S :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le hS_nn
  have hnonneg : 0 ≤ condExpBelow μ S lam := by
    rw [condExpBelow_def]
    exact integral_nonneg_of_ae hae
  rw [condGap_def]
  linarith

end ConditionalQuantities

/-! ### Bernoulli and finite-product inequalities -/

section Inequalities

/-- Bernoulli's inequality for fractional exponents `r ∈ [0, 1]`:
`(1 - y) ^ r ≤ 1 - r * y` for `0 ≤ r ≤ 1` and `y ≤ 1`. -/
lemma one_sub_mul_ge_one_sub_rpow {r y : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hy : y ≤ 1) :
    (1 - y) ^ r ≤ 1 - r * y := by
  have hs : -1 ≤ -y := by linarith
  simpa [sub_eq_add_neg, mul_neg] using rpow_one_add_le_one_add_mul_self hs hr0 hr1

/-- Bernoulli's inequality for exponents `r ≥ 1`:
`1 + r * x ≤ (1 + x) ^ r` for `1 ≤ r` and `-1 ≤ x`. -/
lemma one_add_rpow_ge_one_add_mul {r x : ℝ} (hr : 1 ≤ r) (hx : -1 ≤ x) :
    1 + r * x ≤ (1 + x) ^ r :=
  one_add_mul_self_le_rpow_one_add hx hr

/-- Monotonicity of `(1 - 1 / (b + δ)) ^ b` at the upper endpoint `b = n` when `δ ≥ 1`:
for `0 ≤ b ≤ n` with `0 < n` and `1 ≤ δ`,
`(1 - 1 / (n + δ)) ^ (n : ℝ) ≤ (1 - 1 / (b + δ)) ^ b`. -/
lemma one_sub_div_rpow_ge_end {δ b : ℝ} {n : ℕ} (hδ : 1 ≤ δ) (hb0 : 0 ≤ b)
    (hbn : b ≤ n) (hn : 0 < n) :
    (1 - 1 / ((n : ℝ) + δ)) ^ (n : ℝ) ≤ (1 - 1 / (b + δ)) ^ b := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnd_pos : 0 < (n : ℝ) + δ := by linarith
  have hnd_sub_pos : 0 < (n : ℝ) + δ - 1 := by linarith
  rcases eq_or_lt_of_le hb0 with rfl | hb_pos
  · simp only [Real.rpow_zero]
    refine Real.rpow_le_one ?_ ?_ (by positivity)
    · have : 1 / ((n : ℝ) + δ) ≤ 1 := div_le_one_of_le₀ (by linarith) hnd_pos.le
      linarith
    · have : 0 ≤ 1 / ((n : ℝ) + δ) := by positivity
      linarith
  · have hbd_sub_pos : 0 < b + δ - 1 := by linarith
    have hbd_pos : 0 < b + δ := by linarith
    have hexp : 1 ≤ (n : ℝ) / b := (one_le_div hb_pos).mpr hbn
    have hx_ge : (-1 : ℝ) ≤ 1 / ((n : ℝ) + δ - 1) := by
      linarith [div_nonneg zero_le_one hnd_sub_pos.le]
    have hbern := one_add_rpow_ge_one_add_mul hexp hx_ge
    have hrhs : 1 + 1 / (b + δ - 1) ≤ 1 + ((n : ℝ) / b) * (1 / ((n : ℝ) + δ - 1)) := by
      have hden_le : b + (δ - 1) * (b / (n : ℝ)) ≤ b + δ - 1 := by
        have h1 : b / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hbn
        have h2 : (δ - 1) * (b / (n : ℝ)) ≤ δ - 1 := mul_le_of_le_one_right (by linarith) h1
        linarith
      have hden_pos : 0 < b + (δ - 1) * (b / (n : ℝ)) := by
        have : 0 ≤ (δ - 1) * (b / (n : ℝ)) := by positivity
        linarith
      have hinv := one_div_le_one_div_of_le hden_pos hden_le
      have heq : ((n : ℝ) / b) * (1 / ((n : ℝ) + δ - 1)) = 1 / (b + (δ - 1) * (b / (n : ℝ))) := by
        field_simp [hb_pos.ne', hn_pos.ne', hnd_sub_pos.ne']
        ring
      rw [heq]
      linarith
    have hcomb : 1 + 1 / (b + δ - 1) ≤ (1 + 1 / ((n : ℝ) + δ - 1)) ^ ((n : ℝ) / b) :=
      hrhs.trans hbern
    have hinv_le : (1 + 1 / ((n : ℝ) + δ - 1)) ^ (-(n : ℝ) / b) ≤ (1 + 1 / (b + δ - 1))⁻¹ := by
      have hpos1 : 0 < 1 + 1 / (b + δ - 1) := by positivity
      have h1 := one_div_le_one_div_of_le hpos1 hcomb
      rw [one_div, one_div, ← Real.rpow_neg (by positivity)] at h1
      simpa [neg_div] using h1
    have hbase_n : (1 + 1 / ((n : ℝ) + δ - 1))⁻¹ = 1 - 1 / ((n : ℝ) + δ) := by
      field_simp [hnd_sub_pos.ne', hnd_pos.ne']
      ring
    have hbase_b : (1 + 1 / (b + δ - 1))⁻¹ = 1 - 1 / (b + δ) := by
      field_simp [hbd_sub_pos.ne', hbd_pos.ne']
      ring
    have hstep : (1 - 1 / ((n : ℝ) + δ)) ^ ((n : ℝ) / b) ≤ 1 - 1 / (b + δ) := by
      rw [← hbase_n, ← hbase_b]
      rw [← Real.rpow_neg_one (1 + 1 / ((n : ℝ) + δ - 1)),
        ← Real.rpow_mul (by positivity), neg_one_mul]
      simpa [neg_div] using hinv_le
    have hbase_nn : 0 ≤ 1 - 1 / ((n : ℝ) + δ) := by
      have hdiv_le : 1 / ((n : ℝ) + δ) ≤ 1 := div_le_one_of_le₀ (by linarith) hnd_pos.le
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) hstep hb_pos.le
    rw [← Real.rpow_mul hbase_nn, div_mul_cancel₀ _ hb_pos.ne'] at hpow
    exact hpow

/-- Finite-product Weierstrass lower bound: for `a i ∈ [0, 1]`,
`1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i)`. -/
lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    have hx_bounds := ha x (Finset.mem_insert_self x s)
    have hs_bounds : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1 :=
      fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have ihs := ih hs_bounds
    have h1x_nn : 0 ≤ 1 - a x := sub_nonneg.mpr hx_bounds.2
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hmul : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left ihs h1x_nn
    have hprod_nonneg : 0 ≤ a x * ∑ i ∈ s, a i :=
      mul_nonneg hx_bounds.1 (Finset.sum_nonneg fun i hi ↦ (hs_bounds i hi).1)
    linarith

end Inequalities

end Papers.arxiv_2610_10380
