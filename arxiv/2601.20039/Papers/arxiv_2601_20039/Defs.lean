module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedat Levi Alev, Uriya A. First,
   "Hypergraph Samplers: Typical and Worst Case Behavior", arXiv:2601.20039,
   https://arxiv.org/abs/2601.20039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.UniformOn

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Distributions.SetBernoulli
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Core Definitions, Hypergraph Duality, Bernoulli Subsets, and Elementary Inequalities

Shared definitions and foundational lemmas for Vedat Levi Alev and Uriya A. First,
*Hypergraph Samplers: Typical and Worst Case Behavior* (`arXiv:2601.20039`):

1. Hypergraph sets, parameters, duality, and handshaking (`confinedEdges`, `edgesWithHits`,
   `coveredVerts`, `avgUniformity`, `maxUniformity`, `avgDegree`, `maxDegree`, `sparsity`,
   `IsPosRegular`, `card_edges_div_card_verts_eq`).
2. Hit-count law `hitsLaw`, confinement probability `confinementProb`, normalized total variation
   distance `distTV`, samplers (`IsSampler`), Chernoff samplers (`IsChernoffSampler`), confiners
   (`IsConfiner`), dispersers (`IsDisperser`, `IsFuncDisperser`), confiner duality, the
   sampler-to-confiner bridge, and the confinement profile `f_kr`.
3. Finite Bernoulli subset weights and expectations (`bernoulliWeight`, `bernoulliExpectation`)
   bridged directly to Mathlib's `ProbabilityTheory.setBernoulli`.
4. Elementary real inequalities from §2.3 (`diff_trick`, `rpow_sub_rpow_le_mul`,
   `rpow_sub_rpow_le_div_exp`, `mul_lt_one_sub_rpow`, `one_sub_rpow_le_neg_log_mul`,
   `log_one_sub_gt`, `log_le_rpow_of_ge`).

## Main declarations

- `confinedEdges`, `edgesWithHits`, `coveredVerts`, `avgUniformity`, `maxUniformity`, `avgDegree`,
  `maxDegree`, `sparsity`, `IsPosRegular`, `card_edges_mul_avgUniformity_eq`,
  `card_edges_div_card_verts_eq`, `avgDegree_eq_sparsity_mul_avgUniformity`
- `hitsLaw`, `confinementProb`, `distTV`, `abs_measureReal_sub_le_distTV`, `IsSampler`,
  `IsChernoffSampler`, `IsConfiner`, `IsDisperser`, `isDisperser_iff_isConfiner`,
  `IsFuncDisperser`, `IsConfiner.dual`, `IsSampler.isConfiner`, `f_kr`, `f_kr_zero`, `f_kr_one`,
  `f_kr_one_k`
- `restrictFinset`, `bernoulliWeight`, `bernoulliExpectation`, `sum_bernoulliWeight_eq_one`,
  `sum_bernoulliWeight_filter_subset_disjoint`, `bernoulliExpectation_comp_sdiff`,
  `setBernoulli_real_eq_sum_bernoulliWeight`, `integral_setBernoulli_eq_bernoulliExpectation`
- `diff_trick`, `rpow_sub_rpow_le_mul`, `rpow_sub_rpow_le_mul_of_mem_Icc`,
  `rpow_sub_rpow_le_div_exp`, `mul_lt_one_sub_rpow`, `one_sub_rpow_le_neg_log_mul`,
  `log_one_sub_gt`, `log_le_rpow_of_ge`

## Source correspondence

`main.tex` (`arXiv:2601.20039`):
- `\label{eq:eps_sampler}`, `\label{eq:eps_confiner}` (§1.2):
  `IsSampler`, `IsChernoffSampler`, `IsConfiner`, `IsSampler.isConfiner`.
- §1.3.3 & `\label{apx:dispersers}`: `IsFuncDisperser`, `IsDisperser`, `isDisperser_iff_isConfiner`.
- `\label{subsec:hypergraphs}`, `\label{PR:conf_duality}` (§2.2):
  `confinedEdges`, `coveredVerts`, `avgUniformity`, `maxUniformity`, `avgDegree`, `maxDegree`,
  `sparsity`, `IsPosRegular`, `hitsLaw`, `card_edges_div_card_verts_eq`, `IsConfiner.dual`.
- `\label{LM:diff_trick}`, `\label{LM:log-vs-poly}` (§2.3): `diff_trick`,
  `rpow_sub_rpow_le_mul`, `rpow_sub_rpow_le_mul_of_mem_Icc`, `rpow_sub_rpow_le_div_exp`,
  `mul_lt_one_sub_rpow`, `one_sub_rpow_le_neg_log_mul`, `log_one_sub_gt`, `log_le_rpow_of_ge`.
- `\label{EQ:f-k-r-delta-dfn}` (§4, §6.1): `f_kr`, `f_kr_zero`, `f_kr_one`, `f_kr_one_k`.

-/

public section

namespace Papers.arxiv_2601_20039

open MeasureTheory ProbabilityTheory
open scoped Finset ENNReal

noncomputable section

/-! ### Section 1: Hypergraph sets, parameters, and handshaking -/

section HypergraphParams

variable {V E : Type*}

/-- The set `E_H(A) = {e ∈ H.edges | H.inc e ⊆ A}` of hyperedges of `H` confined to `A`. -/
def confinedEdges [DecidableEq V] (H : MultiHypergraph V E) (A : Finset V) : Finset E :=
  H.edges.filter (fun e ↦ H.inc e ⊆ A)

lemma confinedEdges_def [DecidableEq V] (H : MultiHypergraph V E) (A : Finset V) :
    confinedEdges H A = H.edges.filter (fun e ↦ H.inc e ⊆ A) := by rfl

/-- The set `E_r(A) = {e ∈ H.edges | #(H.inc e ∩ A) = r}` of hyperedges hitting `A` `r` times. -/
def edgesWithHits [DecidableEq V] (H : MultiHypergraph V E) (A : Finset V) (r : ℕ) : Finset E :=
  H.edges.filter (fun e ↦ #(H.inc e ∩ A) = r)

lemma edgesWithHits_def [DecidableEq V] (H : MultiHypergraph V E) (A : Finset V) (r : ℕ) :
    edgesWithHits H A r = H.edges.filter (fun e ↦ #(H.inc e ∩ A) = r) := by rfl

/-- The set `V_H(B) = ⋃ e ∈ B, H.inc e` of vertices covered by the edge subset `B`. -/
def coveredVerts [DecidableEq V] (H : MultiHypergraph V E) (B : Finset E) : Finset V :=
  B.biUnion H.inc

lemma coveredVerts_def [DecidableEq V] (H : MultiHypergraph V E) (B : Finset E) :
    coveredVerts H B = B.biUnion H.inc := by rfl

@[simp]
lemma mem_confinedEdges [DecidableEq V] {H : MultiHypergraph V E} {A : Finset V} {e : E} :
    e ∈ confinedEdges H A ↔ e ∈ H.edges ∧ H.inc e ⊆ A :=
  Finset.mem_filter

/-- Every confined hyperedge belongs to `H.edges`. -/
lemma confinedEdges_subset_edges [DecidableEq V] (H : MultiHypergraph V E) (A : Finset V) :
    confinedEdges H A ⊆ H.edges :=
  Finset.filter_subset _ _

/-- Confined hyperedges are monotone with respect to vertex-set inclusion. -/
lemma confinedEdges_mono [DecidableEq V] (H : MultiHypergraph V E) {A₁ A₂ : Finset V}
    (h : A₁ ⊆ A₂) : confinedEdges H A₁ ⊆ confinedEdges H A₂ := fun _ he ↦ by
  rw [mem_confinedEdges] at he ⊢; exact ⟨he.1, he.2.trans h⟩

@[simp]
lemma mem_edgesWithHits [DecidableEq V] {H : MultiHypergraph V E} {A : Finset V} {r : ℕ} {e : E} :
    e ∈ edgesWithHits H A r ↔ e ∈ H.edges ∧ #(H.inc e ∩ A) = r :=
  Finset.mem_filter

/-- Every hyperedge in `edgesWithHits H A r` belongs to `H.edges`. -/
lemma edgesWithHits_subset_edges [DecidableEq V] (H : MultiHypergraph V E) (A : Finset V)
    (r : ℕ) : edgesWithHits H A r ⊆ H.edges :=
  Finset.filter_subset _ _

@[simp]
lemma mem_coveredVerts [DecidableEq V] {H : MultiHypergraph V E} {B : Finset E} {v : V} :
    v ∈ coveredVerts H B ↔ ∃ e ∈ B, v ∈ H.inc e :=
  Finset.mem_biUnion

/-- Every vertex covered by a set of hyperedges lies in `H.verts`. -/
lemma coveredVerts_subset_verts [DecidableEq V] (H : MultiHypergraph V E) (B : Finset E) :
    coveredVerts H B ⊆ H.verts := fun _ hv ↦ by
  rcases mem_coveredVerts.mp hv with ⟨_, _, hve⟩; exact H.mem_verts_of_mem_inc hve

/-- Any edge subset `B ⊆ H.edges` is confined to the vertices it covers. -/
lemma subset_confinedEdges_coveredVerts [DecidableEq V] {H : MultiHypergraph V E} {B : Finset E}
    (hB : B ⊆ H.edges) : B ⊆ confinedEdges H (coveredVerts H B) := fun e he ↦
  mem_confinedEdges.mpr ⟨hB he, fun _ hv ↦ mem_coveredVerts.mpr ⟨e, he, hv⟩⟩

/-- Dual confined edges correspond to vertices not covered by the complementary edge set. -/
theorem confinedEdges_dual_eq_sdiff_coveredVerts [DecidableEq V] [DecidableEq E]
    (H : MultiHypergraph V E) (B : Finset E) :
    confinedEdges H.dual B = H.verts \ coveredVerts H (H.edges \ B) := by
  ext v
  simp only [mem_confinedEdges, MultiHypergraph.dual_edges, MultiHypergraph.dual_inc,
    Finset.mem_sdiff, mem_coveredVerts, Finset.subset_iff, MultiHypergraph.mem_incEdges_iff,
    not_exists, not_and]
  refine ⟨fun ⟨hv, hsub⟩ ↦ ⟨hv, fun e he hve ↦ he.2 (hsub ⟨he.1, hve⟩)⟩,
    fun ⟨hv, hncov⟩ ↦ ⟨hv, fun e ⟨he, hve⟩ ↦ by_contra fun heB ↦ hncov e ⟨he, heB⟩ hve⟩⟩

/-- Every edge outside `B` is confined to the vertices outside `confinedEdges H.dual B`. -/
theorem confinedEdges_sdiff_supset [DecidableEq V] [DecidableEq E]
    (H : MultiHypergraph V E) (B : Finset E) :
    H.edges \ B ⊆ confinedEdges H (H.verts \ confinedEdges H.dual B) := by
  intro e he
  rw [Finset.mem_sdiff] at he
  refine mem_confinedEdges.mpr ⟨he.1, fun v hv ↦ Finset.mem_sdiff.mpr ⟨H.inc_subset_verts he.1 hv,
    fun hvA ↦ he.2 ((mem_confinedEdges.mp hvA).2
      (MultiHypergraph.mem_incEdges_iff.mpr ⟨he.1, hv⟩))⟩⟩

/-- In a `k`-uniform hypergraph, edges hitting `A` `k` times are precisely those confined to `A`. -/
theorem edgesWithHits_eq_confinedEdges_of_isUniform [DecidableEq V] {H : MultiHypergraph V E}
    {k : ℕ} (hunif : H.IsUniform k) (A : Finset V) :
    edgesWithHits H A k = confinedEdges H A := by
  ext e
  simp only [mem_edgesWithHits, mem_confinedEdges]
  refine and_congr_right fun he ↦ ?_
  rw [← hunif e he]
  exact ⟨fun hc ↦ Finset.inter_eq_left.mp
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_left hc.ge),
    fun hs ↦ by rw [Finset.inter_eq_left.mpr hs]⟩

/-- The average uniformity `|E|⁻¹ ∑_{e ∈ E} |inc(e)|` of a multi-hypergraph `H`. -/
def avgUniformity (H : MultiHypergraph V E) : ℝ :=
  (∑ e ∈ H.edges, (#(H.inc e) : ℝ)) / (#H.edges : ℝ)

lemma avgUniformity_def (H : MultiHypergraph V E) :
    avgUniformity H = (∑ e ∈ H.edges, (#(H.inc e) : ℝ)) / (#H.edges : ℝ) := by rfl

/-- Average uniformity is nonnegative. -/
lemma avgUniformity_nonneg (H : MultiHypergraph V E) : 0 ≤ avgUniformity H :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The maximum hyperedge cardinality `max_{e ∈ E} |inc(e)|` of a multi-hypergraph `H`. -/
def maxUniformity (H : MultiHypergraph V E) : ℕ :=
  H.edges.sup (fun e ↦ #(H.inc e))

lemma maxUniformity_def (H : MultiHypergraph V E) :
    maxUniformity H = H.edges.sup (fun e ↦ #(H.inc e)) := by rfl

/-- The average vertex degree `|V|⁻¹ ∑_{v ∈ V} deg_H(v)` of a multi-hypergraph `H`. -/
def avgDegree (H : MultiHypergraph V E) : ℝ :=
  (∑ v ∈ H.verts, (H.degree v : ℝ)) / (#H.verts : ℝ)

lemma avgDegree_def (H : MultiHypergraph V E) :
    avgDegree H = (∑ v ∈ H.verts, (H.degree v : ℝ)) / (#H.verts : ℝ) := by rfl

/-- Average degree is nonnegative. -/
lemma avgDegree_nonneg (H : MultiHypergraph V E) : 0 ≤ avgDegree H :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The maximum vertex degree `max_{v ∈ V} deg_H(v)` of a multi-hypergraph `H`. -/
def maxDegree (H : MultiHypergraph V E) : ℕ :=
  H.verts.sup H.degree

lemma maxDegree_def (H : MultiHypergraph V E) : maxDegree H = H.verts.sup H.degree := by rfl

/-- The sparsity (edge-to-vertex ratio) `|E| / |V|` of a multi-hypergraph `H`. -/
def sparsity (H : MultiHypergraph V E) : ℝ :=
  (#H.edges : ℝ) / (#H.verts : ℝ)

lemma sparsity_def (H : MultiHypergraph V E) :
    sparsity H = (#H.edges : ℝ) / (#H.verts : ℝ) := by rfl

/-- Sparsity is nonnegative. -/
lemma sparsity_nonneg (H : MultiHypergraph V E) : 0 ≤ sparsity H :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Sparsity is positive when `H` has at least one vertex and one edge. -/
lemma sparsity_pos {H : MultiHypergraph V E} (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) :
    0 < sparsity H :=
  div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hE)) (Nat.cast_pos.mpr (Finset.card_pos.mpr hV))

/-- A multi-hypergraph is positively `d`-regular if `d > 0` and every vertex has degree `d`. -/
@[expose] def IsPosRegular (H : MultiHypergraph V E) (d : ℕ) : Prop :=
  0 < d ∧ H.IsRegular d

lemma isPosRegular_iff {H : MultiHypergraph V E} {d : ℕ} :
    IsPosRegular H d ↔ 0 < d ∧ H.IsRegular d := Iff.rfl

@[simp]
lemma avgUniformity_dual (H : MultiHypergraph V E) : avgUniformity H.dual = avgDegree H := by
  simp [avgUniformity, avgDegree, MultiHypergraph.degree_def]

@[simp]
lemma avgDegree_dual (H : MultiHypergraph V E) : avgDegree H.dual = avgUniformity H := by
  simp [avgDegree, avgUniformity]

@[simp]
lemma maxUniformity_dual (H : MultiHypergraph V E) : maxUniformity H.dual = maxDegree H := by rfl

@[simp]
lemma maxDegree_dual (H : MultiHypergraph V E) : maxDegree H.dual = maxUniformity H :=
  Finset.sup_congr rfl fun _ _ ↦ H.degree_dual _

/-- A `k`-uniform hypergraph with at least one edge has average uniformity `k`. -/
theorem avgUniformity_of_isUniform {H : MultiHypergraph V E} {k : ℕ}
    (hE : H.edges.Nonempty) (hunif : H.IsUniform k) : avgUniformity H = k := by
  have hne : (#H.edges : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hE)
  unfold avgUniformity
  rw [Finset.sum_congr rfl fun e he ↦ by rw [hunif e he], Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hne]

/-- A `d`-regular hypergraph with at least one vertex has average degree `d`. -/
theorem avgDegree_of_isRegular {H : MultiHypergraph V E} {d : ℕ}
    (hV : H.verts.Nonempty) (hreg : H.IsRegular d) : avgDegree H = d := by
  have hne : (#H.verts : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hV)
  unfold avgDegree
  rw [Finset.sum_congr rfl fun v hv ↦ by rw [hreg v hv], Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hne]

/-- Every vertex in `H.verts` has degree at most `maxDegree H`. -/
lemma degree_le_maxDegree {H : MultiHypergraph V E} {v : V} (hv : v ∈ H.verts) :
    H.degree v ≤ maxDegree H :=
  Finset.le_sup (f := H.degree) hv

/-- Every hyperedge in `H.edges` has cardinality at most `maxUniformity H`. -/
lemma card_inc_le_maxUniformity {H : MultiHypergraph V E} {e : E} (he : e ∈ H.edges) :
    #(H.inc e) ≤ maxUniformity H :=
  Finset.le_sup (f := fun e ↦ #(H.inc e)) he

/-- The average degree does not exceed the maximum degree. -/
theorem avgDegree_le_maxDegree (H : MultiHypergraph V E) : avgDegree H ≤ (maxDegree H : ℝ) := by
  by_cases hV : H.verts.Nonempty
  · have hpos : (0 : ℝ) < (#H.verts : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hV)
    rw [avgDegree, div_le_iff₀ hpos]
    calc ∑ v ∈ H.verts, (H.degree v : ℝ)
        ≤ ∑ _v ∈ H.verts, (maxDegree H : ℝ) :=
          Finset.sum_le_sum fun _ hv ↦ Nat.cast_le.mpr (degree_le_maxDegree hv)
      _ = (maxDegree H : ℝ) * (#H.verts : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · rw [Finset.not_nonempty_iff_eq_empty] at hV; simp [avgDegree, hV]

/-- The average uniformity does not exceed the maximum uniformity. -/
theorem avgUniformity_le_maxUniformity (H : MultiHypergraph V E) :
    avgUniformity H ≤ (maxUniformity H : ℝ) := by
  simpa using avgDegree_le_maxDegree H.dual

/-- Hypergraph handshaking identity: `|E| · avgUniformity H = |V| · avgDegree H`. -/
theorem card_edges_mul_avgUniformity_eq {H : MultiHypergraph V E}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) :
    (#H.edges : ℝ) * avgUniformity H = (#H.verts : ℝ) * avgDegree H := by
  have hVne : (#H.verts : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hV)
  have hEne : (#H.edges : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hE)
  rw [avgUniformity, avgDegree, mul_div_cancel₀ _ hEne, mul_div_cancel₀ _ hVne]
  exact_mod_cast H.sum_degree_eq_sum_card_inc.symm

/-- Edge-to-vertex ratio equals average degree divided by average uniformity. -/
theorem card_edges_div_card_verts_eq {H : MultiHypergraph V E}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) (hk : avgUniformity H ≠ 0) :
    (#H.edges : ℝ) / (#H.verts : ℝ) = avgDegree H / avgUniformity H := by
  have hVne : (#H.verts : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hV)
  rw [div_eq_div_iff hVne hk, card_edges_mul_avgUniformity_eq hV hE, mul_comm]

/-- Average degree equals sparsity times average uniformity. -/
theorem avgDegree_eq_sparsity_mul_avgUniformity {H : MultiHypergraph V E}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) :
    avgDegree H = sparsity H * avgUniformity H := by
  have hVne : (#H.verts : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hV)
  rw [sparsity, div_mul_eq_mul_div, card_edges_mul_avgUniformity_eq hV hE,
    mul_div_cancel_left₀ _ hVne]

end HypergraphParams

/-! ### Section 2: Hits law, TV distance, samplers, confiners, and dispersers -/

section SamplersConfiners

variable {V E : Type*}

/-- The distribution of `|e ∩ A|` for a uniformly random hyperedge `e ∈ H.edges`. -/
def hitsLaw [DecidableEq V] (H : MultiHypergraph V E) (A : Finset V) : Measure ℕ :=
  let _ : MeasurableSpace E := ⊤
  (ProbabilityTheory.uniformOn (H.edges : Set E)).map (fun e ↦ #(H.inc e ∩ A))

/-- When `H` has at least one edge, `hitsLaw H A` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_hitsLaw [DecidableEq V] (H : MultiHypergraph V E) (A : Finset V)
    (hE : H.edges.Nonempty) : IsProbabilityMeasure (hitsLaw H A) := by
  let _ : MeasurableSpace E := ⊤
  have hprob : IsProbabilityMeasure (ProbabilityTheory.uniformOn (H.edges : Set E)) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn' H.edges.finite_toSet hE trivial
  have hm : Measurable (fun e : E ↦ #(H.inc e ∩ A)) := fun _ _ ↦ trivial
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hprob

/-- Real probability that the hit count `|e ∩ A|` lies in a set `S ⊆ ℕ`. -/
theorem hitsLaw_real_apply [DecidableEq V] (H : MultiHypergraph V E) (A : Finset V) (S : Set ℕ)
    [DecidablePred (· ∈ S)] :
    (hitsLaw H A).real S =
      (#(H.edges.filter (fun e ↦ #(H.inc e ∩ A) ∈ S)) : ℝ) / (#H.edges : ℝ) := by
  let _ : MeasurableSpace E := ⊤
  have : MeasurableSingletonClass E := ⟨fun _ ↦ trivial⟩
  change ((ProbabilityTheory.uniformOn (H.edges : Set E)).map
    (fun e ↦ #(H.inc e ∩ A))).real S = _
  rw [Finset.measureReal_map_uniformOn_finset_apply H.edges _ .of_discrete]
  congr 1
  exact_mod_cast congrArg Finset.card (by ext e; simp)

/-- Real probability that a uniformly random hyperedge hits `A` exactly `r` times. -/
theorem hitsLaw_real_singleton [DecidableEq V] (H : MultiHypergraph V E) (A : Finset V) (r : ℕ) :
    (hitsLaw H A).real {r} = (#(edgesWithHits H A r) : ℝ) / (#H.edges : ℝ) := by
  simpa [edgesWithHits] using hitsLaw_real_apply H A ({r} : Set ℕ)

/-- The confinement probability `|E_H(A)| / |E|` of a vertex subset `A` in `H`. -/
def confinementProb [DecidableEq V] (H : MultiHypergraph V E) (A : Finset V) : ℝ :=
  (#(confinedEdges H A) : ℝ) / (#H.edges : ℝ)

lemma confinementProb_def [DecidableEq V] (H : MultiHypergraph V E) (A : Finset V) :
    confinementProb H A = (#(confinedEdges H A) : ℝ) / (#H.edges : ℝ) := by rfl

/-- Confinement probability is nonnegative. -/
lemma confinementProb_nonneg [DecidableEq V] (H : MultiHypergraph V E) (A : Finset V) :
    0 ≤ confinementProb H A := by
  unfold confinementProb; positivity

/-- Confinement probability is at most `1`. -/
lemma confinementProb_le_one [DecidableEq V] (H : MultiHypergraph V E) (A : Finset V) :
    confinementProb H A ≤ 1 := by
  unfold confinementProb
  by_cases hE : H.edges.Nonempty
  · rw [div_le_one (Nat.cast_pos.mpr (Finset.card_pos.mpr hE))]
    exact Nat.cast_le.mpr (Finset.card_le_card (confinedEdges_subset_edges H A))
  · rw [Finset.not_nonempty_iff_eq_empty] at hE; simp [hE]

/-- Confinement probability is monotone in the vertex subset. -/
lemma confinementProb_mono [DecidableEq V] (H : MultiHypergraph V E) {A₁ A₂ : Finset V}
    (h : A₁ ⊆ A₂) : confinementProb H A₁ ≤ confinementProb H A₂ :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (confinedEdges_mono H h)))
    (Nat.cast_nonneg _)

/-- In a `k`-uniform hypergraph, the probability of `k` hits in `A` equals `confinementProb H A`. -/
theorem hitsLaw_real_singleton_of_isUniform [DecidableEq V] {H : MultiHypergraph V E} {k : ℕ}
    (hunif : H.IsUniform k) (A : Finset V) :
    (hitsLaw H A).real {k} = confinementProb H A := by
  rw [hitsLaw_real_singleton, edgesWithHits_eq_confinedEdges_of_isUniform hunif A, confinementProb]

/-- Normalized total variation distance `½ tvDist μ ν` between measures on `ℕ`, taking values in
`[0, 1]` on probability measures. -/
def distTV (μ ν : Measure ℕ) : ℝ :=
  (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν

lemma distTV_def (μ ν : Measure ℕ) :
    distTV μ ν = (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν := by rfl

/-- Normalized total variation distance is nonnegative. -/
lemma distTV_nonneg (μ ν : Measure ℕ) : 0 ≤ distTV μ ν :=
  mul_nonneg (by norm_num) MeasureTheory.tvDist_nonneg

/-- Normalized total variation distance from a measure to itself is zero. -/
@[simp]
lemma distTV_self (μ : Measure ℕ) : distTV μ μ = 0 := by simp [distTV]

/-- Normalized total variation distance is symmetric. -/
lemma distTV_symm (μ ν : Measure ℕ) : distTV μ ν = distTV ν μ := by
  rw [distTV, distTV, MeasureTheory.tvDist_comm]

/-- Triangle inequality for normalized total variation distance. -/
lemma distTV_triangle (μ ν ξ : Measure ℕ) [IsFiniteMeasure ν] :
    distTV μ ξ ≤ distTV μ ν + distTV ν ξ := by
  rw [distTV, distTV, distTV, ← mul_add]
  exact mul_le_mul_of_nonneg_left (MeasureTheory.tvDist_triangle μ ν ξ) (by norm_num)

/-- Normalized total variation distance on `ℕ` equals half the `ℓ¹` sum of singleton differences. -/
theorem distTV_eq_half_tsum (μ ν : Measure ℕ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    distTV μ ν = (1 / 2 : ℝ) * ∑' j : ℕ, |μ.real {j} - ν.real {j}| := by
  rw [distTV, MeasureTheory.tvDist_eq_tsum_abs_singleton]

/-- For probability measures on `ℕ`, the probability difference on any event `S` is bounded by
`distTV μ ν`. -/
theorem abs_measureReal_sub_le_distTV (μ ν : Measure ℕ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (S : Set ℕ) :
    |μ.real S - ν.real S| ≤ distTV μ ν := by
  have hle : ∀ (μ₁ μ₂ : Measure ℕ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      μ₁.real S - μ₂.real S ≤ distTV μ₁ μ₂ := by
    intro μ₁ μ₂ _ _
    have h2 : MeasureTheory.etvDist μ₁ μ₂ ≤ 2 * ENNReal.ofReal (distTV μ₁ μ₂) := by
      have htv : MeasureTheory.tvDist μ₁ μ₂ = 2 * distTV μ₁ μ₂ := by unfold distTV; ring
      rw [← MeasureTheory.ofReal_tvDist μ₁ μ₂, htv, ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have hS : μ₁ S ≤ μ₂ S + ENNReal.ofReal (distTV μ₁ μ₂) :=
      (MeasureTheory.etvDist_le_two_mul_iff (by simp)).mp h2 S .of_discrete
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hS
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (distTV_nonneg _ _)] at hreal
    simp only [Measure.real] at *
    linarith
  exact abs_sub_le_iff.mpr ⟨hle μ ν, by rw [distTV_symm]; exact hle ν μ⟩

/-- A hypergraph `H` is an `(ε, p)`-sampler (for uniformity `k`) if every `⌊p · |V|⌋`-element
subset `A ⊆ H.verts` satisfies `distTV (hitsLaw H A) (binomial k p) ≤ ε`. -/
@[expose] def IsSampler [DecidableEq V] (H : MultiHypergraph V E) (k : ℕ) (ε : ℝ)
    (p : unitInterval) : Prop :=
  ∀ A : Finset V, A ⊆ H.verts → #A = Nat.floor ((p : ℝ) * (#H.verts : ℝ)) →
    distTV (hitsLaw H A) (ProbabilityTheory.binomial k p) ≤ ε

lemma isSampler_iff [DecidableEq V] {H : MultiHypergraph V E} {k : ℕ} {ε : ℝ} {p : unitInterval} :
    IsSampler H k ε p ↔
      ∀ A : Finset V, A ⊆ H.verts → #A = Nat.floor ((p : ℝ) * (#H.verts : ℝ)) →
        distTV (hitsLaw H A) (ProbabilityTheory.binomial k p) ≤ ε := Iff.rfl

/-- A hypergraph `H` is an `(ε, p)`-Chernoff sampler (for uniformity `k`) if for every `η ∈ (0, 1]`
and every `⌊p · |V|⌋`-element subset `A ⊆ H.verts`,
`P[|N_H(A) - p k| ≥ k η] ≤ 2 exp(-2 k η²) + ε`. -/
@[expose] def IsChernoffSampler [DecidableEq V] (H : MultiHypergraph V E) (k : ℕ) (ε p : ℝ) :
    Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ A : Finset V, A ⊆ H.verts → #A = Nat.floor (p * (#H.verts : ℝ)) →
      (hitsLaw H A).real {j : ℕ | (k : ℝ) * η ≤ |(j : ℝ) - p * (k : ℝ)|} ≤
        2 * Real.exp (-2 * (k : ℝ) * η ^ 2) + ε

lemma isChernoffSampler_iff [DecidableEq V] {H : MultiHypergraph V E} {k : ℕ} {ε p : ℝ} :
    IsChernoffSampler H k ε p ↔
      ∀ η : ℝ, 0 < η → η ≤ 1 →
        ∀ A : Finset V, A ⊆ H.verts → #A = Nat.floor (p * (#H.verts : ℝ)) →
          (hitsLaw H A).real {j : ℕ | (k : ℝ) * η ≤ |(j : ℝ) - p * (k : ℝ)|} ≤
            2 * Real.exp (-2 * (k : ℝ) * η ^ 2) + ε := Iff.rfl

/-- A hypergraph `H` is an `(ε, p)`-confiner if every `⌊p · |V|⌋`-element subset `A ⊆ H.verts` has
confinement probability at most `ε`. -/
@[expose] def IsConfiner [DecidableEq V] (H : MultiHypergraph V E) (ε p : ℝ) : Prop :=
  ∀ A : Finset V, A ⊆ H.verts → #A = Nat.floor (p * (#H.verts : ℝ)) →
    confinementProb H A ≤ ε

lemma isConfiner_iff [DecidableEq V] {H : MultiHypergraph V E} {ε p : ℝ} :
    IsConfiner H ε p ↔
      ∀ A : Finset V, A ⊆ H.verts → #A = Nat.floor (p * (#H.verts : ℝ)) →
        confinementProb H A ≤ ε := Iff.rfl

/-- A hypergraph `H` is a `(K, ε)`-disperser if every vertex subset of size at least `K` touches
strictly more than `(1 - ε) |E|` hyperedges. -/
@[expose] def IsDisperser [DecidableEq V] (H : MultiHypergraph V E) (K : ℕ) (ε : ℝ) : Prop :=
  ∀ A : Finset V, A ⊆ H.verts → K ≤ #A →
    (1 - ε) * (#H.edges : ℝ) < (#(H.edges.filter (fun e ↦ (H.inc e ∩ A).Nonempty)) : ℝ)

lemma isDisperser_iff [DecidableEq V] {H : MultiHypergraph V E} {K : ℕ} {ε : ℝ} :
    IsDisperser H K ε ↔
      ∀ A : Finset V, A ⊆ H.verts → K ≤ #A →
        (1 - ε) * (#H.edges : ℝ) <
          (#(H.edges.filter (fun e ↦ (H.inc e ∩ A).Nonempty)) : ℝ) := Iff.rfl

/-- A Boolean function `F : {0, 1}^n × {0, 1}^d → {0, 1}^m` is a `(k, ε)`-disperser if every
`2^k`-element subset `A ⊆ {0, 1}^n` has `|F(A × {0, 1}^d)| ≥ 2^m (1 - ε)`. -/
@[expose] def IsFuncDisperser {n d m : ℕ}
    (F : (Fin n → Bool) × (Fin d → Bool) → (Fin m → Bool)) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ A : Finset (Fin n → Bool), #A = 2 ^ k →
    (2 : ℝ) ^ m * (1 - ε) ≤ #((A ×ˢ (Finset.univ : Finset (Fin d → Bool))).image F)

lemma isFuncDisperser_iff {n d m : ℕ}
    {F : (Fin n → Bool) × (Fin d → Bool) → (Fin m → Bool)} {k : ℕ} {ε : ℝ} :
    IsFuncDisperser F k ε ↔
      ∀ A : Finset (Fin n → Bool), #A = 2 ^ k →
        (2 : ℝ) ^ m * (1 - ε) ≤
          #((A ×ˢ (Finset.univ : Finset (Fin d → Bool))).image F) := Iff.rfl

private lemma exists_between_card_eq {A U : Finset V} {m : ℕ}
    (hAU : A ⊆ U) (hAm : #A ≤ m) (hmU : m ≤ #U) :
    ∃ B : Finset V, A ⊆ B ∧ B ⊆ U ∧ #B = m := by
  classical
  have hle : m - #A ≤ #(U \ A) := by rw [Finset.card_sdiff_of_subset hAU]; omega
  obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hle
  refine ⟨A ∪ C, Finset.subset_union_left,
    Finset.union_subset hAU (hCsub.trans Finset.sdiff_subset), ?_⟩
  have hdisj : Disjoint A C :=
    Finset.disjoint_of_subset_right hCsub Finset.disjoint_sdiff
  rw [Finset.card_union_of_disjoint hdisj, hCcard]; omega

private lemma card_touching_add_confined [DecidableEq V] (H : MultiHypergraph V E) (A : Finset V) :
    #(H.edges.filter (fun e ↦ (H.inc e ∩ A).Nonempty)) +
      #(confinedEdges H (H.verts \ A)) = #H.edges := by
  have hcompl : confinedEdges H (H.verts \ A) =
      H.edges.filter (fun e ↦ ¬ (H.inc e ∩ A).Nonempty) := by
    ext e
    simp only [mem_confinedEdges, Finset.mem_filter, Finset.subset_iff, Finset.mem_sdiff,
      Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem, Finset.mem_inter,
      not_and]
    exact and_congr_right fun he ↦
      ⟨fun h v hv ↦ (h hv).2, fun h v hv ↦ ⟨H.inc_subset_verts he hv, h v hv⟩⟩
  rw [hcompl]
  exact Finset.card_filter_add_card_filter_not (s := H.edges) (p := fun e ↦ (H.inc e ∩ A).Nonempty)

private lemma floor_one_sub_div_mul (n K : ℕ) (hn : 0 < n) (hK : K ≤ n) :
    Nat.floor ((1 - (K : ℝ) / (n : ℝ)) * (n : ℝ)) = n - K := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have heq : (1 - (K : ℝ) / (n : ℝ)) * (n : ℝ) = ((n - K : ℕ) : ℝ) := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hn', Nat.cast_sub hK]
  rw [heq, Nat.floor_natCast]

private lemma sub_floor_eq_ceil_one_sub {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    n - Nat.floor (p * (n : ℝ)) = Nat.ceil ((1 - p) * (n : ℝ)) := by
  have hle : Nat.floor (p * (n : ℝ)) ≤ n :=
    Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  refine le_antisymm ?_ ?_
  · rw [Nat.sub_le_iff_le_add]
    have hlt : (n : ℝ) < (Nat.ceil ((1 - p) * (n : ℝ)) : ℝ) +
        (Nat.floor (p * (n : ℝ)) : ℝ) + 1 := by
      linarith [Nat.lt_floor_add_one (p * (n : ℝ)), Nat.le_ceil ((1 - p) * (n : ℝ))]
    have hnat : n < Nat.ceil ((1 - p) * (n : ℝ)) + Nat.floor (p * (n : ℝ)) + 1 := by
      exact_mod_cast hlt
    omega
  · rw [Nat.ceil_le, Nat.cast_sub hle]
    linarith [Nat.floor_le (mul_nonneg hp0 (Nat.cast_nonneg n))]

/-- A `(K, ε)`-disperser is equivalent to being an `(ε', 1 - K / |V|)`-confiner for some
`ε' < ε`. -/
theorem isDisperser_iff_isConfiner [DecidableEq V] {H : MultiHypergraph V E} {K : ℕ} {ε : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) (hK : K ≤ #H.verts) :
    IsDisperser H K ε ↔
      ∃ ε' < ε, IsConfiner H ε' (1 - (K : ℝ) / (#H.verts : ℝ)) := by
  have hEpos : (0 : ℝ) < (#H.edges : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  have hfl := floor_one_sub_div_mul #H.verts K (Finset.card_pos.mpr hV) hK
  constructor
  · intro hdisp
    let S : Finset (Finset V) := H.verts.powersetCard (#H.verts - K)
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq (Nat.sub_le #H.verts K)
    obtain ⟨B₀, hB₀, hmax⟩ := S.exists_max_image (confinementProb H)
      ⟨B, Finset.mem_powersetCard.mpr ⟨hBsub, hBcard⟩⟩
    refine ⟨confinementProb H B₀, ?_, fun C hCsub hCcard ↦
      hmax C (Finset.mem_powersetCard.mpr ⟨hCsub, hfl ▸ hCcard⟩)⟩
    rw [Finset.mem_powersetCard] at hB₀
    have hlt := hdisp (H.verts \ B₀) Finset.sdiff_subset
      (by rw [Finset.card_sdiff_of_subset hB₀.1, hB₀.2]; omega)
    have hsum : (#(H.edges.filter (fun e ↦ (H.inc e ∩ (H.verts \ B₀)).Nonempty)) : ℝ) +
        (#(confinedEdges H B₀) : ℝ) = (#H.edges : ℝ) := by
      exact_mod_cast
        (Finset.sdiff_sdiff_eq_self hB₀.1) ▸ card_touching_add_confined H (H.verts \ B₀)
    rw [confinementProb, div_lt_iff₀ hEpos]; linarith
  · rintro ⟨ε', hε', hconf⟩ A hAsub hAcard
    have hBcard : #(H.verts \ A) ≤ #H.verts - K := by rw [Finset.card_sdiff_of_subset hAsub]; omega
    obtain ⟨B, hAB, hBsub, hB_eq⟩ :=
      exists_between_card_eq (Finset.sdiff_subset (s := H.verts) (t := A)) hBcard (Nat.sub_le _ _)
    have hconf_lt : (#(confinedEdges H (H.verts \ A)) : ℝ) < ε * (#H.edges : ℝ) := by
      have := ((confinementProb_mono H hAB).trans (hconf B hBsub (hfl.symm ▸ hB_eq))).trans_lt hε'
      rwa [confinementProb, div_lt_iff₀ hEpos] at this
    have hsum : (#(H.edges.filter (fun e ↦ (H.inc e ∩ A).Nonempty)) : ℝ) +
        (#(confinedEdges H (H.verts \ A)) : ℝ) = (#H.edges : ℝ) := by
      exact_mod_cast card_touching_add_confined H A
    linarith

/-- Every `(K, ε)`-disperser is an `(ε, 1 - K / |V|)`-confiner. -/
theorem IsDisperser.isConfiner [DecidableEq V] {H : MultiHypergraph V E} {K : ℕ} {ε : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) (hK : K ≤ #H.verts)
    (hdisp : IsDisperser H K ε) : IsConfiner H ε (1 - (K : ℝ) / (#H.verts : ℝ)) := by
  obtain ⟨ε', hε', hconf⟩ := (isDisperser_iff_isConfiner hV hE hK).mp hdisp
  exact fun A hAsub hAcard ↦ (hconf A hAsub hAcard).trans hε'.le

/-- Every `(⌈(1 - p) |V|⌉, ε)`-disperser is an `(ε, p)`-confiner for `p ∈ [0, 1]`. -/
theorem IsDisperser.isConfiner_of_ceil [DecidableEq V] {H : MultiHypergraph V E} {ε p : ℝ}
    (hE : H.edges.Nonempty) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hdisp : IsDisperser H (Nat.ceil ((1 - p) * (#H.verts : ℝ))) ε) : IsConfiner H ε p := by
  have hEpos : (0 : ℝ) < (#H.edges : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  intro A hAsub hAcard
  have hlt := hdisp (H.verts \ A) Finset.sdiff_subset
    (by rw [Finset.card_sdiff_of_subset hAsub, hAcard, sub_floor_eq_ceil_one_sub hp0 hp1])
  have hsum : (#(H.edges.filter (fun e ↦ (H.inc e ∩ (H.verts \ A)).Nonempty)) : ℝ) +
      (#(confinedEdges H A) : ℝ) = (#H.edges : ℝ) := by
    exact_mod_cast (Finset.sdiff_sdiff_eq_self hAsub) ▸ card_touching_add_confined H (H.verts \ A)
  rw [confinementProb, div_le_iff₀ hEpos]; linarith

/-- Every `(ε, p)`-confiner is a `(⌈(1 - p) |V|⌉, ε')`-disperser for any `ε' > ε` and `p ≤ 1`. -/
theorem IsConfiner.isDisperser [DecidableEq V] {H : MultiHypergraph V E} {ε ε' p : ℝ}
    (hE : H.edges.Nonempty) (hp1 : p ≤ 1) (hε : ε < ε') (hconf : IsConfiner H ε p) :
    IsDisperser H (Nat.ceil ((1 - p) * (#H.verts : ℝ))) ε' := by
  have hEpos : (0 : ℝ) < (#H.edges : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  intro A hAsub hAcard
  by_cases hp0 : 0 ≤ p
  · have hfl_le : Nat.floor (p * (#H.verts : ℝ)) ≤ #H.verts :=
      Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) #H.verts])
    have hcomp_le : #(H.verts \ A) ≤ Nat.floor (p * (#H.verts : ℝ)) := by
      have := sub_floor_eq_ceil_one_sub (n := #H.verts) hp0 hp1
      rw [Finset.card_sdiff_of_subset hAsub]; omega
    obtain ⟨B, hAB, hBsub, hBcard⟩ :=
      exists_between_card_eq (Finset.sdiff_subset (s := H.verts) (t := A)) hcomp_le hfl_le
    have hlt : confinementProb H (H.verts \ A) < ε' :=
      ((confinementProb_mono H hAB).trans (hconf B hBsub hBcard)).trans_lt hε
    rw [confinementProb, div_lt_iff₀ hEpos] at hlt
    have hsum : (#(H.edges.filter (fun e ↦ (H.inc e ∩ A).Nonempty)) : ℝ) +
        (#(confinedEdges H (H.verts \ A)) : ℝ) = (#H.edges : ℝ) := by
      exact_mod_cast card_touching_add_confined H A
    linarith
  · push Not at hp0
    by_cases hV : H.verts.Nonempty
    · have hVpos : (0 : ℝ) < (#H.verts : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hV)
      have hgt : (#H.verts : ℝ) < (Nat.ceil ((1 - p) * (#H.verts : ℝ)) : ℝ) :=
        lt_of_lt_of_le (by nlinarith) (Nat.le_ceil _)
      have hnat : #H.verts < Nat.ceil ((1 - p) * (#H.verts : ℝ)) := by exact_mod_cast hgt
      have hA_le : #A ≤ #H.verts := Finset.card_le_card hAsub
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hV
      have hAemp : A = ∅ := Finset.subset_empty.mp (hV ▸ hAsub)
      have hconf0 : confinementProb H ∅ ≤ ε := hconf ∅ (Finset.empty_subset _) (by simp [hV])
      rw [confinementProb, div_le_iff₀ hEpos] at hconf0
      have hsum : (#(H.edges.filter (fun e ↦ (H.inc e ∩ A).Nonempty)) : ℝ) +
          (#(confinedEdges H ∅) : ℝ) = (#H.edges : ℝ) := by
        have hsd : H.verts \ A = ∅ := by simp [hV, hAemp]
        exact_mod_cast hsd ▸ card_touching_add_confined H A
      nlinarith

/-- Confiner duality: if `H` is an `(ε, p)`-confiner, then `H.dual` is a `(1 - p, 1 - ε')`-confiner
for every `ε < ε' ≤ 1` and `p ≤ 1`. -/
theorem IsConfiner.dual [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E} {ε ε' p : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) (hp1 : p ≤ 1) (hε : ε < ε') (hε'1 : ε' ≤ 1)
    (hconf : IsConfiner H ε p) : IsConfiner H.dual (1 - p) (1 - ε') := by
  have hVpos : (0 : ℝ) < (#H.verts : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hV)
  have hEpos : (0 : ℝ) < (#H.edges : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  intro B hBsub hBcard
  rw [MultiHypergraph.dual_verts] at hBsub hBcard
  have hBle : (#B : ℝ) ≤ (1 - ε') * (#H.edges : ℝ) :=
    hBcard ▸ Nat.floor_le (mul_nonneg (sub_nonneg.mpr hε'1) (Nat.cast_nonneg _))
  have hEsdiff : ε * (#H.edges : ℝ) < (#(H.edges \ B) : ℝ) := by
    rw [Finset.card_sdiff_of_subset hBsub, Nat.cast_sub (Finset.card_le_card hBsub)]; nlinarith
  set A : Finset V := confinedEdges H.dual B
  have hAsub : A ⊆ H.verts := confinedEdges_subset_edges H.dual B
  rw [confinementProb, MultiHypergraph.dual_edges, div_le_iff₀ hVpos]
  by_contra hgt
  push Not at hgt
  have hVsdiff_lt : (#(H.verts \ A) : ℝ) < p * (#H.verts : ℝ) := by
    rw [Finset.card_sdiff_of_subset hAsub, Nat.cast_sub (Finset.card_le_card hAsub)]; linarith
  have hfl_le : Nat.floor (p * (#H.verts : ℝ)) ≤ #H.verts := Nat.floor_le_of_le (by nlinarith)
  obtain ⟨A', hAA', hA'sub, hA'card⟩ :=
    exists_between_card_eq (Finset.sdiff_subset (s := H.verts) (t := A))
      (Nat.le_floor hVsdiff_lt.le) hfl_le
  have hEsub : H.edges \ B ⊆ confinedEdges H A' :=
    (confinedEdges_sdiff_supset H B).trans (confinedEdges_mono H hAA')
  have hprob : ε < confinementProb H A' := by
    rw [confinementProb, lt_div_iff₀ hEpos]
    exact hEsdiff.trans_le (Nat.cast_le.mpr (Finset.card_le_card hEsub))
  linarith [hconf A' hA'sub hA'card]

/-- Every `k`-uniform `(ε, p)`-sampler is a `(p^k + ε, p)`-confiner. -/
theorem IsSampler.isConfiner [DecidableEq V] {H : MultiHypergraph V E} {k : ℕ} {ε : ℝ}
    {p : unitInterval} (hE : H.edges.Nonempty) (hunif : H.IsUniform k)
    (hsamp : IsSampler H k ε p) : IsConfiner H ((p : ℝ) ^ k + ε) (p : ℝ) := by
  intro A hAsub hAcard
  have : IsProbabilityMeasure (hitsLaw H A) := isProbabilityMeasure_hitsLaw H A hE
  have htv := abs_measureReal_sub_le_distTV (hitsLaw H A) (ProbabilityTheory.binomial k p) {k}
  rw [hitsLaw_real_singleton_of_isUniform hunif A, ProbabilityTheory.binomial_real_self] at htv
  linarith [(le_abs_self _).trans (htv.trans (hsamp A hAsub hAcard))]

/-- The confinement lower-bound profile function
`f_{k, r}(x) = 1 - (1 - x)^(1/(r k)) + (1 - x)^(1/(r k)) (1 - (1 - x)^((r k - 1)/(r k)))^k`. -/
def f_kr (k r x : ℝ) : ℝ :=
  1 - (1 - x) ^ (1 / (r * k)) +
    (1 - x) ^ (1 / (r * k)) * (1 - (1 - x) ^ ((r * k - 1) / (r * k))) ^ k

lemma f_kr_def (k r x : ℝ) :
    f_kr k r x = 1 - (1 - x) ^ (1 / (r * k)) +
      (1 - x) ^ (1 / (r * k)) * (1 - (1 - x) ^ ((r * k - 1) / (r * k))) ^ k := by rfl

/-- At `x = 0`, `f_kr k r 0 = 0` for `k ≠ 0`. -/
theorem f_kr_zero {k r : ℝ} (hk : k ≠ 0) : f_kr k r 0 = 0 := by
  simp [f_kr, Real.zero_rpow hk]

/-- At `x = 1`, `f_kr k r 1 = 1` for `k ≠ 0` and `r ≠ 0`. -/
theorem f_kr_one {k r : ℝ} (hk : k ≠ 0) (hr : r ≠ 0) : f_kr k r 1 = 1 := by
  have hrk : 1 / (r * k) ≠ 0 := one_div_ne_zero (mul_ne_zero hr hk)
  rw [f_kr]
  simp only [sub_self, Real.zero_rpow hrk, sub_zero, zero_mul, add_zero]

/-- For `k = 1`, `r > 0`, and `x ∈ [0, 1]`, `f_kr 1 r x = x`. -/
theorem f_kr_one_k {r x : ℝ} (hr : 0 < r) (hx : x ∈ Set.Icc (0 : ℝ) 1) : f_kr 1 r x = x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · exact f_kr_one one_ne_zero hr.ne'
  · have hpos : 0 < 1 - x := sub_pos.mpr hx1
    unfold f_kr
    rw [mul_one, Real.rpow_one, mul_sub, mul_one, ← Real.rpow_add hpos]
    have hexp : 1 / r + (r - 1) / r = 1 := by rw [← add_div, add_sub_cancel, div_self hr.ne']
    rw [hexp, Real.rpow_one]; ring

end SamplersConfiners

/-! ### Section 3: Bernoulli random subsets and `setBernoulli` bridge -/

section BernoulliSubsets

variable {α : Type*}

/-- The finite subset `{x ∈ S | x ∈ B}` obtained by intersecting a `Finset α` with a `Set α`. -/
def restrictFinset (S : Finset α) (B : Set α) : Finset α :=
  @Finset.filter α (· ∈ B) (Classical.decPred _) S

@[simp]
lemma mem_restrictFinset {S : Finset α} {B : Set α} {x : α} :
    x ∈ restrictFinset S B ↔ x ∈ S ∧ x ∈ B :=
  @Finset.mem_filter α (· ∈ B) (Classical.decPred _) S x

/-- `restrictFinset S B` is always a subset of `S`. -/
lemma restrictFinset_subset (S : Finset α) (B : Set α) : restrictFinset S B ⊆ S :=
  fun _ hx ↦ (mem_restrictFinset.mp hx).1

@[simp]
lemma restrictFinset_coe (S : Finset α) {T : Finset α} (hT : T ⊆ S) :
    restrictFinset S (T : Set α) = T := by
  ext x; simp only [mem_restrictFinset, Finset.mem_coe]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hT h, h⟩⟩

/-- The `γ`-Bernoulli probability weight `γ^|B| (1 - γ)^(|S| - |B|)` of a subset `B ⊆ S`. -/
def bernoulliWeight (S : Finset α) (γ : ℝ) (B : Finset α) : ℝ :=
  γ ^ #B * (1 - γ) ^ (#S - #B)

lemma bernoulliWeight_def (S : Finset α) (γ : ℝ) (B : Finset α) :
    bernoulliWeight S γ B = γ ^ #B * (1 - γ) ^ (#S - #B) := by rfl

/-- The expectation of `f : Finset α → ℝ` over a `γ`-Bernoulli random subset of `S`. -/
def bernoulliExpectation (S : Finset α) (γ : ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ B ∈ S.powerset, bernoulliWeight S γ B * f B

lemma bernoulliExpectation_def (S : Finset α) (γ : ℝ) (f : Finset α → ℝ) :
    bernoulliExpectation S γ f = ∑ B ∈ S.powerset, bernoulliWeight S γ B * f B := by rfl

/-- Bernoulli subset weights are nonnegative for `γ ∈ [0, 1]`. -/
lemma bernoulliWeight_nonneg {S B : Finset α} {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ bernoulliWeight S γ B :=
  mul_nonneg (pow_nonneg hγ.1 _) (pow_nonneg (sub_nonneg.mpr hγ.2) _)

/-- The Bernoulli weights over all subsets of `S` sum to `1`. -/
theorem sum_bernoulliWeight_eq_one (S : Finset α) (γ : ℝ) :
    ∑ B ∈ S.powerset, bernoulliWeight S γ B = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [bernoulliWeight]
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hcard_ins : #(insert a s) = #s + 1 := Finset.card_insert_of_notMem ha
      have h1 : ∑ B ∈ s.powerset, bernoulliWeight (insert a s) γ B =
          (1 - γ) * ∑ B ∈ s.powerset, bernoulliWeight s γ B := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB ↦ ?_
        have hBle : #B ≤ #s := Finset.card_le_card (Finset.mem_powerset.mp hB)
        rw [bernoulliWeight, bernoulliWeight, hcard_ins, Nat.sub_add_comm hBle, pow_succ]; ring
      have h2 : ∑ B ∈ s.powerset.image (insert a), bernoulliWeight (insert a s) γ B =
          γ * ∑ B ∈ s.powerset, bernoulliWeight s γ B := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun B hB ↦ ?_
          have haB : a ∉ B := fun h ↦ ha (Finset.mem_powerset.mp hB h)
          rw [bernoulliWeight, bernoulliWeight, hcard_ins, Finset.card_insert_of_notMem haB,
            Nat.add_sub_add_right, pow_succ]; ring
        · intro B₁ hB₁ B₂ hB₂ heq
          have ha₁ : a ∉ B₁ := fun h ↦ ha (Finset.mem_powerset.mp hB₁ h)
          have ha₂ : a ∉ B₂ := fun h ↦ ha (Finset.mem_powerset.mp hB₂ h)
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using
            congrArg (fun T ↦ T.erase a) heq
      rw [h1, h2, ih]; ring
    · rw [Finset.disjoint_left]
      intro B hBs hBimg
      rcases Finset.mem_image.mp hBimg with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hBs (Finset.mem_insert_self a T))

/-- The Bernoulli expectation of a constant function is that constant. -/
lemma bernoulliExpectation_const (S : Finset α) (γ c : ℝ) :
    bernoulliExpectation S γ (fun _ ↦ c) = c := by
  rw [bernoulliExpectation_def, ← Finset.sum_mul, sum_bernoulliWeight_eq_one, one_mul]

/-- Additivity of `bernoulliExpectation`. -/
lemma bernoulliExpectation_add (S : Finset α) (γ : ℝ) (f g : Finset α → ℝ) :
    bernoulliExpectation S γ (fun B ↦ f B + g B) =
      bernoulliExpectation S γ f + bernoulliExpectation S γ g := by
  simp only [bernoulliExpectation_def, mul_add, Finset.sum_add_distrib]

/-- Subtractivity of `bernoulliExpectation`. -/
lemma bernoulliExpectation_sub (S : Finset α) (γ : ℝ) (f g : Finset α → ℝ) :
    bernoulliExpectation S γ (fun B ↦ f B - g B) =
      bernoulliExpectation S γ f - bernoulliExpectation S γ g := by
  simp only [bernoulliExpectation_def, mul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `bernoulliExpectation`. -/
lemma bernoulliExpectation_mul_left (S : Finset α) (γ c : ℝ) (f : Finset α → ℝ) :
    bernoulliExpectation S γ (fun B ↦ c * f B) = c * bernoulliExpectation S γ f := by
  rw [bernoulliExpectation_def, bernoulliExpectation_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linearity of `bernoulliExpectation` over finite sums. -/
lemma bernoulliExpectation_sum {ι : Type*} (S : Finset α) (γ : ℝ) (t : Finset ι)
    (f : ι → Finset α → ℝ) :
    bernoulliExpectation S γ (fun B ↦ ∑ i ∈ t, f i B) =
      ∑ i ∈ t, bernoulliExpectation S γ (f i) := by
  simp only [bernoulliExpectation_def, Finset.mul_sum]
  exact Finset.sum_comm

/-- Monotonicity of `bernoulliExpectation` for `γ ∈ [0, 1]`. -/
lemma bernoulliExpectation_mono {S : Finset α} {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {f g : Finset α → ℝ} (hfg : ∀ B ∈ S.powerset, f B ≤ g B) :
    bernoulliExpectation S γ f ≤ bernoulliExpectation S γ g :=
  Finset.sum_le_sum fun B hB ↦ mul_le_mul_of_nonneg_left (hfg B hB) (bernoulliWeight_nonneg hγ)

/-- Nonnegativity of `bernoulliExpectation` for `γ ∈ [0, 1]`. -/
lemma bernoulliExpectation_nonneg {S : Finset α} {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {f : Finset α → ℝ} (hf : ∀ B ∈ S.powerset, 0 ≤ f B) :
    0 ≤ bernoulliExpectation S γ f :=
  Finset.sum_nonneg fun B hB ↦ mul_nonneg (bernoulliWeight_nonneg hγ) (hf B hB)

/-- Expectation of a `0`/`1` indicator equals the sum of Bernoulli weights over matching subsets. -/
lemma bernoulliExpectation_indicator (S : Finset α) (γ : ℝ) (P : Finset α → Prop)
    [DecidablePred P] :
    bernoulliExpectation S γ (fun B ↦ if P B then (1 : ℝ) else 0) =
      ∑ B ∈ S.powerset.filter P, bernoulliWeight S γ B := by
  simp only [bernoulliExpectation_def, mul_ite, mul_one, mul_zero, Finset.sum_filter]

/-- Cylinder weight sum: for disjoint `A, C ⊆ S`, the total Bernoulli weight of subsets `B ⊆ S`
containing `A` and disjoint from `C` equals `γ^|A| (1 - γ)^|C|`. -/
theorem sum_bernoulliWeight_filter_subset_disjoint [DecidableEq α] {S A C : Finset α}
    (hA : A ⊆ S) (hC : C ⊆ S) (hAC : Disjoint A C) (γ : ℝ) :
    ∑ B ∈ S.powerset.filter (fun B ↦ A ⊆ B ∧ Disjoint C B), bernoulliWeight S γ B =
      γ ^ #A * (1 - γ) ^ #C := by
  let R : Finset α := S \ (A ∪ C)
  have hScard : #S = #A + #C + #R := by
    have h1 : #R + #(A ∪ C) = #S := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hA hC)
    rw [Finset.card_union_of_disjoint hAC] at h1; omega
  have hbij : ∑ B ∈ S.powerset.filter (fun B ↦ A ⊆ B ∧ Disjoint C B), bernoulliWeight S γ B =
      ∑ D ∈ R.powerset, bernoulliWeight S γ (A ∪ D) := by
    symm
    refine Finset.sum_nbij (fun D ↦ A ∪ D) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro D hD
      rw [Finset.mem_powerset] at hD
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset hA (hD.trans Finset.sdiff_subset)), Finset.subset_union_left,
        Finset.disjoint_union_right.mpr ⟨hAC.symm, Finset.disjoint_of_subset_right hD
          (Finset.disjoint_sdiff.mono_left Finset.subset_union_right)⟩⟩
    · intro D₁ hD₁ D₂ hD₂ heq
      rw [Finset.mem_coe, Finset.mem_powerset] at hD₁ hD₂
      have hd₁ : Disjoint A D₁ := Finset.disjoint_of_subset_right hD₁
        (Finset.disjoint_sdiff.mono_left Finset.subset_union_left)
      have hd₂ : Disjoint A D₂ := Finset.disjoint_of_subset_right hD₂
        (Finset.disjoint_sdiff.mono_left Finset.subset_union_left)
      simpa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] using
        congrArg (fun T ↦ T \ A) heq
    · intro B hB
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hB
      refine ⟨B \ A, Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun x hx ↦ ?_),
        Finset.union_sdiff_of_subset hB.2.1⟩
      rw [Finset.mem_sdiff] at hx ⊢
      refine ⟨hB.1 hx.1, fun hxu ↦ ?_⟩
      rcases Finset.mem_union.mp hxu with hxA | hxC
      · exact hx.2 hxA
      · exact Finset.disjoint_left.mp hB.2.2 hxC hx.1
  rw [hbij]
  have hterm : ∀ D ∈ R.powerset,
      bernoulliWeight S γ (A ∪ D) = γ ^ #A * (1 - γ) ^ #C * bernoulliWeight R γ D := by
    intro D hD
    rw [Finset.mem_powerset] at hD
    have hd : Disjoint A D := Finset.disjoint_of_subset_right hD
      (Finset.disjoint_sdiff.mono_left Finset.subset_union_left)
    have hDle : #D ≤ #R := Finset.card_le_card hD
    have hsub : #S - #(A ∪ D) = #C + (#R - #D) := by
      rw [Finset.card_union_of_disjoint hd, hScard]; omega
    rw [bernoulliWeight, bernoulliWeight, hsub, Finset.card_union_of_disjoint hd, pow_add, pow_add]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_bernoulliWeight_eq_one, mul_one]

/-- Total Bernoulli weight of subsets `B ⊆ S` containing `A ⊆ S` equals `γ^|A|`. -/
theorem sum_bernoulliWeight_filter_subset [DecidableEq α] {S A : Finset α} (hA : A ⊆ S) (γ : ℝ) :
    ∑ B ∈ S.powerset.filter (fun B ↦ A ⊆ B), bernoulliWeight S γ B = γ ^ #A := by
  simpa using sum_bernoulliWeight_filter_subset_disjoint hA (Finset.empty_subset S)
    (Finset.disjoint_empty_right A) γ

/-- Total Bernoulli weight of subsets `B ⊆ S` disjoint from `C ⊆ S` equals `(1 - γ)^|C|`. -/
theorem sum_bernoulliWeight_filter_disjoint [DecidableEq α] {S C : Finset α} (hC : C ⊆ S) (γ : ℝ) :
    ∑ B ∈ S.powerset.filter (fun B ↦ Disjoint C B), bernoulliWeight S γ B = (1 - γ) ^ #C := by
  simpa using sum_bernoulliWeight_filter_subset_disjoint (Finset.empty_subset S) hC
    (Finset.disjoint_empty_left C) γ

/-- Complementation duality for `bernoulliExpectation`: replacing `B` by `S \ B` swaps `γ` and
`1 - γ`. -/
theorem bernoulliExpectation_comp_sdiff [DecidableEq α] (S : Finset α) (γ : ℝ)
    (f : Finset α → ℝ) :
    bernoulliExpectation S γ (fun B ↦ f (S \ B)) = bernoulliExpectation S (1 - γ) f := by
  unfold bernoulliExpectation
  refine Finset.sum_nbij (fun B ↦ S \ B) (fun _ _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
    ?_ ?_ ?_
  · intro B₁ hB₁ B₂ hB₂ heq
    simpa [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hB₁),
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hB₂)] using congrArg (fun T ↦ S \ T) heq
  · intro B hB
    rw [Finset.mem_coe, Finset.mem_powerset] at hB
    exact ⟨S \ B, Finset.mem_coe.mpr (Finset.mem_powerset.mpr Finset.sdiff_subset),
      Finset.sdiff_sdiff_eq_self hB⟩
  · intro B hB
    rw [Finset.mem_powerset] at hB
    have hBle : #B ≤ #S := Finset.card_le_card hB
    have hsdiff_card : #(S \ B) = #S - #B := Finset.card_sdiff_of_subset hB
    have hrem : #S - #(S \ B) = #B := by omega
    rw [bernoulliWeight, bernoulliWeight, hrem, hsdiff_card, sub_sub_cancel]; ring

private lemma setOfPred_preimage_restrictFinset (S T : Finset α) (hT : T ⊆ S) :
    (fun p : α → Prop ↦ {i | p i}) ⁻¹' {B : Set α | restrictFinset S B = T} =
      (S : Set α).pi (fun x ↦ {b : Prop | b ↔ x ∈ T}) := by
  ext p
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.ext_iff, mem_restrictFinset, Set.mem_pi,
    Finset.mem_coe]
  exact ⟨fun h x hxS ↦ ⟨fun hp ↦ (h x).mp ⟨hxS, hp⟩, fun hxT ↦ ((h x).mpr hxT).2⟩,
    fun h x ↦ ⟨fun ⟨hxS, hp⟩ ↦ (h x hxS).mp hp, fun hxT ↦ ⟨hT hxT, (h x (hT hxT)).mpr hxT⟩⟩⟩

private lemma measurableSet_preimage_restrictFinset (S T : Finset α) (hT : T ⊆ S) :
    MeasurableSet {B : Set α | restrictFinset S B = T} := by
  rw [← (MeasurableEquiv.setOfPred (α := α)).measurableSet_preimage]
  change MeasurableSet ((fun p : α → Prop ↦ {i | p i}) ⁻¹' {B : Set α | restrictFinset S B = T})
  rw [setOfPred_preimage_restrictFinset S T hT]
  exact MeasurableSet.pi S.countable_toSet fun _ _ ↦ .of_discrete

private lemma setBernoulli_real_preimage_restrictFinset (S : Finset α) (γ : unitInterval)
    {T : Finset α} (hT : T ⊆ S) :
    (ProbabilityTheory.setBernoulli (S : Set α) γ).real
      {B : Set α | restrictFinset S B = T} = bernoulliWeight S (γ : ℝ) T := by
  classical
  have hmeas : (ProbabilityTheory.setBernoulli (S : Set α) γ)
      {B : Set α | restrictFinset S B = T} =
      (unitInterval.toNNReal γ : ℝ≥0∞) ^ #T *
        (unitInterval.toNNReal (unitInterval.symm γ) : ℝ≥0∞) ^ (#S - #T) := by
    rw [ProbabilityTheory.setBernoulli_apply', setOfPred_preimage_restrictFinset S T hT,
      Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
    have hfac : ∀ x ∈ S,
        ProbabilityTheory.bernoulliMeasure (x ∈ (S : Set α)) False γ {b : Prop | b ↔ x ∈ T} =
          if x ∈ T then (unitInterval.toNNReal γ : ℝ≥0∞)
          else (unitInterval.toNNReal (unitInterval.symm γ) : ℝ≥0∞) := by
      intro x hxS
      rw [ProbabilityTheory.bernoulliMeasure_apply γ .of_discrete]
      by_cases hxT : x ∈ T <;> simp [hxS, hxT]
    rw [Finset.prod_congr rfl hfac, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hT]
    have hcompl : S.filter (fun x ↦ x ∉ T) = S \ T := by ext x; simp [Finset.mem_sdiff]
    rw [hcompl, Finset.card_sdiff_of_subset hT]
  rw [measureReal_def, hmeas, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    bernoulliWeight]
  simp

private lemma comp_restrictFinset_eq_sum_indicator (S : Finset α) (f : Finset α → ℝ) :
    (fun B : Set α ↦ f (restrictFinset S B)) =
      fun B ↦ ∑ T ∈ S.powerset,
        ({B' : Set α | restrictFinset S B' = T}).indicator (fun _ ↦ f T) B := by
  ext B
  rw [Finset.sum_eq_single (restrictFinset S B)]
  · simp
  · intro T _ hne; simp [Set.indicator_of_notMem, Ne.symm hne]
  · intro hnot; exact (hnot (Finset.mem_powerset.mpr (restrictFinset_subset S B))).elim

/-- Real probability under `ProbabilityTheory.setBernoulli (S : Set α) γ` of an event depending
on `restrictFinset S B` equals the sum of `bernoulliWeight` over matching subsets of `S`. -/
theorem setBernoulli_real_eq_sum_bernoulliWeight (S : Finset α) (γ : unitInterval)
    (P : Finset α → Prop) [DecidablePred P] :
    (ProbabilityTheory.setBernoulli (S : Set α) γ).real
      {B : Set α | P (restrictFinset S B)} =
      ∑ T ∈ S.powerset.filter P, bernoulliWeight S (γ : ℝ) T := by
  have hunion : {B : Set α | P (restrictFinset S B)} =
      ⋃ T ∈ S.powerset.filter P, {B : Set α | restrictFinset S B = T} := by
    ext B
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun hP ↦ ⟨restrictFinset S B, ⟨restrictFinset_subset S B, hP⟩, rfl⟩,
      fun ⟨_, ⟨_, hP⟩, hEq⟩ ↦ hEq ▸ hP⟩
  rw [hunion, measureReal_biUnion_finset]
  · exact Finset.sum_congr rfl fun T hT ↦
      setBernoulli_real_preimage_restrictFinset S γ
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)
  · intro T₁ _ T₂ _ hne
    rw [Function.onFun, Set.disjoint_left]; exact fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  · exact fun T hT ↦ measurableSet_preimage_restrictFinset S T
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)

/-- Any real-valued function depending only on `restrictFinset S B` is integrable against
`ProbabilityTheory.setBernoulli (S : Set α) γ`. -/
theorem integrable_comp_restrictFinset_setBernoulli (S : Finset α) (γ : unitInterval)
    (f : Finset α → ℝ) :
    Integrable (fun B ↦ f (restrictFinset S B))
      (ProbabilityTheory.setBernoulli (S : Set α) γ) := by
  rw [comp_restrictFinset_eq_sum_indicator S f]
  exact integrable_finsetSum S.powerset fun T hT ↦
    (integrable_const (f T)).indicator
      (measurableSet_preimage_restrictFinset S T (Finset.mem_powerset.mp hT))

/-- Bridge between Mathlib's `ProbabilityTheory.setBernoulli` and `bernoulliExpectation`:
the Bochner integral of `B ↦ f (restrictFinset S B)` equals `bernoulliExpectation S γ f`. -/
theorem integral_setBernoulli_eq_bernoulliExpectation (S : Finset α) (γ : unitInterval)
    (f : Finset α → ℝ) :
    ∫ B, f (restrictFinset S B) ∂ProbabilityTheory.setBernoulli (S : Set α) γ =
      bernoulliExpectation S (γ : ℝ) f := by
  rw [comp_restrictFinset_eq_sum_indicator S f, integral_finsetSum S.powerset]
  · unfold bernoulliExpectation
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hTsub : T ⊆ S := Finset.mem_powerset.mp hT
    rw [integral_indicator_const _ (measurableSet_preimage_restrictFinset S T hTsub),
      smul_eq_mul, setBernoulli_real_preimage_restrictFinset S γ hTsub]
  · exact fun T hT ↦ (integrable_const (f T)).indicator
      (measurableSet_preimage_restrictFinset S T (Finset.mem_powerset.mp hT))

end BernoulliSubsets

/-! ### Section 4: Elementary real inequalities -/

section ElementaryInequalities

/-- Mean-value increment bound: if `A ≤ deriv f t ≤ B` on `(x, y)` and `f` is continuous on
`[x, y]` and differentiable on `(x, y)`, then `A (y - x) ≤ f y - f x ≤ B (y - x)`. -/
theorem diff_trick {f : ℝ → ℝ} {x y A B : ℝ} (hxy : x ≤ y)
    (hcont : ContinuousOn f (Set.Icc x y))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo x y))
    (hA : ∀ t ∈ Set.Ioo x y, A ≤ deriv f t)
    (hB : ∀ t ∈ Set.Ioo x y, deriv f t ≤ B) :
    A * (y - x) ≤ f y - f x ∧ f y - f x ≤ B * (y - x) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt hcont hdiff
    have hpos : 0 < y - x := sub_pos.mpr hlt
    exact ⟨(le_div_iff₀ hpos).mp (hslope ▸ hA c hc), (div_le_iff₀ hpos).mp (hslope ▸ hB c hc)⟩

/-- For `0 ≤ x ≤ y` and `k ≥ 1` or `k = 0`, `y^k - x^k ≤ k y^(k - 1) (y - x)`. -/
theorem rpow_sub_rpow_le_mul {x y k : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hk : 1 ≤ k ∨ k = 0) :
    y ^ k - x ^ k ≤ k * y ^ (k - 1) * (y - x) := by
  rcases hk with hk1 | rfl
  · have hk0 : 0 ≤ k := by linarith
    have hderiv : ∀ t ∈ Set.Ioo x y, HasDerivAt (fun t : ℝ ↦ t ^ k) (k * t ^ (k - 1)) t :=
      fun t ht ↦ by
        simpa using Real.hasDerivAt_rpow_const (p := k) (Or.inl (lt_of_le_of_lt hx ht.1).ne')
    refine (diff_trick hxy (Real.continuous_rpow_const hk0).continuousOn
      (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hderiv t ht).deriv]
        exact mul_nonneg hk0 (Real.rpow_nonneg (hx.trans ht.1.le) _))
      (fun t ht ↦ by
        rw [(hderiv t ht).deriv]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hx.trans ht.1.le) ht.2.le (by linarith)) hk0)).2
  · simp

/-- For `0 ≤ x ≤ y ≤ 1` and `k ≥ 1` or `k = 0`, `y^k - x^k ≤ k (y - x)`. -/
theorem rpow_sub_rpow_le_mul_of_mem_Icc {x y k : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (hk : 1 ≤ k ∨ k = 0) : y ^ k - x ^ k ≤ k * (y - x) := by
  have h1 := rpow_sub_rpow_le_mul hx hxy hk
  rcases hk with hk1 | rfl
  · have hyk : y ^ (k - 1) ≤ 1 := Real.rpow_le_one (hx.trans hxy) hy (by linarith)
    have hcoef : k * y ^ (k - 1) ≤ k := by nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hxy))
  · simp

/-- For `0 < x ≤ y`, `x < 1`, and `0 < k ≤ 1`, `y^k - x^k ≤ (y - x) / (e · x · (1 - x))`. -/
theorem rpow_sub_rpow_le_div_exp {x y k : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hx1 : x < 1)
    (hk0 : 0 < k) (hk1 : k ≤ 1) :
    y ^ k - x ^ k ≤ (y - x) / (Real.exp 1 * x * (1 - x)) := by
  have hderiv : ∀ t ∈ Set.Ioo x y, HasDerivAt (fun t : ℝ ↦ t ^ k) (k * t ^ (k - 1)) t :=
    fun t ht ↦ by simpa using Real.hasDerivAt_rpow_const (p := k) (Or.inl (hx0.trans ht.1).ne')
  have hstep1 : y ^ k - x ^ k ≤ k * x ^ (k - 1) * (y - x) :=
    (diff_trick hxy (Real.continuous_rpow_const hk0.le).continuousOn
      (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hderiv t ht).deriv]
        exact mul_nonneg hk0.le (Real.rpow_nonneg (hx0.le.trans ht.1.le) _))
      (fun t ht ↦ by
        rw [(hderiv t ht).deriv]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hx0 ht.1.le (by linarith)) hk0.le)).2
  have hneg_log_ge : 1 - x ≤ -Real.log x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have hexp_bd : k * (-Real.log x) * Real.exp (k * Real.log x) ≤ (Real.exp 1)⁻¹ := by
    have h1 : k * (-Real.log x) ≤ Real.exp (k * (-Real.log x) - 1) := by
      linarith [Real.add_one_le_exp (k * (-Real.log x) - 1)]
    calc k * (-Real.log x) * Real.exp (k * Real.log x)
        ≤ Real.exp (k * (-Real.log x) - 1) * Real.exp (k * Real.log x) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
      _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hkx : k * x ^ k ≤ 1 / (Real.exp 1 * (1 - x)) := by
    rw [Real.rpow_def_of_pos hx0, mul_comm (Real.log x) k,
      le_div_iff₀ (mul_pos (Real.exp_pos 1) (sub_pos.mpr hx1))]
    have h2 : k * Real.exp (k * Real.log x) * (1 - x) ≤ (Real.exp 1)⁻¹ :=
      (mul_le_mul_of_nonneg_left hneg_log_ge (mul_nonneg hk0.le (Real.exp_pos _).le)).trans
        (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le
    rw [mul_inv_cancel₀ (Real.exp_pos 1).ne'] at h3
    linarith
  have hcoef : k * x ^ (k - 1) ≤ 1 / (Real.exp 1 * x * (1 - x)) := by
    rw [Real.rpow_sub hx0, Real.rpow_one, mul_div_assoc', div_le_iff₀ hx0]
    exact hkx.trans_eq (by field_simp [hx0.ne', (sub_pos.mpr hx1).ne', (Real.exp_pos 1).ne'])
  calc y ^ k - x ^ k ≤ k * x ^ (k - 1) * (y - x) := hstep1
    _ ≤ 1 / (Real.exp 1 * x * (1 - x)) * (y - x) :=
      mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hxy)
    _ = (y - x) / (Real.exp 1 * x * (1 - x)) := by rw [one_div_mul_eq_div]

/-- Strict Bernoulli-type inequality: for `x, t ∈ (0, 1)`, `t x < 1 - (1 - t)^x`. -/
theorem mul_lt_one_sub_rpow {x t : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    t * x < 1 - (1 - t) ^ x := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hne : (0 : ℝ) ≠ Real.log (1 - t) := (Real.log_neg h1t (by linarith)).ne'
  have hconv := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log (1 - t)))
    hne (sub_pos.mpr hx1) hx0 (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, Real.exp_log h1t] at hconv
  rw [Real.rpow_def_of_pos h1t, mul_comm (Real.log (1 - t)) x]; linarith

/-- Logarithmic upper bound: for `t < 1` and any `x : ℝ`, `1 - (1 - t)^x ≤ -log (1 - t) * x`. -/
theorem one_sub_rpow_le_neg_log_mul {x t : ℝ} (ht1 : t < 1) :
    1 - (1 - t) ^ x ≤ -Real.log (1 - t) * x := by
  rw [Real.rpow_def_of_pos (sub_pos.mpr ht1)]
  linarith [Real.add_one_le_exp (Real.log (1 - t) * x)]

/-- Second-order lower bound on `log (1 - x)`: for `x ∈ (0, 1)`,
`(-x + x² / 2) / (1 - x) < log (1 - x)`. -/
theorem log_one_sub_gt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (-x + x ^ 2 / 2) / (1 - x) < Real.log (1 - x) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 - t) - (-t + t ^ 2 / 2) / (1 - t)
  have h1t : ∀ t ∈ Set.Icc (0 : ℝ) x, 1 - t ≠ 0 := fun t ht ↦ by linarith [ht.2]
  have hcont : ContinuousOn g (Set.Icc 0 x) :=
    (ContinuousOn.log (continuous_const.sub continuous_id).continuousOn h1t).sub
      (ContinuousOn.div (continuous_id.neg.add ((continuous_pow 2).div_const 2)).continuousOn
        (continuous_const.sub continuous_id).continuousOn h1t)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) x, HasDerivAt g (t ^ 2 / (2 * (1 - t) ^ 2)) t := by
    intro t ht
    have hne : 1 - t ≠ 0 := by linarith [ht.2]
    have hden : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1 / (1 - t)) t := hden.log hne
    have hnum : HasDerivAt (fun s : ℝ ↦ -s + s ^ 2 / 2) (-1 + t) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (2 * t ^ 1 / 2) t :=
        (hasDerivAt_pow 2 t).div_const 2
      have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id' t).neg
      convert hneg.add hsq using 1; ring
    convert hlog.sub (hnum.div hden hne) using 1
    field_simp [hne]; ring
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hx0 hcont
    (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
  rw [(hderiv c hc).deriv] at hslope
  have hc0 : 0 < c := hc.1
  have h1c : 0 < 1 - c := by linarith [hc.2]
  have hc_pos : 0 < c ^ 2 / (2 * (1 - c) ^ 2) := by positivity
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero] at hslope
  have hgx : 0 < g x := (div_pos_iff_of_pos_right hx0).mp (hslope ▸ hc_pos)
  simpa [g, sub_pos] using hgx

/-- Polynomial domination of the logarithm: for `a > 0` and `x ≥ (2 / a)^(2 / a)`,
`log x ≤ x^a`. -/
theorem log_le_rpow_of_ge {a x : ℝ} (ha : 0 < a) (hx : (2 / a) ^ (2 / a) ≤ x) :
    Real.log x ≤ x ^ a := by
  have h2a : 0 < 2 / a := div_pos two_pos ha
  have hpow_pos : 0 < (2 / a) ^ (2 / a) := Real.rpow_pos_of_pos h2a _
  have hx_pos : 0 < x := hpow_pos.trans_le hx
  have hle_half : 2 / a ≤ x ^ (a / 2) := by
    have h1 := Real.rpow_le_rpow hpow_pos.le hx (by positivity : 0 ≤ a / 2)
    rw [← Real.rpow_mul h2a.le, show 2 / a * (a / 2) = 1 by field_simp [ha.ne'],
      Real.rpow_one] at h1
    exact h1
  have hlog : a / 2 * Real.log x ≤ x ^ (a / 2) := by
    rw [← Real.log_rpow hx_pos]
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (a / 2))]
  calc Real.log x = (2 / a) * (a / 2 * Real.log x) := by field_simp [ha.ne']
    _ ≤ (2 / a) * x ^ (a / 2) := mul_le_mul_of_nonneg_left hlog h2a.le
    _ ≤ x ^ (a / 2) * x ^ (a / 2) :=
      mul_le_mul_of_nonneg_right hle_half (Real.rpow_pos_of_pos hx_pos _).le
    _ = x ^ a := by rw [← Real.rpow_add hx_pos]; ring_nf

end ElementaryInequalities

end

end Papers.arxiv_2601_20039
