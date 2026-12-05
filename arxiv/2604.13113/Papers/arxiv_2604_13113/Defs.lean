module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duaa Abdullah, "Degree Variance and the
   Fuzzy Sigma Index in Fuzzy Graphs", arXiv:2604.13113 (v1), https://arxiv.org/abs/2604.13113.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.FuzzyOperations
public import PaperLib.Combinatorics.TopologicalIndex.Sigma

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions for the Fuzzy Sigma Index and Extremal Fuzzy Degrees

Paper-specific definitions and basic API (under standard Lean axioms) for Duaa Abdullah,
*"Degree Variance and the Fuzzy Sigma Index in Fuzzy Graphs"* (`arXiv:2604.13113v1`):

1. **Fuzzy sigma indices**:
   - `fuzzySigmaIndex`: degree population variance
     $\sigma^*(\Gamma) = \frac{1}{|V|}\sum_{v \in V} (d_\Gamma(v) - \lambda(\Gamma))^2$.
   - `edgeSumFuzzySigmaIndex`: edge-weighted quadratic degree
     difference $\frac{1}{2}\sum_{u,v \in V} \mu(u,v)(d_\Gamma(u) - d_\Gamma(v))^2$,
     coinciding with `SimpleGraph.sigmaIndex` on crisp graphs.
   - `weightedFuzzySigmaIndex`: vertex-membership-weighted
     degree variance, coinciding with `fuzzySigmaIndex` when $\nu \equiv 1$.
2. **Extremal fuzzy degrees**: `maxFuzzyDegree` ($\Delta(\Gamma)$) and `minFuzzyDegree`
   ($\delta(\Gamma)$) on finite nonempty vertex types, with regularity characterizations.

## Main declarations

- `Papers.arxiv_2604_13113.fuzzySigmaIndex`,
  `Papers.arxiv_2604_13113.edgeSumFuzzySigmaIndex`,
  `Papers.arxiv_2604_13113.weightedFuzzySigmaIndex`.
- `Papers.arxiv_2604_13113.maxFuzzyDegree`,
  `Papers.arxiv_2604_13113.minFuzzyDegree`,
  `Papers.arxiv_2604_13113.isFuzzyRegular_iff_minFuzzyDegree_eq_maxFuzzyDegree`.

## Source correspondence

Corresponds to `Abdullah.tex` (`arXiv:2604.13113v1`):
- `\label{defFuzzyGraph}`, `\label{eqq1defFuzzyGraph}`: `SimpleGraph.FuzzyGraph`,
  `SimpleGraph.FuzzyGraph.fuzzyDegree`, `SimpleGraph.FuzzyGraph.fuzzySize`,
  `SimpleGraph.FuzzyGraph.averageFuzzyDegree`.
- `\label{defFuzzysigma}`,
  `\label{eqq2defFuzzysigma}`: `fuzzySigmaIndex`, `edgeSumFuzzySigmaIndex`,
  `weightedFuzzySigmaIndex`, crisp and unit-weight specializations.

## Formalization notes

None in this definitions module; source discrepancies and repairs for downstream identities and
bounds are recorded in `Papers/arxiv_2604_13113/README.md`.
-/

public section

namespace Papers.arxiv_2604_13113

open SimpleGraph SimpleGraph.FuzzyGraph
open scoped Finset

section Indices

variable {V : Type*} [Fintype V] (Γ : FuzzyGraph V)

/-- The **fuzzy sigma index** (degree population variance) of a finite fuzzy graph:
$\sigma^*(\Gamma) = \frac{1}{|V|} \sum_{v \in V} (d_\Gamma(v) - \lambda(\Gamma))^2$.
Defaults to `0` when `V` is empty. -/
@[expose] noncomputable def fuzzySigmaIndex : ℝ :=
  (∑ v : V, (Γ.fuzzyDegree v - Γ.averageFuzzyDegree) ^ 2) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `fuzzySigmaIndex`. -/
theorem fuzzySigmaIndex_def :
    fuzzySigmaIndex Γ =
      (∑ v : V, (Γ.fuzzyDegree v - Γ.averageFuzzyDegree) ^ 2) / (Fintype.card V : ℝ) := rfl

/-- Nonnegativity of `fuzzySigmaIndex`. -/
theorem fuzzySigmaIndex_nonneg : 0 ≤ fuzzySigmaIndex Γ := by
  rw [fuzzySigmaIndex_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- The empty fuzzy graph `bot` has fuzzy sigma index `0`. -/
@[simp, grind =]
theorem fuzzySigmaIndex_bot : fuzzySigmaIndex (bot : FuzzyGraph V) = 0 := by
  simp [fuzzySigmaIndex_def]

/-- Any fuzzy graph on a subsingleton vertex type has fuzzy sigma index `0`. -/
theorem fuzzySigmaIndex_eq_zero_of_subsingleton [Subsingleton V] :
    fuzzySigmaIndex Γ = 0 := by
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    have hcard : Fintype.card V = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨v₀, fun v ↦ Subsingleton.elim v v₀⟩
    have havg : Γ.averageFuzzyDegree = Γ.fuzzyDegree v₀ := by
      rw [averageFuzzyDegree_eq_sum_div, hcard, Nat.cast_one, div_one]
      exact Finset.sum_eq_single v₀ (fun v _ hv ↦ False.elim (hv (Subsingleton.elim v v₀)))
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ v₀)))
    rw [fuzzySigmaIndex_def, hcard, Nat.cast_one, div_one]
    exact Finset.sum_eq_zero fun v _ ↦ by
      rw [Subsingleton.elim v v₀, havg, sub_self, sq, mul_zero]
  · rw [not_nonempty_iff] at hV
    simp [fuzzySigmaIndex_def]

/-- Variance identity $\sigma^*(\Gamma) = \frac{1}{|V|}\sum_v d_\Gamma(v)^2 - \lambda(\Gamma)^2$
on a nonempty finite vertex type. -/
theorem fuzzySigmaIndex_eq_sq_sub_average_sq [Nonempty V] :
    fuzzySigmaIndex Γ =
      (∑ v : V, Γ.fuzzyDegree v ^ 2) / (Fintype.card V : ℝ) - Γ.averageFuzzyDegree ^ 2 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ v : V, Γ.fuzzyDegree v = (Fintype.card V : ℝ) * Γ.averageFuzzyDegree := by
    rw [averageFuzzyDegree_eq_sum_div, mul_div_cancel₀ _ hn]
  have hexp :
      ∑ v : V, (Γ.fuzzyDegree v - Γ.averageFuzzyDegree) ^ 2 =
        (∑ v : V, Γ.fuzzyDegree v ^ 2) - (Fintype.card V : ℝ) * Γ.averageFuzzyDegree ^ 2 := by
    have hterm : ∀ v : V,
        (Γ.fuzzyDegree v - Γ.averageFuzzyDegree) ^ 2 =
          Γ.fuzzyDegree v ^ 2 - 2 * Γ.averageFuzzyDegree * Γ.fuzzyDegree v +
            Γ.averageFuzzyDegree ^ 2 := fun v ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum]
    ring
  rw [fuzzySigmaIndex_def, hexp, sub_div, mul_div_cancel_left₀ _ hn]

/-- Pairwise difference identity
$\sigma^*(\Gamma) = \frac{1}{2|V|^2}\sum_{u,v \in V}(d_\Gamma(u) - d_\Gamma(v))^2$
on a nonempty finite vertex type. -/
theorem fuzzySigmaIndex_eq_double_sum [Nonempty V] :
    fuzzySigmaIndex Γ =
      (∑ u : V, ∑ v : V, (Γ.fuzzyDegree u - Γ.fuzzyDegree v) ^ 2) /
        (2 * (Fintype.card V : ℝ) ^ 2) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ v : V, Γ.fuzzyDegree v = (Fintype.card V : ℝ) * Γ.averageFuzzyDegree := by
    rw [averageFuzzyDegree_eq_sum_div, mul_div_cancel₀ _ hn]
  have hdbl :
      ∑ u : V, ∑ v : V, (Γ.fuzzyDegree u - Γ.fuzzyDegree v) ^ 2 =
        2 * (Fintype.card V : ℝ) * (∑ v : V, Γ.fuzzyDegree v ^ 2) -
          2 * (∑ v : V, Γ.fuzzyDegree v) ^ 2 := by
    have hterm : ∀ u v : V,
        (Γ.fuzzyDegree u - Γ.fuzzyDegree v) ^ 2 =
          Γ.fuzzyDegree u ^ 2 - 2 * (Γ.fuzzyDegree u * Γ.fuzzyDegree v) +
            Γ.fuzzyDegree v ^ 2 := fun u v ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hdbl, hsum, fuzzySigmaIndex_eq_sq_sub_average_sq]
  field_simp [hn]

/-- Crisp-graph specialization of `fuzzySigmaIndex` to `G.toFuzzyGraph 1` (`\eqref{eqqsigmawj01}`).
-/
theorem fuzzySigmaIndex_toFuzzyGraph_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    fuzzySigmaIndex (G.toFuzzyGraph 1 zero_le_one le_rfl) =
      (∑ v : V,
        ((G.degree v : ℝ) - 2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) ^ 2) /
        (Fintype.card V : ℝ) := by
  have havg : (G.toFuzzyGraph 1 zero_le_one le_rfl).averageFuzzyDegree =
      2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ) := by
    rw [averageFuzzyDegree_def, fuzzySize_toFuzzyGraph, one_mul]
  rw [fuzzySigmaIndex_def, havg]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [fuzzyDegree_toFuzzyGraph, one_mul]

/-- The **edge-sum fuzzy sigma index**:
$\frac{1}{2} \sum_{u, v \in V} \mu(u, v) (d_\Gamma(u) - d_\Gamma(v))^2$. -/
@[expose] noncomputable def edgeSumFuzzySigmaIndex : ℝ :=
  (∑ u : V, ∑ v : V, Γ.edgeMem u v * (Γ.fuzzyDegree u - Γ.fuzzyDegree v) ^ 2) / 2

/-- Definitional unfolding of `edgeSumFuzzySigmaIndex`. -/
theorem edgeSumFuzzySigmaIndex_def :
    edgeSumFuzzySigmaIndex Γ =
      (∑ u : V, ∑ v : V, Γ.edgeMem u v * (Γ.fuzzyDegree u - Γ.fuzzyDegree v) ^ 2) / 2 := rfl

/-- Nonnegativity of `edgeSumFuzzySigmaIndex`. -/
theorem edgeSumFuzzySigmaIndex_nonneg : 0 ≤ edgeSumFuzzySigmaIndex Γ := by
  rw [edgeSumFuzzySigmaIndex_def]
  exact div_nonneg
    (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
      mul_nonneg (Γ.edgeMem_nonneg u v) (sq_nonneg _))
    (by norm_num)

/-- The empty fuzzy graph `bot` has edge-sum fuzzy sigma index `0`. -/
@[simp, grind =]
theorem edgeSumFuzzySigmaIndex_bot : edgeSumFuzzySigmaIndex (bot : FuzzyGraph V) = 0 := by
  simp [edgeSumFuzzySigmaIndex_def]

/-- On a crisp simple graph lifted with unit weights `G.toFuzzyGraph 1`, `edgeSumFuzzySigmaIndex`
coincides with the classical sigma-irregularity index `G.sigmaIndex` (`\eqref{eqqsigmawj00}`). -/
theorem edgeSumFuzzySigmaIndex_toFuzzyGraph_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeSumFuzzySigmaIndex (G.toFuzzyGraph 1 zero_le_one le_rfl) = G.sigmaIndex := by
  classical
  rw [edgeSumFuzzySigmaIndex_def, G.sigmaIndex_def, G.edgeDegreeSum_def, G.edgeWeightSum_def]
  have hterm : ∀ u v : V,
      (G.toFuzzyGraph 1 zero_le_one le_rfl).edgeMem u v *
          ((G.toFuzzyGraph 1 zero_le_one le_rfl).fuzzyDegree u -
            (G.toFuzzyGraph 1 zero_le_one le_rfl).fuzzyDegree v) ^ 2 =
        if G.Adj u v then ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 else 0 := by
    intro u v
    simp only [toFuzzyGraph_edgeMem, fuzzyDegree_toFuzzyGraph, one_mul]
    split_ifs <;> ring
  simp_rw [hterm]
  have hprod :
      (∑ u : V, ∑ v : V,
        if G.Adj u v then ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 else 0) =
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ G.Adj p.1 p.2),
          ((G.degree p.1 : ℝ) - (G.degree p.2 : ℝ)) ^ 2 := by
    rw [← Fintype.sum_prod_type', ← Finset.univ_product_univ, Finset.sum_filter]
  have hmaps :
      ∀ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ G.Adj p.1 p.2),
        s(p.1, p.2) ∈ G.edgeFinset := fun p hp ↦ G.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2
  have hfiber : ∀ e ∈ G.edgeFinset,
      (∑ p ∈ ((Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ G.Adj p.1 p.2)).filter
          (fun p : V × V ↦ s(p.1, p.2) = e),
        ((G.degree p.1 : ℝ) - (G.degree p.2 : ℝ)) ^ 2) =
      2 * Sym2.lift ⟨fun x y : V ↦ ((G.degree x : ℝ) - (G.degree y : ℝ)) ^ 2,
        fun _ _ ↦ by ring⟩ e := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := G.mem_edgeFinset.mp he
      have hne : a ≠ b := G.ne_of_adj hab
      have hset :
          ((Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ G.Adj p.1 p.2)).filter
            (fun p : V × V ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        refine ⟨fun ⟨_, hxy⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.sum_pair (by simp [hne]), Sym2.lift_mk]
      ring
  rw [hprod, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hsum :
      (∑ e ∈ G.edgeFinset,
        ∑ p ∈ ((Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ G.Adj p.1 p.2)).filter
          (fun p : V × V ↦ s(p.1, p.2) = e),
          ((G.degree p.1 : ℝ) - (G.degree p.2 : ℝ)) ^ 2) =
      2 * ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun x y : V ↦ ((G.degree x : ℝ) - (G.degree y : ℝ)) ^ 2,
          fun _ _ ↦ by ring⟩ e := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e he ↦ hfiber e he
  rw [hsum]
  ring

/-- The **vertex-weighted fuzzy sigma index**:
$\nu^{\sigma^*(\Gamma)} = \frac{1}{\sum_{v \in V}\nu(v)}
\sum_{v \in V} \nu(v)(d_\Gamma(v) - \lambda(\Gamma))^2$.
Defaults to `0` when $\sum_{v \in V} \nu(v) = 0$. -/
@[expose] noncomputable def weightedFuzzySigmaIndex : ℝ :=
  (∑ v : V, Γ.vertexMem v * (Γ.fuzzyDegree v - Γ.averageFuzzyDegree) ^ 2) /
    (∑ v : V, Γ.vertexMem v)

/-- Definitional unfolding of `weightedFuzzySigmaIndex`. -/
theorem weightedFuzzySigmaIndex_def :
    weightedFuzzySigmaIndex Γ =
      (∑ v : V, Γ.vertexMem v * (Γ.fuzzyDegree v - Γ.averageFuzzyDegree) ^ 2) /
        (∑ v : V, Γ.vertexMem v) := rfl

/-- Nonnegativity of `weightedFuzzySigmaIndex`. -/
theorem weightedFuzzySigmaIndex_nonneg : 0 ≤ weightedFuzzySigmaIndex Γ := by
  rw [weightedFuzzySigmaIndex_def]
  exact div_nonneg
    (Finset.sum_nonneg fun v _ ↦ mul_nonneg (Γ.vertexMem_nonneg v) (sq_nonneg _))
    (Finset.sum_nonneg fun v _ ↦ Γ.vertexMem_nonneg v)

/-- The empty fuzzy graph `bot` has weighted fuzzy sigma index `0`. -/
@[simp, grind =]
theorem weightedFuzzySigmaIndex_bot : weightedFuzzySigmaIndex (bot : FuzzyGraph V) = 0 := by
  simp [weightedFuzzySigmaIndex_def]

/-- When all vertex memberships equal `1`, `weightedFuzzySigmaIndex` coincides with
`fuzzySigmaIndex`. -/
theorem weightedFuzzySigmaIndex_eq_fuzzySigmaIndex_of_vertexMem_eq_one
    (hν : ∀ v : V, Γ.vertexMem v = 1) :
    weightedFuzzySigmaIndex Γ = fuzzySigmaIndex Γ := by
  rw [weightedFuzzySigmaIndex_def, fuzzySigmaIndex_def]
  simp [hν]

end Indices

section ExtremalDegrees

variable {V : Type*} [Fintype V] [Nonempty V] (Γ : FuzzyGraph V)

/-- Maximum fuzzy vertex degree $\Delta(\Gamma)$ on a nonempty finite fuzzy graph. -/
@[expose] def maxFuzzyDegree : ℝ := Finset.univ.sup' Finset.univ_nonempty Γ.fuzzyDegree

/-- Minimum fuzzy vertex degree $\delta(\Gamma)$ on a nonempty finite fuzzy graph. -/
@[expose] def minFuzzyDegree : ℝ := Finset.univ.inf' Finset.univ_nonempty Γ.fuzzyDegree

/-- Definitional unfolding of `maxFuzzyDegree`. -/
theorem maxFuzzyDegree_def :
    maxFuzzyDegree Γ = Finset.univ.sup' Finset.univ_nonempty Γ.fuzzyDegree := rfl

/-- Definitional unfolding of `minFuzzyDegree`. -/
theorem minFuzzyDegree_def :
    minFuzzyDegree Γ = Finset.univ.inf' Finset.univ_nonempty Γ.fuzzyDegree := rfl

/-- Every vertex fuzzy degree is at most `maxFuzzyDegree Γ`. -/
theorem fuzzyDegree_le_maxFuzzyDegree (v : V) : Γ.fuzzyDegree v ≤ maxFuzzyDegree Γ :=
  Finset.le_sup' Γ.fuzzyDegree (Finset.mem_univ v)

/-- Every vertex fuzzy degree is at least `minFuzzyDegree Γ`. -/
theorem minFuzzyDegree_le_fuzzyDegree (v : V) : minFuzzyDegree Γ ≤ Γ.fuzzyDegree v :=
  Finset.inf'_le Γ.fuzzyDegree (Finset.mem_univ v)

/-- There exists a vertex attaining `maxFuzzyDegree Γ`. -/
theorem exists_fuzzyDegree_eq_maxFuzzyDegree :
    ∃ v : V, Γ.fuzzyDegree v = maxFuzzyDegree Γ := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty Γ.fuzzyDegree
  exact ⟨v, hv.symm⟩

/-- There exists a vertex attaining `minFuzzyDegree Γ`. -/
theorem exists_fuzzyDegree_eq_minFuzzyDegree :
    ∃ v : V, Γ.fuzzyDegree v = minFuzzyDegree Γ := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty Γ.fuzzyDegree
  exact ⟨v, hv.symm⟩

/-- Nonnegativity of `minFuzzyDegree`. -/
theorem minFuzzyDegree_nonneg : 0 ≤ minFuzzyDegree Γ := by
  obtain ⟨v, hv⟩ := exists_fuzzyDegree_eq_minFuzzyDegree Γ
  rw [← hv]
  exact Γ.fuzzyDegree_nonneg v

/-- Nonnegativity of `maxFuzzyDegree`. -/
theorem maxFuzzyDegree_nonneg : 0 ≤ maxFuzzyDegree Γ := by
  obtain ⟨v, hv⟩ := exists_fuzzyDegree_eq_maxFuzzyDegree Γ
  rw [← hv]
  exact Γ.fuzzyDegree_nonneg v

/-- `minFuzzyDegree Γ ≤ maxFuzzyDegree Γ`. -/
theorem minFuzzyDegree_le_maxFuzzyDegree : minFuzzyDegree Γ ≤ maxFuzzyDegree Γ :=
  let ⟨v⟩ := ‹Nonempty V›
  (minFuzzyDegree_le_fuzzyDegree Γ v).trans (fuzzyDegree_le_maxFuzzyDegree Γ v)

/-- `minFuzzyDegree Γ ≤ Γ.averageFuzzyDegree`. -/
theorem minFuzzyDegree_le_averageFuzzyDegree : minFuzzyDegree Γ ≤ Γ.averageFuzzyDegree := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [averageFuzzyDegree_eq_sum_div, le_div_iff₀ hn]
  calc
    minFuzzyDegree Γ * (Fintype.card V : ℝ) = ∑ _v : V, minFuzzyDegree Γ := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ v : V, Γ.fuzzyDegree v := Finset.sum_le_sum fun v _ ↦ minFuzzyDegree_le_fuzzyDegree Γ v

/-- `Γ.averageFuzzyDegree ≤ maxFuzzyDegree Γ`. -/
theorem averageFuzzyDegree_le_maxFuzzyDegree : Γ.averageFuzzyDegree ≤ maxFuzzyDegree Γ := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [averageFuzzyDegree_eq_sum_div, div_le_iff₀ hn]
  calc
    ∑ v : V, Γ.fuzzyDegree v ≤ ∑ _v : V, maxFuzzyDegree Γ :=
      Finset.sum_le_sum fun v _ ↦ fuzzyDegree_le_maxFuzzyDegree Γ v
    _ = maxFuzzyDegree Γ * (Fintype.card V : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- A nonempty finite fuzzy graph is fuzzy-regular iff `minFuzzyDegree Γ = maxFuzzyDegree Γ`. -/
theorem isFuzzyRegular_iff_minFuzzyDegree_eq_maxFuzzyDegree :
    Γ.IsFuzzyRegular ↔ minFuzzyDegree Γ = maxFuzzyDegree Γ := by
  rw [isFuzzyRegular_iff]
  constructor
  · rintro ⟨r, _, hr⟩
    obtain ⟨u, hu⟩ := exists_fuzzyDegree_eq_minFuzzyDegree Γ
    obtain ⟨v, hv⟩ := exists_fuzzyDegree_eq_maxFuzzyDegree Γ
    rw [← hu, ← hv, hr u, hr v]
  · intro h
    refine ⟨maxFuzzyDegree Γ, maxFuzzyDegree_nonneg Γ, fun v ↦ ?_⟩
    exact le_antisymm (fuzzyDegree_le_maxFuzzyDegree Γ v) (h ▸ minFuzzyDegree_le_fuzzyDegree Γ v)

/-- A nonempty finite fuzzy graph fails fuzzy regularity iff
`minFuzzyDegree Γ < maxFuzzyDegree Γ`. -/
theorem not_isFuzzyRegular_iff_minFuzzyDegree_lt_maxFuzzyDegree :
    ¬ Γ.IsFuzzyRegular ↔ minFuzzyDegree Γ < maxFuzzyDegree Γ := by
  rw [isFuzzyRegular_iff_minFuzzyDegree_eq_maxFuzzyDegree,
    lt_iff_le_and_ne, and_iff_right (minFuzzyDegree_le_maxFuzzyDegree Γ)]

end ExtremalDegrees

end Papers.arxiv_2604_13113
