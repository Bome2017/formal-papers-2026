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

public import Papers.arxiv_2604_13113.Defs
public import Papers.arxiv_2604_13113.Families

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Behavior of the Fuzzy Sigma Index Under Fuzzy Graph Operations

Formalization (under standard Lean axioms) of Section 2.1 (`Abdullah.tex:208-315`) of Duaa
Abdullah, *"Degree Variance and the Fuzzy Sigma Index in Fuzzy Graphs"* (`arXiv:2604.13113v1`),
covering disjoint union, join, Cartesian product, tensor product, and lexicographic composition:

1. **Disjoint union**: exact average degree
   `averageFuzzyDegree_disjointUnion` and pooled-variance identity `fuzzySigmaIndex_disjointUnion`,
   sharp regularity repair `fuzzySigmaIndex_disjointUnion_eq_zero_of_isFuzzyRegular` requiring
   equal average degrees, and connected counterexample
   `fuzzySigmaIndex_disjointUnion_regular_discrepancy`.
2. **Fuzzy join**: general degree identities
   `fuzzyJoin_degrees`, plus unit-vertex-membership size, average degree, and exact variance
   `fuzzySigmaIndex_fuzzyJoin_of_vertexMem_eq_one`.
3. **Fuzzy Cartesian product**: degree,
   size, average degree, and variance additivity under vertex-edge weight domination (and unit
   vertex memberships), plus connected counterexample `cartesianProduct_domination_discrepancy`.
4. **Fuzzy tensor product** (`Abdullah.tex:240`): left-crisp degree, average degree, and variance
   formulas, plus connected counterexample `tensorProduct_factor_discrepancy`.
5. **Fuzzy composition** (`Abdullah.tex:241-304`): degree, size,
   average degree, exact variance `n₂ ^ 2 * σ*(Γ₁) + σ*(Γ₂)`, monotonicity
   `fuzzySigmaIndex_le_fuzzySigmaIndex_composition`, and the $K_2[K_3]$ witness
   `fig001Composition_witness`.

## Main declarations

- `Papers.arxiv_2604_13113.averageFuzzyDegree_disjointUnion`,
  `Papers.arxiv_2604_13113.fuzzySigmaIndex_disjointUnion`,
  `Papers.arxiv_2604_13113.fuzzySigmaIndex_disjointUnion_eq_zero_of_isFuzzyRegular`,
  `Papers.arxiv_2604_13113.fuzzySigmaIndex_disjointUnion_regular_discrepancy`.
- `Papers.arxiv_2604_13113.fuzzyJoin_degrees`,
  `Papers.arxiv_2604_13113.fuzzySize_fuzzyJoin_of_vertexMem_eq_one`,
  `Papers.arxiv_2604_13113.averageFuzzyDegree_fuzzyJoin_of_vertexMem_eq_one`,
  `Papers.arxiv_2604_13113.fuzzySigmaIndex_fuzzyJoin_of_vertexMem_eq_one`.
- `Papers.arxiv_2604_13113.fuzzyCartesianProduct_degree_and_size_of_domination`,
  `Papers.arxiv_2604_13113.fuzzyCartesianProduct_degree_and_size_of_vertexMem_eq_one`,
  `Papers.arxiv_2604_13113.averageFuzzyDegree_cartesianProduct_of_domination`,
  `Papers.arxiv_2604_13113.fuzzySigmaIndex_cartesianProduct`,
  `Papers.arxiv_2604_13113.fuzzySigmaIndex_cartesianProduct_of_vertexMem_eq_one`,
  `Papers.arxiv_2604_13113.cartesianProduct_domination_discrepancy`.
- `Papers.arxiv_2604_13113.fuzzyDegree_tensorProduct_of_left_crisp_paper`,
  `Papers.arxiv_2604_13113.averageFuzzyDegree_tensorProduct_of_left_crisp`,
  `Papers.arxiv_2604_13113.fuzzySigmaIndex_tensorProduct_of_left_crisp`,
  `Papers.arxiv_2604_13113.tensorProduct_factor_discrepancy`.
- `Papers.arxiv_2604_13113.fuzzyDegree_composition_paper`,
  `Papers.arxiv_2604_13113.fuzzySize_composition_of_domination`,
  `Papers.arxiv_2604_13113.averageFuzzyDegree_composition_of_domination`,
  `Papers.arxiv_2604_13113.fuzzySigmaIndex_composition_of_domination`,
  `Papers.arxiv_2604_13113.fuzzySigmaIndex_composition_of_vertexMem_eq_one`,
  `Papers.arxiv_2604_13113.fuzzySigmaIndex_le_fuzzySigmaIndex_composition`,
  `Papers.arxiv_2604_13113.fig001Composition_witness`.

## Source correspondence

Corresponds to `Abdullah.tex` (`arXiv:2604.13113v1`):
- `Abdullah.tex:213-220`: disjoint union
  variance formula, regularity repair, and discrepancy witness.
- `Abdullah.tex:221-229`: join degrees and
  unit-vertex-membership variance formula.
- `Abdullah.tex:231-239`, `306-314`:
  Cartesian product degree, size, and sigma-index additivity under vertex-edge domination.
- `Abdullah.tex:240`: tensor product degree factorization for left-crisp graphs and failure in
  general.
- `Abdullah.tex:241-304`: fuzzy composition formulas, variance
  monotonicity, and the $K_2[K_3]$ figure witness.

## Formalization notes

- `Abdullah.tex:219` asserts $\sigma^*(\Gamma_1 \cup \Gamma_2) = 0$ whenever $\Gamma_1$ and
  $\Gamma_2$ are fuzzy-regular, omitting the necessary hypothesis $\lambda(\Gamma_1) =
  \lambda(\Gamma_2)$ (`fuzzySigmaIndex_disjointUnion_regular_discrepancy`, repaired in
  `fuzzySigmaIndex_disjointUnion_eq_zero_of_isFuzzyRegular`).
- `Abdullah.tex:231-239`, `306-314` omit
  the vertex-edge domination hypothesis needed for degree/size/variance additivity
  (`cartesianProduct_domination_discrepancy`), and `\eqref{eqq1fuzzyCartesian001}` prints
  $\sigma(\Gamma_1) + \sigma(\Gamma_2)$ instead of $\sigma^*(\Gamma_1) + \sigma^*(\Gamma_2)$.
- `Abdullah.tex:240` asserts $d_{\Gamma_1 \times \Gamma_2}(u,v) = d_{\Gamma_1}(u) d_{\Gamma_2}(v)$
  without assuming a crisp factor (`tensorProduct_factor_discrepancy`).
- `Abdullah.tex:242-244` omits vertex-edge domination in general composition and writes
  $d_{\Gamma_1}(v)$ for $d_{\Gamma_2}(v)$ in the second summand (`fuzzyDegree_composition_paper`).
- `Abdullah.tex:304` states $\sigma^*(\Gamma_1[\Gamma_2]) \ge \sigma^*(\Gamma_1)$ when $n_2$ is
  high; under domination it holds for every nonempty $V_2$
  (`fuzzySigmaIndex_le_fuzzySigmaIndex_composition`).
-/

public section

namespace Papers.arxiv_2604_13113

open SimpleGraph SimpleGraph.FuzzyGraph
open scoped Finset

private theorem fuzzySigmaIndex_eq_zero_of_isFuzzyRegular {V : Type*} [Fintype V] [Nonempty V]
    {Γ : FuzzyGraph V} (h : Γ.IsFuzzyRegular) : fuzzySigmaIndex Γ = 0 := by
  rw [isFuzzyRegular_iff] at h
  obtain ⟨r, _, hr⟩ := h
  have havg : Γ.averageFuzzyDegree = r :=
    SimpleGraph.FuzzyGraph.IsFuzzyRegular.fuzzyDegree_eq_average Γ hr
  rw [fuzzySigmaIndex_def]
  simp [hr, havg]

private theorem connected_support_toFuzzyGraph_top {n : ℕ} (hn : 0 < n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : 0 < p) :
    ((⊤ : SimpleGraph (Fin n)).toFuzzyGraph p hp0 hp1).support.Connected := by
  rw [support_toFuzzyGraph _ hp0 hp1 hp]
  exact SimpleGraph.Connected.of_isUniversal (v := ⟨0, hn⟩) fun _ h ↦ h

private theorem sum_fuzzyDegree_sq_eq {V : Type*} [Fintype V] [Nonempty V] (Γ : FuzzyGraph V) :
    ∑ v : V, Γ.fuzzyDegree v ^ 2 =
      (Fintype.card V : ℝ) * (fuzzySigmaIndex Γ + Γ.averageFuzzyDegree ^ 2) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdiv : (∑ v : V, Γ.fuzzyDegree v ^ 2) / (Fintype.card V : ℝ) =
      fuzzySigmaIndex Γ + Γ.averageFuzzyDegree ^ 2 := by
    linarith [fuzzySigmaIndex_eq_sq_sub_average_sq Γ]
  linarith [(div_eq_iff hn).mp hdiv]

section DisjointUnion

/-- Average fuzzy degree of a disjoint union `Γ₁.disjointUnion Γ₂`. -/
theorem averageFuzzyDegree_disjointUnion {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Nonempty V₁] [Nonempty V₂] (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂) :
    (Γ₁.disjointUnion Γ₂).averageFuzzyDegree =
      ((Fintype.card V₁ : ℝ) * Γ₁.averageFuzzyDegree +
          (Fintype.card V₂ : ℝ) * Γ₂.averageFuzzyDegree) /
        ((Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ)) := by
  have hn₁ : (Fintype.card V₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn₂ : (Fintype.card V₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [averageFuzzyDegree_def, fuzzySize_disjointUnion, Fintype.card_sum, Nat.cast_add,
    averageFuzzyDegree_def, averageFuzzyDegree_def]
  field_simp [hn₁, hn₂]

/-- Pooled-variance identity for the fuzzy sigma index of a disjoint union:
$\sigma^*(\Gamma_1 \cup \Gamma_2) =
\frac{n_1 \sigma^*(\Gamma_1) + n_2 \sigma^*(\Gamma_2)}{n_1 + n_2} +
\frac{n_1 n_2}{(n_1 + n_2)^2}(\lambda_1 - \lambda_2)^2$. -/
theorem fuzzySigmaIndex_disjointUnion {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Nonempty V₁] [Nonempty V₂] (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂) :
    fuzzySigmaIndex (Γ₁.disjointUnion Γ₂) =
      ((Fintype.card V₁ : ℝ) * fuzzySigmaIndex Γ₁ +
          (Fintype.card V₂ : ℝ) * fuzzySigmaIndex Γ₂) /
        ((Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ)) +
        ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) /
          ((Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ)) ^ 2) *
          (Γ₁.averageFuzzyDegree - Γ₂.averageFuzzyDegree) ^ 2 := by
  have hsum_sq :
      ∑ x : V₁ ⊕ V₂, (Γ₁.disjointUnion Γ₂).fuzzyDegree x ^ 2 =
        (Fintype.card V₁ : ℝ) * (fuzzySigmaIndex Γ₁ + Γ₁.averageFuzzyDegree ^ 2) +
          (Fintype.card V₂ : ℝ) * (fuzzySigmaIndex Γ₂ + Γ₂.averageFuzzyDegree ^ 2) := by
    rw [Fintype.sum_sum_type]
    simp only [fuzzyDegree_disjointUnion_inl, fuzzyDegree_disjointUnion_inr]
    rw [sum_fuzzyDegree_sq_eq Γ₁, sum_fuzzyDegree_sq_eq Γ₂]
  have hn12 : (Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ) ≠ 0 := by positivity
  rw [fuzzySigmaIndex_eq_sq_sub_average_sq, Fintype.card_sum, Nat.cast_add, hsum_sq,
    averageFuzzyDegree_disjointUnion]
  field_simp [hn12]
  ring

/-- Sharp repair of `Abdullah.tex:219`: the disjoint union of two nonempty fuzzy-regular graphs
has `fuzzySigmaIndex = 0` provided their average fuzzy degrees coincide. -/
theorem fuzzySigmaIndex_disjointUnion_eq_zero_of_isFuzzyRegular {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂]
    (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (h₁ : Γ₁.IsFuzzyRegular) (h₂ : Γ₂.IsFuzzyRegular)
    (havg : Γ₁.averageFuzzyDegree = Γ₂.averageFuzzyDegree) :
    fuzzySigmaIndex (Γ₁.disjointUnion Γ₂) = 0 := by
  rw [fuzzySigmaIndex_disjointUnion,
    fuzzySigmaIndex_eq_zero_of_isFuzzyRegular h₁,
    fuzzySigmaIndex_eq_zero_of_isFuzzyRegular h₂, havg]
  ring

/-- Counterexample refuting `Abdullah.tex:219`: two connected fuzzy-regular graphs on `Fin 2`
with unit vertex memberships and edge weights `1 / 2` and `1` have strictly positive
`fuzzySigmaIndex (Γ₁.disjointUnion Γ₂) = 1 / 16`. -/
theorem fuzzySigmaIndex_disjointUnion_regular_discrepancy :
    let Γ₁ := (⊤ : SimpleGraph (Fin 2)).toFuzzyGraph (1 / 2) (by norm_num) (by norm_num)
    let Γ₂ := (⊤ : SimpleGraph (Fin 2)).toFuzzyGraph 1 zero_le_one le_rfl
    Γ₁.support.Connected ∧ Γ₂.support.Connected ∧
      (∀ u : Fin 2, Γ₁.vertexMem u = 1) ∧ (∀ v : Fin 2, Γ₂.vertexMem v = 1) ∧
      Γ₁.IsFuzzyRegular ∧ Γ₂.IsFuzzyRegular ∧
      fuzzySigmaIndex (Γ₁.disjointUnion Γ₂) = 1 / 16 ∧
      0 < fuzzySigmaIndex (Γ₁.disjointUnion Γ₂) := by
  dsimp only
  let Γ₁ := (⊤ : SimpleGraph (Fin 2)).toFuzzyGraph (1 / 2) (by norm_num) (by norm_num)
  let Γ₂ := (⊤ : SimpleGraph (Fin 2)).toFuzzyGraph 1 zero_le_one le_rfl
  have hc₁ : Γ₁.support.Connected :=
    connected_support_toFuzzyGraph_top (by omega) (by norm_num) (by norm_num) (by norm_num)
  have hc₂ : Γ₂.support.Connected :=
    connected_support_toFuzzyGraph_top (by omega) zero_le_one le_rfl zero_lt_one
  have hdeg₁ : ∀ u : Fin 2, Γ₁.fuzzyDegree u = 1 / 2 := fun u ↦ by
    have htop := SimpleGraph.IsRegularOfDegree.top (V := Fin 2) u
    rw [fuzzyDegree_toFuzzyGraph, htop, Fintype.card_fin]
    norm_num
  have hdeg₂ : ∀ v : Fin 2, Γ₂.fuzzyDegree v = 1 := fun v ↦ by
    have htop := SimpleGraph.IsRegularOfDegree.top (V := Fin 2) v
    rw [fuzzyDegree_toFuzzyGraph, htop, Fintype.card_fin]
    norm_num
  have hreg₁ : Γ₁.IsFuzzyRegular := (isFuzzyRegular_iff Γ₁).mpr ⟨1 / 2, by norm_num, hdeg₁⟩
  have hreg₂ : Γ₂.IsFuzzyRegular := (isFuzzyRegular_iff Γ₂).mpr ⟨1, zero_le_one, hdeg₂⟩
  have havg₁ : Γ₁.averageFuzzyDegree = 1 / 2 :=
    SimpleGraph.FuzzyGraph.IsFuzzyRegular.fuzzyDegree_eq_average Γ₁ hdeg₁
  have havg₂ : Γ₂.averageFuzzyDegree = 1 :=
    SimpleGraph.FuzzyGraph.IsFuzzyRegular.fuzzyDegree_eq_average Γ₂ hdeg₂
  have hval : fuzzySigmaIndex (Γ₁.disjointUnion Γ₂) = 1 / 16 := by
    rw [fuzzySigmaIndex_disjointUnion,
      fuzzySigmaIndex_eq_zero_of_isFuzzyRegular hreg₁,
      fuzzySigmaIndex_eq_zero_of_isFuzzyRegular hreg₂, havg₁, havg₂, Fintype.card_fin]
    norm_num
  refine ⟨hc₁, hc₂, fun _ ↦ rfl, fun _ ↦ rfl, hreg₁, hreg₂, hval, ?_⟩
  rw [hval]
  norm_num

end DisjointUnion

section FuzzyJoin

/-- Fuzzy degrees in the fuzzy join `Γ₁.fuzzyJoin Γ₂`. -/
theorem fuzzyJoin_degrees {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂) :
    (∀ u : V₁, (Γ₁.fuzzyJoin Γ₂).fuzzyDegree (.inl u) =
      Γ₁.fuzzyDegree u + ∑ v : V₂, min (Γ₁.vertexMem u) (Γ₂.vertexMem v)) ∧
    (∀ v : V₂, (Γ₁.fuzzyJoin Γ₂).fuzzyDegree (.inr v) =
      Γ₂.fuzzyDegree v + ∑ u : V₁, min (Γ₁.vertexMem u) (Γ₂.vertexMem v)) :=
  ⟨fun u ↦ Γ₁.fuzzyDegree_fuzzyJoin_inl Γ₂ u, fun v ↦ Γ₁.fuzzyDegree_fuzzyJoin_inr Γ₂ v⟩

private theorem fuzzyDegree_fuzzyJoin_inl_of_vertexMem_eq_one {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (hν₁ : ∀ u : V₁, Γ₁.vertexMem u = 1) (hν₂ : ∀ v : V₂, Γ₂.vertexMem v = 1) (u : V₁) :
    (Γ₁.fuzzyJoin Γ₂).fuzzyDegree (.inl u) = Γ₁.fuzzyDegree u + (Fintype.card V₂ : ℝ) := by
  rw [fuzzyDegree_fuzzyJoin_inl]
  simp [hν₁ u, hν₂]

private theorem fuzzyDegree_fuzzyJoin_inr_of_vertexMem_eq_one {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (hν₁ : ∀ u : V₁, Γ₁.vertexMem u = 1) (hν₂ : ∀ v : V₂, Γ₂.vertexMem v = 1) (v : V₂) :
    (Γ₁.fuzzyJoin Γ₂).fuzzyDegree (.inr v) = Γ₂.fuzzyDegree v + (Fintype.card V₁ : ℝ) := by
  rw [fuzzyDegree_fuzzyJoin_inr]
  simp [hν₁, hν₂ v]

/-- Fuzzy size of `Γ₁.fuzzyJoin Γ₂` when all vertex memberships equal `1`. -/
theorem fuzzySize_fuzzyJoin_of_vertexMem_eq_one {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (hν₁ : ∀ u : V₁, Γ₁.vertexMem u = 1) (hν₂ : ∀ v : V₂, Γ₂.vertexMem v = 1) :
    (Γ₁.fuzzyJoin Γ₂).fuzzySize =
      Γ₁.fuzzySize + Γ₂.fuzzySize + (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) := by
  have hhand := (Γ₁.fuzzyJoin Γ₂).sum_fuzzyDegree_eq_two_mul_fuzzySize
  rw [Fintype.sum_sum_type] at hhand
  simp_rw [fuzzyDegree_fuzzyJoin_inl_of_vertexMem_eq_one Γ₁ Γ₂ hν₁ hν₂,
    fuzzyDegree_fuzzyJoin_inr_of_vertexMem_eq_one Γ₁ Γ₂ hν₁ hν₂,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Γ₁.sum_fuzzyDegree_eq_two_mul_fuzzySize, Γ₂.sum_fuzzyDegree_eq_two_mul_fuzzySize] at hhand
  linarith

/-- Average fuzzy degree of `Γ₁.fuzzyJoin Γ₂` on nonempty vertex types with unit vertex
memberships. -/
theorem averageFuzzyDegree_fuzzyJoin_of_vertexMem_eq_one {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Nonempty V₁] [Nonempty V₂] (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (hν₁ : ∀ u : V₁, Γ₁.vertexMem u = 1) (hν₂ : ∀ v : V₂, Γ₂.vertexMem v = 1) :
    (Γ₁.fuzzyJoin Γ₂).averageFuzzyDegree =
      ((Fintype.card V₁ : ℝ) * Γ₁.averageFuzzyDegree +
          (Fintype.card V₂ : ℝ) * Γ₂.averageFuzzyDegree +
          2 * (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)) /
        ((Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ)) := by
  have hn₁ : (Fintype.card V₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn₂ : (Fintype.card V₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [averageFuzzyDegree_def, fuzzySize_fuzzyJoin_of_vertexMem_eq_one Γ₁ Γ₂ hν₁ hν₂,
    Fintype.card_sum, Nat.cast_add, averageFuzzyDegree_def, averageFuzzyDegree_def]
  field_simp [hn₁, hn₂]

/-- Exact `fuzzySigmaIndex` of `Γ₁.fuzzyJoin Γ₂` on nonempty vertex types with unit vertex
memberships. -/
theorem fuzzySigmaIndex_fuzzyJoin_of_vertexMem_eq_one {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Nonempty V₁] [Nonempty V₂] (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (hν₁ : ∀ u : V₁, Γ₁.vertexMem u = 1) (hν₂ : ∀ v : V₂, Γ₂.vertexMem v = 1) :
    fuzzySigmaIndex (Γ₁.fuzzyJoin Γ₂) =
      ((Fintype.card V₁ : ℝ) * fuzzySigmaIndex Γ₁ +
          (Fintype.card V₂ : ℝ) * fuzzySigmaIndex Γ₂) /
        ((Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ)) +
        ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) /
          ((Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ)) ^ 2) *
          ((Γ₁.averageFuzzyDegree + (Fintype.card V₂ : ℝ)) -
            (Γ₂.averageFuzzyDegree + (Fintype.card V₁ : ℝ))) ^ 2 := by
  have hn₁ : (Fintype.card V₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn₂ : (Fintype.card V₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn12 : (Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ) ≠ 0 := by positivity
  have hsum₁ : ∑ u : V₁, Γ₁.fuzzyDegree u = (Fintype.card V₁ : ℝ) * Γ₁.averageFuzzyDegree := by
    rw [averageFuzzyDegree_eq_sum_div, mul_div_cancel₀ _ hn₁]
  have hsum₂ : ∑ v : V₂, Γ₂.fuzzyDegree v = (Fintype.card V₂ : ℝ) * Γ₂.averageFuzzyDegree := by
    rw [averageFuzzyDegree_eq_sum_div, mul_div_cancel₀ _ hn₂]
  have hjoin_sq₁ :
      ∑ u : V₁, (Γ₁.fuzzyJoin Γ₂).fuzzyDegree (.inl u) ^ 2 =
        (Fintype.card V₁ : ℝ) *
          (fuzzySigmaIndex Γ₁ + (Γ₁.averageFuzzyDegree + (Fintype.card V₂ : ℝ)) ^ 2) := by
    have hterm : ∀ u : V₁,
        (Γ₁.fuzzyJoin Γ₂).fuzzyDegree (.inl u) ^ 2 =
          Γ₁.fuzzyDegree u ^ 2 + 2 * (Fintype.card V₂ : ℝ) * Γ₁.fuzzyDegree u +
            (Fintype.card V₂ : ℝ) ^ 2 := fun u ↦ by
      rw [fuzzyDegree_fuzzyJoin_inl_of_vertexMem_eq_one Γ₁ Γ₂ hν₁ hν₂]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, sum_fuzzyDegree_sq_eq Γ₁, hsum₁]
    ring
  have hjoin_sq₂ :
      ∑ v : V₂, (Γ₁.fuzzyJoin Γ₂).fuzzyDegree (.inr v) ^ 2 =
        (Fintype.card V₂ : ℝ) *
          (fuzzySigmaIndex Γ₂ + (Γ₂.averageFuzzyDegree + (Fintype.card V₁ : ℝ)) ^ 2) := by
    have hterm : ∀ v : V₂,
        (Γ₁.fuzzyJoin Γ₂).fuzzyDegree (.inr v) ^ 2 =
          Γ₂.fuzzyDegree v ^ 2 + 2 * (Fintype.card V₁ : ℝ) * Γ₂.fuzzyDegree v +
            (Fintype.card V₁ : ℝ) ^ 2 := fun v ↦ by
      rw [fuzzyDegree_fuzzyJoin_inr_of_vertexMem_eq_one Γ₁ Γ₂ hν₁ hν₂]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, sum_fuzzyDegree_sq_eq Γ₂, hsum₂]
    ring
  rw [fuzzySigmaIndex_eq_sq_sub_average_sq, Fintype.card_sum, Nat.cast_add, Fintype.sum_sum_type,
    hjoin_sq₁, hjoin_sq₂, averageFuzzyDegree_fuzzyJoin_of_vertexMem_eq_one Γ₁ Γ₂ hν₁ hν₂]
  field_simp [hn12]
  ring

end FuzzyJoin

section CartesianProduct

/-- Sharp form of `\label{Unionfuzzy03}` (`\eqref{eqq1Unionfuzzy03}`): under vertex-edge
weight domination, fuzzy degrees and fuzzy size satisfy the Cartesian product identities. -/
theorem fuzzyCartesianProduct_degree_and_size_of_domination {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (h₁ : ∀ u v₁ v₂, Γ₂.edgeMem v₁ v₂ ≤ Γ₁.vertexMem u)
    (h₂ : ∀ v u₁ u₂, Γ₁.edgeMem u₁ u₂ ≤ Γ₂.vertexMem v) :
    (∀ p : V₁ × V₂,
      (Γ₁.cartesianProduct Γ₂).fuzzyDegree p = Γ₁.fuzzyDegree p.1 + Γ₂.fuzzyDegree p.2) ∧
    (Γ₁.cartesianProduct Γ₂).fuzzySize =
      (Fintype.card V₂ : ℝ) * Γ₁.fuzzySize + (Fintype.card V₁ : ℝ) * Γ₂.fuzzySize :=
  ⟨fuzzyDegree_cartesianProduct_eq Γ₁ Γ₂ h₁ h₂, fuzzySize_cartesianProduct_eq Γ₁ Γ₂ h₁ h₂⟩

/-- Specialization of `fuzzyCartesianProduct_degree_and_size_of_domination` when all vertex
memberships equal `1`. -/
theorem fuzzyCartesianProduct_degree_and_size_of_vertexMem_eq_one {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (hν₁ : ∀ u : V₁, Γ₁.vertexMem u = 1) (hν₂ : ∀ v : V₂, Γ₂.vertexMem v = 1) :
    (∀ p : V₁ × V₂,
      (Γ₁.cartesianProduct Γ₂).fuzzyDegree p = Γ₁.fuzzyDegree p.1 + Γ₂.fuzzyDegree p.2) ∧
    (Γ₁.cartesianProduct Γ₂).fuzzySize =
      (Fintype.card V₂ : ℝ) * Γ₁.fuzzySize + (Fintype.card V₁ : ℝ) * Γ₂.fuzzySize :=
  fuzzyCartesianProduct_degree_and_size_of_domination Γ₁ Γ₂
    (fun u v₁ v₂ ↦ by rw [hν₁ u]; exact Γ₂.edgeMem_le_one v₁ v₂)
    (fun v u₁ u₂ ↦ by rw [hν₂ v]; exact Γ₁.edgeMem_le_one u₁ u₂)

/-- Under vertex-edge weight domination on nonempty vertex types, the average fuzzy degree of
`Γ₁.cartesianProduct Γ₂` is additive. -/
theorem averageFuzzyDegree_cartesianProduct_of_domination {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂] [DecidableEq V₁] [DecidableEq V₂]
    (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (h₁ : ∀ u v₁ v₂, Γ₂.edgeMem v₁ v₂ ≤ Γ₁.vertexMem u)
    (h₂ : ∀ v u₁ u₂, Γ₁.edgeMem u₁ u₂ ≤ Γ₂.vertexMem v) :
    (Γ₁.cartesianProduct Γ₂).averageFuzzyDegree =
      Γ₁.averageFuzzyDegree + Γ₂.averageFuzzyDegree := by
  have hn₁ : (Fintype.card V₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn₂ : (Fintype.card V₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [averageFuzzyDegree_def, fuzzySize_cartesianProduct_eq Γ₁ Γ₂ h₁ h₂,
    Fintype.card_prod, Nat.cast_mul, averageFuzzyDegree_def, averageFuzzyDegree_def]
  field_simp [hn₁, hn₂]

/-- Additivity of `fuzzySigmaIndex` under Cartesian product (`\label{fuzzyCartesian001}`,
`\label{eqq1fuzzyCartesian001}` repaired with vertex-edge domination and replacing the
$\sigma(\Gamma_1)+\sigma(\Gamma_2)$ typo at `Abdullah.tex:309` with $\sigma^*$). -/
theorem fuzzySigmaIndex_cartesianProduct {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂] [DecidableEq V₁] [DecidableEq V₂]
    (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (h₁ : ∀ u v₁ v₂, Γ₂.edgeMem v₁ v₂ ≤ Γ₁.vertexMem u)
    (h₂ : ∀ v u₁ u₂, Γ₁.edgeMem u₁ u₂ ≤ Γ₂.vertexMem v) :
    fuzzySigmaIndex (Γ₁.cartesianProduct Γ₂) = fuzzySigmaIndex Γ₁ + fuzzySigmaIndex Γ₂ := by
  have hn₁ : (Fintype.card V₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn₂ : (Fintype.card V₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdev : ∀ u : V₁, ∀ v : V₂,
      ((Γ₁.cartesianProduct Γ₂).fuzzyDegree (u, v) -
          (Γ₁.cartesianProduct Γ₂).averageFuzzyDegree) ^ 2 =
        (Γ₁.fuzzyDegree u - Γ₁.averageFuzzyDegree) ^ 2 +
          2 * (Γ₁.fuzzyDegree u - Γ₁.averageFuzzyDegree) *
            (Γ₂.fuzzyDegree v - Γ₂.averageFuzzyDegree) +
          (Γ₂.fuzzyDegree v - Γ₂.averageFuzzyDegree) ^ 2 := fun u v ↦ by
    rw [fuzzyDegree_cartesianProduct_eq Γ₁ Γ₂ h₁ h₂,
      averageFuzzyDegree_cartesianProduct_of_domination Γ₁ Γ₂ h₁ h₂]
    ring
  rw [fuzzySigmaIndex_def, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  simp_rw [hdev, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, Γ₂.sum_fuzzyDegree_sub_average, mul_zero, Finset.sum_const_zero, add_zero]
  rw [fuzzySigmaIndex_def, fuzzySigmaIndex_def]
  field_simp [hn₁, hn₂]

/-- Specialization of `fuzzySigmaIndex_cartesianProduct` when all vertex memberships equal `1`. -/
theorem fuzzySigmaIndex_cartesianProduct_of_vertexMem_eq_one {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂] [DecidableEq V₁] [DecidableEq V₂]
    (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (hν₁ : ∀ u : V₁, Γ₁.vertexMem u = 1) (hν₂ : ∀ v : V₂, Γ₂.vertexMem v = 1) :
    fuzzySigmaIndex (Γ₁.cartesianProduct Γ₂) = fuzzySigmaIndex Γ₁ + fuzzySigmaIndex Γ₂ :=
  fuzzySigmaIndex_cartesianProduct Γ₁ Γ₂
    (fun u v₁ v₂ ↦ by rw [hν₁ u]; exact Γ₂.edgeMem_le_one v₁ v₂)
    (fun v u₁ u₂ ↦ by rw [hν₂ v]; exact Γ₁.edgeMem_le_one u₁ u₂)

/-- Connected counterexample showing that without vertex-edge domination, the degree, fuzzy-size,
and `fuzzySigmaIndex` additivity claims in `\label{Unionfuzzy03}` and `\label{fuzzyCartesian001}`
all fail (`1 / 4 ≠ 2 / 9`). -/
theorem cartesianProduct_domination_discrepancy :
    let Γ₁ := fuzzyPath 3 1 zero_le_one le_rfl
    let Γ₂ : FuzzyGraph (Fin 2) :=
      { vertexMem := fun i ↦ if i = 0 then 1 else 1 / 2
        edgeMem := fun i j ↦ if i = j then 0 else 1 / 2
        vertexMem_nonneg := fun _ ↦ by split_ifs <;> norm_num
        vertexMem_le_one := fun _ ↦ by split_ifs <;> norm_num
        edgeMem_nonneg := fun _ _ ↦ by split_ifs <;> norm_num
        edgeMem_symm := fun i j ↦ by by_cases h : i = j <;> simp [h, ne_comm]
        edgeMem_self := fun _ ↦ by simp
        edgeMem_le_min := fun _ _ ↦ by split_ifs <;> norm_num }
    Γ₁.support.Connected ∧ Γ₂.support.Connected ∧
      (Γ₁.cartesianProduct Γ₂).fuzzyDegree (0, 1) ≠
        Γ₁.fuzzyDegree 0 + Γ₂.fuzzyDegree 1 ∧
      (Γ₁.cartesianProduct Γ₂).fuzzySize ≠
        (Fintype.card (Fin 2) : ℝ) * Γ₁.fuzzySize +
          (Fintype.card (Fin 3) : ℝ) * Γ₂.fuzzySize ∧
      fuzzySigmaIndex (Γ₁.cartesianProduct Γ₂) = 1 / 4 ∧
      fuzzySigmaIndex Γ₁ + fuzzySigmaIndex Γ₂ = 2 / 9 ∧
      fuzzySigmaIndex (Γ₁.cartesianProduct Γ₂) ≠
        fuzzySigmaIndex Γ₁ + fuzzySigmaIndex Γ₂ := by
  dsimp only
  let Γ₁ := fuzzyPath 3 1 zero_le_one le_rfl
  let Γ₂ : FuzzyGraph (Fin 2) :=
    { vertexMem := fun i ↦ if i = 0 then 1 else 1 / 2
      edgeMem := fun i j ↦ if i = j then 0 else 1 / 2
      vertexMem_nonneg := fun _ ↦ by split_ifs <;> norm_num
      vertexMem_le_one := fun _ ↦ by split_ifs <;> norm_num
      edgeMem_nonneg := fun _ _ ↦ by split_ifs <;> norm_num
      edgeMem_symm := fun i j ↦ by by_cases h : i = j <;> simp [h, ne_comm]
      edgeMem_self := fun _ ↦ by simp
      edgeMem_le_min := fun _ _ ↦ by split_ifs <;> norm_num }
  have hc₁ : Γ₁.support.Connected :=
    support_fuzzyPath_connected (by decide) 1 zero_le_one le_rfl zero_lt_one
  have hc₂ : Γ₂.support.Connected := by
    refine SimpleGraph.Connected.of_isUniversal (v := (0 : Fin 2)) fun w hw ↦ ?_
    rw [support_adj_iff]
    change (if (0 : Fin 2) = w then (0 : ℝ) else 1 / 2) > 0
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hw h)]
    norm_num
  have hd₁0 : Γ₁.fuzzyDegree 0 = 1 :=
    fuzzyDegree_fuzzyPath_zero (by omega) 1 zero_le_one le_rfl
  have hd₂ : ∀ v : Fin 2, Γ₂.fuzzyDegree v = 1 / 2 := fun v ↦ by
    rw [fuzzyDegree_def, Fin.sum_univ_two]
    dsimp [Γ₂]
    match v with
    | 0 => norm_num
    | 1 => norm_num
  have hs₁ : Γ₁.fuzzySize = 2 := by
    have h := fuzzySize_fuzzyPath (by omega : 1 ≤ 3) 1 zero_le_one le_rfl
    norm_num at h
    exact h
  have hs₂ : Γ₂.fuzzySize = 1 / 2 := by
    have hhand := Γ₂.sum_fuzzyDegree_eq_two_mul_fuzzySize
    rw [Fin.sum_univ_two, hd₂ 0, hd₂ 1] at hhand
    linarith
  have hσ₁ : fuzzySigmaIndex Γ₁ = 2 / 9 := by
    rw [fuzzySigmaIndex_fuzzyPath (by omega)]
    norm_num
  have hσ₂ : fuzzySigmaIndex Γ₂ = 0 := by
    have hreg₂ : Γ₂.IsFuzzyRegular := (isFuzzyRegular_iff Γ₂).mpr ⟨1 / 2, by norm_num, hd₂⟩
    exact fuzzySigmaIndex_eq_zero_of_isFuzzyRegular hreg₂
  have hprod_deg : ∀ u : Fin 3, ∀ v : Fin 2,
      (Γ₁.cartesianProduct Γ₂).fuzzyDegree (u, v) =
        if v = 0 then (if u = 1 then 5 / 2 else 3 / 2)
        else (if u = 1 then 3 / 2 else 1) := fun u v ↦ by
    rw [fuzzyDegree_def, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, cartesianProduct_edgeMem]
    dsimp [Γ₁, Γ₂]
    simp only [SimpleGraph.pathGraph_adj]
    match u, v with
    | 0, 0 => norm_num
    | 1, 0 => norm_num
    | 2, 0 => norm_num
    | 0, 1 => norm_num
    | 1, 1 => norm_num
    | 2, 1 => norm_num
  have hprod_size : (Γ₁.cartesianProduct Γ₂).fuzzySize = 9 / 2 := by
    have hhand := (Γ₁.cartesianProduct Γ₂).sum_fuzzyDegree_eq_two_mul_fuzzySize
    rw [Fintype.sum_prod_type, Fin.sum_univ_three] at hhand
    simp only [Fin.sum_univ_two, hprod_deg] at hhand
    norm_num at hhand
    linarith
  have hprod_avg : (Γ₁.cartesianProduct Γ₂).averageFuzzyDegree = 3 / 2 := by
    rw [averageFuzzyDegree_def, hprod_size, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    norm_num
  have hprod_σ : fuzzySigmaIndex (Γ₁.cartesianProduct Γ₂) = 1 / 4 := by
    rw [fuzzySigmaIndex_def, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Fin.sum_univ_two, hprod_deg, hprod_avg]
    norm_num
  refine ⟨hc₁, hc₂, ?_, ?_, hprod_σ, by linarith, ?_⟩
  · rw [hprod_deg 0 1, hd₁0, hd₂ 1]
    norm_num
  · rw [hprod_size, hs₁, hs₂, Fintype.card_fin, Fintype.card_fin]
    norm_num
  · rw [hprod_σ, hσ₁, hσ₂]
    norm_num

end CartesianProduct

section TensorProduct

/-- Left-crisp tensor product degree factorization (`Abdullah.tex:240`). -/
theorem fuzzyDegree_tensorProduct_of_left_crisp_paper {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (hcrisp : ∀ u₁ u₂ : V₁, Γ₁.edgeMem u₁ u₂ = 0 ∨ Γ₁.edgeMem u₁ u₂ = 1) (p : V₁ × V₂) :
    (Γ₁.tensorProduct Γ₂).fuzzyDegree p = Γ₁.fuzzyDegree p.1 * Γ₂.fuzzyDegree p.2 :=
  Γ₁.fuzzyDegree_tensorProduct_of_left_crisp Γ₂ hcrisp p

/-- Average fuzzy degree of `Γ₁.tensorProduct Γ₂` when the left factor has crisp `{0, 1}` edge
memberships. -/
theorem averageFuzzyDegree_tensorProduct_of_left_crisp {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (hcrisp : ∀ u₁ u₂ : V₁, Γ₁.edgeMem u₁ u₂ = 0 ∨ Γ₁.edgeMem u₁ u₂ = 1) :
    (Γ₁.tensorProduct Γ₂).averageFuzzyDegree =
      Γ₁.averageFuzzyDegree * Γ₂.averageFuzzyDegree := by
  rw [averageFuzzyDegree_eq_sum_div, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  simp_rw [fuzzyDegree_tensorProduct_of_left_crisp Γ₁ Γ₂ hcrisp, ← Finset.mul_sum,
    ← Finset.sum_mul, averageFuzzyDegree_eq_sum_div, div_mul_div_comm]

/-- Exact `fuzzySigmaIndex` of `Γ₁.tensorProduct Γ₂` when the left factor has crisp `{0, 1}`
edge memberships. -/
theorem fuzzySigmaIndex_tensorProduct_of_left_crisp {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (hcrisp : ∀ u₁ u₂ : V₁, Γ₁.edgeMem u₁ u₂ = 0 ∨ Γ₁.edgeMem u₁ u₂ = 1) :
    fuzzySigmaIndex (Γ₁.tensorProduct Γ₂) =
      fuzzySigmaIndex Γ₁ * fuzzySigmaIndex Γ₂ +
        Γ₁.averageFuzzyDegree ^ 2 * fuzzySigmaIndex Γ₂ +
        Γ₂.averageFuzzyDegree ^ 2 * fuzzySigmaIndex Γ₁ := by
  by_cases hV₁ : Nonempty V₁
  · by_cases hV₂ : Nonempty V₂
    · have hsq₁ : (∑ u : V₁, Γ₁.fuzzyDegree u ^ 2) / (Fintype.card V₁ : ℝ) =
          fuzzySigmaIndex Γ₁ + Γ₁.averageFuzzyDegree ^ 2 := by
        linarith [fuzzySigmaIndex_eq_sq_sub_average_sq Γ₁]
      have hsq₂ : (∑ v : V₂, Γ₂.fuzzyDegree v ^ 2) / (Fintype.card V₂ : ℝ) =
          fuzzySigmaIndex Γ₂ + Γ₂.averageFuzzyDegree ^ 2 := by
        linarith [fuzzySigmaIndex_eq_sq_sub_average_sq Γ₂]
      have hprod :
          (∑ p : V₁ × V₂, (Γ₁.tensorProduct Γ₂).fuzzyDegree p ^ 2) /
              (Fintype.card (V₁ × V₂) : ℝ) =
            ((∑ u : V₁, Γ₁.fuzzyDegree u ^ 2) / (Fintype.card V₁ : ℝ)) *
              ((∑ v : V₂, Γ₂.fuzzyDegree v ^ 2) / (Fintype.card V₂ : ℝ)) := by
        rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
        simp_rw [fuzzyDegree_tensorProduct_of_left_crisp Γ₁ Γ₂ hcrisp, mul_pow,
          ← Finset.mul_sum, ← Finset.sum_mul, div_mul_div_comm]
      rw [fuzzySigmaIndex_eq_sq_sub_average_sq, hprod, hsq₁, hsq₂,
        averageFuzzyDegree_tensorProduct_of_left_crisp Γ₁ Γ₂ hcrisp]
      ring
    · rw [not_nonempty_iff] at hV₂
      have : IsEmpty (V₁ × V₂) := isEmpty_prod.mpr (Or.inr hV₂)
      simp [fuzzySigmaIndex_def, averageFuzzyDegree_def]
  · rw [not_nonempty_iff] at hV₁
    have : IsEmpty (V₁ × V₂) := isEmpty_prod.mpr (Or.inl hV₁)
    simp [fuzzySigmaIndex_def, averageFuzzyDegree_def]

/-- Connected counterexample refuting the unqualified tensor-product degree factorization claim
at `Abdullah.tex:240`: on `Fin 2` with uniform edge weights `1 / 2` and unit vertex memberships,
$d_{\Gamma \times \Gamma}(0, 0) = 1 / 2 \neq 1 / 4 = d_\Gamma(0) d_\Gamma(0)$. -/
theorem tensorProduct_factor_discrepancy :
    let Γ := (⊤ : SimpleGraph (Fin 2)).toFuzzyGraph (1 / 2) (by norm_num) (by norm_num)
    Γ.support.Connected ∧ (∀ v : Fin 2, Γ.vertexMem v = 1) ∧
      (Γ.tensorProduct Γ).fuzzyDegree (0, 0) = 1 / 2 ∧
      Γ.fuzzyDegree 0 * Γ.fuzzyDegree 0 = 1 / 4 ∧
      (Γ.tensorProduct Γ).fuzzyDegree (0, 0) ≠ Γ.fuzzyDegree 0 * Γ.fuzzyDegree 0 := by
  dsimp only
  let Γ := (⊤ : SimpleGraph (Fin 2)).toFuzzyGraph (1 / 2) (by norm_num) (by norm_num)
  have hc : Γ.support.Connected :=
    connected_support_toFuzzyGraph_top (by omega) (by norm_num) (by norm_num) (by norm_num)
  have hdeg : Γ.fuzzyDegree 0 = 1 / 2 := by
    have htop := SimpleGraph.IsRegularOfDegree.top (V := Fin 2) (0 : Fin 2)
    rw [fuzzyDegree_toFuzzyGraph, htop, Fintype.card_fin]
    norm_num
  have htensor : (Γ.tensorProduct Γ).fuzzyDegree (0, 0) = 1 / 2 := by
    have h00 : Γ.edgeMem 0 0 = 0 := by simp [Γ, toFuzzyGraph_edgeMem]
    have h01 : Γ.edgeMem 0 1 = 1 / 2 := by simp [Γ, toFuzzyGraph_edgeMem]
    rw [fuzzyDegree_tensorProduct, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, h00, h01]
    norm_num
  refine ⟨hc, fun _ ↦ rfl, htensor, by rw [hdeg]; norm_num, ?_⟩
  rw [htensor, hdeg]
  norm_num

end TensorProduct

section FuzzyComposition

/-- Corrected degree formula for fuzzy composition `Γ₁.composition Γ₂` under vertex-edge
domination (`Abdullah.tex:242-244`, correcting $d_{\Gamma_1}(v)$ to $d_{\Gamma_2}(v)$). -/
theorem fuzzyDegree_composition_paper {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (h₁ : ∀ u v₁ v₂, Γ₂.edgeMem v₁ v₂ ≤ Γ₁.vertexMem u)
    (h₂ : ∀ u₁ u₂ v₁ v₂, Γ₁.edgeMem u₁ u₂ ≤ min (Γ₂.vertexMem v₁) (Γ₂.vertexMem v₂))
    (p : V₁ × V₂) :
    (Γ₁.composition Γ₂).fuzzyDegree p =
      (Fintype.card V₂ : ℝ) * Γ₁.fuzzyDegree p.1 + Γ₂.fuzzyDegree p.2 :=
  Γ₁.fuzzyDegree_composition Γ₂ h₁ h₂ p

/-- Fuzzy size of `Γ₁.composition Γ₂` under vertex-edge weight domination. -/
theorem fuzzySize_composition_of_domination {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (h₁ : ∀ u v₁ v₂, Γ₂.edgeMem v₁ v₂ ≤ Γ₁.vertexMem u)
    (h₂ : ∀ u₁ u₂ v₁ v₂, Γ₁.edgeMem u₁ u₂ ≤ min (Γ₂.vertexMem v₁) (Γ₂.vertexMem v₂)) :
    (Γ₁.composition Γ₂).fuzzySize =
      (Fintype.card V₂ : ℝ) ^ 2 * Γ₁.fuzzySize + (Fintype.card V₁ : ℝ) * Γ₂.fuzzySize := by
  have hhand := (Γ₁.composition Γ₂).sum_fuzzyDegree_eq_two_mul_fuzzySize
  rw [Fintype.sum_prod_type] at hhand
  simp_rw [fuzzyDegree_composition Γ₁ Γ₂ h₁ h₂, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Γ₁.sum_fuzzyDegree_eq_two_mul_fuzzySize,
    Γ₂.sum_fuzzyDegree_eq_two_mul_fuzzySize] at hhand
  linarith

/-- Average fuzzy degree of `Γ₁.composition Γ₂` on nonempty vertex types under vertex-edge
domination. -/
theorem averageFuzzyDegree_composition_of_domination {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Nonempty V₁] [Nonempty V₂] [DecidableEq V₁] (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (h₁ : ∀ u v₁ v₂, Γ₂.edgeMem v₁ v₂ ≤ Γ₁.vertexMem u)
    (h₂ : ∀ u₁ u₂ v₁ v₂, Γ₁.edgeMem u₁ u₂ ≤ min (Γ₂.vertexMem v₁) (Γ₂.vertexMem v₂)) :
    (Γ₁.composition Γ₂).averageFuzzyDegree =
      (Fintype.card V₂ : ℝ) * Γ₁.averageFuzzyDegree + Γ₂.averageFuzzyDegree := by
  have hn₁ : (Fintype.card V₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn₂ : (Fintype.card V₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [averageFuzzyDegree_def, fuzzySize_composition_of_domination Γ₁ Γ₂ h₁ h₂,
    Fintype.card_prod, Nat.cast_mul, averageFuzzyDegree_def, averageFuzzyDegree_def]
  field_simp [hn₁, hn₂]

/-- Exact `fuzzySigmaIndex` of `Γ₁.composition Γ₂` on nonempty vertex types under vertex-edge
domination: $\sigma^*(\Gamma_1[\Gamma_2]) = n_2^2 \sigma^*(\Gamma_1) + \sigma^*(\Gamma_2)$. -/
theorem fuzzySigmaIndex_composition_of_domination {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Nonempty V₁] [Nonempty V₂] [DecidableEq V₁] (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (h₁ : ∀ u v₁ v₂, Γ₂.edgeMem v₁ v₂ ≤ Γ₁.vertexMem u)
    (h₂ : ∀ u₁ u₂ v₁ v₂, Γ₁.edgeMem u₁ u₂ ≤ min (Γ₂.vertexMem v₁) (Γ₂.vertexMem v₂)) :
    fuzzySigmaIndex (Γ₁.composition Γ₂) =
      (Fintype.card V₂ : ℝ) ^ 2 * fuzzySigmaIndex Γ₁ + fuzzySigmaIndex Γ₂ := by
  have hn₁ : (Fintype.card V₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn₂ : (Fintype.card V₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdev : ∀ u : V₁, ∀ v : V₂,
      ((Γ₁.composition Γ₂).fuzzyDegree (u, v) - (Γ₁.composition Γ₂).averageFuzzyDegree) ^ 2 =
        (Fintype.card V₂ : ℝ) ^ 2 * (Γ₁.fuzzyDegree u - Γ₁.averageFuzzyDegree) ^ 2 +
          2 * (Fintype.card V₂ : ℝ) * (Γ₁.fuzzyDegree u - Γ₁.averageFuzzyDegree) *
            (Γ₂.fuzzyDegree v - Γ₂.averageFuzzyDegree) +
          (Γ₂.fuzzyDegree v - Γ₂.averageFuzzyDegree) ^ 2 := fun u v ↦ by
    rw [fuzzyDegree_composition Γ₁ Γ₂ h₁ h₂,
      averageFuzzyDegree_composition_of_domination Γ₁ Γ₂ h₁ h₂]
    ring
  rw [fuzzySigmaIndex_def, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  simp_rw [hdev, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, Γ₂.sum_fuzzyDegree_sub_average, mul_zero, Finset.sum_const_zero, add_zero]
  rw [fuzzySigmaIndex_def, fuzzySigmaIndex_def]
  field_simp [hn₁, hn₂]

/-- Specialization of `fuzzySigmaIndex_composition_of_domination` when all vertex memberships
equal `1`. -/
theorem fuzzySigmaIndex_composition_of_vertexMem_eq_one {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Nonempty V₁] [Nonempty V₂] [DecidableEq V₁] (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (hν₁ : ∀ u : V₁, Γ₁.vertexMem u = 1) (hν₂ : ∀ v : V₂, Γ₂.vertexMem v = 1) :
    fuzzySigmaIndex (Γ₁.composition Γ₂) =
      (Fintype.card V₂ : ℝ) ^ 2 * fuzzySigmaIndex Γ₁ + fuzzySigmaIndex Γ₂ :=
  fuzzySigmaIndex_composition_of_domination Γ₁ Γ₂
    (fun u v₁ v₂ ↦ by rw [hν₁ u]; exact Γ₂.edgeMem_le_one v₁ v₂)
    (fun u₁ u₂ v₁ v₂ ↦ by rw [hν₂ v₁, hν₂ v₂, min_self]; exact Γ₁.edgeMem_le_one u₁ u₂)

/-- Monotonicity of `fuzzySigmaIndex` under fuzzy composition (`Abdullah.tex:304`):
$\sigma^*(\Gamma_1) \le \sigma^*(\Gamma_1[\Gamma_2])$ for all nonempty $V_1, V_2$ under
domination. -/
theorem fuzzySigmaIndex_le_fuzzySigmaIndex_composition {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Nonempty V₁] [Nonempty V₂] [DecidableEq V₁] (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (h₁ : ∀ u v₁ v₂, Γ₂.edgeMem v₁ v₂ ≤ Γ₁.vertexMem u)
    (h₂ : ∀ u₁ u₂ v₁ v₂, Γ₁.edgeMem u₁ u₂ ≤ min (Γ₂.vertexMem v₁) (Γ₂.vertexMem v₂)) :
    fuzzySigmaIndex Γ₁ ≤ fuzzySigmaIndex (Γ₁.composition Γ₂) := by
  rw [fuzzySigmaIndex_composition_of_domination Γ₁ Γ₂ h₁ h₂]
  have hn₂ : (1 : ℝ) ≤ (Fintype.card V₂ : ℝ) := by exact_mod_cast Fintype.card_pos (α := V₂)
  have hsq : (1 : ℝ) ≤ (Fintype.card V₂ : ℝ) ^ 2 := by nlinarith
  have hle : fuzzySigmaIndex Γ₁ ≤ (Fintype.card V₂ : ℝ) ^ 2 * fuzzySigmaIndex Γ₁ :=
    le_mul_of_one_le_left (fuzzySigmaIndex_nonneg Γ₁) hsq
  linarith [fuzzySigmaIndex_nonneg Γ₂]

/-- Concrete witness matching `\label{fig001composition}` (`Abdullah.tex:246-303`): the fuzzy
composition $K_2[K_3]$ consists of two $K_3$ layers joined by all 9 cross-layer edges, has
connected support, uniform fuzzy degree `5`, fuzzy size `15`, and `fuzzySigmaIndex = 0`. -/
theorem fig001Composition_witness :
    let Γ₁ := (⊤ : SimpleGraph (Fin 2)).toFuzzyGraph 1 zero_le_one le_rfl
    let Γ₂ := (⊤ : SimpleGraph (Fin 3)).toFuzzyGraph 1 zero_le_one le_rfl
    let Γ := Γ₁.composition Γ₂
    Γ.support.Connected ∧
      (∀ u : Fin 2, ∀ v₁ v₂ : Fin 3, v₁ ≠ v₂ → Γ.edgeMem (u, v₁) (u, v₂) = 1) ∧
      (∀ v₁ v₂ : Fin 3, Γ.edgeMem (0, v₁) (1, v₂) = 1) ∧
      (∀ p : Fin 2 × Fin 3, Γ.fuzzyDegree p = 5) ∧
      Γ.fuzzySize = 15 ∧
      fuzzySigmaIndex Γ = 0 := by
  dsimp only
  let Γ₁ := (⊤ : SimpleGraph (Fin 2)).toFuzzyGraph 1 zero_le_one le_rfl
  let Γ₂ := (⊤ : SimpleGraph (Fin 3)).toFuzzyGraph 1 zero_le_one le_rfl
  let Γ := Γ₁.composition Γ₂
  have hc : Γ.support.Connected := by
    refine SimpleGraph.Connected.of_isUniversal (v := ((0 : Fin 2), (0 : Fin 3))) fun p hp ↦ ?_
    rw [support_adj_iff]
    dsimp [Γ, Γ₁, Γ₂]
    rw [composition_edgeMem]
    by_cases hu : (0 : Fin 2) = p.1
    · have hv : (0 : Fin 3) ≠ p.2 := fun h ↦ hp (Prod.ext hu h)
      simp [hu, hv]
    · simp [hu]
  have hlayer : ∀ u : Fin 2, ∀ v₁ v₂ : Fin 3, v₁ ≠ v₂ → Γ.edgeMem (u, v₁) (u, v₂) = 1 :=
    fun u v₁ v₂ hv ↦ by
      dsimp [Γ, Γ₁, Γ₂]
      rw [composition_edgeMem]
      simp [hv]
  have hcross : ∀ v₁ v₂ : Fin 3, Γ.edgeMem (0, v₁) (1, v₂) = 1 := fun v₁ v₂ ↦ by
    dsimp [Γ, Γ₁, Γ₂]
    rw [composition_edgeMem]
    simp
  have hdeg : ∀ p : Fin 2 × Fin 3, Γ.fuzzyDegree p = 5 := fun p ↦ by
    dsimp [Γ]
    rw [fuzzyDegree_composition_of_vertexMem_eq_one _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)]
    dsimp [Γ₁, Γ₂]
    rw [fuzzyDegree_toFuzzyGraph, fuzzyDegree_toFuzzyGraph,
      SimpleGraph.IsRegularOfDegree.top p.1, SimpleGraph.IsRegularOfDegree.top p.2,
      Fintype.card_fin, Fintype.card_fin]
    norm_num
  have hsize : Γ.fuzzySize = 15 := by
    have hhand := Γ.sum_fuzzyDegree_eq_two_mul_fuzzySize
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul] at hhand
    norm_num at hhand
    linarith
  have hσ : fuzzySigmaIndex Γ = 0 := by
    have havg : Γ.averageFuzzyDegree = 5 := by
      rw [averageFuzzyDegree_def, hsize, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      norm_num
    rw [fuzzySigmaIndex_def]
    simp [hdeg, havg]
  exact ⟨hc, hlayer, hcross, hdeg, hsize, hσ⟩

end FuzzyComposition

end Papers.arxiv_2604_13113
