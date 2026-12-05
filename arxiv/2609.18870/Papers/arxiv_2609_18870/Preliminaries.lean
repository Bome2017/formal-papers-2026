module

/-
Source paper attribution (adapted work):
- Title: A non-trivial bound for 3AP-intersecting families
- Author: Peter Keevash
- Source: arXiv:2609.18870v1, https://arxiv.org/abs/2609.18870
- Copyright: Copyright © 2026 Peter Keevash (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "as is", without warranties or conditions of any kind
  (see Section 5 of CC BY 4.0).
- Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
  from the source preprint above.
- Non-endorsement: Nothing in this formalization constitutes or implies endorsement by the
  licensor or original author.
-/

public import PaperLib.Combinatorics.HypergraphRegularity.ContainerTransference
public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-!
# Preliminaries for $H$-Intersecting Families, $\mathbb{F}_2^V$ Sumsets, and 3AP Hypergraphs

Foundational definitions, equivalences, measure bridges, and $3$-term arithmetic progression
hypergraph properties supporting the formalization of Peter Keevash, *A non-trivial bound for
3AP-intersecting families* (`arXiv:2609.18870v1`):

1. **$H$-intersecting families and independent sets**:
   `Papers.arxiv_2609_18870.IsIntersectingFamily`,
   `Papers.arxiv_2609_18870.indepFinset`, and pair-codegree characterization
   `Papers.arxiv_2609_18870.maxCodegree_two_le_iff`.
2. **Indicator vectors $\mathcal{P}(V) \simeq \mathbb{F}_2^V$ and sumset disjointness**:
   `Papers.arxiv_2609_18870.indicatorZModTwoEquiv`, `Papers.arxiv_2609_18870.indepVecFinset`,
   generation of $\mathbb{F}_2^V$ by $\mathcal{I}(H) + \mathcal{I}(H)$ for $2 \le r$
   (`Papers.arxiv_2609_18870.addSubgroup_closure_indepVecFinset_add_self_eq_top`), and the
   sumset disjointness `(F' + \mathcal{I}(H)) \cap (F' + \{\mathbf{1}\}) = \emptyset`
   (`Papers.arxiv_2609_18870.IsIntersectingFamily.disjoint_add_indepVecFinset_add_ones`).
3. **Uniform measure on $\mathbb{F}_2^V$ and Boolean subset bridges**:
   `Papers.arxiv_2609_18870.cubeUniformMeasure`, `Papers.arxiv_2609_18870.boolToZModTwo`,
   `Papers.arxiv_2609_18870.boolToFinset`,
   `Papers.arxiv_2609_18870.boolToZModTwo_mem_indepVecFinset_add_self_iff`, and
   `Papers.arxiv_2609_18870.boolToZModTwo_mem_indepVecFinset_add_self_of_union`.
4. **The 3AP $3$-graph on $\{1, \dots, n\}$**: `Papers.arxiv_2609_18870.threeAPHypergraph`,
   edge and containment characterizations, the sharp pair-codegree bound
   `Papers.arxiv_2609_18870.maxCodegree_threeAPHypergraph_le_three`,
   `Papers.arxiv_2609_18870.IsThreeAPIntersecting`,
   `Papers.arxiv_2609_18870.IsThreeAPIntersectingIcc`, the cardinality-preserving bridge
   `Papers.arxiv_2609_18870.IsThreeAPIntersectingIcc.exists_isThreeAPIntersecting`,
   and non-vacuity witnesses for $n \ge 3$.

## Main declarations

- `Papers.arxiv_2609_18870.maxCodegree_two_le_iff`,
  `Papers.arxiv_2609_18870.IsIntersectingFamily`,
  `Papers.arxiv_2609_18870.indepFinset`, `Papers.arxiv_2609_18870.indepVecFinset`,
  `Papers.arxiv_2609_18870.addSubgroup_closure_indepVecFinset_add_self_eq_top`,
  `Papers.arxiv_2609_18870.IsIntersectingFamily.disjoint_add_indepVecFinset_add_ones`
- `Papers.arxiv_2609_18870.indicatorZModTwoEquiv`,
  `Papers.arxiv_2609_18870.indicatorZModTwoEquiv_symmDiff`,
  `Papers.arxiv_2609_18870.indicatorZModTwoEquiv_sdiff_univ`
- `Papers.arxiv_2609_18870.cubeUniformMeasure`,
  `Papers.arxiv_2609_18870.cubeUniformMeasure_real_coe`,
  `Papers.arxiv_2609_18870.boolToZModTwo`, `Papers.arxiv_2609_18870.boolToFinset`,
  `Papers.arxiv_2609_18870.indicatorZModTwoEquiv_boolToFinset`,
  `Papers.arxiv_2609_18870.boolToZModTwo_mem_indepVecFinset_add_self_iff`,
  `Papers.arxiv_2609_18870.boolToZModTwo_mem_indepVecFinset_add_self_of_union`
- `Papers.arxiv_2609_18870.threeAPHypergraph`,
  `Papers.arxiv_2609_18870.mem_threeAPHypergraph_edges_iff`,
  `Papers.arxiv_2609_18870.exists_edge_subset_threeAPHypergraph_iff`,
  `Papers.arxiv_2609_18870.maxCodegree_threeAPHypergraph_le_three`,
  `Papers.arxiv_2609_18870.IsThreeAPIntersecting`,
  `Papers.arxiv_2609_18870.IsThreeAPIntersectingIcc`,
  `Papers.arxiv_2609_18870.IsThreeAPIntersectingIcc.exists_isThreeAPIntersecting`,
  `Papers.arxiv_2609_18870.exists_nontrivial_isThreeAPIntersecting_witness`

## Source correspondence

All source citations refer to `3APint.tex` (`arXiv:2609.18870v1`):

- Section 1 (`H`-intersecting families, 3AP-intersecting families on `[n]`, pair codegree
  `\Delta_2(H)`, Theorem 1.1, Corollary 1.2):
  `Papers.arxiv_2609_18870.IsIntersectingFamily`,
  `Papers.arxiv_2609_18870.maxCodegree_two_le_iff`,
  `Papers.arxiv_2609_18870.threeAPHypergraph`,
  `Papers.arxiv_2609_18870.maxCodegree_threeAPHypergraph_le_three`,
  `Papers.arxiv_2609_18870.IsThreeAPIntersecting`,
  `Papers.arxiv_2609_18870.IsThreeAPIntersectingIcc`,
  `Papers.arxiv_2609_18870.IsThreeAPIntersectingIcc.exists_isThreeAPIntersecting`.
- Section 2 (indicator vectors in `\mathbb{F}_2^{V(H)}`, independent sets `\mathcal{I}(H)`,
  sumset disjointness, uniform measure `\mu`, random subset `Y_P`, generation by
  `\mathcal{I}(H) + \mathcal{I}(H)`, Lemma 2.2, Lemma 2.3):
  `Papers.arxiv_2609_18870.indicatorZModTwoEquiv`, `Papers.arxiv_2609_18870.indepFinset`,
  `Papers.arxiv_2609_18870.indepVecFinset`,
  `Papers.arxiv_2609_18870.addSubgroup_closure_indepVecFinset_add_self_eq_top`,
  `Papers.arxiv_2609_18870.IsIntersectingFamily.disjoint_add_indepVecFinset_add_ones`,
  `Papers.arxiv_2609_18870.cubeUniformMeasure`, `Papers.arxiv_2609_18870.boolToZModTwo`,
  `Papers.arxiv_2609_18870.boolToFinset`,
  `Papers.arxiv_2609_18870.boolToZModTwo_mem_indepVecFinset_add_self_iff`,
  `Papers.arxiv_2609_18870.boolToZModTwo_mem_indepVecFinset_add_self_of_union`.
-/

public section

namespace Papers.arxiv_2609_18870

open Finset ProbabilityTheory TauCeti TauCeti.UniformHypergraph
open scoped Pointwise symmDiff ENNReal

/-! ### `H`-intersecting families, pair codegrees, and independent sets -/

section IntersectingAndIndep

variable {r : ℕ} {V : Type*}

/-- A finite `r`-uniform hypergraph `H` satisfies `H.maxCodegree 2 ≤ Δ` if and only if every pair
of distinct vertices lies in at most `Δ` hyperedges of `H`. -/
theorem maxCodegree_two_le_iff [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {Δ : ℕ} :
    H.maxCodegree 2 ≤ Δ ↔ ∀ ⦃x y : V⦄, x ≠ y → H.codegree {x, y} ≤ Δ := by
  refine ⟨fun hmax x y hxy ↦ (H.codegree_le_maxCodegree (card_pair hxy)).trans hmax, fun hpair ↦ ?_⟩
  rw [maxCodegree_def, Finset.sup_le_iff]
  intro T hT
  rcases card_eq_two.mp (mem_powersetCard.mp hT).2 with ⟨x, y, hxy, rfl⟩
  exact hpair hxy

/-- A finite family `F : Finset (Finset V)` of vertex subsets is **`H`-intersecting** if `A ∩ B`
contains a hyperedge of `H` for every `A, B ∈ F`. -/
def IsIntersectingFamily [DecidableEq V] (H : UniformHypergraph r V)
    (F : Finset (Finset V)) : Prop :=
  ∀ ⦃A⦄, A ∈ F → ∀ ⦃B⦄, B ∈ F → ∃ e ∈ H.edges, e ⊆ A ∩ B

/-- Definitional unfolding of `IsIntersectingFamily H F`. -/
lemma isIntersectingFamily_def [DecidableEq V] (H : UniformHypergraph r V)
    (F : Finset (Finset V)) :
    IsIntersectingFamily H F = ∀ ⦃A⦄, A ∈ F → ∀ ⦃B⦄, B ∈ F → ∃ e ∈ H.edges, e ⊆ A ∩ B := by
  rfl

/-- Characterization of `IsIntersectingFamily H F`. -/
@[simp, grind =]
lemma isIntersectingFamily_iff [DecidableEq V] {H : UniformHypergraph r V}
    {F : Finset (Finset V)} :
    IsIntersectingFamily H F ↔ ∀ ⦃A⦄, A ∈ F → ∀ ⦃B⦄, B ∈ F → ∃ e ∈ H.edges, e ⊆ A ∩ B := by
  exact Iff.rfl

/-- The empty family is vacuously `H`-intersecting for every uniform hypergraph `H`. -/
@[simp (high)]
lemma isIntersectingFamily_empty [DecidableEq V] (H : UniformHypergraph r V) :
    IsIntersectingFamily H ∅ := by
  simp

/-- Passing to a subfamily preserves the `H`-intersecting property. -/
lemma IsIntersectingFamily.mono [DecidableEq V] {H : UniformHypergraph r V}
    {F G : Finset (Finset V)} (hF : IsIntersectingFamily H F) (hGF : G ⊆ F) :
    IsIntersectingFamily H G :=
  fun _ hA _ hB ↦ hF (hGF hA) (hGF hB)

/-- Every member of an `H`-intersecting family contains a hyperedge of `H`. -/
lemma IsIntersectingFamily.exists_edge_subset [DecidableEq V] {H : UniformHypergraph r V}
    {F : Finset (Finset V)} (hF : IsIntersectingFamily H F) {A : Finset V} (hA : A ∈ F) :
    ∃ e ∈ H.edges, e ⊆ A := by
  simpa using hF hA hA

/-- If `H` has no hyperedges, then the only `H`-intersecting family is `∅`. -/
lemma IsIntersectingFamily.eq_empty_of_edges_eq_empty [DecidableEq V]
    {H : UniformHypergraph r V} {F : Finset (Finset V)}
    (hF : IsIntersectingFamily H F) (hH : H.edges = ∅) : F = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hA ↦
    let ⟨_, he, _⟩ := hF.exists_edge_subset hA
    Finset.notMem_empty _ (hH ▸ he)

/-- The finite family `indepFinset H` of all strong independent sets of `H`. -/
def indepFinset [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) :
    Finset (Finset V) :=
  Finset.univ.filter H.IsStrongIndep

/-- Definitional unfolding of `indepFinset H`. -/
lemma indepFinset_def [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) :
    indepFinset H = Finset.univ.filter H.IsStrongIndep := by
  rfl

/-- Membership characterization of `indepFinset H`. -/
@[simp, grind =]
lemma mem_indepFinset_iff [Fintype V] [DecidableEq V] {H : UniformHypergraph r V}
    {I : Finset V} : I ∈ indepFinset H ↔ H.IsStrongIndep I := by
  rw [indepFinset_def, mem_filter]
  exact and_iff_right (mem_univ I)

/-- For `1 ≤ r`, the empty vertex set belongs to `indepFinset H`. -/
lemma empty_mem_indepFinset [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    (hr : 1 ≤ r) : ∅ ∈ indepFinset H :=
  mem_indepFinset_iff.mpr (H.isStrongIndep_empty hr)

/-- For `2 ≤ r`, every singleton `{v}` belongs to `indepFinset H`. -/
lemma singleton_mem_indepFinset [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    (hr : 2 ≤ r) (v : V) : {v} ∈ indepFinset H := by
  rw [mem_indepFinset_iff, isStrongIndep_iff]
  intro e he hsub
  have hcard := (card_le_card hsub).trans_eq (card_singleton v)
  rw [H.edge_card e he] at hcard
  omega

end IntersectingAndIndep

/-! ### Indicator-vector equivalence `Finset V ≃ (V → ZMod 2)` -/

section IndicatorZModTwo

private lemma zmodTwo_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmodTwo_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

/-- Canonical bijection identifying finite vertex subsets `S : Finset V` with their indicator
vectors in `V → ZMod 2`. -/
def indicatorZModTwoEquiv (V : Type*) [Fintype V] [DecidableEq V] :
    Finset V ≃ (V → ZMod 2) where
  toFun S v := if v ∈ S then 1 else 0
  invFun x := Finset.univ.filter (fun v ↦ x v = 1)
  left_inv S := by
    ext v
    simp only [mem_filter, mem_univ, true_and]
    by_cases hv : v ∈ S
    · simp [hv]
    · simp only [hv, ↓reduceIte, iff_false]
      decide
  right_inv x := by
    ext v
    simp only [mem_filter, mem_univ, true_and]
    rcases zmodTwo_eq_zero_or_one (x v) with h0 | h1
    · simp [h0]
    · simp [h1]

/-- Definitional unfolding of `indicatorZModTwoEquiv`. -/
lemma indicatorZModTwoEquiv_def (V : Type*) [Fintype V] [DecidableEq V] :
    indicatorZModTwoEquiv V =
      { toFun := fun S v ↦ if v ∈ S then 1 else 0
        invFun := fun x ↦ Finset.univ.filter (fun v ↦ x v = 1)
        left_inv := fun S ↦ by
          ext v
          simp only [mem_filter, mem_univ, true_and]
          by_cases hv : v ∈ S
          · simp [hv]
          · simp only [hv, ↓reduceIte, iff_false]
            decide
        right_inv := fun x ↦ by
          ext v
          simp only [mem_filter, mem_univ, true_and]
          rcases zmodTwo_eq_zero_or_one (x v) with h0 | h1
          · simp [h0]
          · simp [h1] } := by
  rfl

/-- Pointwise evaluation of `indicatorZModTwoEquiv`. -/
@[simp, grind =]
lemma indicatorZModTwoEquiv_apply {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (v : V) :
    indicatorZModTwoEquiv V S v = if v ∈ S then 1 else 0 := by
  rfl

/-- Explicit inverse formula for `(indicatorZModTwoEquiv V).symm`. -/
lemma indicatorZModTwoEquiv_symm_apply {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → ZMod 2) :
    (indicatorZModTwoEquiv V).symm x = Finset.univ.filter (fun v ↦ x v = 1) := by
  rfl

/-- Membership characterization for `(indicatorZModTwoEquiv V).symm x`. -/
@[simp, grind =]
lemma mem_indicatorZModTwoEquiv_symm_iff {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → ZMod 2) (v : V) :
    v ∈ (indicatorZModTwoEquiv V).symm x ↔ x v = 1 := by
  simp [indicatorZModTwoEquiv_symm_apply]

/-- The indicator vector of `∅` is `0`. -/
@[simp]
lemma indicatorZModTwoEquiv_empty (V : Type*) [Fintype V] [DecidableEq V] :
    indicatorZModTwoEquiv V ∅ = 0 := by
  ext v
  simp

/-- The indicator vector of `Finset.univ` is the all-ones vector. -/
@[simp]
lemma indicatorZModTwoEquiv_univ (V : Type*) [Fintype V] [DecidableEq V] :
    indicatorZModTwoEquiv V Finset.univ = fun _ ↦ 1 := by
  ext v
  simp

/-- Symmetric difference of subsets corresponds to addition in `V → ZMod 2`. -/
@[simp]
lemma indicatorZModTwoEquiv_symmDiff {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Finset V) :
    indicatorZModTwoEquiv V (A ∆ B) =
      indicatorZModTwoEquiv V A + indicatorZModTwoEquiv V B := by
  ext v
  by_cases hA : v ∈ A <;> by_cases hB : v ∈ B <;>
    simp only [Pi.add_apply, indicatorZModTwoEquiv_apply, mem_symmDiff, hA, hB, ↓reduceIte,
      not_false_eq_true, not_true_eq_false, and_true, and_false, or_true, or_false, add_zero,
      zero_add, zmodTwo_one_add_one]

/-- Complementing `A` inside `Finset.univ` corresponds to adding the all-ones vector. -/
lemma indicatorZModTwoEquiv_sdiff_univ {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) :
    indicatorZModTwoEquiv V (Finset.univ \ A) =
      indicatorZModTwoEquiv V A + fun _ ↦ 1 := by
  ext v
  by_cases hA : v ∈ A <;>
    simp only [Pi.add_apply, indicatorZModTwoEquiv_apply, mem_sdiff, mem_univ, true_and, hA,
      ↓reduceIte, not_false_eq_true, not_true_eq_false, zero_add, zmodTwo_one_add_one]

end IndicatorZModTwo

/-! ### Independent-set vectors, generation, and sumset disjointness -/

section IndepVecAndDisjointness

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- The image `indepVecFinset H` of `indepFinset H` inside `V → ZMod 2` under indicator vectors. -/
def indepVecFinset (H : UniformHypergraph r V) : Finset (V → ZMod 2) :=
  (indepFinset H).map (indicatorZModTwoEquiv V).toEmbedding

/-- Definitional unfolding of `indepVecFinset H`. -/
lemma indepVecFinset_def (H : UniformHypergraph r V) :
    indepVecFinset H = (indepFinset H).map (indicatorZModTwoEquiv V).toEmbedding := by
  rfl

/-- Membership characterization of `indepVecFinset H`. -/
@[simp, grind =]
lemma mem_indepVecFinset_iff {H : UniformHypergraph r V} {x : V → ZMod 2} :
    x ∈ indepVecFinset H ↔ H.IsStrongIndep ((indicatorZModTwoEquiv V).symm x) := by
  rw [indepVecFinset_def, mem_map]
  constructor
  · rintro ⟨I, hI, rfl⟩
    simpa using mem_indepFinset_iff.mp hI
  · intro hI
    exact ⟨(indicatorZModTwoEquiv V).symm x, mem_indepFinset_iff.mpr hI, by simp⟩

/-- For `1 ≤ r`, the zero vector `0` belongs to `indepVecFinset H`. -/
lemma zero_mem_indepVecFinset (H : UniformHypergraph r V) (hr : 1 ≤ r) :
    0 ∈ indepVecFinset H := by
  rw [← indicatorZModTwoEquiv_empty V, mem_indepVecFinset_iff, Equiv.symm_apply_apply]
  exact H.isStrongIndep_empty hr

/-- For `2 ≤ r`, every standard basis vector `Pi.single v 1` belongs to `indepVecFinset H`. -/
lemma single_mem_indepVecFinset (H : UniformHypergraph r V) (hr : 2 ≤ r) (v : V) :
    Pi.single v (1 : ZMod 2) ∈ indepVecFinset H := by
  have hsingle : indicatorZModTwoEquiv V {v} = Pi.single v (1 : ZMod 2) := by
    ext w
    rw [indicatorZModTwoEquiv_apply, Pi.single_apply]
    simp [mem_singleton]
  rw [← hsingle, mem_indepVecFinset_iff, Equiv.symm_apply_apply]
  exact mem_indepFinset_iff.mp (singleton_mem_indepFinset H hr v)

/-- For `2 ≤ r`, the sumset `indepVecFinset H + indepVecFinset H` generates `V → ZMod 2`. -/
theorem addSubgroup_closure_indepVecFinset_add_self_eq_top (H : UniformHypergraph r V)
    (hr : 2 ≤ r) :
    AddSubgroup.closure
      (((indepVecFinset H + indepVecFinset H : Finset (V → ZMod 2)) : Set (V → ZMod 2))) =
      ⊤ := by
  rw [eq_top_iff]
  intro x _
  have h0 : (0 : V → ZMod 2) ∈ indepVecFinset H := zero_mem_indepVecFinset H (by omega)
  have hsingle_mem : ∀ v : V,
      Pi.single v (1 : ZMod 2) ∈
        AddSubgroup.closure
          (((indepVecFinset H + indepVecFinset H : Finset (V → ZMod 2)) : Set (V → ZMod 2))) :=
    fun v ↦ AddSubgroup.subset_closure <| by
      rw [Finset.mem_coe]
      simpa using Finset.add_mem_add (single_mem_indepVecFinset H hr v) h0
  have hx_eq : x = ∑ v ∈ (indicatorZModTwoEquiv V).symm x, Pi.single v (1 : ZMod 2) := by
    ext w
    rw [Finset.sum_apply]
    simp only [Pi.single_apply, Finset.sum_ite_eq, mem_indicatorZModTwoEquiv_symm_iff]
    rcases zmodTwo_eq_zero_or_one (x w) with hxw | hxw
    · simp [hxw]
    · simp [hxw]
  rw [hx_eq]
  exact AddSubgroup.sum_mem _ fun v _ ↦ hsingle_mem v

/-- Sumset disjointness for `H`-intersecting families: if `F` is `H`-intersecting and `F'` is
its image in `V → ZMod 2`, then `F' + indepVecFinset H` is disjoint from `F' + {1}`. -/
theorem IsIntersectingFamily.disjoint_add_indepVecFinset_add_ones
    {H : UniformHypergraph r V} {F : Finset (Finset V)} (hF : IsIntersectingFamily H F) :
    Disjoint (F.map (indicatorZModTwoEquiv V).toEmbedding + indepVecFinset H)
      (F.map (indicatorZModTwoEquiv V).toEmbedding +
        ({fun _ : V ↦ (1 : ZMod 2)} : Finset (V → ZMod 2))) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rcases Finset.mem_add.mp hx1 with ⟨a, ha, i, hi, hadd1⟩
  rcases Finset.mem_add.mp hx2 with ⟨b, hb, o, ho, hadd2⟩
  rw [Finset.mem_singleton] at ho
  subst ho
  rcases Finset.mem_map.mp ha with ⟨A, hAF, rfl⟩
  rcases Finset.mem_map.mp hb with ⟨B, hBF, rfl⟩
  dsimp only [Equiv.coe_toEmbedding] at hadd1 hadd2
  let I := (indicatorZModTwoEquiv V).symm i
  have hI : H.IsStrongIndep I := mem_indepVecFinset_iff.mp hi
  rw [isStrongIndep_iff] at hI
  have hAB : A ∩ B ⊆ I := by
    intro v hv
    have hvA : v ∈ A := (Finset.mem_inter.mp hv).1
    have hvB : v ∈ B := (Finset.mem_inter.mp hv).2
    have hpt :
        (indicatorZModTwoEquiv V A + i) v =
          (indicatorZModTwoEquiv V B + fun _ : V ↦ (1 : ZMod 2)) v := by
      rw [hadd1, hadd2]
    simp only [Pi.add_apply, indicatorZModTwoEquiv_apply, hvA, hvB, ↓reduceIte] at hpt
    have hiv : i v = 1 := by
      rcases zmodTwo_eq_zero_or_one (i v) with h0 | h1
      · exfalso
        rw [h0] at hpt
        revert hpt
        decide
      · exact h1
    exact (mem_indicatorZModTwoEquiv_symm_iff i v).mpr hiv
  rcases hF hAF hBF with ⟨e, heH, heAB⟩
  exact hI e heH (heAB.trans hAB)

end IndepVecAndDisjointness

/-! ### Uniform measure on `V → ZMod 2` and Boolean subset bridges -/

section CubeAndBoolBridges

open MeasureTheory

/-- Uniform probability measure on the finite Boolean cube `V → ZMod 2`. -/
noncomputable def cubeUniformMeasure (V : Type*) [Fintype V] :
    MeasureTheory.Measure (V → ZMod 2) :=
  ((2 : ℝ≥0∞) ^ Fintype.card V)⁻¹ • MeasureTheory.Measure.count

/-- Definitional unfolding of `cubeUniformMeasure`. -/
lemma cubeUniformMeasure_def (V : Type*) [Fintype V] :
    cubeUniformMeasure V =
      ((2 : ℝ≥0∞) ^ Fintype.card V)⁻¹ • MeasureTheory.Measure.count := by
  rfl

/-- Alternate expression for `cubeUniformMeasure` via `Fintype.card`. -/
lemma cubeUniformMeasure_eq_inv_card_smul (V : Type*) [Fintype V] [DecidableEq V] :
    cubeUniformMeasure V =
      ((Fintype.card (V → ZMod 2) : ℝ≥0∞)⁻¹) • MeasureTheory.Measure.count := by
  rw [cubeUniformMeasure_def, Fintype.card_fun, ZMod.card]
  push_cast
  rfl

/-- `cubeUniformMeasure V` is a probability measure. -/
instance instIsProbabilityMeasureCubeUniformMeasure (V : Type*) [Fintype V] :
    IsProbabilityMeasure (cubeUniformMeasure V) := by
  classical
  refine ⟨?_⟩
  rw [cubeUniformMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
  push_cast
  refine ENNReal.inv_mul_cancel ?_ ?_
  · exact pow_ne_zero _ (by norm_num)
  · exact ENNReal.pow_ne_top (by norm_num)

/-- The real `cubeUniformMeasure` of any finite subset `A : Finset (V → ZMod 2)` equals
`#A / 2 ^ |V|`. -/
@[simp, grind =]
theorem cubeUniformMeasure_real_coe (V : Type*) [Fintype V]
    (A : Finset (V → ZMod 2)) :
    (cubeUniformMeasure V).real (A : Set (V → ZMod 2)) =
      (#A : ℝ) / (2 : ℝ) ^ Fintype.card V := by
  classical
  rw [cubeUniformMeasure_eq_inv_card_smul, measureReal_def, smul_apply, smul_eq_mul,
    Measure.count_apply_finset, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Fintype.card_fun, ZMod.card]
  push_cast
  ring

/-- Converts a Boolean configuration `ω : ι → Bool` into an indicator vector in `ι → ZMod 2`. -/
def boolToZModTwo {ι : Type*} (ω : ι → Bool) : ι → ZMod 2 :=
  fun i ↦ if ω i then 1 else 0

/-- Definitional unfolding of `boolToZModTwo`. -/
lemma boolToZModTwo_def {ι : Type*} (ω : ι → Bool) :
    boolToZModTwo ω = fun i ↦ if ω i then 1 else 0 := by
  rfl

/-- Pointwise evaluation of `boolToZModTwo`. -/
@[simp, grind =]
lemma boolToZModTwo_apply {ι : Type*} (ω : ι → Bool) (i : ι) :
    boolToZModTwo ω i = if ω i then 1 else 0 := by
  rfl

/-- Converts a Boolean configuration `ω : ι → Bool` on a finite type into the finite subset
`{i | ω i = true}`. -/
def boolToFinset {ι : Type*} [Fintype ι] (ω : ι → Bool) : Finset ι :=
  Finset.univ.filter (fun i ↦ ω i = true)

/-- Definitional unfolding of `boolToFinset`. -/
lemma boolToFinset_def {ι : Type*} [Fintype ι] (ω : ι → Bool) :
    boolToFinset ω = Finset.univ.filter (fun i ↦ ω i = true) := by
  rfl

/-- Membership characterization of `boolToFinset`. -/
@[simp, grind =]
lemma mem_boolToFinset_iff {ι : Type*} [Fintype ι] (ω : ι → Bool) (i : ι) :
    i ∈ boolToFinset ω ↔ ω i = true := by
  rw [boolToFinset_def, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ i)

/-- `indicatorZModTwoEquiv` maps `boolToFinset ω` to `boolToZModTwo ω`. -/
@[simp]
theorem indicatorZModTwoEquiv_boolToFinset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ω : ι → Bool) :
    indicatorZModTwoEquiv ι (boolToFinset ω) = boolToZModTwo ω := by
  ext i
  simp [indicatorZModTwoEquiv_apply, boolToZModTwo_apply]

/-- A Boolean configuration `ω` lies in `indepVecFinset H + indepVecFinset H` (under
`boolToZModTwo`) if and only if `boolToFinset ω` is the symmetric difference of two strong
independent sets of `H`. -/
theorem boolToZModTwo_mem_indepVecFinset_add_self_iff {r : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {H : UniformHypergraph r ι} {ω : ι → Bool} :
    boolToZModTwo ω ∈ indepVecFinset H + indepVecFinset H ↔
      ∃ I₁ ∈ indepFinset H, ∃ I₂ ∈ indepFinset H, boolToFinset ω = I₁ ∆ I₂ := by
  rw [Finset.mem_add]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    refine ⟨(indicatorZModTwoEquiv ι).symm x,
      mem_indepFinset_iff.mpr (mem_indepVecFinset_iff.mp hx),
      (indicatorZModTwoEquiv ι).symm y,
      mem_indepFinset_iff.mpr (mem_indepVecFinset_iff.mp hy), ?_⟩
    apply (indicatorZModTwoEquiv ι).injective
    rw [indicatorZModTwoEquiv_boolToFinset, indicatorZModTwoEquiv_symmDiff,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, hxy]
  · rintro ⟨I₁, hI₁, I₂, hI₂, hω⟩
    refine ⟨indicatorZModTwoEquiv ι I₁, ?_, indicatorZModTwoEquiv ι I₂, ?_, ?_⟩
    · rw [mem_indepVecFinset_iff, Equiv.symm_apply_apply]
      exact mem_indepFinset_iff.mp hI₁
    · rw [mem_indepVecFinset_iff, Equiv.symm_apply_apply]
      exact mem_indepFinset_iff.mp hI₂
    · rw [← indicatorZModTwoEquiv_symmDiff, ← hω, indicatorZModTwoEquiv_boolToFinset]

/-- If `boolToFinset ω` is covered by the union of two strong independent sets `I₁` and `I₂` of
`H`, then `boolToZModTwo ω ∈ indepVecFinset H + indepVecFinset H`. -/
theorem boolToZModTwo_mem_indepVecFinset_add_self_of_union {r : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {H : UniformHypergraph r ι} {ω : ι → Bool} {I₁ I₂ : Finset ι}
    (h₁ : H.IsStrongIndep I₁) (h₂ : H.IsStrongIndep I₂) (hω : boolToFinset ω = I₁ ∪ I₂) :
    boolToZModTwo ω ∈ indepVecFinset H + indepVecFinset H := by
  rw [boolToZModTwo_mem_indepVecFinset_add_self_iff]
  refine ⟨I₁, mem_indepFinset_iff.mpr h₁,
    I₂ \ I₁, mem_indepFinset_iff.mpr (h₂.subset Finset.sdiff_subset), ?_⟩
  rw [hω]
  ext i
  simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_sdiff]
  tauto

end CubeAndBoolBridges

/-! ### The 3AP $3$-graph on `[n]` and `IsThreeAPIntersecting` -/

section ThreeAPHypergraph

/-- The `3`-uniform hypergraph on `{1, ..., n}` whose edges are all non-trivial `3`-term
arithmetic progressions contained in `{1, ..., n}`. -/
def threeAPHypergraph (n : ℕ) : UniformHypergraph 3 ↥(Finset.Icc 1 n) where
  edges := ((Finset.univ : Finset ↥(Finset.Icc 1 n)).powersetCard 3).filter
    (fun e ↦ ¬ ThreeAPFree ((e.map (Function.Embedding.subtype _) : Finset ℕ) : Set ℕ))
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `threeAPHypergraph`. -/
lemma threeAPHypergraph_def (n : ℕ) :
    threeAPHypergraph n =
      ⟨((Finset.univ : Finset ↥(Finset.Icc 1 n)).powersetCard 3).filter
        (fun e ↦ ¬ ThreeAPFree ((e.map (Function.Embedding.subtype _) : Finset ℕ) : Set ℕ)),
        fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by
  rfl

/-- The hyperedge finset of `threeAPHypergraph n`. -/
lemma edges_threeAPHypergraph (n : ℕ) :
    (threeAPHypergraph n).edges =
      ((Finset.univ : Finset ↥(Finset.Icc 1 n)).powersetCard 3).filter
        (fun e ↦ ¬ ThreeAPFree ((e.map (Function.Embedding.subtype _) : Finset ℕ) : Set ℕ)) := by
  rfl

private lemma not_threeAPFree_nat_iff {s : Set ℕ} :
    ¬ ThreeAPFree s ↔ ∃ a d : ℕ, 1 ≤ d ∧ a ∈ s ∧ a + d ∈ s ∧ a + 2 * d ∈ s := by
  constructor
  · intro h
    simp only [ThreeAPFree, not_forall, exists_prop] at h
    rcases h with ⟨x, hx, y, hy, z, hz, hsum, hne⟩
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · refine ⟨x, y - x, by omega, hx, ?_, ?_⟩
      · convert hy using 1; omega
      · convert hz using 1; omega
    · refine ⟨z, y - z, by omega, hz, ?_, ?_⟩
      · convert hy using 1; omega
      · convert hx using 1; omega
  · rintro ⟨a, d, hd, ha, had, ha2d⟩ hfree
    have heq := hfree ha had ha2d (by omega)
    omega

/-- A subset `e` of `{1, ..., n}` is an edge of `threeAPHypergraph n` if and only if `#e = 3`
and its image in `ℕ` is `{a, a + d, a + 2 * d}` for some `a, d : ℕ` with `1 ≤ d`. -/
theorem mem_threeAPHypergraph_edges_iff {n : ℕ} {e : Finset ↥(Finset.Icc 1 n)} :
    e ∈ (threeAPHypergraph n).edges ↔
      #e = 3 ∧ ∃ a d : ℕ, 1 ≤ d ∧
        e.map (Function.Embedding.subtype _) = {a, a + d, a + 2 * d} := by
  rw [edges_threeAPHypergraph, mem_filter, mem_powersetCard]
  simp only [subset_univ, true_and]
  constructor
  · rintro ⟨hcard, hnot⟩
    refine ⟨hcard, ?_⟩
    rw [not_threeAPFree_nat_iff] at hnot
    rcases hnot with ⟨a, d, hd, ha, had, ha2d⟩
    refine ⟨a, d, hd, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ha
      · exact had
      · exact ha2d
    · have hc3 : #({a, a + d, a + 2 * d} : Finset ℕ) = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp; omega
        · simp; omega
      rw [card_map, hcard, hc3]
  · rintro ⟨hcard, a, d, hd, hmap⟩
    refine ⟨hcard, ?_⟩
    rw [not_threeAPFree_nat_iff]
    refine ⟨a, d, hd, ?_, ?_, ?_⟩
    · rw [Finset.mem_coe, hmap]; simp
    · rw [Finset.mem_coe, hmap]; simp
    · rw [Finset.mem_coe, hmap]; simp

/-- A subset `A` of `{1, ..., n}` contains an edge of `threeAPHypergraph n` if and only if its
image in `ℕ` is not `ThreeAPFree`. -/
theorem exists_edge_subset_threeAPHypergraph_iff {n : ℕ}
    {A : Finset ↥(Finset.Icc 1 n)} :
    (∃ e ∈ (threeAPHypergraph n).edges, e ⊆ A) ↔
      ¬ ThreeAPFree ((A.map (Function.Embedding.subtype _) : Finset ℕ) : Set ℕ) := by
  constructor
  · rintro ⟨e, he, heA⟩ hfree
    have hsub :
        ((e.map (Function.Embedding.subtype _) : Finset ℕ) : Set ℕ) ⊆
          ((A.map (Function.Embedding.subtype _) : Finset ℕ) : Set ℕ) :=
      Finset.coe_subset.mpr (Finset.map_subset_map.mpr heA)
    rw [edges_threeAPHypergraph, mem_filter] at he
    exact he.2 (hfree.mono hsub)
  · intro hnot
    rw [Finset.coe_map, not_threeAPFree_nat_iff] at hnot
    rcases hnot with ⟨a, d, hd, ha, had, ha2d⟩
    simp only [Set.mem_image, Finset.mem_coe, Function.Embedding.coe_subtype] at ha had ha2d
    rcases ha with ⟨x, hxA, rfl⟩
    rcases had with ⟨y, hyA, hy_eq⟩
    rcases ha2d with ⟨z, hzA, hz_eq⟩
    have hxy : x ≠ y := fun h ↦ by subst h; omega
    have hxz : x ≠ z := fun h ↦ by subst h; omega
    have hyz : y ≠ z := fun h ↦ by subst h; omega
    refine ⟨{x, y, z}, mem_threeAPHypergraph_edges_iff.mpr ⟨?_, x.1, d, hd, ?_⟩, ?_⟩
    · rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · exact Finset.notMem_singleton.mpr hyz
      · simp [hxy, hxz]
    · ext w
      simp [hy_eq, hz_eq]
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption

private lemma threeAPHypergraph_codegree_pair_le_of_lt {n : ℕ}
    {x y : ↥(Finset.Icc 1 n)} (hxy : x.1 < y.1) :
    (threeAPHypergraph n).codegree {x, y} ≤ 3 := by
  rw [codegree_def]
  let candidates : Finset (Finset ℕ) :=
    {{x.1, y.1, 2 * y.1 - x.1}, {2 * x.1 - y.1, x.1, y.1}, {x.1, (x.1 + y.1) / 2, y.1}}
  have hcard_cand : #candidates ≤ 3 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  have hsub :
      ((threeAPHypergraph n).edges.filter ({x, y} ⊆ ·)).image
          (Finset.map (Function.Embedding.subtype _)) ⊆ candidates := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨e, he, rfl⟩
    rcases mem_filter.mp he with ⟨heE, hsub_xy⟩
    rcases mem_threeAPHypergraph_edges_iff.mp heE with ⟨_, a, d, hd, hmap⟩
    have hx_mem : x.1 ∈ ({a, a + d, a + 2 * d} : Finset ℕ) := by
      rw [← hmap, mem_map]
      exact ⟨x, hsub_xy (mem_insert_self x {y}), rfl⟩
    have hy_mem : y.1 ∈ ({a, a + d, a + 2 * d} : Finset ℕ) := by
      rw [← hmap, mem_map]
      exact ⟨y, hsub_xy (mem_insert_of_mem (mem_singleton_self y)), rfl⟩
    simp only [mem_insert, mem_singleton] at hx_mem hy_mem
    rw [hmap]
    rcases hx_mem with hx1 | hx2 | hx3 <;> rcases hy_mem with hy1 | hy2 | hy3
    · exfalso; omega
    · refine mem_insert.mpr (Or.inl ?_)
      ext t; simp only [mem_insert, mem_singleton]; omega
    · refine mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr ?_))
      ext t; simp only [mem_insert, mem_singleton]; omega
    · exfalso; omega
    · exfalso; omega
    · refine mem_insert_of_mem (mem_insert.mpr (Or.inl ?_))
      ext t; simp only [mem_insert, mem_singleton]; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  have hinj : Function.Injective
      (Finset.map (Function.Embedding.subtype (· ∈ Finset.Icc 1 n))) :=
    Finset.map_injective _
  calc #((threeAPHypergraph n).edges.filter ({x, y} ⊆ ·))
      = #(((threeAPHypergraph n).edges.filter ({x, y} ⊆ ·)).image
          (Finset.map (Function.Embedding.subtype _))) :=
        (card_image_of_injective _ hinj).symm
    _ ≤ #candidates := card_le_card hsub
    _ ≤ 3 := hcard_cand

/-- Every pair of distinct vertices in `{1, ..., n}` belongs to at most `3` edges of
`threeAPHypergraph n`. -/
theorem maxCodegree_threeAPHypergraph_le_three (n : ℕ) :
    (threeAPHypergraph n).maxCodegree 2 ≤ 3 := by
  rw [maxCodegree_two_le_iff]
  intro x y hxy
  have hval : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · exact threeAPHypergraph_codegree_pair_le_of_lt hlt
  · rw [Finset.pair_comm]
    exact threeAPHypergraph_codegree_pair_le_of_lt hgt

/-- A family `F` of subsets of `{1, ..., n}` is **3AP-intersecting** if it is
`threeAPHypergraph n`-intersecting. -/
def IsThreeAPIntersecting (n : ℕ) (F : Finset (Finset ↥(Finset.Icc 1 n))) : Prop :=
  IsIntersectingFamily (threeAPHypergraph n) F

/-- Definitional unfolding of `IsThreeAPIntersecting`. -/
lemma isThreeAPIntersecting_def (n : ℕ) (F : Finset (Finset ↥(Finset.Icc 1 n))) :
    IsThreeAPIntersecting n F = IsIntersectingFamily (threeAPHypergraph n) F := by
  rfl

/-- Characterization of `IsThreeAPIntersecting`. -/
@[simp, grind =]
lemma isThreeAPIntersecting_iff {n : ℕ} {F : Finset (Finset ↥(Finset.Icc 1 n))} :
    IsThreeAPIntersecting n F ↔ IsIntersectingFamily (threeAPHypergraph n) F := by
  exact Iff.rfl

/-- Non-vacuity benchmark for `threeAPHypergraph` and `IsThreeAPIntersecting`: for `3 ≤ n`,
`{1, 2, 3}` gives an edge `e ∈ (threeAPHypergraph n).edges`, the principal star of subsets of
`{1, ..., n}` containing `e` is `IsThreeAPIntersecting n` of cardinality `2 ^ (n - 3)`, and
`{∅}` is not `IsThreeAPIntersecting n`. -/
theorem exists_nontrivial_isThreeAPIntersecting_witness {n : ℕ} (hn : 3 ≤ n) :
    ∃ e ∈ (threeAPHypergraph n).edges,
      e.map (Function.Embedding.subtype _) = {1, 2, 3} ∧
      IsThreeAPIntersecting n
        ((Finset.univ : Finset (Finset ↥(Finset.Icc 1 n))).filter (e ⊆ ·)) ∧
      #((Finset.univ : Finset (Finset ↥(Finset.Icc 1 n))).filter (e ⊆ ·)) = 2 ^ (n - 3) ∧
      ¬ IsThreeAPIntersecting n ({∅} : Finset (Finset ↥(Finset.Icc 1 n))) := by
  let v1 : ↥(Finset.Icc 1 n) := ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let v2 : ↥(Finset.Icc 1 n) := ⟨2, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let v3 : ↥(Finset.Icc 1 n) := ⟨3, mem_Icc.mpr ⟨by omega, hn⟩⟩
  let e : Finset ↥(Finset.Icc 1 n) := {v1, v2, v3}
  have hv12 : v1 ≠ v2 := fun h ↦ by
    have hval := congrArg Subtype.val h
    simp [v1, v2] at hval
  have hv13 : v1 ≠ v3 := fun h ↦ by
    have hval := congrArg Subtype.val h
    simp [v1, v3] at hval
  have hv23 : v2 ≠ v3 := fun h ↦ by
    have hval := congrArg Subtype.val h
    simp [v2, v3] at hval
  have he_card : #e = 3 := by
    dsimp [e]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · exact Finset.notMem_singleton.mpr hv23
    · simp [hv12, hv13]
  have he_map : e.map (Function.Embedding.subtype _) = {1, 2, 3} := by
    ext x
    simp [e, v1, v2, v3]
  have he_mem : e ∈ (threeAPHypergraph n).edges :=
    mem_threeAPHypergraph_edges_iff.mpr ⟨he_card, 1, 1, le_rfl, he_map⟩
  refine ⟨e, he_mem, he_map, ?_, ?_, ?_⟩
  · rw [isThreeAPIntersecting_iff, isIntersectingFamily_iff]
    intro A hA B hB
    exact ⟨e, he_mem, Finset.subset_inter (mem_filter.mp hA).2 (mem_filter.mp hB).2⟩
  · have hbij :
        #((Finset.univ : Finset (Finset ↥(Finset.Icc 1 n))).filter (e ⊆ ·)) =
          #((Finset.univ \ e).powerset) := by
      refine card_bij (fun A _ ↦ A \ e) ?_ ?_ ?_
      · intro A _
        exact mem_powerset.mpr (sdiff_subset_sdiff (subset_univ A) Subset.rfl)
      · intro A₁ hA₁ A₂ hA₂ hEq
        rw [← union_sdiff_of_subset (mem_filter.mp hA₁).2,
          ← union_sdiff_of_subset (mem_filter.mp hA₂).2, hEq]
      · intro B hB
        have hdisj : Disjoint e B :=
          Disjoint.mono_right (mem_powerset.mp hB) disjoint_sdiff_self_right
        exact ⟨e ∪ B, mem_filter.mpr ⟨mem_univ _, subset_union_left⟩,
          union_sdiff_cancel_left hdisj⟩
    rw [hbij, card_powerset, card_sdiff_of_subset (subset_univ e), card_univ,
      Fintype.card_coe, Nat.card_Icc, Nat.add_sub_cancel, he_card]
  · intro hEmpty
    rw [isThreeAPIntersecting_iff] at hEmpty
    rcases hEmpty.exists_edge_subset (mem_singleton_self ∅) with ⟨e', he', he'sub⟩
    have hcard := (threeAPHypergraph n).edge_card e' he'
    rw [subset_empty.mp he'sub, card_empty] at hcard
    omega

end ThreeAPHypergraph

/-! ### `Finset` 3AP-intersecting families on `{1, ..., n}` -/

section ThreeAPIntersectingIcc

/-- A finite family `F : Finset (Finset ℕ)` is **3AP-intersecting on `{1, ..., n}`** if every
member lies in `{1, ..., n}` and the intersection of every two members is not `ThreeAPFree`. -/
def IsThreeAPIntersectingIcc (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ ⦃A⦄, A ∈ F → A ⊆ Finset.Icc 1 n) ∧
    ∀ ⦃A⦄, A ∈ F → ∀ ⦃B⦄, B ∈ F → ¬ ThreeAPFree ((A ∩ B : Finset ℕ) : Set ℕ)

/-- Definitional unfolding of `IsThreeAPIntersectingIcc`. -/
lemma isThreeAPIntersectingIcc_def (n : ℕ) (F : Finset (Finset ℕ)) :
    IsThreeAPIntersectingIcc n F =
      ((∀ ⦃A⦄, A ∈ F → A ⊆ Finset.Icc 1 n) ∧
        ∀ ⦃A⦄, A ∈ F → ∀ ⦃B⦄, B ∈ F → ¬ ThreeAPFree ((A ∩ B : Finset ℕ) : Set ℕ)) := by
  rfl

/-- Characterization of `IsThreeAPIntersectingIcc`. -/
@[simp, grind =]
lemma isThreeAPIntersectingIcc_iff {n : ℕ} {F : Finset (Finset ℕ)} :
    IsThreeAPIntersectingIcc n F ↔
      (∀ ⦃A⦄, A ∈ F → A ⊆ Finset.Icc 1 n) ∧
        ∀ ⦃A⦄, A ∈ F → ∀ ⦃B⦄, B ∈ F → ¬ ThreeAPFree ((A ∩ B : Finset ℕ) : Set ℕ) := by
  exact Iff.rfl

/-- Cardinality-preserving bridge from `IsThreeAPIntersectingIcc n` on `Finset ℕ` to
`IsThreeAPIntersecting n` on subsets of `↥(Finset.Icc 1 n)`. -/
theorem IsThreeAPIntersectingIcc.exists_isThreeAPIntersecting {n : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsThreeAPIntersectingIcc n F) :
    ∃ F' : Finset (Finset ↥(Finset.Icc 1 n)),
      IsThreeAPIntersecting n F' ∧ #F' = #F := by
  classical
  let lift : Finset ℕ → Finset ↥(Finset.Icc 1 n) := Finset.subtype (· ∈ Finset.Icc 1 n)
  let F' : Finset (Finset ↥(Finset.Icc 1 n)) := F.image lift
  have hmap_lift : ∀ {A : Finset ℕ}, A ⊆ Finset.Icc 1 n →
      (lift A).map (Function.Embedding.subtype _) = A := by
    intro A hA
    ext x
    simp only [mem_map, Function.Embedding.coe_subtype, Subtype.exists, lift, mem_subtype,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hxA⟩ ↦ hxA, fun hxA ↦ ⟨hA hxA, hxA⟩⟩
  refine ⟨F', ?_, ?_⟩
  · rw [isThreeAPIntersecting_iff, isIntersectingFamily_iff]
    intro A' hA' B' hB'
    rcases mem_image.mp hA' with ⟨A, hAF, rfl⟩
    rcases mem_image.mp hB' with ⟨B, hBF, rfl⟩
    rw [exists_edge_subset_threeAPHypergraph_iff]
    have hinter_map :
        (lift A ∩ lift B).map (Function.Embedding.subtype _) = A ∩ B := by
      have hsub : lift A ∩ lift B = lift (A ∩ B) := by
        ext x
        simp [lift]
      rw [hsub]
      exact hmap_lift (inter_subset_left.trans (hF.1 hAF))
    rw [hinter_map]
    exact hF.2 hAF hBF
  · refine card_image_of_injOn fun A hA B hB hEq ↦ ?_
    have h1 := hmap_lift (hF.1 hA)
    have h2 := hmap_lift (hF.1 hB)
    rw [← h1, ← h2, hEq]

end ThreeAPIntersectingIcc

end Papers.arxiv_2609_18870
