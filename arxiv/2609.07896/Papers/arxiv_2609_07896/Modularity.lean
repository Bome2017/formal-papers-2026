module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Koshelev, "Modularity in planted
   partition model", arXiv:2609.07896, https://arxiv.org/abs/2609.07896, DOI:
   https://doi.org/10.1007/s10287-023-00466-y. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedGraph.Covering
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Field

/-!
# Weighted Graph Edge Weights and Modularity

This module formalizes Section 1's weighted graph modularity framework (Definitions 1.2–1.5 in
their weighted generalization) of Mikhail Koshelev, *Modularity in planted partition model*
(`arXiv:2609.07896`):

- Ordered inter-set edge weight `interWeight`, intra-set edge weight `subsetWeight`, finite
  degree-sum formula `weightedDegree_eq_sum`, and total graph weight `totalWeight`.
- Partition edge contribution `edgeContribution` (together with its cut-complement rewrite
  `1 - ∑ A ∈ P.parts, e(A, Aᶜ) / (2 e(G))`), degree tax `degreeTax` (and its `d`-regular
  specialization `degreeTax_of_isRegularWeight`), partition modularity `partitionModularity`, and
  maximum modularity `modularity` (`q*(G)`), along with universal bounds `0 ≤ modularity w` and
  `modularity w ≤ 1`.

## Main declarations

- `interWeight`, `subsetWeight`, `totalWeight`, `weightedDegree_eq_sum`,
  `sum_parts_subsetWeight_add_interWeight_compl`, `sum_parts_subsetWeight_le_totalWeight`.
- `edgeContribution`, `edgeContribution_eq_one_sub`, `degreeTax`, `degreeTax_of_isRegularWeight`,
  `partitionModularity`, `partitionModularity_eq_one_sub`, `partitionModularity_top`.
- `modularity`, `partitionModularity_le_modularity`, `modularity_le_iff`,
  `exists_partitionModularity_eq_modularity`, `modularity_nonneg`, `modularity_le_one`.

## Source correspondence

`main.tex` (Section 1, lines 87–126):
- Definition 1.2 (`main.tex:87-93`): `edgeContribution`, `edgeContribution_eq_one_sub`.
- Definition 1.3 (`main.tex:95-97`): `degreeTax`, `degreeTax_of_isRegularWeight`.
- Definition 1.4 (`main.tex:101-107`): `partitionModularity`, `partitionModularity_eq_one_sub`.
- Definition 1.5 (`main.tex:111-116`): `modularity`, `modularity_nonneg`, `modularity_le_one`.
- Weighted generalization (`main.tex:118-124`): `interWeight`, `subsetWeight`, `totalWeight`.
-/

public section

namespace Papers.arxiv_2609_07896

open Finset WeightedGraph
open scoped BigOperators

section SubsetWeights

variable {V : Type*}

/-- Ordered inter-set edge weight `e_w(A, B) := ∑ u ∈ A, ∑ v ∈ B, w u v` between vertex subsets
`A` and `B`, counting off-diagonal edges inside `A ∩ B` twice. -/
def interWeight (w : V → V → ℝ) (A B : Finset V) : ℝ :=
  ∑ u ∈ A, ∑ v ∈ B, w u v

/-- Definitional expansion of `interWeight`. -/
theorem interWeight_def (w : V → V → ℝ) (A B : Finset V) :
    interWeight w A B = ∑ u ∈ A, ∑ v ∈ B, w u v := by
  rfl

@[simp, grind =]
theorem interWeight_empty_left (w : V → V → ℝ) (B : Finset V) :
    interWeight w ∅ B = 0 := by
  simp [interWeight_def]

@[simp, grind =]
theorem interWeight_empty_right (w : V → V → ℝ) (A : Finset V) :
    interWeight w A ∅ = 0 := by
  simp [interWeight_def]

/-- Symmetry of `interWeight w A B` when `w` is symmetric. -/
theorem interWeight_comm {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u) (A B : Finset V) :
    interWeight w A B = interWeight w B A := by
  rw [interWeight_def, interWeight_def, Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ hw u v

/-- Nonnegativity of `interWeight` under nonnegative weights. -/
theorem interWeight_nonneg {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v) (A B : Finset V) :
    0 ≤ interWeight w A B :=
  Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hw u v

/-- Disjoint additivity of `interWeight` in the first argument. -/
theorem interWeight_union_left [DecidableEq V] (w : V → V → ℝ) {A₁ A₂ : Finset V}
    (hdisj : Disjoint A₁ A₂) (B : Finset V) :
    interWeight w (A₁ ∪ A₂) B = interWeight w A₁ B + interWeight w A₂ B := by
  simp [interWeight_def, Finset.sum_union hdisj]

/-- Disjoint additivity of `interWeight` in the second argument. -/
theorem interWeight_union_right [DecidableEq V] (w : V → V → ℝ) (A : Finset V)
    {B₁ B₂ : Finset V} (hdisj : Disjoint B₁ B₂) :
    interWeight w A (B₁ ∪ B₂) = interWeight w A B₁ + interWeight w A B₂ := by
  simp_rw [interWeight_def, Finset.sum_union hdisj, Finset.sum_add_distrib]

/-- Finite disjoint union additivity of `interWeight` in the first argument. -/
theorem interWeight_biUnion_left [DecidableEq V] {ι : Type*} (w : V → V → ℝ) (s : Finset ι)
    (f : ι → Finset V) (hdisj : (s : Set ι).PairwiseDisjoint f) (B : Finset V) :
    interWeight w (s.biUnion f) B = ∑ i ∈ s, interWeight w (f i) B := by
  simp [interWeight_def, Finset.sum_biUnion hdisj]

/-- Monotonicity of `interWeight` with respect to subset inclusion under nonnegative weights. -/
theorem interWeight_mono {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v) {A₁ A₂ B₁ B₂ : Finset V}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    interWeight w A₁ B₁ ≤ interWeight w A₂ B₂ := by
  rw [interWeight_def, interWeight_def]
  refine (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hB
    fun v _ _ ↦ hw u v).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hA fun u _ _ ↦ Finset.sum_nonneg fun v _ ↦ hw u v

/-- Intra-set edge weight `e_w(A) := interWeight w A A / 2`. -/
noncomputable def subsetWeight (w : V → V → ℝ) (A : Finset V) : ℝ :=
  interWeight w A A / 2

/-- Definitional expansion of `subsetWeight`. -/
theorem subsetWeight_def (w : V → V → ℝ) (A : Finset V) :
    subsetWeight w A = interWeight w A A / 2 := by
  rfl

@[simp, grind =]
theorem subsetWeight_empty (w : V → V → ℝ) : subsetWeight w ∅ = 0 := by
  simp [subsetWeight_def]

/-- Twice `subsetWeight w A` equals the ordered diagonal weight `interWeight w A A`. -/
theorem two_mul_subsetWeight (w : V → V → ℝ) (A : Finset V) :
    2 * subsetWeight w A = interWeight w A A := by
  rw [subsetWeight_def]
  ring

/-- Nonnegativity of `subsetWeight` under nonnegative weights. -/
theorem subsetWeight_nonneg {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v) (A : Finset V) :
    0 ≤ subsetWeight w A :=
  div_nonneg (interWeight_nonneg hw A A) (by positivity)

/-- Monotonicity of `subsetWeight` with respect to subset inclusion under nonnegative weights. -/
theorem subsetWeight_mono {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v) {A B : Finset V}
    (hAB : A ⊆ B) :
    subsetWeight w A ≤ subsetWeight w B :=
  div_le_div_of_nonneg_right (interWeight_mono hw hAB hAB) (by positivity)

end SubsetWeights

section TotalWeights

variable {V : Type*} [Fintype V]

/-- On a finite vertex type, `weightedDegree w u` equals the finite sum `∑ v : V, w u v`. -/
theorem weightedDegree_eq_sum (w : V → V → ℝ) (u : V) :
    weightedDegree w u = ∑ v : V, w u v := by
  rw [weightedDegree_def, tsum_fintype]

/-- `interWeight w A univ` equals the sum of weighted vertex degrees over `A`. -/
theorem interWeight_univ_right (w : V → V → ℝ) (A : Finset V) :
    interWeight w A Finset.univ = ∑ u ∈ A, weightedDegree w u := by
  simp_rw [interWeight_def, weightedDegree_eq_sum]

/-- Total edge weight `e_w(G) := subsetWeight w Finset.univ` of a finite weighted graph. -/
noncomputable def totalWeight (w : V → V → ℝ) : ℝ :=
  subsetWeight w Finset.univ

/-- Definitional expansion of `totalWeight`. -/
theorem totalWeight_def (w : V → V → ℝ) :
    totalWeight w = subsetWeight w Finset.univ := by
  rfl

/-- Weighted handshaking identity `2 * totalWeight w = ∑ u : V, weightedDegree w u`. -/
theorem two_mul_totalWeight (w : V → V → ℝ) :
    2 * totalWeight w = ∑ u : V, weightedDegree w u := by
  rw [totalWeight_def, two_mul_subsetWeight, interWeight_univ_right]

/-- Squared handshaking identity `4 * totalWeight w ^ 2 = (∑ u : V, weightedDegree w u) ^ 2`. -/
theorem four_mul_totalWeight_sq (w : V → V → ℝ) :
    4 * totalWeight w ^ 2 = (∑ u : V, weightedDegree w u) ^ 2 := by
  calc
    4 * totalWeight w ^ 2 = (2 * totalWeight w) ^ 2 := by ring
    _ = (∑ u : V, weightedDegree w u) ^ 2 := by rw [two_mul_totalWeight]

/-- Twice the total weight of a `d`-regular weighted graph equals `d * |V|`. -/
theorem two_mul_totalWeight_of_isRegularWeight {w : V → V → ℝ} {d : ℝ}
    (hreg : IsRegularWeight w d) :
    2 * totalWeight w = d * Fintype.card V := by
  rw [two_mul_totalWeight]
  simp [hreg.2, mul_comm]

/-- Total weight of a `d`-regular weighted graph equals `d * |V| / 2`. -/
theorem totalWeight_of_isRegularWeight {w : V → V → ℝ} {d : ℝ} (hreg : IsRegularWeight w d) :
    totalWeight w = d * Fintype.card V / 2 := by
  linarith [two_mul_totalWeight_of_isRegularWeight hreg]

/-- Nonnegativity of `totalWeight` under nonnegative weights. -/
theorem totalWeight_nonneg {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v) :
    0 ≤ totalWeight w :=
  subsetWeight_nonneg hw Finset.univ

/-- Decomposition of degree sum over `A` into internal weight `2 * subsetWeight w A` and cut
weight `interWeight w A Aᶜ`. -/
theorem two_mul_subsetWeight_add_interWeight_compl [DecidableEq V] (w : V → V → ℝ)
    (A : Finset V) :
    2 * subsetWeight w A + interWeight w A Aᶜ = ∑ u ∈ A, weightedDegree w u := by
  rw [two_mul_subsetWeight, ← interWeight_union_right w A disjoint_compl_right,
    Finset.union_compl, interWeight_univ_right]

/-- Across any partition `P` of `V`, `∑ A ∈ P.parts, (2 * e_w(A) + e_w(A, Aᶜ)) = 2 * e_w(G)`. -/
theorem sum_parts_subsetWeight_add_interWeight_compl [DecidableEq V] (w : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) :
    ∑ A ∈ P.parts, (2 * subsetWeight w A + interWeight w A Aᶜ) = 2 * totalWeight w := by
  simp_rw [two_mul_subsetWeight_add_interWeight_compl]
  change ∑ A ∈ P.parts, ∑ u ∈ id A, weightedDegree w u = 2 * totalWeight w
  rw [← Finset.sum_biUnion P.supIndep.pairwiseDisjoint, P.biUnion_parts, two_mul_totalWeight]

/-- Across any partition `P` of `V` under nonnegative weights,
`∑ A ∈ P.parts, e_w(A) ≤ e_w(G)`. -/
theorem sum_parts_subsetWeight_le_totalWeight [DecidableEq V] {w : V → V → ℝ}
    (hw : ∀ u v, 0 ≤ w u v) (P : Finpartition (Finset.univ : Finset V)) :
    ∑ A ∈ P.parts, subsetWeight w A ≤ totalWeight w := by
  have hsum := sum_parts_subsetWeight_add_interWeight_compl w P
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hcut : 0 ≤ ∑ A ∈ P.parts, interWeight w A Aᶜ :=
    Finset.sum_nonneg fun A _ ↦ interWeight_nonneg hw A Aᶜ
  linarith

end TotalWeights

section Modularity

variable {V : Type*} [Fintype V]

/-- Edge contribution of a vertex partition `P` in a weighted graph `w` (equal to `0` when
`totalWeight w = 0`). -/
noncomputable def edgeContribution [DecidableEq V] (w : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) : ℝ :=
  if totalWeight w = 0 then 0 else ∑ A ∈ P.parts, subsetWeight w A / totalWeight w

/-- Definitional expansion of `edgeContribution`. -/
theorem edgeContribution_def [DecidableEq V] (w : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) :
    edgeContribution w P =
      if totalWeight w = 0 then 0 else ∑ A ∈ P.parts, subsetWeight w A / totalWeight w := by
  rfl

/-- Cut-complement formula `1 - ∑ A ∈ P.parts, e_w(A, Aᶜ) / (2 * e_w(G))` for edge contribution
when `totalWeight w ≠ 0`. -/
theorem edgeContribution_eq_one_sub [DecidableEq V] {w : V → V → ℝ} (hw0 : totalWeight w ≠ 0)
    (P : Finpartition (Finset.univ : Finset V)) :
    edgeContribution w P = 1 - ∑ A ∈ P.parts, interWeight w A Aᶜ / (2 * totalWeight w) := by
  simp only [edgeContribution_def, hw0, ↓reduceIte, ← Finset.sum_div]
  have hsum := sum_parts_subsetWeight_add_interWeight_compl w P
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have h2 : 2 * totalWeight w ≠ 0 := mul_ne_zero two_ne_zero hw0
  field_simp [hw0, h2]
  linarith

/-- Degree tax of a vertex partition `P` in a weighted graph `w` (equal to `0` when
`totalWeight w = 0`). -/
noncomputable def degreeTax [DecidableEq V] (w : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) : ℝ :=
  if totalWeight w = 0 then 0
  else ∑ A ∈ P.parts, (∑ v ∈ A, weightedDegree w v) ^ 2 / (4 * totalWeight w ^ 2)

/-- Definitional expansion of `degreeTax`. -/
theorem degreeTax_def [DecidableEq V] (w : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) :
    degreeTax w P =
      if totalWeight w = 0 then 0
      else ∑ A ∈ P.parts, (∑ v ∈ A, weightedDegree w v) ^ 2 / (4 * totalWeight w ^ 2) := by
  rfl

/-- Degree tax formula on a `d`-regular weighted graph with `0 < d` and `Nonempty V`:
`∑ A ∈ P.parts, (A.card / |V|)^2`. -/
theorem degreeTax_of_isRegularWeight [DecidableEq V] [Nonempty V] {w : V → V → ℝ} {d : ℝ}
    (hreg : IsRegularWeight w d) (hd : 0 < d) (P : Finpartition (Finset.univ : Finset V)) :
    degreeTax w P = ∑ A ∈ P.parts, (A.card : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2 := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have htot : totalWeight w = d * Fintype.card V / 2 := totalWeight_of_isRegularWeight hreg
  have htot0 : totalWeight w ≠ 0 := by rw [htot]; positivity
  simp only [degreeTax_def, htot0, ↓reduceIte]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have hdeg : ∑ v ∈ A, weightedDegree w v = (A.card : ℝ) * d := by
    simp [hreg.2]
  rw [hdeg, htot]
  field_simp [hd.ne', hn.ne']
  ring

/-- Modularity `q_w(P) := edgeContribution w P - degreeTax w P` of a vertex partition `P`. -/
noncomputable def partitionModularity [DecidableEq V] (w : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) : ℝ :=
  edgeContribution w P - degreeTax w P

/-- Definitional expansion of `partitionModularity`. -/
theorem partitionModularity_def [DecidableEq V] (w : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) :
    partitionModularity w P = edgeContribution w P - degreeTax w P := by
  rfl

/-- When `totalWeight w = 0`, every partition has modularity `0`. -/
theorem partitionModularity_of_totalWeight_eq_zero [DecidableEq V] {w : V → V → ℝ}
    (h0 : totalWeight w = 0) (P : Finpartition (Finset.univ : Finset V)) :
    partitionModularity w P = 0 := by
  simp [partitionModularity_def, edgeContribution_def, degreeTax_def, h0]

/-- Cut-and-degree-tax formula for `partitionModularity` when `totalWeight w ≠ 0`. -/
theorem partitionModularity_eq_one_sub [DecidableEq V] {w : V → V → ℝ} (hw0 : totalWeight w ≠ 0)
    (P : Finpartition (Finset.univ : Finset V)) :
    partitionModularity w P =
      1 - ∑ A ∈ P.parts, interWeight w A Aᶜ / (2 * totalWeight w) -
        ∑ A ∈ P.parts, (∑ v ∈ A, weightedDegree w v) ^ 2 / (4 * totalWeight w ^ 2) := by
  simp only [partitionModularity_def, edgeContribution_eq_one_sub hw0, degreeTax_def, hw0,
    ↓reduceIte]

/-- The indiscrete (trivial) partition `⊤` has modularity `0` for every weighted graph `w`. -/
@[simp]
theorem partitionModularity_top [DecidableEq V] (w : V → V → ℝ) :
    partitionModularity w ⊤ = 0 := by
  by_cases hV : (Finset.univ : Finset V) = ⊥
  · have : IsEmpty V := Finset.univ_eq_empty_iff.mp hV
    have h0 : totalWeight w = 0 := by simp [totalWeight_def, subsetWeight_def, interWeight_def]
    exact partitionModularity_of_totalWeight_eq_zero h0 ⊤
  · by_cases hw0 : totalWeight w = 0
    · exact partitionModularity_of_totalWeight_eq_zero hw0 ⊤
    · have htop : (⊤ : Finpartition (Finset.univ : Finset V)).parts = {Finset.univ} := by
        change (if ha : (Finset.univ : Finset V) = ⊥ then _ else Finpartition.indiscrete ha).parts =
          {Finset.univ}
        simp only [hV, ↓reduceDIte]
        rfl
      simp only [partitionModularity_def, edgeContribution_def, degreeTax_def, hw0, ↓reduceIte,
        htop, Finset.sum_singleton, ← totalWeight_def, div_self hw0, four_mul_totalWeight_sq]
      have hdeg0 : (∑ v : V, weightedDegree w v) ^ 2 ≠ 0 := by
        rw [← four_mul_totalWeight_sq]
        exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hw0)
      exact sub_eq_zero.mpr (div_self hdeg0).symm

/-- Maximum modularity `q*(w) := max_P q_w(P)` of a finite weighted graph over all partitions `P`
of its vertex set `V`. -/
noncomputable def modularity (w : V → V → ℝ) : ℝ :=
  let _ := Classical.decEq V
  Finset.univ.sup' Finset.univ_nonempty (partitionModularity w)

/-- Definitional characterization of `modularity` with an arbitrary `DecidableEq V` instance. -/
theorem modularity_def [DecidableEq V] (w : V → V → ℝ) :
    modularity w = Finset.univ.sup' Finset.univ_nonempty (partitionModularity w) := by
  unfold modularity
  have hd : Classical.decEq V = ‹DecidableEq V› := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  exact hd ▸ rfl

/-- Every vertex partition has modularity at most `modularity w`. -/
theorem partitionModularity_le_modularity [DecidableEq V] (w : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) :
    partitionModularity w P ≤ modularity w := by
  rw [modularity_def]
  exact Finset.le_sup' (partitionModularity w) (Finset.mem_univ P)

/-- Upper-bound characterization of `modularity w`. -/
theorem modularity_le_iff [DecidableEq V] (w : V → V → ℝ) (c : ℝ) :
    modularity w ≤ c ↔
      ∀ P : Finpartition (Finset.univ : Finset V), partitionModularity w P ≤ c := by
  rw [modularity_def, Finset.sup'_le_iff]
  simp

/-- Existence of an optimal partition attaining `modularity w`. -/
theorem exists_partitionModularity_eq_modularity [DecidableEq V] (w : V → V → ℝ) :
    ∃ P : Finpartition (Finset.univ : Finset V), partitionModularity w P = modularity w := by
  rw [modularity_def]
  obtain ⟨P, _, hP⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (partitionModularity w)
  exact ⟨P, hP.symm⟩

/-- For any weight function `w`, `0 ≤ modularity w` (witnessed by the indiscrete partition `⊤`). -/
theorem modularity_nonneg (w : V → V → ℝ) : 0 ≤ modularity w := by
  classical
  simpa using partitionModularity_le_modularity w ⊤

/-- When `totalWeight w = 0`, `modularity w = 0`. -/
theorem modularity_of_totalWeight_eq_zero {w : V → V → ℝ} (h0 : totalWeight w = 0) :
    modularity w = 0 := by
  classical
  refine le_antisymm ?_ (modularity_nonneg w)
  rw [modularity_le_iff]
  intro P
  rw [partitionModularity_of_totalWeight_eq_zero h0]

/-- Under nonnegative weights, every partition has modularity at most `1`. -/
theorem partitionModularity_le_one [DecidableEq V] {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v)
    (P : Finpartition (Finset.univ : Finset V)) :
    partitionModularity w P ≤ 1 := by
  by_cases hw0 : totalWeight w = 0
  · rw [partitionModularity_of_totalWeight_eq_zero hw0]
    norm_num
  · have hpos : 0 < totalWeight w := lt_of_le_of_ne (totalWeight_nonneg hw) (Ne.symm hw0)
    have hedge : edgeContribution w P ≤ 1 := by
      simp only [edgeContribution_def, hw0, ↓reduceIte, ← Finset.sum_div]
      rw [div_le_one hpos]
      exact sum_parts_subsetWeight_le_totalWeight hw P
    have htax : 0 ≤ degreeTax w P := by
      simp only [degreeTax_def, hw0, ↓reduceIte]
      exact Finset.sum_nonneg fun A _ ↦ div_nonneg (sq_nonneg _) (by positivity)
    rw [partitionModularity_def]
    linarith

/-- Under nonnegative weights, `modularity w ≤ 1`. -/
theorem modularity_le_one {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v) : modularity w ≤ 1 := by
  classical
  rw [modularity_le_iff]
  exact partitionModularity_le_one hw

end Modularity

end Papers.arxiv_2609_07896
