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
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Canonical Fuzzy Graph Families and Exact Fuzzy Sigma Evaluations

Family constructions, fuzzy degree/size computations, support connectedness, and exact
`fuzzySigmaIndex` formulas (under standard Lean axioms) for `arXiv:2604.13113v1`:

1. `singleEdgeFuzzyGraph`: single-edge fuzzy graph of weight `w` on `Fin n`, with
`fuzzySigmaIndex_singleEdgeFuzzyGraph`.
2. `generalFuzzyStar` and `fuzzyStar` ($\mathcal{S}_n$): general and uniform fuzzy stars,
   including `fuzzyDegree_fuzzyStar_center` ($d(c) = (n - 1)\alpha$), exact
   `fuzzySigmaIndex_fuzzyStar`, and `fuzzyStar_eqq6conjecturefuzzy_discrepancy` documenting the
   factor-of-2 center-degree typo in `\eqref{eqq6conjecturefuzzy}` (`Abdullah.tex:420-422`).
3. `fuzzyPath` ($\mathcal{P}_n$) and `generalFuzzyPath`: uniform and general fuzzy paths,
   including `fuzzySigmaIndex_fuzzyPath` (`\eqref{eqq7conjecturefuzzy}`).

## Main declarations

- `Papers.arxiv_2604_13113.singleEdgeFuzzyGraph`,
  `Papers.arxiv_2604_13113.fuzzySigmaIndex_singleEdgeFuzzyGraph`.
- `Papers.arxiv_2604_13113.generalFuzzyStar`,
  `Papers.arxiv_2604_13113.fuzzyStar`,
  `Papers.arxiv_2604_13113.fuzzySigmaIndex_fuzzyStar`,
  `Papers.arxiv_2604_13113.fuzzyStar_eqq6conjecturefuzzy_discrepancy`.
- `Papers.arxiv_2604_13113.fuzzyPath`,
  `Papers.arxiv_2604_13113.generalFuzzyPath`,
  `Papers.arxiv_2604_13113.fuzzySigmaIndex_fuzzyPath`.

## Source correspondence

Corresponds to `Abdullah.tex` (`arXiv:2604.13113v1`):
- `Abdullah.tex:372-373`: `generalFuzzyPath`, `fuzzyPath`.
- `Abdullah.tex:411-428`:
  `generalFuzzyStar`, `fuzzyStar`, `fuzzySigmaIndex_fuzzyStar`, `fuzzySigmaIndex_fuzzyPath`.
- `Abdullah.tex:588-615`:
  `singleEdgeFuzzyGraph`, `fuzzySigmaIndex_singleEdgeFuzzyGraph`.

## Formalization notes

- `Abdullah.tex:420-422` (`\eqref{eqq6conjecturefuzzy}`) writes
  $d_{\mathcal{S}_n}(c) = 2(n-1)\alpha$ (conflating $d_\Gamma(c)$ with $2\,\mathrm{ew}(\Gamma)$);
  the true center degree is $(n - 1)\alpha$, giving
  $\sigma^*(\mathcal{S}_n) = \frac{(n-1)(n-2)^2\alpha^2}{n^2}$ for $n \ge 1$
  (`fuzzySigmaIndex_fuzzyStar`, `fuzzyStar_eqq6conjecturefuzzy_discrepancy`).
-/

public section

namespace Papers.arxiv_2604_13113

open SimpleGraph SimpleGraph.FuzzyGraph
open scoped Finset

section SingleEdge

/-- A **single-edge fuzzy graph** on `Fin n` with one fuzzy edge between distinct vertices
`u ≠ v` of weight `w ∈ [0, 1]` and unit vertex memberships. -/
@[expose] def singleEdgeFuzzyGraph (n : ℕ) (u v : Fin n) (huv : u ≠ v) (w : ℝ)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : FuzzyGraph (Fin n) where
  vertexMem _ := 1
  edgeMem x y := if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then w else 0
  vertexMem_nonneg _ := zero_le_one
  vertexMem_le_one _ := le_rfl
  edgeMem_nonneg x y := by split_ifs <;> linarith
  edgeMem_symm x y := by
    by_cases h1 : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
    · have h2 : (y = u ∧ x = v) ∨ (y = v ∧ x = u) := by tauto
      simp [h1, h2]
    · have h2 : ¬ ((y = u ∧ x = v) ∨ (y = v ∧ x = u)) := by tauto
      simp [h1, h2]
  edgeMem_self x := by
    have h : ¬ ((x = u ∧ x = v) ∨ (x = v ∧ x = u)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact huv (h1.symm.trans h2)
      · exact huv (h2.symm.trans h1)
    simp [h]
  edgeMem_le_min x y := by
    simp only [min_self]
    split_ifs <;> linarith

@[simp, grind =]
theorem singleEdgeFuzzyGraph_vertexMem (n : ℕ) (u v : Fin n) (huv : u ≠ v) (w : ℝ)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (x : Fin n) :
    (singleEdgeFuzzyGraph n u v huv w hw0 hw1).vertexMem x = 1 := rfl

theorem singleEdgeFuzzyGraph_edgeMem (n : ℕ) (u v : Fin n) (huv : u ≠ v) (w : ℝ)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (x y : Fin n) :
    (singleEdgeFuzzyGraph n u v huv w hw0 hw1).edgeMem x y =
      if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then w else 0 := rfl

/-- Left endpoint degree of `singleEdgeFuzzyGraph` equals `w`. -/
theorem fuzzyDegree_singleEdgeFuzzyGraph_left (n : ℕ) (u v : Fin n) (huv : u ≠ v) (w : ℝ)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (singleEdgeFuzzyGraph n u v huv w hw0 hw1).fuzzyDegree u = w := by
  rw [fuzzyDegree_def, Finset.sum_eq_single v]
  · simp [singleEdgeFuzzyGraph_edgeMem]
  · intro y _ hy
    have h : ¬ ((u = u ∧ y = v) ∨ (u = v ∧ y = u)) := by
      rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · exact hy h2
      · exact huv h1
    rw [singleEdgeFuzzyGraph_edgeMem, ite_eq_right_iff.mpr fun hc ↦ False.elim (h hc)]
  · intro hv; exact False.elim (hv (Finset.mem_univ v))

/-- Right endpoint degree of `singleEdgeFuzzyGraph` equals `w`. -/
theorem fuzzyDegree_singleEdgeFuzzyGraph_right (n : ℕ) (u v : Fin n) (huv : u ≠ v) (w : ℝ)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (singleEdgeFuzzyGraph n u v huv w hw0 hw1).fuzzyDegree v = w := by
  rw [fuzzyDegree_def, Finset.sum_eq_single u]
  · simp [singleEdgeFuzzyGraph_edgeMem]
  · intro y _ hy
    have h : ¬ ((v = u ∧ y = v) ∨ (v = v ∧ y = u)) := by
      rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact huv h1.symm
      · exact hy h2
    rw [singleEdgeFuzzyGraph_edgeMem, ite_eq_right_iff.mpr fun hc ↦ False.elim (h hc)]
  · intro hu; exact False.elim (hu (Finset.mem_univ u))

/-- Isolated vertices of `singleEdgeFuzzyGraph` have fuzzy degree `0`. -/
theorem fuzzyDegree_singleEdgeFuzzyGraph_of_ne (n : ℕ) (u v : Fin n) (huv : u ≠ v) (w : ℝ)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {x : Fin n} (hxu : x ≠ u) (hxv : x ≠ v) :
    (singleEdgeFuzzyGraph n u v huv w hw0 hw1).fuzzyDegree x = 0 := by
  rw [fuzzyDegree_def]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  have h : ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
    rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact hxu h1
    · exact hxv h1
  simp [singleEdgeFuzzyGraph_edgeMem, h]

/-- Fuzzy size of `singleEdgeFuzzyGraph` equals `w`. -/
theorem fuzzySize_singleEdgeFuzzyGraph (n : ℕ) (u v : Fin n) (huv : u ≠ v) (w : ℝ)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (singleEdgeFuzzyGraph n u v huv w hw0 hw1).fuzzySize = w := by
  let Γ := singleEdgeFuzzyGraph n u v huv w hw0 hw1
  have hhand := Γ.sum_fuzzyDegree_eq_two_mul_fuzzySize
  have hsum : ∑ x : Fin n, Γ.fuzzyDegree x = 2 * w := by
    rw [← Finset.add_sum_erase Finset.univ Γ.fuzzyDegree (Finset.mem_univ u)]
    have hvmem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase u) Γ.fuzzyDegree hvmem]
    have hrest : ∑ x ∈ (Finset.univ.erase u).erase v, Γ.fuzzyDegree x = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx1 : x ≠ v := (Finset.mem_erase.mp hx).1
      have hx2 : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      exact fuzzyDegree_singleEdgeFuzzyGraph_of_ne n u v huv w hw0 hw1 hx2 hx1
    rw [hrest, add_zero, fuzzyDegree_singleEdgeFuzzyGraph_left,
      fuzzyDegree_singleEdgeFuzzyGraph_right]
    ring
  linarith

/-- Average fuzzy degree of `singleEdgeFuzzyGraph` equals `2 * w / n`. -/
theorem averageFuzzyDegree_singleEdgeFuzzyGraph (n : ℕ) (u v : Fin n) (huv : u ≠ v) (w : ℝ)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (singleEdgeFuzzyGraph n u v huv w hw0 hw1).averageFuzzyDegree = 2 * w / (n : ℝ) := by
  rw [averageFuzzyDegree_def, fuzzySize_singleEdgeFuzzyGraph, Fintype.card_fin]

/-- Exact `fuzzySigmaIndex` of `singleEdgeFuzzyGraph`:
$\sigma^*(\Gamma) = \frac{2 w^2}{n}\left(1 - \frac{2}{n}\right)$. -/
theorem fuzzySigmaIndex_singleEdgeFuzzyGraph (n : ℕ) (u v : Fin n) (huv : u ≠ v) (w : ℝ)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    fuzzySigmaIndex (singleEdgeFuzzyGraph n u v huv w hw0 hw1) =
      2 * w ^ 2 / (n : ℝ) * (1 - 2 / (n : ℝ)) := by
  let Γ := singleEdgeFuzzyGraph n u v huv w hw0 hw1
  have : Nonempty (Fin n) := ⟨u⟩
  have hn0 : (n : ℝ) ≠ 0 := by
    have : 0 < n := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 u
    exact Nat.cast_ne_zero.mpr this.ne'
  have hsq : ∑ x : Fin n, Γ.fuzzyDegree x ^ 2 = 2 * w ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    have hvmem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase u) _ hvmem]
    have hrest : ∑ x ∈ (Finset.univ.erase u).erase v, Γ.fuzzyDegree x ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx1 : x ≠ v := (Finset.mem_erase.mp hx).1
      have hx2 : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      rw [fuzzyDegree_singleEdgeFuzzyGraph_of_ne n u v huv w hw0 hw1 hx2 hx1]
      ring
    rw [hrest, add_zero, fuzzyDegree_singleEdgeFuzzyGraph_left,
      fuzzyDegree_singleEdgeFuzzyGraph_right]
    ring
  rw [fuzzySigmaIndex_eq_sq_sub_average_sq, Fintype.card_fin, hsq,
    averageFuzzyDegree_singleEdgeFuzzyGraph]
  field_simp [hn0]

end SingleEdge

section Stars

/-- A **general fuzzy star** on `Fin n` with center `c`, leaf weights `w i ∈ [0, 1]`, and no
edges between leaves. -/
@[expose] def generalFuzzyStar (n : ℕ) (c : Fin n) (w : Fin n → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) : FuzzyGraph (Fin n) where
  vertexMem _ := 1
  edgeMem x y := if x = c ∧ y ≠ c then w y else if y = c ∧ x ≠ c then w x else 0
  vertexMem_nonneg _ := zero_le_one
  vertexMem_le_one _ := le_rfl
  edgeMem_nonneg x y := by split_ifs <;> simp [hw0]
  edgeMem_symm x y := by
    by_cases hx : x = c <;> by_cases hy : y = c <;> simp [hx, hy]
  edgeMem_self x := by simp
  edgeMem_le_min x y := by
    simp only [min_self]
    split_ifs <;> simp [hw1]

@[simp, grind =]
theorem generalFuzzyStar_vertexMem (n : ℕ) (c : Fin n) (w : Fin n → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (x : Fin n) :
    (generalFuzzyStar n c w hw0 hw1).vertexMem x = 1 := rfl

theorem generalFuzzyStar_edgeMem (n : ℕ) (c : Fin n) (w : Fin n → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (x y : Fin n) :
    (generalFuzzyStar n c w hw0 hw1).edgeMem x y =
      if x = c ∧ y ≠ c then w y else if y = c ∧ x ≠ c then w x else 0 := rfl

/-- Center degree in `generalFuzzyStar`. -/
theorem fuzzyDegree_generalFuzzyStar_center (n : ℕ) (c : Fin n) (w : Fin n → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) :
    (generalFuzzyStar n c w hw0 hw1).fuzzyDegree c = ∑ i ∈ Finset.univ.erase c, w i := by
  rw [fuzzyDegree_eq_sum_erase]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hic : i ≠ c := Finset.ne_of_mem_erase hi
  simp [generalFuzzyStar_edgeMem, hic]

/-- Leaf degree in `generalFuzzyStar`. -/
theorem fuzzyDegree_generalFuzzyStar_leaf (n : ℕ) (c : Fin n) (w : Fin n → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) {v : Fin n} (hv : v ≠ c) :
    (generalFuzzyStar n c w hw0 hw1).fuzzyDegree v = w v := by
  rw [fuzzyDegree_def, Finset.sum_eq_single c]
  · simp [generalFuzzyStar_edgeMem, hv]
  · intro y _ hy
    have h1 : ¬ (v = c ∧ y ≠ c) := fun h ↦ hv h.1
    have h2 : ¬ (y = c ∧ v ≠ c) := fun h ↦ hy h.1
    simp [generalFuzzyStar_edgeMem, h1, h2]
  · intro hc; exact False.elim (hc (Finset.mem_univ c))

/-- Fuzzy size of `generalFuzzyStar`. -/
theorem fuzzySize_generalFuzzyStar (n : ℕ) (c : Fin n) (w : Fin n → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) :
    (generalFuzzyStar n c w hw0 hw1).fuzzySize = ∑ i ∈ Finset.univ.erase c, w i := by
  let Γ := generalFuzzyStar n c w hw0 hw1
  have hhand := Γ.sum_fuzzyDegree_eq_two_mul_fuzzySize
  rw [← Finset.add_sum_erase Finset.univ Γ.fuzzyDegree (Finset.mem_univ c),
    fuzzyDegree_generalFuzzyStar_center] at hhand
  have hleaves : ∑ v ∈ Finset.univ.erase c, Γ.fuzzyDegree v = ∑ i ∈ Finset.univ.erase c, w i := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    exact fuzzyDegree_generalFuzzyStar_leaf n c w hw0 hw1 (Finset.ne_of_mem_erase hv)
  rw [hleaves] at hhand
  linarith

/-- If every leaf weight in `generalFuzzyStar` is strictly positive, its support is connected. -/
theorem support_generalFuzzyStar_connected (n : ℕ) (c : Fin n) (w : Fin n → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (hpos : ∀ i, i ≠ c → 0 < w i) :
    (generalFuzzyStar n c w hw0 hw1).support.Connected := by
  have huniv : (generalFuzzyStar n c w hw0 hw1).support.IsUniversal c := by
    intro v hv
    rw [support_adj_iff, generalFuzzyStar_edgeMem]
    split_ifs with hc
    · exact hpos v hv.symm
    · exact False.elim (hc ⟨rfl, hv.symm⟩)
    · exact False.elim (hc ⟨rfl, hv.symm⟩)
  exact SimpleGraph.Connected.of_isUniversal huniv

/-- A **uniform fuzzy star** $\mathcal{S}_n$ on `Fin n` with center `c` and uniform edge
membership `α ∈ [0, 1]`, lifted from `SimpleGraph.starGraph c`. -/
@[expose] def fuzzyStar (n : ℕ) (c : Fin n) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    FuzzyGraph (Fin n) :=
  (SimpleGraph.starGraph c).toFuzzyGraph α h0 h1

/-- Definitional unfolding of `fuzzyStar`. -/
theorem fuzzyStar_def (n : ℕ) (c : Fin n) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    fuzzyStar n c α h0 h1 = (SimpleGraph.starGraph c).toFuzzyGraph α h0 h1 := rfl

@[simp, grind =]
theorem fuzzyStar_vertexMem (n : ℕ) (c : Fin n) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (x : Fin n) :
    (fuzzyStar n c α h0 h1).vertexMem x = 1 := rfl

@[simp, grind =]
theorem fuzzyStar_edgeMem (n : ℕ) (c : Fin n) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (x y : Fin n) :
    (fuzzyStar n c α h0 h1).edgeMem x y =
      if (SimpleGraph.starGraph c).Adj x y then α else 0 := rfl

/-- Center degree of `fuzzyStar` equals `(n - 1) * α` (correcting the factor-of-2 typo in
`Abdullah.tex:420`). -/
theorem fuzzyDegree_fuzzyStar_center (n : ℕ) (c : Fin n) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    (fuzzyStar n c α h0 h1).fuzzyDegree c = ((n - 1 : ℕ) : ℝ) * α := by
  rw [fuzzyStar_def, fuzzyDegree_toFuzzyGraph, SimpleGraph.degree_starGraph_center,
    Fintype.card_fin, mul_comm]

/-- Leaf degree of `fuzzyStar` equals `α`. -/
theorem fuzzyDegree_fuzzyStar_leaf (n : ℕ) (c : Fin n) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {v : Fin n} (hv : v ≠ c) :
    (fuzzyStar n c α h0 h1).fuzzyDegree v = α := by
  rw [fuzzyStar_def, fuzzyDegree_toFuzzyGraph,
    SimpleGraph.degree_starGraph_of_ne_center hv, Nat.cast_one, mul_one]

/-- Fuzzy size of `fuzzyStar` equals `(n - 1) * α`. -/
theorem fuzzySize_fuzzyStar (n : ℕ) (c : Fin n) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    (fuzzyStar n c α h0 h1).fuzzySize = ((n - 1 : ℕ) : ℝ) * α := by
  let Γ := fuzzyStar n c α h0 h1
  have hhand := Γ.sum_fuzzyDegree_eq_two_mul_fuzzySize
  rw [← Finset.add_sum_erase Finset.univ Γ.fuzzyDegree (Finset.mem_univ c),
    fuzzyDegree_fuzzyStar_center] at hhand
  have hleaves : ∑ v ∈ Finset.univ.erase c, Γ.fuzzyDegree v = ((n - 1 : ℕ) : ℝ) * α := by
    calc
      ∑ v ∈ Finset.univ.erase c, Γ.fuzzyDegree v = ∑ _v ∈ Finset.univ.erase c, α :=
        Finset.sum_congr rfl fun v hv ↦
          fuzzyDegree_fuzzyStar_leaf n c α h0 h1 (Finset.ne_of_mem_erase hv)
      _ = ((Finset.univ.erase c).card : ℝ) * α := by simp
      _ = ((n - 1 : ℕ) : ℝ) * α := by simp
  rw [hleaves] at hhand
  linarith

/-- Average fuzzy degree of `fuzzyStar` equals `2 * ((n - 1 : ℕ) : ℝ) * α / n`. -/
theorem averageFuzzyDegree_fuzzyStar (n : ℕ) (c : Fin n) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    (fuzzyStar n c α h0 h1).averageFuzzyDegree =
      2 * ((n - 1 : ℕ) : ℝ) * α / (n : ℝ) := by
  rw [averageFuzzyDegree_def, fuzzySize_fuzzyStar, Fintype.card_fin]
  ring

/-- For `0 < α`, the support of `fuzzyStar` is connected. -/
theorem support_fuzzyStar_connected (n : ℕ) (c : Fin n) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (hpos : 0 < α) :
    (fuzzyStar n c α h0 h1).support.Connected := by
  rw [fuzzyStar_def, support_toFuzzyGraph _ h0 h1 hpos]
  exact SimpleGraph.connected_starGraph c

/-- Exact `fuzzySigmaIndex` formula for `fuzzyStar` (`\eqref{eqq6conjecturefuzzy}` repaired):
for `1 ≤ n`,
$\sigma^*(\mathcal{S}_n) = \frac{1}{n}\bigl[((n-1)\alpha - \lambda)^2 +
(n-1)(\alpha - \lambda)^2\bigr] = \frac{(n - 1)(n - 2)^2 \alpha^2}{n^2}$. -/
theorem fuzzySigmaIndex_fuzzyStar {n : ℕ} (hn : 1 ≤ n) (c : Fin n) (α : ℝ) (h0 : 0 ≤ α)
    (h1 : α ≤ 1) :
    fuzzySigmaIndex (fuzzyStar n c α h0 h1) =
      (((n - 1 : ℕ) : ℝ) * (((n : ℝ) - 2) ^ 2 * α ^ 2)) / (n : ℝ) ^ 2 := by
  let Γ := fuzzyStar n c α h0 h1
  have : Nonempty (Fin n) := ⟨c⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hsq :
      ∑ v : Fin n, Γ.fuzzyDegree v ^ 2 =
        (((n - 1 : ℕ) : ℝ) ^ 2 + ((n - 1 : ℕ) : ℝ)) * α ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c),
      fuzzyDegree_fuzzyStar_center]
    have hleaves : ∑ v ∈ Finset.univ.erase c, Γ.fuzzyDegree v ^ 2 =
        ((n - 1 : ℕ) : ℝ) * α ^ 2 := by
      calc
        ∑ v ∈ Finset.univ.erase c, Γ.fuzzyDegree v ^ 2 = ∑ _v ∈ Finset.univ.erase c, α ^ 2 :=
          Finset.sum_congr rfl fun v hv ↦ by
            rw [fuzzyDegree_fuzzyStar_leaf n c α h0 h1 (Finset.ne_of_mem_erase hv)]
        _ = ((Finset.univ.erase c).card : ℝ) * α ^ 2 := by simp
        _ = ((n - 1 : ℕ) : ℝ) * α ^ 2 := by simp
    rw [hleaves]
    ring
  rw [fuzzySigmaIndex_eq_sq_sub_average_sq, Fintype.card_fin, hsq,
    averageFuzzyDegree_fuzzyStar, hn1]
  field_simp [hn0]
  ring

/-- Counterexample witnessing the factor-of-2 center-degree typo in `\eqref{eqq6conjecturefuzzy}`
(`Abdullah.tex:420-422`): on `fuzzyStar 2 0 1` ($n = 2$, $\alpha = 1$), $\sigma^*(\mathcal{S}_2)
= 0$, whereas the literal formula `(1 / n) * ((2 * (n - 1) * α - λ)^2 + (n - 1) * (α - λ)^2)`
gives `1 / 2`. -/
theorem fuzzyStar_eqq6conjecturefuzzy_discrepancy :
    let Γ := fuzzyStar 2 0 1 zero_le_one le_rfl
    let lam := Γ.averageFuzzyDegree
    fuzzySigmaIndex Γ = 0 ∧
      (1 / (2 : ℝ)) * ((2 * ((2 - 1 : ℕ) : ℝ) * 1 - lam) ^ 2 +
        ((2 - 1 : ℕ) : ℝ) * (1 - lam) ^ 2) = 1 / 2 := by
  dsimp only
  have h1 : fuzzySigmaIndex (fuzzyStar 2 0 1 zero_le_one le_rfl) = 0 := by
    rw [fuzzySigmaIndex_fuzzyStar (by omega : 1 ≤ 2)]
    norm_num
  have hlam : (fuzzyStar 2 0 1 zero_le_one le_rfl).averageFuzzyDegree = 1 := by
    rw [averageFuzzyDegree_fuzzyStar]
    norm_num
  refine ⟨h1, ?_⟩
  rw [hlam]
  norm_num

end Stars

section Paths

/-- A **uniform fuzzy path** $\mathcal{P}_n$ on `Fin n` with edge membership `α ∈ [0, 1]`,
lifted from `SimpleGraph.pathGraph n`. -/
@[expose] def fuzzyPath (n : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) : FuzzyGraph (Fin n) :=
  (SimpleGraph.pathGraph n).toFuzzyGraph α h0 h1

/-- Definitional unfolding of `fuzzyPath`. -/
theorem fuzzyPath_def (n : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    fuzzyPath n α h0 h1 = (SimpleGraph.pathGraph n).toFuzzyGraph α h0 h1 := rfl

@[simp, grind =]
theorem fuzzyPath_vertexMem (n : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (x : Fin n) :
    (fuzzyPath n α h0 h1).vertexMem x = 1 := rfl

@[simp, grind =]
theorem fuzzyPath_edgeMem (n : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (x y : Fin n) :
    (fuzzyPath n α h0 h1).edgeMem x y =
      if (SimpleGraph.pathGraph n).Adj x y then α else 0 := rfl

/-- Left endpoint degree of `fuzzyPath` for `2 ≤ n` equals `α`. -/
theorem fuzzyDegree_fuzzyPath_zero {n : ℕ} (hn : 2 ≤ n) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    (fuzzyPath n α h0 h1).fuzzyDegree ⟨0, by omega⟩ = α := by
  rw [fuzzyDegree_def, Finset.sum_eq_single ⟨1, by omega⟩]
  · have hadj : (SimpleGraph.pathGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
      SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
    simp [fuzzyPath_edgeMem, hadj]
  · intro y _ hy
    have hnot : ¬ (SimpleGraph.pathGraph n).Adj ⟨0, by omega⟩ y := by
      rw [SimpleGraph.pathGraph_adj]
      rintro (h | h)
      · exact hy (Fin.ext (by simpa using h.symm))
      · dsimp at h; omega
    simp [fuzzyPath_edgeMem, hnot]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Right endpoint degree of `fuzzyPath` for `2 ≤ n` equals `α`. -/
theorem fuzzyDegree_fuzzyPath_last {n : ℕ} (hn : 2 ≤ n) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    (fuzzyPath n α h0 h1).fuzzyDegree ⟨n - 1, by omega⟩ = α := by
  rw [fuzzyDegree_def, Finset.sum_eq_single ⟨n - 2, by omega⟩]
  · have hadj : (SimpleGraph.pathGraph n).Adj ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ :=
      SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp; omega))
    simp [fuzzyPath_edgeMem, hadj]
  · intro y _ hy
    have hnot : ¬ (SimpleGraph.pathGraph n).Adj ⟨n - 1, by omega⟩ y := by
      rw [SimpleGraph.pathGraph_adj]
      rintro (h | h)
      · dsimp at h; omega
      · exact hy (Fin.ext (by dsimp at h ⊢; omega))
    simp [fuzzyPath_edgeMem, hnot]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Interior vertex degree of `fuzzyPath` (`0 < i.1` and `i.1 + 1 < n`) equals `2 * α`. -/
theorem fuzzyDegree_fuzzyPath_interior {n : ℕ} (i : Fin n) (hi0 : 0 < i.1) (hi1 : i.1 + 1 < n)
    (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    (fuzzyPath n α h0 h1).fuzzyDegree i = 2 * α := by
  let p : Fin n := ⟨i.1 - 1, by omega⟩
  let q : Fin n := ⟨i.1 + 1, hi1⟩
  have hpq : p ≠ q := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [p, q] at hv
    omega
  have hadj_p : (SimpleGraph.pathGraph n).Adj i p :=
    SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp [p]; omega))
  have hadj_q : (SimpleGraph.pathGraph n).Adj i q :=
    SimpleGraph.pathGraph_adj.mpr (Or.inl (by dsimp [q]))
  rw [fuzzyDegree_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
  have hqmem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase p) _ hqmem]
  have hrest : ∑ y ∈ (Finset.univ.erase p).erase q, (fuzzyPath n α h0 h1).edgeMem i y = 0 := by
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hyq : y ≠ q := (Finset.mem_erase.mp hy).1
    have hyp : y ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
    have hnot : ¬ (SimpleGraph.pathGraph n).Adj i y := by
      rw [SimpleGraph.pathGraph_adj]
      rintro (h | h)
      · exact hyq (Fin.ext (by dsimp [q]; omega))
      · exact hyp (Fin.ext (by dsimp [p]; omega))
    simp [fuzzyPath_edgeMem, hnot]
  rw [hrest, add_zero]
  simp [fuzzyPath_edgeMem, hadj_p, hadj_q]
  ring

/-- Fuzzy size of `fuzzyPath` for `1 ≤ n` equals `(n - 1) * α`. -/
theorem fuzzySize_fuzzyPath {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    (fuzzyPath n α h0 h1).fuzzySize = ((n - 1 : ℕ) : ℝ) * α := by
  by_cases hn2 : 2 ≤ n
  · let Γ := fuzzyPath n α h0 h1
    have hhand := Γ.sum_fuzzyDegree_eq_two_mul_fuzzySize
    let i0 : Fin n := ⟨0, by omega⟩
    let il : Fin n := ⟨n - 1, by omega⟩
    have hne : i0 ≠ il := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [i0, il] at hv
      omega
    rw [← Finset.add_sum_erase Finset.univ Γ.fuzzyDegree (Finset.mem_univ i0)] at hhand
    have hilmem : il ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ il⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i0) Γ.fuzzyDegree hilmem] at hhand
    have hint : ∑ y ∈ (Finset.univ.erase i0).erase il, Γ.fuzzyDegree y =
        ((n - 2 : ℕ) : ℝ) * (2 * α) := by
      have hcongr :
          ∑ y ∈ (Finset.univ.erase i0).erase il, Γ.fuzzyDegree y =
            ∑ _y ∈ (Finset.univ.erase i0).erase il, (2 * α) := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hyl : y ≠ il := (Finset.mem_erase.mp hy).1
        have hy0 : y ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
        have hy0' : 0 < y.1 := by
          by_contra h
          exact hy0 (Fin.ext (by dsimp [i0]; omega))
        have hyl' : y.1 + 1 < n := by
          by_contra h
          exact hyl (Fin.ext (by dsimp [il]; omega))
        exact fuzzyDegree_fuzzyPath_interior y hy0' hyl' α h0 h1
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hilmem,
        Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hc : (((n - 1 - 1 : ℕ) : ℝ)) = ((n - 2 : ℕ) : ℝ) := rfl
      rw [hc]
    rw [fuzzyDegree_fuzzyPath_zero hn2, fuzzyDegree_fuzzyPath_last hn2, hint] at hhand
    have hn_cast : ((n - 1 : ℕ) : ℝ) = 1 + ((n - 2 : ℕ) : ℝ) := by
      norm_cast; omega
    rw [hn_cast]
    linarith
  · have hn1 : n = 1 := by omega
    subst hn1
    have h0' : (fuzzyPath 1 α h0 h1).fuzzySize = 0 := by
      have hhand := (fuzzyPath 1 α h0 h1).sum_fuzzyDegree_eq_two_mul_fuzzySize
      have hdeg0 : (fuzzyPath 1 α h0 h1).fuzzyDegree 0 = 0 := by
        rw [fuzzyDegree_def, Finset.sum_eq_zero]
        intro y _
        have hy : y = 0 := Subsingleton.elim y 0
        subst hy
        rw [(fuzzyPath 1 α h0 h1).edgeMem_self]
      have hsum0 : ∑ v : Fin 1, (fuzzyPath 1 α h0 h1).fuzzyDegree v = 0 := by
        simp [Finset.univ_unique, hdeg0]
      linarith
    simp [h0']

/-- Average fuzzy degree of `fuzzyPath` for `1 ≤ n` equals `2 * ((n - 1 : ℕ) : ℝ) * α / n`. -/
theorem averageFuzzyDegree_fuzzyPath {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    (fuzzyPath n α h0 h1).averageFuzzyDegree =
      2 * ((n - 1 : ℕ) : ℝ) * α / (n : ℝ) := by
  rw [averageFuzzyDegree_def, fuzzySize_fuzzyPath hn, Fintype.card_fin]
  ring

/-- For `n ≠ 0` and `0 < α`, the support of `fuzzyPath` is connected. -/
theorem support_fuzzyPath_connected {n : ℕ} (hn : n ≠ 0) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (hpos : 0 < α) :
    (fuzzyPath n α h0 h1).support.Connected := by
  rw [fuzzyPath_def, support_toFuzzyGraph _ h0 h1 hpos]
  exact SimpleGraph.connected_pathGraph.mpr hn

/-- Exact `fuzzySigmaIndex` formula for `fuzzyPath` (`\eqref{eqq7conjecturefuzzy}`):
for `2 ≤ n`,
$\sigma^*(\mathcal{P}_n) = \frac{1}{n}\bigl[2(\alpha - \lambda)^2 + (n-2)(2\alpha - \lambda)^2\bigr]
= \frac{2(n - 2)\alpha^2}{n^2}$. -/
theorem fuzzySigmaIndex_fuzzyPath {n : ℕ} (hn : 2 ≤ n) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    fuzzySigmaIndex (fuzzyPath n α h0 h1) =
      2 * ((n - 2 : ℕ) : ℝ) * α ^ 2 / (n : ℝ) ^ 2 := by
  let Γ := fuzzyPath n α h0 h1
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let il : Fin n := ⟨n - 1, by omega⟩
  have hne : i0 ≠ il := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [i0, il] at hv
    omega
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub hn, Nat.cast_two]
  have hsq : ∑ v : Fin n, Γ.fuzzyDegree v ^ 2 = 2 * α ^ 2 + ((n - 2 : ℕ) : ℝ) * (2 * α) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    have hilmem : il ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ il⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i0) _ hilmem]
    have hint : ∑ y ∈ (Finset.univ.erase i0).erase il, Γ.fuzzyDegree y ^ 2 =
        ((n - 2 : ℕ) : ℝ) * (2 * α) ^ 2 := by
      have hcongr :
          ∑ y ∈ (Finset.univ.erase i0).erase il, Γ.fuzzyDegree y ^ 2 =
            ∑ _y ∈ (Finset.univ.erase i0).erase il, (2 * α) ^ 2 := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hyl : y ≠ il := (Finset.mem_erase.mp hy).1
        have hy0 : y ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
        have hy0' : 0 < y.1 := by by_contra h; exact hy0 (Fin.ext (by dsimp [i0]; omega))
        have hyl' : y.1 + 1 < n := by by_contra h; exact hyl (Fin.ext (by dsimp [il]; omega))
        rw [fuzzyDegree_fuzzyPath_interior y hy0' hyl' α h0 h1]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hilmem,
        Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hc : (((n - 1 - 1 : ℕ) : ℝ)) = ((n - 2 : ℕ) : ℝ) := rfl
      rw [hc]
    rw [fuzzyDegree_fuzzyPath_zero hn, fuzzyDegree_fuzzyPath_last hn, hint]
    ring
  rw [fuzzySigmaIndex_eq_sq_sub_average_sq, Fintype.card_fin, hsq,
    averageFuzzyDegree_fuzzyPath (by omega : 1 ≤ n), hn1, hn2]
  field_simp [hn0]
  ring

/-- A **general fuzzy path** on `Fin n` with consecutive edge weights `w : Fin (n - 1) → ℝ`. -/
@[expose] def generalFuzzyPath (n : ℕ) (w : Fin (n - 1) → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) : FuzzyGraph (Fin n) where
  vertexMem _ := 1
  edgeMem x y :=
    if h1 : x.1 + 1 = y.1 then w ⟨x.1, by omega⟩
    else if h2 : y.1 + 1 = x.1 then w ⟨y.1, by omega⟩
    else 0
  vertexMem_nonneg _ := zero_le_one
  vertexMem_le_one _ := le_rfl
  edgeMem_nonneg x y := by split_ifs <;> simp [hw0]
  edgeMem_symm x y := by
    by_cases h1 : x.1 + 1 = y.1
    · have h2 : ¬ (y.1 + 1 = x.1) := by omega
      simp [h1, h2]
    · by_cases h2 : y.1 + 1 = x.1
      · simp [h1, h2]
      · simp [h1, h2]
  edgeMem_self x := by simp
  edgeMem_le_min x y := by
    simp only [min_self]
    split_ifs <;> simp [hw1]

@[simp, grind =]
theorem generalFuzzyPath_vertexMem (n : ℕ) (w : Fin (n - 1) → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (x : Fin n) :
    (generalFuzzyPath n w hw0 hw1).vertexMem x = 1 := rfl

theorem generalFuzzyPath_edgeMem (n : ℕ) (w : Fin (n - 1) → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (x y : Fin n) :
    (generalFuzzyPath n w hw0 hw1).edgeMem x y =
      if h1 : x.1 + 1 = y.1 then w ⟨x.1, by omega⟩
      else if h2 : y.1 + 1 = x.1 then w ⟨y.1, by omega⟩
      else 0 := rfl

/-- Left endpoint degree of `generalFuzzyPath` for `2 ≤ n`. -/
theorem fuzzyDegree_generalFuzzyPath_zero {n : ℕ} (hn : 2 ≤ n) (w : Fin (n - 1) → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) :
    (generalFuzzyPath n w hw0 hw1).fuzzyDegree ⟨0, by omega⟩ = w ⟨0, by omega⟩ := by
  rw [fuzzyDegree_def, Finset.sum_eq_single ⟨1, by omega⟩]
  · simp [generalFuzzyPath_edgeMem]
  · intro y _ hy
    have h1 : ¬ ((0 : ℕ) + 1 = y.1) := fun h ↦ hy (Fin.ext h.symm)
    have h2 : ¬ (y.1 + 1 = (0 : ℕ)) := by omega
    rw [generalFuzzyPath_edgeMem]
    split_ifs with h1'
    · exact False.elim (h1 h1')
    · contradiction
    · rfl
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Right endpoint degree of `generalFuzzyPath` for `2 ≤ n`. -/
theorem fuzzyDegree_generalFuzzyPath_last {n : ℕ} (hn : 2 ≤ n) (w : Fin (n - 1) → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) :
    (generalFuzzyPath n w hw0 hw1).fuzzyDegree ⟨n - 1, by omega⟩ = w ⟨n - 2, by omega⟩ := by
  rw [fuzzyDegree_def, Finset.sum_eq_single ⟨n - 2, by omega⟩]
  · have h1 : ¬ ((n - 1 : ℕ) + 1 = n - 2) := by omega
    have h2 : (n - 2 : ℕ) + 1 = n - 1 := by omega
    simp [generalFuzzyPath_edgeMem, h1, h2]
  · intro y _ hy
    have h1 : ¬ ((n - 1 : ℕ) + 1 = y.1) := by omega
    have h2 : ¬ (y.1 + 1 = n - 1) := fun h ↦ hy (Fin.ext (by dsimp; omega))
    simp [generalFuzzyPath_edgeMem, h1, h2]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Interior vertex degree of `generalFuzzyPath` for `0 < i.1` and `i.1 + 1 < n`. -/
theorem fuzzyDegree_generalFuzzyPath_interior {n : ℕ} (i : Fin n) (hi0 : 0 < i.1)
    (hi1 : i.1 + 1 < n) (w : Fin (n - 1) → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1) :
    (generalFuzzyPath n w hw0 hw1).fuzzyDegree i =
      w ⟨i.1 - 1, by omega⟩ + w ⟨i.1, by omega⟩ := by
  let p : Fin n := ⟨i.1 - 1, by omega⟩
  let q : Fin n := ⟨i.1 + 1, hi1⟩
  have hpq : p ≠ q := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [p, q] at hv
    omega
  rw [fuzzyDegree_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
  have hqmem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase p) _ hqmem]
  have hrest :
      ∑ y ∈ (Finset.univ.erase p).erase q, (generalFuzzyPath n w hw0 hw1).edgeMem i y = 0 := by
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hyq : y ≠ q := (Finset.mem_erase.mp hy).1
    have hyp : y ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
    have h1 : ¬ (i.1 + 1 = y.1) := fun h ↦ hyq (Fin.ext (by dsimp [q]; omega))
    have h2 : ¬ (y.1 + 1 = i.1) := fun h ↦ hyp (Fin.ext (by dsimp [p]; omega))
    simp [generalFuzzyPath_edgeMem, h1, h2]
  have hpv : (generalFuzzyPath n w hw0 hw1).edgeMem i p = w ⟨i.1 - 1, by omega⟩ := by
    rw [generalFuzzyPath_edgeMem]
    split_ifs with h1 h2
    · exfalso; dsimp [p] at h1; omega
    · rfl
    · exfalso; dsimp [p] at h2; omega
  have hqv : (generalFuzzyPath n w hw0 hw1).edgeMem i q = w ⟨i.1, by omega⟩ := by
    rw [generalFuzzyPath_edgeMem]
    split_ifs with h1
    · rfl
    · exfalso; dsimp [q] at h1; omega
    · exfalso; dsimp [q] at h1; omega
  rw [hrest, add_zero, hpv, hqv]

end Paths

end Papers.arxiv_2604_13113
