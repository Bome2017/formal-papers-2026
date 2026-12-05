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

public import Papers.arxiv_2604_13113.Bounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extremal Characterization and Worked Examples of the Fuzzy Sigma Index

Formalization (under standard Lean axioms) of the extremal characterizations and worked examples
for the fuzzy sigma index $\sigma^*(\Gamma)$ from Duaa Abdullah, *"Degree Variance and the Fuzzy
Sigma Index in Fuzzy Graphs"* (`arXiv:2604.13113v1`), `Abdullah.tex`
(`L180-206`, `536-655`):

1. **Minimum characterization** (`\label{fuzzyExtremal01}`, `Abdullah.tex:579-584`):
   `fuzzyExtremal01` ($\sigma^*(\Gamma) = 0 \iff \Gamma\text{ is fuzzy-regular}$) and companions.
2. **Maximum characterization** (`\label{fuzzyExtremal02}`,
   `Abdullah.tex:588-611`): `fuzzyExtremal02_bound`, `fuzzyExtremal02_eq_iff_degree`,
   `fuzzyExtremal02_eq_iff` (Case-1 repair requiring `0 < Γ.fuzzySize`), and
   `fuzzyExtremal02_zero_eq_discrepancy`.
3. **Single-edge extremality** (`\label{fuzzycorollary03}`, `Abdullah.tex:613-616`):
   `fuzzyCorollary03_extremal` and `fuzzyStar_strictly_less_than_extremal`.
4. **Worked TikZ examples**: `fig001FuzzyGraph` (`Abdullah.tex:180-206`), `fig002FuzzyGraph`
   (`Abdullah.tex:536-571`), and `fig001RegFuzzy` (`Abdullah.tex:620-654`).

## Main declarations

- `Papers.arxiv_2604_13113.fuzzyExtremal01`,
  `Papers.arxiv_2604_13113.fuzzySigmaIndex_pos_iff_not_isFuzzyRegular`.
- `Papers.arxiv_2604_13113.fuzzyExtremal02_bound`,
  `Papers.arxiv_2604_13113.fuzzyExtremal02_eq_iff_degree`,
  `Papers.arxiv_2604_13113.fuzzyExtremal02_eq_iff`,
  `Papers.arxiv_2604_13113.fuzzyExtremal02_zero_eq_discrepancy`.
- `Papers.arxiv_2604_13113.fuzzyCorollary03_extremal`,
  `Papers.arxiv_2604_13113.fuzzyStar_strictly_less_than_extremal`.
- `Papers.arxiv_2604_13113.fig001FuzzyGraph`, `Papers.arxiv_2604_13113.fig001FuzzyGraph_values`,
  `Papers.arxiv_2604_13113.fig002FuzzyGraph`, `Papers.arxiv_2604_13113.fig002FuzzyGraph_values`,
  `Papers.arxiv_2604_13113.fig001RegFuzzy`, `Papers.arxiv_2604_13113.fig001RegFuzzy_values`.

## Source correspondence

Corresponds to `Abdullah.tex` (`arXiv:2604.13113v1`):
`L180-206`, `L536-571`,
`L579-584`, `L588-611`,
`L613-616`, and `L620-654`.

## Formalization notes

- `Abdullah.tex:593` omits $\mathrm{ew}(\Gamma) > 0$ when asserting that equality in
  `\eqref{eqq1fuzzyExtremal02}` yields one positive fuzzy edge
  (`fuzzyExtremal02_zero_eq_discrepancy` on `bot : FuzzyGraph (Fin 2)`; repaired in
  `fuzzyExtremal02_eq_iff`).
- `Abdullah.tex:620-621, 653` describe `\label{fig001regfuzzy}` as "fuzzy 4-regular" with "four
  incident fuzzy edges" per vertex; each vertex has support degree `3`
  (`fig001RegFuzzy_support_degree`), and the TikZ picture (`Abdullah.tex:649-650`) leaves one
  matching edge commented out and another unlabeled despite the prose calculation (`ew = 3`).
-/

public section

namespace Papers.arxiv_2604_13113

open SimpleGraph SimpleGraph.FuzzyGraph
open scoped Finset

section ExtremalMinimum

/-- On a nonempty finite fuzzy graph, `fuzzySigmaIndex Γ = 0` iff every vertex has fuzzy degree
equal to the average fuzzy degree `Γ.averageFuzzyDegree`. -/
theorem fuzzySigmaIndex_eq_zero_iff_forall_fuzzyDegree_eq_average {V : Type*} [Fintype V]
    [Nonempty V] (Γ : FuzzyGraph V) :
    fuzzySigmaIndex Γ = 0 ↔ ∀ v : V, Γ.fuzzyDegree v = Γ.averageFuzzyDegree := by
  have hnpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [fuzzySigmaIndex_def, div_eq_zero_iff]
  constructor
  · rintro (hsum | hcard)
    · have hsq : ∀ v ∈ (Finset.univ : Finset V),
          (Γ.fuzzyDegree v - Γ.averageFuzzyDegree) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum
      intro v
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hsq v (Finset.mem_univ v)))
    · exact absurd hcard hnpos.ne'
  · intro hall
    left
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [hall v, sub_self, sq, mul_zero]

/-- **Minimum extremal characterization** (`\label{fuzzyExtremal01}`, `Abdullah.tex:579-584`):
for a nonempty finite fuzzy graph `Γ`, $\sigma^*(\Gamma) = 0$ iff $\Gamma$ is fuzzy-regular. -/
theorem fuzzyExtremal01 {V : Type*} [Fintype V] [Nonempty V] (Γ : FuzzyGraph V) :
    fuzzySigmaIndex Γ = 0 ↔ Γ.IsFuzzyRegular := by
  rw [fuzzySigmaIndex_eq_zero_iff_forall_fuzzyDegree_eq_average, isFuzzyRegular_iff]
  constructor
  · intro h
    exact ⟨Γ.averageFuzzyDegree, Γ.averageFuzzyDegree_nonneg, h⟩
  · rintro ⟨r, _, hr⟩ v
    have havg : Γ.averageFuzzyDegree = r := IsFuzzyRegular.fuzzyDegree_eq_average Γ hr
    rw [hr v, havg]

/-- A nonempty finite fuzzy graph has strictly positive fuzzy sigma index iff it is not
fuzzy-regular. -/
theorem fuzzySigmaIndex_pos_iff_not_isFuzzyRegular {V : Type*} [Fintype V] [Nonempty V]
    (Γ : FuzzyGraph V) :
    0 < fuzzySigmaIndex Γ ↔ ¬ Γ.IsFuzzyRegular := by
  rw [lt_iff_le_and_ne, and_iff_right (fuzzySigmaIndex_nonneg Γ), ne_comm]
  simp only [ne_eq, fuzzyExtremal01]

end ExtremalMinimum

section ExtremalMaximum

/-- **Maximum extremal bound**:
for `2 ≤ |V|`, $\sigma^*(\Gamma) \le \frac{2\,\mathrm{ew}(\Gamma)^2}{|V|}
\left(1 - \frac{2}{|V|}\right)$. -/
theorem fuzzyExtremal02_bound {V : Type*} [Fintype V] (Γ : FuzzyGraph V)
    (hn : 2 ≤ Fintype.card V) :
    fuzzySigmaIndex Γ ≤
      2 * Γ.fuzzySize ^ 2 / (Fintype.card V : ℝ) * (1 - 2 / (Fintype.card V : ℝ)) :=
  fuzzySigmaIndex_le_singleEdge_bound Γ hn

/-- Equality in the sum-of-squares bound `\eqref{eqq2fuzzyExtremal02}` holds iff every vertex
fuzzy degree belongs to `{0, Γ.fuzzySize}`. -/
theorem sum_fuzzyDegree_sq_eq_two_mul_fuzzySize_sq_iff {V : Type*} [Fintype V]
    (Γ : FuzzyGraph V) :
    ∑ v : V, Γ.fuzzyDegree v ^ 2 = 2 * Γ.fuzzySize ^ 2 ↔
      ∀ v : V, Γ.fuzzyDegree v = 0 ∨ Γ.fuzzyDegree v = Γ.fuzzySize := by
  have hdiff :
      ∑ v : V, Γ.fuzzyDegree v * (Γ.fuzzySize - Γ.fuzzyDegree v) =
        2 * Γ.fuzzySize ^ 2 - ∑ v : V, Γ.fuzzyDegree v ^ 2 := by
    have hterm : ∀ v : V,
        Γ.fuzzyDegree v * (Γ.fuzzySize - Γ.fuzzyDegree v) =
          Γ.fuzzySize * Γ.fuzzyDegree v - Γ.fuzzyDegree v ^ 2 := fun v ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Γ.sum_fuzzyDegree_eq_two_mul_fuzzySize]
    ring
  have hnn : ∀ v ∈ (Finset.univ : Finset V),
      0 ≤ Γ.fuzzyDegree v * (Γ.fuzzySize - Γ.fuzzyDegree v) :=
    fun v _ ↦ mul_nonneg (Γ.fuzzyDegree_nonneg v) (sub_nonneg.mpr (Γ.fuzzyDegree_le_fuzzySize v))
  have hzero :
      ∑ v : V, Γ.fuzzyDegree v ^ 2 = 2 * Γ.fuzzySize ^ 2 ↔
        ∑ v : V, Γ.fuzzyDegree v * (Γ.fuzzySize - Γ.fuzzyDegree v) = 0 := by
    rw [hdiff, sub_eq_zero, eq_comm]
  rw [hzero, Finset.sum_eq_zero_iff_of_nonneg hnn]
  constructor
  · intro h v
    rcases mul_eq_zero.mp (h v (Finset.mem_univ v)) with hv | hv
    · exact Or.inl hv
    · exact Or.inr (sub_eq_zero.mp hv).symm
  · intro h v _
    rcases h v with hv | hv
    · simp [hv]
    · simp [hv]

/-- For `2 ≤ |V|`, equality in `\eqref{eqq1fuzzyExtremal02}` is equivalent to equality in the
sum-of-squares bound `\eqref{eqq2fuzzyExtremal02}`. -/
theorem fuzzySigmaIndex_eq_singleEdge_bound_iff_sum_sq {V : Type*} [Fintype V]
    (Γ : FuzzyGraph V) (hn : 2 ≤ Fintype.card V) :
    fuzzySigmaIndex Γ =
        2 * Γ.fuzzySize ^ 2 / (Fintype.card V : ℝ) * (1 - 2 / (Fintype.card V : ℝ)) ↔
      ∑ v : V, Γ.fuzzyDegree v ^ 2 = 2 * Γ.fuzzySize ^ 2 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hid :
      2 * Γ.fuzzySize ^ 2 / (Fintype.card V : ℝ) * (1 - 2 / (Fintype.card V : ℝ)) =
        2 * Γ.fuzzySize ^ 2 / (Fintype.card V : ℝ) -
          (2 * Γ.fuzzySize / (Fintype.card V : ℝ)) ^ 2 := by
    field_simp [hn0]
  rw [fuzzySigmaIndex_eq_sq_sub_average_sq, averageFuzzyDegree_def, hid]
  constructor
  · intro h
    have hdiv :
        (∑ v : V, Γ.fuzzyDegree v ^ 2) / (Fintype.card V : ℝ) =
          2 * Γ.fuzzySize ^ 2 / (Fintype.card V : ℝ) := by
      linarith
    exact div_left_inj₀ hn0 |>.mp hdiv
  · intro h
    rw [h]

/-- Degree-sequence characterization of equality in `\label{fuzzyExtremal02}` when
`2 ≤ |V|` and `0 < Γ.fuzzySize`: equality holds iff two distinct vertices have fuzzy degree
`Γ.fuzzySize` and every other vertex has fuzzy degree `0`. -/
theorem fuzzyExtremal02_eq_iff_degree {V : Type*} [Fintype V] (Γ : FuzzyGraph V)
    (hn : 2 ≤ Fintype.card V) (hew : 0 < Γ.fuzzySize) :
    fuzzySigmaIndex Γ =
        2 * Γ.fuzzySize ^ 2 / (Fintype.card V : ℝ) * (1 - 2 / (Fintype.card V : ℝ)) ↔
      ∃ u v : V, u ≠ v ∧ Γ.fuzzyDegree u = Γ.fuzzySize ∧ Γ.fuzzyDegree v = Γ.fuzzySize ∧
        (∀ w : V, w ≠ u → w ≠ v → Γ.fuzzyDegree w = 0) := by
  classical
  rw [fuzzySigmaIndex_eq_singleEdge_bound_iff_sum_sq Γ hn,
    sum_fuzzyDegree_sq_eq_two_mul_fuzzySize_sq_iff]
  constructor
  · intro hall
    let S : Finset V := Finset.univ.filter fun x ↦ Γ.fuzzyDegree x = Γ.fuzzySize
    have hsum : ∑ x : V, Γ.fuzzyDegree x = (S.card : ℝ) * Γ.fuzzySize := by
      have hsplit :
          ∑ x : V, Γ.fuzzyDegree x =
            (∑ x ∈ S, Γ.fuzzyDegree x) +
              (∑ x ∈ Finset.univ.filter (fun x ↦ Γ.fuzzyDegree x ≠ Γ.fuzzySize),
                Γ.fuzzyDegree x) := by
        simpa [S] using
          (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V)
            (fun x ↦ Γ.fuzzyDegree x = Γ.fuzzySize) Γ.fuzzyDegree).symm
      have hS : ∑ x ∈ S, Γ.fuzzyDegree x = (S.card : ℝ) * Γ.fuzzySize := by
        calc
          ∑ x ∈ S, Γ.fuzzyDegree x = ∑ _x ∈ S, Γ.fuzzySize :=
            Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2
          _ = (S.card : ℝ) * Γ.fuzzySize := by simp
      have hnotS :
          ∑ x ∈ Finset.univ.filter (fun x ↦ Γ.fuzzyDegree x ≠ Γ.fuzzySize),
            Γ.fuzzyDegree x = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hne : Γ.fuzzyDegree x ≠ Γ.fuzzySize := (Finset.mem_filter.mp hx).2
        exact (hall x).resolve_right hne
      rw [hsplit, hS, hnotS, add_zero]
    rw [Γ.sum_fuzzyDegree_eq_two_mul_fuzzySize] at hsum
    have hcard : S.card = 2 := by exact_mod_cast mul_right_cancel₀ hew.ne' hsum.symm
    obtain ⟨u, v, huv, hSuv⟩ := Finset.card_eq_two.mp hcard
    have hu : Γ.fuzzyDegree u = Γ.fuzzySize :=
      (Finset.mem_filter.mp (by rw [hSuv]; simp : u ∈ S)).2
    have hv : Γ.fuzzyDegree v = Γ.fuzzySize :=
      (Finset.mem_filter.mp (by rw [hSuv]; simp : v ∈ S)).2
    refine ⟨u, v, huv, hu, hv, fun w hwu hwv ↦ ?_⟩
    have hw_not_mem : w ∉ S := by rw [hSuv]; simp [hwu, hwv]
    exact (hall w).resolve_right fun h ↦
      hw_not_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)
  · rintro ⟨u, v, _, hu, hv, hrest⟩ x
    by_cases hxu : x = u
    · exact Or.inr (hxu ▸ hu)
    · by_cases hxv : x = v
      · exact Or.inr (hxv ▸ hv)
      · exact Or.inl (hrest x hxu hxv)

/-- **Maximum extremal equality characterization** (`\label{fuzzyExtremal02}`, Case-1 repair):
for `2 ≤ |V|` and `0 < Γ.fuzzySize`, equality in `\eqref{eqq1fuzzyExtremal02}` holds iff `Γ` has
a unique positive fuzzy edge `{u, v}` of membership `Γ.fuzzySize` (and degree sequence
`{Γ.fuzzySize, Γ.fuzzySize, 0, ..., 0}`). -/
theorem fuzzyExtremal02_eq_iff {V : Type*} [Fintype V] (Γ : FuzzyGraph V)
    (hn : 2 ≤ Fintype.card V) (hew : 0 < Γ.fuzzySize) :
    fuzzySigmaIndex Γ =
        2 * Γ.fuzzySize ^ 2 / (Fintype.card V : ℝ) * (1 - 2 / (Fintype.card V : ℝ)) ↔
      ∃ u v : V,
        u ≠ v ∧
        Γ.edgeMem u v = Γ.fuzzySize ∧
        (∀ x y : V, (x = u ∧ y = v) ∨ (x = v ∧ y = u) ∨ Γ.edgeMem x y = 0) ∧
        Γ.fuzzyDegree u = Γ.fuzzySize ∧
        Γ.fuzzyDegree v = Γ.fuzzySize ∧
        (∀ w : V, w ≠ u → w ≠ v → Γ.fuzzyDegree w = 0) := by
  rw [fuzzyExtremal02_eq_iff_degree Γ hn hew]
  constructor
  · rintro ⟨u, v, huv, hu, hv, hrest⟩
    have hother : ∀ x y : V, (x = u ∧ y = v) ∨ (x = v ∧ y = u) ∨ Γ.edgeMem x y = 0 := by
      intro x y
      by_cases hxu : x = u
      · by_cases hyu : y = u
        · exact Or.inr (Or.inr (by rw [hxu, hyu]; exact Γ.edgeMem_self u))
        · by_cases hyv : y = v
          · exact Or.inl ⟨hxu, hyv⟩
          · exact Or.inr (Or.inr
              (Γ.edgeMem_eq_zero_of_fuzzyDegree_eq_zero_right x (hrest y hyu hyv)))
      · by_cases hxv : x = v
        · by_cases hyu : y = u
          · exact Or.inr (Or.inl ⟨hxv, hyu⟩)
          · by_cases hyv : y = v
            · exact Or.inr (Or.inr (by rw [hxv, hyv]; exact Γ.edgeMem_self v))
            · exact Or.inr (Or.inr
                (Γ.edgeMem_eq_zero_of_fuzzyDegree_eq_zero_right x (hrest y hyu hyv)))
        · exact Or.inr (Or.inr (Γ.edgeMem_eq_zero_of_fuzzyDegree_eq_zero_left (hrest x hxu hxv) y))
    have hedge : Γ.edgeMem u v = Γ.fuzzySize := by
      have hsum : Γ.fuzzyDegree u = Γ.edgeMem u v := by
        rw [Γ.fuzzyDegree_def, Finset.sum_eq_single v]
        · intro y _ hy
          rcases hother u y with ⟨_, hyv⟩ | ⟨huv', _⟩ | hy0
          · exact absurd hyv hy
          · exact absurd huv' huv
          · exact hy0
        · intro hvmem; exact False.elim (hvmem (Finset.mem_univ v))
      rw [← hsum, hu]
    exact ⟨u, v, huv, hedge, hother, hu, hv, hrest⟩
  · rintro ⟨u, v, huv, _, _, hu, hv, hrest⟩
    exact ⟨u, v, huv, hu, hv, hrest⟩

/-- Counterexample showing why `0 < Γ.fuzzySize` is required in `fuzzyExtremal02_eq_iff`
(`Abdullah.tex:593`): on the empty fuzzy graph `bot : FuzzyGraph (Fin 2)`, equality in
`\eqref{eqq1fuzzyExtremal02}` holds even though `Γ.fuzzySize = 0` and there is no positive fuzzy
edge. -/
theorem fuzzyExtremal02_zero_eq_discrepancy :
    let Γ : FuzzyGraph (Fin 2) := bot
    fuzzySigmaIndex Γ =
        2 * Γ.fuzzySize ^ 2 / (Fintype.card (Fin 2) : ℝ) *
          (1 - 2 / (Fintype.card (Fin 2) : ℝ)) ∧
      Γ.fuzzySize = 0 ∧
      ¬ ∃ u v : Fin 2, 0 < Γ.edgeMem u v := by
  refine ⟨?_, fuzzySize_bot, ?_⟩
  · simp [fuzzySigmaIndex_bot, fuzzySize_bot]
  · rintro ⟨u, v, h⟩
    rw [bot_edgeMem] at h
    linarith

end ExtremalMaximum

section SingleEdgeCorollary

private lemma fuzzyDegree_eq_of_singleEdge {V : Type*} [Fintype V] (Γ : FuzzyGraph V)
    {u v : V} (huv : u ≠ v) {w : ℝ} (hedge : Γ.edgeMem u v = w)
    (hother : ∀ x y : V, (x = u ∧ y = v) ∨ (x = v ∧ y = u) ∨ Γ.edgeMem x y = 0) :
    Γ.fuzzyDegree u = w ∧ Γ.fuzzyDegree v = w ∧
      ∀ z : V, z ≠ u → z ≠ v → Γ.fuzzyDegree z = 0 := by
  classical
  refine ⟨?_, ?_, fun z hzu hzv ↦ ?_⟩
  · rw [Γ.fuzzyDegree_def, Finset.sum_eq_single v]
    · exact hedge
    · intro y _ hy
      rcases hother u y with ⟨_, hyv⟩ | ⟨huv', _⟩ | hy0
      · exact absurd hyv hy
      · exact absurd huv' huv
      · exact hy0
    · intro hvmem; exact False.elim (hvmem (Finset.mem_univ v))
  · rw [Γ.fuzzyDegree_def, Finset.sum_eq_single u]
    · rw [Γ.edgeMem_symm, hedge]
    · intro y _ hy
      rcases hother v y with ⟨hvu', _⟩ | ⟨_, hyu⟩ | hy0
      · exact absurd hvu'.symm huv
      · exact absurd hyu hy
      · exact hy0
    · intro humem; exact False.elim (humem (Finset.mem_univ u))
  · rw [Γ.fuzzyDegree_def]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rcases hother z y with ⟨hzu', _⟩ | ⟨hzv', _⟩ | hy0
    · exact absurd hzu' hzu
    · exact absurd hzv' hzv
    · exact hy0

/-- **Single-edge extremality** (`\label{fuzzycorollary03}`, `Abdullah.tex:613-615`): among all
fuzzy graphs on `Fin n` (`2 ≤ n`) of fixed fuzzy size `w = Γ.fuzzySize` with `0 < w ≤ 1`,
`singleEdgeFuzzyGraph` maximizes `fuzzySigmaIndex`, and equality characterizes single-edge fuzzy
graphs of weight `w`. -/
theorem fuzzyCorollary03_extremal {n : ℕ} (hn : 2 ≤ n) (Γ : FuzzyGraph (Fin n))
    (u₀ v₀ : Fin n) (huv₀ : u₀ ≠ v₀) {w : ℝ} (hw : Γ.fuzzySize = w) (hw0 : 0 < w)
    (hw1 : w ≤ 1) :
    fuzzySigmaIndex Γ ≤
        fuzzySigmaIndex (singleEdgeFuzzyGraph n u₀ v₀ huv₀ w hw0.le hw1) ∧
      (fuzzySigmaIndex Γ =
          fuzzySigmaIndex (singleEdgeFuzzyGraph n u₀ v₀ huv₀ w hw0.le hw1) ↔
        ∃ u v : Fin n, u ≠ v ∧ Γ.edgeMem u v = w ∧
          ∀ x y : Fin n, (x = u ∧ y = v) ∨ (x = v ∧ y = u) ∨ Γ.edgeMem x y = 0) := by
  have hn' : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  have hse :
      fuzzySigmaIndex (singleEdgeFuzzyGraph n u₀ v₀ huv₀ w hw0.le hw1) =
        2 * w ^ 2 / (n : ℝ) * (1 - 2 / (n : ℝ)) :=
    fuzzySigmaIndex_singleEdgeFuzzyGraph n u₀ v₀ huv₀ w hw0.le hw1
  have hbd : fuzzySigmaIndex Γ ≤ 2 * w ^ 2 / (n : ℝ) * (1 - 2 / (n : ℝ)) := by
    simpa [hw, Fintype.card_fin] using fuzzyExtremal02_bound Γ hn'
  refine ⟨hbd.trans_eq hse.symm, ?_⟩
  rw [hse]
  have heq := fuzzyExtremal02_eq_iff Γ hn' (hw ▸ hw0)
  simp only [hw, Fintype.card_fin] at heq
  rw [heq]
  constructor
  · rintro ⟨u, v, huv, hedge, hother, _⟩
    exact ⟨u, v, huv, hedge, hother⟩
  · rintro ⟨u, v, huv, hedge, hother⟩
    obtain ⟨hdu, hdv, hdw⟩ := fuzzyDegree_eq_of_singleEdge Γ huv hedge hother
    exact ⟨u, v, huv, hedge, hother, hdu, hdv, hdw⟩

/-- **Strict sub-extremality of fuzzy stars** (`Abdullah.tex:616`): for `3 ≤ n` and `0 < α`,
every uniform fuzzy star `fuzzyStar n c α h0 h1` achieves strictly smaller `fuzzySigmaIndex`
than the single-edge extremal upper bound for its fuzzy size. -/
theorem fuzzyStar_strictly_less_than_extremal {n : ℕ} (hn : 3 ≤ n) (c : Fin n) (α : ℝ)
    (h0 : 0 ≤ α) (h1 : α ≤ 1) (hpos : 0 < α) :
    fuzzySigmaIndex (fuzzyStar n c α h0 h1) <
      2 * (fuzzyStar n c α h0 h1).fuzzySize ^ 2 / (n : ℝ) * (1 - 2 / (n : ℝ)) := by
  rw [fuzzySigmaIndex_fuzzyStar (by omega : 1 ≤ n), fuzzySize_fuzzyStar]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hn1]
  have hdiff :
      2 * (((n : ℝ) - 1) * α) ^ 2 / (n : ℝ) * (1 - 2 / (n : ℝ)) -
          ((n : ℝ) - 1) * (((n : ℝ) - 2) ^ 2 * α ^ 2) / (n : ℝ) ^ 2 =
        ((n : ℝ) - 1) * ((n : ℝ) - 2) * α ^ 2 / (n : ℝ) := by
    field_simp [hn0]; ring
  have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hgap : 0 < ((n : ℝ) - 1) * ((n : ℝ) - 2) * α ^ 2 / (n : ℝ) :=
    div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_pos hpos)) hnpos
  linarith

end SingleEdgeCorollary

section WorkedExamples

/-- Three-vertex worked fuzzy graph (`\label{fig001fuzzygraph}`, `Abdullah.tex:180-206`) with
unit vertex memberships and edge weights `μ(v₁, v₂) = 0.8`, `μ(v₁, v₃) = 0.3`,
`μ(v₂, v₃) = 0.6`. -/
def fig001FuzzyGraph : FuzzyGraph (Fin 3) where
  vertexMem _ := 1
  edgeMem u v :=
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 0.8
    else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then 0.3
    else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 0.6
    else 0
  vertexMem_nonneg _ := zero_le_one
  vertexMem_le_one _ := le_rfl
  edgeMem_nonneg u v := by split_ifs <;> norm_num
  edgeMem_symm u v := by fin_cases u <;> fin_cases v <;> rfl
  edgeMem_self u := by fin_cases u <;> simp
  edgeMem_le_min u v := by simp only [min_self]; split_ifs <;> norm_num

@[simp, grind =]
theorem fig001FuzzyGraph_vertexMem (v : Fin 3) : fig001FuzzyGraph.vertexMem v = 1 := by rfl

theorem fig001FuzzyGraph_edgeMem (u v : Fin 3) :
    fig001FuzzyGraph.edgeMem u v =
      if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 0.8
      else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then 0.3
      else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 0.6
      else 0 := by rfl

theorem fig001FuzzyGraph_connected : fig001FuzzyGraph.support.Connected := by
  refine SimpleGraph.Connected.of_isUniversal (v := 0) fun v hv ↦ ?_
  rw [support_adj_iff, fig001FuzzyGraph_edgeMem]
  fin_cases v <;> first | exact absurd rfl hv.symm | norm_num

theorem fig001FuzzyGraph_fuzzyDegree (v : Fin 3) :
    fig001FuzzyGraph.fuzzyDegree v =
      if v = 0 then 1.1 else if v = 1 then 1.4 else 0.9 := by
  rw [fuzzyDegree_def, Fin.sum_univ_three]
  fin_cases v <;> simp [fig001FuzzyGraph_edgeMem] <;> norm_num

theorem fig001FuzzyGraph_fuzzySize : fig001FuzzyGraph.fuzzySize = 1.7 := by
  have h := fig001FuzzyGraph.sum_fuzzyDegree_eq_two_mul_fuzzySize
  rw [Fin.sum_univ_three, fig001FuzzyGraph_fuzzyDegree, fig001FuzzyGraph_fuzzyDegree,
    fig001FuzzyGraph_fuzzyDegree] at h
  norm_num at h ⊢; linarith

theorem fig001FuzzyGraph_averageFuzzyDegree : fig001FuzzyGraph.averageFuzzyDegree = 17 / 15 := by
  rw [averageFuzzyDegree_def, fig001FuzzyGraph_fuzzySize, Fintype.card_fin]; norm_num

theorem fig001FuzzyGraph_fuzzySigmaIndex : fuzzySigmaIndex fig001FuzzyGraph = 19 / 450 := by
  rw [fuzzySigmaIndex_def, Fintype.card_fin, fig001FuzzyGraph_averageFuzzyDegree,
    Fin.sum_univ_three]
  simp only [fig001FuzzyGraph_fuzzyDegree]; norm_num

/-- Summary theorem for `\label{fig001fuzzygraph}` (`Abdullah.tex:180-206`): connected support,
fuzzy degrees `(1.1, 1.4, 0.9)`, fuzzy size `1.7`, average degree `17 / 15`, and
$\sigma^*(\Gamma) = 19 / 450$. -/
theorem fig001FuzzyGraph_values :
    fig001FuzzyGraph.support.Connected ∧
      fig001FuzzyGraph.fuzzyDegree 0 = 1.1 ∧
      fig001FuzzyGraph.fuzzyDegree 1 = 1.4 ∧
      fig001FuzzyGraph.fuzzyDegree 2 = 0.9 ∧
      fig001FuzzyGraph.fuzzySize = 1.7 ∧
      fig001FuzzyGraph.averageFuzzyDegree = 17 / 15 ∧
      fuzzySigmaIndex fig001FuzzyGraph = 19 / 450 := by
  refine ⟨fig001FuzzyGraph_connected, ?_, ?_, ?_, fig001FuzzyGraph_fuzzySize,
    fig001FuzzyGraph_averageFuzzyDegree, fig001FuzzyGraph_fuzzySigmaIndex⟩ <;>
    simp [fig001FuzzyGraph_fuzzyDegree]

/-- Fuzzy complement graph (`\label{fig002fuzzygraph}`, `Abdullah.tex:536-571`) of
`fig001FuzzyGraph`. -/
def fig002FuzzyGraph : FuzzyGraph (Fin 3) := fig001FuzzyGraph.complement

theorem fig002FuzzyGraph_def : fig002FuzzyGraph = fig001FuzzyGraph.complement := by rfl

@[simp, grind =]
theorem fig002FuzzyGraph_vertexMem (v : Fin 3) : fig002FuzzyGraph.vertexMem v = 1 := by
  rw [fig002FuzzyGraph_def, complement_vertexMem, fig001FuzzyGraph_vertexMem]

theorem fig002FuzzyGraph_edgeMem (u v : Fin 3) :
    fig002FuzzyGraph.edgeMem u v =
      if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 0.2
      else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then 0.7
      else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 0.4
      else 0 := by
  fin_cases u <;> fin_cases v <;>
    first
    | (rw [fig002FuzzyGraph_def, complement_edgeMem_self]; simp)
    | (rw [fig002FuzzyGraph_def, complement_edgeMem_of_ne _ (by decide)];
        simp [fig001FuzzyGraph_edgeMem]; norm_num)

theorem fig002FuzzyGraph_connected : fig002FuzzyGraph.support.Connected := by
  refine SimpleGraph.Connected.of_isUniversal (v := 0) fun v hv ↦ ?_
  rw [support_adj_iff, fig002FuzzyGraph_edgeMem]
  fin_cases v <;> first | exact absurd rfl hv.symm | norm_num

theorem fig002FuzzyGraph_fuzzyDegree (v : Fin 3) :
    fig002FuzzyGraph.fuzzyDegree v =
      if v = 0 then 0.9 else if v = 1 then 0.6 else 1.1 := by
  rw [fig002FuzzyGraph_def,
    fuzzyDegree_complement_of_vertexMem_eq_one fig001FuzzyGraph fig001FuzzyGraph_vertexMem v,
    Fintype.card_fin, fig001FuzzyGraph_fuzzyDegree]
  fin_cases v <;> norm_num

theorem fig002FuzzyGraph_fuzzySize : fig002FuzzyGraph.fuzzySize = 1.3 := by
  have h := fig002FuzzyGraph.sum_fuzzyDegree_eq_two_mul_fuzzySize
  rw [Fin.sum_univ_three, fig002FuzzyGraph_fuzzyDegree, fig002FuzzyGraph_fuzzyDegree,
    fig002FuzzyGraph_fuzzyDegree] at h
  norm_num at h ⊢; linarith

theorem fig002FuzzyGraph_averageFuzzyDegree : fig002FuzzyGraph.averageFuzzyDegree = 13 / 15 := by
  rw [averageFuzzyDegree_def, fig002FuzzyGraph_fuzzySize, Fintype.card_fin]; norm_num

theorem fig002FuzzyGraph_fuzzySigmaIndex : fuzzySigmaIndex fig002FuzzyGraph = 19 / 450 := by
  rw [fuzzySigmaIndex_def, Fintype.card_fin, fig002FuzzyGraph_averageFuzzyDegree,
    Fin.sum_univ_three]
  simp only [fig002FuzzyGraph_fuzzyDegree]; norm_num

/-- Summary theorem for `\label{fig002fuzzygraph}` (`Abdullah.tex:536-571`): connected support,
complement edge weights `(0.2, 0.7, 0.4)`, fuzzy degrees `(0.9, 0.6, 1.1)`, fuzzy size `1.3`,
average degree `13 / 15`, and $\sigma^*(\overline{\Gamma}) = 19 / 450 = \sigma^*(\Gamma)$. -/
theorem fig002FuzzyGraph_values :
    fig002FuzzyGraph.support.Connected ∧
      fig002FuzzyGraph.edgeMem 0 1 = 0.2 ∧
      fig002FuzzyGraph.edgeMem 0 2 = 0.7 ∧
      fig002FuzzyGraph.edgeMem 1 2 = 0.4 ∧
      fig002FuzzyGraph.fuzzyDegree 0 = 0.9 ∧
      fig002FuzzyGraph.fuzzyDegree 1 = 0.6 ∧
      fig002FuzzyGraph.fuzzyDegree 2 = 1.1 ∧
      fig002FuzzyGraph.fuzzySize = 1.3 ∧
      fig002FuzzyGraph.averageFuzzyDegree = 13 / 15 ∧
      fuzzySigmaIndex fig002FuzzyGraph = 19 / 450 := by
  refine ⟨fig002FuzzyGraph_connected, ?_, ?_, ?_, ?_, ?_, ?_,
    fig002FuzzyGraph_fuzzySize, fig002FuzzyGraph_averageFuzzyDegree,
    fig002FuzzyGraph_fuzzySigmaIndex⟩ <;>
    simp [fig002FuzzyGraph_edgeMem, fig002FuzzyGraph_fuzzyDegree]

private def reg6TriAdj (u v : Fin 6) : Bool :=
  u != v && ((u.1 < 3 && v.1 < 3) || (3 ≤ u.1 && 3 ≤ v.1))

private def reg6MatchAdj (u v : Fin 6) : Bool :=
  (u.1 + 3 == v.1) || (v.1 + 3 == u.1)

private lemma reg6TriAdj_symm (u v : Fin 6) : reg6TriAdj u v = reg6TriAdj v u := by
  fin_cases u <;> fin_cases v <;> rfl

private lemma reg6MatchAdj_symm (u v : Fin 6) : reg6MatchAdj u v = reg6MatchAdj v u := by
  fin_cases u <;> fin_cases v <;> rfl

/-- Six-vertex fuzzy regular graph (`\label{fig001regfuzzy}`, `Abdullah.tex:620-654`): two
vertex-disjoint triangles `{0, 1, 2}` and `{3, 4, 5}` of edge weight `0.4`, joined by the
perfect matching `(0, 3), (1, 4), (2, 5)` of edge weight `0.2`. (While `Abdullah.tex:620-621, 653`
refers to it as "fuzzy 4-regular" with "four incident fuzzy edges", each vertex has three positive
incident edges and support degree `3`.) -/
def fig001RegFuzzy : FuzzyGraph (Fin 6) where
  vertexMem _ := 1
  edgeMem u v := if reg6TriAdj u v then 0.4 else if reg6MatchAdj u v then 0.2 else 0
  vertexMem_nonneg _ := zero_le_one
  vertexMem_le_one _ := le_rfl
  edgeMem_nonneg u v := by split_ifs <;> norm_num
  edgeMem_symm u v := by rw [reg6TriAdj_symm, reg6MatchAdj_symm]
  edgeMem_self u := by fin_cases u <;> simp [reg6TriAdj, reg6MatchAdj]
  edgeMem_le_min u v := by simp only [min_self]; split_ifs <;> norm_num

@[simp, grind =]
theorem fig001RegFuzzy_vertexMem (v : Fin 6) : fig001RegFuzzy.vertexMem v = 1 := by rfl

theorem fig001RegFuzzy_edgeMem (u v : Fin 6) :
    fig001RegFuzzy.edgeMem u v =
      if u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1)) then 0.4
      else if u.1 + 3 = v.1 ∨ v.1 + 3 = u.1 then 0.2
      else 0 := by
  fin_cases u <;> fin_cases v <;> simp [fig001RegFuzzy, reg6TriAdj, reg6MatchAdj]

theorem fig001RegFuzzy_connected : fig001RegFuzzy.support.Connected := by
  have hadj : ∀ {a b : Fin 6}, 0 < fig001RegFuzzy.edgeMem a b →
      fig001RegFuzzy.support.Reachable a b :=
    fun h ↦ ((support_adj_iff _ _ _).mpr h).reachable
  have h01 := hadj (a := 0) (b := 1) (by rw [fig001RegFuzzy_edgeMem]; norm_num)
  have h02 := hadj (a := 0) (b := 2) (by rw [fig001RegFuzzy_edgeMem]; norm_num)
  have h03 := hadj (a := 0) (b := 3) (by rw [fig001RegFuzzy_edgeMem]; norm_num)
  have h34 := hadj (a := 3) (b := 4) (by rw [fig001RegFuzzy_edgeMem]; norm_num)
  have h35 := hadj (a := 3) (b := 5) (by rw [fig001RegFuzzy_edgeMem]; norm_num)
  have hreach : ∀ v : Fin 6, fig001RegFuzzy.support.Reachable 0 v := fun v ↦ by
    fin_cases v <;>
      first | exact .refl 0 | exact h01 | exact h02 | exact h03 |
        exact h03.trans h34 | exact h03.trans h35
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

private lemma fig001RegFuzzy_support_adj_iff (u v : Fin 6) :
    fig001RegFuzzy.support.Adj u v ↔
      reg6TriAdj u v = true ∨ reg6MatchAdj u v = true := by
  rw [support_adj_iff]
  change 0 < (if reg6TriAdj u v then (0.4 : ℝ) else if reg6MatchAdj u v then 0.2 else 0) ↔ _
  split_ifs with h1 h2 <;> simp_all <;> norm_num

/-- Every vertex of `fig001RegFuzzy` has crisp support degree `3` (correcting the
"four incident fuzzy edges" / "fuzzy 4-regular" prose at `Abdullah.tex:620-621, 653`). -/
theorem fig001RegFuzzy_support_degree (v : Fin 6)
    [Fintype ↑(fig001RegFuzzy.support.neighborSet v)] :
    fig001RegFuzzy.support.degree v = 3 := by
  have hs : fig001RegFuzzy.support.neighborFinset v =
      match v.1 with
      | 0 => {1, 2, 3} | 1 => {0, 2, 4} | 2 => {0, 1, 5}
      | 3 => {0, 4, 5} | 4 => {1, 3, 5} | _ => {2, 3, 4} := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, fig001RegFuzzy_support_adj_iff]
    fin_cases v <;> fin_cases w <;> decide
  rw [SimpleGraph.degree, hs]
  fin_cases v <;> decide

theorem fig001RegFuzzy_fuzzyDegree (v : Fin 6) : fig001RegFuzzy.fuzzyDegree v = 1 := by
  rw [fuzzyDegree_def, Fin.sum_univ_six]
  fin_cases v <;> simp [fig001RegFuzzy_edgeMem] <;> norm_num

theorem fig001RegFuzzy_isFuzzyRegular : fig001RegFuzzy.IsFuzzyRegular :=
  (isFuzzyRegular_iff fig001RegFuzzy).mpr ⟨1, zero_le_one, fig001RegFuzzy_fuzzyDegree⟩

theorem fig001RegFuzzy_fuzzySize : fig001RegFuzzy.fuzzySize = 3 := by
  have h := fig001RegFuzzy.sum_fuzzyDegree_eq_two_mul_fuzzySize
  simp only [fig001RegFuzzy_fuzzyDegree, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  norm_num at h; linarith

theorem fig001RegFuzzy_averageFuzzyDegree : fig001RegFuzzy.averageFuzzyDegree = 1 := by
  rw [averageFuzzyDegree_def, fig001RegFuzzy_fuzzySize, Fintype.card_fin]; norm_num

theorem fig001RegFuzzy_fuzzySigmaIndex : fuzzySigmaIndex fig001RegFuzzy = 0 :=
  (fuzzyExtremal01 fig001RegFuzzy).mpr fig001RegFuzzy_isFuzzyRegular

/-- Summary theorem for `\label{fig001regfuzzy}` (`Abdullah.tex:620-654`): connected support,
uniform fuzzy degree `1`, fuzzy size `3`, average fuzzy degree `1`, $\sigma^*(\Gamma) = 0$,
and fuzzy regularity. -/
theorem fig001RegFuzzy_values :
    fig001RegFuzzy.support.Connected ∧
      (∀ v : Fin 6, fig001RegFuzzy.fuzzyDegree v = 1) ∧
      fig001RegFuzzy.fuzzySize = 3 ∧
      fig001RegFuzzy.averageFuzzyDegree = 1 ∧
      fuzzySigmaIndex fig001RegFuzzy = 0 ∧
      fig001RegFuzzy.IsFuzzyRegular :=
  ⟨fig001RegFuzzy_connected, fig001RegFuzzy_fuzzyDegree, fig001RegFuzzy_fuzzySize,
    fig001RegFuzzy_averageFuzzyDegree, fig001RegFuzzy_fuzzySigmaIndex,
    fig001RegFuzzy_isFuzzyRegular⟩

end WorkedExamples

end Papers.arxiv_2604_13113
