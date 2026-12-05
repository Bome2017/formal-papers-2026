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

import PaperLib.Probability.PopoviciuVariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Upper and Lower Bounds on the Fuzzy Sigma Index

Formalization (under standard Lean axioms) of the upper bounds, lower bounds, and counterexamples
for the fuzzy sigma index $\sigma^*(\Gamma)$ from Duaa Abdullah,
*"Degree Variance and the Fuzzy Sigma Index in Fuzzy Graphs"* (`arXiv:2604.13113v1`),
`Abdullah.tex` (`L317-486`):

1. **Popoviciu variance bounds**: `popoviciu_finset_variance_le`, `popoviciu_fin_variance_le`,
   the sharp bound `fuzzySigmaIndex_le_quarter_range_sq`, and `boundsFuzzy01`.
2. **Sum-of-squares and fuzzy-size bounds**: `sum_fuzzyDegree_sq_le_two_mul_fuzzySize_sq`,
   `fuzzySigmaIndex_le_singleEdge_bound`, `conjectureFuzzy`, and `conjectureFuzzy_fuzzyStar_strict`
   (refuting the equality claim for fuzzy stars in `Abdullah.tex:374, 393`).
3. **Refutation of `\label{theoremfuzzzy001}` and true companions**:
`standingHypotheses_nonempty`, `theoremfuzzzy001_disproof`,
   `theoremfuzzzy001_not_forall`, `eqq2theoremfuzzzy001_disproof`,
   `fuzzySigmaIndex_le_bhatia_davis`, `fuzzySigmaIndex_le_average_mul_max_sub_average`, and
   `theoremfuzzzy001_of_average_le`.
4. **Lower bound**:
   `lowerBoundsFuzzy01`.

## Main declarations

- `Papers.arxiv_2604_13113.popoviciu_finset_variance_le`,
  `Papers.arxiv_2604_13113.popoviciu_fin_variance_le`,
  `Papers.arxiv_2604_13113.fuzzySigmaIndex_le_quarter_range_sq`,
  `Papers.arxiv_2604_13113.boundsFuzzy01`.
- `Papers.arxiv_2604_13113.sum_fuzzyDegree_sq_le_two_mul_fuzzySize_sq`,
  `Papers.arxiv_2604_13113.fuzzySigmaIndex_le_singleEdge_bound`,
  `Papers.arxiv_2604_13113.conjectureFuzzy`,
  `Papers.arxiv_2604_13113.conjectureFuzzy_fuzzyStar_strict`.
- `Papers.arxiv_2604_13113.standingHypotheses_nonempty`,
  `Papers.arxiv_2604_13113.theoremfuzzzy001_disproof`,
  `Papers.arxiv_2604_13113.theoremfuzzzy001_not_forall`,
  `Papers.arxiv_2604_13113.eqq2theoremfuzzzy001_disproof`,
  `Papers.arxiv_2604_13113.fuzzySigmaIndex_le_bhatia_davis`,
  `Papers.arxiv_2604_13113.fuzzySigmaIndex_le_average_mul_max_sub_average`,
  `Papers.arxiv_2604_13113.theoremfuzzzy001_of_average_le`.
- `Papers.arxiv_2604_13113.lowerBoundsFuzzy01`.

## Source correspondence

Corresponds to `Abdullah.tex` (`arXiv:2604.13113v1`),
lines 317–486:
- `Abdullah.tex:320-370`: `\label{Boundsfuzzy01}`,
  `\label{eqq2Boundsfuzzy01}`.
- `Abdullah.tex:374-428`: `\label{conjecturefuzzy}`, `\label{eqq1conjecturefuzzy}`.
- `Abdullah.tex:434-456`: `\label{theoremfuzzzy001}`, `\label{eqq3theoremfuzzzy001}`.
- `Abdullah.tex:469-485`: `\label{lowerBoundsfuzzy01}`, `\label{eqq1lowerBoundsfuzzy01}`.

## Formalization notes

- `Abdullah.tex:329-333` (`\eqref{eqq2Boundsfuzzy01}`) omits the hypotheses `1 ≤ k` and
  `∀ i, a i ∈ [x, y]` in the displayed claim statement (the interval containment is added in
  prose at `Abdullah.tex:335`); `popoviciu_finset_variance_le` and `popoviciu_fin_variance_le`
  include these sharp hypotheses.
- `Abdullah.tex:374, 393` assert that equality in `\eqref{eqq1conjecturefuzzy}` is attained by
  fuzzy star graphs; in fact, strict inequality holds for every fuzzy star `fuzzyStar n c α`
  with `3 ≤ n` and `0 < α` (`conjectureFuzzy_fuzzyStar_strict`).
- `\label{theoremfuzzzy001}` (`\eqref{eqq1theoremfuzzzy001}`, `Abdullah.tex:434-439`) and
  intermediate `\eqref{eqq2theoremfuzzzy001}` (`Abdullah.tex:443`) are false under all
  standing and local hypotheses: `theoremfuzzzy001_disproof` and `theoremfuzzzy001_not_forall`
  refute `\eqref{eqq1theoremfuzzzy001}` on a connected crisp graph on `Fin 6` ($K_5$ with one
  pendant vertex), and `eqq2theoremfuzzzy001_disproof` refutes `\eqref{eqq2theoremfuzzzy001}` on
  a connected 4-vertex fuzzy star.
-/

public section

namespace Papers.arxiv_2604_13113

open SimpleGraph SimpleGraph.FuzzyGraph
open scoped Finset

section PopoviciuAndBounds

/-- **Popoviciu variance bound on a nonempty `Finset`**:
if `s` is nonempty and `a i ∈ [x, y]` for all `i ∈ s`, then the uniform empirical variance of
`a` on `s` is at most `(y - x) ^ 2 / 4`. -/
theorem popoviciu_finset_variance_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (a : ι → ℝ) {x y : ℝ} (ha : ∀ i ∈ s, a i ∈ Set.Icc x y) :
    (∑ i ∈ s, (a i - (∑ j ∈ s, a j) / (s.card : ℝ)) ^ 2) / (s.card : ℝ) ≤
      (y - x) ^ 2 / 4 := by
  have hs0 : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  let p : ι → ℝ := fun _ ↦ 1 / (s.card : ℝ)
  have hp_nn : ∀ i ∈ s, 0 ≤ p i := fun _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hp_sum : ∑ i ∈ s, p i = 1 := by
    simp only [p, Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hs0]
  have hpop := ProbabilityTheory.finset_variance_le_sq_of_bounded hp_nn hp_sum ha
  have havg : ∑ j ∈ s, p j * a j = (∑ j ∈ s, a j) / (s.card : ℝ) := by
    simp only [p, one_div]
    rw [← Finset.mul_sum, inv_mul_eq_div]
  have hvar :
      ∑ i ∈ s, p i * (a i - ∑ j ∈ s, p j * a j) ^ 2 =
        (∑ i ∈ s, (a i - (∑ j ∈ s, a j) / (s.card : ℝ)) ^ 2) / (s.card : ℝ) := by
    simp_rw [havg]
    simp only [p, one_div]
    rw [← Finset.mul_sum, inv_mul_eq_div]
  rw [hvar] at hpop
  linarith [show ((y - x) / 2) ^ 2 = (y - x) ^ 2 / 4 by ring]

/-- **Popoviciu variance bound for sequences on `Fin k`** (`\label{eqq2Boundsfuzzy01}` repaired):
for `1 ≤ k` and `a : Fin k → ℝ` with `a i ∈ [x, y]` for every `i`,
`(∑ i, (a i - avg)^2) / k ≤ (y - x)^2 / 4`. -/
theorem popoviciu_fin_variance_le {k : ℕ} (hk : 1 ≤ k) (a : Fin k → ℝ) {x y : ℝ}
    (ha : ∀ i : Fin k, a i ∈ Set.Icc x y) :
    (∑ i : Fin k, (a i - (∑ j : Fin k, a j) / (k : ℝ)) ^ 2) / (k : ℝ) ≤
      (y - x) ^ 2 / 4 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  simpa only [Finset.card_univ, Fintype.card_fin] using
    popoviciu_finset_variance_le (s := (Finset.univ : Finset (Fin k)))
      Finset.univ_nonempty a (fun i _ ↦ ha i)

/-- Sharp Popoviciu upper bound on the fuzzy sigma index (`Abdullah.tex:369`):
$\sigma^*(\Gamma) \le \frac{(\Delta(\Gamma) - \delta(\Gamma))^2}{4}$. -/
theorem fuzzySigmaIndex_le_quarter_range_sq {V : Type*} [Fintype V] [Nonempty V]
    (Γ : FuzzyGraph V) :
    fuzzySigmaIndex Γ ≤ (maxFuzzyDegree Γ - minFuzzyDegree Γ) ^ 2 / 4 := by
  have ha : ∀ v ∈ (Finset.univ : Finset V),
      Γ.fuzzyDegree v ∈ Set.Icc (minFuzzyDegree Γ) (maxFuzzyDegree Γ) :=
    fun v _ ↦ ⟨minFuzzyDegree_le_fuzzyDegree Γ v, fuzzyDegree_le_maxFuzzyDegree Γ v⟩
  simpa only [fuzzySigmaIndex_def, averageFuzzyDegree_eq_sum_div, Finset.card_univ] using
    popoviciu_finset_variance_le Finset.univ_nonempty Γ.fuzzyDegree ha

/-- Upper bound on the fuzzy sigma index:
$\sigma^*(\Gamma) \le 2|V| + \frac{(\Delta(\Gamma) - \delta(\Gamma))^2}{4}$. -/
theorem boundsFuzzy01 {V : Type*} [Fintype V] [Nonempty V] (Γ : FuzzyGraph V) :
    fuzzySigmaIndex Γ ≤
      2 * (Fintype.card V : ℝ) + (maxFuzzyDegree Γ - minFuzzyDegree Γ) ^ 2 / 4 := by
  have hn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  linarith [fuzzySigmaIndex_le_quarter_range_sq Γ]

end PopoviciuAndBounds

section SumOfSquaresAndConjecture

/-- Sum-of-squares upper bound:
$\sum_{v \in V} d_\Gamma(v)^2 \le 2\,\mathrm{ew}(\Gamma)^2$. -/
theorem sum_fuzzyDegree_sq_le_two_mul_fuzzySize_sq {V : Type*} [Fintype V]
    (Γ : FuzzyGraph V) :
    ∑ v : V, Γ.fuzzyDegree v ^ 2 ≤ 2 * Γ.fuzzySize ^ 2 := by
  calc
    ∑ v : V, Γ.fuzzyDegree v ^ 2
      = ∑ v : V, Γ.fuzzyDegree v * Γ.fuzzyDegree v := by simp_rw [sq]
    _ ≤ ∑ v : V, Γ.fuzzySize * Γ.fuzzyDegree v := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (Γ.fuzzyDegree_le_fuzzySize v) (Γ.fuzzyDegree_nonneg v)
    _ = Γ.fuzzySize * ∑ v : V, Γ.fuzzyDegree v := by rw [← Finset.mul_sum]
    _ = Γ.fuzzySize * (2 * Γ.fuzzySize) := by rw [Γ.sum_fuzzyDegree_eq_two_mul_fuzzySize]
    _ = 2 * Γ.fuzzySize ^ 2 := by ring

/-- Sharp single-edge upper bound on the fuzzy sigma index for `2 ≤ |V|`:
$\sigma^*(\Gamma) \le \frac{2\,\mathrm{ew}(\Gamma)^2}{|V|}\left(1 - \frac{2}{|V|}\right)$. -/
theorem fuzzySigmaIndex_le_singleEdge_bound {V : Type*} [Fintype V] (Γ : FuzzyGraph V)
    (hn : 2 ≤ Fintype.card V) :
    fuzzySigmaIndex Γ ≤
      2 * Γ.fuzzySize ^ 2 / (Fintype.card V : ℝ) * (1 - 2 / (Fintype.card V : ℝ)) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [fuzzySigmaIndex_eq_sq_sub_average_sq, averageFuzzyDegree_def]
  have hdiv :
      (∑ v : V, Γ.fuzzyDegree v ^ 2) / (Fintype.card V : ℝ) ≤
        2 * Γ.fuzzySize ^ 2 / (Fintype.card V : ℝ) :=
    div_le_div_of_nonneg_right (sum_fuzzyDegree_sq_le_two_mul_fuzzySize_sq Γ) hnpos.le
  have hid :
      2 * Γ.fuzzySize ^ 2 / (Fintype.card V : ℝ) -
          (2 * Γ.fuzzySize / (Fintype.card V : ℝ)) ^ 2 =
        2 * Γ.fuzzySize ^ 2 / (Fintype.card V : ℝ) * (1 - 2 / (Fintype.card V : ℝ)) := by
    field_simp [hn0]
  linarith

/-- Upper bound in terms of fuzzy size:
$\sigma^*(\Gamma) \le \frac{(|V| - 1)^2 (2\,\mathrm{ew}(\Gamma))^2}{|V|^3}$ for every finite fuzzy
graph `Γ`. -/
theorem conjectureFuzzy {V : Type*} [Fintype V] (Γ : FuzzyGraph V) :
    fuzzySigmaIndex Γ ≤
      ((Fintype.card V : ℝ) - 1) ^ 2 * (2 * Γ.fuzzySize) ^ 2 / (Fintype.card V : ℝ) ^ 3 := by
  by_cases hn2 : 2 ≤ Fintype.card V
  · have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbd := fuzzySigmaIndex_le_singleEdge_bound Γ hn2
    have hgap :
        ((Fintype.card V : ℝ) - 1) ^ 2 * (2 * Γ.fuzzySize) ^ 2 / (Fintype.card V : ℝ) ^ 3 -
            2 * Γ.fuzzySize ^ 2 / (Fintype.card V : ℝ) * (1 - 2 / (Fintype.card V : ℝ)) =
          (2 * ((Fintype.card V : ℝ) - 1) ^ 2 + 2) * Γ.fuzzySize ^ 2 /
            (Fintype.card V : ℝ) ^ 3 := by
      field_simp [hn0]
      ring
    have hgap_nn :
        0 ≤ (2 * ((Fintype.card V : ℝ) - 1) ^ 2 + 2) * Γ.fuzzySize ^ 2 /
          (Fintype.card V : ℝ) ^ 3 :=
      div_nonneg
        (mul_nonneg
          (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num))
          (sq_nonneg _))
        (pow_nonneg hnpos.le 3)
    linarith
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rw [fuzzySigmaIndex_eq_zero_of_subsingleton]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (pow_nonneg (Nat.cast_nonneg _) 3)

/-- Strict inequality in `\eqref{eqq1conjecturefuzzy}` holds for every fuzzy star `fuzzyStar n c α`
with `3 ≤ n` and `0 < α`, refuting the equality assertions at `Abdullah.tex:374, 393`. -/
theorem conjectureFuzzy_fuzzyStar_strict {n : ℕ} (hn : 3 ≤ n) (c : Fin n) (α : ℝ)
    (h0 : 0 ≤ α) (h1 : α ≤ 1) (hpos : 0 < α) :
    fuzzySigmaIndex (fuzzyStar n c α h0 h1) <
      ((n : ℝ) - 1) ^ 2 * (2 * (fuzzyStar n c α h0 h1).fuzzySize) ^ 2 / (n : ℝ) ^ 3 := by
  let Γ := fuzzyStar n c α h0 h1
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hn2 : 2 ≤ Fintype.card (Fin n) := by rw [hcard]; omega
  have hbd := fuzzySigmaIndex_le_singleEdge_bound Γ hn2
  rw [hcard] at hbd
  have hnw : Γ.fuzzySize = ((n - 1 : ℕ) : ℝ) * α := fuzzySize_fuzzyStar n c α h0 h1
  have hnw_pos : 0 < Γ.fuzzySize := by
    rw [hnw]
    exact mul_pos (Nat.cast_pos.mpr (by omega)) hpos
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgap :
      ((n : ℝ) - 1) ^ 2 * (2 * Γ.fuzzySize) ^ 2 / (n : ℝ) ^ 3 -
          2 * Γ.fuzzySize ^ 2 / (n : ℝ) * (1 - 2 / (n : ℝ)) =
        (2 * ((n : ℝ) - 1) ^ 2 + 2) * Γ.fuzzySize ^ 2 / (n : ℝ) ^ 3 := by
    field_simp [hn0]
    ring
  have hgap_pos :
      0 < (2 * ((n : ℝ) - 1) ^ 2 + 2) * Γ.fuzzySize ^ 2 / (n : ℝ) ^ 3 :=
    div_pos
      (mul_pos
        (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num))
        (sq_pos_of_pos hnw_pos))
      (pow_pos hnpos 3)
  linarith

end SumOfSquaresAndConjecture

section RefutedTheoremFuzzzy001

private def k5PendantAdj (u v : Fin 6) : Bool :=
  u != v && ((u.1 < 5 && v.1 < 5) || (u.1 == 0 && v.1 == 5) || (u.1 == 5 && v.1 == 0))

private lemma k5PendantAdj_symm (u v : Fin 6) : k5PendantAdj u v = k5PendantAdj v u := by
  fin_cases u <;> fin_cases v <;> rfl

private lemma k5PendantAdj_self (u : Fin 6) : k5PendantAdj u u = false := by
  fin_cases u <;> rfl

private def k5PendantFuzzy : FuzzyGraph (Fin 6) where
  vertexMem _ := 1
  edgeMem u v := if k5PendantAdj u v then 1 else 0
  vertexMem_nonneg _ := zero_le_one
  vertexMem_le_one _ := le_rfl
  edgeMem_nonneg u v := by split_ifs <;> norm_num
  edgeMem_symm u v := by rw [k5PendantAdj_symm]
  edgeMem_self u := by simp [k5PendantAdj_self]
  edgeMem_le_min u v := by
    simp only [min_self]
    split_ifs <;> norm_num

private lemma k5PendantFuzzy_fuzzyDegree (i : Fin 6) :
    k5PendantFuzzy.fuzzyDegree i = if i = 0 then 5 else if i = 5 then 1 else 4 := by
  rw [fuzzyDegree_def, Fin.sum_univ_six]
  fin_cases i <;> simp [k5PendantFuzzy, k5PendantAdj] <;> norm_num

private lemma k5PendantFuzzy_antitone : Antitone k5PendantFuzzy.fuzzyDegree := by
  intro i j hij
  rw [k5PendantFuzzy_fuzzyDegree, k5PendantFuzzy_fuzzyDegree]
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num

private lemma k5PendantFuzzy_connected : k5PendantFuzzy.support.Connected := by
  have huniv : k5PendantFuzzy.support.IsUniversal 0 := by
    intro v hv
    rw [support_adj_iff]
    change (0 : ℝ) < if k5PendantAdj 0 v then 1 else 0
    fin_cases v
    · exact absurd rfl hv.symm
    all_goals norm_num [k5PendantAdj]
  exact SimpleGraph.Connected.of_isUniversal huniv

private lemma k5PendantFuzzy_maxFuzzyDegree : maxFuzzyDegree k5PendantFuzzy = 5 := by
  refine le_antisymm (Finset.sup'_le _ _ fun v _ ↦ ?_) ?_
  · rw [k5PendantFuzzy_fuzzyDegree]
    split_ifs <;> norm_num
  · have hle := fuzzyDegree_le_maxFuzzyDegree k5PendantFuzzy 0
    simpa [k5PendantFuzzy_fuzzyDegree] using hle

private lemma k5PendantFuzzy_averageFuzzyDegree : k5PendantFuzzy.averageFuzzyDegree = 11 / 3 := by
  rw [averageFuzzyDegree_eq_sum_div, Fintype.card_fin, Fin.sum_univ_six]
  simp only [k5PendantFuzzy_fuzzyDegree]
  norm_num

private lemma k5PendantFuzzy_fuzzySigmaIndex : fuzzySigmaIndex k5PendantFuzzy = 14 / 9 := by
  rw [fuzzySigmaIndex_def, Fintype.card_fin, k5PendantFuzzy_averageFuzzyDegree,
    Fin.sum_univ_six]
  simp only [k5PendantFuzzy_fuzzyDegree]
  norm_num

private lemma fuzzyDegree_zero_eq_maxFuzzyDegree_of_antitone {V : Type*} [Fintype V] [Nonempty V]
    (Γ : FuzzyGraph V) (e : Fin (Fintype.card V) ≃ V)
    (he : Antitone (fun i ↦ Γ.fuzzyDegree (e i))) :
    Γ.fuzzyDegree (e ⟨0, Fintype.card_pos⟩) = maxFuzzyDegree Γ := by
  refine le_antisymm (fuzzyDegree_le_maxFuzzyDegree Γ _) ?_
  refine Finset.sup'_le _ _ fun v _ ↦ ?_
  have hle : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)) ≤ e.symm v := Nat.zero_le _
  simpa using he hle

/-- Non-vacuity of the standing and local hypotheses of `\label{theoremfuzzzy001}` on a
genuine connected fuzzy graph with unit vertex memberships and non-increasing degree ordering. -/
theorem standingHypotheses_nonempty :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (Γ : FuzzyGraph V),
      2 ≤ Fintype.card V ∧
      Γ.support.Connected ∧
      (∀ v : V, Γ.vertexMem v = 1) ∧
      (∃ e : Fin (Fintype.card V) ≃ V, Antitone (fun i ↦ Γ.fuzzyDegree (e i))) := by
  refine ⟨Fin 6, inferInstance, inferInstance, k5PendantFuzzy, by decide,
    k5PendantFuzzy_connected, fun _ ↦ rfl,
    ⟨Equiv.refl (Fin 6), k5PendantFuzzy_antitone⟩⟩

/-- Disproof of `\label{theoremfuzzzy001}` (`\eqref{eqq1theoremfuzzzy001}`, `Abdullah.tex:434-439`)
under all standing and local hypotheses: $K_5$ with one pendant vertex on `Fin 6` is crisp,
connected, has unit vertex memberships and non-increasing degrees $(5, 4, 4, 4, 4, 1)$, average
degree $\lambda = 11/3$, and $\sigma^*(\Gamma) = 14/9 > 10/9 = \frac{(n-1)(\Delta-\lambda)}{n}$.
-/
theorem theoremfuzzzy001_disproof :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (Γ : FuzzyGraph V),
      2 ≤ Fintype.card V ∧
      Γ.support.Connected ∧
      (∀ v : V, Γ.vertexMem v = 1) ∧
      (∀ u v : V, Γ.edgeMem u v = 0 ∨ Γ.edgeMem u v = 1) ∧
      (∃ e : Fin (Fintype.card V) ≃ V, Antitone (fun i ↦ Γ.fuzzyDegree (e i))) ∧
      fuzzySigmaIndex Γ >
        ((Fintype.card V - 1 : ℝ) * (maxFuzzyDegree Γ - Γ.averageFuzzyDegree)) /
          (Fintype.card V : ℝ) := by
  refine ⟨Fin 6, inferInstance, inferInstance, k5PendantFuzzy, by decide,
    k5PendantFuzzy_connected, fun _ ↦ rfl, ?_, ⟨Equiv.refl (Fin 6), k5PendantFuzzy_antitone⟩,
    ?_⟩
  · intro u v
    dsimp [k5PendantFuzzy]
    split_ifs <;> simp
  · rw [k5PendantFuzzy_fuzzySigmaIndex, k5PendantFuzzy_maxFuzzyDegree,
      k5PendantFuzzy_averageFuzzyDegree, Fintype.card_fin]
    norm_num

/-- Explicit universal negation of `\label{theoremfuzzzy001}` (`\eqref{eqq1theoremfuzzzy001}`)
under all standing and local hypotheses, using the ordered top degree `d_1`. -/
theorem theoremfuzzzy001_not_forall :
    ¬ ∀ (V : Type) [Fintype V] [Nonempty V] (Γ : FuzzyGraph V) (e : Fin (Fintype.card V) ≃ V),
      2 ≤ Fintype.card V →
      Γ.support.Connected →
      (∀ v : V, Γ.vertexMem v = 1) →
      Antitone (fun i ↦ Γ.fuzzyDegree (e i)) →
      fuzzySigmaIndex Γ ≤
        ((Fintype.card V : ℝ) - 1) *
          (Γ.fuzzyDegree (e ⟨0, Fintype.card_pos⟩) - Γ.averageFuzzyDegree) /
          (Fintype.card V : ℝ) := by
  intro hall
  obtain ⟨V, hfin, hne, Γ, hcard, hconn, hν, _, ⟨e, he⟩, hgt⟩ :=
    theoremfuzzzy001_disproof
  have hle := hall V Γ e hcard hconn hν he
  rw [fuzzyDegree_zero_eq_maxFuzzyDegree_of_antitone Γ e he] at hle
  linarith

private noncomputable def star4Weights : Fin 4 → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 1 / 20
  | 3 => 1 / 20

private lemma star4Weights_nonneg (i : Fin 4) : 0 ≤ star4Weights i := by
  fin_cases i <;> norm_num [star4Weights]

private lemma star4Weights_le_one (i : Fin 4) : star4Weights i ≤ 1 := by
  fin_cases i <;> norm_num [star4Weights]

private lemma star4Fuzzy_connected :
    (generalFuzzyStar 4 0 star4Weights star4Weights_nonneg star4Weights_le_one).support.Connected :=
  support_generalFuzzyStar_connected 4 0 star4Weights star4Weights_nonneg star4Weights_le_one
    fun i hi ↦ by
      fin_cases i
      · exact absurd rfl hi
      all_goals norm_num [star4Weights]

private lemma star4Fuzzy_degree (i : Fin 4) :
    (generalFuzzyStar 4 0 star4Weights star4Weights_nonneg star4Weights_le_one).fuzzyDegree i =
      if i = 0 then 11 / 10 else if i = 1 then 1 else 1 / 20 := by
  have hz :
      (generalFuzzyStar 4 0 star4Weights star4Weights_nonneg star4Weights_le_one).fuzzyDegree 0 =
        11 / 10 := by
    rw [fuzzyDegree_generalFuzzyStar_center,
      Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 4)), Fin.sum_univ_four]
    norm_num [star4Weights]
  fin_cases i
  · dsimp; exact hz
  all_goals
    dsimp
    rw [fuzzyDegree_generalFuzzyStar_leaf _ _ _ _ _ (by decide)]
    norm_num [star4Weights]

private lemma star4Fuzzy_average :
    (generalFuzzyStar 4 0 star4Weights star4Weights_nonneg
      star4Weights_le_one).averageFuzzyDegree = 11 / 20 := by
  rw [averageFuzzyDegree_def, fuzzySize_generalFuzzyStar, Fintype.card_fin]
  have hs : ∑ i ∈ Finset.univ.erase (0 : Fin 4), star4Weights i = 11 / 10 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 4)), Fin.sum_univ_four]
    norm_num [star4Weights]
  rw [hs]
  norm_num

private lemma star4Fuzzy_sigma :
    fuzzySigmaIndex (generalFuzzyStar 4 0 star4Weights star4Weights_nonneg star4Weights_le_one) =
      201 / 800 := by
  rw [fuzzySigmaIndex_def, Fintype.card_fin, star4Fuzzy_average, Fin.sum_univ_four]
  simp only [star4Fuzzy_degree]
  norm_num

/-- Disproof of intermediate `\eqref{eqq2theoremfuzzzy001}` (`Abdullah.tex:443`) on the connected
4-vertex fuzzy star `generalFuzzyStar 4 0 ![0, 1, 1/20, 1/20]` (`0.25125 > 0.226875`). -/
theorem eqq2theoremfuzzzy001_disproof :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (Γ : FuzzyGraph V),
      2 ≤ Fintype.card V ∧
      Γ.support.Connected ∧
      (∀ v : V, Γ.vertexMem v = 1) ∧
      (∃ e : Fin (Fintype.card V) ≃ V, Antitone (fun i ↦ Γ.fuzzyDegree (e i))) ∧
      fuzzySigmaIndex Γ >
        Γ.averageFuzzyDegree ^ 2 * (1 - 1 / (Fintype.card V : ℝ)) := by
  let Γ := generalFuzzyStar 4 0 star4Weights star4Weights_nonneg star4Weights_le_one
  have hant : Antitone Γ.fuzzyDegree := by
    intro i j hij
    have hval : i.1 ≤ j.1 := hij
    rw [star4Fuzzy_degree, star4Fuzzy_degree]
    fin_cases i <;> fin_cases j <;> simp_all <;> try omega
    all_goals norm_num
  refine ⟨Fin 4, inferInstance, inferInstance, Γ, by decide, star4Fuzzy_connected,
    fun _ ↦ rfl, ⟨Equiv.refl (Fin 4), hant⟩, ?_⟩
  rw [star4Fuzzy_sigma, star4Fuzzy_average, Fintype.card_fin]
  norm_num

/-- **Bhatia–Davis upper bound** on the fuzzy sigma index:
$\sigma^*(\Gamma) \le (\Delta(\Gamma) - \lambda(\Gamma))(\lambda(\Gamma) - \delta(\Gamma))$. -/
theorem fuzzySigmaIndex_le_bhatia_davis {V : Type*} [Fintype V] [Nonempty V]
    (Γ : FuzzyGraph V) :
    fuzzySigmaIndex Γ ≤
      (maxFuzzyDegree Γ - Γ.averageFuzzyDegree) * (Γ.averageFuzzyDegree - minFuzzyDegree Γ) := by
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let p : V → ℝ := fun _ ↦ 1 / (Fintype.card V : ℝ)
  have hp_nn : ∀ v ∈ (Finset.univ : Finset V), 0 ≤ p v :=
    fun _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hp_sum : ∑ v ∈ (Finset.univ : Finset V), p v = 1 := by
    simp only [p, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self hn0]
  have ha : ∀ v ∈ (Finset.univ : Finset V),
      Γ.fuzzyDegree v ∈ Set.Icc (minFuzzyDegree Γ) (maxFuzzyDegree Γ) :=
    fun v _ ↦ ⟨minFuzzyDegree_le_fuzzyDegree Γ v, fuzzyDegree_le_maxFuzzyDegree Γ v⟩
  have hbd := ProbabilityTheory.finset_variance_le_sub_mul_sub hp_nn hp_sum ha
  have havg : ∑ v ∈ (Finset.univ : Finset V), p v * Γ.fuzzyDegree v = Γ.averageFuzzyDegree := by
    simp only [p, one_div]
    rw [← Finset.mul_sum, inv_mul_eq_div, averageFuzzyDegree_eq_sum_div]
  have hvar :
      ∑ v ∈ (Finset.univ : Finset V), p v * (Γ.fuzzyDegree v - Γ.averageFuzzyDegree) ^ 2 =
        fuzzySigmaIndex Γ := by
    simp only [p, one_div]
    rw [← Finset.mul_sum, inv_mul_eq_div, fuzzySigmaIndex_def]
  rw [havg, hvar] at hbd
  exact hbd

/-- True intermediate inequality (`\eqref{eqq3theoremfuzzzy001}`, `Abdullah.tex:453`):
$\sigma^*(\Gamma) \le \lambda(\Gamma)(\Delta(\Gamma) - \lambda(\Gamma))$. -/
theorem fuzzySigmaIndex_le_average_mul_max_sub_average {V : Type*} [Fintype V] [Nonempty V]
    (Γ : FuzzyGraph V) :
    fuzzySigmaIndex Γ ≤ Γ.averageFuzzyDegree * (maxFuzzyDegree Γ - Γ.averageFuzzyDegree) := by
  have hbd := fuzzySigmaIndex_le_bhatia_davis Γ
  have h1 : 0 ≤ maxFuzzyDegree Γ - Γ.averageFuzzyDegree :=
    sub_nonneg.mpr (averageFuzzyDegree_le_maxFuzzyDegree Γ)
  have h2 : Γ.averageFuzzyDegree - minFuzzyDegree Γ ≤ Γ.averageFuzzyDegree :=
    sub_le_self _ (minFuzzyDegree_nonneg Γ)
  have hmul :
      (maxFuzzyDegree Γ - Γ.averageFuzzyDegree) * (Γ.averageFuzzyDegree - minFuzzyDegree Γ) ≤
        Γ.averageFuzzyDegree * (maxFuzzyDegree Γ - Γ.averageFuzzyDegree) := by
    rw [mul_comm Γ.averageFuzzyDegree]
    exact mul_le_mul_of_nonneg_left h2 h1
  exact hbd.trans hmul

/-- Repaired regime for `\eqref{eqq1theoremfuzzzy001}`: when
$\lambda(\Gamma) \le \frac{|V| - 1}{|V|}$, one has
$\sigma^*(\Gamma) \le \frac{(|V| - 1)(\Delta(\Gamma) - \lambda(\Gamma))}{|V|}$. -/
theorem theoremfuzzzy001_of_average_le {V : Type*} [Fintype V] [Nonempty V] (Γ : FuzzyGraph V)
    (havg : Γ.averageFuzzyDegree ≤ ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ)) :
    fuzzySigmaIndex Γ ≤
      ((Fintype.card V : ℝ) - 1) * (maxFuzzyDegree Γ - Γ.averageFuzzyDegree) /
        (Fintype.card V : ℝ) := by
  have h1 : 0 ≤ maxFuzzyDegree Γ - Γ.averageFuzzyDegree :=
    sub_nonneg.mpr (averageFuzzyDegree_le_maxFuzzyDegree Γ)
  have hmul := mul_le_mul_of_nonneg_right havg h1
  rw [div_mul_eq_mul_div] at hmul
  exact (fuzzySigmaIndex_le_average_mul_max_sub_average Γ).trans hmul

end RefutedTheoremFuzzzy001

section LowerBounds

/-- Lower bound on the fuzzy sigma index:
$\frac{(\Delta(\Gamma) - \delta(\Gamma))^2}{|V|^2} \le \sigma^*(\Gamma)$. -/
theorem lowerBoundsFuzzy01 {V : Type*} [Fintype V] [Nonempty V] (Γ : FuzzyGraph V) :
    (maxFuzzyDegree Γ - minFuzzyDegree Γ) ^ 2 / (Fintype.card V : ℝ) ^ 2 ≤
      fuzzySigmaIndex Γ := by
  classical
  obtain ⟨u, hu⟩ := exists_fuzzyDegree_eq_maxFuzzyDegree Γ
  obtain ⟨v, hv⟩ := exists_fuzzyDegree_eq_minFuzzyDegree Γ
  by_cases huv : u = v
  · have hdeg : maxFuzzyDegree Γ = minFuzzyDegree Γ := by
      rw [← hu, ← hv, huv]
    rw [hdeg, sub_self, sq, mul_zero, zero_div]
    exact fuzzySigmaIndex_nonneg Γ
  · have hneq : (u, v) ≠ (v, u) := fun h ↦ huv (congrArg Prod.fst h)
    have hsub : ({(u, v), (v, u)} : Finset (V × V)) ⊆ Finset.univ := Finset.subset_univ _
    have hle :
        2 * (maxFuzzyDegree Γ - minFuzzyDegree Γ) ^ 2 ≤
          ∑ x : V, ∑ y : V, (Γ.fuzzyDegree x - Γ.fuzzyDegree y) ^ 2 := by
      rw [← Fintype.sum_prod_type']
      calc
        2 * (maxFuzzyDegree Γ - minFuzzyDegree Γ) ^ 2
          = (Γ.fuzzyDegree u - Γ.fuzzyDegree v) ^ 2 +
              (Γ.fuzzyDegree v - Γ.fuzzyDegree u) ^ 2 := by
            rw [hu, hv]
            ring
        _ = ∑ p ∈ ({(u, v), (v, u)} : Finset (V × V)),
              (Γ.fuzzyDegree p.1 - Γ.fuzzyDegree p.2) ^ 2 := by
            rw [Finset.sum_pair hneq]
        _ ≤ ∑ p : V × V, (Γ.fuzzyDegree p.1 - Γ.fuzzyDegree p.2) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    have hdiv :=
      div_le_div_of_nonneg_right hle
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg (Fintype.card V : ℝ)))
    have hsimp :
        2 * (maxFuzzyDegree Γ - minFuzzyDegree Γ) ^ 2 / (2 * (Fintype.card V : ℝ) ^ 2) =
          (maxFuzzyDegree Γ - minFuzzyDegree Γ) ^ 2 / (Fintype.card V : ℝ) ^ 2 :=
      mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)
    rw [fuzzySigmaIndex_eq_double_sum]
    linarith

end LowerBounds

end Papers.arxiv_2604_13113
