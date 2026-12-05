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

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fuzzy Complement Sigma Index Identities, Cauchy-Schwarz Bounds, and Refutation

Formalization (under standard Lean axioms) of Section 2.4 (`Abdullah.tex:489-535`) of Duaa
Abdullah, *"Degree Variance and the Fuzzy Sigma Index in Fuzzy Graphs"* (`arXiv:2604.13113v1`),
analyzing the fuzzy sigma index $\sigma^*(\overline{\Gamma})$ of the fuzzy complement
`SimpleGraph.FuzzyGraph.complement`:

1. **Complement identities**:
   - `complementMaxDegree` ($d_{\max}(v) = \sum_{u \neq v} \min(\nu(v), \nu(u))$) and
     `averageComplementMaxDegree` ($\lambda_{\max}$), with `averageFuzzyDegree_complement` and
     the general deviation identity `fuzzySigmaIndex_complement_general`
     (`\eqref{eqq2fuzzyComplement01}`).
   - Under unit vertex memberships $\nu \equiv 1$:
     `averageFuzzyDegree_complement_of_vertexMem_eq_one`,
     `fuzzySigmaIndex_complement_of_vertexMem_eq_one`, sum and product identities
     (`fuzzySigmaIndex_add_complement_of_vertexMem_eq_one`,
     `fuzzySigmaIndex_mul_complement_of_vertexMem_eq_one`), and `fuzzyComplement01`.
2. **Cauchy-Schwarz bounds**:
   - `fuzzyCorollary02_lower`, `fuzzyCorollary02_upper`, and `fuzzyCorollary02` for general
     finite fuzzy graphs.
3. **Refutation and repair of `\label{fuzzycorollary01}`**:
   - `fuzzyCorollary01_upper_of_vertexMem_eq_one`: sharp bound
     $\sigma^*(\Gamma) + \sigma^*(\overline{\Gamma}) \le \frac{4(n-2)\mathrm{ew}(\Gamma)^2}{n^2}$
     under $\nu \equiv 1$ and $2 \le |V|$.
   - `fuzzyCorollary01_strict_of_vertexMem_eq_one_of_pos`: strict inequality
     $\sigma^*(\Gamma) + \sigma^*(\overline{\Gamma}) < \frac{8\,\mathrm{ew}(\Gamma)^2(n-1)}{n^2}$
     for every unit-vertex-membership fuzzy graph with $2 \le |V|$ and $0 < \mathrm{ew}(\Gamma)$,
     showing equality never holds in that regime.
   - `fuzzyCorollary01_ineq_disproof_without_unit_vertexMem`: connected three-vertex
     counterexample with non-unit vertex memberships violating the inequality in
     `\eqref{eqq1fuzzycorollary01}`.
   - `fuzzyCorollary01_standingHypotheses_nonempty`, `fuzzyCorollary01_disproof`, and
     `fuzzyCorollary01_not_iff`: refutation of the equality characterization on
     `fuzzyStar 2 0 (1 / 2)` under all standing and local hypotheses.

## Main declarations

- `Papers.arxiv_2604_13113.complementMaxDegree`,
  `Papers.arxiv_2604_13113.averageComplementMaxDegree`,
  `Papers.arxiv_2604_13113.averageFuzzyDegree_complement`,
  `Papers.arxiv_2604_13113.averageFuzzyDegree_complement_of_vertexMem_eq_one`,
  `Papers.arxiv_2604_13113.fuzzySigmaIndex_complement_general`,
  `Papers.arxiv_2604_13113.fuzzySigmaIndex_complement_of_vertexMem_eq_one`,
  `Papers.arxiv_2604_13113.fuzzySigmaIndex_add_complement_of_vertexMem_eq_one`,
  `Papers.arxiv_2604_13113.fuzzySigmaIndex_mul_complement_of_vertexMem_eq_one`,
  `Papers.arxiv_2604_13113.fuzzyComplement01`.
- `Papers.arxiv_2604_13113.fuzzyCorollary02_lower`,
  `Papers.arxiv_2604_13113.fuzzyCorollary02_upper`,
  `Papers.arxiv_2604_13113.fuzzyCorollary02`.
- `Papers.arxiv_2604_13113.fuzzyCorollary01_upper_of_vertexMem_eq_one`,
  `Papers.arxiv_2604_13113.fuzzyCorollary01_strict_of_vertexMem_eq_one_of_pos`,
  `Papers.arxiv_2604_13113.fuzzyCorollary01_ineq_disproof_without_unit_vertexMem`,
  `Papers.arxiv_2604_13113.fuzzyCorollary01_standingHypotheses_nonempty`,
  `Papers.arxiv_2604_13113.fuzzyCorollary01_disproof`,
  `Papers.arxiv_2604_13113.fuzzyCorollary01_not_iff`.

## Source correspondence

Corresponds to `Abdullah.tex` (`arXiv:2604.13113v1`),
lines 489-535:
- `Abdullah.tex:494-511`: `complementMaxDegree`, `averageComplementMaxDegree`,
  `averageFuzzyDegree_complement_of_vertexMem_eq_one`, `fuzzySigmaIndex_complement_general`,
  `fuzzySigmaIndex_complement_of_vertexMem_eq_one`, `fuzzyComplement01`.
- `Abdullah.tex:514-520`:
  `fuzzyCorollary01_upper_of_vertexMem_eq_one`,
  `fuzzyCorollary01_strict_of_vertexMem_eq_one_of_pos`,
  `fuzzyCorollary01_ineq_disproof_without_unit_vertexMem`, `fuzzyCorollary01_disproof`,
  `fuzzyCorollary01_not_iff`.
- `Abdullah.tex:522-534`: `fuzzyCorollary02_lower`, `fuzzyCorollary02_upper`,
  `fuzzyCorollary02`.

## Formalization notes

- `Abdullah.tex:501-502` writes $\sigma \equiv 1$ for $\nu \equiv 1$ and typesets
  $d_{\overline{\Gamma}}(v)\,.\,d_{\max}(v) - d_\Gamma(v)$ instead of
  $d_{\overline{\Gamma}}(v) = d_{\max}(v) - d_\Gamma(v)$.
- `\label{fuzzycorollary01}` (`\eqref{eqq1fuzzycorollary01}`, `Abdullah.tex:514-520`) is false:
  without the unit vertex-membership assumption $\nu \equiv 1$ from Theorem
  `\ref{fuzzyComplement01}`, the inequality itself fails
  (`fuzzyCorollary01_ineq_disproof_without_unit_vertexMem`);
  even with $\nu \equiv 1$, $n \ge 2$, and $\mathrm{ew}(\Gamma) > 0$, strict inequality always holds
  (`fuzzyCorollary01_strict_of_vertexMem_eq_one_of_pos`), and `fuzzyStar 2 0 (1 / 2)` satisfies
  $\Gamma = \mathcal{S}_2$ and $\overline{\Gamma} = \mathcal{S}_2$ with connected supports and
  $\nu \equiv 1$ while $\sigma^*(\Gamma) + \sigma^*(\overline{\Gamma}) = 0 \neq 1/2$
  (`fuzzyCorollary01_disproof`, `fuzzyCorollary01_not_iff`).
-/

public section

namespace Papers.arxiv_2604_13113

open SimpleGraph SimpleGraph.FuzzyGraph
open scoped Finset

section ComplementIdentities

/-- The **complement maximum degree** $d_{\max}(v) = \sum_{u \neq v} \min(\nu(v), \nu(u))$
of a vertex `v` in a finite fuzzy graph (`Abdullah.tex:501`). -/
@[expose] noncomputable def complementMaxDegree {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : FuzzyGraph V) (v : V) : ℝ :=
  ∑ u ∈ Finset.univ.erase v, min (Γ.vertexMem v) (Γ.vertexMem u)

/-- Definitional unfolding of `complementMaxDegree`. -/
theorem complementMaxDegree_def {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : FuzzyGraph V) (v : V) :
    complementMaxDegree Γ v =
      ∑ u ∈ Finset.univ.erase v, min (Γ.vertexMem v) (Γ.vertexMem u) := rfl

/-- Nonnegativity of `complementMaxDegree`. -/
theorem complementMaxDegree_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : FuzzyGraph V) (v : V) : 0 ≤ complementMaxDegree Γ v := by
  rw [complementMaxDegree_def]
  exact Finset.sum_nonneg fun u _ ↦ le_min (Γ.vertexMem_nonneg v) (Γ.vertexMem_nonneg u)

/-- When all vertex memberships equal `1`, `complementMaxDegree Γ v` equals `|V| - 1`. -/
theorem complementMaxDegree_eq_pred_card_of_vertexMem_eq_one {V : Type*} [Fintype V]
    [DecidableEq V] (Γ : FuzzyGraph V) (hν : ∀ v : V, Γ.vertexMem v = 1) (v : V) :
    complementMaxDegree Γ v = ((Fintype.card V - 1 : ℕ) : ℝ) := by
  rw [complementMaxDegree_def]
  simp [hν]

/-- Complement vertex degree identity $d_{\overline{\Gamma}}(v) = d_{\max}(v) - d_\Gamma(v)$
(`Abdullah.tex:502`). -/
theorem fuzzyDegree_complement_eq_complementMaxDegree_sub {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : FuzzyGraph V) (v : V) :
    Γ.complement.fuzzyDegree v = complementMaxDegree Γ v - Γ.fuzzyDegree v := by
  rw [complementMaxDegree_def]
  exact Γ.fuzzyDegree_complement v

/-- The **average complement maximum degree**
$\lambda_{\max}(\Gamma) = \frac{1}{|V|} \sum_{v \in V} d_{\max}(v)$ (`Abdullah.tex:502`),
defaulting to `0` on an empty vertex type. -/
@[expose] noncomputable def averageComplementMaxDegree {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : FuzzyGraph V) : ℝ :=
  (∑ v : V, complementMaxDegree Γ v) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `averageComplementMaxDegree`. -/
theorem averageComplementMaxDegree_def {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : FuzzyGraph V) :
    averageComplementMaxDegree Γ =
      (∑ v : V, complementMaxDegree Γ v) / (Fintype.card V : ℝ) := rfl

/-- When all vertex memberships equal `1`, `averageComplementMaxDegree Γ` equals `|V| - 1`. -/
theorem averageComplementMaxDegree_eq_pred_card_of_vertexMem_eq_one {V : Type*} [Fintype V]
    [DecidableEq V] (Γ : FuzzyGraph V) (hν : ∀ v : V, Γ.vertexMem v = 1) :
    averageComplementMaxDegree Γ = ((Fintype.card V - 1 : ℕ) : ℝ) := by
  by_cases hV : Nonempty V
  · have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [averageComplementMaxDegree_def]
    simp_rw [complementMaxDegree_eq_pred_card_of_vertexMem_eq_one Γ hν]
    simp [mul_div_cancel_left₀ _ hn]
  · rw [not_nonempty_iff] at hV
    simp [averageComplementMaxDegree_def]

/-- Average fuzzy degree of `Γ.complement` in terms of `averageComplementMaxDegree`. -/
theorem averageFuzzyDegree_complement {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : FuzzyGraph V) :
    Γ.complement.averageFuzzyDegree = averageComplementMaxDegree Γ - Γ.averageFuzzyDegree := by
  rw [averageFuzzyDegree_eq_sum_div, averageComplementMaxDegree_def,
    averageFuzzyDegree_eq_sum_div]
  simp_rw [fuzzyDegree_complement_eq_complementMaxDegree_sub]
  rw [Finset.sum_sub_distrib, sub_div]

/-- Average fuzzy degree of `Γ.complement` when every vertex membership equals `1`
(`Abdullah.tex:501`): $\lambda_{\overline{\Gamma}} = (n - 1) - \lambda_\Gamma$. -/
theorem averageFuzzyDegree_complement_of_vertexMem_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : FuzzyGraph V) (hν : ∀ v : V, Γ.vertexMem v = 1) :
    Γ.complement.averageFuzzyDegree =
      ((Fintype.card V - 1 : ℕ) : ℝ) - Γ.averageFuzzyDegree := by
  rw [averageFuzzyDegree_complement,
    averageComplementMaxDegree_eq_pred_card_of_vertexMem_eq_one Γ hν]

/-- General deviation identity for the fuzzy sigma index of a fuzzy complement
(`\eqref{eqq2fuzzyComplement01}`, `Abdullah.tex:503-509`):
with $e(v) = d_{\max}(v) - \lambda_{\max}$ and $\delta(v) = d_\Gamma(v) - \lambda_\Gamma$,
$$\sigma^*(\overline{\Gamma}) = \frac{1}{|V|} \sum_{v \in V} e(v)^2 -
\frac{2}{|V|} \sum_{v \in V} e(v)\delta(v) + \sigma^*(\Gamma).$$ -/
theorem fuzzySigmaIndex_complement_general {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : FuzzyGraph V) :
    fuzzySigmaIndex Γ.complement =
      (∑ v : V, (complementMaxDegree Γ v - averageComplementMaxDegree Γ) ^ 2) /
          (Fintype.card V : ℝ) -
        2 * (∑ v : V,
            (complementMaxDegree Γ v - averageComplementMaxDegree Γ) *
              (Γ.fuzzyDegree v - Γ.averageFuzzyDegree)) /
          (Fintype.card V : ℝ) +
        fuzzySigmaIndex Γ := by
  by_cases hV : Nonempty V
  · let e : V → ℝ := fun v ↦ complementMaxDegree Γ v - averageComplementMaxDegree Γ
    let δ : V → ℝ := fun v ↦ Γ.fuzzyDegree v - Γ.averageFuzzyDegree
    have hdev : ∀ v : V,
        (Γ.complement.fuzzyDegree v - Γ.complement.averageFuzzyDegree) ^ 2 =
          e v ^ 2 - 2 * (e v * δ v) + δ v ^ 2 := fun v ↦ by
      rw [fuzzyDegree_complement_eq_complementMaxDegree_sub, averageFuzzyDegree_complement]
      dsimp only [e, δ]
      ring
    rw [fuzzySigmaIndex_def]
    simp_rw [hdev, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [add_div, sub_div, ← fuzzySigmaIndex_def]
  · rw [not_nonempty_iff] at hV
    simp [fuzzySigmaIndex_def]

/-- Equality of fuzzy sigma indices for a fuzzy graph and its complement when all vertex
memberships equal `1` (`\label{fuzzyComplement01}`, `Abdullah.tex:495`):
$\sigma^*(\overline{\Gamma}) = \sigma^*(\Gamma)$. -/
theorem fuzzySigmaIndex_complement_of_vertexMem_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : FuzzyGraph V) (hν : ∀ v : V, Γ.vertexMem v = 1) :
    fuzzySigmaIndex Γ.complement = fuzzySigmaIndex Γ := by
  have he : ∀ v : V, complementMaxDegree Γ v - averageComplementMaxDegree Γ = 0 := fun v ↦ by
    rw [complementMaxDegree_eq_pred_card_of_vertexMem_eq_one Γ hν,
      averageComplementMaxDegree_eq_pred_card_of_vertexMem_eq_one Γ hν, sub_self]
  rw [fuzzySigmaIndex_complement_general]
  simp [he]

/-- Complement sum identity when all vertex memberships equal `1`
(`\eqref{eqq1fuzzyComplement01}`, `Abdullah.tex:497`):
$\sigma^*(\Gamma) + \sigma^*(\overline{\Gamma}) = 2\,\sigma^*(\Gamma)$. -/
theorem fuzzySigmaIndex_add_complement_of_vertexMem_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : FuzzyGraph V) (hν : ∀ v : V, Γ.vertexMem v = 1) :
    fuzzySigmaIndex Γ + fuzzySigmaIndex Γ.complement = 2 * fuzzySigmaIndex Γ := by
  rw [fuzzySigmaIndex_complement_of_vertexMem_eq_one Γ hν]
  ring

/-- Complement product identity when all vertex memberships equal `1`
(`\eqref{eqq1fuzzyComplement01}`, `Abdullah.tex:497`):
$\sigma^*(\Gamma) \cdot \sigma^*(\overline{\Gamma}) = \sigma^*(\Gamma)^2$. -/
theorem fuzzySigmaIndex_mul_complement_of_vertexMem_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : FuzzyGraph V) (hν : ∀ v : V, Γ.vertexMem v = 1) :
    fuzzySigmaIndex Γ * fuzzySigmaIndex Γ.complement = fuzzySigmaIndex Γ ^ 2 := by
  rw [fuzzySigmaIndex_complement_of_vertexMem_eq_one Γ hν]
  ring

/-- Theorem `\label{fuzzyComplement01}` (`\eqref{eqq1fuzzyComplement01}`, `Abdullah.tex:494-499`):
if $\nu(v) = 1$ for every $v \in V$, then $\sigma^*(\overline{\Gamma}) = \sigma^*(\Gamma)$,
$\sigma^*(\Gamma) + \sigma^*(\overline{\Gamma}) = 2\,\sigma^*(\Gamma)$, and
$\sigma^*(\Gamma)\,\sigma^*(\overline{\Gamma}) = \sigma^*(\Gamma)^2$. -/
theorem fuzzyComplement01 {V : Type*} [Fintype V] [DecidableEq V] (Γ : FuzzyGraph V)
    (hν : ∀ v : V, Γ.vertexMem v = 1) :
    fuzzySigmaIndex Γ.complement = fuzzySigmaIndex Γ ∧
      fuzzySigmaIndex Γ + fuzzySigmaIndex Γ.complement = 2 * fuzzySigmaIndex Γ ∧
      fuzzySigmaIndex Γ * fuzzySigmaIndex Γ.complement = fuzzySigmaIndex Γ ^ 2 :=
  ⟨fuzzySigmaIndex_complement_of_vertexMem_eq_one Γ hν,
    fuzzySigmaIndex_add_complement_of_vertexMem_eq_one Γ hν,
    fuzzySigmaIndex_mul_complement_of_vertexMem_eq_one Γ hν⟩

end ComplementIdentities

section ComplementCauchySchwarz

private lemma abs_sum_complementMaxDegree_dev_mul_fuzzyDegree_dev_div_le {V : Type*} [Fintype V]
    [DecidableEq V] (Γ : FuzzyGraph V) :
    |(∑ v : V,
        (complementMaxDegree Γ v - averageComplementMaxDegree Γ) *
          (Γ.fuzzyDegree v - Γ.averageFuzzyDegree)) /
        (Fintype.card V : ℝ)| ≤
      Real.sqrt
        (fuzzySigmaIndex Γ *
          ((∑ v : V, (complementMaxDegree Γ v - averageComplementMaxDegree Γ) ^ 2) /
            (Fintype.card V : ℝ))) := by
  by_cases hV : Nonempty V
  · let e : V → ℝ := fun v ↦ complementMaxDegree Γ v - averageComplementMaxDegree Γ
    let δ : V → ℝ := fun v ↦ Γ.fuzzyDegree v - Γ.averageFuzzyDegree
    have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hcs : (∑ v : V, e v * δ v) ^ 2 ≤ (∑ v : V, e v ^ 2) * (∑ v : V, δ v ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ e δ
    have hdiv :
        ((∑ v : V, e v * δ v) / (Fintype.card V : ℝ)) ^ 2 ≤
          fuzzySigmaIndex Γ * ((∑ v : V, e v ^ 2) / (Fintype.card V : ℝ)) := by
      have hdiv0 := div_le_div_of_nonneg_right hcs (sq_nonneg (Fintype.card V : ℝ))
      have hlhs :
          ((∑ v : V, e v * δ v) / (Fintype.card V : ℝ)) ^ 2 =
            (∑ v : V, e v * δ v) ^ 2 / (Fintype.card V : ℝ) ^ 2 := by
        ring
      have hrhs :
          fuzzySigmaIndex Γ * ((∑ v : V, e v ^ 2) / (Fintype.card V : ℝ)) =
            (∑ v : V, e v ^ 2) * (∑ v : V, δ v ^ 2) / (Fintype.card V : ℝ) ^ 2 := by
        rw [fuzzySigmaIndex_def]
        dsimp only [δ]
        field_simp [hn0]
      rw [hlhs, hrhs]
      exact hdiv0
    have hsqrt := Real.sqrt_le_sqrt hdiv
    rwa [Real.sqrt_sq_eq_abs] at hsqrt
  · rw [not_nonempty_iff] at hV
    simp [fuzzySigmaIndex_def]

/-- Lower bound of Corollary `\label{fuzzycorollary02}` (`\eqref{eqq1fuzzycorollary02}`,
`Abdullah.tex:522-528`) for any finite fuzzy graph. -/
theorem fuzzyCorollary02_lower {V : Type*} [Fintype V] [DecidableEq V] (Γ : FuzzyGraph V) :
    2 * fuzzySigmaIndex Γ +
        (∑ v : V, (complementMaxDegree Γ v - averageComplementMaxDegree Γ) ^ 2) /
          (Fintype.card V : ℝ) -
        2 * Real.sqrt
          (fuzzySigmaIndex Γ *
            ((∑ v : V, (complementMaxDegree Γ v - averageComplementMaxDegree Γ) ^ 2) /
              (Fintype.card V : ℝ))) ≤
      fuzzySigmaIndex Γ + fuzzySigmaIndex Γ.complement := by
  have hgen := fuzzySigmaIndex_complement_general Γ
  have habs := (abs_le.mp (abs_sum_complementMaxDegree_dev_mul_fuzzyDegree_dev_div_le Γ)).2
  have hmul :
      2 * (∑ v : V,
          (complementMaxDegree Γ v - averageComplementMaxDegree Γ) *
            (Γ.fuzzyDegree v - Γ.averageFuzzyDegree)) /
          (Fintype.card V : ℝ) ≤
        2 * Real.sqrt
          (fuzzySigmaIndex Γ *
            ((∑ v : V, (complementMaxDegree Γ v - averageComplementMaxDegree Γ) ^ 2) /
              (Fintype.card V : ℝ))) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left habs (by norm_num)
  linarith

/-- Upper bound of Corollary `\label{fuzzycorollary02}` (`\eqref{eqq2fuzzycorollary02}`,
`Abdullah.tex:522-533`) for any finite fuzzy graph. -/
theorem fuzzyCorollary02_upper {V : Type*} [Fintype V] [DecidableEq V] (Γ : FuzzyGraph V) :
    fuzzySigmaIndex Γ + fuzzySigmaIndex Γ.complement ≤
      2 * fuzzySigmaIndex Γ +
        (∑ v : V, (complementMaxDegree Γ v - averageComplementMaxDegree Γ) ^ 2) /
          (Fintype.card V : ℝ) +
        2 * Real.sqrt
          (fuzzySigmaIndex Γ *
            ((∑ v : V, (complementMaxDegree Γ v - averageComplementMaxDegree Γ) ^ 2) /
              (Fintype.card V : ℝ))) := by
  have hgen := fuzzySigmaIndex_complement_general Γ
  have habs := (abs_le.mp (abs_sum_complementMaxDegree_dev_mul_fuzzyDegree_dev_div_le Γ)).1
  have hmul :
      -(2 * Real.sqrt
          (fuzzySigmaIndex Γ *
            ((∑ v : V, (complementMaxDegree Γ v - averageComplementMaxDegree Γ) ^ 2) /
              (Fintype.card V : ℝ)))) ≤
        2 * (∑ v : V,
            (complementMaxDegree Γ v - averageComplementMaxDegree Γ) *
              (Γ.fuzzyDegree v - Γ.averageFuzzyDegree)) /
            (Fintype.card V : ℝ) := by
    rw [mul_div_assoc, ← mul_neg]
    exact mul_le_mul_of_nonneg_left habs (by norm_num)
  linarith

/-- Combined Cauchy-Schwarz bounds of Corollary `\label{fuzzycorollary02}`
(`\eqref{eqq1fuzzycorollary02}`, `\eqref{eqq2fuzzycorollary02}`, `Abdullah.tex:522-534`). -/
theorem fuzzyCorollary02 {V : Type*} [Fintype V] [DecidableEq V] (Γ : FuzzyGraph V) :
    (2 * fuzzySigmaIndex Γ +
        (∑ v : V, (complementMaxDegree Γ v - averageComplementMaxDegree Γ) ^ 2) /
          (Fintype.card V : ℝ) -
        2 * Real.sqrt
          (fuzzySigmaIndex Γ *
            ((∑ v : V, (complementMaxDegree Γ v - averageComplementMaxDegree Γ) ^ 2) /
              (Fintype.card V : ℝ))) ≤
      fuzzySigmaIndex Γ + fuzzySigmaIndex Γ.complement) ∧
    (fuzzySigmaIndex Γ + fuzzySigmaIndex Γ.complement ≤
      2 * fuzzySigmaIndex Γ +
        (∑ v : V, (complementMaxDegree Γ v - averageComplementMaxDegree Γ) ^ 2) /
          (Fintype.card V : ℝ) +
        2 * Real.sqrt
          (fuzzySigmaIndex Γ *
            ((∑ v : V, (complementMaxDegree Γ v - averageComplementMaxDegree Γ) ^ 2) /
              (Fintype.card V : ℝ)))) :=
  ⟨fuzzyCorollary02_lower Γ, fuzzyCorollary02_upper Γ⟩

end ComplementCauchySchwarz

section RefutedFuzzyCorollary01

/-- Repaired sharp upper bound for `\label{fuzzycorollary01}` (`Abdullah.tex:514-520`):
when all vertex memberships equal `1` and `2 ≤ |V|`,
$0 \le \sigma^*(\Gamma) + \sigma^*(\overline{\Gamma}) \le
\frac{4(|V|-2)\,\mathrm{ew}(\Gamma)^2}{|V|^2} \le \frac{8\,\mathrm{ew}(\Gamma)^2(|V|-1)}{|V|^2}$.
-/
theorem fuzzyCorollary01_upper_of_vertexMem_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : FuzzyGraph V) (hν : ∀ v : V, Γ.vertexMem v = 1) (hn : 2 ≤ Fintype.card V) :
    0 ≤ fuzzySigmaIndex Γ + fuzzySigmaIndex Γ.complement ∧
      fuzzySigmaIndex Γ + fuzzySigmaIndex Γ.complement ≤
        4 * ((Fintype.card V : ℝ) - 2) * Γ.fuzzySize ^ 2 / (Fintype.card V : ℝ) ^ 2 ∧
      4 * ((Fintype.card V : ℝ) - 2) * Γ.fuzzySize ^ 2 / (Fintype.card V : ℝ) ^ 2 ≤
        8 * Γ.fuzzySize ^ 2 * ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) ^ 2 := by
  have hnpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnonneg : 0 ≤ fuzzySigmaIndex Γ + fuzzySigmaIndex Γ.complement :=
    add_nonneg (fuzzySigmaIndex_nonneg Γ) (fuzzySigmaIndex_nonneg Γ.complement)
  have hsum := fuzzySigmaIndex_add_complement_of_vertexMem_eq_one Γ hν
  have hbd := fuzzySigmaIndex_le_singleEdge_bound Γ hn
  have hid :
      2 * (2 * Γ.fuzzySize ^ 2 / (Fintype.card V : ℝ) * (1 - 2 / (Fintype.card V : ℝ))) =
        4 * ((Fintype.card V : ℝ) - 2) * Γ.fuzzySize ^ 2 / (Fintype.card V : ℝ) ^ 2 := by
    field_simp [hnpos.ne']
    ring
  have hsharp :
      fuzzySigmaIndex Γ + fuzzySigmaIndex Γ.complement ≤
        4 * ((Fintype.card V : ℝ) - 2) * Γ.fuzzySize ^ 2 / (Fintype.card V : ℝ) ^ 2 := by
    linarith
  have hgap :
      8 * Γ.fuzzySize ^ 2 * ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) ^ 2 -
          4 * ((Fintype.card V : ℝ) - 2) * Γ.fuzzySize ^ 2 / (Fintype.card V : ℝ) ^ 2 =
        4 * Γ.fuzzySize ^ 2 / (Fintype.card V : ℝ) := by
    field_simp [hnpos.ne']
    ring
  have hgap_nn : 0 ≤ 4 * Γ.fuzzySize ^ 2 / (Fintype.card V : ℝ) :=
    div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hnpos.le
  exact ⟨hnonneg, hsharp, by linarith⟩

/-- Strict inequality in `\eqref{eqq1fuzzycorollary01}` holds for every unit-vertex-membership
fuzzy graph with `2 ≤ |V|` and `0 < Γ.fuzzySize`: equality on the right-hand side never holds in
this regime (`Abdullah.tex:517-519`). -/
theorem fuzzyCorollary01_strict_of_vertexMem_eq_one_of_pos {V : Type*} [Fintype V]
    [DecidableEq V] (Γ : FuzzyGraph V) (hν : ∀ v : V, Γ.vertexMem v = 1)
    (hn : 2 ≤ Fintype.card V) (hpos : 0 < Γ.fuzzySize) :
    fuzzySigmaIndex Γ + fuzzySigmaIndex Γ.complement <
      8 * Γ.fuzzySize ^ 2 * ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) ^ 2 := by
  have hnpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsharp := (fuzzyCorollary01_upper_of_vertexMem_eq_one Γ hν hn).2.1
  have hgap :
      8 * Γ.fuzzySize ^ 2 * ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) ^ 2 -
          4 * ((Fintype.card V : ℝ) - 2) * Γ.fuzzySize ^ 2 / (Fintype.card V : ℝ) ^ 2 =
        4 * Γ.fuzzySize ^ 2 / (Fintype.card V : ℝ) := by
    field_simp [hnpos.ne']
    ring
  have hgap_pos : 0 < 4 * Γ.fuzzySize ^ 2 / (Fintype.card V : ℝ) :=
    div_pos (mul_pos (by norm_num) (sq_pos_of_pos hpos)) hnpos
  linarith

private noncomputable def nonUnitNu : Fin 3 → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 1 / 10

private lemma nonUnitNu_nonneg (i : Fin 3) : 0 ≤ nonUnitNu i := by
  fin_cases i <;> norm_num [nonUnitNu]

private lemma nonUnitNu_le_one (i : Fin 3) : nonUnitNu i ≤ 1 := by
  fin_cases i <;> norm_num [nonUnitNu]

private noncomputable def nonUnitFuzzy : FuzzyGraph (Fin 3) where
  vertexMem := nonUnitNu
  edgeMem x y := if (x = 2 ∧ y ≠ 2) ∨ (y = 2 ∧ x ≠ 2) then 1 / 10 else 0
  vertexMem_nonneg := nonUnitNu_nonneg
  vertexMem_le_one := nonUnitNu_le_one
  edgeMem_nonneg x y := by split_ifs <;> norm_num
  edgeMem_symm x y := by fin_cases x <;> fin_cases y <;> rfl
  edgeMem_self x := by fin_cases x <;> simp
  edgeMem_le_min x y := by fin_cases x <;> fin_cases y <;> norm_num [nonUnitNu]

private lemma nonUnitFuzzy_connected : nonUnitFuzzy.support.Connected := by
  have huniv : nonUnitFuzzy.support.IsUniversal 2 := by
    intro v hv
    rw [support_adj_iff]
    change (0 : ℝ) < if (2 = 2 ∧ v ≠ 2) ∨ (v = 2 ∧ 2 ≠ 2) then 1 / 10 else 0
    fin_cases v
    · norm_num
    · norm_num
    · exact absurd rfl hv.symm
  exact SimpleGraph.Connected.of_isUniversal huniv

private lemma nonUnitFuzzy_fuzzyDegree (i : Fin 3) :
    nonUnitFuzzy.fuzzyDegree i = if i = 2 then 1 / 5 else 1 / 10 := by
  rw [fuzzyDegree_def, Fin.sum_univ_three]
  fin_cases i <;> simp [nonUnitFuzzy]
  norm_num

private lemma nonUnitFuzzy_fuzzySize : nonUnitFuzzy.fuzzySize = 1 / 5 := by
  have h := nonUnitFuzzy.sum_fuzzyDegree_eq_two_mul_fuzzySize
  rw [Fin.sum_univ_three, nonUnitFuzzy_fuzzyDegree, nonUnitFuzzy_fuzzyDegree,
    nonUnitFuzzy_fuzzyDegree] at h
  norm_num at h
  linarith

private lemma nonUnitFuzzy_complement_fuzzyDegree (i : Fin 3) :
    nonUnitFuzzy.complement.fuzzyDegree i = if i = 2 then 0 else 1 := by
  rw [fuzzyDegree_complement, nonUnitFuzzy_fuzzyDegree]
  fin_cases i <;>
    · rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three]
      norm_num [nonUnitFuzzy, nonUnitNu]

private lemma nonUnitFuzzy_complement_averageFuzzyDegree :
    nonUnitFuzzy.complement.averageFuzzyDegree = 2 / 3 := by
  rw [averageFuzzyDegree_eq_sum_div, Fintype.card_fin, Fin.sum_univ_three]
  simp only [nonUnitFuzzy_complement_fuzzyDegree]
  norm_num

private lemma nonUnitFuzzy_complement_fuzzySigmaIndex :
    fuzzySigmaIndex nonUnitFuzzy.complement = 2 / 9 := by
  rw [fuzzySigmaIndex_def, Fintype.card_fin, nonUnitFuzzy_complement_averageFuzzyDegree,
    Fin.sum_univ_three]
  simp only [nonUnitFuzzy_complement_fuzzyDegree]
  norm_num

/-- Disproof of the inequality `\eqref{eqq1fuzzycorollary01}` (`Abdullah.tex:517`) when the
unit vertex-membership hypothesis $\nu \equiv 1$ of Theorem `\ref{fuzzyComplement01}` is omitted:
on the connected three-vertex fuzzy graph with $\nu = (1, 1, 1/10)$ and
$\mu(0, 2) = \mu(1, 2) = 1/10$, $\mu(0, 1) = 0$, one has $\mathrm{ew}(\Gamma) = 1/5$ and
$\sigma^*(\Gamma) + \sigma^*(\overline{\Gamma}) \ge \sigma^*(\overline{\Gamma}) = 2/9 >
16/225 = \frac{8\,\mathrm{ew}(\Gamma)^2(3 - 1)}{3^2}$. -/
theorem fuzzyCorollary01_ineq_disproof_without_unit_vertexMem :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (_ : DecidableEq V) (Γ : FuzzyGraph V),
      2 ≤ Fintype.card V ∧
      Γ.support.Connected ∧
      0 < Γ.fuzzySize ∧
      8 * Γ.fuzzySize ^ 2 * ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) ^ 2 <
        fuzzySigmaIndex Γ + fuzzySigmaIndex Γ.complement := by
  refine ⟨Fin 3, inferInstance, inferInstance, inferInstance, nonUnitFuzzy, by decide,
    nonUnitFuzzy_connected, ?_, ?_⟩
  · rw [nonUnitFuzzy_fuzzySize]
    norm_num
  · have hnn : 0 ≤ fuzzySigmaIndex nonUnitFuzzy := fuzzySigmaIndex_nonneg nonUnitFuzzy
    rw [nonUnitFuzzy_fuzzySize, nonUnitFuzzy_complement_fuzzySigmaIndex, Fintype.card_fin]
    linarith

private lemma fuzzyStar_two_half_complement {h0 : (0 : ℝ) ≤ 1 / 2} {h1 : (1 / 2 : ℝ) ≤ 1} :
    (fuzzyStar 2 0 (1 / 2) h0 h1).complement = fuzzyStar 2 0 (1 / 2) h0 h1 := by
  ext x y
  · rfl
  · fin_cases x <;> fin_cases y
    · simp [complement_edgeMem_self]
    · simp [complement_edgeMem_of_ne]
      norm_num
    · simp [complement_edgeMem_of_ne]
      norm_num
    · simp [complement_edgeMem_self]

/-- Non-vacuity of the standing and local hypotheses of `\label{fuzzycorollary01}` on a genuine
connected fuzzy graph with unit vertex memberships, connected complement, and positive fuzzy size.
-/
theorem fuzzyCorollary01_standingHypotheses_nonempty :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (_ : DecidableEq V) (Γ : FuzzyGraph V),
      2 ≤ Fintype.card V ∧
      Γ.support.Connected ∧
      Γ.complement.support.Connected ∧
      (∀ v : V, Γ.vertexMem v = 1) ∧
      0 < Γ.fuzzySize := by
  let Γ := fuzzyStar 2 0 (1 / 2) (by norm_num) (by norm_num)
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, Γ, by decide, ?_, ?_,
    fun _ ↦ rfl, ?_⟩
  · exact support_fuzzyStar_connected 2 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  · rw [fuzzyStar_two_half_complement]
    exact support_fuzzyStar_connected 2 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  · dsimp only [Γ]
    rw [fuzzySize_fuzzyStar]
    norm_num

/-- Formal refutation of Corollary `\label{fuzzycorollary01}` (`\eqref{eqq1fuzzycorollary01}`,
`Abdullah.tex:514-520`) under all standing and local hypotheses:
`Γ = fuzzyStar 2 0 (1 / 2)` satisfies $2 \le |V|$, connected supports for both $\Gamma$ and
$\overline{\Gamma}$, unit vertex memberships $\nu \equiv 1$, positive fuzzy size
$\mathrm{ew}(\Gamma) = 1/2$, and $\Gamma = \mathcal{S}_2$ as well as
$\overline{\Gamma} = \mathcal{S}_2$, yet
$\sigma^*(\Gamma) + \sigma^*(\overline{\Gamma}) = 0 \neq 1/2 =
\frac{8\,\mathrm{ew}(\Gamma)^2(n - 1)}{n^2}$. -/
theorem fuzzyCorollary01_disproof :
    ∃ (Γ : FuzzyGraph (Fin 2)),
      2 ≤ Fintype.card (Fin 2) ∧
      Γ.support.Connected ∧
      Γ.complement.support.Connected ∧
      (∀ v : Fin 2, Γ.vertexMem v = 1) ∧
      0 < Γ.fuzzySize ∧
      Γ = fuzzyStar 2 0 (1 / 2) (by norm_num) (by norm_num) ∧
      Γ.complement = fuzzyStar 2 0 (1 / 2) (by norm_num) (by norm_num) ∧
      fuzzySigmaIndex Γ + fuzzySigmaIndex Γ.complement ≠
        8 * Γ.fuzzySize ^ 2 * ((Fintype.card (Fin 2) : ℝ) - 1) /
          (Fintype.card (Fin 2) : ℝ) ^ 2 := by
  let Γ := fuzzyStar 2 0 (1 / 2) (by norm_num) (by norm_num)
  refine ⟨Γ, by decide, ?_, ?_, fun _ ↦ rfl, ?_, rfl, fuzzyStar_two_half_complement, ?_⟩
  · exact support_fuzzyStar_connected 2 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  · rw [fuzzyStar_two_half_complement]
    exact support_fuzzyStar_connected 2 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  · dsimp only [Γ]
    rw [fuzzySize_fuzzyStar]
    norm_num
  · dsimp only [Γ]
    rw [fuzzyStar_two_half_complement, fuzzySigmaIndex_fuzzyStar (by omega : 1 ≤ 2),
      fuzzySize_fuzzyStar, Fintype.card_fin]
    norm_num

/-- Universal negation of the equality biconditional in Corollary `\label{fuzzycorollary01}`
(`Abdullah.tex:519`) under all standing and local hypotheses. -/
theorem fuzzyCorollary01_not_iff :
    ¬ ∀ (n : ℕ) (Γ : FuzzyGraph (Fin n)),
      2 ≤ n →
      Γ.support.Connected →
      Γ.complement.support.Connected →
      (∀ v : Fin n, Γ.vertexMem v = 1) →
      0 < Γ.fuzzySize →
      (fuzzySigmaIndex Γ + fuzzySigmaIndex Γ.complement =
          8 * Γ.fuzzySize ^ 2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2 ↔
        (∃ (c₁ : Fin n) (α₁ : ℝ) (h10 : 0 ≤ α₁) (h11 : α₁ ≤ 1) (e₁ : Fin n ≃ Fin n),
          (∀ v, (fuzzyStar n c₁ α₁ h10 h11).vertexMem (e₁ v) = Γ.vertexMem v) ∧
          (∀ u v,
            (fuzzyStar n c₁ α₁ h10 h11).edgeMem (e₁ u) (e₁ v) = Γ.edgeMem u v)) ∧
        (∃ (c₂ : Fin n) (α₂ : ℝ) (h20 : 0 ≤ α₂) (h21 : α₂ ≤ 1) (e₂ : Fin n ≃ Fin n),
          (∀ v,
            (fuzzyStar n c₂ α₂ h20 h21).vertexMem (e₂ v) = Γ.complement.vertexMem v) ∧
          (∀ u v,
            (fuzzyStar n c₂ α₂ h20 h21).edgeMem (e₂ u) (e₂ v) =
              Γ.complement.edgeMem u v))) := by
  intro hall
  obtain ⟨Γ, hcard, hconn, hcconn, hν, hpos, hG, hcG, hne⟩ := fuzzyCorollary01_disproof
  rw [Fintype.card_fin] at hcard hne
  have hiff := hall 2 Γ hcard hconn hcconn hν hpos
  have heq :
      fuzzySigmaIndex Γ + fuzzySigmaIndex Γ.complement =
        8 * Γ.fuzzySize ^ 2 * ((2 : ℝ) - 1) / (2 : ℝ) ^ 2 := by
    refine hiff.mpr ⟨⟨0, 1 / 2, by norm_num, by norm_num, Equiv.refl (Fin 2), ?_, ?_⟩,
      ⟨0, 1 / 2, by norm_num, by norm_num, Equiv.refl (Fin 2), ?_, ?_⟩⟩
    · intro v; rw [hG]; rfl
    · intro u v; rw [hG]; rfl
    · intro v; rw [hcG]; rfl
    · intro u v; rw [hcG]; rfl
  exact hne heq

end RefutedFuzzyCorollary01

end Papers.arxiv_2604_13113
