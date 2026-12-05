module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian Caolin, "Pick-up Sticks and the
   General Fibonacci Numbers", arXiv:2604.18073, https://arxiv.org/abs/2604.18073. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PolygonalLinkage.StickSelection
public import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Data.Fin.Tuple.Spacing
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Dirichlet.Basic
import TauCeti.Probability.Distributions.Dirichlet.Spacing
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Order-Statistic and Exponential Integral Representation

This module establishes the initial probabilistic reduction in Section 2 (`\ref{Mainresult}`)
of Tian Caolin's *Pick-up Sticks and the General Fibonacci Numbers* (`arXiv:2604.18073`):
expressing the probability that `n` independent unit-uniform stick lengths contain no `(k + 1)`
sticks forming a `(k + 1)`-gon (`k ≥ 2`) as an `n`-dimensional Lebesgue integral of
`exp (- ∑ i, x i)` over the positive orthant cut out by `lowerBound k j x ≤ x j`.

## Main declarations

* `Papers.arxiv_2604_18073.lowerBound`: the `0`-indexed integration lower bound `L_{j+1}`
  governing `(k + 1)`-gon avoidance on `n` stick lengths.
* `Papers.arxiv_2604_18073.lowerBound_eq_sum_min`, `lowerBound_castSucc`,
  `lowerBound_snoc_last`, `lowerBound_two`: structural and restriction identities for
  `lowerBound`.
* `Papers.arxiv_2604_18073.forall_sum_Iic_div_le_iff_forall_lowerBound_le`,
  `Papers.arxiv_2604_18073.forall_sum_Iic_div_lt_iff_forall_lowerBound_lt`: algebraic
  equivalence between consecutive partial-sum window inequalities and the `lowerBound`
  inequalities.
* `Papers.arxiv_2604_18073.prob_not_canFormPolygon_of_le`,
  `Papers.arxiv_2604_18073.prob_not_canFormStrictPolygon_of_le`: probability `1` when `n ≤ k`.
* `Papers.arxiv_2604_18073.prob_not_canFormPolygon_eq_lintegral`,
  `Papers.arxiv_2604_18073.prob_not_canFormStrictPolygon_eq_lintegral`,
  `Papers.arxiv_2604_18073.prob_not_canFormPolygon_eq_prob_not_canFormStrictPolygon`: the
  exponential integral representation for both `Polygon.CanFormPolygon` and
  `Polygon.CanFormStrictPolygon`, proved under standard Lean axioms.

## Source correspondence

* Section 2, proof of Theorem `\ref{Mainresult}`, equations `(\ref{first f})` and
  `(\ref{simplnotations})` (`main.tex`, lines 77–110):
  - Equation `(\ref{simplnotations})`: `lowerBound` (`L_{j+1}` shifted to `0`-based `j : Fin n`).
  - Equation `(\ref{first f})` and the uniform-spacing/exponential representation:
    `forall_sum_Iic_div_le_iff_forall_lowerBound_le`,
    `forall_sum_Iic_div_lt_iff_forall_lowerBound_lt`,
    `prob_not_canFormPolygon_eq_lintegral`, `prob_not_canFormStrictPolygon_eq_lintegral`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set PaperLib
open scoped ENNReal

namespace Papers.arxiv_2604_18073

/-! ### Integration lower bounds -/

/-- The `0`-indexed integration lower bound governing `(k + 1)`-gon avoidance on `n` exponential
coordinates `x : Fin n → ℝ`. For `j.1 < k`, the bound is `0`; for `k ≤ j.1`, it equals
`(k - 1) ∑_{r ≤ j - k} x_r + ∑_{1 ≤ m < k - 1} (k - 1 - m) x_{j - k + m}`. -/
@[expose] def lowerBound (k : ℕ) {n : ℕ} (j : Fin n) (x : Fin n → ℝ) : ℝ :=
  if j.1 < k then 0
  else
    ((k - 1 : ℕ) : ℝ) * (∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 ≤ j.1 - k), x r) +
      ∑ m ∈ Finset.Ico 1 (k - 1),
        ((k - 1 - m : ℕ) : ℝ) * if h : j.1 - k + m < n then x ⟨j.1 - k + m, h⟩ else 0

/-- Definitional unfolding of `lowerBound`. -/
theorem lowerBound_def (k : ℕ) {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    lowerBound k j x =
      if j.1 < k then 0
      else
        ((k - 1 : ℕ) : ℝ) * (∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 ≤ j.1 - k), x r) +
          ∑ m ∈ Finset.Ico 1 (k - 1),
            ((k - 1 - m : ℕ) : ℝ) * if h : j.1 - k + m < n then x ⟨j.1 - k + m, h⟩ else 0 := rfl

/-- When `j.1 < k`, `lowerBound k j x` vanishes. -/
@[simp]
theorem lowerBound_of_lt {k n : ℕ} {j : Fin n} (hj : j.1 < k) (x : Fin n → ℝ) :
    lowerBound k j x = 0 := by
  rw [lowerBound_def, ite_eq_left hj]

/-- Expansion of `lowerBound k j x` when `k ≤ j.1`. -/
theorem lowerBound_of_le {k n : ℕ} {j : Fin n} (hj : k ≤ j.1) (x : Fin n → ℝ) :
    lowerBound k j x =
      ((k - 1 : ℕ) : ℝ) * (∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 ≤ j.1 - k), x r) +
        ∑ m ∈ Finset.Ico 1 (k - 1),
          ((k - 1 - m : ℕ) : ℝ) * if h : j.1 - k + m < n then x ⟨j.1 - k + m, h⟩ else 0 := by
  rw [lowerBound_def, ite_eq_right (not_lt.mpr hj)]

/-- Weighted-sum form of `lowerBound k j x` for `k ≤ j.1`: each coordinate `r : Fin n` enters with
nonnegative integer weight `min (k - 1) (j.1 - 1 - r.1)`. -/
theorem lowerBound_eq_sum_min {k n : ℕ} {j : Fin n} (hj : k ≤ j.1) (x : Fin n → ℝ) :
    lowerBound k j x = ∑ r : Fin n, ((min (k - 1) (j.1 - 1 - r.1) : ℕ) : ℝ) * x r := by
  have hjlt : j.1 < n := j.isLt
  rw [lowerBound_of_le hj]
  rcases lt_or_ge k 2 with hk2 | hk2
  · have hk1 : k - 1 = 0 := by omega
    simp [hk1]
  · let A : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ r.1 ≤ j.1 - k)
    let B : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ j.1 - k < r.1 ∧ r.1 < j.1 - 1)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro r hrA hrB
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hrA hrB
      omega
    have hsplit : ∑ r : Fin n, ((min (k - 1) (j.1 - 1 - r.1) : ℕ) : ℝ) * x r =
        (∑ r ∈ A ∪ B, ((min (k - 1) (j.1 - 1 - r.1) : ℕ) : ℝ) * x r) +
          ∑ r ∈ (A ∪ B)ᶜ, ((min (k - 1) (j.1 - 1 - r.1) : ℕ) : ℝ) * x r :=
      (Finset.sum_add_sum_compl (A ∪ B) _).symm
    have hcompl : ∑ r ∈ (A ∪ B)ᶜ, ((min (k - 1) (j.1 - 1 - r.1) : ℕ) : ℝ) * x r = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      simp only [Finset.mem_compl, Finset.mem_union, A, B, Finset.mem_filter, Finset.mem_univ,
        true_and, not_or] at hr
      have hmin : min (k - 1) (j.1 - 1 - r.1) = 0 := by omega
      simp [hmin]
    have hA : ∑ r ∈ A, ((min (k - 1) (j.1 - 1 - r.1) : ℕ) : ℝ) * x r =
        ((k - 1 : ℕ) : ℝ) * ∑ r ∈ A, x r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hmin : min (k - 1) (j.1 - 1 - r.1) = k - 1 := by omega
      rw [hmin]
    have hB_term : ∑ r ∈ B, ((min (k - 1) (j.1 - 1 - r.1) : ℕ) : ℝ) * x r =
        ∑ r ∈ B, ((j.1 - 1 - r.1 : ℕ) : ℝ) * x r := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hmin : min (k - 1) (j.1 - 1 - r.1) = j.1 - 1 - r.1 := by omega
      rw [hmin]
    have hB_bij : ∑ m ∈ Finset.Ico 1 (k - 1),
          ((k - 1 - m : ℕ) : ℝ) * (if h : j.1 - k + m < n then x ⟨j.1 - k + m, h⟩ else 0) =
        ∑ r ∈ B, ((j.1 - 1 - r.1 : ℕ) : ℝ) * x r := by
      refine Finset.sum_nbij'
        (fun m ↦ if h : j.1 - k + m < n then ⟨j.1 - k + m, h⟩ else j)
        (fun r ↦ r.1 - (j.1 - k))
        ?_ ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_Ico] at hm
        have hlt : j.1 - k + m < n := by omega
        rw [dite_eq_left hlt]
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro r hr
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        simp only [Finset.mem_Ico]
        omega
      · intro m hm
        simp only [Finset.mem_Ico] at hm
        have hlt : j.1 - k + m < n := by omega
        rw [dite_eq_left hlt]
        dsimp only
        omega
      · intro r hr
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        have hlt : j.1 - k + (r.1 - (j.1 - k)) < n := by
          have := r.isLt
          omega
        rw [dite_eq_left hlt]
        ext
        dsimp only
        omega
      · intro m hm
        simp only [Finset.mem_Ico] at hm
        have hlt : j.1 - k + m < n := by omega
        rw [dite_eq_left hlt, dite_eq_left hlt]
        have hcoef : k - 1 - m = j.1 - 1 - (j.1 - k + m) := by omega
        rw [hcoef]
    rw [hsplit, hcompl, add_zero, Finset.sum_union hdisj, hA, hB_term, hB_bij]

/-- For `k = 2` and `2 ≤ j.1`, `lowerBound 2 j x` is the prefix sum up to `j.1 - 2`. -/
theorem lowerBound_two {n : ℕ} {j : Fin n} (hj : 2 ≤ j.1) (x : Fin n → ℝ) :
    lowerBound 2 j x = ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 ≤ j.1 - 2), x r := by
  rw [lowerBound_of_le hj]
  simp

/-- Every `lowerBound k j x` is nonnegative when all coordinates of `x` are nonnegative. -/
theorem lowerBound_nonneg {k n : ℕ} {j : Fin n} {x : Fin n → ℝ} (hx : ∀ r, 0 ≤ x r) :
    0 ≤ lowerBound k j x := by
  by_cases hj : j.1 < k
  · simp [hj]
  · rw [lowerBound_eq_sum_min (not_lt.mp hj)]
    exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (Nat.cast_nonneg _) (hx r)

/-- `lowerBound k j x` depends only on coordinates strictly preceding `j`. -/
theorem lowerBound_congr_lt {k n : ℕ} {j : Fin n} {x y : Fin n → ℝ}
    (hxy : ∀ r : Fin n, r < j → x r = y r) :
    lowerBound k j x = lowerBound k j y := by
  by_cases hj : j.1 < k
  · simp [hj]
  · rw [lowerBound_eq_sum_min (not_lt.mp hj), lowerBound_eq_sum_min (not_lt.mp hj)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hr : r < j
    · rw [hxy r hr]
    · have hle : j.1 ≤ r.1 := not_lt.mp hr
      have hsub : j.1 - 1 - r.1 = 0 := by omega
      simp [hsub]

/-- `lowerBound k j` is continuous on `Fin n → ℝ`. -/
@[fun_prop]
theorem continuous_lowerBound (k : ℕ) {n : ℕ} (j : Fin n) :
    Continuous (fun x : Fin n → ℝ ↦ lowerBound k j x) := by
  by_cases hj : j.1 < k
  · simp_rw [lowerBound_of_lt hj]
    exact continuous_const
  · simp_rw [lowerBound_eq_sum_min (not_lt.mp hj)]
    exact continuous_finsetSum _ fun r _ ↦ continuous_const.mul (continuous_apply r)

/-- `lowerBound k j` is measurable on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_lowerBound (k : ℕ) {n : ℕ} (j : Fin n) :
    Measurable (fun x : Fin n → ℝ ↦ lowerBound k j x) :=
  (continuous_lowerBound k j).measurable

/-- Restricting `lowerBound k` along `Fin.castSucc` drops the final coordinate cleanly. -/
theorem lowerBound_castSucc (k : ℕ) {m : ℕ} (j : Fin m) (x : Fin (m + 1) → ℝ) :
    lowerBound k j.castSucc x = lowerBound k j (fun r : Fin m ↦ x r.castSucc) := by
  by_cases hj : j.1 < k
  · have hj' : j.castSucc.1 < k := by simpa using hj
    rw [lowerBound_of_lt hj', lowerBound_of_lt hj]
  · have hj' : k ≤ j.castSucc.1 := by simpa using not_lt.mp hj
    rw [lowerBound_eq_sum_min hj', lowerBound_eq_sum_min (not_lt.mp hj), Fin.sum_univ_castSucc]
    have hlast : j.1 - 1 - m = 0 := by omega
    simp [hlast]

/-- Evaluating `lowerBound k` at `Fin.last m` on `Fin.snoc y z` is independent of `z`. -/
theorem lowerBound_snoc_last (k : ℕ) {m : ℕ} (y : Fin m → ℝ) (z : ℝ) :
    lowerBound k (Fin.last m) (Fin.snoc y z) =
      if m < k then 0
      else ∑ r : Fin m, ((min (k - 1) (m - 1 - r.1) : ℕ) : ℝ) * y r := by
  by_cases hm : m < k
  · have hm' : (Fin.last m).1 < k := by simpa using hm
    rw [lowerBound_of_lt hm', ite_eq_left hm]
  · have hm' : k ≤ (Fin.last m).1 := by simpa using not_lt.mp hm
    rw [lowerBound_eq_sum_min hm', ite_eq_right hm, Fin.sum_univ_castSucc]
    have hlast : m - 1 - m = 0 := by omega
    simp [hlast]

/-! ### Algebraic equivalence with consecutive order-statistic sums -/

private lemma card_filter_le_fin (k a : ℕ) :
    (Finset.univ.filter (fun t : Fin k ↦ a ≤ t.1)).card = k - a := by
  have himg :
      (Finset.univ.filter (fun t : Fin k ↦ a ≤ t.1)).map ⟨Fin.val, Fin.val_injective⟩ =
        Finset.Ico a k := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_Ico]
    exact ⟨fun ⟨t, ht, htm⟩ ↦ htm ▸ ⟨ht, t.isLt⟩, fun ⟨ham, hmk⟩ ↦ ⟨⟨m, hmk⟩, ham, rfl⟩⟩
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, himg, Nat.card_Ico]

private lemma sum_Iic_castSucc_eq_ite {n : ℕ} (r₀ : Fin n) (y : Fin (n + 1) → ℝ) :
    ∑ r ∈ Finset.Iic r₀.castSucc, y r =
      ∑ q : Fin n, if q.1 ≤ r₀.1 then y q.castSucc else 0 := by
  have hfilter :
      Finset.univ.filter (fun r : Fin (n + 1) ↦ r ≤ r₀.castSucc) = Finset.Iic r₀.castSucc := by
    ext r; simp
  rw [← hfilter, Finset.sum_filter, Fin.sum_univ_castSucc]
  have hlast : ¬ (Fin.last n ≤ r₀.castSucc) := by
    simp only [Fin.le_def, Fin.val_last, Fin.val_castSucc]
    omega
  rw [ite_eq_right hlast, add_zero]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Fin.le_def, Fin.val_castSucc]

private lemma sum_Iic_succ_split {k n i : ℕ} (hk : 1 ≤ k) (hi : i + (k + 1) ≤ n)
    (y : Fin (n + 1) → ℝ) :
    ∑ r ∈ Finset.Iic (⟨i + k, by omega⟩ : Fin n).castSucc, y r =
      (∑ q : Fin n, if q.1 ≤ i + k - 1 then y q.castSucc else 0) +
        y (⟨i + k, by omega⟩ : Fin n).castSucc := by
  let j : Fin n := ⟨i + k, by omega⟩
  rw [sum_Iic_castSucc_eq_ite j y]
  have hj_term :
      y j.castSucc = ∑ q : Fin n, if q = j then y q.castSucc else 0 := by
    simp [Finset.sum_ite_eq']
  rw [hj_term, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : q = j
  · subst hq
    have hnot : ¬ (j.1 ≤ i + k - 1) := by simp [j]; omega
    simp [hnot]
  · have hne : q.1 ≠ i + k := fun h ↦ hq (Fin.ext h)
    have hj_val : j.1 = i + k := rfl
    have hiff : q.1 ≤ j.1 ↔ q.1 ≤ i + k - 1 := by omega
    simp [hq, hiff]

private lemma sum_window_Iic_sub_eq_lowerBound {k n i : ℕ} (hk : 2 ≤ k) (hi : i + (k + 1) ≤ n)
    (y : Fin (n + 1) → ℝ) :
    (∑ t : Fin k, ∑ r ∈ Finset.Iic (⟨i + t.1, by have := t.isLt; omega⟩ : Fin n).castSucc, y r) =
      (∑ q : Fin n, if q.1 ≤ i + k - 1 then y q.castSucc else 0) +
        lowerBound k ⟨i + k, by omega⟩ (fun m ↦ y m.castSucc) := by
  let j : Fin n := ⟨i + k, by omega⟩
  have hj_ge : k ≤ j.1 := by simp [j]
  rw [lowerBound_eq_sum_min hj_ge]
  have hwin :
      (∑ t : Fin k,
          ∑ r ∈ Finset.Iic (⟨i + t.1, by have := t.isLt; omega⟩ : Fin n).castSucc, y r) =
        ∑ q : Fin n, ((Finset.univ.filter (fun t : Fin k ↦ q.1 ≤ i + t.1)).card : ℝ) *
          y q.castSucc := by
    calc
      (∑ t : Fin k,
          ∑ r ∈ Finset.Iic (⟨i + t.1, by have := t.isLt; omega⟩ : Fin n).castSucc, y r)
          = ∑ t : Fin k, ∑ q : Fin n, (if q.1 ≤ i + t.1 then y q.castSucc else 0) :=
            Finset.sum_congr rfl fun t _ ↦
              sum_Iic_castSucc_eq_ite ⟨i + t.1, by have := t.isLt; omega⟩ y
      _ = ∑ q : Fin n, ∑ t : Fin k, (if q.1 ≤ i + t.1 then y q.castSucc else 0) :=
            Finset.sum_comm
      _ = ∑ q : Fin n, ((Finset.univ.filter (fun t : Fin k ↦ q.1 ≤ i + t.1)).card : ℝ) *
            y q.castSucc := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hwin, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hj_val : j.1 = i + k := rfl
  have hnat :
      (Finset.univ.filter (fun t : Fin k ↦ q.1 ≤ i + t.1)).card =
        (if q.1 ≤ i + k - 1 then 1 else 0) + min (k - 1) (j.1 - 1 - q.1) := by
    rcases le_or_gt q.1 i with hqi | hqi
    · have huniv : Finset.univ.filter (fun t : Fin k ↦ q.1 ≤ i + t.1) = Finset.univ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      rw [huniv, Finset.card_univ, Fintype.card_fin, ite_eq_left (by omega)]
      omega
    · rcases le_or_gt q.1 (i + k - 1) with hqk | hqk
      · have hfilt :
            Finset.univ.filter (fun t : Fin k ↦ q.1 ≤ i + t.1) =
              Finset.univ.filter (fun t : Fin k ↦ q.1 - i ≤ t.1) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        rw [hfilt, card_filter_le_fin, ite_eq_left hqk]
        omega
      · have hempty : Finset.univ.filter (fun t : Fin k ↦ q.1 ≤ i + t.1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro t _
          have ht := t.isLt
          omega
        rw [hempty, Finset.card_empty, ite_eq_right (not_le.mpr hqk)]
        omega
  have hreal :
      ((Finset.univ.filter (fun t : Fin k ↦ q.1 ≤ i + t.1)).card : ℝ) =
        (if q.1 ≤ i + k - 1 then (1 : ℝ) else 0) +
          ((min (k - 1) (j.1 - 1 - q.1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [hreal, add_mul]
  split_ifs <;> simp

/-- Algebraic equivalence between consecutive normalized partial-sum window inequalities (weak
form) and the `lowerBound` inequalities on positive coordinates `y : Fin (n + 1) → ℝ`. -/
theorem forall_sum_Iic_div_le_iff_forall_lowerBound_le {k n : ℕ} (hk : 2 ≤ k)
    {y : Fin (n + 1) → ℝ} (hy : ∀ r, 0 < y r) {S : ℝ} (hS : 0 < S) :
    (∀ (i : ℕ) (hi : i + (k + 1) ≤ n),
      ∑ t : Fin k, ((∑ r ∈ Finset.Iic ⟨i + t.1, by omega⟩, y r) / S) ≤
        (∑ r ∈ Finset.Iic ⟨i + k, by omega⟩, y r) / S) ↔
      ∀ j : Fin n, lowerBound k j (fun m ↦ y m.castSucc) ≤ y j.castSucc := by
  have heq : ∀ (i : ℕ) (hi : i + (k + 1) ≤ n),
      (∑ t : Fin k, ((∑ r ∈ Finset.Iic ⟨i + t.1, by omega⟩, y r) / S) ≤
        (∑ r ∈ Finset.Iic ⟨i + k, by omega⟩, y r) / S) ↔
      lowerBound k ⟨i + k, by omega⟩ (fun m ↦ y m.castSucc) ≤
        y (⟨i + k, by omega⟩ : Fin n).castSucc := by
    intro i hi
    rw [← Finset.sum_div, div_le_div_iff_of_pos_right hS]
    have hL :
        (∑ t : Fin k, ∑ r ∈ Finset.Iic (⟨i + t.1, by omega⟩ : Fin (n + 1)), y r) =
          ∑ t : Fin k,
            ∑ r ∈ Finset.Iic (⟨i + t.1, by have := t.isLt; omega⟩ : Fin n).castSucc, y r := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rfl
    have hR :
        ∑ r ∈ Finset.Iic (⟨i + k, by omega⟩ : Fin (n + 1)), y r =
          ∑ r ∈ Finset.Iic (⟨i + k, by omega⟩ : Fin n).castSucc, y r := rfl
    rw [hL, hR, sum_window_Iic_sub_eq_lowerBound hk hi y,
      sum_Iic_succ_split (by omega) hi y]
    exact add_le_add_iff_left _
  constructor
  · intro h j
    by_cases hj : j.1 < k
    · rw [lowerBound_of_lt hj]
      exact (hy j.castSucc).le
    · have hj' : k ≤ j.1 := not_lt.mp hj
      have hi : j.1 - k + (k + 1) ≤ n := by omega
      have h1 := (heq (j.1 - k) hi).mp (h (j.1 - k) hi)
      have hj_eq : (⟨j.1 - k + k, by omega⟩ : Fin n) = j := by
        ext; simp; omega
      simpa [hj_eq] using h1
  · intro h i hi
    exact (heq i hi).mpr (h ⟨i + k, by omega⟩)

/-- Algebraic equivalence between consecutive normalized partial-sum window inequalities (strict
form) and the strict `lowerBound` inequalities on positive coordinates `y : Fin (n + 1) → ℝ`. -/
theorem forall_sum_Iic_div_lt_iff_forall_lowerBound_lt {k n : ℕ} (hk : 2 ≤ k)
    {y : Fin (n + 1) → ℝ} (hy : ∀ r, 0 < y r) {S : ℝ} (hS : 0 < S) :
    (∀ (i : ℕ) (hi : i + (k + 1) ≤ n),
      ∑ t : Fin k, ((∑ r ∈ Finset.Iic ⟨i + t.1, by omega⟩, y r) / S) <
        (∑ r ∈ Finset.Iic ⟨i + k, by omega⟩, y r) / S) ↔
      ∀ j : Fin n, lowerBound k j (fun m ↦ y m.castSucc) < y j.castSucc := by
  have heq : ∀ (i : ℕ) (hi : i + (k + 1) ≤ n),
      (∑ t : Fin k, ((∑ r ∈ Finset.Iic ⟨i + t.1, by omega⟩, y r) / S) <
        (∑ r ∈ Finset.Iic ⟨i + k, by omega⟩, y r) / S) ↔
      lowerBound k ⟨i + k, by omega⟩ (fun m ↦ y m.castSucc) <
        y (⟨i + k, by omega⟩ : Fin n).castSucc := by
    intro i hi
    rw [← Finset.sum_div, div_lt_div_iff_of_pos_right hS]
    have hL :
        (∑ t : Fin k, ∑ r ∈ Finset.Iic (⟨i + t.1, by omega⟩ : Fin (n + 1)), y r) =
          ∑ t : Fin k,
            ∑ r ∈ Finset.Iic (⟨i + t.1, by have := t.isLt; omega⟩ : Fin n).castSucc, y r := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rfl
    have hR :
        ∑ r ∈ Finset.Iic (⟨i + k, by omega⟩ : Fin (n + 1)), y r =
          ∑ r ∈ Finset.Iic (⟨i + k, by omega⟩ : Fin n).castSucc, y r := rfl
    rw [hL, hR, sum_window_Iic_sub_eq_lowerBound hk hi y,
      sum_Iic_succ_split (by omega) hi y]
    exact add_lt_add_iff_left _
  constructor
  · intro h j
    by_cases hj : j.1 < k
    · rw [lowerBound_of_lt hj]
      exact hy j.castSucc
    · have hj' : k ≤ j.1 := not_lt.mp hj
      have hi : j.1 - k + (k + 1) ≤ n := by omega
      have h1 := (heq (j.1 - k) hi).mp (h (j.1 - k) hi)
      have hj_eq : (⟨j.1 - k + k, by omega⟩ : Fin n) = j := by
        ext; simp; omega
      simpa [hj_eq] using h1
  · intro h i hi
    exact (heq i hi).mpr (h ⟨i + k, by omega⟩)

/-! ### Measure-theoretic reduction to the exponential integral -/

private lemma ae_pos_of_hasLaw_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {U : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    ∀ᵐ ω ∂P, ∀ i, 0 < U i ω := by
  refine ae_all_iff.mpr fun i ↦ ?_
  have hmem : ∀ᵐ ω ∂P, U i ω ∈ Set.Ioc (0 : ℝ) 1 :=
    ((hlaw i).ae_iff measurableSet_Ioc.mem).2 TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  exact hmem.mono fun _ h ↦ h.1

private lemma pi_expMeasure_apply_eq_lintegral {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : MeasurableSet s) :
    (Measure.pi fun _ : Fin n ↦ expMeasure 1) s =
      ∫⁻ x in s ∩ {x : Fin n → ℝ | ∀ i, 0 < x i},
        ENNReal.ofReal (Real.exp (- ∑ i, x i)) ∂volume := by
  have h1 : expMeasure 1 = (volume.restrict (Ioi (0 : ℝ))).withDensity (exponentialPDF 1) :=
    TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi 1
  have hmeas : Measurable (exponentialPDF 1) :=
    (measurable_exponentialPDFReal 1).ennreal_ofReal
  have _ : SigmaFinite ((volume.restrict (Ioi (0 : ℝ))).withDensity (exponentialPDF 1)) := by
    rw [← h1]
    have _ := isProbabilityMeasure_expMeasure one_pos
    infer_instance
  let E : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∀ i, 0 < x i}
  have hE_eq : E = Set.univ.pi (fun _ : Fin n ↦ Ioi (0 : ℝ)) := by
    ext x
    simp [E]
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  rw [h1, TauCeti.pi_withDensity _ (fun _ ↦ hmeas),
    ← Measure.restrict_pi_pi (fun _ : Fin n ↦ (volume : Measure ℝ)) (fun _ : Fin n ↦ Ioi (0 : ℝ)),
    ← volume_pi, ← hE_eq, withDensity_apply _ hs, Measure.restrict_restrict hs]
  refine setLIntegral_congr_fun (hs.inter hE_meas) fun x hx ↦ ?_
  have hcoord : ∀ i : Fin n, exponentialPDF 1 (x i) = ENNReal.ofReal (Real.exp (-x i)) := by
    intro i
    rw [exponentialPDF_of_nonneg (hx.2 i).le, one_mul, one_mul]
  simp_rw [hcoord]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le), ← Real.exp_sum,
    Finset.sum_neg_distrib]

private lemma volume_eq_lowerBound_eq_zero {k n : ℕ} (j : Fin n) :
    volume {x : Fin n → ℝ | x j = lowerBound k j x} = 0 := by
  let e := Equiv.piSplitAt j (fun _ : Fin n ↦ ℝ)
  have he_symm_meas : Measurable e.symm := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    by_cases h : i = j
    · subst h
      simpa [e] using measurable_fst
    · have : (fun p : ℝ × ({i : Fin n // i ≠ j} → ℝ) ↦ e.symm p i) =
          fun p ↦ p.2 ⟨i, h⟩ := by
        ext p
        simp [e, h]
      rw [this]
      exact (measurable_pi_apply (⟨i, h⟩ : {i : Fin n // i ≠ j})).comp measurable_snd
  let S : Set (Fin n → ℝ) := {x | x j = lowerBound k j x}
  have hS : MeasurableSet S :=
    measurableSet_eq_fun (measurable_pi_apply j) (measurable_lowerBound k j)
  let T : Set (ℝ × ({i : Fin n // i ≠ j} → ℝ)) := e.symm ⁻¹' S
  have hT : MeasurableSet T := he_symm_meas hS
  have he_mp := TauCeti.measurePreserving_piSplitAt (fun _ : Fin n ↦ (volume : Measure ℝ)) j
  have hS_pre : S = e ⁻¹' T := by
    ext x
    simp [T]
  change volume S = 0
  rw [volume_pi, hS_pre, he_mp.measure_preimage hT.nullMeasurableSet,
    Measure.prod_apply_symm hT]
  have hzero :
      (fun y : {i : Fin n // i ≠ j} → ℝ ↦ volume ((fun x : ℝ ↦ (x, y)) ⁻¹' T)) = fun _ ↦ 0 := by
    funext y
    have hfib : (fun x : ℝ ↦ (x, y)) ⁻¹' T = {lowerBound k j (e.symm (0, y))} := by
      ext t
      simp only [T, S, mem_preimage, mem_ofPred_eq, mem_singleton_iff]
      have hj_val : e.symm (t, y) j = t := by simp [e]
      have hcongr : lowerBound k j (e.symm (t, y)) = lowerBound k j (e.symm (0, y)) := by
        refine lowerBound_congr_lt fun r hr ↦ ?_
        have hne : r ≠ j := hr.ne
        simp [e, hne]
      rw [hj_val, hcongr]
    rw [hfib, Real.volume_singleton]
  rw [hzero, lintegral_zero]

/-- The Lebesgue integral of `exp (- ∑ i, x i)` over the positive region with strict inequalities
`lowerBound k j x < x j` equals the integral over the region with weak inequalities
`lowerBound k j x ≤ x j`. -/
theorem lintegral_lowerBound_lt_eq_lintegral_lowerBound_le (k n : ℕ) :
    ∫⁻ x : Fin n → ℝ in {x | (∀ i, 0 < x i) ∧ ∀ j : Fin n, lowerBound k j x < x j},
      ENNReal.ofReal (Real.exp (- ∑ i, x i)) ∂volume =
    ∫⁻ x : Fin n → ℝ in {x | (∀ i, 0 < x i) ∧ ∀ j : Fin n, lowerBound k j x ≤ x j},
      ENNReal.ofReal (Real.exp (- ∑ i, x i)) ∂volume := by
  let Slt : Set (Fin n → ℝ) := {x | (∀ i, 0 < x i) ∧ ∀ j : Fin n, lowerBound k j x < x j}
  let Sle : Set (Fin n → ℝ) := {x | (∀ i, 0 < x i) ∧ ∀ j : Fin n, lowerBound k j x ≤ x j}
  have hsub : Slt ⊆ Sle := fun x hx ↦ ⟨hx.1, fun j ↦ (hx.2 j).le⟩
  have hsdiff : Sle \ Slt ⊆ ⋃ j : Fin n, {x : Fin n → ℝ | x j = lowerBound k j x} := by
    intro x ⟨hxle, hxnot⟩
    rw [mem_iUnion]
    by_contra hnone
    push Not at hnone
    apply hxnot
    refine ⟨hxle.1, fun j ↦ lt_of_le_of_ne (hxle.2 j) (Ne.symm (hnone j))⟩
  have hnull : volume (Sle \ Slt) = 0 :=
    measure_mono_null hsdiff (measure_iUnion_null fun j ↦ volume_eq_lowerBound_eq_zero j)
  have hae : Slt =ᵐ[volume] Sle := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (sdiff_eq_empty.mpr hsub).subset (by simp), hnull⟩
  rw [Measure.restrict_congr_set hae]

/-- When `n ≤ k`, `n` random stick lengths can never form a planar `(k + 1)`-gon, so the avoidance
probability equals `1`. -/
theorem prob_not_canFormPolygon_of_le {k n : ℕ} (hnk : n ≤ k)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (U : Fin n → Ω → ℝ) :
    P {ω | ¬ Polygon.CanFormPolygon (k + 1) (fun i ↦ U i ω)} = 1 := by
  have huniv : {ω | ¬ Polygon.CanFormPolygon (k + 1) (fun i ↦ U i ω)} = Set.univ := by
    ext ω
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    intro h
    have hle := h.le
    omega
  rw [huniv, measure_univ]

/-- When `n ≤ k`, `n` random stick lengths can never form a strict planar `(k + 1)`-gon, so the
strict avoidance probability equals `1`. -/
theorem prob_not_canFormStrictPolygon_of_le {k n : ℕ} (hnk : n ≤ k)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (U : Fin n → Ω → ℝ) :
    P {ω | ¬ Polygon.CanFormStrictPolygon (k + 1) (fun i ↦ U i ω)} = 1 := by
  have huniv : {ω | ¬ Polygon.CanFormStrictPolygon (k + 1) (fun i ↦ U i ω)} = Set.univ := by
    ext ω
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    intro h
    have hle := h.canFormPolygon.le
    omega
  rw [huniv, measure_univ]

private lemma prob_not_canForm_eq_lintegral_aux {k n : ℕ} (hk : 2 ≤ k) (hkn : k + 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Fin n → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P {ω | ¬ Polygon.CanFormPolygon (k + 1) (fun i ↦ U i ω)} =
      ∫⁻ x : Fin n → ℝ in {x | (∀ i, 0 < x i) ∧ ∀ j : Fin n, lowerBound k j x ≤ x j},
        ENNReal.ofReal (Real.exp (- ∑ i, x i)) ∂volume ∧
    P {ω | ¬ Polygon.CanFormStrictPolygon (k + 1) (fun i ↦ U i ω)} =
      ∫⁻ x : Fin n → ℝ in {x | (∀ i, 0 < x i) ∧ ∀ j : Fin n, lowerBound k j x ≤ x j},
        ENNReal.ofReal (Real.exp (- ∑ i, x i)) ∂volume := by
  let T : Ω → EuclideanSpace ℝ (Fin (n + 1)) := fun ω ↦
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
      (TauCeti.tupleSpacings 0 1 (fun i ↦ TauCeti.orderStatistic i (fun j ↦ U j ω)))
  have hT : HasLaw T (TauCeti.Probability.dirichletMeasure (fun _ : Fin (n + 1) ↦ 1)) P :=
    TauCeti.Probability.hasLaw_tupleSpacings_orderStatistics_iid_uniformMeasure hindep hlaw
  let Dlt : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    {d | ∀ (i : ℕ) (_ : i + (k + 1) ≤ n),
      ∑ t : Fin k, ∑ r ∈ Finset.Iic ⟨i + t.1, by omega⟩, d r <
        ∑ r ∈ Finset.Iic ⟨i + k, by omega⟩, d r}
  let Dle : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    {d | ∀ (i : ℕ) (_ : i + (k + 1) ≤ n),
      ∑ t : Fin k, ∑ r ∈ Finset.Iic ⟨i + t.1, by omega⟩, d r ≤
        ∑ r ∈ Finset.Iic ⟨i + k, by omega⟩, d r}
  have hcoord : ∀ r : Fin (n + 1), Measurable (fun d : EuclideanSpace ℝ (Fin (n + 1)) ↦ d r) :=
    fun r ↦ (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) r).measurable
  have hDlt : MeasurableSet Dlt := by
    simp only [Dlt, ofPred_forall]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun hi ↦ ?_
    refine measurableSet_lt ?_ ?_
    · exact Finset.measurable_sum _ fun t _ ↦ Finset.measurable_sum _ fun r _ ↦ hcoord r
    · exact Finset.measurable_sum _ fun r _ ↦ hcoord r
  have hDle : MeasurableSet Dle := by
    simp only [Dle, ofPred_forall]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun hi ↦ ?_
    refine measurableSet_le ?_ ?_
    · exact Finset.measurable_sum _ fun t _ ↦ Finset.measurable_sum _ fun r _ ↦ hcoord r
    · exact Finset.measurable_sum _ fun r _ ↦ hcoord r
  have horder_T : ∀ ω (m : Fin n),
      ∑ r ∈ Finset.Iic m.castSucc, T ω r = TauCeti.orderStatistic m (fun j ↦ U j ω) := by
    intro ω m
    have hsum := TauCeti.sum_Iic_tupleSpacings 0 1
      (fun i ↦ TauCeti.orderStatistic i (fun j ↦ U j ω)) m.castSucc
    change ∑ r ∈ Finset.Iic m.castSucc,
        TauCeti.tupleSpacings 0 1 (fun i ↦ TauCeti.orderStatistic i (fun j ↦ U j ω)) r =
      TauCeti.orderStatistic m (fun j ↦ U j ω)
    rw [hsum, Fin.snoc_castSucc, sub_zero]
  have hae_lt : {ω | ¬ Polygon.CanFormPolygon (k + 1) (fun i ↦ U i ω)} =ᵐ[P] T ⁻¹' Dlt := by
    filter_upwards [ae_pos_of_hasLaw_uniform hlaw] with ω hω
    simp only [mem_preimage]
    rw [Polygon.not_canFormPolygon_iff_forall_orderStatistic (by omega) hkn (fun i ↦ (hω i).le)]
    simp only [Dlt, mem_ofPred_eq]
    refine forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
    have hL :
        ∑ t : Fin (k + 1 - 1),
            TauCeti.orderStatistic ⟨i + t.1, by have := t.isLt; omega⟩ (fun j ↦ U j ω) =
          ∑ t : Fin k, ∑ r ∈ Finset.Iic ⟨i + t.1, by omega⟩, T ω r := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      exact (horder_T ω ⟨i + t.1, by have := t.isLt; omega⟩).symm
    have hidx : (⟨i + (k + 1) - 1, by omega⟩ : Fin n) = ⟨i + k, by omega⟩ := rfl
    have hR :
        TauCeti.orderStatistic ⟨i + (k + 1) - 1, by omega⟩ (fun j ↦ U j ω) =
          ∑ r ∈ Finset.Iic ⟨i + k, by omega⟩, T ω r := by
      rw [hidx]
      exact (horder_T ω ⟨i + k, by omega⟩).symm
    rw [hL, hR]
  have hae_le :
      {ω | ¬ Polygon.CanFormStrictPolygon (k + 1) (fun i ↦ U i ω)} =ᵐ[P] T ⁻¹' Dle := by
    filter_upwards [ae_pos_of_hasLaw_uniform hlaw] with ω hω
    simp only [mem_preimage]
    rw [Polygon.not_canFormStrictPolygon_iff_forall_orderStatistic (by omega) hkn hω]
    simp only [Dle, mem_ofPred_eq]
    refine forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
    have hL :
        ∑ t : Fin (k + 1 - 1),
            TauCeti.orderStatistic ⟨i + t.1, by have := t.isLt; omega⟩ (fun j ↦ U j ω) =
          ∑ t : Fin k, ∑ r ∈ Finset.Iic ⟨i + t.1, by omega⟩, T ω r := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      exact (horder_T ω ⟨i + t.1, by have := t.isLt; omega⟩).symm
    have hidx : (⟨i + (k + 1) - 1, by omega⟩ : Fin n) = ⟨i + k, by omega⟩ := rfl
    have hR :
        TauCeti.orderStatistic ⟨i + (k + 1) - 1, by omega⟩ (fun j ↦ U j ω) =
          ∑ r ∈ Finset.Iic ⟨i + k, by omega⟩, T ω r := by
      rw [hidx]
      exact (horder_T ω ⟨i + k, by omega⟩).symm
    rw [hL, hR]
  let μ₁ : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ ↦ expMeasure 1
  let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.castSucc, Fin.castSucc_injective n⟩
  let proj : (Fin (n + 1) → ℝ) → (Fin n → ℝ) := fun y m ↦ y (emb m)
  let Rlt : Set (Fin n → ℝ) := {x | ∀ j : Fin n, lowerBound k j x < x j}
  let Rle : Set (Fin n → ℝ) := {x | ∀ j : Fin n, lowerBound k j x ≤ x j}
  have hRlt : MeasurableSet Rlt := by
    simp only [Rlt, ofPred_forall]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_lt (measurable_lowerBound k j) (measurable_pi_apply j)
  have hRle : MeasurableSet Rle := by
    simp only [Rle, ofPred_forall]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_le (measurable_lowerBound k j) (measurable_pi_apply j)
  have hae_pos : ∀ᵐ y ∂μ₁, ∀ r : Fin (n + 1), 0 < y r :=
    TauCeti.Probability.ae_pos_pi_gammaMeasure (fun _ ↦ 1) (fun _ ↦ 1)
  have hμ_lt :
      μ₁ (TauCeti.Probability.dirichletNormalize ⁻¹' Dlt) = μ₁ (proj ⁻¹' Rlt) := by
    refine measure_congr ?_
    filter_upwards [hae_pos] with y hy
    have hS : 0 < ∑ r : Fin (n + 1), y r :=
      Finset.sum_pos (fun r _ ↦ hy r) Finset.univ_nonempty
    simp only [mem_preimage, Dlt, Rlt, mem_ofPred_eq, TauCeti.Probability.dirichletNormalize_apply,
      proj, emb, Function.Embedding.coeFn_mk]
    simpa only [← Finset.sum_div] using forall_sum_Iic_div_lt_iff_forall_lowerBound_lt hk hy hS
  have hμ_le :
      μ₁ (TauCeti.Probability.dirichletNormalize ⁻¹' Dle) = μ₁ (proj ⁻¹' Rle) := by
    refine measure_congr ?_
    filter_upwards [hae_pos] with y hy
    have hS : 0 < ∑ r : Fin (n + 1), y r :=
      Finset.sum_pos (fun r _ ↦ hy r) Finset.univ_nonempty
    simp only [mem_preimage, Dle, Rle, mem_ofPred_eq, TauCeti.Probability.dirichletNormalize_apply,
      proj, emb, Function.Embedding.coeFn_mk]
    simpa only [← Finset.sum_div] using forall_sum_Iic_div_le_iff_forall_lowerBound_le hk hy hS
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hproj := TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : Fin (n + 1) ↦ expMeasure 1) emb
  have hinter_lt :
      Rlt ∩ {x : Fin n → ℝ | ∀ i, 0 < x i} =
        {x : Fin n → ℝ | (∀ i, 0 < x i) ∧ ∀ j : Fin n, lowerBound k j x < x j} := by
    ext x; simp [Rlt, and_comm]
  have hinter_le :
      Rle ∩ {x : Fin n → ℝ | ∀ i, 0 < x i} =
        {x : Fin n → ℝ | (∀ i, 0 < x i) ∧ ∀ j : Fin n, lowerBound k j x ≤ x j} := by
    ext x; simp [Rle, and_comm]
  refine ⟨?_, ?_⟩
  · rw [measure_congr hae_lt, ← Measure.map_apply_of_aemeasurable hT.aemeasurable hDlt,
      hT.map_eq, TauCeti.Probability.dirichletMeasure_of_pos (fun _ ↦ zero_lt_one),
      Measure.map_apply TauCeti.Probability.measurable_dirichletNormalize hDlt]
    change μ₁ (TauCeti.Probability.dirichletNormalize ⁻¹' Dlt) = _
    rw [hμ_lt]
    dsimp only [μ₁, proj]
    rw [hproj.measure_preimage hRlt.nullMeasurableSet,
      pi_expMeasure_apply_eq_lintegral hRlt, hinter_lt,
      lintegral_lowerBound_lt_eq_lintegral_lowerBound_le]
  · rw [measure_congr hae_le, ← Measure.map_apply_of_aemeasurable hT.aemeasurable hDle,
      hT.map_eq, TauCeti.Probability.dirichletMeasure_of_pos (fun _ ↦ zero_lt_one),
      Measure.map_apply TauCeti.Probability.measurable_dirichletNormalize hDle]
    change μ₁ (TauCeti.Probability.dirichletNormalize ⁻¹' Dle) = _
    rw [hμ_le]
    dsimp only [μ₁, proj]
    rw [hproj.measure_preimage hRle.nullMeasurableSet,
      pi_expMeasure_apply_eq_lintegral hRle, hinter_le]

/-- Main exponential-integral representation for `Polygon.CanFormPolygon`: for `2 ≤ k` and any `n`
independent unit-uniform stick lengths, the probability that no `k + 1` sticks can form a planar
`(k + 1)`-gon equals the Lebesgue integral of `exp (- ∑ i, x i)` over
`{x | (∀ i, 0 < x i) ∧ ∀ j, lowerBound k j x ≤ x j}`. -/
theorem prob_not_canFormPolygon_eq_lintegral {k n : ℕ} (hk : 2 ≤ k)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Fin n → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P {ω | ¬ Polygon.CanFormPolygon (k + 1) (fun i ↦ U i ω)} =
      ∫⁻ x : Fin n → ℝ in {x | (∀ i, 0 < x i) ∧ ∀ j : Fin n, lowerBound k j x ≤ x j},
        ENNReal.ofReal (Real.exp (- ∑ i, x i)) ∂volume := by
  by_cases hkn : k + 1 ≤ n
  · exact (prob_not_canForm_eq_lintegral_aux hk hkn hindep hlaw).1
  · have hnk : n ≤ k := by omega
    rw [prob_not_canFormPolygon_of_le hnk U]
    have hset : {x : Fin n → ℝ | (∀ i, 0 < x i) ∧ ∀ j : Fin n, lowerBound k j x ≤ x j} =
        Set.univ ∩ {x : Fin n → ℝ | ∀ i, 0 < x i} := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, mem_univ, true_and, and_iff_left_iff_imp]
      intro hx j
      rw [lowerBound_of_lt (by omega : j.1 < k)]
      exact (hx j).le
    rw [hset, ← pi_expMeasure_apply_eq_lintegral MeasurableSet.univ]
    have _ : ∀ _ : Fin n, IsProbabilityMeasure (expMeasure 1) :=
      fun _ ↦ isProbabilityMeasure_expMeasure one_pos
    exact measure_univ.symm

/-- Main exponential-integral representation for `Polygon.CanFormStrictPolygon`: for `2 ≤ k` and
any `n` independent unit-uniform stick lengths, the probability that no `k + 1` sticks can form a
strict planar `(k + 1)`-gon equals the same Lebesgue integral. -/
theorem prob_not_canFormStrictPolygon_eq_lintegral {k n : ℕ} (hk : 2 ≤ k)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Fin n → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P {ω | ¬ Polygon.CanFormStrictPolygon (k + 1) (fun i ↦ U i ω)} =
      ∫⁻ x : Fin n → ℝ in {x | (∀ i, 0 < x i) ∧ ∀ j : Fin n, lowerBound k j x ≤ x j},
        ENNReal.ofReal (Real.exp (- ∑ i, x i)) ∂volume := by
  by_cases hkn : k + 1 ≤ n
  · exact (prob_not_canForm_eq_lintegral_aux hk hkn hindep hlaw).2
  · have hnk : n ≤ k := by omega
    rw [prob_not_canFormStrictPolygon_of_le hnk U]
    have hset : {x : Fin n → ℝ | (∀ i, 0 < x i) ∧ ∀ j : Fin n, lowerBound k j x ≤ x j} =
        Set.univ ∩ {x : Fin n → ℝ | ∀ i, 0 < x i} := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, mem_univ, true_and, and_iff_left_iff_imp]
      intro hx j
      rw [lowerBound_of_lt (by omega : j.1 < k)]
      exact (hx j).le
    rw [hset, ← pi_expMeasure_apply_eq_lintegral MeasurableSet.univ]
    have _ : ∀ _ : Fin n, IsProbabilityMeasure (expMeasure 1) :=
      fun _ ↦ isProbabilityMeasure_expMeasure one_pos
    exact measure_univ.symm

/-- Weak and strict `(k + 1)`-gon avoidance have the exact same probability for independent
unit-uniform stick lengths (`k ≥ 2`). -/
theorem prob_not_canFormPolygon_eq_prob_not_canFormStrictPolygon {k n : ℕ} (hk : 2 ≤ k)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Fin n → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P {ω | ¬ Polygon.CanFormPolygon (k + 1) (fun i ↦ U i ω)} =
      P {ω | ¬ Polygon.CanFormStrictPolygon (k + 1) (fun i ↦ U i ω)} := by
  rw [prob_not_canFormPolygon_eq_lintegral hk hindep hlaw,
    prob_not_canFormStrictPolygon_eq_lintegral hk hindep hlaw]

end Papers.arxiv_2604_18073
