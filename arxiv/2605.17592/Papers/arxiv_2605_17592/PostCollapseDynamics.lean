module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Ordered POVMs and Residual
   Collapse", arXiv:2605.17592, https://arxiv.org/abs/2605.17592. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2605_17592.Defs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Iteration After Collapse and Universal Residual Allocation Polynomials

Formalization of Section 5 of James Tian, *Ordered POVMs and Residual Collapse*
(`arXiv:2605.17592`), describing the action of the iterated residual transform `Ψ^m` on a
collapsed discrete POVM `B = (B_0, B_1, …, B_esc)` with escape effect `E = B_esc`:

* Universal residual allocation polynomials `collapsePoly m j` (`p_{m,j}` for `m : ℕ`,
  `j : Fin (m + 1)`), their continuity, unit-interval mass conservation `∑ j, p_{m,j}(t) = t`,
  nonnegativity, and explicit closed forms for `j = 0` and `j = 1`.
* Non-orthogonality of distinct `collapsePoly m i` and `collapsePoly m j` with respect to any
  positive measure charging `(0, 1)` (`Remark 5.2`).
* Operator evaluation `Ψ^m(B) = (B_0, B_1, …, p_{m,0}(E), …, p_{m,m}(E))` via the continuous
  functional calculus of `E` (`prop:5-1`).
* Triviality of the fixed-point kernel `(1 - E).ker = ⊥`, strong convergence `p_{m,j}(E) → 0`
  (and operator-norm convergence in finite dimensions) as `m → ∞` for each fixed terminal index
  `j`, conservation of total terminal mass `∑ j, p_{m,j}(E) = E`, and normalization of the
  coordinatewise strong limit if and only if `E = 0` (`prop:5-3`).

## Main declarations

* `Papers.arxiv_2605_17592.collapsePoly`: universal residual allocation polynomials `p_{m,j}`.
* `Papers.arxiv_2605_17592.sum_collapsePoly_eq`,
  `Papers.arxiv_2605_17592.collapsePoly_nonneg`,
  `Papers.arxiv_2605_17592.collapsePoly_le_self`,
  `Papers.arxiv_2605_17592.collapsePoly_zero_idx`,
  `Papers.arxiv_2605_17592.collapsePoly_one_idx`,
  `Papers.arxiv_2605_17592.iteratedResidualTransformFromOmegaFin_collapsed_inl`,
  `Papers.arxiv_2605_17592.iteratedResidualTransformFromOmegaFin_collapsed_inr`:
  explicit recursion and functional-calculus decomposition of `Ψ^m(B)` (`prop:5-1`).
* `Papers.arxiv_2605_17592.collapsePoly_pos_of_mem_Ioo`,
  `Papers.arxiv_2605_17592.integral_collapsePoly_mul_ne_zero`,
  `Papers.arxiv_2605_17592.collapsePoly_not_orthogonal`: strict positivity on `(0, 1)` and
  non-orthogonality against measures charging `(0, 1)` (`Remark 5.2`).
* `Papers.arxiv_2605_17592.ker_one_sub_escape_eq_bot`,
  `Papers.arxiv_2605_17592.tendsto_collapsePoly_apply_zero`,
  `Papers.arxiv_2605_17592.tendsto_norm_collapsePoly_zero_of_finiteDimensional`,
  `Papers.arxiv_2605_17592.sum_cfc_collapsePoly_eq_escape`,
  `Papers.arxiv_2605_17592.hasSum_collapsed_nonEscape_eq_id_iff`:
  escape drift of terminal coordinates and normalization criterion (`prop:5-3`).

## Source correspondence

Cites `povm.tex` (`arXiv:2605.17592`):
* `prop:5-1`: `collapsePoly`, `continuous_collapsePoly`, `sum_collapsePoly_eq`,
  `collapsePoly_nonneg`, `collapsePoly_le_self`, `collapsePoly_zero_idx`,
  `collapsePoly_one_idx`, `iteratedResidualTransformFromOmegaFin_collapsed_inl`,
  `iteratedResidualTransformFromOmegaFin_collapsed_inr`, `sum_cfc_collapsePoly_eq_escape`.
* `Remark 5.2`: `collapsePoly_pos_of_mem_Ioo`, `lintegral_collapsePoly_mul_pos`,
  `integral_collapsePoly_mul_pos`, `integral_collapsePoly_mul_ne_zero`,
  `collapsePoly_not_orthogonal`.
* `prop:5-3`: `ker_one_sub_escape_eq_bot`, `tendsto_cfc_collapsePoly_apply_zero`,
  `tendsto_collapsePoly_apply_zero`,
  `tendsto_iteratedResidualTransformFromOmegaFin_collapsed_inr_zero`,
  `tendsto_norm_cfc_collapsePoly_zero_of_finiteDimensional`,
  `tendsto_norm_collapsePoly_zero_of_finiteDimensional`, `hasSum_collapsed_nonEscape_eq_id_iff`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2605_17592

section UniversalPolynomials

/-- The universal residual allocation polynomials `p_{m,j}(t)` (`m : ℕ`, `j : Fin (m + 1)`)
defined recursively by `p_{0,0}(t) = t`,
`p_{m+1,j}(t) = t (∏_{l < j} (1 - p_{m,l}(t))) p_{m,j}(t)` for `j < m + 1`, and
`p_{m+1,m+1}(t) = t ∏_{l = 0}^m (1 - p_{m,l}(t))`. -/
@[expose] def collapsePoly : (m : ℕ) → Fin (m + 1) → ℝ → ℝ
  | 0, _, t => t
  | m + 1, j, t =>
    if hj : j.1 < m + 1 then
      t * (∏ l ∈ Finset.univ.filter (fun l : Fin (m + 1) ↦ l.1 < j.1),
        (1 - collapsePoly m l t)) * collapsePoly m ⟨j.1, hj⟩ t
    else
      t * ∏ l : Fin (m + 1), (1 - collapsePoly m l t)

@[simp]
theorem collapsePoly_zero (t : ℝ) : collapsePoly 0 0 t = t :=
  rfl

theorem collapsePoly_zero_apply (j : Fin 1) (t : ℝ) : collapsePoly 0 j t = t :=
  rfl

theorem collapsePoly_succ_of_lt {m : ℕ} (j : Fin (m + 2)) (hj : j.1 < m + 1) (t : ℝ) :
    collapsePoly (m + 1) j t =
      t * (∏ l ∈ Finset.univ.filter (fun l : Fin (m + 1) ↦ l.1 < j.1),
        (1 - collapsePoly m l t)) * collapsePoly m ⟨j.1, hj⟩ t := by
  rw [collapsePoly]
  exact dite_eq_left hj

@[simp]
theorem collapsePoly_succ_castSucc (m : ℕ) (j : Fin (m + 1)) (t : ℝ) :
    collapsePoly (m + 1) (Fin.castSucc j) t =
      t * (∏ l ∈ Finset.univ.filter (fun l : Fin (m + 1) ↦ l.1 < j.1),
        (1 - collapsePoly m l t)) * collapsePoly m j t := by
  rw [collapsePoly]
  exact dite_eq_left j.2

@[simp]
theorem collapsePoly_succ_last (m : ℕ) (t : ℝ) :
    collapsePoly (m + 1) (Fin.last (m + 1)) t =
      t * ∏ l : Fin (m + 1), (1 - collapsePoly m l t) := by
  rw [collapsePoly]
  exact dite_eq_right fun h ↦ absurd h (Nat.lt_irrefl _)

/-- Each universal residual allocation polynomial `collapsePoly m j` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_collapsePoly (m : ℕ) (j : Fin (m + 1)) : Continuous (collapsePoly m j) := by
  induction m with
  | zero =>
    change Continuous (fun t : ℝ ↦ t)
    fun_prop
  | succ m ih =>
    by_cases hj : j.1 < m + 1
    · have heq : collapsePoly (m + 1) j = fun t : ℝ ↦
          t * (∏ l ∈ Finset.univ.filter (fun l : Fin (m + 1) ↦ l.1 < j.1),
            (1 - collapsePoly m l t)) * collapsePoly m ⟨j.1, hj⟩ t := by
        ext t
        exact collapsePoly_succ_of_lt j hj t
      rw [heq]
      fun_prop
    · have heq : collapsePoly (m + 1) j = fun t : ℝ ↦
          t * ∏ l : Fin (m + 1), (1 - collapsePoly m l t) := by
        ext t
        rw [collapsePoly]
        exact dite_eq_right fun h ↦ absurd h hj
      rw [heq]
      fun_prop

private def residualPoly (m k : ℕ) (t : ℝ) : ℝ :=
  t * ∏ l ∈ Finset.univ.filter (fun l : Fin (m + 1) ↦ l.1 < k), (1 - collapsePoly m l t)

private lemma residualPoly_zero (m : ℕ) (t : ℝ) : residualPoly m 0 t = t := by
  simp [residualPoly]

private lemma residualPoly_succ (m : ℕ) (j : Fin (m + 1)) (t : ℝ) :
    residualPoly m (j.1 + 1) t = residualPoly m j.1 t * (1 - collapsePoly m j t) := by
  have hfilter : Finset.univ.filter (fun l : Fin (m + 1) ↦ l.1 < j.1 + 1) =
      insert j (Finset.univ.filter (fun l : Fin (m + 1) ↦ l.1 < j.1)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : j ∉ Finset.univ.filter (fun l : Fin (m + 1) ↦ l.1 < j.1) := by
    simp
  simp only [residualPoly, hfilter, Finset.prod_insert hnotmem]
  ring

private lemma residualPoly_sub_succ (m : ℕ) (j : Fin (m + 1)) (t : ℝ) :
    residualPoly m j.1 t - residualPoly m (j.1 + 1) t =
      collapsePoly (m + 1) (Fin.castSucc j) t := by
  rw [residualPoly_succ, collapsePoly_succ_castSucc]
  simp only [residualPoly]
  ring

private lemma residualPoly_eq_last (m : ℕ) (t : ℝ) :
    residualPoly m (m + 1) t = collapsePoly (m + 1) (Fin.last (m + 1)) t := by
  have hfilter : Finset.univ.filter (fun l : Fin (m + 1) ↦ l.1 < m + 1) = Finset.univ :=
    Finset.filter_true_of_mem fun l _ ↦ l.2
  rw [residualPoly, hfilter, collapsePoly_succ_last]

/-- At every level `m : ℕ` and every `t : ℝ`, the polynomials `collapsePoly m j` sum to `t`. -/
theorem sum_collapsePoly_eq_all (m : ℕ) (t : ℝ) :
    ∑ j : Fin (m + 1), collapsePoly m j t = t := by
  induction m with
  | zero =>
    simp
  | succ m _ =>
    rw [Fin.sum_univ_castSucc, ← residualPoly_eq_last]
    have hsum_range : ∑ j : Fin (m + 1), collapsePoly (m + 1) (Fin.castSucc j) t =
        ∑ k ∈ Finset.range (m + 1), (residualPoly m k t - residualPoly m (k + 1) t) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (residualPoly_sub_succ m j t).symm
    rw [hsum_range, Finset.sum_range_sub' (fun k ↦ residualPoly m k t) (m + 1), residualPoly_zero]
    ring

/-- For `t ∈ [0, 1]`, `∑_{j=0}^m p_{m,j}(t) = t` (`prop:5-1`). -/
theorem sum_collapsePoly_eq (m : ℕ) {t : ℝ} (_ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ j : Fin (m + 1), collapsePoly m j t = t :=
  sum_collapsePoly_eq_all m t

/-- For `t ∈ [0, 1]`, every universal allocation polynomial satisfies `0 ≤ p_{m,j}(t)` and
`p_{m,j}(t) ≤ t` (`prop:5-1`). -/
theorem collapsePoly_nonneg_and_le_self (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∀ j : Fin (m + 1), 0 ≤ collapsePoly m j t ∧ collapsePoly m j t ≤ t := by
  induction m with
  | zero =>
    intro j
    exact ⟨ht.1, le_rfl⟩
  | succ m ih =>
    have hnonneg : ∀ j : Fin (m + 2), 0 ≤ collapsePoly (m + 1) j t := by
      intro j
      have hfactor : ∀ l : Fin (m + 1), 0 ≤ 1 - collapsePoly m l t := fun l ↦ by
        linarith [(ih l).2, ht.2]
      by_cases hj : j.1 < m + 1
      · rw [collapsePoly_succ_of_lt j hj]
        exact mul_nonneg (mul_nonneg ht.1 (Finset.prod_nonneg fun l _ ↦ hfactor l))
          (ih ⟨j.1, hj⟩).1
      · have hj_eq : j.1 = m + 1 := Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hj) j.2
        have hlast : j = Fin.last (m + 1) := Fin.ext hj_eq
        rw [hlast, collapsePoly_succ_last]
        exact mul_nonneg ht.1 (Finset.prod_nonneg fun l _ ↦ hfactor l)
    intro j
    refine ⟨hnonneg j, ?_⟩
    calc
      collapsePoly (m + 1) j t ≤ ∑ i : Fin (m + 2), collapsePoly (m + 1) i t :=
        Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ j)
      _ = t := sum_collapsePoly_eq_all (m + 1) t

theorem collapsePoly_nonneg (m : ℕ) (j : Fin (m + 1)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ collapsePoly m j t :=
  (collapsePoly_nonneg_and_le_self m ht j).1

theorem collapsePoly_le_self (m : ℕ) (j : Fin (m + 1)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    collapsePoly m j t ≤ t :=
  (collapsePoly_nonneg_and_le_self m ht j).2

theorem collapsePoly_le_one (m : ℕ) (j : Fin (m + 1)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    collapsePoly m j t ≤ 1 :=
  (collapsePoly_le_self m j ht).trans ht.2

/-- Explicit formula for the leading family (`j = 0`, corresponding to `p_{m,1}` in 1-based
indexing): `p_{m,0}(t) = t^{m+1}` (`prop:5-1`). -/
theorem collapsePoly_zero_idx (m : ℕ) (t : ℝ) :
    collapsePoly m ⟨0, Nat.zero_lt_succ m⟩ t = t ^ (m + 1) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hcast : (⟨0, Nat.zero_lt_succ (m + 1)⟩ : Fin (m + 2)) =
        Fin.castSucc ⟨0, Nat.zero_lt_succ m⟩ := rfl
    have hfilter : Finset.univ.filter (fun l : Fin (m + 1) ↦ l.1 < 0) = ∅ := by
      ext l
      simp
    rw [hcast, collapsePoly_succ_castSucc, hfilter, Finset.prod_empty, mul_one, ih, ← pow_succ']

/-- Explicit formula for the second family (`j = 1`, corresponding to `p_{m,2}` in 1-based
indexing): `p_{m,1}(t) = t^m ∏_{l=1}^m (1 - t^l)` for `m ≥ 1` (`prop:5-1`). -/
theorem collapsePoly_one_idx {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    collapsePoly m ⟨1, Nat.succ_lt_succ (Nat.zero_lt_of_ne_zero (by omega))⟩ t =
      t ^ m * ∏ l ∈ Finset.Icc 1 m, (1 - t ^ l) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hlast : (⟨1, by omega⟩ : Fin 2) = Fin.last 1 := rfl
    rw [hlast, collapsePoly_succ_last]
    simp [pow_one]
  | succ m hm ih =>
    have hcast : (⟨1, by omega⟩ : Fin (m + 2)) =
        Fin.castSucc ⟨1, Nat.succ_lt_succ (Nat.zero_lt_of_ne_zero (by omega))⟩ := rfl
    have hfilter : Finset.univ.filter (fun l : Fin (m + 1) ↦ l.1 < 1) =
        {⟨0, Nat.zero_lt_succ m⟩} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    have hprod_succ : ∏ l ∈ Finset.Icc 1 (m + 1), (1 - t ^ l) =
        (∏ l ∈ Finset.Icc 1 m, (1 - t ^ l)) * (1 - t ^ (m + 1)) := by
      have h1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext l
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [h1, Finset.prod_insert (by simp)]
      ring
    rw [hcast, collapsePoly_succ_castSucc, hfilter, Finset.prod_singleton,
      collapsePoly_zero_idx m t, ih]
    calc
      t * (1 - t ^ (m + 1)) * (t ^ m * ∏ l ∈ Finset.Icc 1 m, (1 - t ^ l)) =
          (t * t ^ m) * ((∏ l ∈ Finset.Icc 1 m, (1 - t ^ l)) * (1 - t ^ (m + 1))) := by ring
      _ = t ^ (m + 1) * ∏ l ∈ Finset.Icc 1 (m + 1), (1 - t ^ l) := by
        rw [← pow_succ', hprod_succ]

/-- Strict positivity `p_{m,j}(t) > 0` for all `t ∈ (0, 1)` (`Remark 5.2`). -/
theorem collapsePoly_pos_of_mem_Ioo (m : ℕ) (j : Fin (m + 1)) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < collapsePoly m j t := by
  have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
  induction m with
  | zero =>
    exact ht.1
  | succ m ih =>
    have hfactor : ∀ l : Fin (m + 1), 0 < 1 - collapsePoly m l t := fun l ↦ by
      linarith [collapsePoly_le_self m l ht_icc, ht.2]
    by_cases hj : j.1 < m + 1
    · rw [collapsePoly_succ_of_lt j hj]
      exact mul_pos (mul_pos ht.1 (Finset.prod_pos fun l _ ↦ hfactor l)) (ih ⟨j.1, hj⟩)
    · have hj_eq : j.1 = m + 1 := Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hj) j.2
      have hlast : j = Fin.last (m + 1) := Fin.ext hj_eq
      rw [hlast, collapsePoly_succ_last]
      exact mul_pos ht.1 (Finset.prod_pos fun l _ ↦ hfactor l)

/-- For any measure `μ` on `ℝ` assigning positive mass to `(0, 1)`, the lower Lebesgue integral
of `p_{m,i}(t) p_{m,j}(t)` over `(0, 1)` is strictly positive (`Remark 5.2`). -/
theorem lintegral_collapsePoly_mul_pos (μ : MeasureTheory.Measure ℝ)
    (hμ : 0 < μ (Set.Ioo (0 : ℝ) 1)) (m : ℕ) (i j : Fin (m + 1)) :
    0 < ∫⁻ t in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (collapsePoly m i t * collapsePoly m j t) ∂μ := by
  have hm : Measurable (ENNReal.ofReal ∘ (collapsePoly m i * collapsePoly m j)) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_collapsePoly m i).mul (continuous_collapsePoly m j)).measurable
  have hpos : 0 < ∫⁻ t in Set.Ioo (0 : ℝ) 1,
      (ENNReal.ofReal ∘ (collapsePoly m i * collapsePoly m j)) t ∂μ := by
    rw [MeasureTheory.setLIntegral_pos_iff hm]
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆
        Function.support (ENNReal.ofReal ∘ (collapsePoly m i * collapsePoly m j)) := by
      intro t ht
      rw [Function.mem_support, Function.comp_apply, Pi.mul_apply, ne_eq,
        ENNReal.ofReal_eq_zero, not_le]
      exact mul_pos (collapsePoly_pos_of_mem_Ioo m i ht) (collapsePoly_pos_of_mem_Ioo m j ht)
    rw [Set.inter_eq_right.mpr hsub]
    exact hμ
  simpa [Function.comp_def] using hpos

/-- For any measure `μ` on `ℝ` assigning finite positive mass to `(0, 1)`, the Bochner integral
of `p_{m,i}(t) p_{m,j}(t)` over `(0, 1)` is strictly positive (`Remark 5.2`). -/
theorem integral_collapsePoly_mul_pos (μ : MeasureTheory.Measure ℝ)
    (hμ : 0 < μ (Set.Ioo (0 : ℝ) 1)) (hfin : μ (Set.Ioo (0 : ℝ) 1) ≠ ⊤)
    (m : ℕ) (i j : Fin (m + 1)) :
    0 < ∫ t in Set.Ioo (0 : ℝ) 1, collapsePoly m i t * collapsePoly m j t ∂μ := by
  have hint : MeasureTheory.IntegrableOn
      (fun t ↦ collapsePoly m i t * collapsePoly m j t) (Set.Ioo (0 : ℝ) 1) μ := by
    refine MeasureTheory.IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hfin)
      (((continuous_collapsePoly m i).mul (continuous_collapsePoly m j)).aestronglyMeasurable)
      1 ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
    have h0 : 0 ≤ collapsePoly m i t * collapsePoly m j t :=
      mul_nonneg (collapsePoly_nonneg m i ht_icc) (collapsePoly_nonneg m j ht_icc)
    rw [Real.norm_of_nonneg h0]
    calc
      collapsePoly m i t * collapsePoly m j t ≤ 1 * collapsePoly m j t :=
        mul_le_mul_of_nonneg_right (collapsePoly_le_one m i ht_icc)
          (collapsePoly_nonneg m j ht_icc)
      _ = collapsePoly m j t := one_mul _
      _ ≤ 1 := collapsePoly_le_one m j ht_icc
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Set.Ioo (0 : ℝ) 1 ⊆
        Function.support (fun t ↦ collapsePoly m i t * collapsePoly m j t) := by
      intro t ht
      rw [Function.mem_support]
      exact ne_of_gt (mul_pos (collapsePoly_pos_of_mem_Ioo m i ht)
        (collapsePoly_pos_of_mem_Ioo m j ht))
    rw [Set.inter_eq_right.mpr hsub]
    exact hμ
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
    exact le_of_lt (mul_pos (collapsePoly_pos_of_mem_Ioo m i ht)
      (collapsePoly_pos_of_mem_Ioo m j ht))
  · exact hint

/-- Distinct universal allocation polynomials `p_{m,i}` and `p_{m,j}` (`i ≠ j`) are not
orthogonal on `(0, 1)` with respect to any positive measure having finite positive mass in
`(0, 1)` (`Remark 5.2`). -/
theorem integral_collapsePoly_mul_ne_zero (μ : MeasureTheory.Measure ℝ)
    (hμ : 0 < μ (Set.Ioo (0 : ℝ) 1)) (hfin : μ (Set.Ioo (0 : ℝ) 1) ≠ ⊤)
    (m : ℕ) {i j : Fin (m + 1)} (_hij : i ≠ j) :
    (∫ t in Set.Ioo (0 : ℝ) 1, collapsePoly m i t * collapsePoly m j t ∂μ) ≠ 0 :=
  ne_of_gt (integral_collapsePoly_mul_pos μ hμ hfin m i j)

/-- Distinct universal allocation polynomials `p_{m,i}` and `p_{m,j}` (`i ≠ j`) are not
orthogonal on `(0, 1)` with respect to any finite positive measure charging `(0, 1)`
(`Remark 5.2`). -/
theorem collapsePoly_not_orthogonal (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ]
    (hμ : 0 < μ (Set.Ioo (0 : ℝ) 1)) (m : ℕ) {i j : Fin (m + 1)} (hij : i ≠ j) :
    (∫ t in Set.Ioo (0 : ℝ) 1, collapsePoly m i t * collapsePoly m j t ∂μ) ≠ 0 :=
  integral_collapsePoly_mul_ne_zero μ hμ (MeasureTheory.measure_ne_top μ _) m hij

/-- Decay bound `p_{j+m, j}(t) ≤ t^{m+1}` for `t ∈ [0, 1]` (`prop:5-3`). -/
theorem collapsePoly_add_le_pow (j m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    collapsePoly (j + m) ⟨j, by omega⟩ t ≤ t ^ (m + 1) := by
  induction m with
  | zero =>
    simpa [pow_one] using collapsePoly_le_self j ⟨j, Nat.lt_succ_self j⟩ ht
  | succ m ih =>
    change collapsePoly ((j + m) + 1) (Fin.castSucc ⟨j, by omega⟩) t ≤ t ^ ((m + 1) + 1)
    rw [collapsePoly_succ_castSucc]
    have hprod_le : (∏ l ∈ Finset.univ.filter (fun l : Fin (j + m + 1) ↦ l.1 < j),
        (1 - collapsePoly (j + m) l t)) ≤ 1 := by
      have hterm : ∀ l : Fin (j + m + 1),
          0 ≤ 1 - collapsePoly (j + m) l t ∧ 1 - collapsePoly (j + m) l t ≤ 1 := fun l ↦
        ⟨by linarith [collapsePoly_le_self (j + m) l ht, ht.2],
         by linarith [collapsePoly_nonneg (j + m) l ht]⟩
      set s := Finset.univ.filter (fun l : Fin (j + m + 1) ↦ l.1 < j)
      have hprod_bounds : 0 ≤ ∏ l ∈ s, (1 - collapsePoly (j + m) l t) ∧
          ∏ l ∈ s, (1 - collapsePoly (j + m) l t) ≤ 1 := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          refine ⟨mul_nonneg (hterm a).1 ih.1, ?_⟩
          calc
            (1 - collapsePoly (j + m) a t) * ∏ l ∈ s, (1 - collapsePoly (j + m) l t) ≤
                1 * ∏ l ∈ s, (1 - collapsePoly (j + m) l t) :=
              mul_le_mul_of_nonneg_right (hterm a).2 ih.1
            _ = ∏ l ∈ s, (1 - collapsePoly (j + m) l t) := one_mul _
            _ ≤ 1 := ih.2
      exact hprod_bounds.2
    have hnonneg_j : 0 ≤ collapsePoly (j + m) ⟨j, by omega⟩ t :=
      collapsePoly_nonneg (j + m) ⟨j, by omega⟩ ht
    calc
      t * (∏ l ∈ Finset.univ.filter (fun l : Fin (j + m + 1) ↦ l.1 < j),
            (1 - collapsePoly (j + m) l t)) *
          collapsePoly (j + m) ⟨j, by omega⟩ t ≤
          t * 1 * collapsePoly (j + m) ⟨j, by omega⟩ t := by
        gcongr
        exact ht.1
      _ = t * collapsePoly (j + m) ⟨j, by omega⟩ t := by ring
      _ ≤ t * t ^ (m + 1) := mul_le_mul_of_nonneg_left ih ht.1
      _ = t ^ ((m + 1) + 1) := (pow_succ' t (m + 1)).symm

/-- Decay bound `p_{m, j}(t) ≤ t^{m - j + 1}` for `m ≥ j` and `t ∈ [0, 1]` (`prop:5-3`). -/
theorem collapsePoly_le_pow_sub {m j : ℕ} (hjm : j ≤ m) (hj : j < m + 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    collapsePoly m ⟨j, hj⟩ t ≤ t ^ (m - j + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjm
  have hsub : j + k - j + 1 = k + 1 := by omega
  rw [hsub]
  exact collapsePoly_add_le_pow j k ht

end UniversalPolynomials

section OperatorIteration

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma spectrum_subset_Icc_of_isPositiveContraction [CompleteSpace H] {E : H →L[ℂ] H}
    (hE : IsPositiveContraction E) :
    spectrum ℝ E ⊆ Set.Icc (0 : ℝ) 1 := by
  intro t ht
  refine ⟨spectrum_nonneg_of_nonneg hE.nonneg ht, ?_⟩
  have hnorm_t : ‖t‖ ≤ ‖E‖ * ‖(1 : H →L[ℂ] H)‖ := spectrum.norm_le_norm_mul_of_mem ht
  have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 :=
    (1 : H →L[ℂ] H).opNorm_le_bound zero_le_one fun x ↦ by simp
  have habs : |t| ≤ 1 := by
    calc
      |t| = ‖t‖ := (Real.norm_eq_abs t).symm
      _ ≤ ‖E‖ * ‖(1 : H →L[ℂ] H)‖ := hnorm_t
      _ ≤ 1 * 1 := mul_le_mul hE.norm_le_one h1 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact (abs_le.mp habs).2

private lemma commute_sqrt_of_commute [CompleteSpace H] {R T : H →L[ℂ] H} (hcomm : Commute R T) :
    Commute (CFC.sqrt R) T := by
  simpa [CFC.sqrt_eq_cfc] using hcomm.cfc_nnreal NNReal.sqrt

private lemma residualSeq_of_pairwise_orth [CompleteSpace H] {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (horth : ∀ i j : ℕ, i ≠ j → A i * A j = 0) (k : ℕ) :
    residualSeq A k = 1 - ∑ n ∈ Finset.range k, A n ∧
      ∀ m : ℕ, k ≤ m → residualSeq A k * A m = A m := by
  induction k with
  | zero =>
    exact ⟨by simp, fun m _ ↦ one_mul (A m)⟩
  | succ k ih =>
    rcases ih with ⟨hRk_eq, hRk_mul⟩
    have hRk_Ak : residualSeq A k * A k = A k := hRk_mul k le_rfl
    have hcomm_Ak : Commute (residualSeq A k) (A k) := by
      have hRk_sa : IsSelfAdjoint (residualSeq A k) :=
        (isPositiveContraction_residualSeq hA k).isSelfAdjoint
      have hAk_sa : IsSelfAdjoint (A k) := (hA k).isSelfAdjoint
      have hstar := congrArg star hRk_Ak
      rw [star_mul, hRk_sa.star_eq, hAk_sa.star_eq] at hstar
      exact hRk_Ak.trans hstar.symm
    have hcomm_sub : Commute (residualSeq A k) (1 - A k) :=
      (Commute.one_right _).sub_right hcomm_Ak
    have hcomm_sqrt : Commute (CFC.sqrt (residualSeq A k)) (1 - A k) :=
      commute_sqrt_of_commute hcomm_sub
    have hRk1 : residualSeq A (k + 1) = residualSeq A k - A k := by
      calc
        residualSeq A (k + 1) =
            (CFC.sqrt (residualSeq A k) * (1 - A k)) * CFC.sqrt (residualSeq A k) := rfl
        _ = ((1 - A k) * CFC.sqrt (residualSeq A k)) * CFC.sqrt (residualSeq A k) := by
          rw [hcomm_sqrt.eq]
        _ = (1 - A k) * (CFC.sqrt (residualSeq A k) * CFC.sqrt (residualSeq A k)) :=
          mul_assoc _ _ _
        _ = (1 - A k) * residualSeq A k := by
          rw [CFC.sqrt_mul_sqrt_self _ (isPositiveContraction_residualSeq hA k).nonneg]
        _ = residualSeq A k * (1 - A k) := hcomm_sub.symm.eq
        _ = residualSeq A k - residualSeq A k * A k := mul_sub _ _ _
        _ = residualSeq A k - A k := by rw [hRk_Ak]
    refine ⟨?_, ?_⟩
    · rw [hRk1, hRk_eq, Finset.sum_range_succ]
      abel
    · intro m hm
      rw [hRk1, sub_mul, hRk_mul m (Nat.le_of_succ_le hm),
        horth k m (by omega), sub_zero]

private lemma extractedSeq_of_pairwise_orth [CompleteSpace H] {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n))
    (horth : ∀ i j : ℕ, i ≠ j → A i * A j = 0) (k : ℕ) :
    extractedSeq A k = A k := by
  have hRk_Ak : residualSeq A k * A k = A k :=
    (residualSeq_of_pairwise_orth hA horth k).2 k le_rfl
  have hcomm_Ak : Commute (residualSeq A k) (A k) := by
    have hRk_sa : IsSelfAdjoint (residualSeq A k) :=
      (isPositiveContraction_residualSeq hA k).isSelfAdjoint
    have hAk_sa : IsSelfAdjoint (A k) := (hA k).isSelfAdjoint
    have hstar := congrArg star hRk_Ak
    rw [star_mul, hRk_sa.star_eq, hAk_sa.star_eq] at hstar
    exact hRk_Ak.trans hstar.symm
  have hcomm_sqrt : Commute (CFC.sqrt (residualSeq A k)) (A k) :=
    commute_sqrt_of_commute hcomm_Ak
  calc
    extractedSeq A k =
        (CFC.sqrt (residualSeq A k) * A k) * CFC.sqrt (residualSeq A k) := rfl
    _ = (A k * CFC.sqrt (residualSeq A k)) * CFC.sqrt (residualSeq A k) := by
      rw [hcomm_sqrt.eq]
    _ = A k * (CFC.sqrt (residualSeq A k) * CFC.sqrt (residualSeq A k)) :=
      mul_assoc _ _ _
    _ = A k * residualSeq A k := by
      rw [CFC.sqrt_mul_sqrt_self _ (isPositiveContraction_residualSeq hA k).nonneg]
    _ = residualSeq A k * A k := hcomm_Ak.symm.eq
    _ = A k := hRk_Ak

private lemma hasSum_inl_sub_inr_zero (B : DiscretePOVM (ℕ ⊕ Fin 1) H) (x : H) :
    HasSum (fun k : ℕ ↦ B.effects (Sum.inl k) x) (x - B.effects (Sum.inr 0) x) := by
  let g : ℕ ⊕ Fin 1 → H := fun idx ↦ B.effects idx x
  let g_inr : ℕ ⊕ Fin 1 → H := Sum.elim (fun _ ↦ (0 : H)) (fun i ↦ g (Sum.inr i))
  have h_inr_fin : HasSum (fun i : Fin 1 ↦ g (Sum.inr i)) (g (Sum.inr 0)) :=
    hasSum_unique _
  have h_inr : HasSum g_inr (g (Sum.inr 0)) := by
    refine (Function.Injective.hasSum_iff Sum.inr_injective ?_).mp h_inr_fin
    rintro (k | i) hne
    · rfl
    · exact (hne ⟨i, rfl⟩).elim
  have h_sub : HasSum (fun idx : ℕ ⊕ Fin 1 ↦ g idx - g_inr idx) (x - g (Sum.inr 0)) :=
    (B.hasSum_id x).sub h_inr
  have h_eq : (fun idx : ℕ ⊕ Fin 1 ↦ g idx - g_inr idx) =
      Sum.elim (fun k : ℕ ↦ g (Sum.inl k)) (fun _ : Fin 1 ↦ (0 : H)) := by
    ext (k | i) <;> simp [g_inr]
  rw [h_eq] at h_sub
  refine (Function.Injective.hasSum_iff Sum.inl_injective ?_).mpr h_sub
  rintro (k | i) hne
  · exact (hne ⟨k, rfl⟩).elim
  · rfl

variable [CompleteSpace H]

private lemma residualLimit_collapsed_eq_escape {B : DiscretePOVM (ℕ ⊕ Fin 1) H}
    (hB : IsCollapsedPOVM B) :
    residualLimit (fun k ↦ B.effects (Sum.inl k))
      (fun k ↦ B.isPositiveContraction (Sum.inl k)) = B.effects (Sum.inr 0) := by
  let B_inl : ℕ → (H →L[ℂ] H) := fun k ↦ B.effects (Sum.inl k)
  let hB_inl : ∀ k, IsPositiveContraction (B_inl k) := fun k ↦ B.isPositiveContraction (Sum.inl k)
  have horth : ∀ i j : ℕ, i ≠ j → B_inl i * B_inl j = 0 := ((isCollapsedPOVM_iff B).mp hB).1
  apply ContinuousLinearMap.ext
  intro x
  have h1 : HasSum (fun k : ℕ ↦ B_inl k x) (x - residualLimit B_inl hB_inl x) := by
    have hs := hasSum_extractedSeq_sub_residualLimit hB_inl x
    have heq : (fun k : ℕ ↦ extractedSeq B_inl k x) = fun k ↦ B_inl k x := by
      ext k
      rw [extractedSeq_of_pairwise_orth hB_inl horth k]
    rwa [heq] at hs
  have h2 : HasSum (fun k : ℕ ↦ B_inl k x) (x - B.effects (Sum.inr 0) x) :=
    hasSum_inl_sub_inr_zero B x
  have hdiff := h1.unique h2
  exact sub_right_inj.mp hdiff

private lemma finiteResidual_cfc_collapsePoly {E : H →L[ℂ] H} (hE : IsPositiveContraction E)
    (m : ℕ) (C : ℕ → (H →L[ℂ] H))
    (hC : ∀ k : ℕ, (hk : k < m + 1) → C k = cfc (collapsePoly m ⟨k, hk⟩) E)
    {l : ℕ} (hl : l ≤ m + 1) :
    finiteResidual E C l =
      cfc (fun t : ℝ ↦
        t * ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < l), (1 - collapsePoly m i t))
        E := by
  have hEsa : IsSelfAdjoint E := hE.isSelfAdjoint
  have hspec : spectrum ℝ E ⊆ Set.Icc (0 : ℝ) 1 := spectrum_subset_Icc_of_isPositiveContraction hE
  induction l with
  | zero =>
    have hfilter : Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < 0) = ∅ := by
      ext i
      simp
    simp only [finiteResidual_zero, hfilter, Finset.prod_empty, mul_one]
    exact (cfc_id' ℝ E hEsa).symm
  | succ l ih =>
    have hl_lt : l < m + 1 := Nat.lt_of_succ_le hl
    set g : ℝ → ℝ := fun t ↦
      t * ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < l), (1 - collapsePoly m i t)
    have hg_cont : Continuous g := by
      dsimp [g]
      fun_prop
    have hg_nonneg_spec : ∀ t ∈ spectrum ℝ E, 0 ≤ g t := by
      intro t ht
      have ht_icc := hspec ht
      refine mul_nonneg ht_icc.1 (Finset.prod_nonneg fun i _ ↦ ?_)
      linarith [collapsePoly_le_self m i ht_icc, ht_icc.2]
    have hRl_nonneg : 0 ≤ finiteResidual E C l := by
      rw [ih (Nat.le_of_succ_le hl)]
      exact cfc_nonneg hg_nonneg_spec
    have hCl : C l = cfc (collapsePoly m ⟨l, hl_lt⟩) E := hC l hl_lt
    have hcomm : Commute (finiteResidual E C l) (1 - C l) := by
      rw [ih (Nat.le_of_succ_le hl), hCl]
      have hcomm1 : Commute E (cfc (collapsePoly m ⟨l, hl_lt⟩) E) :=
        (Commute.cfc_real (Commute.refl E) (collapsePoly m ⟨l, hl_lt⟩)).symm
      have hcomm2 : Commute (cfc g E) (cfc (collapsePoly m ⟨l, hl_lt⟩) E) :=
        Commute.cfc_real hcomm1 g
      exact (Commute.one_right _).sub_right hcomm2
    have hcomm_sqrt : Commute (CFC.sqrt (finiteResidual E C l)) (1 - C l) :=
      commute_sqrt_of_commute hcomm
    have hsub_cfc : 1 - C l = cfc (fun t : ℝ ↦ 1 - collapsePoly m ⟨l, hl_lt⟩ t) E := by
      rw [hCl, ← cfc_one (R := ℝ) (a := E) hEsa]
      exact (cfc_sub (1 : ℝ → ℝ) (collapsePoly m ⟨l, hl_lt⟩) E continuous_const.continuousOn
        (continuous_collapsePoly m ⟨l, hl_lt⟩).continuousOn).symm
    have hstep : finiteResidual E C (l + 1) =
        cfc (fun t : ℝ ↦ 1 - collapsePoly m ⟨l, hl_lt⟩ t) E * cfc g E := by
      calc
        finiteResidual E C (l + 1) =
            (CFC.sqrt (finiteResidual E C l) * (1 - C l)) * CFC.sqrt (finiteResidual E C l) := rfl
        _ = ((1 - C l) * CFC.sqrt (finiteResidual E C l)) * CFC.sqrt (finiteResidual E C l) := by
          rw [hcomm_sqrt.eq]
        _ = (1 - C l) * (CFC.sqrt (finiteResidual E C l) * CFC.sqrt (finiteResidual E C l)) :=
          mul_assoc _ _ _
        _ = (1 - C l) * finiteResidual E C l := by
          rw [CFC.sqrt_mul_sqrt_self _ hRl_nonneg]
        _ = cfc (fun t : ℝ ↦ 1 - collapsePoly m ⟨l, hl_lt⟩ t) E * cfc g E := by
          rw [hsub_cfc, ih (Nat.le_of_succ_le hl)]
    rw [hstep, ← cfc_mul (fun t : ℝ ↦ 1 - collapsePoly m ⟨l, hl_lt⟩ t) g E
      (continuous_const.sub (continuous_collapsePoly m ⟨l, hl_lt⟩)).continuousOn
      hg_cont.continuousOn]
    congr 1
    ext t
    have hfilter : Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < l + 1) =
        insert ⟨l, hl_lt⟩ (Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < l)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨l, hl_lt⟩ : Fin (m + 1)) ∉
        Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < l) := by
      simp
    simp only [g, hfilter, Finset.prod_insert hnotmem]
    ring

private lemma finiteExtracted_cfc_collapsePoly {E : H →L[ℂ] H} (hE : IsPositiveContraction E)
    (m : ℕ) (C : ℕ → (H →L[ℂ] H))
    (hC : ∀ k : ℕ, (hk : k < m + 1) → C k = cfc (collapsePoly m ⟨k, hk⟩) E)
    {l : ℕ} (hl : l < m + 1) :
    finiteExtracted E C l = cfc (collapsePoly (m + 1) ⟨l, Nat.lt_succ_of_lt hl⟩) E := by
  have hspec : spectrum ℝ E ⊆ Set.Icc (0 : ℝ) 1 := spectrum_subset_Icc_of_isPositiveContraction hE
  set g : ℝ → ℝ := fun t ↦
    t * ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < l), (1 - collapsePoly m i t)
  have hg_cont : Continuous g := by
    dsimp [g]
    fun_prop
  have hg_nonneg_spec : ∀ t ∈ spectrum ℝ E, 0 ≤ g t := by
    intro t ht
    have ht_icc := hspec ht
    refine mul_nonneg ht_icc.1 (Finset.prod_nonneg fun i _ ↦ ?_)
    linarith [collapsePoly_le_self m i ht_icc, ht_icc.2]
  have hRl_eq : finiteResidual E C l = cfc g E :=
    finiteResidual_cfc_collapsePoly hE m C hC (Nat.le_of_lt hl)
  have hRl_nonneg : 0 ≤ finiteResidual E C l := by
    rw [hRl_eq]
    exact cfc_nonneg hg_nonneg_spec
  have hCl : C l = cfc (collapsePoly m ⟨l, hl⟩) E := hC l hl
  have hcomm : Commute (finiteResidual E C l) (C l) := by
    rw [hRl_eq, hCl]
    have hcomm1 : Commute E (cfc (collapsePoly m ⟨l, hl⟩) E) :=
      (Commute.cfc_real (Commute.refl E) (collapsePoly m ⟨l, hl⟩)).symm
    exact Commute.cfc_real hcomm1 g
  have hcomm_sqrt : Commute (CFC.sqrt (finiteResidual E C l)) (C l) :=
    commute_sqrt_of_commute hcomm
  have hstep : finiteExtracted E C l = cfc (collapsePoly m ⟨l, hl⟩) E * cfc g E := by
    calc
      finiteExtracted E C l =
          (CFC.sqrt (finiteResidual E C l) * C l) * CFC.sqrt (finiteResidual E C l) := rfl
      _ = (C l * CFC.sqrt (finiteResidual E C l)) * CFC.sqrt (finiteResidual E C l) := by
        rw [hcomm_sqrt.eq]
      _ = C l * (CFC.sqrt (finiteResidual E C l) * CFC.sqrt (finiteResidual E C l)) :=
        mul_assoc _ _ _
      _ = C l * finiteResidual E C l := by
        rw [CFC.sqrt_mul_sqrt_self _ hRl_nonneg]
      _ = cfc (collapsePoly m ⟨l, hl⟩) E * cfc g E := by
        rw [hCl, hRl_eq]
  rw [hstep, ← cfc_mul (collapsePoly m ⟨l, hl⟩) g E
    (continuous_collapsePoly m ⟨l, hl⟩).continuousOn hg_cont.continuousOn]
  congr 1
  ext t
  rw [collapsePoly_succ_of_lt ⟨l, Nat.lt_succ_of_lt hl⟩ hl t]
  dsimp [g]
  ring

/-- Joint inductive characterization of `iteratedResidualTransformFromOmegaFin B m` for a
collapsed POVM `B` (`prop:5-1`). -/
private theorem iteratedResidualTransformFromOmegaFin_collapsed_aux
    {B : DiscretePOVM (ℕ ⊕ Fin 1) H} (hB : IsCollapsedPOVM B) (m : ℕ) :
    (∀ k : ℕ, (iteratedResidualTransformFromOmegaFin B m).effects (Sum.inl k) =
      B.effects (Sum.inl k)) ∧
    (∀ j : Fin (1 + m), (iteratedResidualTransformFromOmegaFin B m).effects (Sum.inr j) =
      cfc (collapsePoly m ⟨j.1, by omega⟩) (B.effects (Sum.inr 0))) := by
  let E : H →L[ℂ] H := B.effects (Sum.inr 0)
  have hE : IsPositiveContraction E := B.isPositiveContraction (Sum.inr 0)
  have hEsa : IsSelfAdjoint E := hE.isSelfAdjoint
  have horth : ∀ i j : ℕ, i ≠ j → B.effects (Sum.inl i) * B.effects (Sum.inl j) = 0 :=
    ((isCollapsedPOVM_iff B).mp hB).1
  induction m with
  | zero =>
    refine ⟨fun _ ↦ rfl, fun j ↦ ?_⟩
    have hj_eq : j.1 = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp j.2)
    have hj0 : j = 0 := Fin.ext hj_eq
    have hp0 : collapsePoly 0 ⟨j.1, by omega⟩ = id := by
      ext t
      rfl
    rw [iteratedResidualTransformFromOmegaFin_zero, hp0, cfc_id ℝ E hEsa, hj0]
  | succ m ih =>
    rcases ih with ⟨ih_inl, ih_inr⟩
    set Bm := iteratedResidualTransformFromOmegaFin B m
    have hBm_inl_eq : (fun k : ℕ ↦ Bm.effects (Sum.inl k)) = fun k ↦ B.effects (Sum.inl k) :=
      funext ih_inl
    refine ⟨?_, ?_⟩
    · intro k
      rw [iteratedResidualTransformFromOmegaFin_succ, residualTransformOmegaFin_effects_inl]
      have hsub : extractedSeq (fun n ↦ Bm.effects (Sum.inl n)) k =
          extractedSeq (fun n ↦ B.effects (Sum.inl n)) k := by
        simp [hBm_inl_eq]
      rw [hsub]
      exact extractedSeq_of_pairwise_orth (fun n ↦ B.isPositiveContraction (Sum.inl n)) horth k
    · intro j
      have hR_omega : residualLimit (fun k ↦ Bm.effects (Sum.inl k))
          (fun k ↦ Bm.isPositiveContraction (Sum.inl k)) = E := by
        have hlim_eq : residualLimit (fun k ↦ Bm.effects (Sum.inl k))
            (fun k ↦ Bm.isPositiveContraction (Sum.inl k)) =
            residualLimit (fun k ↦ B.effects (Sum.inl k))
              (fun k ↦ B.isPositiveContraction (Sum.inl k)) := by
          apply ContinuousLinearMap.ext
          intro x
          have h1 := tendsto_residualSeq_residualLimit
            (fun k ↦ Bm.isPositiveContraction (Sum.inl k)) x
          have h2 := tendsto_residualSeq_residualLimit
            (fun k ↦ B.isPositiveContraction (Sum.inl k)) x
          have hseq : (fun n : ℕ ↦ residualSeq (fun k ↦ Bm.effects (Sum.inl k)) n x) =
              fun n ↦ residualSeq (fun k ↦ B.effects (Sum.inl k)) n x := by
            simp [hBm_inl_eq]
          rw [hseq] at h1
          exact tendsto_nhds_unique h1 h2
        rw [hlim_eq]
        exact residualLimit_collapsed_eq_escape hB
      let C : ℕ → (H →L[ℂ] H) := fun k ↦
        if hk : k < 1 + m then Bm.effects (Sum.inr ⟨k, hk⟩) else 0
      have hC : ∀ k : ℕ, (hk : k < m + 1) → C k = cfc (collapsePoly m ⟨k, hk⟩) E := by
        intro k hk
        have hk' : k < 1 + m := by omega
        simp only [C, hk', ↓reduceDIte]
        exact ih_inr ⟨k, hk'⟩
      rw [iteratedResidualTransformFromOmegaFin_succ]
      change (if hj : j.1 < 1 + m then
        finiteExtracted
          (residualLimit (fun k ↦ Bm.effects (Sum.inl k))
            fun k ↦ Bm.isPositiveContraction (Sum.inl k))
          C j.1
        else
        finiteResidual
          (residualLimit (fun k ↦ Bm.effects (Sum.inl k))
            fun k ↦ Bm.isPositiveContraction (Sum.inl k))
          C (1 + m)) = cfc (collapsePoly (m + 1) ⟨j.1, by omega⟩) E
      rw [hR_omega]
      split_ifs with hj
      · have hj' : j.1 < m + 1 := by omega
        exact finiteExtracted_cfc_collapsePoly hE m C hC hj'
      · have hj_eq : j.1 = m + 1 := by omega
        have h1m : 1 + m = m + 1 := Nat.add_comm 1 m
        rw [h1m, finiteResidual_cfc_collapsePoly hE m C hC le_rfl]
        congr 1
        ext t
        have hlast : (⟨j.1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := Fin.ext hj_eq
        have hfilter : Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < m + 1) = Finset.univ :=
          Finset.filter_true_of_mem fun i _ ↦ i.2
        rw [hlast, collapsePoly_succ_last, hfilter]

/-- Under iterated residual transforms `Ψ^m`, the non-escape coordinates of a collapsed POVM `B`
remain fixed (`prop:5-1`). -/
theorem iteratedResidualTransformFromOmegaFin_collapsed_inl
    {B : DiscretePOVM (ℕ ⊕ Fin 1) H} (hB : IsCollapsedPOVM B) (m k : ℕ) :
    (iteratedResidualTransformFromOmegaFin B m).effects (Sum.inl k) = B.effects (Sum.inl k) :=
  (iteratedResidualTransformFromOmegaFin_collapsed_aux hB m).1 k

/-- Under iterated residual transforms `Ψ^m`, the `j`-th terminal coordinate (`j : Fin (1 + m)`)
of a collapsed POVM `B` is `cfc (collapsePoly m ⟨j.1, _⟩) E`, where `E = B.effects (Sum.inr 0)`
(`prop:5-1`). -/
theorem iteratedResidualTransformFromOmegaFin_collapsed_inr
    {B : DiscretePOVM (ℕ ⊕ Fin 1) H} (hB : IsCollapsedPOVM B) (m : ℕ) (j : Fin (1 + m)) :
    (iteratedResidualTransformFromOmegaFin B m).effects (Sum.inr j) =
      cfc (collapsePoly m ⟨j.1, by omega⟩) (B.effects (Sum.inr 0)) :=
  (iteratedResidualTransformFromOmegaFin_collapsed_aux hB m).2 j

/-- Variant of `iteratedResidualTransformFromOmegaFin_collapsed_inr` indexed directly by
`j : Fin (m + 1)` (`prop:5-1`). -/
theorem iteratedResidualTransformFromOmegaFin_collapsed_inr_succ
    {B : DiscretePOVM (ℕ ⊕ Fin 1) H} (hB : IsCollapsedPOVM B) (m : ℕ) (j : Fin (m + 1)) :
    (iteratedResidualTransformFromOmegaFin B m).effects (Sum.inr ⟨j.1, by omega⟩) =
      cfc (collapsePoly m j) (B.effects (Sum.inr 0)) :=
  iteratedResidualTransformFromOmegaFin_collapsed_inr hB m ⟨j.1, by omega⟩

/-- Each polynomial functional calculus operator `cfc (collapsePoly m j) E` of a positive
contraction `E` is positive (`prop:5-1`). -/
theorem cfc_collapsePoly_nonneg {E : H →L[ℂ] H} (hE : IsPositiveContraction E)
    (m : ℕ) (j : Fin (m + 1)) :
    0 ≤ cfc (collapsePoly m j) E := by
  have hspec := spectrum_subset_Icc_of_isPositiveContraction hE
  exact cfc_nonneg fun t ht ↦ collapsePoly_nonneg m j (hspec ht)

/-- For any positive contraction `E` (in particular `E = B.effects (Sum.inr 0)`), the terminal
effects `cfc (collapsePoly m j) E` sum to `E` (`prop:5-1`, `prop:5-3`). -/
theorem sum_cfc_collapsePoly_eq_escape {E : H →L[ℂ] H} (hE : IsPositiveContraction E) (m : ℕ) :
    ∑ j : Fin (m + 1), cfc (collapsePoly m j) E = E := by
  have hsum_fn : (∑ j : Fin (m + 1), collapsePoly m j) = fun t : ℝ ↦ t := by
    ext t
    simp only [Finset.sum_apply]
    exact sum_collapsePoly_eq_all m t
  calc
    ∑ j : Fin (m + 1), cfc (collapsePoly m j) E =
        cfc (∑ j : Fin (m + 1), collapsePoly m j) E :=
      (cfc_sum_univ (fun j ↦ collapsePoly m j) E).symm
    _ = cfc (fun t : ℝ ↦ t) E := by rw [hsum_fn]
    _ = E := cfc_id' ℝ E hE.isSelfAdjoint

end OperatorIteration

section EscapeDrift

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma apply_eq_zero_of_nonneg_of_inner_eq_zero [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : 0 ≤ T) {x : H} (hx : ⟪x, T x⟫_ℂ = 0) : T x = 0 := by
  set R := CFC.sqrt T
  have hR0 : 0 ≤ R := CFC.sqrt_nonneg T
  have hRsa0 : IsSelfAdjoint R :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hR0).isSelfAdjoint
  have hRsa : R.adjoint = R := hRsa0
  have hRR : R * R = T := CFC.sqrt_mul_sqrt_self T hT
  have hRx_inner : ⟪R x, R x⟫_ℂ = 0 := by
    calc
      ⟪R x, R x⟫_ℂ = ⟪R.adjoint (R x), x⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left R x (R x)).symm
      _ = ⟪R (R x), x⟫_ℂ := by rw [hRsa]
      _ = ⟪T x, x⟫_ℂ := by rw [← hRR]; rfl
      _ = starRingEnd ℂ ⟪x, T x⟫_ℂ := (inner_conj_symm (T x) x).symm
      _ = 0 := by rw [hx, map_zero]
  have hRx0 : R x = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp hRx_inner
  calc
    T x = R (R x) := by rw [← hRR]; rfl
    _ = 0 := by rw [hRx0, map_zero]

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun n : ℕ ↦ ∑ i ∈ insert a s, f i n) = fun n ↦ f a n + ∑ i ∈ s, f i n := by
      ext n
      exact Finset.sum_insert ha
    rw [heq]
    simpa using h1.add h2

variable [CompleteSpace H]

/-- For any collapsed POVM `B` with escape effect `E = B.effects (Sum.inr 0)`, the fixed-point
subspace `(1 - E).ker` is trivial (`prop:5-3`). -/
theorem ker_one_sub_escape_eq_bot {B : DiscretePOVM (ℕ ⊕ Fin 1) H} (hB : IsCollapsedPOVM B) :
    (1 - B.effects (Sum.inr 0)).ker = ⊥ := by
  let B_inl : ℕ → (H →L[ℂ] H) := fun k ↦ B.effects (Sum.inl k)
  let E : H →L[ℂ] H := B.effects (Sum.inr 0)
  rcases (isCollapsedPOVM_iff B).mp hB with ⟨horth, hsupp⟩
  have hinf : (⨅ k : ℕ, (B_inl k).ker) = ⊥ :=
    (ContinuousLinearMap.iInf_ker_eq_bot_iff_hasSum_supportProjection B_inl
      (fun k ↦ (B.isPositiveContraction (Sum.inl k)).isSelfAdjoint) horth).mpr hsupp
  rw [eq_bot_iff, ← hinf]
  intro x hx
  rw [Submodule.mem_iInf]
  intro k
  rw [LinearMap.mem_ker]
  have h1Ex : (1 - E) x = 0 := hx
  have hsum_vec : HasSum (fun n : ℕ ↦ B_inl n x) ((1 - E) x) := by
    simpa [B_inl, E] using hasSum_inl_sub_inr_zero B x
  rw [h1Ex] at hsum_vec
  have hsum_inner : HasSum (fun n : ℕ ↦ ⟪x, B_inl n x⟫_ℂ) 0 := by
    have h1 := ((continuous_const (y := x)).inner (𝕜 := ℂ)
      (continuous_id (X := H))).tendsto 0 |>.comp hsum_vec
    simpa [HasSum, Function.comp_def, inner_sum (𝕜 := ℂ), inner_zero_right] using h1
  have hsum_re : HasSum (fun n : ℕ ↦ RCLike.re ⟪x, B_inl n x⟫_ℂ) 0 := by
    have h1 := ((RCLike.continuous_re (K := ℂ)).tendsto 0).comp hsum_inner
    simpa [HasSum, Function.comp_def, map_sum, map_zero] using h1
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ RCLike.re ⟪x, B_inl n x⟫_ℂ := fun n ↦
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (B.nonneg (Sum.inl n))).re_inner_nonneg_right x
  have hre_zero : RCLike.re ⟪x, B_inl k x⟫_ℂ = 0 :=
    le_antisymm (le_hasSum hsum_re k fun n _ ↦ hterm_nonneg n) (hterm_nonneg k)
  have hinner_zero : ⟪x, B_inl k x⟫_ℂ = 0 := by
    have hsym : ⟪x, B_inl k x⟫_ℂ = (RCLike.re ⟪x, B_inl k x⟫_ℂ : ℂ) := by
      refine (RCLike.conj_eq_iff_re.mp ?_).symm
      have heq : ⟪B_inl k x, x⟫_ℂ = ⟪x, B_inl k x⟫_ℂ :=
        (ContinuousLinearMap.nonneg_iff_isPositive.mp
          (B.nonneg (Sum.inl k))).inner_left_eq_inner_right x x
      simpa [inner_conj_symm] using heq
    rw [hsym, hre_zero, Complex.ofReal_zero]
  exact apply_eq_zero_of_nonneg_of_inner_eq_zero (B.nonneg (Sum.inl k)) hinner_zero

private lemma tendsto_pow_zero_of_ker_one_sub_eq_bot {E : H →L[ℂ] H}
    (hE0 : 0 ≤ E) (hE1 : E ≤ 1) (hker : (1 - E).ker = ⊥) (x : H) :
    Tendsto (fun m : ℕ ↦ (E ^ m) x) atTop (𝓝 0) := by
  have h0 := ContinuousLinearMap.tendsto_pow_ker_one_sub_starProjection hE0 hE1 x
  have hproj0 : (1 - E).ker.starProjection x = 0 :=
    (Submodule.mem_bot ℂ).mp (hker ▸ Submodule.starProjection_apply_mem (1 - E).ker x)
  rwa [hproj0] at h0

/-- For any positive contraction `E` with `(1 - E).ker = ⊥` and any fixed terminal coordinate `j`,
`cfc (collapsePoly (j + m) ⟨j, _⟩) E → 0` strongly as `m → ∞` (`prop:5-3`). -/
theorem tendsto_cfc_collapsePoly_apply_zero {E : H →L[ℂ] H} (hE : IsPositiveContraction E)
    (hker : (1 - E).ker = ⊥) (j : ℕ) (x : H) :
    Tendsto (fun m : ℕ ↦ cfc (collapsePoly (j + m) ⟨j, by omega⟩) E x) atTop (𝓝 0) := by
  have hspec := spectrum_subset_Icc_of_isPositiveContraction hE
  have hEsa : IsSelfAdjoint E := hE.isSelfAdjoint
  have hpow_le_one : ∀ k : ℕ, E ^ k ≤ 1 := by
    intro k
    have hc : cfc (fun t : ℝ ↦ t ^ k) E ≤ cfc (1 : ℝ → ℝ) E :=
      cfc_mono (fun t ht ↦ pow_le_one₀ (hspec ht).1 (hspec ht).2)
        (continuous_pow k).continuousOn
    rwa [cfc_pow_id E k hEsa, cfc_one (R := ℝ) (a := E) hEsa] at hc
  have hP_bound : ∀ m : ℕ,
      0 ≤ cfc (collapsePoly (j + m) ⟨j, by omega⟩) E ∧
        cfc (collapsePoly (j + m) ⟨j, by omega⟩) E ≤ E ^ (m + 1) := by
    intro m
    refine ⟨cfc_collapsePoly_nonneg hE (j + m) ⟨j, by omega⟩, ?_⟩
    have hc : cfc (collapsePoly (j + m) ⟨j, by omega⟩) E ≤
        cfc (fun t : ℝ ↦ t ^ (m + 1)) E :=
      cfc_mono (fun t ht ↦ collapsePoly_add_le_pow j m (hspec ht))
        (continuous_collapsePoly (j + m) ⟨j, by omega⟩).continuousOn
    rwa [cfc_pow_id E (m + 1) hEsa] at hc
  have hsq_le : ∀ m : ℕ,
      ‖cfc (collapsePoly (j + m) ⟨j, by omega⟩) E x‖ ^ 2 ≤
        ‖(E ^ (m + 1)) x‖ * ‖x‖ := by
    intro m
    set P := cfc (collapsePoly (j + m) ⟨j, by omega⟩) E
    have hP0 : 0 ≤ P := (hP_bound m).1
    have hP_le_pow : P ≤ E ^ (m + 1) := (hP_bound m).2
    have hP_pc : IsPositiveContraction P :=
      (isPositiveContraction_iff P).mpr ⟨hP0, hP_le_pow.trans (hpow_le_one (m + 1))⟩
    set S := CFC.sqrt P
    have hS0 : 0 ≤ S := CFC.sqrt_nonneg P
    have hSsa0 : IsSelfAdjoint S :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hS0).isSelfAdjoint
    have hSsa : S.adjoint = S := hSsa0
    have hSS : S * S = P := CFC.sqrt_mul_sqrt_self P hP0
    have hSnorm : ‖S‖ ^ 2 ≤ 1 := by
      have hsq := CStarRing.norm_star_mul_self (x := S)
      rw [hSsa0.star_eq, hSS] at hsq
      rw [sq, ← hsq]
      exact hP_pc.norm_le_one
    have hin_P : RCLike.re ⟪P x, x⟫_ℂ = ‖S x‖ ^ 2 := by
      have h2 : ⟪P x, x⟫_ℂ = (‖S x‖ ^ 2 : ℂ) := by
        calc
          ⟪P x, x⟫_ℂ = ⟪S (S x), x⟫_ℂ := by rw [← hSS]; rfl
          _ = ⟪S.adjoint (S x), x⟫_ℂ := by rw [hSsa]
          _ = ⟪S x, S x⟫_ℂ := ContinuousLinearMap.adjoint_inner_left S x (S x)
          _ = (‖S x‖ ^ 2 : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; rfl
      rw [h2]
      norm_cast
    have hin_le : RCLike.re ⟪P x, x⟫_ℂ ≤ RCLike.re ⟪(E ^ (m + 1)) x, x⟫_ℂ := by
      have hd := (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (sub_nonneg.mpr hP_le_pow)).re_inner_nonneg_left x
      rw [sub_apply, inner_sub_left, map_sub] at hd
      linarith
    have hin_pow : RCLike.re ⟪(E ^ (m + 1)) x, x⟫_ℂ ≤ ‖(E ^ (m + 1)) x‖ * ‖x‖ :=
      (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    calc
      ‖P x‖ ^ 2 = ‖S (S x)‖ ^ 2 := by rw [← hSS]; rfl
      _ ≤ (‖S‖ * ‖S x‖) ^ 2 := by gcongr; exact S.le_opNorm (S x)
      _ = ‖S‖ ^ 2 * ‖S x‖ ^ 2 := by ring
      _ ≤ 1 * RCLike.re ⟪P x, x⟫_ℂ := by rw [hin_P]; gcongr
      _ = RCLike.re ⟪P x, x⟫_ℂ := one_mul _
      _ ≤ RCLike.re ⟪(E ^ (m + 1)) x, x⟫_ℂ := hin_le
      _ ≤ ‖(E ^ (m + 1)) x‖ * ‖x‖ := hin_pow
  have hpow_zero : Tendsto (fun m : ℕ ↦ (E ^ (m + 1)) x) atTop (𝓝 0) :=
    (tendsto_pow_zero_of_ker_one_sub_eq_bot hE.nonneg hE.le_one hker x).comp
      (tendsto_add_atTop_nat 1)
  have hbound_zero : Tendsto (fun m : ℕ ↦ ‖(E ^ (m + 1)) x‖ * ‖x‖) atTop (𝓝 0) := by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hpow_zero).mul_const ‖x‖
  have hsq_zero : Tendsto (fun m : ℕ ↦ ‖cfc (collapsePoly (j + m) ⟨j, by omega⟩) E x‖ ^ 2)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_zero
      (fun _ ↦ sq_nonneg _) hsq_le
  have hnorm_zero : Tendsto (fun m : ℕ ↦ ‖cfc (collapsePoly (j + m) ⟨j, by omega⟩) E x‖)
      atTop (𝓝 0) := by
    have heq : (fun m : ℕ ↦ ‖cfc (collapsePoly (j + m) ⟨j, by omega⟩) E x‖) =
        fun m ↦ Real.sqrt (‖cfc (collapsePoly (j + m) ⟨j, by omega⟩) E x‖ ^ 2) := by
      ext m
      exact (Real.sqrt_sq (norm_nonneg _)).symm
    have hcomp : Tendsto
        (fun m : ℕ ↦ Real.sqrt (‖cfc (collapsePoly (j + m) ⟨j, by omega⟩) E x‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    rw [heq]
    simpa using hcomp
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero

/-- For a collapsed POVM `B` with escape effect `E = B.effects (Sum.inr 0)`, every fixed terminal
polynomial coordinate `cfc (collapsePoly (j + m) ⟨j, _⟩) E` converges strongly to `0` as `m → ∞`
(`prop:5-3`). -/
theorem tendsto_collapsePoly_apply_zero {B : DiscretePOVM (ℕ ⊕ Fin 1) H} (hB : IsCollapsedPOVM B)
    (j : ℕ) (x : H) :
    Tendsto (fun m : ℕ ↦ cfc (collapsePoly (j + m) ⟨j, by omega⟩) (B.effects (Sum.inr 0)) x)
      atTop (𝓝 0) :=
  tendsto_cfc_collapsePoly_apply_zero (B.isPositiveContraction (Sum.inr 0))
    (ker_one_sub_escape_eq_bot hB) j x

/-- Coordinatewise strong convergence of the terminal block of `Ψ^{j + m}(B)` to `0`
(`prop:5-3`). -/
theorem tendsto_iteratedResidualTransformFromOmegaFin_collapsed_inr_zero
    {B : DiscretePOVM (ℕ ⊕ Fin 1) H} (hB : IsCollapsedPOVM B) (j : ℕ) (x : H) :
    Tendsto (fun m : ℕ ↦
      (iteratedResidualTransformFromOmegaFin B (j + m)).effects (Sum.inr ⟨j, by omega⟩) x)
      atTop (𝓝 0) := by
  have heq : (fun m : ℕ ↦
      (iteratedResidualTransformFromOmegaFin B (j + m)).effects (Sum.inr ⟨j, by omega⟩) x) =
      fun m ↦ cfc (collapsePoly (j + m) ⟨j, by omega⟩) (B.effects (Sum.inr 0)) x := by
    ext m
    rw [iteratedResidualTransformFromOmegaFin_collapsed_inr hB]
  rw [heq]
  exact tendsto_collapsePoly_apply_zero hB j x

/-- On a finite-dimensional Hilbert space, `‖cfc (collapsePoly (j + m) ⟨j, _⟩) E‖ → 0` as
`m → ∞` (`prop:5-3`). -/
theorem tendsto_norm_cfc_collapsePoly_zero_of_finiteDimensional [FiniteDimensional ℂ H]
    {E : H →L[ℂ] H} (hE : IsPositiveContraction E) (hker : (1 - E).ker = ⊥) (j : ℕ) :
    Tendsto (fun m : ℕ ↦ ‖cfc (collapsePoly (j + m) ⟨j, by omega⟩) E‖) atTop (𝓝 0) := by
  let b := stdOrthonormalBasis ℂ H
  have hnorm_le : ∀ T : H →L[ℂ] H, ‖T‖ ≤ ∑ i, ‖T (b i)‖ := by
    intro T
    refine T.opNorm_le_bound (Finset.sum_nonneg fun i _ ↦ norm_nonneg _) fun x ↦ ?_
    have hrepr : x = ∑ i, ⟪b i, x⟫_ℂ • b i := by
      have h0 := (b.sum_repr x).symm
      simpa [b.repr_apply_apply] using h0
    have hTx : T x = ∑ i, ⟪b i, x⟫_ℂ • T (b i) := by
      conv_lhs => rw [hrepr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
    calc
      ‖T x‖ = ‖∑ i, ⟪b i, x⟫_ℂ • T (b i)‖ := by rw [hTx]
      _ ≤ ∑ i, ‖⟪b i, x⟫_ℂ • T (b i)‖ := norm_sum_le _ _
      _ = ∑ i, ‖⟪b i, x⟫_ℂ‖ * ‖T (b i)‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ norm_smul _ _
      _ ≤ ∑ i, ‖x‖ * ‖T (b i)‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcs : ‖⟪b i, x⟫_ℂ‖ ≤ ‖x‖ := by
          calc
            ‖⟪b i, x⟫_ℂ‖ ≤ ‖b i‖ * ‖x‖ := norm_inner_le_norm _ _
            _ = 1 * ‖x‖ := by rw [b.orthonormal.1 i]
            _ = ‖x‖ := one_mul _
        exact mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
      _ = (∑ i, ‖T (b i)‖) * ‖x‖ := by
        rw [← Finset.mul_sum, mul_comm]
  have hsum_zero : Tendsto
      (fun m : ℕ ↦ ∑ i, ‖cfc (collapsePoly (j + m) ⟨j, by omega⟩) E (b i)‖) atTop (𝓝 0) :=
    tendsto_finset_sum_zero Finset.univ fun i _ ↦
      tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_cfc_collapsePoly_apply_zero hE hker j (b i))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_zero
    (fun _ ↦ norm_nonneg _) (fun m ↦ hnorm_le _)

/-- On a finite-dimensional Hilbert space, `‖cfc (collapsePoly (j + m) ⟨j, _⟩) E‖ → 0` for
`E = B.effects (Sum.inr 0)` when `B` is collapsed (`prop:5-3`). -/
theorem tendsto_norm_collapsePoly_zero_of_finiteDimensional [FiniteDimensional ℂ H]
    {B : DiscretePOVM (ℕ ⊕ Fin 1) H} (hB : IsCollapsedPOVM B) (j : ℕ) :
    Tendsto (fun m : ℕ ↦ ‖cfc (collapsePoly (j + m) ⟨j, by omega⟩) (B.effects (Sum.inr 0))‖)
      atTop (𝓝 0) :=
  tendsto_norm_cfc_collapsePoly_zero_of_finiteDimensional
    (B.isPositiveContraction (Sum.inr 0)) (ker_one_sub_escape_eq_bot hB) j

omit [CompleteSpace H] in
/-- The coordinatewise strong limit `(B_0, B_1, …, 0, 0, …)` of `Ψ^m(B)` is normalized if and
only if the escape effect `B.effects (Sum.inr 0)` vanishes (`prop:5-3`). -/
theorem hasSum_collapsed_nonEscape_eq_id_iff (B : DiscretePOVM (ℕ ⊕ Fin 1) H) :
    (∀ x : H, HasSum (fun k : ℕ ↦ B.effects (Sum.inl k) x) x) ↔ B.effects (Sum.inr 0) = 0 := by
  constructor
  · intro hsum
    apply ContinuousLinearMap.ext
    intro x
    have hdiff := (hsum x).unique (hasSum_inl_sub_inr_zero B x)
    exact sub_eq_self.mp hdiff.symm
  · intro hE0 x
    have hs := hasSum_inl_sub_inr_zero B x
    simpa [hE0] using hs

end EscapeDrift

end Papers.arxiv_2605_17592
