module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksa Milojević, Benny Sudakov, "Perfect
   matchings in hypergraphs and Feige's inequality", arXiv:2610.10380,
   https://arxiv.org/abs/2610.10380. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10380.Defs
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real

/-!
# Two-Point Reduction for Independent Nonnegative Random Variables (`arxiv-2610.10380`)

Formalization of the two-value reduction step (Lemma 3, `lemma:two_values`) in Aleksa Milojević
and Benny Sudakov, *Perfect matchings in hypergraphs and Feige's inequality* (`arXiv:2610.10380`):

1. **Two-point unit-mean measure API**: `twoPointMeasure`, probability measure instance,
   support containment, Bochner integral formula `integral_twoPointMeasure`, integrability of
   `id`, and the `IsTwoPointUnitMeasure` predicate.
2. **Supporting-line 1D reduction (`exists_twoPoint_integral_le_of_prob`)**: an elementary
   supporting-line separation proof showing that for any nonnegative unit-mean probability measure
   `ν` on `ℝ` and measurable `g : ℝ → [0, 1]`, there exists a two-point unit-mean measure
   supported on points of `ν.support` whose `g`-integral is at most `∫ x, g x ∂ν`.
3. **Single-variable replacement (`lemma_two_values` and `lemma_two_values_finite`)**: replacing
   one independent summand `X` by a two-point unit-mean distribution without increasing
   `ℙ[T + X < λ]`.
4. **Full product replacement (`exists_pi_twoPointUnitMeasure_le`)**: shifting independent
   nonnegative variables with `𝔼[X_i] ≤ 1` to mean `1` and replacing each coordinate one by
   one via `measurePreserving_piFinSuccAbove`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_10380.twoPointMeasure`, `isProbabilityMeasure_twoPointMeasure`,
  `twoPointMeasure_compl_pair_eq_zero`, `twoPointMeasure_support_subset`,
  `integral_twoPointMeasure`, `integrable_id_twoPointMeasure`, `twoPointMeasure_Iic_compl_zero`,
  `IsTwoPointUnitMeasure`, `isTwoPointUnitMeasure_twoPointMeasure`.
- `Papers.arxiv_2610_10380.exists_twoPoint_integral_le_of_prob`.
- `Papers.arxiv_2610_10380.lemma_two_values`,
  `Papers.arxiv_2610_10380.lemma_two_values_finite`.
- `Papers.arxiv_2610_10380.exists_pi_twoPointUnitMeasure_le`.

## Source correspondence

- `Feige-short-with-applications.tex` (`arXiv:2610.10380`):
  - Section 2 (L99–100): mean-1 shift and reduction to two-point measures.
  - Lemma 3 (`lemma:two_values`, L188–195): `lemma_two_values`, `lemma_two_values_finite`,
    `exists_pi_twoPointUnitMeasure_le`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_10380

/-! ### Two-point unit-mean measure API -/

section TwoPointMeasure

/-- Two-point probability measure `(1 - p) δ_u + p δ_v` on `ℝ` for `0 ≤ p ≤ 1`. -/
noncomputable def twoPointMeasure (u v p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure ℝ :=
  ENNReal.ofNNReal ⟨1 - p, sub_nonneg.mpr hp1⟩ • Measure.dirac u +
    ENNReal.ofNNReal ⟨p, hp0⟩ • Measure.dirac v

/-- Definitional unfolding of `twoPointMeasure`. -/
lemma twoPointMeasure_def (u v p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    twoPointMeasure u v p hp0 hp1 =
      ENNReal.ofReal (1 - p) • Measure.dirac u + ENNReal.ofReal p • Measure.dirac v := by
  change ENNReal.ofNNReal ⟨1 - p, sub_nonneg.mpr hp1⟩ • Measure.dirac u +
      ENNReal.ofNNReal ⟨p, hp0⟩ • Measure.dirac v =
    ENNReal.ofNNReal (Real.toNNReal (1 - p)) • Measure.dirac u +
      ENNReal.ofNNReal (Real.toNNReal p) • Measure.dirac v
  rw [Real.toNNReal_of_nonneg (sub_nonneg.mpr hp1), Real.toNNReal_of_nonneg hp0]
  rfl

/-- `twoPointMeasure u v p hp0 hp1` is a probability measure whenever `0 ≤ p ≤ 1`. -/
instance isProbabilityMeasure_twoPointMeasure (u v p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (twoPointMeasure u v p hp0 hp1) where
  measure_univ := by
    rw [twoPointMeasure_def, add_apply, smul_apply, smul_apply,
      measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]

/-- The complement of `{u, v}` has measure zero under `twoPointMeasure u v p hp0 hp1`. -/
lemma twoPointMeasure_compl_pair_eq_zero {u v p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} :
    twoPointMeasure u v p hp0 hp1 ({u, v}ᶜ : Set ℝ) = 0 := by
  have hu : u ∉ ({u, v}ᶜ : Set ℝ) := fun h ↦ h (Set.mem_insert u {v})
  have hv : v ∉ ({u, v}ᶜ : Set ℝ) := fun h ↦ h (Set.mem_insert_of_mem u (Set.mem_singleton v))
  have hclosed : IsClosed ({u, v} : Set ℝ) := isClosed_singleton.union isClosed_singleton
  have hmeas : MeasurableSet ({u, v}ᶜ : Set ℝ) := hclosed.measurableSet.compl
  rw [twoPointMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' u hmeas, Measure.dirac_apply' v hmeas,
    Set.indicator_of_notMem hu, Set.indicator_of_notMem hv, smul_zero, smul_zero, add_zero]

/-- The support of `twoPointMeasure u v p hp0 hp1` is contained in `{u, v}`. -/
lemma twoPointMeasure_support_subset {u v p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} :
    (twoPointMeasure u v p hp0 hp1).support ⊆ ({u, v} : Set ℝ) := by
  have hclosed : IsClosed ({u, v} : Set ℝ) := isClosed_singleton.union isClosed_singleton
  refine Measure.support_subset_of_isClosed hclosed ?_
  rw [mem_ae_iff]
  exact twoPointMeasure_compl_pair_eq_zero

/-- Every function `f : ℝ → ℝ` is integrable with respect to `twoPointMeasure u v p hp0 hp1`. -/
lemma integrable_twoPointMeasure {u v p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} (f : ℝ → ℝ) :
    Integrable f (twoPointMeasure u v p hp0 hp1) := by
  rw [twoPointMeasure_def]
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- The identity function is integrable with respect to `twoPointMeasure u v p hp0 hp1`. -/
lemma integrable_id_twoPointMeasure {u v p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} :
    Integrable id (twoPointMeasure u v p hp0 hp1) :=
  integrable_twoPointMeasure id

/-- Integration formula for any `f : ℝ → ℝ` against `twoPointMeasure u v p hp0 hp1`. -/
lemma integral_twoPointMeasure {u v p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} (f : ℝ → ℝ) :
    ∫ x, f x ∂(twoPointMeasure u v p hp0 hp1) = (1 - p) * f u + p * f v := by
  rw [twoPointMeasure_def, integral_add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
    ENNReal.toReal_ofReal hp0]

/-- When `0 ≤ u` and `0 ≤ v`, the complement of `Set.Ici 0` has zero measure under
`twoPointMeasure u v p hp0 hp1`. -/
lemma twoPointMeasure_Iic_compl_zero {u v p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    twoPointMeasure u v p hp0 hp1 (Set.Ici 0)ᶜ = 0 := by
  have hsub : (Set.Ici (0 : ℝ))ᶜ ⊆ ({u, v} : Set ℝ)ᶜ := by
    intro x hx hmem
    rcases hmem with rfl | rfl
    · exact hx hu
    · exact hx hv
  exact measure_mono_null hsub twoPointMeasure_compl_pair_eq_zero

/-- A probability measure `ν` on `ℝ` is a **two-point unit-mean measure** if it is supported on
some `{u, v}` with `0 ≤ u ≤ 1 ≤ v` and has expectation `1`. -/
def IsTwoPointUnitMeasure (ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure ν ∧
    ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 1 ≤ v ∧ ν ({u, v}ᶜ) = 0 ∧ (∫ x : ℝ, x ∂ν) = 1

/-- Definitional unfolding of `IsTwoPointUnitMeasure`. -/
lemma isTwoPointUnitMeasure_def (ν : Measure ℝ) :
    IsTwoPointUnitMeasure ν =
      (IsProbabilityMeasure ν ∧
        ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 1 ≤ v ∧ ν ({u, v}ᶜ) = 0 ∧ (∫ x : ℝ, x ∂ν) = 1) := by rfl

/-- Characterization of `IsTwoPointUnitMeasure`. -/
@[simp, grind =]
lemma isTwoPointUnitMeasure_iff (ν : Measure ℝ) :
    IsTwoPointUnitMeasure ν ↔
      IsProbabilityMeasure ν ∧
        ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 1 ≤ v ∧ ν ({u, v}ᶜ) = 0 ∧ (∫ x : ℝ, x ∂ν) = 1 := Iff.rfl

/-- `twoPointMeasure u v p hp0 hp1` is a two-point unit-mean measure whenever `0 ≤ u ≤ 1 ≤ v` and
`(1 - p) * u + p * v = 1`. -/
lemma isTwoPointUnitMeasure_twoPointMeasure {u v p : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv1 : 1 ≤ v) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hmean : (1 - p) * u + p * v = 1) :
    IsTwoPointUnitMeasure (twoPointMeasure u v p hp0 hp1) := by
  refine ⟨isProbabilityMeasure_twoPointMeasure u v p hp0 hp1, u, v, hu0, hu1, hv1,
    twoPointMeasure_compl_pair_eq_zero, ?_⟩
  simpa only [id_eq] using (integral_twoPointMeasure id).trans hmean

private lemma IsTwoPointUnitMeasure.compl_Ici_zero {ν : Measure ℝ}
    (hν : IsTwoPointUnitMeasure ν) : ν (Set.Ici 0)ᶜ = 0 := by
  rcases hν.2 with ⟨u, v, hu0, _, hv1, hsupp, _⟩
  have hsub : (Set.Ici (0 : ℝ))ᶜ ⊆ ({u, v} : Set ℝ)ᶜ := by
    intro x hx hmem
    rcases hmem with rfl | rfl
    · exact hx hu0
    · exact hx (zero_le_one.trans hv1)
  exact measure_mono_null hsub hsupp

private lemma IsTwoPointUnitMeasure.integrable_id {ν : Measure ℝ}
    (hν : IsTwoPointUnitMeasure ν) : Integrable id ν := by
  have : IsProbabilityMeasure ν := hν.1
  rcases hν.2 with ⟨u, v, _, _, _, hsupp, _⟩
  have hae : ∀ᵐ x ∂ν, ‖(id x : ℝ)‖ ≤ max |u| |v| := by
    filter_upwards [mem_ae_iff.mpr hsupp] with x hx
    rw [id_eq, Real.norm_eq_abs]
    rcases hx with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact Integrable.mono' (integrable_const (max |u| |v|))
    measurable_id.aestronglyMeasurable hae

end TwoPointMeasure

/-! ### Supporting-line 1D reduction -/

section SupportingLine

/-- **1D two-point reduction**: for any probability measure `ν` on `ℝ` supported on `[0, ∞)` with
finite first moment `∫ x, x ∂ν = 1`, and any measurable `g : ℝ → [0, 1]`, there exist points
`u, v ∈ ν.support` with `0 ≤ u ≤ 1 ≤ v` and `p ∈ [0, 1]` such that `(1 - p) * u + p * v = 1`
and `(1 - p) * g u + p * g v ≤ ∫ x, g x ∂ν`. -/
theorem exists_twoPoint_integral_le_of_prob (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h_nn : ν (Set.Ici 0)ᶜ = 0) (h_int : Integrable id ν) (h_mean : ∫ x : ℝ, x ∂ν = 1)
    (g : ℝ → ℝ) (hg_meas : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    ∃ u v p : ℝ, u ∈ ν.support ∧ v ∈ ν.support ∧ 0 ≤ u ∧ u ≤ 1 ∧ 1 ≤ v ∧
      0 ≤ p ∧ p ≤ 1 ∧ (1 - p) * u + p * v = 1 ∧
      (1 - p) * g u + p * g v ≤ ∫ x, g x ∂ν := by
  have hg_int : Integrable g ν := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hg_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hg0 x], hg1 x⟩
  let S₀ : Set ℝ := ν.support ∩ Set.Ici 0
  have hS₀_compl : ν S₀ᶜ = 0 := by
    rw [Set.compl_inter]
    exact measure_union_null Measure.measure_compl_support h_nn
  have h_nonempty_of_ne_zero : ∀ {A : Set ℝ}, ν A ≠ 0 → (A ∩ S₀).Nonempty := by
    intro A hA
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hsub : A ⊆ S₀ᶜ := fun x hx hxs ↦ by
      have hmem : x ∈ A ∩ S₀ := ⟨hx, hxs⟩
      rw [h_empty] at hmem
      exact hmem
    exact hA (measure_mono_null hsub hS₀_compl)
  by_cases h_one : ν ({1} : Set ℝ) = 1
  · have h1_mem : (1 : ℝ) ∈ S₀ := by
      obtain ⟨x, hx1, hxS⟩ := h_nonempty_of_ne_zero (by rw [h_one]; exact one_ne_zero)
      rw [Set.mem_singleton_iff] at hx1
      rwa [← hx1]
    have h1_compl : ν ({1}ᶜ : Set ℝ) = 0 := by
      rw [measure_compl (measurableSet_singleton (1 : ℝ)) (measure_ne_top ν _), h_one,
        measure_univ, tsub_self]
    have h_ae_eq : ∀ᵐ x ∂ν, g x = g 1 := by
      have hx_ae : ∀ᵐ x ∂ν, x = 1 := ae_iff.mpr h1_compl
      filter_upwards [hx_ae] with x hx
      rw [hx]
    have hint_eq : ∫ x, g x ∂ν = g 1 := by
      rw [integral_congr_ae h_ae_eq, integral_const, probReal_univ, one_smul]
    refine ⟨1, 1, 0, h1_mem.1, h1_mem.1, zero_le_one, le_rfl, le_rfl, le_rfl, zero_le_one,
      by ring, ?_⟩
    rw [hint_eq]
    linarith
  · let A_lt : Set ℝ := S₀ ∩ Set.Iio 1
    let A_gt : Set ℝ := S₀ ∩ Set.Ioi 1
    have h_int' : Integrable (fun x : ℝ ↦ x) ν := h_int
    have hA_lt_ne_zero : ν A_lt ≠ 0 := by
      intro h0
      have hIio0 : ν (Set.Iio (1 : ℝ)) = 0 := by
        have hsub : Set.Iio (1 : ℝ) ⊆ A_lt ∪ S₀ᶜ := by
          intro x hx
          by_cases hxs : x ∈ S₀
          · exact Or.inl ⟨hxs, hx⟩
          · exact Or.inr hxs
        exact measure_mono_null hsub (measure_union_null h0 hS₀_compl)
      have hge1 : ∀ᵐ x ∂ν, (0 : ℝ) ≤ x - 1 := by
        filter_upwards [compl_mem_ae_iff.mpr hIio0] with x hx
        exact sub_nonneg.mpr (not_lt.mp hx)
      have hsub_int : Integrable (fun x : ℝ ↦ x - 1) ν := h_int'.sub (integrable_const 1)
      have hsub_zero : ∫ x : ℝ, (x - 1) ∂ν = 0 := by
        rw [integral_sub h_int' (integrable_const 1), integral_const, probReal_univ, one_smul]
        change (∫ x : ℝ, x ∂ν) - 1 = 0
        linarith [h_mean]
      have h_ae_zero := (integral_eq_zero_iff_of_nonneg_ae hge1 hsub_int).mp hsub_zero
      have h_ae1 : ∀ᵐ x ∂ν, x ∈ ({1} : Set ℝ) := by
        filter_upwards [h_ae_zero] with x hx
        dsimp only [Pi.zero_apply] at hx
        exact Set.mem_singleton_iff.mpr (sub_eq_zero.mp hx)
      have h_compl1 : ν ({1}ᶜ : Set ℝ) = 0 := mem_ae_iff.mp h_ae1
      have h_union := measure_union (μ := ν) disjoint_compl_right
        (measurableSet_singleton (1 : ℝ)).compl
      rw [Set.union_compl_self, measure_univ, h_compl1, add_zero] at h_union
      exact h_one h_union.symm
    have hA_gt_ne_zero : ν A_gt ≠ 0 := by
      intro h0
      have hIoi0 : ν (Set.Ioi (1 : ℝ)) = 0 := by
        have hsub : Set.Ioi (1 : ℝ) ⊆ A_gt ∪ S₀ᶜ := by
          intro x hx
          by_cases hxs : x ∈ S₀
          · exact Or.inl ⟨hxs, hx⟩
          · exact Or.inr hxs
        exact measure_mono_null hsub (measure_union_null h0 hS₀_compl)
      have hle1 : ∀ᵐ x ∂ν, (0 : ℝ) ≤ 1 - x := by
        filter_upwards [compl_mem_ae_iff.mpr hIoi0] with x hx
        exact sub_nonneg.mpr (not_lt.mp hx)
      have hsub_int : Integrable (fun x : ℝ ↦ 1 - x) ν := (integrable_const 1).sub h_int'
      have hsub_zero : ∫ x : ℝ, (1 - x) ∂ν = 0 := by
        rw [integral_sub (integrable_const 1) h_int', integral_const, probReal_univ, one_smul]
        change 1 - (∫ x : ℝ, x ∂ν) = 0
        linarith [h_mean]
      have h_ae_zero := (integral_eq_zero_iff_of_nonneg_ae hle1 hsub_int).mp hsub_zero
      have h_ae1 : ∀ᵐ x ∂ν, x ∈ ({1} : Set ℝ) := by
        filter_upwards [h_ae_zero] with x hx
        dsimp only [Pi.zero_apply] at hx
        exact Set.mem_singleton_iff.mpr (sub_eq_zero.mp hx).symm
      have h_compl1 : ν ({1}ᶜ : Set ℝ) = 0 := mem_ae_iff.mp h_ae1
      have h_union := measure_union (μ := ν) disjoint_compl_right
        (measurableSet_singleton (1 : ℝ)).compl
      rw [Set.union_compl_self, measure_univ, h_compl1, add_zero] at h_union
      exact h_one h_union.symm
    have hA_lt_ne : A_lt.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by
      rw [h, measure_empty] at hA_lt_ne_zero
      exact hA_lt_ne_zero rfl
    have hA_gt_ne : A_gt.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by
      rw [h, measure_empty] at hA_gt_ne_zero
      exact hA_gt_ne_zero rfl
    obtain ⟨u₀, hu₀⟩ := hA_lt_ne
    obtain ⟨v₀, hv₀⟩ := hA_gt_ne
    let C : ℝ → ℝ → ℝ := fun u v ↦ ((v - 1) / (v - u)) * g u + ((1 - u) / (v - u)) * g v
    let V : Set ℝ := { y : ℝ | (∃ u ∈ A_lt, ∃ v ∈ A_gt, y = C u v) ∨ ((1 : ℝ) ∈ S₀ ∧ y = g 1) }
    have hV_ne : V.Nonempty := ⟨C u₀ v₀, Or.inl ⟨u₀, hu₀, v₀, hv₀, rfl⟩⟩
    have hC_nonneg : ∀ u ∈ A_lt, ∀ v ∈ A_gt, 0 ≤ C u v := by
      intro u hu v hv
      have hu1 : u < 1 := hu.2
      have hv1 : 1 < v := hv.2
      have hvu : 0 < v - u := by linarith
      exact add_nonneg
        (mul_nonneg (div_nonneg (by linarith) hvu.le) (hg0 u))
        (mul_nonneg (div_nonneg (by linarith) hvu.le) (hg0 v))
    have hV_bdd : BddBelow V := ⟨0, by
      rintro y (⟨u, hu, v, hv, rfl⟩ | ⟨_, rfl⟩)
      · exact hC_nonneg u hu v hv
      · exact hg0 1⟩
    let m : ℝ := sInf V
    have hm_le_C : ∀ u ∈ A_lt, ∀ v ∈ A_gt, m ≤ C u v :=
      fun u hu v hv ↦ csInf_le hV_bdd (Or.inl ⟨u, hu, v, hv, rfl⟩)
    have hm_le_g1 : (1 : ℝ) ∈ S₀ → m ≤ g 1 :=
      fun h1 ↦ csInf_le hV_bdd (Or.inr ⟨h1, rfl⟩)
    have hslope : ∀ u ∈ A_lt, ∀ v ∈ A_gt, (m - g v) / (v - 1) ≤ (g u - m) / (1 - u) := by
      intro u hu v hv
      have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
      have hv1 : 0 < v - 1 := sub_pos.mpr hv.2
      have hvu : 0 < v - u := by linarith
      have hmC := hm_le_C u hu v hv
      dsimp only [C] at hmC
      have hmul : m * (v - u) ≤ (v - 1) * g u + (1 - u) * g v := by
        have h1 := mul_le_mul_of_nonneg_right hmC hvu.le
        have heq : (((v - 1) / (v - u)) * g u + ((1 - u) / (v - u)) * g v) * (v - u) =
            (v - 1) * g u + (1 - u) * g v := by
          field_simp [hvu.ne']
        linarith
      rw [div_le_div_iff₀ hv1 hu1]
      linarith
    let W : Set ℝ := (fun v ↦ (m - g v) / (v - 1)) '' A_gt
    have hW_ne : W.Nonempty := ⟨(m - g v₀) / (v₀ - 1), v₀, hv₀, rfl⟩
    have hW_bdd : BddAbove W := ⟨(g u₀ - m) / (1 - u₀), by
      rintro _ ⟨v, hv, rfl⟩
      exact hslope u₀ hu₀ v hv⟩
    let b : ℝ := sSup W
    have hline : ∀ x ∈ S₀, m - b * (x - 1) ≤ g x := by
      intro x hx
      rcases lt_trichotomy x 1 with hxlt | rfl | hxgt
      · have hxA : x ∈ A_lt := ⟨hx, hxlt⟩
        have hb_le : b ≤ (g x - m) / (1 - x) := by
          refine csSup_le hW_ne ?_
          rintro _ ⟨v, hv, rfl⟩
          exact hslope x hxA v hv
        have h1x : 0 < 1 - x := sub_pos.mpr hxlt
        have hmul := mul_le_mul_of_nonneg_right hb_le h1x.le
        rw [div_mul_cancel₀ _ h1x.ne'] at hmul
        linarith
      · have hm1 := hm_le_g1 hx
        linarith
      · have hxA : x ∈ A_gt := ⟨hx, hxgt⟩
        have hle_b : (m - g x) / (x - 1) ≤ b := le_csSup hW_bdd ⟨x, hxA, rfl⟩
        have hx1 : 0 < x - 1 := sub_pos.mpr hxgt
        have hmul := mul_le_mul_of_nonneg_right hle_b hx1.le
        rw [div_mul_cancel₀ _ hx1.ne'] at hmul
        linarith
    have hline_ae : ∀ᵐ x ∂ν, m - b * (x - 1) ≤ g x := by
      filter_upwards [mem_ae_iff.mpr hS₀_compl] with x hx
      exact hline x hx
    have hb_int : Integrable (fun x : ℝ ↦ b * (x - 1)) ν :=
      (h_int'.sub (integrable_const 1)).const_mul b
    have hline_int : Integrable (fun x : ℝ ↦ m - b * (x - 1)) ν :=
      (integrable_const m).sub hb_int
    have hline_mean : ∫ x : ℝ, (m - b * (x - 1)) ∂ν = m := by
      rw [integral_sub (integrable_const m) hb_int,
        integral_const, probReal_univ, one_smul, integral_const_mul,
        integral_sub h_int' (integrable_const 1), integral_const, probReal_univ, one_smul]
      change m - b * ((∫ x : ℝ, x ∂ν) - 1) = m
      rw [h_mean]
      ring
    have hm_le_int : m ≤ ∫ x, g x ∂ν := by
      calc m = ∫ x : ℝ, (m - b * (x - 1)) ∂ν := hline_mean.symm
        _ ≤ ∫ x, g x ∂ν := integral_mono_ae hline_int hg_int hline_ae
    rcases lt_or_eq_of_le hm_le_int with hm_lt | hm_eq
    · have hy_ex : ∃ y ∈ V, y < ∫ x, g x ∂ν := by
        by_contra hno
        push Not at hno
        have hle : ∫ x, g x ∂ν ≤ m := le_csInf hV_ne hno
        linarith
      rcases hy_ex with ⟨y, (⟨u, hu, v, hv, rfl⟩ | ⟨h1, rfl⟩), hy_lt⟩
      · have hu1 : u < 1 := hu.2
        have hv1 : 1 < v := hv.2
        have hvu : 0 < v - u := by linarith
        refine ⟨u, v, (1 - u) / (v - u), hu.1.1, hv.1.1, hu.1.2, hu1.le, hv1.le,
          div_nonneg (by linarith) hvu.le, (div_le_one hvu).mpr (by linarith), ?_, ?_⟩
        · field_simp [hvu.ne']
          ring
        · have heq : 1 - (1 - u) / (v - u) = (v - 1) / (v - u) := by
            field_simp [hvu.ne']
            ring
          rw [heq]
          exact hy_lt.le
      · refine ⟨1, 1, 0, h1.1, h1.1, zero_le_one, le_rfl, le_rfl, le_rfl, zero_le_one,
          by ring, ?_⟩
        linarith
    · have hdiff_nn : 0 ≤ᵐ[ν] fun x ↦ g x - (m - b * (x - 1)) := by
        filter_upwards [hline_ae] with x hx
        dsimp only [Pi.zero_apply]
        linarith
      have hdiff_int : Integrable (fun x : ℝ ↦ g x - (m - b * (x - 1))) ν :=
        hg_int.sub hline_int
      have hdiff_zero : ∫ x : ℝ, (g x - (m - b * (x - 1))) ∂ν = 0 := by
        rw [integral_sub hg_int hline_int, hline_mean, hm_eq, sub_self]
      have h_ae_eq := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hdiff_zero
      let E : Set ℝ := { x : ℝ | g x = m - b * (x - 1) }
      have hE_compl : ν Eᶜ = 0 := by
        rw [← mem_ae_iff]
        filter_upwards [h_ae_eq] with x hx
        dsimp only [Pi.zero_apply] at hx
        exact sub_eq_zero.mp hx
      have hA_lt_E : (A_lt ∩ E).Nonempty := by
        by_contra h_empty
        rw [Set.not_nonempty_iff_eq_empty] at h_empty
        have hsub : A_lt ⊆ Eᶜ := fun x hx hxE ↦ by
          have hmem : x ∈ A_lt ∩ E := ⟨hx, hxE⟩
          rw [h_empty] at hmem
          exact hmem
        exact hA_lt_ne_zero (measure_mono_null hsub hE_compl)
      have hA_gt_E : (A_gt ∩ E).Nonempty := by
        by_contra h_empty
        rw [Set.not_nonempty_iff_eq_empty] at h_empty
        have hsub : A_gt ⊆ Eᶜ := fun x hx hxE ↦ by
          have hmem : x ∈ A_gt ∩ E := ⟨hx, hxE⟩
          rw [h_empty] at hmem
          exact hmem
        exact hA_gt_ne_zero (measure_mono_null hsub hE_compl)
      obtain ⟨u, hu, huE⟩ := hA_lt_E
      obtain ⟨v, hv, hvE⟩ := hA_gt_E
      have hu1 : u < 1 := hu.2
      have hv1 : 1 < v := hv.2
      have hvu : 0 < v - u := by linarith
      let p : ℝ := (1 - u) / (v - u)
      have hp_mean : (1 - p) * u + p * v = 1 := by
        dsimp only [p]
        field_simp [hvu.ne']
        ring
      refine ⟨u, v, p, hu.1.1, hv.1.1, hu.1.2, hu1.le, hv1.le,
        div_nonneg (by linarith) hvu.le, (div_le_one hvu).mpr (by linarith), hp_mean, ?_⟩
      have hgu : g u = m - b * (u - 1) := huE
      have hgv : g v = m - b * (v - 1) := hvE
      rw [hgu, hgv, ← hm_eq]
      have h_id : (1 - p) * (m - b * (u - 1)) + p * (m - b * (v - 1)) =
          m - b * (((1 - p) * u + p * v) - 1) := by ring
      rw [h_id, hp_mean]
      linarith

end SupportingLine

/-! ### Single-variable two-value reduction (`lemma_two_values`) -/

section SingleReduction

private lemma lemma_two_values_aux {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T X : Ω → ℝ) (h_indep : IndepFun T X μ)
    (hT_meas : AEMeasurable T μ) (hX_int : Integrable X μ) (hX_nn : 0 ≤ᵐ[μ] X)
    (hX_mean : ∫ ω, X ω ∂μ = 1) (lam : ℝ) :
    ∃ u v p : ℝ, ∃ (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      IsTwoPointUnitMeasure (twoPointMeasure u v p hp0 hp1) ∧
      u ∈ (μ.map X).support ∧ v ∈ (μ.map X).support ∧
      (μ.prod (twoPointMeasure u v p hp0 hp1)).real {z | T z.1 + z.2 < lam} ≤
        μ.real {ω | T ω + X ω < lam} := by
  let ν : Measure ℝ := μ.map X
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hX_int.aemeasurable).mpr
    inferInstance
  have : IsProbabilityMeasure (μ.map T) := (Measure.isProbabilityMeasure_map_iff hT_meas).mpr
    inferInstance
  have hν_nn : ν (Set.Ici 0)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hX_int.aemeasurable measurableSet_Ici.compl]
    exact ae_iff.mp hX_nn
  have hν_int : Integrable id ν :=
    (integrable_map_measure aestronglyMeasurable_id hX_int.aemeasurable).mpr hX_int
  have hν_mean : ∫ x : ℝ, x ∂ν = 1 := by
    change ∫ y : ℝ, id y ∂(μ.map X) = 1
    rw [integral_map hX_int.aemeasurable aestronglyMeasurable_id]
    exact hX_mean
  let g : ℝ → ℝ := fun x ↦ (μ.map T).real (Set.Iio (lam - x))
  have hg_anti : Antitone g := fun x y hxy ↦
    measureReal_mono (Set.Iio_subset_Iio (by linarith))
  have hg_meas : Measurable g := hg_anti.measurable
  have hg0 : ∀ x, 0 ≤ g x := fun _ ↦ measureReal_nonneg
  have hg1 : ∀ x, g x ≤ 1 := fun _ ↦ measureReal_le_one
  obtain ⟨u, v, p, hu_supp, hv_supp, hu0, hu1, hv1, hp0, hp1, hmean, hle_int⟩ :=
    exists_twoPoint_integral_le_of_prob ν hν_nn hν_int hν_mean g hg_meas hg0 hg1
  let ν' := twoPointMeasure u v p hp0 hp1
  let E_prod : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 + q.2 < lam}
  have hE_prod_meas : MeasurableSet E_prod :=
    measurableSet_lt (measurable_fst.add measurable_snd) measurable_const
  have h_eval_prod : ∀ (η : Measure ℝ) [IsProbabilityMeasure η],
      ((μ.map T).prod η).real E_prod = ∫ x, g x ∂η := by
    intro η _
    have h_meas_eq : ((μ.map T).prod η) E_prod = ∫⁻ x, ENNReal.ofReal (g x) ∂η := by
      rw [Measure.prod_apply_symm hE_prod_meas]
      refine lintegral_congr fun x ↦ ?_
      have hpre : (fun t ↦ (t, x)) ⁻¹' E_prod = Set.Iio (lam - x) := by
        ext t
        exact lt_sub_iff_add_lt.symm
      rw [hpre, ofReal_measureReal]
    rw [Measure.real_def, h_meas_eq]
    have h_toReal : ∫ x, g x ∂η = (∫⁻ x, ENNReal.ofReal (g x) ∂η).toReal := by
      have hg_eq : ∀ x, g x = (ENNReal.ofReal (g x)).toReal := fun x ↦
        (ENNReal.toReal_ofReal (hg0 x)).symm
      calc ∫ x, g x ∂η
          = ∫ x, (ENNReal.ofReal (g x)).toReal ∂η := by simp_rw [← hg_eq]
        _ = (∫⁻ x, ENNReal.ofReal (g x) ∂η).toReal :=
            integral_toReal (ENNReal.measurable_ofReal.comp hg_meas).aemeasurable
              (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
    exact h_toReal.symm
  have h_lhs : (μ.prod ν').real {z | T z.1 + z.2 < lam} = ∫ x, g x ∂ν' := by
    have hmap : ((μ.prod ν').map (Prod.map T id)) = (μ.map T).prod ν' := by
      rw [← Measure.map_prod_map_of_aemeasurable μ ν' hT_meas aemeasurable_id, Measure.map_id]
    have hpre : {z : Ω × ℝ | T z.1 + z.2 < lam} = (Prod.map T id) ⁻¹' E_prod := rfl
    have hmeas_map : AEMeasurable (Prod.map T id) (μ.prod ν') :=
      hT_meas.prodMap aemeasurable_id
    rw [hpre, ← map_measureReal_apply_of_aemeasurable hmeas_map hE_prod_meas, hmap]
    exact h_eval_prod ν'
  have h_rhs : μ.real {ω | T ω + X ω < lam} = ∫ x, g x ∂ν := by
    have hmap : μ.map (fun ω ↦ (T ω, X ω)) = (μ.map T).prod ν :=
      h_indep.map_prod_eq_prod_map_map hT_meas hX_int.aemeasurable
    have hpre : {ω : Ω | T ω + X ω < lam} = (fun ω ↦ (T ω, X ω)) ⁻¹' E_prod := rfl
    have hmeas_map : AEMeasurable (fun ω ↦ (T ω, X ω)) μ :=
      hT_meas.prodMk hX_int.aemeasurable
    rw [hpre, ← map_measureReal_apply_of_aemeasurable hmeas_map hE_prod_meas, hmap]
    exact h_eval_prod ν
  have h_le : (μ.prod ν').real {z | T z.1 + z.2 < lam} ≤ μ.real {ω | T ω + X ω < lam} := by
    rw [h_lhs, h_rhs, integral_twoPointMeasure g]
    exact hle_int
  exact ⟨u, v, p, hp0, hp1, isTwoPointUnitMeasure_twoPointMeasure hu0 hu1 hv1 hp0 hp1 hmean,
    hu_supp, hv_supp, h_le⟩

/-- **Two-value reduction**: given independent `T, X : Ω → ℝ` with `X ≥ 0` a.e. and
`𝔼[X] = 1`, we may replace `X` by a two-point unit-mean distribution supported on
`(μ.map X).support` without increasing `ℙ[T + X < lam]`. -/
theorem lemma_two_values {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T X : Ω → ℝ) (h_indep : IndepFun T X μ)
    (hT_meas : AEMeasurable T μ) (hX_int : Integrable X μ) (hX_nn : 0 ≤ᵐ[μ] X)
    (hX_mean : ∫ ω, X ω ∂μ = 1) (lam : ℝ) :
    ∃ u v p : ℝ, ∃ (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      IsTwoPointUnitMeasure (twoPointMeasure u v p hp0 hp1) ∧
      (twoPointMeasure u v p hp0 hp1).support ⊆ (μ.map X).support ∧
      (μ.prod (twoPointMeasure u v p hp0 hp1)).real {z | T z.1 + z.2 < lam} ≤
        μ.real {ω | T ω + X ω < lam} := by
  obtain ⟨u, v, p, hp0, hp1, hunit, hu_supp, hv_supp, hle⟩ :=
    lemma_two_values_aux μ T X h_indep hT_meas hX_int hX_nn hX_mean lam
  refine ⟨u, v, p, hp0, hp1, hunit, ?_, hle⟩
  intro x hx
  rcases twoPointMeasure_support_subset hx with rfl | rfl
  · exact hu_supp
  · exact hv_supp

/-- Finite-support specialization of `lemma_two_values`: when `X` takes values in a `Finset ℝ`
`S`, the two support points satisfy `u ∈ S` and `v ∈ S`. -/
theorem lemma_two_values_finite {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T X : Ω → ℝ) (h_indep : IndepFun T X μ)
    (hT_meas : AEMeasurable T μ) (hX_int : Integrable X μ) (hX_nn : 0 ≤ᵐ[μ] X)
    (hX_mean : ∫ ω, X ω ∂μ = 1) (lam : ℝ) (S : Finset ℝ) (hXS : ∀ ω, X ω ∈ S) :
    ∃ u v p : ℝ, ∃ (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      IsTwoPointUnitMeasure (twoPointMeasure u v p hp0 hp1) ∧
      u ∈ S ∧ v ∈ S ∧
      (μ.prod (twoPointMeasure u v p hp0 hp1)).real {z | T z.1 + z.2 < lam} ≤
        μ.real {ω | T ω + X ω < lam} := by
  obtain ⟨u, v, p, hp0, hp1, hunit, hu_supp, hv_supp, hle⟩ :=
    lemma_two_values_aux μ T X h_indep hT_meas hX_int hX_nn hX_mean lam
  have hmap_compl : (μ.map X) (S : Set ℝ)ᶜ = 0 := by
    have hS_meas : MeasurableSet (S : Set ℝ)ᶜ := S.finite_toSet.isClosed.measurableSet.compl
    rw [Measure.map_apply_of_aemeasurable hX_int.aemeasurable hS_meas]
    have hempty : X ⁻¹' (S : Set ℝ)ᶜ = ∅ := by
      ext ω
      simp [hXS ω]
    rw [hempty, measure_empty]
  have hsupp_sub : (μ.map X).support ⊆ (S : Set ℝ) :=
    Measure.support_subset_of_isClosed S.finite_toSet.isClosed (mem_ae_iff.mpr hmap_compl)
  exact ⟨u, v, p, hp0, hp1, hunit, hsupp_sub hu_supp, hsupp_sub hv_supp, hle⟩

end SingleReduction

/-! ### Coordinate-by-coordinate reduction for independent families -/

section ProductReduction

private lemma single_coord_replace {m : ℕ} (η : Fin (m + 1) → Measure ℝ)
    (hη_prob : ∀ i, IsProbabilityMeasure (η i)) (hη_nn : ∀ i, η i (Set.Ici 0)ᶜ = 0)
    (hη_int : ∀ i, Integrable id (η i)) (hη_mean : ∀ i, ∫ x : ℝ, x ∂(η i) = 1)
    (j : Fin (m + 1)) (lam : ℝ) :
    ∃ ν' : Measure ℝ, IsTwoPointUnitMeasure ν' ∧
      (Measure.pi (Function.update η j ν')).real {x | ∑ i, x i < lam} ≤
        (Measure.pi η).real {x | ∑ i, x i < lam} := by
  let μ_rest : Measure (Fin m → ℝ) := Measure.pi fun k : Fin m ↦ η (j.succAbove k)
  let μ' : Measure ((Fin m → ℝ) × ℝ) := μ_rest.prod (η j)
  have : IsProbabilityMeasure μ_rest := inferInstance
  have : IsProbabilityMeasure (η j) := hη_prob j
  let T_base : (Fin m → ℝ) → ℝ := fun w ↦ ∑ k : Fin m, w k
  have hT_base_meas : Measurable T_base :=
    Finset.measurable_sum Finset.univ fun k _ ↦ measurable_pi_apply k
  let T' : (Fin m → ℝ) × ℝ → ℝ := fun z ↦ T_base z.1
  let X' : (Fin m → ℝ) × ℝ → ℝ := fun z ↦ z.2
  have h_indep : IndepFun T' X' μ' := indepFun_prod hT_base_meas measurable_id
  have hT'_meas : AEMeasurable T' μ' := (hT_base_meas.comp measurable_fst).aemeasurable
  have hmap_snd : μ'.map Prod.snd = η j := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hX'_int : Integrable X' μ' := by
    have h1 : Integrable id (μ'.map Prod.snd) := hmap_snd ▸ hη_int j
    exact (integrable_map_measure aestronglyMeasurable_id measurable_snd.aemeasurable).mp h1
  have hX'_nn : 0 ≤ᵐ[μ'] X' := by
    have hnn_j : ∀ᵐ x ∂(η j), (0 : ℝ) ≤ x := ae_iff.mpr (hη_nn j)
    exact Measure.quasiMeasurePreserving_snd.ae hnn_j
  have hX'_mean : ∫ z, X' z ∂μ' = 1 := by
    change ∫ z, id z.2 ∂μ' = 1
    rw [← integral_map measurable_snd.aemeasurable aestronglyMeasurable_id, hmap_snd]
    exact hη_mean j
  obtain ⟨u, v, p, hp0, hp1, hunit, _, hle⟩ :=
    lemma_two_values μ' T' X' h_indep hT'_meas hX'_int hX'_nn hX'_mean lam
  let ν' := twoPointMeasure u v p hp0 hp1
  let η' := Function.update η j ν'
  have : ∀ i, IsProbabilityMeasure (η' i) := by
    intro i
    by_cases hij : i = j
    · subst hij
      simpa only [η', Function.update_self] using hunit.1
    · rw [show η' i = η i from Function.update_of_ne hij ν' η]
      exact hη_prob i
  let φ : (Fin (m + 1) → ℝ) → (Fin m → ℝ) × ℝ :=
    Prod.swap ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j
  let S_sum : Set (Fin (m + 1) → ℝ) := {x | ∑ i, x i < lam}
  let S_prod : Set ((Fin m → ℝ) × ℝ) := {z | T' z + X' z < lam}
  have hS_prod_meas : MeasurableSet S_prod :=
    measurableSet_lt ((hT_base_meas.comp measurable_fst).add measurable_snd) measurable_const
  have hpre_φ : S_sum = φ ⁻¹' S_prod := by
    ext x
    change (∑ i, x i < lam) ↔
      (∑ k : Fin m, x (j.succAbove k)) + x j < lam
    rw [Fin.sum_univ_succAbove x j, add_comm]
  have hφ_η : MeasurePreserving φ (Measure.pi η) μ' :=
    MeasurePreserving.comp Measure.measurePreserving_swap (measurePreserving_piFinSuccAbove η j)
  have h_rhs : (Measure.pi η).real S_sum = μ'.real S_prod := by
    rw [hpre_φ, Measure.real_def, hφ_η.measure_preimage hS_prod_meas.nullMeasurableSet]
    rfl
  have h_rest_eq :
      (fun k : Fin m ↦ η' (j.succAbove k)) = (fun k : Fin m ↦ η (j.succAbove k)) := by
    funext k
    exact Function.update_of_ne (Fin.succAbove_ne j k) ν' η
  have hφ_η' : MeasurePreserving φ (Measure.pi η') (μ_rest.prod ν') := by
    have hmp := MeasurePreserving.comp Measure.measurePreserving_swap
      (measurePreserving_piFinSuccAbove η' j)
    simpa only [η', Function.update_self, h_rest_eq] using hmp
  have h_lhs1 : (Measure.pi η').real S_sum = (μ_rest.prod ν').real S_prod := by
    rw [hpre_φ, Measure.real_def, hφ_η'.measure_preimage hS_prod_meas.nullMeasurableSet]
    rfl
  have h_lhs2 : (μ'.prod ν').real {z | T' z.1 + z.2 < lam} = (μ_rest.prod ν').real S_prod := by
    have hmap_fst : μ'.map Prod.fst = μ_rest := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hmap : (μ'.prod ν').map (Prod.map Prod.fst id) = μ_rest.prod ν' := by
      rw [← Measure.map_prod_map μ' ν' measurable_fst measurable_id, hmap_fst, Measure.map_id]
    have hpre : {z : ((Fin m → ℝ) × ℝ) × ℝ | T' z.1 + z.2 < lam} =
        (Prod.map Prod.fst id) ⁻¹' S_prod := rfl
    rw [hpre, ← map_measureReal_apply (measurable_fst.prodMap measurable_id) hS_prod_meas, hmap]
  refine ⟨ν', hunit, ?_⟩
  change (Measure.pi η').real S_sum ≤ (Measure.pi η).real S_sum
  rw [h_lhs1, ← h_lhs2, h_rhs]
  exact hle

/-- **Joint reduction to independent two-point unit-mean variables**: given mutually independent
nonnegative integrable random variables `X_0, ..., X_{n-1}` with `𝔼[X_i] ≤ 1`, there exist
two-point unit-mean probability measures `ν_0, ..., ν_{n-1}` such that
`ℙ_{∏ ν_i}[∑ x_i < λ] ≤ ℙ[∑ X_i < λ]`. -/
theorem exists_pi_twoPointUnitMeasure_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (X : Fin n → Ω → ℝ) (h_indep : iIndepFun X μ)
    (h_int : ∀ i, Integrable (X i) μ) (h_nn : ∀ i, 0 ≤ᵐ[μ] X i)
    (h_mean : ∀ i, ∫ ω, X i ω ∂μ ≤ 1) (lam : ℝ) :
    ∃ ν : Fin n → Measure ℝ, (∀ i, IsTwoPointUnitMeasure (ν i)) ∧
      (Measure.pi ν).real {x | ∑ i, x i < lam} ≤ μ.real {ω | ∑ i, X i ω < lam} := by
  let c : Fin n → ℝ := fun i ↦ 1 - ∫ ω, X i ω ∂μ
  have hc_nn : ∀ i, 0 ≤ c i := fun i ↦ sub_nonneg.mpr (h_mean i)
  let X' : Fin n → Ω → ℝ := fun i ω ↦ X i ω + c i
  have hX'_int : ∀ i, Integrable (X' i) μ := fun i ↦
    (h_int i).add (integrable_const (c i))
  have hX'_nn : ∀ i, 0 ≤ᵐ[μ] X' i := by
    intro i
    filter_upwards [h_nn i] with ω hω
    dsimp only [Pi.zero_apply] at hω
    exact add_nonneg hω (hc_nn i)
  have hX'_mean : ∀ i, ∫ ω, X' i ω ∂μ = 1 := by
    intro i
    rw [integral_add (h_int i) (integrable_const (c i)), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    dsimp only [c]
    ring
  have hX'_indep : iIndepFun X' μ :=
    h_indep.comp (fun i x ↦ x + c i) fun i ↦ measurable_id.add_const (c i)
  have h_shift_le : μ.real {ω | ∑ i, X' i ω < lam} ≤ μ.real {ω | ∑ i, X i ω < lam} := by
    refine measureReal_mono (fun ω hω ↦ ?_)
    have hsum : ∑ i, X i ω ≤ ∑ i, X' i ω :=
      Finset.sum_le_sum fun i _ ↦ le_add_of_nonneg_right (hc_nn i)
    exact lt_of_le_of_lt hsum hω
  let ν₀ : Fin n → Measure ℝ := fun i ↦ μ.map (X' i)
  have hν₀_prob : ∀ i, IsProbabilityMeasure (ν₀ i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hX'_int i).aemeasurable).mpr inferInstance
  have hν₀_nn : ∀ i, ν₀ i (Set.Ici 0)ᶜ = 0 := by
    intro i
    rw [Measure.map_apply_of_aemeasurable (hX'_int i).aemeasurable measurableSet_Ici.compl]
    exact ae_iff.mp (hX'_nn i)
  have hν₀_int : ∀ i, Integrable id (ν₀ i) := fun i ↦
    (integrable_map_measure aestronglyMeasurable_id (hX'_int i).aemeasurable).mpr (hX'_int i)
  have hν₀_mean : ∀ i, ∫ x : ℝ, x ∂(ν₀ i) = 1 := by
    intro i
    change ∫ y : ℝ, id y ∂(μ.map (X' i)) = 1
    rw [integral_map (hX'_int i).aemeasurable aestronglyMeasurable_id]
    exact hX'_mean i
  have h_pi_eq : (Measure.pi ν₀).real {x | ∑ i, x i < lam} =
      μ.real {ω | ∑ i, X' i ω < lam} := by
    have hmap : μ.map (fun ω i ↦ X' i ω) = Measure.pi ν₀ :=
      hX'_indep.map_fun_eq_pi_map fun i ↦ (hX'_int i).aemeasurable
    have hmeas_sum : MeasurableSet {x : Fin n → ℝ | ∑ i, x i < lam} :=
      measurableSet_lt (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
        measurable_const
    have hae : AEMeasurable (fun ω i ↦ X' i ω) μ :=
      AEMeasurable.of_eval fun i ↦ (hX'_int i).aemeasurable
    rw [← hmap, map_measureReal_apply_of_aemeasurable hae hmeas_sum]
    rfl
  cases n with
  | zero =>
    refine ⟨ν₀, fun i ↦ i.elim0, ?_⟩
    rw [h_pi_eq]
    exact h_shift_le
  | succ m =>
    have h_ind : ∀ k : ℕ, k ≤ m + 1 →
        ∃ η : Fin (m + 1) → Measure ℝ,
          (∀ i, IsProbabilityMeasure (η i) ∧ η i (Set.Ici 0)ᶜ = 0 ∧
            Integrable id (η i) ∧ ∫ x : ℝ, x ∂(η i) = 1) ∧
          (∀ i : Fin (m + 1), (i : ℕ) < k → IsTwoPointUnitMeasure (η i)) ∧
          (Measure.pi η).real {x | ∑ i, x i < lam} ≤
            (Measure.pi ν₀).real {x | ∑ i, x i < lam} := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨ν₀, fun i ↦ ⟨hν₀_prob i, hν₀_nn i, hν₀_int i, hν₀_mean i⟩,
          fun i hi ↦ absurd hi (Nat.not_lt_zero _), le_rfl⟩
      | succ k ih =>
        intro hk
        obtain ⟨η, hη_prop, hη_two, hη_le⟩ := ih (Nat.le_of_succ_le hk)
        let j : Fin (m + 1) := ⟨k, hk⟩
        obtain ⟨ν', hν'_unit, h_step⟩ := single_coord_replace η
          (fun i ↦ (hη_prop i).1) (fun i ↦ (hη_prop i).2.1)
          (fun i ↦ (hη_prop i).2.2.1) (fun i ↦ (hη_prop i).2.2.2) j lam
        refine ⟨Function.update η j ν', fun i ↦ ?_, fun i hi ↦ ?_, h_step.trans hη_le⟩
        · by_cases hij : i = j
          · subst hij
            rw [Function.update_self]
            exact ⟨hν'_unit.1, hν'_unit.compl_Ici_zero, hν'_unit.integrable_id,
              hν'_unit.2.choose_spec.choose_spec.2.2.2.2⟩
          · rw [Function.update_of_ne hij]
            exact hη_prop i
        · by_cases hij : i = j
          · subst hij
            rw [Function.update_self]
            exact hν'_unit
          · rw [Function.update_of_ne hij]
            have hne : (i : ℕ) ≠ k := fun h ↦ hij (Fin.ext h)
            exact hη_two i (lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hne)
    obtain ⟨η, _, hη_two, hη_le⟩ := h_ind (m + 1) le_rfl
    exact ⟨η, fun i ↦ hη_two i i.isLt, hη_le.trans (h_pi_eq ▸ h_shift_le)⟩

end ProductReduction

end Papers.arxiv_2610_10380
