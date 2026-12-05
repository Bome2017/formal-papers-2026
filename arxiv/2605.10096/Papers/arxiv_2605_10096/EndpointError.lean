module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Randomly Shifted Steinhaus
   Longimeters and Buffon Discrepancy", arXiv:2605.10096, https://arxiv.org/abs/2605.10096.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10096.Defs

import PaperLib.Probability.Concentration.BoundedDifferences
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Basic
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Uniform Endpoint Error Estimate (`lem:endpoint`)

Formalizes Section 4 ("The Endpoint Error") of Samuel Korsky's paper
*Randomly Shifted Steinhaus Longimeters and Buffon Discrepancy* (`arXiv:2605.10096`),
proving Lemma `\label{lem:endpoint}` under standard Lean axioms:

1. **Step 1 — Fixed pairs**: exact ceiling formula for `intersectionCount n ε u k x y`,
   bounded-oscillation `|endpointErrorTerm n ε u₁ k x y - endpointErrorTerm n ε u₂ k x y| ≤ 1`,
   exact expectation `∫ u, (intersectionCount n ε u k x y : ℝ) ∂(uniformMeasure 0 1) = (b - a) / ε`
   and centering `∫ u, totalEndpointError n ε u x y ∂(uniformShiftMeasure n) = 0`, and
   McDiarmid/Hoeffding concentration via `HasBoundedDifferences.measureReal_abs_sub_integral_ge_le`.
2. **Step 2 — Deterministic endpoint net**: volumetric `δ`-cover of `Ω` via
   `TauCeti.exists_finset_isCover_of_subset_closedBall` of size `≤ C_net * δ ^ (-2 : ℝ) ≤ R ^ 2`,
   and union bound over `P ×ˢ P`.
3. **Step 3 — Unstable net points**: `isUnstableDir` and `unstableCount`, exact `2 * δ / ε`
   instability probability via `Function.Periodic.intervalIntegral_add_eq`, multiplicative Chernoff
   bound via `iIndepFun.mgf_sum_le_exp_mul_exp_sub_one` at `t = Real.log 5`, and union bound over
   `P`.
4. **Step 4 — Perturbation & net extension**: deterministic perturbation bound comparing
   `totalEndpointError n ε u x y` to `totalEndpointError n ε u p q` on `‖x - p‖ ≤ δ`, `‖y - q‖ ≤ δ`,
   yielding both `uniform_endpoint_error_event` (explicit `MeasurableSet` witness) and
   `uniform_endpoint_error` / `uniform_endpoint_error_sSup`.

## Main declarations

* `Papers.arxiv_2605_10096.intersectionCount_eq_floor_or_floor_add_one`
* `Papers.arxiv_2605_10096.abs_endpointErrorTerm_le_one`
* `Papers.arxiv_2605_10096.abs_endpointErrorTerm_sub_le_one`
* `Papers.arxiv_2605_10096.integral_totalEndpointError`
* `Papers.arxiv_2605_10096.fixed_pair_hoeffding`
* `Papers.arxiv_2605_10096.exists_net_of_isCompact`
* `Papers.arxiv_2605_10096.isUnstableDir`, `Papers.arxiv_2605_10096.unstableCount`
* `Papers.arxiv_2605_10096.measureReal_isUnstableDir_eq`
* `Papers.arxiv_2605_10096.unstableCount_chernoff`
* `Papers.arxiv_2605_10096.abs_totalEndpointError_sub_le`
* `Papers.arxiv_2605_10096.uniform_endpoint_error_event`
* `Papers.arxiv_2605_10096.uniform_endpoint_error`
* `Papers.arxiv_2605_10096.uniform_endpoint_error_sSup`

## Source correspondence

* `Buffon_Discrepancy.tex` (`arXiv:2605.10096`):
  - Section 4, lines 276–574: Lemma `\label{lem:endpoint}` and Subsections 4.1–4.4.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_10096

/-! ### 1. Fixed Pairs: Lattice Count, Expectation, and Hoeffding Concentration -/

private lemma shifted_lattice_set_eq_finset_Ico {a b ε u : ℝ} (hε : 0 < ε) :
    {q : ℤ | ε * ((q : ℝ) + u) ∈ Set.Ico a b} =
      ↑(Finset.Ico ⌈a / ε - u⌉ ⌈b / ε - u⌉) := by
  ext q
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Ico, Set.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Int.ceil_le.mpr ?_, Int.lt_ceil.mpr ?_⟩
    · rw [sub_le_iff_le_add, div_le_iff₀ hε]
      linarith
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hε]
      linarith
  · rintro ⟨h1, h2⟩
    have h1' : a / ε - u ≤ (q : ℝ) := Int.ceil_le.mp h1
    have h2' : (q : ℝ) < b / ε - u := Int.lt_ceil.mp h2
    constructor
    · have hm := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp h1') hε.le
      rwa [mul_div_cancel₀ _ hε.ne'] at hm
    · have hm := mul_lt_mul_of_pos_left (lt_sub_iff_add_lt.mp h2') hε
      rwa [mul_div_cancel₀ _ hε.ne'] at hm

private lemma card_shifted_lattice_Ico {a b ε u : ℝ} (hab : a ≤ b) (hε : 0 < ε) :
    ({q : ℤ | ε * ((q : ℝ) + u) ∈ Set.Ico a b}.ncard : ℝ) =
      (⌈b / ε - u⌉ : ℝ) - (⌈a / ε - u⌉ : ℝ) := by
  rw [shifted_lattice_set_eq_finset_Ico hε, Set.ncard_coe_finset]
  have hLU : ⌈a / ε - u⌉ ≤ ⌈b / ε - u⌉ :=
    Int.ceil_le_ceil (sub_le_sub_right (div_le_div_of_nonneg_right hab hε.le) u)
  have hcard : (Finset.Ico ⌈a / ε - u⌉ ⌈b / ε - u⌉).card =
      (⌈b / ε - u⌉ - ⌈a / ε - u⌉).toNat := Int.card_Ico _ _
  have hz : ((Finset.Ico ⌈a / ε - u⌉ ⌈b / ε - u⌉).card : ℤ) = ⌈b / ε - u⌉ - ⌈a / ε - u⌉ := by
    rw [hcard, Int.toNat_of_nonneg (sub_nonneg.mpr hLU)]
  exact_mod_cast hz

theorem intersectionCount_eq_ceil_sub_ceil {n : ℕ} {ε : ℝ} (hε : 0 < ε) (u : ℝ) (k : Fin n)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    (intersectionCount n ε u k x y : ℝ) =
      (⌈projMax n k x y / ε - u⌉ : ℝ) - (⌈projMin n k x y / ε - u⌉ : ℝ) := by
  rw [intersectionCount_def]
  exact card_shifted_lattice_Ico (projMin_le_projMax n k x y) hε

theorem intersectionCount_eq_floor_or_floor_add_one {n : ℕ} {ε : ℝ} (hε : 0 < ε) (u : ℝ)
    (k : Fin n) (x y : EuclideanSpace ℝ (Fin 2)) :
    (intersectionCount n ε u k x y : ℤ) = ⌊(projMax n k x y - projMin n k x y) / ε⌋ ∨
      (intersectionCount n ε u k x y : ℤ) =
        ⌊(projMax n k x y - projMin n k x y) / ε⌋ + 1 := by
  set a : ℝ := projMin n k x y
  set b : ℝ := projMax n k x y
  set d : ℝ := (b - a) / ε
  have hN : (intersectionCount n ε u k x y : ℝ) = (⌈b / ε - u⌉ : ℝ) - (⌈a / ε - u⌉ : ℝ) :=
    intersectionCount_eq_ceil_sub_ceil hε u k x y
  have ha1 : a / ε - u ≤ (⌈a / ε - u⌉ : ℝ) := Int.le_ceil _
  have ha2 : (⌈a / ε - u⌉ : ℝ) < a / ε - u + 1 := Int.ceil_lt_add_one _
  have hb1 : b / ε - u ≤ (⌈b / ε - u⌉ : ℝ) := Int.le_ceil _
  have hb2 : (⌈b / ε - u⌉ : ℝ) < b / ε - u + 1 := Int.ceil_lt_add_one _
  have hd_eq : d = (b / ε - u) - (a / ε - u) := by
    simp only [d]
    ring
  have hf1 : (⌊d⌋ : ℝ) ≤ d := Int.floor_le d
  have hf2 : d < (⌊d⌋ : ℝ) + 1 := Int.lt_floor_add_one d
  have hlow_real : (⌊d⌋ : ℝ) - 1 < (intersectionCount n ε u k x y : ℝ) := by linarith
  have hhigh_real : (intersectionCount n ε u k x y : ℝ) < (⌊d⌋ : ℝ) + 2 := by linarith
  have hlow : ⌊d⌋ - 1 < (intersectionCount n ε u k x y : ℤ) := by exact_mod_cast hlow_real
  have hhigh : (intersectionCount n ε u k x y : ℤ) < ⌊d⌋ + 2 := by exact_mod_cast hhigh_real
  omega

theorem abs_endpointErrorTerm_le_one {n : ℕ} {ε : ℝ} (hε : 0 < ε) (u : ℝ) (k : Fin n)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    |endpointErrorTerm n ε u k x y| ≤ 1 := by
  rw [endpointErrorTerm_def]
  set d : ℝ := (projMax n k x y - projMin n k x y) / ε
  rcases intersectionCount_eq_floor_or_floor_add_one hε u k x y with h | h
  · have hR : (intersectionCount n ε u k x y : ℝ) = (⌊d⌋ : ℝ) := by exact_mod_cast h
    rw [hR, abs_le]
    constructor <;> linarith [Int.floor_le d, Int.lt_floor_add_one d]
  · have hR : (intersectionCount n ε u k x y : ℝ) = (⌊d⌋ : ℝ) + 1 := by exact_mod_cast h
    rw [hR, abs_le]
    constructor <;> linarith [Int.floor_le d, Int.lt_floor_add_one d]

theorem abs_endpointErrorTerm_sub_le_one {n : ℕ} {ε : ℝ} (hε : 0 < ε) (u₁ u₂ : ℝ) (k : Fin n)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    |endpointErrorTerm n ε u₁ k x y - endpointErrorTerm n ε u₂ k x y| ≤ 1 := by
  rw [endpointErrorTerm_def, endpointErrorTerm_def]
  set d : ℝ := (projMax n k x y - projMin n k x y) / ε
  have hsub :
      ((intersectionCount n ε u₁ k x y : ℝ) - d) -
        ((intersectionCount n ε u₂ k x y : ℝ) - d) =
      (intersectionCount n ε u₁ k x y : ℝ) - (intersectionCount n ε u₂ k x y : ℝ) := by
    ring
  rw [hsub]
  rcases intersectionCount_eq_floor_or_floor_add_one hε u₁ k x y with h1 | h1 <;>
    rcases intersectionCount_eq_floor_or_floor_add_one hε u₂ k x y with h2 | h2
  · have h1R : (intersectionCount n ε u₁ k x y : ℝ) = (⌊d⌋ : ℝ) := by exact_mod_cast h1
    have h2R : (intersectionCount n ε u₂ k x y : ℝ) = (⌊d⌋ : ℝ) := by exact_mod_cast h2
    rw [h1R, h2R, sub_self, abs_zero]
    norm_num
  · have h1R : (intersectionCount n ε u₁ k x y : ℝ) = (⌊d⌋ : ℝ) := by exact_mod_cast h1
    have h2R : (intersectionCount n ε u₂ k x y : ℝ) = (⌊d⌋ : ℝ) + 1 := by exact_mod_cast h2
    rw [h1R, h2R, abs_le]
    constructor <;> linarith
  · have h1R : (intersectionCount n ε u₁ k x y : ℝ) = (⌊d⌋ : ℝ) + 1 := by exact_mod_cast h1
    have h2R : (intersectionCount n ε u₂ k x y : ℝ) = (⌊d⌋ : ℝ) := by exact_mod_cast h2
    rw [h1R, h2R, abs_le]
    constructor <;> linarith
  · have h1R : (intersectionCount n ε u₁ k x y : ℝ) = (⌊d⌋ : ℝ) + 1 := by exact_mod_cast h1
    have h2R : (intersectionCount n ε u₂ k x y : ℝ) = (⌊d⌋ : ℝ) + 1 := by exact_mod_cast h2
    rw [h1R, h2R, sub_self, abs_zero]
    norm_num

theorem measurable_intersectionCount {n : ℕ} {ε : ℝ} (hε : 0 < ε) (k : Fin n)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    Measurable fun u : ℝ ↦ (intersectionCount n ε u k x y : ℝ) := by
  have h_eq : (fun u : ℝ ↦ (intersectionCount n ε u k x y : ℝ)) =
      fun u ↦ (⌈projMax n k x y / ε - u⌉ : ℝ) - (⌈projMin n k x y / ε - u⌉ : ℝ) := by
    funext u
    exact intersectionCount_eq_ceil_sub_ceil hε u k x y
  rw [h_eq]
  have h1 : Measurable fun u : ℝ ↦ (⌈projMax n k x y / ε - u⌉ : ℝ) :=
    measurable_from_top.comp (Int.measurable_ceil.comp (measurable_const.sub measurable_id))
  have h2 : Measurable fun u : ℝ ↦ (⌈projMin n k x y / ε - u⌉ : ℝ) :=
    measurable_from_top.comp (Int.measurable_ceil.comp (measurable_const.sub measurable_id))
  exact h1.sub h2

theorem measurable_endpointErrorTerm {n : ℕ} {ε : ℝ} (hε : 0 < ε) (k : Fin n)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    Measurable fun u : ℝ ↦ endpointErrorTerm n ε u k x y := by
  have h_eq : (fun u : ℝ ↦ endpointErrorTerm n ε u k x y) =
      fun u ↦ (intersectionCount n ε u k x y : ℝ) -
        (projMax n k x y - projMin n k x y) / ε := by
    funext u
    exact endpointErrorTerm_def n ε u k x y
  rw [h_eq]
  exact (measurable_intersectionCount hε k x y).sub measurable_const

theorem measurable_totalEndpointError {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    Measurable fun u : Fin n → ℝ ↦ totalEndpointError n ε u x y := by
  have h_eq : (fun u : Fin n → ℝ ↦ totalEndpointError n ε u x y) =
      fun u ↦ ∑ k : Fin n, endpointErrorTerm n ε (u k) k x y := by
    funext u
    exact totalEndpointError_def n ε u x y
  rw [h_eq]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    (measurable_endpointErrorTerm hε k x y).comp (measurable_pi_apply k)

private lemma intervalIntegrable_indicator_one {s : Set ℝ} (hs : MeasurableSet s) (a b : ℝ) :
    IntervalIntegrable (s.indicator (fun _ ↦ (1 : ℝ))) volume a b := by
  classical
  refine IntegrableOn.intervalIntegrable ?_
  refine (integrableOn_const (C := (1 : ℝ)) (hs := isCompact_uIcc.measure_lt_top.ne)).mono'
    ((measurable_const.indicator hs).aestronglyMeasurable.restrict) ?_
  refine ae_of_all _ fun x ↦ ?_
  rw [Real.norm_eq_abs, Set.indicator_apply]
  split_ifs <;> norm_num

private lemma intersectionCount_eq_finset_sum_indicator {n : ℕ} {ε : ℝ} (hε : 0 < ε) (k : Fin n)
    (x y : EuclideanSpace ℝ (Fin 2)) (M₁ M₂ : ℤ)
    (hM₁ : M₁ ≤ ⌊projMin n k x y / ε - 1⌋) (hM₂ : ⌈projMax n k x y / ε⌉ ≤ M₂)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (intersectionCount n ε u k x y : ℝ) =
      ∑ q ∈ Finset.Icc M₁ M₂,
        (Set.Ico (projMin n k x y) (projMax n k x y)).indicator
          (fun _ ↦ (1 : ℝ)) (ε * u + ε * (q : ℝ)) := by
  classical
  set a : ℝ := projMin n k x y
  set b : ℝ := projMax n k x y
  change M₁ ≤ ⌊a / ε - 1⌋ at hM₁
  change ⌈b / ε⌉ ≤ M₂ at hM₂
  have hsub : {q : ℤ | ε * ((q : ℝ) + u) ∈ Set.Ico a b} =
      ↑((Finset.Icc M₁ M₂).filter fun q : ℤ ↦ ε * ((q : ℝ) + u) ∈ Set.Ico a b) := by
    ext q
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun hq ↦ ⟨⟨?_, ?_⟩, hq⟩, fun hq ↦ hq.2⟩
    · have hq1 : a / ε - 1 ≤ (q : ℝ) := by
        have h1 : a ≤ ε * ((q : ℝ) + u) := hq.1
        have h2 : ε * ((q : ℝ) + u) ≤ ε * ((q : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hu.2 _) hε.le
        have h3 : a / ε ≤ (q : ℝ) + 1 := (div_le_iff₀ hε).mpr (by linarith)
        linarith
      have hq1' : (⌊a / ε - 1⌋ : ℝ) ≤ (q : ℝ) := (Int.floor_le _).trans hq1
      exact hM₁.trans (by exact_mod_cast hq1')
    · have hq2 : (q : ℝ) ≤ b / ε := by
        have h1 : ε * (q : ℝ) ≤ ε * ((q : ℝ) + u) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hu.1) hε.le
        have h2 : (q : ℝ) * ε < b := by linarith [hq.2]
        exact ((lt_div_iff₀ hε).mpr h2).le
      have hq2' : (q : ℝ) ≤ (⌈b / ε⌉ : ℝ) := hq2.trans (Int.le_ceil _)
      exact (Int.cast_le.mp hq2').trans hM₂
  rw [intersectionCount_def, hsub, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hmul : ε * ((q : ℝ) + u) = ε * u + ε * (q : ℝ) := by ring
  rw [hmul, Set.indicator_apply]
  split_ifs <;> norm_num

theorem integral_intersectionCount_uniformMeasure {n : ℕ} {ε : ℝ} (hε : 0 < ε) (k : Fin n)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    ∫ u, (intersectionCount n ε u k x y : ℝ) ∂(TauCeti.Probability.uniformMeasure 0 1) =
      (projMax n k x y - projMin n k x y) / ε := by
  set a : ℝ := projMin n k x y
  set b : ℝ := projMax n k x y
  have hab : a ≤ b := projMin_le_projMax n k x y
  set M₁ : ℤ := ⌊a / ε - 1⌋
  set M₂ : ℤ := ⌈b / ε⌉
  have hM_le : M₁ ≤ M₂ + 1 := by
    have h1 : (M₁ : ℝ) ≤ a / ε - 1 := Int.floor_le _
    have h2 : b / ε ≤ (M₂ : ℝ) := Int.le_ceil _
    have h3 : a / ε ≤ b / ε := div_le_div_of_nonneg_right hab hε.le
    have hreal : (M₁ : ℝ) ≤ (M₂ : ℝ) + 1 := by linarith
    exact_mod_cast hreal
  rw [TauCeti.Probability.integral_uniformMeasure (zero_le_one' ℝ)]
  norm_num only [sub_zero, inv_one, one_smul]
  have hcongr :
      ∫ u in (0 : ℝ)..1, (intersectionCount n ε u k x y : ℝ) =
        ∫ u in (0 : ℝ)..1, ∑ q ∈ Finset.Icc M₁ M₂,
          (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) (ε * u + ε * (q : ℝ)) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (zero_le_one' ℝ)] at hu
    exact intersectionCount_eq_finset_sum_indicator hε k x y M₁ M₂ le_rfl le_rfl hu
  rw [hcongr]
  have hint_q : ∀ q ∈ Finset.Icc M₁ M₂,
      Integrable (fun u ↦ (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) (ε * u + ε * (q : ℝ)))
        (volume.restrict (Set.Ioc 0 1)) := by
    intro q _
    have hmeas : MeasurableSet ((fun u : ℝ ↦ ε * u + ε * (q : ℝ)) ⁻¹' Set.Ico a b) :=
      measurableSet_Ico.preimage ((measurable_const.mul measurable_id).add measurable_const)
    have hind : (fun u : ℝ ↦ (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) (ε * u + ε * (q : ℝ))) =
        ((fun u : ℝ ↦ ε * u + ε * (q : ℝ)) ⁻¹' Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) := by
      funext u
      by_cases h : ε * u + ε * (q : ℝ) ∈ Set.Ico a b <;> simp [h]
    rw [hind]
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      ((measurable_const.indicator hmeas).aestronglyMeasurable.restrict) ?_
    refine ae_of_all _ fun u ↦ ?_
    classical
    rw [Real.norm_eq_abs, Set.indicator_apply]
    split_ifs <;> norm_num
  have hswap :
      (∫ u in (0 : ℝ)..1, ∑ q ∈ Finset.Icc M₁ M₂,
        (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) (ε * u + ε * (q : ℝ))) =
      ∑ q ∈ Finset.Icc M₁ M₂,
        ∫ u in (0 : ℝ)..1,
          (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) (ε * u + ε * (q : ℝ)) := by
    simp_rw [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
    exact MeasureTheory.integral_finsetSum (Finset.Icc M₁ M₂) hint_q
  rw [hswap]
  have hcomp : ∀ q : ℤ,
      (∫ u in (0 : ℝ)..1,
        (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) (ε * u + ε * (q : ℝ))) =
      ε⁻¹ * ∫ s in (ε * (q : ℝ))..(ε * ((q : ℝ) + 1)),
        (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) s := by
    intro q
    rw [intervalIntegral.integral_comp_mul_add _ hε.ne' (ε * (q : ℝ)), smul_eq_mul]
    congr 2 <;> ring
  simp_rw [hcomp, ← Finset.mul_sum]
  set N : ℕ := (M₂ + 1 - M₁).toNat
  have hN : (N : ℤ) = M₂ + 1 - M₁ := Int.toNat_of_nonneg (sub_nonneg.mpr hM_le)
  let pt : ℕ → ℝ := fun i ↦ ε * ((M₁ : ℝ) + (i : ℝ))
  have hsum_range :
      (∑ q ∈ Finset.Icc M₁ M₂,
        ∫ s in (ε * (q : ℝ))..(ε * ((q : ℝ) + 1)),
          (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) s) =
      ∑ i ∈ Finset.range N,
        ∫ s in pt i..pt (i + 1), (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) s := by
    have hIcc_eq : Finset.Icc M₁ M₂ = Finset.Ico M₁ (M₂ + 1) := rfl
    rw [hIcc_eq]
    refine Finset.sum_nbij' (fun q ↦ (q - M₁).toNat) (fun i ↦ M₁ + (i : ℤ))
      (fun q hq ↦ ?_) (fun i hi ↦ ?_) (fun q hq ↦ ?_) (fun i _ ↦ ?_) (fun q hq ↦ ?_)
    · rw [Finset.mem_Ico] at hq
      rw [Finset.mem_range]
      omega
    · rw [Finset.mem_range] at hi
      rw [Finset.mem_Ico]
      omega
    · rw [Finset.mem_Ico] at hq
      omega
    · simp
    · simp only [pt]
      have hqm : M₁ ≤ q := (Finset.mem_Ico.mp hq).1
      have hcast : ((q - M₁).toNat : ℝ) = (q : ℝ) - (M₁ : ℝ) := by
        have h1 : ((q - M₁).toNat : ℤ) = q - M₁ := Int.toNat_of_nonneg (sub_nonneg.mpr hqm)
        exact_mod_cast h1
      congr 2
      · rw [hcast]
        ring
      · rw [Nat.cast_add, Nat.cast_one, hcast]
        ring
  rw [hsum_range, intervalIntegral.sum_integral_adjacent_intervals (fun i _ ↦
    intervalIntegrable_indicator_one measurableSet_Ico (pt i) (pt (i + 1)))]
  have hpt0 : pt 0 < a := by
    have h1 : (M₁ : ℝ) ≤ a / ε - 1 := Int.floor_le _
    have h2 : ε * (M₁ : ℝ) ≤ ε * (a / ε - 1) := mul_le_mul_of_nonneg_left h1 hε.le
    have h3 : ε * (a / ε - 1) = a - ε := by field_simp
    simp only [pt, Nat.cast_zero, add_zero]
    linarith
  have hptN : b < pt N := by
    have h1 : b / ε ≤ (M₂ : ℝ) := Int.le_ceil _
    have hN' : (N : ℝ) = (M₂ : ℝ) + 1 - (M₁ : ℝ) := by exact_mod_cast hN
    have h2 : pt N = ε * ((M₂ : ℝ) + 1) := by
      simp only [pt, hN']
      ring
    have h3 : ε * (b / ε) ≤ ε * (M₂ : ℝ) := mul_le_mul_of_nonneg_left h1 hε.le
    rw [mul_div_cancel₀ _ hε.ne'] at h3
    linarith
  have hpt_le : pt 0 ≤ pt N := hpt0.le.trans (hab.trans hptN.le)
  rw [intervalIntegral.integral_of_le hpt_le, setIntegral_indicator measurableSet_Ico]
  have hinter : Set.Ioc (pt 0) (pt N) ∩ Set.Ico a b = Set.Ico a b := by
    refine Set.inter_eq_right.mpr fun s hs ↦ ⟨hpt0.trans_le hs.1, (hs.2.trans hptN).le⟩
  rw [hinter, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ico_of_le hab,
    div_eq_inv_mul]

theorem integral_totalEndpointError {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    ∫ u, totalEndpointError n ε u x y ∂(uniformShiftMeasure n) = 0 := by
  have h_eq : (fun u : Fin n → ℝ ↦ totalEndpointError n ε u x y) =
      fun u ↦ ∑ k : Fin n, endpointErrorTerm n ε (u k) k x y := by
    funext u
    exact totalEndpointError_def n ε u x y
  rw [h_eq]
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun u : Fin n → ℝ ↦ endpointErrorTerm n ε (u k) k x y)
        (uniformShiftMeasure n) := by
    intro k _
    refine (integrable_const (1 : ℝ)).mono'
      ((measurable_endpointErrorTerm hε k x y).comp (measurable_pi_apply k)).aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_endpointErrorTerm_le_one hε (u k) k x y
  rw [MeasureTheory.integral_finsetSum Finset.univ hint]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have mp : MeasurePreserving (Function.eval k) (uniformShiftMeasure n)
      (TauCeti.Probability.uniformMeasure 0 1) := by
    rw [uniformShiftMeasure_def]
    exact MeasureTheory.measurePreserving_eval
      (fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) k
  have hcomp :
      ∫ u, endpointErrorTerm n ε (u k) k x y ∂(uniformShiftMeasure n) =
        ∫ t, endpointErrorTerm n ε t k x y ∂(TauCeti.Probability.uniformMeasure 0 1) := by
    have hmap := MeasureTheory.integral_map (μ := uniformShiftMeasure n) (φ := Function.eval k)
      (measurable_pi_apply k).aemeasurable
      (measurable_endpointErrorTerm hε k x y).aestronglyMeasurable
    rw [mp.map_eq] at hmap
    exact hmap.symm
  rw [hcomp]
  have hterm : (fun t : ℝ ↦ endpointErrorTerm n ε t k x y) =
      fun t ↦ (intersectionCount n ε t k x y : ℝ) -
        (projMax n k x y - projMin n k x y) / ε := by
    funext t
    exact endpointErrorTerm_def n ε t k x y
  have hint_count : Integrable (fun t : ℝ ↦ (intersectionCount n ε t k x y : ℝ))
      (TauCeti.Probability.uniformMeasure 0 1) := by
    set C : ℝ := (projMax n k x y - projMin n k x y) / ε + 1
    refine (integrable_const C).mono' (measurable_intersectionCount hε k x y).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    have hbd := abs_endpointErrorTerm_le_one hε t k x y
    rw [endpointErrorTerm_def, abs_le] at hbd
    linarith [hbd.2]
  rw [hterm, integral_sub hint_count (integrable_const _),
    integral_intersectionCount_uniformMeasure hε k x y]
  simp

theorem fixed_pair_hoeffding {n : ℕ} {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : 0 ≤ s)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    (uniformShiftMeasure n).real {u | s ≤ |totalEndpointError n ε u x y|} ≤
      2 * Real.exp (-2 * s ^ 2 / n) := by
  have hbd : ProbabilityTheory.HasBoundedDifferences
      (fun u : Fin n → ℝ ↦ totalEndpointError n ε u x y) (fun _ : Fin n ↦ (1 : ℝ)) := by
    have h_eq : (fun u : Fin n → ℝ ↦ totalEndpointError n ε u x y) =
        fun u ↦ ∑ k : Fin n, endpointErrorTerm n ε (u k) k x y := by
      funext u
      exact totalEndpointError_def n ε u x y
    rw [h_eq]
    exact ProbabilityTheory.hasBoundedDifferences_sum_coord fun k u₁ u₂ ↦
      abs_endpointErrorTerm_sub_le_one hε u₁ u₂ k x y
  have htail := hbd.measureReal_abs_sub_integral_ge_le
    (fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1)
    (measurable_totalEndpointError hε x y) hs
  rw [← uniformShiftMeasure_def n] at htail
  rw [integral_totalEndpointError hε x y] at htail
  simpa only [sub_zero, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using htail

/-! ### 2. Deterministic Endpoint Net and Union Bound -/

theorem exists_net_of_subset_closedBall {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {D : ℝ} (hD : 0 ≤ D) (hΩ : Ω ⊆ Metric.closedBall x₀ D) :
    ∃ C_net : ℝ, 1 ≤ C_net ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
          (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Ω ∧
          (∀ x ∈ Ω, ∃ p ∈ P, ‖x - p‖ ≤ δ) ∧
          (P.card : ℝ) ≤ C_net * δ ^ (-2 : ℝ) := by
  refine ⟨(1 + 2 * D) ^ 2, ?_, fun δ hδ0 hδ1 ↦ ?_⟩
  · have h1 : 1 ≤ 1 + 2 * D := by linarith
    nlinarith
  · set δ_nn : ℝ≥0 := ⟨δ, hδ0.le⟩
    set D_nn : ℝ≥0 := ⟨D, hD⟩
    have hδ_ne : δ_nn ≠ 0 := by
      intro h
      have : δ = 0 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h
      linarith
    have hcov := TauCeti.exists_finset_isCover_of_subset_closedBall (ε := δ_nn) (r := D_nn)
      hδ_ne hΩ
    obtain ⟨P, hPsub, hPcov, hPcard⟩ := hcov
    refine ⟨P, hPsub, fun x hx ↦ ?_, ?_⟩
    · rw [Metric.isCover_iff_subset_iUnion_closedBall] at hPcov
      have hx' := hPcov hx
      simp only [Set.mem_iUnion, Finset.mem_coe, Metric.mem_closedBall, exists_prop] at hx'
      obtain ⟨p, hpP, hdist⟩ := hx'
      exact ⟨p, hpP, by rwa [← dist_eq_norm]⟩
    · rw [finrank_euclideanSpace_fin] at hPcard
      have hle : (1 + 2 * (D_nn : ℝ) / (δ_nn : ℝ)) ≤ (1 + 2 * D) / δ := by
        change 1 + 2 * D / δ ≤ (1 + 2 * D) / δ
        rw [add_div, add_le_add_iff_right, le_div_iff₀ hδ0, one_mul]
        exact hδ1
      have hpow : (1 + 2 * (D_nn : ℝ) / (δ_nn : ℝ)) ^ 2 ≤ ((1 + 2 * D) / δ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hle 2
      refine hPcard.trans (hpow.trans_eq ?_)
      rw [div_pow, div_eq_mul_inv, Real.rpow_neg hδ0.le]
      norm_cast

theorem exists_net_of_isCompact {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsCompact Ω) :
    ∃ C_net : ℝ, 1 ≤ C_net ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
          (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Ω ∧
          (∀ x ∈ Ω, ∃ p ∈ P, ‖x - p‖ ≤ δ) ∧
          (P.card : ℝ) ≤ C_net * δ ^ (-2 : ℝ) := by
  obtain ⟨D₀, hD₀⟩ := hΩ.isBounded.subset_closedBall 0
  have hsub : Ω ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (max D₀ 0) :=
    hD₀.trans (Metric.closedBall_subset_closedBall (le_max_left D₀ 0))
  exact exists_net_of_subset_closedBall (le_max_right D₀ 0) hsub

/-! ### 3. Unstable Net Points and Multiplicative Chernoff Bound -/

/-- A point `p` is unstable in direction `ν` at grid scale `(ε, δ)` and phase `u` if some
shifted lattice hyperplane lies within projected distance `δ` of `p`. -/
def isUnstableDir (ε δ u : ℝ) (ν p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ m : ℤ, |⟪p, ν⟫ / ε - u - (m : ℝ)| ≤ δ / ε

theorem isUnstableDir_iff (ε δ u : ℝ) (ν p : EuclideanSpace ℝ (Fin 2)) :
    isUnstableDir ε δ u ν p ↔ ∃ m : ℤ, |⟪p, ν⟫ / ε - u - (m : ℝ)| ≤ δ / ε :=
  Iff.rfl

/-- Number of directions `k ∈ Fin n` in which `p` is unstable at scale `(ε, δ)`. -/
noncomputable def unstableCount (n : ℕ) (ε δ : ℝ) (u : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  {k : Fin n | isUnstableDir ε δ (u k) (dirVec n k) p}.ncard

theorem unstableCount_def (n : ℕ) (ε δ : ℝ) (u : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    unstableCount n ε δ u p =
      {k : Fin n | isUnstableDir ε δ (u k) (dirVec n k) p}.ncard := by
  rfl

theorem unstableCount_eq_sum_indicator (n : ℕ) (ε δ : ℝ) (u : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (unstableCount n ε δ u p : ℝ) =
      ∑ k : Fin n,
        ({t : ℝ | isUnstableDir ε δ t (dirVec n k) p}.indicator (fun _ ↦ (1 : ℝ))) (u k) := by
  classical
  rw [unstableCount_def, Set.ncard_eq_toFinset_card']
  have hset : {k : Fin n | isUnstableDir ε δ (u k) (dirVec n k) p}.toFinset =
      Finset.univ.filter fun k : Fin n ↦ isUnstableDir ε δ (u k) (dirVec n k) p := by
    ext k
    simp
  rw [hset, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Set.indicator_apply]
  simp only [Set.mem_ofPred_eq]
  split_ifs <;> simp

theorem measurableSet_isUnstableDir (ε δ : ℝ) (ν p : EuclideanSpace ℝ (Fin 2)) :
    MeasurableSet {u : ℝ | isUnstableDir ε δ u ν p} := by
  have hset : {u : ℝ | isUnstableDir ε δ u ν p} =
      ⋃ m : ℤ, Set.Icc (⟪p, ν⟫ / ε - (m : ℝ) - δ / ε)
        (⟪p, ν⟫ / ε - (m : ℝ) + δ / ε) := by
    ext u
    simp only [Set.mem_ofPred_eq, isUnstableDir_iff, Set.mem_iUnion, Set.mem_Icc]
    constructor
    · rintro ⟨m, hm⟩
      rw [abs_le] at hm
      exact ⟨m, by linarith, by linarith⟩
    · rintro ⟨m, hm1, hm2⟩
      exact ⟨m, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  rw [hset]
  exact MeasurableSet.iUnion fun _ ↦ measurableSet_Icc

theorem measurable_unstableCount (n : ℕ) (ε δ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    Measurable fun u : Fin n → ℝ ↦ (unstableCount n ε δ u p : ℝ) := by
  have h_eq : (fun u : Fin n → ℝ ↦ (unstableCount n ε δ u p : ℝ)) =
      fun u ↦ ∑ k : Fin n,
        ({t : ℝ | isUnstableDir ε δ t (dirVec n k) p}.indicator (fun _ ↦ (1 : ℝ))) (u k) := by
    funext u
    exact unstableCount_eq_sum_indicator n ε δ u p
  rw [h_eq]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  exact (measurable_const.indicator (measurableSet_isUnstableDir ε δ (dirVec n k) p)).comp
    (measurable_pi_apply k)

theorem measureReal_isUnstableDir_eq {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ)
    (hδη : δ / ε < 1 / 2) (ν p : EuclideanSpace ℝ (Fin 2)) :
    (TauCeti.Probability.uniformMeasure 0 1).real {u | isUnstableDir ε δ u ν p} =
      2 * δ / ε := by
  set α : ℝ := ⟪p, ν⟫ / ε
  set η : ℝ := δ / ε
  have hη0 : 0 ≤ η := div_nonneg hδ0 hε.le
  set S : Set ℝ := {u | isUnstableDir ε δ u ν p}
  have hS_meas : MeasurableSet S := measurableSet_isUnstableDir ε δ ν p
  let f : ℝ → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hf_per : Function.Periodic f 1 := by
    intro u
    have hmem : u + 1 ∈ S ↔ u ∈ S := by
      simp only [S, Set.mem_ofPred_eq, isUnstableDir_iff]
      constructor
      · rintro ⟨m, hm⟩
        refine ⟨m + 1, ?_⟩
        push_cast
        have heq : α - u - ((m : ℝ) + 1) = α - (u + 1) - (m : ℝ) := by ring
        rwa [heq]
      · rintro ⟨m, hm⟩
        refine ⟨m - 1, ?_⟩
        push_cast
        have heq : α - (u + 1) - ((m : ℝ) - 1) = α - u - (m : ℝ) := by ring
        rwa [heq]
    dsimp only [f]
    by_cases hu : u ∈ S
    · simp [hu, hmem.mpr hu]
    · simp [hu, mt hmem.mp hu]
  have hf_eq : (TauCeti.Probability.uniformMeasure 0 1).real S = ∫ u in (0 : ℝ)..1, f u := by
    have h1 : (TauCeti.Probability.uniformMeasure 0 1).real S =
        ∫ u, f u ∂(TauCeti.Probability.uniformMeasure 0 1) := by
      have hf1 : f = S.indicator 1 := rfl
      rw [hf1, MeasureTheory.integral_indicator_one hS_meas]
    rw [h1, TauCeti.Probability.integral_uniformMeasure (zero_le_one' ℝ)]
    norm_num only [sub_zero, inv_one, one_smul]
  have h01 : (0 : ℝ) + 1 = 1 := zero_add 1
  rw [hf_eq, ← h01, hf_per.intervalIntegral_add_eq 0 (α - 1 / 2)]
  have hadd : α - 1 / 2 + 1 = α + 1 / 2 := by ring
  have hle : α - 1 / 2 ≤ α + 1 / 2 := by linarith
  rw [hadd, intervalIntegral.integral_of_le hle]
  have hcongr :
      ∫ u in Set.Ioc (α - 1 / 2) (α + 1 / 2), f u =
        ∫ u in Set.Ioc (α - 1 / 2) (α + 1 / 2),
          (Set.Icc (α - η) (α + η)).indicator (fun _ ↦ (1 : ℝ)) u := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hm_iff : u ∈ S ↔ u ∈ Set.Icc (α - η) (α + η) := by
      simp only [S, Set.mem_ofPred_eq, isUnstableDir_iff, Set.mem_Icc]
      constructor
      · rintro ⟨m, hm⟩
        have hm0 : m = 0 := by
          by_contra hm_ne
          have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by
            have hz : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
            exact_mod_cast hz
          have h2 : |α - u| ≤ 1 / 2 := by
            rw [abs_le]
            constructor <;> linarith [hu.1, hu.2]
          have h3 : |(m : ℝ)| ≤ |α - u - (m : ℝ)| + |α - u| := by
            have := abs_add_le (-(α - u - (m : ℝ))) (α - u)
            rw [abs_neg] at this
            simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
          linarith
        subst hm0
        simp only [Int.cast_zero, sub_zero] at hm
        rw [abs_le] at hm
        constructor <;> linarith
      · intro hcc
        exact ⟨0, by simpa using abs_le.mpr ⟨by linarith [hcc.1], by linarith [hcc.2]⟩⟩
    dsimp only [f]
    by_cases huS : u ∈ S
    · simp [huS, hm_iff.mp huS]
    · simp [huS, mt hm_iff.mpr huS]
  rw [hcongr, setIntegral_indicator measurableSet_Icc]
  have hinter : Set.Ioc (α - 1 / 2) (α + 1 / 2) ∩ Set.Icc (α - η) (α + η) =
      Set.Icc (α - η) (α + η) := by
    refine Set.inter_eq_right.mpr fun u hu ↦ ⟨?_, ?_⟩ <;> linarith [hu.1, hu.2]
  rw [hinter, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by linarith)]
  change (α + η) - (α - η) = 2 * δ / ε
  simp only [η]
  ring

theorem unstableCount_chernoff {n : ℕ} {ε δ T : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ)
    (hδη : δ / ε < 1 / 2) (hnδ : (n : ℝ) * (2 * δ / ε) ≤ T / 50)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (uniformShiftMeasure n).real {u | T / 5 < (unstableCount n ε δ u p : ℝ)} ≤
      Real.exp (-(Real.log 5 / 5 - 2 / 25) * T) := by
  classical
  let X_coord : Fin n → ℝ → ℝ := fun k t ↦
    ({u : ℝ | isUnstableDir ε δ u (dirVec n k) p}.indicator (fun _ ↦ (1 : ℝ))) t
  let X : Fin n → (Fin n → ℝ) → ℝ := fun k u ↦ X_coord k (u k)
  let μ : Measure (Fin n → ℝ) := uniformShiftMeasure n
  have hX_coord_meas : ∀ k : Fin n, Measurable (X_coord k) := fun k ↦
    measurable_const.indicator (measurableSet_isUnstableDir ε δ (dirVec n k) p)
  have hX_meas : ∀ k : Fin n, Measurable (X k) := fun k ↦
    (hX_coord_meas k).comp (measurable_pi_apply k)
  have hindep : ProbabilityTheory.iIndepFun X μ := by
    dsimp only [μ]
    rw [uniformShiftMeasure_def]
    exact ProbabilityTheory.iIndepFun_pi fun k ↦ (hX_coord_meas k).aemeasurable
  have h01 : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      ∀ᵐ u ∂μ, X k u ∈ Set.Icc (0 : ℝ) 1 := fun k _ ↦ ae_of_all _ fun u ↦ by
    simp only [X, X_coord, Set.mem_Icc]
    rw [Set.indicator_apply]
    split_ifs <;> norm_num
  have hint_exp :
      Integrable (fun u ↦ Real.exp (Real.log 5 * ∑ k : Fin n, X k u)) μ :=
    hindep.integrable_exp_mul_sum_of_ae_mem_Icc (fun k _ ↦ (hX_meas k).aemeasurable) h01
      (Real.log 5)
  have hmgf :
      ProbabilityTheory.mgf (fun u ↦ ∑ k : Fin n, X k u) μ (Real.log 5) ≤
        Real.exp (2 * T / 25) := by
    have h1 := hindep.mgf_sum_le_exp_mul_exp_sub_one
      (fun k _ ↦ (hX_meas k).aemeasurable) h01 (Real.log 5)
    have hmean_k : ∀ k : Fin n, (∫ u, X k u ∂μ) = 2 * δ / ε := by
      intro k
      have mp : MeasurePreserving (Function.eval k) μ
          (TauCeti.Probability.uniformMeasure 0 1) := by
        dsimp only [μ]
        rw [uniformShiftMeasure_def]
        exact MeasureTheory.measurePreserving_eval
          (fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) k
      have hcomp : (∫ u, X k u ∂μ) =
          ∫ t, X_coord k t ∂(TauCeti.Probability.uniformMeasure 0 1) := by
        have hmap := MeasureTheory.integral_map (μ := μ) (φ := Function.eval k)
          (measurable_pi_apply k).aemeasurable (hX_coord_meas k).aestronglyMeasurable
        rw [mp.map_eq] at hmap
        exact hmap.symm
      have hX1 : X_coord k = {u : ℝ | isUnstableDir ε δ u (dirVec n k) p}.indicator 1 := rfl
      rw [hcomp, hX1, MeasureTheory.integral_indicator_one
        (measurableSet_isUnstableDir ε δ (dirVec n k) p)]
      exact measureReal_isUnstableDir_eq hε hδ0 hδη (dirVec n k) p
    have hsum_mean : (∑ k : Fin n, ∫ u, X k u ∂μ) = (n : ℝ) * (2 * δ / ε) := by
      simp_rw [hmean_k]
      simp
    rw [hsum_mean, Real.exp_log (by norm_num)] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    linarith
  have hlog5_nonneg : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hmarkov := ProbabilityTheory.measure_ge_le_exp_mul_mgf (T / 5) hlog5_nonneg hint_exp
  have hsum_eq : ∀ u : Fin n → ℝ,
      (unstableCount n ε δ u p : ℝ) = ∑ k : Fin n, X k u := fun u ↦
    unstableCount_eq_sum_indicator n ε δ u p
  have hsub : {u : Fin n → ℝ | T / 5 < (unstableCount n ε δ u p : ℝ)} ⊆
      {u : Fin n → ℝ | T / 5 ≤ ∑ k : Fin n, X k u} := fun u hu ↦ by
    rw [Set.mem_ofPred_eq] at hu ⊢
    rw [← hsum_eq u]
    exact hu.le
  calc
    μ.real {u : Fin n → ℝ | T / 5 < (unstableCount n ε δ u p : ℝ)}
      ≤ μ.real {u : Fin n → ℝ | T / 5 ≤ ∑ k : Fin n, X k u} :=
        MeasureTheory.measureReal_mono hsub
    _ ≤ Real.exp (-(Real.log 5) * (T / 5)) *
          ProbabilityTheory.mgf (fun u ↦ ∑ k : Fin n, X k u) μ (Real.log 5) := hmarkov
    _ ≤ Real.exp (-(Real.log 5) * (T / 5)) * Real.exp (2 * T / 25) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)
    _ = Real.exp (-(Real.log 5 / 5 - 2 / 25) * T) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-! ### 4. Perturbation Bound, Extending the Net, and Main Lemma -/

private lemma abs_sub_card_ncard_le {A B : Set ℤ} (hA : A.Finite) (hB : B.Finite) :
    |(A.ncard : ℝ) - (B.ncard : ℝ)| ≤ ((A \ B ∪ B \ A).ncard : ℝ) := by
  set Af : Finset ℤ := hA.toFinset
  set Bf : Finset ℤ := hB.toFinset
  have hAc : A.ncard = Af.card := Set.ncard_eq_toFinset_card A hA
  have hBc : B.ncard = Bf.card := Set.ncard_eq_toFinset_card B hB
  have hUC : (A \ B ∪ B \ A).ncard = (Af \ Bf ∪ Bf \ Af).card := by
    rw [← Set.ncard_coe_finset (Af \ Bf ∪ Bf \ Af)]
    congr 1
    ext x
    simp [Af, Bf]
  rw [hAc, hBc, hUC]
  have h1 : Af.card = (Af ∩ Bf).card + (Af \ Bf).card :=
    (Finset.card_inter_add_card_sdiff Af Bf).symm
  have h2 : Bf.card = (Af ∩ Bf).card + (Bf \ Af).card := by
    rw [Finset.inter_comm]
    exact (Finset.card_inter_add_card_sdiff Bf Af).symm
  have hdiff : (Af.card : ℝ) - (Bf.card : ℝ) =
      ((Af \ Bf).card : ℝ) - ((Bf \ Af).card : ℝ) := by
    have h1R : (Af.card : ℝ) = ((Af ∩ Bf).card : ℝ) + ((Af \ Bf).card : ℝ) := by
      exact_mod_cast h1
    have h2R : (Bf.card : ℝ) = ((Af ∩ Bf).card : ℝ) + ((Bf \ Af).card : ℝ) := by
      exact_mod_cast h2
    linarith
  rw [hdiff, abs_le]
  have hle1 : (Af \ Bf).card ≤ (Af \ Bf ∪ Bf \ Af).card :=
    Finset.card_le_card Finset.subset_union_left
  have hle2 : (Bf \ Af).card ≤ (Af \ Bf ∪ Bf \ Af).card :=
    Finset.card_le_card Finset.subset_union_right
  have hle1R : ((Af \ Bf).card : ℝ) ≤ ((Af \ Bf ∪ Bf \ Af).card : ℝ) := by exact_mod_cast hle1
  have hle2R : ((Bf \ Af).card : ℝ) ≤ ((Af \ Bf ∪ Bf \ Af).card : ℝ) := by exact_mod_cast hle2
  constructor <;> linarith

private lemma le_iff_of_not_mem_unstable {α₁ α₂ ε δ u : ℝ} (hε : 0 < ε)
    (h12 : |α₁ - α₂| ≤ δ) {m : ℤ} (hm : δ / ε < |α₂ / ε - u - (m : ℝ)|) :
    α₁ ≤ ε * ((m : ℝ) + u) ↔ α₂ ≤ ε * ((m : ℝ) + u) := by
  set s : ℝ := ε * ((m : ℝ) + u)
  have hdist : δ < |α₂ - s| := by
    have hmul : |α₂ / ε - u - (m : ℝ)| * ε = |α₂ - s| := by
      calc
        |α₂ / ε - u - (m : ℝ)| * ε = |α₂ / ε - u - (m : ℝ)| * |ε| := by rw [abs_of_pos hε]
        _ = |(α₂ / ε - u - (m : ℝ)) * ε| := (abs_mul _ _).symm
        _ = |α₂ - s| := by
            congr 1
            simp only [s]
            field_simp
            ring
    rw [← hmul]
    exact (div_lt_iff₀ hε).mp hm
  have h12' := abs_le.mp h12
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hlow : α₂ - s ≤ δ := by linarith
    have habs : |α₂ - s| ≤ δ := by
      rw [abs_of_pos (sub_pos.mpr hlt)]
      exact hlow
    linarith
  · intro h
    by_contra hlt
    push Not at hlt
    have hlow : s - α₂ ≤ δ := by linarith
    have habs : |α₂ - s| ≤ δ := by
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith
    linarith

private lemma ncard_unstable_witness_le {α ε δ u : ℝ} (hδη : δ / ε < 1 / 2)
    {ν p : EuclideanSpace ℝ (Fin 2)} (hα : α = ⟪p, ν⟫) :
    ({m : ℤ | |α / ε - u - (m : ℝ)| ≤ δ / ε}.Finite ∧
      ({m : ℤ | |α / ε - u - (m : ℝ)| ≤ δ / ε}.ncard : ℝ) ≤
        ({t : ℝ | isUnstableDir ε δ t ν p}.indicator (fun _ ↦ (1 : ℝ))) u) := by
  set U : Set ℤ := {m : ℤ | |α / ε - u - (m : ℝ)| ≤ δ / ε}
  have hsub : U.Subsingleton := by
    intro m₁ hm₁ m₂ hm₂
    have hdiff : |(m₁ : ℝ) - (m₂ : ℝ)| ≤ 2 * (δ / ε) := by
      have h1 : |α / ε - u - (m₁ : ℝ)| ≤ δ / ε := hm₁
      have h2 : |α / ε - u - (m₂ : ℝ)| ≤ δ / ε := hm₂
      have htri : |(m₁ : ℝ) - (m₂ : ℝ)| =
          |(α / ε - u - (m₂ : ℝ)) - (α / ε - u - (m₁ : ℝ))| := by
        congr 1
        ring
      rw [htri]
      exact (abs_sub _ _).trans (by linarith)
    have hlt1 : |(m₁ : ℝ) - (m₂ : ℝ)| < 1 := by linarith
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(m₁ : ℝ) - (m₂ : ℝ)| := by
      have hz : (1 : ℤ) ≤ |m₁ - m₂| := Int.one_le_abs (sub_ne_zero.mpr hne)
      exact_mod_cast hz
    linarith
  refine ⟨hsub.finite, ?_⟩
  classical
  rw [Set.indicator_apply]
  split_ifs with hu
  · have : Finite U := hsub.finite.to_subtype
    exact_mod_cast (Set.ncard_le_one_iff_subsingleton (s := U)).mpr hsub
  · have hempty : U = ∅ := by
      ext m
      simp only [U, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hm
      exact hu ⟨m, by rwa [← hα]⟩
    simp [hempty]

theorem abs_intersectionCount_sub_le_unstable {n : ℕ} {ε δ : ℝ} (hε : 0 < ε)
    (hδη : δ / ε < 1 / 2) (u : ℝ) (k : Fin n) {x y p q : EuclideanSpace ℝ (Fin 2)}
    (hxp : ‖x - p‖ ≤ δ) (hyq : ‖y - q‖ ≤ δ) :
    |(intersectionCount n ε u k x y : ℝ) - (intersectionCount n ε u k p q : ℝ)| ≤
      ({t : ℝ | isUnstableDir ε δ t (dirVec n k) p}.indicator (fun _ ↦ (1 : ℝ))) u +
        ({t : ℝ | isUnstableDir ε δ t (dirVec n k) q}.indicator (fun _ ↦ (1 : ℝ))) u := by
  set ν := dirVec n k
  have hν : ‖ν‖ = 1 := norm_dirVec n k
  have hix : |⟪x, ν⟫ - ⟪p, ν⟫| ≤ δ := by
    rw [← inner_sub_left]
    exact (abs_real_inner_le_norm (x - p) ν).trans (by rw [hν, mul_one]; exact hxp)
  have hiy : |⟪y, ν⟫ - ⟪q, ν⟫| ≤ δ := by
    rw [← inner_sub_left]
    exact (abs_real_inner_le_norm (y - q) ν).trans (by rw [hν, mul_one]; exact hyq)
  set A : Set ℤ := {m : ℤ | ε * ((m : ℝ) + u) ∈ Set.Ico (projMin n k x y) (projMax n k x y)}
  set B : Set ℤ := {m : ℤ | ε * ((m : ℝ) + u) ∈ Set.Ico (projMin n k p q) (projMax n k p q)}
  have hA_fin : A.Finite := by
    dsimp only [A]
    rw [shifted_lattice_set_eq_finset_Ico hε]
    exact Finset.finite_toSet _
  have hB_fin : B.Finite := by
    dsimp only [B]
    rw [shifted_lattice_set_eq_finset_Ico hε]
    exact Finset.finite_toSet _
  set Up : Set ℤ := {m : ℤ | |⟪p, ν⟫ / ε - u - (m : ℝ)| ≤ δ / ε}
  set Uq : Set ℤ := {m : ℤ | |⟪q, ν⟫ / ε - u - (m : ℝ)| ≤ δ / ε}
  obtain ⟨hUp_fin, hUp_card⟩ := ncard_unstable_witness_le (u := u) hδη (ν := ν) (p := p) rfl
  obtain ⟨hUq_fin, hUq_card⟩ := ncard_unstable_witness_le (u := u) hδη (ν := ν) (p := q) rfl
  have hsym_sub : A \ B ∪ B \ A ⊆ Up ∪ Uq := by
    intro m hm
    by_contra hm_not
    simp only [Set.mem_union, Up, Uq, Set.mem_ofPred_eq, not_or, not_le] at hm_not
    have hpx : ⟪x, ν⟫ ≤ ε * ((m : ℝ) + u) ↔ ⟪p, ν⟫ ≤ ε * ((m : ℝ) + u) :=
      le_iff_of_not_mem_unstable hε hix hm_not.1
    have hqy : ⟪y, ν⟫ ≤ ε * ((m : ℝ) + u) ↔ ⟪q, ν⟫ ≤ ε * ((m : ℝ) + u) :=
      le_iff_of_not_mem_unstable hε hiy hm_not.2
    have hm_iff : m ∈ A ↔ m ∈ B := by
      simp only [A, B, Set.mem_ofPred_eq, Set.mem_Ico, projMin_def, projMax_def, min_le_iff,
        lt_max_iff]
      simp only [← not_le]
      dsimp only [ν] at hpx hqy
      tauto
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (hm_iff.mp h1)
    · exact h2 (hm_iff.mpr h1)
  rw [intersectionCount_def, intersectionCount_def]
  change |(A.ncard : ℝ) - (B.ncard : ℝ)| ≤ _
  calc
    |(A.ncard : ℝ) - (B.ncard : ℝ)|
      ≤ ((A \ B ∪ B \ A).ncard : ℝ) := abs_sub_card_ncard_le hA_fin hB_fin
    _ ≤ ((Up ∪ Uq).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hsym_sub (hUp_fin.union hUq_fin)
    _ ≤ (Up.ncard : ℝ) + (Uq.ncard : ℝ) := by
        exact_mod_cast Set.ncard_union_le Up Uq
    _ ≤ _ := add_le_add hUp_card hUq_card

theorem abs_totalEndpointError_sub_le {n : ℕ} {ε δ : ℝ} (hε : 0 < ε)
    (hδη : δ / ε < 1 / 2) (u : Fin n → ℝ) {x y p q : EuclideanSpace ℝ (Fin 2)}
    (hxp : ‖x - p‖ ≤ δ) (hyq : ‖y - q‖ ≤ δ) :
    |totalEndpointError n ε u x y - totalEndpointError n ε u p q| ≤
      (unstableCount n ε δ u p : ℝ) + (unstableCount n ε δ u q : ℝ) +
        (n : ℝ) * (2 * δ / ε) := by
  rw [totalEndpointError_def, totalEndpointError_def, ← Finset.sum_sub_distrib]
  have hsum_abs :
      |∑ k : Fin n, (endpointErrorTerm n ε (u k) k x y - endpointErrorTerm n ε (u k) k p q)| ≤
        ∑ k : Fin n, |endpointErrorTerm n ε (u k) k x y - endpointErrorTerm n ε (u k) k p q| :=
    Finset.abs_sum_le_sum_abs _ _
  refine hsum_abs.trans ?_
  have hterm : ∀ k : Fin n,
      |endpointErrorTerm n ε (u k) k x y - endpointErrorTerm n ε (u k) k p q| ≤
        (({t : ℝ | isUnstableDir ε δ t (dirVec n k) p}.indicator (fun _ ↦ (1 : ℝ))) (u k) +
          ({t : ℝ | isUnstableDir ε δ t (dirVec n k) q}.indicator (fun _ ↦ (1 : ℝ))) (u k)) +
          2 * δ / ε := by
    intro k
    rw [endpointErrorTerm_def, endpointErrorTerm_def]
    have hsplit :
        ((intersectionCount n ε (u k) k x y : ℝ) - (projMax n k x y - projMin n k x y) / ε) -
          ((intersectionCount n ε (u k) k p q : ℝ) - (projMax n k p q - projMin n k p q) / ε) =
        ((intersectionCount n ε (u k) k x y : ℝ) - (intersectionCount n ε (u k) k p q : ℝ)) -
          ((projMax n k x y - projMin n k x y) - (projMax n k p q - projMin n k p q)) / ε := by
      ring
    rw [hsplit]
    have h1 := abs_intersectionCount_sub_le_unstable hε hδη (u k) k hxp hyq
    have h2 : |((projMax n k x y - projMin n k x y) -
        (projMax n k p q - projMin n k p q)) / ε| ≤ 2 * δ / ε := by
      rw [projMax_sub_projMin, projMax_sub_projMin, abs_div, abs_of_pos hε]
      refine div_le_div_of_nonneg_right ?_ hε.le
      have htri : abs (|⟪y - x, dirVec n k⟫| - |⟪q - p, dirVec n k⟫|) ≤
          |⟪y - x, dirVec n k⟫ - ⟪q - p, dirVec n k⟫| := abs_abs_sub_abs_le _ _
      refine htri.trans ?_
      have hid : ⟪y - x, dirVec n k⟫ - ⟪q - p, dirVec n k⟫ =
          ⟪y - q, dirVec n k⟫ - ⟪x - p, dirVec n k⟫ := by
        rw [← inner_sub_left, ← inner_sub_left]
        congr 1
        abel
      rw [hid]
      have hyq' : |⟪y - q, dirVec n k⟫| ≤ δ :=
        (abs_real_inner_le_norm (y - q) (dirVec n k)).trans
          (by rw [norm_dirVec, mul_one]; exact hyq)
      have hxp' : |⟪x - p, dirVec n k⟫| ≤ δ :=
        (abs_real_inner_le_norm (x - p) (dirVec n k)).trans
          (by rw [norm_dirVec, mul_one]; exact hxp)
      exact (abs_sub _ _).trans (by linarith)
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← unstableCount_eq_sum_indicator,
    ← unstableCount_eq_sum_indicator]
  simp

private lemma log_five_gt_one : 1 < Real.log 5 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  linarith [Real.exp_one_lt_d9]

private lemma union_bound_hoeffding_net {n : ℕ} (hn : 1 ≤ n) {ε R T : ℝ}
    (hε : 0 < ε) (hR : Real.exp 1 ≤ R) (hT0 : 0 ≤ T)
    (hT : 100 ^ 2 * (n : ℝ) * Real.log R ≤ T ^ 2)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (hP : (P.card : ℝ) ≤ R ^ 2) :
    MeasurableSet (⋃ pq ∈ P ×ˢ P, {u : Fin n → ℝ | T ≤ |totalEndpointError n ε u pq.1 pq.2|}) ∧
      (uniformShiftMeasure n).real
        (⋃ pq ∈ P ×ˢ P, {u : Fin n → ℝ | T ≤ |totalEndpointError n ε u pq.1 pq.2|}) ≤
        R ^ (-10 : ℝ) := by
  have hR_pos : 0 < R := (Real.exp_pos 1).trans_le hR
  have hR_gt_two : 2 ≤ R :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans hR
  have hR_ge_one : 1 ≤ R := by linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨Finset.measurableSet_biUnion _ fun pq _ ↦
    (continuous_abs.measurable.comp (measurable_totalEndpointError hε pq.1 pq.2))
      measurableSet_Ici, ?_⟩
  refine (MeasureTheory.measureReal_biUnion_finset_le _ _).trans ?_
  have hpair : ∀ pq ∈ P ×ˢ P,
      (uniformShiftMeasure n).real {u : Fin n → ℝ | T ≤ |totalEndpointError n ε u pq.1 pq.2|} ≤
        2 * R ^ (-20000 : ℝ) := by
    intro pq _
    refine (fixed_pair_hoeffding hε hT0 pq.1 pq.2).trans ?_
    have hexp_le : -2 * T ^ 2 / (n : ℝ) ≤ -20000 * Real.log R := by
      rw [div_le_iff₀ hn_pos]
      nlinarith
    calc
      2 * Real.exp (-2 * T ^ 2 / (n : ℝ))
        ≤ 2 * Real.exp (-20000 * Real.log R) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
      _ = 2 * R ^ (-20000 : ℝ) := by
          rw [mul_comm (-20000 : ℝ) (Real.log R), Real.exp_mul, Real.exp_log hR_pos]
  have hsum :
      (∑ pq ∈ P ×ˢ P,
        (uniformShiftMeasure n).real {u : Fin n → ℝ | T ≤ |totalEndpointError n ε u pq.1 pq.2|}) ≤
        ((P ×ˢ P).card : ℝ) * (2 * R ^ (-20000 : ℝ)) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hpair
  have hcard : ((P ×ˢ P).card : ℝ) ≤ R ^ 4 := by
    rw [Finset.card_product, Nat.cast_mul]
    have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    calc
      (P.card : ℝ) * (P.card : ℝ) ≤ R ^ 2 * R ^ 2 := mul_le_mul hP hP hP0 (by positivity)
      _ = R ^ 4 := by ring
  refine hsum.trans ?_
  calc
    ((P ×ˢ P).card : ℝ) * (2 * R ^ (-20000 : ℝ))
      ≤ R ^ 4 * (2 * R ^ (-20000 : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * ((R ^ (4 : ℝ)) * R ^ (-20000 : ℝ)) := by
        rw [Real.rpow_ofNat]
        ring
    _ = 2 * R ^ (-19996 : ℝ) := by
        rw [← Real.rpow_add hR_pos]
        norm_num
    _ ≤ R ^ (19986 : ℝ) * R ^ (-19996 : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc
          (2 : ℝ) ≤ R ^ (1 : ℝ) := by simpa using hR_gt_two
          _ ≤ R ^ (19986 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR_ge_one (by norm_num)
    _ = R ^ (-10 : ℝ) := by
        rw [← Real.rpow_add hR_pos]
        norm_num

private lemma union_bound_chernoff_net {n : ℕ} {ε δ R T : ℝ}
    (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδη : δ / ε < 1 / 2)
    (hnδ : (n : ℝ) * (2 * δ / ε) ≤ T / 50) (hR : Real.exp 1 ≤ R)
    (hT_log : 100 * Real.log R ≤ T)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (hP : (P.card : ℝ) ≤ R ^ 2) :
    MeasurableSet (⋃ p ∈ P, {u : Fin n → ℝ | T / 5 < (unstableCount n ε δ u p : ℝ)}) ∧
      (uniformShiftMeasure n).real
        (⋃ p ∈ P, {u : Fin n → ℝ | T / 5 < (unstableCount n ε δ u p : ℝ)}) ≤
        R ^ (-10 : ℝ) := by
  have hR_pos : 0 < R := (Real.exp_pos 1).trans_le hR
  have hlogR_pos : 0 < Real.log R := by
    have : 1 ≤ Real.log R := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hR
    linarith
  have hT0 : 0 ≤ T := by linarith
  refine ⟨Finset.measurableSet_biUnion _ fun p _ ↦
    (measurable_unstableCount n ε δ p) measurableSet_Ioi, ?_⟩
  refine (MeasureTheory.measureReal_biUnion_finset_le _ _).trans ?_
  have hpt : ∀ p ∈ P,
      (uniformShiftMeasure n).real {u : Fin n → ℝ | T / 5 < (unstableCount n ε δ u p : ℝ)} ≤
        R ^ (-12 : ℝ) := by
    intro p _
    refine (unstableCount_chernoff hε hδ0 hδη hnδ p).trans ?_
    have hc : 3 / 25 < Real.log 5 / 5 - 2 / 25 := by linarith [log_five_gt_one]
    have hexp : -(Real.log 5 / 5 - 2 / 25) * T ≤ -12 * Real.log R := by
      have h1 : (12 : ℝ) * Real.log R ≤ (3 / 25) * T := by linarith
      have h2 : (3 / 25) * T ≤ (Real.log 5 / 5 - 2 / 25) * T :=
        mul_le_mul_of_nonneg_right hc.le hT0
      linarith
    calc
      Real.exp (-(Real.log 5 / 5 - 2 / 25) * T)
        ≤ Real.exp (-12 * Real.log R) := Real.exp_le_exp.mpr hexp
      _ = R ^ (-12 : ℝ) := by
          rw [mul_comm (-12 : ℝ) (Real.log R), Real.exp_mul, Real.exp_log hR_pos]
  have hsum :
      (∑ p ∈ P,
        (uniformShiftMeasure n).real {u : Fin n → ℝ | T / 5 < (unstableCount n ε δ u p : ℝ)}) ≤
        (P.card : ℝ) * R ^ (-12 : ℝ) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hpt
  refine hsum.trans ?_
  calc
    (P.card : ℝ) * R ^ (-12 : ℝ)
      ≤ R ^ 2 * R ^ (-12 : ℝ) := mul_le_mul_of_nonneg_right hP (by positivity)
    _ = R ^ (2 : ℝ) * R ^ (-12 : ℝ) := by rw [Real.rpow_ofNat]
    _ = R ^ (-10 : ℝ) := by
        rw [← Real.rpow_add hR_pos]
        norm_num

/-- **Event-level uniform endpoint error bound (`lem:endpoint` with explicit measurable event).**
Given compact `Ω ⊂ ℝ²`, there exist `C_R ≥ exp 1` and `C_E > 0` depending only on `Ω` such that
for every `n ≥ 1` and `0 < ε ≤ 1`, setting `R = C_R * n / ε`, there is a measurable event
`E ⊆ (Fin n → ℝ)` of `uniformShiftMeasure n`-probability at least `1 - 2 * R ^ (-10 : ℝ)` on
which `|totalEndpointError n ε u x y| ≤ C_E * (Real.sqrt (n * Real.log R) + Real.log R)`
uniformly over all `x, y ∈ Ω`. -/
theorem uniform_endpoint_error_event {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsCompact Ω) :
    ∃ C_R C_E : ℝ, Real.exp 1 ≤ C_R ∧ 0 < C_E ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        let R := C_R * (n : ℝ) / ε
        ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
          1 - 2 * R ^ (-10 : ℝ) ≤ (uniformShiftMeasure n).real E ∧
          ∀ u ∈ E, ∀ x ∈ Ω, ∀ y ∈ Ω,
            |totalEndpointError n ε u x y| ≤
              C_E * (Real.sqrt ((n : ℝ) * Real.log R) + Real.log R) := by
  obtain ⟨C_net, hC_net, hnet⟩ := exists_net_of_isCompact hΩ
  let K_E : ℝ := 100
  let C_R : ℝ := max (Real.exp 1) (100 * Real.sqrt C_net)
  let C_E : ℝ := 2 * K_E
  refine ⟨C_R, C_E, le_max_left _ _, by norm_num [C_E, K_E], ?_⟩
  intro n hn ε hε0 hε1
  dsimp only
  set R : ℝ := C_R * (n : ℝ) / ε
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hne_le : (1 : ℝ) ≤ (n : ℝ) / ε := (one_le_div hε0).mpr (hε1.trans hn_ge_one)
  have hR_exp : Real.exp 1 ≤ R := by
    have h1 : Real.exp 1 ≤ C_R := le_max_left _ _
    have h2 : C_R ≤ C_R * ((n : ℝ) / ε) := le_mul_of_one_le_right (by positivity) hne_le
    simpa [R, mul_div_assoc] using h1.trans h2
  have hR_pos : 0 < R := (Real.exp_pos 1).trans_le hR_exp
  have hlogR_ge : 1 ≤ Real.log R := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hR_exp
  set T : ℝ := K_E * (Real.sqrt ((n : ℝ) * Real.log R) + Real.log R)
  have hT_log : 100 * Real.log R ≤ T := by
    have hsq : 0 ≤ Real.sqrt ((n : ℝ) * Real.log R) := Real.sqrt_nonneg _
    dsimp only [T, K_E]
    linarith
  have hT_ge_100 : 100 ≤ T := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hT_ge_1 : 1 ≤ T := by linarith
  have hT_sq : 100 ^ 2 * (n : ℝ) * Real.log R ≤ T ^ 2 := by
    have h1 : 100 * Real.sqrt ((n : ℝ) * Real.log R) ≤ T := by
      dsimp only [T, K_E]
      linarith
    have h2 : (100 * Real.sqrt ((n : ℝ) * Real.log R)) ^ 2 ≤ T ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rwa [mul_pow, Real.sq_sqrt (by positivity), ← mul_assoc] at h2
  by_cases hTn : (n : ℝ) ≤ T
  · refine ⟨Set.univ, MeasurableSet.univ, ?_, fun u _ x _ y _ ↦ ?_⟩
    · rw [probReal_univ]
      linarith [show (0 : ℝ) ≤ 2 * R ^ (-10 : ℝ) by positivity]
    · have hsum : |totalEndpointError n ε u x y| ≤ (n : ℝ) := by
        rw [totalEndpointError_def]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hle1 : ∀ k : Fin n, |endpointErrorTerm n ε (u k) k x y| ≤ 1 := fun k ↦
          abs_endpointErrorTerm_le_one hε0 (u k) k x y
        calc
          ∑ k : Fin n, |endpointErrorTerm n ε (u k) k x y|
            ≤ ∑ _k : Fin n, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ hle1 k
          _ = (n : ℝ) := by simp
      have hCE : 2 * T = C_E * (Real.sqrt ((n : ℝ) * Real.log R) + Real.log R) := by
        simp only [C_E, T]
        ring
      linarith
  · have hTn_lt : T < (n : ℝ) := lt_of_not_ge hTn
    set δ : ℝ := ε * T / (100 * (n : ℝ))
    have hδ0 : 0 < δ := by positivity
    have hδη_100 : δ / ε < 1 / 100 := by
      have heq : δ / ε = T / (100 * (n : ℝ)) := by
        simp only [δ]
        field_simp
      rw [heq, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hδη : δ / ε < 1 / 2 := by linarith
    have hδ1 : δ ≤ 1 := by
      have : δ < ε / 100 := ((div_lt_iff₀ hε0).mp hδη_100).trans_eq (by ring)
      linarith
    have hnδ : (n : ℝ) * (2 * δ / ε) ≤ T / 50 := by
      have heq : (n : ℝ) * (2 * δ / ε) = T / 50 := by
        simp only [δ]
        field_simp
        ring
      exact heq.le
    obtain ⟨P, _, hPcov, hPcard⟩ := hnet δ hδ0 hδ1
    have hP_R2 : (P.card : ℝ) ≤ R ^ 2 := by
      refine hPcard.trans ?_
      have hC_net_eq : C_net = (Real.sqrt C_net) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      have h1 : C_net * δ ^ (-2 : ℝ) = (100 * Real.sqrt C_net * (n : ℝ) / ε) ^ 2 / T ^ 2 := by
        rw [Real.rpow_neg hδ0.le]
        norm_cast
        simp only [δ]
        nth_rw 1 [hC_net_eq]
        field_simp
      have hCR_net : 100 * Real.sqrt C_net ≤ C_R := le_max_right _ _
      have h2 : (100 * Real.sqrt C_net * (n : ℝ) / ε) ^ 2 ≤ R ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        simpa [R] using div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCR_net hn_pos.le) hε0.le
      have h3 : (100 * Real.sqrt C_net * (n : ℝ) / ε) ^ 2 / T ^ 2 ≤ R ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hT2 : 1 ≤ T ^ 2 := by nlinarith
        exact h2.trans (le_mul_of_one_le_right (by positivity) hT2)
      exact h1.le.trans h3
    let B₁ : Set (Fin n → ℝ) :=
      ⋃ pq ∈ P ×ˢ P, {u : Fin n → ℝ | T ≤ |totalEndpointError n ε u pq.1 pq.2|}
    let B₂ : Set (Fin n → ℝ) :=
      ⋃ p ∈ P, {u : Fin n → ℝ | T / 5 < (unstableCount n ε δ u p : ℝ)}
    obtain ⟨hB₁_meas, hB₁_prob⟩ := union_bound_hoeffding_net hn hε0 hR_exp hT0 hT_sq P hP_R2
    obtain ⟨hB₂_meas, hB₂_prob⟩ :=
      union_bound_chernoff_net hε0 hδ0.le hδη hnδ hR_exp hT_log P hP_R2
    refine ⟨(B₁ ∪ B₂)ᶜ, (hB₁_meas.union hB₂_meas).compl, ?_, ?_⟩
    · rw [measureReal_compl (hB₁_meas.union hB₂_meas), probReal_univ]
      have hunion := measureReal_union_le (μ := uniformShiftMeasure n) B₁ B₂
      linarith
    · intro u hu x hx y hy
      have hu1 : u ∉ B₁ := fun h ↦ hu (Or.inl h)
      have hu2 : u ∉ B₂ := fun h ↦ hu (Or.inr h)
      obtain ⟨p, hpP, hxp⟩ := hPcov x hx
      obtain ⟨q, hqP, hyq⟩ := hPcov y hy
      have hpq_bd : |totalEndpointError n ε u p q| < T := by
        by_contra hge
        push Not at hge
        exact hu1 (Set.mem_iUnion₂.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hpP, hqP⟩, hge⟩)
      have hp_un : (unstableCount n ε δ u p : ℝ) ≤ T / 5 := by
        by_contra hgt
        push Not at hgt
        exact hu2 (Set.mem_iUnion₂.mpr ⟨p, hpP, hgt⟩)
      have hq_un : (unstableCount n ε δ u q : ℝ) ≤ T / 5 := by
        by_contra hgt
        push Not at hgt
        exact hu2 (Set.mem_iUnion₂.mpr ⟨q, hqP, hgt⟩)
      have hpert := abs_totalEndpointError_sub_le hε0 hδη u hxp hyq
      have hdiff : |totalEndpointError n ε u x y - totalEndpointError n ε u p q| ≤ T := by
        linarith
      have htri : |totalEndpointError n ε u x y| ≤
          |totalEndpointError n ε u x y - totalEndpointError n ε u p q| +
            |totalEndpointError n ε u p q| := by
        have := abs_add_le (totalEndpointError n ε u x y - totalEndpointError n ε u p q)
          (totalEndpointError n ε u p q)
        simpa [sub_add_cancel] using this
      have hCE : 2 * T = C_E * (Real.sqrt ((n : ℝ) * Real.log R) + Real.log R) := by
        simp only [C_E, T]
        ring
      linarith

/-- **Lemma (`lem:endpoint`, Uniform Endpoint Error).**
For compact `Ω ⊂ ℝ²`, there exist constants `C_R ≥ exp 1` and `C_E > 0` depending only on `Ω`
such that for all `n ≥ 1` and `0 < ε ≤ 1`, with `R = C_R * n / ε`, with
`uniformShiftMeasure n`-probability at least `1 - 2 * R ^ (-10 : ℝ)`,
`|totalEndpointError n ε u x y| ≤ C_E * (Real.sqrt (n * Real.log R) + Real.log R)`
holds simultaneously for all `x, y ∈ Ω`. -/
theorem uniform_endpoint_error {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsCompact Ω) :
    ∃ C_R C_E : ℝ, Real.exp 1 ≤ C_R ∧ 0 < C_E ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        let R := C_R * (n : ℝ) / ε
        1 - 2 * R ^ (-10 : ℝ) ≤
          (uniformShiftMeasure n).real {u | ∀ x ∈ Ω, ∀ y ∈ Ω,
            |totalEndpointError n ε u x y| ≤
              C_E * (Real.sqrt ((n : ℝ) * Real.log R) + Real.log R)} := by
  obtain ⟨C_R, C_E, hCR, hCE, hev⟩ := uniform_endpoint_error_event hΩ
  refine ⟨C_R, C_E, hCR, hCE, fun {n} hn {ε} hε0 hε1 ↦ ?_⟩
  obtain ⟨E, _, hE_prob, hE_bd⟩ := hev hn hε0 hε1
  exact hE_prob.trans (MeasureTheory.measureReal_mono fun u hu x hx y hy ↦ hE_bd u hu x hx y hy)

/-- **Supremum formulation of Lemma (`lem:endpoint`, Uniform Endpoint Error).**
For compact `Ω ⊂ ℝ²`, there exist constants `C_R ≥ exp 1` and `C_E > 0` such that for all `n ≥ 1`
and `0 < ε ≤ 1`, with `R = C_R * n / ε`, with `uniformShiftMeasure n`-probability at least
`1 - 2 * R ^ (-10 : ℝ)`,
`sSup {r | ∃ x ∈ Ω, ∃ y ∈ Ω, r = |totalEndpointError n ε u x y|} ≤ C_E * (√(n log R) + log R)`. -/
theorem uniform_endpoint_error_sSup {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsCompact Ω) :
    ∃ C_R C_E : ℝ, Real.exp 1 ≤ C_R ∧ 0 < C_E ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        let R := C_R * (n : ℝ) / ε
        1 - 2 * R ^ (-10 : ℝ) ≤
          (uniformShiftMeasure n).real {u |
            sSup {r : ℝ | ∃ x ∈ Ω, ∃ y ∈ Ω, r = |totalEndpointError n ε u x y|} ≤
              C_E * (Real.sqrt ((n : ℝ) * Real.log R) + Real.log R)} := by
  obtain ⟨C_R, C_E, hCR, hCE, hev⟩ := uniform_endpoint_error_event hΩ
  refine ⟨C_R, C_E, hCR, hCE, fun {n} hn {ε} hε0 hε1 ↦ ?_⟩
  dsimp only
  set R : ℝ := C_R * (n : ℝ) / ε
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hne_le : (1 : ℝ) ≤ (n : ℝ) / ε := (one_le_div hε0).mpr (hε1.trans hn_ge_one)
  have hCR_pos : 0 ≤ C_R := (Real.exp_pos 1).le.trans hCR
  have hR_exp : Real.exp 1 ≤ R := by
    have h2 : C_R ≤ C_R * ((n : ℝ) / ε) := le_mul_of_one_le_right hCR_pos hne_le
    simpa [R, mul_div_assoc] using hCR.trans h2
  have hlogR_ge : 1 ≤ Real.log R := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hR_exp
  have hbd_nonneg : 0 ≤ C_E * (Real.sqrt ((n : ℝ) * Real.log R) + Real.log R) := by
    have : 0 ≤ Real.sqrt ((n : ℝ) * Real.log R) := Real.sqrt_nonneg _
    have : 0 ≤ Real.log R := by linarith
    positivity
  obtain ⟨E, _, hE_prob, hE_bd⟩ := hev hn hε0 hε1
  refine hE_prob.trans (MeasureTheory.measureReal_mono fun u hu ↦ ?_)
  rw [Set.mem_ofPred_eq]
  refine Real.sSup_le ?_ hbd_nonneg
  rintro r ⟨x, hx, y, hy, rfl⟩
  exact hE_bd u hu x hx y hy

end Papers.arxiv_2605_10096
