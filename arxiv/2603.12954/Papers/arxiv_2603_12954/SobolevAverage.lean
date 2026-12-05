module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paz Hashash, Arkady Poliakovsky, "Fine
   properties of Besov functions $B^r_{q,\infty}$ in metric spaces", arXiv:2603.12954 (v1),
   https://arxiv.org/abs/2603.12954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12954.CaratheodoryDensity
public import Papers.arxiv_2603_12954.LogHausdorff

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Average Lebesgue Points of Fractional Sobolev Functions

This module formalizes the countable rational reduction and Borel measurability of closed-ball
suprema, together with the vanishing of the $(s - rq)$-dimensional Hausdorff measure of the
exceptional set of non-average Lebesgue points for mappings in
$W^{r,q}_{\mathrm{loc}}(X, \mu; Y)$, from *Fine properties of Besov functions $B^r_{q,\infty}$ in
metric spaces* (`arXiv:2603.12954v1`), proved under standard Lean axioms.

## Main declarations

* `iSup_closedBall_div_eq_rat`: equality between the uncountable supremum over radii
  `0 < σ < σ₀` and the rational supremum for `φ (closedBall x σ) / h σ` when `φ` is monotone and
  `h : ℝ → ℝ` is positive and continuous on `(0, ∞)`.
* `upperSemicontinuous_measure_closedBall`, `measurable_measure_closedBall`,
  `measurable_iSup_closedBall_div`: upper semicontinuity of `x ↦ φ (closedBall x r)` and Borel
  measurability of `x ↦ sup_{0 < σ < σ₀} φ (closedBall x σ) / h σ` for Borel measures finite on
  positive-radius closed balls.
* `nonAvgLebesgueSet`, `notMem_nonAvgLebesgueSet_iff_isAvgLebesguePoint`: the exceptional set `D`
  where the upper limit of double closed-ball averages is strictly positive, and its exact
  complement characterization via `IsAvgLebesguePoint`.
* `measure_singleton_eq_zero_of_isAhlforsRegular`: singletons have measure zero under any Ahlfors
  `s`-regular measure with `s > 0`.
* `ae_hausdorffMeasure_limsup_double_lintegral_eq_zero`: for any `α ≥ 0` and
  `u ∈ W^{r,q}_{\mathrm{loc}}(X, μ; Y)`, the normalized double closed-ball integral at scale
  `σ ^ (s + rq + α)` has zero upper limit as `σ → 0⁺` at `μH[α]`-almost every `x ∈ X`.
* `hausdorffMeasure_nonAvgLebesgueSet_eq_zero`,
  `hausdorffMeasure_nonAvgLebesgueSet_eq_zero_of_isAhlforsRegular`,
  `ae_hausdorffMeasure_isAvgLebesguePoint`,
  `ae_hausdorffMeasure_isAvgLebesguePoint_of_isAhlforsRegular`,
  `MemFractionalSobolev.hausdorffMeasure_nonAvgLebesgueSet_eq_zero`,
  `MemFractionalSobolev.ae_hausdorffMeasure_isAvgLebesguePoint`: `(μH[s - r * q]) D = 0` and
  `μH[s - r * q]`-almost everywhere average Lebesgue point property for local and global
  fractional Sobolev mappings when `r * q ≤ s`.

## Source correspondence

* `lem:contability of sup of Borel functions`
  (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:1083-1128`)
* `thm:hausdorff-dim-D` (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:1132-1235`)
* `thm:hausdorff-dim-D,intro` (`Fine_properties_of_Besov_functions_-_13.3.2026.tex:384-387`)
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_12954

/-! ### 1. Rational Reduction and Borel Measurability of Ball-Ratio Suprema -/

section SupMeasurability

private theorem exists_rat_seq_tendsto_Ioo {σ : ℝ} {σ₀ : ℝ≥0∞}
    (hσ_pos : 0 < σ) (hσ_lt : ENNReal.ofReal σ < σ₀) :
    ∃ q : ℕ → ℚ, (∀ n, σ < (q n : ℝ) ∧ ENNReal.ofReal (q n : ℝ) < σ₀) ∧
      Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 σ) := by
  by_cases htop : σ₀ = ⊤
  · have hex : ∀ n : ℕ, ∃ q : ℚ,
        σ < (q : ℝ) ∧ (q : ℝ) < σ + 1 / ((n : ℝ) + 1) := fun n ↦
      exists_rat_btwn (lt_add_of_pos_right σ (by positivity))
    choose q hq using hex
    refine ⟨q, fun n ↦ ⟨(hq n).1, htop ▸ ENNReal.ofReal_lt_top⟩, ?_⟩
    have hlim : Tendsto (fun n : ℕ ↦ σ + 1 / ((n : ℝ) + 1)) atTop (𝓝 (σ + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n ↦ (hq n).1.le) (fun n ↦ (hq n).2.le)
  · have hσ_toReal : σ < σ₀.toReal := by
      have h₀ : σ₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hσ_pos |>.trans hσ_lt).ne'
      have hlt' : ENNReal.ofReal σ < ENNReal.ofReal σ₀.toReal := by
        rwa [ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos h₀ htop)).mp hlt'
    have hex : ∀ n : ℕ, ∃ q : ℚ,
        σ < (q : ℝ) ∧ (q : ℝ) < min (σ + 1 / ((n : ℝ) + 1)) σ₀.toReal := fun n ↦
      exists_rat_btwn (lt_min (lt_add_of_pos_right σ (by positivity)) hσ_toReal)
    choose q hq using hex
    refine ⟨q, fun n ↦ ⟨(hq n).1, ?_⟩, ?_⟩
    · have hlt : (q n : ℝ) < σ₀.toReal := (hq n).2.trans_le (min_le_right _ _)
      have h₀ : σ₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hσ_pos |>.trans hσ_lt).ne'
      calc ENNReal.ofReal (q n : ℝ)
          < ENNReal.ofReal σ₀.toReal :=
            (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos h₀ htop)).mpr hlt
        _ = σ₀ := ENNReal.ofReal_toReal htop
    · have hlim : Tendsto (fun n : ℕ ↦ σ + 1 / ((n : ℝ) + 1)) atTop (𝓝 (σ + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at hlim
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun n ↦ (hq n).1.le) (fun n ↦ ((hq n).2.trans_le (min_le_left _ _)).le)

/-- If `φ : Set X → ℝ≥0∞` is monotone under set inclusion and `h : ℝ → ℝ` is positive and
continuous on `(0, ∞)`, then the supremum of `φ (closedBall x σ) / ENNReal.ofReal (h σ)` over all
real radii `0 < σ` with `ENNReal.ofReal σ < σ₀` equals the supremum over rational radii in the
same interval. -/
theorem iSup_closedBall_div_eq_rat {X : Type*} [PseudoMetricSpace X] {φ : Set X → ℝ≥0∞}
    (hmono : Monotone φ) {h : ℝ → ℝ} (hh_pos : ∀ {σ : ℝ}, 0 < σ → 0 < h σ)
    (hh_cont : ContinuousOn h (Ioi 0)) (σ₀ : ℝ≥0∞) (x : X) :
    (⨆ (σ : ℝ) (_ : 0 < σ ∧ ENNReal.ofReal σ < σ₀),
        φ (closedBall x σ) / ENNReal.ofReal (h σ)) =
      ⨆ (q : ℚ) (_ : 0 < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < σ₀),
        φ (closedBall x (q : ℝ)) / ENNReal.ofReal (h (q : ℝ)) := by
  set R : ℝ≥0∞ :=
    ⨆ (q : ℚ) (_ : 0 < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < σ₀),
      φ (closedBall x (q : ℝ)) / ENNReal.ofReal (h (q : ℝ))
  refine le_antisymm ?_ ?_
  · by_cases hR : R = ⊤
    · rw [hR]
      exact le_top
    refine iSup₂_le fun σ ⟨hσ_pos, hσ_lt⟩ ↦ ?_
    obtain ⟨q, hq_mem, hq_tend⟩ := exists_rat_seq_tendsto_Ioo hσ_pos hσ_lt
    have hhσ_pos : 0 < h σ := hh_pos hσ_pos
    have hhσ_ne_zero : ENNReal.ofReal (h σ) ≠ 0 := (ENNReal.ofReal_pos.mpr hhσ_pos).ne'
    have hhσ_ne_top : ENNReal.ofReal (h σ) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hbound : ∀ n : ℕ,
        φ (closedBall x σ) / ENNReal.ofReal (h σ) ≤
          R * (ENNReal.ofReal (h (q n : ℝ)) * (ENNReal.ofReal (h σ))⁻¹) := by
      intro n
      have hqn_pos : 0 < (q n : ℝ) := hσ_pos.trans (hq_mem n).1
      have hhqn_pos : 0 < h (q n : ℝ) := hh_pos hqn_pos
      have hhqn_ne_zero : ENNReal.ofReal (h (q n : ℝ)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr hhqn_pos).ne'
      have hhqn_ne_top : ENNReal.ofReal (h (q n : ℝ)) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hle_R : φ (closedBall x (q n : ℝ)) / ENNReal.ofReal (h (q n : ℝ)) ≤ R :=
        le_iSup₂ (f := fun (q : ℚ) (_ : 0 < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < σ₀) ↦
          φ (closedBall x (q : ℝ)) / ENNReal.ofReal (h (q : ℝ)))
          (q n) ⟨hqn_pos, (hq_mem n).2⟩
      calc φ (closedBall x σ) / ENNReal.ofReal (h σ)
          ≤ φ (closedBall x (q n : ℝ)) / ENNReal.ofReal (h σ) :=
            ENNReal.div_le_div_right
              (hmono (closedBall_subset_closedBall (hq_mem n).1.le)) _
        _ = (φ (closedBall x (q n : ℝ)) / ENNReal.ofReal (h (q n : ℝ))) *
              (ENNReal.ofReal (h (q n : ℝ)) * (ENNReal.ofReal (h σ))⁻¹) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
            congr 1
            rw [← mul_assoc, ENNReal.inv_mul_cancel hhqn_ne_zero hhqn_ne_top, one_mul]
        _ ≤ R * (ENNReal.ofReal (h (q n : ℝ)) * (ENNReal.ofReal (h σ))⁻¹) := by
            gcongr
    have hcont_at : ContinuousAt h σ := hh_cont.continuousAt (Ioi_mem_nhds hσ_pos)
    have htend_ofReal : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (h (q n : ℝ)))
        atTop (𝓝 (ENNReal.ofReal (h σ))) :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto).comp (hcont_at.tendsto.comp hq_tend)
    have htend_ratio : Tendsto
        (fun n : ℕ ↦ ENNReal.ofReal (h (q n : ℝ)) * (ENNReal.ofReal (h σ))⁻¹)
        atTop (𝓝 1) := by
      have hmul := ENNReal.Tendsto.mul_const htend_ofReal
        (Or.inr (ENNReal.inv_ne_top.mpr hhσ_ne_zero))
      rwa [ENNReal.mul_inv_cancel hhσ_ne_zero hhσ_ne_top] at hmul
    have htend_R : Tendsto
        (fun n : ℕ ↦ R * (ENNReal.ofReal (h (q n : ℝ)) * (ENNReal.ofReal (h σ))⁻¹))
        atTop (𝓝 R) := by
      have hmul := ENNReal.Tendsto.const_mul htend_ratio (Or.inr hR)
      rwa [mul_one] at hmul
    exact ge_of_tendsto' htend_R hbound
  · refine iSup₂_le fun q hq ↦ ?_
    exact le_iSup₂ (f := fun (σ : ℝ) (_ : 0 < σ ∧ ENNReal.ofReal σ < σ₀) ↦
      φ (closedBall x σ) / ENNReal.ofReal (h σ)) (q : ℝ) hq

private theorem iInter_closedBall_add_inv_nat {X : Type*} [PseudoMetricSpace X] (x : X) (r : ℝ) :
    (⋂ n : ℕ, closedBall x (r + 1 / ((n : ℝ) + 1))) = closedBall x r := by
  ext y
  simp only [mem_iInter, mem_closedBall]
  refine ⟨fun h ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_, fun h n ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact (h n).trans (by linarith)
  · exact h.trans (le_add_of_nonneg_right (by positivity))

/-- For any measure `φ` assigning finite measure to positive-radius closed balls, the map
`x ↦ φ (closedBall x r₀)` (`r₀ > 0`) is upper semicontinuous. -/
theorem upperSemicontinuous_measure_closedBall {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (φ : Measure X)
    (hfin : ∀ (x : X) {r : ℝ}, 0 < r → φ (closedBall x r) < ⊤) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    UpperSemicontinuous (fun x : X ↦ φ (closedBall x r₀)) := by
  refine upperSemicontinuous_closedBall (fun _ _ _ _ _ _ hsub ↦ measure_mono hsub)
    (fun x {r} hr ↦ ?_) hr₀
  let s : ℕ → Set X := fun n ↦ closedBall x (r + 1 / ((n : ℝ) + 1))
  have hs_anti : Antitone s := fun m n hmn ↦ by
    refine closedBall_subset_closedBall ?_
    gcongr
  have hs_meas : ∀ n, NullMeasurableSet (s n) φ := fun _ ↦
    isClosed_closedBall.measurableSet.nullMeasurableSet
  have hs_fin : ∃ n, φ (s n) ≠ ⊤ := ⟨0, (hfin x (by positivity)).ne⟩
  have h_inter : φ (closedBall x r) = ⨅ n : ℕ, φ (s n) := by
    rw [← iInter_closedBall_add_inv_nat x r]
    exact hs_anti.measure_iInter hs_meas hs_fin
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact ha.trans_le (measure_mono (closedBall_subset_closedBall (mem_Ioi.mp hρ).le))
  · rw [h_inter] at hb
    obtain ⟨n, hn⟩ := iInf_lt_iff.mp hb
    have hlt : r < r + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right r (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hlt] with ρ hρ
    exact (measure_mono (closedBall_subset_closedBall hρ.2.le)).trans_lt hn

/-- For any Borel measure `φ` finite on positive-radius closed balls, `x ↦ φ (closedBall x r₀)`
(`r₀ > 0`) is Borel measurable. -/
theorem measurable_measure_closedBall {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (φ : Measure X)
    (hfin : ∀ (x : X) {r : ℝ}, 0 < r → φ (closedBall x r) < ⊤) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    Measurable (fun x : X ↦ φ (closedBall x r₀)) :=
  (upperSemicontinuous_measure_closedBall φ hfin hr₀).measurable

/-- If `φ` is a Borel measure finite on positive-radius closed balls and `h : ℝ → ℝ` is positive
and continuous on `(0, ∞)`, then
`x ↦ ⨆ (σ : ℝ) (_ : 0 < σ ∧ ENNReal.ofReal σ < σ₀), φ (closedBall x σ) / ENNReal.ofReal (h σ)`
is Borel measurable. -/
theorem measurable_iSup_closedBall_div {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (φ : Measure X)
    (hfin : ∀ (x : X) {r : ℝ}, 0 < r → φ (closedBall x r) < ⊤) {h : ℝ → ℝ}
    (hh_pos : ∀ {σ : ℝ}, 0 < σ → 0 < h σ) (hh_cont : ContinuousOn h (Ioi 0)) (σ₀ : ℝ≥0∞) :
    Measurable (fun x : X ↦
      ⨆ (σ : ℝ) (_ : 0 < σ ∧ ENNReal.ofReal σ < σ₀),
        φ (closedBall x σ) / ENNReal.ofReal (h σ)) := by
  have heq : (fun x : X ↦
        ⨆ (σ : ℝ) (_ : 0 < σ ∧ ENNReal.ofReal σ < σ₀),
          φ (closedBall x σ) / ENNReal.ofReal (h σ)) =
      fun x : X ↦
        ⨆ (q : ℚ) (_ : 0 < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < σ₀),
          φ (closedBall x (q : ℝ)) / ENNReal.ofReal (h (q : ℝ)) := by
    ext x
    exact iSup_closedBall_div_eq_rat (fun _ _ hsub ↦ measure_mono hsub) hh_pos hh_cont σ₀ x
  rw [heq]
  refine Measurable.iSup fun q ↦ ?_
  by_cases hq : 0 < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < σ₀
  · simp_rw [iSup_pos hq]
    exact (measurable_measure_closedBall φ hfin hq.1).div_const _
  · simp_rw [iSup_neg hq]
    exact measurable_const

end SupMeasurability

/-! ### 2. Exceptional Set of Non-Average Lebesgue Points and Fractional Sobolev Vanishing -/

section SobolevAverage

/-- The exceptional set `D` of points where the upper limit as `ε → 0⁺` of the double closed-ball
average `⨍⁻ z in closedBall x ε, ⨍⁻ y in closedBall x ε, (edist (u z) (u y)) ^ q ∂μ ∂μ` is
strictly positive. -/
def nonAvgLebesgueSet {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] (μ : Measure X) (q : ℝ) (u : X → Y) : Set X :=
  {x : X | 0 < limsup (fun ε : ℝ ↦
    ⨍⁻ z in closedBall x ε, ⨍⁻ y in closedBall x ε, (edist (u z) (u y)) ^ q ∂μ ∂μ) (𝓝[>] 0)}

/-- Definitional unfolding of `nonAvgLebesgueSet`. -/
theorem nonAvgLebesgueSet_def {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] (μ : Measure X) (q : ℝ) (u : X → Y) :
    nonAvgLebesgueSet μ q u =
      {x : X | 0 < limsup (fun ε : ℝ ↦
        ⨍⁻ z in closedBall x ε, ⨍⁻ y in closedBall x ε,
          (edist (u z) (u y)) ^ q ∂μ ∂μ) (𝓝[>] 0)} := by
  rfl

/-- Membership characterization for `nonAvgLebesgueSet`. -/
@[simp, grind =]
theorem mem_nonAvgLebesgueSet_iff {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] {μ : Measure X} {q : ℝ} {u : X → Y} {x : X} :
    x ∈ nonAvgLebesgueSet μ q u ↔
      0 < limsup (fun ε : ℝ ↦
        ⨍⁻ z in closedBall x ε, ⨍⁻ y in closedBall x ε,
          (edist (u z) (u y)) ^ q ∂μ ∂μ) (𝓝[>] 0) := by
  rfl

private theorem ennreal_limsup_nhdsGT_eq_zero_iff {F : ℝ → ℝ≥0∞} :
    limsup F (𝓝[>] (0 : ℝ)) = 0 ↔ Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  constructor
  · intro hlim
    rw [tendsto_order]
    refine ⟨fun a ha ↦ (not_lt_zero ha).elim, fun b hb ↦ ?_⟩
    rw [Filter.limsup_eq] at hlim
    have hlt : sInf {a : ℝ≥0∞ | ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε ≤ a} < b := hlim ▸ hb
    obtain ⟨a, ha_ev, hab⟩ := sInf_lt_iff.mp hlt
    exact ha_ev.mono fun _ hε ↦ hε.trans_lt hab
  · intro htend
    exact htend.limsup_eq

/-- A point `x` lies outside `nonAvgLebesgueSet μ q u` if and only if `x` is an average Lebesgue
point of `u` with exponent `q`. -/
theorem notMem_nonAvgLebesgueSet_iff_isAvgLebesguePoint {X Y : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [PseudoMetricSpace Y] {μ : Measure X} {q : ℝ} {u : X → Y} {x : X} :
    x ∉ nonAvgLebesgueSet μ q u ↔ IsAvgLebesguePoint μ q u x := by
  rw [mem_nonAvgLebesgueSet_iff, not_lt, nonpos_iff_eq_zero,
    ennreal_limsup_nhdsGT_eq_zero_iff, isAvgLebesguePoint_iff]

/-- Under an Ahlfors `s`-regular measure `μ` with `0 < s`, every singleton has measure zero. -/
theorem measure_singleton_eq_zero_of_isAhlforsRegular {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {s : ℝ} (hs : 0 < s) (μ : Measure X) [IsAhlforsRegular s μ] (x : X) :
    μ {x} = 0 := by
  have h := isAhlforsRegularWith_constants s μ
  have hbound : ∀ n : ℕ,
      μ {x} ≤ upperAhlforsRegularConstant s μ *
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) ^ s := by
    intro n
    have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    calc μ {x}
        ≤ μ (closedBall x (1 / ((n : ℝ) + 1))) :=
          measure_mono (singleton_subset_iff.mpr (mem_closedBall_self hr.le))
      _ ≤ upperAhlforsRegularConstant s μ * ENNReal.ofReal (1 / ((n : ℝ) + 1)) ^ s :=
          h.measure_closedBall_le x hr
  have htend_r : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h0 : ENNReal.ofReal 0 = 0 := ENNReal.ofReal_zero
    rw [← h0]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have htend_rpow : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1)) ^ s)
      atTop (𝓝 0) := by
    have hp := ((ENNReal.continuous_rpow_const (y := s)).tendsto 0).comp htend_r
    rwa [ENNReal.zero_rpow_of_pos hs] at hp
  have htend_mul : Tendsto
      (fun n : ℕ ↦ (upperAhlforsRegularConstant s μ : ℝ≥0∞) *
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) ^ s) atTop (𝓝 0) := by
    have hm := ENNReal.Tendsto.const_mul htend_rpow
      (Or.inr (ENNReal.coe_ne_top (r := upperAhlforsRegularConstant s μ)))
    rwa [mul_zero] at hm
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend_mul hbound)

private theorem ediam_closedBall_le_two_mul {X : Type*} [PseudoMetricSpace X] (x : X)
    (σ : ℝ) :
    ediam (closedBall x σ) ≤ ENNReal.ofReal (2 * σ) := by
  refine Metric.ediam_le fun y hy z hz ↦ ?_
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have hyx : dist y x ≤ σ := mem_closedBall.mp hy
  have hzx : dist z x ≤ σ := mem_closedBall.mp hz
  have htri : dist y z ≤ dist y x + dist x z := dist_triangle y x z
  rw [dist_comm x z] at htri
  linarith

private theorem ae_ball_hausdorffMeasure_limsup_double_lintegral_eq_zero
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y]
    {s r q α : ℝ} (hα : 0 ≤ α) {μ : Measure X} {u : X → Y}
    (hu : MemFractionalSobolevLoc μ s r q u) (hdiam : 0 < ediam (univ : Set X))
    (x₀ : X) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∀ᵐ x ∂((μH[α] : Measure X).restrict (ball x₀ R₀)),
      limsup (fun σ : ℝ ↦
        (∫⁻ y in closedBall x σ, ∫⁻ z in closedBall x σ,
          (edist (u z) (u y)) ^ q ∂μ ∂μ) /
          ENNReal.ofReal σ ^ (s + r * q + α)) (𝓝[>] 0) = 0 := by
  obtain ⟨hs, hr₀, _, hq, hreg, _, hu_loc, hu_sob⟩ := memFractionalSobolevLoc_iff.mp hu
  have : IsAhlforsRegular s μ := hreg
  have hpos_balls : HasPosFiniteBalls μ := IsAhlforsRegular.hasPosFiniteBalls (s := s) μ hdiam
  have : SigmaFinite μ := hpos_balls.sigmaFinite
  have : SecondCountableTopology X := IsAhlforsRegular.secondCountableTopology μ hs.le
  let B₀ : Set X := ball x₀ R₀
  let B₁ : Set X := ball x₀ (R₀ + 1)
  let B₂ : Set X := ball x₀ (R₀ + 2)
  let p_exp : ℝ := s + r * q
  have hp_pos : 0 < p_exp := by positivity
  let V : X × X → ℝ≥0∞ := fun p ↦ (edist (u p.1) (u p.2)) ^ q
  let K : X × X → ℝ≥0∞ := fun p ↦ V p / (edist p.1 p.2) ^ p_exp
  have hV_meas : AEMeasurable V (μ.prod μ) :=
    ((memLocalLqProd_iff.mp hu_loc).1).pow_const q
  have hK_meas : AEMeasurable K (μ.prod μ) :=
    hV_meas.div ((continuous_edist.measurable).pow_const p_exp).aemeasurable
  let rSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hrSeq_pos : ∀ n, 0 < rSeq n := fun n ↦ by positivity
  have hrSeq_le_one : ∀ n, rSeq n ≤ 1 := fun n ↦ by
    dsimp [rSeq]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hrSeq_anti : Antitone rSeq := fun m n hmn ↦ by
    dsimp [rSeq]
    gcongr
  have hrSeq_tend : Tendsto rSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let fSeq : ℕ → X → ℝ≥0∞ := fun n y ↦
    B₁.indicator (fun y ↦ ∫⁻ z in closedBall y (rSeq n), K (z, y) ∂μ) y
  let μSeq : ℕ → Measure X := fun n ↦ μ.withDensity (fSeq n)
  let stripSet : ℕ → Set X → Set (X × X) := fun n A ↦
    {p : X × X | p.2 ∈ A ∧ dist p.1 p.2 ≤ rSeq n}
  have hstrip_meas : ∀ n {A : Set X}, MeasurableSet A → MeasurableSet (stripSet n A) := by
    intro n A hA
    exact (hA.preimage measurable_snd).inter
      (measurableSet_le continuous_dist.measurable measurable_const)
  have hμSeq_eq_strip : ∀ n {A : Set X}, MeasurableSet A → A ⊆ B₁ →
      μSeq n A = ∫⁻ p in stripSet n A, K p ∂(μ.prod μ) := by
    intro n A hA hAB₁
    dsimp [μSeq]
    rw [withDensity_apply _ hA, ← lintegral_indicator hA]
    have hind_eq : ∀ y : X,
        A.indicator (fSeq n) y = ∫⁻ z, (stripSet n A).indicator K (z, y) ∂μ := by
      intro y
      by_cases hy : y ∈ A
      · have hy₁ : y ∈ B₁ := hAB₁ hy
        simp only [indicator_of_mem hy, fSeq, indicator_of_mem hy₁]
        rw [← lintegral_indicator isClosed_closedBall.measurableSet]
        congr 1
        ext z
        by_cases hz : z ∈ closedBall y (rSeq n)
        · have hp : (z, y) ∈ stripSet n A := ⟨hy, mem_closedBall.mp hz⟩
          simp [hz, hp]
        · have hp : (z, y) ∉ stripSet n A := fun h ↦ hz (mem_closedBall.mpr h.2)
          simp [hz, hp]
      · simp only [indicator_of_notMem hy]
        have hzero : (fun z ↦ (stripSet n A).indicator K (z, y)) = fun _ ↦ 0 := by
          ext z
          have hp : (z, y) ∉ stripSet n A := fun h ↦ hy h.1
          simp [hp]
        rw [hzero]
        simp
    simp_rw [hind_eq]
    rw [← lintegral_prod_symm _ (hK_meas.indicator (hstrip_meas n hA)),
      lintegral_indicator (hstrip_meas n hA)]
  have hB₂_fin : ∫⁻ p in B₂ ×ˢ B₂, K p ∂(μ.prod μ) < ⊤ := by
    have hsob : sobolevEnergyOn μ s r q B₂ u < ⊤ := hu_sob x₀ (by positivity)
    rw [sobolevEnergyOn_def] at hsob
    have hp_eq : r * q + s = p_exp := add_comm _ _
    simpa only [K, V, hp_eq] using hsob
  have hstrip_sub_B₂ : ∀ n, stripSet n B₁ ⊆ B₂ ×ˢ B₂ := by
    intro n ⟨z, y⟩ ⟨hy, hzy⟩
    have hyB₁ : dist y x₀ < R₀ + 1 := mem_ball.mp hy
    have hr1 : rSeq n ≤ 1 := hrSeq_le_one n
    refine ⟨mem_ball.mpr ?_, mem_ball.mpr (by linarith)⟩
    have htri : dist z x₀ ≤ dist z y + dist y x₀ := dist_triangle z y x₀
    linarith
  have hμSeq_univ_lt_top : ∀ n, μSeq n univ < ⊤ := by
    intro n
    have huniv : μSeq n univ = μSeq n B₁ := by
      dsimp [μSeq, B₁]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        withDensity_apply _ isOpen_ball.measurableSet,
        ← lintegral_indicator isOpen_ball.measurableSet]
      congr 1
      ext y
      by_cases hy : y ∈ ball x₀ (R₀ + 1) <;> simp [fSeq, B₁, hy]
    rw [huniv, hμSeq_eq_strip n isOpen_ball.measurableSet Subset.rfl]
    exact (lintegral_mono_set (hstrip_sub_B₂ n)).trans_lt hB₂_fin
  have hμSeq_fin : ∀ n (x : X) {r : ℝ}, 0 < r → μSeq n (closedBall x r) < ⊤ :=
    fun n x _ _ ↦ (measure_mono (subset_univ _)).trans_lt (hμSeq_univ_lt_top n)
  have hB₀_sub_B₁ : B₀ ⊆ B₁ := ball_subset_ball (by linarith)
  have hμSeq_B₀_tend : Tendsto (fun n ↦ μSeq n B₀) atTop (𝓝 0) := by
    let νK : Measure (X × X) := (μ.prod μ).withDensity K
    let S : ℕ → Set (X × X) := fun n ↦ stripSet n B₀
    have hS_anti : Antitone S := fun m n hmn p hp ↦ ⟨hp.1, hp.2.trans (hrSeq_anti hmn)⟩
    have hS_meas : ∀ n, NullMeasurableSet (S n) νK := fun n ↦
      (hstrip_meas n isOpen_ball.measurableSet).nullMeasurableSet
    have hS_fin : ∃ n, νK (S n) ≠ ⊤ := by
      refine ⟨0, ?_⟩
      dsimp [νK, S]
      rw [withDensity_apply _ (hstrip_meas 0 isOpen_ball.measurableSet)]
      have hsub : stripSet 0 B₀ ⊆ B₂ ×ˢ B₂ :=
        fun p hp ↦ hstrip_sub_B₂ 0 ⟨hB₀_sub_B₁ hp.1, hp.2⟩
      exact ((lintegral_mono_set hsub).trans_lt hB₂_fin).ne
    have h_inter : (⋂ n : ℕ, S n) = {p : X × X | p.2 ∈ B₀ ∧ p.1 = p.2} := by
      ext ⟨z, y⟩
      simp only [S, stripSet, mem_iInter]
      change (∀ n : ℕ, y ∈ B₀ ∧ dist z y ≤ rSeq n) ↔ y ∈ B₀ ∧ z = y
      rw [forall_and]
      refine ⟨fun ⟨hy, hdist⟩ ↦ ⟨hy 0, ?_⟩, fun ⟨hy, hzy⟩ ↦ ⟨fun _ ↦ hy, fun n ↦ ?_⟩⟩
      · refine dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        simpa [rSeq] using (hdist n).trans hn.le
      · rw [hzy, dist_self]
        exact (hrSeq_pos n).le
    have hdiag_meas : MeasurableSet {p : X × X | p.2 ∈ B₀ ∧ p.1 = p.2} :=
      (isOpen_ball.measurableSet.preimage measurable_snd).inter isClosed_diagonal.measurableSet
    have hdiag_prod_zero : (μ.prod μ) {p : X × X | p.2 ∈ B₀ ∧ p.1 = p.2} = 0 := by
      rw [← lintegral_indicator_one hdiag_meas,
        lintegral_prod_symm _ (measurable_one.indicator hdiag_meas).aemeasurable]
      have hinner : ∀ y : X,
          (∫⁻ z, ({p : X × X | p.2 ∈ B₀ ∧ p.1 = p.2}).indicator 1 (z, y) ∂μ) = 0 := by
        intro y
        by_cases hy : y ∈ B₀
        · have heq : (fun z ↦ ({p : X × X | p.2 ∈ B₀ ∧ p.1 = p.2}).indicator
              (1 : X × X → ℝ≥0∞) (z, y)) = ({y} : Set X).indicator 1 := by
            ext z
            by_cases hzy : z = y <;> simp [hy, hzy]
          rw [heq, lintegral_indicator_one (measurableSet_singleton y)]
          exact measure_singleton_eq_zero_of_isAhlforsRegular hs μ y
        · have heq : (fun z ↦ ({p : X × X | p.2 ∈ B₀ ∧ p.1 = p.2}).indicator
              (1 : X × X → ℝ≥0∞) (z, y)) = fun _ ↦ 0 := by
            ext z
            simp [hy]
          rw [heq]
          simp
      simp [hinner]
    have hνK_inter : νK (⋂ n : ℕ, S n) = 0 := by
      rw [h_inter, withDensity_apply _ hdiag_meas]
      exact setLIntegral_measure_zero _ _ hdiag_prod_zero
    have htend : Tendsto (fun n ↦ νK (S n)) atTop (𝓝 (νK (⋂ n : ℕ, S n))) :=
      tendsto_measure_iInter_atTop hS_meas hS_anti hS_fin
    rw [hνK_inter] at htend
    have hμ_eq_νK : (fun n ↦ μSeq n B₀) = fun n ↦ νK (S n) := by
      ext n
      dsimp [νK, S]
      rw [hμSeq_eq_strip n isOpen_ball.measurableSet hB₀_sub_B₁,
        withDensity_apply _ (hstrip_meas n isOpen_ball.measurableSet)]
    rwa [hμ_eq_νK]
  let hαFun : ℝ → ℝ := fun σ ↦ (2 * σ) ^ α
  have hhα_pos : ∀ {σ : ℝ}, 0 < σ → 0 < hαFun σ := fun hσ ↦
    Real.rpow_pos_of_pos (by positivity) α
  have hhα_cont : ContinuousOn hαFun (Ioi 0) :=
    (continuousOn_const.mul (continuousOn_id' (Ioi 0))).rpow_const fun σ hσ ↦
      Or.inl (mul_pos zero_lt_two (mem_Ioi.mp hσ)).ne'
  let G : ℕ → X → ℝ≥0∞ := fun n x ↦
    ⨆ (σ : ℝ) (_ : 0 < σ ∧ ENNReal.ofReal σ < ENNReal.ofReal (rSeq n)),
      μSeq n (closedBall x σ) / ENNReal.ofReal (hαFun σ)
  let g : X → ℝ≥0∞ := fun x ↦ liminf (fun n ↦ G n x) atTop
  have hG_meas : ∀ n, Measurable (G n) := fun n ↦
    measurable_iSup_closedBall_div (μSeq n) (hμSeq_fin n) hhα_pos hhα_cont
      (ENNReal.ofReal (rSeq n))
  have hg_meas : Measurable g := Measurable.liminf hG_meas
  let ζ : Set X → ℝ≥0∞ := fun S ↦ (ediam S) ^ α
  obtain ⟨lam, _, _, hζ_adm, _⟩ :=
    isCaratheodoryAdmissible_ediam_rpow_of_isAhlforsRegular hs hα μ hdiam
  have hg_le_ζ : ∀ x ∈ B₀ \ (∅ : Set X),
      g x ≤ liminf (fun n ↦
        ⨆ (σ : ℝ) (_ : 0 < σ ∧ σ < rSeq n),
          μSeq n (closedBall x σ) / ζ (closedBall x σ)) atTop := by
    intro x _
    refine liminf_le_liminf (Filter.Eventually.of_forall fun n ↦ ?_)
    refine iSup₂_le fun σ ⟨hσ_pos, hσ_lt_ofReal⟩ ↦ ?_
    have hσ_lt : σ < rSeq n :=
      (ENNReal.ofReal_lt_ofReal_iff (hrSeq_pos n)).mp hσ_lt_ofReal
    have hζ_le : ζ (closedBall x σ) ≤ ENNReal.ofReal (hαFun σ) := by
      dsimp [ζ, hαFun]
      calc (ediam (closedBall x σ)) ^ α
          ≤ (ENNReal.ofReal (2 * σ)) ^ α :=
            ENNReal.rpow_le_rpow (ediam_closedBall_le_two_mul x σ) hα
        _ = ENNReal.ofReal ((2 * σ) ^ α) := by
            rw [ENNReal.ofReal_rpow_of_pos (mul_pos zero_lt_two hσ_pos)]
    exact (ENNReal.div_le_div_left hζ_le _).trans
      (le_iSup₂ (f := fun (σ : ℝ) (_ : 0 < σ ∧ σ < rSeq n) ↦
        μSeq n (closedBall x σ) / ζ (closedBall x σ)) σ ⟨hσ_pos, hσ_lt⟩)
  have hlint_le := setLIntegral_caratheodoryMeasure_le_liminf μSeq hζ_adm hrSeq_pos hrSeq_tend
    isOpen_ball (measure_empty (μ := caratheodoryMeasure ζ)) hg_meas.aemeasurable hg_le_ζ
  have hliminf_B₀ : liminf (fun n ↦ μSeq n B₀) atTop = 0 := hμSeq_B₀_tend.liminf_eq
  rw [hliminf_B₀, mul_zero, caratheodoryMeasure_ediam_rpow_eq_hausdorffMeasure] at hlint_le
  have hg_ae_zero : ∀ᵐ x ∂((μH[α] : Measure X).restrict B₀), g x = 0 :=
    (lintegral_eq_zero_iff hg_meas).mp (nonpos_iff_eq_zero.mp hlint_le)
  have hB₀_mem : ∀ᵐ x ∂((μH[α] : Measure X).restrict B₀), x ∈ B₀ :=
    ae_restrict_mem isOpen_ball.measurableSet
  filter_upwards [hg_ae_zero, hB₀_mem] with x hgx hxB₀
  have hiInf_G : (⨅ n : ℕ, G n x) = 0 := by
    refine nonpos_iff_eq_zero.mp (le_trans ?_ hgx.le)
    change (⨅ n : ℕ, G n x) ≤ liminf (fun n ↦ G n x) atTop
    rw [Filter.liminf_eq]
    exact le_sSup (Filter.Eventually.of_forall fun n ↦ iInf_le (fun k ↦ G k x) n)
  let Φ : ℝ → ℝ≥0∞ := fun τ ↦
    (∫⁻ y in closedBall x τ, ∫⁻ z in closedBall y τ, V (z, y) ∂μ ∂μ) /
      ENNReal.ofReal τ ^ (p_exp + α)
  have hΦ_le_G : ∀ (n : ℕ) {τ : ℝ}, 0 < τ → τ < rSeq n →
      Φ τ ≤ ENNReal.ofReal (2 ^ α) * G n x := by
    intro n τ hτ_pos hτ_lt
    have hτ_le_one : τ ≤ 1 := hτ_lt.le.trans (hrSeq_le_one n)
    have hball_sub_B₁ : closedBall x τ ⊆ B₁ := by
      intro y hy
      rw [mem_ball]
      have hyx : dist y x ≤ τ := mem_closedBall.mp hy
      have hxx₀ : dist x x₀ < R₀ := mem_ball.mp hxB₀
      have htri : dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
      linarith
    have hV_le_K : ∀ (y : X) (z : X), z ∈ closedBall y τ →
        V (z, y) ≤ ENNReal.ofReal τ ^ p_exp * K (z, y) := by
      intro y z hz
      by_cases hzy : z = y
      · subst hzy
        simp [V, ENNReal.zero_rpow_of_pos hq]
      · have hed_pos : 0 < edist z y := edist_pos.mpr hzy
        have hed_le : edist z y ≤ ENNReal.ofReal τ := by
          rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal (mem_closedBall.mp hz)
        have hrpow_ne_zero : (edist z y) ^ p_exp ≠ 0 :=
          (ENNReal.rpow_pos hed_pos (edist_ne_top z y)).ne'
        have hrpow_ne_top : (edist z y) ^ p_exp ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg hp_pos.le (edist_ne_top z y)
        calc V (z, y)
            = (edist z y) ^ p_exp * K (z, y) := by
              dsimp [K]
              rw [mul_comm, ENNReal.div_mul_cancel hrpow_ne_zero hrpow_ne_top]
          _ ≤ ENNReal.ofReal τ ^ p_exp * K (z, y) := by
              gcongr
    have hτp_ne_zero : ENNReal.ofReal τ ^ p_exp ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hτ_pos) ENNReal.ofReal_ne_top).ne'
    have hτp_ne_top : ENNReal.ofReal τ ^ p_exp ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top
    have hint_le :
        (∫⁻ y in closedBall x τ, ∫⁻ z in closedBall y τ, V (z, y) ∂μ ∂μ) ≤
          ENNReal.ofReal τ ^ p_exp * μSeq n (closedBall x τ) := by
      calc ∫⁻ y in closedBall x τ, ∫⁻ z in closedBall y τ, V (z, y) ∂μ ∂μ
          ≤ ∫⁻ y in closedBall x τ, ∫⁻ z in closedBall y τ,
              ENNReal.ofReal τ ^ p_exp * K (z, y) ∂μ ∂μ := by
            refine lintegral_mono fun y ↦ ?_
            exact setLIntegral_mono_ae' isClosed_closedBall.measurableSet
              (Filter.Eventually.of_forall fun z hz ↦ hV_le_K y z hz)
        _ = ENNReal.ofReal τ ^ p_exp *
              ∫⁻ y in closedBall x τ, ∫⁻ z in closedBall y τ, K (z, y) ∂μ ∂μ := by
            simp_rw [lintegral_const_mul' _ _ hτp_ne_top]
        _ ≤ ENNReal.ofReal τ ^ p_exp *
              ∫⁻ y in closedBall x τ, ∫⁻ z in closedBall y (rSeq n), K (z, y) ∂μ ∂μ := by
            gcongr
        _ = ENNReal.ofReal τ ^ p_exp * μSeq n (closedBall x τ) := by
            congr 1
            dsimp [μSeq]
            rw [withDensity_apply _ isClosed_closedBall.measurableSet]
            refine setLIntegral_congr_fun isClosed_closedBall.measurableSet fun y hy ↦ ?_
            simp [fSeq, hball_sub_B₁ hy]
    have h_ofReal_2α_pos : 0 < ENNReal.ofReal (2 ^ α) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos zero_lt_two α)
    have h_ofReal_2α_ne_zero : ENNReal.ofReal (2 ^ α) ≠ 0 := h_ofReal_2α_pos.ne'
    have h_ofReal_2α_ne_top : ENNReal.ofReal (2 ^ α) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hhα_eq : ENNReal.ofReal (hαFun τ) =
        ENNReal.ofReal (2 ^ α) * ENNReal.ofReal τ ^ α := by
      dsimp [hαFun]
      rw [Real.mul_rpow zero_le_two hτ_pos.le,
        ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two α),
        ENNReal.ofReal_rpow_of_pos hτ_pos]
    have hG_term : μSeq n (closedBall x τ) / ENNReal.ofReal (hαFun τ) ≤ G n x := by
      have hτ_ofReal_lt : ENNReal.ofReal τ < ENNReal.ofReal (rSeq n) :=
        (ENNReal.ofReal_lt_ofReal_iff (hrSeq_pos n)).mpr hτ_lt
      exact le_iSup₂ (f := fun (σ : ℝ) (_ : 0 < σ ∧ ENNReal.ofReal σ < ENNReal.ofReal (rSeq n)) ↦
        μSeq n (closedBall x σ) / ENNReal.ofReal (hαFun σ)) τ ⟨hτ_pos, hτ_ofReal_lt⟩
    calc Φ τ
        ≤ (ENNReal.ofReal τ ^ p_exp * μSeq n (closedBall x τ)) /
            ENNReal.ofReal τ ^ (p_exp + α) :=
          ENNReal.div_le_div_right hint_le _
      _ = (ENNReal.ofReal τ ^ p_exp * μSeq n (closedBall x τ)) /
            (ENNReal.ofReal τ ^ p_exp * ENNReal.ofReal τ ^ α) := by
          rw [ENNReal.rpow_add p_exp α (ENNReal.ofReal_pos.mpr hτ_pos).ne' ENNReal.ofReal_ne_top]
      _ = μSeq n (closedBall x τ) / ENNReal.ofReal τ ^ α := by
          rw [ENNReal.mul_div_mul_left _ _ hτp_ne_zero hτp_ne_top]
      _ = ENNReal.ofReal (2 ^ α) *
            (μSeq n (closedBall x τ) / ENNReal.ofReal (hαFun τ)) := by
          rw [hhα_eq, div_eq_mul_inv, div_eq_mul_inv,
            ENNReal.mul_inv (Or.inl h_ofReal_2α_ne_zero) (Or.inl h_ofReal_2α_ne_top),
            ← mul_assoc, mul_comm (ENNReal.ofReal (2 ^ α)), mul_assoc,
            ← mul_assoc (ENNReal.ofReal (2 ^ α)),
            ENNReal.mul_inv_cancel h_ofReal_2α_ne_zero h_ofReal_2α_ne_top, one_mul]
      _ ≤ ENNReal.ofReal (2 ^ α) * G n x := by
          gcongr
  have hΦ_tend : Tendsto Φ (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ (not_lt_zero ha).elim, fun b hb ↦ ?_⟩
    have hc_ne_top : ENNReal.ofReal (2 ^ α) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hb_div_pos : 0 < b / ENNReal.ofReal (2 ^ α) :=
      ENNReal.div_pos hb.ne' hc_ne_top
    obtain ⟨n, hn⟩ := iInf_lt_iff.mp (hiInf_G ▸ hb_div_pos)
    filter_upwards [Ioo_mem_nhdsGT (hrSeq_pos n)] with τ hτ
    calc Φ τ
        ≤ ENNReal.ofReal (2 ^ α) * G n x := hΦ_le_G n hτ.1 hτ.2
      _ = G n x * ENNReal.ofReal (2 ^ α) := mul_comm _ _
      _ < b := ENNReal.mul_lt_of_lt_div hn
  let Ψ : ℝ → ℝ≥0∞ := fun σ ↦
    (∫⁻ y in closedBall x σ, ∫⁻ z in closedBall x σ,
      (edist (u z) (u y)) ^ q ∂μ ∂μ) /
      ENNReal.ofReal σ ^ (s + r * q + α)
  have hΨ_le_Φ : ∀ {σ : ℝ}, 0 < σ →
      Ψ σ ≤ ENNReal.ofReal 2 ^ (p_exp + α) * Φ (2 * σ) := by
    intro σ hσ
    have hint_two :
        (∫⁻ y in closedBall x σ, ∫⁻ z in closedBall x σ, V (z, y) ∂μ ∂μ) ≤
          ∫⁻ y in closedBall x (2 * σ), ∫⁻ z in closedBall y (2 * σ), V (z, y) ∂μ ∂μ := by
      calc ∫⁻ y in closedBall x σ, ∫⁻ z in closedBall x σ, V (z, y) ∂μ ∂μ
          ≤ ∫⁻ y in closedBall x σ, ∫⁻ z in closedBall y (2 * σ), V (z, y) ∂μ ∂μ := by
            refine setLIntegral_mono_ae' isClosed_closedBall.measurableSet
              (Filter.Eventually.of_forall fun y hy ↦ lintegral_mono_set fun z hz ↦ ?_)
            rw [mem_closedBall]
            have hzx : dist z x ≤ σ := mem_closedBall.mp hz
            have hyx : dist y x ≤ σ := mem_closedBall.mp hy
            have htri : dist z y ≤ dist z x + dist x y := dist_triangle z x y
            rw [dist_comm x y] at htri
            linarith
        _ ≤ ∫⁻ y in closedBall x (2 * σ), ∫⁻ z in closedBall y (2 * σ), V (z, y) ∂μ ∂μ :=
            lintegral_mono_set (closedBall_subset_closedBall (by linarith))
    have hc2_pos : 0 < ENNReal.ofReal 2 ^ (p_exp + α) :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr zero_lt_two) ENNReal.ofReal_ne_top
    have hc2_ne_zero : ENNReal.ofReal 2 ^ (p_exp + α) ≠ 0 := hc2_pos.ne'
    have hc2_ne_top : ENNReal.ofReal 2 ^ (p_exp + α) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
    have hpow_two : ENNReal.ofReal (2 * σ) ^ (p_exp + α) =
        ENNReal.ofReal 2 ^ (p_exp + α) * ENNReal.ofReal σ ^ (p_exp + α) := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
    calc Ψ σ
        ≤ (∫⁻ y in closedBall x (2 * σ), ∫⁻ z in closedBall y (2 * σ), V (z, y) ∂μ ∂μ) /
            ENNReal.ofReal σ ^ (p_exp + α) :=
          ENNReal.div_le_div_right hint_two _
      _ = ENNReal.ofReal 2 ^ (p_exp + α) * Φ (2 * σ) := by
          dsimp [Φ]
          rw [hpow_two, div_eq_mul_inv, div_eq_mul_inv,
            ENNReal.mul_inv (Or.inl hc2_ne_zero) (Or.inl hc2_ne_top),
            ← mul_assoc, mul_comm (ENNReal.ofReal 2 ^ (p_exp + α)), mul_assoc,
            ← mul_assoc (ENNReal.ofReal 2 ^ (p_exp + α)),
            ENNReal.mul_inv_cancel hc2_ne_zero hc2_ne_top, one_mul]
  have htend_mul_two : Tendsto (fun σ : ℝ ↦ 2 * σ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun σ : ℝ ↦ 2 * σ) (𝓝[>] 0) (𝓝 (2 * 0)) :=
        ((continuous_const.mul continuous_id').tendsto 0).mono_left nhdsWithin_le_nhds
      rwa [mul_zero] at h
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact mul_pos zero_lt_two (mem_Ioi.mp hσ)
  have hΦ2_tend : Tendsto (fun σ : ℝ ↦ ENNReal.ofReal 2 ^ (p_exp + α) * Φ (2 * σ))
      (𝓝[>] 0) (𝓝 0) := by
    have hc2_ne_top : ENNReal.ofReal 2 ^ (p_exp + α) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
    have hm := ENNReal.Tendsto.const_mul (hΦ_tend.comp htend_mul_two) (Or.inr hc2_ne_top)
    rwa [mul_zero] at hm
  have hΨ_tend : Tendsto Ψ (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ ↦ 0) tendsto_const_nhds hΦ2_tend
      (Filter.Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact hΨ_le_Φ (mem_Ioi.mp hσ)
  exact ennreal_limsup_nhdsGT_eq_zero_iff.mpr hΨ_tend

/-- Multi-exponent vanishing estimate for `u ∈ W^{r,q}_{loc}(X, μ; Y)`: for every `α ≥ 0`, at
`μH[α]`-almost every `x ∈ X`,
`limsup_{σ → 0⁺} σ^{-(s + r * q + α)} ∫_{B_σ(x)} ∫_{B_σ(x)} ρ(u z, u y)^q dμ(z) dμ(y) = 0`. -/
theorem ae_hausdorffMeasure_limsup_double_lintegral_eq_zero
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y]
    {s r q α : ℝ} (hα : 0 ≤ α) {μ : Measure X} {u : X → Y}
    (hu : MemFractionalSobolevLoc μ s r q u) :
    ∀ᵐ x ∂(μH[α] : Measure X),
      limsup (fun σ : ℝ ↦
        (∫⁻ y in closedBall x σ, ∫⁻ z in closedBall x σ,
          (edist (u z) (u y)) ^ q ∂μ ∂μ) /
          ENNReal.ofReal σ ^ (s + r * q + α)) (𝓝[>] 0) = 0 := by
  obtain ⟨hs, _, _, hq, hreg, _, _, _⟩ := memFractionalSobolevLoc_iff.mp hu
  have : IsAhlforsRegular s μ := hreg
  by_cases hdiam : 0 < ediam (univ : Set X)
  · have : TopologicalSpace.SeparableSpace X := IsAhlforsRegular.separableSpace μ hs.le
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
    let E : Set X := {x : X |
      limsup (fun σ : ℝ ↦
        (∫⁻ y in closedBall x σ, ∫⁻ z in closedBall x σ,
          (edist (u z) (u y)) ^ q ∂μ ∂μ) /
          ENNReal.ofReal σ ^ (s + r * q + α)) (𝓝[>] 0) ≠ 0}
    rw [ae_iff]
    change (μH[α] : Measure X) E = 0
    have hE_cov : E = ⋃ d ∈ D, E ∩ ball d 1 := by
      ext x
      simp only [mem_iUnion, mem_inter_iff]
      refine ⟨fun hx ↦ ?_, fun ⟨d, _, hx, _⟩ ↦ hx⟩
      obtain ⟨d, hdB, hdD⟩ := hD_dense.inter_open_nonempty (ball x 1) isOpen_ball
        ⟨x, mem_ball_self zero_lt_one⟩
      exact ⟨d, hdD, hx, mem_ball_comm.mp hdB⟩
    rw [hE_cov]
    refine (measure_biUnion_null_iff hD_count).mpr fun d _ ↦ ?_
    have hball_ae := ae_ball_hausdorffMeasure_limsup_double_lintegral_eq_zero
      hα hu hdiam d zero_lt_one
    have hrestr : ((μH[α] : Measure X).restrict (ball d 1)) E = 0 := ae_iff.mp hball_ae
    rwa [Measure.restrict_apply' isOpen_ball.measurableSet] at hrestr
  · have hdiam_zero : ediam (univ : Set X) = 0 :=
      nonpos_iff_eq_zero.mp (not_lt.mp hdiam)
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hzero_fn : (fun σ : ℝ ↦
        (∫⁻ y in closedBall x σ, ∫⁻ z in closedBall x σ,
          (edist (u z) (u y)) ^ q ∂μ ∂μ) /
          ENNReal.ofReal σ ^ (s + r * q + α)) = 0 := by
      ext σ
      have heq_zero : ∀ y z : X, (edist (u z) (u y)) ^ q = 0 := by
        intro y z
        have hzy : z = y := edist_eq_zero.mp (nonpos_iff_eq_zero.mp
          ((edist_le_ediam_of_mem (mem_univ z) (mem_univ y)).trans hdiam_zero.le))
        simp [hzy, ENNReal.zero_rpow_of_pos hq]
      simp [heq_zero]
    rw [hzero_fn]
    exact tendsto_const_nhds.limsup_eq

/-- For `u ∈ W^{r,q}_{loc}(X, μ; Y)` with `r * q ≤ s`, `μH[s - r * q]`-almost every point of `X`
is an average Lebesgue point of `u` with exponent `q`. -/
theorem ae_hausdorffMeasure_isAvgLebesguePoint
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y]
    {s r q : ℝ} (hrq : r * q ≤ s) {μ : Measure X} {u : X → Y}
    (hu : MemFractionalSobolevLoc μ s r q u) :
    ∀ᵐ x ∂(μH[s - r * q] : Measure X), IsAvgLebesguePoint μ q u x := by
  obtain ⟨hs, _, _, hq, hreg, _, _, _⟩ := memFractionalSobolevLoc_iff.mp hu
  have : IsAhlforsRegular s μ := hreg
  by_cases hdiam : 0 < ediam (univ : Set X)
  · have hpos_balls : HasPosFiniteBalls μ :=
      IsAhlforsRegular.hasPosFiniteBalls (s := s) μ hdiam
    obtain ⟨_, c, _, hc_pos, _, hpaper⟩ :=
      isPaperAhlforsRegular_iff.mp (isPaperAhlforsRegular_of_isAhlforsRegular hs μ)
    have hα : 0 ≤ s - r * q := sub_nonneg.mpr hrq
    have hae := ae_hausdorffMeasure_limsup_double_lintegral_eq_zero hα hu
    have hexp : s + r * q + (s - r * q) = 2 * s := by ring
    have h_ev_diam : ∀ᶠ σ : ℝ in 𝓝[>] 0, ENNReal.ofReal σ < ediam (univ : Set X) := by
      by_cases htop : ediam (univ : Set X) = ⊤
      · exact Filter.Eventually.of_forall fun _ ↦ htop ▸ ENNReal.ofReal_lt_top
      · have hD_pos : 0 < (ediam (univ : Set X)).toReal := ENNReal.toReal_pos hdiam.ne' htop
        filter_upwards [Ioo_mem_nhdsGT hD_pos] with σ hσ
        calc ENNReal.ofReal σ
            < ENNReal.ofReal (ediam (univ : Set X)).toReal :=
              (ENNReal.ofReal_lt_ofReal_iff hD_pos).mpr hσ.2
          _ = ediam (univ : Set X) := ENNReal.ofReal_toReal htop
    filter_upwards [hae] with x hx
    rw [hexp, ennreal_limsup_nhdsGT_eq_zero_iff] at hx
    rw [isAvgLebesguePoint_iff]
    have hc2_pos : 0 < ENNReal.ofReal (c ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc_pos)
    have hc2_inv_ne_top : (ENNReal.ofReal (c ^ 2))⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr hc2_pos.ne'
    have hdom_tend : Tendsto (fun σ : ℝ ↦ (ENNReal.ofReal (c ^ 2))⁻¹ *
        ((∫⁻ y in closedBall x σ, ∫⁻ z in closedBall x σ,
          (edist (u z) (u y)) ^ q ∂μ ∂μ) /
          ENNReal.ofReal σ ^ (2 * s))) (𝓝[>] 0) (𝓝 0) := by
      have hm := ENNReal.Tendsto.const_mul hx (Or.inr hc2_inv_ne_top)
      rwa [mul_zero] at hm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ ↦ 0) tendsto_const_nhds hdom_tend
      (Filter.Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [self_mem_nhdsWithin, h_ev_diam] with σ hσ_mem hσ_diam
    have hσ : 0 < σ := mem_Ioi.mp hσ_mem
    have hμ_ne_zero : μ (closedBall x σ) ≠ 0 := hpos_balls.measure_closedBall_ne_zero x hσ
    have hμ_inv_ne_top : (μ (closedBall x σ))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hμ_ne_zero
    have hμ_lb : ENNReal.ofReal (c * σ ^ s) ≤ μ (closedBall x σ) :=
      (hpaper x hσ hσ_diam).1
    have hμ_sq_lb : ENNReal.ofReal (c ^ 2) * ENNReal.ofReal σ ^ (2 * s) ≤
        μ (closedBall x σ) ^ 2 := by
      have hsq_eq : ENNReal.ofReal (c * σ ^ s) ^ 2 =
          ENNReal.ofReal (c ^ 2) * ENNReal.ofReal σ ^ (2 * s) := by
        rw [ENNReal.ofReal_mul hc_pos.le, mul_pow, ← ENNReal.ofReal_pow hc_pos.le 2,
          ← ENNReal.ofReal_pow (Real.rpow_nonneg hσ.le s) 2, ← Real.rpow_natCast (σ ^ s) 2,
          ← Real.rpow_mul hσ.le, Nat.cast_ofNat, mul_comm s 2, ENNReal.ofReal_rpow_of_pos hσ]
      rw [← hsq_eq]
      exact pow_le_pow_left' hμ_lb 2
    have hdouble_eq :
        (⨍⁻ z in closedBall x σ, ⨍⁻ y in closedBall x σ,
            (edist (u z) (u y)) ^ q ∂μ ∂μ) =
          (∫⁻ y in closedBall x σ, ∫⁻ z in closedBall x σ,
            (edist (u z) (u y)) ^ q ∂μ ∂μ) /
          (μ (closedBall x σ) ^ 2) := by
      simp only [setLAverage_eq, div_eq_mul_inv]
      rw [lintegral_mul_const' _ _ hμ_inv_ne_top, mul_assoc, ← pow_two,
        ENNReal.inv_pow]
      congr 1
      refine setLIntegral_congr_fun isClosed_closedBall.measurableSet fun z _ ↦ ?_
      refine setLIntegral_congr_fun isClosed_closedBall.measurableSet fun y _ ↦ ?_
      rw [edist_comm]
    rw [hdouble_eq]
    calc (∫⁻ y in closedBall x σ, ∫⁻ z in closedBall x σ,
            (edist (u z) (u y)) ^ q ∂μ ∂μ) / (μ (closedBall x σ) ^ 2)
        ≤ (∫⁻ y in closedBall x σ, ∫⁻ z in closedBall x σ,
            (edist (u z) (u y)) ^ q ∂μ ∂μ) /
            (ENNReal.ofReal (c ^ 2) * ENNReal.ofReal σ ^ (2 * s)) :=
          ENNReal.div_le_div_left hμ_sq_lb _
      _ = (ENNReal.ofReal (c ^ 2))⁻¹ *
            ((∫⁻ y in closedBall x σ, ∫⁻ z in closedBall x σ,
              (edist (u z) (u y)) ^ q ∂μ ∂μ) /
              ENNReal.ofReal σ ^ (2 * s)) := by
          rw [div_eq_mul_inv, div_eq_mul_inv,
            ENNReal.mul_inv (Or.inl hc2_pos.ne') (Or.inl ENNReal.ofReal_ne_top),
            ← mul_assoc, mul_comm _ (ENNReal.ofReal (c ^ 2))⁻¹, mul_assoc]
  · have hdiam_zero : ediam (univ : Set X) = 0 :=
      nonpos_iff_eq_zero.mp (not_lt.mp hdiam)
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [isAvgLebesguePoint_iff]
    have hzero_fn : (fun ε : ℝ ↦
        ⨍⁻ z in closedBall x ε, ⨍⁻ v in closedBall x ε,
          (edist (u z) (u v)) ^ q ∂μ ∂μ) = 0 := by
      ext ε
      have heq_zero : ∀ z v : X, (edist (u z) (u v)) ^ q = 0 := by
        intro z v
        have hzv : z = v := edist_eq_zero.mp (nonpos_iff_eq_zero.mp
          ((edist_le_ediam_of_mem (mem_univ z) (mem_univ v)).trans hdiam_zero.le))
        simp [hzv, ENNReal.zero_rpow_of_pos hq]
      simp [heq_zero]
    rw [hzero_fn]
    exact tendsto_const_nhds

/-- For `u ∈ W^{r,q}_{loc}(X, μ; Y)` with `r * q ≤ s`, the exceptional set
`nonAvgLebesgueSet μ q u` has zero `(s - r * q)`-dimensional Hausdorff measure. -/
theorem hausdorffMeasure_nonAvgLebesgueSet_eq_zero
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y]
    {s r q : ℝ} (hrq : r * q ≤ s) {μ : Measure X} {u : X → Y}
    (hu : MemFractionalSobolevLoc μ s r q u) :
    (μH[s - r * q] : Measure X) (nonAvgLebesgueSet μ q u) = 0 := by
  have hae := ae_hausdorffMeasure_isAvgLebesguePoint hrq hu
  have hcompl : {x : X | ¬ IsAvgLebesguePoint μ q u x} = nonAvgLebesgueSet μ q u := by
    ext x
    change ¬ IsAvgLebesguePoint μ q u x ↔ x ∈ nonAvgLebesgueSet μ q u
    rw [← notMem_nonAvgLebesgueSet_iff_isAvgLebesguePoint, not_not]
  exact hcompl ▸ ae_iff.mp hae

/-- Explicit-hypothesis form of `(μH[s - r * q]) (nonAvgLebesgueSet μ q u) = 0` under
`[IsAhlforsRegular s μ]` (`0 < s`, `0 < r < 1`, `0 < q`, `r * q ≤ s`). -/
theorem hausdorffMeasure_nonAvgLebesgueSet_eq_zero_of_isAhlforsRegular
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y]
    {s r q : ℝ} (hs : 0 < s) (hr₀ : 0 < r) (hr₁ : r < 1) (hq : 0 < q) (hrq : r * q ≤ s)
    {μ : Measure X} [hreg : IsAhlforsRegular s μ] {u : X → Y}
    (hu_meas : AEMeasurable u μ) (hu_loc : MemLocalLqProd μ q u)
    (hu_sob : ∀ (x : X) {R : ℝ}, 0 < R → sobolevEnergyOn μ s r q (ball x R) u < ⊤) :
    (μH[s - r * q] : Measure X) (nonAvgLebesgueSet μ q u) = 0 :=
  hausdorffMeasure_nonAvgLebesgueSet_eq_zero hrq
    (memFractionalSobolevLoc_iff.mpr ⟨hs, hr₀, hr₁, hq, hreg, hu_meas, hu_loc, hu_sob⟩)

/-- Explicit-hypothesis form of the fractional Sobolev average Lebesgue point theorem under
`[IsAhlforsRegular s μ]` (`0 < s`, `0 < r < 1`, `0 < q`, `r * q ≤ s`). -/
theorem ae_hausdorffMeasure_isAvgLebesguePoint_of_isAhlforsRegular
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y]
    {s r q : ℝ} (hs : 0 < s) (hr₀ : 0 < r) (hr₁ : r < 1) (hq : 0 < q) (hrq : r * q ≤ s)
    {μ : Measure X} [hreg : IsAhlforsRegular s μ] {u : X → Y}
    (hu_meas : AEMeasurable u μ) (hu_loc : MemLocalLqProd μ q u)
    (hu_sob : ∀ (x : X) {R : ℝ}, 0 < R → sobolevEnergyOn μ s r q (ball x R) u < ⊤) :
    ∀ᵐ x ∂(μH[s - r * q] : Measure X), IsAvgLebesguePoint μ q u x :=
  ae_hausdorffMeasure_isAvgLebesguePoint hrq
    (memFractionalSobolevLoc_iff.mpr ⟨hs, hr₀, hr₁, hq, hreg, hu_meas, hu_loc, hu_sob⟩)

/-- Every global fractional Sobolev function `u ∈ W^{r,q}(X, μ; Y)` with `r * q ≤ s` has
`nonAvgLebesgueSet μ q u` of `(s - r * q)`-dimensional Hausdorff measure zero. -/
theorem MemFractionalSobolev.hausdorffMeasure_nonAvgLebesgueSet_eq_zero
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y]
    {s r q : ℝ} (hrq : r * q ≤ s) {μ : Measure X} {u : X → Y}
    (hu : MemFractionalSobolev μ s r q u) :
    (μH[s - r * q] : Measure X) (nonAvgLebesgueSet μ q u) = 0 :=
  Papers.arxiv_2603_12954.hausdorffMeasure_nonAvgLebesgueSet_eq_zero hrq
    hu.memFractionalSobolevLoc

/-- Every global fractional Sobolev function `u ∈ W^{r,q}(X, μ; Y)` with `r * q ≤ s` has
`μH[s - r * q]`-almost every point as an average Lebesgue point. -/
theorem MemFractionalSobolev.ae_hausdorffMeasure_isAvgLebesguePoint
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y]
    {s r q : ℝ} (hrq : r * q ≤ s) {μ : Measure X} {u : X → Y}
    (hu : MemFractionalSobolev μ s r q u) :
    ∀ᵐ x ∂(μH[s - r * q] : Measure X), IsAvgLebesguePoint μ q u x :=
  Papers.arxiv_2603_12954.ae_hausdorffMeasure_isAvgLebesguePoint hrq hu.memFractionalSobolevLoc

end SobolevAverage

end Papers.arxiv_2603_12954

end
