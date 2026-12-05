module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Akame Mfoumou, David Holcman,
   "Accelerated Simulation Algorithms for Extreme First-Passage Problems with General Emission
   Profiles", arXiv:2605.25295, https://arxiv.org/abs/2605.25295v1, DOI:
   https://doi.org/10.1098/rspa.2025.0990. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
public import TauCeti.Probability.Distributions.OrderStatistic.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Levy.Cdf

/-!
# Short-Time Survival Asymptotics, Fastest-Arrival Laws, and Categorical Target Sampling

Single-particle and multi-target short-time exit/survival asymptotics, exact $n$-particle
fastest-arrival laws, the Poisson-exponential limit, and categorical target sampling under
standard Lean axioms for `arXiv:2605.25295` (*Accelerated Simulation
Algorithms for Extreme First-Passage Problems with General Emission Profiles*, Emmanuel Akame
Mfoumou and David Holcman).

## Main declarations

* `cdf_map_fastestArrival_pi`, `measureReal_lt_fastestArrival_iid`,
  `measureReal_lt_fastestArrival_iid_eq_pow`: exact $n$-particle fastest-arrival laws.
* `shortTimeExit1D`, `shortTimeExit2D`, `shortTimeExit3D`, `tendsto_shortTimeExit1D_atTop`,
  `tendsto_shortTimeExit2D_atTop`, `shortTimeExit3D_le_max`, `strictMonoOn_shortTimeExit3D`.
* `brownianScaledPassageTime`, `isEquivalent_brownianScaledPassageTime_shortTimeExit1D`,
  `exists_wiener_shortTimeExit1D_witness`, `isEquivalent_one_sub_multiTargetProdSurvival`,
  `tendsto_multiTargetProdSurvival_pow_exp`, `selectTargetIndex`,
  `indepFun_invArrival_selectTargetIndex`.

## Source correspondence

* Sections 2.1–2.2 (`\label{asympexpressions}`, `\label{eq:exitprob}`, `\label{survival123}`,
  `\label{distrbutiontaun}`), Section 5.1, Appendix A: fastest-arrival and short-time asymptotics.
* Section 2.3, Algorithm 1: `cumulativeSplittingProb`, `selectTargetIndex`,
  `measureReal_selectTargetIndex_eq`, `indepFun_invArrival_selectTargetIndex`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2605_25295

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Exact $n$-Particle Fastest-Arrival Survival Law -/

/-- CDF of the minimum order statistic of `n` i.i.d. draws from `μ`: `1 - (1 - cdf μ t) ^ n`. -/
theorem cdf_map_fastestArrival_pi {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (t : ℝ) : cdf ((Measure.pi fun _ : Fin n ↦ μ).map (orderStatistic ⟨0, hn⟩)) t =
      1 - (1 - cdf μ t) ^ n := by
  rw [cdf_map_orderStatistic_pi]; have h1 := add_pow (cdf μ t) (1 - cdf μ t) n
  rw [add_sub_cancel, one_pow] at h1
  have hbinom : ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * cdf μ t ^ j * (1 - cdf μ t) ^ (n - j) = 1 := by
    simpa only [mul_comm _ (n.choose _ : ℝ), mul_assoc] using h1.symm
  rw [show Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp)] at hbinom
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero] at hbinom
  linarith

section RandomVariables
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
/-- Fastest-arrival survival probability among `n` i.i.d. draws `X` with law `μ`. -/
theorem measureReal_lt_fastestArrival_iid [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) (t : ℝ) :
    P.real {ω | t < orderStatistic ⟨0, hn⟩ (fun i ↦ X i ω)} = (1 - cdf μ t) ^ n := by
  have hpi := hindep.hasLaw_pi hlaw; have hmeas := measurable_orderStatistic (α := ℝ) ⟨0, hn⟩
  have hle : (Measure.pi fun _ : Fin n ↦ μ).real (orderStatistic ⟨0, hn⟩ ⁻¹' Set.Iic t) =
      1 - (1 - cdf μ t) ^ n := by
    rw [← cdf_map_fastestArrival_pi hn t, Measure.cdf_map _ _ hmeas.aemeasurable]
  rw [hpi.measureReal_eq (p := fun x ↦ t < orderStatistic ⟨0, hn⟩ x) (hmeas measurableSet_Ioi),
    show {x : Fin n → ℝ | t < orderStatistic ⟨0, hn⟩ x} = (orderStatistic ⟨0, hn⟩ ⁻¹' Set.Iic t)ᶜ by
      ext x; simp only [mem_ofPred_eq, mem_compl_iff, Set.mem_preimage, Set.mem_Iic, not_le],
    probReal_compl_eq_one_sub (hmeas measurableSet_Iic), hle]; ring
/-- Fastest-arrival survival probability equals the `n`-th power of single-particle survival. -/
theorem measureReal_lt_fastestArrival_iid_eq_pow [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) (t : ℝ) :
    P.real {ω | t < orderStatistic ⟨0, hn⟩ (fun i ↦ X i ω)} =
      (P.real {ω | t < X ⟨0, hn⟩ ω}) ^ n := by
  have _ : IsProbabilityMeasure μ := ⟨by rw [← (hlaw ⟨0, hn⟩).map_eq,
    Measure.map_apply_of_aemeasurable (hlaw ⟨0, hn⟩).aemeasurable MeasurableSet.univ]; simp⟩
  rw [measureReal_lt_fastestArrival_iid hn hindep hlaw t]; congr 1
  rw [(hlaw ⟨0, hn⟩).measureReal_eq (p := fun x ↦ t < x) measurableSet_Ioi, cdf_eq_real,
    show {x : ℝ | t < x} = (Set.Iic t)ᶜ by ext x; simp, probReal_compl_eq_one_sub measurableSet_Iic]
end RandomVariables

/-! ### 2. Single-Target Short-Time Exit and Survival Functions in Dimensions 1, 2, and 3 -/

/-- Single-target 1D short-time exit `√(4 D t) / (δ √π) * exp (-δ² / (4 D t))` (`0 < t`). -/
def shortTimeExit1D (D δ t : ℝ) : ℝ := if 0 < t then
  Real.sqrt (4 * D * t) / (δ * Real.sqrt Real.pi) * Real.exp (-δ ^ 2 / (4 * D * t)) else 0
/-- Single-target 2D short-time exit `√2 π D t / (2 log(1/ε) δ²) * exp(-δ² / (4 D t))` (`0 < t`). -/
def shortTimeExit2D (D ε δ t : ℝ) : ℝ := if 0 < t then
  Real.sqrt 2 * Real.pi * D * t / (2 * Real.log (1 / ε) * δ ^ 2) *
    Real.exp (-δ ^ 2 / (4 * D * t)) else 0
/-- Single-target 3D short-time exit `a² / (δ √(π D t)) * exp (-δ² / (4 D t))` (`0 < t`). -/
def shortTimeExit3D (D a δ t : ℝ) : ℝ :=
  if 0 < t then a ^ 2 / (δ * Real.sqrt (Real.pi * D * t)) * Real.exp (-δ ^ 2 / (4 * D * t)) else 0
/-- Single-target 1D short-time survival approximation `1 - shortTimeExit1D D δ t`. -/
def shortTimeSurvival1D (D δ t : ℝ) : ℝ := 1 - shortTimeExit1D D δ t
/-- Single-target 2D short-time survival approximation `1 - shortTimeExit2D D ε δ t`. -/
def shortTimeSurvival2D (D ε δ t : ℝ) : ℝ := 1 - shortTimeExit2D D ε δ t
/-- Single-target 3D short-time survival approximation `1 - shortTimeExit3D D a δ t`. -/
def shortTimeSurvival3D (D a δ t : ℝ) : ℝ := 1 - shortTimeExit3D D a δ t
theorem shortTimeExit1D_def (D δ t : ℝ) : shortTimeExit1D D δ t = if 0 < t then
    Real.sqrt (4 * D * t) / (δ * Real.sqrt Real.pi) * Real.exp (-δ ^ 2 / (4 * D * t)) else 0 := rfl
theorem shortTimeExit2D_def (D ε δ t : ℝ) : shortTimeExit2D D ε δ t = if 0 < t then
    Real.sqrt 2 * Real.pi * D * t / (2 * Real.log (1 / ε) * δ ^ 2) *
      Real.exp (-δ ^ 2 / (4 * D * t)) else 0 := rfl
theorem shortTimeExit3D_def (D a δ t : ℝ) : shortTimeExit3D D a δ t = if 0 < t then
    a ^ 2 / (δ * Real.sqrt (Real.pi * D * t)) * Real.exp (-δ ^ 2 / (4 * D * t)) else 0 := rfl
theorem shortTimeSurvival1D_def (D δ t : ℝ) :
    shortTimeSurvival1D D δ t = 1 - shortTimeExit1D D δ t := rfl
theorem shortTimeSurvival2D_def (D ε δ t : ℝ) :
    shortTimeSurvival2D D ε δ t = 1 - shortTimeExit2D D ε δ t := rfl
theorem shortTimeSurvival3D_def (D a δ t : ℝ) :
    shortTimeSurvival3D D a δ t = 1 - shortTimeExit3D D a δ t := rfl
@[grind =] theorem shortTimeExit1D_of_nonpos {D δ t : ℝ} (ht : t ≤ 0) :
    shortTimeExit1D D δ t = 0 := ite_eq_right (not_lt.mpr ht)
@[grind =] theorem shortTimeExit2D_of_nonpos {D ε δ t : ℝ} (ht : t ≤ 0) :
    shortTimeExit2D D ε δ t = 0 := ite_eq_right (not_lt.mpr ht)
@[grind =] theorem shortTimeExit3D_of_nonpos {D a δ t : ℝ} (ht : t ≤ 0) :
    shortTimeExit3D D a δ t = 0 := ite_eq_right (not_lt.mpr ht)
@[simp, grind =] theorem shortTimeExit1D_zero (D δ : ℝ) : shortTimeExit1D D δ 0 = 0 :=
  shortTimeExit1D_of_nonpos le_rfl
@[simp, grind =] theorem shortTimeExit2D_zero (D ε δ : ℝ) : shortTimeExit2D D ε δ 0 = 0 :=
  shortTimeExit2D_of_nonpos le_rfl
@[simp, grind =] theorem shortTimeExit3D_zero (D a δ : ℝ) : shortTimeExit3D D a δ 0 = 0 :=
  shortTimeExit3D_of_nonpos le_rfl
theorem shortTimeExit1D_of_pos {D δ t : ℝ} (ht : 0 < t) : shortTimeExit1D D δ t =
    Real.sqrt (4 * D * t) / (δ * Real.sqrt Real.pi) * Real.exp (-δ ^ 2 / (4 * D * t)) :=
  ite_eq_left ht
theorem shortTimeExit2D_of_pos {D ε δ t : ℝ} (ht : 0 < t) : shortTimeExit2D D ε δ t =
    Real.sqrt 2 * Real.pi * D * t / (2 * Real.log (1 / ε) * δ ^ 2) *
      Real.exp (-δ ^ 2 / (4 * D * t)) := ite_eq_left ht
theorem shortTimeExit3D_of_pos {D a δ t : ℝ} (ht : 0 < t) : shortTimeExit3D D a δ t =
    a ^ 2 / (δ * Real.sqrt (Real.pi * D * t)) * Real.exp (-δ ^ 2 / (4 * D * t)) := ite_eq_left ht
@[grind =] theorem shortTimeSurvival1D_of_nonpos {D δ t : ℝ} (ht : t ≤ 0) :
    shortTimeSurvival1D D δ t = 1 := by simp [shortTimeSurvival1D_def, shortTimeExit1D_of_nonpos ht]
@[grind =] theorem shortTimeSurvival2D_of_nonpos {D ε δ t : ℝ} (ht : t ≤ 0) :
    shortTimeSurvival2D D ε δ t = 1 := by
  simp [shortTimeSurvival2D_def, shortTimeExit2D_of_nonpos ht]
@[grind =] theorem shortTimeSurvival3D_of_nonpos {D a δ t : ℝ} (ht : t ≤ 0) :
    shortTimeSurvival3D D a δ t = 1 := by
  simp [shortTimeSurvival3D_def, shortTimeExit3D_of_nonpos ht]
@[simp, grind =] theorem shortTimeSurvival1D_zero (D δ : ℝ) : shortTimeSurvival1D D δ 0 = 1 :=
  shortTimeSurvival1D_of_nonpos le_rfl
@[simp, grind =] theorem shortTimeSurvival2D_zero (D ε δ : ℝ) : shortTimeSurvival2D D ε δ 0 = 1 :=
  shortTimeSurvival2D_of_nonpos le_rfl
@[simp, grind =] theorem shortTimeSurvival3D_zero (D a δ : ℝ) : shortTimeSurvival3D D a δ 0 = 1 :=
  shortTimeSurvival3D_of_nonpos le_rfl
theorem shortTimeSurvival1D_of_pos {D δ t : ℝ} (ht : 0 < t) : shortTimeSurvival1D D δ t =
    1 - Real.sqrt (4 * D * t) / (δ * Real.sqrt Real.pi) * Real.exp (-δ ^ 2 / (4 * D * t)) := by
  rw [shortTimeSurvival1D_def, shortTimeExit1D_of_pos ht]
theorem shortTimeSurvival2D_of_pos {D ε δ t : ℝ} (ht : 0 < t) : shortTimeSurvival2D D ε δ t =
    1 - Real.sqrt 2 * Real.pi * D * t / (2 * Real.log (1 / ε) * δ ^ 2) *
      Real.exp (-δ ^ 2 / (4 * D * t)) := by rw [shortTimeSurvival2D_def, shortTimeExit2D_of_pos ht]
theorem shortTimeSurvival3D_of_pos {D a δ t : ℝ} (ht : 0 < t) : shortTimeSurvival3D D a δ t =
    1 - a ^ 2 / (δ * Real.sqrt (Real.pi * D * t)) * Real.exp (-δ ^ 2 / (4 * D * t)) := by
  rw [shortTimeSurvival3D_def, shortTimeExit3D_of_pos ht]
private lemma log_one_div_pos {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) : 0 < Real.log (1 / ε) :=
  Real.log_pos ((one_lt_div hε.1).mpr hε.2)
theorem shortTimeExit1D_nonneg {D δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 ≤ shortTimeExit1D D δ t := by
  rcases le_or_gt t 0 with ht | ht <;>
    [simp [shortTimeExit1D_of_nonpos ht]; (rw [shortTimeExit1D_of_pos ht]; positivity)]
theorem shortTimeExit2D_nonneg {D ε δ : ℝ} (hD : 0 ≤ D) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    (t : ℝ) : 0 ≤ shortTimeExit2D D ε δ t := by
  rcases le_or_gt t 0 with ht | ht <;> [simp [shortTimeExit2D_of_nonpos ht];
    (rw [shortTimeExit2D_of_pos ht]; have := log_one_div_pos hε; positivity)]
theorem shortTimeExit3D_nonneg {D a δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 ≤ shortTimeExit3D D a δ t := by
  rcases le_or_gt t 0 with ht | ht <;>
    [simp [shortTimeExit3D_of_nonpos ht]; (rw [shortTimeExit3D_of_pos ht]; positivity)]
theorem shortTimeExit1D_pos {D δ t : ℝ} (hD : 0 < D) (hδ : 0 < δ) (ht : 0 < t) :
    0 < shortTimeExit1D D δ t := by rw [shortTimeExit1D_of_pos ht]; positivity
theorem shortTimeExit2D_pos {D ε δ t : ℝ} (hD : 0 < D) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    (ht : 0 < t) : 0 < shortTimeExit2D D ε δ t := by
  rw [shortTimeExit2D_of_pos ht]; have := log_one_div_pos hε; positivity
theorem shortTimeExit3D_pos {D a δ t : ℝ} (hD : 0 < D) (ha : 0 < a) (hδ : 0 < δ) (ht : 0 < t) :
    0 < shortTimeExit3D D a δ t := by rw [shortTimeExit3D_of_pos ht]; positivity
private lemma tendsto_scaled_inv_atTop {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) :
    Tendsto (fun t : ℝ ↦ δ ^ 2 / (4 * D * t)) (𝓝[>] 0) atTop :=
  (tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity : 0 < δ ^ 2 / (4 * D))).congr
    fun _ ↦ by ring
private lemma tendsto_mul_exp_neg_div {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) {g : ℝ → ℝ}
    (hg : Continuous g) (hg0 : g 0 = 0) :
    Tendsto (fun t : ℝ ↦ g t * Real.exp (-δ ^ 2 / (4 * D * t))) (𝓝[>] 0) (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-δ ^ 2 / (4 * D * t))) (𝓝[>] 0) (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_scaled_inv_atTop hD hδ))).congr fun _ ↦ by
        simp only [Function.comp_apply]; congr 1; ring
  have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    simpa [hg0] using (hg.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  simpa using hg_lim.mul hexp
theorem tendsto_shortTimeExit1D_nhdsWithin_zero {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) :
    Tendsto (shortTimeExit1D D δ) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_mul_exp_neg_div hD hδ (g := fun t ↦ Real.sqrt (4 * D * t) / (δ * Real.sqrt Real.pi))
    (by fun_prop) (by simp)).congr'
    (by filter_upwards [self_mem_nhdsWithin] with _ ht using (shortTimeExit1D_of_pos ht).symm)
theorem tendsto_shortTimeExit2D_nhdsWithin_zero {D ε δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) :
    Tendsto (shortTimeExit2D D ε δ) (𝓝[>] 0) (𝓝 0) := (tendsto_mul_exp_neg_div hD hδ
  (g := fun t ↦ Real.sqrt 2 * Real.pi * D * t / (2 * Real.log (1 / ε) * δ ^ 2)) (by fun_prop)
  (by simp)).congr' (by filter_upwards [self_mem_nhdsWithin] with _ ht
    using (shortTimeExit2D_of_pos ht).symm)
theorem tendsto_shortTimeExit3D_nhdsWithin_zero {D a δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) :
    Tendsto (shortTimeExit3D D a δ) (𝓝[>] 0) (𝓝 0) := by
  have hsq_exp : Tendsto (fun y : ℝ ↦ Real.sqrt y * Real.exp (-y)) atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_ge_atTop 1 |>.mono fun _ _ ↦ by positivity)
      (eventually_ge_atTop 1 |>.mono fun y _ ↦ ?_)
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    simpa using mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
      (Real.exp_pos _).le
  let c : ℝ := 2 * a ^ 2 / (δ ^ 2 * Real.sqrt Real.pi)
  refine (by simpa using (hsq_exp.comp (tendsto_scaled_inv_atTop hD hδ)).const_mul c :
    Tendsto (fun t ↦ c * (Real.sqrt (δ ^ 2 / (4 * D * t)) * Real.exp (-(δ ^ 2 / (4 * D * t)))))
      (𝓝[>] 0) (𝓝 0)).congr' ?_; filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [shortTimeExit3D_of_pos ht]; dsimp [c]; rw [Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq hδ.le,
    show (4 : ℝ) * D * t = 2 ^ 2 * (D * t) by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq zero_le_two, mul_assoc Real.pi D t, Real.sqrt_mul Real.pi_pos.le, neg_div]
  field_simp [hδ.ne', (Real.sqrt_pos.mpr (mul_pos hD ht)).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
private lemma tendsto_exp_neg_sq_div_atTop {D : ℝ} (δ : ℝ) (hD : 0 < D) :
    Tendsto (fun t : ℝ ↦ Real.exp (-δ ^ 2 / (4 * D * t))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun t : ℝ ↦ -δ ^ 2 / (4 * D * t)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < 4 * D))).const_mul (-δ ^ 2)
  rw [← Real.exp_zero]; exact (Real.continuous_exp.tendsto 0).comp h0
/-- Large-time divergence `shortTimeExit1D D δ t → ∞` as `t → ∞` for `0 < D` and `0 < δ`. -/
theorem tendsto_shortTimeExit1D_atTop {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) :
    Tendsto (shortTimeExit1D D δ) atTop atTop := by
  have hg : Tendsto (fun t : ℝ ↦ Real.sqrt (4 * D * t) * (δ * Real.sqrt Real.pi)⁻¹) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp
      (tendsto_id.const_mul_atTop (by positivity))).atTop_mul_const (by positivity)
  refine (hg.atTop_mul_pos zero_lt_one (tendsto_exp_neg_sq_div_atTop δ hD)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht; rw [shortTimeExit1D_of_pos ht]; ring
/-- Large-time divergence `shortTimeExit2D D ε δ t → ∞` as `t → ∞` for `0 < D, δ`, `ε ∈ (0, 1)`. -/
theorem tendsto_shortTimeExit2D_atTop {D ε δ : ℝ} (hD : 0 < D) (hε : ε ∈ Set.Ioo 0 1)
    (hδ : 0 < δ) : Tendsto (shortTimeExit2D D ε δ) atTop atTop := by
  have hlog := log_one_div_pos hε; have hg : Tendsto (fun t : ℝ ↦
      (Real.sqrt 2 * Real.pi * D / (2 * Real.log (1 / ε) * δ ^ 2)) * t) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  refine (hg.atTop_mul_pos zero_lt_one (tendsto_exp_neg_sq_div_atTop δ hD)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht; rw [shortTimeExit2D_of_pos ht]; ring
/-- Global upper bound `shortTimeExit3D D a δ t ≤ 2 a² / (δ² √(2 π e))` for `0 < D, δ`, `0 ≤ a`. -/
theorem shortTimeExit3D_le_max {D a δ : ℝ} (hD : 0 < D) (ha : 0 ≤ a) (hδ : 0 < δ) (t : ℝ) :
    shortTimeExit3D D a δ t ≤ 2 * a ^ 2 / (δ ^ 2 * Real.sqrt (2 * Real.pi * Real.exp 1)) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [shortTimeExit3D_of_nonpos ht]
    exact div_nonneg (mul_nonneg zero_le_two (pow_nonneg ha 2)) (by positivity)
  · rw [shortTimeExit3D_of_pos ht, show -δ ^ 2 / (4 * D * t) = -(δ ^ 2 / (4 * D * t)) by ring,
      Real.exp_neg, ← div_eq_mul_inv, div_div, show 2 * a ^ 2 /
        (δ ^ 2 * Real.sqrt (2 * Real.pi * Real.exp 1)) =
        a ^ 2 / (δ ^ 2 * Real.sqrt (2 * Real.pi * Real.exp 1) / 2) by field_simp]
    refine div_le_div_of_nonneg_left (pow_nonneg ha 2) (by positivity) ?_
    let A := δ ^ 2 * Real.sqrt (2 * Real.pi * Real.exp 1) / 2
    let B := δ * Real.sqrt (Real.pi * D * t) * Real.exp (δ ^ 2 / (4 * D * t))
    have hAB : 0 < A ∧ 0 < B := ⟨by positivity, by positivity⟩
    have hu : (δ ^ 2 / (2 * D * t)) * Real.exp 1 ≤ Real.exp (δ ^ 2 / (2 * D * t)) :=
      calc (δ ^ 2 / (2 * D * t)) * Real.exp 1 ≤ Real.exp (δ ^ 2 / (2 * D * t) - 1) * Real.exp 1 :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (δ ^ 2 / (2 * D * t) - 1)])
              (Real.exp_nonneg 1)
        _ = Real.exp (δ ^ 2 / (2 * D * t)) := by rw [← Real.exp_add]; ring_nf
    have hsq : A ^ 2 ≤ B ^ 2 := by
      dsimp [A, B]; rw [div_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * Real.exp 1),
        Real.sq_sqrt (by positivity : 0 ≤ Real.pi * D * t), ← Real.exp_nat_mul]
      calc (δ ^ 2) ^ 2 * (2 * Real.pi * Real.exp 1) / 2 ^ 2
          = δ ^ 2 * (Real.pi * D * t) * ((δ ^ 2 / (2 * D * t)) * Real.exp 1) := by
            field_simp [hD.ne', ht.ne']
        _ ≤ δ ^ 2 * (Real.pi * D * t) * Real.exp (δ ^ 2 / (2 * D * t)) :=
            mul_le_mul_of_nonneg_left hu (by positivity)
        _ = δ ^ 2 * (Real.pi * D * t) * Real.exp (↑(2 : ℕ) * (δ ^ 2 / (4 * D * t))) := by
            rw [Nat.cast_two]; congr 2; ring
    change A ≤ B; nlinarith [hAB.1, hAB.2]
private lemma continuous_of_nonpos_zero {f : ℝ → ℝ} (h0 : ∀ t ≤ 0, f t = 0)
    (hpos : ContinuousOn f (Ioi 0)) (hlim : Tendsto f (𝓝[>] 0) (𝓝 0)) : Continuous f := by
  rw [continuous_iff_continuousAt]; intro t; rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact (continuousAt_const (x := t) (y := (0 : ℝ))).congr
      (by filter_upwards [Iio_mem_nhds ht] with s hs using (h0 s hs.le).symm)
  · rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨η, hη, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
    refine ⟨η, hη, fun s hs ↦ ?_⟩; rw [h0 0 le_rfl]
    rcases le_or_gt s 0 with hs0 | hs0 <;> [simp [h0 s hs0, hε]; exact hball hs0 hs]
  · exact (hpos t ht).continuousAt (Ioi_mem_nhds ht)
private lemma hasDerivAt_neg_sq_div {D t : ℝ} (δ : ℝ) (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ -δ ^ 2 / (4 * D * s)) (δ ^ 2 / (4 * D * t ^ 2)) t := by
  refine ((((hasDerivAt_id' t).inv ht.ne').const_mul (-δ ^ 2 / (4 * D))).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by dsimp; ring)).congr_deriv ?_; field_simp [hD.ne', ht.ne']
theorem hasDerivAt_shortTimeExit1D {D δ t : ℝ} (hD : 0 < D) (ht : 0 < t) : HasDerivAt
    (shortTimeExit1D D δ) (shortTimeExit1D D δ t * (1 / (2 * t) + δ ^ 2 / (4 * D * t ^ 2))) t := by
  have h4Dt : 0 < 4 * D * t := by positivity
  have hlin : HasDerivAt (fun s : ℝ ↦ 4 * D * s) (4 * D) t := by
    simpa using (hasDerivAt_id' t).const_mul (4 * D)
  refine (((hlin.sqrt h4Dt.ne').div_const (δ * Real.sqrt Real.pi)).mul
    (hasDerivAt_neg_sq_div δ hD ht).exp |>.congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds ht] with _ hs using shortTimeExit1D_of_pos hs)).congr_deriv
    (by rw [shortTimeExit1D_of_pos ht, show 4 * D / (2 * Real.sqrt (4 * D * t)) =
          Real.sqrt (4 * D * t) * (1 / (2 * t)) by
            field_simp [(Real.sqrt_pos.mpr h4Dt).ne', ht.ne']; rw [Real.sq_sqrt h4Dt.le]]; ring)
theorem hasDerivAt_shortTimeExit2D {D ε δ t : ℝ} (hD : 0 < D) (ht : 0 < t) : HasDerivAt
    (shortTimeExit2D D ε δ) (shortTimeExit2D D ε δ t * (1 / t + δ ^ 2 / (4 * D * t ^ 2))) t := by
  let c : ℝ := Real.sqrt 2 * Real.pi * D / (2 * Real.log (1 / ε) * δ ^ 2)
  have hlin : HasDerivAt (fun s : ℝ ↦ c * s) c t := by simpa using (hasDerivAt_id' t).const_mul c
  refine ((hlin.mul (hasDerivAt_neg_sq_div δ hD ht).exp).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds ht] with s hs; rw [shortTimeExit2D_of_pos hs]; dsimp [c];
        ring)).congr_deriv ?_
  rw [show shortTimeExit2D D ε δ t = c * t * Real.exp (-δ ^ 2 / (4 * D * t)) by
    rw [shortTimeExit2D_of_pos ht]; dsimp [c]; ring]; field_simp [ht.ne', hD.ne']
theorem hasDerivAt_shortTimeExit3D {D a δ t : ℝ} (hD : 0 < D) (hδ : 0 < δ) (ht : 0 < t) :
    HasDerivAt (shortTimeExit3D D a δ)
      (shortTimeExit3D D a δ t * (-1 / (2 * t) + δ ^ 2 / (4 * D * t ^ 2))) t := by
  have hpiDt : 0 < Real.pi * D * t := by positivity
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * D * s) (Real.pi * D) t := by
    simpa using (hasDerivAt_id' t).const_mul (Real.pi * D)
  have hquot : HasDerivAt (fun s : ℝ ↦ a ^ 2 / (δ * Real.sqrt (Real.pi * D * s)))
      (a ^ 2 / (δ * Real.sqrt (Real.pi * D * t)) * (-1 / (2 * t))) t := by
    refine (((((hlin.sqrt hpiDt.ne').const_mul δ).inv
      (mul_pos hδ (Real.sqrt_pos.mpr hpiDt)).ne').const_mul (a ^ 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp; ring)).congr_deriv ?_
    field_simp [hδ.ne', (Real.sqrt_pos.mpr hpiDt).ne', ht.ne']; rw [Real.sq_sqrt hpiDt.le]; ring
  refine ((hquot.mul (hasDerivAt_neg_sq_div δ hD ht).exp).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds ht] with _ hs using shortTimeExit3D_of_pos hs)).congr_deriv
    (by rw [shortTimeExit3D_of_pos ht]; ring)
@[fun_prop] theorem continuous_shortTimeExit1D {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) :
    Continuous (shortTimeExit1D D δ) := continuous_of_nonpos_zero
  (fun _ ↦ shortTimeExit1D_of_nonpos)
  (fun _ ht ↦ (hasDerivAt_shortTimeExit1D hD ht).continuousAt.continuousWithinAt)
  (tendsto_shortTimeExit1D_nhdsWithin_zero hD hδ)
@[fun_prop] theorem continuous_shortTimeExit2D {D ε δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) :
    Continuous (shortTimeExit2D D ε δ) := continuous_of_nonpos_zero
  (fun _ ↦ shortTimeExit2D_of_nonpos)
  (fun _ ht ↦ (hasDerivAt_shortTimeExit2D hD ht).continuousAt.continuousWithinAt)
  (tendsto_shortTimeExit2D_nhdsWithin_zero hD hδ)
@[fun_prop] theorem continuous_shortTimeExit3D {D a δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) :
    Continuous (shortTimeExit3D D a δ) := continuous_of_nonpos_zero
  (fun _ ↦ shortTimeExit3D_of_nonpos)
  (fun _ ht ↦ (hasDerivAt_shortTimeExit3D hD hδ ht).continuousAt.continuousWithinAt)
  (tendsto_shortTimeExit3D_nhdsWithin_zero hD hδ)
/-- Strict monotonicity of `shortTimeExit1D D δ` on `[0, ∞)` for `0 < D` and `0 < δ`. -/
theorem strictMonoOn_shortTimeExit1D {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) :
    StrictMonoOn (shortTimeExit1D D δ) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_shortTimeExit1D hD hδ).continuousOn
    fun t ht ↦ ?_; rw [interior_Ici, Set.mem_Ioi] at ht
  rw [(hasDerivAt_shortTimeExit1D hD ht).deriv]
  exact mul_pos (shortTimeExit1D_pos hD hδ ht) (by positivity)
/-- Strict monotonicity of `shortTimeExit2D D ε δ` on `[0, ∞)` for `0 < D, δ` and `ε ∈ (0, 1)`. -/
theorem strictMonoOn_shortTimeExit2D {D ε δ : ℝ} (hD : 0 < D) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : 0 < δ) : StrictMonoOn (shortTimeExit2D D ε δ) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_shortTimeExit2D hD hδ).continuousOn
    fun t ht ↦ ?_; rw [interior_Ici, Set.mem_Ioi] at ht
  rw [(hasDerivAt_shortTimeExit2D hD ht).deriv]
  exact mul_pos (shortTimeExit2D_pos hD hε hδ ht) (by positivity)
/-- Strict monotonicity of `shortTimeExit3D D a δ` on `[0, δ² / (2 D)]` for `0 < D, a, δ`. -/
theorem strictMonoOn_shortTimeExit3D {D a δ : ℝ} (hD : 0 < D) (ha : 0 < a) (hδ : 0 < δ) :
    StrictMonoOn (shortTimeExit3D D a δ) (Set.Icc 0 (δ ^ 2 / (2 * D))) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_shortTimeExit3D hD hδ).continuousOn
    fun t ht ↦ ?_; rw [interior_Icc, Set.mem_Ioo] at ht; rcases ht with ⟨ht1, ht2⟩
  rw [(hasDerivAt_shortTimeExit3D hD hδ ht1).deriv]; have hlt : 2 * D * t < δ ^ 2 := by
    simpa [mul_comm] using (lt_div_iff₀ (by positivity : 0 < 2 * D)).mp ht2
  exact mul_pos (shortTimeExit3D_pos hD ha hδ ht1) (by
    rw [show -1 / (2 * t) + δ ^ 2 / (4 * D * t ^ 2) = (δ ^ 2 - 2 * D * t) / (4 * D * t ^ 2) by
      field_simp [hD.ne', ht1.ne']; ring]; exact div_pos (sub_pos.mpr hlt) (by positivity))

/-! ### 3. Genuine 1D Brownian Motion First-Passage Short-Time Asymptotics -/

/-- First-passage time for scaled Brownian diffusion (`D > 0`) to reach distance `δ > 0`. -/
def brownianScaledPassageTime {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (D δ : ℝ) (ω : Ω) : ℝ :=
  (((levelPassageTime W (δ / Real.sqrt (2 * D)) ω).untopD 0 : ℝ≥0) : ℝ)
theorem brownianScaledPassageTime_def {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (D δ : ℝ) (ω : Ω) :
    brownianScaledPassageTime W D δ ω =
      (((levelPassageTime W (δ / Real.sqrt (2 * D)) ω).untopD 0 : ℝ≥0) : ℝ) := rfl
section FilteredBrownian
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}
/-- Lévy first-passage law of `brownianScaledPassageTime W D δ` (`0 < D, δ`). -/
theorem hasLaw_brownianScaledPassageTime (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) :
    HasLaw (brownianScaledPassageTime W D δ) (levyMeasure 0 ((δ / Real.sqrt (2 * D)) ^ 2)) P := by
  let W₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦ W t ω - W 0 ω
  have hW₀ : IsFilteredPreBrownianReal ℱ W₀ P := hW.congr
    (fun t ↦ (hW.adapted t).sub ((hW.adapted 0).mono (ℱ.mono (bot_le : (0 : ℝ≥0) ≤ t)) le_rfl))
    fun t ↦ hW.eval_zero_ae_eq_zero.mono fun ω hω ↦ by simp [W₀, hω]
  let a : ℝ := δ / Real.sqrt (2 * D); have ha : 0 < a := by positivity
  have hW₀_cont : ∀ ω, Continuous (W₀ · ω) := fun ω ↦ (hcont ω).sub continuous_const
  refine (hW₀.hasLaw_levelPassageTime_levyMeasure hW₀_cont (fun _ ↦ sub_self _) ha).congr
    (hW.eval_zero_ae_eq_zero.mono fun ω hω ↦ ?_)
  have htau : levelPassageTime W₀ a ω = levelPassageTime W a ω := eq_of_forall_ge_iff fun T ↦ by
    cases T with
    | top => simp
    | coe u => rw [levelPassageTime_le_iff_le_processRunningMax (hW₀_cont ω) u a,
        levelPassageTime_le_iff_le_processRunningMax (hcont ω) u a, processRunningMax_def,
        processRunningMax_def, show (fun t ↦ W₀ t ω) = (fun t ↦ W t ω) from
          funext fun t ↦ by simp [W₀, hω]]
  simp only [brownianScaledPassageTime_def, a, htau]
/-- Exact 1D Brownian first-passage exit probability `erfc (δ / √(4 D t))` (`0 < D, δ, t`). -/
theorem measureReal_brownianScaledPassageTime_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) {D δ t : ℝ} (hD : 0 < D) (hδ : 0 < δ) (ht : 0 < t) :
    P.real {ω | brownianScaledPassageTime W D δ ω ≤ t} =
      TauCeti.Real.erfc (δ / Real.sqrt (4 * D * t)) := by
  have hlaw := hasLaw_brownianScaledPassageTime hW hcont hD hδ
  have hc : 0 < (δ / Real.sqrt (2 * D)) ^ 2 := by positivity
  let _ := isProbabilityMeasure_levyMeasure hc 0
  rw [hlaw.measureReal_eq (p := fun x ↦ x ≤ t) measurableSet_Iic, show {x : ℝ | x ≤ t} = Set.Iic t
    from rfl, ← cdf_eq_real, cdf_levyMeasure_eq hc 0 t, ite_eq_right (not_le.mpr ht)]; congr 1
  rw [sub_zero, div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * D), div_div,
    show 2 * D * (2 * t) = 4 * D * t by ring, Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq hδ.le]
/-- Exact 1D Brownian survival probability `1 - erfc (δ / √(4 D t))` up to `t > 0` (`0 < D, δ`). -/
theorem measureReal_lt_brownianScaledPassageTime (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) {D δ t : ℝ} (hD : 0 < D) (hδ : 0 < δ) (ht : 0 < t) :
    P.real {ω | t < brownianScaledPassageTime W D δ ω} =
      1 - TauCeti.Real.erfc (δ / Real.sqrt (4 * D * t)) := by
  have hlaw := hasLaw_brownianScaledPassageTime hW hcont hD hδ
  have hc : 0 < (δ / Real.sqrt (2 * D)) ^ 2 := by positivity
  let _ := isProbabilityMeasure_levyMeasure hc 0
  rw [← measureReal_brownianScaledPassageTime_le hW hcont hD hδ ht,
    hlaw.measureReal_eq (p := fun x ↦ t < x) measurableSet_Ioi,
    hlaw.measureReal_eq (p := fun x ↦ x ≤ t) measurableSet_Iic, show {x : ℝ | t < x} = (Set.Iic t)ᶜ
      by ext x; simp, probReal_compl_eq_one_sub measurableSet_Iic]; rfl
/-- Short-time asymptotic equivalence between 1D Brownian exit probability and `shortTimeExit1D`. -/
theorem isEquivalent_brownianScaledPassageTime_shortTimeExit1D
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) :
    (fun t ↦ P.real {ω | brownianScaledPassageTime W D δ ω ≤ t}) ~[𝓝[>] 0] shortTimeExit1D D δ := by
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]; intro ε hε
  have hcont_lin : Continuous (fun t : ℝ ↦ 2 * D * t / δ ^ 2) := by fun_prop
  have hlin : Tendsto (fun t : ℝ ↦ 2 * D * t / δ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hcont_lin.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  filter_upwards [self_mem_nhdsWithin, hlin.eventually (Iio_mem_nhds hε)] with t (ht : 0 < t) ht_lt
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (shortTimeExit1D_pos hD hδ ht),
    measureReal_brownianScaledPassageTime_le hW hcont hD hδ ht]
  let z : ℝ := δ / Real.sqrt (4 * D * t); have h4Dt : 0 < 4 * D * t := by positivity
  have hsum1 : TauCeti.Real.erfcAsympSum 1 z = shortTimeExit1D D δ t := by
    rw [TauCeti.Real.erfcAsympSum_def, Finset.sum_range_one, pow_zero, mul_zero, pow_zero,
      TauCeti.Real.erfcAsympCoeff_zero, one_mul, div_one, mul_one, shortTimeExit1D_of_pos ht]
    dsimp [z]; rw [div_pow, Real.sq_sqrt h4Dt.le, neg_div]
    field_simp [hδ.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr h4Dt).ne']
  have hrem := TauCeti.Real.abs_erfc_sub_erfcAsympSum_lt 1 (div_pos hδ (Real.sqrt_pos.mpr h4Dt))
  have hc1 : TauCeti.Real.erfcAsympCoeff 1 = 1 / 2 := by
    rw [TauCeti.Real.erfcAsympCoeff_succ 0, TauCeti.Real.erfcAsympCoeff_zero]; norm_num
  rw [hsum1, hc1, show Real.exp (-z ^ 2) / (Real.sqrt Real.pi * z) = shortTimeExit1D D δ t by
    simpa [TauCeti.Real.erfcAsympSum_def] using hsum1, show (1 / 2 : ℝ) / z ^ (2 * 1) =
      2 * D * t / δ ^ 2 by dsimp [z]; rw [div_pow, Real.sq_sqrt h4Dt.le]
                           field_simp [hδ.ne', hD.ne', ht.ne']; ring] at hrem
  refine hrem.le.trans ?_; rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ht_lt.le (shortTimeExit1D_pos hD hδ ht).le
end FilteredBrownian
/-- Non-vacuity witness on infinite-dimensional Wiener space `ℕ → C(unitInterval, ℝ)`. -/
theorem exists_wiener_shortTimeExit1D_witness : Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
    (∀ {D δ t : ℝ}, 0 < D → 0 < δ → 0 < t →
      stdWienerInfinitePi.real {ω | brownianScaledPassageTime gluedWienerProcess D δ ω ≤ t} =
        TauCeti.Real.erfc (δ / Real.sqrt (4 * D * t))) ∧
    (∀ {D δ t : ℝ}, 0 < D → 0 < δ → 0 < t →
      stdWienerInfinitePi.real {ω | t < brownianScaledPassageTime gluedWienerProcess D δ ω} =
        1 - TauCeti.Real.erfc (δ / Real.sqrt (4 * D * t))) ∧
    (∀ {D δ : ℝ}, 0 < D → 0 < δ → (fun t ↦ stdWienerInfinitePi.real
      {ω | brownianScaledPassageTime gluedWienerProcess D δ ω ≤ t}) ~[𝓝[>] 0]
        shortTimeExit1D D δ) :=
  let hf := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  ⟨inferInstance, fun hD hδ ht ↦ measureReal_brownianScaledPassageTime_le hf
    continuous_gluedWienerProcess hD hδ ht, fun hD hδ ht ↦ measureReal_lt_brownianScaledPassageTime
    hf continuous_gluedWienerProcess hD hδ ht, fun hD hδ ↦
    isEquivalent_brownianScaledPassageTime_shortTimeExit1D hf continuous_gluedWienerProcess hD hδ⟩

/-! ### 4. Multi-Target Short-Time Survival and Fastest-Arrival Exponential Limit -/

/-- Product survival function `∏ i, (1 - f i t)` across `M` absorbing targets. -/
def multiTargetProdSurvival {M : ℕ} (f : Fin M → ℝ → ℝ) (t : ℝ) : ℝ := ∏ i : Fin M, (1 - f i t)
/-- First-order additive exit approximation `∑ i, f i t` across `M` absorbing targets. -/
def multiTargetSumExit {M : ℕ} (f : Fin M → ℝ → ℝ) (t : ℝ) : ℝ := ∑ i : Fin M, f i t
theorem multiTargetProdSurvival_def {M : ℕ} (f : Fin M → ℝ → ℝ) (t : ℝ) :
    multiTargetProdSurvival f t = ∏ i : Fin M, (1 - f i t) := rfl
theorem multiTargetSumExit_def {M : ℕ} (f : Fin M → ℝ → ℝ) (t : ℝ) :
    multiTargetSumExit f t = ∑ i : Fin M, f i t := rfl
@[simp, grind =] theorem multiTargetProdSurvival_zero_targets (f : Fin 0 → ℝ → ℝ) (t : ℝ) :
    multiTargetProdSurvival f t = 1 := by simp [multiTargetProdSurvival_def]
@[simp, grind =] theorem multiTargetSumExit_zero_targets (f : Fin 0 → ℝ → ℝ) (t : ℝ) :
    multiTargetSumExit f t = 0 := by simp [multiTargetSumExit_def]
@[simp] theorem multiTargetProdSurvival_of_forall_eq_zero {M : ℕ} {f : Fin M → ℝ → ℝ} {t : ℝ}
    (hf : ∀ i, f i t = 0) : multiTargetProdSurvival f t = 1 := by
  simp [multiTargetProdSurvival_def, hf]
@[simp] theorem multiTargetSumExit_of_forall_eq_zero {M : ℕ} {f : Fin M → ℝ → ℝ} {t : ℝ}
    (hf : ∀ i, f i t = 0) : multiTargetSumExit f t = 0 := by simp [multiTargetSumExit_def, hf]
private lemma weierstrass_prod_bounds {M : ℕ} (x : Fin M → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    1 - (∑ i : Fin M, x i) ≤ (∏ i : Fin M, (1 - x i)) ∧ (∏ i : Fin M, (1 - x i)) ≤
      1 - (∑ i : Fin M, x i) + ∑ i : Fin M, ∑ j : Fin M with i < j, x i * x j := by
  induction M with
  | zero => simp
  | succ m ih =>
    obtain ⟨hlow, hhigh⟩ := ih (fun i ↦ x i.castSucc) (fun i ↦ hx i.castSucc)
    have hy := hx (Fin.last m); have h1y : 0 ≤ 1 - x (Fin.last m) := sub_nonneg.mpr hy.2
    have hsum0 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ (hx (Fin.castSucc i)).1
    have hquad0 : 0 ≤ ∑ i : Fin m, ∑ j : Fin m with i < j, x i.castSucc * x j.castSucc :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hx i.castSucc).1 (hx j.castSucc).1
    have hquad_step : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1) with i < j, x i * x j) =
        (∑ i : Fin m, ∑ j : Fin m with i < j, x i.castSucc * x j.castSucc) +
          (∑ i : Fin m, x i.castSucc) * x (Fin.last m) := by
      simp_rw [Finset.sum_filter, Fin.sum_univ_castSucc]
      simp [Fin.castSucc_lt_last, Fin.castSucc_lt_castSucc_iff, Finset.sum_add_distrib,
        Finset.sum_mul, show ∀ j : Fin m, ¬ Fin.last m < j.castSucc from
          fun _ ↦ (Fin.le_last _).not_gt]
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, hquad_step]
    exact ⟨by linarith [mul_le_mul_of_nonneg_right hlow h1y, mul_nonneg hsum0 hy.1],
      by linarith [mul_le_mul_of_nonneg_right hhigh h1y, mul_nonneg hquad0 hy.1]⟩
/-- Finite-time Weierstrass lower bound (`∀ i, f i t ∈ [0, 1]`). -/
theorem one_sub_multiTargetSumExit_le_multiTargetProdSurvival {M : ℕ} {f : Fin M → ℝ → ℝ} {t : ℝ}
    (hf : ∀ i, f i t ∈ Set.Icc (0 : ℝ) 1) :
    1 - multiTargetSumExit f t ≤ multiTargetProdSurvival f t :=
  (weierstrass_prod_bounds (fun i ↦ f i t) hf).1
/-- Finite-time Weierstrass quadratic inclusion-exclusion upper bound (`∀ i, f i t ∈ [0, 1]`). -/
theorem multiTargetProdSurvival_le_quadratic {M : ℕ} {f : Fin M → ℝ → ℝ} {t : ℝ}
    (hf : ∀ i, f i t ∈ Set.Icc (0 : ℝ) 1) : multiTargetProdSurvival f t ≤
      1 - multiTargetSumExit f t + ∑ i : Fin M, ∑ j : Fin M with i < j, f i t * f j t :=
  (weierstrass_prod_bounds (fun i ↦ f i t) hf).2
private lemma pairwise_sum_le_sq_sum {M : ℕ} (x : Fin M → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ i : Fin M, ∑ j : Fin M with i < j, x i * x j) ≤ (∑ i : Fin M, x i) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_filter]; refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs <;> [exact le_rfl; exact mul_nonneg (hx i) (hx j)]
private lemma tendsto_fin_sum_zero {α : Type*} {l : Filter α} {M : ℕ} {g : Fin M → α → ℝ}
    (hg : ∀ i, Tendsto (g i) l (𝓝 0)) : Tendsto (fun x ↦ ∑ i : Fin M, g i x) l (𝓝 0) := by
  induction M with
  | zero => simp [tendsto_const_nhds]
  | succ _ ih =>
    simpa [Fin.sum_univ_castSucc] using (ih fun i ↦ hg i.castSucc).add (hg (Fin.last _))
/-- Short-time multi-target asymptotic equivalence `1 - ∏ (1 - f_i) ~[𝓝[>] 0] ∑ f_i`. -/
theorem isEquivalent_one_sub_multiTargetProdSurvival {M : ℕ} {f : Fin M → ℝ → ℝ}
    (hpos : ∀ᶠ t in 𝓝[>] 0, (∀ i, 0 ≤ f i t) ∧ 0 < multiTargetSumExit f t)
    (htend : ∀ i, Tendsto (f i) (𝓝[>] 0) (𝓝 0)) :
    (fun t ↦ 1 - multiTargetProdSurvival f t) ~[𝓝[>] 0] multiTargetSumExit f := by
  rw [Asymptotics.isEquivalent_iff_exists_eq_mul]
  let φ : ℝ → ℝ := fun t ↦ (1 - multiTargetProdSurvival f t) / multiTargetSumExit f t
  have hle1 : ∀ᶠ t in 𝓝[>] 0, ∀ i, f i t ≤ 1 := eventually_all.mpr fun i ↦
    (htend i).eventually (Iio_mem_nhds zero_lt_one) |>.mono fun _ ht ↦ ht.le
  have hsum_tend : Tendsto (multiTargetSumExit f) (𝓝[>] 0) (𝓝 0) := by
    rw [funext (multiTargetSumExit_def f)]; exact tendsto_fin_sum_zero htend
  refine ⟨φ, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_,
    hpos.mono fun t ⟨_, hsum_pos⟩ ↦ (div_mul_cancel₀ _ hsum_pos.ne').symm⟩
  filter_upwards [hpos, hle1, hsum_tend.eventually (Iio_mem_nhds hε)] with t ⟨h0, hsum_pos⟩ h1 hlt
  have hf_icc : ∀ i, f i t ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ ⟨h0 i, h1 i⟩
  have hlow := one_sub_multiTargetSumExit_le_multiTargetProdSurvival hf_icc
  have hhigh : multiTargetProdSurvival f t ≤
      1 - multiTargetSumExit f t + (multiTargetSumExit f t) ^ 2 := by
    have hq := multiTargetProdSurvival_le_quadratic hf_icc
    have hp := pairwise_sum_le_sq_sum (fun i ↦ f i t) h0
    rw [← multiTargetSumExit_def] at hp; linarith
  rw [Real.dist_eq, show φ t - 1 = ((1 - multiTargetProdSurvival f t) - multiTargetSumExit f t) /
      multiTargetSumExit f t by dsimp [φ]; field_simp [hsum_pos.ne'],
    abs_div, abs_of_pos hsum_pos, abs_of_nonpos (by linarith)]
  exact ((div_le_iff₀ hsum_pos).mpr (by linarith [sq (multiTargetSumExit f t)])).trans_lt hlt
private lemma isEquivalent_multiTarget_of_pos {M : ℕ} (hM : 0 < M) {f : Fin M → ℝ → ℝ}
    (hp : ∀ i t, 0 < t → 0 < f i t) (ht0 : ∀ i, Tendsto (f i) (𝓝[>] 0) (𝓝 0)) :
    (fun t ↦ 1 - multiTargetProdSurvival f t) ~[𝓝[>] 0] multiTargetSumExit f :=
  isEquivalent_one_sub_multiTargetProdSurvival (by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact ⟨fun i ↦ (hp i t ht).le, multiTargetSumExit_def _ t ▸
      Finset.sum_pos (fun i _ ↦ hp i t ht) ⟨⟨0, hM⟩, Finset.mem_univ _⟩⟩) ht0
theorem isEquivalent_one_sub_multiTargetProdSurvival_1D {M : ℕ} (hM : 0 < M) {D : ℝ} (hD : 0 < D)
    {δ : Fin M → ℝ} (hδ : ∀ i, 0 < δ i) :
    (fun t ↦ 1 - multiTargetProdSurvival (fun i ↦ shortTimeExit1D D (δ i)) t) ~[𝓝[>] 0]
      multiTargetSumExit (fun i ↦ shortTimeExit1D D (δ i)) :=
  isEquivalent_multiTarget_of_pos hM (fun i _ ht ↦ shortTimeExit1D_pos hD (hδ i) ht)
    fun i ↦ tendsto_shortTimeExit1D_nhdsWithin_zero hD (hδ i)
theorem isEquivalent_one_sub_multiTargetProdSurvival_2D {M : ℕ} (hM : 0 < M) {D : ℝ} (hD : 0 < D)
    {ε δ : Fin M → ℝ} (hε : ∀ i, ε i ∈ Set.Ioo (0 : ℝ) 1) (hδ : ∀ i, 0 < δ i) :
    (fun t ↦ 1 - multiTargetProdSurvival (fun i ↦ shortTimeExit2D D (ε i) (δ i)) t) ~[𝓝[>] 0]
      multiTargetSumExit (fun i ↦ shortTimeExit2D D (ε i) (δ i)) :=
  isEquivalent_multiTarget_of_pos hM (fun i _ ht ↦ shortTimeExit2D_pos hD (hε i) (hδ i) ht)
    fun i ↦ tendsto_shortTimeExit2D_nhdsWithin_zero hD (hδ i)
theorem isEquivalent_one_sub_multiTargetProdSurvival_3D {M : ℕ} (hM : 0 < M) {D : ℝ} (hD : 0 < D)
    {a δ : Fin M → ℝ} (ha : ∀ i, 0 < a i) (hδ : ∀ i, 0 < δ i) :
    (fun t ↦ 1 - multiTargetProdSurvival (fun i ↦ shortTimeExit3D D (a i) (δ i)) t) ~[𝓝[>] 0]
      multiTargetSumExit (fun i ↦ shortTimeExit3D D (a i) (δ i)) :=
  isEquivalent_multiTarget_of_pos hM (fun i _ ht ↦ shortTimeExit3D_pos hD (ha i) (hδ i) ht)
    fun i ↦ tendsto_shortTimeExit3D_nhdsWithin_zero hD (hδ i)
/-- Poisson-exponential limit for the $n$-particle multi-target fastest-arrival survival law. -/
theorem tendsto_multiTargetProdSurvival_pow_exp {M : ℕ} {f : Fin M → ℝ → ℝ} {tSeq : ℕ → ℝ} {c : ℝ}
    (hf0 : ∀ i, Tendsto (fun n : ℕ ↦ f i (tSeq n)) atTop (𝓝 0))
    (hf_mem : ∀ᶠ n : ℕ in atTop, ∀ i, f i (tSeq n) ∈ Set.Icc (0 : ℝ) 1)
    (hsum : Tendsto (fun n : ℕ ↦ (n : ℝ) * multiTargetSumExit f (tSeq n)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ multiTargetProdSurvival f (tSeq n) ^ n) atTop (𝓝 (Real.exp (-c))) := by
  have hhalf : ∀ᶠ n : ℕ in atTop, ∀ i, f i (tSeq n) ≤ 1 / 2 := eventually_all.mpr fun i ↦
    (hf0 i).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)) |>.mono fun _ h ↦ h.le
  have hsum_zero : Tendsto (fun n : ℕ ↦ multiTargetSumExit f (tSeq n)) atTop (𝓝 0) := by
    simp_rw [multiTargetSumExit_def]; exact tendsto_fin_sum_zero hf0
  have hdiff_zero : Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∑ i : Fin M, (Real.log (1 - f i (tSeq n)) + f i (tSeq n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (hsum.const_mul 2).mul hsum_zero : Tendsto
      (fun n : ℕ ↦ 2 * ((n : ℝ) * multiTargetSumExit f (tSeq n)) * multiTargetSumExit f (tSeq n))
      atTop (𝓝 0))
    filter_upwards [hf_mem, hhalf] with n hn_icc hn_half
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    have hterm : ∀ i : Fin M,
        |Real.log (1 - f i (tSeq n)) + f i (tSeq n)| ≤ 2 * (f i (tSeq n)) ^ 2 := fun i ↦ by
      have hx0 := (hn_icc i).1; have hxh := hn_half i
      have hb := Real.abs_log_sub_add_sum_range_le
        (x := f i (tSeq n)) (by rw [abs_of_nonneg hx0]; linarith) 1
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one,
        abs_of_nonneg hx0] at hb; rw [show 1 + 1 = 2 from rfl] at hb; rw [add_comm]
      exact hb.trans ((div_le_iff₀ (by linarith)).mpr (by nlinarith [sq_nonneg (f i (tSeq n))]))
    have hsum_sq : (∑ i : Fin M, (f i (tSeq n)) ^ 2) ≤ (∑ i : Fin M, f i (tSeq n)) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa [sq] using Finset.single_le_sum (f := fun j ↦ f i (tSeq n) * f j (tSeq n))
        (fun j _ ↦ mul_nonneg (hn_icc i).1 (hn_icc j).1) (Finset.mem_univ i)
    calc (n : ℝ) * |∑ i, (Real.log (1 - f i (tSeq n)) + f i (tSeq n))|
        ≤ (n : ℝ) * ∑ i, |Real.log (1 - f i (tSeq n)) + f i (tSeq n)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg n)
      _ ≤ (n : ℝ) * ∑ i, 2 * (f i (tSeq n)) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (Nat.cast_nonneg n)
      _ = 2 * (n : ℝ) * ∑ i, (f i (tSeq n)) ^ 2 := by rw [← Finset.mul_sum]; ring
      _ ≤ 2 * ((n : ℝ) * multiTargetSumExit f (tSeq n)) * multiTargetSumExit f (tSeq n) := by
          rw [multiTargetSumExit_def]; linarith [mul_le_mul_of_nonneg_left hsum_sq
            (by positivity : 0 ≤ 2 * (n : ℝ))]
  have hlog_tend : Tendsto
      (fun n : ℕ ↦ (n : ℝ) * Real.log (multiTargetProdSurvival f (tSeq n))) atTop (𝓝 (-c)) := by
    refine (by simpa using hsum.neg.add hdiff_zero : Tendsto (fun n : ℕ ↦
      -((n : ℝ) * multiTargetSumExit f (tSeq n)) +
        (n : ℝ) * ∑ i, (Real.log (1 - f i (tSeq n)) + f i (tSeq n))) atTop (𝓝 (-c))).congr'
      (hhalf.mono fun n hn_half ↦ ?_); dsimp only; rw [multiTargetProdSurvival_def,
      Real.log_prod fun i _ ↦ (by linarith [hn_half i] : 0 < 1 - f i (tSeq n)).ne',
      multiTargetSumExit_def]; simp only [Finset.sum_add_distrib]; ring
  refine (Real.continuous_exp.continuousAt.tendsto.comp hlog_tend).congr'
    (hhalf.mono fun n hn_half ↦ ?_); simp only [Function.comp_apply]
  have hp : 0 < multiTargetProdSurvival f (tSeq n) := Finset.prod_pos fun i _ ↦ by
    linarith [hn_half i]
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hp, mul_comm]

/-! ### 5. Geometric Target Ratios and Categorical Target Selection -/
/-- Distance ratio `λ_{i,j} = δ_i / δ_j` in dimensions 1 and 3. -/
def distRatio1D3D (δi δj : ℝ) : ℝ := δi / δj
/-- Squared distance ratio `λ_{i,j} = δ_i² / δ_j²` in dimension 2. -/
def distRatio2D (δi δj : ℝ) : ℝ := δi ^ 2 / δj ^ 2
/-- Logarithmic window-size correction ratio `k_{i,j} = log (1 / ε_i) / log (1 / ε_j)` in 2D. -/
def geomCorrection2D (εi εj : ℝ) : ℝ := Real.log (1 / εi) / Real.log (1 / εj)
/-- Squared exit-radius correction ratio `k_{i,j} = a_j² / a_i²` in dimension 3. -/
def geomCorrection3D (ai aj : ℝ) : ℝ := aj ^ 2 / ai ^ 2
theorem distRatio1D3D_def (δi δj : ℝ) : distRatio1D3D δi δj = δi / δj := rfl
theorem distRatio2D_def (δi δj : ℝ) : distRatio2D δi δj = δi ^ 2 / δj ^ 2 := rfl
theorem geomCorrection2D_def (εi εj : ℝ) :
    geomCorrection2D εi εj = Real.log (1 / εi) / Real.log (1 / εj) := rfl
theorem geomCorrection3D_def (ai aj : ℝ) : geomCorrection3D ai aj = aj ^ 2 / ai ^ 2 := rfl
@[simp, grind =] theorem distRatio1D3D_self {δ : ℝ} (hδ : δ ≠ 0) : distRatio1D3D δ δ = 1 :=
  div_self hδ
@[simp, grind =] theorem distRatio2D_self {δ : ℝ} (hδ : δ ≠ 0) : distRatio2D δ δ = 1 :=
  div_self (pow_ne_zero 2 hδ)
@[simp, grind =] theorem geomCorrection2D_self {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    geomCorrection2D ε ε = 1 := div_self (log_one_div_pos hε).ne'
@[simp, grind =] theorem geomCorrection3D_self {a : ℝ} (ha : a ≠ 0) : geomCorrection3D a a = 1 :=
  div_self (pow_ne_zero 2 ha)
private lemma exp_neg_sq_div_div (D δi δj t : ℝ) :
    Real.exp (-δj ^ 2 / (4 * D * t)) / Real.exp (-δi ^ 2 / (4 * D * t)) =
      Real.exp (-(δj ^ 2 - δi ^ 2) / (4 * D * t)) := by rw [← Real.exp_sub]; congr 1; ring
theorem shortTimeExit1D_div_shortTimeExit1D {D δi δj t : ℝ} (hD : 0 < D) (hδi : 0 < δi)
    (hδj : 0 < δj) (ht : 0 < t) : shortTimeExit1D D δj t / shortTimeExit1D D δi t =
      distRatio1D3D δi δj * Real.exp (-(δj ^ 2 - δi ^ 2) / (4 * D * t)) := by
  rw [shortTimeExit1D_of_pos ht, shortTimeExit1D_of_pos ht, distRatio1D3D_def, ← exp_neg_sq_div_div]
  field_simp [hδi.ne', hδj.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 4 * D * t)).ne',
    (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.exp_pos (-δi ^ 2 / (4 * D * t))).ne']
theorem shortTimeExit2D_div_shortTimeExit2D {D εi εj δi δj t : ℝ} (hD : 0 < D) (hδi : 0 < δi)
    (hδj : 0 < δj) (ht : 0 < t) : shortTimeExit2D D εj δj t / shortTimeExit2D D εi δi t =
      distRatio2D δi δj * geomCorrection2D εi εj * Real.exp (-(δj ^ 2 - δi ^ 2) / (4 * D * t)) := by
  rw [shortTimeExit2D_of_pos ht, shortTimeExit2D_of_pos ht, distRatio2D_def, geomCorrection2D_def,
    ← exp_neg_sq_div_div]; field_simp [hD.ne', ht.ne', hδi.ne', hδj.ne',
    (Real.sqrt_pos.mpr two_pos).ne', Real.pi_pos.ne', (Real.exp_pos (-δi ^ 2 / (4 * D * t))).ne']
theorem shortTimeExit3D_div_shortTimeExit3D {D ai aj δi δj t : ℝ} (hD : 0 < D) (hai : 0 < ai)
    (haj : 0 < aj) (hδi : 0 < δi) (hδj : 0 < δj) (ht : 0 < t) :
    shortTimeExit3D D aj δj t / shortTimeExit3D D ai δi t =
      distRatio1D3D δi δj * geomCorrection3D ai aj *
        Real.exp (-(δj ^ 2 - δi ^ 2) / (4 * D * t)) := by
  rw [shortTimeExit3D_of_pos ht, shortTimeExit3D_of_pos ht, distRatio1D3D_def,
    geomCorrection3D_def, ← exp_neg_sq_div_div]; field_simp [hai.ne', haj.ne', hδi.ne', hδj.ne',
    (Real.sqrt_pos.mpr (by positivity : 0 < Real.pi * D * t)).ne',
    (Real.exp_pos (-δi ^ 2 / (4 * D * t))).ne']
/-- Cumulative splitting probability sum `P_k = ∑_{j < k} p_j` over the first `k` targets. -/
def cumulativeSplittingProb {M : ℕ} (p : Fin M → ℝ) (k : ℕ) : ℝ := ∑ j : Fin M with j.val < k, p j
theorem cumulativeSplittingProb_def {M : ℕ} (p : Fin M → ℝ) (k : ℕ) :
    cumulativeSplittingProb p k = ∑ j : Fin M with j.val < k, p j := rfl
@[simp, grind =] theorem cumulativeSplittingProb_zero {M : ℕ} (p : Fin M → ℝ) :
    cumulativeSplittingProb p 0 = 0 := by simp [cumulativeSplittingProb_def]
@[simp, grind =] theorem cumulativeSplittingProb_self {M : ℕ} (p : Fin M → ℝ) :
    cumulativeSplittingProb p M = ∑ j : Fin M, p j := by
  rw [cumulativeSplittingProb_def]; exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
theorem cumulativeSplittingProb_succ {M : ℕ} (p : Fin M → ℝ) (i : Fin M) :
    cumulativeSplittingProb p ((i : ℕ) + 1) = cumulativeSplittingProb p (i : ℕ) + p i := by
  rw [cumulativeSplittingProb_def, cumulativeSplittingProb_def,
    show ({j : Fin M | j.val < (i : ℕ) + 1} : Finset (Fin M)) =
      insert i ({j : Fin M | j.val < (i : ℕ)} : Finset (Fin M)) by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega, Finset.sum_insert (by simp), add_comm]
theorem monotone_cumulativeSplittingProb {M : ℕ} {p : Fin M → ℝ} (hp0 : ∀ i, 0 ≤ p i) :
    Monotone (cumulativeSplittingProb p) := fun _ _ hk ↦ by
  rw [cumulativeSplittingProb_def, cumulativeSplittingProb_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦ hp0 j
  simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, lt_of_lt_of_le hj.2 hk⟩
/-- Categorical target selector returning the least `i₀` with `u ≤ P_{i₀ + 1}` (default `M - 1`). -/
def selectTargetIndex {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ) (u : ℝ) : Fin M :=
  let s := Finset.univ.filter fun i : Fin M ↦ u ≤ cumulativeSplittingProb p ((i : ℕ) + 1)
  if hs : s.Nonempty then s.min' hs else ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
theorem selectTargetIndex_def {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ) (u : ℝ) :
    selectTargetIndex hM p u =
      let s := Finset.univ.filter fun i : Fin M ↦ u ≤ cumulativeSplittingProb p ((i : ℕ) + 1)
      if hs : s.Nonempty then s.min' hs else ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ := rfl
/-- Bin characterization on `(0, 1]`: `selectTargetIndex hM p u = i₀ ↔ u ∈ (P_{i₀}, P_{i₀ + 1}]`. -/
theorem selectTargetIndex_eq_iff_of_mem_Ioc {M : ℕ} (hM : 0 < M) {p : Fin M → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) (i₀ : Fin M) :
    selectTargetIndex hM p u = i₀ ↔ u ∈
      Set.Ioc (cumulativeSplittingProb p (i₀ : ℕ)) (cumulativeSplittingProb p ((i₀ : ℕ) + 1)) := by
  let s := Finset.univ.filter fun i : Fin M ↦ u ≤ cumulativeSplittingProb p ((i : ℕ) + 1)
  let lastIdx : Fin M := ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩; have hs : s.Nonempty := ⟨lastIdx, by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show (lastIdx : ℕ) + 1 = M from Nat.sub_add_cancel hM, cumulativeSplittingProb_self, hpsum]
    exact hu.2⟩
  rw [selectTargetIndex_def, dite_eq_left hs]; constructor
  · rintro rfl; have hmem : s.min' hs ∈ s := Finset.min'_mem s hs
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hmem; refine ⟨?_, hmem⟩
    rcases eq_zero_or_pos (s.min' hs : ℕ) with hk0 | hk_pos
    · rw [hk0, cumulativeSplittingProb_zero]; exact hu.1
    · let prev : Fin M := ⟨(s.min' hs : ℕ) - 1, by omega⟩
      have hnot : prev ∉ s := fun h ↦ (Finset.min'_le s prev h).not_gt
        (Nat.sub_lt hk_pos zero_lt_one)
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      rwa [show (prev : ℕ) + 1 = (s.min' hs : ℕ) from Nat.sub_add_cancel hk_pos] at hnot
  · rintro ⟨hgt, hle⟩; refine le_antisymm (Finset.min'_le s i₀ (by simp [s, hle]))
      (Finset.le_min' s hs i₀ fun j hj ↦ ?_)
    by_contra! hlt; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    linarith [monotone_cumulativeSplittingProb hp0 (hlt : (j : ℕ) + 1 ≤ (i₀ : ℕ))]
@[fun_prop] theorem measurable_selectTargetIndex {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ) :
    Measurable (selectTargetIndex hM p) := by
  let decode : (Fin M → Bool) → Fin M := fun b ↦
    let sb := Finset.univ.filter fun i : Fin M ↦ b i = true
    if hs : sb.Nonempty then sb.min' hs else ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
  rw [show selectTargetIndex hM p = decode ∘
    (fun u i ↦ if u ≤ cumulativeSplittingProb p ((i : ℕ) + 1) then true else false) by
      ext u; simp [selectTargetIndex_def, decode]]
  exact (measurable_of_finite decode).comp
    (measurable_pi_iff.mpr fun _ ↦ measurable_const.ite measurableSet_Iic measurable_const)
section UniformSampling
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
/-- Exact categorical target law under a standard uniform draw `U₂ ~ uniformMeasure 0 1`. -/
theorem measureReal_selectTargetIndex_eq {M : ℕ} (hM : 0 < M) {p : Fin M → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) {U₂ : Ω → ℝ}
    (hU₂ : HasLaw U₂ (uniformMeasure 0 1) P) (i₀ : Fin M) :
    P.real {ω | selectTargetIndex hM p (U₂ ω) = i₀} = p i₀ := by
  rw [hU₂.measureReal_eq (p := fun u ↦ selectTargetIndex hM p u = i₀)
    (measurable_selectTargetIndex hM p (MeasurableSet.singleton i₀)),
    Measure.real, uniformMeasure_apply]
  have hinter : {u : ℝ | selectTargetIndex hM p u = i₀} ∩ Set.Ioc (0 : ℝ) 1 =
      Set.Ioc (cumulativeSplittingProb p (i₀ : ℕ)) (cumulativeSplittingProb p ((i₀ : ℕ) + 1)) := by
    ext u; simp only [mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨hsel, hu⟩ ↦ (selectTargetIndex_eq_iff_of_mem_Ioc hM hp0 hpsum hu i₀).mp hsel,
      fun hmem ↦ ?_⟩
    have hu : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_lt (Finset.sum_nonneg fun j _ ↦ hp0 j) hmem.1,
      hmem.2.trans (hpsum ▸ cumulativeSplittingProb_self p ▸
        monotone_cumulativeSplittingProb hp0 i₀.isLt)⟩
    exact ⟨(selectTargetIndex_eq_iff_of_mem_Ioc hM hp0 hpsum hu i₀).mpr hmem, hu⟩
  rw [hinter, Real.volume_Ioc, cumulativeSplittingProb_succ, add_sub_cancel_left]
  norm_num [ENNReal.toReal_ofReal (hp0 i₀)]
/-- Joint law of independent inverse-transform arrival sampling and categorical target selection. -/
theorem indepFun_invArrival_selectTargetIndex {M : ℕ} (hM : 0 < M) {p : Fin M → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) {U₁ U₂ : Ω → ℝ} (hindep : IndepFun U₁ U₂ P)
    (hU₁ : HasLaw U₁ (uniformMeasure 0 1) P) (hU₂ : HasLaw U₂ (uniformMeasure 0 1) P)
    {invS : ℝ → ℝ} (hinvS : Measurable invS) :
    IndepFun (invS ∘ U₁) (selectTargetIndex hM p ∘ U₂) P ∧
      HasLaw (invS ∘ U₁) ((uniformMeasure 0 1).map invS) P ∧
      (∀ i₀ : Fin M, P.real {ω | (selectTargetIndex hM p ∘ U₂) ω = i₀} = p i₀) ∧
      (∀ A : Set ℝ, MeasurableSet A → ∀ i₀ : Fin M,
        P.real {ω | (invS ∘ U₁) ω ∈ A ∧ (selectTargetIndex hM p ∘ U₂) ω = i₀} =
          ((uniformMeasure 0 1).map invS).real A * p i₀) := by
  have hindep_pair := hindep.comp hinvS (measurable_selectTargetIndex hM p)
  have hlaw_inv := (hasLaw_map hinvS.aemeasurable).comp hU₁
  have hmarg : ∀ i₀ : Fin M, P.real {ω | (selectTargetIndex hM p ∘ U₂) ω = i₀} = p i₀ :=
    fun i₀ ↦ measureReal_selectTargetIndex_eq hM hp0 hpsum hU₂ i₀
  refine ⟨hindep_pair, hlaw_inv, hmarg, fun A hA i₀ ↦ ?_⟩
  rw [show {ω | (invS ∘ U₁) ω ∈ A ∧ (selectTargetIndex hM p ∘ U₂) ω = i₀} =
      ((invS ∘ U₁) ⁻¹' A) ∩ ((selectTargetIndex hM p ∘ U₂) ⁻¹' {i₀}) from rfl, measureReal_def,
    hindep_pair.measure_inter_preimage_eq_mul A {i₀} hA (MeasurableSet.singleton i₀),
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  change P.real {ω | (invS ∘ U₁) ω ∈ A} * P.real {ω | (selectTargetIndex hM p ∘ U₂) ω = i₀} = _
  rw [hlaw_inv.measureReal_eq (p := fun x ↦ x ∈ A) hA, hmarg i₀]; rfl
end UniformSampling

end Papers.arxiv_2605_25295
