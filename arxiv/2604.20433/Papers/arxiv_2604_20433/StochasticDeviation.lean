module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Baroncini, Bahman Gharesifard,
   Giuseppe Notarstefano, "On Reward-Balancing Methods for Reinforcement Learning",
   arXiv:2604.20433, https://arxiv.org/abs/2604.20433v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20433.ApproximateModel
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.Martingale.MaximalAzuma
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Stochastic Deviation Bounds, Scenario MPC, and Numerical Example MDP

Formalization of the stochastic analysis in Section 6.2 (`subsec:section_3B`, from
`lem:martingale_properties` through `eq:scenario_optimal_control_problem`) and the numerical
example MDP in Section 6.3 (`subsec:section_3C`) of Baroncini, Gharesifard, and Notarstefano
(`arXiv:2604.20433`):

1. Matrix `ℓ_∞` operator-norm bounds (`linfty_opNorm_transMatrix_sub_le`, Remark L1600, and
   `linfty_opNorm_inputMatrix_le`).
2. Sample-update deviation martingale `deviationMartingale` (`eq:martingale_def`), coordinate-wise
   martingale property `martingale_deviationMartingale`, and the repaired maximal Azuma–Hoeffding
   tail bound `prob_sup_norm_deviationMartingale_ge_le` with leading factor `2 * Fintype.card U`
   (`lem:martingale_properties`).
3. Explicit `n = 2, m = 2` counterexample `not_martingale_max_bound_factor_two` disproving the
   paper's factor `2` in `lem:martingale_properties` (achieving `3/4 > 2 * Real.exp (-1)`).
4. Closed-loop stochastic trajectory deviation bound `probability_bound_deviation`
   (`th:probability_bound_deviation`, eq. (1614)) together with the Remark L1658 tight threshold
   `probability_bound_deviation_tight_hmax` when `h = hmax proj`.
5. Scenario MPC formulation (`scenarioTraj`, `ScenarioMPCFeasible`, `scenarioMPCObjective`,
   `eq:scenario_optimal_control_problem`) and existence of optimal controls
   `exists_optimal_scenarioMPC`.
6. Section 6.3 2-state 5-action MDP and uniqueness of its optimal policy
   `exampleMDP_unique_optPolicy`.

## Source correspondence

- `main_on_rb_methods.tex`, Section 6.2 and Section 6.3.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology Matrix MeasureTheory ProbabilityTheory
open Filter Set MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2604_20433

section MatrixOperatorNorms

open scoped Matrix.Norms.Operator

private lemma pmf_toReal_le_one {X : Type*} (p : PMF X) (y : X) : (p y).toReal ≤ 1 := by
  simpa only [ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one p y)

lemma sum_abs_pmf_sub_le_two {X : Type*} [Fintype X] (p q : PMF X) :
    ∑ y : X, |(p y).toReal - (q y).toReal| ≤ 2 := by
  calc ∑ y : X, |(p y).toReal - (q y).toReal|
      ≤ ∑ y : X, ((p y).toReal + (q y).toReal) := Finset.sum_le_sum fun y _ ↦ by
        simpa only [sub_eq_add_neg, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg] using
          abs_add_le (p y).toReal (-(q y).toReal)
    _ = 2 := by
        rw [Finset.sum_add_distrib, PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one]; norm_num

lemma linfty_opNorm_transMatrix_le {X U : Type*} [Fintype X] [Fintype U] (f : U → PMF X) :
    ‖transMatrix f‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]; norm_cast; refine Finset.sup_le fun u _ ↦ ?_
  rw [← NNReal.coe_le_coe]; push_cast
  have hsum : ∑ y : X, ‖transMatrix f u y‖ = 1 := by
    simp_rw [transMatrix_apply, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      PMF.sum_toReal_eq_one]
  exact hsum.le

/-- Remark L1600–1609: for any two transition models `f₁, f₂ : U → PMF X`, their `ℓ_∞`
operator-norm difference satisfies `‖transMatrix f₁ - transMatrix f₂‖ ≤ 2`. -/
theorem linfty_opNorm_transMatrix_sub_le {X U : Type*} [Fintype X] [Fintype U]
    (f₁ f₂ : U → PMF X) : ‖transMatrix f₁ - transMatrix f₂‖ ≤ 2 :=
  (norm_sub_le _ _).trans ((add_le_add (linfty_opNorm_transMatrix_le f₁)
    (linfty_opNorm_transMatrix_le f₂)).trans_eq (by norm_num))

lemma linfty_opNorm_inputMatrix_le {X U : Type*} [Fintype X] [Fintype U] (proj : U → X)
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) : ‖inputMatrix proj f γ‖ ≤ 1 + γ := by
  classical
  rw [Matrix.linfty_opNorm_def]
  have hrow (u : U) : (∑ y : X, ‖inputMatrix proj f γ u y‖₊ : ℝ≥0) ≤ ⟨1 + γ, by linarith⟩ :=
    NNReal.coe_le_coe.mp (by
      push_cast
      calc ∑ y : X, ‖inputMatrix proj f γ u y‖
          ≤ ∑ y : X, (γ * (f u y).toReal + (if proj u = y then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun y _ ↦ by
              rw [inputMatrix_apply, Real.norm_eq_abs]
              exact (abs_sub _ _).trans_eq (by
                rw [abs_of_nonneg (mul_nonneg hγ₀ ENNReal.toReal_nonneg),
                  abs_of_nonneg (by split_ifs <;> norm_num)])
        _ = 1 + γ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [PMF.sum_toReal_eq_one]; ring)
  exact_mod_cast Finset.sup_le fun u _ ↦ hrow u

end MatrixOperatorNorms

section HelperBounds

lemma norm_inputMatrix_mulVec_le {X U : Type*} [Fintype X] [Fintype U] (proj : U → X)
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (v : X → ℝ) :
    ‖inputMatrix proj f γ *ᵥ v‖ ≤ (1 + γ) * ‖v‖ := by
  classical
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (norm_nonneg v))).mpr fun u ↦ ?_
  rw [inputMatrix_mulVec, rewardShiftOp_def, Real.norm_eq_abs]
  calc |γ * ∑ y : X, (f u y).toReal * v y - v (proj u)|
      ≤ |γ * ∑ y : X, (f u y).toReal * v y| + |v (proj u)| := abs_sub _ _
    _ ≤ γ * ∑ y : X, (f u y).toReal * ‖v‖ + ‖v‖ := by
        gcongr
        · rw [abs_mul, abs_of_nonneg hγ₀]; refine mul_le_mul_of_nonneg_left ?_ hγ₀
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ by
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left
              (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v y) ENNReal.toReal_nonneg)
        · simpa only [Real.norm_eq_abs] using norm_le_pi_norm v (proj u)
    _ = (1 + γ) * ‖v‖ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]; ring

lemma abs_sum_pmf_sub_mul_le_of_nonpos {X : Type*} [Fintype X] (p q : PMF X) {v : X → ℝ}
    (hv : ∀ y : X, v y ≤ 0) : |∑ y : X, ((p y).toReal - (q y).toReal) * v y| ≤ ‖v‖ := by
  have hbounds (m : PMF X) :
      -‖v‖ ≤ ∑ y : X, (m y).toReal * v y ∧ ∑ y : X, (m y).toReal * v y ≤ 0 := by
    refine ⟨?_, Finset.sum_nonpos fun y _ ↦ mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
      (hv y)⟩
    calc -‖v‖ = ∑ y : X, (m y).toReal * (-‖v‖) := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      _ ≤ ∑ y : X, (m y).toReal * v y := Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (by
            have hn := norm_le_pi_norm v y
            rw [Real.norm_eq_abs, abs_of_nonpos (hv y)] at hn; linarith) ENNReal.toReal_nonneg
  have hp := hbounds p; have hq := hbounds q
  simp_rw [sub_mul, Finset.sum_sub_distrib, abs_le]
  exact ⟨by linarith [hp.1, hq.2], by linarith [hp.2, hq.1]⟩

lemma norm_sub_le_max_of_nonpos {X : Type*} [Fintype X] {a b : X → ℝ} (ha : ∀ x, a x ≤ 0)
    (hb : ∀ x, b x ≤ 0) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  refine (pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg a) (le_max_left _ _))).mpr fun x ↦ ?_
  have hax : -‖a‖ ≤ a x := by
    have hn := norm_le_pi_norm a x; rw [Real.norm_eq_abs, abs_of_nonpos (ha x)] at hn; linarith
  have hbx : -‖b‖ ≤ b x := by
    have hn := norm_le_pi_norm b x; rw [Real.norm_eq_abs, abs_of_nonpos (hb x)] at hn; linarith
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hb x, hax, le_max_left ‖a‖ ‖b‖],
    by linarith [ha x, hbx, le_max_right ‖a‖ ‖b‖]⟩

private lemma geom_sum_le_inv_one_sub {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (t : ℕ) :
    ∑ τ ∈ Finset.range t, α ^ τ ≤ (1 - α)⁻¹ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  induction t with
  | zero => simp [inv_nonneg.mpr h1α.le]
  | succ t ih =>
      rw [Finset.sum_range_succ', pow_zero]; simp_rw [pow_succ', ← Finset.mul_sum]
      have h2 : α * (1 - α)⁻¹ + 1 = (1 - α)⁻¹ := by field_simp [h1α.ne']; ring
      linarith [mul_le_mul_of_nonneg_left ih hα₀]

private lemma geom_sum_shift_le {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (t : ℕ) :
    ∑ τ ∈ Finset.range t, (if τ = 0 then (0 : ℝ) else α ^ τ) ≤ α * (1 - α)⁻¹ := by
  cases t with
  | zero => simp [mul_nonneg hα₀ (inv_nonneg.mpr (sub_pos.mpr hα₁).le)]
  | succ t =>
      rw [Finset.sum_range_succ']; simp only [↓reduceIte, add_zero, Nat.succ_ne_zero]
      simp_rw [pow_succ', ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hα₀ hα₁ t) hα₀

end HelperBounds

section DeviationMartingale

/-- Stochastic deviation martingale `M_t` (`eq:martingale_def`, L1500–1503):
`M_0 = 0` and `M_{t+1} = M_t + (B̂_t - B) Δ_t`. -/
def deviationMartingale {X U Ω : Type*} [Fintype X] (proj : U → X) (f : U → PMF X)
    (Fhat : ℕ → Ω → U → PMF X) (γ : ℝ) (Δ : ℕ → Ω → X → ℝ) : ℕ → Ω → U → ℝ
  | 0, _, _ => 0
  | t + 1, ω, u => deviationMartingale proj f Fhat γ Δ t ω u +
      ((inputMatrix proj (Fhat t ω) γ - inputMatrix proj f γ) *ᵥ Δ t ω) u

@[simp] lemma deviationMartingale_zero {X U Ω : Type*} [Fintype X] (proj : U → X) (f : U → PMF X)
    (Fhat : ℕ → Ω → U → PMF X) (γ : ℝ) (Δ : ℕ → Ω → X → ℝ) (ω : Ω) (u : U) :
    deviationMartingale proj f Fhat γ Δ 0 ω u = 0 := (rfl)

@[simp] lemma deviationMartingale_succ {X U Ω : Type*} [Fintype X] (proj : U → X) (f : U → PMF X)
    (Fhat : ℕ → Ω → U → PMF X) (γ : ℝ) (Δ : ℕ → Ω → X → ℝ) (t : ℕ) (ω : Ω) (u : U) :
    deviationMartingale proj f Fhat γ Δ (t + 1) ω u = deviationMartingale proj f Fhat γ Δ t ω u +
      ((inputMatrix proj (Fhat t ω) γ - inputMatrix proj f γ) *ᵥ Δ t ω) u := (rfl)

lemma inputMatrix_sub_inputMatrix_mulVec {X U : Type*} [Fintype X] (proj : U → X)
    (f₁ f₂ : U → PMF X) (γ : ℝ) (v : X → ℝ) (u : U) :
    ((inputMatrix proj f₁ γ - inputMatrix proj f₂ γ) *ᵥ v) u =
      γ * ∑ y : X, ((f₁ u y).toReal - (f₂ u y).toReal) * v y := by
  rw [Matrix.sub_mulVec, Pi.sub_apply, inputMatrix_mulVec, inputMatrix_mulVec,
    rewardShiftOp_def, rewardShiftOp_def]
  simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]; ring

lemma deviationMartingale_succ_sub {X U Ω : Type*} [Fintype X] (proj : U → X) (f : U → PMF X)
    (Fhat : ℕ → Ω → U → PMF X) (γ : ℝ) (Δ : ℕ → Ω → X → ℝ) (t : ℕ) (ω : Ω) (u : U) :
    deviationMartingale proj f Fhat γ Δ (t + 1) ω u -
        deviationMartingale proj f Fhat γ Δ t ω u =
      γ * ∑ y : X, ((Fhat t ω u y).toReal - (f u y).toReal) * Δ t ω y := by
  rw [deviationMartingale_succ, add_sub_cancel_left, inputMatrix_sub_inputMatrix_mulVec]

lemma deviationMartingale_eq_sum {X U Ω : Type*} [Fintype X] (proj : U → X) (f : U → PMF X)
    (Fhat : ℕ → Ω → U → PMF X) (γ : ℝ) (Δ : ℕ → Ω → X → ℝ) (t : ℕ) (ω : Ω) :
    deviationMartingale proj f Fhat γ Δ t ω = ∑ τ ∈ Finset.range t,
      (inputMatrix proj (Fhat τ ω) γ - inputMatrix proj f γ) *ᵥ Δ τ ω := by
  induction t with
  | zero => ext u; simp
  | succ t ih => ext u; rw [deviationMartingale_succ, Finset.sum_range_succ, Pi.add_apply, ih]

/-- Shifted filtration `ℱ_0 = ⊥`, `ℱ_{t+1} = σ(F̂_0, ..., F̂_t)` (`eq:azuma_hoeffding`). -/
def sampleFiltration {X U Ω : Type*} {mΩ : MeasurableSpace Ω} (Fhat : ℕ → Ω → U → PMF X)
    (hFhat_meas : ∀ t u y, Measurable fun ω ↦ (Fhat t ω u y).toReal) : Filtration ℕ mΩ where
  seq
    | 0 => ⊥
    | t + 1 => ⨆ j ≤ t, MeasurableSpace.comap
        (fun ω (u : U) (y : X) ↦ (Fhat j ω u y).toReal) inferInstance
  mono' i j hij := match i, j with
    | 0, _ => bot_le
    | _ + 1, 0 => by omega
    | _ + 1, _ + 1 => biSup_mono fun _ hk ↦ le_trans hk (Nat.succ_le_succ_iff.mp hij)
  le' t := match t with
    | 0 => bot_le
    | _ + 1 => iSup₂_le fun j _ ↦ (measurable_pi_iff.mpr fun u ↦
        measurable_pi_iff.mpr fun y ↦ hFhat_meas j u y).comap_le

@[simp] lemma sampleFiltration_zero {X U Ω : Type*} {mΩ : MeasurableSpace Ω}
    (Fhat : ℕ → Ω → U → PMF X) (hFhat_meas : ∀ t u y, Measurable fun ω ↦ (Fhat t ω u y).toReal) :
    sampleFiltration Fhat hFhat_meas 0 = ⊥ := (rfl)

lemma measurable_sampleFiltration_succ {X U Ω : Type*} {mΩ : MeasurableSpace Ω}
    (Fhat : ℕ → Ω → U → PMF X) (hFhat_meas : ∀ t u y, Measurable fun ω ↦ (Fhat t ω u y).toReal)
    (t : ℕ) (u : U) (y : X) :
    Measurable[sampleFiltration Fhat hFhat_meas (t + 1)] fun ω ↦ (Fhat t ω u y).toReal :=
  ((measurable_pi_apply y).comp ((measurable_pi_apply u).comp
    (comap_measurable fun ω (u : U) (y : X) ↦ (Fhat t ω u y).toReal))).mono
    (le_iSup₂_of_le t le_rfl le_rfl) le_rfl

lemma indep_sampleFiltration_of_iIndepFun {X U Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (Fhat : ℕ → Ω → U → PMF X)
    (hFhat_meas : ∀ t u y, Measurable fun ω ↦ (Fhat t ω u y).toReal)
    (hFhat_indep : iIndepFun (fun t ω (u : U) (y : X) ↦ (Fhat t ω u y).toReal) P) (t : ℕ) :
    Indep (MeasurableSpace.comap (fun ω (u : U) (y : X) ↦ (Fhat t ω u y).toReal) inferInstance)
      (sampleFiltration Fhat hFhat_meas t) P := by
  have : IsProbabilityMeasure P := hFhat_indep.isProbabilityMeasure
  cases t with
  | zero => rw [sampleFiltration_zero]; exact indep_bot_right _
  | succ t =>
      let m : ℕ → MeasurableSpace Ω := fun j ↦
        MeasurableSpace.comap (fun ω (u : U) (y : X) ↦ (Fhat j ω u y).toReal) inferInstance
      have hle : ∀ j, m j ≤ mΩ := fun j ↦
        (measurable_pi_iff.mpr fun u ↦ measurable_pi_iff.mpr fun y ↦ hFhat_meas j u y).comap_le
      have hind := indep_iSup_of_disjoint hle hFhat_indep.iIndep
        (by rw [Set.disjoint_singleton_left]; simp : Disjoint ({t + 1} : Set ℕ) {j | j ≤ t})
      rwa [show (⨆ i ∈ ({t + 1} : Set ℕ), m i) = m (t + 1) by simp,
        show (⨆ i ∈ ({j : ℕ | j ≤ t} : Set ℕ), m i) =
          sampleFiltration Fhat hFhat_meas (t + 1) by simp [sampleFiltration, m]] at hind

private lemma abs_pmf_toReal_sub_le_one {X : Type*} (p q : PMF X) (y : X) :
    |(p y).toReal - (q y).toReal| ≤ 1 := by
  rw [abs_le]
  exact ⟨by linarith [pmf_toReal_le_one q y, (ENNReal.toReal_nonneg : 0 ≤ (p y).toReal)],
    by linarith [pmf_toReal_le_one p y, (ENNReal.toReal_nonneg : 0 ≤ (q y).toReal)]⟩

private lemma integrable_pmf_sub_mul {X U Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (f : U → PMF X) (Fhat : ℕ → Ω → U → PMF X)
    (hFhat_meas : ∀ t u y, Measurable fun ω ↦ (Fhat t ω u y).toReal) (Δ : ℕ → Ω → X → ℝ)
    (hΔ_int : ∀ t y, Integrable (fun ω ↦ Δ t ω y) P) (t : ℕ) (u : U) (y : X) :
    Integrable (fun ω ↦ ((Fhat t ω u y).toReal - (f u y).toReal) * Δ t ω y) P :=
  (hΔ_int t y).bdd_mul (c := 1) ((hFhat_meas t u y).sub measurable_const).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_pmf_toReal_sub_le_one _ _ _)

private lemma stronglyMeasurable_comap_sub {X U Ω : Type*} (F : Ω → U → PMF X) (u : U) (y : X)
    (c : ℝ) :
    StronglyMeasurable[MeasurableSpace.comap
      (fun ω (u' : U) (y' : X) ↦ (F ω u' y').toReal) inferInstance]
      (fun ω ↦ (F ω u y).toReal - c) :=
  ((continuous_id.sub continuous_const).measurable.comp ((measurable_pi_apply y).comp
    ((measurable_pi_apply u).comp
      (comap_measurable fun ω (u' : U) (y' : X) ↦ (F ω u' y').toReal)))).stronglyMeasurable

/-- Lemma `lem:martingale_properties` part 1: for every action `u : U`, the coordinate process
`t ↦ deviationMartingale proj f Fhat γ Δ t · u` is a martingale with respect to `ℱ`. -/
theorem martingale_deviationMartingale {X U Ω : Type*} [Fintype X] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} (proj : U → X)
    (f : U → PMF X) (Fhat : ℕ → Ω → U → PMF X) (γ : ℝ) (Δ : ℕ → Ω → X → ℝ)
    (hFhat_adapt : ∀ t u y, Measurable[ℱ (t + 1)] fun ω ↦ (Fhat t ω u y).toReal)
    (hFhat_indep : ∀ t, Indep
      (MeasurableSpace.comap (fun ω (u : U) (y : X) ↦ (Fhat t ω u y).toReal) inferInstance)
      (ℱ t) P)
    (hFhat_mean : ∀ t u y, ∫ ω, (Fhat t ω u y).toReal ∂P = (f u y).toReal)
    (hΔ_adapt : StronglyAdapted ℱ Δ) (hΔ_int : ∀ t y, Integrable (fun ω ↦ Δ t ω y) P)
    (u : U) :
    Martingale (fun t ω ↦ deviationMartingale proj f Fhat γ Δ t ω u) ℱ P := by
  have hFhat_meas : ∀ t u y, Measurable fun ω ↦ (Fhat t ω u y).toReal :=
    fun t u y ↦ (hFhat_adapt t u y).mono (ℱ.le (t + 1)) le_rfl
  have hΔ_comp (t : ℕ) (y : X) : StronglyMeasurable[ℱ t] fun ω ↦ Δ t ω y :=
    (continuous_apply y).comp_stronglyMeasurable (hΔ_adapt t)
  have hstep (t : ℕ) : (fun ω ↦ deviationMartingale proj f Fhat γ Δ (t + 1) ω u) =
      (fun ω ↦ deviationMartingale proj f Fhat γ Δ t ω u) +
        fun ω ↦ γ * ∑ y : X, ((Fhat t ω u y).toReal - (f u y).toReal) * Δ t ω y :=
    funext fun ω ↦ by
      rw [Pi.add_apply, deviationMartingale_succ, inputMatrix_sub_inputMatrix_mulVec]
  have hadp : StronglyAdapted ℱ fun t ω ↦ deviationMartingale proj f Fhat γ Δ t ω u := fun t ↦ by
    induction t with
    | zero => exact stronglyMeasurable_const
    | succ t ih =>
        dsimp only; rw [hstep t]
        have hsm : StronglyMeasurable[ℱ (t + 1)] fun ω ↦
            ∑ y : X, ((Fhat t ω u y).toReal - (f u y).toReal) * Δ t ω y := by
          rw [show (fun ω ↦ ∑ y : X, ((Fhat t ω u y).toReal - (f u y).toReal) * Δ t ω y) =
              ∑ y : X, fun ω ↦ ((Fhat t ω u y).toReal - (f u y).toReal) * Δ t ω y from by
            ext ω; simp]
          exact Finset.stronglyMeasurable_sum Finset.univ fun y _ ↦
            (((hFhat_adapt t u y).sub measurable_const).stronglyMeasurable).mul
              ((hΔ_comp t y).mono (ℱ.mono t.le_succ))
        exact (ih.mono (ℱ.mono t.le_succ)).add (hsm.const_mul γ)
  have hint : ∀ t, Integrable (fun ω ↦ deviationMartingale proj f Fhat γ Δ t ω u) P := fun t ↦ by
    induction t with
    | zero => exact integrable_zero _ _ _
    | succ t ih =>
        rw [hstep t]; exact ih.add ((integrable_finsetSum Finset.univ fun y _ ↦
          integrable_pmf_sub_mul f Fhat hFhat_meas Δ hΔ_int t u y).const_mul γ)
  refine martingale_of_condExp_sub_eq_zero_nat hadp hint fun t ↦ ?_
  rw [show (fun ω ↦ deviationMartingale proj f Fhat γ Δ (t + 1) ω u) -
      (fun ω ↦ deviationMartingale proj f Fhat γ Δ t ω u) =
      fun ω ↦ γ • ∑ y : X, ((Fhat t ω u y).toReal - (f u y).toReal) * Δ t ω y from
    funext fun ω ↦ by rw [Pi.sub_apply, deviationMartingale_succ_sub, smul_eq_mul]]
  refine (condExp_smul γ _ (ℱ t)).trans ?_
  have hterm (y : X) :
      P[fun ω ↦ ((Fhat t ω u y).toReal - (f u y).toReal) * Δ t ω y | ℱ t] =ᵐ[P] 0 := by
    let g : Ω → ℝ := fun ω ↦ (Fhat t ω u y).toReal - (f u y).toReal
    have hg_int : Integrable g P := Integrable.of_bound
      ((hFhat_meas t u y).sub measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_pmf_toReal_sub_le_one _ _ _)
    have hpull := condExp_mul_of_stronglyMeasurable_right (hΔ_comp t y)
      (integrable_pmf_sub_mul f Fhat hFhat_meas Δ hΔ_int t u y) hg_int
    have hle_m : MeasurableSpace.comap
        (fun ω (u : U) (y : X) ↦ (Fhat t ω u y).toReal) inferInstance ≤ mΩ :=
      (measurable_pi_iff.mpr fun u' ↦ measurable_pi_iff.mpr fun y' ↦ hFhat_meas t u' y').comap_le
    have hind := condExp_indep_eq hle_m (ℱ.le t)
      (stronglyMeasurable_comap_sub (Fhat t) u y (f u y).toReal) (hFhat_indep t)
    have hint_zero : ∫ ω, g ω ∂P = 0 := by
      have hfint : Integrable (fun ω ↦ (Fhat t ω u y).toReal) P :=
        (hg_int.add (integrable_const ((f u y).toReal))).congr
          (ae_of_all _ fun ω ↦ by dsimp [g]; ring)
      change ∫ ω, ((Fhat t ω u y).toReal - (f u y).toReal) ∂P = 0
      rw [integral_sub hfint (integrable_const _), integral_const, probReal_univ, one_smul,
        hFhat_mean t u y, sub_self]
    filter_upwards [hpull, hind] with ω h1 h2
    change P[g * (fun ω' ↦ Δ t ω' y) | ℱ t] ω = 0
    rw [h1, Pi.mul_apply, h2, hint_zero, zero_mul]
  have hfn : (fun ω ↦ ∑ y : X, ((Fhat t ω u y).toReal - (f u y).toReal) * Δ t ω y) =
      ∑ y : X, fun ω ↦ ((Fhat t ω u y).toReal - (f u y).toReal) * Δ t ω y := by ext ω; simp
  filter_upwards [hfn ▸ condExp_finsetSum
    (fun y _ ↦ integrable_pmf_sub_mul f Fhat hFhat_meas Δ hΔ_int t u y) (ℱ t),
    ae_all_iff.mpr hterm] with ω h1 h2
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [h1, Finset.sum_apply, Finset.sum_eq_zero fun y _ ↦ h2 y, mul_zero]

/-- Specialization of `martingale_deviationMartingale` to `sampleFiltration` under `iIndepFun`.
-/
theorem martingale_deviationMartingale_natural {X U Ω : Type*} [Fintype X]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (proj : U → X)
    (f : U → PMF X) (Fhat : ℕ → Ω → U → PMF X)
    (hFhat_meas : ∀ t u y, Measurable fun ω ↦ (Fhat t ω u y).toReal)
    (hFhat_indep : iIndepFun (fun t ω (u : U) (y : X) ↦ (Fhat t ω u y).toReal) P)
    (hFhat_mean : ∀ t u y, ∫ ω, (Fhat t ω u y).toReal ∂P = (f u y).toReal) (γ : ℝ)
    (Δ : ℕ → Ω → X → ℝ) (hΔ_adapt : StronglyAdapted (sampleFiltration Fhat hFhat_meas) Δ)
    (hΔ_int : ∀ t y, Integrable (fun ω ↦ Δ t ω y) P) (u : U) :
    Martingale (fun t ω ↦ deviationMartingale proj f Fhat γ Δ t ω u)
      (sampleFiltration Fhat hFhat_meas) P :=
  martingale_deviationMartingale proj f Fhat γ Δ
    (fun t u y ↦ measurable_sampleFiltration_succ Fhat hFhat_meas t u y)
    (indep_sampleFiltration_of_iIndepFun Fhat hFhat_meas hFhat_indep) hFhat_mean hΔ_adapt hΔ_int u

private lemma deviationMartingale_coord_abs_le {X U Ω : Type*} [Fintype X] (proj : U → X)
    (f : U → PMF X) (Fhat : ℕ → Ω → U → PMF X) {γ μ : ℝ} (hγ₀ : 0 ≤ γ)
    (Δ : ℕ → Ω → X → ℝ) (C : ℕ → ℝ) (hFhat_bdd : ∀ t ω u,
      ∑ y : X, |(Fhat t ω u y).toReal - (f u y).toReal| ≤ μ)
    (hΔ_bdd : ∀ t ω, ‖Δ t ω‖ ≤ C t) (t : ℕ) (ω : Ω) (u : U) :
    |deviationMartingale proj f Fhat γ Δ (t + 1) ω u -
        deviationMartingale proj f Fhat γ Δ t ω u| ≤ γ * μ * C t := by
  rw [deviationMartingale_succ_sub, abs_mul, abs_of_nonneg hγ₀]
  have hsum : |∑ y : X, ((Fhat t ω u y).toReal - (f u y).toReal) * Δ t ω y| ≤
      ∑ y : X, |(Fhat t ω u y).toReal - (f u y).toReal| * C t :=
    ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun y _ ↦ abs_mul _ _)).trans
      (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
        (((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (Δ t ω) y)).trans (hΔ_bdd t ω))
        (abs_nonneg _))
  refine (mul_le_mul_of_nonneg_left hsum hγ₀).trans ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hFhat_bdd t ω u) hγ₀)
    ((norm_nonneg (Δ t ω)).trans (hΔ_bdd t ω))

/-- Finite-horizon maximal inequality for `deviationMartingale` with leading factor
`2 * Fintype.card U`. -/
theorem prob_exists_le_norm_deviationMartingale_ge_le {X U Ω : Type*} [Fintype X] [Fintype U]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    (proj : U → X) (f : U → PMF X) (Fhat : ℕ → Ω → U → PMF X) {γ μ : ℝ} (hγ₀ : 0 ≤ γ)
    (Δ : ℕ → Ω → X → ℝ) (C : ℕ → ℝ)
    (hmg : ∀ u : U, Martingale (fun t ω ↦ deviationMartingale proj f Fhat γ Δ t ω u) ℱ P)
    (hFhat_bdd : ∀ t ω u, ∑ y : X, |(Fhat t ω u y).toReal - (f u y).toReal| ≤ μ)
    (hΔ_bdd : ∀ t ω, ‖Δ t ω‖ ≤ C t) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ∃ t ≤ N, ε ≤ ‖deviationMartingale proj f Fhat γ Δ t ω‖} ≤
      (2 * Fintype.card U : ℝ) *
        Real.exp (-ε ^ 2 / (2 * μ ^ 2 * γ ^ 2 * ∑ k ∈ Finset.range N, C k ^ 2)) := by
  let V : ℝ := ∑ k ∈ Finset.range N, (γ * μ * C k) ^ 2
  rw [show 2 * μ ^ 2 * γ ^ 2 * ∑ k ∈ Finset.range N, C k ^ 2 = 2 * V by
    simp only [V, mul_pow, ← Finset.mul_sum]; ring]
  have hcoord (u : U) : P.real {ω | ∃ t ≤ N, ε ≤ |deviationMartingale proj f Fhat γ Δ t ω u|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * V)) := by
    have hAz := (hmg u).measureReal_exists_le_abs_sub_ge_le_of_predictable_Icc_of_measurable
      (V := V) N (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ stronglyMeasurable_const)
      (fun _ _ ↦ stronglyMeasurable_const) (fun k _ ↦ ae_of_all _ fun ω ↦ abs_le.mp
        (deviationMartingale_coord_abs_le proj f Fhat hγ₀ Δ C hFhat_bdd hΔ_bdd k ω u))
      (fun k _ ↦ ae_of_all _ fun _ ↦ by linarith) (ae_of_all _ fun _ ↦ le_rfl) hε
    simpa only [deviationMartingale_zero, sub_zero] using hAz
  have hunion : {ω | ∃ t ≤ N, ε ≤ ‖deviationMartingale proj f Fhat γ Δ t ω‖} =
      ⋃ u : U, {ω | ∃ t ≤ N, ε ≤ |deviationMartingale proj f Fhat γ Δ t ω u|} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; constructor
    · rintro ⟨t, htN, hle⟩; by_contra hno; push Not at hno
      exact absurd hle (not_le_of_gt ((pi_norm_lt_iff hε).mpr fun u ↦ by
        simpa only [Real.norm_eq_abs] using hno u t htN))
    · rintro ⟨u, t, htN, hle⟩; exact ⟨t, htN, hle.trans (by
        simpa only [Real.norm_eq_abs] using
          norm_le_pi_norm (deviationMartingale proj f Fhat γ Δ t ω) u)⟩
  rw [hunion]
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun u _ ↦ hcoord u).trans_eq
    ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Infinite-horizon existential maximal inequality for `deviationMartingale` with leading
factor `2 * Fintype.card U`. -/
lemma prob_exists_norm_deviationMartingale_ge_le {X U Ω : Type*} [Fintype X] [Fintype U]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    (proj : U → X) (f : U → PMF X) (Fhat : ℕ → Ω → U → PMF X) {γ μ : ℝ} (hγ₀ : 0 < γ)
    (hμ : 0 < μ) (Δ : ℕ → Ω → X → ℝ) (C : ℕ → ℝ)
    (hmg : ∀ u : U, Martingale (fun t ω ↦ deviationMartingale proj f Fhat γ Δ t ω u) ℱ P)
    (hFhat_bdd : ∀ t ω u, ∑ y : X, |(Fhat t ω u y).toReal - (f u y).toReal| ≤ μ)
    (hΔ_bdd : ∀ t ω, ‖Δ t ω‖ ≤ C t) (hC_sum : Summable fun τ : ℕ ↦ C τ ^ 2)
    (hC_pos : ∃ τ : ℕ, 0 < C τ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ∃ t : ℕ, ε ≤ ‖deviationMartingale proj f Fhat γ Δ t ω‖} ≤
      (2 * Fintype.card U : ℝ) *
        Real.exp (-ε ^ 2 / (2 * μ ^ 2 * γ ^ 2 * ∑' τ : ℕ, C τ ^ 2)) := by
  obtain ⟨τ₀, hτ₀⟩ := hC_pos
  have htsum_pos : 0 < ∑' τ : ℕ, C τ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos hτ₀) (hC_sum.le_tsum τ₀ fun τ _ ↦ sq_nonneg (C τ))
  let E : ℕ → Set Ω := fun N ↦ {ω | ∃ t ≤ N, ε ≤ ‖deviationMartingale proj f Fhat γ Δ t ω‖}
  have hE_union : ⋃ N : ℕ, E N =
      {ω | ∃ t : ℕ, ε ≤ ‖deviationMartingale proj f Fhat γ Δ t ω‖} := by
    ext ω; simp only [E, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, t, _, h⟩ ↦ ⟨t, h⟩, fun ⟨t, h⟩ ↦ ⟨t, t, le_rfl, h⟩⟩
  have hEN_le (N : ℕ) : P.real (E N) ≤ (2 * Fintype.card U : ℝ) *
      Real.exp (-ε ^ 2 / (2 * μ ^ 2 * γ ^ 2 * ∑' τ : ℕ, C τ ^ 2)) := by
    have hfin := prob_exists_le_norm_deviationMartingale_ge_le proj f Fhat hγ₀.le Δ C hmg
      hFhat_bdd hΔ_bdd N hε
    rcases eq_or_lt_of_le (Finset.sum_nonneg (s := Finset.range N) fun k _ ↦ sq_nonneg (C k))
        with hzero | hpos
    · have hCzero : ∀ k < N, C k = 0 := fun k hk ↦ sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hzero.symm k
          (Finset.mem_range.mpr hk))
      have hMzero (t : ℕ) (ht : t ≤ N) (ω : Ω) (u : U) :
          deviationMartingale proj f Fhat γ Δ t ω u = 0 := by
        induction t with
        | zero => rfl
        | succ t ih =>
            have hinc := deviationMartingale_coord_abs_le proj f Fhat hγ₀.le Δ C hFhat_bdd
              hΔ_bdd t ω u
            rw [hCzero t ht, mul_zero] at hinc; linarith [abs_nonpos_iff.mp hinc, ih (by omega)]
      have hEempty : E N = ∅ := by
        ext ω; simp only [E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
          not_and]; intro t ht
        rw [show deviationMartingale proj f Fhat γ Δ t ω = 0 from funext (hMzero t ht ω)]
        rw [norm_zero]; linarith
      rw [hEempty, measureReal_empty]; positivity
    · refine hfin.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity)
        (mul_le_mul_of_nonneg_left (hC_sum.sum_le_tsum (Finset.range N) fun τ _ ↦
          sq_nonneg (C τ)) (by positivity))
  have hlim : Tendsto (fun N : ℕ ↦ P.real (E N)) atTop
      (nhds (P.real {ω | ∃ t : ℕ, ε ≤ ‖deviationMartingale proj f Fhat γ Δ t ω‖})) := by
    rw [← hE_union]; exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
      (tendsto_measure_iUnion_atTop fun _ _ hmn ω ⟨t, ht, hle⟩ ↦ ⟨t, ht.trans hmn, hle⟩)
  exact le_of_tendsto hlim (Eventually.of_forall hEN_le)

/-- Repaired Lemma `lem:martingale_properties` part 2 (infinite-horizon maximal tail bound):
under bounded model error `μ`, `0 < γ`, `0 < μ`, and square-summable controls `‖Δ t ω‖ ≤ C t`
with `∃ τ, 0 < C τ`, the supremum of `‖M_t‖_∞` satisfies the exponential bound with leading
factor `2 * Fintype.card U`. -/
theorem prob_sup_norm_deviationMartingale_ge_le {X U Ω : Type*} [Fintype X] [Fintype U]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    (proj : U → X) (f : U → PMF X) (Fhat : ℕ → Ω → U → PMF X) {γ μ : ℝ} (hγ₀ : 0 < γ)
    (hμ : 0 < μ) (Δ : ℕ → Ω → X → ℝ) (C : ℕ → ℝ)
    (hmg : ∀ u : U, Martingale (fun t ω ↦ deviationMartingale proj f Fhat γ Δ t ω u) ℱ P)
    (hFhat_bdd : ∀ t ω u, ∑ y : X, |(Fhat t ω u y).toReal - (f u y).toReal| ≤ μ)
    (hΔ_bdd : ∀ t ω, ‖Δ t ω‖ ≤ C t) (hC_sum : Summable fun τ : ℕ ↦ C τ ^ 2)
    (hC_pos : ∃ τ : ℕ, 0 < C τ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ENNReal.ofReal ε ≤
        ⨆ t : ℕ, ENNReal.ofReal ‖deviationMartingale proj f Fhat γ Δ t ω‖} ≤
      (2 * Fintype.card U : ℝ) *
        Real.exp (-ε ^ 2 / (2 * μ ^ 2 * γ ^ 2 * ∑' τ : ℕ, C τ ^ 2)) := by
  let seq : ℕ → ℝ := fun n ↦ ε * (((n : ℝ) + 1) / ((n : ℝ) + 2))
  have hseq_lt (n : ℕ) : seq n < ε :=
    mul_lt_of_lt_one_right hε ((div_lt_one (by positivity)).mpr (by linarith))
  have hseq_tendsto : Tendsto seq atTop (nhds ε) := by
    have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (nhds 1) := by
      rw [show (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) =
          fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2) from funext fun n ↦ by field_simp; ring]
      simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    simpa only [mul_one] using tendsto_const_nhds.mul hratio
  have hbound_n (n : ℕ) :
      P.real {ω | ENNReal.ofReal ε ≤
          ⨆ t : ℕ, ENNReal.ofReal ‖deviationMartingale proj f Fhat γ Δ t ω‖} ≤
        (2 * Fintype.card U : ℝ) *
          Real.exp (-(seq n) ^ 2 / (2 * μ ^ 2 * γ ^ 2 * ∑' τ : ℕ, C τ ^ 2)) := by
    have hsub : {ω | ENNReal.ofReal ε ≤
          ⨆ t : ℕ, ENNReal.ofReal ‖deviationMartingale proj f Fhat γ Δ t ω‖} ⊆
        {ω | ∃ t : ℕ, seq n ≤ ‖deviationMartingale proj f Fhat γ Δ t ω‖} := fun ω hω ↦ by
      obtain ⟨t, ht⟩ := lt_iSup_iff.mp
        (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (hseq_lt n)) hω)
      exact ⟨t, le_of_not_gt fun hlt ↦ absurd ht (not_lt_of_ge (ENNReal.ofReal_le_ofReal hlt.le))⟩
    exact (measureReal_mono hsub).trans (prob_exists_norm_deviationMartingale_ge_le proj f Fhat
      hγ₀ hμ Δ C hmg hFhat_bdd hΔ_bdd hC_sum hC_pos (by dsimp only [seq]; positivity))
  exact ge_of_tendsto (tendsto_const_nhds.mul ((Real.continuous_exp.continuousAt.tendsto).comp
    (((hseq_tendsto.pow 2).neg).div_const _))) (Eventually.of_forall hbound_n)

end DeviationMartingale

section CounterexampleFactorTwo

private def fairCoinBool : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private instance : IsProbabilityMeasure fairCoinBool := by dsimp [fairCoinBool]; infer_instance

private def pairFairCoin : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ fairCoinBool

private instance : IsProbabilityMeasure pairFairCoin := by dsimp [pairFairCoin]; infer_instance

private abbrev CounterOmega : Type := ℕ → (Fin 2 → Bool)

private def counterMeasure : Measure CounterOmega := Measure.infinitePi fun _ : ℕ ↦ pairFairCoin

private instance : IsProbabilityMeasure counterMeasure := by
  dsimp [counterMeasure]; infer_instance

private def counterTrueF : Fin 2 → PMF (Fin 2) := fun _ ↦ PMF.ofFintype
  (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞)) (by rw [Fin.sum_univ_two]; exact ENNReal.add_halves 1)

private def counterFhat (t : ℕ) (ω : CounterOmega) (u : Fin 2) : PMF (Fin 2) :=
  if ω t u then PMF.pure 0 else PMF.pure 1

private lemma counterFhat_toReal (t : ℕ) (ω : CounterOmega) (u y : Fin 2) :
    (counterFhat t ω u y).toReal =
      if ω t u then (if y = 0 then 1 else 0) else (if y = 1 then 1 else 0) := by
  dsimp only [counterFhat]; split_ifs with h hy hy <;> simp [PMF.pure_apply, *]

private lemma measurable_counterFhat (t : ℕ) (u y : Fin 2) :
    Measurable fun ω : CounterOmega ↦ (counterFhat t ω u y).toReal := by
  simp_rw [counterFhat_toReal]
  exact Measurable.ite (measurableSet_eq_fun
    ((measurable_pi_apply u).comp (measurable_pi_apply t)) measurable_const)
    measurable_const measurable_const

/-- Explicit `n = 2, m = 2` counterexample disproving the literal factor `2` in Lemma
`lem:martingale_properties` (eq. 1507): for `X = Fin 2`, `U = Fin 2`, `γ = 1/2`, `μ = 1`,
`ε = 1`, and i.i.d. fair-coin rows, `ℙ(∃ t, ‖M_t‖_∞ ≥ 1) = 3/4 > 2 * exp(-1)`. -/
theorem not_martingale_max_bound_factor_two :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (f : Fin 2 → PMF (Fin 2)) (Fhat : ℕ → Ω → Fin 2 → PMF (Fin 2))
      (Δ : ℕ → Fin 2 → ℝ) (γ μ ε : ℝ)
      (hFhat_meas : ∀ t u y, Measurable fun ω ↦ (Fhat t ω u y).toReal),
      0 < γ ∧ γ < 1 ∧ 0 < μ ∧ 0 < ε ∧
      iIndepFun (fun t ω (u : Fin 2) (y : Fin 2) ↦ (Fhat t ω u y).toReal) P ∧
      (∀ t : ℕ, IdentDistrib (fun ω (u : Fin 2) (y : Fin 2) ↦ (Fhat t ω u y).toReal)
        (fun ω (u : Fin 2) (y : Fin 2) ↦ (Fhat 0 ω u y).toReal) P P) ∧
      (∀ t u y, ∫ ω, (Fhat t ω u y).toReal ∂P = (f u y).toReal) ∧
      (∀ t ω u, ∑ y : Fin 2, |(Fhat t ω u y).toReal - (f u y).toReal| ≤ μ) ∧
      Summable (fun τ : ℕ ↦ ‖Δ τ‖ ^ 2) ∧ (0 < ∑' τ : ℕ, ‖Δ τ‖ ^ 2) ∧
      (∀ u : Fin 2,
        Martingale (fun t ω ↦ deviationMartingale id f Fhat γ (fun τ _ ↦ Δ τ) t ω u)
          (sampleFiltration Fhat hFhat_meas) P) ∧
      2 * Real.exp (-ε ^ 2 / (2 * μ ^ 2 * γ ^ 2 * ∑' τ : ℕ, ‖Δ τ‖ ^ 2)) <
        P.real {ω | ∃ t : ℕ, ε ≤ ‖deviationMartingale id f Fhat γ (fun τ _ ↦ Δ τ) t ω‖} := by
  let Δ : ℕ → Fin 2 → ℝ := fun t ↦ if t < 2 then ![1, -1] else 0
  have heval_indep : iIndepFun (fun (t : ℕ) (ω : CounterOmega) ↦ ω t) counterMeasure := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    rw [show (⋂ t ∈ S, (fun ω : CounterOmega ↦ ω t) ⁻¹' sets t) = Set.pi (S : Set ℕ) sets by
        ext ω; simp, counterMeasure, Measure.infinitePi_pi _ hsets]
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    rw [← Measure.map_apply (measurable_pi_apply t) (hsets t ht),
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ pairFairCoin) t]
  let φ : (Fin 2 → Bool) → (Fin 2 → Fin 2 → ℝ) := fun b u y ↦
    if b u then (if y = 0 then 1 else 0) else (if y = 1 then 1 else 0)
  have hφ_meas : Measurable φ := measurable_pi_iff.mpr fun u ↦ measurable_pi_iff.mpr fun y ↦
    Measurable.ite (measurableSet_eq_fun (measurable_pi_apply u) measurable_const)
      measurable_const measurable_const
  have hFhat_eq : (fun t ω u y ↦ (counterFhat t ω u y).toReal) = fun t ↦ φ ∘ (fun ω ↦ ω t) :=
    funext fun t ↦ funext fun ω ↦ funext fun u ↦ funext fun y ↦ counterFhat_toReal t ω u y
  have hFhat_indep : iIndepFun
      (fun (t : ℕ) (ω : CounterOmega) (u y : Fin 2) ↦ (counterFhat t ω u y).toReal)
      counterMeasure := by
    have hcomp := heval_indep.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
    rwa [hFhat_eq]
  have hFhat_ident (t : ℕ) : IdentDistrib
      (fun ω (u y : Fin 2) ↦ (counterFhat t ω u y).toReal)
      (fun ω (u y : Fin 2) ↦ (counterFhat 0 ω u y).toReal) counterMeasure counterMeasure := by
    have heval_id : IdentDistrib (fun ω : CounterOmega ↦ ω t) (fun ω : CounterOmega ↦ ω 0)
        counterMeasure counterMeasure :=
      ⟨(measurable_pi_apply t).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
        simp only [counterMeasure, Measure.infinitePi_map_eval]⟩
    simpa only [← congrFun hFhat_eq t, ← congrFun hFhat_eq 0] using heval_id.comp hφ_meas
  have hmean (t : ℕ) (u y : Fin 2) :
      ∫ ω : CounterOmega, (counterFhat t ω u y).toReal ∂counterMeasure =
        (counterTrueF u y).toReal := by
    have hmap := Measure.infinitePi_map_eval (fun _ : ℕ ↦ pairFairCoin) t
    let g : (Fin 2 → Bool) → ℝ := fun b ↦
      if b u then (if y = 0 then 1 else 0) else (if y = 1 then 1 else 0)
    rw [show (fun ω : CounterOmega ↦ (counterFhat t ω u y).toReal) = fun ω ↦ g (ω t) from
        funext fun ω ↦ counterFhat_toReal t ω u y,
      ← MeasureTheory.integral_map (measurable_pi_apply t).aemeasurable
        (Measurable.of_discrete (f := g)).aestronglyMeasurable,
      counterMeasure, hmap]
    have hmap_u : Measure.map (fun b : Fin 2 → Bool ↦ b u) pairFairCoin = fairCoinBool :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ fairCoinBool) u).map_eq
    let gb : Bool → ℝ :=
      fun b ↦ if b then (if y = 0 then 1 else 0) else (if y = 1 then 1 else 0)
    change ∫ b : Fin 2 → Bool, gb (b u) ∂pairFairCoin = (counterTrueF u y).toReal
    rw [← MeasureTheory.integral_map (measurable_pi_apply u).aemeasurable
        (Measurable.of_discrete (f := gb)).aestronglyMeasurable,
      hmap_u, fairCoinBool, ProbabilityTheory.integral_bernoulliMeasure]
    dsimp only [gb]; simp only [counterTrueF, PMF.ofFintype_apply]; fin_cases y <;> norm_num
  have hbdd (t : ℕ) (ω : CounterOmega) (u : Fin 2) :
      ∑ y : Fin 2, |(counterFhat t ω u y).toReal - (counterTrueF u y).toReal| ≤ 1 := by
    rw [Fin.sum_univ_two]; simp only [counterFhat_toReal, counterTrueF, PMF.ofFintype_apply]
    cases ω t u <;> norm_num
  have hΔ_norm (t : ℕ) : ‖Δ t‖ = if t < 2 then 1 else 0 := by
    dsimp only [Δ]; split_ifs with ht
    · exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x ↦ by
        fin_cases x <;> norm_num) (by simpa using norm_le_pi_norm (![(1 : ℝ), -1]) 0)
    · simp
  have hΔ_sq_sum : (∑' τ : ℕ, ‖Δ τ‖ ^ 2) = 2 := by
    rw [show (fun τ : ℕ ↦ ‖Δ τ‖ ^ 2) = fun τ ↦ if τ < 2 then (1 : ℝ) else 0 from
      funext fun τ ↦ by rw [hΔ_norm τ]; split_ifs <;> norm_num, tsum_eq_sum (s := Finset.range 2)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
    · exact fun τ hτ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr h) hτ
  have hΔ_summable : Summable fun τ : ℕ ↦ ‖Δ τ‖ ^ 2 :=
    summable_of_ne_finset_zero (s := Finset.range 2) fun τ hτ ↦ by
      rw [hΔ_norm τ, ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr h) hτ]; norm_num
  have hmg (u : Fin 2) := martingale_deviationMartingale_natural id counterTrueF counterFhat
    measurable_counterFhat hFhat_indep hmean (1 / 2) (fun τ _ ↦ Δ τ)
    (fun _ ↦ stronglyMeasurable_const) (fun _ _ ↦ integrable_const _) u
  have hM2_formula (ω : CounterOmega) (u : Fin 2) :
      deviationMartingale id counterTrueF counterFhat (1 / 2) (fun τ _ ↦ Δ τ) 2 ω u =
        (if ω 0 u then (1 / 2 : ℝ) else -(1 / 2)) +
          (if ω 1 u then (1 / 2 : ℝ) else -(1 / 2)) := by
    have hstep (t : ℕ) (ht : t < 2) : ((inputMatrix id (counterFhat t ω) (1 / 2) -
        inputMatrix id counterTrueF (1 / 2)) *ᵥ Δ t) u =
        if ω t u then (1 / 2 : ℝ) else -(1 / 2) := by
      rw [inputMatrix_sub_inputMatrix_mulVec, Fin.sum_univ_two]
      simp only [Δ, ite_eq_left_iff.mpr fun h ↦ absurd ht h, Matrix.cons_val_zero,
        Matrix.cons_val_one, counterFhat_toReal, counterTrueF, PMF.ofFintype_apply]
      cases ω t u <;> norm_num
    rw [deviationMartingale_succ, deviationMartingale_succ, deviationMartingale_zero, zero_add,
      hstep 0 (by omega), hstep 1 (by omega)]
  let S : Set CounterOmega := {ω | ∃ t : ℕ, (1 : ℝ) ≤
    ‖deviationMartingale id counterTrueF counterFhat (1 / 2) (fun τ _ ↦ Δ τ) t ω‖}
  let S₂ : Set CounterOmega := {ω | (1 : ℝ) ≤
    ‖deviationMartingale id counterTrueF counterFhat (1 / 2) (fun τ _ ↦ Δ τ) 2 ω‖}
  let vec : Bool × Bool → (Fin 2 → Bool) := fun p u ↦ if u = 0 then p.1 else p.2
  have hvec_inj : Function.Injective vec := fun p q hpq ↦ by
    ext <;> [simpa [vec] using congrFun hpq 0; simpa [vec] using congrFun hpq 1]
  let box : Bool × Bool → Set CounterOmega := fun p ↦
    Set.pi ({0, 1} : Finset ℕ) (fun t ↦ if t = 0 then {vec p} else {vec (!p.1, !p.2)})
  have hS₂_compl : S₂ᶜ = ⋃ p : Bool × Bool, box p := by
    ext ω; simp only [S₂, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_iUnion, box,
      Set.mem_pi, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    have hlt_iff : ‖deviationMartingale id counterTrueF counterFhat (1 / 2)
        (fun τ _ ↦ Δ τ) 2 ω‖ < 1 ↔ (ω 0 0 ≠ ω 1 0 ∧ ω 0 1 ≠ ω 1 1) := by
      rw [pi_norm_lt_iff zero_lt_one, Fin.forall_fin_two]
      simp only [Real.norm_eq_abs, hM2_formula]
      cases h00 : ω 0 0 <;> cases h10 : ω 1 0 <;> cases h01 : ω 0 1 <;> cases h11 : ω 1 1 <;>
        norm_num
    rw [hlt_iff]; constructor
    · rintro ⟨h0, h1⟩; refine ⟨(ω 0 0, ω 0 1), fun t ht ↦ ?_⟩
      rcases ht with rfl | rfl
      · simp only [↓reduceIte, Set.mem_singleton_iff]; ext u; fin_cases u <;> simp [vec]
      · simp only [one_ne_zero, ↓reduceIte, Set.mem_singleton_iff]; ext u; fin_cases u
        · cases h00 : ω 0 0 <;> cases h10 : ω 1 0 <;> simp_all [vec]
        · cases h01 : ω 0 1 <;> cases h11 : ω 1 1 <;> simp_all [vec]
    · rintro ⟨⟨b₀, b₁⟩, hbox⟩
      have h0eq : ω 0 = vec (b₀, b₁) := by simpa using hbox 0 (Or.inl rfl)
      have h1eq : ω 1 = vec (!b₀, !b₁) := by simpa using hbox 1 (Or.inr rfl)
      exact ⟨by simp [h0eq, h1eq, vec], by simp [h0eq, h1eq, vec]⟩
  have hbox_meas (p : Bool × Bool) : MeasurableSet (box p) :=
    MeasurableSet.pi (Finset.countable_toSet _) fun t _ ↦ by
      split_ifs <;> exact measurableSet_singleton _
  have hbox_disj : Pairwise fun p q ↦ Disjoint (box p) (box q) := fun p q hpq ↦ by
    dsimp only; rw [Set.disjoint_iff_forall_ne]; rintro ω hp ω' hq rfl
    exact hpq (hvec_inj ((by simpa [box] using hp 0 (by simp) : ω 0 = vec p).symm.trans
      (by simpa [box] using hq 0 (by simp))))
  have hfair (b : Bool) : fairCoinBool.real {b} = 1 / 2 := by
    dsimp only [fairCoinBool]; cases b
    · rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem _
        (measurableSet_singleton false) (by simp) (by simp)]; norm_num
    · exact ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
        (measurableSet_singleton true) (by simp) (by simp)
  have hpair_sing (v : Fin 2 → Bool) : pairFairCoin.real {v} = 1 / 4 := by
    rw [pairFairCoin, measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi, Fin.prod_univ_two,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hfair (v 0), hfair (v 1)]
    norm_num
  have hbox_val (p : Bool × Bool) : counterMeasure.real (box p) = 1 / 16 := by
    dsimp only [box, counterMeasure]
    rw [measureReal_def, Measure.infinitePi_pi _ fun t _ ↦ by
      split_ifs <;> exact measurableSet_singleton _, Finset.prod_pair (by decide)]
    simp only [↓reduceIte, one_ne_zero, ENNReal.toReal_mul, ← measureReal_def, hpair_sing]
    norm_num
  have hS₂_compl_real : counterMeasure.real S₂ᶜ = 1 / 4 := by
    rw [measureReal_def, hS₂_compl, measure_iUnion hbox_disj hbox_meas, tsum_fintype,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    simp_rw [← measureReal_def, hbox_val]; norm_num
  have hS₂_meas : MeasurableSet S₂ := by
    refine measurableSet_le measurable_const (Continuous.measurable continuous_norm |>.comp
      (measurable_pi_iff.mpr fun u ↦ ?_))
    simp_rw [hM2_formula]
    exact (Measurable.ite (measurableSet_eq_fun ((measurable_pi_apply u).comp
      (measurable_pi_apply 0)) measurable_const) measurable_const measurable_const).add
      (Measurable.ite (measurableSet_eq_fun ((measurable_pi_apply u).comp
        (measurable_pi_apply 1)) measurable_const) measurable_const measurable_const)
  have hS₂_val : counterMeasure.real S₂ = 3 / 4 := by
    linarith [MeasureTheory.probReal_add_probReal_compl (μ := counterMeasure) hS₂_meas,
      hS₂_compl_real]
  refine ⟨CounterOmega, inferInstance, counterMeasure, inferInstance, counterTrueF, counterFhat,
    Δ, 1 / 2, 1, 1, measurable_counterFhat, by norm_num, by norm_num, by norm_num, by norm_num,
    hFhat_indep, hFhat_ident, hmean, hbdd, hΔ_summable, by rw [hΔ_sq_sum]; norm_num, hmg, ?_⟩
  have hsum_exp := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 5
  have hval_exp : (∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 65 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  have hinv_exp : Real.exp (-1) ≤ 24 / 65 := by
    rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hLHS : 2 * Real.exp (-(1 : ℝ) ^ 2 / (2 * 1 ^ 2 * (1 / 2) ^ 2 * ∑' τ : ℕ, ‖Δ τ‖ ^ 2)) =
      2 * Real.exp (-1) := by rw [hΔ_sq_sum]; norm_num
  have hRHS : (3 / 4 : ℝ) ≤ counterMeasure.real S := by
    rw [← hS₂_val]; exact measureReal_mono fun ω hω ↦ ⟨2, hω⟩
  linarith
end CounterexampleFactorTwo
section StochasticDeviationBound

/-- Closed-loop stochastic trajectory `R̂_t(ω)` generated by random models `Fhat τ ω`. -/
def stochasticPerturbedTraj {X U Ω : Type*} [Fintype X] (proj : U → X)
    (Fhat : ℕ → Ω → U → PMF X) (γ : ℝ) (r₀ : U → ℝ) (h : (U → ℝ) → (X → ℝ))
    (t : ℕ) (ω : Ω) : U → ℝ :=
  perturbedTraj proj (fun τ ↦ Fhat τ ω) γ r₀ h t

@[simp] lemma stochasticPerturbedTraj_zero {X U Ω : Type*} [Fintype X] (proj : U → X)
    (Fhat : ℕ → Ω → U → PMF X) (γ : ℝ) (r₀ : U → ℝ) (h : (U → ℝ) → (X → ℝ)) (ω : Ω) :
    stochasticPerturbedTraj proj Fhat γ r₀ h 0 ω = r₀ :=
  perturbedTraj_zero proj (fun τ ↦ Fhat τ ω) γ r₀ h

@[simp] lemma stochasticPerturbedTraj_succ {X U Ω : Type*} [Fintype X] (proj : U → X)
    (Fhat : ℕ → Ω → U → PMF X) (γ : ℝ) (r₀ : U → ℝ) (h : (U → ℝ) → (X → ℝ)) (t : ℕ) (ω : Ω) :
    stochasticPerturbedTraj proj Fhat γ r₀ h (t + 1) ω =
      rewardTransform proj (Fhat t ω) γ (h (stochasticPerturbedTraj proj Fhat γ r₀ h t ω))
        (stochasticPerturbedTraj proj Fhat γ r₀ h t ω) :=
  perturbedTraj_succ proj (fun τ ↦ Fhat τ ω) γ r₀ h t

/-- Closed-loop nominal trajectory `R_t` generated by the true transition model `f`. -/
def nominalTraj {X U : Type*} [Fintype X] (proj : U → X) (f : U → PMF X) (γ : ℝ)
    (r₀ : U → ℝ) (h : (U → ℝ) → (X → ℝ)) (t : ℕ) : U → ℝ :=
  perturbedTraj proj (fun _ ↦ f) γ r₀ h t

@[simp] lemma nominalTraj_zero {X U : Type*} [Fintype X] (proj : U → X) (f : U → PMF X) (γ : ℝ)
    (r₀ : U → ℝ) (h : (U → ℝ) → (X → ℝ)) : nominalTraj proj f γ r₀ h 0 = r₀ :=
  perturbedTraj_zero proj (fun _ ↦ f) γ r₀ h

@[simp] lemma nominalTraj_succ {X U : Type*} [Fintype X] (proj : U → X) (f : U → PMF X) (γ : ℝ)
    (r₀ : U → ℝ) (h : (U → ℝ) → (X → ℝ)) (t : ℕ) :
    nominalTraj proj f γ r₀ h (t + 1) =
      rewardTransform proj f γ (h (nominalTraj proj f γ r₀ h t)) (nominalTraj proj f γ r₀ h t) :=
  perturbedTraj_succ proj (fun _ ↦ f) γ r₀ h t

/-- Base deviation threshold `ε_min = 2 * ((1 + γ) / ((1 - α) * (1 - γ))) * ‖hmax proj r₀‖`
(`eq:base_threshold`). -/
def baseThreshold {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (γ α : ℝ) (r₀ : U → ℝ) : ℝ :=
  2 * ((1 + γ) / ((1 - α) * (1 - γ))) * ‖hmax proj r₀‖

lemma baseThreshold_def {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (γ α : ℝ) (r₀ : U → ℝ) :
    baseThreshold proj γ α r₀ = 2 * ((1 + γ) / ((1 - α) * (1 - γ))) * ‖hmax proj r₀‖ := (rfl)

/-- Tight base threshold `2 * ((1 + γ) / (1 - α)) * ‖hmax proj r₀‖` when `h = hmax proj`
(Remark L1658). -/
def tightBaseThreshold {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (γ α : ℝ) (r₀ : U → ℝ) : ℝ :=
  2 * ((1 + γ) / (1 - α)) * ‖hmax proj r₀‖

lemma tightBaseThreshold_def {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (γ α : ℝ) (r₀ : U → ℝ) :
    tightBaseThreshold proj γ α r₀ = 2 * ((1 + γ) / (1 - α)) * ‖hmax proj r₀‖ := (rfl)

/-- Exponential decay rate `c = (1 - α^2)(1 - γ)^2 / (2 μ^2 γ^2)` in
`th:probability_bound_deviation`. -/
def deviationExpConst (γ α μ : ℝ) : ℝ := ((1 - α ^ 2) * (1 - γ) ^ 2) / (2 * μ ^ 2 * γ ^ 2)

lemma deviationExpConst_def (γ α μ : ℝ) :
    deviationExpConst γ α μ = ((1 - α ^ 2) * (1 - γ) ^ 2) / (2 * μ ^ 2 * γ ^ 2) := (rfl)

lemma deviationExpConst_nonneg {γ α μ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    0 ≤ deviationExpConst γ α μ := by
  have h1α : 0 ≤ 1 - α ^ 2 := by nlinarith
  rw [deviationExpConst_def]; positivity

/-- Decomposition `R̂_t - R_t = M_t + B *ᵥ ∑_{τ < t} (h(R̂_τ) - h(R_τ))`
(`eq:reward_deviation`). -/
theorem stochasticPerturbedTraj_sub_nominal_eq {X U Ω : Type*} [Fintype X] (proj : U → X)
    (f : U → PMF X) (Fhat : ℕ → Ω → U → PMF X) (γ : ℝ) (r₀ : U → ℝ) (h : (U → ℝ) → (X → ℝ))
    (t : ℕ) (ω : Ω) :
    stochasticPerturbedTraj proj Fhat γ r₀ h t ω - nominalTraj proj f γ r₀ h t =
      deviationMartingale proj f Fhat γ
          (fun τ ω' ↦ h (stochasticPerturbedTraj proj Fhat γ r₀ h τ ω')) t ω +
        inputMatrix proj f γ *ᵥ ∑ τ ∈ Finset.range t,
          (h (stochasticPerturbedTraj proj Fhat γ r₀ h τ ω) -
            h (nominalTraj proj f γ r₀ h τ)) := by
  induction t with
  | zero => ext u; simp
  | succ t ih =>
      ext u; have ihu := congr_fun ih u; simp only [Pi.sub_apply, Pi.add_apply] at ihu
      change stochasticPerturbedTraj proj Fhat γ r₀ h (t + 1) ω u -
          nominalTraj proj f γ r₀ h (t + 1) u = _
      rw [show stochasticPerturbedTraj proj Fhat γ r₀ h (t + 1) ω =
          stochasticPerturbedTraj proj Fhat γ r₀ h t ω + inputMatrix proj (Fhat t ω) γ *ᵥ
            h (stochasticPerturbedTraj proj Fhat γ r₀ h t ω) from
          perturbedTraj_succ_eq_add_inputMatrix proj (fun τ ↦ Fhat τ ω) γ r₀ h t,
        show nominalTraj proj f γ r₀ h (t + 1) = nominalTraj proj f γ r₀ h t +
            inputMatrix proj f γ *ᵥ h (nominalTraj proj f γ r₀ h t) from
          perturbedTraj_succ_eq_add_inputMatrix proj (fun _ ↦ f) γ r₀ h t]
      simp only [Pi.add_apply, Finset.sum_range_succ, Matrix.mulVec_add, deviationMartingale_succ,
        Matrix.sub_mulVec, Matrix.mulVec_sub, Pi.sub_apply]; linarith

private lemma measurable_rewardTransform_step {X U Ω : Type*} [Fintype X]
    {m : MeasurableSpace Ω} (proj : U → X) (F : Ω → U → PMF X)
    (hF : ∀ u y, Measurable[m] fun ω ↦ (F ω u y).toReal) (γ : ℝ)
    (h : (U → ℝ) → (X → ℝ)) (hh : Measurable h) (R : Ω → U → ℝ) (hR : Measurable[m] R) :
    Measurable[m] fun ω ↦ rewardTransform proj (F ω) γ (h (R ω)) (R ω) := by
  refine measurable_pi_iff.mpr fun u ↦ ?_
  rw [show (fun ω ↦ rewardTransform proj (F ω) γ (h (R ω)) (R ω) u) = fun ω ↦ R ω u +
      γ * ∑ y : X, (F ω u y).toReal * h (R ω) y - h (R ω) (proj u) from
    funext fun ω ↦ rewardTransform_apply proj (F ω) γ (h (R ω)) (R ω) u]
  have hhR : Measurable[m] fun ω ↦ h (R ω) := hh.comp hR
  exact (((measurable_pi_apply u).comp hR).add ((Finset.measurable_sum Finset.univ fun y _ ↦
    (hF u y).mul ((measurable_pi_apply y).comp hhR)).const_mul γ)).sub
    ((measurable_pi_apply (proj u)).comp hhR)

lemma stronglyAdapted_stochasticPerturbedTraj {X U Ω : Type*} [Fintype X] [Countable U]
    {mΩ : MeasurableSpace Ω} (proj : U → X) (Fhat : ℕ → Ω → U → PMF X)
    (hFhat_meas : ∀ t u y, Measurable fun ω ↦ (Fhat t ω u y).toReal) (γ : ℝ) (r₀ : U → ℝ)
    (h : (U → ℝ) → (X → ℝ)) (hh : Measurable h) :
    StronglyAdapted (sampleFiltration Fhat hFhat_meas)
      (stochasticPerturbedTraj proj Fhat γ r₀ h) := by
  intro t; refine Measurable.stronglyMeasurable ?_
  induction t with
  | zero =>
      rw [show stochasticPerturbedTraj proj Fhat γ r₀ h 0 = fun _ ↦ r₀ from
        funext fun ω ↦ stochasticPerturbedTraj_zero proj Fhat γ r₀ h ω]
      exact @measurable_const (U → ℝ) Ω _ (sampleFiltration Fhat hFhat_meas 0) r₀
  | succ t ih =>
      rw [show stochasticPerturbedTraj proj Fhat γ r₀ h (t + 1) = fun ω ↦
          rewardTransform proj (Fhat t ω) γ (h (stochasticPerturbedTraj proj Fhat γ r₀ h t ω))
            (stochasticPerturbedTraj proj Fhat γ r₀ h t ω) from
        funext fun ω ↦ stochasticPerturbedTraj_succ proj Fhat γ r₀ h t ω]
      exact measurable_rewardTransform_step proj (Fhat t)
        (fun u y ↦ measurable_sampleFiltration_succ Fhat hFhat_meas t u y) γ h hh _
        (ih.mono ((sampleFiltration Fhat hFhat_meas).mono t.le_succ) le_rfl)

/-- Paper decomposition bound (L1630–1635):
`‖R̂_t - R_t‖_∞ ≤ ‖M_t‖_∞ + baseThreshold`. -/
theorem norm_stochasticPerturbedTraj_sub_nominal_le_martingale {X U Ω : Type*} [Fintype X]
    [Fintype U] [DecidableEq X] (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) (Fhat : ℕ → Ω → U → PMF X) {γ α : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {r₀ : U → ℝ} (hr₀ : ∀ u, r₀ u ≤ 0)
    (h : (U → ℝ) → (X → ℝ)) (hrob : IsRobustNormalizing proj γ α h) (t : ℕ) (ω : Ω) :
    ‖stochasticPerturbedTraj proj Fhat γ r₀ h t ω - nominalTraj proj f γ r₀ h t‖ ≤
      ‖deviationMartingale proj f Fhat γ
          (fun τ ω' ↦ h (stochasticPerturbedTraj proj Fhat γ r₀ h τ ω')) t ω‖ +
        baseThreshold proj γ α r₀ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁; have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  rw [stochasticPerturbedTraj_sub_nominal_eq]
  refine (norm_add_le _ _).trans (add_le_add le_rfl
    ((norm_inputMatrix_mulVec_le proj f hγ₀ _).trans ?_))
  have hsum_norm : ‖∑ τ ∈ Finset.range t,
      (h (stochasticPerturbedTraj proj Fhat γ r₀ h τ ω) - h (nominalTraj proj f γ r₀ h τ))‖ ≤
      2 / (1 - γ) * ‖hmax proj r₀‖ * ∑ τ ∈ Finset.range t, α ^ τ := by
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ ↦ (norm_sub_le _ _).trans
      (add_le_add
        (norm_perturbedTraj_input_le proj (fun τ' ↦ Fhat τ' ω) hγ₀ hγ₁ hα₀ h hrob hr₀ τ)
        (norm_perturbedTraj_input_le proj (fun _ ↦ f) hγ₀ hγ₁ hα₀ h hrob hr₀ τ)))).trans_eq ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ ↦ by ring
  calc (1 + γ) * ‖∑ τ ∈ Finset.range t,
        (h (stochasticPerturbedTraj proj Fhat γ r₀ h τ ω) - h (nominalTraj proj f γ r₀ h τ))‖
      ≤ (1 + γ) * (2 / (1 - γ) * ‖hmax proj r₀‖ * (1 - α)⁻¹) :=
        mul_le_mul_of_nonneg_left (hsum_norm.trans (mul_le_mul_of_nonneg_left
          (geom_sum_le_inv_one_sub hα₀ hα₁ t) (by positivity))) (by linarith)
    _ = baseThreshold proj γ α r₀ := by rw [baseThreshold_def]; field_simp [h1α.ne', h1γ.ne']

private lemma norm_stochasticPerturbedTraj_sub_nominal_le_of_bound {X U Ω : Type*} [Fintype X]
    [Fintype U] (proj : U → X) (f : U → PMF X) (Fhat : ℕ → Ω → U → PMF X) {γ α B : ℝ}
    (hγ₀ : 0 ≤ γ) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hB : 0 ≤ B) (r₀ : U → ℝ)
    (h : (U → ℝ) → (X → ℝ))
    (hnonpos_s : ∀ τ ω x, h (stochasticPerturbedTraj proj Fhat γ r₀ h τ ω) x ≤ 0)
    (hnonpos_n : ∀ τ x, h (nominalTraj proj f γ r₀ h τ) x ≤ 0)
    (hbdd_s : ∀ τ ω, ‖h (stochasticPerturbedTraj proj Fhat γ r₀ h τ ω)‖ ≤ α ^ τ * B)
    (hbdd_n : ∀ τ, ‖h (nominalTraj proj f γ r₀ h τ)‖ ≤ α ^ τ * B) (t : ℕ) (ω : Ω) :
    ‖stochasticPerturbedTraj proj Fhat γ r₀ h t ω - nominalTraj proj f γ r₀ h t‖ ≤
      ((α * (1 + γ) + γ) / (1 - α)) * B := by
  rw [stochasticPerturbedTraj_sub_nominal_eq]
  have hM_bound : ‖deviationMartingale proj f Fhat γ
      (fun τ ω' ↦ h (stochasticPerturbedTraj proj Fhat γ r₀ h τ ω')) t ω‖ ≤
      (γ / (1 - α)) * B := by
    rw [deviationMartingale_eq_sum]
    have hstep (τ : ℕ) : ‖(inputMatrix proj (Fhat τ ω) γ - inputMatrix proj f γ) *ᵥ
        h (stochasticPerturbedTraj proj Fhat γ r₀ h τ ω)‖ ≤ γ * (α ^ τ * B) := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (by positivity))).mpr fun u ↦ ?_
      rw [inputMatrix_sub_inputMatrix_mulVec, Real.norm_eq_abs, abs_mul, abs_of_nonneg hγ₀]
      exact mul_le_mul_of_nonneg_left ((abs_sum_pmf_sub_mul_le_of_nonpos (Fhat τ ω u) (f u)
        (hnonpos_s τ ω)).trans (hbdd_s τ ω)) hγ₀
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ ↦ hstep τ)).trans ?_
    rw [show ∑ τ ∈ Finset.range t, γ * (α ^ τ * B) = γ * B * ∑ τ ∈ Finset.range t, α ^ τ by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ ↦ by ring]
    exact (mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hα₀ hα₁ t)
      (mul_nonneg hγ₀ hB)).trans_eq (by rw [div_eq_mul_inv]; ring)
  have hD_bound : ‖inputMatrix proj f γ *ᵥ ∑ τ ∈ Finset.range t,
      (h (stochasticPerturbedTraj proj Fhat γ r₀ h τ ω) - h (nominalTraj proj f γ r₀ h τ))‖ ≤
      ((α * (1 + γ)) / (1 - α)) * B := by
    refine (norm_inputMatrix_mulVec_le proj f hγ₀ _).trans ?_
    have hterm (τ : ℕ) : ‖h (stochasticPerturbedTraj proj Fhat γ r₀ h τ ω) -
        h (nominalTraj proj f γ r₀ h τ)‖ ≤ if τ = 0 then 0 else α ^ τ * B := by
      cases τ with
      | zero => simp
      | succ τ =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          exact (norm_sub_le_max_of_nonpos (hnonpos_s (τ + 1) ω) (hnonpos_n (τ + 1))).trans
            (max_le (hbdd_s (τ + 1) ω) (hbdd_n (τ + 1)))
    have hsum : ‖∑ τ ∈ Finset.range t, (h (stochasticPerturbedTraj proj Fhat γ r₀ h τ ω) -
        h (nominalTraj proj f γ r₀ h τ))‖ ≤
        B * ∑ τ ∈ Finset.range t, if τ = 0 then (0 : ℝ) else α ^ τ := by
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ ↦ hterm τ)).trans_eq ?_
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ ↦ by split_ifs <;> ring
    exact (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left
      (geom_sum_shift_le hα₀ hα₁ t) hB)) (by linarith)).trans_eq (by rw [div_eq_mul_inv]; ring)
  exact (norm_add_le _ _).trans ((add_le_add hM_bound hD_bound).trans_eq (by ring))

/-- Sharp deterministic trajectory-deviation bound: because both `h(R̂_τ)` and `h(R_τ)` are
nonpositive and agree at `τ = 0`, and each martingale increment `(B̂_τ - B) h(R̂_τ)` has `ℓ_∞`
norm at most `γ * ‖h(R̂_τ)‖`, the closed-loop deviation satisfies
`‖R̂_t ω - R_t‖_∞ ≤ ((α * (1 + γ) + γ) / ((1 - α) * (1 - γ))) * ‖hmax proj r₀‖_∞`,
which is strictly smaller than `baseThreshold proj γ α r₀` whenever `hmax proj r₀ ≠ 0`. -/
theorem norm_stochasticPerturbedTraj_sub_nominal_le_sharp {X U Ω : Type*} [Fintype X] [Fintype U]
    [DecidableEq X] (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X)
    (Fhat : ℕ → Ω → U → PMF X) {γ α : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) {r₀ : U → ℝ} (hr₀ : ∀ u, r₀ u ≤ 0) (h : (U → ℝ) → (X → ℝ))
    (hrob : IsRobustNormalizing proj γ α h) (t : ℕ) (ω : Ω) :
    ‖stochasticPerturbedTraj proj Fhat γ r₀ h t ω - nominalTraj proj f γ r₀ h t‖ ≤
      ((α * (1 + γ) + γ) / ((1 - α) * (1 - γ))) * ‖hmax proj r₀‖ := by
  have hle := norm_stochasticPerturbedTraj_sub_nominal_le_of_bound proj f Fhat hγ₀ hα₀ hα₁
    (div_nonneg (norm_nonneg _) (sub_pos.mpr hγ₁).le) r₀ h
    (fun τ ω' ↦ ((mem_modelInvariantSet_iff _ _ _ _).mp ((isRobustNormalizing_iff _ _ _ _).mp
      hrob _ (perturbedTraj_nonpos proj (fun τ' ↦ Fhat τ' ω') hrob hr₀ τ)).1).1)
    (fun τ ↦ ((mem_modelInvariantSet_iff _ _ _ _).mp ((isRobustNormalizing_iff _ _ _ _).mp
      hrob _ (perturbedTraj_nonpos proj (fun _ ↦ f) hrob hr₀ τ)).1).1)
    (fun τ ω' ↦ (norm_perturbedTraj_input_le proj (fun τ' ↦ Fhat τ' ω') hγ₀ hγ₁ hα₀ h hrob
      hr₀ τ).trans_eq (by ring))
    (fun τ ↦ (norm_perturbedTraj_input_le proj (fun _ ↦ f) hγ₀ hγ₁ hα₀ h hrob
      hr₀ τ).trans_eq (by ring)) t ω
  exact hle.trans_eq (by rw [div_mul_div_comm, div_mul_eq_mul_div])

private lemma sharp_coeff_lt_two {γ α : ℝ} (hγ₀ : 0 ≤ γ) (hα₁ : α < 1) (h1α : 0 < 1 - α) :
    (α * (1 + γ) + γ) / (1 - α) < 2 * ((1 + γ) / (1 - α)) := by
  rw [← mul_div_assoc]; exact div_lt_div_of_pos_right (by nlinarith) h1α

private lemma sharp_coeff_lt_base_coeff {γ α : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hα₁ : α < 1) :
    (α * (1 + γ) + γ) / ((1 - α) * (1 - γ)) < 2 * ((1 + γ) / ((1 - α) * (1 - γ))) := by
  rw [← div_div, show 2 * ((1 + γ) / ((1 - α) * (1 - γ))) =
    (2 * ((1 + γ) / (1 - α))) / (1 - γ) by rw [mul_div_assoc, div_div]]
  exact div_lt_div_of_pos_right (sharp_coeff_lt_two hγ₀ hα₁ (sub_pos.mpr hα₁)) (sub_pos.mpr hγ₁)

lemma norm_stochasticPerturbedTraj_sub_nominal_lt_baseThreshold {X U Ω : Type*} [Fintype X]
    [Fintype U] [DecidableEq X] (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) (Fhat : ℕ → Ω → U → PMF X) {γ α : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {r₀ : U → ℝ} (hr₀ : ∀ u, r₀ u ≤ 0) (hr₀_nz : hmax proj r₀ ≠ 0)
    (h : (U → ℝ) → (X → ℝ)) (hrob : IsRobustNormalizing proj γ α h) (t : ℕ) (ω : Ω) :
    ‖stochasticPerturbedTraj proj Fhat γ r₀ h t ω - nominalTraj proj f γ r₀ h t‖ <
      baseThreshold proj γ α r₀ := by
  refine (norm_stochasticPerturbedTraj_sub_nominal_le_sharp proj f Fhat hγ₀ hγ₁ hα₀ hα₁ hr₀ h
    hrob t ω).trans_lt ?_
  rw [baseThreshold_def]
  exact mul_lt_mul_of_pos_right (sharp_coeff_lt_base_coeff hγ₀ hγ₁ hα₁) (norm_pos_iff.mpr hr₀_nz)

private lemma measureReal_iSup_lt_bound_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (g : ℕ → Ω → ℝ) {B ε : ℝ} (c : ℝ) (hbound : ∀ t ω, g t ω ≤ B)
    (hlt : B < ε) :
    P.real {ω | ε ≤ ⨆ t : ℕ, g t ω} ≤ 2 * Real.exp (-c) := by
  have hempty : {ω | ε ≤ ⨆ t : ℕ, g t ω} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact (ciSup_le fun t ↦ hbound t ω).trans_lt hlt
  rw [hempty, measureReal_empty]; positivity

/-- Theorem `th:probability_bound_deviation` (eq. 1614): tail bound on the supremum deviation
between the perturbed and nominal reward trajectories for `ε ≥ baseThreshold`. This deterministic
generalization holds for arbitrary `P : Measure Ω` and arbitrary model sequences `Fhat` (without
requiring `IsProbabilityMeasure`, independence, unbiasedness, or mismatch bound `μ`) because
`norm_stochasticPerturbedTraj_sub_nominal_le_sharp` makes the exceedence event empty; see
`probability_bound_deviation_via_martingale` for the stochastic martingale derivation. -/
theorem probability_bound_deviation {X U Ω : Type*} [Fintype X] [Fintype U] [DecidableEq X]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) (Fhat : ℕ → Ω → U → PMF X) {γ α : ℝ} (μ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {r₀ : U → ℝ} (hr₀ : ∀ u, r₀ u ≤ 0) (hr₀_nz : hmax proj r₀ ≠ 0)
    (h : (U → ℝ) → (X → ℝ)) (hrob : IsRobustNormalizing proj γ α h) {ε : ℝ}
    (hε : baseThreshold proj γ α r₀ ≤ ε) :
    P.real {ω | ε ≤ ⨆ t : ℕ, ‖stochasticPerturbedTraj proj Fhat γ r₀ h t ω -
        nominalTraj proj f γ r₀ h t‖} ≤
      2 * Real.exp (-deviationExpConst γ α μ *
        ((ε - baseThreshold proj γ α r₀) ^ 2 / ‖hmax proj r₀‖ ^ 2)) := by
  have hlt : ((α * (1 + γ) + γ) / ((1 - α) * (1 - γ))) * ‖hmax proj r₀‖ < ε :=
    (mul_lt_mul_of_pos_right (sharp_coeff_lt_base_coeff hγ₀ hγ₁ hα₁)
      (norm_pos_iff.mpr hr₀_nz)).trans_le (by rwa [← baseThreshold_def])
  simpa only [neg_mul] using measureReal_iSup_lt_bound_le P
    (fun t ω ↦ ‖stochasticPerturbedTraj proj Fhat γ r₀ h t ω - nominalTraj proj f γ r₀ h t‖)
    (deviationExpConst γ α μ * ((ε - baseThreshold proj γ α r₀) ^ 2 / ‖hmax proj r₀‖ ^ 2))
    (fun t ω ↦ norm_stochasticPerturbedTraj_sub_nominal_le_sharp proj f Fhat hγ₀ hγ₁ hα₀ hα₁
      hr₀ h hrob t ω) hlt

/-- Martingale-decomposition proof of the deviation bound yielding the repaired factor
`2 * Fintype.card U` from `prob_exists_norm_deviationMartingale_ge_le` for `ε > baseThreshold`.
-/
theorem probability_bound_deviation_via_martingale {X U Ω : Type*} [Fintype X] [Fintype U]
    [DecidableEq X] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X)
    (Fhat : ℕ → Ω → U → PMF X) (hFhat_meas : ∀ t u y, Measurable fun ω ↦ (Fhat t ω u y).toReal)
    (hFhat_indep : iIndepFun (fun t ω (u : U) (y : X) ↦ (Fhat t ω u y).toReal) P)
    (hFhat_mean : ∀ t u y, ∫ ω, (Fhat t ω u y).toReal ∂P = (f u y).toReal)
    {γ α μ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hμ : 0 < μ)
    (hFhat_bdd : ∀ t ω u, ∑ y : X, |(Fhat t ω u y).toReal - (f u y).toReal| ≤ μ)
    {r₀ : U → ℝ} (hr₀ : ∀ u, r₀ u ≤ 0) (hr₀_nz : hmax proj r₀ ≠ 0) (h : (U → ℝ) → (X → ℝ))
    (hh_meas : Measurable h) (hrob : IsRobustNormalizing proj γ α h) {ε : ℝ}
    (hε : baseThreshold proj γ α r₀ < ε) :
    P.real {ω | ∃ t : ℕ, ε ≤ ‖stochasticPerturbedTraj proj Fhat γ r₀ h t ω -
        nominalTraj proj f γ r₀ h t‖} ≤
      (2 * Fintype.card U : ℝ) * Real.exp (-deviationExpConst γ α μ *
        ((ε - baseThreshold proj γ α r₀) ^ 2 / ‖hmax proj r₀‖ ^ 2)) := by
  let Δ : ℕ → Ω → X → ℝ := fun τ ω ↦ h (stochasticPerturbedTraj proj Fhat γ r₀ h τ ω)
  let C : ℕ → ℝ := fun τ ↦ (α ^ τ / (1 - γ)) * ‖hmax proj r₀‖
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hnorm_pos : 0 < ‖hmax proj r₀‖ := norm_pos_iff.mpr hr₀_nz
  have hΔ_adapt : StronglyAdapted (sampleFiltration Fhat hFhat_meas) Δ := fun τ ↦
    (hh_meas.comp ((stronglyAdapted_stochasticPerturbedTraj proj Fhat hFhat_meas γ r₀ h
      hh_meas τ).measurable)).stronglyMeasurable
  have hΔ_bdd (τ : ℕ) (ω : Ω) : ‖Δ τ ω‖ ≤ C τ :=
    norm_perturbedTraj_input_le proj (fun τ' ↦ Fhat τ' ω) hγ₀.le hγ₁ hα₀ h hrob hr₀ τ
  have hΔ_int (τ : ℕ) (y : X) : Integrable (fun ω ↦ Δ τ ω y) P :=
    Integrable.of_bound ((continuous_apply y).comp_stronglyMeasurable
      ((hΔ_adapt τ).mono ((sampleFiltration Fhat hFhat_meas).le τ))).aestronglyMeasurable
      (C τ) (ae_of_all _ fun ω ↦ ((Real.norm_eq_abs _).trans_le
        (((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (Δ τ ω) y)).trans (hΔ_bdd τ ω))))
  have hmg (u : U) := martingale_deviationMartingale_natural proj f Fhat hFhat_meas hFhat_indep
    hFhat_mean γ Δ hΔ_adapt hΔ_int u
  have heq : (fun τ : ℕ ↦ C τ ^ 2) =
      fun τ ↦ (α ^ 2) ^ τ * (‖hmax proj r₀‖ ^ 2 / (1 - γ) ^ 2) := funext fun τ ↦ by
    dsimp only [C]; rw [mul_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm 2 τ]; ring
  have hC_tsum : ∑' τ : ℕ, C τ ^ 2 = ‖hmax proj r₀‖ ^ 2 / ((1 - α ^ 2) * (1 - γ) ^ 2) := by
    rw [heq, tsum_mul_right, tsum_geometric_of_lt_one (sq_nonneg α) (by nlinarith)]
    have h1α2 : 1 - α ^ 2 ≠ 0 := by nlinarith
    field_simp [h1α2, h1γ.ne']
  have hmg_bound := prob_exists_norm_deviationMartingale_ge_le proj f Fhat hγ₀ hμ Δ C hmg
    hFhat_bdd hΔ_bdd
    (heq ▸ (summable_geometric_of_lt_one (sq_nonneg α) (by nlinarith)).mul_right _)
    ⟨0, by dsimp only [C]; positivity⟩ (sub_pos.mpr hε)
  have hsub : {ω | ∃ t : ℕ, ε ≤ ‖stochasticPerturbedTraj proj Fhat γ r₀ h t ω -
        nominalTraj proj f γ r₀ h t‖} ⊆
      {ω | ∃ t : ℕ, ε - baseThreshold proj γ α r₀ ≤
        ‖deviationMartingale proj f Fhat γ Δ t ω‖} := fun ω ⟨t, ht⟩ ↦ ⟨t, by
    linarith [norm_stochasticPerturbedTraj_sub_nominal_le_martingale proj f Fhat
      hγ₀.le hγ₁ hα₀ hα₁ hr₀ h hrob t ω]⟩
  refine (measureReal_mono hsub).trans (hmg_bound.trans_eq ?_)
  congr 2; rw [hC_tsum, deviationExpConst_def]
  field_simp [hnorm_pos.ne', h1γ.ne', hμ.ne', hγ₀.ne']

/-- Remark L1658: for the full-output feedback `h = hmax proj` and `0 ≤ γ ≤ α < 1`, the
`(1 - γ)` denominator in `baseThreshold` can be replaced by `1`, yielding `tightBaseThreshold`. -/
theorem probability_bound_deviation_tight_hmax {X U Ω : Type*} [Fintype X] [Fintype U]
    [DecidableEq X] {mΩ : MeasurableSpace Ω} {P : Measure Ω} (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) (Fhat : ℕ → Ω → U → PMF X)
    {γ α : ℝ} (μ : ℝ) (hγ₀ : 0 ≤ γ) (hγα : γ ≤ α) (hα₁ : α < 1) {r₀ : U → ℝ}
    (hr₀ : ∀ u, r₀ u ≤ 0) (hr₀_nz : hmax proj r₀ ≠ 0) {ε : ℝ}
    (hε : tightBaseThreshold proj γ α r₀ ≤ ε) :
    P.real {ω | ε ≤ ⨆ t : ℕ, ‖stochasticPerturbedTraj proj Fhat γ r₀ (hmax proj) t ω -
        nominalTraj proj f γ r₀ (hmax proj) t‖} ≤
      2 * Real.exp (-deviationExpConst γ α μ *
        ((ε - tightBaseThreshold proj γ α r₀) ^ 2 / ‖hmax proj r₀‖ ^ 2)) := by
  have hα₀ : 0 ≤ α := hγ₀.trans hγα
  have hrob := hmax_isRobustNormalizing proj hγ₀ hγα
  have hlt : ((α * (1 + γ) + γ) / (1 - α)) * ‖hmax proj r₀‖ < ε :=
    (mul_lt_mul_of_pos_right (sharp_coeff_lt_two hγ₀ hα₁ (sub_pos.mpr hα₁))
      (norm_pos_iff.mpr hr₀_nz)).trans_le (by rwa [← tightBaseThreshold_def])
  simpa only [neg_mul] using measureReal_iSup_lt_bound_le P
    (fun t ω ↦ ‖stochasticPerturbedTraj proj Fhat γ r₀ (hmax proj) t ω -
      nominalTraj proj f γ r₀ (hmax proj) t‖)
    (deviationExpConst γ α μ * ((ε - tightBaseThreshold proj γ α r₀) ^ 2 / ‖hmax proj r₀‖ ^ 2))
    (fun t ω ↦ norm_stochasticPerturbedTraj_sub_nominal_le_of_bound proj f Fhat hγ₀ hα₀ hα₁
      (norm_nonneg _) r₀ (hmax proj)
      (fun τ ω' ↦ (hmax_nonpos_iff proj _).mpr
        (perturbedTraj_nonpos proj (fun τ' ↦ Fhat τ' ω') hrob hr₀ τ))
      (fun τ ↦ (hmax_nonpos_iff proj _).mpr
        (perturbedTraj_nonpos proj (fun _ ↦ f) hrob hr₀ τ))
      (fun τ ω' ↦ norm_hmax_perturbedTraj_le proj (fun τ' ↦ Fhat τ' ω') hγ₀ hα₀ hrob hr₀ τ)
      (fun τ ↦ norm_hmax_perturbedTraj_le proj (fun _ ↦ f) hγ₀ hα₀ hrob hr₀ τ) t ω) hlt

end StochasticDeviationBound

section ScenarioMPC

/-- Scenario trajectory `R_{σ, τ}` along a sampled model sequence `fSamples` and finite-horizon
open-loop control sequence `Δ : Fin T → X → ℝ` (`eq:scenario_optimal_control_problem`). -/
def scenarioTraj {X U : Type*} [Fintype X] (proj : U → X) (fSamples : ℕ → U → PMF X)
    (γ : ℝ) (r₀ : U → ℝ) {T : ℕ} (Δ : Fin T → X → ℝ) : ℕ → U → ℝ
  | 0 => r₀
  | t + 1 =>
      if ht : t < T then
        rewardTransform proj (fSamples t) γ (Δ ⟨t, ht⟩) (scenarioTraj proj fSamples γ r₀ Δ t)
      else scenarioTraj proj fSamples γ r₀ Δ t

@[simp] lemma scenarioTraj_zero {X U : Type*} [Fintype X] (proj : U → X)
    (fSamples : ℕ → U → PMF X) (γ : ℝ) (r₀ : U → ℝ) {T : ℕ} (Δ : Fin T → X → ℝ) :
    scenarioTraj proj fSamples γ r₀ Δ 0 = r₀ := (rfl)

lemma scenarioTraj_succ_of_lt {X U : Type*} [Fintype X] (proj : U → X) (fSamples : ℕ → U → PMF X)
    (γ : ℝ) (r₀ : U → ℝ) {T : ℕ} (Δ : Fin T → X → ℝ) {t : ℕ} (ht : t < T) :
    scenarioTraj proj fSamples γ r₀ Δ (t + 1) =
      rewardTransform proj (fSamples t) γ (Δ ⟨t, ht⟩) (scenarioTraj proj fSamples γ r₀ Δ t) := by
  simp only [scenarioTraj, ht, ↓reduceDIte]

private lemma scenarioTraj_succ_of_not_lt {X U : Type*} [Fintype X] (proj : U → X)
    (fSamples : ℕ → U → PMF X) (γ : ℝ) (r₀ : U → ℝ) {T : ℕ} (Δ : Fin T → X → ℝ) {t : ℕ}
    (ht : ¬ t < T) :
    scenarioTraj proj fSamples γ r₀ Δ (t + 1) = scenarioTraj proj fSamples γ r₀ Δ t := by
  simp only [scenarioTraj, ht, ↓reduceDIte]

/-- Feasibility predicate for the finite-horizon Scenario MPC problem
(`eq:scenario_optimal_control_problem`, L1669–1672): nonpositive initial reward `r₀ ≤ 0` and
`Δ_τ ∈ modelInvariantSet proj γ R_{σ, τ}` for all scenarios `σ` and steps `τ`. -/
def ScenarioMPCFeasible {X U : Type*} [Fintype X]
    {N T : ℕ} (proj : U → X) (fSamples : Fin N → ℕ → U → PMF X) (γ : ℝ) (r₀ : U → ℝ)
    (Δ : Fin T → X → ℝ) : Prop :=
  (∀ u : U, r₀ u ≤ 0) ∧
    ∀ (σ : Fin N) (τ : Fin T),
      Δ τ ∈ modelInvariantSet proj γ (scenarioTraj proj (fSamples σ) γ r₀ Δ τ)

lemma scenarioMPCFeasible_def {X U : Type*} [Fintype X]
    {N T : ℕ} (proj : U → X) (fSamples : Fin N → ℕ → U → PMF X) (γ : ℝ) (r₀ : U → ℝ)
    (Δ : Fin T → X → ℝ) :
    ScenarioMPCFeasible proj fSamples γ r₀ Δ =
      ((∀ u : U, r₀ u ≤ 0) ∧ ∀ (σ : Fin N) (τ : Fin T),
        Δ τ ∈ modelInvariantSet proj γ (scenarioTraj proj (fSamples σ) γ r₀ Δ τ)) := (rfl)

@[simp] lemma scenarioMPCFeasible_iff {X U : Type*} [Fintype X]
    {N T : ℕ} (proj : U → X) (fSamples : Fin N → ℕ → U → PMF X) (γ : ℝ) (r₀ : U → ℝ)
    (Δ : Fin T → X → ℝ) :
    ScenarioMPCFeasible proj fSamples γ r₀ Δ ↔
      ((∀ u : U, r₀ u ≤ 0) ∧ ∀ (σ : Fin N) (τ : Fin T),
        Δ τ ∈ modelInvariantSet proj γ (scenarioTraj proj (fSamples σ) γ r₀ Δ τ)) := Iff.rfl

/-- Objective functional of the finite-horizon Scenario MPC problem
(`eq:scenario_optimal_control_problem`, L1667):
`N⁻¹ ∑_σ ∑_τ ((∑_x -hmax R_{σ, τ+1} x) + reg * ‖Δ_τ‖₂²)`. -/
def scenarioMPCObjective {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X]
    (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] {N T : ℕ}
    (fSamples : Fin N → ℕ → U → PMF X) (γ : ℝ) (r₀ : U → ℝ) (reg : ℝ)
    (Δ : Fin T → X → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ σ : Fin N, ∑ τ : Fin T,
    ((∑ x : X, -hmax proj (scenarioTraj proj (fSamples σ) γ r₀ Δ (τ + 1)) x) +
      reg * ‖WithLp.toLp 2 (Δ τ)‖ ^ 2)

lemma scenarioMPCObjective_def {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X]
    (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] {N T : ℕ}
    (fSamples : Fin N → ℕ → U → PMF X) (γ : ℝ) (r₀ : U → ℝ) (reg : ℝ)
    (Δ : Fin T → X → ℝ) :
    scenarioMPCObjective proj fSamples γ r₀ reg Δ =
      (N : ℝ)⁻¹ * ∑ σ : Fin N, ∑ τ : Fin T,
        ((∑ x : X, -hmax proj (scenarioTraj proj (fSamples σ) γ r₀ Δ (τ + 1)) x) +
          reg * ‖WithLp.toLp 2 (Δ τ)‖ ^ 2) := (rfl)

lemma scenarioTraj_nonpos_of_feasible {X U : Type*} [Fintype X]
    {N T : ℕ} (proj : U → X) (fSamples : Fin N → ℕ → U → PMF X) {γ : ℝ} {r₀ : U → ℝ}
    {Δ : Fin T → X → ℝ} (hfeas : ScenarioMPCFeasible proj fSamples γ r₀ Δ) (σ : Fin N)
    (t : ℕ) (u : U) :
    scenarioTraj proj (fSamples σ) γ r₀ Δ t u ≤ 0 := by
  induction t with
  | zero => exact hfeas.1 u
  | succ t ih =>
      by_cases ht : t < T
      · rw [scenarioTraj_succ_of_lt _ _ _ _ _ ht]
        exact rewardTransform_nonpos_of_mem_modelInvariantSet (fSamples σ t) (hfeas.2 σ ⟨t, ht⟩) u
      · rw [scenarioTraj_succ_of_not_lt _ _ _ _ _ ht]; exact ih

lemma zero_scenarioMPCFeasible {X U : Type*} [Fintype X]
    {N T : ℕ} (proj : U → X) (fSamples : Fin N → ℕ → U → PMF X) (γ : ℝ) {r₀ : U → ℝ}
    (hr₀ : ∀ u, r₀ u ≤ 0) :
    ScenarioMPCFeasible proj fSamples γ r₀ (0 : Fin T → X → ℝ) := by
  refine ⟨hr₀, fun σ τ ↦ ?_⟩
  have hzero (t : ℕ) : scenarioTraj proj (fSamples σ) γ r₀ (0 : Fin T → X → ℝ) t = r₀ := by
    induction t with
    | zero => rfl
    | succ t ih =>
        by_cases ht : t < T
        · rw [scenarioTraj_succ_of_lt _ _ _ _ _ ht, Pi.zero_apply, rewardTransform_zero, ih]
        · rw [scenarioTraj_succ_of_not_lt _ _ _ _ _ ht, ih]
  rw [Pi.zero_apply, hzero τ]; exact zero_mem_modelInvariantSet proj γ hr₀

lemma scenarioMPCObjective_nonneg {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X]
    (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] {N T : ℕ}
    (fSamples : Fin N → ℕ → U → PMF X) {γ : ℝ} {r₀ : U → ℝ} {reg : ℝ} (hreg : 0 ≤ reg)
    {Δ : Fin T → X → ℝ} (hfeas : ScenarioMPCFeasible proj fSamples γ r₀ Δ) :
    0 ≤ scenarioMPCObjective proj fSamples γ r₀ reg Δ := by
  rw [scenarioMPCObjective_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun σ _ ↦
    Finset.sum_nonneg fun τ _ ↦ add_nonneg (Finset.sum_nonneg fun x _ ↦
      neg_nonneg.mpr ((hmax_nonpos_iff proj _).mpr
        (scenarioTraj_nonpos_of_feasible proj fSamples hfeas σ ((τ : ℕ) + 1)) x)) (by positivity))

private lemma continuous_scenarioTraj {X U : Type*} [Fintype X] (proj : U → X)
    (fSamples : ℕ → U → PMF X) (γ : ℝ) (r₀ : U → ℝ) (T : ℕ) (t : ℕ) :
    Continuous (fun Δ : Fin T → X → ℝ ↦ scenarioTraj proj fSamples γ r₀ Δ t) := by
  induction t with
  | zero => simpa using continuous_const
  | succ t ih =>
      by_cases ht : t < T
      · simp_rw [scenarioTraj_succ_of_lt _ _ _ _ _ ht, rewardTransform_def]
        refine ih.add (continuous_pi fun u ↦ ?_)
        simp_rw [rewardShiftOp_def]
        exact (continuous_const.mul (continuous_finsetSum Finset.univ fun y _ ↦
          continuous_const.mul ((continuous_apply y).comp
            (continuous_apply (⟨t, ht⟩ : Fin T))))).sub
          ((continuous_apply (proj u)).comp (continuous_apply (⟨t, ht⟩ : Fin T)))
      · simp_rw [scenarioTraj_succ_of_not_lt _ _ _ _ _ ht]; exact ih

private lemma scenarioTraj_norm_le_of_feasible {X U : Type*} [Fintype X] [Fintype U]
    (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] {N T : ℕ} [NeZero N]
    (fSamples : Fin N → ℕ → U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r₀ : U → ℝ)
    {Δ : Fin T → X → ℝ} (hΔ : ScenarioMPCFeasible proj fSamples γ r₀ Δ) (t : ℕ) :
    ‖scenarioTraj proj (fSamples 0) γ r₀ Δ t‖ ≤ (2 / (1 - γ)) ^ t * ‖r₀‖ := by
  classical
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h2 : (1 : ℝ) ≤ 2 / (1 - γ) := (le_div_iff₀ h1γ).mpr (by linarith)
  induction t with
  | zero => simp
  | succ t ih =>
      by_cases ht : t < T
      · have hhmax : ‖hmax proj (scenarioTraj proj (fSamples 0) γ r₀ Δ t)‖ ≤
            ‖scenarioTraj proj (fSamples 0) γ r₀ Δ t‖ := by
          simpa only [hmax_zero, sub_zero] using
            norm_hmax_sub_le proj (scenarioTraj proj (fSamples 0) γ r₀ Δ t) 0
        have hΔle : ‖Δ ⟨t, ht⟩‖ ≤ ‖scenarioTraj proj (fSamples 0) γ r₀ Δ t‖ / (1 - γ) :=
          (norm_le_div_one_sub_hmax_of_mem_modelInvariantSet proj hγ₁ (hΔ.2 0 ⟨t, ht⟩)).trans
            (div_le_div_of_nonneg_right hhmax h1γ.le)
        rw [scenarioTraj_succ_of_lt _ _ _ _ _ ht, rewardTransform_def, ← inputMatrix_mulVec]
        calc ‖scenarioTraj proj (fSamples 0) γ r₀ Δ t +
              inputMatrix proj (fSamples 0 t) γ *ᵥ Δ ⟨t, ht⟩‖
            ≤ ‖scenarioTraj proj (fSamples 0) γ r₀ Δ t‖ +
                (1 + γ) * (‖scenarioTraj proj (fSamples 0) γ r₀ Δ t‖ / (1 - γ)) :=
              (norm_add_le _ _).trans (add_le_add le_rfl
                ((norm_inputMatrix_mulVec_le proj (fSamples 0 t) hγ₀ _).trans
                  (mul_le_mul_of_nonneg_left hΔle (by linarith))))
          _ = (2 / (1 - γ)) * ‖scenarioTraj proj (fSamples 0) γ r₀ Δ t‖ := by
              field_simp [h1γ.ne']; ring
          _ ≤ (2 / (1 - γ)) ^ (t + 1) * ‖r₀‖ :=
              (mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq (by rw [pow_succ']; ring)
      · rw [scenarioTraj_succ_of_not_lt _ _ _ _ _ ht]
        exact ih.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ h2 t.le_succ) (norm_nonneg _))

/-- Existence of an optimal solution to the finite-horizon Scenario MPC problem
(`eq:scenario_optimal_control_problem`) when `0 < N` and `0 ≤ γ < 1`. -/
theorem exists_optimal_scenarioMPC {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X]
    (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] {N T : ℕ} [NeZero N]
    (fSamples : Fin N → ℕ → U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r₀ : U → ℝ}
    (hr₀ : ∀ u, r₀ u ≤ 0) (reg : ℝ) :
    ∃ Δ_star : Fin T → X → ℝ, ScenarioMPCFeasible proj fSamples γ r₀ Δ_star ∧
      ∀ Δ : Fin T → X → ℝ, ScenarioMPCFeasible proj fSamples γ r₀ Δ →
        scenarioMPCObjective proj fSamples γ r₀ reg Δ_star ≤
          scenarioMPCObjective proj fSamples γ r₀ reg Δ := by
  let S : Set (Fin T → X → ℝ) := {Δ | ScenarioMPCFeasible proj fSamples γ r₀ Δ}
  have hS_closed : IsClosed S := by
    rw [show S = ⋂ (σ : Fin N) (τ : Fin T),
        ((⋂ x : X, {Δ : Fin T → X → ℝ | Δ τ x ≤ 0}) ∩
          ⋂ (u : U) (y : X), {Δ : Fin T → X → ℝ |
            scenarioTraj proj (fSamples σ) γ r₀ Δ τ u + γ * Δ τ y ≤ Δ τ (proj u)}) from by
      ext Δ; simp only [S, Set.mem_ofPred_eq, scenarioMPCFeasible_iff, mem_modelInvariantSet_iff,
        Set.mem_iInter, Set.mem_inter_iff]
      exact ⟨fun ⟨_, h⟩ σ τ ↦ h σ τ, fun h ↦ ⟨hr₀, h⟩⟩]
    exact isClosed_iInter fun σ ↦ isClosed_iInter fun τ ↦ (isClosed_iInter fun x ↦ isClosed_le
      ((continuous_apply x).comp (continuous_apply τ)) continuous_const).inter
      (isClosed_iInter fun u ↦ isClosed_iInter fun y ↦ isClosed_le
        (((continuous_apply u).comp (continuous_scenarioTraj proj (fSamples σ) γ r₀ T τ)).add
          (continuous_const.mul ((continuous_apply y).comp (continuous_apply τ))))
        ((continuous_apply (proj u)).comp (continuous_apply τ)))
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hS_bdd : Bornology.IsBounded S := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : Fin T → X → ℝ)).mpr
      ⟨((2 / (1 - γ)) ^ T * ‖r₀‖) / (1 - γ), fun Δ hΔ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun τ ↦ ?_
    have hhmax : ‖hmax proj (scenarioTraj proj (fSamples 0) γ r₀ Δ τ)‖ ≤
        ‖scenarioTraj proj (fSamples 0) γ r₀ Δ τ‖ := by
      simpa only [hmax_zero, sub_zero] using
        norm_hmax_sub_le proj (scenarioTraj proj (fSamples 0) γ r₀ Δ τ) 0
    have htraj := (scenarioTraj_norm_le_of_feasible proj fSamples hγ₀ hγ₁ r₀ hΔ τ).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ((le_div_iff₀ h1γ).mpr (by linarith))
        τ.isLt.le) (norm_nonneg _))
    exact (norm_le_div_one_sub_hmax_of_mem_modelInvariantSet proj hγ₁ (hΔ.2 0 τ)).trans
      (div_le_div_of_nonneg_right (hhmax.trans htraj) h1γ.le)
  have hcont_obj : Continuous (scenarioMPCObjective (T := T) proj fSamples γ r₀ reg) := by
    rw [show scenarioMPCObjective (T := T) proj fSamples γ r₀ reg = fun Δ ↦ (N : ℝ)⁻¹ *
        ∑ σ : Fin N, ∑ τ : Fin T, ((∑ x : X, -hmax proj
          (scenarioTraj proj (fSamples σ) γ r₀ Δ (τ + 1)) x) + reg * ∑ x : X, (Δ τ x) ^ 2) by
      ext Δ; rw [scenarioMPCObjective_def]; congr 2; ext σ; congr 2; ext τ; congr 2
      rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun x _ ↦ by simp]
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun σ _ ↦
      continuous_finsetSum Finset.univ fun τ _ ↦ Continuous.add
        (continuous_finsetSum Finset.univ fun x _ ↦ Continuous.neg ((continuous_apply x).comp
          ((continuous_hmax proj).comp
            (continuous_scenarioTraj proj (fSamples σ) γ r₀ T (τ + 1)))))
        (continuous_const.mul (continuous_finsetSum Finset.univ fun x _ ↦
          ((continuous_apply x).comp (continuous_apply τ)).pow 2)))
  obtain ⟨Δ_star, hmem, hmin⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd).exists_isMinOn
      ⟨0, zero_scenarioMPCFeasible proj fSamples γ hr₀⟩ hcont_obj.continuousOn
  exact ⟨Δ_star, hmem, fun Δ hΔ ↦ hmin hΔ⟩

end ScenarioMPC

section NumericalExampleMDP

/-- State-action bundle projection for the Section 6.3 2-state 5-action MDP. -/
def exampleMDPProj : Fin 2 × Fin 5 → Fin 2 := Prod.fst

instance instNonemptyActionFiberExampleMDP :
    ∀ x : Fin 2, Nonempty (ActionFiber exampleMDPProj x) := fun x ↦ ⟨⟨(x, 0), rfl⟩⟩

/-- Transition probability to state `0` for the Section 6.3 2-state 5-action MDP. -/
def exampleMDPProbZero : Fin 2 × Fin 5 → ℝ
  | (0, 0) => 7 / 20 | (0, 1) => 2 / 5 | (0, 2) => 7 / 10 | (0, 3) => 3 / 10 | (0, 4) => 2 / 5
  | (1, 0) => 3 / 4 | (1, 1) => 4 / 5 | (1, 2) => 1 / 5 | (1, 3) => 11 / 20 | (1, 4) => 1 / 4

private lemma exampleMDPProbZero_nonneg (u : Fin 2 × Fin 5) : 0 ≤ exampleMDPProbZero u := by
  rcases u with ⟨x, j⟩; fin_cases x <;> fin_cases j <;> norm_num [exampleMDPProbZero]

private lemma exampleMDPProbZero_le_one (u : Fin 2 × Fin 5) : exampleMDPProbZero u ≤ 1 := by
  rcases u with ⟨x, j⟩; fin_cases x <;> fin_cases j <;> norm_num [exampleMDPProbZero]

/-- Transition probabilities for the Section 6.3 2-state 5-action MDP. -/
def exampleMDPTrans (u : Fin 2 × Fin 5) : PMF (Fin 2) :=
  PMF.ofFintype (fun z : Fin 2 ↦
    ENNReal.ofReal (if z = 0 then exampleMDPProbZero u else 1 - exampleMDPProbZero u)) (by
    rw [Fin.sum_univ_two]; have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, h10, ← ENNReal.ofReal_add (exampleMDPProbZero_nonneg u)
      (sub_nonneg.mpr (exampleMDPProbZero_le_one u))]
    simp)

@[simp] lemma exampleMDPTrans_toReal_zero (u : Fin 2 × Fin 5) :
    (exampleMDPTrans u 0).toReal = exampleMDPProbZero u := by
  simp [exampleMDPTrans, exampleMDPProbZero_nonneg u]

@[simp] lemma exampleMDPTrans_toReal_one (u : Fin 2 × Fin 5) :
    (exampleMDPTrans u 1).toReal = 1 - exampleMDPProbZero u := by
  simp [exampleMDPTrans, sub_nonneg.mpr (exampleMDPProbZero_le_one u)]

/-- Reward function for the Section 6.3 2-state 5-action MDP. -/
def exampleMDPReward : Fin 2 × Fin 5 → ℝ
  | (0, 0) => -(7 / 10) | (0, 1) => -(1 / 2) | (0, 2) => -(9 / 10) | (0, 3) => -(9 / 20)
  | (0, 4) => -(1 / 5) | (1, 0) => -(16 / 5) | (1, 1) => -3 | (1, 2) => -(14 / 5)
  | (1, 3) => -3 | (1, 4) => -(29 / 10)

/-- Optimal policy `π*(x₁) = u_{15}`, `π*(x₂) = u_{22}` for the Section 6.3 MDP. -/
def exampleOptPolicy : Policy exampleMDPProj where
  toFun | 0 => (0, 4) | 1 => (1, 1)
  proj_apply x := by fin_cases x <;> rfl

private def exampleOptVal : Fin 2 → ℝ := ![-67 / 11, -271 / 33]

private lemma bellmanActionVal_exampleOptVal_opt (x : Fin 2) :
    bellmanActionVal exampleMDPTrans exampleMDPReward (4 / 5) exampleOptVal
      (exampleOptPolicy x) = exampleOptVal x := by
  rw [bellmanActionVal_def, Fin.sum_univ_two]
  fin_cases x <;> norm_num [exampleOptPolicy, exampleMDPReward, exampleMDPProbZero, exampleOptVal]

private lemma bellmanActionVal_exampleOptVal_lt {x : Fin 2} {j : Fin 5}
    (hne : (x, j) ≠ exampleOptPolicy x) :
    bellmanActionVal exampleMDPTrans exampleMDPReward (4 / 5) exampleOptVal (x, j) <
      exampleOptVal x := by
  rw [bellmanActionVal_def, Fin.sum_univ_two]
  fin_cases x <;> fin_cases j <;>
    simp_all [exampleOptPolicy, exampleMDPReward, exampleMDPProbZero, exampleOptVal] <;> norm_num

/-- Exact optimal value function `v* = [-67/11, -271/33]` for the Section 6.3 MDP with
`γ = 4/5`. -/
theorem exampleMDP_optValue_eq :
    optValue exampleMDPProj exampleMDPTrans (γ := 4 / 5) (by norm_num) (by norm_num)
      exampleMDPReward = ![-67 / 11, -271 / 33] := by
  change _ = exampleOptVal; symm
  refine optValue_unique _ _ (γ := 4 / 5) (by norm_num) (by norm_num) _ ?_
  ext x; rw [optBellmanOp_apply]; apply le_antisymm
  · refine Finset.sup'_le (fiberFinset_nonempty exampleMDPProj x) _ fun u hu ↦ ?_
    have hpu : u.1 = x := mem_fiberFinset.mp hu
    rcases u with ⟨ux, j⟩; dsimp only at hpu; subst hpu
    by_cases heq : (ux, j) = exampleOptPolicy ux
    · rw [heq, bellmanActionVal_exampleOptVal_opt]
    · exact (bellmanActionVal_exampleOptVal_lt heq).le
  · rw [← bellmanActionVal_exampleOptVal_opt x]
    exact Finset.le_sup' _ (mem_fiberFinset.mpr (exampleOptPolicy.proj_coe x))

theorem exampleMDP_policyValue_optPolicy :
    policyValue exampleMDPProj exampleMDPTrans (γ := 4 / 5) (by norm_num) (by norm_num)
      exampleMDPReward exampleOptPolicy = ![-67 / 11, -271 / 33] := by
  change _ = exampleOptVal; symm
  refine policyValue_unique _ _ (γ := 4 / 5) (by norm_num) (by norm_num) _ _ ?_
  ext x; rw [policyBellmanOp_apply]; exact bellmanActionVal_exampleOptVal_opt x

/-- Section 6.3 (`subsec:section_3C`): `exampleOptPolicy` (`0 ↦ (0, 4)`, `1 ↦ (1, 1)`) is the
unique optimal deterministic stationary policy for the 2-state 5-action MDP with `γ = 4/5`. -/
theorem exampleMDP_unique_optPolicy (π : Policy exampleMDPProj) :
    (∀ (π' : Policy exampleMDPProj) (x : Fin 2),
      policyValue exampleMDPProj exampleMDPTrans (γ := 4 / 5) (by norm_num) (by norm_num)
        exampleMDPReward π' x ≤
        policyValue exampleMDPProj exampleMDPTrans (γ := 4 / 5) (by norm_num) (by norm_num)
          exampleMDPReward π x) ↔
      π = exampleOptPolicy := by
  constructor
  · intro hopt; by_contra hne
    obtain ⟨x₀, hx₀⟩ : ∃ x : Fin 2, π x ≠ exampleOptPolicy x := by
      by_contra hsame; push Not at hsame; exact hne (Policy.ext (funext hsame))
    let vπ := policyValue exampleMDPProj exampleMDPTrans (γ := 4 / 5) (by norm_num) (by norm_num)
      exampleMDPReward π
    have hπ_le : vπ ≤ exampleOptVal := by
      change vπ ≤ ![-67 / 11, -271 / 33]; rw [← exampleMDP_optValue_eq]
      exact policyValue_le_optValue _ _ (γ := 4 / 5) (by norm_num) (by norm_num) _ π
    have hstrict : policyBellmanOp exampleMDPProj exampleMDPTrans exampleMDPReward (4 / 5) π
        exampleOptVal x₀ < exampleOptVal x₀ := by
      rw [policyBellmanOp_apply]
      have hpair : π x₀ = (x₀, (π x₀).2) := Prod.ext (π.proj_coe x₀) rfl
      rw [hpair]; exact bellmanActionVal_exampleOptVal_lt (by rwa [← hpair])
    have hlt_x0 : vπ x₀ < policyValue exampleMDPProj exampleMDPTrans (γ := 4 / 5)
        (by norm_num) (by norm_num) exampleMDPReward exampleOptPolicy x₀ :=
      calc vπ x₀
          = policyBellmanOp _ _ _ (4 / 5) π vπ x₀ := congr_fun
            (policyBellmanOp_policyValue _ _ (γ := 4 / 5) (by norm_num) (by norm_num) _ π).symm x₀
        _ ≤ policyBellmanOp _ _ _ (4 / 5) π exampleOptVal x₀ :=
            policyBellmanOp_mono _ _ _ (γ := 4 / 5) (by norm_num) π hπ_le x₀
        _ < exampleOptVal x₀ := hstrict
        _ = _ := by rw [exampleMDP_policyValue_optPolicy]; rfl
    exact absurd (hopt exampleOptPolicy x₀) (not_le_of_gt hlt_x0)
  · rintro rfl π' x; rw [exampleMDP_policyValue_optPolicy, ← exampleMDP_optValue_eq]
    exact policyValue_le_optValue _ _ (γ := 4 / 5) (by norm_num) (by norm_num) _ π' x

end NumericalExampleMDP

end Papers.arxiv_2604_20433

end
