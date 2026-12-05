module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhojan A. Rodriguez-Gil, César A. Uribe,
   "Training Dynamics and Induced Preconditioning of ReLU Policy Gradient for Scalar LQR",
   arXiv:2604.22138 (v2), https://arxiv.org/abs/2604.22138. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2604_22138.GaussianConcentration

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Backbone Neuron Counts, Bad-Set Mass Concentration, and Good Initialization Event

This module formalizes Section 4 (`\label{section_weights_level}`), Eq. `\label{eq_bad_sets}`,
Eq. `\label{eq_backbone}`, Eq. `\label{eq_good_event}`, and Lemma 3 (`\label{lemma_initialization}`)
of Jhojan A. Rodriguez-Gil and César A. Uribe,
*Training Dynamics and Induced Preconditioning of ReLU Policy Gradient for Scalar LQR*
(`arXiv:2604.22138v2`, `main.tex`, up to `\end{document}`), proved
entirely under standard Lean axioms:

- Backbone neuron sets (Eq. `\label{eq_backbone}`, `prob_backbonePosSet_card_ge`,
  `prob_backboneNegSet_card_ge`): linear-fraction cardinality lower bounds for the positive and
  negative backbone neuron sets `backbonePosSet` ($\mathcal{C}_1$) and `backboneNegSet`
  ($\mathcal{C}_2$).
- Bad-set masses (Eq. `\label{eq_bad_sets}`, `expectedBadMassW_pos`, `expectedBadMassV_pos`,
  `integral_initBadMassW_eq`, `integral_initBadMassV_eq`, `prob_badMass_le`): positivity,
  expectation identities, and concentration bounds for the potentially problematic neuron masses
  `initBadMassW` ($\mathcal{M}_w$) and `initBadMassV` ($\mathcal{M}_v$) (defined in `Basic.lean`).
- Lemma 3 (`\label{lemma_initialization}`, Eq. `\label{eq_good_event}`): the good initialization
  event `goodInitEvent` ($\mathcal{E}_m$) for the residual controller with baseline gain `K₀` and
  its high-probability union bound `prob_goodInitEvent_ge`.

## Main declarations

- `Papers.«arxiv-2604.22138».backbonePosSet`,
  `Papers.«arxiv-2604.22138».backboneNegSet`,
  `Papers.«arxiv-2604.22138».backboneProb`,
  `Papers.«arxiv-2604.22138».prob_backbonePosSet_card_ge`,
  `Papers.«arxiv-2604.22138».prob_backboneNegSet_card_ge`.
- `Papers.«arxiv-2604.22138».expectedBadMassW`,
  `Papers.«arxiv-2604.22138».expectedBadMassW_pos`,
  `Papers.«arxiv-2604.22138».expectedBadMassV`,
  `Papers.«arxiv-2604.22138».expectedBadMassV_pos`,
  `Papers.«arxiv-2604.22138».integral_initBadMassW_eq`,
  `Papers.«arxiv-2604.22138».integral_initBadMassV_eq`,
  `Papers.«arxiv-2604.22138».prob_badMass_le`
  (using `initSmallWSet`, `initLargeVSet`, `initBadMassW`, and `initBadMassV` from `Basic.lean`).
- `Papers.«arxiv-2604.22138».goodInitEvent`,
  `Papers.«arxiv-2604.22138».prob_goodInitEvent_ge`.

## Source correspondence

- `main.tex` (Section 4 `\label{section_weights_level}`):
  - Eq. `\label{eq_backbone}` and Lemma 3 `\label{lemma_initialization}` (backbone counts):
    `backbonePosSet`, `backboneNegSet`, `backboneProb`, `prob_backbonePosSet_card_ge`,
    `prob_backboneNegSet_card_ge`.
  - Eq. `\label{eq_bad_sets}` and Lemma 3 `\label{lemma_initialization}` (bad-set masses;
    `initSmallWSet`, `initLargeVSet`, `initBadMassW`, `initBadMassV` come from `Basic.lean`):
    `expectedBadMassW`, `expectedBadMassW_pos`, `expectedBadMassV`, `expectedBadMassV_pos`,
    `integral_initBadMassW_eq`, `integral_initBadMassV_eq`, `prob_badMass_le`.
  - Eq. `\label{eq_good_event}` and Lemma 3 `\label{lemma_initialization}` (good initialization
    event `\mathcal{E}_m`): `goodInitEvent`, `prob_goodInitEvent_ge`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped ENNReal NNReal BigOperators ProbabilityTheory

namespace Papers.arxiv_2604_22138

/-! ### Section 4 (`eq_backbone`, `lemma_initialization`): Linear-fraction backbone neuron counts -/

/-- Positive-side backbone neuron set
`𝓒₁ = {j | τ / √m ≤ w_{j,0} ≤ W / √m ∧ |v_{j,0}| ≤ V / √m}`. -/
def backbonePosSet {m : ℕ} (w₀ v₀ : Fin m → ℝ) (τ W V : ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦
    τ / Real.sqrt m ≤ w₀ j ∧ w₀ j ≤ W / Real.sqrt m ∧ |v₀ j| ≤ V / Real.sqrt m

/-- Defining formula for `backbonePosSet`. -/
theorem backbonePosSet_def {m : ℕ} (w₀ v₀ : Fin m → ℝ) (τ W V : ℝ) :
    backbonePosSet w₀ v₀ τ W V =
      Finset.univ.filter fun j ↦
        τ / Real.sqrt m ≤ w₀ j ∧ w₀ j ≤ W / Real.sqrt m ∧ |v₀ j| ≤ V / Real.sqrt m := rfl

/-- Membership characterization for `backbonePosSet`. -/
@[simp, grind =]
theorem mem_backbonePosSet {m : ℕ} (w₀ v₀ : Fin m → ℝ) (τ W V : ℝ) (j : Fin m) :
    j ∈ backbonePosSet w₀ v₀ τ W V ↔
      τ / Real.sqrt m ≤ w₀ j ∧ w₀ j ≤ W / Real.sqrt m ∧ |v₀ j| ≤ V / Real.sqrt m := by
  simp [backbonePosSet]

/-- Negative-side backbone neuron set
`𝓒₂ = {j | -W / √m ≤ w_{j,0} ≤ -τ / √m ∧ |v_{j,0}| ≤ V / √m}`. -/
def backboneNegSet {m : ℕ} (w₀ v₀ : Fin m → ℝ) (τ W V : ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦
    -W / Real.sqrt m ≤ w₀ j ∧ w₀ j ≤ -τ / Real.sqrt m ∧ |v₀ j| ≤ V / Real.sqrt m

/-- Defining formula for `backboneNegSet`. -/
theorem backboneNegSet_def {m : ℕ} (w₀ v₀ : Fin m → ℝ) (τ W V : ℝ) :
    backboneNegSet w₀ v₀ τ W V =
      Finset.univ.filter fun j ↦
        -W / Real.sqrt m ≤ w₀ j ∧ w₀ j ≤ -τ / Real.sqrt m ∧ |v₀ j| ≤ V / Real.sqrt m := rfl

/-- Membership characterization for `backboneNegSet`. -/
@[simp, grind =]
theorem mem_backboneNegSet {m : ℕ} (w₀ v₀ : Fin m → ℝ) (τ W V : ℝ) (j : Fin m) :
    j ∈ backboneNegSet w₀ v₀ τ W V ↔
      -W / Real.sqrt m ≤ w₀ j ∧ w₀ j ≤ -τ / Real.sqrt m ∧ |v₀ j| ≤ V / Real.sqrt m := by
  simp [backboneNegSet]

/-- Single-neuron probability `p = (Φ(W / √β) - Φ(τ / √β)) * (2 Φ(V / √α) - 1)` of falling in
either `backbonePosSet` or `backboneNegSet`. -/
def backboneProb (α β τ W V : ℝ) : ℝ :=
  (stdGaussianCDF (W / Real.sqrt β) - stdGaussianCDF (τ / Real.sqrt β)) *
    (2 * stdGaussianCDF (V / Real.sqrt α) - 1)

/-- Defining formula for `backboneProb`. -/
theorem backboneProb_def (α β τ W V : ℝ) :
    backboneProb α β τ W V =
      (stdGaussianCDF (W / Real.sqrt β) - stdGaussianCDF (τ / Real.sqrt β)) *
        (2 * stdGaussianCDF (V / Real.sqrt α) - 1) := rfl

/-- Positivity of `backboneProb α β τ W V` when `0 < α`, `0 < β`, `τ < W`, and `0 < V`. -/
theorem backboneProb_pos {α β τ W V : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hτW : τ < W) (hV : 0 < V) :
    0 < backboneProb α β τ W V := by
  rw [backboneProb_def]
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hsα : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have h1 : stdGaussianCDF (τ / Real.sqrt β) < stdGaussianCDF (W / Real.sqrt β) :=
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
      (div_lt_div_of_pos_right hτW hsβ)
  have h0 : stdGaussianCDF 0 = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have h2 : 1 / 2 < stdGaussianCDF (V / Real.sqrt α) := by
    rw [← h0]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (div_pos hV hsα)
  exact mul_pos (sub_pos.mpr h1) (by linarith)

private lemma measureReal_Icc_gaussianReal_zero_one {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 1).real (Icc a b) = stdGaussianCDF b - stdGaussianCDF a := by
  have h := TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one
    (m := 0) (v := 1) one_ne_zero hab Ioo_subset_Icc_self Subset.rfl
  simpa [stdGaussianCDF_def] using h

private lemma chernoff_bernoulli_card_ge {c p : ℝ} (hc : 0 < c) (hcp : c < p) :
    ∃ C₃ > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {m : ℕ} {α β : ℝ} {w₀ v₀ : Fin m → Ω → ℝ}, IsGaussianInit P α β w₀ v₀ →
      ∀ {S : Set (ℝ × ℝ)} [DecidablePred (· ∈ S)], MeasurableSet S →
        ((gaussianReal 0 1).prod (gaussianReal 0 1)).real S = p →
        1 - Real.exp (-C₃ * m) ≤
          P.real {ω | c * m ≤
            ((Finset.univ.filter fun j : Fin m ↦
              (stdW β w₀ j ω, stdV α v₀ j ω) ∈ S).card : ℝ)} := by
  let t : ℝ := (p - c) / (2 * c)
  have ht_pos : 0 < t := div_pos (sub_pos.mpr hcp) (by positivity)
  let C₃ : ℝ := t * (p - c) / (2 * (1 + t))
  refine ⟨C₃, by positivity, fun {Ω} _ {P} _ {m} {α β} {w₀ v₀} hinit {S} _ hS hp ↦ ?_⟩
  let γ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let φ : ℝ × ℝ → ℝ := fun q ↦ if q ∈ S then (-1 : ℝ) else 0
  have hφ_meas : Measurable φ := Measurable.ite hS measurable_const measurable_const
  have hind : iIndepFun (fun j ω ↦ φ (stdW β w₀ j ω, stdV α v₀ j ω)) P :=
    iIndepFun_stdPair_comp hinit (fun _ ↦ hφ_meas)
  have hlaw : ∀ j : Fin m, HasLaw (fun ω ↦ φ (stdW β w₀ j ω, stdV α v₀ j ω)) (γ₂.map φ) P :=
    fun j ↦ HasLaw.comp ⟨hφ_meas.aemeasurable, rfl⟩ (hasLaw_stdPair hinit j)
  have hmeas : ∀ j : Fin m, AEMeasurable (fun ω ↦ φ (stdW β w₀ j ω, stdV α v₀ j ω)) P :=
    fun j ↦ (hlaw j).aemeasurable
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (γ₂.map φ) := by
    refine (integrable_const (Real.exp t)).mono' (by fun_prop) ?_
    rw [ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)]
    refine Filter.Eventually.of_forall fun q ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    dsimp [φ]
    split_ifs <;> linarith
  have hmgf_val : mgf id (γ₂.map φ) t = 1 - p * (1 - Real.exp (-t)) := by
    rw [mgf_id_map (by fun_prop), mgf]
    have hint_f : Integrable (fun q : ℝ × ℝ ↦ Real.exp (t * φ q)) γ₂ := by
      refine (integrable_const (Real.exp t)).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      dsimp [φ]
      split_ifs <;> linarith
    rw [← integral_add_compl hS hint_f]
    have h1 : (∫ q in S, Real.exp (t * φ q) ∂γ₂) = p * Real.exp (-t) := by
      have hcongr : Set.EqOn (fun q : ℝ × ℝ ↦ Real.exp (t * φ q)) (fun _ ↦ Real.exp (-t)) S := by
        intro q hq
        simp [φ, hq]
      rw [setIntegral_congr_fun hS hcongr, setIntegral_const, smul_eq_mul, hp]
    have h2 : (∫ q in Sᶜ, Real.exp (t * φ q) ∂γ₂) = 1 - p := by
      have hcongr : Set.EqOn (fun q : ℝ × ℝ ↦ Real.exp (t * φ q)) (fun _ ↦ (1 : ℝ)) Sᶜ :=
        fun q hq ↦ by simp [φ, show q ∉ S from hq]
      rw [setIntegral_congr_fun hS.compl hcongr, setIntegral_const, smul_eq_mul, mul_one,
        probReal_compl_eq_one_sub hS, hp]
    rw [h1, h2]
    ring
  have hr : Real.exp (-t * (-c)) * mgf id (γ₂.map φ) t ≤ Real.exp (-C₃) := by
    rw [hmgf_val]
    have hp0 : 0 ≤ p := hc.trans hcp |>.le
    have hexp_inv : Real.exp (-t) ≤ (1 + t)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp t])
    have hsub : t / (1 + t) ≤ 1 - Real.exp (-t) := by
      have : 1 - (1 + t)⁻¹ = t / (1 + t) := by
        field_simp [show (1 + t) ≠ 0 by positivity]
        ring
      linarith
    have h1p : 1 - p * (1 - Real.exp (-t)) ≤ Real.exp (-p * (t / (1 + t))) := by
      calc
        1 - p * (1 - Real.exp (-t)) ≤ Real.exp (-p * (1 - Real.exp (-t))) := by
              linarith [Real.add_one_le_exp (-p * (1 - Real.exp (-t)))]
        _ ≤ Real.exp (-p * (t / (1 + t))) := by
              refine Real.exp_le_exp.mpr ?_
              nlinarith
    calc
      Real.exp (-t * (-c)) * (1 - p * (1 - Real.exp (-t)))
          ≤ Real.exp (t * c) * Real.exp (-p * (t / (1 + t))) := by
            rw [show -t * (-c) = t * c by ring]
            exact mul_le_mul_of_nonneg_left h1p (Real.exp_nonneg _)
      _ = Real.exp (t * c - p * (t / (1 + t))) := by
            rw [← Real.exp_add]
            congr 1
            ring
      _ ≤ Real.exp (-C₃) := by
            refine Real.exp_le_exp.mpr ?_
            have h1t_ne : (1 + t) ≠ 0 := by positivity
            have hc_ne : (2 * c) ≠ 0 := by positivity
            have hid : t * c - p * (t / (1 + t)) = -C₃ := by
              dsimp [C₃, t]
              field_simp [h1t_ne, hc_ne]
              ring
            linarith
  have hch := chernoff_iid_sum hind hmeas hlaw ht_pos.le hint_exp hr
  let A : Set Ω := {ω | c * m ≤
    ((Finset.univ.filter fun j : Fin m ↦ (stdW β w₀ j ω, stdV α v₀ j ω) ∈ S).card : ℝ)}
  have hA_compl : Aᶜ ⊆ {ω | (-c) * m ≤ ∑ j : Fin m, φ (stdW β w₀ j ω, stdV α v₀ j ω)} := by
    intro ω hω
    change ¬ (c * (m : ℝ) ≤
      ((Finset.univ.filter fun j : Fin m ↦ (stdW β w₀ j ω, stdV α v₀ j ω) ∈ S).card : ℝ)) at hω
    have hlt := not_le.mp hω
    have hsum : ∑ j : Fin m, φ (stdW β w₀ j ω, stdV α v₀ j ω) =
        -((Finset.univ.filter fun j : Fin m ↦
          (stdW β w₀ j ω, stdV α v₀ j ω) ∈ S).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      simp only [φ, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ← Finset.sum_neg_distrib, neg_ite,
        neg_zero]
    change (-c) * (m : ℝ) ≤ ∑ j : Fin m, φ (stdW β w₀ j ω, stdV α v₀ j ω)
    rw [hsum]
    linarith
  have hA_null : NullMeasurableSet A P := by
    have hae : AEMeasurable (fun ω ↦ fun j : Fin m ↦ (stdW β w₀ j ω, stdV α v₀ j ω)) P :=
      aemeasurable_pi_iff.mpr fun j ↦
        ((hasLaw_stdW hinit j).aemeasurable).prodMk ((hasLaw_stdV hinit j).aemeasurable)
    have hmeas_card : Measurable fun z : Fin m → ℝ × ℝ ↦
        ((Finset.univ.filter fun j : Fin m ↦ z j ∈ S).card : ℝ) := by
      have hcard_eq : (fun z : Fin m → ℝ × ℝ ↦
          ((Finset.univ.filter fun j : Fin m ↦ z j ∈ S).card : ℝ)) =
          fun z ↦ ∑ j : Fin m, if z j ∈ S then (1 : ℝ) else 0 := by
        ext z
        rw [Finset.card_filter, Nat.cast_sum]
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [hcard_eq]
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      exact Measurable.ite ((measurable_pi_apply j) hS) measurable_const measurable_const
    exact (hmeas_card.comp_aemeasurable hae).nullMeasurable measurableSet_Ici
  have hexp_m : (Real.exp (-C₃)) ^ m = Real.exp (-C₃ * m) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hcompl_le : P.real Aᶜ ≤ Real.exp (-C₃ * m) := by
    refine (measureReal_mono hA_compl).trans ?_
    simpa [hexp_m] using hch
  rw [probReal_compl_eq_one_sub₀ hA_null] at hcompl_le
  dsimp only [A] at hcompl_le
  linarith

/-- **Lemma 3 (`lemma_initialization`, `eq_backbone`), positive backbone**: for `0 < α, β`,
`τ < W`, `0 < V`, and `0 < c < backboneProb α β τ W V`, there exists `C₃ > 0` such that for all
`m ≥ 1`, `1 - Real.exp (-C₃ * m) ≤ P.real {ω | c * m ≤ ((backbonePosSet ...).card : ℝ)}`. -/
theorem prob_backbonePosSet_card_ge {α β τ W V c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hτW : τ < W) (hV : 0 < V)
    (hc : 0 < c) (hc_lt : c < backboneProb α β τ W V) :
    ∃ C₃ > 0, ∀ (m : ℕ), 1 ≤ m →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {w₀ v₀ : Fin m → Ω → ℝ}, IsGaussianInit P α β w₀ v₀ →
        1 - Real.exp (-C₃ * m) ≤
          P.real {ω | c * m ≤
            ((backbonePosSet (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) τ W V).card : ℝ)} := by
  obtain ⟨C₃, hC₃, hbound⟩ := chernoff_bernoulli_card_ge hc hc_lt
  refine ⟨C₃, hC₃, fun m hm {Ω} _ {P} _ {w₀ v₀} hinit ↦ ?_⟩
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.one_pos hm
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_real
  have hsβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hsα_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  let S : Set (ℝ × ℝ) :=
    Icc (τ / Real.sqrt β) (W / Real.sqrt β) ×ˢ Icc (-(V / Real.sqrt α)) (V / Real.sqrt α)
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hS_prob : ((gaussianReal 0 1).prod (gaussianReal 0 1)).real S = backboneProb α β τ W V := by
    dsimp [S]
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def,
      measureReal_Icc_gaussianReal_zero_one (div_le_div_of_nonneg_right hτW.le hsβ_pos.le),
      measureReal_Icc_gaussianReal_zero_one (by have := div_nonneg hV.le hsα_pos.le; linarith),
      stdGaussianCDF_neg, backboneProb_def]
    ring
  have hset_eq : (fun ω ↦ (backbonePosSet (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) τ W V).card) =
      fun ω ↦ (Finset.univ.filter fun j : Fin m ↦ (stdW β w₀ j ω, stdV α v₀ j ω) ∈ S).card := by
    ext ω
    congr 1
    ext j
    simp only [mem_backbonePosSet, Finset.mem_filter, Finset.mem_univ, true_and, S, mem_prod,
      mem_Icc, abs_le]
    rw [w₀_eq_mul_stdW hβ hm_pos w₀ j ω, v₀_eq_mul_stdV hα hm_pos v₀ j ω,
      Real.sqrt_div hβ.le m, Real.sqrt_div hα.le m, div_mul_eq_mul_div, div_mul_eq_mul_div]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have h1' : τ ≤ Real.sqrt β * stdW β w₀ j ω := (div_le_div_iff_of_pos_right hsm_pos).mp h1
      have h2' : Real.sqrt β * stdW β w₀ j ω ≤ W := (div_le_div_iff_of_pos_right hsm_pos).mp h2
      have h3' : -V ≤ Real.sqrt α * stdV α v₀ j ω := by
        rw [← neg_div] at h3
        exact (div_le_div_iff_of_pos_right hsm_pos).mp h3
      have h4' : Real.sqrt α * stdV α v₀ j ω ≤ V := (div_le_div_iff_of_pos_right hsm_pos).mp h4
      refine ⟨⟨(div_le_iff₀' hsβ_pos).mpr h1', (le_div_iff₀' hsβ_pos).mpr h2'⟩, ⟨?_, ?_⟩⟩
      · rw [← neg_div, div_le_iff₀' hsα_pos]
        linarith
      · exact (le_div_iff₀' hsα_pos).mpr h4'
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      have h1' : τ ≤ Real.sqrt β * stdW β w₀ j ω := (div_le_iff₀' hsβ_pos).mp h1
      have h2' : Real.sqrt β * stdW β w₀ j ω ≤ W := (le_div_iff₀' hsβ_pos).mp h2
      have h3' : -V ≤ Real.sqrt α * stdV α v₀ j ω := by
        rw [← neg_div, div_le_iff₀' hsα_pos] at h3
        linarith
      have h4' : Real.sqrt α * stdV α v₀ j ω ≤ V := (le_div_iff₀' hsα_pos).mp h4
      rw [← neg_div]
      exact ⟨(div_le_div_iff_of_pos_right hsm_pos).mpr h1',
        (div_le_div_iff_of_pos_right hsm_pos).mpr h2',
        (div_le_div_iff_of_pos_right hsm_pos).mpr h3',
        (div_le_div_iff_of_pos_right hsm_pos).mpr h4'⟩
  have hevent : {ω | c * m ≤
      ((backbonePosSet (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) τ W V).card : ℝ)} =
      {ω | c * m ≤
        ((Finset.univ.filter fun j : Fin m ↦ (stdW β w₀ j ω, stdV α v₀ j ω) ∈ S).card : ℝ)} := by
    ext ω
    have hcard : ((backbonePosSet (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) τ W V).card : ℝ) =
        ((Finset.univ.filter fun j : Fin m ↦ (stdW β w₀ j ω, stdV α v₀ j ω) ∈ S).card : ℝ) :=
      congrArg Nat.cast (congrFun hset_eq ω)
    simp only [Set.mem_ofPred_eq, hcard]
  rw [hevent]
  convert hbound hinit hS_meas hS_prob

/-- **Lemma 3 (`lemma_initialization`, `eq_backbone`), negative backbone**: for `0 < α, β`,
`τ < W`, `0 < V`, and `0 < c < backboneProb α β τ W V`, there exists `C₃ > 0` such that for all
`m ≥ 1`, `1 - Real.exp (-C₃ * m) ≤ P.real {ω | c * m ≤ ((backboneNegSet ...).card : ℝ)}`. -/
theorem prob_backboneNegSet_card_ge {α β τ W V c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hτW : τ < W) (hV : 0 < V)
    (hc : 0 < c) (hc_lt : c < backboneProb α β τ W V) :
    ∃ C₃ > 0, ∀ (m : ℕ), 1 ≤ m →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {w₀ v₀ : Fin m → Ω → ℝ}, IsGaussianInit P α β w₀ v₀ →
        1 - Real.exp (-C₃ * m) ≤
          P.real {ω | c * m ≤
            ((backboneNegSet (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) τ W V).card : ℝ)} := by
  obtain ⟨C₃, hC₃, hbound⟩ := chernoff_bernoulli_card_ge hc hc_lt
  refine ⟨C₃, hC₃, fun m hm {Ω} _ {P} _ {w₀ v₀} hinit ↦ ?_⟩
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.one_pos hm
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_real
  have hsβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hsα_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  let S : Set (ℝ × ℝ) :=
    Icc (-W / Real.sqrt β) (-τ / Real.sqrt β) ×ˢ Icc (-(V / Real.sqrt α)) (V / Real.sqrt α)
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hS_prob : ((gaussianReal 0 1).prod (gaussianReal 0 1)).real S = backboneProb α β τ W V := by
    dsimp [S]
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def,
      measureReal_Icc_gaussianReal_zero_one
        (div_le_div_of_nonneg_right (neg_le_neg hτW.le) hsβ_pos.le),
      measureReal_Icc_gaussianReal_zero_one (by have := div_nonneg hV.le hsα_pos.le; linarith),
      neg_div, neg_div, stdGaussianCDF_neg, stdGaussianCDF_neg, stdGaussianCDF_neg,
      backboneProb_def]
    ring
  have hset_eq : (fun ω ↦ (backboneNegSet (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) τ W V).card) =
      fun ω ↦ (Finset.univ.filter fun j : Fin m ↦ (stdW β w₀ j ω, stdV α v₀ j ω) ∈ S).card := by
    ext ω
    congr 1
    ext j
    simp only [mem_backboneNegSet, Finset.mem_filter, Finset.mem_univ, true_and, S, mem_prod,
      mem_Icc, abs_le]
    rw [w₀_eq_mul_stdW hβ hm_pos w₀ j ω, v₀_eq_mul_stdV hα hm_pos v₀ j ω,
      Real.sqrt_div hβ.le m, Real.sqrt_div hα.le m, div_mul_eq_mul_div, div_mul_eq_mul_div]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have h1' : -W ≤ Real.sqrt β * stdW β w₀ j ω := (div_le_div_iff_of_pos_right hsm_pos).mp h1
      have h2' : Real.sqrt β * stdW β w₀ j ω ≤ -τ := (div_le_div_iff_of_pos_right hsm_pos).mp h2
      have h3' : -V ≤ Real.sqrt α * stdV α v₀ j ω := by
        rw [← neg_div] at h3
        exact (div_le_div_iff_of_pos_right hsm_pos).mp h3
      have h4' : Real.sqrt α * stdV α v₀ j ω ≤ V := (div_le_div_iff_of_pos_right hsm_pos).mp h4
      refine ⟨⟨(div_le_iff₀' hsβ_pos).mpr h1', (le_div_iff₀' hsβ_pos).mpr h2'⟩, ⟨?_, ?_⟩⟩
      · rw [← neg_div, div_le_iff₀' hsα_pos]
        linarith
      · exact (le_div_iff₀' hsα_pos).mpr h4'
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      have h1' : -W ≤ Real.sqrt β * stdW β w₀ j ω := (div_le_iff₀' hsβ_pos).mp h1
      have h2' : Real.sqrt β * stdW β w₀ j ω ≤ -τ := (le_div_iff₀' hsβ_pos).mp h2
      have h3' : -V ≤ Real.sqrt α * stdV α v₀ j ω := by
        rw [← neg_div, div_le_iff₀' hsα_pos] at h3
        linarith
      have h4' : Real.sqrt α * stdV α v₀ j ω ≤ V := (le_div_iff₀' hsα_pos).mp h4
      rw [← neg_div]
      exact ⟨(div_le_div_iff_of_pos_right hsm_pos).mpr h1',
        (div_le_div_iff_of_pos_right hsm_pos).mpr h2',
        (div_le_div_iff_of_pos_right hsm_pos).mpr h3',
        (div_le_div_iff_of_pos_right hsm_pos).mpr h4'⟩
  have hevent : {ω | c * m ≤
      ((backboneNegSet (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) τ W V).card : ℝ)} =
      {ω | c * m ≤
        ((Finset.univ.filter fun j : Fin m ↦ (stdW β w₀ j ω, stdV α v₀ j ω) ∈ S).card : ℝ)} := by
    ext ω
    have hcard : ((backboneNegSet (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) τ W V).card : ℝ) =
        ((Finset.univ.filter fun j : Fin m ↦ (stdW β w₀ j ω, stdV α v₀ j ω) ∈ S).card : ℝ) :=
      congrArg Nat.cast (congrFun hset_eq ω)
    simp only [Set.mem_ofPred_eq, hcard]
  rw [hevent]
  convert hbound hinit hS_meas hS_prob

/-! ### Section 4 (`eq_bad_sets`, `lemma_initialization`): Bad-set mass expectations and bounds -/

/-- Expected small-`w` bad-set mass `𝔼[𝓜_w]` under standard Gaussian coordinates. -/
def expectedBadMassW (α β τ_w : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, (if |p.1| ≤ τ_w / Real.sqrt β then β * p.1 ^ 2 + α * p.2 ^ 2 else 0)
    ∂((gaussianReal 0 1).prod (gaussianReal 0 1))

/-- Defining formula for `expectedBadMassW`. -/
theorem expectedBadMassW_def (α β τ_w : ℝ) :
    expectedBadMassW α β τ_w =
      ∫ p : ℝ × ℝ, (if |p.1| ≤ τ_w / Real.sqrt β then β * p.1 ^ 2 + α * p.2 ^ 2 else 0)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := rfl

/-- Nonnegativity of `expectedBadMassW` when `0 ≤ α` and `0 ≤ β`. -/
theorem expectedBadMassW_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (τ_w : ℝ) :
    0 ≤ expectedBadMassW α β τ_w := by
  rw [expectedBadMassW_def]
  refine integral_nonneg fun p ↦ ?_
  split_ifs <;> positivity

/-- Expected large-`v` bad-set mass `𝔼[𝓜_v]` under standard Gaussian coordinates. -/
def expectedBadMassV (α β V : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, (if V / Real.sqrt α < |p.2| then β * p.1 ^ 2 + α * p.2 ^ 2 else 0)
    ∂((gaussianReal 0 1).prod (gaussianReal 0 1))

/-- Defining formula for `expectedBadMassV`. -/
theorem expectedBadMassV_def (α β V : ℝ) :
    expectedBadMassV α β V =
      ∫ p : ℝ × ℝ, (if V / Real.sqrt α < |p.2| then β * p.1 ^ 2 + α * p.2 ^ 2 else 0)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := rfl

/-- Nonnegativity of `expectedBadMassV` when `0 ≤ α` and `0 ≤ β`. -/
theorem expectedBadMassV_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (V : ℝ) :
    0 ≤ expectedBadMassV α β V := by
  rw [expectedBadMassV_def]
  refine integral_nonneg fun p ↦ ?_
  split_ifs <;> positivity

private lemma integrable_weighted_sq_prod {α β : ℝ} :
    Integrable (fun p : ℝ × ℝ ↦ β * p.1 ^ 2 + α * p.2 ^ 2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) γ :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have h1 : Integrable (fun p : ℝ × ℝ ↦ β * p.1 ^ 2) (γ.prod γ) :=
    (hsq.const_mul β).comp_fst (ν := γ)
  have h2 : Integrable (fun p : ℝ × ℝ ↦ α * p.2 ^ 2) (γ.prod γ) :=
    (hsq.const_mul α).comp_snd (μ := γ)
  exact h1.add h2

private lemma integral_ite_weighted_sq_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {P : ℝ × ℝ → Prop} [DecidablePred P] (hP : MeasurableSet {p | P p})
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hS_pos : 0 < ((gaussianReal 0 1).prod (gaussianReal 0 1)).real S)
    (hSP : ∀ p ∈ S, P p ∧ 1 ≤ p.2) :
    0 < ∫ p : ℝ × ℝ, (if P p then β * p.1 ^ 2 + α * p.2 ^ 2 else 0)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let γ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hf_int : Integrable (fun p : ℝ × ℝ ↦ if P p then β * p.1 ^ 2 + α * p.2 ^ 2 else 0) γ₂ := by
    refine (integrable_weighted_sq_prod (α := α) (β := β)).mono'
      (Measurable.ite hP (by fun_prop) measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    split_ifs <;> [rw [abs_of_nonneg (by positivity)]; (rw [abs_zero]; positivity)]
  have hle : S.indicator (fun _ : ℝ × ℝ ↦ α) ≤
      fun p : ℝ × ℝ ↦ if P p then β * p.1 ^ 2 + α * p.2 ^ 2 else 0 := fun p ↦ by
    dsimp only
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp]
      obtain ⟨hPp, hp2⟩ := hSP p hp
      have hp2_sq : 1 ≤ p.2 ^ 2 := by nlinarith
      split_ifs
      nlinarith [sq_nonneg p.1]
    · rw [Set.indicator_of_notMem hp]
      split_ifs <;> positivity
  have hmono := integral_mono ((integrable_const α).indicator hS) hf_int hle
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul] at hmono
  exact (mul_pos hS_pos hα).trans_le hmono

/-- Positivity of `expectedBadMassW α β τ_w` when `0 < α`, `0 < β`, and `0 < τ_w`. -/
theorem expectedBadMassW_pos {α β τ_w : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ_w) :
    0 < expectedBadMassW α β τ_w := by
  rw [expectedBadMassW_def]
  have hc : 0 < τ_w / Real.sqrt β := div_pos hτ (Real.sqrt_pos.mpr hβ)
  refine integral_ite_weighted_sq_pos hα hβ
    (measurableSet_le (by fun_prop) measurable_const)
    (S := Icc (-(τ_w / Real.sqrt β)) (τ_w / Real.sqrt β) ×ˢ Ici (1 : ℝ))
    (measurableSet_Icc.prod measurableSet_Ici) ?_ fun p hp ↦ ⟨abs_le.mpr hp.1, hp.2⟩
  rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    measureReal_Icc_gaussianReal_zero_one (by linarith),
    TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf 0 one_ne_zero 1]
  exact mul_pos
    (sub_pos.mpr (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith)))
    (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _)

/-- Positivity of `expectedBadMassV α β V` when `0 < α`, `0 < β`, and `0 ≤ V`. -/
theorem expectedBadMassV_pos {α β V : ℝ} (hα : 0 < α) (hβ : 0 < β) (hV : 0 ≤ V) :
    0 < expectedBadMassV α β V := by
  rw [expectedBadMassV_def]
  have hc : 0 ≤ V / Real.sqrt α := div_nonneg hV (Real.sqrt_nonneg α)
  refine integral_ite_weighted_sq_pos hα hβ
    (measurableSet_lt measurable_const (by fun_prop))
    (S := Set.univ ×ˢ Ioi (V / Real.sqrt α + 1))
    (MeasurableSet.univ.prod measurableSet_Ioi) ?_ fun p hp ↦ ?_
  · rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, probReal_univ, one_mul,
      TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero (V / Real.sqrt α + 1)]
    exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
  · have hp2 : V / Real.sqrt α + 1 < p.2 := hp.2
    exact ⟨by rw [abs_of_pos (by linarith)]; linarith, by linarith⟩

private lemma integrable_finset_sum_helper {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integrable_zero Ω ℝ P
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_helper {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hfa : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have hf' : ∀ i ∈ s, Integrable (f i) P := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add hfa (integrable_finset_sum_helper P s f hf'), ih hf']

private lemma initBadMassW_eq_sum_std {Ω : Type*} {m : ℕ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m) (w₀ v₀ : Fin m → Ω → ℝ) (τ_w : ℝ) (ω : Ω) :
    initBadMassW (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) τ_w =
      ∑ j : Fin m, (1 / (m : ℝ)) *
        (if |stdW β w₀ j ω| ≤ τ_w / Real.sqrt β then
          β * stdW β w₀ j ω ^ 2 + α * stdV α v₀ j ω ^ 2 else 0) := by
  rw [initBadMassW_eq_sum_ite]
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_real
  have hsβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hβm : Real.sqrt (β / m) = Real.sqrt β / Real.sqrt m := Real.sqrt_div hβ.le m
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcond : (|w₀ j ω| ≤ τ_w / Real.sqrt m) ↔ (|stdW β w₀ j ω| ≤ τ_w / Real.sqrt β) := by
    rw [w₀_eq_mul_stdW hβ hm w₀ j ω, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (div_pos hβ hm_real)),
      hβm]
    calc
      Real.sqrt β / Real.sqrt m * |stdW β w₀ j ω| ≤ τ_w / Real.sqrt m
          ↔ Real.sqrt β * |stdW β w₀ j ω| ≤ τ_w := by
            rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hsm_pos]
      _ ↔ |stdW β w₀ j ω| ≤ τ_w / Real.sqrt β := (le_div_iff₀' hsβ_pos).symm
  by_cases h : |w₀ j ω| ≤ τ_w / Real.sqrt m
  · simp only [h, hcond.mp h, ↓reduceIte]
    rw [w₀_eq_mul_stdW hβ hm w₀ j ω, v₀_eq_mul_stdV hα hm v₀ j ω,
      mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  · simp only [h, mt hcond.mpr h, ↓reduceIte, mul_zero]

private lemma initBadMassV_eq_sum_std {Ω : Type*} {m : ℕ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m) (w₀ v₀ : Fin m → Ω → ℝ) (V : ℝ) (ω : Ω) :
    initBadMassV (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) V =
      ∑ j : Fin m, (1 / (m : ℝ)) *
        (if V / Real.sqrt α < |stdV α v₀ j ω| then
          β * stdW β w₀ j ω ^ 2 + α * stdV α v₀ j ω ^ 2 else 0) := by
  rw [initBadMassV_eq_sum_ite]
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_real
  have hsα_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hαm : Real.sqrt (α / m) = Real.sqrt α / Real.sqrt m := Real.sqrt_div hα.le m
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcond : (V / Real.sqrt m < |v₀ j ω|) ↔ (V / Real.sqrt α < |stdV α v₀ j ω|) := by
    rw [v₀_eq_mul_stdV hα hm v₀ j ω, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (div_pos hα hm_real)),
      hαm]
    calc
      V / Real.sqrt m < Real.sqrt α / Real.sqrt m * |stdV α v₀ j ω|
          ↔ V < Real.sqrt α * |stdV α v₀ j ω| := by
            rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hsm_pos]
      _ ↔ V / Real.sqrt α < |stdV α v₀ j ω| := (div_lt_iff₀' hsα_pos).symm
  by_cases h : V / Real.sqrt m < |v₀ j ω|
  · simp only [h, hcond.mp h, ↓reduceIte]
    rw [w₀_eq_mul_stdW hβ hm w₀ j ω, v₀_eq_mul_stdV hα hm v₀ j ω,
      mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  · simp only [h, mt hcond.mpr h, ↓reduceIte, mul_zero]

/-- Expectation identity `𝔼[𝓜_w] = expectedBadMassW α β τ_w` under `IsGaussianInit`. -/
theorem integral_initBadMassW_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {α β : ℝ} {w₀ v₀ : Fin m → Ω → ℝ}
    (hinit : IsGaussianInit P α β w₀ v₀) (τ_w : ℝ) :
    ∫ ω, initBadMassW (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) τ_w ∂P = expectedBadMassW α β τ_w := by
  rcases hinit with ⟨hα, hβ, hm, hw, hv, hind⟩
  have hinit' : IsGaussianInit P α β w₀ v₀ := ⟨hα, hβ, hm, hw, hv, hind⟩
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let γ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let fw : ℝ × ℝ → ℝ := fun p ↦
    if |p.1| ≤ τ_w / Real.sqrt β then β * p.1 ^ 2 + α * p.2 ^ 2 else 0
  have hfw_meas : Measurable fw :=
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const
  have hfw_int : Integrable fw γ₂ := by
    refine (integrable_weighted_sq_prod (α := α) (β := β)).mono' hfw_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp [fw]
    split_ifs
    · exact (abs_of_nonneg (by positivity)).le
    · rw [abs_zero]
      exact add_nonneg (mul_nonneg hβ.le (sq_nonneg _)) (mul_nonneg hα.le (sq_nonneg _))
  have hcongr : (fun ω ↦ initBadMassW (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) τ_w) =
      fun ω ↦ ∑ j : Fin m, (1 / (m : ℝ)) * fw (stdW β w₀ j ω, stdV α v₀ j ω) := by
    ext ω
    exact initBadMassW_eq_sum_std hα hβ hm w₀ v₀ τ_w ω
  rw [hcongr, integral_finset_sum_helper P Finset.univ
    (fun j ω ↦ (1 / (m : ℝ)) * fw (stdW β w₀ j ω, stdV α v₀ j ω))
    (fun j _ ↦ ((hasLaw_stdPair hinit' j).integrable_comp hfw_int).const_mul _)]
  have hterm : ∀ j : Fin m,
      (∫ ω, (1 / (m : ℝ)) * fw (stdW β w₀ j ω, stdV α v₀ j ω) ∂P) =
        (1 / (m : ℝ)) * expectedBadMassW α β τ_w := by
    intro j
    rw [integral_const_mul, expectedBadMassW_def]
    congr 1
    have hcomp := (hasLaw_stdPair hinit' j).integral_comp hfw_meas.aestronglyMeasurable
    simpa [Function.comp_def, γ₂, fw] using hcomp
  simp_rw [hterm]
  simp [hm_real.ne']

/-- Expectation identity `𝔼[𝓜_v] = expectedBadMassV α β V` under `IsGaussianInit`. -/
theorem integral_initBadMassV_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {α β : ℝ} {w₀ v₀ : Fin m → Ω → ℝ}
    (hinit : IsGaussianInit P α β w₀ v₀) (V : ℝ) :
    ∫ ω, initBadMassV (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) V ∂P = expectedBadMassV α β V := by
  rcases hinit with ⟨hα, hβ, hm, hw, hv, hind⟩
  have hinit' : IsGaussianInit P α β w₀ v₀ := ⟨hα, hβ, hm, hw, hv, hind⟩
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let γ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let fv : ℝ × ℝ → ℝ := fun p ↦
    if V / Real.sqrt α < |p.2| then β * p.1 ^ 2 + α * p.2 ^ 2 else 0
  have hfv_meas : Measurable fv :=
    Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const
  have hfv_int : Integrable fv γ₂ := by
    refine (integrable_weighted_sq_prod (α := α) (β := β)).mono' hfv_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp [fv]
    split_ifs
    · exact (abs_of_nonneg (by positivity)).le
    · rw [abs_zero]
      exact add_nonneg (mul_nonneg hβ.le (sq_nonneg _)) (mul_nonneg hα.le (sq_nonneg _))
  have hcongr : (fun ω ↦ initBadMassV (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) V) =
      fun ω ↦ ∑ j : Fin m, (1 / (m : ℝ)) * fv (stdW β w₀ j ω, stdV α v₀ j ω) := by
    ext ω
    exact initBadMassV_eq_sum_std hα hβ hm w₀ v₀ V ω
  rw [hcongr, integral_finset_sum_helper P Finset.univ
    (fun j ω ↦ (1 / (m : ℝ)) * fv (stdW β w₀ j ω, stdV α v₀ j ω))
    (fun j _ ↦ ((hasLaw_stdPair hinit' j).integrable_comp hfv_int).const_mul _)]
  have hterm : ∀ j : Fin m,
      (∫ ω, (1 / (m : ℝ)) * fv (stdW β w₀ j ω, stdV α v₀ j ω) ∂P) =
        (1 / (m : ℝ)) * expectedBadMassV α β V := by
    intro j
    rw [integral_const_mul, expectedBadMassV_def]
    congr 1
    have hcomp := (hasLaw_stdPair hinit' j).integral_comp hfv_meas.aestronglyMeasurable
    simpa [Function.comp_def, γ₂, fv] using hcomp
  simp_rw [hterm]
  simp [hm_real.ne']

private lemma exp_le_one_add_add_sq_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x ≤ 1 + x + x ^ 2 * Real.exp x := by
  rcases le_or_gt 1 x with hx1 | hx1
  · have hexp1 : 1 ≤ Real.exp x := Real.one_le_exp hx
    have hx2 : 1 ≤ x ^ 2 := by nlinarith
    nlinarith
  · have hneg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have hmul : Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
      mul_le_mul_of_nonneg_left hneg (Real.exp_nonneg x)
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    have hstep : Real.exp x ≤ 1 + x * Real.exp x := by linarith
    nlinarith

private lemma chernoff_dominated_weighted_sq {α β M_thresh : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {Y : ℝ × ℝ → ℝ} (hY_meas : Measurable Y)
    (hY_nonneg : ∀ p, 0 ≤ Y p)
    (hY_le : ∀ p, Y p ≤ β * p.1 ^ 2 + α * p.2 ^ 2)
    (hmean_lt : (∫ p, Y p ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) < M_thresh) :
    ∃ c > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {m : ℕ} {w₀ v₀ : Fin m → Ω → ℝ}, IsGaussianInit P α β w₀ v₀ →
      P.real {ω | M_thresh * m ≤ ∑ j : Fin m, Y (stdW β w₀ j ω, stdV α v₀ j ω)} ≤
        Real.exp (-c * m) := by
  let γ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let ψ : ℝ × ℝ → ℝ := fun p ↦ β * p.1 ^ 2 + α * p.2 ^ 2
  let M : ℝ := max α β
  have hM : 0 < M := lt_max_of_lt_left hα
  let t₀ : ℝ := 1 / (8 * M)
  have ht₀ : 0 < t₀ := by positivity
  have h2t₀_lt : 2 * t₀ < 1 / (2 * M) := by
    have h1 : 2 * t₀ = 1 / (4 * M) := by
      dsimp [t₀]
      ring
    rw [h1]
    exact div_lt_div_of_pos_left zero_lt_one (by positivity : (0 : ℝ) < 2 * M) (by linarith)
  have hint_2t₀ : Integrable (fun p : ℝ × ℝ ↦ Real.exp ((2 * t₀) * ψ p)) γ₂ :=
    integrable_exp_weighted_sq hα hβ h2t₀_lt
  have hquad_dom : Integrable (fun p : ℝ × ℝ ↦ ψ p ^ 2 * Real.exp (t₀ * ψ p)) γ₂ := by
    refine (hint_2t₀.const_mul (2 * t₀⁻¹ ^ 2)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have hψ0 : 0 ≤ ψ p := by dsimp [ψ]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsq : (t₀ * ψ p) ^ 2 ≤ 2 * Real.exp (t₀ * ψ p) := by
      have := Real.quadratic_le_exp_of_nonneg (mul_nonneg ht₀.le hψ0)
      nlinarith
    calc
      ψ p ^ 2 * Real.exp (t₀ * ψ p)
          = t₀⁻¹ ^ 2 * ((t₀ * ψ p) ^ 2 * Real.exp (t₀ * ψ p)) := by
            field_simp [ht₀.ne']
      _ ≤ t₀⁻¹ ^ 2 * ((2 * Real.exp (t₀ * ψ p)) * Real.exp (t₀ * ψ p)) := by gcongr
      _ = (2 * t₀⁻¹ ^ 2) * Real.exp ((2 * t₀) * ψ p) := by
            rw [mul_assoc (2 : ℝ), ← Real.exp_add]
            ring_nf
  let B : ℝ := ∫ p, ψ p ^ 2 * Real.exp (t₀ * ψ p) ∂γ₂
  have hB0 : 0 ≤ B := integral_nonneg fun p ↦ by
    have hψ0 : 0 ≤ ψ p := by dsimp [ψ]; positivity
    positivity
  let μ_Y : ℝ := ∫ p, Y p ∂γ₂
  have hΔ : 0 < M_thresh - μ_Y := sub_pos.mpr hmean_lt
  let t : ℝ := min t₀ ((M_thresh - μ_Y) / (2 * (B + 1)))
  have ht_pos : 0 < t := lt_min ht₀ (by positivity)
  have ht_le_t₀ : t ≤ t₀ := min_le_left _ _
  have ht_le_Δ : t ≤ (M_thresh - μ_Y) / (2 * (B + 1)) := min_le_right _ _
  let c : ℝ := t * (M_thresh - μ_Y) / 2
  refine ⟨c, by positivity, fun {Ω} _ {P} _ {m} {w₀ v₀} hinit ↦ ?_⟩
  have hind : iIndepFun (fun j ω ↦ Y (stdW β w₀ j ω, stdV α v₀ j ω)) P :=
    iIndepFun_stdPair_comp hinit (fun _ ↦ hY_meas)
  have hlaw : ∀ j : Fin m, HasLaw (fun ω ↦ Y (stdW β w₀ j ω, stdV α v₀ j ω)) (γ₂.map Y) P :=
    fun j ↦ HasLaw.comp ⟨hY_meas.aemeasurable, rfl⟩ (hasLaw_stdPair hinit j)
  have hmeas : ∀ j : Fin m, AEMeasurable (fun ω ↦ Y (stdW β w₀ j ω, stdV α v₀ j ω)) P :=
    fun j ↦ (hlaw j).aemeasurable
  have hint_tY : Integrable (fun p : ℝ × ℝ ↦ Real.exp (t * Y p)) γ₂ := by
    refine hint_2t₀.mono' (by fun_prop) (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have hψ0 : 0 ≤ ψ p := by dsimp [ψ]; positivity
    have hYp0 := hY_nonneg p
    have hYple := hY_le p
    nlinarith
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (γ₂.map Y) :=
    (integrable_map_measure (by fun_prop) hY_meas.aemeasurable).mpr hint_tY
  have hint_Y : Integrable Y γ₂ :=
    (integrable_weighted_sq_prod (α := α) (β := β)).mono' hY_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hY_nonneg p)]
        exact hY_le p)
  have hmgf_le : mgf id (γ₂.map Y) t ≤ Real.exp (t * μ_Y + B * t ^ 2) := by
    rw [mgf_id_map hY_meas.aemeasurable, mgf]
    have hdom_pt : ∀ p : ℝ × ℝ,
        Real.exp (t * Y p) ≤ 1 + t * Y p + t ^ 2 * (ψ p ^ 2 * Real.exp (t₀ * ψ p)) := by
      intro p
      have hψ0 : 0 ≤ ψ p := by dsimp [ψ]; positivity
      calc
        Real.exp (t * Y p) ≤ 1 + t * Y p + (t * Y p) ^ 2 * Real.exp (t * Y p) :=
          exp_le_one_add_add_sq_mul_exp (mul_nonneg ht_pos.le (hY_nonneg p))
        _ ≤ 1 + t * Y p + t ^ 2 * (ψ p ^ 2 * Real.exp (t₀ * ψ p)) := by
          have hsq_le : (t * Y p) ^ 2 ≤ t ^ 2 * ψ p ^ 2 := by
            rw [mul_pow]
            gcongr
            · exact hY_nonneg p
            · exact hY_le p
          have hexp_le : Real.exp (t * Y p) ≤ Real.exp (t₀ * ψ p) := by
            refine Real.exp_le_exp.mpr ?_
            have hYp0 := hY_nonneg p
            have hYple := hY_le p
            nlinarith
          have : (t * Y p) ^ 2 * Real.exp (t * Y p) ≤
              (t ^ 2 * ψ p ^ 2) * Real.exp (t₀ * ψ p) :=
            mul_le_mul hsq_le hexp_le (Real.exp_nonneg _)
              (mul_nonneg (sq_nonneg t) (sq_nonneg (ψ p)))
          linarith
    have hint_rhs : Integrable (fun p : ℝ × ℝ ↦
        1 + t * Y p + t ^ 2 * (ψ p ^ 2 * Real.exp (t₀ * ψ p))) γ₂ :=
      ((integrable_const 1).add (hint_Y.const_mul t)).add (hquad_dom.const_mul (t ^ 2))
    have hmono := integral_mono hint_tY hint_rhs hdom_pt
    have hrhs_val : (∫ p : ℝ × ℝ,
        (1 + t * Y p + t ^ 2 * (ψ p ^ 2 * Real.exp (t₀ * ψ p))) ∂γ₂) =
        1 + t * μ_Y + B * t ^ 2 := by
      have hint1 : Integrable (fun _ : ℝ × ℝ ↦ (1 : ℝ)) γ₂ := integrable_const 1
      have hint2 : Integrable (fun p : ℝ × ℝ ↦ t * Y p) γ₂ := hint_Y.const_mul t
      have hint12 : Integrable (fun p : ℝ × ℝ ↦ 1 + t * Y p) γ₂ := hint1.add hint2
      rw [integral_add hint12 (hquad_dom.const_mul (t ^ 2)),
        integral_add hint1 hint2, integral_const, probReal_univ, one_smul,
        integral_const_mul, integral_const_mul]
      dsimp [μ_Y, B]
      ring
    rw [hrhs_val] at hmono
    exact hmono.trans (by linarith [Real.add_one_le_exp (t * μ_Y + B * t ^ 2)])
  have hr : Real.exp (-t * M_thresh) * mgf id (γ₂.map Y) t ≤ Real.exp (-c) := by
    calc
      Real.exp (-t * M_thresh) * mgf id (γ₂.map Y) t
          ≤ Real.exp (-t * M_thresh) * Real.exp (t * μ_Y + B * t ^ 2) :=
            mul_le_mul_of_nonneg_left hmgf_le (Real.exp_nonneg _)
      _ = Real.exp (-t * (M_thresh - μ_Y) + B * t ^ 2) := by
            rw [← Real.exp_add]
            congr 1
            ring
      _ ≤ Real.exp (-c) := by
            refine Real.exp_le_exp.mpr ?_
            have : (2 * (B + 1)) * t ≤ M_thresh - μ_Y :=
              (le_div_iff₀' (by positivity)).mp ht_le_Δ
            dsimp [c]
            nlinarith [sq_nonneg t]
  have hch := chernoff_iid_sum hind hmeas hlaw ht_pos.le hint_exp hr
  have hexp_m : (Real.exp (-c)) ^ m = Real.exp (-c * m) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simpa [hexp_m] using hch

private lemma prob_badMass_small_m_pos {α β τ_w M_w M_v V : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hMw : 0 < M_w) (hMv : 0 < M_v) (hV : 0 < V) :
    ∃ q₀ > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {m : ℕ} {w₀ v₀ : Fin m → Ω → ℝ}, IsGaussianInit P α β w₀ v₀ →
      q₀ ^ m ≤
        P.real {ω | initBadMassW (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) τ_w ≤ M_w ∧
          initBadMassV (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) V ≤ M_v} := by
  let δ_w : ℝ := Real.sqrt (M_w / (2 * β))
  let δ_v : ℝ := min (V / Real.sqrt α) (Real.sqrt (M_w / (2 * α)))
  have hδw : 0 < δ_w := Real.sqrt_pos.mpr (by positivity)
  have hsα : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hδv : 0 < δ_v := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  let γ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let S : Set (ℝ × ℝ) := Icc (-δ_w) δ_w ×ˢ Icc (-δ_v) δ_v
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  let q₀ : ℝ := γ₂.real S
  have hq₀ : 0 < q₀ := by
    dsimp [q₀, γ₂, S]
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def,
      measureReal_Icc_gaussianReal_zero_one (by linarith),
      measureReal_Icc_gaussianReal_zero_one (by linarith),
      stdGaussianCDF_neg, stdGaussianCDF_neg]
    have h0 : stdGaussianCDF 0 = 1 / 2 := TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
    have h1 : 1 / 2 < stdGaussianCDF δ_w := by
      rw [← h0]
      exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hδw
    have h2 : 1 / 2 < stdGaussianCDF δ_v := by
      rw [← h0]
      exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hδv
    nlinarith
  refine ⟨q₀, hq₀, fun {Ω} _ {P} _ {m} {w₀ v₀} hinit ↦ ?_⟩
  rcases hinit with ⟨_, _, hm, hw, hv, hind⟩
  have hinit' : IsGaussianInit P α β w₀ v₀ := ⟨hα, hβ, hm, hw, hv, hind⟩
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_real
  let E_all : Set Ω := ⋂ j ∈ (Finset.univ : Finset (Fin m)),
    (fun ω ↦ (stdW β w₀ j ω, stdV α v₀ j ω)) ⁻¹' S
  have hsub : E_all ⊆
      {ω | initBadMassW (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) τ_w ≤ M_w ∧
        initBadMassV (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) V ≤ M_v} := by
    intro ω hω
    simp only [E_all, mem_iInter, Finset.mem_univ, forall_true_left, mem_preimage, S, mem_prod,
      mem_Icc, ← abs_le] at hω
    refine ⟨?_, ?_⟩
    · rw [initBadMassW_eq_sum_ite]
      calc
        (∑ j : Fin m, if |w₀ j ω| ≤ τ_w / Real.sqrt m then w₀ j ω ^ 2 + v₀ j ω ^ 2 else 0)
            ≤ ∑ j : Fin m, (w₀ j ω ^ 2 + v₀ j ω ^ 2) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              split_ifs
              · exact le_rfl
              · positivity
        _ ≤ ∑ _j : Fin m, (M_w / m) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [w₀_eq_mul_stdW hβ hm w₀ j ω, v₀_eq_mul_stdV hα hm v₀ j ω,
                mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
              have hw_sq : stdW β w₀ j ω ^ 2 ≤ M_w / (2 * β) := by
                have h1 : |stdW β w₀ j ω| ≤ δ_w := (hω j).1
                have h2 : stdW β w₀ j ω ^ 2 ≤ δ_w ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hδw])
                dsimp [δ_w] at h2
                rwa [Real.sq_sqrt (by positivity)] at h2
              have hv_sq : stdV α v₀ j ω ^ 2 ≤ M_w / (2 * α) := by
                have h1 : |stdV α v₀ j ω| ≤ Real.sqrt (M_w / (2 * α)) :=
                  (hω j).2.trans (min_le_right _ _)
                have h2 : stdV α v₀ j ω ^ 2 ≤ Real.sqrt (M_w / (2 * α)) ^ 2 :=
                  sq_le_sq.mpr (by rwa [abs_of_pos (Real.sqrt_pos.mpr (by positivity))])
                rwa [Real.sq_sqrt (by positivity)] at h2
              calc
                β / m * stdW β w₀ j ω ^ 2 + α / m * stdV α v₀ j ω ^ 2
                    ≤ β / m * (M_w / (2 * β)) + α / m * (M_w / (2 * α)) := by gcongr
                _ = M_w / m := by field_simp [hα.ne', hβ.ne', hm_real.ne']; ring
        _ = M_w := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hm_real.ne']
    · rw [initBadMassV_eq_sum_ite]
      have hzero : ∀ j : Fin m, ¬ (V / Real.sqrt m < |v₀ j ω|) := by
        intro j
        rw [not_lt, v₀_eq_mul_stdV hα hm v₀ j ω, abs_mul,
          abs_of_pos (Real.sqrt_pos.mpr (div_pos hα hm_real)), Real.sqrt_div hα.le m]
        have h1 : |stdV α v₀ j ω| ≤ V / Real.sqrt α := (hω j).2.trans (min_le_left _ _)
        have h2 : Real.sqrt α * |stdV α v₀ j ω| ≤ V := (le_div_iff₀' hsα).mp h1
        rw [div_mul_eq_mul_div]
        exact (div_le_div_iff_of_pos_right hsm_pos).mpr h2
      simp [hzero, hMv.le]
  let φ : Fin m → ℝ × ℝ → ℝ := fun _ q ↦ if q ∈ S then 1 else 0
  have hφ_meas : ∀ j : Fin m, Measurable (φ j) := fun _ ↦
    Measurable.ite hS_meas measurable_const measurable_const
  have hind_ind := iIndepFun_stdPair_comp hinit' hφ_meas
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind_ind
  have hpre : E_all = ⋂ j ∈ (Finset.univ : Finset (Fin m)),
      (fun ω ↦ φ j (stdW β w₀ j ω, stdV α v₀ j ω)) ⁻¹' {1} := by
    ext ω
    simp [E_all, φ]
  have hprob_E : P.real E_all = q₀ ^ m := by
    rw [measureReal_def, hpre, hind_ind Finset.univ (fun _ _ ↦ measurableSet_singleton 1),
      ENNReal.toReal_prod]
    have hterm : ∀ j : Fin m,
        (P ((fun ω ↦ φ j (stdW β w₀ j ω, stdV α v₀ j ω)) ⁻¹' {1})).toReal = q₀ := by
      intro j
      have heq : (fun ω ↦ φ j (stdW β w₀ j ω, stdV α v₀ j ω)) ⁻¹' {1} =
          (fun ω ↦ (stdW β w₀ j ω, stdV α v₀ j ω)) ⁻¹' S := by
        ext ω
        simp [φ]
      rw [heq,
        ← Measure.map_apply_of_aemeasurable (hasLaw_stdPair hinit' j).aemeasurable hS_meas,
        (hasLaw_stdPair hinit' j).map_eq, ← measureReal_def]
    simp [hterm]
  rw [← hprob_E]
  exact measureReal_mono hsub

/-- **Lemma 3 (`lemma_initialization`, `eq_bad_sets`), bad-set mass event**: if `0 < α, β`,
`expectedBadMassW α β τ_w < M_w`, and `expectedBadMassV α β V < M_v`, then there exists `C₄ > 0`
such that for all `m ≥ 1`,
`1 - Real.exp (-C₄ * m) ≤ P.real {ω | initBadMassW ... ≤ M_w ∧ initBadMassV ... ≤ M_v}`. -/
theorem prob_badMass_le {α β τ_w V M_w M_v : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hV : 0 < V)
    (hMw : expectedBadMassW α β τ_w < M_w) (hMv : expectedBadMassV α β V < M_v) :
    ∃ C₄ > 0, ∀ (m : ℕ), 1 ≤ m →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {w₀ v₀ : Fin m → Ω → ℝ}, IsGaussianInit P α β w₀ v₀ →
        1 - Real.exp (-C₄ * m) ≤
          P.real {ω | initBadMassW (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) τ_w ≤ M_w ∧
            initBadMassV (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) V ≤ M_v} := by
  have hMw_pos : 0 < M_w := (expectedBadMassW_nonneg hα.le hβ.le τ_w).trans_lt hMw
  have hMv_pos : 0 < M_v := (expectedBadMassV_nonneg hα.le hβ.le V).trans_lt hMv
  let fw : ℝ × ℝ → ℝ := fun p ↦
    if |p.1| ≤ τ_w / Real.sqrt β then β * p.1 ^ 2 + α * p.2 ^ 2 else 0
  let fv : ℝ × ℝ → ℝ := fun p ↦
    if V / Real.sqrt α < |p.2| then β * p.1 ^ 2 + α * p.2 ^ 2 else 0
  have hfw_meas : Measurable fw :=
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const
  have hfv_meas : Measurable fv :=
    Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const
  have hfw_mean : (∫ p, fw p ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) < M_w := by
    change expectedBadMassW α β τ_w < M_w
    exact hMw
  have hfv_mean : (∫ p, fv p ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) < M_v := by
    change expectedBadMassV α β V < M_v
    exact hMv
  obtain ⟨cw, hcw, hbound_w⟩ := chernoff_dominated_weighted_sq hα hβ hfw_meas
    (fun p ↦ by dsimp [fw]; split_ifs <;> positivity)
    (fun p ↦ by dsimp [fw]; split_ifs <;> [exact le_rfl; positivity])
    hfw_mean
  obtain ⟨cv, hcv, hbound_v⟩ := chernoff_dominated_weighted_sq hα hβ hfv_meas
    (fun p ↦ by dsimp [fv]; split_ifs <;> positivity)
    (fun p ↦ by dsimp [fv]; split_ifs <;> [exact le_rfl; positivity])
    hfv_mean
  let c : ℝ := min cw cv
  have hc : 0 < c := lt_min hcw hcv
  obtain ⟨m_cut, hm_cut⟩ := exists_nat_exp_ge 2 (half_pos hc)
  let m₀ : ℕ := max 1 m_cut
  obtain ⟨q₀_raw, hq₀_raw, hsmall_raw⟩ :=
    prob_badMass_small_m_pos (τ_w := τ_w) hα hβ hMw_pos hMv_pos hV
  let q₀ : ℝ := min q₀_raw 1
  have hq₀ : 0 < q₀ := lt_min hq₀_raw zero_lt_one
  have hq₀_le : q₀ ≤ 1 := min_le_right _ _
  have hq_pow_pos : 0 < q₀ ^ m₀ := pow_pos hq₀ m₀
  have hq_pow_lt_one : q₀ ^ m₀ ≤ 1 := pow_le_one₀ hq₀.le hq₀_le
  let c_small : ℝ := -Real.log (1 - q₀ ^ m₀ / 2) / m₀
  have h1_sub_pos : 0 < 1 - q₀ ^ m₀ / 2 := by linarith
  have h1_sub_lt : 1 - q₀ ^ m₀ / 2 < 1 := by linarith
  have hc_small : 0 < c_small := div_pos (neg_pos.mpr (Real.log_neg h1_sub_pos h1_sub_lt))
    (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.one_pos (le_max_left 1 m_cut)))
  refine ⟨min (c / 2) c_small, lt_min (half_pos hc) hc_small,
    fun m hm {Ω} _ {P} _ {w₀ v₀} hinit ↦ ?_⟩
  by_cases hm_large : m₀ ≤ m
  · have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.one_pos hm
    have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    let A : Set Ω := {ω | initBadMassW (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) τ_w ≤ M_w ∧
      initBadMassV (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) V ≤ M_v}
    let Ew : Set Ω := {ω | M_w * m ≤ ∑ j : Fin m, fw (stdW β w₀ j ω, stdV α v₀ j ω)}
    let Ev : Set Ω := {ω | M_v * m ≤ ∑ j : Fin m, fv (stdW β w₀ j ω, stdV α v₀ j ω)}
    have hA_compl : Aᶜ ⊆ Ew ∪ Ev := by
      intro ω hω
      by_contra hnot
      simp only [mem_union, not_or, Ew, Ev, mem_ofPred_eq, not_le] at hnot
      apply hω
      refine ⟨?_, ?_⟩
      · rw [initBadMassW_eq_sum_std hα hβ hm_pos w₀ v₀ τ_w ω, ← Finset.mul_sum]
        have : (1 / (m : ℝ)) * ∑ j : Fin m, fw (stdW β w₀ j ω, stdV α v₀ j ω) < M_w := by
          rw [one_div_mul_eq_div, div_lt_iff₀ hm_real]
          exact hnot.1
        exact this.le
      · rw [initBadMassV_eq_sum_std hα hβ hm_pos w₀ v₀ V ω, ← Finset.mul_sum]
        have : (1 / (m : ℝ)) * ∑ j : Fin m, fv (stdW β w₀ j ω, stdV α v₀ j ω) < M_v := by
          rw [one_div_mul_eq_div, div_lt_iff₀ hm_real]
          exact hnot.2
        exact this.le
    have hA_null : NullMeasurableSet A P := by
      refine nullMeasurableSet_init_pred hinit
        (fun p ↦ initBadMassW p.1 p.2 τ_w ≤ M_w ∧ initBadMassV p.1 p.2 V ≤ M_v) ?_
      have hmw : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ initBadMassW p.1 p.2 τ_w := by
        simp only [initBadMassW_eq_sum_ite]
        refine Finset.measurable_sum _ fun j _ ↦ ?_
        exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
          (by fun_prop) measurable_const
      have hmv : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ initBadMassV p.1 p.2 V := by
        simp only [initBadMassV_eq_sum_ite]
        refine Finset.measurable_sum _ fun j _ ↦ ?_
        exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
          (by fun_prop) measurable_const
      exact (hmw measurableSet_Iic).inter (hmv measurableSet_Iic)
    have h1 : P.real Ew ≤ Real.exp (-c * m) :=
      (hbound_w hinit).trans (Real.exp_le_exp.mpr (by nlinarith [min_le_left cw cv]))
    have h2 : P.real Ev ≤ Real.exp (-c * m) :=
      (hbound_v hinit).trans (Real.exp_le_exp.mpr (by nlinarith [min_le_right cw cv]))
    have hunion : P.real Aᶜ ≤ Real.exp (-min (c / 2) c_small * m) := by
      calc
        P.real Aᶜ ≤ P.real (Ew ∪ Ev) := measureReal_mono hA_compl
        _ ≤ P.real Ew + P.real Ev := measureReal_union_le (μ := P) Ew Ev
        _ ≤ 2 * Real.exp (-c * m) := by linarith
        _ ≤ Real.exp ((c / 2) * m) * Real.exp (-c * m) :=
              mul_le_mul_of_nonneg_right
                (hm_cut m ((le_max_right 1 m_cut).trans hm_large)) (Real.exp_nonneg _)
        _ = Real.exp (-(c / 2) * m) := by
              rw [← Real.exp_add]
              congr 1
              ring
        _ ≤ Real.exp (-min (c / 2) c_small * m) := by
              refine Real.exp_le_exp.mpr ?_
              have : min (c / 2) c_small ≤ c / 2 := min_le_left _ _
              nlinarith
    rw [probReal_compl_eq_one_sub₀ hA_null] at hunion
    linarith
  · have hm_lt : m < m₀ := not_le.mp hm_large
    have hm₀_real : (0 : ℝ) < m₀ :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.one_pos (le_max_left 1 m_cut))
    have hsm : q₀ ^ m ≤
        P.real {ω | initBadMassW (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) τ_w ≤ M_w ∧
          initBadMassV (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) V ≤ M_v} :=
      (pow_le_pow_left₀ hq₀.le (min_le_left _ _) m).trans (hsmall_raw hinit)
    have hpow : q₀ ^ m₀ ≤ q₀ ^ m := pow_le_pow_of_le_one hq₀.le hq₀_le hm_lt.le
    have hexp_ge : 1 - q₀ ^ m₀ / 2 ≤ Real.exp (-min (c / 2) c_small * m) := by
      have h1 : -c_small * m₀ ≤ -min (c / 2) c_small * m := by
        have hmin : min (c / 2) c_small ≤ c_small := min_le_right _ _
        have hm_le_m₀ : (m : ℝ) ≤ m₀ := Nat.cast_le.mpr hm_lt.le
        nlinarith [hc_small]
      calc
        1 - q₀ ^ m₀ / 2 = Real.exp (Real.log (1 - q₀ ^ m₀ / 2)) :=
          (Real.exp_log h1_sub_pos).symm
        _ = Real.exp (-c_small * m₀) := by
          congr 1
          dsimp [c_small]
          field_simp [hm₀_real.ne']
        _ ≤ Real.exp (-min (c / 2) c_small * m) := Real.exp_le_exp.mpr h1
    linarith

/-! ### Section 4 (`eq_good_event`, `lemma_initialization`): Good initialization event `𝓔_m` -/

/-- Good initialization event `𝓔_m` (Eq. `\label{eq_good_event}`) combining stability-margin
membership of the initial effective gains (with baseline gain `K₀`), linear-fraction positive and
negative backbone neuron counts, total squared weight-norm bound, and bad-set mass bounds. -/
def goodInitEvent (a b K₀ δ c τ W V R_sq τ_w M_w M_v : ℝ) {m : ℕ}
    (w₀ v₀ : Fin m → ℝ) : Prop :=
  effectiveGains K₀ w₀ v₀ ∈ stabilizingSet a b δ ∧
    c * m ≤ ((backbonePosSet w₀ v₀ τ W V).card : ℝ) ∧
    c * m ≤ ((backboneNegSet w₀ v₀ τ W V).card : ℝ) ∧
    ∑ j : Fin m, (w₀ j ^ 2 + v₀ j ^ 2) ≤ R_sq ∧
    initBadMassW w₀ v₀ τ_w ≤ M_w ∧
    initBadMassV w₀ v₀ V ≤ M_v

/-- Defining formula for `goodInitEvent`. -/
theorem goodInitEvent_def (a b K₀ δ c τ W V R_sq τ_w M_w M_v : ℝ) {m : ℕ}
    (w₀ v₀ : Fin m → ℝ) :
    goodInitEvent a b K₀ δ c τ W V R_sq τ_w M_w M_v w₀ v₀ =
      (effectiveGains K₀ w₀ v₀ ∈ stabilizingSet a b δ ∧
        c * m ≤ ((backbonePosSet w₀ v₀ τ W V).card : ℝ) ∧
        c * m ≤ ((backboneNegSet w₀ v₀ τ W V).card : ℝ) ∧
        ∑ j : Fin m, (w₀ j ^ 2 + v₀ j ^ 2) ≤ R_sq ∧
        initBadMassW w₀ v₀ τ_w ≤ M_w ∧
        initBadMassV w₀ v₀ V ≤ M_v) := rfl

/-- Characterization of `goodInitEvent`. -/
@[simp, grind =]
theorem goodInitEvent_iff (a b K₀ δ c τ W V R_sq τ_w M_w M_v : ℝ) {m : ℕ}
    (w₀ v₀ : Fin m → ℝ) :
    goodInitEvent a b K₀ δ c τ W V R_sq τ_w M_w M_v w₀ v₀ ↔
      effectiveGains K₀ w₀ v₀ ∈ stabilizingSet a b δ ∧
        c * m ≤ ((backbonePosSet w₀ v₀ τ W V).card : ℝ) ∧
        c * m ≤ ((backboneNegSet w₀ v₀ τ W V).card : ℝ) ∧
        ∑ j : Fin m, (w₀ j ^ 2 + v₀ j ^ 2) ≤ R_sq ∧
        initBadMassW w₀ v₀ τ_w ≤ M_w ∧
        initBadMassV w₀ v₀ V ≤ M_v := Iff.rfl

/-- **Lemma 3 (`lemma_initialization`, Eq. `\label{eq_good_event}`)**: under Assumption 1
(`|a + b * K₀| ≤ 1 - δ₀`), combining the initial-gain stability, weight-norm, backbone-count, and
bad-set mass concentration bounds via a union bound yields `m₀ : ℕ` and `C₀ > 0` such that for all
`m ≥ m₀`, `1 - Real.exp (-C₀ * m) ≤ P.real {ω | goodInitEvent a b K₀ δ c τ W V R_sq τ_w M_w M_v
  (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω)}`. -/
theorem prob_goodInitEvent_ge {a b δ₀ δ α β c τ W V R_sq τ_w M_w M_v : ℝ}
    (hb : b ≠ 0) (K₀ : ℝ) (hK₀ : |a + b * K₀| ≤ 1 - δ₀) (hδ_lt : δ < δ₀)
    (hα : 0 < α) (hβ : 0 < β) (hR_sq : α + β < R_sq)
    (hτW : τ < W) (hV : 0 < V)
    (hc : 0 < c) (hc_lt : c < backboneProb α β τ W V)
    (hMw : expectedBadMassW α β τ_w < M_w) (hMv : expectedBadMassV α β V < M_v) :
    ∃ m₀ : ℕ, ∃ C₀ > 0, ∀ (m : ℕ), m₀ ≤ m →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {w₀ v₀ : Fin m → Ω → ℝ}, IsGaussianInit P α β w₀ v₀ →
        1 - Real.exp (-C₀ * m) ≤
          P.real {ω | goodInitEvent a b K₀ δ c τ W V R_sq τ_w M_w M_v
            (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω)} := by
  have hR_sq_eq : Real.sqrt R_sq ^ 2 = R_sq := Real.sq_sqrt (by linarith)
  obtain ⟨m₁, C₁, hC₁, hlem4⟩ :=
    prob_initial_gains_mem_stabilizingSet hb K₀ hK₀ hδ_lt hα hβ
  obtain ⟨C₂, hC₂, hlem5⟩ :=
    prob_initial_norm_sq_le (R := Real.sqrt R_sq) hα hβ (by linarith)
  obtain ⟨C₃p, hC₃p, hlem6p⟩ :=
    prob_backbonePosSet_card_ge hα hβ hτW hV hc hc_lt
  obtain ⟨C₃n, hC₃n, hlem6n⟩ :=
    prob_backboneNegSet_card_ge hα hβ hτW hV hc hc_lt
  obtain ⟨C₄, hC₄, hlem7⟩ :=
    prob_badMass_le hα hβ hV hMw hMv
  let c_min : ℝ := min C₁ (min C₂ (min C₃p (min C₃n C₄)))
  have hc_min : 0 < c_min :=
    lt_min hC₁ (lt_min hC₂ (lt_min hC₃p (lt_min hC₃n hC₄)))
  obtain ⟨m_five, hm_five⟩ := exists_nat_exp_ge 5 (half_pos hc_min)
  refine ⟨max m₁ (max 1 m_five), c_min / 2, half_pos hc_min,
    fun m hm {Ω} _ {P} _ {w₀ v₀} hinit ↦ ?_⟩
  have hm₁ : m₁ ≤ m := (le_max_left _ _).trans hm
  have hm_one : 1 ≤ m := (le_max_left 1 m_five).trans ((le_max_right _ _).trans hm)
  have hm_f : m_five ≤ m := (le_max_right 1 m_five).trans ((le_max_right _ _).trans hm)
  let A₁ : Set Ω :=
    {ω | effectiveGains K₀ (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) ∈ stabilizingSet a b δ}
  let A₂ : Set Ω := {ω | c * m ≤
    ((backbonePosSet (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) τ W V).card : ℝ)}
  let A₃ : Set Ω := {ω | c * m ≤
    ((backboneNegSet (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) τ W V).card : ℝ)}
  let A₄ : Set Ω := {ω | ∑ j : Fin m, (w₀ j ω ^ 2 + v₀ j ω ^ 2) ≤ R_sq}
  let A₅ : Set Ω := {ω | initBadMassW (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) τ_w ≤ M_w ∧
    initBadMassV (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω) V ≤ M_v}
  let A : Set Ω := {ω | goodInitEvent a b K₀ δ c τ W V R_sq τ_w M_w M_v
    (fun j ↦ w₀ j ω) (fun j ↦ v₀ j ω)}
  have hA_eq : A = A₁ ∩ (A₂ ∩ (A₃ ∩ (A₄ ∩ A₅))) := by
    ext ω
    simp only [A, A₁, A₂, A₃, A₄, A₅, mem_ofPred_eq, mem_inter_iff, goodInitEvent_iff]
  have hA_compl : Aᶜ ⊆ A₁ᶜ ∪ A₂ᶜ ∪ A₃ᶜ ∪ A₄ᶜ ∪ A₅ᶜ := by
    rw [hA_eq]
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hnot
    rcases hnot with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact hω ⟨h1, h2, h3, h4, h5⟩
  have hA₁_null : NullMeasurableSet A₁ P := by
    refine nullMeasurableSet_init_pred hinit
      (fun p ↦ effectiveGains K₀ p.1 p.2 ∈ stabilizingSet a b δ) ?_
    have hmeas_K1 :
        Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ effectiveGain1 K₀ p.1 p.2 := by
      simp only [effectiveGain1_def, residualGain1_def, posIndexSet, Finset.sum_filter]
      refine measurable_const.add (Finset.measurable_sum _ fun j _ ↦ ?_)
      exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
        (by fun_prop) measurable_const
    have hmeas_K2 :
        Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ effectiveGain2 K₀ p.1 p.2 := by
      simp only [effectiveGain2_def, residualGain2_def, negIndexSet, Finset.sum_filter]
      refine measurable_const.add (Finset.measurable_sum _ fun j _ ↦ ?_)
      exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
        (by fun_prop) measurable_const
    have hmeas_g :
        Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ effectiveGains K₀ p.1 p.2 := by
      simp only [effectiveGains_def, twoGain_def]
      exact (WithLp.measurable_toLp 2 _).comp
        (Measurable.of_eval fun i ↦ by fin_cases i <;> assumption)
    have hmeas_stab : MeasurableSet (stabilizingSet a b δ) := by
      have heq : stabilizingSet a b δ =
          {μ : EuclideanSpace ℝ (Fin 2) | |a + b * μ 0| ≤ 1 - δ} ∩
            {μ : EuclideanSpace ℝ (Fin 2) | |a + b * μ 1| ≤ 1 - δ} := by
        ext μ
        rfl
      rw [heq]
      exact (measurableSet_le (by fun_prop) measurable_const).inter
        (measurableSet_le (by fun_prop) measurable_const)
    exact hmeas_g hmeas_stab
  have hp1 : ∀ j : Fin m, Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ p.1 j :=
    fun j ↦ (measurable_pi_apply j).comp measurable_fst
  have hp2 : ∀ j : Fin m, Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ p.2 j :=
    fun j ↦ (measurable_pi_apply j).comp measurable_snd
  have hA₂_null : NullMeasurableSet A₂ P := by
    refine nullMeasurableSet_init_pred hinit
      (fun p ↦ c * m ≤ ((backbonePosSet p.1 p.2 τ W V).card : ℝ)) ?_
    have hmeas_cp : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
        ((backbonePosSet p.1 p.2 τ W V).card : ℝ) := by
      have hcard : (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
          ((backbonePosSet p.1 p.2 τ W V).card : ℝ)) =
          fun p ↦ ∑ j : Fin m, if (τ / Real.sqrt m ≤ p.1 j ∧
            p.1 j ≤ W / Real.sqrt m ∧ |p.2 j| ≤ V / Real.sqrt m) then (1 : ℝ) else 0 := by
        ext p
        rw [backbonePosSet_def, Finset.card_filter, Nat.cast_sum]
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [hcard]
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      exact Measurable.ite
        ((measurableSet_le measurable_const (hp1 j)).inter
          ((measurableSet_le (hp1 j) measurable_const).inter
            (measurableSet_le (hp2 j).norm measurable_const)))
        measurable_const measurable_const
    exact hmeas_cp measurableSet_Ici
  have hA₃_null : NullMeasurableSet A₃ P := by
    refine nullMeasurableSet_init_pred hinit
      (fun p ↦ c * m ≤ ((backboneNegSet p.1 p.2 τ W V).card : ℝ)) ?_
    have hmeas_cn : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
        ((backboneNegSet p.1 p.2 τ W V).card : ℝ) := by
      have hcard : (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
          ((backboneNegSet p.1 p.2 τ W V).card : ℝ)) =
          fun p ↦ ∑ j : Fin m, if (-W / Real.sqrt m ≤ p.1 j ∧
            p.1 j ≤ -τ / Real.sqrt m ∧ |p.2 j| ≤ V / Real.sqrt m) then (1 : ℝ) else 0 := by
        ext p
        rw [backboneNegSet_def, Finset.card_filter, Nat.cast_sum]
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [hcard]
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      exact Measurable.ite
        ((measurableSet_le measurable_const (hp1 j)).inter
          ((measurableSet_le (hp1 j) measurable_const).inter
            (measurableSet_le (hp2 j).norm measurable_const)))
        measurable_const measurable_const
    exact hmeas_cn measurableSet_Ici
  have hA₄_null : NullMeasurableSet A₄ P := by
    refine nullMeasurableSet_init_pred hinit
      (fun p ↦ ∑ j : Fin m, (p.1 j ^ 2 + p.2 j ^ 2) ≤ R_sq) ?_
    have hmeas_norm : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
        ∑ j : Fin m, (p.1 j ^ 2 + p.2 j ^ 2) :=
      Finset.measurable_sum _ fun j _ ↦ by fun_prop
    exact hmeas_norm measurableSet_Iic
  have hA₅_null : NullMeasurableSet A₅ P := by
    refine nullMeasurableSet_init_pred hinit
      (fun p ↦ initBadMassW p.1 p.2 τ_w ≤ M_w ∧ initBadMassV p.1 p.2 V ≤ M_v) ?_
    have hmeas_mw : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ initBadMassW p.1 p.2 τ_w := by
      simp only [initBadMassW_eq_sum_ite]
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
        (by fun_prop) measurable_const
    have hmeas_mv : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ initBadMassV p.1 p.2 V := by
      simp only [initBadMassV_eq_sum_ite]
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
        (by fun_prop) measurable_const
    exact (hmeas_mw measurableSet_Iic).inter (hmeas_mv measurableSet_Iic)
  have hA_null : NullMeasurableSet A P := by
    rw [hA_eq]
    exact hA₁_null.inter (hA₂_null.inter (hA₃_null.inter (hA₄_null.inter hA₅_null)))
  have h1 : P.real A₁ᶜ ≤ Real.exp (-c_min * m) := by
    have h := hlem4 m hm₁ hinit
    rw [probReal_compl_eq_one_sub₀ hA₁_null]
    have : Real.exp (-C₁ * m) ≤ Real.exp (-c_min * m) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left C₁ (min C₂ (min C₃p (min C₃n C₄)))])
    linarith
  have h2 : P.real A₂ᶜ ≤ Real.exp (-c_min * m) := by
    have h := hlem6p m hm_one hinit
    rw [probReal_compl_eq_one_sub₀ hA₂_null]
    have : Real.exp (-C₃p * m) ≤ Real.exp (-c_min * m) := by
      refine Real.exp_le_exp.mpr ?_
      have : c_min ≤ C₃p :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      nlinarith
    linarith
  have h3 : P.real A₃ᶜ ≤ Real.exp (-c_min * m) := by
    have h := hlem6n m hm_one hinit
    rw [probReal_compl_eq_one_sub₀ hA₃_null]
    have : Real.exp (-C₃n * m) ≤ Real.exp (-c_min * m) := by
      refine Real.exp_le_exp.mpr ?_
      have : c_min ≤ C₃n :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_left _ _)))
      nlinarith
    linarith
  have h4 : P.real A₄ᶜ ≤ Real.exp (-c_min * m) := by
    have h := hlem5 m hm_one hinit
    rw [hR_sq_eq] at h
    rw [probReal_compl_eq_one_sub₀ hA₄_null]
    have : Real.exp (-C₂ * m) ≤ Real.exp (-c_min * m) := by
      refine Real.exp_le_exp.mpr ?_
      have : c_min ≤ C₂ := (min_le_right _ _).trans (min_le_left _ _)
      nlinarith
    linarith
  have h5 : P.real A₅ᶜ ≤ Real.exp (-c_min * m) := by
    have h := hlem7 m hm_one hinit
    rw [probReal_compl_eq_one_sub₀ hA₅_null]
    have : Real.exp (-C₄ * m) ≤ Real.exp (-c_min * m) := by
      refine Real.exp_le_exp.mpr ?_
      have : c_min ≤ C₄ :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_right _ _)))
      nlinarith
    linarith
  have hunion : P.real Aᶜ ≤ Real.exp (-(c_min / 2) * m) := by
    calc
      P.real Aᶜ ≤ P.real (A₁ᶜ ∪ A₂ᶜ ∪ A₃ᶜ ∪ A₄ᶜ ∪ A₅ᶜ) := measureReal_mono hA_compl
      _ ≤ P.real (A₁ᶜ ∪ A₂ᶜ ∪ A₃ᶜ ∪ A₄ᶜ) + P.real A₅ᶜ := measureReal_union_le (μ := P) _ _
      _ ≤ P.real (A₁ᶜ ∪ A₂ᶜ ∪ A₃ᶜ) + P.real A₄ᶜ + P.real A₅ᶜ := by
            linarith [measureReal_union_le (μ := P) (A₁ᶜ ∪ A₂ᶜ ∪ A₃ᶜ) A₄ᶜ]
      _ ≤ P.real (A₁ᶜ ∪ A₂ᶜ) + P.real A₃ᶜ + P.real A₄ᶜ + P.real A₅ᶜ := by
            linarith [measureReal_union_le (μ := P) (A₁ᶜ ∪ A₂ᶜ) A₃ᶜ]
      _ ≤ P.real A₁ᶜ + P.real A₂ᶜ + P.real A₃ᶜ + P.real A₄ᶜ + P.real A₅ᶜ := by
            linarith [measureReal_union_le (μ := P) A₁ᶜ A₂ᶜ]
      _ ≤ 5 * Real.exp (-c_min * m) := by linarith
      _ ≤ Real.exp ((c_min / 2) * m) * Real.exp (-c_min * m) :=
            mul_le_mul_of_nonneg_right (hm_five m hm_f) (Real.exp_nonneg _)
      _ = Real.exp (-(c_min / 2) * m) := by
            rw [← Real.exp_add]
            congr 1
            ring
  rw [probReal_compl_eq_one_sub₀ hA_null] at hunion
  linarith

end Papers.arxiv_2604_22138
