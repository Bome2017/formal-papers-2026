module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc de Montella, Sebastian Sager,
   "Adjoint-Compatible Surrogates of the Expected Information Gain for Optimal Experimental
   Design", arXiv:2603.26431 (arXiv:2603.26431v3), https://arxiv.org/abs/2603.26431. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.JaynesEntropy.Basic
public import Papers.arxiv_2603_26431.ChainRuleEIG
public import Papers.arxiv_2603_26431.TiltedOptimalControl

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Hybrid Entropy Decomposition and Coupled Harmonic Oscillator Benchmark Bridge

This module formalizes the differential entropy decomposition of the relaxed cemetery-space
observation model, exact cancellation of the discrete configuration entropy in mutual information,
null-configuration vanishing, three-configuration reduction for $n_{\mathrm{exp}} = 2$ sensors, and
an end-to-end controlled ODE and Gaussian observation kernel bridge on the coupled harmonic
oscillator benchmark (`arXiv:2603.26431v3`), under standard Lean axioms.

## Main declarations

1. **Configuration entropy and differential entropy on cemetery product spaces**:
   `configEntropy`, `configEntropy_nonneg`, `configEntropy_of_binary`,
   `sum_configWeight_filter_true`, `sum_configWeight_filter_false`,
   `configEntropy_eq_sum_bernoulli`, `densityDiffEntropy_translate`,
   `hybridStageDensity`, `embedConfig`, `pi_sensorRefMeasure_eq_sum_map`,
   `integral_pi_sensorRefMeasure`, `densityDiffEntropy_hybridStageDensity`,
   `configPredictiveDensity`, `configRateTerm`, `hybridMutualInfoRate`,
   `densityDiffEntropy_marginal_sub_conditional_eq`, `configRateTerm_const_false`,
   `hybridMutualInfoRate_fin_two`.
2. **Coupled harmonic oscillator end-to-end benchmark bridge**:
   `harmonicSensorVec`, `harmonicBenchmarkObsKernel`, `harmonicOscillator_benchmark_end_to_end`.

## Source correspondence

* `sections/in_practice.tex`: Section 5.1 (`subsec:relaxation`, null-configuration exclusion for
  $n_{\mathrm{exp}} = 2$) and Section 5.2 (`eq:entropy_measure`: translation invariance of
  differential entropy, hybrid conditional entropy decomposition, and configuration-entropy
  cancellation in mutual information).
* `sections/numerical_results.tex`: Section 6.1 coupled harmonic oscillator on $[0, 10]$ with
  centered Gaussian sensor noise.
-/

public section

noncomputable section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_26431

/-! ### Section 1: Configuration entropy and differential entropy decomposition -/

section EntropyDecomposition

/-- Discrete Shannon entropy $H(\pi(w)) = -\sum_{\eta \in \{0, 1\}^d} \pi_\eta(w)\,\log\pi_\eta(w)$
of the independent Bernoulli configuration distribution $\pi(w)$. -/
def configEntropy {d : Type*} [Fintype d] [DecidableEq d] (w : d → ℝ) : ℝ :=
  -∑ η : d → Bool, configWeight w η * Real.log (configWeight w η)

/-- Definitional unfolding of `configEntropy`. -/
theorem configEntropy_def {d : Type*} [Fintype d] [DecidableEq d] (w : d → ℝ) :
    configEntropy w = -∑ η : d → Bool, configWeight w η * Real.log (configWeight w η) := by rfl

/-- Nonnegativity of `configEntropy w` whenever every activation weight lies in $[0, 1]$. -/
theorem configEntropy_nonneg {d : Type*} [Fintype d] [DecidableEq d] {w : d → ℝ}
    (hw : ∀ j, w j ∈ Icc (0 : ℝ) 1) : 0 ≤ configEntropy w := by
  rw [configEntropy_def, neg_nonneg]
  refine Finset.sum_nonpos fun η _ ↦ ?_
  rcases (configWeight_nonneg hw η).eq_or_lt with hzero | hpos
  · rw [← hzero, zero_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos hpos.le
      (Real.log_nonpos hpos.le (configWeight_le_one hw η))

/-- Vanishing of `configEntropy w` for deterministic binary policies $w \in \{0, 1\}^d$. -/
theorem configEntropy_of_binary {d : Type*} [Fintype d] [DecidableEq d] {w : d → ℝ}
    (hw : ∀ j, w j = 0 ∨ w j = 1) : configEntropy w = 0 := by
  classical
  rw [configEntropy_def, neg_eq_zero]
  exact Finset.sum_eq_zero fun η _ ↦ by rw [configWeight_of_binary hw η]; split_ifs <;> simp

/-- Marginal active-sensor probability identity:
$\sum_{\eta : \eta_j = \mathrm{true}} \pi_\eta(w) = w_j$. -/
theorem sum_configWeight_filter_true {d : Type*} [Fintype d] [DecidableEq d]
    (w : d → ℝ) (j : d) :
    (∑ η ∈ Finset.univ.filter (fun η : d → Bool ↦ η j = true), configWeight w η) = w j := by
  let e : ({k : d // k ≠ j} → Bool) ≃ {η : d → Bool // η j = true} :=
    { toFun := fun η' ↦ ⟨fun k ↦ if h : k = j then true else η' ⟨k, h⟩, by simp⟩
      invFun := fun η k ↦ η.1 k.1
      left_inv := fun η' ↦ by ext ⟨k, hk⟩; simp [hk]
      right_inv := fun ⟨η, hη⟩ ↦ by ext k; by_cases hk : k = j <;> simp [hk, hη] }
  have hsum_eq :
      (∑ η ∈ Finset.univ.filter (fun η : d → Bool ↦ η j = true), configWeight w η) =
        ∑ η' : {k : d // k ≠ j} → Bool, configWeight w (e η').1 :=
    Finset.sum_bij (fun η hη ↦ e.symm ⟨η, (Finset.mem_filter.mp hη).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val (e.symm.injective h))
      (fun η' _ ↦ ⟨(e η').1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e η').2⟩, by simp⟩)
      (fun _ _ ↦ by simp)
  rw [hsum_eq]
  have hfac : ∀ η' : {k : d // k ≠ j} → Bool,
      configWeight w (e η').1 = w j * configWeight (fun k : {k : d // k ≠ j} ↦ w k.1) η' := by
    intro η'
    rw [configWeight_def, configWeight_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    rw [show (if (e η').1 j = true then w j else 1 - w j) = w j by simp [e]]
    congr 1
    exact Finset.prod_bij (fun k hk ↦ (⟨k, (Finset.mem_erase.mp hk).1⟩ : {k : d // k ≠ j}))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨k, hk⟩ _ ↦ ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩, rfl⟩)
      (fun k hk ↦ by simp [e, (Finset.mem_erase.mp hk).1])
  simp_rw [hfac, ← Finset.mul_sum, sum_configWeight_eq_one, mul_one]

/-- Marginal inactive-sensor probability identity:
$\sum_{\eta : \eta_j = \mathrm{false}} \pi_\eta(w) = 1 - w_j$. -/
theorem sum_configWeight_filter_false {d : Type*} [Fintype d] [DecidableEq d]
    (w : d → ℝ) (j : d) :
    (∑ η ∈ Finset.univ.filter (fun η : d → Bool ↦ η j = false), configWeight w η) = 1 - w j := by
  have hdisj :
      (∑ η ∈ Finset.univ.filter (fun η : d → Bool ↦ η j = true), configWeight w η) +
        (∑ η ∈ Finset.univ.filter (fun η : d → Bool ↦ η j = false), configWeight w η) =
      ∑ η : d → Bool, configWeight w η := by
    rw [← Finset.sum_union]
    · congr 1; ext η; simp
    · rw [Finset.disjoint_filter]; intro η _ ht hf; rw [ht] at hf; cases hf
  rw [sum_configWeight_filter_true, sum_configWeight_eq_one] at hdisj; linarith

/-- Product Bernoulli entropy additivity:
$H(\pi(w)) = \sum_j \bigl(-w_j \log w_j - (1 - w_j)\log(1 - w_j)\bigr)$. -/
theorem configEntropy_eq_sum_bernoulli {d : Type*} [Fintype d] [DecidableEq d] (w : d → ℝ) :
    configEntropy w = ∑ j : d, (-w j * Real.log (w j) - (1 - w j) * Real.log (1 - w j)) := by
  have hterm : ∀ η : d → Bool,
      configWeight w η * Real.log (configWeight w η) =
        ∑ j : d, configWeight w η * Real.log (if η j then w j else 1 - w j) := fun η ↦ by
    by_cases h0 : configWeight w η = 0
    · simp [h0]
    · have hne : ∀ j ∈ (Finset.univ : Finset d), (if η j then w j else 1 - w j) ≠ 0 :=
        fun j hj hfj ↦ h0 (by rw [configWeight_def]; exact Finset.prod_eq_zero hj hfj)
      rw [configWeight_def, Real.log_prod hne, Finset.mul_sum]
  rw [configEntropy_def]; simp_rw [hterm]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsplit :
      (∑ η : d → Bool, configWeight w η * Real.log (if η j then w j else 1 - w j)) =
        (∑ η ∈ Finset.univ.filter (fun η : d → Bool ↦ η j = true),
            configWeight w η * Real.log (w j)) +
          (∑ η ∈ Finset.univ.filter (fun η : d → Bool ↦ η j = false),
            configWeight w η * Real.log (1 - w j)) := by
    have hunion : (Finset.univ : Finset (d → Bool)) =
        Finset.univ.filter (fun η : d → Bool ↦ η j = true) ∪
          Finset.univ.filter (fun η : d → Bool ↦ η j = false) := by ext η; simp
    have hdisj : Disjoint
        (Finset.univ.filter (fun η : d → Bool ↦ η j = true))
        (Finset.univ.filter (fun η : d → Bool ↦ η j = false)) := by
      rw [Finset.disjoint_filter]; intro η _ ht hf; rw [ht] at hf; cases hf
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun η hη ↦ by rw [(Finset.mem_filter.mp hη).2]; simp)
      (Finset.sum_congr rfl fun η hη ↦ by rw [(Finset.mem_filter.mp hη).2]; simp)
  rw [hsplit, ← Finset.sum_mul, ← Finset.sum_mul, sum_configWeight_filter_true,
    sum_configWeight_filter_false]; ring

/-- Differential entropy $H(p) = -\int p(y)\,\log p(y)\,\mathrm{d}\mu(y)$ with respect to a
reference measure $\mu$. -/
def densityDiffEntropy {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (p : Y → ℝ) : ℝ :=
  -∫ y, p y * Real.log (p y) ∂μ

/-- Definitional unfolding of `densityDiffEntropy`. -/
theorem densityDiffEntropy_def {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (p : Y → ℝ) :
    densityDiffEntropy μ p = -∫ y, p y * Real.log (p y) ∂μ := by rfl

/-- Translation invariance of differential entropy under any add-left-invariant reference measure:
$H(p_\varepsilon(\cdot - c)) = H(p_\varepsilon)$. -/
theorem densityDiffEntropy_translate {Y : Type*} [MeasurableSpace Y] [AddCommGroup Y]
    [MeasurableAdd₂ Y] (μ_ref : Measure Y) [μ_ref.IsAddLeftInvariant]
    (p_ε : Y → ℝ) (c : Y) :
    densityDiffEntropy μ_ref (fun y ↦ p_ε (y - c)) = densityDiffEntropy μ_ref p_ε := by
  have hsub : (fun y : Y ↦ p_ε (y - c) * Real.log (p_ε (y - c))) =
      fun y ↦ (fun z ↦ p_ε z * Real.log (p_ε z)) (-c + y) := funext fun y ↦ by rw [neg_add_eq_sub]
  rw [densityDiffEntropy_def, densityDiffEntropy_def, hsub,
    MeasureTheory.integral_add_left_eq_self (fun z ↦ p_ε z * Real.log (p_ε z)) (-c)]

/-- Relaxed stage observation density on the product cemetery space $(Y \cup \{c\})^d$:
$p(y \mid \theta, w, u) = \pi_{\eta(y)}(w)\,\prod_{j : \eta_j(y) = 1} p_{\varepsilon_j}(y_j - s_j)$.
-/
def hybridStageDensity {d Y : Type*} [Fintype d] [Sub Y]
    (p_ε : d → Y → ℝ) (shift : d → Y) (w : d → ℝ) (y : d → SensorObs Y) : ℝ :=
  configWeight w (obsConfig y) * ∏ j : d, Sum.elim (fun v ↦ p_ε j (v - shift j)) (fun _ ↦ 1) (y j)

/-- Definitional unfolding of `hybridStageDensity`. -/
theorem hybridStageDensity_def {d Y : Type*} [Fintype d] [Sub Y]
    (p_ε : d → Y → ℝ) (shift : d → Y) (w : d → ℝ) (y : d → SensorObs Y) :
    hybridStageDensity p_ε shift w y =
      configWeight w (obsConfig y) *
        ∏ j : d, Sum.elim (fun v ↦ p_ε j (v - shift j)) (fun _ ↦ 1) (y j) := by rfl

/-- Coordinate embedding `embedConfig η v : d → SensorObs Y` placing `Sum.inl (v ⟨j, hj⟩)` on active
sensors `η j = true` and the cemetery value `Sum.inr ()` on inactive sensors `η j = false`. -/
def embedConfig {d Y : Type*} (η : d → Bool) (v : {j : d // η j = true} → Y) : d → SensorObs Y :=
  fun j ↦ if h : η j = true then Sum.inl (v ⟨j, h⟩) else Sum.inr ()

/-- Definitional unfolding of `embedConfig`. -/
theorem embedConfig_def {d Y : Type*} (η : d → Bool) (v : {j : d // η j = true} → Y) :
    embedConfig η v = fun j ↦ if h : η j = true then Sum.inl (v ⟨j, h⟩) else Sum.inr () := by rfl

@[simp, grind =]
theorem obsConfig_embedConfig {d Y : Type*} (η : d → Bool) (v : {j : d // η j = true} → Y) :
    obsConfig (embedConfig η v) = η := by
  ext j; simp only [obsConfig_apply, embedConfig]
  split_ifs with h
  · simp [h]
  · simp [Bool.eq_false_iff.mpr h]

@[fun_prop]
theorem measurable_embedConfig {d Y : Type*} [MeasurableSpace Y] (η : d → Bool) :
    Measurable (embedConfig (d := d) (Y := Y) η) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_; dsimp only [embedConfig]
  split_ifs with h
  · exact measurable_inl.comp (measurable_pi_apply (⟨j, h⟩ : {k : d // η k = true}))
  · exact measurable_const

theorem hybridStageDensity_embedConfig {d Y : Type*} [Fintype d] [Sub Y]
    (p_ε : d → Y → ℝ) (shift : d → Y) (w : d → ℝ)
    (η : d → Bool) (v : {j : d // η j = true} → Y) :
    hybridStageDensity p_ε shift w (embedConfig η v) =
      configWeight w η * ∏ j : {j : d // η j = true}, p_ε j.1 (v j - shift j.1) := by
  classical
  rw [hybridStageDensity_def, obsConfig_embedConfig]; congr 1
  have h1 : (∏ j : d, Sum.elim (fun u ↦ p_ε j (u - shift j)) (fun _ ↦ 1) (embedConfig η v j)) =
      ∏ j : d, if h : η j = true then p_ε j (v ⟨j, h⟩ - shift j) else 1 :=
    Finset.prod_congr rfl fun j _ ↦ by dsimp only [embedConfig]; split_ifs <;> rfl
  have h2 : (∏ j : d, if h : η j = true then p_ε j (v ⟨j, h⟩ - shift j) else 1) =
      ∏ j ∈ Finset.univ.filter (fun j : d ↦ η j = true),
        if h : η j = true then p_ε j (v ⟨j, h⟩ - shift j) else 1 := by
    rw [Finset.prod_filter]
    exact Finset.prod_congr rfl fun j _ ↦ by by_cases h : η j = true <;> simp [h]
  rw [h1, h2]
  exact Finset.prod_bij (fun j hj ↦ (⟨j, (Finset.mem_filter.mp hj).2⟩ : {j : d // η j = true}))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
    (fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2])

private lemma measurableSet_obsConfig_eq {d Y : Type*} [Finite d] [MeasurableSpace Y]
    (η : d → Bool) : MeasurableSet {y : d → SensorObs Y | obsConfig y = η} := by
  have heq : {y : d → SensorObs Y | obsConfig y = η} =
      ⋂ j : d, (fun y : d → SensorObs Y ↦ isSensorActive (y j)) ⁻¹' {η j} := by
    ext y; simp [funext_iff]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    (measurable_isSensorActive.comp (measurable_pi_apply j)) (measurableSet_singleton (η j))

private lemma measurableEmbedding_embedConfig {d Y : Type*} [Finite d] [MeasurableSpace Y]
    (η : d → Bool) : MeasurableEmbedding (embedConfig (d := d) (Y := Y) η) := by
  refine ⟨?_, measurable_embedConfig η, fun s hs ↦ ?_⟩
  · intro v₁ v₂ h; ext ⟨j, hj⟩
    have hj_eq := congrFun h j; simp only [embedConfig, hj, ↓reduceDIte] at hj_eq
    exact Sum.inl.inj hj_eq
  · by_cases hY : Nonempty Y
    · obtain ⟨y₀⟩ := hY
      let r : (d → SensorObs Y) → {j : d // η j = true} → Y :=
        fun y j ↦ Sum.elim id (fun _ ↦ y₀) (y j.1)
      have hr : Measurable r := measurable_pi_iff.mpr fun j ↦
        (measurable_id.sumElim measurable_const).comp (measurable_pi_apply j.1)
      have himg : embedConfig η '' s = {y : d → SensorObs Y | obsConfig y = η} ∩ r ⁻¹' s := by
        ext y; simp only [mem_image, mem_inter_iff, Set.mem_ofPred_eq, mem_preimage]
        constructor
        · rintro ⟨v, hv, rfl⟩
          refine ⟨obsConfig_embedConfig η v, ?_⟩
          rwa [show r (embedConfig η v) = v by ext ⟨j, hj⟩; simp [r, embedConfig, hj]]
        · rintro ⟨hcfg, hr_mem⟩; refine ⟨r y, hr_mem, ?_⟩; ext j
          have hj_cfg : isSensorActive (y j) = η j := by
            simpa only [obsConfig_apply] using congrFun hcfg j
          dsimp only [embedConfig, r]; split_ifs with h
          · rw [h] at hj_cfg; obtain ⟨u, hu⟩ := isSensorActive_eq_true_iff.mp hj_cfg; simp [hu]
          · rw [Bool.eq_false_iff.mpr h] at hj_cfg
            exact (isSensorActive_eq_false_iff.mp hj_cfg).symm
      rw [himg]; exact (measurableSet_obsConfig_eq η).inter (hr hs)
    · rw [not_nonempty_iff] at hY
      by_cases hact : ∃ j : d, η j = true
      · obtain ⟨j₀, hj₀⟩ := hact
        have hempty : s = ∅ := by ext v; exact False.elim (hY.false (v ⟨j₀, hj₀⟩))
        rw [hempty, image_empty]; exact MeasurableSet.empty
      · push Not at hact
        by_cases hsne : s.Nonempty
        · obtain ⟨v₀, hv₀⟩ := hsne
          have himg : embedConfig η '' s = {y : d → SensorObs Y | obsConfig y = η} := by
            ext y; simp only [mem_image, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨v, _, rfl⟩; exact obsConfig_embedConfig η v
            · intro hcfg; refine ⟨v₀, hv₀, ?_⟩; ext j
              have hj_cfg : isSensorActive (y j) = η j := by
                simpa only [obsConfig_apply] using congrFun hcfg j
              rw [Bool.eq_false_iff.mpr (hact j)] at hj_cfg
              simp [embedConfig, hact j, (isSensorActive_eq_false_iff.mp hj_cfg).symm]
          rw [himg]; exact measurableSet_obsConfig_eq η
        · rw [not_nonempty_iff_eq_empty] at hsne; rw [hsne, image_empty]; exact MeasurableSet.empty

/-- Exact decomposition of the product cemetery reference measure
$\bigotimes_{j \in d} (\mu_{\mathrm{ref}} \oplus \delta_c)$ into the finite sum of configuration
pushforwards over $\eta \in \{0, 1\}^d$. -/
theorem pi_sensorRefMeasure_eq_sum_map {d Y : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Y] (μ_ref : Measure Y) [SigmaFinite μ_ref] :
    Measure.pi (fun _ : d ↦ sensorRefMeasure μ_ref) =
      ∑ η : d → Bool,
        (Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref).map (embedConfig η) := by
  refine Measure.pi_eq (μ := fun _ : d ↦ sensorRefMeasure μ_ref) fun s hs ↦ ?_
  rw [FunLike.coe_sum, Finset.sum_apply]
  have hterm : ∀ η : d → Bool,
      ((Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref).map (embedConfig η)) (univ.pi s) =
        ∏ j : d,
          if η j = true then μ_ref (Sum.inl ⁻¹' s j) else Measure.dirac (Sum.inr ()) (s j) := by
    intro η
    rw [Measure.map_apply (measurable_embedConfig η) (MeasurableSet.univ_pi hs)]
    by_cases h_inact : ∀ j : d, η j = false → (Sum.inr () : SensorObs Y) ∈ s j
    · have hpre : embedConfig η ⁻¹' univ.pi s =
          univ.pi (fun j : {j : d // η j = true} ↦ Sum.inl ⁻¹' s j.1) := by
        ext v; simp only [mem_preimage, mem_univ_pi]
        refine ⟨fun hv ⟨j, hj⟩ ↦ by simpa [embedConfig, hj] using hv j, fun hv j ↦ ?_⟩
        dsimp only [embedConfig]; split_ifs with hj
        · exact hv ⟨j, hj⟩
        · exact h_inact j (Bool.eq_false_iff.mpr hj)
      rw [hpre, Measure.pi_pi]
      have hrhs : (∏ j : d,
          if η j = true then μ_ref (Sum.inl ⁻¹' s j) else Measure.dirac (Sum.inr ()) (s j)) =
          ∏ j ∈ Finset.univ.filter (fun j : d ↦ η j = true), μ_ref (Sum.inl ⁻¹' s j) := by
        rw [Finset.prod_filter]; refine Finset.prod_congr rfl fun j _ ↦ ?_
        split_ifs with hj
        · rfl
        · rw [Measure.dirac_apply' _ (hs j),
            indicator_of_mem (h_inact j (Bool.eq_false_iff.mpr hj)), Pi.one_apply]
      rw [hrhs]; symm
      exact Finset.prod_bij (fun j hj ↦ (⟨j, (Finset.mem_filter.mp hj).2⟩ : {j : d // η j = true}))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩) (fun _ _ ↦ rfl)
    · push Not at h_inact; obtain ⟨j₀, hj₀_f, hj₀_not⟩ := h_inact
      have hpre : embedConfig η ⁻¹' univ.pi s = ∅ := by
        ext v; simp only [mem_preimage, mem_univ_pi, mem_empty_iff_false, iff_false, not_forall]
        exact ⟨j₀, by simp [embedConfig, hj₀_f, hj₀_not]⟩
      rw [hpre, measure_empty]; symm
      exact Finset.prod_eq_zero (Finset.mem_univ j₀)
        (by simp [hj₀_f, Measure.dirac_apply' _ (hs j₀), hj₀_not])
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun j (b : Bool) ↦
    if b = true then μ_ref (Sum.inl ⁻¹' s j) else Measure.dirac (Sum.inr ()) (s j))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_bool, sensorRefMeasure_def, add_apply,
    Measure.map_apply measurable_inl (hs j)]; simp

/-- Integrability criterion on the product cemetery space: `g` is integrable with respect to
`Measure.pi (fun _ : d ↦ sensorRefMeasure μ_ref)` iff for every configuration $\eta$,
`v ↦ g (embedConfig η v)` is integrable with respect to the active-sensor product measure. -/
theorem integrable_pi_sensorRefMeasure_iff {d Y : Type*} [Fintype d] [MeasurableSpace Y]
    (μ_ref : Measure Y) [SigmaFinite μ_ref] {g : (d → SensorObs Y) → ℝ} :
    Integrable g (Measure.pi fun _ : d ↦ sensorRefMeasure μ_ref) ↔
      ∀ η : d → Bool,
        Integrable (fun v : {j : d // η j = true} → Y ↦ g (embedConfig η v))
          (Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref) := by
  classical
  rw [pi_sensorRefMeasure_eq_sum_map μ_ref, integrable_finsetSum_measure]
  exact ⟨fun h η ↦ (measurableEmbedding_embedConfig η).integrable_map_iff.mp
      (h η (Finset.mem_univ η)),
    fun h η _ ↦ (measurableEmbedding_embedConfig η).integrable_map_iff.mpr (h η)⟩

/-- Exact configuration-sum decomposition of Bochner integrals on the product cemetery space
$(Y \cup \{c\})^d$. -/
theorem integral_pi_sensorRefMeasure {d Y : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Y] (μ_ref : Measure Y) [SigmaFinite μ_ref] {g : (d → SensorObs Y) → ℝ}
    (hg : ∀ η : d → Bool,
      Integrable (fun v : {j : d // η j = true} → Y ↦ g (embedConfig η v))
        (Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref)) :
    ∫ y, g y ∂(Measure.pi fun _ : d ↦ sensorRefMeasure μ_ref) =
      ∑ η : d → Bool,
        ∫ v : {j : d // η j = true} → Y, g (embedConfig η v)
          ∂(Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref) := by
  rw [pi_sensorRefMeasure_eq_sum_map μ_ref, integral_finsetSum_measure]
  · exact Finset.sum_congr rfl fun η _ ↦ (measurableEmbedding_embedConfig η).integral_map g
  · exact fun η _ ↦ (measurableEmbedding_embedConfig η).integrable_map_iff.mpr (hg η)

private lemma prod_mul_log_prod_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) :
    (∏ i : ι, a i) * Real.log (∏ i : ι, a i) =
      ∑ i : ι, ∏ j : ι, if j = i then a j * Real.log (a j) else a j := by
  by_cases h0 : ∏ i : ι, a i = 0
  · rw [h0, zero_mul]; symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp h0
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by split_ifs <;> simp [hk])
  · have hne : ∀ i ∈ (Finset.univ : Finset ι), a i ≠ 0 :=
      fun i hi hfi ↦ h0 (Finset.prod_eq_zero hi hfi)
    rw [Real.log_prod hne, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ
        (fun j ↦ if j = i then a j * Real.log (a j) else a j) (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have herase :
        (∏ j ∈ Finset.univ.erase i, if j = i then a j * Real.log (a j) else a j) =
          ∏ j ∈ Finset.univ.erase i, a j :=
      Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
    rw [herase]; ring

private lemma integrable_mul_log_prod_of_density {ι Y : Type*} [Fintype ι] [MeasurableSpace Y]
    (μ_ref : Measure Y) [SigmaFinite μ_ref] {q : ι → Y → ℝ}
    (hq_int : ∀ i, Integrable (q i) μ_ref)
    (hq_log : ∀ i, Integrable (fun y ↦ q i y * Real.log (q i y)) μ_ref) :
    Integrable (fun v : ι → Y ↦ (∏ i : ι, q i (v i)) * Real.log (∏ i : ι, q i (v i)))
      (Measure.pi fun _ : ι ↦ μ_ref) := by
  classical
  rw [show (fun v : ι → Y ↦ (∏ i : ι, q i (v i)) * Real.log (∏ i : ι, q i (v i))) =
      fun v ↦ ∑ i : ι, ∏ j : ι, if j = i then q j (v j) * Real.log (q j (v j)) else q j (v j)
    from funext fun v ↦ prod_mul_log_prod_eq_sum (fun i ↦ q i (v i))]
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  exact Integrable.fintype_prod
    (f := fun j y ↦ if j = i then q j y * Real.log (q j y) else q j y)
    fun j ↦ by split_ifs; exacts [hq_log j, hq_int j]

private lemma integral_mul_log_prod_of_density {ι Y : Type*} [Fintype ι] [MeasurableSpace Y]
    (μ_ref : Measure Y) [SigmaFinite μ_ref] {q : ι → Y → ℝ}
    (hq_int : ∀ i, Integrable (q i) μ_ref) (hq_one : ∀ i, ∫ y, q i y ∂μ_ref = 1)
    (hq_log : ∀ i, Integrable (fun y ↦ q i y * Real.log (q i y)) μ_ref) :
    ∫ v : ι → Y, (∏ i : ι, q i (v i)) * Real.log (∏ i : ι, q i (v i))
        ∂(Measure.pi fun _ : ι ↦ μ_ref) =
      ∑ i : ι, ∫ y, q i y * Real.log (q i y) ∂μ_ref := by
  classical
  rw [show (fun v : ι → Y ↦ (∏ i : ι, q i (v i)) * Real.log (∏ i : ι, q i (v i))) =
      fun v ↦ ∑ i : ι, ∏ j : ι, if j = i then q j (v j) * Real.log (q j (v j)) else q j (v j)
    from funext fun v ↦ prod_mul_log_prod_eq_sum (fun i ↦ q i (v i))]
  rw [integral_finsetSum Finset.univ fun i _ ↦ Integrable.fintype_prod
    (f := fun j y ↦ if j = i then q j y * Real.log (q j y) else q j y)
    fun j ↦ by split_ifs; exacts [hq_log j, hq_int j]]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let f : ι → Y → ℝ := fun j y ↦ if j = i then q j y * Real.log (q j y) else q j y
  change ∫ v : ι → Y, (∏ j : ι, f j (v j)) ∂(Measure.pi fun _ : ι ↦ μ_ref) = _
  rw [integral_fintype_prod_eq_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have h1 : (∏ j ∈ Finset.univ.erase i, ∫ x, f j x ∂μ_ref) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by simp [f, (Finset.mem_erase.mp hj).1, hq_one j]
  simp [f, h1]

private lemma mul_log_mul_split (a b : ℝ) :
    (a * b) * Real.log (a * b) = (a * Real.log a) * b + a * (b * Real.log b) := by
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · rw [Real.log_mul ha hb]; ring

/-- **Hybrid observation conditional entropy identity** on the product cemetery space:
$$H(y \mid \theta, w, u) = H(\pi(w)) + \sum_{j \in d} w_j\, H(\varepsilon_j).$$
Each active sensor contributes a shifted probability density
$y_j \mapsto p_{\varepsilon_j}(y_j - s_j)$ whose differential entropy equals $H(\varepsilon_j)$ by
translation invariance of $\mu_{\mathrm{ref}}$. -/
theorem densityDiffEntropy_hybridStageDensity {d Y : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Y] [AddCommGroup Y] [MeasurableAdd₂ Y]
    (μ_ref : Measure Y) [SigmaFinite μ_ref] [μ_ref.IsAddLeftInvariant]
    {p_ε : d → Y → ℝ} (shift : d → Y) {w : d → ℝ}
    (hp_int : ∀ j, Integrable (p_ε j) μ_ref)
    (hp_one : ∀ j, ∫ y, p_ε j y ∂μ_ref = 1)
    (hp_log : ∀ j, Integrable (fun y ↦ p_ε j y * Real.log (p_ε j y)) μ_ref) :
    densityDiffEntropy (Measure.pi fun _ : d ↦ sensorRefMeasure μ_ref)
      (hybridStageDensity p_ε shift w) =
      configEntropy w + ∑ j : d, w j * densityDiffEntropy μ_ref (p_ε j) := by
  let q (j : d) (y : Y) : ℝ := p_ε j (y - shift j)
  have hq_int (j : d) : Integrable (q j) μ_ref := by
    rw [show q j = fun y ↦ p_ε j (-shift j + y) from funext fun y ↦ by simp [q, neg_add_eq_sub]]
    exact (hp_int j).comp_add_left (-shift j)
  have hq_one (j : d) : ∫ y, q j y ∂μ_ref = 1 := by
    rw [show q j = fun y ↦ p_ε j (-shift j + y) from funext fun y ↦ by simp [q, neg_add_eq_sub],
      MeasureTheory.integral_add_left_eq_self (p_ε j) (-shift j), hp_one j]
  have hq_log (j : d) : Integrable (fun y ↦ q j y * Real.log (q j y)) μ_ref := by
    rw [show (fun y ↦ q j y * Real.log (q j y)) =
        fun y ↦ (fun z ↦ p_ε j z * Real.log (p_ε j z)) (-shift j + y)
      from funext fun y ↦ by simp [q, neg_add_eq_sub]]
    exact (hp_log j).comp_add_left (-shift j)
  have hq_ent (j : d) :
      ∫ y, q j y * Real.log (q j y) ∂μ_ref = -densityDiffEntropy μ_ref (p_ε j) := by
    have h := densityDiffEntropy_translate μ_ref (p_ε j) (shift j)
    rw [densityDiffEntropy_def] at h
    dsimp only [q]; linarith
  have hcfg_int : ∀ η : d → Bool,
      Integrable (fun v : {j : d // η j = true} → Y ↦
        hybridStageDensity p_ε shift w (embedConfig η v) *
          Real.log (hybridStageDensity p_ε shift w (embedConfig η v)))
        (Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref) := fun η ↦ by
    simp_rw [hybridStageDensity_embedConfig, mul_log_mul_split]
    exact ((Integrable.fintype_prod (fun j : {j : d // η j = true} ↦ hq_int j.1)).const_mul _).add
      ((integrable_mul_log_prod_of_density μ_ref (fun j : {j : d // η j = true} ↦ hq_int j.1)
        (fun j : {j : d // η j = true} ↦ hq_log j.1)).const_mul _)
  rw [densityDiffEntropy_def, integral_pi_sensorRefMeasure μ_ref hcfg_int]
  have hterm : ∀ η : d → Bool,
      ∫ v : {j : d // η j = true} → Y,
          hybridStageDensity p_ε shift w (embedConfig η v) *
            Real.log (hybridStageDensity p_ε shift w (embedConfig η v))
          ∂(Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref) =
        configWeight w η * Real.log (configWeight w η) -
          configWeight w η *
            ∑ j ∈ Finset.univ.filter (fun j : d ↦ η j = true),
              densityDiffEntropy μ_ref (p_ε j) := by
    intro η
    simp_rw [hybridStageDensity_embedConfig, mul_log_mul_split]
    have h1 := (Integrable.fintype_prod (fun j : {j : d // η j = true} ↦ hq_int j.1)).const_mul
      (configWeight w η * Real.log (configWeight w η))
    have h2 := (integrable_mul_log_prod_of_density μ_ref
      (fun j : {j : d // η j = true} ↦ hq_int j.1)
      (fun j : {j : d // η j = true} ↦ hq_log j.1)).const_mul (configWeight w η)
    change ∫ v, (configWeight w η * Real.log (configWeight w η) *
        ∏ j : {j : d // η j = true}, q j.1 (v j) +
        configWeight w η * ((∏ j : {j : d // η j = true}, q j.1 (v j)) *
          Real.log (∏ j : {j : d // η j = true}, q j.1 (v j))))
        ∂(Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref) = _
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
      integral_fintype_prod_eq_prod, Finset.prod_eq_one (fun j _ ↦ hq_one j.1), mul_one,
      integral_mul_log_prod_of_density μ_ref
        (fun j : {j : d // η j = true} ↦ hq_int j.1)
        (fun j : {j : d // η j = true} ↦ hq_one j.1)
        (fun j : {j : d // η j = true} ↦ hq_log j.1)]
    have hsum_sub :
        (∑ j : {j : d // η j = true}, ∫ y, q j.1 y * Real.log (q j.1 y) ∂μ_ref) =
          -∑ j ∈ Finset.univ.filter (fun j : d ↦ η j = true),
            densityDiffEntropy μ_ref (p_ε j) := by
      simp_rw [hq_ent, Finset.sum_neg_distrib]; congr 1; symm
      exact Finset.sum_bij (fun j hj ↦ (⟨j, (Finset.mem_filter.mp hj).2⟩ : {j : d // η j = true}))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩) (fun _ _ ↦ rfl)
    rw [hsum_sub]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, neg_sub, sub_eq_add_neg, add_comm]
  rw [configEntropy_def]; congr 1; simp_rw [Finset.mul_sum]
  have hswap :
      (∑ η : d → Bool, ∑ j ∈ Finset.univ.filter (fun j : d ↦ η j = true),
          configWeight w η * densityDiffEntropy μ_ref (p_ε j)) =
        ∑ j : d, (∑ η ∈ Finset.univ.filter (fun η : d → Bool ↦ η j = true), configWeight w η) *
          densityDiffEntropy μ_ref (p_ε j) := by
    simp_rw [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
  rw [hswap]; exact Finset.sum_congr rfl fun j _ ↦ by rw [sum_configWeight_filter_true]

/-- Active-sensor predictive density for fixed configuration $\eta$:
$p_\eta(v \mid q) = \int_\Theta \prod_{j : \eta_j = 1} p_{\varepsilon_j}(v_j - s_j(\theta))\,
dq(\theta)$. -/
def configPredictiveDensity {Θ d Y : Type*} [Fintype d] [MeasurableSpace Θ] [Sub Y]
    (q : Measure Θ) (p_ε : d → Y → ℝ) (shift : Θ → d → Y) (η : d → Bool)
    (v : {j : d // η j = true} → Y) : ℝ :=
  ∫ θ, ∏ j : {j : d // η j = true}, p_ε j.1 (v j - shift θ j.1) ∂q

/-- Definitional unfolding of `configPredictiveDensity`. -/
theorem configPredictiveDensity_def {Θ d Y : Type*} [Fintype d] [MeasurableSpace Θ] [Sub Y]
    (q : Measure Θ) (p_ε : d → Y → ℝ) (shift : Θ → d → Y) (η : d → Bool)
    (v : {j : d // η j = true} → Y) :
    configPredictiveDensity q p_ε shift η v =
      ∫ θ, ∏ j : {j : d // η j = true}, p_ε j.1 (v j - shift θ j.1) ∂q := by rfl

/-- On the null configuration $\eta \equiv \mathrm{false}$, the configuration predictive density is
identically $1$ for any probability distribution $q$. -/
theorem configPredictiveDensity_const_false {Θ d Y : Type*} [Fintype d] [MeasurableSpace Θ] [Sub Y]
    (q : Measure Θ) [IsProbabilityMeasure q] (p_ε : d → Y → ℝ) (shift : Θ → d → Y)
    (v : {j : d // (fun _ : d ↦ false) j = true} → Y) :
    configPredictiveDensity q p_ε shift (fun _ ↦ false) v = 1 := by
  have hempty : IsEmpty {j : d // (fun _ : d ↦ false) j = true} := ⟨fun ⟨_, h⟩ ↦ by cases h⟩
  simp [configPredictiveDensity_def]

/-- Predictive cross-entropy rate term for a fixed configuration $\eta$:
$-\int p_\eta(v \mid q)\,\log p_\eta(v \mid q)\,d\mu_{\mathrm{ref}}^{\otimes \eta}(v)$. -/
def configRateTerm {Θ d Y : Type*} [Fintype d] [MeasurableSpace Θ] [MeasurableSpace Y] [Sub Y]
    (q : Measure Θ) (μ_ref : Measure Y) (p_ε : d → Y → ℝ) (shift : Θ → d → Y) (η : d → Bool) : ℝ :=
  densityDiffEntropy (Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref)
    (configPredictiveDensity q p_ε shift η)

/-- Definitional unfolding of `configRateTerm`. -/
theorem configRateTerm_def {Θ d Y : Type*} [Fintype d] [MeasurableSpace Θ] [MeasurableSpace Y]
    [Sub Y] (q : Measure Θ) (μ_ref : Measure Y) (p_ε : d → Y → ℝ) (shift : Θ → d → Y)
    (η : d → Bool) :
    configRateTerm q μ_ref p_ε shift η =
      densityDiffEntropy (Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref)
        (configPredictiveDensity q p_ε shift η) := by rfl

/-- Null-configuration vanishing: the $\eta \equiv \mathrm{false}$ term in the configuration-wise
mutual-information rate is identically $0$. -/
@[simp, grind =]
theorem configRateTerm_const_false {Θ d Y : Type*} [Fintype d] [MeasurableSpace Θ]
    [MeasurableSpace Y] [Sub Y] (q : Measure Θ) [IsProbabilityMeasure q]
    (μ_ref : Measure Y) (p_ε : d → Y → ℝ) (shift : Θ → d → Y) :
    configRateTerm q μ_ref p_ε shift (fun _ ↦ false) = 0 := by
  rw [configRateTerm_def, densityDiffEntropy_def]; simp [configPredictiveDensity_const_false]

/-- Configuration-wise instantaneous mutual-information rate after cancellation of $H(\pi(w))$:
$$I_{\mathrm{rate}}(w) = \sum_{\eta \in \{0, 1\}^d} \pi_\eta(w)\,H(p_\eta(\cdot \mid q)) -
\sum_{j \in d} w_j\,H(\varepsilon_j).$$ -/
def hybridMutualInfoRate {Θ d Y : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Θ] [MeasurableSpace Y] [Sub Y]
    (q : Measure Θ) (μ_ref : Measure Y) (p_ε : d → Y → ℝ) (shift : Θ → d → Y)
    (w : d → ℝ) : ℝ :=
  (∑ η : d → Bool, configWeight w η * configRateTerm q μ_ref p_ε shift η) -
    ∑ j : d, w j * densityDiffEntropy μ_ref (p_ε j)

/-- Definitional unfolding of `hybridMutualInfoRate`. -/
theorem hybridMutualInfoRate_def {Θ d Y : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Θ] [MeasurableSpace Y] [Sub Y]
    (q : Measure Θ) (μ_ref : Measure Y) (p_ε : d → Y → ℝ) (shift : Θ → d → Y) (w : d → ℝ) :
    hybridMutualInfoRate q μ_ref p_ε shift w =
      (∑ η : d → Bool, configWeight w η * configRateTerm q μ_ref p_ε shift η) -
        ∑ j : d, w j * densityDiffEntropy μ_ref (p_ε j) := by rfl

/-- **Exact cancellation of `configEntropy w` in the relaxed mutual information**:
$H(y \mid w, u) - \mathbb{E}_{\theta \sim q}[H(y \mid \theta, w, u)]$ equals
`hybridMutualInfoRate q μ_ref p_ε shift w`, with the discrete configuration entropy $H(\pi(w))$
cancelling identically between the marginal and conditional entropies. -/
theorem densityDiffEntropy_marginal_sub_conditional_eq {Θ d Y : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Θ] [MeasurableSpace Y] [AddCommGroup Y] [MeasurableAdd₂ Y]
    (q : Measure Θ) [IsProbabilityMeasure q]
    (μ_ref : Measure Y) [SigmaFinite μ_ref] [μ_ref.IsAddLeftInvariant]
    {p_ε : d → Y → ℝ} (shift : Θ → d → Y) {w : d → ℝ}
    (hp_int : ∀ j, Integrable (p_ε j) μ_ref)
    (hp_one : ∀ j, ∫ y, p_ε j y ∂μ_ref = 1)
    (hp_log : ∀ j, Integrable (fun y ↦ p_ε j y * Real.log (p_ε j y)) μ_ref)
    (hmarg_int : ∀ η : d → Bool,
      Integrable (configPredictiveDensity q p_ε shift η)
        (Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref))
    (hmarg_one : ∀ η : d → Bool,
      ∫ v : {j : d // η j = true} → Y, configPredictiveDensity q p_ε shift η v
        ∂(Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref) = 1)
    (hmarg_log : ∀ η : d → Bool,
      Integrable (fun v : {j : d // η j = true} → Y ↦
        configPredictiveDensity q p_ε shift η v *
          Real.log (configPredictiveDensity q p_ε shift η v))
        (Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref)) :
    densityDiffEntropy (Measure.pi fun _ : d ↦ sensorRefMeasure μ_ref)
        (fun y ↦ ∫ θ, hybridStageDensity p_ε (shift θ) w y ∂q) -
      ∫ θ, densityDiffEntropy (Measure.pi fun _ : d ↦ sensorRefMeasure μ_ref)
        (hybridStageDensity p_ε (shift θ) w) ∂q =
      hybridMutualInfoRate q μ_ref p_ε shift w := by
  have hcond : ∀ θ : Θ,
      densityDiffEntropy (Measure.pi fun _ : d ↦ sensorRefMeasure μ_ref)
        (hybridStageDensity p_ε (shift θ) w) =
      configEntropy w + ∑ j : d, w j * densityDiffEntropy μ_ref (p_ε j) := fun θ ↦
    densityDiffEntropy_hybridStageDensity μ_ref (shift θ) hp_int hp_one hp_log
  have hcond_int :
      ∫ θ, densityDiffEntropy (Measure.pi fun _ : d ↦ sensorRefMeasure μ_ref)
        (hybridStageDensity p_ε (shift θ) w) ∂q =
      configEntropy w + ∑ j : d, w j * densityDiffEntropy μ_ref (p_ε j) := by
    simp_rw [hcond]; rw [integral_const, probReal_univ, one_smul]
  have hmarg_embed : ∀ (η : d → Bool) (v : {j : d // η j = true} → Y),
      (∫ θ, hybridStageDensity p_ε (shift θ) w (embedConfig η v) ∂q) =
        configWeight w η * configPredictiveDensity q p_ε shift η v := fun η v ↦ by
    simp_rw [hybridStageDensity_embedConfig, integral_const_mul, configPredictiveDensity_def]
  have hmarg_cfg_int : ∀ η : d → Bool,
      Integrable (fun v : {j : d // η j = true} → Y ↦
        (∫ θ, hybridStageDensity p_ε (shift θ) w (embedConfig η v) ∂q) *
          Real.log (∫ θ, hybridStageDensity p_ε (shift θ) w (embedConfig η v) ∂q))
        (Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref) := fun η ↦ by
    simp_rw [hmarg_embed, mul_log_mul_split]
    exact ((hmarg_int η).const_mul _).add ((hmarg_log η).const_mul _)
  have hmarg_ent :
      densityDiffEntropy (Measure.pi fun _ : d ↦ sensorRefMeasure μ_ref)
          (fun y ↦ ∫ θ, hybridStageDensity p_ε (shift θ) w y ∂q) =
        configEntropy w +
          ∑ η : d → Bool, configWeight w η * configRateTerm q μ_ref p_ε shift η := by
    rw [densityDiffEntropy_def, integral_pi_sensorRefMeasure μ_ref hmarg_cfg_int]
    have hterm : ∀ η : d → Bool,
        ∫ v : {j : d // η j = true} → Y,
            (∫ θ, hybridStageDensity p_ε (shift θ) w (embedConfig η v) ∂q) *
              Real.log (∫ θ, hybridStageDensity p_ε (shift θ) w (embedConfig η v) ∂q)
            ∂(Measure.pi fun _ : {j : d // η j = true} ↦ μ_ref) =
          configWeight w η * Real.log (configWeight w η) -
            configWeight w η * configRateTerm q μ_ref p_ε shift η := fun η ↦ by
      simp_rw [hmarg_embed, mul_log_mul_split]
      rw [integral_add ((hmarg_int η).const_mul _) ((hmarg_log η).const_mul _),
        integral_const_mul, integral_const_mul, hmarg_one η, mul_one,
        configRateTerm_def, densityDiffEntropy_def]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, neg_sub]
    rw [configEntropy_def]; ring
  rw [hmarg_ent, hcond_int, hybridMutualInfoRate_def]; ring

/-- For $n_{\mathrm{exp}} = 2$ sensors, excluding the vanishing null configuration
`![false, false]` leaves exactly the three active configurations `![true, false]`,
`![false, true]`, and `![true, true]`. -/
theorem hybridMutualInfoRate_fin_two {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y] [Sub Y]
    (q : Measure Θ) [IsProbabilityMeasure q] (μ_ref : Measure Y)
    (p_ε : Fin 2 → Y → ℝ) (shift : Θ → Fin 2 → Y) (w : Fin 2 → ℝ) :
    hybridMutualInfoRate q μ_ref p_ε shift w =
      w 0 * (1 - w 1) * configRateTerm q μ_ref p_ε shift ![true, false] +
        (1 - w 0) * w 1 * configRateTerm q μ_ref p_ε shift ![false, true] +
        w 0 * w 1 * configRateTerm q μ_ref p_ε shift ![true, true] -
        (w 0 * densityDiffEntropy μ_ref (p_ε 0) + w 1 * densityDiffEntropy μ_ref (p_ε 1)) := by
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun η ↦ (η 0, η 1), invFun := fun b ↦ ![b.1, b.2]
      left_inv := fun η ↦ by ext i; fin_cases i <;> rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hsum_cfg :
      (∑ η : Fin 2 → Bool, configWeight w η * configRateTerm q μ_ref p_ε shift η) =
        ∑ b : Bool × Bool,
          configWeight w ![b.1, b.2] * configRateTerm q μ_ref p_ε shift ![b.1, b.2] := by
    simpa [e] using (Equiv.sum_comp e.symm
      (fun η : Fin 2 → Bool ↦ configWeight w η * configRateTerm q μ_ref p_ε shift η)).symm
  rw [hybridMutualInfoRate_def, hsum_cfg, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool, Fin.sum_univ_two]
  rw [show (![false, false] : Fin 2 → Bool) = fun _ ↦ false by ext i; fin_cases i <;> rfl,
    configRateTerm_const_false, mul_zero, add_zero]
  simp only [configWeight_def, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    ↓reduceIte, Bool.false_eq_true]; ring

end EntropyDecomposition

/-! ### Section 2: End-to-end coupled harmonic oscillator benchmark bridge -/

section BenchmarkBridge

/-- Vector-valued sensor map on `EuclideanSpace ℝ (Fin 1)` corresponding to sensor `j : Fin 2`
(`harmonicSensor1` for `j = 0`, `harmonicSensor2` for `j = 1`) of the coupled harmonic oscillator.
-/
def harmonicSensorVec (j : Fin 2) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![if j = 0 then harmonicSensor1 x else harmonicSensor2 x]

/-- Definitional unfolding of `harmonicSensorVec`. -/
theorem harmonicSensorVec_def (j : Fin 2) (x : EuclideanSpace ℝ (Fin 4)) :
    harmonicSensorVec j x =
      WithLp.toLp 2 ![if j = 0 then harmonicSensor1 x else harmonicSensor2 x] := by rfl

@[fun_prop]
theorem measurable_harmonicSensorVec (j : Fin 2) : Measurable (harmonicSensorVec j) :=
  ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i; fin_cases j
    · simpa only [Fin.zero_eta, ↓reduceIte, Matrix.cons_val_zero, harmonicSensor1_apply] using
        PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 0
    · simpa only [Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero,
        harmonicSensor2_apply] using PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 1)).measurable

private lemma abs_coord_le_norm_euc {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |z i| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i

private lemma continuous_controlledStateTraj_harmonicOscillator {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 1)} (hT : 0 ≤ T) (hu_meas : Measurable u)
    (hu_unit : ∀ t ∈ Icc 0 T, u t 0 ∈ Icc (0 : ℝ) 1) (x₀ : EuclideanSpace ℝ (Fin 4))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      controlledStateTraj
        (isCaratheodoryLipschitzOn_harmonicOscillatorRHS_unitControl θ hT hu_meas hu_unit)
        x₀ t) := by
  let hf := fun θ : EuclideanSpace ℝ (Fin 2) ↦
    isCaratheodoryLipschitzOn_harmonicOscillatorRHS_unitControl θ hT hu_meas hu_unit
  rw [continuous_iff_continuousAt]; intro θ₀; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨Bx, hBx⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_controlledStateTraj (hf θ₀) x₀)
  let M : ℝ := max Bx 0
  let L₀ : ℝ := harmonicLipschitzConst θ₀
  let C : ℝ := 2 * M * T * Real.exp ((L₀ + 4) * T) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε hC_pos), fun θ hθ ↦ ?_⟩
  rw [dist_eq_norm] at hθ ⊢
  have hθ_le_one : ‖θ - θ₀‖ ≤ 1 := (lt_of_lt_of_le hθ (min_le_left _ _)).le
  have hθ_lt_div : ‖θ - θ₀‖ < ε / C := lt_of_lt_of_le hθ (min_le_right _ _)
  have hbound := ODE.norm_sub_le_of_eq_add_intervalIntegral
    (f₁ := fun s y ↦ harmonicOscillatorRHS y (u s) θ s)
    (f₂ := fun s y ↦ harmonicOscillatorRHS y (u s) θ₀ s)
    (x₁ := controlledStateTraj (hf θ) x₀) (x₂ := controlledStateTraj (hf θ₀) x₀) (hf θ)
    (continuousOn_controlledStateTraj (hf θ) x₀) (continuousOn_controlledStateTraj (hf θ₀) x₀)
    ((hf θ₀).integrableOn_comp (continuousOn_controlledStateTraj (hf θ₀) x₀))
    (fun r hr ↦ by
      rw [controlledStateTraj_zero (hf θ) x₀]
      exact controlledStateTraj_eq_add_intervalIntegral (hf θ) x₀ r hr)
    (fun r hr ↦ by
      rw [controlledStateTraj_zero (hf θ₀) x₀]
      exact controlledStateTraj_eq_add_intervalIntegral (hf θ₀) x₀ r hr)
    t ht
  have hθ0_le : |θ 0 - θ₀ 0| ≤ ‖θ - θ₀‖ := abs_coord_le_norm_euc (θ - θ₀) 0
  have hθ1_le : |θ 1 - θ₀ 1| ≤ ‖θ - θ₀‖ := abs_coord_le_norm_euc (θ - θ₀) 1
  have hdiff_pt : ∀ s ∈ Icc 0 T,
      ‖harmonicOscillatorRHS (controlledStateTraj (hf θ₀) x₀ s) (u s) θ s -
        harmonicOscillatorRHS (controlledStateTraj (hf θ₀) x₀ s) (u s) θ₀ s‖ ≤
        2 * M * ‖θ - θ₀‖ := fun s hs ↦ by
    set d := harmonicOscillatorRHS (controlledStateTraj (hf θ₀) x₀ s) (u s) θ s -
      harmonicOscillatorRHS (controlledStateTraj (hf θ₀) x₀ s) (u s) θ₀ s
    have hxs0 : |controlledStateTraj (hf θ₀) x₀ s 0| ≤ M :=
      (abs_coord_le_norm_euc _ 0).trans ((hBx s hs).trans (le_max_left Bx 0))
    have hxs1 : |controlledStateTraj (hf θ₀) x₀ s 1| ≤ M :=
      (abs_coord_le_norm_euc _ 1).trans ((hBx s hs).trans (le_max_left Bx 0))
    have hd2 : |d 2| ≤ M * ‖θ - θ₀‖ := by
      rw [show d 2 = -(θ 0 - θ₀ 0) * controlledStateTraj (hf θ₀) x₀ s 0 by
        simp only [d, PiLp.sub_apply, harmonicOscillatorRHS_apply_two]; ring, abs_mul, abs_neg]
      exact (mul_le_mul hθ0_le hxs0 (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
    have hd3 : |d 3| ≤ M * ‖θ - θ₀‖ := by
      rw [show d 3 = -(θ 1 - θ₀ 1) * controlledStateTraj (hf θ₀) x₀ s 1 by
        simp only [d, PiLp.sub_apply, harmonicOscillatorRHS_apply_three]; ring, abs_mul, abs_neg]
      exact (mul_le_mul hθ1_le hxs1 (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
    have hsq : ‖d‖ ^ 2 ≤ (2 * M * ‖θ - θ₀‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp only [Real.norm_eq_abs]
      rw [show d 0 = 0 by simp [d], show d 1 = 0 by simp [d], abs_zero]
      nlinarith [pow_le_pow_left₀ (abs_nonneg _) hd2 2, pow_le_pow_left₀ (abs_nonneg _) hd3 2,
        sq_nonneg (M * ‖θ - θ₀‖)]
    exact (sq_le_sq₀ (norm_nonneg d) (by positivity)).mp hsq
  have hθ_lip_le : harmonicLipschitzConst θ ≤ L₀ + 4 := by
    rw [harmonicLipschitzConst_def]; dsimp only [L₀]; rw [harmonicLipschitzConst_def]
    linarith [show |θ 0| ≤ |θ₀ 0| + |θ 0 - θ₀ 0| by simpa using abs_add_le (θ₀ 0) (θ 0 - θ₀ 0),
      show |θ 1| ≤ |θ₀ 1| + |θ 1 - θ₀ 1| by simpa using abs_add_le (θ₀ 1) (θ 1 - θ₀ 1)]
  have hint_diff :
      (∫ s in (0 : ℝ)..t,
          ‖harmonicOscillatorRHS (controlledStateTraj (hf θ₀) x₀ s) (u s) θ s -
            harmonicOscillatorRHS (controlledStateTraj (hf θ₀) x₀ s) (u s) θ₀ s‖) ≤
        2 * M * T * ‖θ - θ₀‖ := by
    have hint1 : IntervalIntegrable
        (fun s ↦ ‖harmonicOscillatorRHS (controlledStateTraj (hf θ₀) x₀ s) (u s) θ s -
          harmonicOscillatorRHS (controlledStateTraj (hf θ₀) x₀ s) (u s) θ₀ s‖) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((((hf θ).integrableOn_comp (continuousOn_controlledStateTraj (hf θ₀) x₀)).mono_set
          (Icc_subset_Icc_right ht.2)).sub
          (((hf θ₀).integrableOn_comp (continuousOn_controlledStateTraj (hf θ₀) x₀)).mono_set
            (Icc_subset_Icc_right ht.2))).norm
    calc (∫ s in (0 : ℝ)..t,
            ‖harmonicOscillatorRHS (controlledStateTraj (hf θ₀) x₀ s) (u s) θ s -
              harmonicOscillatorRHS (controlledStateTraj (hf θ₀) x₀ s) (u s) θ₀ s‖)
        ≤ ∫ _ in (0 : ℝ)..t, (2 * M * ‖θ - θ₀‖) :=
          intervalIntegral.integral_mono_on ht.1 hint1 intervalIntegrable_const fun s hs ↦
            hdiff_pt s ⟨hs.1, hs.2.trans ht.2⟩
      _ = t * (2 * M * ‖θ - θ₀‖) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ T * (2 * M * ‖θ - θ₀‖) :=
          mul_le_mul_of_nonneg_right ht.2
            (mul_nonneg (mul_nonneg (by positivity) (le_max_right Bx 0)) (norm_nonneg _))
      _ = 2 * M * T * ‖θ - θ₀‖ := by ring
  have hexp_le : Real.exp (∫ _ in (0 : ℝ)..t, harmonicLipschitzConst θ) ≤
      Real.exp ((L₀ + 4) * T) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right ht.2 (harmonicLipschitzConst_pos θ).le).trans
        ((mul_le_mul_of_nonneg_left hθ_lip_le hT).trans_eq (mul_comm _ _)))
  have hM_nn : 0 ≤ M := le_max_right Bx 0
  calc ‖controlledStateTraj (hf θ) x₀ t - controlledStateTraj (hf θ₀) x₀ t‖
      ≤ (‖controlledStateTraj (hf θ) x₀ 0 - controlledStateTraj (hf θ₀) x₀ 0‖ +
          ∫ s in (0 : ℝ)..t,
            ‖harmonicOscillatorRHS (controlledStateTraj (hf θ₀) x₀ s) (u s) θ s -
              harmonicOscillatorRHS (controlledStateTraj (hf θ₀) x₀ s) (u s) θ₀ s‖) *
          Real.exp (∫ _ in (0 : ℝ)..t, harmonicLipschitzConst θ) := hbound
    _ = (∫ s in (0 : ℝ)..t,
            ‖harmonicOscillatorRHS (controlledStateTraj (hf θ₀) x₀ s) (u s) θ s -
              harmonicOscillatorRHS (controlledStateTraj (hf θ₀) x₀ s) (u s) θ₀ s‖) *
          Real.exp (∫ _ in (0 : ℝ)..t, harmonicLipschitzConst θ) := by simp
    _ ≤ (2 * M * T * ‖θ - θ₀‖) * Real.exp ((L₀ + 4) * T) :=
          mul_le_mul hint_diff hexp_le (Real.exp_nonneg _) (by positivity)
    _ = (2 * M * T * Real.exp ((L₀ + 4) * T)) * ‖θ - θ₀‖ := by ring
    _ ≤ C * ‖θ - θ₀‖ := by gcongr; dsimp only [C]; linarith
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hθ_lt_div hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- Measurability of the coupled harmonic oscillator Carathéodory state trajectory
$\theta \mapsto x(t_i; u, \theta)$ at any sampling time $t_i \in [0, T]$. -/
theorem measurable_controlledStateTraj_harmonicOscillator {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 1)} (hT : 0 ≤ T) (hu_meas : Measurable u)
    (hu_unit : ∀ t ∈ Icc 0 T, u t 0 ∈ Icc (0 : ℝ) 1) (x₀ : EuclideanSpace ℝ (Fin 4))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Measurable (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      controlledStateTraj
        (isCaratheodoryLipschitzOn_harmonicOscillatorRHS_unitControl θ hT hu_meas hu_unit)
        x₀ t) :=
  (continuous_controlledStateTraj_harmonicOscillator hT hu_meas hu_unit x₀ ht).measurable

/-- Active single-sensor Gaussian observation kernel on the coupled harmonic oscillator benchmark
at sampling time $t_i \in [0, 10]$ for sensor $j \in \mathrm{Fin}\,2$ with centered Gaussian noise
variance $\sigma_j^2 > 0$. -/
def harmonicBenchmarkObsKernel {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu_meas : Measurable u) (hu_unit : ∀ t ∈ Icc (0 : ℝ) 10, u t 0 ∈ Icc (0 : ℝ) 1)
    {t_i : ℝ} (ht_i : t_i ∈ Icc (0 : ℝ) 10) (σ : Fin 2 → ℝ) (j : Fin 2) :
    Kernel (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)) :=
  controlledObsKernel
    (fun θ ↦ isCaratheodoryLipschitzOn_harmonicOscillatorRHS_unitControl
      (T := 10) θ (by norm_num) hu_meas hu_unit)
    harmonicInitState t_i
    (measurable_harmonicSensorVec j)
    (measurable_controlledStateTraj_harmonicOscillator (by norm_num) hu_meas hu_unit
      harmonicInitState ht_i)
    (multivariateGaussian 0 (Matrix.of fun _ _ : Fin 1 ↦ (σ j) ^ 2))

/-- Definitional unfolding of `harmonicBenchmarkObsKernel`. -/
theorem harmonicBenchmarkObsKernel_def {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu_meas : Measurable u) (hu_unit : ∀ t ∈ Icc (0 : ℝ) 10, u t 0 ∈ Icc (0 : ℝ) 1)
    {t_i : ℝ} (ht_i : t_i ∈ Icc (0 : ℝ) 10) (σ : Fin 2 → ℝ) (j : Fin 2) :
    harmonicBenchmarkObsKernel hu_meas hu_unit ht_i σ j =
      controlledObsKernel
        (fun θ ↦ isCaratheodoryLipschitzOn_harmonicOscillatorRHS_unitControl
          (T := 10) θ (by norm_num) hu_meas hu_unit)
        harmonicInitState t_i
        (measurable_harmonicSensorVec j)
        (measurable_controlledStateTraj_harmonicOscillator (by norm_num) hu_meas hu_unit
          harmonicInitState ht_i)
        (multivariateGaussian 0 (Matrix.of fun _ _ : Fin 1 ↦ (σ j) ^ 2)) := by rfl

instance isMarkovKernel_harmonicBenchmarkObsKernel {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu_meas : Measurable u) (hu_unit : ∀ t ∈ Icc (0 : ℝ) 10, u t 0 ∈ Icc (0 : ℝ) 1)
    {t_i : ℝ} (ht_i : t_i ∈ Icc (0 : ℝ) 10) (σ : Fin 2 → ℝ) (j : Fin 2) :
    IsMarkovKernel (harmonicBenchmarkObsKernel hu_meas hu_unit ht_i σ j) := by
  rw [harmonicBenchmarkObsKernel_def]; infer_instance

/-- **End-to-end coupled harmonic oscillator benchmark bridge**: for any measurable control
$u : \mathbb{R} \to \mathbb{R}^1$ with $u(t)_0 \in [0, 1]$ on $[0, 10]$, any sampling time
$t_i \in [0, 10]$, positive Gaussian noise standard deviations $\sigma_0, \sigma_1 > 0$, and
relaxed sensor weights $w \in [0, 1]^2$:
1. Every parameter $\theta$ admits a unique continuous Carathéodory state trajectory
   $x(\cdot; u, \theta)$ on $[0, 10]$ starting at $x(0) = (1, 1, 0, 0)^\top$.
2. Each active sensor kernel `harmonicBenchmarkObsKernel` has the exact shifted Gaussian Lebesgue
   density $y \mapsto \mathcal{N}(y - h_j(x(t_i; u, \theta));\, 0, \sigma_j^2)$.
3. The relaxed stage observation kernel `stageObsKernel` on $(\mathbb{R}^1 \cup \{c\})^2$ has the
   exact product cemetery likelihood density `ENNReal.ofReal (hybridStageDensity ...)`. -/
theorem harmonicOscillator_benchmark_end_to_end
    {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu_meas : Measurable u) (hu_unit : ∀ t ∈ Icc (0 : ℝ) 10, u t 0 ∈ Icc (0 : ℝ) 1)
    {t_i : ℝ} (ht_i : t_i ∈ Icc (0 : ℝ) 10)
    {σ : Fin 2 → ℝ} (hσ : ∀ j, 0 < σ j)
    (w : Fin 2 → ℝ) (hw : ∀ j, w j ∈ Icc (0 : ℝ) 1) (θ : EuclideanSpace ℝ (Fin 2)) :
    let hf := fun θ' : EuclideanSpace ℝ (Fin 2) ↦
      isCaratheodoryLipschitzOn_harmonicOscillatorRHS_unitControl
        (T := 10) θ' (by norm_num) hu_meas hu_unit
    let R : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun j ↦ Matrix.of fun _ _ ↦ (σ j) ^ 2
    let p_ε : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun j ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 (R j)
    let shift : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun j ↦
      harmonicSensorVec j (controlledStateTraj (hf θ) harmonicInitState t_i)
    controlledStateTraj (hf θ) harmonicInitState 0 = harmonicInitState ∧
      ContinuousOn (controlledStateTraj (hf θ) harmonicInitState) (Icc 0 10) ∧
      (∀ j : Fin 2,
        harmonicBenchmarkObsKernel hu_meas hu_unit ht_i σ j θ =
          volume.withDensity (fun y ↦ ENNReal.ofReal (p_ε j (y - shift j)))) ∧
      stageObsKernel (harmonicBenchmarkObsKernel hu_meas hu_unit ht_i σ) w hw θ =
        (Measure.pi fun _ : Fin 2 ↦
          sensorRefMeasure (volume : Measure (EuclideanSpace ℝ (Fin 1)))).withDensity
            (fun y ↦ ENNReal.ofReal (hybridStageDensity p_ε shift w y)) := by
  intro hf R p_ε shift
  have hR_posDef : ∀ j : Fin 2, (R j).PosDef := fun j ↦ by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext a b; fin_cases a; fin_cases b; rfl
    · have hne : x 0 ≠ 0 := fun h0 ↦ hx (by ext a; fin_cases a; exact h0)
      rw [show star x ⬝ᵥ (R j).mulVec x = (σ j) ^ 2 * (x 0) ^ 2 by
        simp [R, dotProduct, Matrix.mulVec]; ring]
      exact mul_pos (sq_pos_of_pos (hσ j)) (sq_pos_of_ne_zero hne)
  have hgauss_dens : ∀ j : Fin 2,
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (R j) =
        volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 (R j)) := fun j ↦
    TauCeti.Probability.multivariateGaussian_eq_withDensity (hR_posDef j) 0
  have hobs_dens : ∀ (j : Fin 2) (θ' : EuclideanSpace ℝ (Fin 2)),
      harmonicBenchmarkObsKernel hu_meas hu_unit ht_i σ j θ' =
        volume.withDensity (fun y ↦ ENNReal.ofReal (p_ε j
          (y - harmonicSensorVec j (controlledStateTraj (hf θ') harmonicInitState t_i)))) := by
    intro j θ'
    have hsf : SFinite ((volume : Measure (EuclideanSpace ℝ (Fin 1))).withDensity
        (TauCeti.Probability.multivariateGaussianPDF 0 (R j))) := by
      rw [← hgauss_dens j]; infer_instance
    rw [harmonicBenchmarkObsKernel_def, controlledObsKernel_apply, hgauss_dens j]
    simpa only [controlledObsKernel_apply, TauCeti.Probability.multivariateGaussianPDF_def, p_ε]
      using controlledObsKernel_withDensity_eq hf harmonicInitState t_i
        (measurable_harmonicSensorVec j)
        (measurable_controlledStateTraj_harmonicOscillator (by norm_num) hu_meas hu_unit
          harmonicInitState ht_i)
        volume (p_ε := TauCeti.Probability.multivariateGaussianPDF 0 (R j)) θ'
  refine ⟨controlledStateTraj_zero (hf θ) harmonicInitState,
    continuousOn_controlledStateTraj (hf θ) harmonicInitState, fun j ↦ hobs_dens j θ, ?_⟩
  have hp_meas : ∀ (j : Fin 2) (θ' : EuclideanSpace ℝ (Fin 2)),
      Measurable (fun y : EuclideanSpace ℝ (Fin 1) ↦ ENNReal.ofReal (p_ε j
        (y - harmonicSensorVec j (controlledStateTraj (hf θ') harmonicInitState t_i)))) :=
    fun j θ' ↦ ((TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 (R j)).comp
      (measurable_id.sub measurable_const)).ennreal_ofReal
  rw [stageObsKernel_eq_withDensity_likelihood
    (harmonicBenchmarkObsKernel hu_meas hu_unit ht_i σ)
    (volume : Measure (EuclideanSpace ℝ (Fin 1))) hp_meas hobs_dens w hw θ]
  congr 1; ext y
  rw [hybridStageDensity_def, ENNReal.ofReal_mul (configWeight_nonneg hw (obsConfig y))]
  congr 1
  rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ by
    cases y j
    · exact TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 (R j) _
    · exact zero_le_one]
  exact Finset.prod_congr rfl fun j _ ↦ by cases y j <;> simp [shift]

end BenchmarkBridge

end Papers.arxiv_2603_26431
