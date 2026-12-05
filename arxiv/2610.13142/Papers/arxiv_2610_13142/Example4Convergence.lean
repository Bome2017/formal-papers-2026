module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Inoue, Michel Mandjes, Liron
   Ravner, "Structure-Aware Online Optimization of the Age of Information with Unknown System
   Statistics", arXiv:2610.13142 (v1), https://arxiv.org/abs/2610.13142. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13142.Example4
public import Papers.arxiv_2610_13142.SGDConvergence
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Moments.SampleMean

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Example 4 (Part II): Empirical Estimator, MSE Bound, SGD Convergence, and Witness

This module completes the formalization of Example 4 (generate-at-will threshold waiting system)
of the structure-aware Age of Information (AoI) online optimization framework under standard Lean
axioms (building on `Papers.arxiv_2610_13142.Example4`):

* **Observation vector, compact parameter space, and truncated estimator**:
  unbiased 3-dimensional observation vector `gawObsVec` (`integral_gawObsVec_eq_trueParam`),
  $L^2(\mu_H)$ integrability under $\mathbb{E}[H^4] < \infty$ (`memLp_two_gawObsVec`),
  compact parameter space $\Theta = [\lambda_{\max}^{-1}, K_1] \times [0, K_2] \times [0, 1]$
  (`isCompact_gawParamSpace`, `gawTrueParam_mem_gawParamSpace`), raw empirical average
  `gawRawEstimator`, and clamped estimator `gawTruncEstimator`.
* **Uniform Lipschitz continuity and $O(1/n)$ mean-squared error**:
  joint continuity (`continuousOn_uncurry_gawGrad`), uniform Lipschitz bound (`gaw_g_lip`), and
  uniform $O(1/n)$ MSE bound under $\mathbb{E}[H^4] < \infty$ (`gaw_theta_MSE`).
* **End-to-end SGD convergence and concrete witness**:
  almost-sure convergence $\lambda^{\langle k \rangle} \to \lambda_*$ via
  `thm_SGD_convergence_2` (`prop_GAW_convergence`, `prop_GAW_convergence_of_ac`), and a concrete
  $\mathrm{Exp}(1)$ non-vacuity witness on an infinite product probability space
  (`exists_gaw_convergence_witness`).

## Main declarations

* `Papers.arxiv_2610_13142.gawObsVec`,
  `Papers.arxiv_2610_13142.memLp_two_gawObsVec`,
  `Papers.arxiv_2610_13142.integral_gawObsVec_eq_trueParam`,
  `Papers.arxiv_2610_13142.gawParamSpace`,
  `Papers.arxiv_2610_13142.isCompact_gawParamSpace`,
  `Papers.arxiv_2610_13142.gawTrueParam_mem_gawParamSpace`,
  `Papers.arxiv_2610_13142.gawRawEstimator`,
  `Papers.arxiv_2610_13142.gawTruncEstimator`,
  `Papers.arxiv_2610_13142.gawTruncEstimator_mem_gawParamSpace`.
* `Papers.arxiv_2610_13142.continuousOn_uncurry_gawGrad`,
  `Papers.arxiv_2610_13142.gaw_g_lip`,
  `Papers.arxiv_2610_13142.gaw_theta_MSE`,
  `Papers.arxiv_2610_13142.prop_GAW_convergence`,
  `Papers.arxiv_2610_13142.prop_GAW_convergence_of_ac`,
  `Papers.arxiv_2610_13142.exists_gaw_convergence_witness`.

## Source correspondence

* `arXiv:2610.13142v1`, Section II-C (`\label{ssec:examples}`, Example 4, `\eqref{eq:gEx4}`,
  `\eqref{eq:thetaEx4}`, lines 645–690) and Section IV-D (`\label{sec:application_D}`,
  lines 1442–1474).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped MeasureTheory ProbabilityTheory ENNReal

namespace Papers.arxiv_2610_13142

/-! ### Internal Euclidean, Moment, Calculus, and Conditional-Freezing Helpers -/

private lemma norm_sq_fin3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma abs_coord_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |v i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i

private lemma finiteMean_coord {d n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (TauCeti.finiteMean ℝ z) j = TauCeti.finiteMean ℝ (fun i ↦ z i j) := by
  simp only [TauCeti.finiteMean_eq_inv_smul_sum, PiLp.smul_apply, smul_eq_mul]
  congr 1; change (∑ i : Fin n, z i).ofLp j = ∑ i : Fin n, (z i).ofLp j; simp

private lemma abs_mul_sub_mul_le {a₁ a₂ b₁ b₂ Ma Mb La Lb r : ℝ}
    (ha₁ : |a₁| ≤ Ma) (hb₂ : |b₂| ≤ Mb) (hMa : 0 ≤ Ma)
    (ha : |a₁ - a₂| ≤ La * r) (hb : |b₁ - b₂| ≤ Lb * r) :
    |a₁ * b₁ - a₂ * b₂| ≤ (Ma * Lb + Mb * La) * r := by
  rw [show a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ by ring]
  calc |a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂|
      ≤ |a₁| * |b₁ - b₂| + |a₁ - a₂| * |b₂| := by
        simpa only [abs_mul] using abs_add_le (a₁ * (b₁ - b₂)) ((a₁ - a₂) * b₂)
    _ ≤ Ma * (Lb * r) + (La * r) * Mb :=
        add_le_add (mul_le_mul ha₁ hb (abs_nonneg _) hMa)
          (mul_le_mul ha hb₂ (abs_nonneg _) ((abs_nonneg _).trans ha))
    _ = (Ma * Lb + Mb * La) * r := by ring

private lemma abs_inv_sub_inv_le {a b δ : ℝ} (hδ : 0 < δ) (ha : δ ≤ a) (hb : δ ≤ b) :
    |a⁻¹ - b⁻¹| ≤ δ ^ (-2 : ℤ) * |a - b| := by
  have ha_pos : 0 < a := hδ.trans_le ha
  have hb_pos : 0 < b := hδ.trans_le hb
  rw [show a⁻¹ - b⁻¹ = (b - a) / (a * b) by field_simp [ha_pos.ne', hb_pos.ne'], abs_div,
    abs_sub_comm, abs_of_pos (mul_pos ha_pos hb_pos), zpow_neg, zpow_two, inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)

private lemma abs_inv_sq_sub_inv_sq_le {a b δ : ℝ} (hδ : 0 < δ) (ha : δ ≤ a) (hb : δ ≤ b) :
    |(a ^ 2)⁻¹ - (b ^ 2)⁻¹| ≤ (2 / δ ^ 3) * |a - b| := by
  have ha_pos : 0 < a := hδ.trans_le ha
  have hb_pos : 0 < b := hδ.trans_le hb
  have heq : (a ^ 2)⁻¹ - (b ^ 2)⁻¹ = (1 / (a * b ^ 2) + 1 / (a ^ 2 * b)) * (b - a) := by
    field_simp [ha_pos.ne', hb_pos.ne']; ring
  have h1 : 1 / (a * b ^ 2) ≤ 1 / δ ^ 3 := div_le_div_of_nonneg_left zero_le_one (pow_pos hδ 3)
    (by have := pow_le_pow_left₀ hδ.le hb 2; nlinarith)
  have h2 : 1 / (a ^ 2 * b) ≤ 1 / δ ^ 3 := div_le_div_of_nonneg_left zero_le_one (pow_pos hδ 3)
    (by have := pow_le_pow_left₀ hδ.le ha 2; nlinarith)
  rw [heq, abs_mul, abs_sub_comm, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right (add_le_add h1 h2) (abs_nonneg _)).trans_eq (by ring)

private lemma abs_projIcc_sub_le {a b x y : ℝ} (hy : y ∈ Set.Icc a b) :
    |ProbabilityTheory.projIcc a b x - y| ≤ |x - y| := by
  simpa only [ProbabilityTheory.projIcc_eq_self hy] using
    ProbabilityTheory.abs_projIcc_sub_projIcc_le a b x y

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (hsq : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra! hlt; nlinarith [hb.trans hlt.le]

private lemma integral_sub_mean_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    ∫ ω, (Z ω - ∫ ω', Z ω' ∂P) ^ 2 ∂P ≤ ∫ ω, (Z ω) ^ 2 ∂P := by
  set m : ℝ := ∫ ω', Z ω' ∂P
  have hIntLin : Integrable (fun ω ↦ 2 * m * Z ω - m ^ 2) P :=
    ((hZ.integrable one_le_two).const_mul (2 * m)).sub (integrable_const (m ^ 2))
  rw [show (fun ω ↦ (Z ω - m) ^ 2) = fun ω ↦ (Z ω) ^ 2 - (2 * m * Z ω - m ^ 2) by ext ω; ring,
    integral_sub hZ.integrable_sq hIntLin,
    integral_sub ((hZ.integrable one_le_two).const_mul (2 * m)) (integrable_const (m ^ 2)),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul]
  nlinarith [sq_nonneg m]

private lemma integrable_and_condExp_le_of_indep {Ω β : Type*} {m mΩ : MeasurableSpace Ω}
    [mβ : MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {X : Ω → ℝ} (hX : StronglyMeasurable[m] X) {K : Set ℝ} (hXK : ∀ ω, X ω ∈ K)
    {Y : Ω → β} (hY : Measurable Y)
    (hIndep : ProbabilityTheory.Indep m (MeasurableSpace.comap Y mβ) P) {Φ : ℝ → β → ℝ}
    (hΦ_meas : Measurable ((K ×ˢ Set.univ).indicator (Function.uncurry Φ)))
    (hΦ_nn : ∀ x ∈ K, ∀ y, 0 ≤ Φ x y) {B : ℝ} (hB : 0 ≤ B)
    (hΦ_bd : ∀ x ∈ K, Integrable (fun ω ↦ Φ x (Y ω)) P ∧ ∫ ω, Φ x (Y ω) ∂P ≤ B) :
    Integrable (fun ω ↦ Φ (X ω) (Y ω)) P ∧
      (P[fun ω ↦ Φ (X ω) (Y ω) | m] ≤ᵐ[P] fun _ ↦ B) := by
  classical
  let Φ' : ℝ → β → ℝ := fun x y ↦ K.indicator (fun x' ↦ Φ x' y) x
  have hΦ'_meas : Measurable (Function.uncurry Φ') := by
    rwa [show Function.uncurry Φ' = (K ×ˢ Set.univ).indicator (Function.uncurry Φ) by
      ext ⟨x, y⟩; by_cases hx : x ∈ K <;> simp [Φ', hx]]
  have hΦ'_eq : ∀ ω, Φ' (X ω) (Y ω) = Φ (X ω) (Y ω) := fun ω ↦ Set.indicator_of_mem (hXK ω) _
  have hXmΩ : Measurable X := hX.measurable.mono hm le_rfl
  have hSetBound : ∀ s : Set Ω, MeasurableSet[m] s →
      ∫⁻ ω in s, ENNReal.ofReal (Φ (X ω) (Y ω)) ∂P ≤ ENNReal.ofReal B * P s := fun s hs ↦ by
    let indS : Ω → ℝ := s.indicator 1
    let W : Ω → ℝ × ℝ := fun ω ↦ (X ω, indS ω)
    have hWm : Measurable[m] W :=
      hX.measurable.prodMk ((@stronglyMeasurable_const Ω ℝ m _ 1).measurable.indicator hs)
    have hWmΩ : Measurable W := hWm.mono hm le_rfl
    have hMapProd : P.map (fun ω ↦ (W ω, Y ω)) = (P.map W).prod (P.map Y) :=
      (indepFun_iff_map_prod_eq_prod_map_map hWmΩ.aemeasurable hY.aemeasurable).mp
        ((ProbabilityTheory.IndepFun_iff_Indep W Y P).mpr
          (ProbabilityTheory.indep_of_indep_of_le_left hIndep hWm.comap_le))
    let ψ : (ℝ × ℝ) × β → ℝ≥0∞ :=
      fun p ↦ ENNReal.ofReal (max p.1.2 0) * ENNReal.ofReal (Φ' p.1.1 p.2)
    have hψ_meas : Measurable ψ :=
      ((measurable_snd.comp measurable_fst).max measurable_const).ennreal_ofReal.mul
        (hΦ'_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal
    have hLhsEq : ∫⁻ ω in s, ENNReal.ofReal (Φ (X ω) (Y ω)) ∂P = ∫⁻ ω, ψ (W ω, Y ω) ∂P := by
      rw [← lintegral_indicator (hm s hs)]
      refine lintegral_congr fun ω ↦ ?_
      by_cases hω : ω ∈ s <;> simp [W, indS, ψ, hω, hΦ'_eq ω]
    have _ : IsProbabilityMeasure (P.map W) :=
      (Measure.isProbabilityMeasure_map_iff hWmΩ.aemeasurable).mpr inferInstance
    have _ : IsProbabilityMeasure (P.map Y) :=
      (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
    rw [hLhsEq, ← lintegral_map hψ_meas (hWmΩ.prodMk hY), hMapProd,
      lintegral_prod ψ hψ_meas.aemeasurable]
    have hInner : ∀ z : ℝ × ℝ,
        ∫⁻ y, ψ (z, y) ∂(P.map Y) ≤ ENNReal.ofReal (max z.2 0) * ENNReal.ofReal B := fun z ↦ by
      simp only [ψ]
      have hslice : Measurable (Φ' z.1) := hΦ'_meas.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_const_mul _ hslice.ennreal_ofReal]; gcongr
      by_cases hz : z.1 ∈ K
      · have hbd := hΦ_bd z.1 hz
        have hMeasSlice : Measurable (Φ z.1) :=
          (show Φ' z.1 = Φ z.1 by ext y; simp [Φ', hz]) ▸ hslice
        rw [show (fun y ↦ ENNReal.ofReal (Φ' z.1 y)) = fun y ↦ ENNReal.ofReal (Φ z.1 y) by
          ext y; simp [Φ', hz],
          ← ofReal_integral_eq_lintegral_ofReal
            ((integrable_map_measure hMeasSlice.aestronglyMeasurable hY.aemeasurable).mpr hbd.1)
            (Filter.Eventually.of_forall (hΦ_nn z.1 hz)),
          integral_map hY.aemeasurable hMeasSlice.aestronglyMeasurable]
        exact ENNReal.ofReal_le_ofReal hbd.2
      · simp [Φ', hz]
    calc ∫⁻ z, ∫⁻ y, ψ (z, y) ∂(P.map Y) ∂(P.map W)
        ≤ ∫⁻ z, ENNReal.ofReal (max z.2 0) * ENNReal.ofReal B ∂(P.map W) := lintegral_mono hInner
      _ = (∫⁻ ω, ENNReal.ofReal (max (indS ω) 0) ∂P) * ENNReal.ofReal B := by
          rw [lintegral_mul_const _ ((measurable_snd.max measurable_const).ennreal_ofReal),
            lintegral_map ((measurable_snd.max measurable_const).ennreal_ofReal) hWmΩ]
      _ = ENNReal.ofReal B * P s := by
          rw [mul_comm, show (fun ω ↦ ENNReal.ofReal (max (indS ω) 0)) = s.indicator 1 by
            ext ω; by_cases hω : ω ∈ s <;> simp [indS, hω], lintegral_indicator_one (hm s hs)]
  have hInt : Integrable (fun ω ↦ Φ (X ω) (Y ω)) P := by
    have hMeas : Measurable (fun ω ↦ Φ (X ω) (Y ω)) :=
      (show (fun ω ↦ Φ (X ω) (Y ω)) = fun ω ↦ Φ' (X ω) (Y ω) from
        funext fun ω ↦ (hΦ'_eq ω).symm) ▸ hΦ'_meas.comp (hXmΩ.prodMk hY)
    refine ⟨hMeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun ω ↦ hΦ_nn (X ω) (hXK ω) (Y ω))]
    have hUniv := hSetBound Set.univ MeasurableSet.univ
    rw [Measure.restrict_univ, measure_univ, mul_one] at hUniv
    exact lt_of_le_of_lt hUniv ENNReal.ofReal_lt_top
  refine ⟨hInt, ?_⟩
  have _ : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  refine ae_le_of_ae_le_trim (ae_le_of_forall_setIntegral_le
    (integrable_condExp.trim hm stronglyMeasurable_condExp)
    ((integrable_const B).trim hm stronglyMeasurable_const) fun s hs _ ↦ ?_)
  rw [← setIntegral_trim hm stronglyMeasurable_condExp hs,
    ← setIntegral_trim hm stronglyMeasurable_const hs, setIntegral_condExp hm hInt hs,
    setIntegral_const, smul_eq_mul, mul_comm, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω ↦ hΦ_nn (X ω) (hXK ω) (Y ω))
      hInt.integrableOn.aestronglyMeasurable]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P s))
    (hSetBound s hs)).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, measureReal_def])

/-! ### Observation Vector, Empirical Estimator, Compact Parameter Space, Lipschitz & MSE -/

/-- Single-packet observation vector
$(h + \xi_\lambda(h),\; (h + \xi_\lambda(h))^2,\; \mathbf{1}\{h < 1/\lambda\}) \in
\mathbb{R}^3$ for Example 4. -/
noncomputable def gawObsVec (lam h : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦
    match i with
    | ⟨0, _⟩ => h + gawWait lam h
    | ⟨1, _⟩ => (h + gawWait lam h) ^ 2
    | ⟨2, _⟩ => if h < lam⁻¹ then 1 else 0)

/-- Unapplied characterization of `gawObsVec`. -/
theorem gawObsVec_def (lam : ℝ) :
    gawObsVec lam = fun h ↦ WithLp.toLp 2 (fun i : Fin 3 ↦
      match i with
      | ⟨0, _⟩ => h + gawWait lam h
      | ⟨1, _⟩ => (h + gawWait lam h) ^ 2
      | ⟨2, _⟩ => if h < lam⁻¹ then 1 else 0) := by rfl

/-- First coordinate $h + \xi_\lambda(h)$ of `gawObsVec`. -/
@[simp]
theorem gawObsVec_zero (lam h : ℝ) : gawObsVec lam h 0 = h + gawWait lam h := by rfl

/-- Second coordinate $(h + \xi_\lambda(h))^2$ of `gawObsVec`. -/
@[simp]
theorem gawObsVec_one (lam h : ℝ) : gawObsVec lam h 1 = (h + gawWait lam h) ^ 2 := by rfl

/-- Third coordinate $\mathbf{1}\{h < 1/\lambda\}$ of `gawObsVec`. -/
@[simp]
theorem gawObsVec_two (lam h : ℝ) :
    gawObsVec lam h 2 = if h < lam⁻¹ then 1 else 0 := by rfl

private lemma measurable_gawObsVec : Measurable (fun p : ℝ × ℝ ↦ gawObsVec p.1 p.2) := by
  have hmax : Measurable (fun p : ℝ × ℝ ↦ p.2 + gawWait p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ p.2 + gawWait p.1 p.2) = fun p ↦ max p.2 p.1⁻¹ from
      funext fun p ↦ add_gawWait_eq_max p.1 p.2]
    exact measurable_snd.max measurable_fst.inv
  have hlt : MeasurableSet {p : ℝ × ℝ | p.2 < p.1⁻¹} :=
    measurableSet_lt measurable_snd measurable_fst.inv
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  fin_cases i
  · exact hmax
  · exact hmax.pow_const 2
  · exact Measurable.ite hlt measurable_const measurable_const

private lemma memLp_four_add_gawWait {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hH4 : MemLp id 4 μH) (lam : ℝ) :
    MemLp (fun h ↦ h + gawWait lam h) 4 μH := by
  rw [show (fun h ↦ h + gawWait lam h) = fun h ↦ max h lam⁻¹ from funext (add_gawWait_eq_max lam)]
  have hmeas : AEStronglyMeasurable (fun h : ℝ ↦ max h lam⁻¹) μH :=
    (continuous_id.max continuous_const).aestronglyMeasurable
  refine (hH4.abs.add (memLp_const |lam⁻¹|)).mono' hmeas (Filter.Eventually.of_forall fun h ↦ ?_)
  change |max h lam⁻¹| ≤ |h| + |lam⁻¹|
  have h1 : -(|h| + |lam⁻¹|) ≤ h :=
    (neg_add (|h|) (|lam⁻¹|)).symm ▸ (add_le_of_nonpos_right (neg_nonpos.mpr (abs_nonneg _))).trans
      (neg_abs_le h)
  exact abs_le.mpr
    ⟨h1.trans (le_max_left h lam⁻¹),
     max_le ((le_abs_self h).trans (le_add_of_nonneg_right (abs_nonneg _)))
       ((le_abs_self lam⁻¹).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩

/-- Under $\mathbb{E}[H^4] < \infty$, `gawObsVec lam` belongs to $L^2(\mu_H)$. -/
theorem memLp_two_gawObsVec {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hH4 : MemLp id 4 μH) (lam : ℝ) :
    MemLp (gawObsVec lam) 2 μH := by
  have hmeas : AEStronglyMeasurable (gawObsVec lam) μH :=
    (measurable_gawObsVec.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hInt2 : Integrable (fun h : ℝ ↦ (h + gawWait lam h) ^ 2) μH :=
    (memLp_two_add_gawWait (hH4.mono_exponent (by norm_num)) lam).integrable_sq
  have hInt4 : Integrable (fun h : ℝ ↦ (h + gawWait lam h) ^ 4) μH := by
    have h4abs := (memLp_four_add_gawWait hH4 lam).integrable_norm_pow (by norm_num)
    refine h4abs.congr (Filter.Eventually.of_forall fun h ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr
    (((hInt2.add hInt4).add (integrable_const (1 : ℝ))).mono'
      (hmeas.norm.pow 2) (Filter.Eventually.of_forall fun h ↦ ?_))
  change ‖‖gawObsVec lam h‖ ^ 2‖ ≤ (h + gawWait lam h) ^ 2 + (h + gawWait lam h) ^ 4 + 1
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_sq_fin3, gawObsVec_zero, gawObsVec_one, gawObsVec_two]
  have h4 : ((h + gawWait lam h) ^ 2) ^ 2 = (h + gawWait lam h) ^ 4 := by ring
  have h2 : (if h < lam⁻¹ then (1 : ℝ) else 0) ^ 2 ≤ 1 := by split_ifs <;> norm_num
  linarith

/-- Exact unbiasedness of `gawObsVec lam` under $\mu_H$ whenever $\mathbb{E}[H^2] < \infty$. -/
theorem integral_gawObsVec_eq_trueParam {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hH2 : MemLp id 2 μH) (lam : ℝ) :
    (∫ h, gawObsVec lam h 0 ∂μH = gawTrueParam μH lam 0) ∧
      (∫ h, gawObsVec lam h 1 ∂μH = gawTrueParam μH lam 1) ∧
      (∫ h, gawObsVec lam h 2 ∂μH = gawTrueParam μH lam 2) ∧
      (∫ h, gawObsVec lam h ∂μH = gawTrueParam μH lam) := by
  have hInt0 : Integrable (fun h ↦ gawObsVec lam h 0) μH :=
    integrable_add_gawWait (hH2.integrable one_le_two) lam
  have hInt1 : Integrable (fun h ↦ gawObsVec lam h 1) μH :=
    (memLp_two_add_gawWait hH2 lam).integrable_sq
  have hInt2 : Integrable (fun h ↦ gawObsVec lam h 2) μH := by
    have hm2 : Measurable (fun h : ℝ ↦ gawObsVec lam h 2) :=
      (PiLp.continuous_apply 2 _ 2).measurable.comp
        (measurable_gawObsVec.comp (measurable_const.prodMk measurable_id))
    refine (integrable_const (1 : ℝ)).mono' hm2.aestronglyMeasurable
      (Filter.Eventually.of_forall fun h ↦ ?_)
    rw [gawObsVec_two, Real.norm_eq_abs]; split_ifs <;> norm_num
  have hIntVec : Integrable (gawObsVec lam) μH := by
    refine ((hInt0.abs.add hInt1.abs).add hInt2.abs).mono'
      (measurable_gawObsVec.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun h ↦ le_of_sq_le_sq_nonneg (add_nonneg (add_nonneg
        (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) ?_)
    rw [norm_sq_fin3, ← sq_abs (gawObsVec lam h 0), ← sq_abs (gawObsVec lam h 1),
      ← sq_abs (gawObsVec lam h 2)]
    dsimp only [Pi.add_apply]
    nlinarith [abs_nonneg (gawObsVec lam h 0), abs_nonneg (gawObsVec lam h 1),
      abs_nonneg (gawObsVec lam h 2)]
  have h0 : ∫ h, gawObsVec lam h 0 ∂μH = gawTrueParam μH lam 0 := by
    simp only [gawObsVec_zero, gawTrueParam_zero]
  have h1 : ∫ h, gawObsVec lam h 1 ∂μH = gawTrueParam μH lam 1 := by
    simp only [gawObsVec_one, gawTrueParam_one]
  have h2 : ∫ h, gawObsVec lam h 2 ∂μH = gawTrueParam μH lam 2 := by
    simp only [gawObsVec_two, gawTrueParam_two]
    rw [show (fun h : ℝ ↦ if h < lam⁻¹ then (1 : ℝ) else 0) =
      (Set.Iio lam⁻¹).indicator fun _ ↦ (1 : ℝ) by ext h; simp [Set.indicator_apply],
      integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one]
  refine ⟨h0, h1, h2, ?_⟩
  let pr : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun j ↦ EuclideanSpace.proj j
  ext j; fin_cases j
  · exact ((pr 0).integral_comp_comm hIntVec).symm.trans h0
  · exact ((pr 1).integral_comp_comm hIntVec).symm.trans h1
  · exact ((pr 2).integral_comp_comm hIntVec).symm.trans h2

/-- Compact parameter space $\Theta = [\lambda_{\max}^{-1}, K_1] \times [0, K_2] \times [0, 1]
\subseteq \mathbb{R}^3$ for Example 4. -/
noncomputable def gawParamSpace (lamMax K₁ K₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {θ | θ 0 ∈ Set.Icc lamMax⁻¹ K₁ ∧ θ 1 ∈ Set.Icc 0 K₂ ∧ θ 2 ∈ Set.Icc 0 1}

/-- Unapplied characterization of `gawParamSpace`. -/
theorem gawParamSpace_def (lamMax K₁ K₂ : ℝ) :
    gawParamSpace lamMax K₁ K₂ =
      {θ | θ 0 ∈ Set.Icc lamMax⁻¹ K₁ ∧ θ 1 ∈ Set.Icc 0 K₂ ∧ θ 2 ∈ Set.Icc 0 1} := by rfl

/-- Membership characterization for `gawParamSpace`. -/
@[simp]
theorem mem_gawParamSpace_iff {lamMax K₁ K₂ : ℝ} {θ : EuclideanSpace ℝ (Fin 3)} :
    θ ∈ gawParamSpace lamMax K₁ K₂ ↔
      θ 0 ∈ Set.Icc lamMax⁻¹ K₁ ∧ θ 1 ∈ Set.Icc 0 K₂ ∧ θ 2 ∈ Set.Icc 0 1 := by rfl

/-- Compactness of `gawParamSpace lamMax K₁ K₂` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_gawParamSpace (lamMax K₁ K₂ : ℝ) :
    IsCompact (gawParamSpace lamMax K₁ K₂) := by
  let M : ℝ := max |lamMax⁻¹| |K₁| + |K₂| + 1
  have hclosed : IsClosed (gawParamSpace lamMax K₁ K₂) :=
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
      ((isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1)).inter
        (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 2)))
  refine Metric.isCompact_of_isClosed_isBounded hclosed
    (isBounded_iff_forall_norm_le.mpr ⟨M, fun θ hθ ↦ ?_⟩)
  obtain ⟨h0, h1, h2⟩ := mem_gawParamSpace_iff.mp hθ
  have habs0 : |θ 0| ≤ max |lamMax⁻¹| |K₁| := abs_le.mpr
    ⟨by linarith [neg_abs_le (lamMax⁻¹), le_max_left |lamMax⁻¹| |K₁|, h0.1],
     by linarith [le_abs_self K₁, le_max_right |lamMax⁻¹| |K₁|, h0.2]⟩
  have habs1 : |θ 1| ≤ |K₂| := by rw [abs_of_nonneg h1.1]; exact h1.2.trans (le_abs_self K₂)
  have habs2 : |θ 2| ≤ 1 := by rw [abs_of_nonneg h2.1]; exact h2.2
  refine le_of_sq_le_sq_nonneg (by positivity) ?_
  rw [norm_sq_fin3, ← sq_abs (θ 0), ← sq_abs (θ 1), ← sq_abs (θ 2)]; dsimp only [M]
  nlinarith [abs_nonneg (θ 0), abs_nonneg (θ 1), abs_nonneg (θ 2), habs0, habs1, habs2]

/-- Whenever $0 < \lambda_{\min}$, $\mathbb{E}[H + \xi_{\lambda_{\min}}(H)] \le K_1$, and
$\mathbb{E}[(H + \xi_{\lambda_{\min}}(H))^2] \le K_2$, the true parameter `gawTrueParam μH lam`
belongs to `gawParamSpace lamMax K₁ K₂` for all $\lambda \in [\lambda_{\min}, \lambda_{\max}]$. -/
theorem gawTrueParam_mem_gawParamSpace {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hH2 : MemLp id 2 μH) {lamMin lamMax K₁ K₂ lam : ℝ} (hlamMin : 0 < lamMin)
    (hlam : lam ∈ allowableInterval lamMin lamMax)
    (hK₁ : gawTrueParam μH lamMin 0 ≤ K₁) (hK₂ : gawTrueParam μH lamMin 1 ≤ K₂) :
    gawTrueParam μH lam ∈ gawParamSpace lamMax K₁ K₂ := by
  obtain ⟨hl, hu⟩ := mem_allowableInterval_iff.mp hlam
  have hpos : 0 < lam := hlamMin.trans_le hl
  have hIntH : Integrable id μH := hH2.integrable one_le_two
  have hinv_le : lam⁻¹ ≤ lamMin⁻¹ := inv_anti₀ hlamMin hl
  have hinv_max : lamMax⁻¹ ≤ lam⁻¹ := inv_anti₀ hpos hu
  rw [mem_gawParamSpace_iff, gawTrueParam_zero, gawTrueParam_one, gawTrueParam_two]
  refine ⟨⟨?_, ?_⟩, ⟨integral_nonneg fun _ ↦ sq_nonneg _, ?_⟩,
    ⟨MeasureTheory.measureReal_nonneg, measureReal_le_one⟩⟩
  · exact hinv_max.trans (integral_add_gawWait_ge_inv hIntH lam)
  · refine (integral_mono (integrable_add_gawWait hIntH lam) (integrable_add_gawWait hIntH lamMin)
      fun h ↦ ?_).trans (by simpa only [gawTrueParam_zero] using hK₁)
    rw [add_gawWait_eq_max, add_gawWait_eq_max]; exact max_le_max_left h hinv_le
  · refine (integral_mono (memLp_two_add_gawWait hH2 lam).integrable_sq
      (memLp_two_add_gawWait hH2 lamMin).integrable_sq fun h ↦ ?_).trans
      (by simpa only [gawTrueParam_one] using hK₂)
    rw [add_gawWait_eq_max, add_gawWait_eq_max]
    exact pow_le_pow_left₀ (le_trans (inv_nonneg.mpr hpos.le) (le_max_right _ _))
      (max_le_max_left h hinv_le) 2

/-- Raw empirical estimator
$\frac{1}{n}\sum_{i=1}^n (H_i + \xi_\lambda(H_i),\; (H_i + \xi_\lambda(H_i))^2,\;
\mathbf{1}\{H_i < 1/\lambda\})$ for Example 4. -/
noncomputable def gawRawEstimator (lam : ℝ) {n : ℕ} (H : Fin n → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  TauCeti.finiteMean ℝ (fun i : Fin n ↦ gawObsVec lam (H i))

/-- Unapplied characterization of `gawRawEstimator`. -/
theorem gawRawEstimator_def (lam : ℝ) {n : ℕ} :
    gawRawEstimator lam (n := n) =
      fun H ↦ TauCeti.finiteMean ℝ (fun i : Fin n ↦ gawObsVec lam (H i)) := by rfl

/-- Pointwise evaluation of `gawRawEstimator`. -/
@[simp]
theorem gawRawEstimator_apply (lam : ℝ) {n : ℕ} (H : Fin n → ℝ) :
    gawRawEstimator lam H = TauCeti.finiteMean ℝ (fun i : Fin n ↦ gawObsVec lam (H i)) := by rfl

/-- Truncated empirical estimator projecting `gawRawEstimator lam H` onto
`gawParamSpace lamMax K₁ K₂`. -/
noncomputable def gawTruncEstimator (lamMax K₁ K₂ lam : ℝ) {n : ℕ} (H : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun j : Fin 3 ↦ match j with
    | ⟨0, _⟩ => ProbabilityTheory.projIcc lamMax⁻¹ K₁ (gawRawEstimator lam H 0)
    | ⟨1, _⟩ => ProbabilityTheory.projIcc 0 K₂ (gawRawEstimator lam H 1)
    | ⟨2, _⟩ => ProbabilityTheory.projIcc 0 1 (gawRawEstimator lam H 2))

/-- Unapplied characterization of `gawTruncEstimator`. -/
theorem gawTruncEstimator_def (lamMax K₁ K₂ lam : ℝ) {n : ℕ} :
    gawTruncEstimator lamMax K₁ K₂ lam (n := n) = fun H ↦ WithLp.toLp 2 (fun j : Fin 3 ↦
      match j with
      | ⟨0, _⟩ => ProbabilityTheory.projIcc lamMax⁻¹ K₁ (gawRawEstimator lam H 0)
      | ⟨1, _⟩ => ProbabilityTheory.projIcc 0 K₂ (gawRawEstimator lam H 1)
      | ⟨2, _⟩ => ProbabilityTheory.projIcc 0 1 (gawRawEstimator lam H 2)) := by rfl

/-- First coordinate of `gawTruncEstimator`. -/
@[simp]
theorem gawTruncEstimator_zero (lamMax K₁ K₂ lam : ℝ) {n : ℕ} (H : Fin n → ℝ) :
    gawTruncEstimator lamMax K₁ K₂ lam H 0 =
      ProbabilityTheory.projIcc lamMax⁻¹ K₁ (gawRawEstimator lam H 0) := by rfl

/-- Second coordinate of `gawTruncEstimator`. -/
@[simp]
theorem gawTruncEstimator_one (lamMax K₁ K₂ lam : ℝ) {n : ℕ} (H : Fin n → ℝ) :
    gawTruncEstimator lamMax K₁ K₂ lam H 1 =
      ProbabilityTheory.projIcc 0 K₂ (gawRawEstimator lam H 1) := by rfl

/-- Third coordinate of `gawTruncEstimator`. -/
@[simp]
theorem gawTruncEstimator_two (lamMax K₁ K₂ lam : ℝ) {n : ℕ} (H : Fin n → ℝ) :
    gawTruncEstimator lamMax K₁ K₂ lam H 2 =
      ProbabilityTheory.projIcc 0 1 (gawRawEstimator lam H 2) := by rfl

/-- Whenever $\lambda_{\max}^{-1} \le K_1$ and $0 \le K_2$, `gawTruncEstimator` always takes
values in `gawParamSpace lamMax K₁ K₂`. -/
theorem gawTruncEstimator_mem_gawParamSpace {lamMax K₁ K₂ : ℝ} (hK₁ : lamMax⁻¹ ≤ K₁)
    (hK₂ : 0 ≤ K₂) (lam : ℝ) {n : ℕ} (H : Fin n → ℝ) :
    gawTruncEstimator lamMax K₁ K₂ lam H ∈ gawParamSpace lamMax K₁ K₂ := by
  rw [mem_gawParamSpace_iff, gawTruncEstimator_zero, gawTruncEstimator_one,
    gawTruncEstimator_two]
  exact ⟨ProbabilityTheory.projIcc_mem_Icc hK₁ _, ProbabilityTheory.projIcc_mem_Icc hK₂ _,
    ProbabilityTheory.projIcc_mem_Icc zero_le_one _⟩

/-- Joint continuity of `Function.uncurry gawGrad` on
`allowableInterval lamMin lamMax ×ˢ gawParamSpace lamMax K₁ K₂` for $0 < \lambda_{\min} \le
\lambda_{\max}$. -/
theorem continuousOn_uncurry_gawGrad {lamMin lamMax K₁ K₂ : ℝ} (hlamMin : 0 < lamMin)
    (hlam_le : lamMin ≤ lamMax) :
    ContinuousOn (Function.uncurry gawGrad)
      (allowableInterval lamMin lamMax ×ˢ gawParamSpace lamMax K₁ K₂) := by
  let S := allowableInterval lamMin lamMax ×ˢ gawParamSpace lamMax K₁ K₂
  have hc : ∀ j : Fin 3, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.2 j) S :=
    fun j ↦ ((PiLp.continuous_apply 2 _ j).comp continuous_snd).continuousOn
  have hdiv := (hc 2).div (((continuousOn_const.mul (continuous_fst.continuousOn.pow 2)).mul
      ((hc 0).pow 2))) fun p hp ↦
    mul_ne_zero (mul_ne_zero two_ne_zero
        (pow_ne_zero 2 (hlamMin.trans_le (mem_allowableInterval_iff.mp hp.1).1).ne'))
      (pow_ne_zero 2 ((inv_pos.mpr (hlamMin.trans_le hlam_le)).trans_le
        (mem_gawParamSpace_iff.mp hp.2).1.1).ne')
  have hfac := (hc 1).sub (((continuousOn_const : ContinuousOn (fun _ ↦ (2 : ℝ)) S).div
    continuous_fst.continuousOn fun p hp ↦
      (hlamMin.trans_le (mem_allowableInterval_iff.mp hp.1).1).ne').mul (hc 0))
  exact ContinuousOn.congr (hdiv.mul hfac) fun ⟨a, b⟩ _ ↦ gawGrad_apply a b

/-- Uniform Lipschitz continuity of $\theta \mapsto `gawGrad`\,\lambda\,\theta$ on
`gawParamSpace lamMax K₁ K₂` across $\lambda \in [\lambda_{\min}, \lambda_{\max}]$ when
$0 < \lambda_{\min} \le \lambda_{\max}$. -/
theorem gaw_g_lip {lamMin lamMax K₁ K₂ : ℝ} (hlamMin : 0 < lamMin) (hlam_le : lamMin ≤ lamMax) :
    ∃ C₁ > 0, ∀ lam ∈ allowableInterval lamMin lamMax,
      ∀ θ₁ ∈ gawParamSpace lamMax K₁ K₂, ∀ θ₂ ∈ gawParamSpace lamMax K₁ K₂,
        |gawGrad lam θ₁ - gawGrad lam θ₂| ≤ C₁ * ‖θ₁ - θ₂‖ := by
  let δ : ℝ := lamMax⁻¹
  have hδ : 0 < δ := inv_pos.mpr (hlamMin.trans_le hlam_le)
  let L₁ : ℝ := |K₂| * (2 / δ ^ 3) + δ ^ (-2 : ℤ) * (1 + |K₂|)
  let L₂ : ℝ := δ ^ (-2 : ℤ) + δ⁻¹
  refine ⟨L₁ / (2 * lamMin ^ 2) + L₂ / lamMin ^ 3, by positivity,
    fun lam hlam θ₁ hθ₁ θ₂ hθ₂ ↦ ?_⟩
  obtain ⟨hl, _⟩ := mem_allowableInterval_iff.mp hlam
  obtain ⟨h10, h11, h12⟩ := mem_gawParamSpace_iff.mp hθ₁
  obtain ⟨h20, h21, _⟩ := mem_gawParamSpace_iff.mp hθ₂
  have hlam_pos : 0 < lam := hlamMin.trans_le hl
  have hθ₁0_pos : 0 < θ₁ 0 := hδ.trans_le h10.1
  have hθ₂0_pos : 0 < θ₂ 0 := hδ.trans_le h20.1
  have hsplit : gawGrad lam θ₁ - gawGrad lam θ₂ =
      ((θ₁ 2 * θ₁ 1 * ((θ₁ 0) ^ 2)⁻¹ - θ₂ 2 * θ₂ 1 * ((θ₂ 0) ^ 2)⁻¹) / (2 * lam ^ 2)) -
        ((θ₁ 2 * (θ₁ 0)⁻¹ - θ₂ 2 * (θ₂ 0)⁻¹) / lam ^ 3) := by
    rw [gawGrad_apply, gawGrad_apply]; field_simp [hlam_pos.ne', hθ₁0_pos.ne', hθ₂0_pos.ne']; ring
  have hd : ∀ j : Fin 3, |θ₁ j - θ₂ j| ≤ 1 * ‖θ₁ - θ₂‖ := fun j ↦ by
    simpa only [one_mul, PiLp.sub_apply] using abs_coord_le_norm (θ₁ - θ₂) j
  have habs_inv2 : |((θ₂ 0) ^ 2)⁻¹| ≤ δ ^ (-2 : ℤ) := by
    rw [abs_of_pos (by positivity), zpow_neg, zpow_two, ← sq]
    exact inv_anti₀ (pow_pos hδ 2) (pow_le_pow_left₀ hδ.le h20.1 2)
  have habs_inv1 : |(θ₂ 0)⁻¹| ≤ δ⁻¹ :=
    (abs_of_pos (inv_pos.mpr hθ₂0_pos)).symm ▸ inv_anti₀ hδ h20.1
  have hinv_sq := (abs_inv_sq_sub_inv_sq_le hδ h10.1 h20.1).trans
    (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hd 0) (by positivity))
  have hinv_1 := (abs_inv_sub_inv_le hδ h10.1 h20.1).trans
    (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hd 0) (by positivity))
  have habs_12 : |θ₁ 2| ≤ 1 := (abs_of_nonneg h12.1).symm ▸ h12.2
  have habs_21 : |θ₂ 1| ≤ |K₂| := (abs_of_nonneg h21.1).symm ▸ h21.2.trans (le_abs_self K₂)
  have hprod_a : |θ₁ 2 * θ₁ 1 - θ₂ 2 * θ₂ 1| ≤ (1 + |K₂|) * ‖θ₁ - θ₂‖ :=
    (abs_mul_sub_mul_le habs_12 habs_21 zero_le_one (hd 2) (hd 1)).trans_eq (by ring)
  have habs_12_11 : |θ₁ 2 * θ₁ 1| ≤ |K₂| := by
    have h11_le : |θ₁ 1| ≤ |K₂| := (abs_of_nonneg h11.1).symm ▸ h11.2.trans (le_abs_self K₂)
    rw [abs_mul]; nlinarith [abs_nonneg (θ₁ 2), abs_nonneg (θ₁ 1)]
  have hnum1 := abs_mul_sub_mul_le habs_12_11 habs_inv2 (abs_nonneg _) hprod_a hinv_sq
  have hnum2 : |θ₁ 2 * (θ₁ 0)⁻¹ - θ₂ 2 * (θ₂ 0)⁻¹| ≤ L₂ * ‖θ₁ - θ₂‖ :=
    (abs_mul_sub_mul_le habs_12 habs_inv1 zero_le_one (hd 2) hinv_1).trans_eq
      (by dsimp only [L₂]; ring)
  have hbound1 : |(θ₁ 2 * θ₁ 1 * ((θ₁ 0) ^ 2)⁻¹ - θ₂ 2 * θ₂ 1 * ((θ₂ 0) ^ 2)⁻¹) /
      (2 * lam ^ 2)| ≤ (L₁ / (2 * lamMin ^ 2)) * ‖θ₁ - θ₂‖ := by
    rw [abs_div, abs_of_pos (mul_pos two_pos (sq_pos_of_pos hlam_pos))]
    refine (div_le_div₀ (by positivity) hnum1 (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlamMin.le hl 2) two_pos.le)).trans_eq ?_
    dsimp only [L₁]; ring
  have hbound2 : |(θ₁ 2 * (θ₁ 0)⁻¹ - θ₂ 2 * (θ₂ 0)⁻¹) / lam ^ 3| ≤
      (L₂ / lamMin ^ 3) * ‖θ₁ - θ₂‖ := by
    rw [abs_div, abs_of_pos (pow_pos hlam_pos 3)]
    exact (div_le_div₀ (by positivity) hnum2 (pow_pos hlamMin 3)
      (pow_le_pow_left₀ hlamMin.le hl 3)).trans_eq (by ring)
  rw [hsplit]
  exact ((abs_sub _ _).trans (add_le_add hbound1 hbound2)).trans_eq (by ring)

/-- Uniform $O(1/n)$ mean-squared error bound for `gawTruncEstimator` over
$\lambda \in [\lambda_{\min}, \lambda_{\max}]$ whenever $\mathbb{E}[H^4] < \infty$ and
$\theta_\lambda \in `gawParamSpace`\,\lambda_{\max}\,K_1\,K_2$. -/
theorem gaw_theta_MSE {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hH4 : MemLp id 4 μH) {lamMin lamMax K₁ K₂ lam : ℝ} (hlamMin : 0 < lamMin)
    (hlam : lam ∈ allowableInterval lamMin lamMax)
    (hK₁ : gawTrueParam μH lamMin 0 ≤ K₁) (hK₂ : gawTrueParam μH lamMin 1 ≤ K₂)
    {n : ℕ} [NeZero n] {H : Fin n → Ω → ℝ} (hlaw : ∀ i, HasLaw (H i) μH P)
    (hindep : Pairwise fun i j ↦ H i ⟂ᵢ[P] H j) :
    let B : ℝ := ∫ h, ((|h| + lamMin⁻¹) ^ 2 + (|h| + lamMin⁻¹) ^ 4 + 1) ∂μH
    Integrable (fun ω ↦ ‖gawTrueParam μH lam - gawTruncEstimator lamMax K₁ K₂ lam (H · ω)‖ ^ 2)
        P ∧
      ∫ ω, ‖gawTrueParam μH lam - gawTruncEstimator lamMax K₁ K₂ lam (H · ω)‖ ^ 2 ∂P ≤
        B / (n : ℝ) := by
  intro B
  obtain ⟨hl, _⟩ := mem_allowableInterval_iff.mp hlam
  have hH2 : MemLp id 2 μH := hH4.mono_exponent (by norm_num)
  obtain ⟨hθ0_mem, hθ1_mem, hθ2_mem⟩ :=
    mem_gawParamSpace_iff.mp (gawTrueParam_mem_gawParamSpace hH2 hlamMin hlam hK₁ hK₂)
  let pr : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun j ↦ EuclideanSpace.proj j
  let Z : Fin 3 → Fin n → Ω → ℝ := fun j i ω ↦ gawObsVec lam (H i ω) j
  have hf_meas : Measurable (gawObsVec lam) :=
    measurable_gawObsVec.comp (measurable_const.prodMk measurable_id)
  have hfj : ∀ j : Fin 3, Measurable (fun h : ℝ ↦ gawObsVec lam h j) := fun j ↦
    (PiLp.continuous_apply 2 _ j).measurable.comp hf_meas
  have hL2_base := memLp_two_gawObsVec hH4 lam
  have hZ_L2 : ∀ j i, MemLp (Z j i) 2 P := fun j i ↦
    (hlaw i).memLp_comp ((pr j).comp_memLp' hL2_base)
  have hUnb := integral_gawObsVec_eq_trueParam hH2 lam
  have hZ_mean : ∀ j i, P[Z j i] = gawTrueParam μH lam j := fun j i ↦ by
    refine ((hlaw i).integral_comp (hfj j).aestronglyMeasurable).trans ?_
    fin_cases j <;> [exact hUnb.1; exact hUnb.2.1; exact hUnb.2.2.1]
  have hZ_ind : ∀ j, Pairwise fun i₁ i₂ ↦ Z j i₁ ⟂ᵢ[P] Z j i₂ :=
    fun j _ _ hij ↦ (hindep hij).comp (hfj j) (hfj j)
  let err : Fin 3 → Ω → ℝ := fun j ω ↦ TauCeti.finiteMean ℝ (Z j · ω) - gawTrueParam μH lam j
  have hpt : ∀ ω, ‖gawTrueParam μH lam - gawTruncEstimator lamMax K₁ K₂ lam (H · ω)‖ ^ 2 ≤
      (err 0 ω) ^ 2 + (err 1 ω) ^ 2 + (err 2 ω) ^ 2 := fun ω ↦ by
    rw [norm_sub_rev, norm_sq_fin3]
    have hc : ∀ (j : Fin 3) {a b : ℝ}, gawTrueParam μH lam j ∈ Set.Icc a b →
        |ProbabilityTheory.projIcc a b (TauCeti.finiteMean ℝ (Z j · ω)) -
          gawTrueParam μH lam j| ≤ |err j ω| := fun j _ _ hmem ↦ abs_projIcc_sub_le hmem
    have hc0 := hc 0 hθ0_mem; have hc1 := hc 1 hθ1_mem; have hc2 := hc 2 hθ2_mem
    simp only [PiLp.sub_apply, gawTruncEstimator_zero, gawTruncEstimator_one,
      gawTruncEstimator_two, gawRawEstimator_apply, finiteMean_coord]
    rw [← sq_abs (ProbabilityTheory.projIcc lamMax⁻¹ K₁ _ - gawTrueParam μH lam 0),
      ← sq_abs (ProbabilityTheory.projIcc 0 K₂ _ - gawTrueParam μH lam 1),
      ← sq_abs (ProbabilityTheory.projIcc 0 1 _ - gawTrueParam μH lam 2),
      ← sq_abs (err 0 ω), ← sq_abs (err 1 ω), ← sq_abs (err 2 ω)]
    exact add_le_add (add_le_add (pow_le_pow_left₀ (abs_nonneg _) hc0 2)
      (pow_le_pow_left₀ (abs_nonneg _) hc1 2)) (pow_le_pow_left₀ (abs_nonneg _) hc2 2)
  have hMean_L2 : ∀ j : Fin 3, MemLp (err j) 2 P := fun j ↦ by
    rw [show err j = fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Z j i ω - gawTrueParam μH lam j by
      ext ω; simp [err, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul, Fintype.card_fin]]
    exact ((memLp_finsetSum Finset.univ fun i _ ↦ hZ_L2 j i).const_mul _).sub (memLp_const _)
  have hIntRhs : Integrable (fun ω ↦ (err 0 ω) ^ 2 + (err 1 ω) ^ 2 + (err 2 ω) ^ 2) P :=
    ((hMean_L2 0).integrable_sq.add (hMean_L2 1).integrable_sq).add (hMean_L2 2).integrable_sq
  have hSmTrunc : AEStronglyMeasurable (fun ω ↦
      ‖gawTrueParam μH lam - gawTruncEstimator lamMax K₁ K₂ lam (H · ω)‖ ^ 2) P := by
    have hm : ∀ (a b : ℝ) (j : Fin 3), AEStronglyMeasurable (fun ω ↦
        ProbabilityTheory.projIcc a b (TauCeti.finiteMean ℝ (Z j · ω))) P := fun a b j ↦
      (ProbabilityTheory.lipschitzWith_one_projIcc a b).continuous.comp_aestronglyMeasurable
        (((hMean_L2 j).add (memLp_const _)).aestronglyMeasurable.congr
          (Filter.Eventually.of_forall fun _ ↦ sub_add_cancel _ _))
    have heq : (fun ω ↦
        ‖gawTrueParam μH lam - gawTruncEstimator lamMax K₁ K₂ lam (H · ω)‖ ^ 2) =
        fun ω ↦ (gawTrueParam μH lam 0 -
            ProbabilityTheory.projIcc lamMax⁻¹ K₁ (TauCeti.finiteMean ℝ (Z 0 · ω))) ^ 2 +
          (gawTrueParam μH lam 1 -
            ProbabilityTheory.projIcc 0 K₂ (TauCeti.finiteMean ℝ (Z 1 · ω))) ^ 2 +
          (gawTrueParam μH lam 2 -
            ProbabilityTheory.projIcc 0 1 (TauCeti.finiteMean ℝ (Z 2 · ω))) ^ 2 := by
      ext ω; rw [norm_sq_fin3]
      simp [PiLp.sub_apply, gawTruncEstimator_zero, gawTruncEstimator_one, gawTruncEstimator_two,
        gawRawEstimator_apply, finiteMean_coord, Z]
    rw [heq]
    exact (((aestronglyMeasurable_const.sub (hm lamMax⁻¹ K₁ 0)).pow 2).add
      ((aestronglyMeasurable_const.sub (hm 0 K₂ 1)).pow 2)).add
      ((aestronglyMeasurable_const.sub (hm 0 1 2)).pow 2)
  have hIntTrunc := hIntRhs.mono' hSmTrunc (Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  refine ⟨hIntTrunc, (integral_mono hIntTrunc hIntRhs hpt).trans ?_⟩
  have hInt01 : Integrable (fun ω ↦ (err 0 ω) ^ 2 + (err 1 ω) ^ 2) P :=
    (hMean_L2 0).integrable_sq.add (hMean_L2 1).integrable_sq
  rw [integral_add hInt01 (hMean_L2 2).integrable_sq,
    integral_add (hMean_L2 0).integrable_sq (hMean_L2 1).integrable_sq]
  simp only [err]
  simp_rw [TauCeti.integral_finiteMean_sub_sq (hZ_L2 _) (hZ_mean _) (hZ_ind _), Fintype.card_fin]
  have hSum3 : (∑ x : Fin n, ∫ ω, (Z 0 x ω - gawTrueParam μH lam 0) ^ 2 ∂P +
        ∑ x : Fin n, ∫ ω, (Z 1 x ω - gawTrueParam μH lam 1) ^ 2 ∂P +
        ∑ x : Fin n, ∫ ω, (Z 2 x ω - gawTrueParam μH lam 2) ^ 2 ∂P) =
      ∑ x : Fin n, (∫ ω, (Z 0 x ω - gawTrueParam μH lam 0) ^ 2 ∂P +
        ∫ ω, (Z 1 x ω - gawTrueParam μH lam 1) ^ 2 ∂P +
        ∫ ω, (Z 2 x ω - gawTrueParam μH lam 2) ^ 2 ∂P) := by simp only [Finset.sum_add_distrib]
  rw [← mul_add, ← mul_add, hSum3]
  have hg4 : MemLp (fun h : ℝ ↦ |h| + lamMin⁻¹) 4 μH := hH4.abs.add (memLp_const lamMin⁻¹)
  have hg_four : Integrable (fun h : ℝ ↦ (|h| + lamMin⁻¹) ^ 4) μH :=
    (hg4.integrable_norm_pow (by norm_num)).congr (Filter.Eventually.of_forall fun h ↦ by
      dsimp only; rw [Real.norm_of_nonneg (by positivity)])
  have hB_int : Integrable (fun h : ℝ ↦ (|h| + lamMin⁻¹) ^ 2 + (|h| + lamMin⁻¹) ^ 4 + 1) μH :=
    ((hg4.mono_exponent (by norm_num)).integrable_sq.add hg_four).add (integrable_const _)
  have hPerSample : ∀ i : Fin n,
      ∫ ω, (Z 0 i ω - gawTrueParam μH lam 0) ^ 2 ∂P +
        ∫ ω, (Z 1 i ω - gawTrueParam μH lam 1) ^ 2 ∂P +
        ∫ ω, (Z 2 i ω - gawTrueParam μH lam 2) ^ 2 ∂P ≤ B := fun i ↦ by
    rw [← hZ_mean 0 i, ← hZ_mean 1 i, ← hZ_mean 2 i]
    have h012 : (fun ω ↦ ‖gawObsVec lam (H i ω)‖ ^ 2) =
        fun ω ↦ (Z 0 i ω) ^ 2 + (Z 1 i ω) ^ 2 + (Z 2 i ω) ^ 2 :=
      funext fun ω ↦ norm_sq_fin3 (gawObsVec lam (H i ω))
    have hle : ∫ ω, (Z 0 i ω - ∫ ω', Z 0 i ω' ∂P) ^ 2 ∂P +
        ∫ ω, (Z 1 i ω - ∫ ω', Z 1 i ω' ∂P) ^ 2 ∂P +
        ∫ ω, (Z 2 i ω - ∫ ω', Z 2 i ω' ∂P) ^ 2 ∂P ≤ ∫ ω, ‖gawObsVec lam (H i ω)‖ ^ 2 ∂P := by
      calc _ ≤ (∫ ω, (Z 0 i ω) ^ 2 ∂P + ∫ ω, (Z 1 i ω) ^ 2 ∂P) + ∫ ω, (Z 2 i ω) ^ 2 ∂P :=
            add_le_add (add_le_add (integral_sub_mean_sq_le (hZ_L2 0 i))
              (integral_sub_mean_sq_le (hZ_L2 1 i))) (integral_sub_mean_sq_le (hZ_L2 2 i))
        _ = ∫ ω, ((Z 0 i ω) ^ 2 + (Z 1 i ω) ^ 2) ∂P + ∫ ω, (Z 2 i ω) ^ 2 ∂P := by
            rw [← integral_add (hZ_L2 0 i).integrable_sq (hZ_L2 1 i).integrable_sq]
        _ = ∫ ω, ‖gawObsVec lam (H i ω)‖ ^ 2 ∂P := by
            have h012_int :
                (∫ ω, (Z 0 i ω) ^ 2 + (Z 1 i ω) ^ 2 ∂P) + ∫ ω, (Z 2 i ω) ^ 2 ∂P =
                  ∫ ω, ((Z 0 i ω) ^ 2 + (Z 1 i ω) ^ 2 + (Z 2 i ω) ^ 2) ∂P :=
              (integral_add ((hZ_L2 0 i).integrable_sq.add (hZ_L2 1 i).integrable_sq)
                (hZ_L2 2 i).integrable_sq).symm
            rw [h012_int, ← h012]
    refine hle.trans (((hlaw i).integral_comp
      (hf_meas.norm.pow_const 2).aestronglyMeasurable).trans_le
      (integral_mono ((hL2_base.integrable_norm_pow (by norm_num)).congr
        (Filter.Eventually.of_forall fun _ ↦ rfl)) hB_int fun h ↦ ?_))
    rw [norm_sq_fin3, gawObsVec_zero, gawObsVec_one, gawObsVec_two]
    have hmax_le : |h + gawWait lam h| ≤ |h| + lamMin⁻¹ := by
      rw [add_gawWait_eq_max]
      exact abs_le.mpr
        ⟨by have := neg_abs_le h; have := inv_pos.mpr hlamMin
            have := le_max_left h lam⁻¹; linarith,
         max_le ((le_abs_self h).trans (le_add_of_nonneg_right (inv_pos.mpr hlamMin).le))
           ((inv_anti₀ hlamMin hl).trans (le_add_of_nonneg_left (abs_nonneg h)))⟩
    have h0sq : (h + gawWait lam h) ^ 2 ≤ (|h| + lamMin⁻¹) ^ 2 :=
      (sq_abs (h + gawWait lam h)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) hmax_le 2
    have h1sq : ((h + gawWait lam h) ^ 2) ^ 2 ≤ (|h| + lamMin⁻¹) ^ 4 := by
      rw [show ((h + gawWait lam h) ^ 2) ^ 2 = |h + gawWait lam h| ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]]
      exact pow_le_pow_left₀ (abs_nonneg _) hmax_le 4
    have h2sq : (if h < lam⁻¹ then (1 : ℝ) else 0) ^ 2 ≤ 1 := by split_ifs <;> norm_num
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  calc ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
        (∫ ω, (Z 0 i ω - gawTrueParam μH lam 0) ^ 2 ∂P +
          ∫ ω, (Z 1 i ω - gawTrueParam μH lam 1) ^ 2 ∂P +
          ∫ ω, (Z 2 i ω - gawTrueParam μH lam 2) ^ 2 ∂P)
      ≤ ((n : ℝ) ^ 2)⁻¹ * ∑ _i : Fin n, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hPerSample i) (by positivity)
    _ = B / (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']

/-! ### End-to-End Almost-Sure Convergence and Concrete $\mathrm{Exp}(1)$ Witness -/

private lemma measurable_gawTruncEstimator_prod (lamMax K₁ K₂ : ℝ) (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) ↦ gawTruncEstimator lamMax K₁ K₂ p.1 p.2) := by
  have hObs : ∀ i : Fin n, Measurable (fun p : ℝ × (Fin n → ℝ) ↦ gawObsVec p.1 (p.2 i)) :=
    fun i ↦ measurable_gawObsVec.comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hRaw : Measurable (fun p : ℝ × (Fin n → ℝ) ↦ gawRawEstimator p.1 p.2) := by
    rw [show (fun p : ℝ × (Fin n → ℝ) ↦ gawRawEstimator p.1 p.2) =
      fun p ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, gawObsVec p.1 (p.2 i) by
      ext p; simp [gawRawEstimator_apply, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦ hObs i).const_smul (n : ℝ)⁻¹
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦ ?_)
  fin_cases j
  · exact (ProbabilityTheory.lipschitzWith_one_projIcc lamMax⁻¹ K₁).continuous.measurable.comp
      ((PiLp.continuous_apply 2 _ 0).measurable.comp hRaw)
  · exact (ProbabilityTheory.lipschitzWith_one_projIcc 0 K₂).continuous.measurable.comp
      ((PiLp.continuous_apply 2 _ 1).measurable.comp hRaw)
  · exact (ProbabilityTheory.lipschitzWith_one_projIcc (0 : ℝ) 1).continuous.measurable.comp
      ((PiLp.continuous_apply 2 _ 2).measurable.comp hRaw)

/-- End-to-end almost-sure convergence $\lambda^{\langle k \rangle} \to \lambda_*$ of the
structure-aware projected SGD algorithm for Example 4 (generate-at-will threshold waiting system)
under an atomless service-time distribution (`NullSingletonClass μH`) with $\mathbb{E}[H^4] <
\infty$, derived via `thm_SGD_convergence_2`. -/
theorem prop_GAW_convergence {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH] [NullSingletonClass μH]
    (hH4 : MemLp id 4 μH) {lamMin lamMax K₁ K₂ lamStar c₁ α c₂ β : ℝ} {κ κ' : ℝ → ℝ}
    {ℱ : Filtration ℕ mΩ} {lamStep : ℕ → Ω → ℝ} {nStep : ℕ → ℕ}
    {H : (k : ℕ) → Fin (nStep k) → Ω → ℝ}
    (hlamMin : 0 < lamMin) (hlam_lt : lamMin < lamMax)
    (hK₁ : gawTrueParam μH lamMin 0 ≤ K₁) (hK₂ : gawTrueParam μH lamMin 1 ≤ K₂)
    (hκ_mono : MonotoneOn κ (allowableInterval lamMin lamMax))
    (hκ_conv : ConvexOn ℝ (allowableInterval lamMin lamMax) κ)
    (hκ_deriv : ∀ lam ∈ allowableInterval lamMin lamMax,
      HasDerivWithinAt κ (κ' lam) (allowableInterval lamMin lamMax) lam)
    (hlamStar_mem : lamStar ∈ allowableInterval lamMin lamMax)
    (hlamStar_zero : gawGrad lamStar (gawTrueParam μH lamStar) + κ' lamStar = 0)
    (hlamStar_unique : ∀ lam ∈ allowableInterval lamMin lamMax,
      gawGrad lam (gawTrueParam μH lam) + κ' lam = 0 → lam = lamStar)
    (hMin : IsMinOn (stationaryObjective (gawMeanAoI μH) κ)
      (allowableInterval lamMin lamMax) lamStar)
    (hlamStep_meas : ∀ k, StronglyMeasurable[ℱ k] (lamStep k))
    (hlamStep_mem : ∀ k ω, lamStep k ω ∈ allowableInterval lamMin lamMax)
    (hH_meas : ∀ k i, StronglyMeasurable[ℱ (k + 1)] (H k i))
    (hH_law : ∀ k i, HasLaw (H k i) μH P)
    (hH_iid : ∀ k, iIndepFun (fun i ω ↦ H k i ω) P)
    (hH_indep : ∀ k, ProbabilityTheory.Indep (ℱ k)
      (MeasurableSpace.comap (fun ω (i : Fin (nStep k)) ↦ H k i ω) inferInstance) P)
    (hc₁ : 0 < c₁) (hα_gt : 1 / 2 < α) (hα_le : α ≤ 1)
    (hc₂ : 0 < c₂) (hβ : 2 * (1 - α) < β)
    (hnStep : ∀ k, sgdSampleScale c₂ β k ≤ (nStep k : ℝ))
    (hIter : ∀ k, lamStep (k + 1) =ᵐ[P] fun ω ↦
      sgdStep lamMin lamMax gawGrad κ' (sgdStepSize c₁ α k) (lamStep k ω)
        (gawTruncEstimator lamMax K₁ K₂ (lamStep k ω) (fun i ↦ H k i ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ lamStep k ω) atTop (𝓝 lamStar) := by
  have hH2 : MemLp id 2 μH := hH4.mono_exponent (by norm_num)
  let θHat : ℕ → Ω → EuclideanSpace ℝ (Fin 3) := fun k ω ↦
    gawTruncEstimator lamMax K₁ K₂ (lamStep k ω) (fun i ↦ H k i ω)
  have hnStep_pos : ∀ k, 0 < nStep k := fun k ↦
    Nat.cast_pos.mp ((sgdSampleScale_pos hc₂ β k).trans_le (hnStep k))
  have hMemMin := mem_gawParamSpace_iff.mp (gawTrueParam_mem_gawParamSpace hH2 hlamMin
    (mem_allowableInterval_iff.mpr ⟨le_rfl, hlam_lt.le⟩) hK₁ hK₂)
  have hSubIoi : allowableInterval lamMin lamMax ⊆ Set.Ioi 0 := fun _ hlam ↦
    hlamMin.trans_le (mem_allowableInterval_iff.mp hlam).1
  have hθ_clamped_cont : Continuous (fun lam ↦
      gawTrueParam μH (ProbabilityTheory.projIcc lamMin lamMax lam)) :=
    ((continuousOn_gawTrueParam hH2).mono hSubIoi).comp_continuous
      (ProbabilityTheory.lipschitzWith_one_projIcc lamMin lamMax).continuous fun x ↦
      allowableInterval_eq_Icc lamMin lamMax ▸ ProbabilityTheory.projIcc_mem_Icc hlam_lt.le x
  let B : ℝ := ∫ h, ((|h| + lamMin⁻¹) ^ 2 + (|h| + lamMin⁻¹) ^ 4 + 1) ∂μH
  have hB_pos : 0 < B := by
    have hg4 : MemLp (fun h : ℝ ↦ |h| + lamMin⁻¹) 4 μH := hH4.abs.add (memLp_const lamMin⁻¹)
    have hg_four : Integrable (fun h : ℝ ↦ (|h| + lamMin⁻¹) ^ 4) μH :=
      (hg4.integrable_norm_pow (by norm_num)).congr (Filter.Eventually.of_forall fun h ↦ by
        dsimp only; rw [Real.norm_of_nonneg (by positivity)])
    have hB_int : Integrable (fun h : ℝ ↦ (|h| + lamMin⁻¹) ^ 2 + (|h| + lamMin⁻¹) ^ 4 + 1) μH :=
      ((hg4.mono_exponent (by norm_num)).integrable_sq.add hg_four).add (integrable_const _)
    have hge1 : (1 : ℝ) ≤ B := by
      calc (1 : ℝ) = ∫ _h, (1 : ℝ) ∂μH := by simp
        _ ≤ B := integral_mono (integrable_const _) hB_int fun h ↦ by
            nlinarith [sq_nonneg (|h| + lamMin⁻¹), sq_nonneg ((|h| + lamMin⁻¹) ^ 2)]
    linarith
  have hEst_meas_prod := measurable_gawTruncEstimator_prod lamMax K₁ K₂
  have hCondMSE : ∀ k, Integrable (fun ω ↦ ‖gawTrueParam μH (lamStep k ω) - θHat k ω‖ ^ 2) P ∧
      (P[fun ω ↦ ‖gawTrueParam μH (lamStep k ω) - θHat k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
        fun _ ↦ B / (nStep k : ℝ)) := fun k ↦ by
    have _ : NeZero (nStep k) := ⟨(hnStep_pos k).ne'⟩
    have hY_meas : Measurable (fun ω (i : Fin (nStep k)) ↦ H k i ω) :=
      measurable_pi_iff.mpr fun i ↦ ((hH_meas k i).mono (ℱ.le (k + 1))).measurable
    let Φ : ℝ → (Fin (nStep k) → ℝ) → ℝ := fun lam y ↦
      ‖gawTrueParam μH lam - gawTruncEstimator lamMax K₁ K₂ lam y‖ ^ 2
    let Φc : ℝ → (Fin (nStep k) → ℝ) → ℝ := fun lam y ↦
      ‖gawTrueParam μH (ProbabilityTheory.projIcc lamMin lamMax lam) -
        gawTruncEstimator lamMax K₁ K₂ lam y‖ ^ 2
    have hΦ_ind_meas :
        Measurable ((allowableInterval lamMin lamMax ×ˢ Set.univ).indicator
          (Function.uncurry Φ)) := by
      have heq : (allowableInterval lamMin lamMax ×ˢ Set.univ).indicator (Function.uncurry Φ) =
          (allowableInterval lamMin lamMax ×ˢ Set.univ).indicator (Function.uncurry Φc) := by
        ext ⟨lam, y⟩; by_cases hmem : lam ∈ allowableInterval lamMin lamMax
        · rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨hmem, trivial⟩),
            Set.indicator_of_mem (Set.mem_prod.mpr ⟨hmem, trivial⟩)]
          dsimp only [Function.uncurry, Φ, Φc]
          rw [ProbabilityTheory.projIcc_eq_self (allowableInterval_eq_Icc lamMin lamMax ▸ hmem)]
        · simp [hmem]
      exact heq ▸ ((((hθ_clamped_cont.measurable.comp measurable_fst).sub
        (hEst_meas_prod (nStep k))).norm).pow_const 2).indicator
          ((allowableInterval_eq_Icc lamMin lamMax ▸ measurableSet_Icc).prod MeasurableSet.univ)
    exact integrable_and_condExp_le_of_indep (ℱ.le k) (hlamStep_meas k) (hlamStep_mem k) hY_meas
      (hH_indep k) hΦ_ind_meas (fun _ _ _ ↦ sq_nonneg _) (by positivity) fun lam hlam ↦
      gaw_theta_MSE hH4 hlamMin hlam hK₁ hK₂ (hH_law k) fun _ _ hij ↦ (hH_iid k).indepFun hij
  have hθHat_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (θHat k) := fun k ↦
    ((hEst_meas_prod (nStep k)).comp
      (((hlamStep_meas k).mono (ℱ.mono k.le_succ)).measurable.prodMk
        ((@measurable_pi_iff Ω _ _ (ℱ (k + 1)) _).mpr fun i ↦
          (hH_meas k i).measurable))).stronglyMeasurable
  exact thm_SGD_convergence_2
    { hlam_pos := hlamMin, hlam_lt := hlam_lt, hκ_mono := hκ_mono, hκ_conv := hκ_conv,
      hκ_deriv := hκ_deriv, hAoI_contDiff := (contDiffOn_gawMeanAoI hH2).mono hSubIoi,
      hθ_mem := fun _ hlam ↦ gawTrueParam_mem_gawParamSpace hH2 hlamMin hlam hK₁ hK₂,
      hAoI_grad := fun _ hlam ↦ (hasDerivAt_gawMeanAoI hH2 (hSubIoi hlam)).hasDerivWithinAt,
      hlamStar_mem := hlamStar_mem, hlamStar_zero := hlamStar_zero,
      hlamStar_unique := hlamStar_unique,
      hg_meas := (continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_uncurry_gawGrad hlamMin hlam_lt.le)).measurable,
      hLips := gaw_g_lip hlamMin hlam_lt.le, hlamStep_meas := hlamStep_meas,
      hlamStep_mem := hlamStep_mem, hθHat_meas := hθHat_meas,
      hθHat_mem := fun _ _ ↦ gawTruncEstimator_mem_gawParamSpace
        (hMemMin.1.1.trans hMemMin.1.2) (hMemMin.2.1.1.trans hMemMin.2.1.2) _ _,
      hnStep_pos := hnStep_pos, hMSE_int := fun k ↦ (hCondMSE k).1,
      hMSE := ⟨B, hB_pos, fun k ↦ (hCondMSE k).2⟩ }
    hMin hc₁ hα_gt hα_le hc₂ hβ hnStep hIter

/-- Corollary of `prop_GAW_convergence` assuming the service-time law $\mu_H$ is absolutely
continuous with respect to Lebesgue measure (`μH ≪ volume`). -/
theorem prop_GAW_convergence_of_ac {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hAC : μH ≪ volume) (hH4 : MemLp id 4 μH)
    {lamMin lamMax K₁ K₂ lamStar c₁ α c₂ β : ℝ} {κ κ' : ℝ → ℝ}
    {ℱ : Filtration ℕ mΩ} {lamStep : ℕ → Ω → ℝ} {nStep : ℕ → ℕ}
    {H : (k : ℕ) → Fin (nStep k) → Ω → ℝ}
    (hlamMin : 0 < lamMin) (hlam_lt : lamMin < lamMax)
    (hK₁ : gawTrueParam μH lamMin 0 ≤ K₁) (hK₂ : gawTrueParam μH lamMin 1 ≤ K₂)
    (hκ_mono : MonotoneOn κ (allowableInterval lamMin lamMax))
    (hκ_conv : ConvexOn ℝ (allowableInterval lamMin lamMax) κ)
    (hκ_deriv : ∀ lam ∈ allowableInterval lamMin lamMax,
      HasDerivWithinAt κ (κ' lam) (allowableInterval lamMin lamMax) lam)
    (hlamStar_mem : lamStar ∈ allowableInterval lamMin lamMax)
    (hlamStar_zero : gawGrad lamStar (gawTrueParam μH lamStar) + κ' lamStar = 0)
    (hlamStar_unique : ∀ lam ∈ allowableInterval lamMin lamMax,
      gawGrad lam (gawTrueParam μH lam) + κ' lam = 0 → lam = lamStar)
    (hMin : IsMinOn (stationaryObjective (gawMeanAoI μH) κ)
      (allowableInterval lamMin lamMax) lamStar)
    (hlamStep_meas : ∀ k, StronglyMeasurable[ℱ k] (lamStep k))
    (hlamStep_mem : ∀ k ω, lamStep k ω ∈ allowableInterval lamMin lamMax)
    (hH_meas : ∀ k i, StronglyMeasurable[ℱ (k + 1)] (H k i))
    (hH_law : ∀ k i, HasLaw (H k i) μH P)
    (hH_iid : ∀ k, iIndepFun (fun i ω ↦ H k i ω) P)
    (hH_indep : ∀ k, ProbabilityTheory.Indep (ℱ k)
      (MeasurableSpace.comap (fun ω (i : Fin (nStep k)) ↦ H k i ω) inferInstance) P)
    (hc₁ : 0 < c₁) (hα_gt : 1 / 2 < α) (hα_le : α ≤ 1)
    (hc₂ : 0 < c₂) (hβ : 2 * (1 - α) < β)
    (hnStep : ∀ k, sgdSampleScale c₂ β k ≤ (nStep k : ℝ))
    (hIter : ∀ k, lamStep (k + 1) =ᵐ[P] fun ω ↦
      sgdStep lamMin lamMax gawGrad κ' (sgdStepSize c₁ α k) (lamStep k ω)
        (gawTruncEstimator lamMax K₁ K₂ (lamStep k ω) (fun i ↦ H k i ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ lamStep k ω) atTop (𝓝 lamStar) :=
  let _ : NullSingletonClass μH := nullSingletonClass_of_absolutelyContinuous_volume hAC
  prop_GAW_convergence hH4 hlamMin hlam_lt hK₁ hK₂ hκ_mono hκ_conv hκ_deriv hlamStar_mem
    hlamStar_zero hlamStar_unique hMin hlamStep_meas hlamStep_mem hH_meas hH_law hH_iid hH_indep
    hc₁ hα_gt hα_le hc₂ hβ hnStep hIter

private lemma expMeasure_excess_integral_pow (k : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∫ x, (Set.Ioi a).indicator (fun t : ℝ ↦ (t - a) ^ k) x ∂(ProbabilityTheory.expMeasure 1) =
      Real.exp (-a) * ∫ u, u ^ k ∂(ProbabilityTheory.expMeasure 1) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    isProbabilityMeasure_expMeasure one_pos
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos]
  simp only [one_mul, smul_eq_mul]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have heqL : (fun x : ℝ ↦ (Set.Ioi 0).indicator
      (fun x ↦ Real.exp (-x) * (Set.Ioi a).indicator (fun t ↦ (t - a) ^ k) x) x) =
      fun x ↦ (Set.Ioi a).indicator (fun t ↦ Real.exp (-t) * (t - a) ^ k) x := by
    ext x; by_cases hx : a < x
    · rw [Set.indicator_of_mem (lt_of_le_of_lt ha hx), Set.indicator_of_mem hx,
        Set.indicator_of_mem hx]
    · by_cases hx0 : 0 < x
      · rw [Set.indicator_of_mem hx0, Set.indicator_of_notMem hx, mul_zero,
          Set.indicator_of_notMem hx]
      · rw [Set.indicator_of_notMem hx0, Set.indicator_of_notMem hx]
  rw [heqL, ← integral_add_left_eq_self _ a, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_); dsimp only
  by_cases hu : 0 < u
  · rw [Set.indicator_of_mem (by linarith : a < a + u), Set.indicator_of_mem hu, neg_add,
      Real.exp_add]; ring
  · rw [Set.indicator_of_notMem (by linarith : ¬ (a < a + u)), Set.indicator_of_notMem hu, mul_zero]

private lemma expMeasure_max_moments {a : ℝ} (ha : 0 ≤ a) :
    (∫ h, max h a ∂(ProbabilityTheory.expMeasure 1) = a + Real.exp (-a)) ∧
      (∫ h, (max h a) ^ 2 ∂(ProbabilityTheory.expMeasure 1) =
        a ^ 2 + (2 * a + 2) * Real.exp (-a)) := by
  let μH : Measure ℝ := ProbabilityTheory.expMeasure 1
  have _ : IsProbabilityMeasure μH := isProbabilityMeasure_expMeasure one_pos
  have hH_int : Integrable id μH :=
    (TauCeti.Probability.memLp_id_expMeasure one_pos).integrable one_le_two
  have hEx1_int : Integrable (fun h : ℝ ↦ (Set.Ioi a).indicator (fun t ↦ t - a) h) μH :=
    (hH_int.sub (integrable_const a)).indicator measurableSet_Ioi
  have hEx2_int : Integrable (fun h : ℝ ↦ (Set.Ioi a).indicator (fun t ↦ (t - a) ^ 2) h) μH := by
    rw [show (fun t : ℝ ↦ (t - a) ^ 2) = fun t ↦ t ^ 2 - (2 * a) * t + a ^ 2 by ext t; ring]
    exact (((TauCeti.Probability.integrable_pow_expMeasure one_pos 2).sub
      (hH_int.const_mul (2 * a))).add (integrable_const (a ^ 2))).indicator measurableSet_Ioi
  have hex1 : ∫ x, (Set.Ioi a).indicator (fun t ↦ t - a) x ∂μH = Real.exp (-a) := by
    have h1 := expMeasure_excess_integral_pow 1 ha
    simp only [pow_one] at h1
    change _ = Real.exp (-a) * ∫ u, u ∂μH at h1
    rw [h1, TauCeti.Probability.integral_id_expMeasure one_pos, inv_one, mul_one]
  have hex2 : ∫ x, (Set.Ioi a).indicator (fun t ↦ (t - a) ^ 2) x ∂μH = 2 * Real.exp (-a) := by
    have h2 := expMeasure_excess_integral_pow 2 ha
    change _ = Real.exp (-a) * ∫ u, u ^ 2 ∂μH at h2
    rw [h2, TauCeti.Probability.integral_sq_expMeasure one_pos, one_pow, div_one, mul_comm]
  refine ⟨?_, ?_⟩
  · have heq : (fun h : ℝ ↦ max h a) = fun h ↦ a + (Set.Ioi a).indicator (fun t ↦ t - a) h := by
      ext h; by_cases hx : a < h
      · rw [max_eq_left hx.le, Set.indicator_of_mem hx]; ring
      · rw [max_eq_right (le_of_not_gt hx), Set.indicator_of_notMem hx, add_zero]
    rw [heq, integral_add (integrable_const _) hEx1_int, integral_const, probReal_univ, one_smul,
      hex1]
  · have heq : (fun h : ℝ ↦ (max h a) ^ 2) =
        fun h ↦ (a ^ 2 + 2 * a * (Set.Ioi a).indicator (fun t ↦ t - a) h) +
          (Set.Ioi a).indicator (fun t ↦ (t - a) ^ 2) h := by
      ext h; by_cases hx : a < h
      · rw [max_eq_left hx.le, Set.indicator_of_mem hx, Set.indicator_of_mem hx]; ring
      · rw [max_eq_right (le_of_not_gt hx), Set.indicator_of_notMem hx,
          Set.indicator_of_notMem hx]; ring
    have hInt1 : Integrable (fun h : ℝ ↦
        a ^ 2 + 2 * a * (Set.Ioi a).indicator (fun t ↦ t - a) h) μH :=
      (integrable_const (a ^ 2)).add (hEx1_int.const_mul (2 * a))
    rw [heq]
    calc ∫ h, ((a ^ 2 + 2 * a * (Set.Ioi a).indicator (fun t ↦ t - a) h) +
          (Set.Ioi a).indicator (fun t ↦ (t - a) ^ 2) h) ∂μH
        = ∫ h, (a ^ 2 + 2 * a * (Set.Ioi a).indicator (fun t ↦ t - a) h) ∂μH +
            ∫ h, (Set.Ioi a).indicator (fun t ↦ (t - a) ^ 2) h ∂μH :=
          integral_add hInt1 hEx2_int
      _ = (∫ _h, a ^ 2 ∂μH + ∫ h, 2 * a * (Set.Ioi a).indicator (fun t ↦ t - a) h ∂μH) +
            ∫ x, (Set.Ioi a).indicator (fun t ↦ (t - a) ^ 2) x ∂μH := by
          rw [integral_add (integrable_const (a ^ 2)) (hEx1_int.const_mul (2 * a))]
      _ = a ^ 2 + (2 * a + 2) * Real.exp (-a) := by
          rw [integral_const, probReal_univ, one_smul, integral_const_mul, hex1, hex2]; ring

private lemma gaw_expMeasure_closed_form {lam : ℝ} (hlam : 0 < lam) :
    gawMeanAoI (ProbabilityTheory.expMeasure 1) lam =
      (lam⁻¹ ^ 2 + (2 * lam⁻¹ + 2) * Real.exp (-lam⁻¹)) /
        (2 * (lam⁻¹ + Real.exp (-lam⁻¹))) + 1 := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    isProbabilityMeasure_expMeasure one_pos
  have hm := expMeasure_max_moments (inv_pos.mpr hlam).le
  simp_rw [← add_gawWait_eq_max lam] at hm
  rw [gawMeanAoI_apply, hm.1, hm.2, TauCeti.Probability.integral_id_expMeasure one_pos, inv_one]

private def gawWitnessBlock : ℕ → Type
  | 0 => Unit
  | k + 1 => Fin (sgdSampleCount 1 2 k) → ℝ

private local instance instMeasurableSpaceGawWitnessBlock :
    (m : ℕ) → MeasurableSpace (gawWitnessBlock m)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | k + 1 => inferInstanceAs (MeasurableSpace (Fin (sgdSampleCount 1 2 k) → ℝ))

private noncomputable def gawWitnessBlockMeasure : (m : ℕ) → Measure (gawWitnessBlock m)
  | 0 => Measure.dirac ()
  | k + 1 => Measure.pi fun _ : Fin (sgdSampleCount 1 2 k) ↦ ProbabilityTheory.expMeasure 1

private local instance instIsProbGawWitnessBlock (m : ℕ) :
    IsProbabilityMeasure (gawWitnessBlockMeasure m) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    isProbabilityMeasure_expMeasure one_pos
  cases m with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ k => exact Measure.pi.instIsProbabilityMeasure _

private lemma measurable_gawSgdStep (lamMin lamMax c γ : ℝ) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      sgdStep lamMin lamMax gawGrad (fun _ ↦ c) γ p.1 p.2) := by
  have hc : ∀ j : Fin 3, Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.2 j) := fun j ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp continuous_snd).measurable
  have hg : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ gawGrad p.1 p.2) := by
    simp_rw [gawGrad_apply]
    exact ((hc 2).div ((measurable_const.mul (measurable_fst.pow_const 2)).mul
      ((hc 0).pow_const 2))).mul ((hc 1).sub ((measurable_const.div measurable_fst).mul (hc 0)))
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      sgdStep lamMin lamMax gawGrad (fun _ ↦ c) γ p.1 p.2) =
      fun p ↦ ProbabilityTheory.projIcc lamMin lamMax (p.1 - γ * (gawGrad p.1 p.2 + c)) := by
    ext p; rw [sgdStep_apply, sgdEstGrad_apply, projAllowable_eq_projIcc]
  exact heq ▸ (ProbabilityTheory.lipschitzWith_one_projIcc lamMin lamMax).continuous.measurable.comp
    (measurable_fst.sub ((hg.add measurable_const).const_mul γ))

private noncomputable def gawWitnessIter (K₁ K₂ c : ℝ) :
    ℕ → ((m : ℕ) → gawWitnessBlock m) → ℝ
  | 0, _ => 1 / 2
  | k + 1, ω =>
    sgdStep (1 / 2) 1 gawGrad (fun _ ↦ c) (sgdStepSize 1 1 k) (gawWitnessIter K₁ K₂ c k ω)
      (gawTruncEstimator 1 K₁ K₂ (gawWitnessIter K₁ K₂ c k ω) (ω (k + 1)))

/-- Concrete intended-domain non-vacuity witness for `prop_GAW_convergence_of_ac`: on an infinite
product probability space of epoch sample blocks under service-time law $\mu_H = \mathrm{Exp}(1)$
(which satisfies $\mu_H \ll \mathrm{volume}$ and $\mathbb{E}[H^4] < \infty$, with closed-form
mean AoI $\mathbb{E}_\lambda[A] = (\lambda^{-2} + (2\lambda^{-1} + 2) e^{-1/\lambda}) /
(2(\lambda^{-1} + e^{-1/\lambda})) + 1$), positive linear generation cost
$\kappa(\lambda) = c\,\lambda$ matching $-g(3/4; \theta_{3/4}) > 0$, unique interior minimizer
$\lambda_* = 3/4 \in [1/2, 1]$, natural block filtration `Filtration.piLE`, and initial rate
$\lambda^{\langle 0 \rangle} = 1/2 \ne 3/4$, all hypotheses of `prop_GAW_convergence_of_ac` hold
jointly and $\lambda^{\langle k \rangle} \to 3/4$ almost surely. -/
theorem exists_gaw_convergence_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (lamStep : ℕ → Ω → ℝ)
      (H : (k : ℕ) → Fin (sgdSampleCount 1 2 k) → Ω → ℝ),
      let μH : Measure ℝ := ProbabilityTheory.expMeasure 1
      let c : ℝ := -gawGrad (3 / 4) (gawTrueParam μH (3 / 4))
      let κ : ℝ → ℝ := fun lam ↦ c * lam
      let κ' : ℝ → ℝ := fun _ ↦ c
      let K₁ : ℝ := 2 + Real.exp (-2)
      let K₂ : ℝ := 4 + 6 * Real.exp (-2)
      μH ≪ volume ∧
      0 < c ∧
      (∀ lam > 0, gawMeanAoI μH lam =
        (lam⁻¹ ^ 2 + (2 * lam⁻¹ + 2) * Real.exp (-lam⁻¹)) /
          (2 * (lam⁻¹ + Real.exp (-lam⁻¹))) + 1) ∧
      StrictConvexOn ℝ (allowableInterval (1 / 2) 1) (gawMeanAoI μH) ∧
      gawGrad (3 / 4) (gawTrueParam μH (3 / 4)) + κ' (3 / 4) = 0 ∧
      (∀ lam ∈ allowableInterval (1 / 2) 1,
        gawGrad lam (gawTrueParam μH lam) + κ' lam = 0 → lam = 3 / 4) ∧
      IsMinOn (stationaryObjective (gawMeanAoI μH) κ) (allowableInterval (1 / 2) 1) (3 / 4) ∧
      (∀ k, StronglyMeasurable[ℱ k] (lamStep k)) ∧
      (∀ k ω, lamStep k ω ∈ allowableInterval (1 / 2) 1) ∧
      (∀ ω, lamStep 0 ω = 1 / 2) ∧
      (∀ k i, StronglyMeasurable[ℱ (k + 1)] (H k i)) ∧
      (∀ k i, HasLaw (H k i) μH P) ∧
      (∀ k, iIndepFun (fun i ω ↦ H k i ω) P) ∧
      (∀ k, ProbabilityTheory.Indep (ℱ k)
        (MeasurableSpace.comap (fun ω (i : Fin (sgdSampleCount 1 2 k)) ↦ H k i ω) inferInstance)
        P) ∧
      (∀ k ω, lamStep (k + 1) ω =
        sgdStep (1 / 2) 1 gawGrad κ' (sgdStepSize 1 1 k) (lamStep k ω)
          (gawTruncEstimator 1 K₁ K₂ (lamStep k ω) (fun i ↦ H k i ω))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ lamStep k ω) atTop (𝓝 (3 / 4))) := by
  let Ω := (m : ℕ) → gawWitnessBlock m
  let P : Measure Ω := Measure.infinitePi gawWitnessBlockMeasure
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    Filtration.piLE (X := gawWitnessBlock)
  let μH : Measure ℝ := ProbabilityTheory.expMeasure 1
  have : IsProbabilityMeasure μH := isProbabilityMeasure_expMeasure one_pos
  have hAC : μH ≪ volume := by
    rw [show μH = volume.withDensity (ProbabilityTheory.exponentialPDF 1) from
      TauCeti.Probability.expMeasure_eq_withDensity 1]
    exact MeasureTheory.withDensity_absolutelyContinuous _ _
  have : NullSingletonClass μH := nullSingletonClass_of_absolutelyContinuous_volume hAC
  have hH4 : MemLp id 4 μH := by
    have h4eq : (fun x : ℝ ↦ ‖x‖ ^ (4 : ℝ)) = fun x : ℝ ↦ x ^ 4 := by
      ext x; rw [Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show |x| ^ (4 : ℕ) = (|x| ^ 2) ^ 2 by ring, sq_abs]; ring
    have h4 : MemLp (fun x : ℝ ↦ ‖x‖ ^ (4 : ℝ)) 1 μH :=
      h4eq ▸ memLp_one_iff_integrable.mpr (TauCeti.Probability.integrable_pow_expMeasure one_pos 4)
    exact (memLp_norm_rpow_iff (p := (4 : ℝ≥0∞)) (q := (4 : ℝ≥0∞))
      continuous_id.aestronglyMeasurable (by norm_num) (by norm_num)).mp
      (by simpa [ENNReal.div_self] using h4)
  have hH2 : MemLp id 2 μH := hH4.mono_exponent (by norm_num)
  let c : ℝ := -gawGrad (3 / 4) (gawTrueParam μH (3 / 4))
  let κ : ℝ → ℝ := fun lam ↦ c * lam
  let κ' : ℝ → ℝ := fun _ ↦ c
  let K₁ : ℝ := 2 + Real.exp (-2)
  let K₂ : ℝ := 4 + 6 * Real.exp (-2)
  let H : (k : ℕ) → Fin (sgdSampleCount 1 2 k) → Ω → ℝ := fun k i ω ↦ ω (k + 1) i
  have hAoI_eq : ∀ lam > 0, gawMeanAoI μH lam =
      (lam⁻¹ ^ 2 + (2 * lam⁻¹ + 2) * Real.exp (-lam⁻¹)) /
        (2 * (lam⁻¹ + Real.exp (-lam⁻¹))) + 1 := fun _ hlam ↦ gaw_expMeasure_closed_form hlam
  have hTrue_eq : ∀ lam > 0,
      gawTrueParam μH lam 0 = lam⁻¹ + Real.exp (-lam⁻¹) ∧
        gawTrueParam μH lam 1 = lam⁻¹ ^ 2 + (2 * lam⁻¹ + 2) * Real.exp (-lam⁻¹) ∧
        gawTrueParam μH lam 2 = 1 - Real.exp (-lam⁻¹) := fun lam hlam ↦ by
    have ha : 0 ≤ lam⁻¹ := (inv_pos.mpr hlam).le
    have hm := expMeasure_max_moments ha
    simp_rw [← add_gawWait_eq_max lam] at hm
    rw [gawTrueParam_zero, gawTrueParam_one, gawTrueParam_two]
    refine ⟨hm.1, hm.2, ?_⟩
    have hIci_Ioi : μH.real (Set.Ici lam⁻¹) = μH.real (Set.Ioi lam⁻¹) := by
      have hsingR : μH.real {lam⁻¹} = 0 := by
        rw [measureReal_def, measure_singleton lam⁻¹, ENNReal.toReal_zero]
      rw [show Set.Ici lam⁻¹ = Set.Ioi lam⁻¹ ∪ {lam⁻¹} by ext x; simp [le_iff_eq_or_lt],
        measureReal_union (Set.disjoint_singleton_right.mpr (by simp))
          (MeasurableSet.singleton _) (measure_ne_top μH _) (measure_ne_top μH _),
        hsingR, add_zero]
    have hpr := MeasureTheory.probReal_compl_eq_one_sub (μ := μH)
      (measurableSet_Iio : MeasurableSet (Set.Iio lam⁻¹))
    rw [show (Set.Iio lam⁻¹)ᶜ = Set.Ici lam⁻¹ by ext x; simp] at hpr
    rw [show μH.real (Set.Iio lam⁻¹) = 1 - μH.real (Set.Ici lam⁻¹) by linarith, hIci_Ioi,
      TauCeti.Probability.measureReal_Ioi_expMeasure one_pos lam⁻¹,
      ite_eq_left_iff.mpr fun hc ↦ (hc ha).elim, one_mul]
  have hGrad_eq : ∀ lam > 0, gawGrad lam (gawTrueParam μH lam) =
      -((1 - Real.exp (-lam⁻¹)) * (lam⁻¹ ^ 2 - 2 * Real.exp (-lam⁻¹))) /
        (2 * (1 + lam * Real.exp (-lam⁻¹)) ^ 2) := fun lam hlam ↦ by
    obtain ⟨h0, h1, h2⟩ := hTrue_eq lam hlam
    rw [gawGrad_apply, h0, h1, h2]
    have hden1 : lam⁻¹ + Real.exp (-lam⁻¹) ≠ 0 := by positivity
    have hden2 : 1 + lam * Real.exp (-lam⁻¹) ≠ 0 := by positivity
    field_simp [hlam.ne', hden1, hden2]; ring
  have hF_smono : StrictMonoOn (fun lam : ℝ ↦ gawGrad lam (gawTrueParam μH lam))
      (Set.Icc (1 / 2) 1) := by
    intro x hx y hy hxy
    have hx_pos : 0 < x := by linarith [hx.1]
    have hy_pos : 0 < y := by linarith [hy.1]
    change gawGrad x (gawTrueParam μH x) < gawGrad y (gawTrueParam μH y)
    rw [hGrad_eq x hx_pos, hGrad_eq y hy_pos]
    have hinv_lt : y⁻¹ < x⁻¹ := inv_strictAnti₀ hx_pos hxy
    have hex_lt : Real.exp (-x⁻¹) < Real.exp (-y⁻¹) := Real.exp_lt_exp.mpr (neg_lt_neg hinv_lt)
    have hN1_lt : 1 - Real.exp (-y⁻¹) < 1 - Real.exp (-x⁻¹) := by linarith
    have hN1_pos : 0 < 1 - Real.exp (-y⁻¹) := by
      linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr hy_pos))]
    have hN2_lt : y⁻¹ ^ 2 - 2 * Real.exp (-y⁻¹) < x⁻¹ ^ 2 - 2 * Real.exp (-x⁻¹) := by
      linarith [pow_lt_pow_left₀ hinv_lt (inv_pos.mpr hy_pos).le two_ne_zero]
    have hN2_pos : 0 < y⁻¹ ^ 2 - 2 * Real.exp (-y⁻¹) := by
      have hy_le1 : 1 ≤ y⁻¹ := (one_le_inv₀ hy_pos).mpr hy.2
      have hexp_le : Real.exp (-y⁻¹) ≤ (Real.exp 1)⁻¹ :=
        (Real.exp_neg 1).symm ▸ Real.exp_le_exp.mpr (by linarith)
      have hinv_e : 2 * (Real.exp 1)⁻¹ < 1 := by
        rw [mul_inv_lt_iff₀ (Real.exp_pos 1)]; linarith [Real.exp_one_gt_d9]
      nlinarith
    have hD_lt : 1 + x * Real.exp (-x⁻¹) < 1 + y * Real.exp (-y⁻¹) := by
      linarith [mul_lt_mul'' hxy hex_lt hx_pos.le (Real.exp_nonneg _)]
    have hD2_lt := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hD_lt (by positivity) two_ne_zero)
      two_pos
    have hq_lt := div_lt_div₀ (mul_lt_mul'' hN1_lt hN2_lt hN1_pos.le hN2_pos.le) hD2_lt.le
      (mul_pos (hN1_pos.trans hN1_lt) (hN2_pos.trans hN2_lt)).le (by positivity)
    rw [neg_div, neg_div]; exact neg_lt_neg hq_lt
  have hc_pos : 0 < c := by
    have hg_neg : gawGrad (3 / 4) (gawTrueParam μH (3 / 4)) < 0 := by
      rw [hGrad_eq (3 / 4) (by norm_num)]
      have hN1 : 0 < 1 - Real.exp (-(3 / 4 : ℝ)⁻¹) := by
        linarith [Real.exp_lt_one_iff.mpr (show -(3 / 4 : ℝ)⁻¹ < 0 by norm_num)]
      have hN2 : 0 < (3 / 4 : ℝ)⁻¹ ^ 2 - 2 * Real.exp (-(3 / 4 : ℝ)⁻¹) := by
        have hadd := Real.add_one_lt_exp (show (3 / 4 : ℝ)⁻¹ ≠ 0 by norm_num)
        have hexp : Real.exp (-(3 / 4 : ℝ)⁻¹) < 3 / 7 := by
          rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
          norm_num at hadd ⊢; linarith
        norm_num at hexp ⊢; linarith
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hN1 hN2)) (by positivity)
    dsimp only [c]; linarith
  have hSConv : StrictConvexOn ℝ (allowableInterval (1 / 2) 1) (gawMeanAoI μH) := by
    rw [allowableInterval_eq_Icc]
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc _ _)
      ((contDiffOn_gawMeanAoI hH2).continuousOn.mono fun _ h ↦ show (0 : ℝ) < _ by linarith [h.1])
      fun x hx y hy hxy ↦ ?_
    rw [interior_Icc] at hx hy
    rw [(hasDerivAt_gawMeanAoI hH2 (by linarith [hx.1])).deriv,
      (hasDerivAt_gawMeanAoI hH2 (by linarith [hy.1])).deriv]
    exact hF_smono ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy
  have hZero : gawGrad (3 / 4) (gawTrueParam μH (3 / 4)) + κ' (3 / 4) = 0 := by
    dsimp only [κ', c]; ring
  have hUnique : ∀ lam ∈ allowableInterval (1 / 2) 1,
      gawGrad lam (gawTrueParam μH lam) + κ' lam = 0 → lam = 3 / 4 := fun lam hlam hz ↦
    hF_smono.injOn (allowableInterval_eq_Icc (1 / 2) 1 ▸ hlam) (by simp; norm_num)
      (by dsimp only [κ', c] at hz; linarith)
  have hκ_mono : MonotoneOn κ (allowableInterval (1 / 2) 1) := fun _ _ _ _ hab ↦ by
    dsimp only [κ]; exact mul_le_mul_of_nonneg_left hab hc_pos.le
  have hκ_conv : ConvexOn ℝ (allowableInterval (1 / 2) 1) κ :=
    (convexOn_id (convex_allowableInterval (1 / 2) 1)).smul hc_pos.le
  have hκ_deriv : ∀ lam ∈ allowableInterval (1 / 2) 1,
      HasDerivWithinAt κ (κ' lam) (allowableInterval (1 / 2) 1) lam := fun lam _ ↦ by
    simpa only [κ, κ', mul_one] using ((hasDerivAt_id' lam).const_mul c).hasDerivWithinAt
  have hK₁_eq : gawTrueParam μH (1 / 2) 0 = K₁ := by
    simpa only [inv_div] using (hTrue_eq (1 / 2) (by norm_num)).1.trans (by norm_num [K₁])
  have hK₂_eq : gawTrueParam μH (1 / 2) 1 = K₂ := by
    simpa only [inv_div] using
      (hTrue_eq (1 / 2) (by norm_num)).2.1.trans (by dsimp only [K₂]; norm_num)
  have hBlockMeas : ∀ k, Measurable[ℱ (k + 1)] (fun ω : Ω ↦ ω (k + 1)) := fun k ↦ by
    have hRestr : Measurable[ℱ (k + 1)] (Preorder.frestrictLe (π := gawWitnessBlock) (k + 1)) := by
      change Measurable[Filtration.piLE (X := gawWitnessBlock) (k + 1)] _
      rw [Filtration.piLE_eq_comap_frestrictLe]; exact comap_measurable _
    exact Measurable.comp (mα := ℱ (k + 1))
      (measurable_pi_apply (⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (k + 1))) hRestr
  have hIter_meas : ∀ k, StronglyMeasurable[ℱ k] (gawWitnessIter K₁ K₂ c k) := by
    intro k; induction k with
    | zero => exact stronglyMeasurable_const
    | succ m ihm =>
      have hm_succ : Measurable[ℱ (m + 1)] (gawWitnessIter K₁ K₂ c m) :=
        (ihm.mono (ℱ.mono m.le_succ)).measurable
      have hEst_m := (measurable_gawTruncEstimator_prod 1 K₁ K₂ (sgdSampleCount 1 2 m)).comp
        (hm_succ.prodMk (hBlockMeas m))
      exact ((measurable_gawSgdStep (1 / 2) 1 c (sgdStepSize 1 1 m)).comp
        (hm_succ.prodMk hEst_m)).stronglyMeasurable
  have hIter_mem : ∀ k ω, gawWitnessIter K₁ K₂ c k ω ∈ allowableInterval (1 / 2) 1 := fun k _ ↦ by
    cases k with
    | zero => rw [mem_allowableInterval_iff]; change (1 / 2 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1; norm_num
    | succ m => exact sgdStep_mem_allowableInterval (by norm_num) gawGrad κ' (sgdStepSize 1 1 m) _ _
  have hH_meas : ∀ k i, StronglyMeasurable[ℱ (k + 1)] (H k i) := fun k i ↦
    (Measurable.comp (mα := ℱ (k + 1))
      (measurable_pi_apply (X := fun _ : Fin (sgdSampleCount 1 2 k) ↦ ℝ) i)
      (hBlockMeas k)).stronglyMeasurable
  have hmp_block : ∀ k, MeasurePreserving (fun ω : Ω ↦ ω (k + 1)) P
      (Measure.pi fun _ : Fin (sgdSampleCount 1 2 k) ↦ μH) := fun k ↦
    measurePreserving_eval_infinitePi (μ := gawWitnessBlockMeasure) (k + 1)
  have hmp_ki : ∀ k (i : Fin (sgdSampleCount 1 2 k)), MeasurePreserving (H k i) P μH := fun k i ↦
    (measurePreserving_eval (μ := fun _ : Fin (sgdSampleCount 1 2 k) ↦ μH) i).comp (hmp_block k)
  have hH_law : ∀ k i, HasLaw (H k i) μH P := fun k i ↦
    ⟨(hmp_ki k i).measurable.aemeasurable, (hmp_ki k i).map_eq⟩
  have hH_iid : ∀ k, iIndepFun (fun i ω ↦ H k i ω) P := fun k ↦ by
    change iIndepFun (fun i (ω : Ω) ↦ ω (k + 1) i) P
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hmp_ki k i).measurable.aemeasurable]
    exact (hmp_block k).map_eq.trans (by simp_rw [(hmp_ki k _).map_eq]; rfl)
  have hH_indep : ∀ k, ProbabilityTheory.Indep (ℱ k)
      (MeasurableSpace.comap (fun ω (i : Fin (sgdSampleCount 1 2 k)) ↦ H k i ω) inferInstance) P :=
    fun k ↦ by
      change ProbabilityTheory.Indep (Filtration.piLE (X := gawWitnessBlock) k)
        (MeasurableSpace.comap (fun ω : Ω ↦ ω (k + 1)) inferInstance) P
      rw [Filtration.piLE_eq_comap_frestrictLe]
      have hFinInd := (ProbabilityTheory.iIndepFun_infinitePi (P := gawWitnessBlockMeasure)
        (X := fun _ x ↦ x) (fun _ ↦ measurable_id)).indepFun_finset (Finset.Iic k) {k + 1}
        (by simp) (fun m ↦ measurable_pi_apply m)
      exact (ProbabilityTheory.IndepFun_iff_Indep _ _ P).mp (hFinInd.comp measurable_id
        (measurable_pi_apply (⟨k + 1, Finset.mem_singleton_self (k + 1)⟩ : ({k + 1} : Finset ℕ))))
  have hnStep : ∀ k, sgdSampleScale 1 2 k ≤ (sgdSampleCount 1 2 k : ℝ) := fun k ↦ by
    rw [sgdSampleCount_apply]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hMin : IsMinOn (stationaryObjective (gawMeanAoI μH) κ)
      (allowableInterval (1 / 2) 1) (3 / 4) := by
    have hConvF : ConvexOn ℝ (allowableInterval (1 / 2) 1)
        (stationaryObjective (gawMeanAoI μH) κ) :=
      stationaryObjective_def (gawMeanAoI μH) κ ▸ hSConv.convexOn.add hκ_conv
    have hstar : (3 / 4 : ℝ) ∈ allowableInterval (1 / 2) 1 := by
      rw [mem_allowableInterval_iff]; norm_num
    have hD0 : HasDerivWithinAt (stationaryObjective (gawMeanAoI μH) κ) 0
        (allowableInterval (1 / 2) 1) (3 / 4) := by
      simpa only [hZero] using hasDerivWithinAt_stationaryObjective
        (hasDerivAt_gawMeanAoI hH2 (by norm_num)).hasDerivWithinAt (hκ_deriv (3 / 4) hstar)
    intro lam hlam
    change stationaryObjective (gawMeanAoI μH) κ (3 / 4) ≤ stationaryObjective (gawMeanAoI μH) κ lam
    rcases lt_trichotomy lam (3 / 4) with hlt | heq | hgt
    · have hs := hConvF.slope_le_of_hasDerivWithinAt hlam hstar hlt hD0
      rw [slope_def_field] at hs
      linarith [((div_nonpos_iff.mp hs).resolve_left (not_and_of_not_right _ (by linarith))).1]
    · subst heq; exact le_rfl
    · have hs := hConvF.le_slope_of_hasDerivWithinAt hstar hlam hgt hD0
      rw [slope_def_field] at hs
      linarith [((div_nonneg_iff.mp hs).resolve_right (not_and_of_not_right _ (by linarith))).1]
  have hConv := prop_GAW_convergence_of_ac hAC hH4 (by norm_num) (by norm_num) hK₁_eq.le hK₂_eq.le
    hκ_mono hκ_conv hκ_deriv (by rw [mem_allowableInterval_iff]; norm_num) hZero hUnique hMin
    hIter_meas hIter_mem hH_meas hH_law hH_iid hH_indep one_pos (by norm_num) le_rfl
    one_pos (by norm_num) hnStep (fun _ ↦ Filter.EventuallyEq.rfl)
  exact ⟨Ω, inferInstance, P, inferInstance, ℱ, gawWitnessIter K₁ K₂ c, H,
    hAC, hc_pos, hAoI_eq, hSConv, hZero, hUnique, hMin, hIter_meas, hIter_mem,
    fun _ ↦ rfl, hH_meas, hH_law, hH_iid, hH_indep, fun _ _ ↦ rfl, hConv⟩

end Papers.arxiv_2610_13142
