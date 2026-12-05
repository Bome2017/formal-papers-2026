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

public import Papers.arxiv_2610_13142.AoIModel
public import Papers.arxiv_2610_13142.SGDConvergence
public import PaperLib.Probability.Queueing.PollaczekKhinchin
public import TauCeti.Probability.Moments.SampleMean
public import TauCeti.Probability.Distributions.Exponential.Basic

import PaperLib.Probability.Queueing.MG1BusyTransform
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Moments.Chebyshev

/-!
# Example 3: Preemptive LCFS $M/GI/1$ Queue with Censored Partial Observations

This module formalizes Example 3 of the structure-aware Age of Information (AoI) online
optimization framework under standard Lean axioms:

* **Stationary mean AoI and exact Laplace–Stieltjes calculus**:
  stationary mean AoI $\mathbb{E}_\lambda[A] = 1 / (\lambda f_H^*(\lambda))$, true parameter
  vector $\theta_\lambda = (f_H^*(\lambda), f_H'(\lambda))$, structural gradient
  $g(\lambda; \theta) = -(\theta_0 + \lambda \theta_1) / (\lambda^2 \theta_0^2)$, and exact
  differentiation and $C^1(0, \infty)$ smoothness without moment assumptions on $\mu_H$.
* **Censored partial-observation estimator and heavy-tail $L^2$ robustness**:
  single-packet censored observation vector $(\mathbf{1}\{h < g\}, -h\,\mathbf{1}\{h < g\})$,
  exact Fubini unbiasedness under $\mu_H \otimes \mathrm{Exp}(\lambda)$, heavy-tail censoring
  $L^2$ bound holding even when $\mathbb{E}[H^2] = \infty$ alongside the service-time
  $\mathbb{E}[H^2]$ bound, Chebyshev truncation-event rate, uniform Lipschitz continuity, and
  $O(1/n)$ MSE bound.
* **End-to-end SGD convergence and intended-domain witness**:
  almost-sure convergence $\lambda^{\langle k \rangle} \to \lambda_*$ via `thm_SGD_convergence_2`,
  together with a concrete $M/M/1$ preemptive LCFS convergence witness on an infinite product
  probability space.

## Main declarations

* `Papers.arxiv_2610_13142.lcfsMeanAoI`, `Papers.arxiv_2610_13142.lcfsTrueParam`,
  `Papers.arxiv_2610_13142.lcfsGrad`, `Papers.arxiv_2610_13142.hasDerivAt_lcfsMeanAoI`,
  `Papers.arxiv_2610_13142.contDiffOn_lcfsMeanAoI`.
* `Papers.arxiv_2610_13142.lcfsObsVec`,
  `Papers.arxiv_2610_13142.integral_lcfsObsVec_eq_trueParam`,
  `Papers.arxiv_2610_13142.memLp_two_lcfsObsVec`,
  `Papers.arxiv_2610_13142.integral_norm_lcfsObsVec_sq_le_censoring`,
  `Papers.arxiv_2610_13142.integral_norm_lcfsObsVec_sq_le_service`.
* `Papers.arxiv_2610_13142.lcfsParamSpace`, `Papers.arxiv_2610_13142.lcfsRawEstimator`,
  `Papers.arxiv_2610_13142.lcfsTruncEstimator`, `Papers.arxiv_2610_13142.lcfs_g_lip`,
  `Papers.arxiv_2610_13142.meas_lcfsRawEstimator_zero_lt_eps_le`,
  `Papers.arxiv_2610_13142.lcfs_theta_MSE`, `Papers.arxiv_2610_13142.prop_LCFS_convergence`,
  `Papers.arxiv_2610_13142.exists_lcfs_convergence_witness`.

## Source correspondence

* `arXiv:2610.13142v1`, Section II-C (`\label{ssec:examples}`, Example 3, lines 559–595),
  Section IV-C (`\label{sec:application_C}`, lines 1404–1440), and Section V-E (lines 1959–1966).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped MeasureTheory ProbabilityTheory ENNReal

namespace Papers.arxiv_2610_13142

/-! ### Internal Euclidean, Truncation, Moment, and Conditional-Freezing Helpers -/

private lemma norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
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
  have h1 : 1 / (a * b ^ 2) ≤ 1 / δ ^ 3 :=
    div_le_div_of_nonneg_left zero_le_one (pow_pos hδ 3)
      (by have := pow_le_pow_left₀ hδ.le hb 2; nlinarith)
  have h2 : 1 / (a ^ 2 * b) ≤ 1 / δ ^ 3 :=
    div_le_div_of_nonneg_left zero_le_one (pow_pos hδ 3)
      (by have := pow_le_pow_left₀ hδ.le ha 2; nlinarith)
  rw [heq, abs_mul, abs_sub_comm, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right (add_le_add h1 h2) (abs_nonneg _)).trans_eq (by ring)

private lemma abs_projIcc_sub_le {a b x y : ℝ} (hy : y ∈ Set.Icc a b) :
    |ProbabilityTheory.projIcc a b x - y| ≤ |x - y| := by
  simpa only [ProbabilityTheory.projIcc_eq_self hy] using
    ProbabilityTheory.abs_projIcc_sub_projIcc_le a b x y

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (hsq : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra! hlt; nlinarith [hb.trans hlt.le]

private lemma ae_nonneg_of_Iio_zero {μ : Measure ℝ} (hsupp : μ (Set.Iio 0) = 0) :
    ∀ᵐ u ∂μ, 0 ≤ u := by
  rwa [ae_iff, show {u : ℝ | ¬ (0 : ℝ) ≤ u} = Set.Iio 0 by ext u; simp]

private lemma mul_exp_neg_le_inv_exp_one (x : ℝ) :
    x * Real.exp (-x) ≤ (Real.exp 1)⁻¹ := by
  calc x * Real.exp (-x)
      ≤ Real.exp (x - 1) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (x - 1)]) (Real.exp_nonneg _)
    _ = (Real.exp 1)⁻¹ := by rw [← Real.exp_add, show x - 1 + -x = -1 by ring, Real.exp_neg]

private lemma mul_exp_neg_mul_le {s u : ℝ} (hs : 0 < s) :
    u * Real.exp (-(s * u)) ≤ (Real.exp 1 * s)⁻¹ := by
  have hdiv : (s * (u * Real.exp (-(s * u)))) / s ≤ (Real.exp 1)⁻¹ / s := by
    simpa only [mul_assoc] using
      div_le_div_of_nonneg_right (mul_exp_neg_le_inv_exp_one (s * u)) hs.le
  simpa only [mul_div_cancel_left₀ _ hs.ne', div_eq_mul_inv, mul_inv, mul_comm] using hdiv

private lemma integral_sub_mean_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    ∫ ω, (Z ω - ∫ ω', Z ω' ∂P) ^ 2 ∂P ≤ ∫ ω, (Z ω) ^ 2 ∂P := by
  set m : ℝ := ∫ ω', Z ω' ∂P
  have hIntZ : Integrable Z P := hZ.integrable one_le_two
  have hIntLin : Integrable (fun ω ↦ 2 * m * Z ω - m ^ 2) P :=
    (hIntZ.const_mul (2 * m)).sub (integrable_const (m ^ 2))
  rw [show (fun ω ↦ (Z ω - m) ^ 2) = fun ω ↦ (Z ω) ^ 2 - (2 * m * Z ω - m ^ 2) by ext ω; ring,
    integral_sub hZ.integrable_sq hIntLin,
    integral_sub (hIntZ.const_mul (2 * m)) (integrable_const (m ^ 2)),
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
  have hXm : Measurable[m] X := hX.measurable
  have hXmΩ : Measurable X := hXm.mono hm le_rfl
  have hSetBound : ∀ s : Set Ω, MeasurableSet[m] s →
      ∫⁻ ω in s, ENNReal.ofReal (Φ (X ω) (Y ω)) ∂P ≤ ENNReal.ofReal B * P s := by
    intro s hs
    let indS : Ω → ℝ := s.indicator 1
    have hindSm : Measurable[m] indS :=
      (@stronglyMeasurable_const Ω ℝ m _ 1).measurable.indicator hs
    let W : Ω → ℝ × ℝ := fun ω ↦ (X ω, indS ω)
    have hWm : Measurable[m] W := hXm.prodMk hindSm
    have hWmΩ : Measurable W := hWm.mono hm le_rfl
    have hIndWY : IndepFun W Y P := (ProbabilityTheory.IndepFun_iff_Indep W Y P).mpr
      (ProbabilityTheory.indep_of_indep_of_le_left hIndep hWm.comap_le)
    have hMapProd : P.map (fun ω ↦ (W ω, Y ω)) = (P.map W).prod (P.map Y) :=
      (indepFun_iff_map_prod_eq_prod_map_map hWmΩ.aemeasurable hY.aemeasurable).mp hIndWY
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
        have hIntMap : Integrable (Φ z.1) (P.map Y) :=
          (integrable_map_measure hMeasSlice.aestronglyMeasurable hY.aemeasurable).mpr hbd.1
        rw [show (fun y ↦ ENNReal.ofReal (Φ' z.1 y)) = fun y ↦ ENNReal.ofReal (Φ z.1 y) by
          ext y; simp [Φ', hz],
          ← ofReal_integral_eq_lintegral_ofReal hIntMap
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
  have hMeasComp : Measurable (fun ω ↦ Φ (X ω) (Y ω)) := by
    rw [show (fun ω ↦ Φ (X ω) (Y ω)) = fun ω ↦ Φ' (X ω) (Y ω) from funext fun ω ↦ (hΦ'_eq ω).symm]
    exact hΦ'_meas.comp (hXmΩ.prodMk hY)
  have hInt : Integrable (fun ω ↦ Φ (X ω) (Y ω)) P := by
    refine ⟨hMeasComp.aestronglyMeasurable, ?_⟩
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
    setIntegral_const, smul_eq_mul, mul_comm,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω ↦ hΦ_nn (X ω) (hXK ω) (Y ω))
      hInt.integrableOn.aestronglyMeasurable]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P s))
    (hSetBound s hs)).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, measureReal_def])

/-! ### Stationary Mean AoI, Parameter Vector, and Exact Gradient Calculus -/

/-- Stationary mean Age of Information $\mathbb{E}_\lambda[A] = 1 / (\lambda f_H^*(\lambda))$ of
the preemptive LCFS $M/GI/1$ queue with service-time distribution $\mu_H$ and Poisson arrival rate
$\lambda$. -/
noncomputable def lcfsMeanAoI (μH : Measure ℝ) (lam : ℝ) : ℝ :=
  1 / (lam * ProbabilityTheory.serviceLaplace μH lam)

/-- Unapplied characterization of `lcfsMeanAoI`. -/
theorem lcfsMeanAoI_def (μH : Measure ℝ) :
    lcfsMeanAoI μH = fun lam ↦ 1 / (lam * ProbabilityTheory.serviceLaplace μH lam) := by rfl

/-- Pointwise evaluation of `lcfsMeanAoI`. -/
@[simp]
theorem lcfsMeanAoI_apply (μH : Measure ℝ) (lam : ℝ) :
    lcfsMeanAoI μH lam = 1 / (lam * ProbabilityTheory.serviceLaplace μH lam) := by rfl

/-- True unknown parameter vector $\theta_\lambda = (f_H^*(\lambda), f_H'(\lambda)) \in
\mathbb{R}^2$ for the preemptive LCFS $M/GI/1$ system. -/
noncomputable def lcfsTrueParam (μH : Measure ℝ) (lam : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦
    if i = 0 then ProbabilityTheory.serviceLaplace μH lam
    else -∫ u, u * Real.exp (-(lam * u)) ∂μH)

/-- Unapplied characterization of `lcfsTrueParam`. -/
theorem lcfsTrueParam_def (μH : Measure ℝ) :
    lcfsTrueParam μH = fun lam ↦ WithLp.toLp 2 (fun i : Fin 2 ↦
      if i = 0 then ProbabilityTheory.serviceLaplace μH lam
      else -∫ u, u * Real.exp (-(lam * u)) ∂μH) := by rfl

/-- First coordinate of `lcfsTrueParam`, equal to the service-time LST $f_H^*(\lambda)$. -/
@[simp]
theorem lcfsTrueParam_zero (μH : Measure ℝ) (lam : ℝ) :
    lcfsTrueParam μH lam 0 = ProbabilityTheory.serviceLaplace μH lam := by rfl

/-- Second coordinate of `lcfsTrueParam`, equal to
$f_H'(\lambda) = -\int u e^{-\lambda u}\,d\mu_H$. -/
@[simp]
theorem lcfsTrueParam_one (μH : Measure ℝ) (lam : ℝ) :
    lcfsTrueParam μH lam 1 = -∫ u, u * Real.exp (-(lam * u)) ∂μH := by rfl

/-- Structural AoI gradient $g(\lambda; \theta) = -(\theta_0 + \lambda \theta_1) /
(\lambda^2 \theta_0^2)$ for the preemptive LCFS $M/GI/1$ system. -/
noncomputable def lcfsGrad (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(θ 0 + lam * θ 1) / (lam ^ 2 * (θ 0) ^ 2)

/-- Unapplied characterization of `lcfsGrad`. -/
theorem lcfsGrad_def :
    lcfsGrad = fun lam (θ : EuclideanSpace ℝ (Fin 2)) ↦
      -(θ 0 + lam * θ 1) / (lam ^ 2 * (θ 0) ^ 2) := by rfl

/-- Pointwise evaluation of `lcfsGrad`. -/
@[simp]
theorem lcfsGrad_apply (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    lcfsGrad lam θ = -(θ 0 + lam * θ 1) / (lam ^ 2 * (θ 0) ^ 2) := by rfl

private lemma integrable_mul_exp_neg_mul_of_pos {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun u ↦ u * Real.exp (-(lam * u))) μH := by
  refine (integrable_const (Real.exp 1 * lam)⁻¹).mono' (by fun_prop) ?_
  filter_upwards [ae_nonneg_of_Iio_zero hsupp] with u hu
  rw [Real.norm_of_nonneg (mul_nonneg hu (Real.exp_nonneg _))]
  exact mul_exp_neg_mul_le hlam

/-- Exact structural derivative of the preemptive LCFS stationary mean AoI for $\lambda > 0$,
requiring zero moment assumptions on the service-time law $\mu_H$. -/
theorem hasDerivAt_lcfsMeanAoI {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (lcfsMeanAoI μH) (lcfsGrad lam (lcfsTrueParam μH lam)) lam := by
  have hf_pos : 0 < ProbabilityTheory.serviceLaplace μH lam :=
    ProbabilityTheory.serviceLaplace_pos hsupp hlam.le
  have hinv := ((hasDerivAt_id lam).mul
    (ProbabilityTheory.hasDerivAt_serviceLaplace hsupp hlam)).inv (mul_pos hlam hf_pos).ne'
  rw [lcfsMeanAoI_def]
  refine (hinv.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ one_div _)).congr_deriv ?_
  simp only [lcfsGrad_apply, lcfsTrueParam_zero, lcfsTrueParam_one,
    ProbabilityTheory.serviceLaplaceDeriv1_apply, Pi.mul_apply, id_eq, mul_comm lam]
  ring

/-- Continuous differentiability ($C^1$) of `lcfsMeanAoI μH` on $(0, \infty)$ without moment
assumptions on $\mu_H$. -/
theorem contDiffOn_lcfsMeanAoI {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) :
    ContDiffOn ℝ 1 (lcfsMeanAoI μH) (Set.Ioi 0) := by
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from (zero_add 1).symm,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun lam hlam ↦
      (hasDerivAt_lcfsMeanAoI hsupp hlam).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, contDiffOn_zero.mpr ?_⟩
  have hEq : Set.EqOn (deriv (lcfsMeanAoI μH))
      (fun lam ↦ -(ProbabilityTheory.serviceLaplace μH lam +
          lam * ProbabilityTheory.serviceLaplaceDeriv1 μH lam) /
        (lam ^ 2 * (ProbabilityTheory.serviceLaplace μH lam) ^ 2)) (Set.Ioi 0) := fun lam hlam ↦ by
    simpa only [lcfsGrad_apply, lcfsTrueParam_zero, lcfsTrueParam_one,
      ProbabilityTheory.serviceLaplaceDeriv1_apply, mul_comm lam] using
      (hasDerivAt_lcfsMeanAoI hsupp hlam).deriv
  refine ContinuousOn.congr ?_ hEq
  have hcont_f : ContinuousOn (ProbabilityTheory.serviceLaplace μH) (Set.Ioi 0) := fun lam hlam ↦
    (ProbabilityTheory.hasDerivAt_serviceLaplace hsupp hlam).continuousAt.continuousWithinAt
  have hcont_df : ContinuousOn (ProbabilityTheory.serviceLaplaceDeriv1 μH) (Set.Ioi 0) :=
    fun lam hlam ↦
      (ProbabilityTheory.hasDerivAt_serviceLaplaceDeriv1 hsupp hlam).continuousAt.continuousWithinAt
  exact ContinuousOn.div (hcont_f.add (continuousOn_id.mul hcont_df)).neg
    ((continuousOn_id.pow 2).mul (hcont_f.pow 2)) fun lam (hlam : 0 < lam) ↦
    mul_ne_zero (pow_ne_zero 2 hlam.ne')
      (pow_ne_zero 2 (ProbabilityTheory.serviceLaplace_pos hsupp hlam.le).ne')

/-! ### Censored Observation Vector, Heavy-Tail $L^2$ Robustness, and Unbiasedness -/

/-- Single-packet censored observation vector $(\mathbf{1}\{h < g\}, -h\,\mathbf{1}\{h < g\}) \in
\mathbb{R}^2$ in the preemptive LCFS system. -/
noncomputable def lcfsObsVec (h g : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦
    if i = 0 then (if h < g then 1 else 0) else (if h < g then -h else 0))

/-- Unapplied characterization of `lcfsObsVec`. -/
theorem lcfsObsVec_def :
    lcfsObsVec = fun h g ↦ WithLp.toLp 2 (fun i : Fin 2 ↦
      if i = 0 then (if h < g then 1 else 0) else (if h < g then -h else 0)) := by rfl

/-- First coordinate of `lcfsObsVec`, equal to the non-preemption indicator
$\mathbf{1}\{h < g\}$. -/
@[simp]
theorem lcfsObsVec_zero (h g : ℝ) : lcfsObsVec h g 0 = if h < g then 1 else 0 := by rfl

/-- Second coordinate of `lcfsObsVec`, equal to $-h\,\mathbf{1}\{h < g\}$. -/
@[simp]
theorem lcfsObsVec_one (h g : ℝ) : lcfsObsVec h g 1 = if h < g then -h else 0 := by rfl

/-- When $h \ge g$ (the packet is preempted before completion so $h$ is unobserved), `lcfsObsVec`
evaluates to $0$ without requiring the value of $h$. -/
theorem lcfsObsVec_of_ge {h g : ℝ} (hge : g ≤ h) : lcfsObsVec h g = 0 := by
  ext i; fin_cases i <;> simp [not_lt_of_ge hge]

private lemma measurable_lcfsObsVec : Measurable (fun p : ℝ × ℝ ↦ lcfsObsVec p.1 p.2) := by
  have hlt : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
    (isOpen_lt continuous_fst continuous_snd).measurableSet
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  fin_cases i
  · change Measurable (fun p : ℝ × ℝ ↦ if p.1 < p.2 then (1 : ℝ) else 0)
    exact Measurable.ite hlt measurable_const measurable_const
  · change Measurable (fun p : ℝ × ℝ ↦ if p.1 < p.2 then -p.1 else (0 : ℝ))
    exact Measurable.ite hlt measurable_fst.neg measurable_const

/-- Pointwise censoring bound: for $h \ge 0$, the second coordinate of `lcfsObsVec h g` is bounded
in absolute value by $\max(g, 0)$, so $\|`lcfsObsVec`\,h\,g\|^2 \le 1 + g^2$. -/
theorem norm_lcfsObsVec_sq_le_censoring {h : ℝ} (hh : 0 ≤ h) (g : ℝ) :
    ‖lcfsObsVec h g‖ ^ 2 ≤ 1 + g ^ 2 := by
  rw [norm_sq_fin2, lcfsObsVec_zero, lcfsObsVec_one]; split_ifs <;> nlinarith [sq_nonneg g]

/-- Pointwise service-time domination bound: $\|`lcfsObsVec`\,h\,g\|^2 \le 1 + h^2$ for all
$h, g \in \mathbb{R}$. -/
theorem norm_lcfsObsVec_sq_le_service (h g : ℝ) :
    ‖lcfsObsVec h g‖ ^ 2 ≤ 1 + h ^ 2 := by
  rw [norm_sq_fin2, lcfsObsVec_zero, lcfsObsVec_one]; split_ifs <;> nlinarith [sq_nonneg h]

/-- Heavy-tail censoring $L^2$ theorem: for any probability measure $\mu_H$ supported on
$[0, \infty)$ and $\lambda > 0$, `lcfsObsVec` belongs to $L^2(\mu_H \otimes \mathrm{Exp}(\lambda))$
even when $\mathbb{E}[H^2] = \infty$, because censored service times are majorized by the
exponential inter-arrival gap. -/
theorem memLp_two_lcfsObsVec {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 < lam) :
    MemLp (fun p : ℝ × ℝ ↦ lcfsObsVec p.1 p.2) 2
      (μH.prod (ProbabilityTheory.expMeasure lam)) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure lam) :=
    isProbabilityMeasure_expMeasure hlam
  have hIntG2 : Integrable (fun p : ℝ × ℝ ↦ 1 + p.2 ^ 2)
      (μH.prod (ProbabilityTheory.expMeasure lam)) :=
    (integrable_const (1 : ℝ)).add
      ((TauCeti.Probability.integrable_pow_expMeasure hlam 2).comp_snd μH)
  refine (memLp_two_iff_integrable_sq_norm measurable_lcfsObsVec.aestronglyMeasurable).mpr
    (hIntG2.mono' (measurable_lcfsObsVec.norm.pow_const 2).aestronglyMeasurable ?_)
  filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
    (ae_nonneg_of_Iio_zero hsupp)] with p hp
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_lcfsObsVec_sq_le_censoring hp p.2

/-- Explicit censoring second-moment bound $\mathbb{E}[\|`lcfsObsVec`\|^2] \le 1 + 2 / \lambda^2$
valid without any moment assumptions on $\mu_H$. -/
theorem integral_norm_lcfsObsVec_sq_le_censoring {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 < lam) :
    ∫ p, ‖lcfsObsVec p.1 p.2‖ ^ 2 ∂(μH.prod (ProbabilityTheory.expMeasure lam)) ≤
      1 + 2 / lam ^ 2 := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure lam) :=
    isProbabilityMeasure_expMeasure hlam
  have hIntSq := (memLp_two_iff_integrable_sq_norm measurable_lcfsObsVec.aestronglyMeasurable).mp
    (memLp_two_lcfsObsVec hsupp hlam)
  have hG2 := (TauCeti.Probability.integrable_pow_expMeasure hlam 2).comp_snd μH
  have hae : (fun p : ℝ × ℝ ↦ ‖lcfsObsVec p.1 p.2‖ ^ 2) ≤ᵐ[μH.prod (expMeasure lam)]
      fun p : ℝ × ℝ ↦ 1 + p.2 ^ 2 := by
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_nonneg_of_Iio_zero hsupp)] with p hp
    exact norm_lcfsObsVec_sq_le_censoring hp p.2
  calc ∫ p, ‖lcfsObsVec p.1 p.2‖ ^ 2 ∂(μH.prod (ProbabilityTheory.expMeasure lam))
      ≤ ∫ p, (1 + p.2 ^ 2) ∂(μH.prod (ProbabilityTheory.expMeasure lam)) :=
        integral_mono_ae hIntSq ((integrable_const 1).add hG2) hae
    _ = 1 + 2 / lam ^ 2 := by
        rw [integral_add (integrable_const 1) hG2, integral_const, probReal_univ, smul_eq_mul,
          mul_one, integral_prod _ hG2]; simp [TauCeti.Probability.integral_sq_expMeasure hlam]

/-- Service-time second-moment bound $\mathbb{E}[\|`lcfsObsVec`\|^2] \le 1 + \mathbb{E}[H^2]$
when $H \in L^2(\mu_H)$. -/
theorem integral_norm_lcfsObsVec_sq_le_service {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 < lam) (hH2 : MemLp id 2 μH) :
    ∫ p, ‖lcfsObsVec p.1 p.2‖ ^ 2 ∂(μH.prod (ProbabilityTheory.expMeasure lam)) ≤
      1 + ∫ h, h ^ 2 ∂μH := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure lam) :=
    isProbabilityMeasure_expMeasure hlam
  have hSq : Integrable (fun h : ℝ ↦ h ^ 2) μH := hH2.integrable_sq
  have hIntSq := (memLp_two_iff_integrable_sq_norm measurable_lcfsObsVec.aestronglyMeasurable).mp
    (memLp_two_lcfsObsVec hsupp hlam)
  calc ∫ p, ‖lcfsObsVec p.1 p.2‖ ^ 2 ∂(μH.prod (ProbabilityTheory.expMeasure lam))
      ≤ ∫ p, (1 + p.1 ^ 2) ∂(μH.prod (ProbabilityTheory.expMeasure lam)) :=
        integral_mono_ae hIntSq ((integrable_const 1).add (hSq.comp_fst _))
          (Filter.Eventually.of_forall fun p ↦ norm_lcfsObsVec_sq_le_service p.1 p.2)
    _ = 1 + ∫ h, h ^ 2 ∂μH := by
        rw [integral_add (integrable_const 1) (hSq.comp_fst _), integral_const, probReal_univ,
          smul_eq_mul, mul_one, integral_prod _ (hSq.comp_fst _)]; simp

/-- Exact unbiasedness of the censored observation vector `lcfsObsVec` under the independent
product law $\mu_H \otimes \mathrm{Exp}(\lambda)$: the coordinate expectations equal
$f_H^*(\lambda)$ and $f_H'(\lambda) = -\int u e^{-\lambda u}\,d\mu_H(u)$, and the vector Bochner
expectation equals `lcfsTrueParam μH lam`. -/
theorem integral_lcfsObsVec_eq_trueParam {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 < lam) :
    ∫ p, (lcfsObsVec p.1 p.2) 0 ∂(μH.prod (ProbabilityTheory.expMeasure lam)) =
        ProbabilityTheory.serviceLaplace μH lam ∧
      ∫ p, (lcfsObsVec p.1 p.2) 1 ∂(μH.prod (ProbabilityTheory.expMeasure lam)) =
        -∫ u, u * Real.exp (-(lam * u)) ∂μH ∧
      ∫ p, lcfsObsVec p.1 p.2 ∂(μH.prod (ProbabilityTheory.expMeasure lam)) =
        lcfsTrueParam μH lam := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure lam) :=
    isProbabilityMeasure_expMeasure hlam
  have hIntVec := (memLp_two_lcfsObsVec hsupp hlam).integrable one_le_two
  let pr0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let pr1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hInt0 : Integrable (fun p : ℝ × ℝ ↦ (lcfsObsVec p.1 p.2) 0)
      (μH.prod (ProbabilityTheory.expMeasure lam)) := pr0.integrable_comp hIntVec
  have hInt1 : Integrable (fun p : ℝ × ℝ ↦ (lcfsObsVec p.1 p.2) 1)
      (μH.prod (ProbabilityTheory.expMeasure lam)) := pr1.integrable_comp hIntVec
  have hTail : ∀ h : ℝ,
      ∫ g, (if h < g then (1 : ℝ) else 0) ∂(ProbabilityTheory.expMeasure lam) =
        if 0 ≤ h then Real.exp (-(lam * h)) else 1 := fun h ↦ by
    rw [show (fun g : ℝ ↦ if h < g then (1 : ℝ) else 0) = (Set.Ioi h).indicator 1 by
      ext g; simp [Set.indicator_apply, Set.mem_Ioi], integral_indicator_one measurableSet_Ioi,
      TauCeti.Probability.measureReal_Ioi_expMeasure hlam h]
  have h0 : ∫ p, (lcfsObsVec p.1 p.2) 0 ∂(μH.prod (ProbabilityTheory.expMeasure lam)) =
      ProbabilityTheory.serviceLaplace μH lam := by
    rw [integral_prod _ hInt0, ProbabilityTheory.serviceLaplace_apply]
    refine integral_congr_ae ?_
    filter_upwards [ae_nonneg_of_Iio_zero hsupp] with h hh
    simp only [lcfsObsVec_zero, hTail h, ite_eq_left_iff.mpr fun hc ↦ (hc hh).elim]
  have h1 : ∫ p, (lcfsObsVec p.1 p.2) 1 ∂(μH.prod (ProbabilityTheory.expMeasure lam)) =
      -∫ u, u * Real.exp (-(lam * u)) ∂μH := by
    rw [integral_prod _ hInt1, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_nonneg_of_Iio_zero hsupp] with h hh
    rw [show (fun g : ℝ ↦ (lcfsObsVec h g) 1) = fun g : ℝ ↦ (-h) * (if h < g then (1 : ℝ) else 0)
      by ext g; simp only [lcfsObsVec_one]; split_ifs <;> ring,
      integral_const_mul, hTail h, ite_eq_left_iff.mpr fun hc ↦ (hc hh).elim, neg_mul]
  refine ⟨h0, h1, ?_⟩
  ext i; fin_cases i
  · exact (pr0.integral_comp_comm hIntVec).symm.trans h0
  · exact (pr1.integral_comp_comm hIntVec).symm.trans h1

/-! ### Compact Parameter Space, Truncated Estimator, Lipschitz Continuity, and MSE -/

/-- Compact parameter space $\Theta_\varepsilon = [\varepsilon, 1] \times
[-(e\,\lambda_{\min})^{-1}, 0] \subseteq \mathbb{R}^2$ for the preemptive LCFS gradient
estimator. -/
noncomputable def lcfsParamSpace (lamMin ε : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | θ 0 ∈ Set.Icc ε 1 ∧ θ 1 ∈ Set.Icc (-(Real.exp 1 * lamMin)⁻¹) 0}

/-- Unapplied characterization of `lcfsParamSpace`. -/
theorem lcfsParamSpace_def (lamMin ε : ℝ) :
    lcfsParamSpace lamMin ε =
      {θ | θ 0 ∈ Set.Icc ε 1 ∧ θ 1 ∈ Set.Icc (-(Real.exp 1 * lamMin)⁻¹) 0} := by rfl

/-- Membership characterization for `lcfsParamSpace`. -/
@[simp]
theorem mem_lcfsParamSpace_iff {lamMin ε : ℝ} {θ : EuclideanSpace ℝ (Fin 2)} :
    θ ∈ lcfsParamSpace lamMin ε ↔
      θ 0 ∈ Set.Icc ε 1 ∧ θ 1 ∈ Set.Icc (-(Real.exp 1 * lamMin)⁻¹) 0 := by rfl

/-- Compactness of `lcfsParamSpace lamMin ε` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_lcfsParamSpace (lamMin ε : ℝ) :
    IsCompact (lcfsParamSpace lamMin ε) := by
  let M : ℝ := max |ε| 1 + |(Real.exp 1 * lamMin)⁻¹|
  have hclosed : IsClosed (lcfsParamSpace lamMin ε) :=
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))
  refine Metric.isCompact_of_isClosed_isBounded hclosed
    (isBounded_iff_forall_norm_le.mpr ⟨M, fun θ hθ ↦ ?_⟩)
  obtain ⟨h0, h1⟩ := mem_lcfsParamSpace_iff.mp hθ
  have habs0 : |θ 0| ≤ max |ε| 1 := by
    rcases le_or_gt 0 (θ 0) with hnn | hneg
    · rw [abs_of_nonneg hnn]; exact h0.2.trans (le_max_right _ _)
    · rw [abs_of_neg hneg]; exact (neg_le_neg h0.1).trans ((neg_le_abs ε).trans (le_max_left _ _))
  have habs1 : |θ 1| ≤ |(Real.exp 1 * lamMin)⁻¹| := by
    rw [abs_of_nonpos h1.2]; exact (neg_le_neg h1.1).trans (by rw [neg_neg]; exact le_abs_self _)
  refine le_of_sq_le_sq_nonneg (by positivity) ?_
  rw [norm_sq_fin2, ← sq_abs (θ 0), ← sq_abs (θ 1)]; dsimp only [M]
  nlinarith [abs_nonneg (θ 0), abs_nonneg (θ 1), habs0, habs1]

/-- Whenever $\varepsilon \le f_H^*(\lambda_{\max})$ and $0 < \lambda_{\min}$, the true LCFS
parameter `lcfsTrueParam μH lam` belongs to `lcfsParamSpace lamMin ε` for all
$\lambda \in \mathcal{L} = [\lambda_{\min}, \lambda_{\max}]$. -/
theorem lcfsTrueParam_mem_lcfsParamSpace {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) {lamMin lamMax ε lam : ℝ} (hlamMin : 0 < lamMin)
    (hlam : lam ∈ allowableInterval lamMin lamMax)
    (hε : ε ≤ ProbabilityTheory.serviceLaplace μH lamMax) :
    lcfsTrueParam μH lam ∈ lcfsParamSpace lamMin ε := by
  obtain ⟨hl, hu⟩ := mem_allowableInterval_iff.mp hlam
  have hpos : 0 < lam := hlamMin.trans_le hl
  rw [mem_lcfsParamSpace_iff, lcfsTrueParam_zero, lcfsTrueParam_one]
  refine ⟨⟨hε.trans (ProbabilityTheory.antitoneOn_serviceLaplace hsupp hpos.le (hpos.le.trans hu)
        hu), ProbabilityTheory.serviceLaplace_le_one hsupp hpos.le⟩, ?_, ?_⟩
  · have hub : ∫ u, u * Real.exp (-(lam * u)) ∂μH ≤ (Real.exp 1 * lamMin)⁻¹ := by
      calc ∫ u, u * Real.exp (-(lam * u)) ∂μH
          ≤ ∫ _u, (Real.exp 1 * lam)⁻¹ ∂μH := by
            refine integral_mono_ae (integrable_mul_exp_neg_mul_of_pos hsupp hpos)
              (integrable_const _) ?_
            filter_upwards [ae_nonneg_of_Iio_zero hsupp] with _ _
            exact mul_exp_neg_mul_le hpos
        _ = (Real.exp 1 * lam)⁻¹ := by simp
        _ ≤ (Real.exp 1 * lamMin)⁻¹ := inv_anti₀ (mul_pos (Real.exp_pos 1) hlamMin)
            (mul_le_mul_of_nonneg_left hl (Real.exp_nonneg 1))
    linarith
  · have hnn : 0 ≤ ∫ u, u * Real.exp (-(lam * u)) ∂μH := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_nonneg_of_Iio_zero hsupp] with u hu
      exact mul_nonneg hu (Real.exp_nonneg _)
    linarith

/-- Raw empirical partial-observation estimator
$\frac{1}{n}\sum_{i=1}^n (\mathbf{1}\{H_i < G_i\}, -H_i\,\mathbf{1}\{H_i < G_i\})$ for the
preemptive LCFS system. -/
noncomputable def lcfsRawEstimator {n : ℕ} (H G : Fin n → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  TauCeti.finiteMean ℝ (fun i : Fin n ↦ lcfsObsVec (H i) (G i))

/-- Unapplied characterization of `lcfsRawEstimator`. -/
theorem lcfsRawEstimator_def {n : ℕ} :
    lcfsRawEstimator (n := n) =
      fun H G ↦ TauCeti.finiteMean ℝ (fun i : Fin n ↦ lcfsObsVec (H i) (G i)) := by rfl

/-- Pointwise evaluation of `lcfsRawEstimator`. -/
@[simp]
theorem lcfsRawEstimator_apply {n : ℕ} (H G : Fin n → ℝ) :
    lcfsRawEstimator H G = TauCeti.finiteMean ℝ (fun i : Fin n ↦ lcfsObsVec (H i) (G i)) := by rfl

/-- Truncated empirical partial-observation estimator projecting `lcfsRawEstimator` onto
`lcfsParamSpace lamMin ε`. -/
noncomputable def lcfsTruncEstimator (lamMin ε : ℝ) {n : ℕ} (H G : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun j : Fin 2 ↦
    if j = 0 then ProbabilityTheory.projIcc ε 1 (lcfsRawEstimator H G 0)
    else ProbabilityTheory.projIcc (-(Real.exp 1 * lamMin)⁻¹) 0 (lcfsRawEstimator H G 1))

/-- Unapplied characterization of `lcfsTruncEstimator`. -/
theorem lcfsTruncEstimator_def (lamMin ε : ℝ) {n : ℕ} :
    lcfsTruncEstimator lamMin ε (n := n) = fun H G ↦ WithLp.toLp 2 (fun j : Fin 2 ↦
      if j = 0 then ProbabilityTheory.projIcc ε 1 (lcfsRawEstimator H G 0)
      else ProbabilityTheory.projIcc (-(Real.exp 1 * lamMin)⁻¹) 0
        (lcfsRawEstimator H G 1)) := by rfl

/-- First coordinate of `lcfsTruncEstimator`. -/
@[simp]
theorem lcfsTruncEstimator_zero (lamMin ε : ℝ) {n : ℕ} (H G : Fin n → ℝ) :
    lcfsTruncEstimator lamMin ε H G 0 =
      ProbabilityTheory.projIcc ε 1 (lcfsRawEstimator H G 0) := by rfl

/-- Second coordinate of `lcfsTruncEstimator`. -/
@[simp]
theorem lcfsTruncEstimator_one (lamMin ε : ℝ) {n : ℕ} (H G : Fin n → ℝ) :
    lcfsTruncEstimator lamMin ε H G 1 =
      ProbabilityTheory.projIcc (-(Real.exp 1 * lamMin)⁻¹) 0 (lcfsRawEstimator H G 1) := by rfl

/-- Whenever $0 < \lambda_{\min}$ and $\varepsilon \le 1$, `lcfsTruncEstimator` always takes
values in `lcfsParamSpace lamMin ε`. -/
theorem lcfsTruncEstimator_mem_lcfsParamSpace {lamMin ε : ℝ} (hlamMin : 0 < lamMin)
    (hε : ε ≤ 1) {n : ℕ} (H G : Fin n → ℝ) :
    lcfsTruncEstimator lamMin ε H G ∈ lcfsParamSpace lamMin ε := by
  rw [mem_lcfsParamSpace_iff, lcfsTruncEstimator_zero, lcfsTruncEstimator_one]
  exact ⟨ProbabilityTheory.projIcc_mem_Icc hε _,
    ProbabilityTheory.projIcc_mem_Icc (neg_nonpos.mpr (by positivity)) _⟩

/-- Joint continuity of `Function.uncurry lcfsGrad` on
`allowableInterval lamMin lamMax ×ˢ lcfsParamSpace lamMin ε` for $0 < \lambda_{\min}$ and
$0 < \varepsilon$. -/
theorem continuousOn_uncurry_lcfsGrad {lamMin lamMax ε : ℝ} (hlamMin : 0 < lamMin)
    (hε : 0 < ε) :
    ContinuousOn (Function.uncurry lcfsGrad)
      (allowableInterval lamMin lamMax ×ˢ lcfsParamSpace lamMin ε) := by
  have hlam : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.1)
      (allowableInterval lamMin lamMax ×ˢ lcfsParamSpace lamMin ε) := continuous_fst.continuousOn
  have hθ0 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0)
      (allowableInterval lamMin lamMax ×ˢ lcfsParamSpace lamMin ε) :=
    ((PiLp.continuous_apply 2 _ 0).comp continuous_snd).continuousOn
  have hθ1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 1)
      (allowableInterval lamMin lamMax ×ˢ lcfsParamSpace lamMin ε) :=
    ((PiLp.continuous_apply 2 _ 1).comp continuous_snd).continuousOn
  refine ContinuousOn.congr (ContinuousOn.div (hθ0.add (hlam.mul hθ1)).neg
    ((hlam.pow 2).mul (hθ0.pow 2)) fun p hp ↦ ?_) fun ⟨_, _⟩ _ ↦ rfl
  exact mul_ne_zero (pow_ne_zero 2 (hlamMin.trans_le (mem_allowableInterval_iff.mp hp.1).1).ne')
    (pow_ne_zero 2 (hε.trans_le (mem_lcfsParamSpace_iff.mp hp.2).1.1).ne')

/-- Uniform Lipschitz continuity of $\theta \mapsto `lcfsGrad`\,\lambda\,\theta$ on
`lcfsParamSpace lamMin ε` across $\lambda \in [\lambda_{\min}, \lambda_{\max}]$ when
$0 < \lambda_{\min}$ and $0 < \varepsilon$. -/
theorem lcfs_g_lip {lamMin lamMax ε : ℝ} (hlamMin : 0 < lamMin) (hε : 0 < ε) :
    ∃ C₁ > 0, ∀ lam ∈ allowableInterval lamMin lamMax,
      ∀ θ₁ ∈ lcfsParamSpace lamMin ε, ∀ θ₂ ∈ lcfsParamSpace lamMin ε,
        |lcfsGrad lam θ₁ - lcfsGrad lam θ₂| ≤ C₁ * ‖θ₁ - θ₂‖ := by
  let M : ℝ := (Real.exp 1 * lamMin)⁻¹
  let C₁ : ℝ := 1 / (lamMin ^ 2 * ε ^ 2) + (ε ^ (-2 : ℤ) + M * (2 / ε ^ 3)) / lamMin
  refine ⟨C₁, by positivity, fun lam hlam θ₁ hθ₁ θ₂ hθ₂ ↦ ?_⟩
  obtain ⟨hl, _⟩ := mem_allowableInterval_iff.mp hlam
  obtain ⟨h10, h11⟩ := mem_lcfsParamSpace_iff.mp hθ₁
  obtain ⟨h20, _⟩ := mem_lcfsParamSpace_iff.mp hθ₂
  have hlam_pos : 0 < lam := hlamMin.trans_le hl
  have hθ₁0_pos : 0 < θ₁ 0 := hε.trans_le h10.1
  have hθ₂0_pos : 0 < θ₂ 0 := hε.trans_le h20.1
  have hsplit : lcfsGrad lam θ₁ - lcfsGrad lam θ₂ =
      ((θ₂ 0)⁻¹ - (θ₁ 0)⁻¹) / lam ^ 2 +
        (θ₂ 1 * ((θ₂ 0) ^ 2)⁻¹ - θ₁ 1 * ((θ₁ 0) ^ 2)⁻¹) / lam := by
    rw [lcfsGrad_apply, lcfsGrad_apply]; field_simp [hlam_pos.ne', hθ₁0_pos.ne', hθ₂0_pos.ne']; ring
  have hd0 : |θ₁ 0 - θ₂ 0| ≤ 1 * ‖θ₁ - θ₂‖ := by
    simpa only [one_mul, PiLp.sub_apply] using abs_coord_le_norm (θ₁ - θ₂) 0
  have hd1 : |θ₁ 1 - θ₂ 1| ≤ 1 * ‖θ₁ - θ₂‖ := by
    simpa only [one_mul, PiLp.sub_apply] using abs_coord_le_norm (θ₁ - θ₂) 1
  have hinv1 := abs_inv_sub_inv_le hε h20.1 h10.1
  rw [abs_sub_comm (θ₂ 0) (θ₁ 0)] at hinv1
  have hterm1 : |((θ₂ 0)⁻¹ - (θ₁ 0)⁻¹) / lam ^ 2| ≤
      (1 / (lamMin ^ 2 * ε ^ 2)) * ‖θ₁ - θ₂‖ := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hlam_pos)]
    calc |(θ₂ 0)⁻¹ - (θ₁ 0)⁻¹| / lam ^ 2
        ≤ (ε ^ (-2 : ℤ) * |θ₁ 0 - θ₂ 0|) / lamMin ^ 2 :=
          div_le_div₀ (by positivity) hinv1 (sq_pos_of_pos hlamMin)
            (pow_le_pow_left₀ hlamMin.le hl 2)
      _ ≤ (ε ^ (-2 : ℤ) * ‖θ₁ - θ₂‖) / lamMin ^ 2 := by gcongr; simpa only [one_mul] using hd0
      _ = (1 / (lamMin ^ 2 * ε ^ 2)) * ‖θ₁ - θ₂‖ := by rw [zpow_neg, zpow_two]; ring
  have habs_θ₁1 : |θ₁ 1| ≤ M := by rw [abs_of_nonpos h11.2]; linarith [h11.1]
  have habs_inv2 : |((θ₂ 0) ^ 2)⁻¹| ≤ ε ^ (-2 : ℤ) := by
    rw [abs_of_pos (by positivity), zpow_neg, zpow_two]
    exact inv_anti₀ (by positivity) (by nlinarith [h20.1, hε])
  have hinv_sq := abs_inv_sq_sub_inv_sq_le hε h20.1 h10.1
  rw [abs_sub_comm (θ₂ 0) (θ₁ 0)] at hinv_sq
  have hprod := abs_mul_sub_mul_le (a₁ := θ₁ 1) (a₂ := θ₂ 1)
    (b₁ := ((θ₁ 0) ^ 2)⁻¹) (b₂ := ((θ₂ 0) ^ 2)⁻¹)
    habs_θ₁1 habs_inv2 (by positivity) hd1
    (by rw [abs_sub_comm]; exact hinv_sq.trans (mul_le_mul_of_nonneg_left
      (by simpa only [one_mul] using hd0) (by positivity)))
  rw [abs_sub_comm] at hprod
  have hterm2 : |(θ₂ 1 * ((θ₂ 0) ^ 2)⁻¹ - θ₁ 1 * ((θ₁ 0) ^ 2)⁻¹) / lam| ≤
      ((ε ^ (-2 : ℤ) + M * (2 / ε ^ 3)) / lamMin) * ‖θ₁ - θ₂‖ := by
    rw [abs_div, abs_of_pos hlam_pos]
    calc |θ₂ 1 * ((θ₂ 0) ^ 2)⁻¹ - θ₁ 1 * ((θ₁ 0) ^ 2)⁻¹| / lam
        ≤ ((M * (2 / ε ^ 3) + ε ^ (-2 : ℤ) * 1) * ‖θ₁ - θ₂‖) / lamMin :=
          div_le_div₀ (by positivity) hprod hlamMin hl
      _ = ((ε ^ (-2 : ℤ) + M * (2 / ε ^ 3)) / lamMin) * ‖θ₁ - θ₂‖ := by ring
  rw [hsplit]
  calc |((θ₂ 0)⁻¹ - (θ₁ 0)⁻¹) / lam ^ 2 +
          (θ₂ 1 * ((θ₂ 0) ^ 2)⁻¹ - θ₁ 1 * ((θ₁ 0) ^ 2)⁻¹) / lam|
      ≤ |((θ₂ 0)⁻¹ - (θ₁ 0)⁻¹) / lam ^ 2| +
          |(θ₂ 1 * ((θ₂ 0) ^ 2)⁻¹ - θ₁ 1 * ((θ₁ 0) ^ 2)⁻¹) / lam| := abs_add_le _ _
    _ ≤ (1 / (lamMin ^ 2 * ε ^ 2)) * ‖θ₁ - θ₂‖ +
          ((ε ^ (-2 : ℤ) + M * (2 / ε ^ 3)) / lamMin) * ‖θ₁ - θ₂‖ := add_le_add hterm1 hterm2
    _ = C₁ * ‖θ₁ - θ₂‖ := by dsimp only [C₁]; ring

/-- Chebyshev $O(1 / (\varepsilon^2 n))$ bound on the probability that the first coordinate of
`lcfsRawEstimator` falls below $\varepsilon$ when $0 < \varepsilon < f_H^*(\lambda_{\max}) / 2$. -/
theorem meas_lcfsRawEstimator_zero_lt_eps_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) {lamMin lamMax ε lam : ℝ} (hlamMin : 0 < lamMin)
    (hlam : lam ∈ allowableInterval lamMin lamMax) (hε_pos : 0 < ε)
    (hε_lt : ε < ProbabilityTheory.serviceLaplace μH lamMax / 2)
    {n : ℕ} [NeZero n] {H G : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (fun ω ↦ (H i ω, G i ω)) (μH.prod (ProbabilityTheory.expMeasure lam)) P)
    (hindep : Pairwise fun i j ↦ (fun ω ↦ (H i ω, G i ω)) ⟂ᵢ[P] (fun ω ↦ (H j ω, G j ω))) :
    P {ω | lcfsRawEstimator (H · ω) (G · ω) 0 < ε} ≤
      ENNReal.ofReal (1 / (ε ^ 2 * (n : ℝ))) := by
  obtain ⟨hl, hu⟩ := mem_allowableInterval_iff.mp hlam
  have hpos : 0 < lam := hlamMin.trans_le hl
  let pr0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let Z : Fin n → Ω → ℝ := fun i ω ↦ (lcfsObsVec (H i ω) (G i ω)) 0
  have hf_meas : Measurable (fun p : ℝ × ℝ ↦ (lcfsObsVec p.1 p.2) 0) :=
    (PiLp.continuous_apply 2 _ 0).measurable.comp measurable_lcfsObsVec
  have hZ_L2 : ∀ i, MemLp (Z i) 2 P := fun i ↦
    (hlaw i).memLp_comp (pr0.comp_memLp' (memLp_two_lcfsObsVec hsupp hpos))
  have hZ_mean : ∀ i, P[Z i] = ProbabilityTheory.serviceLaplace μH lam := fun i ↦
    ((hlaw i).integral_comp hf_meas.aestronglyMeasurable).trans
      (integral_lcfsObsVec_eq_trueParam hsupp hpos).1
  have hZ_ind : Pairwise fun i j ↦ Z i ⟂ᵢ[P] Z j := fun i j hij ↦ (hindep hij).comp hf_meas hf_meas
  have hMSE0 : ∫ ω,
      (TauCeti.finiteMean ℝ (Z · ω) - ProbabilityTheory.serviceLaplace μH lam) ^ 2 ∂P ≤
        1 / (n : ℝ) := by
    rw [TauCeti.integral_finiteMean_sub_sq hZ_L2 hZ_mean hZ_ind, Fintype.card_fin]
    have hvar : ∀ i, ∫ ω, (Z i ω - ProbabilityTheory.serviceLaplace μH lam) ^ 2 ∂P ≤ 1 :=
      fun i ↦ by
        rw [← hZ_mean i]
        refine (integral_sub_mean_sq_le (hZ_L2 i)).trans ?_
        calc ∫ ω, (Z i ω) ^ 2 ∂P ≤ ∫ _ω, (1 : ℝ) ∂P := by
              refine integral_mono (hZ_L2 i).integrable_sq (integrable_const 1) fun ω ↦ ?_
              dsimp only [Z]; rw [lcfsObsVec_zero]; split_ifs <;> norm_num
          _ = 1 := by simp
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    calc ((n : ℝ) ^ 2)⁻¹ *
          ∑ i : Fin n, ∫ ω, (Z i ω - ProbabilityTheory.serviceLaplace μH lam) ^ 2 ∂P
        ≤ ((n : ℝ) ^ 2)⁻¹ * ∑ _i : Fin n, (1 : ℝ) := by gcongr with i; exact hvar i
      _ = 1 / (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
  have hanti : ProbabilityTheory.serviceLaplace μH lamMax ≤
      ProbabilityTheory.serviceLaplace μH lam :=
    ProbabilityTheory.antitoneOn_serviceLaplace hsupp hpos.le (hpos.le.trans hu) hu
  have hsub : {ω | lcfsRawEstimator (H · ω) (G · ω) 0 < ε} ⊆
      {ω | ε ≤ ‖TauCeti.finiteMean ℝ (Z · ω) - ProbabilityTheory.serviceLaplace μH lam‖} := by
    intro ω hω
    change lcfsRawEstimator (H · ω) (G · ω) 0 < ε at hω
    change ε ≤ ‖TauCeti.finiteMean ℝ (Z · ω) - ProbabilityTheory.serviceLaplace μH lam‖
    simp only [lcfsRawEstimator_apply, finiteMean_coord] at hω
    rw [Real.norm_eq_abs]; exact (neg_le_abs _).trans' (by linarith)
  have hMeanL2 : MemLp (fun ω ↦ TauCeti.finiteMean ℝ (Z · ω) -
      ProbabilityTheory.serviceLaplace μH lam) 2 P := by
    rw [show (fun ω ↦ TauCeti.finiteMean ℝ (Z · ω) - ProbabilityTheory.serviceLaplace μH lam) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Z i ω - ProbabilityTheory.serviceLaplace μH lam by
      ext ω; simp [TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul, Fintype.card_fin]]
    exact ((memLp_finsetSum Finset.univ fun i _ ↦ hZ_L2 i).const_mul _).sub (memLp_const _)
  have hIntErr : Integrable (fun ω ↦
      ‖TauCeti.finiteMean ℝ (Z · ω) - ProbabilityTheory.serviceLaplace μH lam‖ ^ 2) P :=
    hMeanL2.integrable_norm_pow (by norm_num)
  refine (measure_mono hsub).trans ((TauCeti.meas_ge_le_integral_norm_sq_div_sq hIntErr
    hε_pos).trans (ENNReal.ofReal_le_ofReal ?_))
  have hSqEq : (∫ ω, ‖TauCeti.finiteMean ℝ (Z · ω) -
      ProbabilityTheory.serviceLaplace μH lam‖ ^ 2 ∂P) =
      ∫ ω, (TauCeti.finiteMean ℝ (Z · ω) - ProbabilityTheory.serviceLaplace μH lam) ^ 2 ∂P := by
    simp only [Real.norm_eq_abs, sq_abs]
  rw [hSqEq, div_le_iff₀ (sq_pos_of_pos hε_pos)]
  exact hMSE0.trans_eq (by field_simp [hε_pos.ne'])

/-- $O(1/n)$ mean-squared error bound for `lcfsTruncEstimator` without requiring
$\mathbb{E}[H^2] < \infty$: whenever $\varepsilon \le f_H^*(\lambda_{\max})$ (in particular for
$0 < \varepsilon < f_H^*(\lambda_{\max}) / 2$), the MSE is at most
$(1 + 2 / \lambda_{\min}^2) / n$ uniformly over $\lambda \in [\lambda_{\min}, \lambda_{\max}]$. -/
theorem lcfs_theta_MSE {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) {lamMin lamMax ε lam : ℝ} (hlamMin : 0 < lamMin)
    (hlam : lam ∈ allowableInterval lamMin lamMax)
    (hε : ε ≤ ProbabilityTheory.serviceLaplace μH lamMax)
    {n : ℕ} [NeZero n] {H G : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (fun ω ↦ (H i ω, G i ω)) (μH.prod (ProbabilityTheory.expMeasure lam)) P)
    (hindep : Pairwise fun i j ↦ (fun ω ↦ (H i ω, G i ω)) ⟂ᵢ[P] (fun ω ↦ (H j ω, G j ω))) :
    Integrable (fun ω ↦ ‖lcfsTrueParam μH lam - lcfsTruncEstimator lamMin ε (H · ω) (G · ω)‖ ^ 2)
        P ∧
      ∫ ω, ‖lcfsTrueParam μH lam - lcfsTruncEstimator lamMin ε (H · ω) (G · ω)‖ ^ 2 ∂P ≤
        (1 + 2 / lamMin ^ 2) / (n : ℝ) := by
  obtain ⟨hl, _⟩ := mem_allowableInterval_iff.mp hlam
  have hpos : 0 < lam := hlamMin.trans_le hl
  obtain ⟨hθ0_mem, hθ1_mem⟩ :=
    mem_lcfsParamSpace_iff.mp (lcfsTrueParam_mem_lcfsParamSpace hsupp hlamMin hlam hε)
  let pr0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let pr1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let X : Fin n → Ω → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ lcfsObsVec (H i ω) (G i ω)
  let Z0 : Fin n → Ω → ℝ := fun i ω ↦ X i ω 0
  let Z1 : Fin n → Ω → ℝ := fun i ω ↦ X i ω 1
  have hf0 : Measurable (fun p : ℝ × ℝ ↦ (lcfsObsVec p.1 p.2) 0) :=
    (PiLp.continuous_apply 2 _ 0).measurable.comp measurable_lcfsObsVec
  have hf1 : Measurable (fun p : ℝ × ℝ ↦ (lcfsObsVec p.1 p.2) 1) :=
    (PiLp.continuous_apply 2 _ 1).measurable.comp measurable_lcfsObsVec
  have hL2_base := memLp_two_lcfsObsVec hsupp hpos
  have hZ0_L2 : ∀ i, MemLp (Z0 i) 2 P := fun i ↦ (hlaw i).memLp_comp (pr0.comp_memLp' hL2_base)
  have hZ1_L2 : ∀ i, MemLp (Z1 i) 2 P := fun i ↦ (hlaw i).memLp_comp (pr1.comp_memLp' hL2_base)
  have hUnb := integral_lcfsObsVec_eq_trueParam hsupp hpos
  have hZ0_mean : ∀ i, P[Z0 i] = lcfsTrueParam μH lam 0 := fun i ↦
    ((hlaw i).integral_comp hf0.aestronglyMeasurable).trans hUnb.1
  have hZ1_mean : ∀ i, P[Z1 i] = lcfsTrueParam μH lam 1 := fun i ↦
    ((hlaw i).integral_comp hf1.aestronglyMeasurable).trans hUnb.2.1
  have hZ0_ind : Pairwise fun i j ↦ Z0 i ⟂ᵢ[P] Z0 j := fun i j hij ↦ (hindep hij).comp hf0 hf0
  have hZ1_ind : Pairwise fun i j ↦ Z1 i ⟂ᵢ[P] Z1 j := fun i j hij ↦ (hindep hij).comp hf1 hf1
  have hpt : ∀ ω, ‖lcfsTrueParam μH lam - lcfsTruncEstimator lamMin ε (H · ω) (G · ω)‖ ^ 2 ≤
      (TauCeti.finiteMean ℝ (Z0 · ω) - lcfsTrueParam μH lam 0) ^ 2 +
        (TauCeti.finiteMean ℝ (Z1 · ω) - lcfsTrueParam μH lam 1) ^ 2 := fun ω ↦ by
    rw [norm_sub_rev, norm_sq_fin2]
    have hc0 : |(lcfsTruncEstimator lamMin ε (H · ω) (G · ω) - lcfsTrueParam μH lam) 0| ≤
        |TauCeti.finiteMean ℝ (Z0 · ω) - lcfsTrueParam μH lam 0| := by
      simpa only [PiLp.sub_apply, lcfsTruncEstimator_zero, lcfsRawEstimator_apply,
        finiteMean_coord] using abs_projIcc_sub_le hθ0_mem
    have hc1 : |(lcfsTruncEstimator lamMin ε (H · ω) (G · ω) - lcfsTrueParam μH lam) 1| ≤
        |TauCeti.finiteMean ℝ (Z1 · ω) - lcfsTrueParam μH lam 1| := by
      simpa only [PiLp.sub_apply, lcfsTruncEstimator_one, lcfsRawEstimator_apply,
        finiteMean_coord] using abs_projIcc_sub_le hθ1_mem
    rw [← sq_abs ((lcfsTruncEstimator lamMin ε (H · ω) (G · ω) - lcfsTrueParam μH lam) 0),
      ← sq_abs ((lcfsTruncEstimator lamMin ε (H · ω) (G · ω) - lcfsTrueParam μH lam) 1),
      ← sq_abs (TauCeti.finiteMean ℝ (Z0 · ω) - lcfsTrueParam μH lam 0),
      ← sq_abs (TauCeti.finiteMean ℝ (Z1 · ω) - lcfsTrueParam μH lam 1)]
    exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) hc0 2)
      (pow_le_pow_left₀ (abs_nonneg _) hc1 2)
  have hMean0_L2 : MemLp (fun ω ↦ TauCeti.finiteMean ℝ (Z0 · ω) - lcfsTrueParam μH lam 0) 2 P := by
    rw [show (fun ω ↦ TauCeti.finiteMean ℝ (Z0 · ω) - lcfsTrueParam μH lam 0) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Z0 i ω - lcfsTrueParam μH lam 0 by
      ext ω; simp [TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul, Fintype.card_fin]]
    exact ((memLp_finsetSum Finset.univ fun i _ ↦ hZ0_L2 i).const_mul _).sub (memLp_const _)
  have hMean1_L2 : MemLp (fun ω ↦ TauCeti.finiteMean ℝ (Z1 · ω) - lcfsTrueParam μH lam 1) 2 P := by
    rw [show (fun ω ↦ TauCeti.finiteMean ℝ (Z1 · ω) - lcfsTrueParam μH lam 1) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Z1 i ω - lcfsTrueParam μH lam 1 by
      ext ω; simp [TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul, Fintype.card_fin]]
    exact ((memLp_finsetSum Finset.univ fun i _ ↦ hZ1_L2 i).const_mul _).sub (memLp_const _)
  have hIntRhs : Integrable (fun ω ↦
      (TauCeti.finiteMean ℝ (Z0 · ω) - lcfsTrueParam μH lam 0) ^ 2 +
        (TauCeti.finiteMean ℝ (Z1 · ω) - lcfsTrueParam μH lam 1) ^ 2) P :=
    hMean0_L2.integrable_sq.add hMean1_L2.integrable_sq
  have hSmTrunc : AEStronglyMeasurable
      (fun ω ↦ ‖lcfsTrueParam μH lam - lcfsTruncEstimator lamMin ε (H · ω) (G · ω)‖ ^ 2) P := by
    have hm0 :=
      (ProbabilityTheory.lipschitzWith_one_projIcc ε 1).continuous.comp_aestronglyMeasurable
        ((hMean0_L2.add (memLp_const _)).aestronglyMeasurable.congr
          (Filter.Eventually.of_forall fun _ ↦ sub_add_cancel _ _))
    have hm1 := (ProbabilityTheory.lipschitzWith_one_projIcc (-(Real.exp 1 * lamMin)⁻¹)
      0).continuous.comp_aestronglyMeasurable
      ((hMean1_L2.add (memLp_const _)).aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun _ ↦ sub_add_cancel _ _))
    have heq : (fun ω ↦ ‖lcfsTrueParam μH lam - lcfsTruncEstimator lamMin ε (H · ω) (G · ω)‖ ^ 2) =
        fun ω ↦ (lcfsTrueParam μH lam 0 -
            ProbabilityTheory.projIcc ε 1 (TauCeti.finiteMean ℝ (Z0 · ω))) ^ 2 +
          (lcfsTrueParam μH lam 1 - ProbabilityTheory.projIcc (-(Real.exp 1 * lamMin)⁻¹) 0
            (TauCeti.finiteMean ℝ (Z1 · ω))) ^ 2 := by
      ext ω; rw [norm_sq_fin2]
      simp [PiLp.sub_apply, lcfsTruncEstimator_zero, lcfsTruncEstimator_one,
        lcfsRawEstimator_apply, finiteMean_coord, Z0, Z1, X]
    rw [heq]
    exact ((aestronglyMeasurable_const.sub hm0).pow 2).add
      ((aestronglyMeasurable_const.sub hm1).pow 2)
  have hIntTrunc := hIntRhs.mono' hSmTrunc (Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  refine ⟨hIntTrunc, (integral_mono hIntTrunc hIntRhs hpt).trans ?_⟩
  rw [integral_add hMean0_L2.integrable_sq hMean1_L2.integrable_sq,
    TauCeti.integral_finiteMean_sub_sq hZ0_L2 hZ0_mean hZ0_ind,
    TauCeti.integral_finiteMean_sub_sq hZ1_L2 hZ1_mean hZ1_ind, Fintype.card_fin,
    ← mul_add, ← Finset.sum_add_distrib]
  have hPerSample : ∀ i : Fin n,
      ∫ ω, (Z0 i ω - lcfsTrueParam μH lam 0) ^ 2 ∂P +
        ∫ ω, (Z1 i ω - lcfsTrueParam μH lam 1) ^ 2 ∂P ≤ 1 + 2 / lamMin ^ 2 := fun i ↦ by
    rw [← hZ0_mean i, ← hZ1_mean i]
    have hle :=
      add_le_add (integral_sub_mean_sq_le (hZ0_L2 i)) (integral_sub_mean_sq_le (hZ1_L2 i))
    rw [← integral_add (hZ0_L2 i).integrable_sq (hZ1_L2 i).integrable_sq,
      show (fun ω ↦ (Z0 i ω) ^ 2 + (Z1 i ω) ^ 2) = fun ω ↦ ‖X i ω‖ ^ 2 from
        funext fun ω ↦ (norm_sq_fin2 (X i ω)).symm] at hle
    exact hle.trans (((hlaw i).integral_comp
      (measurable_lcfsObsVec.norm.pow_const 2).aestronglyMeasurable).trans_le
      ((integral_norm_lcfsObsVec_sq_le_censoring hsupp hpos).trans (by gcongr)))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  calc ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
        (∫ ω, (Z0 i ω - lcfsTrueParam μH lam 0) ^ 2 ∂P +
          ∫ ω, (Z1 i ω - lcfsTrueParam μH lam 1) ^ 2 ∂P)
      ≤ ((n : ℝ) ^ 2)⁻¹ * ∑ _i : Fin n, (1 + 2 / lamMin ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hPerSample i) (by positivity)
    _ = (1 + 2 / lamMin ^ 2) / (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']

/-! ### End-to-End Almost-Sure Convergence and Concrete $M/M/1$ Witness -/

private lemma hasLaw_prod_div_expMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {μH : Measure ℝ} [IsProbabilityMeasure μH]
    {h e : Ω → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hlaw : HasLaw (fun ω ↦ (h ω, e ω)) (μH.prod (ProbabilityTheory.expMeasure 1)) P) :
    HasLaw (fun ω ↦ (h ω, e ω / lam)) (μH.prod (ProbabilityTheory.expMeasure lam)) P := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure lam) :=
    isProbabilityMeasure_expMeasure hlam
  let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 / lam)
  have hf_meas : Measurable f := measurable_fst.prodMk (measurable_snd.div_const lam)
  have hmap_eq : (μH.prod (ProbabilityTheory.expMeasure 1)).map f =
      μH.prod (ProbabilityTheory.expMeasure lam) := by
    symm
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [Measure.map_apply hf_meas (hs.prod ht)]
    have hpre : f ⁻¹' (s ×ˢ t) = s ×ˢ ((lam⁻¹ * ·) ⁻¹' t) := by ext ⟨u, v⟩; simp [f, div_eq_inv_mul]
    have hexp_map : (ProbabilityTheory.expMeasure 1).map (lam⁻¹ * ·) =
        ProbabilityTheory.expMeasure lam := by
      rw [TauCeti.Probability.expMeasure_map_const_mul (inv_pos.mpr hlam), one_div, inv_inv]
    rw [hpre, Measure.prod_prod, ← Measure.map_apply (measurable_const_mul _) ht, hexp_map]
  have hcomp : HasLaw (f ∘ fun ω ↦ (h ω, e ω))
      ((μH.prod (ProbabilityTheory.expMeasure 1)).map f) P :=
    (hasLaw_map hf_meas.aemeasurable).comp hlaw
  rwa [hmap_eq] at hcomp

private lemma measurable_lcfsTruncEstimator_prod (lamMin ε : ℝ) (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ × ℝ) ↦
      lcfsTruncEstimator lamMin ε (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2 / p.1)) := by
  have hObs : ∀ i : Fin n, Measurable (fun p : ℝ × (Fin n → ℝ × ℝ) ↦
      lcfsObsVec (p.2 i).1 ((p.2 i).2 / p.1)) := fun i ↦
    measurable_lcfsObsVec.comp
      ((measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)).prodMk
        (((measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd))).div
          measurable_fst))
  have hRaw : Measurable (fun p : ℝ × (Fin n → ℝ × ℝ) ↦
      lcfsRawEstimator (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2 / p.1)) := by
    rw [show (fun p : ℝ × (Fin n → ℝ × ℝ) ↦
        lcfsRawEstimator (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2 / p.1)) =
      fun p ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, lcfsObsVec (p.2 i).1 ((p.2 i).2 / p.1) by
      ext p; simp [lcfsRawEstimator_apply, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦ hObs i).const_smul (n : ℝ)⁻¹
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦ ?_)
  fin_cases j
  · exact (ProbabilityTheory.lipschitzWith_one_projIcc ε 1).continuous.measurable.comp
      ((PiLp.continuous_apply 2 _ 0).measurable.comp hRaw)
  · exact (ProbabilityTheory.lipschitzWith_one_projIcc _ 0).continuous.measurable.comp
      ((PiLp.continuous_apply 2 _ 1).measurable.comp hRaw)

/-- End-to-end almost-sure convergence $\lambda^{\langle k \rangle} \to \lambda_*$ of the
structure-aware projected SGD algorithm for Example 3 (preemptive LCFS $M/GI/1$ system with
censored partial observations), derived via `thm_SGD_convergence_2` without requiring finite
service-time moments. -/
theorem prop_LCFS_convergence {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0)
    {lamMin lamMax ε lamStar c₁ α c₂ β : ℝ} {κ κ' : ℝ → ℝ}
    {ℱ : Filtration ℕ mΩ} {lamStep : ℕ → Ω → ℝ} {nStep : ℕ → ℕ}
    {H E : (k : ℕ) → Fin (nStep k) → Ω → ℝ}
    (hlamMin : 0 < lamMin) (hlam_lt : lamMin < lamMax)
    (hε_pos : 0 < ε) (hε_le : ε ≤ ProbabilityTheory.serviceLaplace μH lamMax)
    (hκ_mono : MonotoneOn κ (allowableInterval lamMin lamMax))
    (hκ_conv : ConvexOn ℝ (allowableInterval lamMin lamMax) κ)
    (hκ_deriv : ∀ lam ∈ allowableInterval lamMin lamMax,
      HasDerivWithinAt κ (κ' lam) (allowableInterval lamMin lamMax) lam)
    (hlamStar_mem : lamStar ∈ allowableInterval lamMin lamMax)
    (hlamStar_zero : lcfsGrad lamStar (lcfsTrueParam μH lamStar) + κ' lamStar = 0)
    (hlamStar_unique : ∀ lam ∈ allowableInterval lamMin lamMax,
      lcfsGrad lam (lcfsTrueParam μH lam) + κ' lam = 0 → lam = lamStar)
    (hMin : IsMinOn (stationaryObjective (lcfsMeanAoI μH) κ)
      (allowableInterval lamMin lamMax) lamStar)
    (hlamStep_meas : ∀ k, StronglyMeasurable[ℱ k] (lamStep k))
    (hlamStep_mem : ∀ k ω, lamStep k ω ∈ allowableInterval lamMin lamMax)
    (hHE_meas : ∀ k i, StronglyMeasurable[ℱ (k + 1)] (H k i) ∧
      StronglyMeasurable[ℱ (k + 1)] (E k i))
    (hHE_law : ∀ k i, HasLaw (fun ω ↦ (H k i ω, E k i ω))
      (μH.prod (ProbabilityTheory.expMeasure 1)) P)
    (hHE_iid : ∀ k, iIndepFun (fun i ω ↦ (H k i ω, E k i ω)) P)
    (hHE_indep : ∀ k, ProbabilityTheory.Indep (ℱ k)
      (MeasurableSpace.comap (fun ω (i : Fin (nStep k)) ↦ (H k i ω, E k i ω)) inferInstance) P)
    (hc₁ : 0 < c₁) (hα_gt : 1 / 2 < α) (hα_le : α ≤ 1)
    (hc₂ : 0 < c₂) (hβ : 2 * (1 - α) < β)
    (hnStep : ∀ k, sgdSampleScale c₂ β k ≤ (nStep k : ℝ))
    (hIter : ∀ k, lamStep (k + 1) =ᵐ[P] fun ω ↦
      sgdStep lamMin lamMax lcfsGrad κ' (sgdStepSize c₁ α k) (lamStep k ω)
        (lcfsTruncEstimator lamMin ε (fun i ↦ H k i ω) (fun i ↦ E k i ω / lamStep k ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ lamStep k ω) atTop (𝓝 lamStar) := by
  let θHat : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun k ω ↦
    lcfsTruncEstimator lamMin ε (fun i ↦ H k i ω) (fun i ↦ E k i ω / lamStep k ω)
  have hnStep_pos : ∀ k, 0 < nStep k := fun k ↦
    Nat.cast_pos.mp ((sgdSampleScale_pos hc₂ β k).trans_le (hnStep k))
  have hε_le_one : ε ≤ 1 :=
    hε_le.trans (ProbabilityTheory.serviceLaplace_le_one hsupp (hlamMin.trans hlam_lt).le)
  have hSubIoi : allowableInterval lamMin lamMax ⊆ Set.Ioi 0 := fun lam hlam ↦
    hlamMin.trans_le (mem_allowableInterval_iff.mp hlam).1
  have hθ_cont_Ioi : ContinuousOn (lcfsTrueParam μH) (Set.Ioi 0) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp_continuousOn
      (continuousOn_pi.mpr fun j ↦ ?_)
    fin_cases j
    · change ContinuousOn (ProbabilityTheory.serviceLaplace μH) (Set.Ioi 0)
      exact fun lam hlam ↦
        (ProbabilityTheory.hasDerivAt_serviceLaplace hsupp hlam).continuousAt.continuousWithinAt
    · change ContinuousOn (fun y ↦ -∫ u, u * Real.exp (-(y * u)) ∂μH) (Set.Ioi 0)
      rw [show (fun y ↦ -∫ u, u * Real.exp (-(y * u)) ∂μH) =
        ProbabilityTheory.serviceLaplaceDeriv1 μH by
        ext y; simp [ProbabilityTheory.serviceLaplaceDeriv1_apply, mul_comm y]]
      exact fun lam hlam ↦
        (ProbabilityTheory.hasDerivAt_serviceLaplaceDeriv1 hsupp
          hlam).continuousAt.continuousWithinAt
  have hθ_clamped_cont : Continuous (fun lam ↦
      lcfsTrueParam μH (ProbabilityTheory.projIcc lamMin lamMax lam)) :=
    (hθ_cont_Ioi.mono hSubIoi).comp_continuous
      (ProbabilityTheory.lipschitzWith_one_projIcc lamMin lamMax).continuous fun x ↦
      allowableInterval_eq_Icc lamMin lamMax ▸ ProbabilityTheory.projIcc_mem_Icc hlam_lt.le x
  have hEst_meas_prod := measurable_lcfsTruncEstimator_prod lamMin ε
  have hCondMSE : ∀ k,
      Integrable (fun ω ↦ ‖lcfsTrueParam μH (lamStep k ω) - θHat k ω‖ ^ 2) P ∧
        (P[fun ω ↦ ‖lcfsTrueParam μH (lamStep k ω) - θHat k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
          fun _ ↦ (1 + 2 / lamMin ^ 2) / (nStep k : ℝ)) := fun k ↦ by
    have _ : NeZero (nStep k) := ⟨(hnStep_pos k).ne'⟩
    let Y : Ω → (Fin (nStep k) → ℝ × ℝ) := fun ω i ↦ (H k i ω, E k i ω)
    have hY_meas : Measurable Y := measurable_pi_iff.mpr fun i ↦
      ((hHE_meas k i).1.mono (ℱ.le (k + 1))).measurable.prodMk
        ((hHE_meas k i).2.mono (ℱ.le (k + 1))).measurable
    let Φ : ℝ → (Fin (nStep k) → ℝ × ℝ) → ℝ := fun lam y ↦
      ‖lcfsTrueParam μH lam -
        lcfsTruncEstimator lamMin ε (fun i ↦ (y i).1) (fun i ↦ (y i).2 / lam)‖ ^ 2
    let Φc : ℝ → (Fin (nStep k) → ℝ × ℝ) → ℝ := fun lam y ↦
      ‖lcfsTrueParam μH (ProbabilityTheory.projIcc lamMin lamMax lam) -
        lcfsTruncEstimator lamMin ε (fun i ↦ (y i).1) (fun i ↦ (y i).2 / lam)‖ ^ 2
    have hΦ_ind_meas :
        Measurable ((allowableInterval lamMin lamMax ×ˢ Set.univ).indicator
          (Function.uncurry Φ)) := by
      have heq : (allowableInterval lamMin lamMax ×ˢ Set.univ).indicator (Function.uncurry Φ) =
          (allowableInterval lamMin lamMax ×ˢ Set.univ).indicator (Function.uncurry Φc) := by
        ext ⟨lam, y⟩
        by_cases hmem : lam ∈ allowableInterval lamMin lamMax
        · have hclamp : ProbabilityTheory.projIcc lamMin lamMax lam = lam :=
            ProbabilityTheory.projIcc_eq_self (allowableInterval_eq_Icc lamMin lamMax ▸ hmem)
          rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨hmem, trivial⟩),
            Set.indicator_of_mem (Set.mem_prod.mpr ⟨hmem, trivial⟩)]
          dsimp only [Function.uncurry, Φ, Φc]; rw [hclamp]
        · simp [hmem]
      rw [heq]
      exact ((((hθ_clamped_cont.measurable.comp measurable_fst).sub
        (hEst_meas_prod (nStep k))).norm).pow_const 2).indicator
          ((allowableInterval_eq_Icc lamMin lamMax ▸ measurableSet_Icc).prod MeasurableSet.univ)
    refine integrable_and_condExp_le_of_indep (ℱ.le k) (hlamStep_meas k) (hlamStep_mem k) hY_meas
      (hHE_indep k) hΦ_ind_meas (fun _ _ _ ↦ sq_nonneg _) (by positivity) fun lam hlam ↦ ?_
    have hpos : 0 < lam := hlamMin.trans_le (mem_allowableInterval_iff.mp hlam).1
    exact lcfs_theta_MSE hsupp hlamMin hlam hε_le
      (fun i ↦ hasLaw_prod_div_expMeasure hpos (hHE_law k i)) fun _ _ hij ↦
      ((hHE_iid k).indepFun hij).comp (measurable_fst.prodMk (measurable_snd.div_const lam))
        (measurable_fst.prodMk (measurable_snd.div_const lam))
  have hθHat_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (θHat k) := fun k ↦ by
    have hPair : Measurable[ℱ (k + 1)] (fun ω (i : Fin (nStep k)) ↦ (H k i ω, E k i ω)) :=
      (@measurable_pi_iff Ω _ _ (ℱ (k + 1)) _).mpr fun i ↦
        (hHE_meas k i).1.measurable.prodMk (hHE_meas k i).2.measurable
    have hZm : Measurable[ℱ (k + 1)] (fun ω ↦ (lamStep k ω, fun i ↦ (H k i ω, E k i ω))) :=
      ((hlamStep_meas k).mono (ℱ.mono k.le_succ)).measurable.prodMk hPair
    exact ((hEst_meas_prod (nStep k)).comp hZm).stronglyMeasurable
  have hReg : RegularityAssumptions 2 P lamMin lamMax (lcfsMeanAoI μH) κ κ' lcfsGrad
      (lcfsParamSpace lamMin ε) (lcfsTrueParam μH) lamStar ℱ lamStep θHat nStep :=
    { hlam_pos := hlamMin, hlam_lt := hlam_lt, hκ_mono := hκ_mono, hκ_conv := hκ_conv,
      hκ_deriv := hκ_deriv, hAoI_contDiff := (contDiffOn_lcfsMeanAoI hsupp).mono hSubIoi,
      hθ_mem := fun _ hlam ↦ lcfsTrueParam_mem_lcfsParamSpace hsupp hlamMin hlam hε_le,
      hAoI_grad := fun _ hlam ↦ (hasDerivAt_lcfsMeanAoI hsupp (hSubIoi hlam)).hasDerivWithinAt,
      hlamStar_mem := hlamStar_mem, hlamStar_zero := hlamStar_zero,
      hlamStar_unique := hlamStar_unique,
      hg_meas := (continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_uncurry_lcfsGrad hlamMin hε_pos)).measurable,
      hLips := lcfs_g_lip hlamMin hε_pos, hlamStep_meas := hlamStep_meas,
      hlamStep_mem := hlamStep_mem, hθHat_meas := hθHat_meas,
      hθHat_mem := fun _ _ ↦ lcfsTruncEstimator_mem_lcfsParamSpace hlamMin hε_le_one _ _,
      hnStep_pos := hnStep_pos, hMSE_int := fun k ↦ (hCondMSE k).1,
      hMSE := ⟨1 + 2 / lamMin ^ 2, by positivity, fun k ↦ (hCondMSE k).2⟩ }
  exact thm_SGD_convergence_2 hReg hMin hc₁ hα_gt hα_le hc₂ hβ hnStep hIter

private def lcfsWitnessBlock : ℕ → Type
  | 0 => Unit
  | k + 1 => Fin (sgdSampleCount 1 2 k) → ℝ × ℝ

private local instance instMeasurableSpaceLcfsWitnessBlock :
    (m : ℕ) → MeasurableSpace (lcfsWitnessBlock m)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | k + 1 => inferInstanceAs (MeasurableSpace (Fin (sgdSampleCount 1 2 k) → ℝ × ℝ))

private noncomputable def lcfsWitnessBlockMeasure : (m : ℕ) → Measure (lcfsWitnessBlock m)
  | 0 => Measure.dirac ()
  | k + 1 => Measure.pi fun _ : Fin (sgdSampleCount 1 2 k) ↦
      (ProbabilityTheory.expMeasure 1).prod (ProbabilityTheory.expMeasure 1)

private local instance instIsProbLcfsWitnessBlock (m : ℕ) :
    IsProbabilityMeasure (lcfsWitnessBlockMeasure m) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    isProbabilityMeasure_expMeasure one_pos
  cases m with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ k => exact Measure.pi.instIsProbabilityMeasure _

private lemma measurable_lcfsSgdStep (lamMin lamMax c γ : ℝ) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      sgdStep lamMin lamMax lcfsGrad (fun _ ↦ c) γ p.1 p.2) := by
  have h0 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_snd).measurable
  have h1 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 1) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_snd).measurable
  have hg : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ lcfsGrad p.1 p.2) :=
    ((h0.add (measurable_fst.mul h1)).neg).div
      ((measurable_fst.pow_const 2).mul (h0.pow_const 2))
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      sgdStep lamMin lamMax lcfsGrad (fun _ ↦ c) γ p.1 p.2) =
      fun p ↦ ProbabilityTheory.projIcc lamMin lamMax (p.1 - γ * (lcfsGrad p.1 p.2 + c)) := by
    ext p; rw [sgdStep_apply, sgdEstGrad_apply, projAllowable_eq_projIcc]
  rw [heq]
  exact (ProbabilityTheory.lipschitzWith_one_projIcc lamMin lamMax).continuous.measurable.comp
    (measurable_fst.sub ((hg.add measurable_const).const_mul γ))

private noncomputable def lcfsWitnessIter : ℕ → ((m : ℕ) → lcfsWitnessBlock m) → ℝ
  | 0, _ => 5 / 2
  | k + 1, ω =>
    sgdStep 1 3 lcfsGrad (fun _ ↦ 1 / 4) (sgdStepSize 1 1 k) (lcfsWitnessIter k ω)
      (lcfsTruncEstimator 1 (1 / 8)
        (fun i ↦ (ω (k + 1) i).1) (fun i ↦ (ω (k + 1) i).2 / lcfsWitnessIter k ω))

/-- Concrete intended-domain non-vacuity witness for `prop_LCFS_convergence`: on an infinite
product probability space of epoch sample blocks under service-time law
$\mu_H = \mathrm{Exp}(1)$ (with closed-form mean AoI $\mathbb{E}_\lambda[A] = 1 + 1/\lambda$),
positive linear generation cost $\kappa(\lambda) = \lambda / 4$, unique interior minimizer
$\lambda_* = 2 \in [1, 3]$, natural block filtration `Filtration.piLE`, and initial rate
$\lambda^{\langle 0 \rangle} = 5/2 \ne 2$, all hypotheses of `prop_LCFS_convergence` hold jointly
and $\lambda^{\langle k \rangle} \to 2$ almost surely. -/
theorem exists_lcfs_convergence_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (lamStep : ℕ → Ω → ℝ)
      (H E : (k : ℕ) → Fin (sgdSampleCount 1 2 k) → Ω → ℝ),
      let μH : Measure ℝ := ProbabilityTheory.expMeasure 1
      let κ : ℝ → ℝ := fun lam ↦ (1 / 4 : ℝ) * lam
      let κ' : ℝ → ℝ := fun _ ↦ 1 / 4
      let ε : ℝ := 1 / 8
      μH (Set.Iio 0) = 0 ∧
      ε ≤ ProbabilityTheory.serviceLaplace μH 3 ∧
      (∀ lam > 0, lcfsMeanAoI μH lam = 1 + 1 / lam) ∧
      StrictConvexOn ℝ (allowableInterval 1 3) (lcfsMeanAoI μH) ∧
      lcfsGrad 2 (lcfsTrueParam μH 2) + κ' 2 = 0 ∧
      (∀ lam ∈ allowableInterval 1 3,
        lcfsGrad lam (lcfsTrueParam μH lam) + κ' lam = 0 → lam = 2) ∧
      IsMinOn (stationaryObjective (lcfsMeanAoI μH) κ) (allowableInterval 1 3) 2 ∧
      (∀ k, StronglyMeasurable[ℱ k] (lamStep k)) ∧
      (∀ k ω, lamStep k ω ∈ allowableInterval 1 3) ∧
      (∀ ω, lamStep 0 ω = 5 / 2) ∧
      (∀ k i, StronglyMeasurable[ℱ (k + 1)] (H k i) ∧
        StronglyMeasurable[ℱ (k + 1)] (E k i)) ∧
      (∀ k i, HasLaw (fun ω ↦ (H k i ω, E k i ω))
        (μH.prod (ProbabilityTheory.expMeasure 1)) P) ∧
      (∀ k, iIndepFun (fun i ω ↦ (H k i ω, E k i ω)) P) ∧
      (∀ k, ProbabilityTheory.Indep (ℱ k)
        (MeasurableSpace.comap (fun ω (i : Fin (sgdSampleCount 1 2 k)) ↦
          (H k i ω, E k i ω)) inferInstance) P) ∧
      (∀ k ω, lamStep (k + 1) ω =
        sgdStep 1 3 lcfsGrad κ' (sgdStepSize 1 1 k) (lamStep k ω)
          (lcfsTruncEstimator 1 ε (fun i ↦ H k i ω)
            (fun i ↦ E k i ω / lamStep k ω))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ lamStep k ω) atTop (𝓝 2)) := by
  let Ω := (m : ℕ) → lcfsWitnessBlock m
  let P : Measure Ω := Measure.infinitePi lcfsWitnessBlockMeasure
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    Filtration.piLE (X := lcfsWitnessBlock)
  let μH : Measure ℝ := ProbabilityTheory.expMeasure 1
  have : IsProbabilityMeasure μH := isProbabilityMeasure_expMeasure one_pos
  let μ₀ : Measure (ℝ × ℝ) := μH.prod (ProbabilityTheory.expMeasure 1)
  let κ : ℝ → ℝ := fun lam ↦ (1 / 4 : ℝ) * lam
  let κ' : ℝ → ℝ := fun _ ↦ 1 / 4
  let ε : ℝ := 1 / 8
  let H : (k : ℕ) → Fin (sgdSampleCount 1 2 k) → Ω → ℝ := fun k i ω ↦ (ω (k + 1) i).1
  let E : (k : ℕ) → Fin (sgdSampleCount 1 2 k) → Ω → ℝ := fun k i ω ↦ (ω (k + 1) i).2
  have hsupp : μH (Set.Iio 0) = 0 :=
    measure_mono_null (fun _ (hx : _ < 0) ↦ not_lt_of_ge hx.le)
      (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1))
  have hε_le : ε ≤ ProbabilityTheory.serviceLaplace μH 3 := by
    rw [ProbabilityTheory.serviceLaplace_expMeasure one_pos (by norm_num)]; dsimp [ε]; norm_num
  have hAoI_eq : ∀ lam > 0, lcfsMeanAoI μH lam = 1 + 1 / lam := fun lam hlam ↦ by
    rw [lcfsMeanAoI_apply, ProbabilityTheory.serviceLaplace_expMeasure one_pos hlam.le]
    field_simp [hlam.ne', (by linarith : (1 : ℝ) + lam ≠ 0)]; ring
  have hGrad_eq : ∀ lam > 0, lcfsGrad lam (lcfsTrueParam μH lam) = -1 / lam ^ 2 :=
    fun lam hlam ↦ by
      have hd1 := hasDerivAt_lcfsMeanAoI hsupp hlam
      have hd2 : HasDerivAt (fun x : ℝ ↦ 1 + 1 / x) (-1 / lam ^ 2) lam := by
        simpa only [one_div] using
          (((hasDerivAt_inv hlam.ne').const_add 1).congr_deriv (by ring))
      have hev : lcfsMeanAoI μH =ᶠ[𝓝 lam] fun x : ℝ ↦ 1 + 1 / x := by
        filter_upwards [Ioi_mem_nhds hlam] with x hx; exact hAoI_eq x hx
      exact hd1.unique (hd2.congr_of_eventuallyEq hev)
  have hSConv : StrictConvexOn ℝ (allowableInterval 1 3) (lcfsMeanAoI μH) := by
    refine ⟨convex_allowableInterval 1 3, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hx_pos : 0 < x := one_pos.trans_le (mem_allowableInterval_iff.mp hx).1
    have hy_pos : 0 < y := one_pos.trans_le (mem_allowableInterval_iff.mp hy).1
    have hcomb_pos : 0 < a * x + b * y := by positivity
    simp only [smul_eq_mul]
    rw [hAoI_eq x hx_pos, hAoI_eq y hy_pos, hAoI_eq (a * x + b * y) hcomb_pos]
    have hpos : 0 < a * b * (x - y) ^ 2 / (x * y * (a * x + b * y)) :=
      div_pos (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)))
        (mul_pos (mul_pos hx_pos hy_pos) hcomb_pos)
    have hid : (a * (1 + 1 / x) + b * (1 + 1 / y)) - (1 + 1 / (a * x + b * y)) =
        a * b * (x - y) ^ 2 / (x * y * (a * x + b * y)) := by
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq; field_simp [hx_pos.ne', hy_pos.ne', hcomb_pos.ne']; ring
    linarith
  have hZero2 : lcfsGrad 2 (lcfsTrueParam μH 2) + κ' 2 = 0 := by
    rw [hGrad_eq 2 (by norm_num)]; dsimp [κ']; norm_num
  have hUnique : ∀ lam ∈ allowableInterval 1 3,
      lcfsGrad lam (lcfsTrueParam μH lam) + κ' lam = 0 → lam = 2 := fun lam hlam hz ↦ by
    have hpos : 0 < lam := one_pos.trans_le (mem_allowableInterval_iff.mp hlam).1
    rw [hGrad_eq lam hpos] at hz; dsimp [κ'] at hz
    have hsq : lam ^ 2 = 4 := by field_simp [hpos.ne'] at hz; linarith
    nlinarith
  have hMin : IsMinOn (stationaryObjective (lcfsMeanAoI μH) κ) (allowableInterval 1 3) 2 := by
    intro lam hlam
    have hpos : 0 < lam := one_pos.trans_le (mem_allowableInterval_iff.mp hlam).1
    change stationaryObjective (lcfsMeanAoI μH) κ 2 ≤ stationaryObjective (lcfsMeanAoI μH) κ lam
    rw [stationaryObjective_apply, stationaryObjective_apply, hAoI_eq 2 (by norm_num),
      hAoI_eq lam hpos]
    dsimp [κ]
    have hdiff : (1 + 1 / lam + (1 / 4 : ℝ) * lam) - (1 + 1 / 2 + (1 / 4 : ℝ) * 2) =
        (lam - 2) ^ 2 / (4 * lam) := by field_simp [hpos.ne']; ring
    have hnn : 0 ≤ (lam - 2) ^ 2 / (4 * lam) := by positivity
    linarith
  have hκ_mono : MonotoneOn κ (allowableInterval 1 3) := fun _ _ _ _ hab ↦ by dsimp [κ]; linarith
  have hκ_conv : ConvexOn ℝ (allowableInterval 1 3) κ :=
    (convexOn_id (convex_allowableInterval 1 3)).smul (by positivity : (0 : ℝ) ≤ 1 / 4)
  have hκ_deriv : ∀ lam ∈ allowableInterval 1 3,
      HasDerivWithinAt κ (κ' lam) (allowableInterval 1 3) lam := fun lam _ ↦ by
    simpa only [κ, κ', mul_one] using
      ((hasDerivAt_id' lam).const_mul (1 / 4 : ℝ)).hasDerivWithinAt
  have hBlockMeas : ∀ k, Measurable[ℱ (k + 1)] (fun ω : Ω ↦ ω (k + 1)) := fun k ↦ by
    have hRestr : Measurable[ℱ (k + 1)] (Preorder.frestrictLe (π := lcfsWitnessBlock) (k + 1)) := by
      change Measurable[Filtration.piLE (X := lcfsWitnessBlock) (k + 1)] _
      rw [Filtration.piLE_eq_comap_frestrictLe]
      exact comap_measurable _
    have hev : Measurable
        (fun z : (m : Finset.Iic (k + 1)) → lcfsWitnessBlock m.1 ↦
          z ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩) :=
      measurable_pi_apply (⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (k + 1))
    exact Measurable.comp (mα := ℱ (k + 1)) hev hRestr
  have hIter_meas : ∀ k, StronglyMeasurable[ℱ k] (lcfsWitnessIter k) := by
    intro k
    induction k with
    | zero => exact stronglyMeasurable_const
    | succ m ihm =>
      have hm_succ : Measurable[ℱ (m + 1)] (lcfsWitnessIter m) :=
        (ihm.mono (ℱ.mono m.le_succ)).measurable
      have hEst_m : Measurable[ℱ (m + 1)]
          (fun ω : Ω ↦ lcfsTruncEstimator 1 ε (fun i ↦ H m i ω)
            (fun i ↦ E m i ω / lcfsWitnessIter m ω)) :=
        (measurable_lcfsTruncEstimator_prod 1 ε (sgdSampleCount 1 2 m)).comp
          (hm_succ.prodMk (hBlockMeas m))
      exact ((measurable_lcfsSgdStep 1 3 (1 / 4) (sgdStepSize 1 1 m)).comp
        (hm_succ.prodMk hEst_m)).stronglyMeasurable
  have hIter_mem : ∀ k ω, lcfsWitnessIter k ω ∈ allowableInterval 1 3 := fun k ω ↦ by
    cases k with
    | zero => rw [mem_allowableInterval_iff]; change (1 : ℝ) ≤ 5 / 2 ∧ (5 / 2 : ℝ) ≤ 3; norm_num
    | succ m =>
      exact sgdStep_mem_allowableInterval (by norm_num) lcfsGrad κ' (sgdStepSize 1 1 m) _ _
  have hHE_meas : ∀ k i, StronglyMeasurable[ℱ (k + 1)] (H k i) ∧
      StronglyMeasurable[ℱ (k + 1)] (E k i) := fun k i ↦ by
    have hi : Measurable[ℱ (k + 1)] (fun ω : Ω ↦ ω (k + 1) i) :=
      Measurable.comp (mα := ℱ (k + 1))
        (measurable_pi_apply (X := fun _ : Fin (sgdSampleCount 1 2 k) ↦ ℝ × ℝ) i) (hBlockMeas k)
    exact ⟨(Measurable.comp (mα := ℱ (k + 1)) measurable_fst hi).stronglyMeasurable,
      (Measurable.comp (mα := ℱ (k + 1)) measurable_snd hi).stronglyMeasurable⟩
  have hmp_block : ∀ k, MeasurePreserving (fun ω : Ω ↦ ω (k + 1)) P
      (Measure.pi fun _ : Fin (sgdSampleCount 1 2 k) ↦ μ₀) := fun k ↦
    measurePreserving_eval_infinitePi (μ := lcfsWitnessBlockMeasure) (k + 1)
  have hmp_ki : ∀ k (i : Fin (sgdSampleCount 1 2 k)),
      MeasurePreserving (fun ω : Ω ↦ ω (k + 1) i) P μ₀ := fun k i ↦
    (measurePreserving_eval (μ := fun _ : Fin (sgdSampleCount 1 2 k) ↦ μ₀) i).comp (hmp_block k)
  have hHE_law : ∀ k i, HasLaw (fun ω ↦ (H k i ω, E k i ω)) μ₀ P := fun k i ↦
    ⟨(hmp_ki k i).measurable.aemeasurable, (hmp_ki k i).map_eq⟩
  have hHE_iid : ∀ k, iIndepFun (fun i ω ↦ (H k i ω, E k i ω)) P := fun k ↦ by
    change iIndepFun (fun i (ω : Ω) ↦ ω (k + 1) i) P
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hmp_ki k i).measurable.aemeasurable]
    exact (hmp_block k).map_eq.trans (by simp_rw [(hmp_ki k _).map_eq]; rfl)
  have hHE_indep : ∀ k, ProbabilityTheory.Indep (ℱ k)
      (MeasurableSpace.comap (fun ω (i : Fin (sgdSampleCount 1 2 k)) ↦
        (H k i ω, E k i ω)) inferInstance) P := fun k ↦ by
    change ProbabilityTheory.Indep (Filtration.piLE (X := lcfsWitnessBlock) k)
      (MeasurableSpace.comap (fun ω : Ω ↦ ω (k + 1)) inferInstance) P
    rw [Filtration.piLE_eq_comap_frestrictLe]
    have hCoordInd : iIndepFun (fun m (ω : Ω) ↦ ω m) P :=
      ProbabilityTheory.iIndepFun_infinitePi (P := lcfsWitnessBlockMeasure)
        (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
    have hFinInd := hCoordInd.indepFun_finset (Finset.Iic k) {k + 1} (by simp)
      (fun m ↦ measurable_pi_apply m)
    have hev_meas : Measurable
        (fun z : (m : ({k + 1} : Finset ℕ)) → lcfsWitnessBlock m.1 ↦
          z ⟨k + 1, Finset.mem_singleton_self (k + 1)⟩) :=
      measurable_pi_apply (⟨k + 1, Finset.mem_singleton_self (k + 1)⟩ : ({k + 1} : Finset ℕ))
    exact (ProbabilityTheory.IndepFun_iff_Indep _ _ P).mp (hFinInd.comp measurable_id hev_meas)
  have hnStep : ∀ k, sgdSampleScale 1 2 k ≤ (sgdSampleCount 1 2 k : ℝ) := fun k ↦ by
    rw [sgdSampleCount_apply]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hConv := prop_LCFS_convergence hsupp one_pos (by norm_num) (by dsimp [ε]; norm_num) hε_le
    hκ_mono hκ_conv hκ_deriv (by rw [mem_allowableInterval_iff]; norm_num) hZero2 hUnique hMin
    hIter_meas hIter_mem hHE_meas hHE_law hHE_iid hHE_indep one_pos (by norm_num) le_rfl
    one_pos (by norm_num) hnStep (fun _ ↦ Filter.EventuallyEq.rfl)
  exact ⟨Ω, inferInstance, P, inferInstance, ℱ, lcfsWitnessIter, H, E,
    hsupp, hε_le, hAoI_eq, hSConv, hZero2, hUnique, hMin, hIter_meas, hIter_mem,
    fun _ ↦ rfl, hHE_meas, hHE_law, hHE_iid, hHE_indep, fun _ _ ↦ rfl, hConv⟩

end Papers.arxiv_2610_13142
