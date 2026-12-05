module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Loureiro, Torbjørn Cunis,
   "Worst-Case Probability Bounds for Finite-Horizon Safety under Moment Uncertainty",
   arXiv:2608.20121, https://arxiv.org/abs/2608.20121. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2608_20121.MomentSOS
public import Papers.arxiv_2608_20121.RationalMoments
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# Monte Carlo Estimation and Structural Counterexamples

Formalization (in Lean with standard axioms) of Appendix B, the fixed-time Theorem 3
counterexample, the Section 6.2 Case 3 time-pseudomoment convergence, and the two
finite-dimensional/rational discrepancy counterexamples from
`sn-article.tex`:
- empirical Monte Carlo hitting-probability estimator (`mcHitEstimator`), strong law of large
  numbers (`mcHitEstimator_tendsto_ae`), central limit theorem (`mcHitEstimator_clt`), lower-bound
  limitation (`hittingProb_le_worstCase_of_feasible`), and positive-probability finite-sample
  deviation (`mcHitEstimator_pos_prob_deviation`) from Appendix B;
- fixed-time counterexample separating `worstCaseFixedTimeProb` from
  `worstCaseHittingProb` / `measureProgramOpt`, named
  `noGap_fixedTime_counterexample`;
- time-pseudomoment limit (`tendsto_timePseudomoment_dirac_prod`) from Section 6.2 Case 3;
- order-`d = 1` moment degree-index counterexample (`momentLiouv_degree_counterexample`) for
  `\eqref{seq:liouv-moment}`;
- lifted rational marginal-order counterexample (`rationalMarginal_liouv_counterexample`) for
  `\label{eq:liouv-rational}`.

## Source correspondence

- `sn-article.tex`: `\label{prob:main}`,
  `\eqref{seq:liouv-moment}`, `\label{ex:3}` Case 3,
  `\label{eq:liouv-rational}`.

## Formalization Notes

- `noGap_fixedTime_counterexample`, `momentLiouv_degree_counterexample`, and
  `rationalMarginal_liouv_counterexample` formalize the counterexamples corresponding to the
  source discrepancies documented in `NoGap.lean`, `MomentSOS.lean`, and `RationalSystems.lean`.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal

namespace Papers.arxiv_2608_20121

noncomputable section

/-! ### 1. Appendix B: Monte Carlo Empirical Estimator and Non-Certification -/

/-- Empirical Monte Carlo estimator of the finite-horizon hitting probability over `s` samples
`x 0, ..., x (s - 1)` drawn from the initial state space. -/
def mcHitEstimator {n : ℕ} (T : ℝ) (X K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (s : ℕ) (x : ℕ → StateSpace n) : ℝ :=
  (s : ℝ)⁻¹ * ∑ i ∈ Finset.range s,
    ({x₀ | hitsSet T X K f x₀}.indicator (fun _ ↦ (1 : ℝ)) (x i))

/-- Defining equality for `mcHitEstimator`. -/
theorem mcHitEstimator_def {n : ℕ} (T : ℝ) (X K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (s : ℕ) :
    mcHitEstimator T X K f s = fun x ↦
      (s : ℝ)⁻¹ * ∑ i ∈ Finset.range s,
        ({x₀ | hitsSet T X K f x₀}.indicator (fun _ ↦ (1 : ℝ)) (x i)) := by rfl

/-- Pointwise evaluation formula for `mcHitEstimator`. -/
@[simp, grind =]
theorem mcHitEstimator_apply {n : ℕ} (T : ℝ) (X K : Set (StateSpace n))
    (f : ℝ → StateSpace n → StateSpace n) (s : ℕ) (x : ℕ → StateSpace n) :
    mcHitEstimator T X K f s x =
      (s : ℝ)⁻¹ * ∑ i ∈ Finset.range s,
        ({x₀ | hitsSet T X K f x₀}.indicator (fun _ ↦ (1 : ℝ)) (x i)) := by rfl

/-- For `1 ≤ s`, `mcHitEstimator` equals the real-valued measure of `{x₀ | hitsSet T X K f x₀}`
under `TauCeti.Probability.empiricalMeasure x (s - 1)`. -/
theorem mcHitEstimator_eq_empiricalMeasure {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X K : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hK : IsClosed K)
    {s : ℕ} (hs : 1 ≤ s) (x : ℕ → StateSpace n) :
    mcHitEstimator T X K f s x =
      ((TauCeti.Probability.empiricalMeasure x (s - 1) : Measure (StateSpace n))
        {x₀ | hitsSet T X K f x₀}).toReal := by
  have hH : MeasurableSet {x₀ | hitsSet T X K f x₀} :=
    measurableSet_setOf_hitsSet hT hX hf hK
  rw [TauCeti.Probability.empiricalMeasure_apply_toReal hH, Nat.sub_add_cancel hs,
    mcHitEstimator_apply]
  rfl

/-- **Strong Law of Large Numbers for Monte Carlo hitting estimation**: on the i.i.d. product
measure `Measure.infinitePi (fun _ ↦ μ₀)`, `mcHitEstimator` converges almost surely to
`μ₀.real {x₀ | hitsSet T X K f x₀}`. -/
theorem mcHitEstimator_tendsto_ae {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X K : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hK : IsClosed K)
    (μ₀ : Measure (StateSpace n)) [IsProbabilityMeasure μ₀] :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ μ₀),
      Tendsto (fun s ↦ mcHitEstimator T X K f s x) atTop
        (𝓝 (μ₀.real {x₀ | hitsSet T X K f x₀})) := by
  let H : Set (StateSpace n) := {x₀ | hitsSet T X K f x₀}
  have hH : MeasurableSet H := measurableSet_setOf_hitsSet hT hX hf hK
  let g : StateSpace n → ℝ := H.indicator (fun _ ↦ (1 : ℝ))
  have hg_int : Integrable g μ₀ := (integrable_indicator_iff hH).mpr integrableOn_const
  have hg_mean : ∫ y, g y ∂μ₀ = μ₀.real H := by
    rw [integral_indicator_const _ hH, smul_eq_mul, mul_one]
  have hslln := TauCeti.Probability.strong_law_ae_infinitePi μ₀ hg_int
  filter_upwards [hslln] with x hx
  simpa only [g, H, smul_eq_mul, hg_mean, mcHitEstimator_apply] using hx

/-- **Central Limit Theorem for Monte Carlo hitting estimation**:
on the i.i.d. product measure `Measure.infinitePi (fun _ ↦ μ₀)`, the normalized error
`√s * (mcHitEstimator T X K f s - μ₀.real H)` converges in distribution to `N(0, σ²)` with
asymptotic variance `σ² = ∫ (1_H(x₀) - μ₀.real H)^2 dμ₀(x₀)`. -/
theorem mcHitEstimator_clt {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X K : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hK : IsClosed K)
    (μ₀ : Measure (StateSpace n)) [IsProbabilityMeasure μ₀]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ}
    (hY : ProbabilityTheory.HasLaw Y
      (ProbabilityTheory.gaussianReal 0
        (∫ x₀, ({x | hitsSet T X K f x}.indicator (fun _ ↦ (1 : ℝ)) x₀ -
          μ₀.real {x | hitsSet T X K f x}) ^ 2 ∂μ₀).toNNReal) P') :
    TendstoInDistribution
      (fun (s : ℕ) (x : ℕ → StateSpace n) ↦
        Real.sqrt s * (mcHitEstimator T X K f s x - μ₀.real {x₀ | hitsSet T X K f x₀}))
      atTop Y (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ μ₀) P' := by
  let H : Set (StateSpace n) := {x₀ | hitsSet T X K f x₀}
  have hH : MeasurableSet H := measurableSet_setOf_hitsSet hT hX hf hK
  let g : StateSpace n → ℝ := H.indicator (fun _ ↦ (1 : ℝ))
  have hg_meas : Measurable g := measurable_const.indicator hH
  let P : Measure (ℕ → StateSpace n) := Measure.infinitePi fun _ : ℕ ↦ μ₀
  let Z : ℕ → (ℕ → StateSpace n) → ℝ := fun k x ↦ g (x k)
  have heval : ∀ k : ℕ, MeasurePreserving (fun x : ℕ → StateSpace n ↦ x k) P μ₀ :=
    fun k ↦ measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₀) k
  have hZ0_memLp : MemLp (Z 0) 2 P := by
    refine MemLp.of_bound (hg_meas.comp (measurable_pi_apply 0)).aestronglyMeasurable 1 ?_
    filter_upwards with x
    dsimp [Z, g]
    by_cases hx : x 0 ∈ H <;> simp [hx]
  have hZ_indep : ProbabilityTheory.iIndepFun Z P :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ₀)).comp
      (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hZ_ident : ∀ k : ℕ, ProbabilityTheory.IdentDistrib (Z k) (Z 0) P P :=
    fun k ↦ (μ₀.identDistrib_eval_infinitePi k 0).comp hg_meas
  have hmean_g : ∫ x₀, g x₀ ∂μ₀ = μ₀.real H := by
    rw [integral_indicator_const _ hH, smul_eq_mul, mul_one]
  have hmean_Z0 : (∫ x, Z 0 x ∂P) = μ₀.real H := by
    change ∫ x, g (x 0) ∂P = μ₀.real H
    rw [← integral_map (measurable_pi_apply 0).aemeasurable
      (by rw [(heval 0).map_eq]; exact hg_meas.aestronglyMeasurable), (heval 0).map_eq, hmean_g]
  have hvar_Z0 : ProbabilityTheory.variance (Z 0) P =
      ∫ x₀, (g x₀ - μ₀.real H) ^ 2 ∂μ₀ := by
    change ProbabilityTheory.variance (fun x ↦ g (x 0)) P = _
    rw [(heval 0).variance_fun_comp hg_meas.aemeasurable,
      ProbabilityTheory.variance_eq_integral hg_meas.aemeasurable, hmean_g]
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub
    (hvar_Z0 ▸ hY) hZ0_memLp hZ_indep hZ_ident
  have hfun : (fun (s : ℕ) (x : ℕ → StateSpace n) ↦
        (Real.sqrt s)⁻¹ * (∑ k ∈ Finset.range s, Z k x - s * ∫ y, Z 0 y ∂P)) =
      fun (s : ℕ) (x : ℕ → StateSpace n) ↦
        Real.sqrt s * (mcHitEstimator T X K f s x - μ₀.real H) := by
    ext s x
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
      have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
      have hsq : Real.sqrt s * Real.sqrt s = (s : ℝ) := Real.mul_self_sqrt hs_pos.le
      have h1 : (Real.sqrt s)⁻¹ = Real.sqrt s * (s : ℝ)⁻¹ :=
        calc (Real.sqrt s)⁻¹ = Real.sqrt s * (Real.sqrt s * Real.sqrt s)⁻¹ := by
              field_simp [hsq_pos.ne']
          _ = Real.sqrt s * (s : ℝ)⁻¹ := by rw [hsq]
      have h2 : (Real.sqrt s)⁻¹ * (s : ℝ) = Real.sqrt s :=
        calc (Real.sqrt s)⁻¹ * (s : ℝ) = (Real.sqrt s)⁻¹ * (Real.sqrt s * Real.sqrt s) := by
              rw [hsq]
          _ = Real.sqrt s := by field_simp [hsq_pos.ne']
      rw [mcHitEstimator_apply, hmean_Z0, mul_sub, mul_sub, ← mul_assoc, h2, h1, mul_assoc]
  exact hfun ▸ hclt

/-- **Appendix B Limitation 1**: any feasible initial distribution `μ₀` gives a hitting probability
bounded above by the worst-case hitting probability `worstCaseHittingProb`. -/
theorem hittingProb_le_worstCase_of_feasible {n : ℕ} {T : ℝ} {X X₀ K : Set (StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} {A : Finset (Fin n →₀ ℕ)}
    {b : (Fin n →₀ ℕ) → ℝ} {μ₀ : Measure (StateSpace n)}
    (hμ₀ : IsFeasibleInitMeasure X₀ A b μ₀) :
    μ₀.real {x₀ | hitsSet T X K f x₀} ≤ worstCaseHittingProb T X X₀ K f A b :=
  le_csSup (worstCaseHittingSet_bddAbove T X X₀ K f A b)
    (mem_worstCaseHittingSet_iff.mpr ⟨μ₀, hμ₀, rfl⟩)

/-- **Appendix B Limitation 2 (finite-sample non-certification)**: whenever `0 < p < 1` for
`p := μ₀.real H`, for every sample size `s ≥ 1` and every `0 < ε < p` (resp. `0 < ε < 1 - p`),
the finite-sample error `|mcHitEstimator - p| > ε` occurs with strictly positive probability. -/
theorem mcHitEstimator_pos_prob_deviation {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X K : Set (StateSpace n)} (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hK : IsClosed K)
    {μ₀ : Measure (StateSpace n)} [IsProbabilityMeasure μ₀] {s : ℕ} (hs : 1 ≤ s)
    (hp0 : 0 < μ₀.real {x₀ | hitsSet T X K f x₀})
    (hp1 : μ₀.real {x₀ | hitsSet T X K f x₀} < 1) :
    let H := {x₀ | hitsSet T X K f x₀}
    let p := μ₀.real H
    (∀ ε, 0 < ε → ε < p →
      0 < (Measure.infinitePi fun _ : ℕ ↦ μ₀)
        {x | ε < |mcHitEstimator T X K f s x - p|}) ∧
    (∀ ε, 0 < ε → ε < 1 - p →
      0 < (Measure.infinitePi fun _ : ℕ ↦ μ₀)
        {x | ε < |mcHitEstimator T X K f s x - p|}) := by
  intro H p
  have hH : MeasurableSet H := measurableSet_setOf_hitsSet hT hX hf hK
  let P : Measure (ℕ → StateSpace n) := Measure.infinitePi fun _ : ℕ ↦ μ₀
  refine ⟨fun ε _ hεp ↦ ?_, fun ε _ hεq ↦ ?_⟩
  · let C₀ : Set (ℕ → StateSpace n) := Set.pi (Finset.range s : Set ℕ) (fun _ ↦ Hᶜ)
    have hC₀_meas : P C₀ = (μ₀ Hᶜ) ^ s := by
      rw [Measure.infinitePi_pi (fun _ : ℕ ↦ μ₀) (fun _ _ ↦ hH.compl), Finset.prod_const,
        Finset.card_range]
    have hHc_pos : 0 < μ₀ Hᶜ := by
      have hreal : (μ₀ Hᶜ).toReal = 1 - p := by
        simpa [p, Measure.real] using measureReal_compl (μ := μ₀) hH
      exact pos_iff_ne_zero.mpr fun hz ↦ by rw [hz, ENNReal.toReal_zero] at hreal; linarith
    have hC₀_sub : C₀ ⊆ {x | ε < |mcHitEstimator T X K f s x - p|} := fun x hx ↦ by
      have hsum0 : ∑ i ∈ Finset.range s, H.indicator (fun _ ↦ (1 : ℝ)) (x i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ indicator_of_notMem (hx i (Finset.mem_coe.mpr hi)) _
      change ε < |mcHitEstimator T X K f s x - p|
      rw [mcHitEstimator_apply, hsum0, mul_zero, zero_sub, abs_neg, abs_of_pos hp0]
      exact hεp
    exact ((ENNReal.pow_pos hHc_pos s).trans_eq hC₀_meas.symm).trans_le (measure_mono hC₀_sub)
  · let C₁ : Set (ℕ → StateSpace n) := Set.pi (Finset.range s : Set ℕ) (fun _ ↦ H)
    have hC₁_meas : P C₁ = (μ₀ H) ^ s := by
      rw [Measure.infinitePi_pi (fun _ : ℕ ↦ μ₀) (fun _ _ ↦ hH), Finset.prod_const,
        Finset.card_range]
    have hH_pos : 0 < μ₀ H := pos_iff_ne_zero.mpr fun hz ↦ by
      have : p = 0 := by simp [p, Measure.real, hz]
      linarith
    have hC₁_sub : C₁ ⊆ {x | ε < |mcHitEstimator T X K f s x - p|} := fun x hx ↦ by
      have hsum1 : ∑ i ∈ Finset.range s, H.indicator (fun _ ↦ (1 : ℝ)) (x i) = (s : ℝ) := by
        calc ∑ i ∈ Finset.range s, H.indicator (fun _ ↦ (1 : ℝ)) (x i)
            = ∑ _i ∈ Finset.range s, (1 : ℝ) :=
              Finset.sum_congr rfl fun i hi ↦ indicator_of_mem (hx i (Finset.mem_coe.mpr hi)) _
          _ = (s : ℝ) := by simp
      have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      change ε < |mcHitEstimator T X K f s x - p|
      rw [mcHitEstimator_apply, hsum1, inv_mul_cancel₀ hs_ne, abs_of_pos (sub_pos.mpr hp1)]
      exact hεq
    exact ((ENNReal.pow_pos hH_pos s).trans_eq hC₁_meas.symm).trans_le (measure_mono hC₁_sub)

/-! ### 2. Fixed-Time Counterexample for Theorem 3 -/

/-- Counterexample showing strict separation between the single-time supremum
`worstCaseFixedTimeProb` of Problem 1 and `measureProgramOpt` /
`worstCaseHittingProb`: for `ẋ = 1` on `[0, 1]` with `X = [-1, 2]`,
`X₀ = [-1, 0]`, `K = [0, 1/4]`, and moments `E[x] = -1/2`, `E[x^2] = 1/2`, every feasible
`μ₀` concentrates symmetrically on `{-1, 0}`, so `worstCaseFixedTimeProb = 1 / 2` while
`worstCaseHittingProb = measureProgramOpt = functionalProgramOpt = 1`. -/
theorem noGap_fixedTime_counterexample :
    let T : ℝ := 1
    let X : Set (StateSpace 1) := {x | x.ofLp 0 ∈ Icc (-1) 2}
    let X₀ : Set (StateSpace 1) := {x | x.ofLp 0 ∈ Icc (-1) 0}
    let K : Set (StateSpace 1) := {x | x.ofLp 0 ∈ Icc 0 (1 / 4)}
    let f : ℝ → StateSpace 1 → StateSpace 1 := fun _ _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
    let A : Finset (Fin 1 →₀ ℕ) := {Finsupp.single 0 1, Finsupp.single 0 2}
    let b : (Fin 1 →₀ ℕ) → ℝ := fun α ↦
      if α = Finsupp.single 0 1 then (-1 / 2 : ℝ)
      else if α = Finsupp.single 0 2 then (1 / 2 : ℝ) else 0
    (0 ≤ T ∧ IsCompact X ∧ IsCompact X₀ ∧ X₀ ⊆ X ∧ IsCompact K ∧ K ⊆ X ∧
        IsSmoothOn (Icc 0 T ×ˢ X) f ∧ IsInvariantOn T X X₀ f) ∧
      (measureProgramSet T X X₀ K f A b).Nonempty ∧
      worstCaseFixedTimeProb T X X₀ K f A b = 1 / 2 ∧
      worstCaseHittingProb T X X₀ K f A b = 1 ∧
      measureProgramOpt T X X₀ K f A b = 1 ∧
      functionalProgramOpt T X X₀ K f A b = 1 ∧
      worstCaseFixedTimeProb T X X₀ K f A b < measureProgramOpt T X X₀ K f A b := by
  intro T X X₀ K f A b
  let to1 : ℝ → StateSpace 1 := fun r ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ r
  have hto1_cont : Continuous to1 :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ continuous_id)
  have hIcc_cpt : ∀ a c : ℝ, IsCompact {x : StateSpace 1 | x.ofLp 0 ∈ Icc a c} := fun a c ↦ by
    have heq : {x : StateSpace 1 | x.ofLp 0 ∈ Icc a c} = to1 '' Icc a c := by
      ext x
      exact ⟨fun hx ↦ ⟨x.ofLp 0, hx, by ext i; fin_cases i; rfl⟩, fun ⟨_, hr, h⟩ ↦ h ▸ hr⟩
    rw [heq]; exact isCompact_Icc.image hto1_cont
  have hX_cpt : IsCompact X := hIcc_cpt (-1) 2
  have hX₀_cpt : IsCompact X₀ := hIcc_cpt (-1) 0
  have hK_cpt : IsCompact K := hIcc_cpt 0 (1 / 4)
  have hX₀X : X₀ ⊆ X := fun _ hx ↦ ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hKX : K ⊆ X := fun _ hx ↦ ⟨by linarith [hx.1], hx.2.trans (by norm_num)⟩
  have hf_sm : IsSmoothOn (Icc 0 T ×ˢ X) f :=
    ⟨Set.univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  have htraj_all : ∀ x₀ ∈ X₀, IsTrajectoryOn T X f x₀ (fun t ↦ x₀ + to1 t) := fun x₀ hx₀ ↦
    ⟨continuousOn_const.add hto1_cont.continuousOn, by ext i; fin_cases i; simp [to1],
      fun t ht ↦ by
        have hval : (x₀ + to1 t).ofLp 0 = x₀.ofLp 0 + t := rfl
        change x₀.ofLp 0 + t ∈ Icc (-1) 2
        exact ⟨by linarith [hx₀.1, ht.1], by linarith [hx₀.2, ht.2]⟩,
      fun t _ ↦ by
        have hd : HasDerivAt (fun s ↦ x₀ + s • to1 1) (f t (x₀ + to1 t)) t :=
          (((hasDerivAt_id t).smul_const (to1 1)).const_add x₀).congr_deriv (by rw [one_smul])
        refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).hasDerivWithinAt
        ext i; simp [to1]⟩
  have hinv : IsInvariantOn T X X₀ f := fun x₀ hx₀ ↦ ⟨fun t ↦ x₀ + to1 t, htraj_all x₀ hx₀⟩
  have htraj_eq : ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, trajectory T X f x₀ t = x₀ + to1 t :=
    fun x₀ hx₀ t ht ↦ trajectory_eq_of_isTrajectoryOn zero_le_one hX_cpt hf_sm
      (htraj_all x₀ hx₀) ht
  let xZ : StateSpace 1 := 0
  let xM : StateSpace 1 := to1 (-1)
  have hxZ_mem : xZ ∈ X₀ := by simp [X₀, xZ]
  have hxM_mem : xM ∈ X₀ := by simp [X₀, xM, to1]
  have hxZM_ne : xZ ≠ xM := fun h ↦ by
    have := congrArg (fun x : StateSpace 1 ↦ x.ofLp 0) h; norm_num [xZ, xM, to1] at this
  let w : ℝ≥0 := 1 / 2
  let μ₀w : Measure (StateSpace 1) := w • Measure.dirac xZ + w • Measure.dirac xM
  have hw_coe : (w : ℝ≥0∞) = 2⁻¹ := by simp [w, one_div, ENNReal.coe_inv]
  have hw_univ : μ₀w Set.univ = 1 := by
    simp only [μ₀w, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, ENNReal.smul_def,
      hw_coe, ENNReal.inv_two_add_inv_two]
  have hμ₀w_supp : SupportedOn X₀ μ₀w :=
    ((supportedOn_dirac hxZ_mem).smul w).add ((supportedOn_dirac hxM_mem).smul w)
  have hα_ne : Finsupp.single (0 : Fin 1) 1 ≠ Finsupp.single (0 : Fin 1) 2 := fun h ↦ by
    have := DFunLike.congr_fun h 0; norm_num at this
  have hμ₀w_feas : IsFeasibleInitMeasure X₀ A b μ₀w := by
    refine ⟨hμ₀w_supp, hw_univ, fun α hα ↦ ?_⟩
    have hint : ∀ g : StateSpace 1 → ℝ,
        ∫ x, g x ∂μ₀w = (1 / 2 : ℝ) * g xZ + (1 / 2 : ℝ) * g xM := fun g ↦ by
      have hz : Integrable g (w • Measure.dirac xZ) := by
        rw [ENNReal.smul_def]
        exact (integrable_dirac (by simp : ‖g xZ‖ₑ < ⊤)).smul_measure ENNReal.coe_ne_top
      have hm : Integrable g (w • Measure.dirac xM) := by
        rw [ENNReal.smul_def]
        exact (integrable_dirac (by simp : ‖g xM‖ₑ < ⊤)).smul_measure ENNReal.coe_ne_top
      rw [integral_add_measure hz hm, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
        integral_dirac, integral_dirac]
      simp [w, NNReal.smul_def]
    rw [hint]
    rcases Finset.mem_insert.mp hα with rfl | hα2
    · simp [b, spaceMonomial_apply, xZ, xM, to1]; norm_num
    · rw [Finset.mem_singleton] at hα2; subst hα2
      simp [b, hα_ne.symm, spaceMonomial_apply, xZ, xM, to1]
  have hhits_all : ∀ x₀ ∈ X₀, hitsSet T X K f x₀ := fun x₀ hx₀ ↦ by
    refine ⟨-(x₀.ofLp 0), ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩, ?_⟩
    rw [htraj_eq x₀ hx₀ _ ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩]; simp [K, to1]
  have hhit_one : μ₀w.real {x₀ | hitsSet T X K f x₀} = 1 := by
    rw [hμ₀w_supp.measureReal_eq_univ_of_subset
      (fun x₀ hx₀ ↦ Set.mem_ofPred_eq.mpr (hhits_all x₀ hx₀))]
    simp [Measure.real, hw_univ]
  have hmeas_ne : (measureProgramSet T X X₀ K f A b).Nonempty :=
    (measureProgramSet_nonempty_iff_worstCaseHittingSet_nonempty zero_le_one hX_cpt hf_sm
      hinv hK_cpt.isClosed).mpr ⟨1, ⟨μ₀w, hμ₀w_feas, hhit_one.symm⟩⟩
  have hhit_opt : worstCaseHittingProb T X X₀ K f A b = 1 :=
    le_antisymm (worstCaseHittingProb_le_one T X X₀ K f A b)
      (le_csSup (worstCaseHittingSet_bddAbove T X X₀ K f A b) ⟨μ₀w, hμ₀w_feas, hhit_one.symm⟩)
  have hmeas_opt : measureProgramOpt T X X₀ K f A b = 1 :=
    (measureProgramOpt_eq_worstCaseHittingProb zero_le_one hX_cpt hX₀_cpt hK_cpt hf_sm hinv
      hmeas_ne).trans hhit_opt
  have hfunc_opt : functionalProgramOpt T X X₀ K f A b = 1 :=
    (functionalProgramOpt_eq_worstCaseHittingProb zero_le_one hX_cpt hX₀_cpt hK_cpt hKX hf_sm hinv
      hmeas_ne).trans hhit_opt
  have hfixed_ge : 1 / 2 ≤ worstCaseFixedTimeProb T X X₀ K f A b := by
    refine le_csSup (worstCaseFixedTimeSet_bddAbove T X X₀ K f A b)
      ⟨μ₀w, 0, hμ₀w_feas, ⟨le_rfl, zero_le_one⟩, ?_⟩
    have heq_set : {x₀ | trajectory T X f x₀ 0 ∈ K} = K := by ext x₀; simp [trajectory_init]
    have hK_meas : MeasurableSet K := hK_cpt.isClosed.measurableSet
    have hxZ_K : xZ ∈ K := by simp [K, xZ]
    have hxM_K : xM ∉ K := by simp [K, xM, to1]
    rw [heq_set, Measure.real_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ hK_meas, Measure.dirac_apply' _ hK_meas]
    simp [ENNReal.smul_def, w, hxZ_K, hxM_K]
  have hfixed_le : worstCaseFixedTimeProb T X X₀ K f A b ≤ 1 / 2 := by
    refine Real.sSup_le (fun p hp ↦ ?_) (by norm_num)
    obtain ⟨μ₀, τ, hμ₀, hτ, rfl⟩ := hp
    have : IsProbabilityMeasure μ₀ := hμ₀.isProbabilityMeasure
    have hμ₀_X₀ : SupportedOn X₀ μ₀ := hμ₀.1
    let g1 : StateSpace 1 → ℝ := fun x ↦ x.ofLp 0
    let g2 : StateSpace 1 → ℝ := fun x ↦ x.ofLp 0 ^ 2
    have hg1_int : Integrable g1 μ₀ :=
      hμ₀_X₀.integrable_of_continuousOn hX₀_cpt (EuclideanSpace.proj 0).continuous.continuousOn
    have hg2_int : Integrable g2 μ₀ :=
      hμ₀_X₀.integrable_of_continuousOn hX₀_cpt
        ((EuclideanSpace.proj 0).continuous.pow 2).continuousOn
    have hm1 : ∫ x, g1 x ∂μ₀ = -1 / 2 := by
      rw [show g1 = spaceMonomial (Finsupp.single 0 1) from by
        ext x; simp [g1, spaceMonomial_apply], hμ₀.2.2 _ (Finset.mem_insert_self _ _)]
      simp [b]
    have hm2 : ∫ x, g2 x ∂μ₀ = 1 / 2 := by
      rw [show g2 = spaceMonomial (Finsupp.single 0 2) from by
          ext x; simp [g2, spaceMonomial_apply],
        hμ₀.2.2 _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
      simp [b, hα_ne.symm]
    have hzero : ∫ x, -(g2 x + g1 x) ∂μ₀ = 0 := by
      rw [integral_neg, integral_add hg2_int hg1_int, hm2, hm1]; norm_num
    have hnonneg : ∀ᵐ x ∂μ₀, 0 ≤ -(g2 x + g1 x) := by
      filter_upwards [ae_iff.mpr hμ₀_X₀.compl_eq_zero] with x hx
      dsimp [g1, g2]; nlinarith [hx.1, hx.2]
    have hae_pair : ∀ᵐ x ∂μ₀, x ∈ ({xZ, xM} : Set (StateSpace 1)) := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnonneg
        (hg2_int.add hg1_int).neg).mp hzero] with x hx
      have hfac : x.ofLp 0 * (x.ofLp 0 + 1) = 0 := by dsimp [g1, g2] at hx; linarith
      rcases mul_eq_zero.mp hfac with h0 | h1
      · left; ext i; fin_cases i; exact h0
      · right; ext i; fin_cases i; simp [xM, to1]; linarith
    have hcompl_zero : μ₀ ({xZ, xM} : Set (StateSpace 1))ᶜ = 0 := ae_iff.mp hae_pair
    have hxM_meas : MeasurableSet ({xM} : Set (StateSpace 1)) := measurableSet_singleton xM
    have hcomp_ind : g1 =ᵐ[μ₀] ({xM} : Set (StateSpace 1)).indicator (fun _ ↦ (-1 : ℝ)) := by
      filter_upwards [hae_pair] with x hx
      rcases hx with rfl | rfl <;> simp [g1, xZ, xM, to1, hxZM_ne]
    have hxM_real : μ₀.real {xM} = 1 / 2 := by
      have hind := integral_congr_ae hcomp_ind
      rw [hm1, integral_indicator_const _ hxM_meas, smul_eq_mul, mul_neg, mul_one] at hind
      linarith
    have hxZ_real : μ₀.real {xZ} = 1 / 2 := by
      have hdisj : Disjoint ({xZ} : Set (StateSpace 1)) {xM} := Set.disjoint_singleton.mpr hxZM_ne
      have hsupp_pair : SupportedOn ({xZ, xM} : Set (StateSpace 1)) μ₀ :=
        ⟨inferInstance, hcompl_zero⟩
      have hsum : μ₀.real {xZ} + μ₀.real {xM} = 1 := by
        rw [← measureReal_union hdisj hxM_meas,
          show ({xZ} ∪ {xM} : Set (StateSpace 1)) = {xZ, xM} from rfl,
          hsupp_pair.measureReal_self]
        simp [Measure.real, measure_univ]
      linarith
    let S : Set (StateSpace 1) := {x₀ | trajectory T X f x₀ τ ∈ K}
    have hle_of_sub : ∀ A' : Set (StateSpace 1), S ∩ {xZ, xM} ⊆ A' → μ₀.real S ≤ μ₀.real A' :=
      fun A' hA' ↦ ENNReal.toReal_mono (measure_ne_top μ₀ A') <| by
        calc μ₀ S ≤ μ₀ (A' ∪ ({xZ, xM} : Set (StateSpace 1))ᶜ) := measure_mono fun x hx ↦
              if hxm : x ∈ ({xZ, xM} : Set (StateSpace 1)) then Or.inl (hA' ⟨hx, hxm⟩)
              else Or.inr hxm
          _ ≤ μ₀ A' + μ₀ ({xZ, xM} : Set (StateSpace 1))ᶜ := measure_union_le _ _
          _ = μ₀ A' := by rw [hcompl_zero, add_zero]
    by_cases hZ : xZ ∈ S
    · have hM : xM ∉ S := fun hM ↦ by
        have h1 : (trajectory T X f xZ τ).ofLp 0 ∈ Icc 0 (1 / 4) := hZ
        have h2 : (trajectory T X f xM τ).ofLp 0 ∈ Icc 0 (1 / 4) := hM
        rw [htraj_eq xZ hxZ_mem τ hτ] at h1; rw [htraj_eq xM hxM_mem τ hτ] at h2
        simp only [PiLp.add_apply, xZ, xM, to1, zero_add] at h1 h2; linarith [h1.2, h2.1]
      exact (hle_of_sub {xZ} fun x ⟨hxS, hx⟩ ↦
        hx.elim (fun h ↦ h) (fun h ↦ absurd (h ▸ hxS) hM)).trans_eq hxZ_real
    · exact (hle_of_sub {xM} fun x ⟨hxS, hx⟩ ↦
        hx.elim (fun h ↦ absurd (h ▸ hxS) hZ) (fun h ↦ h)).trans_eq hxM_real
  refine ⟨⟨zero_le_one, hX_cpt, hX₀_cpt, hX₀X, hK_cpt, hKX, hf_sm, hinv⟩, hmeas_ne,
    le_antisymm hfixed_le hfixed_ge, hhit_opt, hmeas_opt, hfunc_opt, by
    rw [le_antisymm hfixed_le hfixed_ge, hmeas_opt]; norm_num⟩

/-! ### 3. Section 6.2 Case 3: Time-Pseudomoment Convergence -/

/-- Convergence of the first-order time pseudomoment `∫ z, z.1 ∂μ_T d → tStar` when `μ_T d`
supported on `[0, T] × X` converges weakly to `(Measure.dirac tStar).prod ν`. -/
theorem tendsto_timePseudomoment_dirac_prod {n : ℕ} {T tStar : ℝ} (hT : 0 ≤ T)
    {X : Set (StateSpace n)} (hX : IsCompact X) (htStar : tStar ∈ Icc 0 T)
    {ν : Measure (StateSpace n)} [IsProbabilityMeasure ν] (hν : SupportedOn X ν)
    {μ_T : ℕ → Measure (ℝ × StateSpace n)}
    (hμT : ∀ d, SupportedOn (Icc 0 T ×ˢ X) (μ_T d))
    (htend : ∀ g : (ℝ × StateSpace n) →ᵇ ℝ,
      Tendsto (fun d ↦ ∫ z, g z ∂μ_T d) atTop
        (𝓝 (∫ z, g z ∂((Measure.dirac tStar).prod ν)))) :
    Tendsto (fun d ↦ ∫ z, z.1 ∂μ_T d) atTop (𝓝 tStar) := by
  let gFun : ℝ × StateSpace n → ℝ := fun z ↦ max 0 (min T z.1)
  let g : (ℝ × StateSpace n) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup gFun
    (continuous_const.max (continuous_const.min continuous_fst)) T fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]; exact max_le hT (min_le_left _ _)
  have hprod_supp : SupportedOn (Icc 0 T ×ˢ X) ((Measure.dirac tStar).prod ν) :=
    supportedOn_prod (supportedOn_dirac htStar) hν
  have hfst_int : Integrable (Prod.fst : ℝ × StateSpace n → ℝ) ((Measure.dirac tStar).prod ν) :=
    hprod_supp.integrable_of_continuousOn (isCompact_Icc.prod hX) continuous_fst.continuousOn
  have hlim_eq : ∫ z, g z ∂((Measure.dirac tStar).prod ν) = tStar := by
    have hcongr : ∫ z, g z ∂((Measure.dirac tStar).prod ν) =
        ∫ z, z.1 ∂((Measure.dirac tStar).prod ν) := integral_congr_ae <| by
      filter_upwards [ae_iff.mpr hprod_supp.compl_eq_zero] with z hz
      simp [g, gFun, min_eq_right hz.1.2, max_eq_right hz.1.1]
    rw [hcongr, integral_prod _ hfst_int]; simp
  have hseq_eq : ∀ d, ∫ z, g z ∂μ_T d = ∫ z, z.1 ∂μ_T d := fun d ↦ integral_congr_ae <| by
    filter_upwards [ae_iff.mpr (hμT d).compl_eq_zero] with z hz
    simp [g, gFun, min_eq_right hz.1.2, max_eq_right hz.1.1]
  simpa only [hlim_eq, hseq_eq] using htend g

/-! ### 4. Moment-Program Degree-Index Counterexample (`\eqref{seq:liouv-moment}`) -/

private lemma polyLieDeriv_one_counter {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ) :
    polyLieDeriv fPoly (1 : MvPolynomial (Fin (n + 1)) ℝ) = 0 := by
  simp [polyLieDeriv_def, polyPartialTime_def, polyPartialSpace_def]

private lemma polyLieDeriv_add_counter {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ)
    (p q : MvPolynomial (Fin (n + 1)) ℝ) :
    polyLieDeriv fPoly (p + q) = polyLieDeriv fPoly p + polyLieDeriv fPoly q := by
  simp only [polyLieDeriv_def, polyPartialTime_def, polyPartialSpace_def, map_add, add_mul,
    Finset.sum_add_distrib]; ring

private lemma polyLieDeriv_smul_counter {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ)
    (c : ℝ) (p : MvPolynomial (Fin (n + 1)) ℝ) :
    polyLieDeriv fPoly (c • p) = c • polyLieDeriv fPoly p := by
  simp only [polyLieDeriv_def, polyPartialTime_def, polyPartialSpace_def, Derivation.map_smul,
    smul_mul_assoc, Finset.smul_sum, smul_add]

/-- Degree-index counterexample for `\eqref{seq:liouv-moment}` (`2d - d^\circ f`): on the 1D
polynomial system `ẋ = -x` over `T = [0, 1]`, `X = [-1, 1]`, `X₀ = {0}`, `K = {-1, 1}`, at
relaxation order `d = 1`, `sosProgramOpt 1 ≤ 0`, yet enforcing weak Liouville only for test
polynomials `v` with `v.totalDegree ≤ 2 * 1 - 1 = 1` (instead of
`v.totalDegree ≤ 2 * d ∧ (polyLieDeriv fPoly v).totalDegree ≤ 2 * d`) permits feasible
degree-1 PSD Riesz functionals `(L₀, L_occ, L_T, L_a)` with `L_a 1 = 1 > 0`. -/
theorem momentLiouv_degree_counterexample :
    let fPoly : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ -MvPolynomial.X 0
    let X_gens : Fin 1 → MvPolynomial (Fin 1) ℝ := ![1 - MvPolynomial.X 0 ^ 2]
    let K_gens : Fin 2 → MvPolynomial (Fin 1) ℝ :=
      ![MvPolynomial.X 0 ^ 2 - 1, 1 - MvPolynomial.X 0 ^ 2]
    let X₀_gens : Fin 1 → MvPolynomial (Fin 1) ℝ := ![-(MvPolynomial.X 0 ^ 2)]
    let T_gens : Fin 2 → MvPolynomial (Fin 1) ℝ := ![MvPolynomial.X 0, 1 - MvPolynomial.X 0]
    let A : Finset (Fin 1 →₀ ℕ) := ∅
    let b : (Fin 1 →₀ ℕ) → ℝ := 0
    sosProgramOpt 1 T_gens X_gens X₀_gens K_gens fPoly A b ≤ 0 ∧
      ∃ (L₀ : MvPolynomial (Fin 1) ℝ →ₗ[ℝ] ℝ)
        (L_occ : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
        (L_T : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
        (L_a : MvPolynomial (Fin 1) ℝ →ₗ[ℝ] ℝ),
        L₀ 1 = 1 ∧ (∀ α ∈ A, L₀ (MvPolynomial.monomial α 1) = b α) ∧
          (∀ v : MvPolynomial (Fin 2) ℝ, v.totalDegree ≤ 2 * 1 - 1 →
            L_T v - L₀ (evalTimeZeroPoly 1 v) - L_occ (polyLieDeriv fPoly v) = 0) ∧
          MvPolynomial.IsMomentPSD 1 L₀ ∧ MvPolynomial.IsMomentPSD 1 L_occ ∧
          MvPolynomial.IsMomentPSD 1 L_T ∧ MvPolynomial.IsMomentPSD 1 L_a ∧
          MvPolynomial.IsMomentPSD 1 (L_T.comp (liftSpacePoly 1).toLinearMap - L_a) ∧
          (∀ j : Fin 1, MvPolynomial.IsLocalizingPSD 1 (X₀_gens j) L₀) ∧
          (∀ j : Fin 2, MvPolynomial.IsLocalizingPSD 1 (K_gens j) L_a) ∧
          (∀ j : Fin 2, MvPolynomial.IsLocalizingPSD 1 (liftTimePoly 1 (T_gens j)) L_T) ∧
          (∀ j : Fin 1, MvPolynomial.IsLocalizingPSD 1 (liftSpacePoly 1 (X_gens j)) L_T) ∧
          (∀ j : Fin 2, MvPolynomial.IsLocalizingPSD 1 (liftTimePoly 1 (T_gens j)) L_occ) ∧
          (∀ j : Fin 1, MvPolynomial.IsLocalizingPSD 1 (liftSpacePoly 1 (X_gens j)) L_occ) ∧
          (∀ j : Fin 1, MvPolynomial.IsLocalizingPSD 1 (X_gens j)
            (L_T.comp (liftSpacePoly 1).toLinearMap - L_a)) ∧
          L_a 1 = 1 := by
  intro fPoly X_gens K_gens X₀_gens T_gens A b
  have h0_cast : (0 : Fin 2) = Fin.castSucc 0 := rfl
  have h1_last : (1 : Fin 2) = Fin.last 1 := rfl
  refine ⟨?_, ?_⟩
  · let x : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
    let w : MvPolynomial (Fin 2) ℝ := x ^ 2
    have hK_qm : MvPolynomial.MemTruncatedQuadraticModule (2 * 1)
        (xtGenerators T_gens K_gens) (w - 1) := by
      refine ⟨0, fun j ↦ if j = Sum.inr 0 then 1 else 0,
        MvPolynomial.isSumOfSquaresOfDegree_zero _, fun j ↦ ?_, ?_⟩
      · dsimp only
        split_ifs with hj
        · refine ⟨1, fun _ ↦ 1, fun _ ↦ ?_, by simp⟩
          subst hj
          have hdeg : (xtGenerators T_gens K_gens (Sum.inr 0)).totalDegree ≤ 2 := by
            simp only [xtGenerators_inr, liftSpacePoly_def, K_gens, Matrix.cons_val_zero]
            refine (MvPolynomial.totalDegree_rename_le _ _).trans ?_
            rw [sub_eq_add_neg]
            refine (MvPolynomial.totalDegree_add _ _).trans (max_le
              ((MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X]))
              (by rw [← map_one MvPolynomial.C, ← map_neg MvPolynomial.C,
                MvPolynomial.totalDegree_C]; norm_num))
          simpa using hdeg
        · exact ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp⟩
      · have hgen : xtGenerators T_gens K_gens (Sum.inr 0) = w - 1 := by
          simp [xtGenerators_inr, liftSpacePoly_def, K_gens, w, x]
        simp [hgen]
    have hX_qm : MvPolynomial.MemTruncatedQuadraticModule (2 * 1)
        (xtGenerators T_gens X_gens) w :=
      ⟨w, fun _ ↦ 0, ⟨1, fun _ ↦ x, fun _ ↦ by simp [x, MvPolynomial.totalDegree_X],
        by simp [w]⟩, fun _ ↦ ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp⟩, by simp⟩
    have hlie_eq : -polyLieDeriv fPoly w = (MvPolynomial.C (Real.sqrt 2) * x) ^ 2 := by
      have hlie : polyLieDeriv fPoly w = -2 * x ^ 2 := by
        have hp1 : MvPolynomial.pderiv (Fin.last 1) (x ^ 2) = 0 := by
          rw [MvPolynomial.pderiv_pow,
            MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ Fin.last 1), mul_zero]
        have hp0 : MvPolynomial.pderiv (Fin.castSucc 0) (x ^ 2) = 2 * x := by
          rw [MvPolynomial.pderiv_pow]; simp [x, Fin.castSucc]
        simp only [polyLieDeriv_def, polyPartialTime_def, polyPartialSpace_def, Fin.sum_univ_one,
          w, hp1, hp0, fPoly, zero_add]; ring
      rw [hlie, mul_pow, ← MvPolynomial.C_pow, Real.sq_sqrt (by norm_num), map_ofNat]; ring
    have hlie_qm : MvPolynomial.MemTruncatedQuadraticModule (2 * 1)
        (xtGenerators T_gens X_gens) (-polyLieDeriv fPoly w) := by
      rw [hlie_eq]
      refine ⟨(MvPolynomial.C (Real.sqrt 2) * x) ^ 2, fun _ ↦ 0,
        ⟨1, fun _ ↦ MvPolynomial.C (Real.sqrt 2) * x, fun _ ↦ ?_, by simp⟩,
        fun _ ↦ ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp⟩, by simp⟩
      exact Nat.mul_le_mul_left 2
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp [x, MvPolynomial.totalDegree_X]))
    have hx0 : evalTimeZeroPoly 1 x = MvPolynomial.X 0 := by
      dsimp only [x]
      rw [evalTimeZeroPoly_def, h0_cast, MvPolynomial.aeval_X, Fin.lastCases_castSucc]
    have hinit_eq : -evalTimeZeroPoly 1 w - MvPolynomial.C (0 : ℝ) -
        ∑ α ∈ A, MvPolynomial.C ((0 : (Fin 1 →₀ ℕ) → ℝ) α) * MvPolynomial.monomial α 1 =
        X₀_gens 0 := by simp [A, w, hx0, X₀_gens]
    have hinit_qm : MvPolynomial.MemTruncatedQuadraticModule (2 * 1) X₀_gens
        (-evalTimeZeroPoly 1 w - MvPolynomial.C (0 : ℝ) -
          ∑ α ∈ A, MvPolynomial.C ((0 : (Fin 1 →₀ ℕ) → ℝ) α) * MvPolynomial.monomial α 1) := by
      rw [hinit_eq]
      refine ⟨0, fun _ ↦ 1, MvPolynomial.isSumOfSquaresOfDegree_zero _, fun j ↦ ?_, by simp⟩
      fin_cases j
      refine ⟨1, fun _ ↦ 1, fun _ ↦ ?_, by simp⟩
      have hdeg : (X₀_gens 0).totalDegree ≤ 2 := by
        simp only [X₀_gens, Matrix.cons_val_fin_one]
        rw [show -(MvPolynomial.X (0 : Fin 1) ^ 2) =
          MvPolynomial.C (-1 : ℝ) * MvPolynomial.X 0 ^ 2 by simp]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
      simpa using hdeg
    have h0_mem : (0 : ℝ) ∈ sosProgramSet 1 T_gens X_gens X₀_gens K_gens fPoly A b :=
      (mem_sosProgramSet_iff 1 T_gens X_gens X₀_gens K_gens fPoly A b).mpr
        ⟨w, 0, 0, (isSOSProgramFeasible_iff 1 T_gens X_gens X₀_gens K_gens fPoly A w 0 0).mpr
          ⟨hK_qm, hX_qm, hlie_qm, hinit_qm⟩, by simp [A]⟩
    rw [sosProgramOpt_def]
    by_cases hbdd : BddBelow (sosProgramSet 1 T_gens X_gens X₀_gens K_gens fPoly A b)
    · exact csInf_le hbdd h0_mem
    · rw [Real.sInf_of_not_bddBelow hbdd]
  · let pt0 : Fin 1 → ℝ := 0
    let pt1 : Fin 1 → ℝ := fun _ ↦ 1
    let ptOcc : Fin 2 → ℝ := Fin.snoc (fun _ : Fin 1 ↦ (-1 : ℝ)) 0
    let ptT : Fin 2 → ℝ := Fin.snoc (fun _ : Fin 1 ↦ (1 : ℝ)) 1
    let L₀ : MvPolynomial (Fin 1) ℝ →ₗ[ℝ] ℝ := (MvPolynomial.aeval pt0).toLinearMap
    let L_occ : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ := (MvPolynomial.aeval ptOcc).toLinearMap
    let L_T : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ := (MvPolynomial.aeval ptT).toLinearMap
    let L_a : MvPolynomial (Fin 1) ℝ →ₗ[ℝ] ℝ := (MvPolynomial.aeval pt1).toLinearMap
    have hdom_zero : L_T.comp (liftSpacePoly 1).toLinearMap - L_a = 0 := by
      ext p
      simp only [LinearMap.zero_apply, LinearMap.sub_apply, LinearMap.coe_comp,
        Function.comp_apply, AlgHom.toLinearMap_apply, liftSpacePoly_def, L_T, L_a,
        MvPolynomial.aeval_rename]
      rw [show ptT ∘ Fin.castSucc = pt1 from funext fun i ↦ by fin_cases i; simp [ptT, pt1],
        sub_self]
    have hpsd_eval : ∀ {k : ℕ} (z : Fin k → ℝ),
        MvPolynomial.IsMomentPSD 1 (MvPolynomial.aeval z).toLinearMap := fun z q _ ↦ by
      simp [sq_nonneg]
    have hloc_eval : ∀ {k : ℕ} (z : Fin k → ℝ) (g : MvPolynomial (Fin k) ℝ),
        0 ≤ MvPolynomial.aeval z g →
        MvPolynomial.IsLocalizingPSD 1 g (MvPolynomial.aeval z).toLinearMap := fun z g hg q _ ↦ by
      simpa using mul_nonneg (sq_nonneg (MvPolynomial.aeval z q)) hg
    have hliouv1 : ∀ v : MvPolynomial (Fin 2) ℝ, v.totalDegree ≤ 2 * 1 - 1 →
        L_T v - L₀ (evalTimeZeroPoly 1 v) - L_occ (polyLieDeriv fPoly v) = 0 := by
      intro v hv
      have h1 : L_T 1 - L₀ (evalTimeZeroPoly 1 1) - L_occ (polyLieDeriv fPoly 1) = 0 := by
        rw [polyLieDeriv_one_counter]; simp [L_T, L₀, L_occ]
      have hx : L_T (MvPolynomial.X 0) - L₀ (evalTimeZeroPoly 1 (MvPolynomial.X 0)) -
          L_occ (polyLieDeriv fPoly (MvPolynomial.X 0)) = 0 := by
        have h0 : evalTimeZeroPoly 1 (MvPolynomial.X (0 : Fin 2)) = MvPolynomial.X 0 := by
          rw [evalTimeZeroPoly_def, h0_cast, MvPolynomial.aeval_X, Fin.lastCases_castSucc]
        have hl : polyLieDeriv fPoly (MvPolynomial.X (0 : Fin 2)) = -MvPolynomial.X 0 := by
          rw [h0_cast]; simp [polyLieDeriv_def, polyPartialTime_def, polyPartialSpace_def, fPoly]
        rw [h0, hl]; simp [L_T, L₀, L_occ, ptT, pt0, ptOcc]
      have ht : L_T (MvPolynomial.X 1) - L₀ (evalTimeZeroPoly 1 (MvPolynomial.X 1)) -
          L_occ (polyLieDeriv fPoly (MvPolynomial.X 1)) = 0 := by
        have h0 : evalTimeZeroPoly 1 (MvPolynomial.X (1 : Fin 2)) = 0 := by
          rw [evalTimeZeroPoly_def, h1_last, MvPolynomial.aeval_X, Fin.lastCases_last]
        have hl : polyLieDeriv fPoly (MvPolynomial.X (1 : Fin 2)) = 1 := by
          rw [h1_last]; simp [polyLieDeriv_def, polyPartialTime_def, polyPartialSpace_def]
        have hptT1 : ptT (Fin.last 1) = 1 := Fin.snoc_last _ _
        rw [h0, hl, h1_last]
        change MvPolynomial.aeval ptT (MvPolynomial.X (Fin.last 1)) -
          MvPolynomial.aeval pt0 (0 : MvPolynomial (Fin 1) ℝ) -
          MvPolynomial.aeval ptOcc (1 : MvPolynomial (Fin 2) ℝ) = 0
        rw [MvPolynomial.aeval_X, map_zero, map_one, hptT1]; ring
      let Φ : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ :=
        { toFun := fun w ↦ L_T w - L₀ (evalTimeZeroPoly 1 w) - L_occ (polyLieDeriv fPoly w)
          map_add' := fun u w ↦ by simp only [map_add, polyLieDeriv_add_counter]; ring
          map_smul' := fun c w ↦ by
            simp only [map_smul, polyLieDeriv_smul_counter, smul_eq_mul, RingHom.id_apply]; ring }
      change Φ v = 0
      rw [v.as_sum, map_sum]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_deg : m.sum (fun _ e ↦ e) ≤ 1 := (MvPolynomial.le_totalDegree hm).trans (by omega)
      have hm_sum : m 0 + m 1 ≤ 1 := by
        simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using hm_deg
      rw [show MvPolynomial.monomial m (v.coeff m) =
        v.coeff m • MvPolynomial.monomial m (1 : ℝ) by
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
      suffices hmon : Φ (MvPolynomial.monomial m 1) = 0 by rw [hmon, mul_zero]
      have hm_cases : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
      rcases hm_cases with ⟨h0, h1'⟩ | ⟨h0, h1'⟩ | ⟨h0, h1'⟩
      · have hm0 : m = 0 := by ext i; fin_cases i <;> assumption
        simpa [Φ, hm0] using h1
      · have hmX : m = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [h0, h1']
        simpa [Φ, hmX, MvPolynomial.X] using hx
      · have hmT : m = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [h0, h1']
        simpa [Φ, hmT, MvPolynomial.X] using ht
    have hT_eval : ∀ z : Fin 2 → ℝ, z (Fin.last 1) ∈ Icc 0 1 →
        ∀ j : Fin 2, 0 ≤ MvPolynomial.aeval z (liftTimePoly 1 (T_gens j)) := fun z hz j ↦ by
      fin_cases j
      · simpa [T_gens, liftTimePoly_def] using hz.1
      · simpa [T_gens, liftTimePoly_def] using hz.2
    have hptT1 : ptT (Fin.last 1) ∈ Icc 0 1 := by
      rw [show ptT (Fin.last 1) = 1 from Fin.snoc_last _ _]; exact ⟨zero_le_one, le_rfl⟩
    have hptOcc1 : ptOcc (Fin.last 1) ∈ Icc 0 1 := by
      rw [show ptOcc (Fin.last 1) = 0 from Fin.snoc_last _ _]; exact ⟨le_rfl, zero_le_one⟩
    refine ⟨L₀, L_occ, L_T, L_a, by simp [L₀], fun _ hα ↦ False.elim (Finset.notMem_empty _ hα),
      hliouv1, hpsd_eval pt0, hpsd_eval ptOcc, hpsd_eval ptT, hpsd_eval pt1,
      fun q _ ↦ by rw [hdom_zero]; simp,
      fun j ↦ hloc_eval pt0 (X₀_gens j) (by fin_cases j; simp [X₀_gens, pt0]),
      fun j ↦ hloc_eval pt1 (K_gens j) (by fin_cases j <;> simp [K_gens, pt1]),
      fun j ↦ hloc_eval ptT (liftTimePoly 1 (T_gens j)) (hT_eval ptT hptT1 j),
      fun j ↦ hloc_eval ptT (liftSpacePoly 1 (X_gens j))
        (by fin_cases j; simp [X_gens, liftSpacePoly_def, ptT]),
      fun j ↦ hloc_eval ptOcc (liftTimePoly 1 (T_gens j)) (hT_eval ptOcc hptOcc1 j),
      fun j ↦ hloc_eval ptOcc (liftSpacePoly 1 (X_gens j))
        (by fin_cases j; simp [X_gens, liftSpacePoly_def, ptOcc]),
      fun j q _ ↦ by rw [hdom_zero]; simp, by simp [L_a]⟩

/-! ### 5. Appendix C Marginal-Order Counterexample -/

/-- Space-time projection-pushforward `\pi_\#^{x,t}` marginalizing out the auxiliary lifting
coordinate `u` from an augmented measure on `ℝ × StateSpace n × ℝ`. -/
def projXT {n : ℕ} (μ : Measure (ℝ × StateSpace n × ℝ)) : Measure (ℝ × StateSpace n) :=
  μ.map (fun w ↦ (w.1, w.2.1))

/-- Defining equality for `projXT`. -/
theorem projXT_def {n : ℕ} (μ : Measure (ℝ × StateSpace n × ℝ)) :
    projXT μ = μ.map (fun w ↦ (w.1, w.2.1)) := by rfl

/-- Evaluation of `projXT μ` on a measurable space-time set `B`. -/
theorem projXT_apply {n : ℕ} (μ : Measure (ℝ × StateSpace n × ℝ)) {B : Set (ℝ × StateSpace n)}
    (hB : MeasurableSet B) :
    projXT μ B = μ ((fun w : ℝ × StateSpace n × ℝ ↦ (w.1, w.2.1)) ⁻¹' B) := by
  rw [projXT_def, Measure.map_apply (by fun_prop) hB]

/-- Counterexample to the literal marginalization order `\mathcal{L}^\dagger_\zeta \pi_\#^{x,t} \mu`
in `\label{eq:liouv-rational}` of Appendix C: on `ẋ = x / (1 + x^2)` over `T = 1`, `X = [-1, 1]`,
`X₀ = {1/2}`, `K = X`, `U = [0, 1]`, `φ = (1 + x^2) u - 1`, `ζ(t, x, u) = u x`, the lifted
measure tuple `(μ₀, μ, μ_T, μ_a)` satisfies `IsRationalLift`, `IsRationalMeasureFeasible`, and
`IsRationalWeakLiouville ζ μ₀ μ μ_T`, yet evaluating `ζ` at `u = 0` against the `(t, x)`-marginal
`projXT μ` violates `IsWeakLiouville` on the test function `v(t, x) = x_0`. -/
theorem rationalMarginal_liouv_counterexample :
    let T : ℝ := 1
    let X : Set (StateSpace 1) := {x | x.ofLp 0 ^ 2 ≤ 1}
    let xHalf : StateSpace 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 2 : ℝ)
    let X₀ : Set (StateSpace 1) := {xHalf}
    let K : Set (StateSpace 1) := X
    let U : Set ℝ := Icc 0 1
    let x0 : MvPolynomial (Fin 3) ℝ := MvPolynomial.X (Fin.castSucc (Fin.castSucc 0))
    let u0 : MvPolynomial (Fin 3) ℝ := MvPolynomial.X (Fin.castSucc (Fin.last 1))
    let φ : MvPolynomial (Fin 3) ℝ := (1 + x0 ^ 2) * u0 - 1
    let ζPoly : Fin 1 → MvPolynomial (Fin 3) ℝ := fun _ ↦ u0 * x0
    let ζ : ℝ × StateSpace 1 × ℝ → StateSpace 1 := fun z ↦
      WithLp.toLp 2 fun i ↦ evalXUT (ζPoly i) z
    let f : ℝ → StateSpace 1 → StateSpace 1 := fun _ x ↦ (1 + x.ofLp 0 ^ 2)⁻¹ • x
    let liftU : ℝ × StateSpace 1 → ℝ := fun z ↦ (1 + z.2.ofLp 0 ^ 2)⁻¹
    let μ₀ : Measure (StateSpace 1) := Measure.dirac xHalf
    let μ : Measure (ℝ × StateSpace 1 × ℝ) :=
      liftOccupationMeasure liftU (occupationMeasure T X f μ₀)
    let μ_T : Measure (ℝ × StateSpace 1) := terminalMeasureAt T T X f μ₀
    let μ_a : Measure (StateSpace 1) := (projX μ_T).restrict K
    IsRationalLift T X U f ζ φ liftU ∧
      IsSmoothOn (Icc 0 T ×ˢ X) f ∧
      IsInvariantOn T X X₀ f ∧
      IsRationalMeasureFeasible T X X₀ K ζ φ U ∅ 0 μ₀ μ μ_T μ_a ∧
      IsRationalWeakLiouville ζ μ₀ μ μ_T ∧
      (1 : ℝ) / 2 < (trajectory T X f xHalf T).ofLp 0 ∧
      ¬ IsWeakLiouville T X (fun t x ↦ ζ (t, x, 0)) μ₀ (projXT μ) μ_T := by
  intro T X xHalf X₀ K U x0 u0 φ ζPoly ζ f liftU μ₀ μ μ_T μ_a
  let proj0 : StateSpace 1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hT0 : 0 ≤ T := zero_le_one
  have hX_cpt : IsCompact X := by
    have hX_eq : X = (fun r : ℝ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ r) '' Icc (-1) 1 := by
      ext x; simp only [X, mem_ofPred_eq, mem_image, sq_le_one_iff_abs_le_one, abs_le]
      exact ⟨fun hx ↦ ⟨x.ofLp 0, hx, by ext i; fin_cases i; rfl⟩, fun ⟨_, hr, h⟩ ↦ h ▸ hr⟩
    rw [hX_eq]
    exact isCompact_Icc.image ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_id))
  have hU_cpt : IsCompact U := isCompact_Icc
  have hlift : IsRationalLift T X U f ζ φ liftU := by
    refine ⟨((continuous_const.add ((proj0.continuous.comp continuous_snd).pow 2)).continuousOn
        ).inv₀ fun z _ ↦ (by positivity : (0 : ℝ) < 1 + z.2.ofLp 0 ^ 2).ne', fun z _ ↦ ?_,
      fun z _ ↦ ⟨?_, ?_⟩⟩
    · have h1 : 1 ≤ 1 + z.2.ofLp 0 ^ 2 := by nlinarith [sq_nonneg (z.2.ofLp 0)]
      exact ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ h1⟩
    · simp only [φ, x0, u0, evalXUT_sub, evalXUT_mul, evalXUT_add, evalXUT_one, evalXUT_pow,
        evalXUT_X_state, evalXUT_X_aux, liftU]
      rw [mul_inv_cancel₀ (by positivity), sub_self]
    · have hx0 : evalXUT x0 (z.1, z.2, liftU z) = z.2.ofLp 0 :=
        evalXUT_X_state 0 z.1 z.2 (liftU z)
      have hu0 : evalXUT u0 (z.1, z.2, liftU z) = liftU z := evalXUT_X_aux z.1 z.2 (liftU z)
      ext i; fin_cases i; simp [ζ, ζPoly, f, hx0, hu0, liftU]
  have hf_sm : IsSmoothOn (Icc 0 T ×ˢ X) f := isSmoothOn_inv_smul
    ⟨Set.univ, isOpen_univ, subset_univ _, contDiff_snd.contDiffOn⟩
    ⟨Set.univ, isOpen_univ, subset_univ _, ((contDiff_const : ContDiff ℝ ∞ fun _ :
      ℝ × StateSpace 1 ↦ (1 : ℝ)).add ((proj0.contDiff.comp contDiff_snd).pow 2)).contDiffOn⟩
    (fun z _ ↦ (by positivity : (0 : ℝ) < 1 + z.2.ofLp 0 ^ 2).ne')
  have hnorm1 : ∀ z : StateSpace 1, ‖z‖ = |z.ofLp 0| := fun z ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have hf_cont : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ Set.univ) :=
    (((continuous_const.add ((proj0.continuous.comp continuous_snd).pow 2)).inv₀ fun z ↦
      (by positivity : (0 : ℝ) < 1 + z.2.ofLp 0 ^ 2).ne').smul continuous_snd).continuousOn
  have hf_lip : ∀ τ ∈ Icc 0 T, ∀ x y : StateSpace 1, ‖f τ x - f τ y‖ ≤ 1 * ‖x - y‖ := by
    intro τ _ x y; rw [one_mul, hnorm1, hnorm1]
    set r₁ := x.ofLp 0; set r₂ := y.ofLp 0
    have hd₁ : (0 : ℝ) < 1 + r₁ ^ 2 := by positivity
    have hd₂ : (0 : ℝ) < 1 + r₂ ^ 2 := by positivity
    have hcoord : (f τ x - f τ y).ofLp 0 =
        (r₁ - r₂) * (1 - r₁ * r₂) / ((1 + r₁ ^ 2) * (1 + r₂ ^ 2)) := by
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, f, r₁, r₂]; field_simp; ring
    have hn := sq_nonneg (r₁ - r₂); have hp := sq_nonneg (r₁ + r₂)
    have hm := mul_nonneg (sq_nonneg r₁) (sq_nonneg r₂)
    have hnum : |1 - r₁ * r₂| ≤ (1 + r₁ ^ 2) * (1 + r₂ ^ 2) :=
      abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    change |(f τ x - f τ y).ofLp 0| ≤ |(x - y).ofLp 0|
    rw [hcoord, show (x - y).ofLp 0 = r₁ - r₂ from rfl,
      abs_div, abs_mul, abs_of_pos (mul_pos hd₁ hd₂)]
    calc |r₁ - r₂| * |1 - r₁ * r₂| / ((1 + r₁ ^ 2) * (1 + r₂ ^ 2))
        ≤ |r₁ - r₂| * ((1 + r₁ ^ 2) * (1 + r₂ ^ 2)) / ((1 + r₁ ^ 2) * (1 + r₂ ^ 2)) := by gcongr
      _ = |r₁ - r₂| := mul_div_cancel_right₀ _ (mul_pos hd₁ hd₂).ne'
  let γ : ℝ → StateSpace 1 := ODE.nonautFlow f 0 T 0 xHalf
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT0⟩
  have hγ_cont : ContinuousOn γ (Icc 0 T) := ODE.continuousOn_nonautFlow h0T hf_cont hf_lip xHalf
  have hγ_init : γ 0 = xHalf := ODE.nonautFlow_init f h0T xHalf
  let u : ℝ → ℝ := fun t ↦ (γ t).ofLp 0
  have hu_cont : ContinuousOn u (Icc 0 T) := proj0.continuous.comp_continuousOn hγ_cont
  have hu_deriv : ∀ t ∈ interior (Icc 0 T), HasDerivAt u (u t / (1 + u t ^ 2)) t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have hd := proj0.hasFDerivAt.comp_hasDerivAt t
      (ODE.hasDerivAt_nonautFlow h0T hf_cont hf_lip xHalf ht)
    change HasDerivAt u (proj0 (f t (γ t))) t at hd
    convert hd using 1
    simp [proj0, f, u]; ring
  have hu_diff : DifferentiableOn ℝ u (interior (Icc 0 T)) :=
    fun t ht ↦ (hu_deriv t ht).differentiableAt.differentiableWithinAt
  have hu_deriv_eq : ∀ t ∈ interior (Icc 0 T), deriv u t = u t / (1 + u t ^ 2) :=
    fun t ht ↦ (hu_deriv t ht).deriv
  have hu0 : u 0 = 1 / 2 := by simp [u, hγ_init, xHalf]
  have hu_bound : ∀ t ∈ Icc 0 T, u t ∈ Icc 0 1 := fun t ht ↦ by
    have hhi : u t - u 0 ≤ (1 / 2 : ℝ) * (t - 0) :=
      (convex_Icc 0 T).image_sub_le_mul_sub_of_deriv_le hu_cont hu_diff (fun s hs ↦ by
        rw [hu_deriv_eq s hs, div_le_iff₀ (by positivity : (0 : ℝ) < 1 + u s ^ 2)]
        nlinarith [sq_nonneg (u s - 1)]) 0 h0T t ht ht.1
    have hlo : -(1 / 2 : ℝ) * (t - 0) ≤ u t - u 0 :=
      (convex_Icc 0 T).mul_sub_le_image_sub_of_le_deriv hu_cont hu_diff (fun s hs ↦ by
        rw [hu_deriv_eq s hs, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + u s ^ 2)]
        nlinarith [sq_nonneg (u s + 1)]) 0 h0T t ht ht.1
    have ht1 : t ≤ 1 := ht.2
    exact ⟨by linarith [ht.1], by linarith⟩
  have hγ_traj : IsTrajectoryOn T X f xHalf γ :=
    ⟨hγ_cont, hγ_init, fun t ht ↦ by
      have h01 := hu_bound t ht; change u t ^ 2 ≤ 1; nlinarith [h01.1, h01.2],
      fun t ht ↦ ODE.hasDerivWithinAt_nonautFlow h0T hf_cont hf_lip xHalf ht⟩
  have hinv : IsInvariantOn T X X₀ f := fun _ hx₀ ↦ by subst hx₀; exact ⟨γ, hγ_traj⟩
  have htraj_T : trajectory T X f xHalf T = γ T :=
    trajectory_eq_of_isTrajectoryOn hT0 hX_cpt hf_sm hγ_traj ⟨hT0, le_rfl⟩
  have hu_mono : MonotoneOn u (Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hu_cont hu_diff fun s hs ↦ by
      rw [hu_deriv_eq s hs]
      exact div_nonneg (hu_bound s (interior_subset hs)).1 (by positivity)
  have hquarter : (1 / 4 : ℝ) * (T - 0) ≤ u T - u 0 :=
    (convex_Icc 0 T).mul_sub_le_image_sub_of_le_deriv hu_cont hu_diff (fun s hs ↦ by
      rw [hu_deriv_eq s hs, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + u s ^ 2)]
      have hs' : s ∈ Icc 0 T := interior_subset hs
      have hlo : 1 / 2 ≤ u s := by simpa [hu0] using hu_mono h0T hs' hs'.1
      have hhi : u s ≤ 1 := (hu_bound s hs').2
      nlinarith) 0 h0T T ⟨hT0, le_rfl⟩ hT0
  have huT_gt : (1 : ℝ) / 2 < (trajectory T X f xHalf T).ofLp 0 := by
    rw [htraj_T]; change 1 / 2 < u T; have : T = 1 := rfl; linarith
  have hμ₀_feas : IsFeasibleInitMeasure X₀ ∅ 0 μ₀ :=
    ⟨supportedOn_dirac (Set.mem_singleton xHalf), by simp [μ₀],
      fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  have hζ_cont : Continuous ζ := (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ continuous_evalXUT (ζPoly i))
  obtain ⟨hfeas, _⟩ := feasible_rational_of_fixedTime hT0 hX_cpt hU_cpt.isClosed hf_sm
    hinv hX_cpt.isClosed.measurableSet hζ_cont.continuousOn hlift hμ₀_feas ⟨hT0, le_rfl⟩
  have hfeas' : IsRationalMeasureFeasible T X X₀ K ζ φ U ∅ 0 μ₀ μ μ_T μ_a := by
    dsimp only [K, μ]; rw [occupationMeasure_def]; exact hfeas
  have hnot_liouv : ¬ IsWeakLiouville T X (fun t x ↦ ζ (t, x, 0)) μ₀ (projXT μ) μ_T := by
    intro hliouv
    let v : ℝ × StateSpace 1 → ℝ := fun p ↦ p.2.ofLp 0
    have hv_clm : v = proj0.comp (ContinuousLinearMap.snd ℝ ℝ (StateSpace 1)) := rfl
    have hv_cd : ContDiff ℝ 1 v := hv_clm ▸ ContinuousLinearMap.contDiff _
    have hspec := hliouv v hv_cd
    have hlie_zero : ∀ z : ℝ × StateSpace 1,
        lieDeriv (fun t x ↦ ζ (t, x, 0)) v z.1 z.2 = 0 := fun z ↦ by
      have hζ0 : ζ (z.1, z.2, 0) = 0 := by
        ext i; fin_cases i
        have hu0 : evalXUT u0 (z.1, z.2, 0) = 0 := evalXUT_X_aux z.1 z.2 0
        simp [ζ, ζPoly, hu0]
      rw [lieDeriv_def, hζ0, hv_clm, ContinuousLinearMap.fderiv]; simp [proj0]
    have hterm : ∫ z, v z ∂μ_T = (trajectory T X f xHalf T).ofLp 0 := by
      rw [integral_terminalMeasureAt hT0 hX_cpt hf_sm hinv
        (supportedOn_dirac (mem_singleton _)) ⟨hT0, le_rfl⟩ hv_cd.continuous.continuousOn]
      simp [integral_dirac, v]
    have hinit : ∫ x, v (0, x) ∂μ₀ = 1 / 2 := by simp [μ₀, integral_dirac, v, xHalf]
    simp only [hlie_zero, integral_zero, hterm, hinit] at hspec; linarith
  exact ⟨hlift, hf_sm, hinv, hfeas', hfeas'.2.2.2.2.1, huT_gt, hnot_liouv⟩

end

end Papers.arxiv_2608_20121
