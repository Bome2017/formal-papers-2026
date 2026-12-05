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

public import Papers.arxiv_2610_13142.Example1
public import Papers.arxiv_2610_13142.SGDConvergence
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.Chebyshev

/-!
# Example 1 (Part II): MSE Bounds, Projected SGD Convergence, and $M/M/1$ Witness

This module completes the formalization of Example 1 of the structure-aware Age of Information
(AoI) online optimization framework under standard Lean axioms:

* **Truncation event and MSE bounds (Lemma 4)**:
  truncation event `fcfsTruncEvent`, Boole–Chebyshev $O(1/(\epsilon^2 n))$ probability bound
  `meas_fcfsTruncEvent_le`, uniform $O(1/n)$ MSE bound `fcfs_theta_MSE` (with margin
  `\eqref{eq:epsbound}`), and conditional filtration MSE bound `fcfs_condExp_theta_MSE`.
* **End-to-end projected SGD convergence (Proposition 5)**:
  verification of `RegularityAssumptions`, almost-sure convergence $\lambda^{\langle k \rangle}
  \to \lambda_*$ (`prop_FD_convergence`, `prop_FD_convergence_region`,
  `prop_FD_convergence_of_recovered`), threshold existence `exists_eps_fcfs_eq`, and minimizer
  existence/uniqueness `existsUnique_minimizer_fcfs`.
* **Intended-domain non-vacuity witness**:
  explicit $M/M/1$ witness `exists_fcfs_convergence_witness` on $\mu_H = \mathrm{Exp}(1)$.

## Source correspondence

* `arXiv:2610.13142v1`, Section IV-A (`\label{lem:theta_FD}`, `\eqref{eq:epsbound}`) and Appendix C.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped MeasureTheory ProbabilityTheory ENNReal

namespace Papers.arxiv_2610_13142

/-! ### Internal Moment, Contraction, and Conditional-Freezing Helpers -/

private lemma norm_sq_fin4 (v : EuclideanSpace ℝ (Fin 4)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs, add_assoc]

private lemma abs_projIcc_sub_le {a b x y : ℝ} (hy : y ∈ Set.Icc a b) :
    |ProbabilityTheory.projIcc a b x - y| ≤ |x - y| := by
  simpa only [ProbabilityTheory.projIcc_eq_self hy] using
    ProbabilityTheory.abs_projIcc_sub_projIcc_le a b x y

private lemma ae_nonneg_of_Iio_zero {μ : Measure ℝ} (hsupp : μ (Set.Iio 0) = 0) :
    ∀ᵐ u ∂μ, 0 ≤ u := by
  rwa [ae_iff, show {u : ℝ | ¬ (0 : ℝ) ≤ u} = Set.Iio 0 by ext u; simp]

private lemma integrable_pow_four_of_memLp_four {μH : Measure ℝ} (hH4 : MemLp id 4 μH) :
    Integrable (fun h : ℝ ↦ h ^ 4) μH := by
  have h4 := hH4.integrable_norm_pow (by norm_num)
  simpa only [id_eq, Real.norm_eq_abs, show ∀ x : ℝ, |x| ^ 4 = x ^ 4 by
    intro x; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]] using h4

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

/-! ### Lemma 4: Truncation Event, Uniform MSE Bound, and Conditional MSE Bound -/

/-- Truncation event $A_\epsilon$ on which at least one sample moment or Laplace-transform
estimate falls outside the untruncated safety region of $\Theta_\epsilon$. -/
def fcfsTruncEvent (lamMax K ε : ℝ) {n : ℕ} (H : Fin n → ℝ) : Prop :=
  lamMax⁻¹ - ε < TauCeti.finiteMean ℝ H ∨
    K - ε < TauCeti.finiteMean ℝ (fun i ↦ (H i) ^ 2) ∨
    TauCeti.finiteMean ℝ (fun i ↦ Real.exp (-(lamMax * H i))) < ε

/-- Unapplied characterization of `fcfsTruncEvent`. -/
theorem fcfsTruncEvent_def (lamMax K ε : ℝ) {n : ℕ} :
    fcfsTruncEvent lamMax K ε (n := n) = fun H ↦
      lamMax⁻¹ - ε < TauCeti.finiteMean ℝ H ∨
        K - ε < TauCeti.finiteMean ℝ (fun i ↦ (H i) ^ 2) ∨
        TauCeti.finiteMean ℝ (fun i ↦ Real.exp (-(lamMax * H i))) < ε := by rfl

/-- Pointwise evaluation of `fcfsTruncEvent`. -/
@[simp] theorem fcfsTruncEvent_iff (lamMax K ε : ℝ) {n : ℕ} (H : Fin n → ℝ) :
    fcfsTruncEvent lamMax K ε H ↔
      lamMax⁻¹ - ε < TauCeti.finiteMean ℝ H ∨
        K - ε < TauCeti.finiteMean ℝ (fun i ↦ (H i) ^ 2) ∨
        TauCeti.finiteMean ℝ (fun i ↦ Real.exp (-(lamMax * H i))) < ε := by rfl

/-- Outside `fcfsTruncEvent lamMax K ε` (with $H_i \ge 0$, $n \ge 1$,
$0 < \lambda_{\min} \le \lambda \le \lambda_{\max}$), `fcfsTruncEstimator` equals
`fcfsRawEstimator`. -/
theorem fcfsTruncEstimator_eq_raw_of_not_fcfsTruncEvent {lamMin lamMax K ε lam : ℝ}
    (hlamMin : 0 < lamMin) (hl : lamMin ≤ lam) (hu : lam ≤ lamMax) {n : ℕ} [NeZero n]
    {H : Fin n → ℝ} (hH : ∀ i, 0 ≤ H i) (hnot : ¬ fcfsTruncEvent lamMax K ε H) :
    fcfsTruncEstimator lamMin lamMax K ε lam H = fcfsRawEstimator lam H := by
  rw [fcfsTruncEvent_iff] at hnot
  push Not at hnot
  obtain ⟨h0_le, h1_le, h2_ge⟩ := hnot
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hmean_one : TauCeti.finiteMean ℝ (fun _ : Fin n ↦ (1 : ℝ)) = 1 := by
    rw [TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul, Fintype.card_fin, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hn_pos.ne']
  have hmean_mono : ∀ f g : Fin n → ℝ, (∀ i, f i ≤ g i) →
      TauCeti.finiteMean ℝ f ≤ TauCeti.finiteMean ℝ g := fun f g hfg ↦ by
    rw [TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul,
      smul_eq_mul, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hfg i)
      (inv_nonneg.mpr hn_pos.le)
  have hmean_nn : ∀ f : Fin n → ℝ, (∀ i, 0 ≤ f i) → 0 ≤ TauCeti.finiteMean ℝ f := fun f hf ↦ by
    rw [TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦ hf i)
  ext j
  fin_cases j
  · change fcfsTruncEstimator lamMin lamMax K ε lam H 0 = fcfsRawEstimator lam H 0
    rw [fcfsTruncEstimator_zero, fcfsRawEstimator_coord]
    refine ProbabilityTheory.projIcc_eq_self ⟨?_, ?_⟩
    · exact hmean_nn _ fun i ↦ by rw [fcfsObsVec_zero]; exact hH i
    · simpa only [fcfsObsVec_zero] using h0_le
  · change fcfsTruncEstimator lamMin lamMax K ε lam H 1 = fcfsRawEstimator lam H 1
    rw [fcfsTruncEstimator_one, fcfsRawEstimator_coord]
    refine ProbabilityTheory.projIcc_eq_self ⟨?_, ?_⟩
    · exact hmean_nn _ fun i ↦ by rw [fcfsObsVec_one]; exact sq_nonneg _
    · simpa only [fcfsObsVec_one] using h1_le
  · change fcfsTruncEstimator lamMin lamMax K ε lam H 2 = fcfsRawEstimator lam H 2
    rw [fcfsTruncEstimator_two, fcfsRawEstimator_coord]
    refine ProbabilityTheory.projIcc_eq_self ⟨h2_ge.trans (hmean_mono _ _ fun i ↦ ?_),
      (hmean_mono _ _ fun i ↦ ?_).trans_eq hmean_one⟩
    · rw [fcfsObsVec_two]; exact Real.exp_le_exp.mpr (by nlinarith [hH i, hu])
    · rw [fcfsObsVec_two, Real.exp_le_one_iff]; nlinarith [hH i, hlamMin.trans_le hl]
  · change fcfsTruncEstimator lamMin lamMax K ε lam H 3 = fcfsRawEstimator lam H 3
    exact fcfsTruncEstimator_three_eq_raw hlamMin hl hH

/-- Uniform second-moment envelope $1 + \mathbb{E}[H^2] + \mathbb{E}[H^4] + \bar{K}^2$. -/
noncomputable def fcfsMSEBound (μH : Measure ℝ) (lamMin : ℝ) : ℝ :=
  1 + ∫ h, h ^ 2 ∂μH + ∫ h, h ^ 4 ∂μH + fcfsParamBound lamMin ^ 2

/-- Unapplied characterization of `fcfsMSEBound`. -/
theorem fcfsMSEBound_def (μH : Measure ℝ) :
    fcfsMSEBound μH =
      fun lamMin ↦ 1 + ∫ h, h ^ 2 ∂μH + ∫ h, h ^ 4 ∂μH + fcfsParamBound lamMin ^ 2 := by rfl

@[simp] theorem fcfsMSEBound_apply (μH : Measure ℝ) (lamMin : ℝ) :
    fcfsMSEBound μH lamMin =
      1 + ∫ h, h ^ 2 ∂μH + ∫ h, h ^ 4 ∂μH + fcfsParamBound lamMin ^ 2 := by rfl

/-- Strict positivity of `fcfsMSEBound μH lamMin`. -/
theorem fcfsMSEBound_pos (μH : Measure ℝ) (lamMin : ℝ) : 0 < fcfsMSEBound μH lamMin := by
  rw [fcfsMSEBound_apply]
  have h2 : 0 ≤ ∫ h, h ^ 2 ∂μH := integral_nonneg fun _ ↦ sq_nonneg _
  have h4 : 0 ≤ ∫ h, h ^ 4 ∂μH := integral_nonneg fun h ↦ by positivity
  have h3 : 0 ≤ fcfsParamBound lamMin ^ 2 := sq_nonneg _
  linarith

/-- Boole–Chebyshev $O(1 / (\epsilon^2 n))$ probability bound on `fcfsTruncEvent lamMax K ε`
under `\eqref{eq:epsbound}`. -/
theorem meas_fcfsTruncEvent_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lamMin lamMax K ε : ℝ}
    (hε_pos : 0 < ε)
    (hε1 : 2 * ε < lamMax⁻¹ - ∫ h, h ∂μH) (hε2 : 2 * ε < K - ∫ h, h ^ 2 ∂μH)
    (hε3 : 2 * ε < ProbabilityTheory.serviceLaplace μH lamMax)
    {n : ℕ} [NeZero n] {H : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (H i) μH P) (hindep : Pairwise fun i j ↦ H i ⟂ᵢ[P] H j) :
    P {ω | fcfsTruncEvent lamMax K ε (H · ω)} ≤
      ENNReal.ofReal (3 * fcfsMSEBound μH lamMin / (ε ^ 2 * (n : ℝ))) := by
  have hH2 : MemLp id 2 μH := hH4.mono_exponent (by norm_num)
  have hInt4 := integrable_pow_four_of_memLp_four hH4
  have hAE : ∀ᵐ h ∂μH, 0 ≤ h := ae_nonneg_of_Iio_zero hsupp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let B : ℝ := fcfsMSEBound μH lamMin
  have hB_pos : 0 < B := fcfsMSEBound_pos μH lamMin
  have h2_nn : 0 ≤ ∫ h, h ^ 2 ∂μH := integral_nonneg fun _ ↦ sq_nonneg _
  have h4_nn : 0 ≤ ∫ h, h ^ 4 ∂μH := integral_nonneg fun h ↦ by positivity
  have h2_le_B : ∫ h, h ^ 2 ∂μH ≤ B := by
    dsimp [B]; rw [fcfsMSEBound_apply]
    linarith [h4_nn, sq_nonneg (fcfsParamBound lamMin)]
  have h4_le_B : ∫ h, h ^ 4 ∂μH ≤ B := by
    dsimp [B]; rw [fcfsMSEBound_apply]
    linarith [h2_nn, sq_nonneg (fcfsParamBound lamMin)]
  have h1_le_B : (1 : ℝ) ≤ B := by
    dsimp [B]; rw [fcfsMSEBound_apply]
    linarith [h2_nn, h4_nn, sq_nonneg (fcfsParamBound lamMin)]
  have hlamMax_pos : 0 < lamMax := by
    have hnn : 0 ≤ ∫ h, h ∂μH := integral_nonneg_of_ae hAE
    exact inv_pos.mp (by linarith)
  have hCheb : ∀ (φ : ℝ → ℝ) (m : ℝ),
      Measurable φ → MemLp φ 2 μH → ∫ h, φ h ∂μH = m → (∫ h, (φ h) ^ 2 ∂μH ≤ B) →
      P {ω | ε ≤ |TauCeti.finiteMean ℝ (fun i ↦ φ (H i ω)) - m|} ≤
        ENNReal.ofReal (B / (ε ^ 2 * (n : ℝ))) := by
    intro φ m hφ_meas hφ_L2 hφ_mean hφ_sq
    let Z : Fin n → Ω → ℝ := fun i ω ↦ φ (H i ω)
    have hZ_L2 : ∀ i, MemLp (Z i) 2 P := fun i ↦ (hlaw i).memLp_comp hφ_L2
    have hZ_mean : ∀ i, P[Z i] = m := fun i ↦
      ((hlaw i).integral_comp hφ_meas.aestronglyMeasurable).trans hφ_mean
    have hZ_ind : Pairwise fun i j ↦ Z i ⟂ᵢ[P] Z j :=
      fun i j hij ↦ (hindep hij).comp hφ_meas hφ_meas
    have hMSE : ∫ ω, (TauCeti.finiteMean ℝ (Z · ω) - m) ^ 2 ∂P ≤ B / (n : ℝ) := by
      rw [TauCeti.integral_finiteMean_sub_sq hZ_L2 hZ_mean hZ_ind, Fintype.card_fin]
      have hvar : ∀ i, ∫ ω, (Z i ω - m) ^ 2 ∂P ≤ B := fun i ↦ by
        rw [← hZ_mean i]
        exact (integral_sub_mean_sq_le (hZ_L2 i)).trans
          (((hlaw i).integral_comp (hφ_meas.pow_const 2).aestronglyMeasurable).trans_le hφ_sq)
      calc ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∫ ω, (Z i ω - m) ^ 2 ∂P
          ≤ ((n : ℝ) ^ 2)⁻¹ * ∑ _i : Fin n, B :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hvar i) (by positivity)
        _ = B / (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
    have hMeanL2 : MemLp (fun ω ↦ TauCeti.finiteMean ℝ (Z · ω) - m) 2 P := by
      rw [show (fun ω ↦ TauCeti.finiteMean ℝ (Z · ω) - m) =
        fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Z i ω - m by
        ext ω; simp [TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul, Fintype.card_fin]]
      exact ((memLp_finsetSum Finset.univ fun i _ ↦ hZ_L2 i).const_mul _).sub (memLp_const _)
    have hIntErr : Integrable (fun ω ↦ ‖TauCeti.finiteMean ℝ (Z · ω) - m‖ ^ 2) P :=
      hMeanL2.integrable_norm_pow (by norm_num)
    refine (TauCeti.meas_ge_le_integral_norm_sq_div_sq hIntErr hε_pos).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hSqEq : (∫ ω, ‖TauCeti.finiteMean ℝ (Z · ω) - m‖ ^ 2 ∂P) =
        ∫ ω, (TauCeti.finiteMean ℝ (Z · ω) - m) ^ 2 ∂P := by
      simp only [Real.norm_eq_abs, sq_abs]
    rw [hSqEq, div_le_iff₀ (sq_pos_of_pos hε_pos)]
    exact hMSE.trans_eq (by field_simp [hε_pos.ne'])
  have hp0_sub : {ω | lamMax⁻¹ - ε < TauCeti.finiteMean ℝ (H · ω)} ⊆
      {ω | ε ≤ |TauCeti.finiteMean ℝ (H · ω) - ∫ h, h ∂μH|} := by
    intro ω (hω : lamMax⁻¹ - ε < TauCeti.finiteMean ℝ (H · ω))
    exact (by linarith : ε ≤ TauCeti.finiteMean ℝ (H · ω) - ∫ h, h ∂μH).trans (le_abs_self _)
  have hp0 : P {ω | lamMax⁻¹ - ε < TauCeti.finiteMean ℝ (H · ω)} ≤
      ENNReal.ofReal (B / (ε ^ 2 * (n : ℝ))) :=
    (measure_mono hp0_sub).trans (hCheb id (∫ h, h ∂μH) measurable_id hH2 rfl h2_le_B)
  have hp1 : P {ω | K - ε < TauCeti.finiteMean ℝ (fun i ↦ (H i ω) ^ 2)} ≤
      ENNReal.ofReal (B / (ε ^ 2 * (n : ℝ))) := by
    have hL2_sq : MemLp (fun h : ℝ ↦ h ^ 2) 2 μH := by
      refine (memLp_two_iff_integrable_sq (measurable_id.pow_const 2).aestronglyMeasurable).mpr ?_
      simpa only [id_eq, show ∀ h : ℝ, (h ^ 2) ^ 2 = h ^ 4 by intro h; ring] using hInt4
    have hp1_sub : {ω | K - ε < TauCeti.finiteMean ℝ (fun i ↦ (H i ω) ^ 2)} ⊆
        {ω | ε ≤ |TauCeti.finiteMean ℝ (fun i ↦ (H i ω) ^ 2) - ∫ h, h ^ 2 ∂μH|} := by
      intro ω (hω : K - ε < TauCeti.finiteMean ℝ (fun i ↦ (H i ω) ^ 2))
      exact (by linarith : ε ≤
        TauCeti.finiteMean ℝ (fun i ↦ (H i ω) ^ 2) - ∫ h, h ^ 2 ∂μH).trans (le_abs_self _)
    exact (measure_mono hp1_sub).trans
      (hCheb (fun h : ℝ ↦ h ^ 2) (∫ h, h ^ 2 ∂μH) (measurable_id.pow_const 2) hL2_sq rfl
        (by simpa only [show ∀ h : ℝ, (h ^ 2) ^ 2 = h ^ 4 by intro h; ring] using h4_le_B))
  have hp2 : P {ω | TauCeti.finiteMean ℝ (fun i ↦ Real.exp (-(lamMax * H i ω))) < ε} ≤
      ENNReal.ofReal (B / (ε ^ 2 * (n : ℝ))) := by
    let φ : ℝ → ℝ := fun h ↦ Real.exp (-(lamMax * h))
    have hφ_meas : Measurable φ := (Real.continuous_exp.comp (continuous_const.mul
      continuous_id).neg).measurable
    have hφ_L2 : MemLp φ 2 μH := by
      refine (memLp_two_iff_integrable_sq hφ_meas.aestronglyMeasurable).mpr ?_
      refine (integrable_const (1 : ℝ)).mono' (hφ_meas.pow_const 2).aestronglyMeasurable ?_
      filter_upwards [hAE] with h hh
      have hexp : Real.exp (-(lamMax * h)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [Real.exp_pos (-(lamMax * h))]
    have hφ_sq : ∫ h, (φ h) ^ 2 ∂μH ≤ B := by
      refine le_trans ?_ h1_le_B
      calc ∫ h, (φ h) ^ 2 ∂μH
          ≤ ∫ _h, (1 : ℝ) ∂μH := by
            refine integral_mono_ae hφ_L2.integrable_sq (integrable_const 1) ?_
            filter_upwards [hAE] with h hh
            have hexp : Real.exp (-(lamMax * h)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
            nlinarith [Real.exp_pos (-(lamMax * h))]
        _ = 1 := by simp
    have hp2_sub : {ω | TauCeti.finiteMean ℝ (fun i ↦ φ (H i ω)) < ε} ⊆
        {ω | ε ≤ |TauCeti.finiteMean ℝ (fun i ↦ φ (H i ω)) -
          ProbabilityTheory.serviceLaplace μH lamMax|} := by
      intro ω (hω : TauCeti.finiteMean ℝ (fun i ↦ φ (H i ω)) < ε)
      exact (by linarith : ε ≤ -(TauCeti.finiteMean ℝ (fun i ↦ φ (H i ω)) -
        ProbabilityTheory.serviceLaplace μH lamMax)).trans (neg_le_abs _)
    exact (measure_mono hp2_sub).trans
      (hCheb φ (ProbabilityTheory.serviceLaplace μH lamMax) hφ_meas hφ_L2
        (ProbabilityTheory.serviceLaplace_apply μH lamMax).symm hφ_sq)
  have hsub : {ω | fcfsTruncEvent lamMax K ε (H · ω)} ⊆
      {ω | lamMax⁻¹ - ε < TauCeti.finiteMean ℝ (H · ω)} ∪
        ({ω | K - ε < TauCeti.finiteMean ℝ (fun i ↦ (H i ω) ^ 2)} ∪
          {ω | TauCeti.finiteMean ℝ (fun i ↦ Real.exp (-(lamMax * H i ω))) < ε}) := fun _ hω ↦ hω
  let S0 : Set Ω := {ω | lamMax⁻¹ - ε < TauCeti.finiteMean ℝ (H · ω)}
  let S1 : Set Ω := {ω | K - ε < TauCeti.finiteMean ℝ (fun i ↦ (H i ω) ^ 2)}
  let S2 : Set Ω := {ω | TauCeti.finiteMean ℝ (fun i ↦ Real.exp (-(lamMax * H i ω))) < ε}
  calc P {ω | fcfsTruncEvent lamMax K ε (H · ω)}
      ≤ P (S0 ∪ (S1 ∪ S2)) := measure_mono hsub
    _ ≤ P S0 + P (S1 ∪ S2) := measure_union_le S0 (S1 ∪ S2)
    _ ≤ P S0 + (P S1 + P S2) := add_le_add le_rfl (measure_union_le S1 S2)
    _ ≤ ENNReal.ofReal (B / (ε ^ 2 * (n : ℝ))) +
          (ENNReal.ofReal (B / (ε ^ 2 * (n : ℝ))) + ENNReal.ofReal (B / (ε ^ 2 * (n : ℝ)))) :=
        add_le_add hp0 (add_le_add hp1 hp2)
    _ = ENNReal.ofReal (3 * B / (ε ^ 2 * (n : ℝ))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- Uniform $O(1/n)$ mean-squared error bound for `fcfsTruncEstimator` under margin bounds
$\epsilon \le \lambda_{\max}^{-1} - \mathbb{E}[H]$, $\epsilon \le K - \mathbb{E}[H^2]$, and
$\epsilon \le f_H^*(\lambda_{\max})$. -/
theorem fcfs_theta_MSE_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lamMin lamMax K ε lam : ℝ}
    (hlamMin : 0 < lamMin) (hlam : lam ∈ allowableInterval lamMin lamMax)
    (hε1 : ε ≤ lamMax⁻¹ - ∫ h, h ∂μH) (hε2 : ε ≤ K - ∫ h, h ^ 2 ∂μH)
    (hε3 : ε ≤ ProbabilityTheory.serviceLaplace μH lamMax)
    {n : ℕ} [NeZero n] {H : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (H i) μH P) (hindep : Pairwise fun i j ↦ H i ⟂ᵢ[P] H j) :
    Integrable (fun ω ↦
        ‖fcfsTrueParam μH lam - fcfsTruncEstimator lamMin lamMax K ε lam (H · ω)‖ ^ 2) P ∧
      ∫ ω, ‖fcfsTrueParam μH lam - fcfsTruncEstimator lamMin lamMax K ε lam (H · ω)‖ ^ 2 ∂P ≤
        fcfsMSEBound μH lamMin / (n : ℝ) := by
  obtain ⟨hl, _⟩ := mem_allowableInterval_iff.mp hlam
  have hpos : 0 < lam := hlamMin.trans_le hl
  have hH2 : MemLp id 2 μH := hH4.mono_exponent (by norm_num)
  obtain ⟨hθ0_mem, hθ1_mem, hθ2_mem, hθ3_mem⟩ := mem_fcfsParamSpace_iff.mp
    (fcfsTrueParam_mem_fcfsParamSpace hsupp hH2 hlamMin hlam hε1 hε2 hε3)
  let pr0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let pr1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let pr2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 2
  let pr3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 3
  let X : Fin n → Ω → EuclideanSpace ℝ (Fin 4) := fun i ω ↦ fcfsObsVec lam (H i ω)
  let Z0 : Fin n → Ω → ℝ := fun i ω ↦ X i ω 0
  let Z1 : Fin n → Ω → ℝ := fun i ω ↦ X i ω 1
  let Z2 : Fin n → Ω → ℝ := fun i ω ↦ X i ω 2
  let Z3 : Fin n → Ω → ℝ := fun i ω ↦ X i ω 3
  have hf0 : Measurable (fun h : ℝ ↦ fcfsObsVec lam h 0) :=
    ((PiLp.continuous_apply 2 _ 0).comp
      (continuous_fcfsObsVec.comp (continuous_const.prodMk continuous_id))).measurable
  have hf1 : Measurable (fun h : ℝ ↦ fcfsObsVec lam h 1) :=
    ((PiLp.continuous_apply 2 _ 1).comp
      (continuous_fcfsObsVec.comp (continuous_const.prodMk continuous_id))).measurable
  have hf2 : Measurable (fun h : ℝ ↦ fcfsObsVec lam h 2) :=
    ((PiLp.continuous_apply 2 _ 2).comp
      (continuous_fcfsObsVec.comp (continuous_const.prodMk continuous_id))).measurable
  have hf3 : Measurable (fun h : ℝ ↦ fcfsObsVec lam h 3) :=
    ((PiLp.continuous_apply 2 _ 3).comp
      (continuous_fcfsObsVec.comp (continuous_const.prodMk continuous_id))).measurable
  have hL2_base := memLp_two_fcfsObsVec hsupp hH4 hpos.le
  have hZ0_L2 : ∀ i, MemLp (Z0 i) 2 P := fun i ↦ (hlaw i).memLp_comp (pr0.comp_memLp' hL2_base)
  have hZ1_L2 : ∀ i, MemLp (Z1 i) 2 P := fun i ↦ (hlaw i).memLp_comp (pr1.comp_memLp' hL2_base)
  have hZ2_L2 : ∀ i, MemLp (Z2 i) 2 P := fun i ↦ (hlaw i).memLp_comp (pr2.comp_memLp' hL2_base)
  have hZ3_L2 : ∀ i, MemLp (Z3 i) 2 P := fun i ↦ (hlaw i).memLp_comp (pr3.comp_memLp' hL2_base)
  have hUnb := integral_fcfsObsVec_eq_trueParam hsupp hH2 hpos.le
  have hZ0_mean : ∀ i, P[Z0 i] = fcfsTrueParam μH lam 0 := fun i ↦ by
    rw [fcfsTrueParam_zero]; exact ((hlaw i).integral_comp hf0.aestronglyMeasurable).trans hUnb.1
  have hZ1_mean : ∀ i, P[Z1 i] = fcfsTrueParam μH lam 1 := fun i ↦ by
    rw [fcfsTrueParam_one]; exact ((hlaw i).integral_comp hf1.aestronglyMeasurable).trans hUnb.2.1
  have hZ2_mean : ∀ i, P[Z2 i] = fcfsTrueParam μH lam 2 := fun i ↦ by
    rw [fcfsTrueParam_two]; exact ((hlaw i).integral_comp hf2.aestronglyMeasurable).trans hUnb.2.2.1
  have hZ3_mean : ∀ i, P[Z3 i] = fcfsTrueParam μH lam 3 := fun i ↦ by
    rw [fcfsTrueParam_three]
    exact ((hlaw i).integral_comp hf3.aestronglyMeasurable).trans hUnb.2.2.2.1
  have hZ0_ind : Pairwise fun i j ↦ Z0 i ⟂ᵢ[P] Z0 j := fun i j hij ↦ (hindep hij).comp hf0 hf0
  have hZ1_ind : Pairwise fun i j ↦ Z1 i ⟂ᵢ[P] Z1 j := fun i j hij ↦ (hindep hij).comp hf1 hf1
  have hZ2_ind : Pairwise fun i j ↦ Z2 i ⟂ᵢ[P] Z2 j := fun i j hij ↦ (hindep hij).comp hf2 hf2
  have hZ3_ind : Pairwise fun i j ↦ Z3 i ⟂ᵢ[P] Z3 j := fun i j hij ↦ (hindep hij).comp hf3 hf3
  have hpt : ∀ ω, ‖fcfsTrueParam μH lam - fcfsTruncEstimator lamMin lamMax K ε lam (H · ω)‖ ^ 2 ≤
      (TauCeti.finiteMean ℝ (Z0 · ω) - fcfsTrueParam μH lam 0) ^ 2 +
        (TauCeti.finiteMean ℝ (Z1 · ω) - fcfsTrueParam μH lam 1) ^ 2 +
        (TauCeti.finiteMean ℝ (Z2 · ω) - fcfsTrueParam μH lam 2) ^ 2 +
        (TauCeti.finiteMean ℝ (Z3 · ω) - fcfsTrueParam μH lam 3) ^ 2 := fun ω ↦ by
    rw [norm_sub_rev, norm_sq_fin4]
    have hc0 : |(fcfsTruncEstimator lamMin lamMax K ε lam (H · ω) -
        fcfsTrueParam μH lam) 0| ≤ |TauCeti.finiteMean ℝ (Z0 · ω) - fcfsTrueParam μH lam 0| := by
      simpa only [PiLp.sub_apply, fcfsTruncEstimator_zero, fcfsRawEstimator_coord] using
        abs_projIcc_sub_le hθ0_mem
    have hc1 : |(fcfsTruncEstimator lamMin lamMax K ε lam (H · ω) -
        fcfsTrueParam μH lam) 1| ≤ |TauCeti.finiteMean ℝ (Z1 · ω) - fcfsTrueParam μH lam 1| := by
      simpa only [PiLp.sub_apply, fcfsTruncEstimator_one, fcfsRawEstimator_coord] using
        abs_projIcc_sub_le hθ1_mem
    have hc2 : |(fcfsTruncEstimator lamMin lamMax K ε lam (H · ω) -
        fcfsTrueParam μH lam) 2| ≤ |TauCeti.finiteMean ℝ (Z2 · ω) - fcfsTrueParam μH lam 2| := by
      simpa only [PiLp.sub_apply, fcfsTruncEstimator_two, fcfsRawEstimator_coord] using
        abs_projIcc_sub_le hθ2_mem
    have hc3 : |(fcfsTruncEstimator lamMin lamMax K ε lam (H · ω) -
        fcfsTrueParam μH lam) 3| ≤ |TauCeti.finiteMean ℝ (Z3 · ω) - fcfsTrueParam μH lam 3| := by
      simpa only [PiLp.sub_apply, fcfsTruncEstimator_three, fcfsRawEstimator_coord] using
        abs_projIcc_sub_le hθ3_mem
    rw [← sq_abs ((fcfsTruncEstimator lamMin lamMax K ε lam (H · ω) - fcfsTrueParam μH lam) 0),
      ← sq_abs ((fcfsTruncEstimator lamMin lamMax K ε lam (H · ω) - fcfsTrueParam μH lam) 1),
      ← sq_abs ((fcfsTruncEstimator lamMin lamMax K ε lam (H · ω) - fcfsTrueParam μH lam) 2),
      ← sq_abs ((fcfsTruncEstimator lamMin lamMax K ε lam (H · ω) - fcfsTrueParam μH lam) 3),
      ← sq_abs (TauCeti.finiteMean ℝ (Z0 · ω) - fcfsTrueParam μH lam 0),
      ← sq_abs (TauCeti.finiteMean ℝ (Z1 · ω) - fcfsTrueParam μH lam 1),
      ← sq_abs (TauCeti.finiteMean ℝ (Z2 · ω) - fcfsTrueParam μH lam 2),
      ← sq_abs (TauCeti.finiteMean ℝ (Z3 · ω) - fcfsTrueParam μH lam 3)]
    exact add_le_add (add_le_add (add_le_add (pow_le_pow_left₀ (abs_nonneg _) hc0 2)
        (pow_le_pow_left₀ (abs_nonneg _) hc1 2)) (pow_le_pow_left₀ (abs_nonneg _) hc2 2))
      (pow_le_pow_left₀ (abs_nonneg _) hc3 2)
  have hMeanL2 : ∀ (Z : Fin n → Ω → ℝ) (m : ℝ), (∀ i, MemLp (Z i) 2 P) →
      MemLp (fun ω ↦ TauCeti.finiteMean ℝ (Z · ω) - m) 2 P := fun Z m hZ ↦ by
    rw [show (fun ω ↦ TauCeti.finiteMean ℝ (Z · ω) - m) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Z i ω - m by
      ext ω; simp [TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul, Fintype.card_fin]]
    exact ((memLp_finsetSum Finset.univ fun i _ ↦ hZ i).const_mul _).sub (memLp_const _)
  have hM0 := hMeanL2 Z0 (fcfsTrueParam μH lam 0) hZ0_L2
  have hM1 := hMeanL2 Z1 (fcfsTrueParam μH lam 1) hZ1_L2
  have hM2 := hMeanL2 Z2 (fcfsTrueParam μH lam 2) hZ2_L2
  have hM3 := hMeanL2 Z3 (fcfsTrueParam μH lam 3) hZ3_L2
  let f0 : Ω → ℝ := fun ω ↦ (TauCeti.finiteMean ℝ (Z0 · ω) - fcfsTrueParam μH lam 0) ^ 2
  let f1 : Ω → ℝ := fun ω ↦ (TauCeti.finiteMean ℝ (Z1 · ω) - fcfsTrueParam μH lam 1) ^ 2
  let f2 : Ω → ℝ := fun ω ↦ (TauCeti.finiteMean ℝ (Z2 · ω) - fcfsTrueParam μH lam 2) ^ 2
  let f3 : Ω → ℝ := fun ω ↦ (TauCeti.finiteMean ℝ (Z3 · ω) - fcfsTrueParam μH lam 3) ^ 2
  have hInt01 : Integrable (fun ω ↦ f0 ω + f1 ω) P := hM0.integrable_sq.add hM1.integrable_sq
  have hInt012 : Integrable (fun ω ↦ (f0 ω + f1 ω) + f2 ω) P := hInt01.add hM2.integrable_sq
  have hIntRhs : Integrable (fun ω ↦ f0 ω + f1 ω + f2 ω + f3 ω) P :=
    hInt012.add hM3.integrable_sq
  have hSmTrunc : AEStronglyMeasurable
      (fun ω ↦ ‖fcfsTrueParam μH lam - fcfsTruncEstimator lamMin lamMax K ε lam (H · ω)‖ ^ 2) P :=
    by
    have hprojMeas : ∀ (a b : ℝ) (Z : Fin n → Ω → ℝ) (m : ℝ),
        MemLp (fun ω ↦ TauCeti.finiteMean ℝ (Z · ω) - m) 2 P →
        AEStronglyMeasurable
          (fun ω ↦ ProbabilityTheory.projIcc a b (TauCeti.finiteMean ℝ (Z · ω))) P :=
      fun a b Z m hM ↦ (ProbabilityTheory.lipschitzWith_one_projIcc a b).continuous
        |>.comp_aestronglyMeasurable ((hM.add (memLp_const _)).aestronglyMeasurable.congr
          (Filter.Eventually.of_forall fun _ ↦ sub_add_cancel _ _))
    have hm0 := hprojMeas 0 (lamMax⁻¹ - ε) Z0 (fcfsTrueParam μH lam 0) hM0
    have hm1 := hprojMeas 0 (K - ε) Z1 (fcfsTrueParam μH lam 1) hM1
    have hm2 := hprojMeas ε 1 Z2 (fcfsTrueParam μH lam 2) hM2
    have hm3 := hprojMeas (-fcfsParamBound lamMin) 0 Z3 (fcfsTrueParam μH lam 3) hM3
    have heq :
        (fun ω ↦ ‖fcfsTrueParam μH lam - fcfsTruncEstimator lamMin lamMax K ε lam (H · ω)‖ ^ 2) =
          fun ω ↦
            (fcfsTrueParam μH lam 0 -
                ProbabilityTheory.projIcc 0 (lamMax⁻¹ - ε) (TauCeti.finiteMean ℝ (Z0 · ω))) ^ 2 +
              (fcfsTrueParam μH lam 1 -
                ProbabilityTheory.projIcc 0 (K - ε) (TauCeti.finiteMean ℝ (Z1 · ω))) ^ 2 +
              (fcfsTrueParam μH lam 2 -
                ProbabilityTheory.projIcc ε 1 (TauCeti.finiteMean ℝ (Z2 · ω))) ^ 2 +
              (fcfsTrueParam μH lam 3 -
                ProbabilityTheory.projIcc (-fcfsParamBound lamMin) 0
                  (TauCeti.finiteMean ℝ (Z3 · ω))) ^ 2 := by
      ext ω; rw [norm_sq_fin4]
      simp only [PiLp.sub_apply, fcfsTruncEstimator_zero, fcfsTruncEstimator_one,
        fcfsTruncEstimator_two, fcfsTruncEstimator_three, Z0, Z1, Z2, Z3, X]
      simp_rw [fcfsRawEstimator_coord]
    rw [heq]
    exact ((((aestronglyMeasurable_const.sub hm0).pow 2).add
      ((aestronglyMeasurable_const.sub hm1).pow 2)).add
      ((aestronglyMeasurable_const.sub hm2).pow 2)).add
      ((aestronglyMeasurable_const.sub hm3).pow 2)
  have hIntTrunc := hIntRhs.mono' hSmTrunc (Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  refine ⟨hIntTrunc, (integral_mono hIntTrunc hIntRhs hpt).trans ?_⟩
  rw [integral_add hInt012 hM3.integrable_sq, integral_add hInt01 hM2.integrable_sq,
    integral_add hM0.integrable_sq hM1.integrable_sq]
  dsimp only [f0, f1, f2, f3]
  rw [TauCeti.integral_finiteMean_sub_sq hZ0_L2 hZ0_mean hZ0_ind,
    TauCeti.integral_finiteMean_sub_sq hZ1_L2 hZ1_mean hZ1_ind,
    TauCeti.integral_finiteMean_sub_sq hZ2_L2 hZ2_mean hZ2_ind,
    TauCeti.integral_finiteMean_sub_sq hZ3_L2 hZ3_mean hZ3_ind,
    Fintype.card_fin, ← mul_add, ← mul_add, ← mul_add,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hAE : ∀ᵐ h ∂μH, 0 ≤ h := ae_nonneg_of_Iio_zero hsupp
  have hPerSample : ∀ i : Fin n,
      ∫ ω, (Z0 i ω - fcfsTrueParam μH lam 0) ^ 2 ∂P +
        ∫ ω, (Z1 i ω - fcfsTrueParam μH lam 1) ^ 2 ∂P +
        ∫ ω, (Z2 i ω - fcfsTrueParam μH lam 2) ^ 2 ∂P +
        ∫ ω, (Z3 i ω - fcfsTrueParam μH lam 3) ^ 2 ∂P ≤ fcfsMSEBound μH lamMin := fun i ↦ by
    rw [← hZ0_mean i, ← hZ1_mean i, ← hZ2_mean i, ← hZ3_mean i]
    have h0v : ∫ ω, (Z0 i ω - P[Z0 i]) ^ 2 ∂P ≤ ∫ h, h ^ 2 ∂μH := by
      have heq : ∫ ω, Z0 i ω ^ 2 ∂P = ∫ h, (fcfsObsVec lam h 0) ^ 2 ∂μH :=
        (hlaw i).integral_comp (hf0.pow_const 2).aestronglyMeasurable
      simp_rw [fcfsObsVec_zero] at heq
      exact (integral_sub_mean_sq_le (hZ0_L2 i)).trans heq.le
    have h1v : ∫ ω, (Z1 i ω - P[Z1 i]) ^ 2 ∂P ≤ ∫ h, h ^ 4 ∂μH := by
      have heq : ∫ ω, Z1 i ω ^ 2 ∂P = ∫ h, (fcfsObsVec lam h 1) ^ 2 ∂μH :=
        (hlaw i).integral_comp (hf1.pow_const 2).aestronglyMeasurable
      simp_rw [fcfsObsVec_one, show ∀ h : ℝ, (h ^ 2) ^ 2 = h ^ 4 by intro h; ring] at heq
      exact (integral_sub_mean_sq_le (hZ1_L2 i)).trans heq.le
    have h2v : ∫ ω, (Z2 i ω - P[Z2 i]) ^ 2 ∂P ≤ 1 := by
      have heq : ∫ ω, Z2 i ω ^ 2 ∂P = ∫ h, (fcfsObsVec lam h 2) ^ 2 ∂μH :=
        (hlaw i).integral_comp (hf2.pow_const 2).aestronglyMeasurable
      refine (integral_sub_mean_sq_le (hZ2_L2 i)).trans (heq ▸ ?_)
      calc ∫ h, (fcfsObsVec lam h 2) ^ 2 ∂μH
          ≤ ∫ _h, (1 : ℝ) ∂μH := by
            refine integral_mono_ae ((pr2.comp_memLp' hL2_base).integrable_sq)
              (integrable_const 1) ?_
            filter_upwards [hAE] with h hh
            rw [fcfsObsVec_two]
            have hexp : Real.exp (-(lam * h)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
            nlinarith [Real.exp_pos (-(lam * h))]
        _ = 1 := by simp
    have h3v : ∫ ω, (Z3 i ω - P[Z3 i]) ^ 2 ∂P ≤ fcfsParamBound lamMin ^ 2 := by
      have heq : ∫ ω, Z3 i ω ^ 2 ∂P = ∫ h, (fcfsObsVec lam h 3) ^ 2 ∂μH :=
        (hlaw i).integral_comp (hf3.pow_const 2).aestronglyMeasurable
      refine (integral_sub_mean_sq_le (hZ3_L2 i)).trans (heq ▸ ?_)
      calc ∫ h, (fcfsObsVec lam h 3) ^ 2 ∂μH
          ≤ ∫ _h, fcfsParamBound lamMin ^ 2 ∂μH := by
            refine integral_mono_ae ((pr3.comp_memLp' hL2_base).integrable_sq)
              (integrable_const _) ?_
            filter_upwards [hAE] with h hh
            rw [fcfsObsVec_three]
            have hle : h * Real.exp (-(lam * h)) ≤ fcfsParamBound lamMin := by
              have h1 : h * Real.exp (-(lam * h)) ≤ h * Real.exp (-(lamMin * h)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hh
              exact h1.trans (mul_exp_neg_mul_le_fcfsParamBound hlamMin h)
            have hnn : 0 ≤ h * Real.exp (-(lam * h)) := mul_nonneg hh (Real.exp_pos _).le
            nlinarith [fcfsParamBound_pos hlamMin]
        _ = fcfsParamBound lamMin ^ 2 := by simp
    rw [fcfsMSEBound_apply]; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  calc ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
        (∫ ω, (Z0 i ω - fcfsTrueParam μH lam 0) ^ 2 ∂P +
          ∫ ω, (Z1 i ω - fcfsTrueParam μH lam 1) ^ 2 ∂P +
          ∫ ω, (Z2 i ω - fcfsTrueParam μH lam 2) ^ 2 ∂P +
          ∫ ω, (Z3 i ω - fcfsTrueParam μH lam 3) ^ 2 ∂P)
      ≤ ((n : ℝ) ^ 2)⁻¹ * ∑ _i : Fin n, fcfsMSEBound μH lamMin :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hPerSample i) (by positivity)
    _ = fcfsMSEBound μH lamMin / (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']

private lemma fcfs_epsbound_components {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) {lamMin lamMax K ε : ℝ} (hlamMin : 0 < lamMin)
    (hlam_le : lamMin ≤ lamMax) (hε_pos : 0 < ε) (hε_lt : ε < (1 / 2) * min (lamMax⁻¹ - ∫ h, h ∂μH)
      (min (K - ∫ h, h ^ 2 ∂μH) (ProbabilityTheory.serviceLaplace μH lamMax))) :
    (ε ≤ lamMax⁻¹ - ∫ h, h ∂μH ∧ ε ≤ K - ∫ h, h ^ 2 ∂μH ∧
      ε ≤ ProbabilityTheory.serviceLaplace μH lamMax) ∧
      (0 ≤ lamMax⁻¹ - ε ∧ 0 ≤ K - ε ∧ ε ≤ 1) := by
  have h2ε : 2 * ε < min (lamMax⁻¹ - ∫ h, h ∂μH)
      (min (K - ∫ h, h ^ 2 ∂μH) (ProbabilityTheory.serviceLaplace μH lamMax)) := by linarith
  have hmin1 := lt_of_lt_of_le h2ε (min_le_left _ _)
  have hmin23 := lt_of_lt_of_le h2ε (min_le_right _ _)
  have hmin2 := lt_of_lt_of_le hmin23 (min_le_left _ _)
  have hmin3 := lt_of_lt_of_le hmin23 (min_le_right _ _)
  have hm1_nn : 0 ≤ ∫ h, h ∂μH := integral_nonneg_of_ae (ae_nonneg_of_Iio_zero hsupp)
  have hm2_nn : 0 ≤ ∫ h, h ^ 2 ∂μH := integral_nonneg fun _ ↦ sq_nonneg _
  have hlamMax_nn : 0 ≤ lamMax := (hlamMin.trans_le hlam_le).le
  have hf_le_one : ProbabilityTheory.serviceLaplace μH lamMax ≤ 1 :=
    ProbabilityTheory.serviceLaplace_le_one hsupp hlamMax_nn
  have hε1 : ε ≤ lamMax⁻¹ - ∫ h, h ∂μH := by linarith
  have hε2 : ε ≤ K - ∫ h, h ^ 2 ∂μH := by linarith
  have hε3 : ε ≤ ProbabilityTheory.serviceLaplace μH lamMax := by linarith
  exact ⟨⟨hε1, hε2, hε3⟩, ⟨by linarith, by linarith, hε3.trans hf_le_one⟩⟩

/-- **Lemma 4 (`\label{lem:theta_FD}`, single-epoch form)**: under `\eqref{eq:epsbound}`, the
mean-squared error of `fcfsTruncEstimator` is uniformly bounded by `fcfsMSEBound μH lamMin / n`
across all $\lambda \in [\lambda_{\min}, \lambda_{\max}]$ and $n \ge 1$. -/
theorem fcfs_theta_MSE {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lamMin lamMax K ε lam : ℝ}
    (hlamMin : 0 < lamMin) (hlam : lam ∈ allowableInterval lamMin lamMax) (hε_pos : 0 < ε)
    (hε_lt : ε < (1 / 2) * min (lamMax⁻¹ - ∫ h, h ∂μH)
      (min (K - ∫ h, h ^ 2 ∂μH) (ProbabilityTheory.serviceLaplace μH lamMax)))
    {n : ℕ} [NeZero n] {H : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (H i) μH P) (hindep : Pairwise fun i j ↦ H i ⟂ᵢ[P] H j) :
    Integrable (fun ω ↦
        ‖fcfsTrueParam μH lam - fcfsTruncEstimator lamMin lamMax K ε lam (H · ω)‖ ^ 2) P ∧
      ∫ ω, ‖fcfsTrueParam μH lam - fcfsTruncEstimator lamMin lamMax K ε lam (H · ω)‖ ^ 2 ∂P ≤
        fcfsMSEBound μH lamMin / (n : ℝ) := by
  have hlam_le : lamMin ≤ lamMax :=
    (mem_allowableInterval_iff.mp hlam).1.trans (mem_allowableInterval_iff.mp hlam).2
  obtain ⟨⟨hε1, hε2, hε3⟩, _⟩ := fcfs_epsbound_components hsupp hlamMin hlam_le hε_pos hε_lt
  exact fcfs_theta_MSE_of_le hsupp hH4 hlamMin hlam hε1 hε2 hε3 hlaw hindep

private lemma continuousOn_fcfsTrueParam {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) :
    ContinuousOn (fcfsTrueParam μH) (Set.Ioi 0) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp_continuousOn
    (continuousOn_pi.mpr fun j ↦ ?_)
  fin_cases j
  · change ContinuousOn (fun y : ℝ ↦ (fcfsTrueParam μH y).ofLp 0) (Set.Ioi 0)
    simp_rw [fcfsTrueParam_zero]; exact continuousOn_const
  · change ContinuousOn (fun y : ℝ ↦ (fcfsTrueParam μH y).ofLp 1) (Set.Ioi 0)
    simp_rw [fcfsTrueParam_one]; exact continuousOn_const
  · change ContinuousOn (fun y : ℝ ↦ (fcfsTrueParam μH y).ofLp 2) (Set.Ioi 0)
    simp_rw [fcfsTrueParam_two]
    exact fun lam hlam ↦
      (ProbabilityTheory.hasDerivAt_serviceLaplace hsupp hlam).continuousAt.continuousWithinAt
  · change ContinuousOn (fun y : ℝ ↦ (fcfsTrueParam μH y).ofLp 3) (Set.Ioi 0)
    simp_rw [fcfsTrueParam_three]
    exact fun lam hlam ↦
      (ProbabilityTheory.hasDerivAt_serviceLaplaceDeriv1 hsupp hlam).continuousAt.continuousWithinAt

/-- **Lemma 4 (`\label{lem:theta_FD}`, conditional filtration MSE bound)**: when epoch samples are
i.i.d. $\mu_H$ and independent of $\mathcal{F}_k$ while $\lambda^{\langle k \rangle}$ is
$\mathcal{F}_k$-measurable in $[\lambda_{\min}, \lambda_{\max}]$, the conditional MSE satisfies
$\mathbb{E}[\|\theta_{\lambda^{\langle k \rangle}} - \hat{\theta}^{\langle k \rangle}\|^2
\mid \mathcal{F}_k] \le C_2 / n^{\langle k \rangle}$ a.s. -/
theorem fcfs_condExp_theta_MSE {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH)
    {lamMin lamMax K ε : ℝ} (hlamMin : 0 < lamMin) (hlam_le : lamMin ≤ lamMax)
    (hε1 : ε ≤ lamMax⁻¹ - ∫ h, h ∂μH) (hε2 : ε ≤ K - ∫ h, h ^ 2 ∂μH)
    (hε3 : ε ≤ ProbabilityTheory.serviceLaplace μH lamMax)
    {ℱ : Filtration ℕ mΩ} {lamStep : ℕ → Ω → ℝ} {nStep : ℕ → ℕ}
    {H : (k : ℕ) → Fin (nStep k) → Ω → ℝ}
    (hnStep_pos : ∀ k, 0 < nStep k)
    (hlamStep_meas : ∀ k, StronglyMeasurable[ℱ k] (lamStep k))
    (hlamStep_mem : ∀ k ω, lamStep k ω ∈ allowableInterval lamMin lamMax)
    (hH_meas : ∀ k i, StronglyMeasurable[ℱ (k + 1)] (H k i))
    (hH_law : ∀ k i, HasLaw (H k i) μH P)
    (hH_iid : ∀ k, iIndepFun (fun i ω ↦ H k i ω) P)
    (hH_indep : ∀ k, ProbabilityTheory.Indep (ℱ k)
      (MeasurableSpace.comap (fun ω (i : Fin (nStep k)) ↦ H k i ω) inferInstance) P)
    (k : ℕ) :
    let θHat : Ω → EuclideanSpace ℝ (Fin 4) := fun ω ↦
      fcfsTruncEstimator lamMin lamMax K ε (lamStep k ω) (fun i ↦ H k i ω)
    Integrable (fun ω ↦ ‖fcfsTrueParam μH (lamStep k ω) - θHat ω‖ ^ 2) P ∧
      (P[fun ω ↦ ‖fcfsTrueParam μH (lamStep k ω) - θHat ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
        fun _ ↦ fcfsMSEBound μH lamMin / (nStep k : ℝ)) := by
  have _ : NeZero (nStep k) := ⟨(hnStep_pos k).ne'⟩
  have hSubIoi : allowableInterval lamMin lamMax ⊆ Set.Ioi 0 := fun lam hlam ↦
    hlamMin.trans_le (mem_allowableInterval_iff.mp hlam).1
  have hθ_clamped_cont : Continuous (fun lam ↦
      fcfsTrueParam μH (ProbabilityTheory.projIcc lamMin lamMax lam)) :=
    ((continuousOn_fcfsTrueParam hsupp).mono hSubIoi).comp_continuous
      (ProbabilityTheory.lipschitzWith_one_projIcc lamMin lamMax).continuous fun x ↦
      allowableInterval_eq_Icc lamMin lamMax ▸ ProbabilityTheory.projIcc_mem_Icc hlam_le x
  let Y : Ω → (Fin (nStep k) → ℝ) := fun ω i ↦ H k i ω
  have hY_meas : Measurable Y := measurable_pi_iff.mpr fun i ↦
    ((hH_meas k i).mono (ℱ.le (k + 1))).measurable
  let Φ : ℝ → (Fin (nStep k) → ℝ) → ℝ := fun lam y ↦
    ‖fcfsTrueParam μH lam - fcfsTruncEstimator lamMin lamMax K ε lam y‖ ^ 2
  let Φc : ℝ → (Fin (nStep k) → ℝ) → ℝ := fun lam y ↦
    ‖fcfsTrueParam μH (ProbabilityTheory.projIcc lamMin lamMax lam) -
      fcfsTruncEstimator lamMin lamMax K ε lam y‖ ^ 2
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
    have hΦc_cont : Continuous (Function.uncurry Φc) :=
      ((hθ_clamped_cont.comp continuous_fst).sub
        (continuous_fcfsTruncEstimator_prod lamMin lamMax K ε (nStep k))).norm.pow 2
    exact hΦc_cont.measurable.indicator
      ((allowableInterval_eq_Icc lamMin lamMax ▸ measurableSet_Icc).prod MeasurableSet.univ)
  refine integrable_and_condExp_le_of_indep (ℱ.le k) (hlamStep_meas k) (hlamStep_mem k) hY_meas
    (hH_indep k) hΦ_ind_meas (fun _ _ _ ↦ sq_nonneg _)
    (div_nonneg (fcfsMSEBound_pos μH lamMin).le (Nat.cast_nonneg _)) fun lam hlam ↦ ?_
  exact fcfs_theta_MSE_of_le hsupp hH4 hlamMin hlam hε1 hε2 hε3 (hH_law k)
    fun _ _ hij ↦ (hH_iid k).indepFun hij

/-! ### Proposition 5: End-to-End Projected SGD Convergence for Example 1 -/

private lemma allowableInterval_subset_subcrit {μH : Measure ℝ}
    (hsupp : μH (Set.Iio 0) = 0) {lamMin lamMax : ℝ} (hlamMin : 0 < lamMin)
    (hrhoMax : lamMax * ∫ h, h ∂μH < 1) :
    allowableInterval lamMin lamMax ⊆ {lam : ℝ | 0 < lam ∧ lam * ∫ h, h ∂μH < 1} := by
  have hm1_nn : 0 ≤ ∫ h, h ∂μH := integral_nonneg_of_ae (ae_nonneg_of_Iio_zero hsupp)
  intro lam hlam
  obtain ⟨hl, hu⟩ := mem_allowableInterval_iff.mp hlam
  exact ⟨hlamMin.trans_le hl, (mul_le_mul_of_nonneg_right hu hm1_nn).trans_lt hrhoMax⟩

private lemma stronglyMeasurable_fcfsTruncEstimator {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} (lamMin lamMax K ε : ℝ) {lamStep : ℕ → Ω → ℝ} {nStep : ℕ → ℕ}
    {H : (k : ℕ) → Fin (nStep k) → Ω → ℝ}
    (hlamStep_meas : ∀ k, StronglyMeasurable[ℱ k] (lamStep k))
    (hH_meas : ∀ k i, StronglyMeasurable[ℱ (k + 1)] (H k i)) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ fcfsTruncEstimator lamMin lamMax K ε (lamStep k ω) (fun i ↦ H k i ω)) := by
  have hPair : Measurable[ℱ (k + 1)] (fun ω (i : Fin (nStep k)) ↦ H k i ω) :=
    (@measurable_pi_iff Ω _ _ (ℱ (k + 1)) _).mpr fun i ↦ (hH_meas k i).measurable
  have hZm : Measurable[ℱ (k + 1)] (fun ω ↦ (lamStep k ω, fun i ↦ H k i ω)) :=
    ((hlamStep_meas k).mono (ℱ.mono k.le_succ)).measurable.prodMk hPair
  exact ((continuous_fcfsTruncEstimator_prod lamMin lamMax K ε
    (nStep k)).measurable.comp hZm).stronglyMeasurable

private lemma fcfs_regularity_stationary_interior {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH)
    {lamMin lamMax lamStar : ℝ} {κ κ' : ℝ → ℝ}
    (hlamMin : 0 < lamMin) (hrhoMax : lamMax * ∫ h, h ∂μH < 1)
    (hκ_conv : ConvexOn ℝ (allowableInterval lamMin lamMax) κ)
    (hκ_deriv : ∀ lam ∈ allowableInterval lamMin lamMax,
      HasDerivWithinAt κ (κ' lam) (allowableInterval lamMin lamMax) lam)
    (hlamStar_gt : lamMin < lamStar) (hlamStar_lt : lamStar < lamMax)
    (hMin : IsMinOn (stationaryObjective (fcfsMeanAoI μH) κ)
      (allowableInterval lamMin lamMax) lamStar) :
    fcfsGrad lamStar (fcfsTrueParam μH lamStar) + κ' lamStar = 0 ∧
      ∀ lam ∈ allowableInterval lamMin lamMax,
        fcfsGrad lam (fcfsTrueParam μH lam) + κ' lam = 0 → lam = lamStar := by
  have hSubRegion := allowableInterval_subset_subcrit hsupp hlamMin hrhoMax
  have hAoI_sconv : StrictConvexOn ℝ (allowableInterval lamMin lamMax) (fcfsMeanAoI μH) :=
    (thm_FD_convex_region hsupp hH2).subset hSubRegion (convex_allowableInterval _ _)
  have hF_sconv : StrictConvexOn ℝ (allowableInterval lamMin lamMax)
      (stationaryObjective (fcfsMeanAoI μH) κ) := by
    rw [stationaryObjective_def]; exact hAoI_sconv.add_convexOn hκ_conv
  have hF_deriv : ∀ lam ∈ allowableInterval lamMin lamMax,
      HasDerivWithinAt (stationaryObjective (fcfsMeanAoI μH) κ)
        (fcfsGrad lam (fcfsTrueParam μH lam) + κ' lam) (allowableInterval lamMin lamMax) lam :=
    fun lam hlam ↦ hasDerivWithinAt_stationaryObjective
      (hasDerivAt_fcfsMeanAoI hsupp hH2 (hSubRegion hlam).1 (hSubRegion hlam).2).hasDerivWithinAt
      (hκ_deriv lam hlam)
  have hIcc_nhds : allowableInterval lamMin lamMax ∈ 𝓝 lamStar := by
    rw [allowableInterval_eq_Icc]; exact Icc_mem_nhds hlamStar_gt hlamStar_lt
  have hZero : fcfsGrad lamStar (fcfsTrueParam μH lamStar) + κ' lamStar = 0 :=
    (hMin.isLocalMin hIcc_nhds).hasDerivAt_eq_zero
      ((hF_deriv lamStar (mem_allowableInterval_iff.mpr
        ⟨hlamStar_gt.le, hlamStar_lt.le⟩)).hasDerivAt hIcc_nhds)
  refine ⟨hZero, fun lam hlam hzero ↦ ?_⟩
  have hcoerc : ∀ x ∈ Set.Icc lamMin lamMax, x ≠ lamStar →
      0 < (x - lamStar) * (fcfsGrad x (fcfsTrueParam μH x) + κ' x) := by
    refine ProbabilityTheory.pos_mul_deriv_of_strictConvexOn_isMinOn_Icc
      (allowableInterval_eq_Icc lamMin lamMax ▸ hF_sconv) ?_
      ⟨hlamStar_gt.le, hlamStar_lt.le⟩ (allowableInterval_eq_Icc lamMin lamMax ▸ hMin)
    intro x hx; rw [← allowableInterval_eq_Icc] at hx ⊢; exact hF_deriv x hx
  by_contra hne
  have hpos := hcoerc lam (allowableInterval_eq_Icc lamMin lamMax ▸ hlam) hne
  rw [hzero, mul_zero] at hpos; exact lt_irrefl 0 hpos

/-- Complete verification of `RegularityAssumptions` for Example 1 under Proposition 5's
hypotheses and `\eqref{eq:epsbound}`. -/
theorem regularityAssumptions_fcfs {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH)
    {lamMin lamMax K ε lamStar : ℝ} {κ κ' : ℝ → ℝ}
    {ℱ : Filtration ℕ mΩ} {lamStep : ℕ → Ω → ℝ} {nStep : ℕ → ℕ}
    {H : (k : ℕ) → Fin (nStep k) → Ω → ℝ}
    (hlamMin : 0 < lamMin) (hlamStar_gt : lamMin < lamStar) (hlamStar_lt : lamStar < lamMax)
    (hrhoMax : lamMax * ∫ h, h ∂μH < 1)
    (hε_pos : 0 < ε)
    (hε_lt : ε < (1 / 2) * min (lamMax⁻¹ - ∫ h, h ∂μH)
      (min (K - ∫ h, h ^ 2 ∂μH) (ProbabilityTheory.serviceLaplace μH lamMax)))
    (hκ_mono : MonotoneOn κ (allowableInterval lamMin lamMax))
    (hκ_conv : ConvexOn ℝ (allowableInterval lamMin lamMax) κ)
    (hκ_deriv : ∀ lam ∈ allowableInterval lamMin lamMax,
      HasDerivWithinAt κ (κ' lam) (allowableInterval lamMin lamMax) lam)
    (hMin : IsMinOn (stationaryObjective (fcfsMeanAoI μH) κ)
      (allowableInterval lamMin lamMax) lamStar)
    (hnStep_pos : ∀ k, 0 < nStep k)
    (hlamStep_meas : ∀ k, StronglyMeasurable[ℱ k] (lamStep k))
    (hlamStep_mem : ∀ k ω, lamStep k ω ∈ allowableInterval lamMin lamMax)
    (hH_meas : ∀ k i, StronglyMeasurable[ℱ (k + 1)] (H k i))
    (hH_law : ∀ k i, HasLaw (H k i) μH P)
    (hH_iid : ∀ k, iIndepFun (fun i ω ↦ H k i ω) P)
    (hH_indep : ∀ k, ProbabilityTheory.Indep (ℱ k)
      (MeasurableSpace.comap (fun ω (i : Fin (nStep k)) ↦ H k i ω) inferInstance) P) :
    RegularityAssumptions 4 P lamMin lamMax (fcfsMeanAoI μH) κ κ' fcfsGrad
      (fcfsParamSpace lamMin lamMax K ε) (fcfsTrueParam μH) lamStar ℱ lamStep
      (fun k ω ↦ fcfsTruncEstimator lamMin lamMax K ε (lamStep k ω) (fun i ↦ H k i ω))
      nStep := by
  have hlam_lt : lamMin < lamMax := hlamStar_gt.trans hlamStar_lt
  have hH2 : MemLp id 2 μH := hH4.mono_exponent (by norm_num)
  have hSubRegion := allowableInterval_subset_subcrit hsupp hlamMin hrhoMax
  obtain ⟨⟨hε1, hε2, hε3⟩, ⟨hε1_nn, hε2_nn, hε3_le⟩⟩ :=
    fcfs_epsbound_components hsupp hlamMin hlam_lt.le hε_pos hε_lt
  obtain ⟨hZero, hUnique⟩ := fcfs_regularity_stationary_interior hsupp hH2 hlamMin hrhoMax
    hκ_conv hκ_deriv hlamStar_gt hlamStar_lt hMin
  have hCondMSE := fun k ↦
    fcfs_condExp_theta_MSE hsupp hH4 hlamMin hlam_lt.le hε1 hε2 hε3 hnStep_pos hlamStep_meas
      hlamStep_mem hH_meas hH_law hH_iid hH_indep k
  have hθHat_meas := stronglyMeasurable_fcfsTruncEstimator lamMin lamMax K ε hlamStep_meas hH_meas
  exact
    { hlam_pos := hlamMin, hlam_lt := hlam_lt, hκ_mono := hκ_mono, hκ_conv := hκ_conv,
      hκ_deriv := hκ_deriv, hAoI_contDiff := (contDiffOn_fcfsMeanAoI hsupp hH2).mono hSubRegion,
      hθ_mem := fun _ hlam ↦ fcfsTrueParam_mem_fcfsParamSpace hsupp hH2 hlamMin hlam hε1 hε2 hε3,
      hAoI_grad := fun _ hlam ↦
        (hasDerivAt_fcfsMeanAoI hsupp hH2 (hSubRegion hlam).1 (hSubRegion hlam).2).hasDerivWithinAt,
      hlamStar_mem := mem_allowableInterval_iff.mpr ⟨hlamStar_gt.le, hlamStar_lt.le⟩,
      hlamStar_zero := hZero, hlamStar_unique := hUnique,
      hg_meas := (continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_uncurry_fcfsGrad hlamMin hε_pos)).measurable,
      hLips := fcfs_g_lip hlamMin hε_pos, hlamStep_meas := hlamStep_meas,
      hlamStep_mem := hlamStep_mem, hθHat_meas := hθHat_meas,
      hθHat_mem := fun _ _ ↦
        fcfsTruncEstimator_mem_fcfsParamSpace hlamMin (hlamMin.trans hlam_lt) hε_pos
          hε1_nn hε2_nn hε3_le _ _,
      hnStep_pos := hnStep_pos, hMSE_int := fun k ↦ (hCondMSE k).1,
      hMSE := ⟨fcfsMSEBound μH lamMin, fcfsMSEBound_pos μH lamMin, fun k ↦ (hCondMSE k).2⟩ }

/-- **Proposition 5**: under $\lambda_{\min} < \lambda_* <
\lambda_{\max}$, $\mathbb{E}[H^4] < \infty$, $\lambda_{\max} \mathbb{E}[H] < 1$,
$\mathbb{E}[H^2] < K$, and $\epsilon > 0$ satisfying `\eqref{eq:epsbound}`, the projected SGD
iterates for Example 1 converge almost surely to $\lambda_*$. -/
theorem prop_FD_convergence {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH)
    {lamMin lamMax K ε lamStar c₁ α c₂ β : ℝ} {κ κ' : ℝ → ℝ}
    {ℱ : Filtration ℕ mΩ} {lamStep : ℕ → Ω → ℝ} {nStep : ℕ → ℕ}
    {H : (k : ℕ) → Fin (nStep k) → Ω → ℝ}
    (hlamMin : 0 < lamMin) (hlamStar_gt : lamMin < lamStar) (hlamStar_lt : lamStar < lamMax)
    (hrhoMax : lamMax * ∫ h, h ∂μH < 1)
    (hε_pos : 0 < ε)
    (hε_lt : ε < (1 / 2) * min (lamMax⁻¹ - ∫ h, h ∂μH)
      (min (K - ∫ h, h ^ 2 ∂μH) (ProbabilityTheory.serviceLaplace μH lamMax)))
    (hκ_mono : MonotoneOn κ (allowableInterval lamMin lamMax))
    (hκ_conv : ConvexOn ℝ (allowableInterval lamMin lamMax) κ)
    (hκ_deriv : ∀ lam ∈ allowableInterval lamMin lamMax,
      HasDerivWithinAt κ (κ' lam) (allowableInterval lamMin lamMax) lam)
    (hMin : IsMinOn (stationaryObjective (fcfsMeanAoI μH) κ)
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
      sgdStep lamMin lamMax fcfsGrad κ' (sgdStepSize c₁ α k) (lamStep k ω)
        (fcfsTruncEstimator lamMin lamMax K ε (lamStep k ω) (fun i ↦ H k i ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ lamStep k ω) atTop (𝓝 lamStar) := by
  have hnStep_pos : ∀ k, 0 < nStep k := fun k ↦
    Nat.cast_pos.mp ((sgdSampleScale_pos hc₂ β k).trans_le (hnStep k))
  have hReg := regularityAssumptions_fcfs hsupp hH4 hlamMin hlamStar_gt hlamStar_lt hrhoMax hε_pos
    hε_lt hκ_mono hκ_conv hκ_deriv hMin hnStep_pos hlamStep_meas hlamStep_mem hH_meas hH_law
    hH_iid hH_indep
  exact thm_SGD_convergence_2 hReg hMin hc₁ hα_gt hα_le hc₂ hβ hnStep hIter

/-- Boundary-inclusive strict-convexity convergence theorem for Example 1: almost-sure
convergence $\lambda^{\langle k \rangle} \to \lambda_*$ for any constrained minimizer
$\lambda_* \in [\lambda_{\min}, \lambda_{\max}]$. -/
theorem prop_FD_convergence_region {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH)
    {lamMin lamMax K ε lamStar c₁ α c₂ β : ℝ} {κ κ' : ℝ → ℝ}
    {ℱ : Filtration ℕ mΩ} {lamStep : ℕ → Ω → ℝ} {nStep : ℕ → ℕ}
    {H : (k : ℕ) → Fin (nStep k) → Ω → ℝ}
    (hlamMin : 0 < lamMin) (hlam_lt : lamMin < lamMax)
    (hrhoMax : lamMax * ∫ h, h ∂μH < 1)
    (hε_pos : 0 < ε)
    (hε_lt : ε < (1 / 2) * min (lamMax⁻¹ - ∫ h, h ∂μH)
      (min (K - ∫ h, h ^ 2 ∂μH) (ProbabilityTheory.serviceLaplace μH lamMax)))
    (hκ_conv : ConvexOn ℝ (allowableInterval lamMin lamMax) κ)
    (hκ_deriv : ∀ lam ∈ allowableInterval lamMin lamMax,
      HasDerivWithinAt κ (κ' lam) (allowableInterval lamMin lamMax) lam)
    (hlamStar_mem : lamStar ∈ allowableInterval lamMin lamMax)
    (hMin : IsMinOn (stationaryObjective (fcfsMeanAoI μH) κ)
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
      sgdStep lamMin lamMax fcfsGrad κ' (sgdStepSize c₁ α k) (lamStep k ω)
        (fcfsTruncEstimator lamMin lamMax K ε (lamStep k ω) (fun i ↦ H k i ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ lamStep k ω) atTop (𝓝 lamStar) := by
  have hnStep_pos : ∀ k, 0 < nStep k := fun k ↦
    Nat.cast_pos.mp ((sgdSampleScale_pos hc₂ β k).trans_le (hnStep k))
  have hH2 : MemLp id 2 μH := hH4.mono_exponent (by norm_num)
  have hSubRegion := allowableInterval_subset_subcrit hsupp hlamMin hrhoMax
  obtain ⟨⟨hε1, hε2, hε3⟩, ⟨hε1_nn, hε2_nn, hε3_le⟩⟩ :=
    fcfs_epsbound_components hsupp hlamMin hlam_lt.le hε_pos hε_lt
  have hCondMSE := fun k ↦
    fcfs_condExp_theta_MSE hsupp hH4 hlamMin hlam_lt.le hε1 hε2 hε3 hnStep_pos hlamStep_meas
      hlamStep_mem hH_meas hH_law hH_iid hH_indep k
  have hθHat_meas := stronglyMeasurable_fcfsTruncEstimator lamMin lamMax K ε hlamStep_meas hH_meas
  exact thm_SGD_convergence_of_strictConvexOn hlam_lt hκ_conv hκ_deriv
    ((contDiffOn_fcfsMeanAoI hsupp hH2).mono hSubRegion)
    ((thm_FD_convex_region hsupp hH2).subset hSubRegion (convex_allowableInterval _ _))
    (fun _ hlam ↦ fcfsTrueParam_mem_fcfsParamSpace hsupp hH2 hlamMin hlam hε1 hε2 hε3)
    (fun _ hlam ↦
      (hasDerivAt_fcfsMeanAoI hsupp hH2 (hSubRegion hlam).1 (hSubRegion hlam).2).hasDerivWithinAt)
    hlamStar_mem hMin
    (continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_uncurry_fcfsGrad hlamMin hε_pos)).measurable
    (fcfs_g_lip hlamMin hε_pos) hlamStep_meas hlamStep_mem hθHat_meas
    (fun _ _ ↦ fcfsTruncEstimator_mem_fcfsParamSpace hlamMin (hlamMin.trans hlam_lt) hε_pos
      hε1_nn hε2_nn hε3_le _ _)
    (fun k ↦ (hCondMSE k).1)
    ⟨fcfsMSEBound μH lamMin, fcfsMSEBound_pos μH lamMin, fun k ↦ (hCondMSE k).2⟩
    hc₁ hα_gt hα_le hc₂ hβ hnStep hIter

/-- Monitor-side end-to-end convergence theorem: when SGD updates use service times recovered from
observed FCFS delays $D_j^{\langle k \rangle}$ and inter-generation intervals
$G_j^{\langle k \rangle}$ via `fcfsRecoveredService`, $\lambda^{\langle k \rangle} \to
\lambda_*$ almost surely. -/
theorem prop_FD_convergence_of_recovered {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH)
    {lamMin lamMax K ε lamStar c₁ α c₂ β : ℝ} {κ κ' : ℝ → ℝ}
    {ℱ : Filtration ℕ mΩ} {lamStep : ℕ → Ω → ℝ} {nStep : ℕ → ℕ}
    {w₀ : ℕ → Ω → ℝ} {Hfull D G : ℕ → ℕ → Ω → ℝ}
    (hDelay : ∀ k ω n, D k n ω = fcfsDelay (w₀ k ω) (fun j ↦ Hfull k j ω) (fun j ↦ G k j ω) n)
    (hlamMin : 0 < lamMin) (hlamStar_gt : lamMin < lamStar) (hlamStar_lt : lamStar < lamMax)
    (hrhoMax : lamMax * ∫ h, h ∂μH < 1)
    (hε_pos : 0 < ε)
    (hε_lt : ε < (1 / 2) * min (lamMax⁻¹ - ∫ h, h ∂μH)
      (min (K - ∫ h, h ^ 2 ∂μH) (ProbabilityTheory.serviceLaplace μH lamMax)))
    (hκ_mono : MonotoneOn κ (allowableInterval lamMin lamMax))
    (hκ_conv : ConvexOn ℝ (allowableInterval lamMin lamMax) κ)
    (hκ_deriv : ∀ lam ∈ allowableInterval lamMin lamMax,
      HasDerivWithinAt κ (κ' lam) (allowableInterval lamMin lamMax) lam)
    (hMin : IsMinOn (stationaryObjective (fcfsMeanAoI μH) κ)
      (allowableInterval lamMin lamMax) lamStar)
    (hlamStep_meas : ∀ k, StronglyMeasurable[ℱ k] (lamStep k))
    (hlamStep_mem : ∀ k ω, lamStep k ω ∈ allowableInterval lamMin lamMax)
    (hH_meas : ∀ k (i : Fin (nStep k)), StronglyMeasurable[ℱ (k + 1)] (Hfull k (i + 1)))
    (hH_law : ∀ k (i : Fin (nStep k)), HasLaw (Hfull k (i + 1)) μH P)
    (hH_iid : ∀ k, iIndepFun (fun (i : Fin (nStep k)) ω ↦ Hfull k (i + 1) ω) P)
    (hH_indep : ∀ k, ProbabilityTheory.Indep (ℱ k)
      (MeasurableSpace.comap (fun ω (i : Fin (nStep k)) ↦ Hfull k (i + 1) ω) inferInstance) P)
    (hc₁ : 0 < c₁) (hα_gt : 1 / 2 < α) (hα_le : α ≤ 1)
    (hc₂ : 0 < c₂) (hβ : 2 * (1 - α) < β)
    (hnStep : ∀ k, sgdSampleScale c₂ β k ≤ (nStep k : ℝ))
    (hIter : ∀ k, lamStep (k + 1) =ᵐ[P] fun ω ↦
      sgdStep lamMin lamMax fcfsGrad κ' (sgdStepSize c₁ α k) (lamStep k ω)
        (fcfsTruncEstimator lamMin lamMax K ε (lamStep k ω)
          (fun (i : Fin (nStep k)) ↦
            fcfsRecoveredService (fun j ↦ D k j ω) (fun j ↦ G k j ω) i))) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ lamStep k ω) atTop (𝓝 lamStar) := by
  have hRec : ∀ k ω (i : Fin (nStep k)),
      fcfsRecoveredService (fun j ↦ D k j ω) (fun j ↦ G k j ω) i = Hfull k (i + 1) ω := by
    intro k ω i
    have hD_eq : (fun j ↦ D k j ω) =
        fcfsDelay (w₀ k ω) (fun j ↦ Hfull k j ω) (fun j ↦ G k j ω) := funext (hDelay k ω)
    rw [hD_eq, fcfsRecoveredService_eq]
  refine prop_FD_convergence hsupp hH4 hlamMin hlamStar_gt hlamStar_lt hrhoMax hε_pos hε_lt
    hκ_mono hκ_conv hκ_deriv hMin hlamStep_meas hlamStep_mem hH_meas hH_law hH_iid hH_indep
    hc₁ hα_gt hα_le hc₂ hβ hnStep ?_
  intro k
  refine (hIter k).trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp_rw [hRec k ω]

/-- Existence of a threshold $\epsilon > 0$ satisfying `\eqref{eq:epsbound}` whenever
$0 < \lambda_{\max}$, $\lambda_{\max} \mathbb{E}[H] < 1$, and $\mathbb{E}[H^2] < K$. -/
theorem exists_eps_fcfs_eq {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) {lamMax K : ℝ} (hlamMax : 0 < lamMax)
    (hrhoMax : lamMax * ∫ h, h ∂μH < 1) (hK : ∫ h, h ^ 2 ∂μH < K) :
    ∃ ε > 0, ε < (1 / 2) * min (lamMax⁻¹ - ∫ h, h ∂μH)
      (min (K - ∫ h, h ^ 2 ∂μH) (ProbabilityTheory.serviceLaplace μH lamMax)) := by
  have h1 : 0 < lamMax⁻¹ - ∫ h, h ∂μH := by
    rw [sub_pos, ← one_div, lt_div_iff₀ hlamMax]; rwa [mul_comm] at hrhoMax
  have h2 : 0 < K - ∫ h, h ^ 2 ∂μH := sub_pos.mpr hK
  have h3 : 0 < ProbabilityTheory.serviceLaplace μH lamMax :=
    ProbabilityTheory.serviceLaplace_pos hsupp hlamMax.le
  set m : ℝ := (1 / 2) * min (lamMax⁻¹ - ∫ h, h ∂μH)
    (min (K - ∫ h, h ^ 2 ∂μH) (ProbabilityTheory.serviceLaplace μH lamMax))
  have hm : 0 < m := by positivity
  exact ⟨m / 2, by positivity, by linarith⟩

/-- Existence and uniqueness of the optimal generation rate $\lambda_* \in [\lambda_{\min},
\lambda_{\max}]$ in Example 1. -/
theorem existsUnique_minimizer_fcfs {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH)
    {lamMin lamMax : ℝ} {κ κ' : ℝ → ℝ} (hlamMin : 0 < lamMin) (hlam_lt : lamMin < lamMax)
    (hrhoMax : lamMax * ∫ h, h ∂μH < 1)
    (hκ_conv : ConvexOn ℝ (allowableInterval lamMin lamMax) κ)
    (hκ_deriv : ∀ lam ∈ allowableInterval lamMin lamMax,
      HasDerivWithinAt κ (κ' lam) (allowableInterval lamMin lamMax) lam) :
    ∃! lamStar, lamStar ∈ allowableInterval lamMin lamMax ∧
      IsMinOn (stationaryObjective (fcfsMeanAoI μH) κ)
        (allowableInterval lamMin lamMax) lamStar := by
  have hSubRegion := allowableInterval_subset_subcrit hsupp hlamMin hrhoMax
  exact existsUnique_isMinOn_stationaryObjective_of_strictConvexOn hlam_lt.le
    ((contDiffOn_fcfsMeanAoI hsupp hH2).mono hSubRegion).continuousOn
    ((thm_FD_convex_region hsupp hH2).subset hSubRegion (convex_allowableInterval _ _))
    hκ_conv hκ_deriv

/-! ### Intended-Domain $M/M/1$ Non-Vacuity Witness -/

private def fcfsWitnessBlock : ℕ → Type
  | 0 => Unit
  | k + 1 => Fin (sgdSampleCount 1 2 k) → ℝ

private local instance instMeasurableSpaceFcfsWitnessBlock :
    (m : ℕ) → MeasurableSpace (fcfsWitnessBlock m)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | k + 1 => inferInstanceAs (MeasurableSpace (Fin (sgdSampleCount 1 2 k) → ℝ))

private noncomputable def fcfsWitnessBlockMeasure : (m : ℕ) → Measure (fcfsWitnessBlock m)
  | 0 => Measure.dirac ()
  | k + 1 => Measure.pi fun _ : Fin (sgdSampleCount 1 2 k) ↦ ProbabilityTheory.expMeasure 1

private local instance instIsProbFcfsWitnessBlock (m : ℕ) :
    IsProbabilityMeasure (fcfsWitnessBlockMeasure m) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    isProbabilityMeasure_expMeasure one_pos
  cases m with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ k => exact Measure.pi.instIsProbabilityMeasure _

private lemma measurable_fcfsSgdStep (lamMin lamMax c γ : ℝ) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦
      sgdStep lamMin lamMax fcfsGrad (fun _ ↦ c) γ p.1 p.2) := by
  have h0 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦ p.2 0) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 0).comp continuous_snd).measurable
  have h1 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦ p.2 1) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 1).comp continuous_snd).measurable
  have h2 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦ p.2 2) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 2).comp continuous_snd).measurable
  have h3 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦ p.2 3) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 3).comp continuous_snd).measurable
  have hg : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦ fcfsGrad p.1 p.2) := by
    have hsub : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦ 1 - p.1 * p.2 0) :=
      measurable_const.sub (measurable_fst.mul h0)
    have ht1 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦
        p.2 1 / (2 * (1 - p.1 * p.2 0) ^ 2)) :=
      h1.div ((hsub.pow_const 2).const_mul 2)
    have ht2 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦
        p.2 3 / (p.1 * (p.2 2) ^ 2)) := h3.div (measurable_fst.mul (h2.pow_const 2))
    have ht3 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦
        (1 : ℝ) / (p.1 ^ 2 * p.2 2)) := measurable_const.div ((measurable_fst.pow_const 2).mul h2)
    have ht4 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦
        (p.2 0 * p.2 3) / (p.2 2) ^ 2) := (h0.mul h3).div (h2.pow_const 2)
    have heqGrad : (fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦ fcfsGrad p.1 p.2) =
        fun p ↦ p.2 1 / (2 * (1 - p.1 * p.2 0) ^ 2) - p.2 3 / (p.1 * (p.2 2) ^ 2) -
          (1 : ℝ) / (p.1 ^ 2 * p.2 2) + (p.2 0 * p.2 3) / (p.2 2) ^ 2 :=
      funext fun p ↦ fcfsGrad_apply p.1 p.2
    rw [heqGrad]
    exact ((ht1.sub ht2).sub ht3).add ht4
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin 4) ↦
      sgdStep lamMin lamMax fcfsGrad (fun _ ↦ c) γ p.1 p.2) =
      fun p ↦ ProbabilityTheory.projIcc lamMin lamMax (p.1 - γ * (fcfsGrad p.1 p.2 + c)) := by
    ext p; rw [sgdStep_apply, sgdEstGrad_apply, projAllowable_eq_projIcc]
  rw [heq]
  exact (ProbabilityTheory.lipschitzWith_one_projIcc lamMin lamMax).continuous.measurable.comp
    (measurable_fst.sub ((hg.add measurable_const).const_mul γ))

private noncomputable def fcfsWitnessIter : ℕ → ((m : ℕ) → fcfsWitnessBlock m) → ℝ
  | 0, _ => 2 / 3
  | k + 1, ω =>
    sgdStep (1 / 4) (3 / 4) fcfsGrad (fun _ ↦ 1) (sgdStepSize 1 1 k) (fcfsWitnessIter k ω)
      (fcfsTruncEstimator (1 / 4) (3 / 4) 3 (1 / 20) (fcfsWitnessIter k ω) (ω (k + 1)))

/-- Concrete intended-domain non-vacuity witness for `prop_FD_convergence`: on an infinite
product probability space of epoch service-time blocks under $\mu_H = \mathrm{Exp}(1)$ with
$\mathcal{L} = [1/4, 3/4]$, $\kappa(\lambda) = \lambda$, $K = 3$, $\epsilon = 1 / 20$, and
unique interior minimizer $\lambda_* = 1 / 2$, all hypotheses of `prop_FD_convergence` hold
jointly and $\lambda^{\langle k \rangle} \to 1 / 2$ almost surely. -/
theorem exists_fcfs_convergence_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (lamStep : ℕ → Ω → ℝ)
      (H : (k : ℕ) → Fin (sgdSampleCount 1 2 k) → Ω → ℝ),
      let μH : Measure ℝ := ProbabilityTheory.expMeasure 1
      let κ : ℝ → ℝ := id
      let κ' : ℝ → ℝ := fun _ ↦ 1
      let ε : ℝ := 1 / 20
      let K : ℝ := 3
      μH (Set.Iio 0) = 0 ∧
      MemLp id 4 μH ∧
      (3 / 4 : ℝ) * ∫ h, h ∂μH < 1 ∧
      ∫ h, h ^ 2 ∂μH < K ∧
      ε < (1 / 2) * min ((3 / 4 : ℝ)⁻¹ - ∫ h, h ∂μH)
        (min (K - ∫ h, h ^ 2 ∂μH) (ProbabilityTheory.serviceLaplace μH (3 / 4))) ∧
      (∀ lam ∈ allowableInterval (1 / 4) (3 / 4),
        fcfsMeanAoI μH lam = lam / (1 - lam) + 1 + 1 / lam - lam) ∧
      StrictConvexOn ℝ (allowableInterval (1 / 4) (3 / 4)) (fcfsMeanAoI μH) ∧
      fcfsGrad (1 / 2) (fcfsTrueParam μH (1 / 2)) + κ' (1 / 2) = 0 ∧
      (∀ lam ∈ allowableInterval (1 / 4) (3 / 4),
        fcfsGrad lam (fcfsTrueParam μH lam) + κ' lam = 0 → lam = 1 / 2) ∧
      IsMinOn (stationaryObjective (fcfsMeanAoI μH) κ) (allowableInterval (1 / 4) (3 / 4))
        (1 / 2) ∧
      (∀ k, StronglyMeasurable[ℱ k] (lamStep k)) ∧
      (∀ k ω, lamStep k ω ∈ allowableInterval (1 / 4) (3 / 4)) ∧
      (∀ ω, lamStep 0 ω = 2 / 3) ∧
      (∀ k i, StronglyMeasurable[ℱ (k + 1)] (H k i)) ∧
      (∀ k i, HasLaw (H k i) μH P) ∧
      (∀ k, iIndepFun (fun i ω ↦ H k i ω) P) ∧
      (∀ k, ProbabilityTheory.Indep (ℱ k)
        (MeasurableSpace.comap (fun ω (i : Fin (sgdSampleCount 1 2 k)) ↦ H k i ω)
          inferInstance) P) ∧
      (∀ k ω, lamStep (k + 1) ω =
        sgdStep (1 / 4) (3 / 4) fcfsGrad κ' (sgdStepSize 1 1 k) (lamStep k ω)
          (fcfsTruncEstimator (1 / 4) (3 / 4) K ε (lamStep k ω) (fun i ↦ H k i ω))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ lamStep k ω) atTop (𝓝 (1 / 2))) := by
  let Ω := (m : ℕ) → fcfsWitnessBlock m
  let P : Measure Ω := Measure.infinitePi fcfsWitnessBlockMeasure
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    Filtration.piLE (X := fcfsWitnessBlock)
  let μH : Measure ℝ := ProbabilityTheory.expMeasure 1
  have : IsProbabilityMeasure μH := isProbabilityMeasure_expMeasure one_pos
  let κ : ℝ → ℝ := id
  let κ' : ℝ → ℝ := fun _ ↦ 1
  let ε : ℝ := 1 / 20
  let K : ℝ := 3
  let H : (k : ℕ) → Fin (sgdSampleCount 1 2 k) → Ω → ℝ := fun k i ω ↦ ω (k + 1) i
  have hsupp : μH (Set.Iio 0) = 0 :=
    measure_mono_null (fun _ (hx : _ < 0) ↦ not_lt_of_ge hx.le)
      (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1))
  have hH4 : MemLp id 4 μH := by
    have h4 : Integrable (fun x : ℝ ↦ ‖(id x : ℝ)‖ ^ ENNReal.toReal 4) μH := by
      have hint : Integrable (fun x : ℝ ↦ x ^ 4) μH :=
        TauCeti.Probability.integrable_pow_expMeasure one_pos 4
      refine hint.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [id_eq, Real.norm_eq_abs, show ENNReal.toReal 4 = ((4 : ℕ) : ℝ) from rfl,
        Real.rpow_natCast]
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    have hmem1 : MemLp (fun x : ℝ ↦ ‖(id x : ℝ)‖ ^ ENNReal.toReal 4) (4 / 4) μH := by
      rw [ENNReal.div_self (by norm_num) (by norm_num), memLp_one_iff_integrable]
      exact h4
    exact (MeasureTheory.memLp_norm_rpow_iff aestronglyMeasurable_id (by norm_num)
      (by norm_num)).mp hmem1
  have hm1 : ∫ h, h ∂μH = 1 := by
    simpa only [inv_one] using TauCeti.Probability.integral_id_expMeasure one_pos
  have hm2 : ∫ h, h ^ 2 ∂μH = 2 := by
    simpa only [one_pow, div_one] using TauCeti.Probability.integral_sq_expMeasure one_pos
  have hrhoMax : (3 / 4 : ℝ) * ∫ h, h ∂μH < 1 := by rw [hm1]; norm_num
  have hK : ∫ h, h ^ 2 ∂μH < K := by rw [hm2]; dsimp [K]; norm_num
  have hLmax : ProbabilityTheory.serviceLaplace μH (3 / 4) = 4 / 7 := by
    rw [ProbabilityTheory.serviceLaplace_expMeasure one_pos (by norm_num)]; norm_num
  have hε_lt : ε < (1 / 2) * min ((3 / 4 : ℝ)⁻¹ - ∫ h, h ∂μH)
      (min (K - ∫ h, h ^ 2 ∂μH) (ProbabilityTheory.serviceLaplace μH (3 / 4))) := by
    rw [hm1, hm2, hLmax]; dsimp [ε, K]; norm_num
  have hAoI_eq : ∀ lam ∈ allowableInterval (1 / 4) (3 / 4),
      fcfsMeanAoI μH lam = lam / (1 - lam) + 1 + 1 / lam - lam := fun lam hlam ↦ by
    obtain ⟨hl, hu⟩ := mem_allowableInterval_iff.mp hlam
    have hlam_pos : 0 < lam := by linarith
    have h1sub : 1 - lam ≠ 0 := by linarith
    rw [fcfsMeanAoI_apply, hm1, hm2,
      ProbabilityTheory.serviceLaplace_expMeasure one_pos hlam_pos.le]
    field_simp [hlam_pos.ne', h1sub, (by linarith : (1 : ℝ) + lam ≠ 0)]; ring
  have hH2 : MemLp id 2 μH := hH4.mono_exponent (by norm_num)
  have hSubRegion : allowableInterval (1 / 4) (3 / 4) ⊆
      {lam : ℝ | 0 < lam ∧ lam * ∫ h, h ∂μH < 1} :=
    allowableInterval_subset_subcrit hsupp (by norm_num) hrhoMax
  have hSConv : StrictConvexOn ℝ (allowableInterval (1 / 4) (3 / 4)) (fcfsMeanAoI μH) :=
    (thm_FD_convex_region hsupp hH2).subset hSubRegion (convex_allowableInterval _ _)
  have hMin : IsMinOn (stationaryObjective (fcfsMeanAoI μH) κ)
      (allowableInterval (1 / 4) (3 / 4)) (1 / 2) := by
    intro lam hlam
    obtain ⟨hl, hu⟩ := mem_allowableInterval_iff.mp hlam
    have hlam_pos : 0 < lam := by linarith
    have h1sub : 0 < 1 - lam := by linarith
    change stationaryObjective (fcfsMeanAoI μH) κ (1 / 2) ≤
      stationaryObjective (fcfsMeanAoI μH) κ lam
    rw [stationaryObjective_apply, stationaryObjective_apply,
      hAoI_eq (1 / 2) (mem_allowableInterval_iff.mpr ⟨by norm_num, by norm_num⟩),
      hAoI_eq lam hlam]
    dsimp [κ]
    have hdiff : (lam / (1 - lam) + 1 + 1 / lam - lam + lam) -
        ((1 / 2 : ℝ) / (1 - 1 / 2) + 1 + 1 / (1 / 2 : ℝ) - 1 / 2 + 1 / 2) =
        (2 * lam - 1) ^ 2 / (lam * (1 - lam)) := by
      field_simp [hlam_pos.ne', h1sub.ne']; ring
    have hnn : 0 ≤ (2 * lam - 1) ^ 2 / (lam * (1 - lam)) := by positivity
    linarith
  have hκ_mono : MonotoneOn κ (allowableInterval (1 / 4) (3 / 4)) := monotone_id.monotoneOn _
  have hκ_conv : ConvexOn ℝ (allowableInterval (1 / 4) (3 / 4)) κ :=
    convexOn_id (convex_allowableInterval _ _)
  have hκ_deriv : ∀ lam ∈ allowableInterval (1 / 4) (3 / 4),
      HasDerivWithinAt κ (κ' lam) (allowableInterval (1 / 4) (3 / 4)) lam :=
    fun lam _ ↦ hasDerivWithinAt_id lam _
  obtain ⟨hZero, hUnique⟩ := fcfs_regularity_stationary_interior hsupp hH2 (by norm_num) hrhoMax
    hκ_conv hκ_deriv (by norm_num) (by norm_num) hMin
  have hBlockMeas : ∀ k, Measurable[ℱ (k + 1)] (fun ω : Ω ↦ ω (k + 1)) := fun k ↦ by
    have hRestr : Measurable[ℱ (k + 1)]
        (Preorder.frestrictLe (π := fcfsWitnessBlock) (k + 1)) := by
      change Measurable[Filtration.piLE (X := fcfsWitnessBlock) (k + 1)] _
      rw [Filtration.piLE_eq_comap_frestrictLe]; exact comap_measurable _
    have hev : Measurable
        (fun z : (m : Finset.Iic (k + 1)) → fcfsWitnessBlock m.1 ↦
          z ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩) :=
      measurable_pi_apply (⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (k + 1))
    exact Measurable.comp (mα := ℱ (k + 1)) hev hRestr
  have hIter_meas : ∀ k, StronglyMeasurable[ℱ k] (fcfsWitnessIter k) := by
    intro k
    induction k with
    | zero => exact stronglyMeasurable_const
    | succ m ihm =>
      have hm_succ : Measurable[ℱ (m + 1)] (fcfsWitnessIter m) :=
        (ihm.mono (ℱ.mono m.le_succ)).measurable
      have hEst_m : Measurable[ℱ (m + 1)]
          (fun ω : Ω ↦ fcfsTruncEstimator (1 / 4) (3 / 4) K ε (fcfsWitnessIter m ω)
            (ω (m + 1))) :=
        (continuous_fcfsTruncEstimator_prod (1 / 4) (3 / 4) K ε
          (sgdSampleCount 1 2 m)).measurable.comp (hm_succ.prodMk (hBlockMeas m))
      exact ((measurable_fcfsSgdStep (1 / 4) (3 / 4) 1 (sgdStepSize 1 1 m)).comp
        (hm_succ.prodMk hEst_m)).stronglyMeasurable
  have hIter_mem : ∀ k ω, fcfsWitnessIter k ω ∈ allowableInterval (1 / 4) (3 / 4) := fun k ω ↦ by
    cases k with
    | zero =>
      rw [mem_allowableInterval_iff]
      change (1 / 4 : ℝ) ≤ 2 / 3 ∧ (2 / 3 : ℝ) ≤ 3 / 4; norm_num
    | succ m =>
      exact sgdStep_mem_allowableInterval (by norm_num) fcfsGrad κ' (sgdStepSize 1 1 m) _ _
  have hH_meas : ∀ k i, StronglyMeasurable[ℱ (k + 1)] (H k i) := fun k i ↦
    (Measurable.comp (mα := ℱ (k + 1))
      (measurable_pi_apply (X := fun _ : Fin (sgdSampleCount 1 2 k) ↦ ℝ) i)
      (hBlockMeas k)).stronglyMeasurable
  have hmp_block : ∀ k, MeasurePreserving (fun ω : Ω ↦ ω (k + 1)) P
      (Measure.pi fun _ : Fin (sgdSampleCount 1 2 k) ↦ μH) := fun k ↦
    measurePreserving_eval_infinitePi (μ := fcfsWitnessBlockMeasure) (k + 1)
  have hmp_ki : ∀ k (i : Fin (sgdSampleCount 1 2 k)),
      MeasurePreserving (fun ω : Ω ↦ ω (k + 1) i) P μH := fun k i ↦
    (measurePreserving_eval (μ := fun _ : Fin (sgdSampleCount 1 2 k) ↦ μH) i).comp
      (hmp_block k)
  have hH_law : ∀ k i, HasLaw (H k i) μH P := fun k i ↦
    ⟨(hmp_ki k i).measurable.aemeasurable, (hmp_ki k i).map_eq⟩
  have hH_iid : ∀ k, iIndepFun (fun i ω ↦ H k i ω) P := fun k ↦ by
    change iIndepFun (fun i (ω : Ω) ↦ ω (k + 1) i) P
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hmp_ki k i).measurable.aemeasurable]
    exact (hmp_block k).map_eq.trans (by simp_rw [(hmp_ki k _).map_eq]; rfl)
  have hH_indep : ∀ k, ProbabilityTheory.Indep (ℱ k)
      (MeasurableSpace.comap (fun ω (i : Fin (sgdSampleCount 1 2 k)) ↦ H k i ω)
        inferInstance) P := fun k ↦ by
    change ProbabilityTheory.Indep (Filtration.piLE (X := fcfsWitnessBlock) k)
      (MeasurableSpace.comap (fun ω : Ω ↦ ω (k + 1)) inferInstance) P
    rw [Filtration.piLE_eq_comap_frestrictLe]
    have hCoordInd : iIndepFun (fun m (ω : Ω) ↦ ω m) P :=
      ProbabilityTheory.iIndepFun_infinitePi (P := fcfsWitnessBlockMeasure)
        (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
    have hFinInd := hCoordInd.indepFun_finset (Finset.Iic k) {k + 1} (by simp)
      (fun m ↦ measurable_pi_apply m)
    have hev_meas : Measurable
        (fun z : (m : ({k + 1} : Finset ℕ)) → fcfsWitnessBlock m.1 ↦
          z ⟨k + 1, Finset.mem_singleton_self (k + 1)⟩) :=
      measurable_pi_apply (⟨k + 1, Finset.mem_singleton_self (k + 1)⟩ : ({k + 1} : Finset ℕ))
    exact (ProbabilityTheory.IndepFun_iff_Indep _ _ P).mp (hFinInd.comp measurable_id hev_meas)
  have hnStep : ∀ k, sgdSampleScale 1 2 k ≤ (sgdSampleCount 1 2 k : ℝ) :=
    sgdSampleScale_le_sgdSampleCount 1 2
  have hConv := prop_FD_convergence hsupp hH4 (by norm_num) (by norm_num) (by norm_num) hrhoMax
    (by dsimp [ε]; norm_num) hε_lt hκ_mono hκ_conv hκ_deriv hMin hIter_meas hIter_mem
    hH_meas hH_law hH_iid hH_indep one_pos (by norm_num) le_rfl one_pos (by norm_num) hnStep
    (fun _ ↦ Filter.EventuallyEq.rfl)
  exact ⟨Ω, inferInstance, P, inferInstance, ℱ, fcfsWitnessIter, H,
    hsupp, hH4, hrhoMax, hK, hε_lt, hAoI_eq, hSConv, hZero, hUnique, hMin,
    hIter_meas, hIter_mem, fun _ ↦ rfl, hH_meas, hH_law, hH_iid, hH_indep, fun _ _ ↦ rfl,
    hConv⟩

end Papers.arxiv_2610_13142
