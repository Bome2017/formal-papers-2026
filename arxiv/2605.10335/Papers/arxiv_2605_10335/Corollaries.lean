module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Lu, Dengdong Fan, Shixun Zhang,
   Yonghong Tian, "PowerStep: Memory-Efficient Adaptive Optimization via $\ell_p$-Norm Steepest
   Descent", arXiv:2605.10335 (v2), https://arxiv.org/abs/2605.10335v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.ConditionalFactorization
public import Mathlib.Probability.Independence.Conditional
public import Papers.arxiv_2605_10335.Convergence
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.InfinitePi

/-!
# Growing Independent Mini-Batches and Euclidean-to-Native Theorem 1 Specialization

Formalizes **Corollary 3** (`proofs.tex:183-193`) on growing conditionally
independent mini-batches and the **Euclidean-to-native specialization** of **Theorem 1**
(`proofs.tex:33-38, 195-196`) for unregularized PowerStep
($\lambda = 0$) from `arXiv:2605.10335v2`, strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* **Corollary 3**:
  `Papers.arxiv_2605_10335.minibatchGrad`,
  `Papers.arxiv_2605_10335.minibatch_condEuclideanVariance_le`,
  `Papers.arxiv_2605_10335.minibatch_hasCondLpNoiseBound`,
  `Papers.arxiv_2605_10335.minibatch_noise_lpNorm_rpow_le`,
  `Papers.arxiv_2605_10335.minibatch_vanishing_residual_tendsto_zero`,
  `Papers.arxiv_2605_10335.minibatchLinearConst`,
  `Papers.arxiv_2605_10335.minibatch_linear_batch_rate`,
  `Papers.arxiv_2605_10335.minibatch_cor_nonvacuous`.
* **Euclidean-to-native specialization of Theorem 1**:
  `Papers.arxiv_2605_10335.euclidean_finite_horizon_stationarity_bound_lpNorm`,
  `Papers.arxiv_2605_10335.euclidean_finite_horizon_stationarity_bound`,
  `Papers.arxiv_2605_10335.euclidean_min_step_expected_grad_norm_sq_le_stationarity`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace ENNReal Topology

namespace Papers.arxiv_2605_10335

/-! ### Section 1: Growing Independent Mini-Batches (`proofs.tex:183-193`) -/

/-- Mini-batch gradient average
$\mathbf{g}_t(\omega) = \frac{1}{b_t} \sum_{j=1}^{b_t} \mathbf{g}_{t,j}(\omega)$. -/
noncomputable def minibatchGrad {Ω : Type*} {d : ℕ} (b : ℕ → ℕ)
    (sampleGrad : ∀ t : ℕ, Fin (b t) → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ((b t : ℝ)⁻¹) • ∑ j : Fin (b t), sampleGrad t j ω

theorem minibatchGrad_def {Ω : Type*} {d : ℕ} (b : ℕ → ℕ)
    (sampleGrad : ∀ t : ℕ, Fin (b t) → Ω → EuclideanSpace ℝ (Fin d)) :
    minibatchGrad b sampleGrad =
      fun t ω ↦ ((b t : ℝ)⁻¹) • ∑ j : Fin (b t), sampleGrad t j ω := by
  rfl

@[simp, grind =]
theorem minibatchGrad_apply {Ω : Type*} {d : ℕ} (b : ℕ → ℕ)
    (sampleGrad : ∀ t : ℕ, Fin (b t) → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    minibatchGrad b sampleGrad t ω = ((b t : ℝ)⁻¹) • ∑ j : Fin (b t), sampleGrad t j ω := by
  rfl

private theorem stronglyMeasurable_stochTheta_pair {Ω : Type*} {d : ℕ}
    {mF : ℕ → MeasurableSpace Ω} (hm_mono : ∀ ⦃s r⦄, s ≤ r → mF s ≤ mF r)
    {γ β : ℝ} (hβ0 : 0 < β) {eta : ℕ → ℝ}
    {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (theta0 : EuclideanSpace ℝ (Fin d))
    (hgrad : ∀ t : ℕ, 1 ≤ t → StronglyMeasurable[mF t] (grad t)) (t : ℕ) :
    StronglyMeasurable[mF t] (stochMomentum γ β eta grad theta0 t) ∧
      StronglyMeasurable[mF t] (stochTheta γ β eta grad theta0 t) := by
  induction t with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [show stochMomentum γ β eta grad theta0 0 = fun _ ↦ 0 from
        funext (stochMomentum_zero γ β eta grad theta0)]
      exact stronglyMeasurable_const
    · rw [show stochTheta γ β eta grad theta0 0 = fun _ ↦ theta0 from
        funext (stochTheta_zero γ β eta grad theta0)]
      exact stronglyMeasurable_const
  | succ t ih =>
    have hm : StronglyMeasurable[mF (t + 1)] (stochMomentum γ β eta grad theta0 (t + 1)) := by
      rw [show stochMomentum γ β eta grad theta0 (t + 1) =
          fun ω ↦ γ • stochMomentum γ β eta grad theta0 t ω + grad (t + 1) ω from
        funext (stochMomentum_succ γ β eta grad theta0 t)]
      exact ((ih.1.mono (hm_mono (Nat.le_succ t))).const_smul γ).add
        (hgrad (t + 1) (Nat.succ_pos t))
    refine ⟨hm, ?_⟩
    rw [show stochTheta γ β eta grad theta0 (t + 1) =
        fun ω ↦ stochTheta γ β eta grad theta0 t ω -
          eta (t + 1) • signedPower β (stochMomentum γ β eta grad theta0 (t + 1) ω) from
      funext (stochTheta_succ γ β eta grad theta0 t)]
    exact (ih.2.mono (hm_mono (Nat.le_succ t))).sub
      (((continuous_signedPower hβ0).comp_stronglyMeasurable hm).const_smul (eta (t + 1)))

private theorem stronglyMeasurable_minibatchGrad {Ω : Type*} {d : ℕ}
    {mF : ℕ → MeasurableSpace Ω} {b : ℕ → ℕ}
    {sampleGrad : ∀ t : ℕ, Fin (b t) → Ω → EuclideanSpace ℝ (Fin d)}
    (hsamp : ∀ t : ℕ, 1 ≤ t → ∀ j : Fin (b t), Measurable[mF t] (sampleGrad t j))
    {t : ℕ} (ht : 1 ≤ t) :
    StronglyMeasurable[mF t] (minibatchGrad b sampleGrad t) := by
  rw [show minibatchGrad b sampleGrad t =
      fun ω ↦ ((b t : ℝ)⁻¹) • ∑ j : Fin (b t), sampleGrad t j ω from
    funext (minibatchGrad_apply b sampleGrad t)]
  exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
    (hsamp t ht j).stronglyMeasurable).const_smul ((b t : ℝ)⁻¹)

private theorem ae_condExpKernel_eq_self_of_measurable {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] (hm : m ≤ m₀) {μ : Measure Ω}
    [IsFiniteMeasure μ] {Y : Ω → ℝ} (hY : Measurable[m] Y) :
    ∀ᵐ ω ∂μ, ∀ᵐ ω' ∂(condExpKernel μ m ω), Y ω' = Y ω := by
  let A : ℚ → Set Ω := fun q ↦ {ω | Y ω ≤ (q : ℝ)}
  have hA_m : ∀ q : ℚ, MeasurableSet[m] (A q) := fun q ↦ hY measurableSet_Iic
  have hA_m₀ : ∀ q : ℚ, MeasurableSet (A q) := fun q ↦ hm _ (hA_m q)
  have hce : ∀ q : ℚ, ∀ᵐ ω ∂μ,
      (condExpKernel μ m ω).real (A q) = (A q).indicator (fun _ ↦ (1 : ℝ)) ω := fun q ↦
    (condExpKernel_ae_eq_condExp hm (hA_m₀ q)).trans <| EventuallyEq.of_eq <|
      condExp_of_stronglyMeasurable hm (stronglyMeasurable_const.indicator (hA_m q))
        (Integrable.indicator (integrable_const (1 : ℝ)) (hA_m₀ q))
  filter_upwards [ae_all_iff.mpr hce] with ω hω
  have : IsProbabilityMeasure (condExpKernel μ m ω) :=
    (inferInstance : IsMarkovKernel (condExpKernel μ m)).isProbabilityMeasure ω
  have hq_ae : ∀ q : ℚ, ∀ᵐ ω' ∂(condExpKernel μ m ω),
      (Y ω ≤ (q : ℝ) → Y ω' ≤ (q : ℝ)) ∧ ((q : ℝ) < Y ω → (q : ℝ) < Y ω') := by
    intro q
    have hreal := hω q
    by_cases hmem : ω ∈ A q
    · have hone : condExpKernel μ m ω (A q) = 1 := by
        rw [Set.indicator_of_mem hmem] at hreal
        exact (ENNReal.toReal_eq_one_iff _).mp hreal
      filter_upwards [ae_iff.mpr ((prob_compl_eq_zero_iff (hA_m₀ q)).mpr hone)] with ω' hω'
      exact ⟨fun _ ↦ hω', fun hlt ↦ False.elim ((not_le_of_gt hlt) hmem)⟩
    · have hzero : condExpKernel μ m ω (A q) = 0 := by
        rw [Set.indicator_of_notMem hmem, Measure.real_def, ENNReal.toReal_eq_zero_iff] at hreal
        exact hreal.resolve_right (measure_ne_top _ _)
      have hae : ∀ᵐ ω' ∂(condExpKernel μ m ω), ω' ∉ A q :=
        ae_iff.mpr (show condExpKernel μ m ω {ω' | ¬(ω' ∉ A q)} = 0 by simpa using hzero)
      filter_upwards [hae] with ω' hω'
      exact ⟨fun hle ↦ False.elim (hmem hle), fun _ ↦ lt_of_not_ge hω'⟩
  filter_upwards [ae_all_iff.mpr hq_ae] with ω' hω'
  rcases lt_trichotomy (Y ω') (Y ω) with hlt | heq | hgt
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    exact False.elim ((not_lt_of_gt hq1) ((hω' q).2 hq2))
  · exact heq
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt
    exact False.elim ((not_le_of_gt hq2) ((hω' q).1 hq1.le))

private theorem integrable_sample_and_gbar {Ω : Type*} {m' : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ] (hm' : m' ≤ m₀)
    {X Y : Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : Measurable X)
    (hY_sm : StronglyMeasurable[m'] Y) (hce : μ[X | m'] =ᵐ[μ] Y)
    (hdiff_sq : Integrable (fun ω ↦ ‖X ω - Y ω‖ ^ 2) μ) :
    Integrable X μ ∧ Integrable Y μ := by
  have hdiff : Integrable (fun ω ↦ X ω - Y ω) μ := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hdiff_sq)
      (hX_meas.aestronglyMeasurable.sub (hY_sm.mono hm').aestronglyMeasurable) ?_
    filter_upwards with ω
    dsimp only [Pi.add_apply]
    nlinarith [norm_nonneg (X ω - Y ω)]
  by_cases hX_int : Integrable X μ
  · exact ⟨hX_int, (show Y = fun ω ↦ X ω - (X ω - Y ω) from by ext ω; simp) ▸ hX_int.sub hdiff⟩
  · have hY0 : Y =ᵐ[μ] 0 := hce.symm.trans (EventuallyEq.of_eq (condExp_of_not_integrable hX_int))
    have hY_int : Integrable Y μ :=
      (integrable_zero Ω (EuclideanSpace ℝ (Fin d)) μ).congr hY0.symm
    exact False.elim (hX_int ((show X = fun ω ↦ (X ω - Y ω) + Y ω from by ext ω; simp) ▸
      hdiff.add hY_int))

private theorem condExp_coord_cross_ae_zero {Ω : Type*} {m' : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hm' : m' ≤ m₀) {X₁ X₂ Y : Ω → ℝ}
    (hX₁_meas : Measurable X₁) (hX₂_meas : Measurable X₂)
    (hX₁_int : Integrable X₁ μ) (hX₂_int : Integrable X₂ μ)
    (hY_sm : StronglyMeasurable[m'] Y) (hind : CondIndepFun m' hm' X₁ X₂ μ)
    (hce₁ : μ[X₁ | m'] =ᵐ[μ] Y) (hce₂ : μ[X₂ | m'] =ᵐ[μ] Y)
    (hsq₁ : Integrable (fun ω ↦ (X₁ ω - Y ω) ^ 2) μ)
    (hsq₂ : Integrable (fun ω ↦ (X₂ ω - Y ω) ^ 2) μ) :
    μ[fun ω ↦ (X₁ ω - Y ω) * (X₂ ω - Y ω) | m'] =ᵐ[μ] 0 := by
  have hprod_int : Integrable (fun ω ↦ (X₁ ω - Y ω) * (X₂ ω - Y ω)) μ := by
    refine Integrable.mono' ((hsq₁.add hsq₂).const_mul (1 / 2 : ℝ))
      ((hX₁_meas.aestronglyMeasurable.sub (hY_sm.mono hm').aestronglyMeasurable).mul
        (hX₂_meas.aestronglyMeasurable.sub (hY_sm.mono hm').aestronglyMeasurable)) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (|X₁ ω - Y ω| - |X₂ ω - Y ω|), sq_abs (X₁ ω - Y ω),
      sq_abs (X₂ ω - Y ω)]
  filter_upwards [condExp_ae_eq_integral_condExpKernel hm' hprod_int,
    condExp_ae_eq_integral_condExpKernel hm' hX₁_int,
    condExp_ae_eq_integral_condExpKernel hm' hX₂_int, hce₁, hce₂,
    hX₁_int.condExpKernel_ae (m := m'), hX₂_int.condExpKernel_ae (m := m'),
    hind.ae_indepFun_condExpKernel' hX₁_meas hX₂_meas,
    ae_condExpKernel_eq_self_of_measurable hm' hY_sm.measurable] with
      ω hprodω hce₁ω hce₂ω hY₁ω hY₂ω hint₁ω hint₂ω hindω hYkerω
  have : IsProbabilityMeasure (condExpKernel μ m' ω) :=
    (inferInstance : IsMarkovKernel (condExpKernel μ m')).isProbabilityMeasure ω
  let ν := condExpKernel μ m' ω
  have hmul_int := (hindω.comp (continuous_sub_right (Y ω)).measurable
    (continuous_sub_right (Y ω)).measurable).integral_fun_mul_eq_mul_integral
    ((continuous_sub_right (Y ω)).measurable.comp hX₁_meas).aestronglyMeasurable
    ((continuous_sub_right (Y ω)).measurable.comp hX₂_meas).aestronglyMeasurable
  have hint_sub₁ : ∫ ω', (X₁ ω' - Y ω) ∂ν = 0 := by
    rw [integral_sub hint₁ω (integrable_const (Y ω)), integral_const, probReal_univ, one_smul,
      ← hce₁ω, hY₁ω, sub_self]
  have hint_sub₂ : ∫ ω', (X₂ ω' - Y ω) ∂ν = 0 := by
    rw [integral_sub hint₂ω (integrable_const (Y ω)), integral_const, probReal_univ, one_smul,
      ← hce₂ω, hY₂ω, sub_self]
  have hae_eq : (fun ω' ↦ (X₁ ω' - Y ω') * (X₂ ω' - Y ω')) =ᵐ[ν]
      fun ω' ↦ (X₁ ω' - Y ω) * (X₂ ω' - Y ω) := by
    filter_upwards [hYkerω] with ω' hω'; rw [hω']
  have hres : ∫ ω', (X₁ ω' - Y ω') * (X₂ ω' - Y ω') ∂ν = 0 := by
    rw [integral_congr_ae hae_eq]
    dsimp only [ν]
    change ∫ ω', ((fun x ↦ x - Y ω) ∘ X₁) ω' * ((fun x ↦ x - Y ω) ∘ X₂) ω'
        ∂(condExpKernel μ m' ω) = 0
    rw [hmul_int]
    change (∫ ω', (X₁ ω' - Y ω) ∂ν) * (∫ ω', (X₂ ω' - Y ω) ∂ν) = 0
    rw [hint_sub₁, hint_sub₂, mul_zero]
  exact (hprodω.trans hres).trans (@Pi.zero_apply Ω (fun _ ↦ ℝ) _ ω).symm

private theorem condExp_inner_cross_ae_zero {Ω : Type*} {m' : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hm' : m' ≤ m₀) {d : ℕ} {X₁ X₂ Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hX₁_meas : Measurable X₁) (hX₂_meas : Measurable X₂)
    (hX₁_int : Integrable X₁ μ) (hX₂_int : Integrable X₂ μ)
    (hY_sm : StronglyMeasurable[m'] Y) (hind : CondIndepFun m' hm' X₁ X₂ μ)
    (hce₁ : μ[X₁ | m'] =ᵐ[μ] Y) (hce₂ : μ[X₂ | m'] =ᵐ[μ] Y)
    (hsq₁ : Integrable (fun ω ↦ ‖X₁ ω - Y ω‖ ^ 2) μ)
    (hsq₂ : Integrable (fun ω ↦ ‖X₂ ω - Y ω‖ ^ 2) μ) :
    μ[fun ω ↦ ⟪X₁ ω - Y ω, X₂ ω - Y ω⟫_ℝ | m'] =ᵐ[μ] 0 := by
  have hcoord_sq : ∀ (Z : Ω → EuclideanSpace ℝ (Fin d)) (hZ : Measurable Z)
      (hsq : Integrable (fun ω ↦ ‖Z ω - Y ω‖ ^ 2) μ) (k : Fin d),
      Integrable (fun ω ↦ (Z ω k - Y ω k) ^ 2) μ := fun Z hZ hsq k ↦ by
    refine Integrable.mono' hsq ((((EuclideanSpace.proj k).continuous.measurable.comp
      hZ).aestronglyMeasurable.sub (((EuclideanSpace.proj k).continuous.comp_stronglyMeasurable
        hY_sm).mono hm').aestronglyMeasurable).pow 2) ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : |Z ω k - Y ω k| ≤ ‖Z ω - Y ω‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Z ω - Y ω) k
    nlinarith [sq_abs (Z ω k - Y ω k), abs_nonneg (Z ω k - Y ω k), norm_nonneg (Z ω - Y ω)]
  have hterm_int : ∀ k : Fin d,
      Integrable (fun ω ↦ (X₁ ω k - Y ω k) * (X₂ ω k - Y ω k)) μ := fun k ↦ by
    refine Integrable.mono' (((hcoord_sq X₁ hX₁_meas hsq₁ k).add
      (hcoord_sq X₂ hX₂_meas hsq₂ k)).const_mul (1 / 2 : ℝ))
      ((((EuclideanSpace.proj k).continuous.measurable.comp hX₁_meas).aestronglyMeasurable.sub
        (((EuclideanSpace.proj k).continuous.comp_stronglyMeasurable hY_sm).mono
          hm').aestronglyMeasurable).mul
        (((EuclideanSpace.proj k).continuous.measurable.comp hX₂_meas).aestronglyMeasurable.sub
          (((EuclideanSpace.proj k).continuous.comp_stronglyMeasurable hY_sm).mono
            hm').aestronglyMeasurable)) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (|X₁ ω k - Y ω k| - |X₂ ω k - Y ω k|),
      sq_abs (X₁ ω k - Y ω k), sq_abs (X₂ ω k - Y ω k)]
  have hterm_zero : ∀ k : Fin d,
      μ[fun ω ↦ (X₁ ω k - Y ω k) * (X₂ ω k - Y ω k) | m'] =ᵐ[μ] 0 := fun k ↦ by
    let projk := (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    have hce_proj {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZi : Integrable Z μ)
        (hce : μ[Z | m'] =ᵐ[μ] Y) : μ[fun ω ↦ Z ω k | m'] =ᵐ[μ] fun ω ↦ Y ω k :=
      (projk.comp_condExp_comm hZi (m := m')).symm.trans
        (hce.mono fun _ hω ↦ congrArg projk hω)
    exact condExp_coord_cross_ae_zero hm' (projk.continuous.measurable.comp hX₁_meas)
      (projk.continuous.measurable.comp hX₂_meas) (projk.integrable_comp hX₁_int)
      (projk.integrable_comp hX₂_int) (projk.continuous.comp_stronglyMeasurable hY_sm)
      (hind.comp projk.continuous.measurable projk.continuous.measurable)
      (hce_proj hX₁_int hce₁) (hce_proj hX₂_int hce₂)
      (hcoord_sq X₁ hX₁_meas hsq₁ k) (hcoord_sq X₂ hX₂_meas hsq₂ k)
  have hcoord_eq : (fun ω ↦ ⟪X₁ ω - Y ω, X₂ ω - Y ω⟫_ℝ) =
      ∑ k : Fin d, fun ω ↦ (X₁ ω k - Y ω k) * (X₂ ω k - Y ω k) := by
    ext ω; rw [Finset.sum_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [RCLike.inner_apply, mul_comm]
  rw [hcoord_eq]
  refine (condExp_finsetSum (fun k _ ↦ hterm_int k) m').trans ?_
  filter_upwards [ae_all_iff.mpr hterm_zero] with ω hω
  simp [Finset.sum_apply, hω]

private theorem integrable_minibatchNoise_norm_sq {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} {mF : ℕ → MeasurableSpace Ω}
    (hm_mono : ∀ ⦃s r⦄, s ≤ r → mF s ≤ mF r) (hm : ∀ s, mF s ≤ m₀) {d : ℕ} {γ β : ℝ}
    (hβ0 : 0 < β) {eta : ℕ → ℝ} {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgradF : Continuous gradF) {theta0 : EuclideanSpace ℝ (Fin d)} {b : ℕ → ℕ}
    (hb : ∀ t : ℕ, 1 ≤ t → 1 ≤ b t)
    {sampleGrad : ∀ t : ℕ, Fin (b t) → Ω → EuclideanSpace ℝ (Fin d)}
    (hsamp_meas : ∀ t : ℕ, 1 ≤ t → ∀ j : Fin (b t), Measurable[mF t] (sampleGrad t j))
    (hsamp_var : ∀ t : ℕ, 1 ≤ t → ∀ j : Fin (b t),
      Integrable (fun ω ↦ ‖sampleGrad t j ω -
        gradF (stochTheta γ β eta (minibatchGrad b sampleGrad) theta0 (t - 1) ω)‖ ^ 2) μ)
    {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ ‖gradNoise γ β eta gradF (minibatchGrad b sampleGrad) theta0 t ω‖ ^ 2)
      μ := by
  have hb_pos : (0 : ℝ) < (b t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hb t ht))
  let Y := fun ω ↦ gradF (stochTheta γ β eta (minibatchGrad b sampleGrad) theta0 (t - 1) ω)
  have hgrad_aesm : AEStronglyMeasurable (minibatchGrad b sampleGrad t) μ :=
    ((stronglyMeasurable_minibatchGrad hsamp_meas ht).mono (hm t)).aestronglyMeasurable
  have htheta_sm : StronglyMeasurable[mF (t - 1)]
      (stochTheta γ β eta (minibatchGrad b sampleGrad) theta0 (t - 1)) :=
    (stronglyMeasurable_stochTheta_pair hm_mono (γ := γ) hβ0 (eta := eta) theta0
      (fun s hs ↦ stronglyMeasurable_minibatchGrad hsamp_meas hs) (t - 1)).2
  have hnoise_aesm : AEStronglyMeasurable
      (fun ω ↦ gradNoise γ β eta gradF (minibatchGrad b sampleGrad) theta0 t ω) μ := by
    rw [show (fun ω ↦ gradNoise γ β eta gradF (minibatchGrad b sampleGrad) theta0 t ω) =
        fun ω ↦ minibatchGrad b sampleGrad t ω -
          gradF (stochTheta γ β eta (minibatchGrad b sampleGrad) theta0 (t - 1) ω) from
      funext (gradNoise_def _ _ _ _ _ _ t)]
    exact hgrad_aesm.sub ((hgradF.comp_stronglyMeasurable htheta_sm).mono (hm (t -
      1))).aestronglyMeasurable
  have hdiff_eq :
      (fun ω ↦ gradNoise γ β eta gradF (minibatchGrad b sampleGrad) theta0 t ω) =
        fun ω ↦ ((b t : ℝ)⁻¹) • ∑ j : Fin (b t), (sampleGrad t j ω - Y ω) := by
    ext ω
    rw [gradNoise_def, minibatchGrad_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hb_pos.ne', one_smul]
  refine Integrable.mono' ((integrable_finsetSum (Finset.univ : Finset (Fin (b t)))
      fun j _ ↦ hsamp_var t ht j).const_mul ((b t : ℝ)⁻¹)) (hnoise_aesm.norm.pow 2) ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (sq_nonneg _), congrFun hdiff_eq ω, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  dsimp only [Y]
  have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (b t))))
    (f := fun j ↦ ‖sampleGrad t j ω -
      gradF (stochTheta γ β eta (minibatchGrad b sampleGrad) theta0 (t - 1) ω)‖)
  rw [Finset.card_univ, Fintype.card_fin] at hsq
  have hnorm_sum := (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le (Finset.univ : Finset (Fin (b t))) (fun j ↦ sampleGrad t j ω -
      gradF (stochTheta γ β eta (minibatchGrad b sampleGrad) theta0 (t - 1) ω))) 2).trans hsq
  refine (mul_le_mul_of_nonneg_left hnorm_sum (sq_nonneg _)).trans_eq ?_
  field_simp [hb_pos.ne']

/-- **Corollary 3 (Conditional Euclidean variance reduction, `proofs.tex:183-191`)**:
averaging $b_t \ge 1$ conditionally independent, unbiased per-sample gradients with conditional
Euclidean variance at most $v^2$ yields
$\mathbb{E}[\|\boldsymbol{\xi}_t\|_2^2 \mid \mathcal{F}_{t-1}] \le v^2 / b_t$. -/
theorem minibatch_condEuclideanVariance_le {Ω : Type*} [m0 : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {mF : ℕ → MeasurableSpace Ω} (hm_mono : ∀ ⦃s r⦄, s ≤ r → mF s ≤ mF r)
    (hm : ∀ s, mF s ≤ m0) {d : ℕ} {γ β v : ℝ} (hβ0 : 0 < β)
    {eta : ℕ → ℝ} {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgradF : Continuous gradF) {theta0 : EuclideanSpace ℝ (Fin d)}
    {b : ℕ → ℕ} (hb : ∀ t : ℕ, 1 ≤ t → 1 ≤ b t)
    {sampleGrad : ∀ t : ℕ, Fin (b t) → Ω → EuclideanSpace ℝ (Fin d)}
    (hsamp_meas : ∀ t : ℕ, 1 ≤ t → ∀ j : Fin (b t), Measurable[mF t] (sampleGrad t j))
    (hsamp_indep : ∀ t : ℕ, 1 ≤ t → iCondIndepFun (mF (t - 1)) (hm (t - 1)) (sampleGrad t) μ)
    (hsamp_unbiased : ∀ t : ℕ, 1 ≤ t → ∀ j : Fin (b t),
      μ[sampleGrad t j | mF (t - 1)] =ᵐ[μ]
        fun ω ↦ gradF (stochTheta γ β eta (minibatchGrad b sampleGrad) theta0 (t - 1) ω))
    (hsamp_var : ∀ t : ℕ, 1 ≤ t → ∀ j : Fin (b t),
      Integrable (fun ω ↦ ‖sampleGrad t j ω -
          gradF (stochTheta γ β eta (minibatchGrad b sampleGrad) theta0 (t - 1) ω)‖ ^ 2) μ ∧
        (μ[fun ω ↦ ‖sampleGrad t j ω -
            gradF (stochTheta γ β eta (minibatchGrad b sampleGrad) theta0 (t - 1) ω)‖ ^ 2 |
          mF (t - 1)] ≤ᵐ[μ] fun _ ↦ v ^ 2))
    {t : ℕ} (ht : 1 ≤ t) :
    μ[fun ω ↦ ‖gradNoise γ β eta gradF (minibatchGrad b sampleGrad) theta0 t ω‖ ^ 2 |
        mF (t - 1)] ≤ᵐ[μ] fun _ ↦ v ^ 2 / (b t : ℝ) := by
  have hb_pos : (0 : ℝ) < (b t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hb t ht))
  let grad := minibatchGrad b sampleGrad
  let Y : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ gradF (stochTheta γ β eta grad theta0 (t - 1) ω)
  have htheta_sm : StronglyMeasurable[mF (t - 1)] (stochTheta γ β eta grad theta0 (t - 1)) :=
    (stronglyMeasurable_stochTheta_pair hm_mono (γ := γ) hβ0 (eta := eta) theta0
      (fun s hs ↦ stronglyMeasurable_minibatchGrad hsamp_meas hs) (t - 1)).2
  have hY_sm : StronglyMeasurable[mF (t - 1)] Y := hgradF.comp_stronglyMeasurable htheta_sm
  let ξ : Fin (b t) → Ω → EuclideanSpace ℝ (Fin d) := fun j ω ↦ sampleGrad t j ω - Y ω
  have hsamp_m0 : ∀ j : Fin (b t), Measurable (sampleGrad t j) :=
    fun j ↦ (hsamp_meas t ht j).mono (hm t) le_rfl
  have hsamp_int : ∀ j : Fin (b t), Integrable (sampleGrad t j) μ := fun j ↦
    (integrable_sample_and_gbar (hm (t - 1)) (hsamp_m0 j) hY_sm (hsamp_unbiased t ht j)
      (hsamp_var t ht j).1).1
  have h_noise_eq : (fun ω ↦ ‖gradNoise γ β eta gradF grad theta0 t ω‖ ^ 2) =
      fun ω ↦ ((b t : ℝ)⁻¹) ^ 2 *
        ∑ j₁ : Fin (b t), ∑ j₂ : Fin (b t), ⟪ξ j₁ ω, ξ j₂ ω⟫_ℝ := by
    ext ω
    have hdiff : gradNoise γ β eta gradF grad theta0 t ω =
        ((b t : ℝ)⁻¹) • ∑ j : Fin (b t), ξ j ω := by
      rw [gradNoise_def]
      dsimp only [grad, Y, ξ]
      rw [minibatchGrad_apply, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hb_pos.ne', one_smul]
    rw [hdiff, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq,
      sum_inner]
    congr 1; exact Finset.sum_congr rfl fun j₁ _ ↦ inner_sum _ _ _
  have hpair_int : ∀ j₁ j₂ : Fin (b t), Integrable (fun ω ↦ ⟪ξ j₁ ω, ξ j₂ ω⟫_ℝ) μ := fun j₁ j₂ ↦ by
    refine Integrable.mono' (((hsamp_var t ht j₁).1.add (hsamp_var t ht j₂).1).const_mul
      (1 / 2 : ℝ))
      (((hsamp_m0 j₁).aestronglyMeasurable.sub
          (hY_sm.mono (hm (t - 1))).aestronglyMeasurable).inner
        ((hsamp_m0 j₂).aestronglyMeasurable.sub
          (hY_sm.mono (hm (t - 1))).aestronglyMeasurable)) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
    exact (abs_real_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖ξ j₁ ω‖ - ‖ξ j₂ ω‖)])
  have hrow : ∀ j₁ : Fin (b t),
      μ[fun ω ↦ ∑ j₂ : Fin (b t), ⟪ξ j₁ ω, ξ j₂ ω⟫_ℝ | mF (t - 1)] ≤ᵐ[μ] fun _ ↦ v ^ 2 := by
    intro j₁
    have hce_sum : μ[fun ω ↦ ∑ j₂ : Fin (b t), ⟪ξ j₁ ω, ξ j₂ ω⟫_ℝ | mF (t - 1)] =ᵐ[μ]
        ∑ j₂ : Fin (b t), μ[fun ω ↦ ⟪ξ j₁ ω, ξ j₂ ω⟫_ℝ | mF (t - 1)] := by
      simpa only [← Finset.sum_fn] using
        condExp_finsetSum (fun j₂ _ ↦ hpair_int j₁ j₂) (mF (t - 1))
    have hother : ∀ j₂ : Fin (b t),
        μ[fun ω ↦ ⟪ξ j₁ ω, ξ j₂ ω⟫_ℝ | mF (t - 1)] ≤ᵐ[μ]
          fun _ ↦ if j₂ = j₁ then v ^ 2 else 0 := by
      intro j₂
      by_cases hjeq : j₂ = j₁
      · subst hjeq; simpa only [↓reduceIte, real_inner_self_eq_norm_sq] using (hsamp_var t ht j₂).2
      · simp only [hjeq, ↓reduceIte]
        exact (condExp_inner_cross_ae_zero (hm (t - 1)) (hsamp_m0 j₁) (hsamp_m0 j₂)
          (hsamp_int j₁) (hsamp_int j₂) hY_sm ((hsamp_indep t ht).condIndepFun (Ne.symm hjeq))
          (hsamp_unbiased t ht j₁) (hsamp_unbiased t ht j₂)
          (hsamp_var t ht j₁).1 (hsamp_var t ht j₂).1).le
    filter_upwards [hce_sum, ae_all_iff.mpr hother] with ω hsumω hleω
    rw [hsumω, Finset.sum_apply]
    exact (Finset.sum_le_sum fun j₂ _ ↦ hleω j₂).trans_eq (by simp)
  have hdouble_sum :
      μ[fun ω ↦ ∑ j₁ : Fin (b t), ∑ j₂ : Fin (b t), ⟪ξ j₁ ω, ξ j₂ ω⟫_ℝ | mF (t - 1)] ≤ᵐ[μ]
        fun _ ↦ (b t : ℝ) * v ^ 2 := by
    have hce_outer :
        μ[fun ω ↦ ∑ j₁ : Fin (b t), ∑ j₂ : Fin (b t), ⟪ξ j₁ ω, ξ j₂ ω⟫_ℝ | mF (t - 1)] =ᵐ[μ]
          ∑ j₁ : Fin (b t), μ[fun ω ↦ ∑ j₂ : Fin (b t), ⟪ξ j₁ ω, ξ j₂ ω⟫_ℝ | mF (t - 1)] := by
      have hsum_eq : (fun ω ↦ ∑ j₁ : Fin (b t), ∑ j₂ : Fin (b t), ⟪ξ j₁ ω, ξ j₂ ω⟫_ℝ) =
          ∑ j₁ : Fin (b t), fun ω ↦ ∑ j₂ : Fin (b t), ⟪ξ j₁ ω, ξ j₂ ω⟫_ℝ := by
        ext ω; simp only [Finset.sum_apply]
      have hrow_int : ∀ j₁ : Fin (b t),
          Integrable (fun ω ↦ ∑ j₂ : Fin (b t), ⟪ξ j₁ ω, ξ j₂ ω⟫_ℝ) μ := fun j₁ ↦
        integrable_finsetSum (Finset.univ : Finset (Fin (b t))) fun j₂ _ ↦ hpair_int j₁ j₂
      rw [hsum_eq]
      exact condExp_finsetSum (s := (Finset.univ : Finset (Fin (b t))))
        (fun j₁ _ ↦ hrow_int j₁) (mF (t - 1))
    filter_upwards [hce_outer, ae_all_iff.mpr hrow] with ω houterω hrowω
    rw [houterω, Finset.sum_apply]
    exact (Finset.sum_le_sum fun j₁ _ ↦ hrowω j₁).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  rw [h_noise_eq]
  have hsmul := condExp_smul (μ := μ) (((b t : ℝ)⁻¹) ^ 2)
    (fun ω ↦ ∑ j₁ : Fin (b t), ∑ j₂ : Fin (b t), ⟪ξ j₁ ω, ξ j₂ ω⟫_ℝ) (mF (t - 1))
  filter_upwards [hsmul, hdouble_sum] with ω hsmulω hdoubleω
  change (μ[((b t : ℝ)⁻¹) ^ 2 •
      fun ω' ↦ ∑ j₁ : Fin (b t), ∑ j₂ : Fin (b t), ⟪ξ j₁ ω', ξ j₂ ω'⟫_ℝ | mF (t - 1)]) ω ≤
    v ^ 2 / (b t : ℝ)
  rw [hsmulω, Pi.smul_apply, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hdoubleω (sq_nonneg _)).trans_eq (by field_simp [hb_pos.ne'])

/-- **Corollary 3 (Uniform conditional $\ell_q^q$ noise bound)**: under the growing mini-batch
assumptions with $b_t \ge 1$, the mini-batch gradient satisfies `HasCondLpNoiseBound` with
uniform native noise envelope $\sigma = d^{1/q - 1/2} v$. -/
theorem minibatch_hasCondLpNoiseBound {Ω : Type*} [m0 : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {mF : ℕ → MeasurableSpace Ω} (hm_mono : ∀ ⦃s r⦄, s ≤ r → mF s ≤ mF r)
    (hm : ∀ s, mF s ≤ m0) {d : ℕ} {γ β v : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hv : 0 ≤ v)
    {eta : ℕ → ℝ} {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgradF : Continuous gradF) {theta0 : EuclideanSpace ℝ (Fin d)}
    {b : ℕ → ℕ} (hb : ∀ t : ℕ, 1 ≤ t → 1 ≤ b t)
    {sampleGrad : ∀ t : ℕ, Fin (b t) → Ω → EuclideanSpace ℝ (Fin d)}
    (hsamp_meas : ∀ t : ℕ, 1 ≤ t → ∀ j : Fin (b t), Measurable[mF t] (sampleGrad t j))
    (hsamp_indep : ∀ t : ℕ, 1 ≤ t → iCondIndepFun (mF (t - 1)) (hm (t - 1)) (sampleGrad t) μ)
    (hsamp_unbiased : ∀ t : ℕ, 1 ≤ t → ∀ j : Fin (b t),
      μ[sampleGrad t j | mF (t - 1)] =ᵐ[μ]
        fun ω ↦ gradF (stochTheta γ β eta (minibatchGrad b sampleGrad) theta0 (t - 1) ω))
    (hsamp_var : ∀ t : ℕ, 1 ≤ t → ∀ j : Fin (b t),
      Integrable (fun ω ↦ ‖sampleGrad t j ω -
          gradF (stochTheta γ β eta (minibatchGrad b sampleGrad) theta0 (t - 1) ω)‖ ^ 2) μ ∧
        (μ[fun ω ↦ ‖sampleGrad t j ω -
            gradF (stochTheta γ β eta (minibatchGrad b sampleGrad) theta0 (t - 1) ω)‖ ^ 2 |
          mF (t - 1)] ≤ᵐ[μ] fun _ ↦ v ^ 2)) :
    HasCondLpNoiseBound μ mF ((d : ℝ) ^ (1 / (1 + β) - 1 / 2) * v) γ β eta
      gradF (minibatchGrad b sampleGrad) theta0 := by
  refine hasCondLpNoiseBound_of_condEuclideanVariance hβ0 hβ1 hgradF hv hm fun t ht ↦ ?_
  have hb_ge : (1 : ℝ) ≤ (b t : ℝ) := by exact_mod_cast hb t ht
  exact ⟨((stronglyMeasurable_minibatchGrad hsamp_meas ht).mono (hm t)).aestronglyMeasurable,
    integrable_minibatchNoise_norm_sq hm_mono hm hβ0 hgradF hb hsamp_meas
      (fun s hs j ↦ (hsamp_var s hs j).1) ht,
    (minibatch_condEuclideanVariance_le hm_mono hm hβ0 hgradF hb hsamp_meas
      hsamp_indep hsamp_unbiased hsamp_var ht).trans
      (Eventually.of_forall fun _ ↦ div_le_self (sq_nonneg v) hb_ge)⟩

/-- **Corollary 3 (Per-step mini-batch $\ell_q^q$ moment bound, `proofs.tex:186`)**:
$\mathbb{E}\|\boldsymbol{\xi}_t\|_q^q \le d^{1 - q/2} v^q b_t^{-q/2}$. -/
theorem minibatch_noise_lpNorm_rpow_le {Ω : Type*} [m0 : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {mF : ℕ → MeasurableSpace Ω} (hm_mono : ∀ ⦃s r⦄, s ≤ r → mF s ≤ mF r)
    (hm : ∀ s, mF s ≤ m0) {d : ℕ} {γ β v : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hv : 0 ≤ v)
    {eta : ℕ → ℝ} {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgradF : Continuous gradF) {theta0 : EuclideanSpace ℝ (Fin d)}
    {b : ℕ → ℕ} (hb : ∀ t : ℕ, 1 ≤ t → 1 ≤ b t)
    {sampleGrad : ∀ t : ℕ, Fin (b t) → Ω → EuclideanSpace ℝ (Fin d)}
    (hsamp_meas : ∀ t : ℕ, 1 ≤ t → ∀ j : Fin (b t), Measurable[mF t] (sampleGrad t j))
    (hsamp_indep : ∀ t : ℕ, 1 ≤ t → iCondIndepFun (mF (t - 1)) (hm (t - 1)) (sampleGrad t) μ)
    (hsamp_unbiased : ∀ t : ℕ, 1 ≤ t → ∀ j : Fin (b t),
      μ[sampleGrad t j | mF (t - 1)] =ᵐ[μ]
        fun ω ↦ gradF (stochTheta γ β eta (minibatchGrad b sampleGrad) theta0 (t - 1) ω))
    (hsamp_var : ∀ t : ℕ, 1 ≤ t → ∀ j : Fin (b t),
      Integrable (fun ω ↦ ‖sampleGrad t j ω -
          gradF (stochTheta γ β eta (minibatchGrad b sampleGrad) theta0 (t - 1) ω)‖ ^ 2) μ ∧
        (μ[fun ω ↦ ‖sampleGrad t j ω -
            gradF (stochTheta γ β eta (minibatchGrad b sampleGrad) theta0 (t - 1) ω)‖ ^ 2 |
          mF (t - 1)] ≤ᵐ[μ] fun _ ↦ v ^ 2))
    {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
        (gradNoise γ β eta gradF (minibatchGrad b sampleGrad) theta0 t ω) ^ (1 + β) ∂μ ≤
      (d : ℝ) ^ (1 - (1 + β) / 2) * v ^ (1 + β) * (b t : ℝ) ^ (-((1 + β) / 2)) := by
  have hb_pos : (0 : ℝ) < (b t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hb t ht))
  have h1β : 0 < 1 + β := by linarith
  have hcond := minibatch_hasCondLpNoiseBound hm_mono hm hβ0 hβ1 hv hgradF hb hsamp_meas
    hsamp_indep hsamp_unbiased hsamp_var
  have hvar := minibatch_condEuclideanVariance_le hm_mono hm hβ0 hgradF hb hsamp_meas
    hsamp_indep hsamp_unbiased hsamp_var ht
  have hint_sq := integrable_minibatchNoise_norm_sq hm_mono hm hβ0 hgradF hb hsamp_meas
    (fun s hs j ↦ (hsamp_var s hs j).1) ht
  have hEsq : ∫ ω, ‖gradNoise γ β eta gradF (minibatchGrad b sampleGrad) theta0 t ω‖ ^ 2 ∂μ ≤
      v ^ 2 / (b t : ℝ) := by
    rw [← integral_condExp (hm (t - 1))]
    simpa using integral_mono_ae integrable_condExp (integrable_const (v ^ 2 / (b t : ℝ))) hvar
  let X : Ω → ℝ := fun ω ↦
    ‖gradNoise γ β eta gradF (minibatchGrad b sampleGrad) theta0 t ω‖ ^ (1 + β)
  have hX_int : Integrable X μ := by
    have htheta_sm : StronglyMeasurable[mF (t - 1)]
        (stochTheta γ β eta (minibatchGrad b sampleGrad) theta0 (t - 1)) :=
      (stronglyMeasurable_stochTheta_pair hm_mono (γ := γ) hβ0 (eta := eta) theta0
        (fun s hs ↦ stronglyMeasurable_minibatchGrad hsamp_meas hs) (t - 1)).2
    have hnoise_aesm : AEStronglyMeasurable
        (fun ω ↦ gradNoise γ β eta gradF (minibatchGrad b sampleGrad) theta0 t ω) μ := by
      rw [show (fun ω ↦ gradNoise γ β eta gradF (minibatchGrad b sampleGrad) theta0 t ω) =
          fun ω ↦ minibatchGrad b sampleGrad t ω -
            gradF (stochTheta γ β eta (minibatchGrad b sampleGrad) theta0 (t - 1) ω) from
        funext (gradNoise_def _ _ _ _ _ _ t)]
      exact (hcond.aestronglyMeasurable_grad ht).sub
        ((hgradF.comp_stronglyMeasurable htheta_sm).mono (hm (t - 1))).aestronglyMeasurable
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hint_sq)
      ((continuous_id.rpow_const (fun _ ↦ Or.inr h1β.le)).comp_aestronglyMeasurable
        hnoise_aesm.norm) ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; dsimp only [X, Pi.add_apply]
    rcases le_or_gt ‖gradNoise γ β eta gradF (minibatchGrad b sampleGrad) theta0 t ω‖ 1 with
        hle | hgt
    · linarith [Real.rpow_le_one (norm_nonneg _) hle h1β.le,
        sq_nonneg ‖gradNoise γ β eta gradF (minibatchGrad b sampleGrad) theta0 t ω‖]
    · have hpow := Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith : 1 + β ≤ 2)
      rw [Real.rpow_two] at hpow; linarith
  have hpow_eq : (fun ω ↦ X ω ^ (2 / (1 + β))) =
      fun ω ↦ ‖gradNoise γ β eta gradF (minibatchGrad b sampleGrad) theta0 t ω‖ ^ 2 := by
    ext ω; dsimp only [X]
    rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ h1β.ne', Real.rpow_two]
  have hp_ge : (1 : ℝ) ≤ 2 / (1 + β) := (one_le_div h1β).mpr (by linarith)
  have hjensen := (convexOn_rpow hp_ge).map_integral_le
    ((continuousOn_id.rpow_const (fun _ _ ↦ Or.inr (by positivity))).mono Set.Subset.rfl)
    isClosed_Ici (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hX_int
    (show Integrable ((fun x : ℝ ↦ x ^ (2 / (1 + β))) ∘ X) μ by
      simpa [Function.comp_def, hpow_eq] using hint_sq)
  have hEX_le : ∫ ω, X ω ∂μ ≤ (v ^ 2 / (b t : ℝ)) ^ ((1 + β) / 2) := by
    have hrhs : (∫ ω, X ω ∂μ) ^ (2 / (1 + β)) ≤ v ^ 2 / (b t : ℝ) :=
      hjensen.trans (by change ∫ ω, X ω ^ (2 / (1 + β)) ∂μ ≤ _; rw [hpow_eq]; exact hEsq)
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) _) hrhs (by positivity : 0 ≤ (1 + β) / 2)
    rwa [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      show (2 / (1 + β)) * ((1 + β) / 2) = 1 by field_simp [h1β.ne'], Real.rpow_one] at hr
  have hnorm_le := integral_mono_ae (hcond.integrable_gradNoise_lpNorm_rpow ht) (hX_int.const_mul
    ((d : ℝ) ^ (1 - (1 + β) / 2))) (Eventually.of_forall fun ω ↦
      lpNorm_one_add_beta_rpow_le_dim_rpow_mul_norm_rpow hβ0 hβ1 _)
  rw [integral_const_mul] at hnorm_le
  have hdiv_eq : (v ^ 2 / (b t : ℝ)) ^ ((1 + β) / 2) =
      v ^ (1 + β) * (b t : ℝ) ^ (-((1 + β) / 2)) := by
    rw [div_eq_mul_inv, Real.mul_rpow (sq_nonneg v) (inv_nonneg.mpr hb_pos.le),
      ← Real.rpow_natCast v 2, ← Real.rpow_mul hv,
      show ((2 : ℕ) : ℝ) * ((1 + β) / 2) = 1 + β by norm_num; ring,
      Real.inv_rpow hb_pos.le, Real.rpow_neg hb_pos.le]
  calc ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
        (gradNoise γ β eta gradF (minibatchGrad b sampleGrad) theta0 t ω) ^ (1 + β) ∂μ
      ≤ (d : ℝ) ^ (1 - (1 + β) / 2) * ∫ ω, X ω ∂μ := hnorm_le
    _ ≤ (d : ℝ) ^ (1 - (1 + β) / 2) * (v ^ 2 / (b t : ℝ)) ^ ((1 + β) / 2) :=
        mul_le_mul_of_nonneg_left hEX_le (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    _ = (d : ℝ) ^ (1 - (1 + β) / 2) * v ^ (1 + β) * (b t : ℝ) ^ (-((1 + β) / 2)) := by
        rw [hdiv_eq]; ring

private theorem tendsto_Icc_cesaro_zero {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, u t) atTop (𝓝 0) := by
  have heq : (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, u t) =
      fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ i ∈ Finset.range T, u (i + 1) := by
    ext T; congr 1
    exact Finset.sum_bij (fun t _ ↦ t - 1)
      (fun t ht ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ht; omega))
      (fun t₁ ht₁ t₂ ht₂ heq ↦ by
        have := Finset.mem_Icc.mp ht₁; have := Finset.mem_Icc.mp ht₂; omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hk; omega), by omega⟩)
      (fun t ht ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp ht).1])
  rw [heq]
  exact (hu.comp (tendsto_add_atTop_nat 1)).cesaro

/-- **Corollary 3 (Vanishing residual for growing mini-batches, `proofs.tex:188`)**:
for any horizon-indexed mini-batch family whose batch sizes satisfy $b_t \to \infty$, the
average expected squared Euclidean gradient norm converges to $0$ as $T \to \infty$. -/
theorem minibatch_vanishing_residual_tendsto_zero {Ω_T : ℕ → Type*}
    [m0_T : ∀ T, MeasurableSpace (Ω_T T)] [∀ T, StandardBorelSpace (Ω_T T)]
    (μ_T : ∀ T, Measure (Ω_T T)) [∀ T, IsProbabilityMeasure (μ_T T)]
    (mF_T : ∀ T, ℕ → MeasurableSpace (Ω_T T))
    (hm_mono : ∀ T ⦃s r⦄, s ≤ r → mF_T T s ≤ mF_T T r)
    (hm : ∀ T s, mF_T T s ≤ m0_T T) {d : ℕ} {L_p fStar G γ β c v : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {theta0 : EuclideanSpace ℝ (Fin d)} {b : ℕ → ℕ}
    (hb : ∀ t : ℕ, 1 ≤ t → 1 ≤ b t)
    (hb_tend : Tendsto (fun t : ℕ ↦ (b t : ℝ)) atTop atTop)
    (sampleGrad_T : ∀ T t : ℕ, Fin (b t) → Ω_T T → EuclideanSpace ℝ (Fin d))
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hc : 0 < c) (hv : 0 ≤ v)
    (hsm : IsDualSmooth β L_p f gradF) (hfb : IsBoundedBelow fStar f)
    (hG : HasBoundedDualGrad β G gradF)
    (hsamp_meas : ∀ T t : ℕ, 1 ≤ t → ∀ j : Fin (b t), Measurable[mF_T T t] (sampleGrad_T T t j))
    (hsamp_indep : ∀ T t : ℕ, 1 ≤ t →
      iCondIndepFun (mF_T T (t - 1)) (hm T (t - 1)) (sampleGrad_T T t) (μ_T T))
    (hsamp_unbiased : ∀ T t : ℕ, 1 ≤ t → ∀ j : Fin (b t),
      (μ_T T)[sampleGrad_T T t j | mF_T T (t - 1)] =ᵐ[μ_T T] fun ω ↦
        gradF (stochTheta γ β (fun _ ↦ c / Real.sqrt (T : ℝ))
          (minibatchGrad b (sampleGrad_T T)) theta0 (t - 1) ω))
    (hsamp_var : ∀ T t : ℕ, 1 ≤ t → ∀ j : Fin (b t),
      Integrable (fun ω ↦ ‖sampleGrad_T T t j ω -
          gradF (stochTheta γ β (fun _ ↦ c / Real.sqrt (T : ℝ))
            (minibatchGrad b (sampleGrad_T T)) theta0 (t - 1) ω)‖ ^ 2) (μ_T T) ∧
        ((μ_T T)[fun ω ↦ ‖sampleGrad_T T t j ω -
            gradF (stochTheta γ β (fun _ ↦ c / Real.sqrt (T : ℝ))
              (minibatchGrad b (sampleGrad_T T)) theta0 (t - 1) ω)‖ ^ 2 | mF_T T (t - 1)] ≤ᵐ[μ_T T]
          fun _ ↦ v ^ 2)) :
    Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
      ∫ ω, ‖gradF (stochTheta γ β (fun _ ↦ c / Real.sqrt (T : ℝ))
        (minibatchGrad b (sampleGrad_T T)) theta0 (t - 1) ω)‖ ^ 2 ∂(μ_T T)) atTop (𝓝 0) := by
  let nuBar : ℕ → ℝ :=
    fun t ↦ (d : ℝ) ^ (1 - (1 + β) / 2) * v ^ (1 + β) * (b t : ℝ) ^ (-((1 + β) / 2))
  have hnu_tend : Tendsto nuBar atTop (𝓝 0) := by
    have hrpow : Tendsto (fun t : ℕ ↦ (b t : ℝ) ^ (-((1 + β) / 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by positivity : 0 < (1 + β) / 2)).comp hb_tend
    simpa only [nuBar, mul_zero] using tendsto_const_nhds.mul hrpow
  exact vanishing_noise_tendsto_zero μ_T mF_T (fun T ↦ minibatchGrad b (sampleGrad_T T))
    hγ0 hγ1 hβ0 hβ1 hc hsm hfb hG
    (fun T _ ↦ minibatch_hasCondLpNoiseBound (hm_mono T) (hm T) hβ0 hβ1 hv
      (hsm.continuous_grad hβ0 hβ1) hb (hsamp_meas T) (hsamp_indep T) (hsamp_unbiased T)
      (hsamp_var T))
    (fun T t ht _ ↦ minibatch_noise_lpNorm_rpow_le (hm_mono T) (hm T) hβ0 hβ1 hv
      (hsm.continuous_grad hβ0 hβ1) hb (hsamp_meas T) (hsamp_indep T) (hsamp_unbiased T)
      (hsamp_var T) ht)
    (tendsto_Icc_cesaro_zero hnu_tend)

private theorem theoryRT_le_add_div_sqrt {C1 C2 : ℝ} (hC2 : 0 ≤ C2) {T : ℕ} (hT : 1 ≤ T) :
    theoryRT C1 C2 T ≤ (C1 + C2) / Real.sqrt (T : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hsqrt_ge : 1 ≤ Real.sqrt (T : ℝ) := by
    simpa using Real.sqrt_le_sqrt (by exact_mod_cast hT : (1 : ℝ) ≤ (T : ℝ))
  have hsqrt_le : Real.sqrt (T : ℝ) ≤ (T : ℝ) := by
    calc Real.sqrt (T : ℝ) = 1 * Real.sqrt (T : ℝ) := (one_mul _).symm
      _ ≤ Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) :=
        mul_le_mul_of_nonneg_right hsqrt_ge hsqrt_pos.le
      _ = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
  rw [theoryRT_def, add_div]
  linarith [div_le_div_of_nonneg_left hC2 hsqrt_pos hsqrt_le]

private theorem sum_Icc_inv_sqrt_le (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (Real.sqrt (t : ℝ))⁻¹ ≤ 2 * Real.sqrt (T : ℝ) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [show Finset.Icc 1 (T + 1) = insert (T + 1) (Finset.Icc 1 T) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    have hT1_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos T)
    have hsqrt_pos : 0 < Real.sqrt ((T + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hT1_pos
    have hsqrt_mono : Real.sqrt (T : ℝ) ≤ Real.sqrt ((T + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ T)
    have hdiff_sq : (Real.sqrt ((T + 1 : ℕ) : ℝ) + Real.sqrt (T : ℝ)) *
        (Real.sqrt ((T + 1 : ℕ) : ℝ) - Real.sqrt (T : ℝ)) = 1 := by
      have h1 : Real.sqrt ((T + 1 : ℕ) : ℝ) ^ 2 = (T : ℝ) + 1 := by
        rw [Real.sq_sqrt hT1_pos.le]; push_cast; ring
      have h2 : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt (Nat.cast_nonneg T)
      nlinarith
    have hinv : (2 * Real.sqrt ((T + 1 : ℕ) : ℝ))⁻¹ ≤
        (Real.sqrt ((T + 1 : ℕ) : ℝ) + Real.sqrt (T : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    have hstep : (Real.sqrt ((T + 1 : ℕ) : ℝ))⁻¹ ≤
        2 * (Real.sqrt ((T + 1 : ℕ) : ℝ) - Real.sqrt (T : ℝ)) := by
      rw [eq_inv_of_mul_eq_one_right hdiff_sq]
      exact (show (Real.sqrt ((T + 1 : ℕ) : ℝ))⁻¹ =
        2 * (2 * Real.sqrt ((T + 1 : ℕ) : ℝ))⁻¹ by field_simp [hsqrt_pos.ne']) ▸
        mul_le_mul_of_nonneg_left hinv zero_le_two
    linarith

/-- Explicit constant for the $O(T^{-1/2})$ linear-batch rate in Corollary 3. -/
noncomputable def minibatchLinearConst (Δ₀ c L_p γ G β v a : ℝ) (d : ℕ) : ℝ :=
  let σ := (d : ℝ) ^ (1 / (1 + β) - 1 / 2) * v
  G ^ (1 - β) * (theoryC1 Δ₀ c L_p γ G σ β + theoryC2 γ G σ β +
    2 * theoryCBeta β * (d : ℝ) ^ (1 - (1 + β) / 2) * v ^ (1 + β) * a ^ (-((1 + β) / 2)))

theorem minibatchLinearConst_def (Δ₀ c L_p γ G β v a : ℝ) (d : ℕ) :
    minibatchLinearConst Δ₀ c L_p γ G β v a d =
      let σ := (d : ℝ) ^ (1 / (1 + β) - 1 / 2) * v
      G ^ (1 - β) * (theoryC1 Δ₀ c L_p γ G σ β + theoryC2 γ G σ β +
        2 * theoryCBeta β * (d : ℝ) ^ (1 - (1 + β) / 2) * v ^ (1 + β) *
          a ^ (-((1 + β) / 2))) := by
  rfl

theorem minibatchLinearConst_nonneg {Δ₀ c L_p γ G β v a : ℝ} (hΔ : 0 ≤ Δ₀) (hc : 0 < c)
    (hL : 0 ≤ L_p) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hG : 0 < G) (hβ0 : 0 < β) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (d : ℕ) : 0 ≤ minibatchLinearConst Δ₀ c L_p γ G β v a d := by
  rw [minibatchLinearConst_def]
  have hσ : 0 ≤ (d : ℝ) ^ (1 / (1 + β) - 1 / 2) * v :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _) hv
  refine mul_nonneg (Real.rpow_nonneg hG.le _) (add_nonneg (add_nonneg
    (theoryC1_nonneg hΔ hc hL hγ0 hγ1 hG hσ) (theoryC2_nonneg hγ0 hγ1 hG.le)) ?_)
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (theoryCBeta_pos hβ0).le)
    (Real.rpow_nonneg (Nat.cast_nonneg d) _)) (Real.rpow_nonneg hv _)) (Real.rpow_nonneg ha _)

/-- **Corollary 3 (Linear mini-batch growth $O(T^{-1/2})$ rate, `proofs.tex:188-191`)**:
if $b_t = \lceil a t \rceil$ with $a > 0$, then for every fixed $\beta \in (0, 1]$ and every
horizon $T \ge 1$, the average expected squared Euclidean gradient norm is bounded by
$K / \sqrt{T}$ where $K = \mathrm{minibatchLinearConst}$ is independent of $T$. -/
theorem minibatch_linear_batch_rate {Ω_T : ℕ → Type*}
    [m0_T : ∀ T, MeasurableSpace (Ω_T T)] [∀ T, StandardBorelSpace (Ω_T T)]
    (μ_T : ∀ T, Measure (Ω_T T)) [∀ T, IsProbabilityMeasure (μ_T T)]
    (mF_T : ∀ T, ℕ → MeasurableSpace (Ω_T T))
    (hm_mono : ∀ T ⦃s r⦄, s ≤ r → mF_T T s ≤ mF_T T r)
    (hm : ∀ T s, mF_T T s ≤ m0_T T) {d : ℕ} {L_p fStar G γ β c v a : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {theta0 : EuclideanSpace ℝ (Fin d)} {b : ℕ → ℕ}
    (ha : 0 < a) (hb_eq : ∀ t : ℕ, b t = Nat.ceil (a * (t : ℝ)))
    (sampleGrad_T : ∀ T t : ℕ, Fin (b t) → Ω_T T → EuclideanSpace ℝ (Fin d))
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hc : 0 < c) (hv : 0 ≤ v)
    (hsm : IsDualSmooth β L_p f gradF) (hfb : IsBoundedBelow fStar f)
    (hG : HasBoundedDualGrad β G gradF)
    (hsamp_meas : ∀ T t : ℕ, 1 ≤ t → ∀ j : Fin (b t), Measurable[mF_T T t] (sampleGrad_T T t j))
    (hsamp_indep : ∀ T t : ℕ, 1 ≤ t →
      iCondIndepFun (mF_T T (t - 1)) (hm T (t - 1)) (sampleGrad_T T t) (μ_T T))
    (hsamp_unbiased : ∀ T t : ℕ, 1 ≤ t → ∀ j : Fin (b t),
      (μ_T T)[sampleGrad_T T t j | mF_T T (t - 1)] =ᵐ[μ_T T] fun ω ↦
        gradF (stochTheta γ β (fun _ ↦ c / Real.sqrt (T : ℝ))
          (minibatchGrad b (sampleGrad_T T)) theta0 (t - 1) ω))
    (hsamp_var : ∀ T t : ℕ, 1 ≤ t → ∀ j : Fin (b t),
      Integrable (fun ω ↦ ‖sampleGrad_T T t j ω -
          gradF (stochTheta γ β (fun _ ↦ c / Real.sqrt (T : ℝ))
            (minibatchGrad b (sampleGrad_T T)) theta0 (t - 1) ω)‖ ^ 2) (μ_T T) ∧
        ((μ_T T)[fun ω ↦ ‖sampleGrad_T T t j ω -
            gradF (stochTheta γ β (fun _ ↦ c / Real.sqrt (T : ℝ))
              (minibatchGrad b (sampleGrad_T T)) theta0 (t - 1) ω)‖ ^ 2 | mF_T T (t - 1)] ≤ᵐ[μ_T T]
          fun _ ↦ v ^ 2))
    {T : ℕ} (hT : 1 ≤ T) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
      ∫ ω, ‖gradF (stochTheta γ β (fun _ ↦ c / Real.sqrt (T : ℝ))
        (minibatchGrad b (sampleGrad_T T)) theta0 (t - 1) ω)‖ ^ 2 ∂(μ_T T) ≤
      minibatchLinearConst (f theta0 - fStar) c L_p γ G β v a d / Real.sqrt (T : ℝ) := by
  have hb : ∀ t : ℕ, 1 ≤ t → 1 ≤ b t := fun t ht ↦
    hb_eq t ▸ Nat.ceil_pos.mpr (mul_pos ha (Nat.cast_pos.mpr (by omega)))
  let σ : ℝ := (d : ℝ) ^ (1 / (1 + β) - 1 / 2) * v
  have hcond := minibatch_hasCondLpNoiseBound (hm_mono T) (hm T) hβ0 hβ1 hv
    (hsm.continuous_grad hβ0 hβ1) hb (hsamp_meas T) (hsamp_indep T) (hsamp_unbiased T)
    (hsamp_var T)
  have havg := avg_expected_grad_norm_sq_le_stationarity hγ0 hγ1 hβ0 hβ1 hc hT hsm hfb hG hcond
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  let K0 : ℝ := (d : ℝ) ^ (1 - (1 + β) / 2) * v ^ (1 + β) * a ^ (-((1 + β) / 2))
  have hK0_nn : 0 ≤ K0 := mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    (Real.rpow_nonneg hv _)) (Real.rpow_nonneg ha.le _)
  have hterm_le : ∀ t ∈ Finset.Icc 1 T,
      ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
          (gradNoise γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF
            (minibatchGrad b (sampleGrad_T T)) theta0 t ω) ^ (1 + β) ∂(μ_T T) ≤
        K0 * (Real.sqrt (t : ℝ))⁻¹ := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnu := minibatch_noise_lpNorm_rpow_le (hm_mono T) (hm T) hβ0 hβ1 hv
      (hsm.continuous_grad hβ0 hβ1) hb (hsamp_meas T) (hsamp_indep T) (hsamp_unbiased T)
      (hsamp_var T) ht1
    have hpow1 : (b t : ℝ) ^ (-((1 + β) / 2)) ≤ (a * (t : ℝ)) ^ (-((1 + β) / 2)) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos ha ht_pos) (hb_eq t ▸ Nat.le_ceil _) (by linarith)
    have hpow3 : (t : ℝ) ^ (-((1 + β) / 2)) ≤ (Real.sqrt (t : ℝ))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ht1) (by linarith)
    refine hnu.trans ?_
    rw [Real.mul_rpow ha.le ht_pos.le] at hpow1
    have hdv_nn : 0 ≤ (d : ℝ) ^ (1 - (1 + β) / 2) * v ^ (1 + β) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) (1 - (1 + β) / 2))
        (Real.rpow_nonneg hv (1 + β))
    have hmul := mul_le_mul_of_nonneg_left
      (hpow1.trans (mul_le_mul_of_nonneg_left hpow3 (Real.rpow_nonneg ha.le _))) hdv_nn
    exact hmul.trans_eq (by dsimp only [K0]; ring)
  have hsum_noise :
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
          (gradNoise γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF
            (minibatchGrad b (sampleGrad_T T)) theta0 t ω) ^ (1 + β) ∂(μ_T T) ≤
        2 * K0 / Real.sqrt (T : ℝ) := by
    have hsum1 : ∑ t ∈ Finset.Icc 1 T, ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
          (gradNoise γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF
            (minibatchGrad b (sampleGrad_T T)) theta0 t ω) ^ (1 + β) ∂(μ_T T) ≤
        K0 * (2 * Real.sqrt (T : ℝ)) :=
      calc ∑ t ∈ Finset.Icc 1 T, ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
            (gradNoise γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF
              (minibatchGrad b (sampleGrad_T T)) theta0 t ω) ^ (1 + β) ∂(μ_T T)
        _ ≤ ∑ t ∈ Finset.Icc 1 T, K0 * (Real.sqrt (t : ℝ))⁻¹ := Finset.sum_le_sum hterm_le
        _ = K0 * ∑ t ∈ Finset.Icc 1 T, (Real.sqrt (t : ℝ))⁻¹ :=
          (Finset.mul_sum (Finset.Icc 1 T) (fun t ↦ (Real.sqrt (t : ℝ))⁻¹) K0).symm
        _ ≤ K0 * (2 * Real.sqrt (T : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_sqrt_le T) hK0_nn
    refine (mul_le_mul_of_nonneg_left hsum1 (inv_nonneg.mpr hT_pos.le)).trans_eq ?_
    have hsqT : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
    field_simp [hT_pos.ne', hsqrt_pos.ne']; nlinarith [hsqT]
  have hrt := theoryRT_le_add_div_sqrt (C1 := theoryC1 (f theta0 - fStar) c L_p γ G σ β)
    (C2 := theoryC2 γ G σ β) (theoryC2_nonneg (σ := σ) (β := β) hγ0 hγ1 hG.pos.le) hT
  have hcomb :
      theoryRT (theoryC1 (f theta0 - fStar) c L_p γ G σ β) (theoryC2 γ G σ β) T +
        theoryCBeta β * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
            (gradNoise γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF
              (minibatchGrad b (sampleGrad_T T)) theta0 t ω) ^ (1 + β) ∂(μ_T T)) ≤
      (theoryC1 (f theta0 - fStar) c L_p γ G σ β + theoryC2 γ G σ β +
        2 * theoryCBeta β * K0) / Real.sqrt (T : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_left hsum_noise (theoryCBeta_pos hβ0).le
    linarith [show theoryCBeta β * (2 * K0 / Real.sqrt (T : ℝ)) =
      2 * theoryCBeta β * K0 / Real.sqrt (T : ℝ) by ring,
      show (theoryC1 (f theta0 - fStar) c L_p γ G σ β + theoryC2 γ G σ β) / Real.sqrt (T : ℝ) +
        2 * theoryCBeta β * K0 / Real.sqrt (T : ℝ) =
        (theoryC1 (f theta0 - fStar) c L_p γ G σ β + theoryC2 γ G σ β +
          2 * theoryCBeta β * K0) / Real.sqrt (T : ℝ) by ring]
  refine havg.trans ((mul_le_mul_of_nonneg_left hcomb (Real.rpow_nonneg hG.pos.le _)).trans_eq ?_)
  rw [minibatchLinearConst_def, mul_div_assoc]; dsimp only [K0, σ]; ring

/-! ### Non-Vacuity Witness for Corollary 3 -/

section NonVacuity

private noncomputable def uniformBool : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count

private local instance instIsProbabilityMeasureUniformBool : IsProbabilityMeasure uniformBool := by
  constructor
  rw [uniformBool, smul_apply, smul_eq_mul, Measure.count_univ]
  simp [ENNReal.inv_mul_cancel]

private noncomputable def rademacherMeas : Measure ((ℕ × ℕ) → Bool) :=
  Measure.infinitePi (fun _ : ℕ × ℕ ↦ uniformBool)

private local instance instIsProbabilityMeasureRademacherMeas :
    IsProbabilityMeasure rademacherMeas := by
  dsimp [rademacherMeas]
  infer_instance

private def boolRadVec (x : Bool) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ if x then (1 : ℝ) else -1)

private lemma norm_boolRadVec_sq (x : Bool) : ‖boolRadVec x‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  cases x <;> simp [boolRadVec]

private lemma integral_uniformBool_boolRadVec :
    ∫ x : Bool, boolRadVec x ∂uniformBool = 0 := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  have hreal (x : Bool) : uniformBool.real {x} = (2 : ℝ)⁻¹ := by
    simp [Measure.real, uniformBool]
  ext i; fin_cases i; simp [hreal, boolRadVec]

@[instance_reducible]
private def radFiltration (s : ℕ) : MeasurableSpace ((ℕ × ℕ) → Bool) :=
  MeasurableSpace.comap (({p : ℕ × ℕ | p.1 ≤ s}).domRestrict :
    ((ℕ × ℕ) → Bool) → ({p : ℕ × ℕ | p.1 ≤ s} → Bool)) inferInstance

private lemma radFiltration_le (s : ℕ) :
    radFiltration s ≤ (inferInstance : MeasurableSpace ((ℕ × ℕ) → Bool)) :=
  (Set.measurable_restrict _).comap_le

private lemma radFiltration_mono {s r : ℕ} (hsr : s ≤ r) :
    radFiltration s ≤ radFiltration r := by
  let proj : ({p : ℕ × ℕ | p.1 ≤ r} → Bool) → ({p : ℕ × ℕ | p.1 ≤ s} → Bool) :=
    fun g p ↦ g ⟨p.1, le_trans p.2 hsr⟩
  have hcomp :
      (({p : ℕ × ℕ | p.1 ≤ s}).domRestrict :
        ((ℕ × ℕ) → Bool) → ({p : ℕ × ℕ | p.1 ≤ s} → Bool)) =
        proj ∘ (({p : ℕ × ℕ | p.1 ≤ r}).domRestrict :
          ((ℕ × ℕ) → Bool) → ({p : ℕ × ℕ | p.1 ≤ r} → Bool)) := rfl
  rw [radFiltration, radFiltration, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (Measurable.of_eval fun p ↦ measurable_pi_apply (⟨p.1, le_trans p.2 hsr⟩ :
      {q : ℕ × ℕ | q.1 ≤ r})).comap_le

private lemma measurable_eval_radFiltration {s t j : ℕ} (ht : t ≤ s) :
    Measurable[radFiltration s] (fun ω : (ℕ × ℕ) → Bool ↦ ω (t, j)) := by
  have heq : (fun ω : (ℕ × ℕ) → Bool ↦ ω (t, j)) =
      (fun g : {p : ℕ × ℕ | p.1 ≤ s} → Bool ↦ g ⟨(t, j), ht⟩) ∘
        ({p : ℕ × ℕ | p.1 ≤ s}).domRestrict := rfl
  rw [heq]
  exact (measurable_pi_apply _).comp (Measurable.of_comap_le le_rfl)

private noncomputable def obj1D (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.sqrt ((θ 0) ^ 2 + 1)

private noncomputable def grad1D (θ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ θ 0 / Real.sqrt ((θ 0) ^ 2 + 1))

private lemma scalarPhi1D_hasDerivAt (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.sqrt (u ^ 2 + 1)) (s / Real.sqrt (s ^ 2 + 1)) s := by
  have hpos : 0 < s ^ 2 + 1 := by positivity
  have hpow : HasDerivAt (fun u : ℝ ↦ u ^ 2 + 1) (2 * s) s := by
    have hm : HasDerivAt (fun u : ℝ ↦ u * u) (2 * s) s := by
      convert (hasDerivAt_id' s).mul (hasDerivAt_id' s) using 1; ring
    simpa [sq] using hm.add_const (1 : ℝ)
  exact ((Real.hasDerivAt_sqrt hpos.ne').comp s hpow).congr_deriv (by field_simp)

private lemma isLSmooth_obj1D : IsLSmooth 1 obj1D grad1D := by
  rw [isLSmooth_iff]
  refine ⟨zero_lt_one, ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩⟩
  · have hlin : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    have hcomp := (scalarPhi1D_hasDerivAt (x 0)).comp_hasFDerivAt x hlin
    have heq : innerSL ℝ (grad1D x) =
        (x 0 / Real.sqrt ((x 0) ^ 2 + 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
      ext v
      simp [grad1D, innerSL_apply_apply, PiLp.inner_apply]
      ring
    rwa [heq]
  · have hderiv (s : ℝ) : HasDerivAt (fun u : ℝ ↦ u / Real.sqrt (u ^ 2 + 1))
        (1 / (Real.sqrt (s ^ 2 + 1) * (s ^ 2 + 1))) s := by
      have hpos : 0 < s ^ 2 + 1 := by positivity
      have hsqrt_pos : 0 < Real.sqrt (s ^ 2 + 1) := Real.sqrt_pos.mpr hpos
      refine ((hasDerivAt_id' s).div (scalarPhi1D_hasDerivAt s) hsqrt_pos.ne').congr_deriv ?_
      have hsq : Real.sqrt (s ^ 2 + 1) ^ 2 = s ^ 2 + 1 := Real.sq_sqrt hpos.le
      field_simp [hsqrt_pos.ne', hpos.ne']; rw [hsq]; ring
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hderiv s).hasDerivWithinAt) (fun s _ ↦ by
        have hs1 : (1 : ℝ) ≤ s ^ 2 + 1 := by nlinarith [sq_nonneg s]
        have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (s ^ 2 + 1) := by simpa using Real.sqrt_le_sqrt hs1
        rw [Real.norm_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ (by nlinarith) (by positivity))
      convex_univ (Set.mem_univ (y 0)) (Set.mem_univ (x 0))
    have hmv' : |x 0 / Real.sqrt ((x 0) ^ 2 + 1) - y 0 / Real.sqrt ((y 0) ^ 2 + 1)| ≤
        |x 0 - y 0| := by
      simpa [Real.norm_eq_abs] using hmv
    have hnorm_eq : ‖grad1D x - grad1D y‖ =
        |x 0 / Real.sqrt ((x 0) ^ 2 + 1) - y 0 / Real.sqrt ((y 0) ^ 2 + 1)| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [grad1D, Real.sqrt_sq_eq_abs]
    have hxy : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (0 : Fin 1)
    rw [one_mul, hnorm_eq]
    exact hmv'.trans hxy

private lemma isBoundedBelow_obj1D : IsBoundedBelow 1 obj1D := by
  rw [isBoundedBelow_iff]; intro θ
  have h1 : (1 : ℝ) ≤ (θ 0) ^ 2 + 1 := by nlinarith [sq_nonneg (θ 0)]
  simpa [obj1D] using Real.sqrt_le_sqrt h1

private lemma hasBoundedGradient_grad1D : HasBoundedGradient 1 grad1D := by
  rw [hasBoundedGradient_iff]; refine ⟨zero_lt_one, fun θ ↦ ?_⟩
  have h1 : ‖grad1D θ‖ = |θ 0 / Real.sqrt ((θ 0) ^ 2 + 1)| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    rfl
  have hpos : 0 < (θ 0) ^ 2 + 1 := by positivity
  rw [h1, abs_div, abs_of_pos (Real.sqrt_pos.mpr hpos), div_le_one (Real.sqrt_pos.mpr hpos),
    ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

private noncomputable def radState (b : ℕ → ℕ) (γ β : ℝ) (eta : ℕ → ℝ)
    (theta0 : EuclideanSpace ℝ (Fin 1)) :
    ℕ → ((ℕ × ℕ) → Bool) → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  | 0, _ => (theta0, 0)
  | t + 1, ω =>
      let st := radState b γ β eta theta0 t ω
      let g := grad1D st.1 +
        ((b (t + 1) : ℝ)⁻¹) • ∑ j : Fin (b (t + 1)), boolRadVec (ω (t + 1, (j : ℕ)))
      powerStepStep γ β 0 (eta (t + 1)) st g

private noncomputable def radSampleGrad (b : ℕ → ℕ) (γ β : ℝ) (eta : ℕ → ℝ)
    (theta0 : EuclideanSpace ℝ (Fin 1)) (t : ℕ) (j : Fin (b t)) (ω : (ℕ × ℕ) → Bool) :
    EuclideanSpace ℝ (Fin 1) :=
  grad1D (radState b γ β eta theta0 (t - 1) ω).1 + boolRadVec (ω (t, (j : ℕ)))

private lemma powerStepRollout_radSampleGrad (b : ℕ → ℕ) (hb : ∀ t : ℕ, 1 ≤ t → 1 ≤ b t)
    (γ β : ℝ) (eta : ℕ → ℝ) (theta0 : EuclideanSpace ℝ (Fin 1)) (t : ℕ) (ω : (ℕ × ℕ) → Bool) :
    powerStepRollout γ β 0 eta (fun s ↦ minibatchGrad b (radSampleGrad b γ β eta theta0) s ω)
        theta0 t =
      radState b γ β eta theta0 t ω := by
  induction t with
  | zero => simp [powerStepRollout_zero, radState]
  | succ t ih =>
    have hb1 : (0 : ℝ) < (b (t + 1) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hb (t + 1) (Nat.succ_pos t)))
    rw [powerStepRollout_succ, ih]
    have hgrad : minibatchGrad b (radSampleGrad b γ β eta theta0) (t + 1) ω =
        grad1D (radState b γ β eta theta0 t ω).1 +
          ((b (t + 1) : ℝ)⁻¹) • ∑ j : Fin (b (t + 1)), boolRadVec (ω (t + 1, (j : ℕ))) := by
      rw [minibatchGrad_apply]
      simp_rw [radSampleGrad, Nat.add_sub_cancel]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_add,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hb1.ne', one_smul]
    rw [hgrad]; rfl

private lemma stochTheta_radSampleGrad (b : ℕ → ℕ) (hb : ∀ t : ℕ, 1 ≤ t → 1 ≤ b t)
    (γ β : ℝ) (eta : ℕ → ℝ) (theta0 : EuclideanSpace ℝ (Fin 1)) (t : ℕ) (ω : (ℕ × ℕ) → Bool) :
    stochTheta γ β eta (minibatchGrad b (radSampleGrad b γ β eta theta0)) theta0 t ω =
      (radState b γ β eta theta0 t ω).1 := by
  rw [stochTheta_def, powerStepRollout_radSampleGrad b hb]

private lemma measurable_radState (b : ℕ → ℕ) (γ β : ℝ) (hβ0 : 0 < β) (eta : ℕ → ℝ)
    (theta0 : EuclideanSpace ℝ (Fin 1)) (t : ℕ) :
    Measurable[radFiltration t] (fun ω ↦ radState b γ β eta theta0 t ω) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have ih1 : Measurable[radFiltration (t + 1)]
        (fun ω ↦ radState b γ β eta theta0 t ω) :=
      ih.mono (radFiltration_mono (Nat.le_succ t)) le_rfl
    have hrad_sum : Measurable[radFiltration (t + 1)]
        (fun ω ↦ ((b (t + 1) : ℝ)⁻¹) •
          ∑ j : Fin (b (t + 1)), boolRadVec (ω (t + 1, (j : ℕ)))) :=
      Measurable.const_smul (Finset.measurable_sum (Finset.univ : Finset (Fin (b (t + 1))))
        fun j _ ↦ (measurable_of_countable boolRadVec).comp
          (measurable_eval_radFiltration (j := (j : ℕ)) le_rfl)) ((b (t + 1) : ℝ)⁻¹)
    have hg := (isLSmooth_obj1D.continuous_grad.measurable.comp
      (measurable_fst.comp ih1)).add hrad_sum
    have hcont : Continuous (fun p : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
        EuclideanSpace ℝ (Fin 1) ↦ powerStepStep γ β 0 (eta (t + 1)) p.1 p.2) := by
      have heq : (fun p : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
          EuclideanSpace ℝ (Fin 1) ↦ powerStepStep γ β 0 (eta (t + 1)) p.1 p.2) =
          fun p ↦ (p.1.1 - eta (t + 1) • (signedPower β (γ • p.1.2 + p.2) + (0 : ℝ) • p.1.1),
            γ • p.1.2 + p.2) := by
        ext p <;> simp only [powerStepStep_def]
      rw [heq]
      refine Continuous.prodMk ?_
        (((continuous_snd.comp continuous_fst).const_smul γ).add continuous_snd)
      exact (continuous_fst.comp continuous_fst).sub
        ((((continuous_signedPower hβ0).comp
          (((continuous_snd.comp continuous_fst).const_smul γ).add continuous_snd)).add
          ((continuous_fst.comp continuous_fst).const_smul (0 : ℝ))).const_smul (eta (t + 1)))
    exact hcont.measurable.comp (ih1.prodMk hg)

private lemma measurable_radSampleGrad (b : ℕ → ℕ) (γ β : ℝ) (hβ0 : 0 < β) (eta : ℕ → ℝ)
    (theta0 : EuclideanSpace ℝ (Fin 1)) (t : ℕ) (j : Fin (b t)) :
    Measurable[radFiltration t] (radSampleGrad b γ β eta theta0 t j) :=
  (isLSmooth_obj1D.continuous_grad.measurable.comp (measurable_fst.comp
    ((measurable_radState b γ β hβ0 eta theta0 (t - 1)).mono
      (radFiltration_mono (Nat.sub_le t 1)) le_rfl))).add
    ((measurable_of_countable boolRadVec).comp (measurable_eval_radFiltration le_rfl))

private lemma indep_future_radFiltration {n t : ℕ} (ht : 1 ≤ t) :
    Indep (MeasurableSpace.comap (fun (ω : (ℕ × ℕ) → Bool) (j : Fin n) ↦ ω (t, (j : ℕ)))
        inferInstance)
      (radFiltration (t - 1)) rademacherMeas := by
  let S : Set (ℕ × ℕ) := {p : ℕ × ℕ | p.1 ≤ t - 1}
  let T : Set (ℕ × ℕ) := Set.range (fun j : Fin n ↦ (t, (j : ℕ)))
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro p hp ⟨j, hj⟩
    change p.1 ≤ t - 1 at hp
    have h1 : p.1 = t := congrArg Prod.fst hj.symm
    omega
  have hind := (TauCeti.Probability.indepFun_domRestrict_infinitePi
    (fun _ : ℕ × ℕ ↦ uniformBool) hST).symm
  have hproj : Measurable (fun (g : T → Bool) (j : Fin n) ↦ g ⟨(t, (j : ℕ)), j, rfl⟩) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  exact (IndepFun_iff_Indep _ _ _).mp (hind.comp hproj measurable_id)

private lemma indep_single_radFiltration {t j : ℕ} (ht : 1 ≤ t) :
    Indep ((inferInstance : MeasurableSpace Bool).comap
        (fun ω : (ℕ × ℕ) → Bool ↦ ω (t, j)))
      (radFiltration (t - 1)) rademacherMeas := by
  have hdisj : Disjoint {p : ℕ × ℕ | p.1 ≤ t - 1} ({(t, j)} : Set (ℕ × ℕ)) := by
    rw [Set.disjoint_singleton_right]; simp only [Set.mem_ofPred_eq]; omega
  have hind0 := (TauCeti.Probability.indepFun_domRestrict_infinitePi
    (fun _ : ℕ × ℕ ↦ uniformBool) hdisj).symm
  exact (IndepFun_iff_Indep _ _ _).mp
    (hind0.comp (measurable_pi_apply (⟨(t, j), rfl⟩ : ({(t, j)} : Set (ℕ × ℕ)))) measurable_id)

private lemma iCondIndepFun_radSampleGrad (b : ℕ → ℕ) (γ β : ℝ) (hβ0 : 0 < β) (eta : ℕ → ℝ)
    (theta0 : EuclideanSpace ℝ (Fin 1)) {t : ℕ} (ht : 1 ≤ t) :
    iCondIndepFun (radFiltration (t - 1)) (radFiltration_le (t - 1))
      (radSampleGrad b γ β eta theta0 t) rademacherMeas := by
  classical
  have hsamp_m0 : ∀ j : Fin (b t), Measurable (radSampleGrad b γ β eta theta0 t j) :=
    fun j ↦ (measurable_radSampleGrad b γ β hβ0 eta theta0 t j).mono (radFiltration_le t) le_rfl
  rw [iCondIndepFun_iff_condExp_inter_preimage_eq_mul (fun _ ↦ inferInstance) _ hsamp_m0]
  intro S sets hsets
  let gbar : ((ℕ × ℕ) → Bool) → EuclideanSpace ℝ (Fin 1) :=
    fun ω ↦ grad1D (radState b γ β eta theta0 (t - 1) ω).1
  have hgbar_meas : Measurable[radFiltration (t - 1)] gbar :=
    isLSmooth_obj1D.continuous_grad.measurable.comp
      (measurable_fst.comp (measurable_radState b γ β hβ0 eta theta0 (t - 1)))
  let Z : ((ℕ × ℕ) → Bool) → (Fin (b t) → Bool) := fun ω j ↦ ω (t, (j : ℕ))
  let φ : EuclideanSpace ℝ (Fin 1) × (Fin (b t) → Bool) → ℝ :=
    fun p ↦ ∏ j ∈ S, (if p.1 + boolRadVec (p.2 j) ∈ sets j then (1 : ℝ) else 0)
  have hφ_meas : Measurable φ := by
    refine Finset.measurable_prod S fun j hj ↦ Measurable.ite ?_ measurable_const measurable_const
    exact (measurable_fst.add ((measurable_of_countable boolRadVec).comp
      ((measurable_pi_apply j).comp measurable_snd))) (hsets j hj)
  have hφ_eq : (fun ω ↦ φ (gbar ω, Z ω)) =
      (⋂ j ∈ S, radSampleGrad b γ β eta theta0 t j ⁻¹' sets j).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; simp only [φ, Set.indicator_apply, Set.mem_iInter, Set.mem_preimage]
    change (∏ j ∈ S, if radSampleGrad b γ β eta theta0 t j ω ∈ sets j then (1 : ℝ) else 0) =
      if ∀ j ∈ S, radSampleGrad b γ β eta theta0 t j ω ∈ sets j then (1 : ℝ) else 0
    by_cases hmem : ∀ j ∈ S, radSampleGrad b γ β eta theta0 t j ω ∈ sets j
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hmem)]
      exact Finset.prod_eq_one fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h (hmem j hj))
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hmem h)]
      push Not at hmem
      obtain ⟨j, hj, hnot⟩ := hmem
      exact Finset.prod_eq_zero hj (ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h))
  have hce_lhs := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (radFiltration_le (t - 1)) hgbar_meas (Measurable.of_eval fun j ↦ measurable_pi_apply _)
    (indep_future_radFiltration (n := b t) ht) hφ_meas.stronglyMeasurable
    (hφ_eq.symm ▸ Integrable.indicator (integrable_const (1 : ℝ))
      (Finset.measurableSet_biInter S fun j hj ↦ hsamp_m0 j (hsets j hj)))
  have hmap : rademacherMeas.map Z = Measure.infinitePi (fun _ : Fin (b t) ↦ uniformBool) :=
    Measure.map_infinitePi_infinitePi_of_inj fun j₁ j₂ h ↦ Fin.ext (Prod.mk.inj h).2
  have hce_single : ∀ j ∈ S,
      rademacherMeas⟦radSampleGrad b γ β eta theta0 t j ⁻¹' sets j | radFiltration (t - 1)⟧
        =ᵐ[rademacherMeas] fun ω ↦ ∫ bval : Bool,
          (if gbar ω + boolRadVec bval ∈ sets j then (1 : ℝ) else 0) ∂uniformBool := by
    intro j hj
    let ψj : EuclideanSpace ℝ (Fin 1) × Bool → ℝ :=
      fun p ↦ if p.1 + boolRadVec p.2 ∈ sets j then (1 : ℝ) else 0
    have hψj_meas : Measurable ψj := Measurable.ite
      ((measurable_fst.add ((measurable_of_countable boolRadVec).comp measurable_snd)) (hsets j hj))
      measurable_const measurable_const
    have hψj_eq : (fun ω ↦ ψj (gbar ω, ω (t, (j : ℕ)))) =
        (radSampleGrad b γ β eta theta0 t j ⁻¹' sets j).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [ψj, Set.indicator_apply, radSampleGrad, gbar]
    have hcej := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      (radFiltration_le (t - 1)) hgbar_meas (measurable_pi_apply (t, (j : ℕ)))
      (indep_single_radFiltration ht) hψj_meas.stronglyMeasurable
      (hψj_eq.symm ▸ Integrable.indicator (integrable_const (1 : ℝ)) (hsamp_m0 j (hsets j hj)))
    have hmapj : rademacherMeas.map (fun ω : (ℕ × ℕ) → Bool ↦ ω (t, (j : ℕ))) = uniformBool :=
      Measure.infinitePi_map_eval _ (t, (j : ℕ))
    rwa [hψj_eq, hmapj] at hcej
  have hprod_eval (g : EuclideanSpace ℝ (Fin 1)) :
      ∫ z : Fin (b t) → Bool, φ (g, z) ∂(Measure.infinitePi fun _ : Fin (b t) ↦ uniformBool) =
        ∏ j ∈ S, ∫ bval : Bool,
          (if g + boolRadVec bval ∈ sets j then (1 : ℝ) else 0) ∂uniformBool := by
    let ν := Measure.infinitePi (fun _ : Fin (b t) ↦ uniformBool)
    have : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
    rw [integral_fintype Integrable.of_finite]
    have hterm_eq (z : Fin (b t) → Bool) :
        ν.real {z} • φ (g, z) = ∏ j : Fin (b t), (uniformBool.real {z j} *
          (if j ∈ S then (if g + boolRadVec (z j) ∈ sets j then (1 : ℝ) else 0) else 1)) := by
      have hmz : ν.real {z} = ∏ j : Fin (b t), uniformBool.real {z j} := by
        rw [Measure.real, Measure.infinitePi_singleton_of_fintype, ENNReal.toReal_prod]; rfl
      rw [hmz, smul_eq_mul, Finset.prod_mul_distrib]
      congr 1; dsimp only [φ]; rw [Fintype.prod_ite_mem]
    dsimp only [ν] at hterm_eq
    simp_rw [hterm_eq]
    rw [← Fintype.prod_sum (fun (j : Fin (b t)) (bval : Bool) ↦
      uniformBool.real {bval} *
        (if j ∈ S then (if g + boolRadVec bval ∈ sets j then (1 : ℝ) else 0) else 1))]
    rw [← Finset.prod_subset (Finset.subset_univ S) fun j _ hjS ↦ by
      simp only [hjS, ↓reduceIte, mul_one, Fintype.sum_bool]
      have hreal (x : Bool) : uniformBool.real {x} = (2 : ℝ)⁻¹ := by
        simp [Measure.real, uniformBool]
      rw [hreal true, hreal false]; norm_num]
    exact Finset.prod_congr rfl fun j hj ↦ by rw [integral_fintype Integrable.of_finite]; simp [hj]
  have hce_all : ∀ᵐ ω ∂rademacherMeas, ∀ j ∈ S,
      rademacherMeas[(radSampleGrad b γ β eta theta0 t j ⁻¹' sets j).indicator
          (fun _ ↦ (1 : ℝ)) | radFiltration (t - 1)] ω =
        ∫ bval : Bool, (if gbar ω + boolRadVec bval ∈ sets j then (1 : ℝ) else 0) ∂uniformBool :=
    (ae_ball_iff S.countable_toSet).mpr hce_single
  filter_upwards [hce_lhs, hce_all] with ω hω_lhs hω_single
  rw [← hφ_eq, hω_lhs, hmap, hprod_eval (gbar ω), Finset.prod_apply]
  exact Finset.prod_congr rfl fun j hj ↦ (hω_single j hj).symm

private lemma radSampleGrad_unbiased (b : ℕ → ℕ) (γ β : ℝ) (hβ0 : 0 < β) (eta : ℕ → ℝ)
    (theta0 : EuclideanSpace ℝ (Fin 1)) (hb : ∀ t : ℕ, 1 ≤ t → 1 ≤ b t)
    {t : ℕ} (ht : 1 ≤ t) (j : Fin (b t)) :
    rademacherMeas[radSampleGrad b γ β eta theta0 t j | radFiltration (t - 1)] =ᵐ[rademacherMeas]
      fun ω ↦ grad1D (stochTheta γ β eta (minibatchGrad b (radSampleGrad b γ β eta theta0))
        theta0 (t - 1) ω) := by
  let gbar : ((ℕ × ℕ) → Bool) → EuclideanSpace ℝ (Fin 1) :=
    fun ω ↦ grad1D (radState b γ β eta theta0 (t - 1) ω).1
  have hgbar_sm : StronglyMeasurable[radFiltration (t - 1)] gbar :=
    (isLSmooth_obj1D.continuous_grad.measurable.comp (measurable_fst.comp
      (measurable_radState b γ β hβ0 eta theta0 (t - 1)))).stronglyMeasurable
  have hgbar_int : Integrable gbar rademacherMeas :=
    Integrable.of_bound (hgbar_sm.mono (radFiltration_le (t - 1))).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ hasBoundedGradient_grad1D.norm_le _)
  have hrad_int : Integrable (fun ω : (ℕ × ℕ) → Bool ↦ boolRadVec (ω (t, (j : ℕ))))
      rademacherMeas := by
    refine Integrable.of_bound ((measurable_of_countable boolRadVec).comp
      (measurable_pi_apply (t, (j : ℕ)))).stronglyMeasurable.aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        nlinarith [norm_boolRadVec_sq (ω (t, (j : ℕ))), norm_nonneg (boolRadVec (ω (t, (j : ℕ))))])
  have hce_noise := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (radFiltration_le (t - 1)) hgbar_sm.measurable (measurable_pi_apply (t, (j : ℕ)))
    (indep_single_radFiltration ht)
    ((continuous_of_discreteTopology (f := boolRadVec)).comp continuous_snd).stronglyMeasurable
    (by simpa using hrad_int)
  have hmap : rademacherMeas.map (fun ω : (ℕ × ℕ) → Bool ↦ ω (t, (j : ℕ))) = uniformBool :=
    Measure.infinitePi_map_eval _ (t, (j : ℕ))
  rw [show radSampleGrad b γ β eta theta0 t j = gbar + fun ω ↦ boolRadVec (ω (t, (j : ℕ))) from
    rfl]
  have hadd := condExp_add hgbar_int hrad_int (radFiltration (t - 1))
  have hce_gbar := condExp_of_stronglyMeasurable (radFiltration_le (t - 1)) hgbar_sm hgbar_int
  filter_upwards [hadd, hce_noise] with ω haddω hnoiseω
  rw [haddω, Pi.add_apply, hce_gbar]
  have h0 : rademacherMeas[fun ω' : (ℕ × ℕ) → Bool ↦ boolRadVec (ω' (t, (j : ℕ))) |
      radFiltration (t - 1)] ω = 0 := by
    simpa [hmap, integral_uniformBool_boolRadVec] using hnoiseω
  rw [h0, add_zero, stochTheta_radSampleGrad b hb]

/-- **Non-vacuity witness for Corollary 3**: there exists a genuine non-degenerate stochastic
mini-batch process on `((ℕ × ℕ) → Bool, rademacherMeas)` with growing mini-batches
$b_t = \lceil 2 t \rceil \ge 2$ for all $t \ge 1$, smooth bounded-below bounded-gradient 1D
objective `obj1D` (`grad1D theta0 ≠ 0`), and nontrivial per-sample noise $v = 1 > 0$. -/
theorem minibatch_cor_nonvacuous :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (mF : ℕ → MeasurableSpace Ω) (hm : ∀ s, mF s ≤ m0) (b : ℕ → ℕ)
      (sampleGrad : ∀ t : ℕ, Fin (b t) → Ω → EuclideanSpace ℝ (Fin 1))
      (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (theta0 : EuclideanSpace ℝ (Fin 1)) (L₂ fStar G₂ v γ β c a : ℝ),
      0 ≤ γ ∧ γ < 1 ∧ 0 < β ∧ β ≤ 1 ∧ 0 < c ∧ 0 < v ∧ 0 < a ∧
      IsLSmooth L₂ f gradF ∧ IsBoundedBelow fStar f ∧ HasBoundedGradient G₂ gradF ∧
      gradF theta0 ≠ 0 ∧
      (∀ ⦃s r⦄, s ≤ r → mF s ≤ mF r) ∧
      (∀ t, 1 ≤ t → 2 ≤ b t) ∧ (∀ t, b t = Nat.ceil (a * (t : ℝ))) ∧
      (∀ t, 1 ≤ t → ∀ j, Measurable[mF t] (sampleGrad t j)) ∧
      (∀ t, 1 ≤ t → iCondIndepFun (mF (t - 1)) (hm (t - 1)) (sampleGrad t) μ) ∧
      (∀ t, 1 ≤ t → ∀ j, μ[sampleGrad t j | mF (t - 1)] =ᵐ[μ]
        fun ω ↦ gradF (stochTheta γ β (fun _ ↦ c) (minibatchGrad b sampleGrad) theta0
          (t - 1) ω)) ∧
      (∀ t, 1 ≤ t → ∀ j, Integrable (fun ω ↦ ‖sampleGrad t j ω -
          gradF (stochTheta γ β (fun _ ↦ c) (minibatchGrad b sampleGrad) theta0
            (t - 1) ω)‖ ^ 2) μ ∧
        (μ[fun ω ↦ ‖sampleGrad t j ω - gradF (stochTheta γ β (fun _ ↦ c)
            (minibatchGrad b sampleGrad) theta0 (t - 1) ω)‖ ^ 2 | mF (t - 1)] ≤ᵐ[μ]
          fun _ ↦ v ^ 2)) ∧
      (∀ t, 1 ≤ t → ∀ j ω, ‖sampleGrad t j ω - gradF (stochTheta γ β (fun _ ↦ c)
        (minibatchGrad b sampleGrad) theta0 (t - 1) ω)‖ ^ 2 = v ^ 2) := by
  let b : ℕ → ℕ := fun t ↦ Nat.ceil ((2 : ℝ) * (t : ℝ))
  let theta0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let eta : ℕ → ℝ := fun _ ↦ 1
  let samp := radSampleGrad b (1 / 2) (1 / 2) eta theta0
  have hb_ge2 : ∀ t : ℕ, 1 ≤ t → 2 ≤ b t := fun t ht ↦ by
    have h2t : (2 : ℝ) ≤ (b t : ℝ) := by
      have ht' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      exact (by linarith : (2 : ℝ) ≤ 2 * (t : ℝ)).trans (Nat.le_ceil _)
    exact_mod_cast h2t
  have hb1 : ∀ t : ℕ, 1 ≤ t → 1 ≤ b t := fun t ht ↦ le_trans (by norm_num) (hb_ge2 t ht)
  have hgrad0 : grad1D theta0 ≠ 0 := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp only [grad1D, theta0, PiLp.zero_apply] at h0
    exact (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))).ne' h0
  have hnorm_sq : ∀ t : ℕ, 1 ≤ t → ∀ j : Fin (b t), ∀ ω : (ℕ × ℕ) → Bool,
      ‖samp t j ω - grad1D (stochTheta (1 / 2) (1 / 2) eta
        (minibatchGrad b samp) theta0 (t - 1) ω)‖ ^ 2 = (1 : ℝ) ^ 2 := by
    intro t ht j ω
    rw [stochTheta_radSampleGrad b hb1]
    change ‖grad1D (radState b (1 / 2) (1 / 2) eta theta0 (t - 1) ω).1 +
        boolRadVec (ω (t, (j : ℕ))) -
      grad1D (radState b (1 / 2) (1 / 2) eta theta0 (t - 1) ω).1‖ ^ 2 = 1 ^ 2
    rw [add_sub_cancel_left, norm_boolRadVec_sq, one_pow]
  refine ⟨(ℕ × ℕ) → Bool, inferInstance, inferInstance, rademacherMeas,
    instIsProbabilityMeasureRademacherMeas, radFiltration, radFiltration_le, b, samp, obj1D,
    grad1D, theta0, 1, 1, 1, 1, 1 / 2, 1 / 2, 1, 2, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, isLSmooth_obj1D, isBoundedBelow_obj1D,
    hasBoundedGradient_grad1D, hgrad0, fun _ _ h ↦ radFiltration_mono h, hb_ge2, fun _ ↦ rfl,
    fun t _ j ↦ measurable_radSampleGrad b (1 / 2) (1 / 2) (by norm_num) eta theta0 t j,
    fun t ht ↦ iCondIndepFun_radSampleGrad b (1 / 2) (1 / 2) (by norm_num) eta theta0 ht,
    fun t ht j ↦ radSampleGrad_unbiased b (1 / 2) (1 / 2) (by norm_num) eta theta0 hb1 ht j,
    fun t ht j ↦ ?_, hnorm_sq⟩
  rw [show (fun ω ↦ ‖samp t j ω - grad1D (stochTheta (1 / 2) (1 / 2) eta
      (minibatchGrad b samp) theta0 (t - 1) ω)‖ ^ 2) = fun _ ↦ (1 : ℝ) ^ 2 from
    funext (hnorm_sq t ht j)]
  exact ⟨integrable_const _,
    (EventuallyEq.of_eq
      (condExp_const (μ := rademacherMeas) (radFiltration_le (t - 1)) ((1 : ℝ) ^ 2))).le⟩

end NonVacuity

/-! ### Section 2: Euclidean-to-Native Specialization of Theorem 1
(`proofs.tex:33-38, 195-196`) -/

/-- **Theorem 1 (Euclidean-to-native $\ell_q^q$ specialization, `proofs.tex:33-38`)**:
under Euclidean $L_2$-smoothness, boundedness below, Euclidean gradient bound $G_2$, and
conditional Euclidean variance bound $\sigma_2^2$, substituting
$L_p = d^{(1-\beta)/(1+\beta)} L_2$, $G = d^{1/q - 1/2} G_2$, and $\sigma = d^{1/q - 1/2} \sigma_2$
into `finite_horizon_stationarity_bound` yields the finite-horizon $\ell_q^q$ stationarity bound. -/
theorem euclidean_finite_horizon_stationarity_bound_lpNorm {Ω : Type*} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {mF : ℕ → MeasurableSpace Ω} {d : ℕ}
    (hd : 1 ≤ d) {L₂ fStar G₂ σ₂ γ β c : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hc : 0 < c) (hσ₂ : 0 ≤ σ₂)
    {T : ℕ} (hT : 1 ≤ T) (hsm : IsLSmooth L₂ f gradF) (hfb : IsBoundedBelow fStar f)
    (hG : HasBoundedGradient G₂ gradF) (hm : ∀ s : ℕ, mF s ≤ m0)
    (hvar : ∀ t : ℕ, 1 ≤ t → AEStronglyMeasurable (grad t) μ ∧
      Integrable (fun ω ↦ ‖gradNoise γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF grad theta0 t ω‖ ^
        2) μ ∧
      (μ[fun ω ↦ ‖gradNoise γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF grad theta0 t ω‖ ^ 2 |
          mF (t - 1)] ≤ᵐ[μ] fun _ ↦ σ₂ ^ 2)) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
        (gradF (stochTheta γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) grad theta0 (t - 1) ω)) ^
          (1 + β) ∂μ ≤
      theoryRT
          (theoryC1 (f theta0 - fStar) c ((d : ℝ) ^ ((1 - β) / (1 + β)) * L₂) γ
            ((d : ℝ) ^ (1 / (1 + β) - 1 / 2) * G₂) ((d : ℝ) ^ (1 / (1 + β) - 1 / 2) * σ₂) β)
          (theoryC2 γ ((d : ℝ) ^ (1 / (1 + β) - 1 / 2) * G₂)
            ((d : ℝ) ^ (1 / (1 + β) - 1 / 2) * σ₂) β) T +
        theoryCBeta β * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
            (gradNoise γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF grad theta0 t ω) ^
              (1 + β) ∂μ) :=
  finite_horizon_stationarity_bound hγ0 hγ1 hβ0 hβ1 hc hT
    (isDualSmooth_of_isLSmooth hd hβ0 hβ1 hsm) hfb
    (hasBoundedDualGrad_of_hasBoundedGradient hd hβ0 hβ1 hG)
    (hasCondLpNoiseBound_of_condEuclideanVariance hβ0 hβ1 hsm.continuous_grad hσ₂ hm hvar)

/-- **Theorem 1 (Euclidean-to-native squared Euclidean specialization, `proofs.tex:33-38`)**:
converting Euclidean constants $(L_2, G_2, \sigma_2)$ to native constants
$L_p = d^{(1-\beta)/(1+\beta)} L_2$, $G = d^{1/q - 1/2} G_2$, and
$\sigma^q = d^{1 - q/2} \sigma_2^q$ in `avg_expected_grad_norm_sq_le_stationarity_uniform` yields
the average expected squared Euclidean gradient bound. -/
theorem euclidean_finite_horizon_stationarity_bound {Ω : Type*} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {mF : ℕ → MeasurableSpace Ω} {d : ℕ}
    (hd : 1 ≤ d) {L₂ fStar G₂ σ₂ γ β c : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hc : 0 < c) (hσ₂ : 0 ≤ σ₂)
    {T : ℕ} (hT : 1 ≤ T) (hsm : IsLSmooth L₂ f gradF) (hfb : IsBoundedBelow fStar f)
    (hG : HasBoundedGradient G₂ gradF) (hm : ∀ s : ℕ, mF s ≤ m0)
    (hvar : ∀ t : ℕ, 1 ≤ t → AEStronglyMeasurable (grad t) μ ∧
      Integrable (fun ω ↦ ‖gradNoise γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF grad theta0 t ω‖ ^
        2) μ ∧
      (μ[fun ω ↦ ‖gradNoise γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF grad theta0 t ω‖ ^ 2 |
          mF (t - 1)] ≤ᵐ[μ] fun _ ↦ σ₂ ^ 2)) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradF (stochTheta γ β
        (fun _ ↦ c / Real.sqrt (T : ℝ)) grad theta0 (t - 1) ω)‖ ^ 2 ∂μ ≤
      ((d : ℝ) ^ (1 / (1 + β) - 1 / 2) * G₂) ^ (1 - β) *
        (theoryRT
            (theoryC1 (f theta0 - fStar) c ((d : ℝ) ^ ((1 - β) / (1 + β)) * L₂) γ
              ((d : ℝ) ^ (1 / (1 + β) - 1 / 2) * G₂) ((d : ℝ) ^ (1 / (1 + β) - 1 / 2) * σ₂) β)
            (theoryC2 γ ((d : ℝ) ^ (1 / (1 + β) - 1 / 2) * G₂)
              ((d : ℝ) ^ (1 / (1 + β) - 1 / 2) * σ₂) β) T +
          theoryCBeta β * ((d : ℝ) ^ (1 - (1 + β) / 2) * σ₂ ^ (1 + β))) := by
  have h1β : (0 : ℝ) < 1 + β := by linarith
  have hσ_rpow : ((d : ℝ) ^ (1 / (1 + β) - 1 / 2) * σ₂) ^ (1 + β) =
      (d : ℝ) ^ (1 - (1 + β) / 2) * σ₂ ^ (1 + β) := by
    rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg d) _) hσ₂,
      ← Real.rpow_mul (Nat.cast_nonneg d),
      show (1 / (1 + β) - 1 / 2) * (1 + β) = 1 - (1 + β) / 2 by field_simp [h1β.ne']]
  rw [← hσ_rpow]
  exact avg_expected_grad_norm_sq_le_stationarity_uniform hγ0 hγ1 hβ0 hβ1 hc hT
    (isDualSmooth_of_isLSmooth hd hβ0 hβ1 hsm) hfb
    (hasBoundedDualGrad_of_hasBoundedGradient hd hβ0 hβ1 hG)
    (hasCondLpNoiseBound_of_condEuclideanVariance hβ0 hβ1 hsm.continuous_grad hσ₂ hm hvar)

/-- **Theorem 1 (Euclidean-to-native minimum-iterate specialization)**:
$\min_{t \le T} \mathbb{E}\|\bar{\mathbf{g}}_t\|_2^2 \le G^{1-\beta} (R_T + C_\beta \sigma^q)$
with the Euclidean-to-native conversions of `\label{eq:dimension-conversion}`. -/
theorem euclidean_min_step_expected_grad_norm_sq_le_stationarity {Ω : Type*}
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {mF : ℕ → MeasurableSpace Ω} {d : ℕ} (hd : 1 ≤ d) {L₂ fStar G₂ σ₂ γ β c : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hc : 0 < c) (hσ₂ : 0 ≤ σ₂)
    {T : ℕ} (hT : 1 ≤ T) (hsm : IsLSmooth L₂ f gradF) (hfb : IsBoundedBelow fStar f)
    (hG : HasBoundedGradient G₂ gradF) (hm : ∀ s : ℕ, mF s ≤ m0)
    (hvar : ∀ t : ℕ, 1 ≤ t → AEStronglyMeasurable (grad t) μ ∧
      Integrable (fun ω ↦ ‖gradNoise γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF grad theta0 t ω‖ ^
        2) μ ∧
      (μ[fun ω ↦ ‖gradNoise γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) gradF grad theta0 t ω‖ ^ 2 |
          mF (t - 1)] ≤ᵐ[μ] fun _ ↦ σ₂ ^ 2)) :
    (Finset.Icc 1 T).inf' (⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩) (fun t ↦
        ∫ ω, ‖gradF (stochTheta γ β (fun _ ↦ c / Real.sqrt (T : ℝ)) grad theta0 (t - 1) ω)‖ ^
          2 ∂μ) ≤
      ((d : ℝ) ^ (1 / (1 + β) - 1 / 2) * G₂) ^ (1 - β) *
        (theoryRT
            (theoryC1 (f theta0 - fStar) c ((d : ℝ) ^ ((1 - β) / (1 + β)) * L₂) γ
              ((d : ℝ) ^ (1 / (1 + β) - 1 / 2) * G₂) ((d : ℝ) ^ (1 / (1 + β) - 1 / 2) * σ₂) β)
            (theoryC2 γ ((d : ℝ) ^ (1 / (1 + β) - 1 / 2) * G₂)
              ((d : ℝ) ^ (1 / (1 + β) - 1 / 2) * σ₂) β) T +
          theoryCBeta β * ((d : ℝ) ^ (1 - (1 + β) / 2) * σ₂ ^ (1 + β))) := by
  have h1β : (0 : ℝ) < 1 + β := by linarith
  have hσ_rpow : ((d : ℝ) ^ (1 / (1 + β) - 1 / 2) * σ₂) ^ (1 + β) =
      (d : ℝ) ^ (1 - (1 + β) / 2) * σ₂ ^ (1 + β) := by
    rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg d) _) hσ₂,
      ← Real.rpow_mul (Nat.cast_nonneg d),
      show (1 / (1 + β) - 1 / 2) * (1 + β) = 1 - (1 + β) / 2 by field_simp [h1β.ne']]
  rw [← hσ_rpow]
  exact min_step_expected_grad_norm_sq_le_stationarity hγ0 hγ1 hβ0 hβ1 hc hT
    (isDualSmooth_of_isLSmooth hd hβ0 hβ1 hsm) hfb
    (hasBoundedDualGrad_of_hasBoundedGradient hd hβ0 hβ1 hG)
    (hasCondLpNoiseBound_of_condEuclideanVariance hβ0 hβ1 hsm.continuous_grad hσ₂ hm hvar)

end Papers.arxiv_2605_10335
