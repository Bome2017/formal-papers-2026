module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguo Zhang, Cheng Kui, Qian Ma, Dongrui
   Wu, "Local Differential Privacy via Dynamic Quantization in Distributed Online Stochastic
   Optimization", arXiv:2605.29845, https://arxiv.org/abs/2605.29845. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29845.Defs
public import Papers.arxiv_2605_29845.GraphConsensus
public import Papers.arxiv_2605_29845.QuantizerMoments
public import Papers.arxiv_2605_29845.ConvergenceAnalysis
public import Papers.arxiv_2605_29845.ConvergenceRates
public import Papers.arxiv_2605_29845.PrivacyAnalysis

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Joint Non-Vacuity Witness and Step III Conditional Variance Counterexample

Constructs a single explicit, non-degenerate `2`-agent (`m = 2`, `d = 1`) distributed online
stochastic optimization system (`Data = Bool`) jointly satisfying every standing assumption and
parameter threshold of:

- Assumptions 1–4 (`HasOptimalAndBoundedLevelSets`, `HasBoundedVarianceLipschitzGrad`,
  `HasBoundedGradL1`, `HasSpanningTreeWeights`), Remark 1 (`IsStronglyConnectedWeights`),
  `HasPositiveLeftEigenvector`, `IsValidAlgoParams`, and `IsAlgoStochasticProcess`;
- Theorem 1 (`theorem1_convergence`, `theorem1_part_a`, `theorem1_part_b`) and Remark 2
  (`remark2_convergence_rates`);
- Theorem 2(1) (`theorem2_finite_horizon_ldp` at `T = 2`), Theorem 2(2)
  (`theorem2_infinite_horizon_ldp`), Remark 3 (`remark3_infinite_horizon_achievable_and_monotone`),
  and Remark 4 (`remark4_unified_dp_budget`).

On the same genuine stochastic process, also proves `erratum3_step3_cond_variance_counterexample`,
showing that at iteration `t = 1` on an event `E` of probability `1 / 4`, the quantized
initialization `Q(ψ_0) = 0` reveals the initial sample `x_0^0` in `ψ_1^0` (hence in every adapted
filtration, including the minimal iterate filtration), giving conditional empirical-gradient
variance `κ^2 = 3 > 3 / 2 = κ^2 / (t + 1)` and refuting Appendix Step III line 807 of
`arXiv:2605.29845`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `joint_nonvacuity_witness`: non-vacuity of all joint hypotheses and conclusions of Theorem 1,
  Remarks 1–4, and Theorem 2(1)–(2) on a genuine stochastic model.
- `erratum3_step3_cond_variance_counterexample`: refutation of the Appendix Step III (line 807)
  conditional empirical-gradient variance bound `≤ κ^2 / (t + 1)` on an event of measure `1 / 4`.
-/

public section

namespace Papers.arxiv_2605_29845

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped InnerProductSpace RealInnerProductSpace Topology ENNReal NNReal

noncomputable section

section JointWitnessConstruction

private def jwR : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (-1 / 2 : ℝ) else 1 / 2

private lemma jw_hR_sc : IsStronglyConnectedWeights jwR := by
  rw [isStronglyConnectedWeights_iff]
  intro r i
  fin_cases r <;> fin_cases i
  · exact ⟨0, fun _ ↦ 0, rfl, rfl, fun s ↦ Fin.elim0 s⟩
  · exact ⟨1, ![0, 1], rfl, rfl, fun s ↦ by fin_cases s; norm_num [jwR]⟩
  · exact ⟨1, ![1, 0], rfl, rfl, fun s ↦ by fin_cases s; norm_num [jwR]⟩
  · exact ⟨0, fun _ ↦ 1, rfl, rfl, fun s ↦ Fin.elim0 s⟩

private lemma jw_hRC_Pos :
    HasSpanningTreeWeights jwR jwR ∧ HasPositiveLeftEigenvector jwR :=
  remark1_stronglyConnected_implies_assumption4_and_posEigenvector two_pos
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [jwR])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [jwR])
    (fun i ↦ by fin_cases i <;> simp [jwR] <;> norm_num)
    (fun i ↦ by fin_cases i <;> simp [jwR] <;> norm_num)
    (fun i ↦ by fin_cases i <;> simp [jwR, Fin.sum_univ_two] <;> norm_num)
    (fun i ↦ by fin_cases i <;> simp [jwR, Fin.sum_univ_two] <;> norm_num)
    jw_hR_sc jw_hR_sc

private lemma jw_hRC : HasSpanningTreeWeights jwR jwR := jw_hRC_Pos.1

private lemma jw_hPos : HasPositiveLeftEigenvector jwR := jw_hRC_Pos.2

private def jwSFin (i : Fin 2) : ℝ :=
  ∑ t ∈ Finset.range 2,
    (varrhoPsi jwR 4 (1 / 2) (3 / 4) i t +
      varrhoTheta jwR jwR 4 (1 / 2) (3 / 4)
        (trackerBoundConst jwR jwR jw_hRC jw_hPos)
        (trackerDecayRate jwR jwR jw_hRC jw_hPos)
        (leftPerronVec jwR jwR jw_hRC i) i t) *
      ((t : ℝ) + 1) ^ (3 / 5 : ℝ)

private def jwSInf (i : Fin 2) : ℝ :=
  ∑' t : ℕ,
    theorem2SensConst jwR jwR jw_hRC jw_hPos 1 4 1 (1 / 2) (3 / 4) i /
      ((t : ℝ) + 1) ^ (1 + (3 / 4 : ℝ) - (3 / 5 : ℝ))

private def jwD0Unif : ℝ :=
  1 + max (max (jwSFin 0) (jwSFin 1)) (max (jwSInf 0) (jwSInf 1))

private def jwD0 : Fin 2 → ℝ := fun _ ↦ jwD0Unif

private def jwSigma : Fin 2 → ℝ := fun _ ↦ 3 / 5

private lemma jwSFin_nonneg (i : Fin 2) : 0 ≤ jwSFin i := by
  refine Finset.sum_nonneg fun t _ ↦ mul_nonneg (add_nonneg ?_ ?_) (by positivity)
  · exact varrhoPsi_nonneg jw_hRC (by norm_num) (by norm_num) i t
  · exact varrhoTheta_nonneg jw_hRC (by norm_num) (by norm_num)
      (trackerBoundConst_pos jw_hRC jw_hPos).le
      (trackerDecayRate_mem_Ioo jw_hRC jw_hPos).1.le i t

private lemma jwD0Unif_pos : 0 < jwD0Unif := by
  have h0 : 0 ≤ jwSFin 0 := jwSFin_nonneg 0
  have hmax : 0 ≤ max (max (jwSFin 0) (jwSFin 1)) (max (jwSInf 0) (jwSInf 1)) :=
    h0.trans ((le_max_left _ _).trans (le_max_left _ _))
  dsimp [jwD0Unif]; linarith

private lemma jw_hParams : IsValidAlgoParams (1 / 2) (3 / 4) jwD0 jwSigma := by
  rw [isValidAlgoParams_iff]
  exact ⟨by norm_num, by norm_num, by norm_num, fun _ ↦ jwD0Unif_pos,
    fun _ ↦ by norm_num [jwSigma], fun _ ↦ by norm_num [jwSigma],
    fun _ ↦ by norm_num [jwSigma]⟩

private lemma jwSFin_le_d0Unif (i : Fin 2) : jwSFin i ≤ jwD0Unif := by
  have hi : jwSFin i ≤ max (jwSFin 0) (jwSFin 1) := by
    fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hm := hi.trans (le_max_left _ (max (jwSInf 0) (jwSInf 1)))
  dsimp [jwD0Unif]; linarith

private lemma jwSInf_le_d0Unif (i : Fin 2) : jwSInf i ≤ jwD0Unif := by
  have hi : jwSInf i ≤ max (jwSInf 0) (jwSInf 1) := by
    fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hm := hi.trans (le_max_right (max (jwSFin 0) (jwSFin 1)) _)
  dsimp [jwD0Unif]; linarith

private def jwF1 (x : ℝ) : ℝ := Real.sqrt (1 + x ^ 2) - 1

private def jwPhi (x : ℝ) : ℝ := x / Real.sqrt (1 + x ^ 2)

private def jwF (θ : EuclideanSpace ℝ (Fin 1)) : ℝ := jwF1 (θ.ofLp 0)

private def jwGradF (θ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ jwPhi (θ.ofLp 0)

private def jwNoise (b : Bool) : ℝ := if b then 3 else -1

private def jwGradL (_i : Fin 2) (θ : EuclideanSpace ℝ (Fin 1)) (b : Bool) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ jwPhi (θ.ofLp 0) + jwNoise b

private lemma jwF1_hasDerivAt (x : ℝ) : HasDerivAt jwF1 (jwPhi x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_add 1
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2))
      (2 * x / (2 * Real.sqrt (1 + x ^ 2))) x := h1.sqrt (by positivity)
  have h2' : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) (jwPhi x) x := by
    have hEq : 2 * x / (2 * Real.sqrt (1 + x ^ 2)) = jwPhi x := by
      dsimp [jwPhi]; rw [mul_div_mul_left x _ two_ne_zero]
    rwa [hEq] at h2
  have h3 := h2'.sub (hasDerivAt_const x (1 : ℝ))
  have hderiv : jwPhi x - 0 = jwPhi x := sub_zero _
  exact h3.congr_deriv hderiv

private lemma jwPhi_hasDerivAt (x : ℝ) :
    HasDerivAt jwPhi (1 / (Real.sqrt (1 + x ^ 2)) ^ 3) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_add 1
  have hs : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) (jwPhi x) x := by
    have h := h1.sqrt (by positivity)
    rwa [show 2 * x / (2 * Real.sqrt (1 + x ^ 2)) = jwPhi x by
      dsimp [jwPhi]; rw [mul_div_mul_left x _ two_ne_zero]] at h
  have hs_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hdiv := (hasDerivAt_id x).div hs hs_pos.ne'
  have heq : (1 * Real.sqrt (1 + x ^ 2) - x * jwPhi x) / (Real.sqrt (1 + x ^ 2)) ^ 2 =
      1 / (Real.sqrt (1 + x ^ 2)) ^ 3 := by
    dsimp [jwPhi]
    field_simp [hs_pos.ne']
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + x ^ 2)]
  exact hdiv.congr_deriv heq

private lemma jwPhi_lipschitz : LipschitzWith 1 jwPhi := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (jwPhi_hasDerivAt x).differentiableAt) ?_
  intro x
  rw [(jwPhi_hasDerivAt x).deriv]
  have hs_ge1 : (1 : ℝ) ≤ Real.sqrt (1 + x ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith [sq_nonneg x])
  have hs3_ge1 : (1 : ℝ) ≤ (Real.sqrt (1 + x ^ 2)) ^ 3 := one_le_pow₀ hs_ge1
  have hval_nn : 0 ≤ 1 / (Real.sqrt (1 + x ^ 2)) ^ 3 := by positivity
  have hval_le1 : 1 / (Real.sqrt (1 + x ^ 2)) ^ 3 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact hs3_ge1
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg hval_nn]
  exact hval_le1

private lemma jw_hAssump1 : HasOptimalAndBoundedLevelSets jwF (0 : EuclideanSpace ℝ (Fin 1)) := by
  rw [hasOptimalAndBoundedLevelSets_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro θ _
    have h0 : jwF (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by simp [jwF, jwF1]
    have hge : 0 ≤ jwF θ := by
      dsimp [jwF, jwF1]
      linarith [Real.one_le_sqrt.mpr (by linarith [sq_nonneg (θ.ofLp 0)] : 1 ≤ 1 + (θ.ofLp 0) ^ 2)]
    exact h0.symm ▸ hge
  · have hconv1 : ConvexOn ℝ Set.univ jwF1 := by
      refine convexOn_of_hasDerivWithinAt2_nonneg (f' := jwPhi)
        (f'' := fun x ↦ 1 / (Real.sqrt (1 + x ^ 2)) ^ 3) convex_univ ?_ ?_ ?_ ?_
      · exact (continuous_iff_continuousAt.mpr
          fun x ↦ (jwF1_hasDerivAt x).continuousAt).continuousOn
      · intro x _; exact (jwF1_hasDerivAt x).hasDerivWithinAt
      · intro x _; exact (jwPhi_hasDerivAt x).hasDerivWithinAt
      · intro x _; positivity
    exact hconv1.comp_linearMap (EuclideanSpace.projₗ (𝕜 := ℝ) 0)
  · intro c
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1)))
      (r := max (c + 1) 0)).subset ?_
    intro θ hθ
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle : Real.sqrt (1 + (θ.ofLp 0) ^ 2) ≤ max (c + 1) 0 := by
      have h1 : jwF1 (θ.ofLp 0) ≤ c := hθ
      dsimp [jwF1] at h1
      exact (by linarith : Real.sqrt (1 + (θ.ofLp 0) ^ 2) ≤ c + 1).trans (le_max_left _ _)
    have hsq : (θ.ofLp 0) ^ 2 ≤ (max (c + 1) 0) ^ 2 := by
      have hs : 1 + (θ.ofLp 0) ^ 2 ≤ (max (c + 1) 0) ^ 2 := by
        calc 1 + (θ.ofLp 0) ^ 2 = (Real.sqrt (1 + (θ.ofLp 0) ^ 2)) ^ 2 :=
              (Real.sq_sqrt (by positivity)).symm
          _ ≤ (max (c + 1) 0) ^ 2 := by nlinarith [Real.sqrt_nonneg (1 + (θ.ofLp 0) ^ 2)]
      linarith
    have habs : |θ.ofLp 0| ≤ max (c + 1) 0 :=
      abs_le.mpr (abs_le_of_sq_le_sq' hsq (le_max_right _ _))
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using habs

private lemma jw_hGradF_lipschitz (θ₁ θ₂ : EuclideanSpace ℝ (Fin 1)) :
    ‖jwGradF θ₁ - jwGradF θ₂‖ ≤ 1 * ‖θ₁ - θ₂‖ := by
  have h1 := jwPhi_lipschitz.dist_le_mul (θ₁.ofLp 0) (θ₂.ofLp 0)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h1
  have hn1 : ‖jwGradF θ₁ - jwGradF θ₂‖ = |jwPhi (θ₁.ofLp 0) - jwPhi (θ₂.ofLp 0)| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [jwGradF, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hn2 : ‖θ₁ - θ₂‖ = |θ₁.ofLp 0 - θ₂.ofLp 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  rw [hn1, hn2, one_mul]; exact h1

private lemma jw_hAssump3 : HasBoundedGradL1 jwGradL 4 := by
  rw [hasBoundedGradL1_iff]
  refine ⟨by norm_num, fun _ b θ ↦ ?_⟩
  simp only [vecL1Norm_apply, Fin.sum_univ_one, jwGradL]
  have hphi_le : |jwPhi (θ.ofLp 0)| ≤ 1 := by
    dsimp [jwPhi]
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)), div_le_one
      (Real.sqrt_pos.mpr (by positivity)), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hnoise_le : |jwNoise b| ≤ 3 := by cases b <;> norm_num [jwNoise]
  exact (abs_add_le _ _).trans (by linarith)

private lemma jwF_hasGradientAt (θ : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt jwF (jwGradF θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp : HasFDerivAt
      (jwF1 ∘ EuclideanSpace.proj (𝕜 := ℝ) 0)
      ((jwPhi (θ.ofLp 0)) • (EuclideanSpace.proj (𝕜 := ℝ) 0)) θ :=
    (jwF1_hasDerivAt (θ.ofLp 0)).comp_hasFDerivAt θ (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  have hclm : ((jwPhi (θ.ofLp 0)) • (EuclideanSpace.proj (𝕜 := ℝ) 0)) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))) (jwGradF θ) := by
    ext v
    simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_one, jwGradF,
      RCLike.inner_apply, conj_trivial]
    ring
  rw [hclm] at hcomp
  exact hcomp

private def μData : Measure Bool :=
  (3 / 4 : ℝ≥0∞) • Measure.dirac false + (1 / 4 : ℝ≥0∞) • Measure.dirac true

private instance : IsProbabilityMeasure μData :=
  ⟨by
    rw [μData, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.add_div,
      show (3 + 1 : ℝ≥0∞) = 4 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]⟩

private def μUnit : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)

private instance : IsProbabilityMeasure μUnit :=
  ⟨by
    rw [μUnit, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico]
    norm_num⟩

private abbrev StepSample := (Fin 2 → Bool) × (Fin 2 → ℝ) × (Fin 2 → ℝ)

private def μStep : Measure StepSample :=
  (Measure.pi fun _ : Fin 2 ↦ μData).prod
    ((Measure.pi fun _ : Fin 2 ↦ μUnit).prod (Measure.pi fun _ : Fin 2 ↦ μUnit))

private instance : IsProbabilityMeasure μStep := by dsimp [μStep]; infer_instance

private abbrev JwΩ := ℕ → StepSample

private def jwμ : Measure JwΩ := Measure.infinitePi fun _ ↦ μStep

private instance : IsProbabilityMeasure jwμ := by dsimp [jwμ]; infer_instance

private def jwProj (t : ℕ) (ω : JwΩ) : Fin t → StepSample := fun s ↦ ω s.1

private lemma measurable_jwProj (t : ℕ) : Measurable (jwProj t) :=
  Measurable.of_eval fun (s : Fin t) ↦ measurable_pi_apply s.1

private def jwFiltration : Filtration ℕ (inferInstance : MeasurableSpace JwΩ) where
  seq t := MeasurableSpace.comap (jwProj t) inferInstance
  mono' t u hst := by
    let r : (Fin u → StepSample) → (Fin t → StepSample) :=
      fun p s ↦ p ⟨s.1, Nat.lt_of_lt_of_le s.2 hst⟩
    have hr : Measurable r :=
      Measurable.of_eval fun (s : Fin t) ↦
        measurable_pi_apply (⟨s.1, Nat.lt_of_lt_of_le s.2 hst⟩ : Fin u)
    have hcomp : jwProj t = r ∘ jwProj u := rfl
    change MeasurableSpace.comap (jwProj t) inferInstance ≤
      MeasurableSpace.comap (jwProj u) inferInstance
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hr.comap_le
  le' t := (measurable_jwProj t).comap_le

private def jwX (i : Fin 2) (k : ℕ) (ω : JwΩ) : Bool := (ω k).1 i

private lemma jwX_measurable (i : Fin 2) (k : ℕ) : Measurable (jwX i k) :=
  (measurable_pi_apply i).comp (measurable_fst.comp (measurable_pi_apply k))

private lemma jwμ_map_jwX (i : Fin 2) (k : ℕ) :
    jwμ.map (jwX i k) = μData := by
  have hk : jwμ.map (fun ω : JwΩ ↦ ω k) = μStep := by
    rw [jwμ]; exact Measure.infinitePi_map_eval _ k
  have h1 : μStep.map Prod.fst = Measure.pi fun _ : Fin 2 ↦ μData := by
    change μStep.fst = _; rw [μStep, Measure.fst_prod]
  have h2 : (Measure.pi fun _ : Fin 2 ↦ μData).map (Function.eval i) = μData := by
    rw [Measure.pi_map_eval]; simp only [measure_univ, Finset.prod_const_one, one_smul]
  have hcomp : jwX i k = Function.eval i ∘ (Prod.fst ∘ fun ω : JwΩ ↦ ω k) := rfl
  rw [hcomp,
    ← Measure.map_map (measurable_pi_apply i) (measurable_fst.comp (measurable_pi_apply k)),
    ← Measure.map_map measurable_fst (measurable_pi_apply k), hk, h1, h2]

private lemma integral_μData {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Bool → E) :
    ∫ b : Bool, f b ∂μData = (3 / 4 : ℝ) • f false + (1 / 4 : ℝ) • f true := by
  have hne1 : (3 / 4 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hne2 : (1 / 4 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have h1 : Integrable f ((3 / 4 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure hne1
  have h2 : Integrable f ((1 / 4 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure hne2
  rw [μData, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [ENNReal.toReal_div]

private lemma jw_hAssump2 :
    HasBoundedVarianceLipschitzGrad jwμ jwF jwGradF (fun _ ↦ jwGradF) jwGradL jwX
      (Real.sqrt 3) 1 := by
  rw [hasBoundedVarianceLipschitzGrad_iff]
  refine ⟨Real.sqrt_nonneg 3, one_pos, jwF_hasGradientAt, ?_, ?_, ?_,
    jwX_measurable, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ
    simp only [Fin.sum_univ_two]
    rw [← two_smul ℝ (jwGradF θ), smul_smul]; norm_num
  · intro _ θ₁ θ₂; exact jw_hGradF_lipschitz θ₁ θ₂
  · intro i b θ₁ θ₂
    have heq : jwGradL i θ₁ b - jwGradL i θ₂ b = jwGradF θ₁ - jwGradF θ₂ := by
      ext ℓ; simp [jwGradL, jwGradF]
    rw [heq]; exact jw_hGradF_lipschitz θ₁ θ₂
  · intro i
    have hind : iIndepFun (fun (k : ℕ) (ω : JwΩ) ↦ ω k) jwμ :=
      iIndepFun_infinitePi (X := fun _ (s : StepSample) ↦ s) fun _ ↦ measurable_id
    exact hind.comp (fun _ s ↦ s.1 i)
      (fun _ ↦ (measurable_pi_apply i).comp measurable_fst)
  · intro i k
    refine ⟨(jwX_measurable i k).aemeasurable, (jwX_measurable i 0).aemeasurable, ?_⟩
    rw [jwμ_map_jwX i k, jwμ_map_jwX i 0]
  · intro i
    have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × Bool ↦ jwGradL i p.1 p.2) := by
      have hphi_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) × Bool ↦
          jwPhi (x.1.ofLp 0)) :=
        jwPhi_lipschitz.continuous.comp
          ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
            continuous_fst))
      have hnoise_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) × Bool ↦ jwNoise x.2) :=
        (continuous_of_discreteTopology : Continuous jwNoise).comp (continuous_snd : Continuous
          (Prod.snd : EuclideanSpace ℝ (Fin 1) × Bool → Bool))
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
        (continuous_pi fun _ ↦ hphi_cont.add hnoise_cont)
    exact h1.measurable
  · intro i k θ
    have hm : Measurable (fun b : Bool ↦ jwGradL i θ b) := continuous_of_discreteTopology.measurable
    refine Integrable.of_bound (hm.comp (jwX_measurable i k)).aestronglyMeasurable 4
      (ae_of_all _ fun ω ↦
        (norm_le_vecL1Norm _).trans ((hasBoundedGradL1_iff.mp jw_hAssump3).2 i _ θ))
  · intro i k θ
    have hm : Measurable (fun b : Bool ↦ ‖jwGradL i θ b - jwGradF θ‖ ^ 2) :=
      continuous_of_discreteTopology.measurable
    refine Integrable.of_bound (hm.comp (jwX_measurable i k)).aestronglyMeasurable 16
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsub : jwGradL i θ (jwX i k ω) - jwGradF θ =
        WithLp.toLp 2 fun _ ↦ jwNoise (jwX i k ω) := by
      ext ℓ; simp [jwGradL, jwGradF]
    rw [hsub, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, Real.sq_sqrt (sq_nonneg _)]
    cases jwX i k ω <;> norm_num [jwNoise]
  · intro i k θ
    have hm : Measurable (fun b : Bool ↦ jwGradL i θ b) := continuous_of_discreteTopology.measurable
    rw [← integral_map (jwX_measurable i k).aemeasurable hm.aestronglyMeasurable, jwμ_map_jwX i k,
      integral_μData]
    ext ℓ
    fin_cases ℓ
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, jwGradL, jwGradF, jwNoise,
      Bool.false_eq_true, ↓reduceIte]
    ring
  · intro i k θ
    have hm : Measurable (fun b : Bool ↦ ‖jwGradL i θ b - jwGradF θ‖ ^ 2) :=
      continuous_of_discreteTopology.measurable
    rw [← integral_map (jwX_measurable i k).aemeasurable hm.aestronglyMeasurable, jwμ_map_jwX i k,
      integral_μData, Real.sq_sqrt (by norm_num)]
    have hval (b : Bool) : ‖jwGradL i θ b - jwGradF θ‖ ^ 2 = (jwNoise b) ^ 2 := by
      have hsub : jwGradL i θ b - jwGradF θ = WithLp.toLp 2 fun _ ↦ jwNoise b := by
        ext ℓ; simp [jwGradL, jwGradF]
      rw [hsub, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, Real.sq_sqrt (sq_nonneg _)]
    simp only [hval, smul_eq_mul, jwNoise, Bool.false_eq_true, ↓reduceIte]
    norm_num

private def uEff (u : ℝ) : ℝ := if 0 ≤ u ∧ u < 1 then u else 0

private lemma measurable_uEff : Measurable uEff :=
  Measurable.ite measurableSet_Ico measurable_id measurable_const

private def quantizeScalar (d_t r u : ℝ) : ℝ :=
  if uEff u < quantizerLowerProb d_t r then (quantizerFloorIdx d_t r : ℝ) * d_t
  else ((quantizerFloorIdx d_t r + 1 : ℤ) : ℝ) * d_t

private def quantizeVec1 (d_t : ℝ) (y : EuclideanSpace ℝ (Fin 1)) (u : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ quantizeScalar d_t (y.ofLp 0) u

private lemma measurable_quantizerFloorIdx {d_t : ℝ} (hd : 0 < d_t) :
    Measurable (quantizerFloorIdx d_t) := by
  refine Monotone.measurable fun y₁ y₂ hy ↦ ?_
  simp only [quantizerFloorIdx_apply]
  exact Int.sub_le_sub_right (Int.ceil_mono (div_le_div_of_nonneg_right hy hd.le)) 1

private lemma measurable_quantizeScalar {d_t : ℝ} (hd : 0 < d_t) :
    Measurable (fun p : ℝ × ℝ ↦ quantizeScalar d_t p.1 p.2) := by
  have hfl : Measurable (fun r : ℝ ↦ (quantizerFloorIdx d_t r : ℝ)) :=
    measurable_from_top.comp (measurable_quantizerFloorIdx hd)
  have hp0 : Measurable (fun r : ℝ ↦ quantizerLowerProb d_t r) := by
    simp only [quantizerLowerProb_apply, quantizerUpperProb_apply, quantizerResidual_apply]
    exact measurable_const.sub ((measurable_id.sub (hfl.mul measurable_const)).div measurable_const)
  have hlo : Measurable (fun r : ℝ ↦ (quantizerFloorIdx d_t r : ℝ) * d_t) :=
    hfl.mul measurable_const
  have hhi : Measurable (fun r : ℝ ↦ ((quantizerFloorIdx d_t r + 1 : ℤ) : ℝ) * d_t) :=
    (measurable_from_top.comp ((measurable_quantizerFloorIdx hd).add measurable_const)).mul
      measurable_const
  exact Measurable.ite
    (measurableSet_lt (measurable_uEff.comp measurable_snd) (hp0.comp measurable_fst))
    (hlo.comp measurable_fst) (hhi.comp measurable_fst)

private lemma measurable_quantizeVec1 {d_t : ℝ} (hd : 0 < d_t) :
    Measurable (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ quantizeVec1 d_t p.1 p.2) :=
  (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).comp (Measurable.of_eval fun (_ : Fin 1) ↦
    (measurable_quantizeScalar hd).comp
      ((((measurable_pi_apply 0).comp (WithLp.measurable_ofLp 2 (Fin 1 → ℝ))).comp
        measurable_fst).prodMk measurable_snd))

private lemma quantizeScalar_zero {d_t : ℝ} (hd : 0 < d_t) (u : ℝ) :
    quantizeScalar d_t 0 u = 0 := by
  have hp0 : quantizerLowerProb d_t 0 = 0 := by
    rw [quantizerLowerProb_apply, quantizerUpperProb_apply, quantizerResidual_apply,
      quantizerFloorIdx_apply]
    norm_num
    rw [div_self hd.ne', sub_self]
  have hu : 0 ≤ uEff u := by
    dsimp [uEff]; split_ifs with h
    · exact h.1
    · exact le_rfl
  have hnot : ¬ uEff u < quantizerLowerProb d_t 0 := by linarith
  rw [quantizeScalar, ite_eq_right hnot]
  simp [quantizerFloorIdx_apply]

private lemma quantizeVec1_zero {d_t : ℝ} (hd : 0 < d_t) (u : ℝ) :
    quantizeVec1 d_t 0 u = 0 := by
  ext ℓ; simp [quantizeVec1, quantizeScalar_zero hd u]

private lemma map_quantizeScalar {d_t : ℝ} (hd : 0 < d_t) (r : ℝ) :
    μUnit.map (quantizeScalar d_t r) = quantizerMeasure d_t r := by
  classical
  ext S hS
  have hmeas_q : Measurable (quantizeScalar d_t r) :=
    (measurable_quantizeScalar hd).comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hmeas_q hS, μUnit, Measure.restrict_apply (hmeas_q hS)]
  set n : ℤ := quantizerFloorIdx d_t r
  set p0 : ℝ := quantizerLowerProb d_t r
  set p1 : ℝ := quantizerUpperProb d_t r
  set x0 : ℝ := (n : ℝ) * d_t
  set x1 : ℝ := ((n + 1 : ℤ) : ℝ) * d_t
  have hp0_nn : 0 ≤ p0 := quantizerLowerProb_nonneg hd r
  have hp0_lt1 : p0 < 1 := quantizerLowerProb_lt_one hd r
  have hp1_pos : 0 < p1 := quantizerUpperProb_pos hd r
  have hp_sum : p0 + p1 = 1 := by simp [p0, p1, quantizerLowerProb_apply]
  have hset : quantizeScalar d_t r ⁻¹' S ∩ Set.Ico 0 1 =
      (if x0 ∈ S then Set.Ico 0 p0 else ∅) ∪ (if x1 ∈ S then Set.Ico p0 1 else ∅) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, Set.mem_union]
    by_cases hIco : 0 ≤ u ∧ u < 1
    · have hue : uEff u = u := ite_eq_left hIco
      have hq : quantizeScalar d_t r u = if u < p0 then x0 else x1 := by
        simp only [quantizeScalar, hue, p0, n, x0, x1]
      rw [hq]
      by_cases hlt : u < p0
      · have hnot0 : ¬ p0 ≤ u := not_le.mpr hlt
        by_cases h0 : x0 ∈ S <;> by_cases h1 : x1 ∈ S <;>
          simp [hIco, hlt, h0, h1, hnot0]
      · have hle0 : p0 ≤ u := le_of_not_gt hlt
        by_cases h0 : x0 ∈ S <;> by_cases h1 : x1 ∈ S <;>
          simp [hIco, hlt, h0, h1, hle0]
    · constructor
      · rintro ⟨_, hu⟩; exact absurd hu hIco
      · rintro (hu | hu)
        · exfalso; split_ifs at hu
          · exact hIco ⟨hu.1, hu.2.trans hp0_lt1⟩
          · exact Set.notMem_empty u hu
        · exfalso; split_ifs at hu
          · exact hIco ⟨hp0_nn.trans hu.1, hu.2⟩
          · exact Set.notMem_empty u hu
  have hdisj : Disjoint (if x0 ∈ S then Set.Ico (0 : ℝ) p0 else ∅)
      (if x1 ∈ S then Set.Ico p0 1 else ∅) := by
    by_cases h0 : x0 ∈ S <;> by_cases h1 : x1 ∈ S
    · simp only [h0, h1, ↓reduceIte, Set.disjoint_iff]
      rintro u ⟨⟨_, hu1⟩, ⟨hu2, _⟩⟩; linarith
    · simp [h0, h1]
    · simp [h0, h1]
    · simp [h0, h1]
  rw [hset, measure_union hdisj
      (by split_ifs <;> first | exact measurableSet_Ico | exact MeasurableSet.empty),
    quantizerMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hS, Measure.dirac_apply' _ hS, smul_eq_mul, smul_eq_mul]
  change (volume (if x0 ∈ S then Set.Ico 0 p0 else ∅) +
      volume (if x1 ∈ S then Set.Ico p0 1 else ∅)) =
    ENNReal.ofReal p0 * S.indicator 1 x0 + ENNReal.ofReal p1 * S.indicator 1 x1
  by_cases h0 : x0 ∈ S <;> by_cases h1 : x1 ∈ S <;>
    simp only [h0, h1, ↓reduceIte, measure_empty, Real.volume_Ico, sub_zero,
      Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true, Pi.one_apply,
      mul_one, mul_zero, add_zero, zero_add]
  · rw [show (1 : ℝ) - p0 = p1 by linarith]
  · rw [show (1 : ℝ) - p0 = p1 by linarith]

private lemma map_quantizeVec1 {d_t : ℝ} (hd : 0 < d_t) (y : EuclideanSpace ℝ (Fin 1)) :
    μUnit.map (quantizeVec1 d_t y) = quantizerVecMeasure d_t y := by
  have hmeas_const : Measurable (fun (z : ℝ) (_ : Fin 1) ↦ z) :=
    Measurable.of_eval fun (_ : Fin 1) ↦ measurable_id
  have hpi : (μUnit.map (quantizeScalar d_t (y.ofLp 0))).map (fun z (_ : Fin 1) ↦ z) =
      Measure.pi fun ℓ : Fin 1 ↦ quantizerMeasure d_t (y.ofLp ℓ) := by
    rw [map_quantizeScalar hd (y.ofLp 0)]
    have : ∀ ℓ : Fin 1, IsProbabilityMeasure (quantizerMeasure d_t (y.ofLp ℓ)) :=
      fun ℓ ↦ isProbabilityMeasure_quantizerMeasure hd (y.ofLp ℓ)
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Fin.prod_univ_one, Measure.map_apply hmeas_const (MeasurableSet.univ_pi hs)]
    have hpre : ((fun (z : ℝ) (_ : Fin 1) ↦ z) ⁻¹' Set.univ.pi s) = s 0 := by
      ext z; simp [Fin.forall_fin_one]
    rw [hpre]
  have hmeas_q : Measurable (quantizeScalar d_t (y.ofLp 0)) :=
    (measurable_quantizeScalar hd).comp (measurable_const.prodMk measurable_id)
  rw [quantizerVecMeasure_def, show (⇑(WithLp.equiv 2 (Fin 1 → ℝ)).symm) = WithLp.toLp 2 from rfl,
    ← hpi, Measure.map_map hmeas_const hmeas_q,
    Measure.map_map (WithLp.measurable_toLp 2 (Fin 1 → ℝ)) (hmeas_const.comp hmeas_q)]
  rfl

private def quantizeLayer1 {d_t : Fin 2 → ℝ} (y : Fin 2 → EuclideanSpace ℝ (Fin 1))
    (u : Fin 2 → ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  fun i ↦ quantizeVec1 (d_t i) (y i) (u i)

private lemma map_quantizeLayer1 {d_t : Fin 2 → ℝ} (hd : ∀ i, 0 < d_t i)
    (y : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
    (Measure.pi fun _ : Fin 2 ↦ μUnit).map (quantizeLayer1 y (d_t := d_t)) =
      quantizerLayerMeasure d_t y := by
  have hm : ∀ i : Fin 2, Measurable (quantizeVec1 (d_t i) (y i)) := fun i ↦
    (measurable_quantizeVec1 (hd i)).comp (measurable_const.prodMk measurable_id)
  have hprob : ∀ i : Fin 2,
      IsProbabilityMeasure (μUnit.map (quantizeVec1 (d_t i) (y i))) := fun i ↦ by
    rw [map_quantizeVec1 (hd i) (y i)]
    exact isProbabilityMeasure_quantizerVecMeasure (hd i) (y i)
  have hql : quantizeLayer1 y (d_t := d_t) = fun u i ↦ quantizeVec1 (d_t i) (y i) (u i) := rfl
  rw [quantizerLayerMeasure_def, hql]
  have hpm := Measure.pi_map_pi (μ := fun _ : Fin 2 ↦ μUnit)
    (f := fun i u ↦ quantizeVec1 (d_t i) (y i) u) (fun i ↦ (hm i).aemeasurable)
  rw [hpm]
  congr 1; funext i; exact map_quantizeVec1 (hd i) (y i)

private def jwStepPsi (t : ℕ)
    (prev : (Fin 2 → EuclideanSpace ℝ (Fin 1)) × (Fin 2 → EuclideanSpace ℝ (Fin 1)))
    (p : Fin (t + 1) → StepSample) : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  fun i ↦ (1 + jwR i i) • prev.2 i +
    ∑ j ∈ Finset.univ.erase i,
      jwR i j • quantizeVec1 (quantStepsize (jwD0 j) (jwSigma j) t) (prev.2 j)
        ((p ⟨t, Nat.lt_succ_self t⟩).2.2 j) +
    algoStepSize (1 / 2) (3 / 4) t •
      onlineLocalGrad jwGradL
        (fun j k ↦ if hk : k ≤ t then (p ⟨k, Nat.lt_succ_iff.mpr hk⟩).1 j else false)
        i t (prev.1 i)

private def jwStepTheta (t : ℕ)
    (prev : (Fin 2 → EuclideanSpace ℝ (Fin 1)) × (Fin 2 → EuclideanSpace ℝ (Fin 1)))
    (p : Fin (t + 1) → StepSample) : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  let ψnext := jwStepPsi t prev p
  fun i ↦ (1 + jwR i i) • prev.1 i +
    ∑ j ∈ Finset.univ.erase i,
      jwR i j • quantizeVec1 (quantStepsize (jwD0 j) (jwSigma j) t) (prev.1 j)
        ((p ⟨t, Nat.lt_succ_self t⟩).2.1 j) -
    ((1 / ((2 : ℝ) * eigenvectorTracker jwR t i i)) : ℝ) • (ψnext i - prev.2 i)

private def jwPrefixStates :
    ∀ t : ℕ, (Fin t → StepSample) →
      (Fin 2 → EuclideanSpace ℝ (Fin 1)) × (Fin 2 → EuclideanSpace ℝ (Fin 1))
  | 0, _ => (fun _ ↦ 0, fun _ ↦ 0)
  | t + 1, p =>
      let prev := jwPrefixStates t (fun s ↦ p ⟨s.1, Nat.lt_succ_of_lt s.2⟩)
      (jwStepTheta t prev p, jwStepPsi t prev p)

private lemma measurable_jwPrefixStates (t : ℕ) : Measurable (jwPrefixStates t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hprevPref : Measurable (fun p : Fin (t + 1) → StepSample ↦
        (fun s : Fin t ↦ p ⟨s.1, Nat.lt_succ_of_lt s.2⟩)) :=
      Measurable.of_eval fun (s : Fin t) ↦
        measurable_pi_apply (⟨s.1, Nat.lt_succ_of_lt s.2⟩ : Fin (t + 1))
    let prev : (Fin (t + 1) → StepSample) →
        (Fin 2 → EuclideanSpace ℝ (Fin 1)) × (Fin 2 → EuclideanSpace ℝ (Fin 1)) :=
      fun p ↦ jwPrefixStates t (fun s ↦ p ⟨s.1, Nat.lt_succ_of_lt s.2⟩)
    have hprev : Measurable prev := ih.comp hprevPref
    have hθprev : ∀ j : Fin 2, Measurable (fun p ↦ (prev p).1 j) :=
      fun j ↦ (measurable_pi_apply j).comp (measurable_fst.comp hprev)
    have hψprev : ∀ j : Fin 2, Measurable (fun p ↦ (prev p).2 j) :=
      fun j ↦ (measurable_pi_apply j).comp (measurable_snd.comp hprev)
    have hstep : Measurable (fun p : Fin (t + 1) → StepSample ↦ p ⟨t, Nat.lt_succ_self t⟩) :=
      measurable_pi_apply (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1))
    have hd_pos : ∀ j : Fin 2, 0 < quantStepsize (jwD0 j) (jwSigma j) t := fun j ↦ by
      rw [quantStepsize_apply]; exact div_pos jwD0Unif_pos (by positivity)
    have hqθ : ∀ j : Fin 2, Measurable (fun p : Fin (t + 1) → StepSample ↦
        quantizeVec1 (quantStepsize (jwD0 j) (jwSigma j) t) ((prev p).1 j)
          ((p ⟨t, Nat.lt_succ_self t⟩).2.1 j)) := fun j ↦
      (measurable_quantizeVec1 (hd_pos j)).comp
        ((hθprev j).prodMk ((measurable_pi_apply j).comp (measurable_fst.comp
          (measurable_snd.comp hstep))))
    have hqψ : ∀ j : Fin 2, Measurable (fun p : Fin (t + 1) → StepSample ↦
        quantizeVec1 (quantStepsize (jwD0 j) (jwSigma j) t) ((prev p).2 j)
          ((p ⟨t, Nat.lt_succ_self t⟩).2.2 j)) := fun j ↦
      (measurable_quantizeVec1 (hd_pos j)).comp
        ((hψprev j).prodMk ((measurable_pi_apply j).comp (measurable_snd.comp
          (measurable_snd.comp hstep))))
    have hgrad_k : ∀ (i : Fin 2) (k : ℕ), Measurable (fun p : Fin (t + 1) → StepSample ↦
        jwGradL i ((prev p).1 i)
          (if hk : k ≤ t then (p ⟨k, Nat.lt_succ_iff.mpr hk⟩).1 i else false)) := by
      intro i k
      have hgrad_cont := (hasBoundedVarianceLipschitzGrad_iff.mp jw_hAssump2).2.2.2.2.2.2.2.2.2.1 i
      have hdata : Measurable (fun p : Fin (t + 1) → StepSample ↦
          if hk : k ≤ t then (p ⟨k, Nat.lt_succ_iff.mpr hk⟩).1 i else false) := by
        by_cases hk : k ≤ t
        · simp only [hk, ↓reduceDIte]
          exact (measurable_pi_apply i).comp (measurable_fst.comp (measurable_pi_apply _))
        · simp only [hk, ↓reduceDIte]; exact measurable_const
      exact hgrad_cont.comp ((hθprev i).prodMk hdata)
    have hgrad_sum : ∀ i : Fin 2, Measurable (fun p : Fin (t + 1) → StepSample ↦
        algoStepSize (1 / 2) (3 / 4) t • onlineLocalGrad jwGradL
          (fun j k ↦ if hk : k ≤ t then (p ⟨k, Nat.lt_succ_iff.mpr hk⟩).1 j else false)
          i t ((prev p).1 i)) := by
      intro i
      have hgLoc : Measurable (fun p : Fin (t + 1) → StepSample ↦
          algoStepSize (1 / 2) (3 / 4) t • (((1 : ℝ) / ((t : ℝ) + 1)) •
            ∑ k ∈ Finset.range (t + 1), jwGradL i ((prev p).1 i)
              (if hk : k ≤ t then (p ⟨k, Nat.lt_succ_iff.mpr hk⟩).1 i else false))) :=
        ((Finset.measurable_sum (Finset.range (t + 1)) fun k _ ↦ hgrad_k i k).const_smul
          ((1 : ℝ) / ((t : ℝ) + 1))).const_smul (algoStepSize (1 / 2) (3 / 4) t)
      have heq : (fun p : Fin (t + 1) → StepSample ↦ algoStepSize (1 / 2) (3 / 4) t •
          onlineLocalGrad jwGradL
            (fun j k ↦ if hk : k ≤ t then (p ⟨k, Nat.lt_succ_iff.mpr hk⟩).1 j else false)
            i t ((prev p).1 i)) =
          fun p : Fin (t + 1) → StepSample ↦
            algoStepSize (1 / 2) (3 / 4) t • (((1 : ℝ) / ((t : ℝ) + 1)) •
              ∑ k ∈ Finset.range (t + 1), jwGradL i ((prev p).1 i)
                (if hk : k ≤ t then (p ⟨k, Nat.lt_succ_iff.mpr hk⟩).1 i else false)) := by
        funext p; simp only [onlineLocalGrad_apply]
      rw [heq]; exact hgLoc
    have hψnext : ∀ i : Fin 2, Measurable (fun p : Fin (t + 1) → StepSample ↦
        jwStepPsi t (prev p) p i) := fun i ↦ by
      dsimp only [jwStepPsi]
      exact (((hψprev i).const_smul (1 + jwR i i)).add
        (Finset.measurable_sum (Finset.univ.erase i) fun j _ ↦
          (hqψ j).const_smul (jwR i j))).add (hgrad_sum i)
    have hθnext : ∀ i : Fin 2, Measurable (fun p : Fin (t + 1) → StepSample ↦
        jwStepTheta t (prev p) p i) := fun i ↦ by
      dsimp only [jwStepTheta]
      exact (((hθprev i).const_smul (1 + jwR i i)).add
        (Finset.measurable_sum (Finset.univ.erase i) fun j _ ↦
          (hqθ j).const_smul (jwR i j))).sub
        (((hψnext i).sub (hψprev i)).const_smul
          ((1 / ((2 : ℝ) * eigenvectorTracker jwR t i i)) : ℝ))
    have hnext_eq : jwPrefixStates (t + 1) =
        fun p ↦ (jwStepTheta t (prev p) p, jwStepPsi t (prev p) p) := rfl
    rw [hnext_eq]
    exact (Measurable.of_eval hθnext).prodMk (Measurable.of_eval hψnext)

private def jwTheta (t : ℕ) (i : Fin 2) (ω : JwΩ) : EuclideanSpace ℝ (Fin 1) :=
  (jwPrefixStates t (jwProj t ω)).1 i

private def jwPsi (t : ℕ) (i : Fin 2) (ω : JwΩ) : EuclideanSpace ℝ (Fin 1) :=
  (jwPrefixStates t (jwProj t ω)).2 i

private def jwQTheta (t : ℕ) (i : Fin 2) (ω : JwΩ) : EuclideanSpace ℝ (Fin 1) :=
  quantizeVec1 (quantStepsize (jwD0 i) (jwSigma i) t) (jwTheta t i ω) ((ω t).2.1 i)

private def jwQPsi (t : ℕ) (i : Fin 2) (ω : JwΩ) : EuclideanSpace ℝ (Fin 1) :=
  quantizeVec1 (quantStepsize (jwD0 i) (jwSigma i) t) (jwPsi t i ω) ((ω t).2.2 i)

private lemma condExp_indep_pref_eval {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {A : JwΩ → α} {B : JwΩ → β} (hA : Measurable A) (hB : Measurable B)
    (hIndep : IndepFun A B jwμ) {H : α × β → ℝ} (hH_meas : Measurable H)
    {M : ℝ} (hH_bdd : ∀ x, |H x| ≤ M) :
    jwμ[fun ω ↦ H (A ω, B ω) | MeasurableSpace.comap A inferInstance] =ᵐ[jwμ]
      fun ω ↦ ∫ b, H (A ω, b) ∂(jwμ.map B) := by
  have hmA_le : MeasurableSpace.comap A inferInstance ≤ MeasurableSpace.pi := hA.comap_le
  have : SigmaFinite (jwμ.trim hmA_le) := inferInstance
  let ν : Measure β := jwμ.map B
  have : IsProbabilityMeasure ν :=
    ⟨by dsimp [ν]; rw [Measure.map_apply hB MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let f : JwΩ → ℝ := fun ω ↦ H (A ω, B ω)
  let g_base : α → ℝ := fun a ↦ ∫ b, H (a, b) ∂ν
  let g : JwΩ → ℝ := fun ω ↦ g_base (A ω)
  have hf_int : Integrable f jwμ :=
    Integrable.of_bound (hH_meas.comp (hA.prodMk hB)).aestronglyMeasurable M
      (ae_of_all _ fun ω ↦ hH_bdd (A ω, B ω))
  have hg_base_meas : Measurable g_base :=
    (StronglyMeasurable.integral_prod_right (f := Function.curry H)
      hH_meas.stronglyMeasurable).measurable
  have hg_meas_A : StronglyMeasurable[MeasurableSpace.comap A inferInstance] g :=
    (hg_base_meas.comp (comap_measurable A)).stronglyMeasurable
  have hg_bdd : ∀ ω, ‖g ω‖ ≤ max M 0 := fun ω ↦ by
    rw [Real.norm_eq_abs]
    have hnorm : ‖∫ b, H (A ω, b) ∂ν‖ ≤ ∫ b, ‖H (A ω, b)‖ ∂ν :=
      norm_integral_le_integral_norm _
    have hle : ∫ b, ‖H (A ω, b)‖ ∂ν ≤ ∫ _b, max M 0 ∂ν := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (integrable_const _) (ae_of_all _ fun b ↦ ?_)
      dsimp only; rw [Real.norm_eq_abs]; exact (hH_bdd _).trans (le_max_left _ _)
    rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at hle
    exact hnorm.trans hle
  have hg_int : Integrable g jwμ :=
    Integrable.of_bound (hg_meas_A.mono hmA_le).aestronglyMeasurable (max M 0)
      (ae_of_all _ hg_bdd)
  change jwμ[f | MeasurableSpace.comap A inferInstance] =ᵐ[jwμ] g
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmA_le hf_int
    (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_)
    hg_meas_A.aestronglyMeasurable).symm
  obtain ⟨s₀, hs₀, rfl⟩ := hs
  classical
  let φ_l : α × β → ℝ := fun p ↦ if p.1 ∈ s₀ then H p else 0
  have hφ_l_meas : Measurable φ_l :=
    Measurable.ite (hs₀.preimage measurable_fst) hH_meas measurable_const
  have hφ_l_int : Integrable φ_l ((jwμ.map A).prod ν) := by
    have : IsProbabilityMeasure (jwμ.map A) :=
      ⟨by rw [Measure.map_apply hA MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    refine Integrable.of_bound hφ_l_meas.aestronglyMeasurable (max M 0) (ae_of_all _ fun p ↦ ?_)
    dsimp [φ_l]; split_ifs
    · exact (hH_bdd p).trans (le_max_left _ _)
    · rw [abs_zero]; exact le_max_right _ _
  have hmap_prod := hIndep.map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable
  have hL : ∫ ω in A ⁻¹' s₀, f ω ∂jwμ = ∫ a in s₀, g_base a ∂(jwμ.map A) := by
    rw [← integral_indicator (hA hs₀)]
    have hind_eq : (fun ω ↦ (A ⁻¹' s₀).indicator f ω) = fun ω ↦ φ_l (A ω, B ω) := by
      ext ω; by_cases ha : A ω ∈ s₀ <;> simp [φ_l, f, ha]
    rw [hind_eq, ← integral_map (hA.prodMk hB).aemeasurable hφ_l_meas.aestronglyMeasurable,
      hmap_prod, integral_prod φ_l hφ_l_int]
    have hinner : (fun a ↦ ∫ b, φ_l (a, b) ∂ν) = fun a ↦ s₀.indicator g_base a := by
      ext a; dsimp [φ_l, g_base]
      by_cases ha : a ∈ s₀ <;> simp [ha]
    rw [hinner, integral_indicator hs₀]
  have hR : ∫ ω in A ⁻¹' s₀, g ω ∂jwμ = ∫ a in s₀, g_base a ∂(jwμ.map A) := by
    rw [← integral_indicator (hA hs₀)]
    have hind_eq : (fun ω ↦ (A ⁻¹' s₀).indicator g ω) = fun ω ↦ (s₀.indicator g_base) (A ω) := by
      ext ω; by_cases ha : A ω ∈ s₀ <;> simp [g, ha]
    rw [hind_eq, ← integral_map hA.aemeasurable
      (hg_base_meas.indicator hs₀).aestronglyMeasurable, integral_indicator hs₀]
  rw [hL, hR]

private lemma jw_hProc :
    IsAlgoStochasticProcess jwμ jwFiltration jwR jwR jwGradL jwX (1 / 2) (3 / 4) jwD0 jwSigma
      jwTheta jwPsi jwQTheta jwQPsi := by
  rw [isAlgoStochasticProcess_def]
  have hd_pos : ∀ t (j : Fin 2), 0 < quantStepsize (jwD0 j) (jwSigma j) t := fun t j ↦ by
    rw [quantStepsize_apply]; exact div_pos jwD0Unif_pos (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t i
    change StronglyMeasurable[MeasurableSpace.comap (jwProj t) MeasurableSpace.pi]
      (((fun f ↦ f i) ∘ Prod.fst ∘ jwPrefixStates t) ∘ jwProj t)
    exact (((measurable_pi_apply i).comp (measurable_fst.comp (measurable_jwPrefixStates t))).comp
      (comap_measurable (jwProj t))).stronglyMeasurable
  · intro t i
    change StronglyMeasurable[MeasurableSpace.comap (jwProj t) MeasurableSpace.pi]
      (((fun f ↦ f i) ∘ Prod.snd ∘ jwPrefixStates t) ∘ jwProj t)
    exact (((measurable_pi_apply i).comp (measurable_snd.comp (measurable_jwPrefixStates t))).comp
      (comap_measurable (jwProj t))).stronglyMeasurable
  · intro t i
    have hθt : Measurable (jwTheta t i) :=
      ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_jwPrefixStates t))).comp
        (measurable_jwProj t)
    exact (measurable_quantizeVec1 (hd_pos t i)).comp
      (hθt.prodMk ((measurable_pi_apply i).comp (measurable_fst.comp
        (measurable_snd.comp (measurable_pi_apply t)))))
  · intro t i
    have hψt : Measurable (jwPsi t i) :=
      ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_jwPrefixStates t))).comp
        (measurable_jwProj t)
    exact (measurable_quantizeVec1 (hd_pos t i)).comp
      (hψt.prodMk ((measurable_pi_apply i).comp (measurable_snd.comp
        (measurable_snd.comp (measurable_pi_apply t)))))
  · intro ω
    rw [isAlgoTrajectory_iff]
    intro t i
    change (jwPrefixStates (t + 1) (jwProj (t + 1) ω)).2 i = _ ∧
      (jwPrefixStates (t + 1) (jwProj (t + 1) ω)).1 i = _
    have hpref_eq : (fun s : Fin t ↦ jwProj (t + 1) ω ⟨s.1, Nat.lt_succ_of_lt s.2⟩) = jwProj t ω :=
      rfl
    have hlast : jwProj (t + 1) ω ⟨t, Nat.lt_succ_self t⟩ = ω t := rfl
    have hgrad_eq : onlineLocalGrad jwGradL
        (fun j k ↦ if hk : k ≤ t then (jwProj (t + 1) ω ⟨k, Nat.lt_succ_iff.mpr hk⟩).1 j else false)
        i t (jwTheta t i ω) =
        onlineLocalGrad jwGradL (fun j k ↦ jwX j k ω) i t (jwTheta t i ω) := by
      simp only [onlineLocalGrad_apply]; congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [hkt, ↓reduceDIte]; rfl
    dsimp only [jwPrefixStates, jwStepTheta, jwStepPsi, jwTheta, jwPsi, jwQTheta, jwQPsi]
    dsimp only [jwTheta] at hgrad_eq
    rw [hpref_eq, hlast]
    refine ⟨?_, ?_⟩
    · rw [hgrad_eq]
    · rw [hgrad_eq]; rfl
  · intro t φ hφ_meas ⟨M, hM⟩
    let B : JwΩ → (Fin 2 → ℝ) × (Fin 2 → ℝ) := fun ω ↦ (ω t).2
    have hB_meas : Measurable B := measurable_snd.comp (measurable_pi_apply t)
    have hind : IndepFun (jwProj t) B jwμ := by
      have hind_nat : iIndepFun (fun (n : ℕ) (ω : JwΩ) ↦ ω n) jwμ :=
        iIndepFun_infinitePi (X := fun _ (s : StepSample) ↦ s) fun _ ↦ measurable_id
      have hdisj : Disjoint (Finset.range t) {t} :=
        Finset.disjoint_singleton_right.mpr Finset.notMem_range_self
      have hfin := hind_nat.indepFun_finset (Finset.range t) {t} hdisj
        (fun k ↦ measurable_pi_apply k)
      let fA : (Finset.range t → StepSample) → (Fin t → StepSample) :=
        fun x s ↦ x ⟨s.1, Finset.mem_range.mpr s.2⟩
      let fB : (({t} : Finset ℕ) → StepSample) → (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
        fun x ↦ (x ⟨t, Finset.mem_singleton_self t⟩).2
      have hfA : Measurable fA := Measurable.of_eval fun (s : Fin t) ↦ measurable_pi_apply _
      have hfB : Measurable fB := measurable_snd.comp (measurable_pi_apply _)
      exact hfin.comp hfA hfB
    let d_t : Fin 2 → ℝ := fun i ↦ quantStepsize (jwD0 i) (jwSigma i) t
    let H : (Fin t → StepSample) × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ := fun x ↦
      let st := jwPrefixStates t x.1
      φ st.1 st.2 (quantizeLayer1 st.1 x.2.1 (d_t := d_t))
        (quantizeLayer1 st.2 x.2.2 (d_t := d_t))
    have hqlayer : Measurable (fun q : (Fin 2 → EuclideanSpace ℝ (Fin 1)) × (Fin 2 → ℝ) ↦
        quantizeLayer1 q.1 q.2 (d_t := d_t)) := by
      refine Measurable.of_eval fun (i : Fin 2) ↦ ?_
      have hqeq : (fun q : (Fin 2 → EuclideanSpace ℝ (Fin 1)) × (Fin 2 → ℝ) ↦
          quantizeLayer1 q.1 q.2 (d_t := d_t) i) =
          (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦
            quantizeVec1 (quantStepsize (jwD0 i) (jwSigma i) t) p.1 p.2) ∘
          (fun q : (Fin 2 → EuclideanSpace ℝ (Fin 1)) × (Fin 2 → ℝ) ↦ (q.1 i, q.2 i)) := rfl
      rw [hqeq]
      exact (measurable_quantizeVec1 (hd_pos t i)).comp
        (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd))
    have hH_meas : Measurable H := by
      have h1 : Measurable (fun x : (Fin t → StepSample) × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
          (jwPrefixStates t x.1).1) := measurable_fst.comp ((measurable_jwPrefixStates t).comp
        measurable_fst)
      have h2 : Measurable (fun x : (Fin t → StepSample) × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
          (jwPrefixStates t x.1).2) := measurable_snd.comp ((measurable_jwPrefixStates t).comp
        measurable_fst)
      have h3 : Measurable (fun x : (Fin t → StepSample) × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
          quantizeLayer1 (jwPrefixStates t x.1).1 x.2.1 (d_t := d_t)) :=
        hqlayer.comp (h1.prodMk (measurable_fst.comp measurable_snd))
      have h4 : Measurable (fun x : (Fin t → StepSample) × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
          quantizeLayer1 (jwPrefixStates t x.1).2 x.2.2 (d_t := d_t)) :=
        hqlayer.comp (h2.prodMk (measurable_snd.comp measurable_snd))
      have hHeq : H = (fun x : (Fin 2 → EuclideanSpace ℝ (Fin 1)) ×
          (Fin 2 → EuclideanSpace ℝ (Fin 1)) × (Fin 2 → EuclideanSpace ℝ (Fin 1)) ×
          (Fin 2 → EuclideanSpace ℝ (Fin 1)) ↦ φ x.1 x.2.1 x.2.2.1 x.2.2.2) ∘
          (fun x : (Fin t → StepSample) × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
            ((jwPrefixStates t x.1).1, (jwPrefixStates t x.1).2,
              quantizeLayer1 (jwPrefixStates t x.1).1 x.2.1 (d_t := d_t),
              quantizeLayer1 (jwPrefixStates t x.1).2 x.2.2 (d_t := d_t))) := rfl
      rw [hHeq]
      exact hφ_meas.comp (h1.prodMk (h2.prodMk (h3.prodMk h4)))
    have hce := condExp_indep_pref_eval (measurable_jwProj t) hB_meas hind hH_meas
      (fun x ↦ hM _ _ _ _)
    have hmap_B : jwμ.map B =
        (Measure.pi fun _ : Fin 2 ↦ μUnit).prod (Measure.pi fun _ : Fin 2 ↦ μUnit) := by
      have ht_map : jwμ.map (fun ω : JwΩ ↦ ω t) = μStep := by
        rw [jwμ]; exact Measure.infinitePi_map_eval _ t
      have hsnd : μStep.map Prod.snd =
          (Measure.pi fun _ : Fin 2 ↦ μUnit).prod (Measure.pi fun _ : Fin 2 ↦ μUnit) := by
        change μStep.snd = _; rw [μStep, Measure.snd_prod]
      exact (Measure.map_map measurable_snd (measurable_pi_apply t)).symm.trans
        (by rw [ht_map, hsnd])
    filter_upwards [hce] with ω hω
    have hfun_eq : (fun ω ↦ φ (fun i ↦ jwTheta t i ω) (fun i ↦ jwPsi t i ω)
        (fun i ↦ jwQTheta t i ω) (fun i ↦ jwQPsi t i ω)) =
        fun ω ↦ H (jwProj t ω, B ω) := rfl
    change jwμ[(fun ω' ↦ H (jwProj t ω', B ω')) | jwFiltration t] ω = _ at hω
    rw [hfun_eq, hω, hmap_B]
    let st := jwPrefixStates t (jwProj t ω)
    let f₁ : (Fin 2 → ℝ) → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun u ↦ quantizeLayer1 st.1 u (d_t := d_t)
    let f₂ : (Fin 2 → ℝ) → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun u ↦ quantizeLayer1 st.2 u (d_t := d_t)
    have hf₁ : Measurable f₁ := Measurable.of_eval fun (i : Fin 2) ↦
      (measurable_quantizeVec1 (hd_pos t i)).comp (measurable_const.prodMk (measurable_pi_apply i))
    have hf₂ : Measurable f₂ := Measurable.of_eval fun (i : Fin 2) ↦
      (measurable_quantizeVec1 (hd_pos t i)).comp (measurable_const.prodMk (measurable_pi_apply i))
    have hmap_prod :
        ((Measure.pi fun _ : Fin 2 ↦ μUnit).prod (Measure.pi fun _ : Fin 2 ↦ μUnit)).map
          (Prod.map f₁ f₂) =
        (quantizerLayerMeasure d_t st.1).prod (quantizerLayerMeasure d_t st.2) := by
      rw [← Measure.map_prod_map _ _ hf₁ hf₂,
        map_quantizeLayer1 (hd_pos t) st.1, map_quantizeLayer1 (hd_pos t) st.2]
    have hφ_slice : AEStronglyMeasurable
        (fun p : (Fin 2 → EuclideanSpace ℝ (Fin 1)) × (Fin 2 → EuclideanSpace ℝ (Fin 1)) ↦
          φ st.1 st.2 p.1 p.2)
        ((quantizerLayerMeasure d_t st.1).prod (quantizerLayerMeasure d_t st.2)) :=
      (hφ_meas.comp (measurable_const.prodMk (measurable_const.prodMk
        (measurable_fst.prodMk measurable_snd)))).aestronglyMeasurable
    have hst1 : (fun i ↦ jwTheta t i ω) = st.1 := rfl
    have hst2 : (fun i ↦ jwPsi t i ω) = st.2 := rfl
    have hdt_eq : (fun i ↦ quantStepsize (jwD0 i) (jwSigma i) t) = d_t := rfl
    rw [hst1, hst2, hdt_eq, ← hmap_prod,
      integral_map (hf₁.prodMap hf₂).aemeasurable (hmap_prod ▸ hφ_slice)]
    rfl

/-- **Joint Non-Vacuity Witness**: There exists a genuine `2`-agent (`m = 2`, `d = 1`) distributed
online stochastic optimization system (`Data = Bool`, nontrivial smooth convex objective
`F(θ) = √(1 + θ_0^2) - 1`, noisy binary gradients with variance `κ^2 = 3`, strongly connected
mixing weights `R = C`) satisfying every standing assumption and parameter threshold, and jointly
witnessing all conclusions of Theorem 1, Remarks 1–4, and Theorem 2(1)–(2). -/
theorem joint_nonvacuity_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ mΩ) (R C : Matrix (Fin 2) (Fin 2) ℝ)
      (F : EuclideanSpace ℝ (Fin 1) → ℝ) (θStar : EuclideanSpace ℝ (Fin 1))
      (gradF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (gradf : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (gradL : Fin 2 → EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1))
      (X : Fin 2 → ℕ → Ω → Bool) (κ L d_l lam0 nu : ℝ) (d0 sigma : Fin 2 → ℝ)
      (θ ψ qθ qψ : ℕ → Fin 2 → Ω → EuclideanSpace ℝ (Fin 1))
      (hRC : HasSpanningTreeWeights R C) (hPos : HasPositiveLeftEigenvector R),
      0 < κ ∧
      HasOptimalAndBoundedLevelSets F θStar ∧
      HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L ∧
      HasBoundedGradL1 gradL d_l ∧
      IsStronglyConnectedWeights R ∧ IsStronglyConnectedWeights C ∧
      IsValidAlgoParams lam0 nu d0 sigma ∧
      IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ ∧
      (∀ i : Fin 2, Integrable (fun ω ↦ ‖θ 0 i ω‖ ^ 2) μ) ∧
      (∀ i : Fin 2, Integrable (fun ω ↦ ‖ψ 0 i ω‖ ^ 2) μ) ∧
      (∀ i : Fin 2, ∑ t ∈ Finset.range 2,
        (varrhoPsi C d_l lam0 nu i t +
          varrhoTheta R C d_l lam0 nu
            (trackerBoundConst R C hRC hPos) (trackerDecayRate R C hRC hPos)
            (leftPerronVec R C hRC i) i t) *
          ((t : ℝ) + 1) ^ sigma i ≤ d0 i) ∧
      (∀ i : Fin 2, ∑' t : ℕ,
        theorem2SensConst R C hRC hPos 1 d_l L lam0 nu i /
          ((t : ℝ) + 1) ^ (1 + nu - sigma i) ≤ d0 i) ∧
      (let u := leftPerronVec R C hRC
       let v := rightPerronVec R C hRC
       let barθ := fun t ω ↦ agentAvgTheta u (fun j ↦ θ t j ω)
       let barψ := fun t ω ↦ agentAvgPsi (fun j ↦ ψ t j ω)
       (∀ᵐ ω ∂μ, Tendsto (fun t ↦ F (barθ t ω)) atTop (𝓝 (F θStar))) ∧
       (∀ᵐ ω ∂μ, ∀ i : Fin 2, Tendsto (fun t ↦ ‖θ t i ω - barθ t ω‖) atTop (𝓝 0)) ∧
       (∀ᵐ ω ∂μ, ∀ i : Fin 2, Tendsto (fun t ↦ ‖ψ t i ω - v i • barψ t ω‖) atTop (𝓝 0)) ∧
       (∀ᵐ ω ∂μ, Filter.liminf (fun t ↦ ‖gradF (barθ t ω)‖) atTop = 0) ∧
       (∀ᵐ ω ∂μ, ∀ i : Fin 2, Tendsto (fun t ↦ F (θ t i ω)) atTop (𝓝 (F θStar))) ∧
       (∀ i : Fin 2, ∃ δ_i ∈ Set.Icc (0 : ℝ) 1,
         IsZeroDeltaLDP IsAdjacentDataset
           (localReleaseLawFinite R C gradL lam0 nu d0 sigma i 0 0 0 0 false 2) δ_i) ∧
       (∀ i : Fin 2, ∃ δ_inf ∈ Set.Icc (0 : ℝ) 1,
         IsZeroDeltaLDP
           (fun D D' : ℕ → Bool ↦ ∃ k : ℕ, D k ≠ D' k ∧ ∀ p : ℕ, p ≠ k → D p = D' p)
           (localReleaseLawInfinite R C gradL lam0 nu d0 sigma i 0 0 0 0) δ_inf)) := by
  have hθ0 : ∀ i : Fin 2, Integrable (fun ω ↦ ‖jwTheta 0 i ω‖ ^ 2) jwμ := by
    intro i; simp [jwTheta, jwPrefixStates]
  have hψ0 : ∀ i : Fin 2, Integrable (fun ω ↦ ‖jwPsi 0 i ω‖ ^ 2) jwμ := by
    intro i; simp [jwPsi, jwPrefixStates]
  obtain ⟨hF, hθc, hψc, _, _, hli, _, hFa⟩ := theorem1_convergence
    jw_hAssump1 jw_hAssump2 jw_hAssump3 jw_hRC jw_hPos jw_hParams jw_hProc hθ0 hψ0
  have _ := remark2_convergence_rates
    jw_hAssump1 jw_hAssump2 jw_hAssump3 jw_hRC jw_hPos jw_hParams jw_hProc hθ0 hψ0
  have hLip : ∀ j (data : Bool) (θ₁ θ₂ : EuclideanSpace ℝ (Fin 1)),
      ‖jwGradL j θ₁ data - jwGradL j θ₂ data‖ ≤ 1 * ‖θ₁ - θ₂‖ := by
    intro j b θ₁ θ₂
    have heq : jwGradL j θ₁ b - jwGradL j θ₂ b = jwGradF θ₁ - jwGradF θ₂ := by
      ext ℓ; simp [jwGradL, jwGradF]
    rw [heq]; exact jw_hGradF_lipschitz θ₁ θ₂
  have _ := fun i ↦ remark3_infinite_horizon_achievable_and_monotone
    jw_hRC jw_hPos jw_hAssump3 one_pos hLip jw_hParams i 0 0 0 0
  have _ := remark4_unified_dp_budget
    jw_hRC jw_hPos jw_hAssump3 one_pos hLip
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    jwD0Unif_pos jwSInf_le_d0Unif (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
  refine ⟨JwΩ, inferInstance, jwμ, inferInstance, jwFiltration, jwR, jwR,
    jwF, 0, jwGradF, (fun _ ↦ jwGradF), jwGradL, jwX, Real.sqrt 3, 1, 4, 1 / 2, 3 / 4,
    jwD0, jwSigma, jwTheta, jwPsi, jwQTheta, jwQPsi, jw_hRC, jw_hPos,
    Real.sqrt_pos.mpr (by norm_num), jw_hAssump1, jw_hAssump2, jw_hAssump3,
    jw_hR_sc, jw_hR_sc, jw_hParams, jw_hProc, hθ0, hψ0, jwSFin_le_d0Unif, jwSInf_le_d0Unif,
    hF, hθc.mono fun _ h i ↦ (h i).2, hψc.mono fun _ h i ↦ (h i).2, hli, hFa,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨h0, h1, hldp⟩ := theorem2_finite_horizon_ldp
      jw_hRC jw_hPos jw_hAssump3 jw_hParams i 0 0 0 0 false 2 (jwSFin_le_d0Unif i)
    exact ⟨_, ⟨h0, h1⟩, hldp⟩
  · obtain ⟨_, _, h0, h1, hldp⟩ := theorem2_infinite_horizon_ldp
      jw_hRC jw_hPos jw_hAssump3 one_pos hLip jw_hParams i 0 0 0 0 (jwSInf_le_d0Unif i)
    exact ⟨_, ⟨h0, h1⟩, hldp⟩

end JointWitnessConstruction

section Erratum3Counterexample

/-- **Erratum 3 (Appendix Step III, line 807 counterexample)**: On the same non-degenerate
stochastic system witnessing Theorem 1, Theorem 2, and Remarks 1–4, at `t = 1` on an event `E` of
probability `1 / 4`, we have `Q(ψ_0^j) = 0` identically so `ψ_1^0` exposes `x_0^0`. Consequently:
1. The conditional empirical gradient variance given `ℱ 1` equals `κ^2 = 3 > 3 / 2` a.s. on `E`;
2. For *every* sub-σ-algebra `m₁ ≤ mΩ` making `ψ 1 0` strongly measurable (including the paper's
   minimal iterate σ-algebra `σ(θ_p, ψ_p, z_p : p ≤ 1)`), the printed bound
   `μ[‖∇f_0(θ_1^0) - ∇f_1^0(θ_1^0)‖^2 | m₁] ≤ κ^2 / (t + 1)` fails. -/
theorem erratum3_step3_cond_variance_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ mΩ) (R C : Matrix (Fin 2) (Fin 2) ℝ)
      (F : EuclideanSpace ℝ (Fin 1) → ℝ) (θStar : EuclideanSpace ℝ (Fin 1))
      (gradF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (gradf : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (gradL : Fin 2 → EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1))
      (X : Fin 2 → ℕ → Ω → Bool) (κ L d_l lam0 nu : ℝ) (d0 sigma : Fin 2 → ℝ)
      (θ ψ qθ qψ : ℕ → Fin 2 → Ω → EuclideanSpace ℝ (Fin 1)) (E : Set Ω),
      0 < κ ∧
      HasOptimalAndBoundedLevelSets F θStar ∧
      HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L ∧
      HasBoundedGradL1 gradL d_l ∧
      HasSpanningTreeWeights R C ∧
      HasPositiveLeftEigenvector R ∧
      IsValidAlgoParams lam0 nu d0 sigma ∧
      IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ ∧
      μ.real E = 1 / 4 ∧
      E = {ω | (ψ 1 0 ω).ofLp 0 = 3 / 2} ∧
      (∀ᵐ ω ∂μ, ω ∈ E →
        μ[fun ω' ↦ ‖gradf 0 (θ 1 0 ω') -
            onlineLocalGrad gradL (fun j k ↦ X j k ω') 0 1 (θ 1 0 ω')‖ ^ 2 | ℱ 1] ω = κ ^ 2) ∧
      ¬ (μ[fun ω' ↦ ‖gradf 0 (θ 1 0 ω') -
            onlineLocalGrad gradL (fun j k ↦ X j k ω') 0 1 (θ 1 0 ω')‖ ^ 2 | ℱ 1] ≤ᵐ[μ]
          fun _ ↦ κ ^ 2 / (((1 : ℕ) : ℝ) + 1)) ∧
      ∀ (m₁ : MeasurableSpace Ω) (_ : m₁ ≤ mΩ),
        StronglyMeasurable[m₁] (ψ 1 0) →
        ¬ (μ[fun ω' ↦ ‖gradf 0 (θ 1 0 ω') -
              onlineLocalGrad gradL (fun j k ↦ X j k ω') 0 1 (θ 1 0 ω')‖ ^ 2 | m₁] ≤ᵐ[μ]
            fun _ ↦ κ ^ 2 / (((1 : ℕ) : ℝ) + 1)) := by
  let errSq : JwΩ → ℝ := fun ω ↦
    ‖jwGradF (jwTheta 1 0 ω) -
      onlineLocalGrad jwGradL (fun j k ↦ jwX j k ω) 0 1 (jwTheta 1 0 ω)‖ ^ 2
  let E : Set JwΩ := {ω | jwX 0 0 ω = true}
  have hE_eq : E = jwX 0 0 ⁻¹' {true} := rfl
  have hE_prob : jwμ.real E = 1 / 4 := by
    rw [hE_eq, ← map_measureReal_apply (jwX_measurable 0 0) (measurableSet_singleton true),
      jwμ_map_jwX 0 0, Measure.real, μData, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton true),
      Measure.dirac_apply' _ (measurableSet_singleton true),
      Set.indicator_of_notMem (by decide : false ∉ ({true} : Set Bool)),
      Set.indicator_of_mem (Set.mem_singleton true)]
    norm_num [ENNReal.toReal_div]
  have hψ1_val : ∀ ω : JwΩ, (jwPsi 1 0 ω).ofLp 0 = (1 / 2 : ℝ) * jwNoise (jwX 0 0 ω) := by
    intro ω
    have hψ0 : ∀ j : Fin 2, jwPsi 0 j ω = 0 := fun _ ↦ rfl
    have hθ0 : ∀ j : Fin 2, jwTheta 0 j ω = 0 := fun _ ↦ rfl
    have hqψ0 : ∀ j : Fin 2, jwQPsi 0 j ω = 0 := fun j ↦ by
      have hd0 : 0 < quantStepsize (jwD0 j) (jwSigma j) 0 := by
        rw [quantStepsize_apply]; exact div_pos jwD0Unif_pos (by positivity)
      dsimp [jwQPsi]; rw [hψ0 j]; exact quantizeVec1_zero hd0 _
    have hstep := isAlgoTrajectory_iff.mp
      (((isAlgoStochasticProcess_def jwμ jwFiltration jwR jwR jwGradL jwX
        (1 / 2) (3 / 4) jwD0 jwSigma jwTheta jwPsi jwQTheta jwQPsi).mp jw_hProc).2.2.2.2.1 ω)
      0 0
    rw [hstep.1, hψ0 0, smul_zero, zero_add]
    have hsum0 : ∑ j ∈ Finset.univ.erase 0, jwR 0 j • jwQPsi 0 j ω = 0 := by simp [hqψ0]
    rw [hsum0, zero_add, algoStepSize_apply, onlineLocalGrad_apply, hθ0 0]
    simp [jwGradL, jwPhi, jwX]
  have hE_psi : E = {ω | (jwPsi 1 0 ω).ofLp 0 = 3 / 2} := by
    ext ω
    simp only [E, jwX, Set.mem_ofPred_eq, hψ1_val ω, jwNoise]
    by_cases hb : (ω 0).1 0 = true <;> simp [hb] <;> norm_num
  have herr_eq : ∀ ω : JwΩ, errSq ω =
      (jwNoise (jwX 0 0 ω) ^ 2 + 2 * jwNoise (jwX 0 0 ω) * jwNoise (jwX 0 1 ω) +
        jwNoise (jwX 0 1 ω) ^ 2) / 4 := by
    intro ω
    dsimp [errSq]
    have hsum (ℓ : Fin 1) :
        (onlineLocalGrad jwGradL (fun j k ↦ jwX j k ω) 0 1 (jwTheta 1 0 ω)).ofLp ℓ =
          jwPhi ((jwTheta 1 0 ω).ofLp 0) + (jwNoise (jwX 0 0 ω) + jwNoise (jwX 0 1 ω)) / 2 := by
      rw [onlineLocalGrad_apply, Finset.sum_range_succ, Finset.sum_range_one]
      simp [jwGradL]
      ring
    have hsub : jwGradF (jwTheta 1 0 ω) -
        onlineLocalGrad jwGradL (fun j k ↦ jwX j k ω) 0 1 (jwTheta 1 0 ω) =
        WithLp.toLp 2 fun _ ↦ -((jwNoise (jwX 0 0 ω) + jwNoise (jwX 0 1 ω)) / 2) := by
      ext ℓ
      rw [PiLp.sub_apply, hsum ℓ]
      simp [jwGradF]
    rw [hsub, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, Real.sq_sqrt (sq_nonneg _), sq_abs]
    ring
  have hX01_indep : IndepFun (fun ω : JwΩ ↦ ω 0) (fun ω : JwΩ ↦ ω 1) jwμ :=
    (iIndepFun_infinitePi (X := fun _ (s : StepSample) ↦ s) fun _ ↦ measurable_id).indepFun
      zero_ne_one
  have hm1_le : jwFiltration 1 ≤ MeasurableSpace.pi := jwFiltration.le 1
  have hX1_indep_F1 : Indep (MeasurableSpace.comap (fun ω : JwΩ ↦ ω 1) inferInstance)
      (jwFiltration 1) jwμ := by
    have hproj1_eq : jwProj 1 = (fun (x : StepSample) (_ : Fin 1) ↦ x) ∘ (fun ω : JwΩ ↦ ω 0) := by
      funext ω s; fin_cases s; rfl
    have hF1_le : jwFiltration 1 ≤ MeasurableSpace.comap (fun ω : JwΩ ↦ ω 0) inferInstance := by
      change MeasurableSpace.comap (jwProj 1) inferInstance ≤ _
      rw [hproj1_eq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (Measurable.of_eval fun (_ : Fin 1) ↦ measurable_id).comap_le
    exact indep_of_indep_of_le_right
      ((IndepFun_iff_Indep (fun ω : JwΩ ↦ ω 1) (fun ω : JwΩ ↦ ω 0) jwμ).mp hX01_indep.symm)
      hF1_le
  have hX0_sm : StronglyMeasurable[jwFiltration 1] (fun ω : JwΩ ↦ jwNoise (jwX 0 0 ω)) := by
    have h1 : (fun ω : JwΩ ↦ jwNoise (jwX 0 0 ω)) =
        fun ω ↦ jwNoise ((jwProj 1 ω ⟨0, Nat.zero_lt_one⟩).1 0) := rfl
    rw [h1]
    have hm : Measurable (fun p : Fin 1 → StepSample ↦ jwNoise ((p ⟨0, Nat.zero_lt_one⟩).1 0)) :=
      (continuous_of_discreteTopology : Continuous jwNoise).measurable.comp
        ((measurable_pi_apply 0).comp (measurable_fst.comp (measurable_pi_apply _)))
    exact (hm.comp (comap_measurable (jwProj 1))).stronglyMeasurable
  have hN1_sm : StronglyMeasurable[MeasurableSpace.comap (fun ω : JwΩ ↦ ω 1) inferInstance]
      (fun ω : JwΩ ↦ jwNoise (jwX 0 1 ω)) := by
    have h1 : (fun ω : JwΩ ↦ jwNoise (jwX 0 1 ω)) = fun ω ↦ jwNoise ((ω 1).1 0) := rfl
    rw [h1]
    have hm : Measurable (fun s : StepSample ↦ jwNoise (s.1 0)) :=
      (continuous_of_discreteTopology : Continuous jwNoise).measurable.comp
        ((measurable_pi_apply 0).comp measurable_fst)
    exact (hm.comp (comap_measurable (fun ω : JwΩ ↦ ω 1))).stronglyMeasurable
  have hN1_sq_sm : StronglyMeasurable[MeasurableSpace.comap (fun ω : JwΩ ↦ ω 1) inferInstance]
      (fun ω : JwΩ ↦ jwNoise (jwX 0 1 ω) ^ 2) :=
    hN1_sm.pow 2
  have hN1_mean : ∫ ω, jwNoise (jwX 0 1 ω) ∂jwμ = 0 := by
    have hm : Measurable jwNoise := continuous_of_discreteTopology.measurable
    rw [← integral_map (jwX_measurable 0 1).aemeasurable hm.aestronglyMeasurable, jwμ_map_jwX 0 1,
      integral_μData]
    norm_num [jwNoise]
  have hN1_sq_mean : ∫ ω, jwNoise (jwX 0 1 ω) ^ 2 ∂jwμ = 3 := by
    have hm : Measurable (fun b : Bool ↦ jwNoise b ^ 2) := continuous_of_discreteTopology.measurable
    rw [← integral_map (jwX_measurable 0 1).aemeasurable hm.aestronglyMeasurable, jwμ_map_jwX 0 1,
      integral_μData]
    norm_num [jwNoise]
  have hN0_sq_int : Integrable (fun ω ↦ jwNoise (jwX 0 0 ω) ^ 2) jwμ :=
    Integrable.of_bound ((hX0_sm.pow 2).mono hm1_le).aestronglyMeasurable 9
      (ae_of_all _ fun ω ↦ by cases jwX 0 0 ω <;> norm_num [jwNoise])
  have hN1_int : Integrable (fun ω ↦ jwNoise (jwX 0 1 ω)) jwμ :=
    Integrable.of_bound (hN1_sm.mono (measurable_pi_apply 1).comap_le).aestronglyMeasurable 3
      (ae_of_all _ fun ω ↦ by cases jwX 0 1 ω <;> norm_num [jwNoise])
  have hN1_sq_int : Integrable (fun ω ↦ jwNoise (jwX 0 1 ω) ^ 2) jwμ :=
    Integrable.of_bound (hN1_sq_sm.mono (measurable_pi_apply 1).comap_le).aestronglyMeasurable 9
      (ae_of_all _ fun ω ↦ by cases jwX 0 1 ω <;> norm_num [jwNoise])
  have hprod_int : Integrable (fun ω ↦ jwNoise (jwX 0 0 ω) * jwNoise (jwX 0 1 ω)) jwμ :=
    Integrable.of_bound
      ((hX0_sm.mono hm1_le).mul (hN1_sm.mono (measurable_pi_apply 1).comap_le)).aestronglyMeasurable
      9 (ae_of_all _ fun ω ↦ by
        cases jwX 0 0 ω <;> cases jwX 0 1 ω <;> norm_num [jwNoise])
  have hce_F1 : jwμ[errSq | jwFiltration 1] =ᵐ[jwμ]
      fun ω ↦ (jwNoise (jwX 0 0 ω) ^ 2 + 3) / 4 := by
    have herr_decomp : errSq = (1 / 4 : ℝ) •
        ((fun ω ↦ jwNoise (jwX 0 0 ω) ^ 2) +
          (2 : ℝ) • (fun ω ↦ jwNoise (jwX 0 0 ω) * jwNoise (jwX 0 1 ω)) +
          (fun ω ↦ jwNoise (jwX 0 1 ω) ^ 2)) := by
      ext ω; rw [herr_eq ω]; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    have hce0 : jwμ[fun ω ↦ jwNoise (jwX 0 0 ω) ^ 2 | jwFiltration 1] =ᵐ[jwμ]
        fun ω ↦ jwNoise (jwX 0 0 ω) ^ 2 :=
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm1_le (hX0_sm.pow 2) hN0_sq_int)
    have hce1 : jwμ[fun ω ↦ jwNoise (jwX 0 1 ω) | jwFiltration 1] =ᵐ[jwμ] fun _ ↦ 0 := by
      have hi := condExp_indep_eq (measurable_pi_apply 1).comap_le hm1_le hN1_sm hX1_indep_F1
      simpa [hN1_mean] using hi
    have hce_prod : jwμ[fun ω ↦ jwNoise (jwX 0 0 ω) * jwNoise (jwX 0 1 ω) | jwFiltration 1]
        =ᵐ[jwμ] fun _ ↦ 0 := by
      have hp := condExp_mul_of_stronglyMeasurable_left hX0_sm hprod_int hN1_int
      have hmul_eq : (fun ω ↦ jwNoise (jwX 0 0 ω) * jwNoise (jwX 0 1 ω)) =
          (fun ω ↦ jwNoise (jwX 0 0 ω)) * (fun ω ↦ jwNoise (jwX 0 1 ω)) := rfl
      filter_upwards [hp, hce1] with ω h1 h2
      rw [hmul_eq, h1, Pi.mul_apply, h2, mul_zero]
    have hce2 : jwμ[fun ω ↦ jwNoise (jwX 0 1 ω) ^ 2 | jwFiltration 1] =ᵐ[jwμ] fun _ ↦ 3 := by
      have hi := condExp_indep_eq (measurable_pi_apply 1).comap_le hm1_le hN1_sq_sm hX1_indep_F1
      simpa [hN1_sq_mean] using hi
    have hsm := condExp_smul (μ := jwμ) (1 / 4 : ℝ)
      ((fun ω ↦ jwNoise (jwX 0 0 ω) ^ 2) +
        (2 : ℝ) • (fun ω ↦ jwNoise (jwX 0 0 ω) * jwNoise (jwX 0 1 ω)) +
        (fun ω ↦ jwNoise (jwX 0 1 ω) ^ 2)) (jwFiltration 1)
    have ha1 := condExp_add (hN0_sq_int.add (hprod_int.smul (2 : ℝ))) hN1_sq_int (jwFiltration 1)
    have ha2 := condExp_add hN0_sq_int (hprod_int.smul (2 : ℝ)) (jwFiltration 1)
    have hsm2 := condExp_smul (μ := jwμ) (2 : ℝ)
      (fun ω ↦ jwNoise (jwX 0 0 ω) * jwNoise (jwX 0 1 ω)) (jwFiltration 1)
    rw [herr_decomp]
    filter_upwards [hsm, ha1, ha2, hsm2, hce0, hce_prod, hce2] with ω hs ha1' ha2' hs2 h0 hp h2
    rw [hs, Pi.smul_apply, smul_eq_mul, ha1', Pi.add_apply, ha2', Pi.add_apply, hs2,
      Pi.smul_apply, smul_eq_mul, h0, hp, h2]
    simp only [mul_zero, add_zero]
    ring
  have hae_on_E : ∀ᵐ ω ∂jwμ, ω ∈ E → jwμ[errSq | jwFiltration 1] ω = (Real.sqrt 3) ^ 2 := by
    filter_upwards [hce_F1] with ω hω hmem
    rw [hω, Real.sq_sqrt (by norm_num)]
    have ht : jwX 0 0 ω = true := hmem
    simp [jwNoise, ht]; norm_num
  have herr_int : Integrable errSq jwμ := by
    have herr_decomp : errSq = (1 / 4 : ℝ) •
        ((fun ω ↦ jwNoise (jwX 0 0 ω) ^ 2) +
          (2 : ℝ) • (fun ω ↦ jwNoise (jwX 0 0 ω) * jwNoise (jwX 0 1 ω)) +
          (fun ω ↦ jwNoise (jwX 0 1 ω) ^ 2)) := by
      ext ω; rw [herr_eq ω]; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    rw [herr_decomp]; exact ((hN0_sq_int.add (hprod_int.smul (2 : ℝ))).add hN1_sq_int).smul _
  have hset_int_E : ∫ ω in E, errSq ω ∂jwμ = 3 / 4 := by
    have hE_meas : MeasurableSet[jwFiltration 1] E := by
      rw [hE_psi]
      have hψ10 : StronglyMeasurable[jwFiltration 1] (jwPsi 1 0) :=
        ((isAlgoStochasticProcess_def jwμ jwFiltration jwR jwR jwGradL jwX
          (1 / 2) (3 / 4) jwD0 jwSigma jwTheta jwPsi jwQTheta jwQPsi).mp jw_hProc).2.1 1 0
      have hcoord : Measurable[jwFiltration 1] (fun ω ↦ (jwPsi 1 0 ω).ofLp 0) :=
        ((measurable_pi_apply 0).comp (WithLp.measurable_ofLp 2 (Fin 1 → ℝ))).comp hψ10.measurable
      exact hcoord (measurableSet_singleton _)
    rw [← setIntegral_condExp hm1_le herr_int hE_meas]
    have hcongr : ∫ ω in E, jwμ[errSq | jwFiltration 1] ω ∂jwμ = ∫ _ω in E, (3 : ℝ) ∂jwμ := by
      refine setIntegral_congr_ae (hm1_le _ hE_meas) ?_
      filter_upwards [hae_on_E] with ω hω hmem
      rw [hω hmem, Real.sq_sqrt (by norm_num)]
    rw [hcongr, setIntegral_const, smul_eq_mul, hE_prob]
    norm_num
  have hnot_m1 : ∀ (m₁ : MeasurableSpace JwΩ) (hm₁ : m₁ ≤ MeasurableSpace.pi),
      StronglyMeasurable[m₁] (jwPsi 1 0) →
      ¬ (jwμ[errSq | m₁] ≤ᵐ[jwμ] fun _ ↦ (Real.sqrt 3) ^ 2 / (((1 : ℕ) : ℝ) + 1)) := by
    intro m₁ hm₁ hψ_sm hle
    have hE_m₁ : MeasurableSet[m₁] E := by
      rw [hE_psi]
      have hcoord : Measurable[m₁] (fun ω ↦ (jwPsi 1 0 ω).ofLp 0) :=
        ((measurable_pi_apply 0).comp (WithLp.measurable_ofLp 2 (Fin 1 → ℝ))).comp hψ_sm.measurable
      exact hcoord (measurableSet_singleton _)
    have hce_int : ∫ ω in E, jwμ[errSq | m₁] ω ∂jwμ = 3 / 4 := by
      rw [setIntegral_condExp hm₁ herr_int hE_m₁, hset_int_E]
    have hce_le : ∫ ω in E, jwμ[errSq | m₁] ω ∂jwμ ≤
        ∫ _ω in E, ((Real.sqrt 3) ^ 2 / (((1 : ℕ) : ℝ) + 1)) ∂jwμ := by
      refine setIntegral_mono_ae_restrict integrable_condExp.integrableOn (integrable_const _) ?_
      exact ae_restrict_of_ae hle
    rw [hce_int, setIntegral_const, smul_eq_mul, hE_prob, Real.sq_sqrt (by norm_num)] at hce_le
    norm_num at hce_le
  refine ⟨JwΩ, inferInstance, jwμ, inferInstance, jwFiltration, jwR, jwR,
    jwF, 0, jwGradF, (fun _ ↦ jwGradF), jwGradL, jwX, Real.sqrt 3, 1, 4, 1 / 2, 3 / 4,
    jwD0, jwSigma, jwTheta, jwPsi, jwQTheta, jwQPsi, E,
    Real.sqrt_pos.mpr (by norm_num), jw_hAssump1, jw_hAssump2, jw_hAssump3,
    jw_hRC, jw_hPos, jw_hParams, jw_hProc, hE_prob, hE_psi, hae_on_E, ?_, hnot_m1⟩
  exact hnot_m1 (jwFiltration 1) hm1_le
    (((isAlgoStochasticProcess_def jwμ jwFiltration jwR jwR jwGradL jwX
      (1 / 2) (3 / 4) jwD0 jwSigma jwTheta jwPsi jwQTheta jwQPsi).mp jw_hProc).2.1 1 0)

end Erratum3Counterexample

end

end Papers.arxiv_2605_29845
