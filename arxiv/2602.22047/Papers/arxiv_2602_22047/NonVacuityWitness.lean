module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Milz, Alexander Shapiro, Enlu
   Zhou, "Stochastic Optimal Control with Side Information and Bayesian Learning",
   arXiv:2602.22047 (v2), https://arxiv.org/abs/2602.22047. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22047.SensitivityAndBvM
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Joint Non-Vacuity Witness for Contextual Stochastic Optimal Control and BvM

Explicit non-degenerate intended-domain witness (`exists_contextual_soc_bvm_nonvacuous_witness`)
for Johannes Milz, Alexander Shapiro, and Enlu Zhou, *Stochastic Optimal Control with Side
Information and Bayesian Learning* (`arXiv:2602.22047v2`), verifying that all Markov,
consistency, identifiability, Bellman optimality, Fisher nonsingularity, `BvMAssumptions`,
`ContextualWeightedBvMAssumptions`, and `WeightedBvMAssumptions` hypotheses are jointly satisfied
on a 2-regime ergodic Markov chain with linear-Gaussian conditional randomness under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2602_22047.wVarpi`, `Papers.arxiv_2602_22047.wNu`,
  `Papers.arxiv_2602_22047.wTheta`, `Papers.arxiv_2602_22047.wCtx`,
  `Papers.arxiv_2602_22047.wF`, `Papers.arxiv_2602_22047.wQ`,
  `Papers.arxiv_2602_22047.wYbar`, `Papers.arxiv_2602_22047.wThetaHat`,
  `Papers.arxiv_2602_22047.wUnit1`: reusable 2-regime ergodic Markov and linear-Gaussian witness
  components on $\mathcal{H} = \{0, 1\}$, $\Theta = [-2, 2]$, and $\Xi = \mathbb{R}$.
* `Papers.arxiv_2602_22047.w_markov_and_prior`, `Papers.arxiv_2602_22047.w_scoreVec_eq`,
  `Papers.arxiv_2602_22047.w_score_sq_dom_closedBall`,
  `Papers.arxiv_2602_22047.w_fisher_eq_one`, `Papers.arxiv_2602_22047.w_clt_thetaHat`,
  `Papers.arxiv_2602_22047.w_local_bvm_l1`: reusable regularity, Fisher nonsingularity, CLT,
  and local weighted $L^1$ Bernstein--von Mises lemmas for the 2-regime witness.
* `Papers.arxiv_2602_22047.exists_contextual_soc_bvm_nonvacuous_witness`: joint intended-domain
  non-vacuity witness on $\mathcal{H} = \{0, 1\}$, $\Theta = [-2, 2]$, $\mathcal{X} = \mathcal{U}
  = \Xi = \mathbb{R}$.

## Source correspondence

Intended-domain non-vacuity verification supporting Theorems
`\label{thm:consistency}`, and
`\label{thm:BvM-contextual-optimal-value}` in
`ContextBayes-arXiv-v2.tex` (`arXiv:2602.22047v2`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_22047

/-! ### 1. Concrete Witness Model and 1D Gaussian Reductions -/

section WitnessModelDefs

private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private abbrev U1 := ↥(Set.univ : Set E1)

private def p0 : E1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)

/-- Symmetric 2-regime ergodic Markov transition matrix. -/
def wVarpi : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 1 / 4, 3 / 4]

/-- Uniform stationary distribution on `Fin 2` for `wVarpi`. -/
def wNu : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- Compact interval parameter set $\Theta = [-2, 2]$ in `EuclideanSpace ℝ (Fin 1)`. -/
def wTheta : Set (EuclideanSpace ℝ (Fin 1)) := {θ | θ.ofLp 0 ∈ Set.Icc (-2 : ℝ) 2}

/-- Regime-dependent covariate vector in `EuclideanSpace ℝ (Fin 1)`: $-1$ at regime $0$ and $1$
at regime $1$. -/
def wCtx : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  fun h ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ if h = 0 then (-1 : ℝ) else 1

/-- Linear-Gaussian parametric observation density with mean `(wCtx h).ofLp 0 * θ.ofLp 0` and
unit variance. -/
def wF : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun h θ ξ ↦
  TauCeti.Probability.multivariateGaussianPDFReal
    (WithLp.toLp 2 fun _ : Fin 1 ↦ (wCtx h).ofLp 0 * θ.ofLp 0) (1 : Matrix (Fin 1) (Fin 1) ℝ) ξ

/-- True conditional observation density $q(\xi \mid h) = f(\xi \mid h, 0)$. -/
def wQ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun h ξ ↦ wF h 0 ξ

private def wC (_ u ξ : E1) : ℝ :=
  ((u.ofLp 0 - 1) ^ 2 / (1 + (u.ofLp 0 - 1) ^ 2)) + (1 / 2) * Real.sin (ξ.ofLp 0)
private def wDyn (_ _ _ : E1) : E1 := 0
private def wPiStar : U1 → Fin 2 → U1 := fun _ _ ↦ ⟨WithLp.toLp 2 fun _ : Fin 1 ↦ 1, Set.mem_univ _⟩

/-- Normalized signed empirical average of observations across regimes. -/
def wYbar (N : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin 1) × Fin 2) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (wCtx (ω i).2).ofLp 0 * (ω i).1.ofLp 0

/-- Truncated empirical average estimator $\hat{\theta}_N$ taking values in `wTheta`. -/
def wThetaHat (N : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin 1) × Fin 2) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ max (-2) (min 2 (wYbar N ω))

/-- First standard basis unit vector in `EuclideanSpace ℝ (Fin 1)`. -/
def wUnit1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ 1

/-- Coordinate evaluation of `wUnit1`. -/
@[simp] lemma wUnit1_apply : wUnit1.ofLp 0 = 1 := rfl

/-- Squared covariate coordinate `(wCtx h).ofLp 0 ^ 2 = 1` in both regimes. -/
lemma wCtx_sq (h : Fin 2) : (wCtx h).ofLp 0 ^ 2 = 1 := by fin_cases h <;> norm_num [wCtx]

private lemma one_toEuclideanLin_apply (v : E1) :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin v = v := by
  ext i; fin_cases i
  change ∑ j : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 j * v.ofLp j = v.ofLp 0; simp

private def e1 : ℝ ≃ᵐ E1 where
  toFun r := WithLp.toLp 2 fun _ : Fin 1 ↦ r
  invFun x := x.ofLp 0
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i; rfl
  measurable_toFun :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)).measurable
  measurable_invFun := p0.continuous.measurable

private lemma volume_preserving_e1 : MeasurePreserving e1 volume volume :=
  ⟨e1.measurable, ((PiLp.volume_preserving_toLp (Fin 1)).comp
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm).map_eq⟩

/-- Reduction of the 1D multivariate Gaussian density `wF h θ ξ` to `gaussianPDFReal`. -/
lemma wF_eq_gaussianPDFReal (h : Fin 2) (θ ξ : EuclideanSpace ℝ (Fin 1)) :
    wF h θ ξ = ProbabilityTheory.gaussianPDFReal ((wCtx h).ofLp 0 * θ.ofLp 0) 1 (ξ.ofLp 0) := by
  rw [wF, TauCeti.Probability.multivariateGaussianPDFReal_def,
    ProbabilityTheory.gaussianPDFReal_def]
  dsimp only
  rw [inv_one, one_toEuclideanLin_apply, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  simp only [Fintype.card_fin, Nat.cast_one, Matrix.det_one, Real.one_rpow, mul_one,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
    Real.norm_eq_abs, sq_abs, NNReal.coe_one, neg_div]
  rw [show (2 * Real.pi) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (2 * Real.pi))⁻¹ by
    rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]]

/-- Reduction of the true conditional density `wQ h ξ` to the standard normal density. -/
lemma wQ_eq_gaussianPDFReal (h : Fin 2) (ξ : EuclideanSpace ℝ (Fin 1)) :
    wQ h ξ = ProbabilityTheory.gaussianPDFReal 0 1 (ξ.ofLp 0) := by
  simpa [wQ, mul_zero] using wF_eq_gaussianPDFReal h 0 ξ

/-- Change of variables from `wQ h` on `EuclideanSpace ℝ (Fin 1)` to `gaussianReal 0 1`. -/
lemma wQ_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Fin 2) (g : ℝ → E) :
    (∫ ξ : EuclideanSpace ℝ (Fin 1), wQ h ξ • g (ξ.ofLp 0)) =
      ∫ r : ℝ, g r ∂(ProbabilityTheory.gaussianReal 0 1) := by
  rw [show (fun ξ : E1 ↦ wQ h ξ • g (ξ.ofLp 0)) =
      fun ξ ↦ ProbabilityTheory.gaussianPDFReal 0 1 (e1.symm ξ) • g (e1.symm ξ) from
    funext fun ξ ↦ by rw [wQ_eq_gaussianPDFReal]; rfl, volume_preserving_e1.symm.integral_comp'
      (g := fun r : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 r • g r),
    ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul (ProbabilityTheory.measurable_gaussianPDF 0 1)
      (ae_of_all _ fun r ↦ by rw [ProbabilityTheory.gaussianPDF_def]; exact ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun r ↦ by
    dsimp only; rw [ProbabilityTheory.gaussianPDF_def,
      ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 r)])

private lemma integrable_exp_neg_sq_half :
    Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) volume := by
  have hg : Integrable (ProbabilityTheory.gaussianPDFReal 0 1) volume := by
    refine ⟨(ProbabilityTheory.measurable_gaussianPDFReal 0 1).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have hu := (measure_univ : ProbabilityTheory.gaussianReal 0 1 Set.univ = 1)
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    have h_eq : (∫⁻ u, ‖ProbabilityTheory.gaussianPDFReal 0 1 u‖ₑ) =
        ∫⁻ u, ProbabilityTheory.gaussianPDF 0 1 u := lintegral_congr fun u ↦ by
      rw [Real.eNorm_eq_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 u),
        ProbabilityTheory.gaussianPDF_def]
    rw [h_eq, hu]
    exact ENNReal.one_lt_top
  rw [show (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) =
      fun u ↦ Real.sqrt (2 * Real.pi) * ProbabilityTheory.gaussianPDFReal 0 1 u from
      funext fun u ↦ by
    simp only [ProbabilityTheory.gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one, neg_div]
    field_simp [(by positivity : (0 : ℝ) < Real.sqrt (2 * Real.pi)).ne']]
  exact hg.const_mul _

private lemma integral_exp_neg_sq_half_eq :
    ∫ u : ℝ, Real.exp (-u ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
  have h1 := ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero
  simp_rw [ProbabilityTheory.gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one,
    neg_div] at h1
  rw [integral_const_mul] at h1
  have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have h_eq : (∫ u : ℝ, Real.exp (-u ^ 2 / 2)) = ∫ a : ℝ, Real.exp (-(a ^ 2 / 2)) :=
    integral_congr_ae (ae_of_all _ fun u ↦ congrArg Real.exp (neg_div 2 (u ^ 2)))
  rw [h_eq,
    show ∫ a : ℝ, Real.exp (-(a ^ 2 / 2)) = Real.sqrt (2 * Real.pi) *
      ((Real.sqrt (2 * Real.pi))⁻¹ * ∫ a : ℝ, Real.exp (-(a ^ 2 / 2))) by field_simp [hs.ne'],
    h1, mul_one]

private lemma integrable_one_add_sq_mul_stdGaussian :
    Integrable (fun τ : E1 ↦
      (1 + ‖τ‖ ^ 2) * TauCeti.Probability.multivariateGaussianPDFReal 0 1 τ) volume := by
  have h2 : Integrable (fun τ : E1 ↦ (1 : ℝ) + ‖τ‖ ^ 2)
      (ProbabilityTheory.multivariateGaussian 0 1) :=
    (integrable_const 1).add (by
      simpa [id] using (ProbabilityTheory.IsGaussian.memLp_two_id
        (μ := ProbabilityTheory.multivariateGaussian (0 : E1) 1)).norm.integrable_sq)
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one 0,
    integrable_withDensity_iff (TauCeti.Probability.measurable_multivariateGaussianPDF 0 1)
      (ae_of_all _ fun τ ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top 0 1 τ)] at h2
  simpa [TauCeti.Probability.toReal_multivariateGaussianPDF, mul_comm] using h2

private lemma stdGaussianPDF_eq_exp_div (τ : E1) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 1 τ =
      Real.exp (-(τ.ofLp 0) ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by
  have h1 := wF_eq_gaussianPDFReal 1 0 τ; dsimp only [wF] at h1
  simp only [PiLp.zero_apply, mul_zero] at h1
  rw [show (WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)) : E1) = 0 from by
    ext i; fin_cases i; simp] at h1
  rw [h1, ProbabilityTheory.gaussianPDFReal_def]
  simp only [sub_zero, NNReal.coe_one, mul_one, div_eq_inv_mul]

/-- Measurability of the normalized signed empirical average `wYbar N`. -/
lemma measurable_wYbar (N : ℕ) :
    let _ : MeasurableSpace (Fin 2) := ⊤
    Measurable (wYbar N) := by
  let _ : MeasurableSpace (Fin 2) := ⊤
  have _ : MeasurableSingletonClass (Fin 2) := ⟨fun _ ↦ trivial⟩
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)
  have h_ctx : Measurable fun ω : ℕ → E1 × Fin 2 ↦ (wCtx (ω i).2).ofLp 0 := by
    rw [show (fun ω : ℕ → E1 × Fin 2 ↦ (wCtx (ω i).2).ofLp 0) =
      fun ω ↦ ∑ h : Fin 2, if (ω i).2 = h then (wCtx h).ofLp 0 else 0 from by ext ω; simp]
    exact Finset.measurable_sum Finset.univ fun h _ ↦ Measurable.ite
      ((measurableSet_singleton h).preimage (measurable_snd.comp (measurable_pi_apply i)))
      measurable_const measurable_const
  exact h_ctx.mul (p0.continuous.measurable.comp (measurable_fst.comp (measurable_pi_apply i)))

/-- Measurability of the truncated empirical average estimator `wThetaHat N`. -/
lemma measurable_wThetaHat (N : ℕ) :
    let _ : MeasurableSpace (Fin 2) := ⊤
    Measurable (wThetaHat N) := by
  let _ : MeasurableSpace (Fin 2) := ⊤
  exact e1.measurable.comp (measurable_const.max (measurable_const.min (measurable_wYbar N)))

end WitnessModelDefs

/-! ### 2. Markov, Consistency, Identifiability, SOC Bellman, and Fisher Matrix -/

section WitnessCoreProperties

/-- Verification of Markov ergodicity, stationary distribution, density regularity, prior
density, consistency, and identifiability assumptions for the 2-regime Gaussian witness. -/
lemma w_markov_and_prior (p : EuclideanSpace ℝ (Fin 1) → ℝ) (hp_meas : Measurable p)
    (hp_mem : ∀ θ ∈ wTheta, p θ = 1 / 4) (hp_nonneg : ∀ θ, 0 ≤ p θ) :
    IsMarkovTransition wVarpi ∧ wVarpi.IsIrreducible ∧ IsAperiodicTransition wVarpi ∧
      IsStationaryDist wVarpi wNu ∧ IsCondDensity Set.univ wQ ∧
      IsParamDensityFamily Set.univ wTheta wF ∧ IsPriorDensity wTheta p ∧ IsCompact wTheta ∧
      ConsistencyAssumptions Set.univ wTheta wQ wF wVarpi p ∧
      SpecAndIdentAssumptions Set.univ wTheta wQ wF 0 := by
  have hw : IsMarkovTransition wVarpi := ⟨fun h h' ↦ by fin_cases h <;> fin_cases h' <;>
    norm_num [wVarpi], fun h ↦ by fin_cases h <;> simp [Fin.sum_univ_two, wVarpi] <;> norm_num⟩
  have hIrr : wVarpi.IsIrreducible := (Matrix.isIrreducible_iff_exists_pow_pos hw.1).mpr
    fun h h' ↦ ⟨1, zero_lt_one, by fin_cases h <;> fin_cases h' <;> norm_num [wVarpi, pow_one]⟩
  have hAp : IsAperiodicTransition wVarpi := fun h ↦ ⟨1, fun k hk ↦ by
    have hall : ∀ m : ℕ, 1 ≤ m → ∀ a b : Fin 2, 0 < (wVarpi ^ m) a b := fun m hm ↦ by
      induction m, hm using Nat.le_induction with
      | base => intro a b; fin_cases a <;> fin_cases b <;> norm_num [wVarpi, pow_one]
      | succ m hm ih =>
        intro a b; rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
        have h1 := ih a 0; have h2 : 0 < wVarpi 0 b := by fin_cases b <;> norm_num [wVarpi]
        have h3 := ih a 1; have h4 : 0 < wVarpi 1 b := by fin_cases b <;> norm_num [wVarpi]
        positivity
    exact hall k hk h h⟩
  have hnu : IsStationaryDist wVarpi wNu := ⟨fun _ ↦ by norm_num [wNu], by simp [wNu],
    fun h' ↦ by fin_cases h' <;> simp [Fin.sum_univ_two, wVarpi, wNu] <;> norm_num⟩
  have hf_fam : IsParamDensityFamily Set.univ wTheta wF := by
    refine ⟨fun h θ ↦ ?_, fun h θ ξ ↦ ?_, fun h θ _ ↦ ?_⟩
    · change Measurable fun ξ ↦ wF h θ ξ; simp_rw [wF_eq_gaussianPDFReal]
      exact (ProbabilityTheory.measurable_gaussianPDFReal _ 1).comp p0.continuous.measurable
    · rw [wF_eq_gaussianPDFReal]; exact ProbabilityTheory.gaussianPDFReal_nonneg _ 1 _
    · rw [Measure.restrict_univ, show (fun ξ : E1 ↦ wF h θ ξ) = fun ξ ↦
          ProbabilityTheory.gaussianPDFReal ((wCtx h).ofLp 0 * θ.ofLp 0) 1 (e1.symm ξ) from
        funext (wF_eq_gaussianPDFReal h θ), volume_preserving_e1.symm.integral_comp'
          (g := ProbabilityTheory.gaussianPDFReal ((wCtx h).ofLp 0 * θ.ofLp 0) 1)]
      exact ProbabilityTheory.integral_gaussianPDFReal_eq_one _ one_ne_zero
  have hq : IsCondDensity Set.univ wQ :=
    ⟨fun h ↦ hf_fam.1 h 0, fun h ξ ↦ hf_fam.2.1 h 0 ξ, fun h ↦ hf_fam.2.2 h 0 (by simp [wTheta])⟩
  let h_homeo : E1 ≃ₜ ℝ :=
    { toFun := e1.symm, invFun := e1, left_inv := e1.right_inv, right_inv := e1.left_inv,
      continuous_toFun := p0.continuous,
      continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id) }
  have hTheta_compact : IsCompact wTheta := by
    rw [show wTheta = h_homeo ⁻¹' Set.Icc (-2 : ℝ) 2 from rfl, h_homeo.isCompact_preimage]
    exact isCompact_Icc
  have hthetaStar_int : (0 : E1) ∈ interior wTheta := by
    rw [show wTheta = h_homeo ⁻¹' Set.Icc (-2 : ℝ) 2 from rfl, ← h_homeo.preimage_interior,
      Set.mem_preimage, interior_Icc]
    change (-2 : ℝ) < (0 : E1).ofLp 0 ∧ (0 : E1).ofLp 0 < 2; simp
  have hp : IsPriorDensity wTheta p := by
    refine ⟨hp_meas, hp_nonneg, ?_⟩
    rw [setIntegral_congr_fun hTheta_compact.measurableSet hp_mem, setIntegral_const, smul_eq_mul,
      Measure.real_def, show wTheta = (⇑e1.symm) ⁻¹' Set.Icc (-2 : ℝ) 2 from rfl,
      (volume_preserving_e1.symm).measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc]
    norm_num
  have hf_cont_theta : ∀ h, ∀ ξ ∈ (Set.univ : Set E1), ContinuousOn (fun θ ↦ wF h θ ξ) wTheta :=
    fun h ξ _ ↦ by
      simp_rw [wF_eq_gaussianPDFReal, ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one,
        mul_one]
      have hc : Continuous (fun θ : E1 ↦ ξ.ofLp 0 - (wCtx h).ofLp 0 * θ.ofLp 0) :=
        continuous_const.sub (continuous_const.mul p0.continuous)
      exact (continuous_const.mul
        (Real.continuous_exp.comp (((hc.pow 2).neg).div_const 2))).continuousOn
  let c0 : ℝ := |Real.log (Real.sqrt (2 * Real.pi))⁻¹|
  let M : E1 → ℝ := fun ξ ↦ c0 + (‖ξ‖ + 2) ^ 2 / 2
  have hM_dom : ∀ h, ∀ ξ ∈ (Set.univ : Set E1), ∀ θ ∈ wTheta, |Real.log (wF h θ ξ)| ≤ M ξ :=
    fun h ξ _ θ hθ ↦ by
      rw [wF_eq_gaussianPDFReal, ProbabilityTheory.gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, neg_div]
      rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg _),
        ← sq_abs (ξ.ofLp 0 - (wCtx h).ofLp 0 * θ.ofLp 0)]
      refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ 0)
          ?_)) 2) (by norm_num)
      rw [abs_mul]
      exact (mul_le_mul (by fin_cases h <;> simp [wCtx] : |(wCtx h).ofLp 0| ≤ 1)
        (abs_le.mpr (Set.mem_Icc.mp hθ)) (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)
  have hM_int : ∀ h, IntegrableOn (fun ξ ↦ M ξ * wQ h ξ) Set.univ := fun h ↦ by
    rw [integrableOn_univ, show (fun ξ : E1 ↦ M ξ * wQ h ξ) = fun ξ ↦
        (c0 + 2 + 2 * ‖ξ‖ + (1 / 2 : ℝ) * ‖ξ‖ ^ 2) *
          TauCeti.Probability.multivariateGaussianPDFReal 0 1 ξ from by
      ext ξ; have hq1 : wQ h ξ = TauCeti.Probability.multivariateGaussianPDFReal 0 1 ξ := by
        rw [wQ_eq_gaussianPDFReal, stdGaussianPDF_eq_exp_div, ProbabilityTheory.gaussianPDFReal_def]
        simp [sub_zero, div_eq_inv_mul]
      dsimp only [M]; rw [hq1]; ring]
    refine (integrable_one_add_sq_mul_stdGaussian.const_mul (c0 + 4)).mono'
      (((continuous_const.add (continuous_const.mul continuous_norm)).add
        (continuous_const.mul (continuous_norm.pow 2))).aestronglyMeasurable.mul
        (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 1).aestronglyMeasurable)
      (ae_of_all _ fun ξ ↦ ?_)
    have hc0 : 0 ≤ c0 := abs_nonneg _
    have h_nn := TauCeti.Probability.multivariateGaussianPDFReal_nonneg (0 : E1) 1 ξ
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) h_nn)]
    have hpoly : c0 + 2 + 2 * ‖ξ‖ + (1 / 2 : ℝ) * ‖ξ‖ ^ 2 ≤ (c0 + 4) * (1 + ‖ξ‖ ^ 2) := by
      nlinarith [sq_nonneg (‖ξ‖ - 1), mul_nonneg hc0 (sq_nonneg ‖ξ‖)]
    exact (mul_le_mul_of_nonneg_right hpoly h_nn).trans_eq (by ring)
  have h_cons : ConsistencyAssumptions Set.univ wTheta wQ wF wVarpi p :=
    ⟨(convex_Icc (-2 : ℝ) 2).linear_preimage p0.toLinearMap, hTheta_compact, ⟨0, hthetaStar_int⟩,
      ⟨1 / 4, 1 / 4, by norm_num, le_rfl, fun θ hθ ↦ ⟨(hp_mem θ hθ).ge, (hp_mem θ hθ).le⟩⟩,
      fun h _ θ _ ξ ↦ TauCeti.Probability.multivariateGaussianPDFReal_pos
        Matrix.PosDef.one.det_pos _ _,
      hf_cont_theta, hIrr, hAp, ⟨fun _ ↦ M, hM_int, fun h ↦ hM_dom h⟩⟩
  have h_spec : SpecAndIdentAssumptions Set.univ wTheta wQ wF 0 := by
    refine ⟨hthetaStar_int, fun _ _ _ ↦ rfl,
      isIdentifiableAt_of_pointwise_of_continuousOn (by simp)
        (fun h θ _ ↦ Continuous.continuousOn (by
          change Continuous fun ξ ↦ wF h θ ξ
          simp_rw [wF_eq_gaussianPDFReal, ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one,
            mul_one]
          have hd : Continuous (fun ξ : E1 ↦ ξ.ofLp 0 - (wCtx h).ofLp 0 * θ.ofLp 0) :=
            p0.continuous.sub continuous_const
          exact continuous_const.mul (Real.continuous_exp.comp (((hd.pow 2).neg).div_const 2))))
        (by simp [wTheta]) fun θ' _ h_eq ↦ ?_⟩
    have h0 := h_eq 1 0 (Set.mem_univ _)
    rw [wF_eq_gaussianPDFReal, wF_eq_gaussianPDFReal, ProbabilityTheory.gaussianPDFReal_def,
      ProbabilityTheory.gaussianPDFReal_def] at h0
    have harg := Real.exp_injective (mul_left_cancel₀ (by positivity :
      (0 : ℝ) < (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹).ne' h0)
    simp only [PiLp.zero_apply, zero_sub, wCtx, one_ne_zero, ↓reduceIte, one_mul, mul_zero,
      sub_zero, neg_sq, zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, NNReal.coe_one,
      mul_one, neg_div] at harg
    have h0_eq : θ'.ofLp 0 = 0 := sq_eq_zero_iff.mp (by linarith)
    ext i; fin_cases i; exact h0_eq
  exact ⟨hw, hIrr, hAp, hnu, hq, hf_fam, hp, hTheta_compact, h_cons, h_spec⟩

private lemma w_cost_abs_le (x u ξ : E1) : |wC x u ξ| ≤ 3 / 2 := by
  have h1 : 0 ≤ (u.ofLp 0 - 1) ^ 2 / (1 + (u.ofLp 0 - 1) ^ 2) := by positivity
  have h2 : (u.ofLp 0 - 1) ^ 2 / (1 + (u.ofLp 0 - 1) ^ 2) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [sq_nonneg (u.ofLp 0 - 1)])
  have h3 := Real.abs_sin_le_one (ξ.ofLp 0)
  have h4 := abs_add_le ((u.ofLp 0 - 1) ^ 2 / (1 + (u.ofLp 0 - 1) ^ 2))
    ((1 / 2 : ℝ) * Real.sin (ξ.ofLp 0))
  rw [abs_of_nonneg h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h4
  dsimp only [wC]; linarith

/-- Explicit formula for the score vector $\nabla_\theta \log f(\xi \mid h, \theta)$ of the
2-regime linear-Gaussian witness. -/
lemma w_scoreVec_eq (h : Fin 2) (θ ξ : EuclideanSpace ℝ (Fin 1)) :
    scoreVec wF h θ ξ =
      WithLp.toLp 2 fun _ : Fin 1 ↦ (wCtx h).ofLp 0 * (ξ.ofLp 0 - (wCtx h).ofLp 0 * θ.ofLp 0) := by
  have h_eq : (fun θ' : E1 ↦ Real.log (wF h θ' ξ)) = fun θ' ↦
      Real.log (Real.sqrt (2 * Real.pi))⁻¹ - (ξ.ofLp 0 -
        (wCtx h).ofLp 0 * θ'.ofLp 0) ^ 2 * 2⁻¹ := by
    ext θ'; rw [wF_eq_gaussianPDFReal, ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, neg_div]
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]; ring
  have h_sq := (((((p0.hasFDerivAt (x := θ)).const_mul ((wCtx h).ofLp 0)).const_sub
    (ξ.ofLp 0)).pow 2).mul_const (2⁻¹ : ℝ)).const_sub (Real.log (Real.sqrt (2 * Real.pi))⁻¹)
  have h_deriv : HasFDerivAt (fun θ' : E1 ↦ Real.log (wF h θ' ξ)) (innerSL ℝ (WithLp.toLp 2
      fun _ : Fin 1 ↦ (wCtx h).ofLp 0 * (ξ.ofLp 0 - (wCtx h).ofLp 0 * θ.ofLp 0))) θ := by
    rw [h_eq]; refine h_sq.congr_fderiv ?_; ext δ
    have hp0 : ∀ v : E1, p0 v = v.ofLp 0 := fun _ ↦ rfl
    simp only [neg_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Nat.add_one_sub_one, pow_one,
      nsmul_eq_mul, Nat.cast_ofNat, hp0]; ring
  rw [scoreVec_def, h_deriv.hasGradientAt.gradient]
  exact (InnerProductSpace.toDual ℝ E1).symm_apply_apply _

private lemma w_bellman_action_sep (hF : ∀ x ∈ (Set.univ : Set E1),
      ∀ u ∈ (Set.univ : Set E1), ∀ ξ ∈ (Set.univ : Set E1), wDyn x u ξ ∈ Set.univ)
    (hw : IsMarkovTransition wVarpi) (hq : IsCondDensity Set.univ wQ)
    (V : BoundedContextFun U1 (Fin 2)) (x u : U1) (h : Fin 2) :
    bellmanActionVal (Xi := Set.univ) wC wDyn hF wVarpi wQ (1 / 2) V x h u =
      ((u.1.ofLp 0 - 1) ^ 2 / (1 + (u.1.ofLp 0 - 1) ^ 2)) + ∫ ξ : E1,
        ((1 / 2 : ℝ) * Real.sin (ξ.ofLp 0) + (1 / 2 : ℝ) * ∑ h' : Fin 2,
          wVarpi h h' * V.1 (DiscreteSpace.mk (⟨0, Set.mem_univ _⟩, h'))) * wQ h ξ := by
  let α : ℝ := (u.1.ofLp 0 - 1) ^ 2 / (1 + (u.1.ofLp 0 - 1) ^ 2)
  let R : E1 → ℝ := fun ξ ↦ (1 / 2 : ℝ) * Real.sin (ξ.ofLp 0) +
    (1 / 2 : ℝ) * ∑ h' : Fin 2, wVarpi h h' * V.1 (DiscreteSpace.mk (⟨0, Set.mem_univ _⟩, h'))
  have hq_int : Integrable (wQ h) volume := by
    have := integrable_of_integral_eq_one (hq.2.2 h); rwa [Measure.restrict_univ] at this
  have hR_int : Integrable (fun ξ ↦ R ξ * wQ h ξ) volume := by
    have hsum : |∑ h' : Fin 2, wVarpi h h' * V.1 (DiscreteSpace.mk (⟨0, Set.mem_univ _⟩, h'))| ≤
        ‖V.1‖ := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ h' : Fin 2, |wVarpi h h' * V.1 (DiscreteSpace.mk (⟨0, Set.mem_univ _⟩, h'))|
          ≤ ∑ h' : Fin 2, wVarpi h h' * ‖V.1‖ := Finset.sum_le_sum fun h' _ ↦ by
            rw [abs_mul, abs_of_nonneg (hw.1 h h'), ← Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm V.1 _)
              (hw.1 h h')
        _ = ‖V.1‖ := by rw [← Finset.sum_mul, hw.2 h, one_mul]
    have hm : Measurable R :=
      (measurable_const.mul (Real.continuous_sin.measurable.comp p0.continuous.measurable)).add
        measurable_const
    refine (hq_int.norm.const_mul (1 / 2 + (1 / 2) * ‖V.1‖)).mono'
      (hm.mul (hq.1 h)).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hq.2.1 h ξ)]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (hq.2.1 h ξ)
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      nlinarith [Real.abs_sin_le_one (ξ.ofLp 0)]
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left hsum (by norm_num)
  have hsplit : (fun ξ ↦ stageContinuation (Xi := Set.univ) wC wDyn hF wVarpi (1 / 2) V x h u ξ *
      wQ h ξ) = fun ξ ↦ α * wQ h ξ + R ξ * wQ h ξ := by
    ext ξ; simp only [stageContinuation_def, nextState_of_mem hF x u (Set.mem_univ ξ), wC, wDyn,
      α, R]; ring
  rw [bellmanActionVal_def, Measure.restrict_univ, hsplit, integral_add (hq_int.const_mul α) hR_int,
    integral_const_mul, show ∫ ξ, wQ h ξ = 1 from by simpa [Measure.restrict_univ] using hq.2.2 h,
    mul_one]

/-- Integrable dominating envelope for `‖scoreVec wF h θ ξ‖ ^ 2 * wF h θ ξ` on the closed
ball `Metric.closedBall 0 (1 / 2)`. -/
lemma w_score_sq_dom_closedBall :
    ∃ g : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ, (∀ h, IntegrableOn (g h) Set.univ volume) ∧
      ∀ h, ∀ ξ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))),
        ∀ θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2),
          ‖scoreVec wF h θ ξ‖ ^ 2 * wF h θ ξ ≤ g h ξ := by
  let g_dom : Fin 2 → E1 → ℝ := fun _ ξ ↦ 2 * Real.exp (1 / 4) *
    (Real.sqrt (2 * Real.pi))⁻¹ * (1 + (ξ.ofLp 0) ^ 2) * Real.exp (-(ξ.ofLp 0) ^ 2 / 4)
  refine ⟨g_dom, fun _ ↦ ?_, fun h ξ _ θ hθ ↦ ?_⟩
  · have h_int_2 : Integrable (fun r : ℝ ↦ (1 + r ^ 2) *
        ProbabilityTheory.gaussianPDFReal 0 (2 : ℝ≥0) r) volume := by
      have h_id : Integrable (fun r : ℝ ↦ (1 : ℝ) + r ^ 2)
          (ProbabilityTheory.gaussianReal 0 (2 : ℝ≥0)) :=
        (integrable_const 1).add (by simpa [id] using (ProbabilityTheory.IsGaussian.memLp_two_id
          (μ := ProbabilityTheory.gaussianReal 0 (2 : ℝ≥0))).norm.integrable_sq)
      rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 (by norm_num),
        integrable_withDensity_iff (ProbabilityTheory.measurable_gaussianPDF 0 (2 : ℝ≥0))
          (ae_of_all _ fun r ↦ by
            rw [ProbabilityTheory.gaussianPDF_def]; exact ENNReal.ofReal_lt_top)] at h_id
      exact h_id.congr (ae_of_all _ fun r ↦ by
        simp [ProbabilityTheory.gaussianPDF_def,
          ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 (2 : ℝ≥0) r)])
    have h_eq : (fun r : ℝ ↦ 2 * Real.exp (1 / 4) * (Real.sqrt (2 * Real.pi))⁻¹ *
        (1 + r ^ 2) * Real.exp (-r ^ 2 / 4)) = fun r ↦ (2 * Real.exp (1 / 4) * Real.sqrt 2) *
        ((1 + r ^ 2) * ProbabilityTheory.gaussianPDFReal 0 (2 : ℝ≥0) r) := by
      ext r; rw [ProbabilityTheory.gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_ofNat]
      rw [show Real.sqrt (2 * Real.pi * 2) = Real.sqrt (2 * Real.pi) * Real.sqrt 2 by
        rw [← Real.sqrt_mul (by positivity)], mul_inv]
      field_simp [(by positivity : (0 : ℝ) < Real.sqrt (2 * Real.pi)).ne',
        (by positivity : (0 : ℝ) < Real.sqrt 2).ne']
      congr 1; ring_nf
    rw [integrableOn_univ]
    exact (volume_preserving_e1.symm.integrable_comp_emb e1.symm.measurableEmbedding).mpr
      ((h_int_2.const_mul (2 * Real.exp (1 / 4) * Real.sqrt 2)).congr
        (ae_of_all _ fun r ↦ (congrFun h_eq r).symm))
  · have hθ_norm : |θ.ofLp 0| ≤ 1 / 2 :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le θ 0 : |θ.ofLp 0| ≤ ‖θ‖).trans
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hθ)
    have hm_le : |(wCtx h).ofLp 0 * θ.ofLp 0| ≤ 1 / 2 := by
      rw [abs_mul]; exact (mul_le_mul (by fin_cases h <;> simp [wCtx] : |(wCtx h).ofLp 0| ≤ 1)
        hθ_norm (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hm2 : ((wCtx h).ofLp 0 * θ.ofLp 0) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hm_le]
    have hsc : ‖scoreVec wF h θ ξ‖ ^ 2 ≤ 2 * (1 + (ξ.ofLp 0) ^ 2) := by
      rw [w_scoreVec_eq, EuclideanSpace.real_norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, PiLp.toLp_apply, mul_pow, wCtx_sq, one_mul]
      nlinarith [sq_nonneg (ξ.ofLp 0 + (wCtx h).ofLp 0 * θ.ofLp 0)]
    have hdens : wF h θ ξ ≤ Real.exp (1 / 4) * (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(ξ.ofLp 0) ^ 2 / 4) := by
      rw [wF_eq_gaussianPDFReal, ProbabilityTheory.gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, neg_div]
      have hq : (ξ.ofLp 0) ^ 2 / 4 - 1 / 4 ≤ (ξ.ofLp 0 - (wCtx h).ofLp 0 * θ.ofLp 0) ^ 2 / 2 := by
        nlinarith [sq_nonneg (ξ.ofLp 0 / 2 - (wCtx h).ofLp 0 * θ.ofLp 0)]
      calc (Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-((ξ.ofLp 0 - (wCtx h).ofLp 0 * θ.ofLp 0) ^ 2 / 2))
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (1 / 4 + -(ξ.ofLp 0) ^ 2 / 4) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
        _ = _ := by rw [Real.exp_add]; ring
    exact (mul_le_mul hsc hdens (by rw [wF_eq_gaussianPDFReal]; exact
      ProbabilityTheory.gaussianPDFReal_nonneg _ 1 _) (by positivity)).trans_eq
      (by dsimp only [g_dom]; ring)

private lemma w_bellman_and_bvm (p : E1 → ℝ) (hp_meas : Measurable p)
    (hp_mem : ∀ θ ∈ wTheta, p θ = 1 / 4) (hp_nonneg : ∀ θ, 0 ≤ p θ) :
    Measurable (fun p : E1 × E1 × E1 ↦ wC p.1 p.2.1 p.2.2) ∧
      Measurable (fun p : E1 × E1 × E1 ↦ wDyn p.1 p.2.1 p.2.2) ∧
      (∀ h : Fin 2, Measurable (Function.uncurry (wF h))) ∧
      (∀ h : Fin 2, Measurable fun x : U1 ↦ (wPiStar x h).1) ∧
      (∀ h, ∀ ξ ∈ (Set.univ : Set E1), ∀ θ, 0 < wF h θ ξ) ∧
      ∃ (hF : ∀ x ∈ (Set.univ : Set E1), ∀ u ∈ (Set.univ : Set E1),
          ∀ ξ ∈ (Set.univ : Set E1), wDyn x u ξ ∈ Set.univ)
        (hw : IsMarkovTransition wVarpi) (hq : IsCondDensity Set.univ wQ)
        (hf : IsParamDensityFamily Set.univ wTheta wF)
        (hc_meas : ∀ x u, Measurable fun ξ ↦ wC x u ξ)
        (hF_meas : ∀ x u, Measurable fun ξ ↦ wDyn x u ξ)
        (hU : (Set.univ : Set E1).Nonempty)
        (hT_meas : ∀ V : BoundedContextFun U1 (Fin 2), ∀ h : Fin 2, Measurable fun x : U1 ↦
          ⨅ u : U1, bellmanActionVal (Xi := Set.univ) wC wDyn hF wVarpi wQ (1 / 2) V x h u),
        let VStar := optValue wC wDyn hF MeasurableSet.univ wVarpi hw wQ hq (1 / 2) (3 / 2)
          (by norm_num) (by norm_num) (fun x _ u _ ξ _ ↦ w_cost_abs_le x u ξ)
          hc_meas hF_meas hU hT_meas
        (∀ x h, bellmanActionVal (Xi := Set.univ) wC wDyn hF wVarpi wQ (1 / 2) VStar x h
            (wPiStar x h) = ⨅ u : U1,
          bellmanActionVal (Xi := Set.univ) wC wDyn hF wVarpi wQ (1 / 2) VStar x h u) ∧
        Nonempty (BvMAssumptions Set.univ wTheta wC wDyn hF wQ wF hw (1 / 2) VStar wPiStar 0) := by
  obtain ⟨hw, _, _, _, hq, hf, _, _, _, _⟩ := w_markov_and_prior p hp_meas hp_mem hp_nonneg
  have hc_joint : Measurable (fun p : E1 × E1 × E1 ↦ wC p.1 p.2.1 p.2.2) := by
    have h1 : Measurable fun p : E1 × E1 × E1 ↦ p.2.1.ofLp 0 - 1 :=
      (p0.continuous.comp (continuous_fst.comp continuous_snd)).measurable.sub measurable_const
    exact ((h1.pow_const 2).div (measurable_const.add (h1.pow_const 2))).add
      (measurable_const.mul (Real.continuous_sin.measurable.comp
        (p0.continuous.comp (continuous_snd.comp continuous_snd)).measurable))
  have hf_joint : ∀ h : Fin 2, Measurable (Function.uncurry (wF h)) := fun h ↦ by
    rw [show Function.uncurry (wF h) = fun q_p ↦
        ProbabilityTheory.gaussianPDFReal ((wCtx h).ofLp 0 * q_p.1.ofLp 0) 1 ((q_p.2).ofLp 0) from
      funext fun q_p ↦ wF_eq_gaussianPDFReal h q_p.1 q_p.2]
    simp_rw [ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one, mul_one]
    have hm : Continuous (fun q_p : E1 × E1 ↦ (q_p.2).ofLp 0 - (wCtx h).ofLp 0 * q_p.1.ofLp 0) :=
      (p0.continuous.comp continuous_snd).sub
        (continuous_const.mul (p0.continuous.comp continuous_fst))
    exact (continuous_const.mul
      (Real.continuous_exp.comp (((hm.pow 2).neg).div_const 2))).measurable
  have hF : ∀ x ∈ (Set.univ : Set E1), ∀ u ∈ (Set.univ : Set E1),
      ∀ ξ ∈ (Set.univ : Set E1), wDyn x u ξ ∈ Set.univ := fun _ _ _ _ _ _ ↦ Set.mem_univ _
  have hc_meas : ∀ x u, Measurable fun ξ ↦ wC x u ξ := fun _ _ ↦ measurable_const.add
    (measurable_const.mul (Real.continuous_sin.measurable.comp p0.continuous.measurable))
  have hU : (Set.univ : Set E1).Nonempty := ⟨0, Set.mem_univ _⟩
  have h_inf_eq : ∀ V (x : U1) h,
      (⨅ u : U1, bellmanActionVal (Xi := Set.univ) wC wDyn hF wVarpi wQ (1 / 2) V x h u) =
      ∫ ξ : E1, ((1 / 2 : ℝ) * Real.sin (ξ.ofLp 0) + (1 / 2 : ℝ) * ∑ h' : Fin 2,
        wVarpi h h' * V.1 (DiscreteSpace.mk (⟨0, Set.mem_univ _⟩, h'))) * wQ h ξ := fun V x h ↦ by
    have _ : Nonempty U1 := ⟨⟨0, Set.mem_univ _⟩⟩
    let K := ∫ ξ : E1, ((1 / 2 : ℝ) * Real.sin (ξ.ofLp 0) + (1 / 2 : ℝ) * ∑ h' : Fin 2,
      wVarpi h h' * V.1 (DiscreteSpace.mk (⟨0, Set.mem_univ _⟩, h'))) * wQ h ξ
    have h_ge : ∀ u, K ≤ bellmanActionVal (Xi := Set.univ) wC wDyn hF wVarpi wQ (1 / 2) V x h u :=
      fun u ↦ by
        rw [w_bellman_action_sep hF hw hq V x u h]; exact le_add_of_nonneg_left (by positivity)
    have h_att : bellmanActionVal (Xi := Set.univ) wC wDyn hF wVarpi wQ (1 / 2) V x h
        (wPiStar x h) = K := by
      rw [w_bellman_action_sep hF hw hq V x (wPiStar x h) h]; simp [wPiStar, K]
    exact le_antisymm ((ciInf_le ⟨K, fun _ ⟨u, hu⟩ ↦ hu ▸ h_ge u⟩ (wPiStar x h)).trans_eq h_att)
      (le_ciInf h_ge)
  have hT_meas : ∀ V h, Measurable fun x : U1 ↦
      ⨅ u : U1, bellmanActionVal (Xi := Set.univ) wC wDyn hF wVarpi wQ (1 / 2) V x h u :=
    fun V h ↦ by simp_rw [h_inf_eq V _ h]; exact measurable_const
  let VStar := optValue wC wDyn hF MeasurableSet.univ wVarpi hw wQ hq (1 / 2) (3 / 2)
    (by norm_num) (by norm_num) (fun x _ u _ ξ _ ↦ w_cost_abs_le x u ξ)
    hc_meas (fun _ _ ↦ measurable_const) hU hT_meas
  have hpiStar : ∀ x h, bellmanActionVal (Xi := Set.univ) wC wDyn hF wVarpi wQ (1 / 2) VStar x h
      (wPiStar x h) = ⨅ u, bellmanActionVal (Xi := Set.univ) wC wDyn hF wVarpi wQ (1 / 2)
        VStar x h u := fun x h ↦ by
    rw [w_bellman_action_sep hF hw hq VStar x (wPiStar x h) h, h_inf_eq]; simp [wPiStar]
  have hball : Metric.ball (0 : E1) 1 ⊆ wTheta := fun θ hθ ↦ by
    have h_abs := abs_le.mp ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le θ 0 :
      |θ.ofLp 0| ≤ ‖θ‖).trans (by simpa [Metric.mem_ball, dist_zero_right] using hθ : ‖θ‖ < 1).le)
    exact Set.mem_Icc.mpr ⟨le_trans (by norm_num) h_abs.1, le_trans h_abs.2 (by norm_num)⟩
  have hcont : ∀ h, ∀ ξ ∈ (Set.univ : Set E1),
    ContDiffOn ℝ 1 (fun θ ↦ wF h θ ξ) (Metric.ball 0 1) :=
    fun h ξ _ ↦ by
      simp_rw [wF_eq_gaussianPDFReal, ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one,
        mul_one]
      exact (contDiff_const.mul (Real.contDiff_exp.comp
        ((((contDiff_const.sub (contDiff_const.mul p0.contDiff)).pow 2).neg).div_const 2)))
        |>.contDiffOn
  have h_uniq : ∀ pi' : U1 → Fin 2 → U1, (∀ x h, bellmanActionVal (Xi := Set.univ) wC wDyn hF
      wVarpi wQ (1 / 2) VStar x h (pi' x h) =
      ⨅ u, bellmanActionVal (Xi := Set.univ) wC wDyn hF wVarpi wQ (1 / 2) VStar x h u) →
      pi' = wPiStar := fun pi' hpi' ↦ by
    funext x h; have h1 := hpi' x h
    rw [w_bellman_action_sep hF hw hq VStar x (pi' x h) h, h_inf_eq] at h1
    have hsq0 : ((pi' x h).1.ofLp 0 - 1) ^ 2 = 0 :=
      (div_eq_zero_iff.mp (by linarith :
        ((pi' x h).1.ofLp 0 - 1) ^ 2 / (1 + ((pi' x h).1.ofLp 0 - 1) ^ 2) = 0)).resolve_right
        (by positivity)
    apply Subtype.ext; ext i; fin_cases i; exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  exact ⟨hc_joint, measurable_const, hf_joint, fun _ ↦ measurable_const,
    fun h ξ _ θ ↦ TauCeti.Probability.multivariateGaussianPDFReal_pos Matrix.PosDef.one.det_pos _ _,
    hF, hw, hq, hf, hc_meas, fun _ _ ↦ measurable_const, hU, hT_meas, hpiStar,
    ⟨{ eps := 1, eps_pos := zero_lt_one, ball_subset := hball, contDiff_density := hcont,
         score_sq_density_dom := w_score_sq_dom_closedBall, unique_opt_policy := h_uniq }⟩⟩

/-- The Fisher information matrix at $\theta^* = 0$ equals the $1 \times 1$ identity matrix. -/
lemma w_fisher_eq_one :
    fisherMatrix Set.univ wF wNu 0 = 1 ∧ IsUnit (fisherMatrix Set.univ wF wNu 0).det := by
  have hcond : ∀ h : Fin 2, condFisherMatrix Set.univ wF 0 h = 1 := fun h ↦ by
    ext i j; fin_cases i; fin_cases j
    simp only [condFisherMatrix_def, Matrix.of_apply, Matrix.one_apply_eq, Measure.restrict_univ,
      w_scoreVec_eq, PiLp.toLp_apply, PiLp.zero_apply, mul_zero, sub_zero]
    rw [show (fun ξ : E1 ↦ ((wCtx h).ofLp 0 * ξ.ofLp 0) * ((wCtx h).ofLp 0 * ξ.ofLp 0) *
        wF h 0 ξ) = fun ξ ↦ wQ h ξ • (ξ.ofLp 0 ^ 2) from funext fun ξ ↦ by
      change _ * _ * wQ h ξ = wQ h ξ * ξ.ofLp 0 ^ 2
      rw [show ((wCtx h).ofLp 0 * ξ.ofLp 0) * ((wCtx h).ofLp 0 * ξ.ofLp 0) * wQ h ξ =
        ((wCtx h).ofLp 0 ^ 2) * (wQ h ξ * ξ.ofLp 0 ^ 2) by ring, wCtx_sq h, one_mul],
      wQ_integral_eq h (fun r ↦ r ^ 2)]
    have hvar := ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := 1)
    rw [ProbabilityTheory.variance_eq_integral aemeasurable_id] at hvar
    simpa only [id_eq, ProbabilityTheory.integral_id_gaussianReal, sub_zero,
      NNReal.coe_one] using hvar
  have hfish : fisherMatrix Set.univ wF wNu 0 = 1 := by
    simp only [fisherMatrix_def, hcond, Fin.sum_univ_two, wNu]
    ext i j; fin_cases i; fin_cases j; norm_num
  exact ⟨hfish, by rw [hfish, Matrix.det_one]; exact isUnit_one⟩

end WitnessCoreProperties

/-! ### 3. Exact Law, Chernoff Tail Bound, CLT, and Local $L^1$ BvM -/

section WitnessBvMProofs

private lemma sum_contextCylinderWeight_eq_one (hw : IsMarkovTransition wVarpi)
    (hf : IsParamDensityFamily Set.univ wTheta wF) (eta₁ : Fin 2) (T : ℕ) :
    ∑ eta : Fin (T + 1) → Fin 2, contextCylinderWeight wVarpi eta₁ T eta = 1 := by
  let _ : MeasurableSpace (Fin 2) := ⊤
  have _ : IsProbabilityMeasure (paramProcessLaw Set.univ wF hw eta₁ 0) :=
    isProbabilityMeasure_paramProcessLaw hf hw eta₁ (by simp [wTheta])
  have h := integral_finiteHorizon_paramProcessLaw (E := ℝ) MeasurableSet.univ hf hw eta₁
    (θ := (0 : E1)) (by simp [wTheta]) T
    (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ measurable_const) ⟨1, fun _ _ _ ↦ by norm_num⟩
  simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
    mul_one, Measure.restrict_univ, ← MeasureTheory.volume_pi,
    MeasureTheory.integral_fintype_prod_volume_eq_prod] at h
  have h1 : ∀ eta : Fin (T + 1) → Fin 2, ∏ t : Fin (T + 1), ∫ r, wF (eta t) 0 r = 1 :=
    fun eta ↦ Finset.prod_eq_one fun t _ ↦ by
      simpa [Measure.restrict_univ] using hf.2.2 (eta t) 0 (by simp [wTheta])
  simp_rw [h1, mul_one] at h; exact h.symm

private lemma charFun_wYbar (hw : IsMarkovTransition wVarpi) (hq : IsCondDensity Set.univ wQ)
    (hf : IsParamDensityFamily Set.univ wTheta wF) (eta₁ : Fin 2)
    {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    let _ : MeasurableSpace (Fin 2) := ⊤
    charFun ((trueProcessLaw Set.univ wQ hw eta₁).map (wYbar N)) t =
      Complex.exp (- ↑((N : ℝ)⁻¹ * t ^ 2) / 2) := by
  obtain ⟨T, rfl⟩ : ∃ T, N = T + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
  let _ : MeasurableSpace (Fin 2) := ⊤
  have _ : IsProbabilityMeasure (trueProcessLaw Set.univ wQ hw eta₁) :=
    isProbabilityMeasure_trueProcessLaw_aux Set.univ hq hw eta₁
  have h_aem0 : AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp (↑t * ↑x * Complex.I))
      ((trueProcessLaw Set.univ wQ hw eta₁).map (wYbar (T + 1))) :=
    (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
      continuous_const)).aestronglyMeasurable
  rw [MeasureTheory.charFun_apply_real, integral_map (measurable_wYbar (T + 1)).aemeasurable h_aem0,
    ← paramProcessLaw_eq_trueProcessLaw (f := wF) (q := wQ) (thetaStar := 0)
      MeasurableSet.univ hw eta₁ (fun _ _ _ ↦ rfl)]
  let Φ : (Fin (T + 1) → E1) → (Fin (T + 1) → Fin 2) → ℂ := fun xi eta ↦
    Complex.exp (↑t * ↑((T + 1 : ℝ)⁻¹ * ∑ i : Fin (T + 1),
      (wCtx (eta i)).ofLp 0 * (xi i).ofLp 0) * Complex.I)
  simp_rw [show ∀ ω : ℕ → E1 × Fin 2,
      Complex.exp (↑t * ↑(wYbar (T + 1) ω) * Complex.I) =
        Φ (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) from fun ω ↦ by
    simp only [Φ, wYbar, ← Fin.sum_univ_eq_sum_range, Nat.cast_add, Nat.cast_one]]
  rw [integral_finiteHorizon_paramProcessLaw (E := ℂ) MeasurableSet.univ hf hw eta₁
    (by simp [wTheta]) T Φ (fun _ ↦ by fun_prop) ⟨1, fun xi eta _ ↦ by
      dsimp only [Φ]; rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]⟩]
  let α : ℝ := t * (T + 1 : ℝ)⁻¹
  have h_fac : ∀ eta : Fin (T + 1) → Fin 2,
      (∫ xi : Fin (T + 1) → E1, (∏ i : Fin (T + 1), wF (eta i) 0 (xi i)) • Φ xi eta
          ∂Measure.pi fun _ ↦ volume.restrict Set.univ) =
        Complex.exp (- ↑(α ^ 2) / 2) ^ (T + 1) := fun eta ↦ by
    have h_rew : (fun xi : Fin (T + 1) → E1 ↦
        (∏ i : Fin (T + 1), wF (eta i) 0 (xi i)) • Φ xi eta) = fun xi ↦ ∏ i : Fin (T + 1),
          ((wQ (eta i) (xi i) : ℂ) *
            Complex.exp (↑(α * (wCtx (eta i)).ofLp 0 * (xi i).ofLp 0) * Complex.I)) := by
      ext xi
      have hexp : (↑t * ↑((T + 1 : ℝ)⁻¹ * ∑ i : Fin (T + 1),
          (wCtx (eta i)).ofLp 0 * (xi i).ofLp 0) * Complex.I : ℂ) =
          ∑ i : Fin (T + 1), ↑(α * (wCtx (eta i)).ofLp 0 * (xi i).ofLp 0) * Complex.I := by
        rw [← Complex.ofReal_mul, Finset.mul_sum, Finset.mul_sum]
        push_cast; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [α]; push_cast; ring
      rw [Complex.real_smul, Complex.ofReal_prod]; dsimp only [Φ, wQ]
      rw [hexp, Complex.exp_sum, Finset.prod_mul_distrib]
    rw [h_rew, Measure.restrict_univ, ← MeasureTheory.volume_pi,
      MeasureTheory.integral_fintype_prod_volume_eq_prod
        (fun i (r : E1) ↦ (wQ (eta i) r : ℂ) *
          Complex.exp (↑(α * (wCtx (eta i)).ofLp 0 * r.ofLp 0) * Complex.I))]
    have h_each : ∀ i : Fin (T + 1), (∫ r : E1, (wQ (eta i) r : ℂ) *
          Complex.exp (↑(α * (wCtx (eta i)).ofLp 0 * r.ofLp 0) * Complex.I)) =
          Complex.exp (- ↑(α ^ 2) / 2) := fun i ↦ by
      rw [show (fun r : E1 ↦ (wQ (eta i) r : ℂ) *
          Complex.exp (↑(α * (wCtx (eta i)).ofLp 0 * r.ofLp 0) * Complex.I)) =
            fun r ↦ wQ (eta i) r •
            Complex.exp (↑(α * (wCtx (eta i)).ofLp 0 * r.ofLp 0) * Complex.I) from
        funext fun r ↦ by rw [Complex.real_smul], wQ_integral_eq (E := ℂ) (eta i)
          (fun u ↦ Complex.exp (↑(α * (wCtx (eta i)).ofLp 0 * u) * Complex.I)),
        show (∫ u : ℝ, Complex.exp (↑(α * (wCtx (eta i)).ofLp 0 * u) * Complex.I)
            ∂ProbabilityTheory.gaussianReal 0 1) =
          charFun (ProbabilityTheory.gaussianReal (0 : ℝ) 1) (α * (wCtx (eta i)).ofLp 0) from by
        rw [MeasureTheory.charFun_apply_real]
        exact integral_congr_ae (ae_of_all _ fun u ↦ by push_cast; ring_nf),
        ProbabilityTheory.charFun_gaussianReal]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
        Complex.ofReal_one, one_mul]
      congr 1; rw [← Complex.ofReal_pow, mul_pow, wCtx_sq (eta i), mul_one, neg_div]
    simp_rw [h_each, Finset.prod_const, Finset.card_fin]
  simp_rw [h_fac, ← Finset.sum_smul, sum_contextCylinderWeight_eq_one hw hf eta₁ T, one_smul,
    ← Complex.exp_nat_mul]
  congr 1; have hT1 : (T + 1 : ℝ) ≠ 0 := by positivity
  simp only [α]; push_cast; field_simp

private lemma law_wYbar (hw : IsMarkovTransition wVarpi) (hq : IsCondDensity Set.univ wQ)
    (hf : IsParamDensityFamily Set.univ wTheta wF) (eta₁ : Fin 2) {N : ℕ} (hN : 1 ≤ N) :
    let _ : MeasurableSpace (Fin 2) := ⊤
    (trueProcessLaw Set.univ wQ hw eta₁).map (wYbar N) =
      ProbabilityTheory.gaussianReal 0 (N : ℝ≥0)⁻¹ := by
  let _ : MeasurableSpace (Fin 2) := ⊤
  have _ : IsProbabilityMeasure (trueProcessLaw Set.univ wQ hw eta₁) :=
    isProbabilityMeasure_trueProcessLaw_aux Set.univ hq hw eta₁
  have _ : IsProbabilityMeasure ((trueProcessLaw Set.univ wQ hw eta₁).map (wYbar N)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_wYbar N).aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_wYbar hw hq hf eta₁ hN t, ProbabilityTheory.charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_inv, NNReal.coe_natCast]
  push_cast; ring_nf

private lemma law_sqrt_mul_wYbar (hw : IsMarkovTransition wVarpi) (hq : IsCondDensity Set.univ wQ)
    (hf : IsParamDensityFamily Set.univ wTheta wF) (eta₁ : Fin 2) {N : ℕ} (hN : 1 ≤ N) :
    let _ : MeasurableSpace (Fin 2) := ⊤
    (trueProcessLaw Set.univ wQ hw eta₁).map (e1 ∘ fun ω ↦ √↑N * wYbar N ω) =
      ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ := by
  let _ : MeasurableSpace (Fin 2) := ⊤
  let ψ : ℝ → E1 := fun r ↦ e1 (√↑N * r)
  have hψ : Measurable ψ := e1.measurable.comp (measurable_const_mul _)
  rw [show (e1 ∘ fun ω ↦ √↑N * wYbar N ω) = ψ ∘ wYbar N from rfl,
    ← Measure.map_map hψ (measurable_wYbar N), law_wYbar hw hq hf eta₁ hN]
  have _ : IsProbabilityMeasure ((ProbabilityTheory.gaussianReal 0 (N : ℝ≥0)⁻¹).map ψ) :=
    (Measure.isProbabilityMeasure_map_iff hψ.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun x ↦ ?_)
  have h_aem1 : AEStronglyMeasurable (fun y : E1 ↦ Complex.exp (↑⟪y, x⟫ * Complex.I))
      ((ProbabilityTheory.gaussianReal 0 (N : ℝ≥0)⁻¹).map ψ) :=
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_id.inner continuous_const)).mul continuous_const)).aestronglyMeasurable
  rw [MeasureTheory.charFun_apply, integral_map hψ.aemeasurable h_aem1]
  have h_inner : ∀ r : ℝ, ⟪ψ r, x⟫ = (x.ofLp 0 * √↑N) * r := fun r ↦ by
    have he1 : (e1 (√↑N * r)).ofLp 0 = √↑N * r := rfl
    simp only [ψ, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, he1]; ring
  simp_rw [h_inner]
  rw [show (∫ r : ℝ, Complex.exp (↑(x.ofLp 0 * √↑N * r) * Complex.I)
        ∂ProbabilityTheory.gaussianReal 0 (N : ℝ≥0)⁻¹) =
      charFun (ProbabilityTheory.gaussianReal (0 : ℝ) (N : ℝ≥0)⁻¹) (x.ofLp 0 * √↑N) from by
    rw [MeasureTheory.charFun_apply_real]
    exact integral_congr_ae (ae_of_all _ fun r ↦ by push_cast; ring_nf),
    ProbabilityTheory.charFun_gaussianReal, ProbabilityTheory.charFun_multivariateGaussian
      (by rw [inv_one]; exact Matrix.PosDef.one.posSemidef)]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_inv, NNReal.coe_natCast,
    inv_one, inner_zero_right, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.one_mulVec]
  congr 1
  refine congrArg (fun z : ℂ ↦ -(z / 2)) ?_
  push_cast
  have hsq : (↑(√↑N) : ℂ) ^ 2 = (N : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hNpos.le]; push_cast; rfl
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [mul_pow, hsq]; field_simp

private lemma measureReal_abs_wYbar_gt_one_le (hw : IsMarkovTransition wVarpi)
    (hq : IsCondDensity Set.univ wQ) (hf : IsParamDensityFamily Set.univ wTheta wF)
    (eta₁ : Fin 2) (N : ℕ) :
    let _ : MeasurableSpace (Fin 2) := ⊤
    (trueProcessLaw Set.univ wQ hw eta₁).real {ω | 1 < |wYbar N ω|} ≤
      2 * Real.exp (-(N : ℝ) / 2) := by
  let _ : MeasurableSpace (Fin 2) := ⊤
  let PStar := trueProcessLaw Set.univ wQ hw eta₁
  have _ : IsProbabilityMeasure PStar := isProbabilityMeasure_trueProcessLaw_aux Set.univ hq hw eta₁
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [show {ω | (1 : ℝ) < |wYbar 0 ω|} = ∅ from by ext ω; simp [wYbar], measureReal_empty]
    positivity
  · have h_law : ProbabilityTheory.HasLaw (wYbar N)
        (ProbabilityTheory.gaussianReal 0 (N : ℝ≥0)⁻¹) PStar :=
      ⟨(measurable_wYbar N).aemeasurable, law_wYbar hw hq hf eta₁ hN⟩
    have h_law_neg : ProbabilityTheory.HasLaw (fun ω ↦ -wYbar N ω)
        (ProbabilityTheory.gaussianReal 0 (N : ℝ≥0)⁻¹) PStar := by
      refine ⟨(measurable_wYbar N).neg.aemeasurable, ?_⟩
      rw [show (fun ω ↦ -wYbar N ω) = (fun x : ℝ ↦ (-1 : ℝ) * x) ∘ wYbar N from by ext ω; simp,
        ← Measure.map_map (measurable_const_mul (-1 : ℝ)) (measurable_wYbar N),
        h_law.map_eq, ProbabilityTheory.gaussianReal_map_const_mul]; simp
    have h_int : ∀ {ψ : (ℕ → E1 × Fin 2) → ℝ}, Measurable ψ →
        PStar.map ψ = ProbabilityTheory.gaussianReal 0 (N : ℝ≥0)⁻¹ →
        Integrable (fun ω ↦ Real.exp ((N : ℝ) * ψ ω)) PStar := fun hm hmap ↦
      (integrable_map_measure (g := fun x : ℝ ↦ Real.exp ((N : ℝ) * x)) (f := _)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
        hm.aemeasurable).mp (by
          rw [hmap]; exact ProbabilityTheory.integrable_exp_mul_gaussianReal _)
    have h_up := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := PStar) (X := wYbar N)
      (t := (N : ℝ)) 1 (by positivity) (h_int (measurable_wYbar N) h_law.map_eq)
    have h_dn := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := PStar) (X := fun ω ↦ -wYbar N ω)
      (t := (N : ℝ)) 1 (by positivity) (h_int (measurable_wYbar N).neg h_law_neg.map_eq)
    rw [ProbabilityTheory.mgf_gaussianReal h_law] at h_up
    rw [ProbabilityTheory.mgf_gaussianReal h_law_neg] at h_dn
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have h_exp : Real.exp (-(N : ℝ) * 1) *
        Real.exp (0 * (N : ℝ) + ↑(N : ℝ≥0)⁻¹ * (N : ℝ) ^ 2 / 2) = Real.exp (-(N : ℝ) / 2) := by
      rw [← Real.exp_add]; congr 1
      simp only [NNReal.coe_inv, NNReal.coe_natCast, zero_mul, zero_add]; field_simp; ring
    rw [h_exp] at h_up h_dn
    have h_sub : {ω | (1 : ℝ) < |wYbar N ω|} ⊆ {ω | 1 ≤ wYbar N ω} ∪ {ω | 1 ≤ -wYbar N ω} := by
      intro ω hω; change (1 : ℝ) < |wYbar N ω| at hω
      rcases le_total 0 (wYbar N ω) with h0 | h0
      · left; rw [abs_of_nonneg h0] at hω; exact hω.le
      · right; rw [abs_of_nonpos h0] at hω; exact hω.le
    exact (measureReal_mono h_sub).trans ((measureReal_union_le _ _).trans (by linarith))

private lemma ae_eventually_abs_wYbar_le_one (hw : IsMarkovTransition wVarpi)
    (hq : IsCondDensity Set.univ wQ) (hf : IsParamDensityFamily Set.univ wTheta wF)
    (eta₁ : Fin 2) :
    let _ : MeasurableSpace (Fin 2) := ⊤
    ∀ᵐ ω ∂trueProcessLaw Set.univ wQ hw eta₁, ∀ᶠ N in atTop, |wYbar N ω| ≤ 1 := by
  let _ : MeasurableSpace (Fin 2) := ⊤
  let PStar := trueProcessLaw Set.univ wQ hw eta₁
  have _ : IsProbabilityMeasure PStar := isProbabilityMeasure_trueProcessLaw_aux Set.univ hq hw eta₁
  have h_sum : Summable (fun N : ℕ ↦ 2 * Real.exp (-(N : ℝ) / 2)) := by
    rw [show (fun N : ℕ ↦ 2 * Real.exp (-(N : ℝ) / 2)) =
      fun N ↦ 2 * (Real.exp (-1 / 2)) ^ N from funext fun N ↦ by
        rw [← Real.exp_nat_mul]; congr 2; ring]
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left 2
  have h_ne_top : (∑' N : ℕ, PStar {ω | 1 < |wYbar N ω|}) ≠ ∞ :=
    ne_top_of_le_ne_top h_sum.tsum_ofReal_ne_top (tsum_le_tsum fun N ↦ by
      rw [← MeasureTheory.ofReal_measureReal (μ := PStar) (s := {ω | 1 < |wYbar N ω|})]
      exact ENNReal.ofReal_le_ofReal (measureReal_abs_wYbar_gt_one_le hw hq hf eta₁ N))
  filter_upwards [MeasureTheory.ae_eventually_notMem h_ne_top] with ω hω
  exact hω.mono fun N hN ↦ not_lt.mp hN

/-- Asymptotic normality of `wThetaHat` under the true 2-regime Gaussian Markov process law. -/
lemma w_clt_thetaHat (hw : IsMarkovTransition wVarpi) (hq : IsCondDensity Set.univ wQ)
    (hf : IsParamDensityFamily Set.univ wTheta wF) (eta₁ : Fin 2) :
    let _ : MeasurableSpace (Fin 2) := ⊤
    have _ : IsProbabilityMeasure (trueProcessLaw Set.univ wQ hw eta₁) :=
      isProbabilityMeasure_trueProcessLaw_aux Set.univ hq hw eta₁
    TendstoInDistribution (fun (N : ℕ) ω ↦ √↑N • (wThetaHat N ω - 0)) atTop id
      (fun _ ↦ trueProcessLaw Set.univ wQ hw eta₁)
      (ProbabilityTheory.multivariateGaussian 0 (fisherMatrix Set.univ wF wNu 0)⁻¹) := by
  let _ : MeasurableSpace (Fin 2) := ⊤
  let PStar := trueProcessLaw Set.univ wQ hw eta₁
  have _ : IsProbabilityMeasure PStar := isProbabilityMeasure_trueProcessLaw_aux Set.univ hq hw eta₁
  let X : ℕ → (ℕ → E1 × Fin 2) → E1 := fun N ↦ e1 ∘ fun ω ↦ √↑N * wYbar N ω
  let Y : ℕ → (ℕ → E1 × Fin 2) → E1 := fun N ω ↦ √↑N • (wThetaHat N ω - 0)
  have hX_meas : ∀ N, Measurable (X N) :=
    fun N ↦ e1.measurable.comp (measurable_const.mul (measurable_wYbar N))
  have hY_meas : ∀ N, Measurable (Y N) := fun N ↦
    ((e1.measurable.comp (measurable_const.max (measurable_const.min
      (measurable_wYbar N)))).sub measurable_const).const_smul (√↑N)
  have hX_clt : TendstoInDistribution X atTop id (fun _ ↦ PStar)
      (ProbabilityTheory.multivariateGaussian 0 (fisherMatrix Set.univ wF wNu 0)⁻¹) := by
    rw [MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun N ↦ (hX_meas N).aemeasurable) aemeasurable_id]
    intro g
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun N hN ↦ ?_⟩)
    simp only [id_eq]
    rw [w_fisher_eq_one.1, ← law_sqrt_mul_wYbar hw hq hf eta₁ hN,
      integral_map (hX_meas N).aemeasurable g.continuous.aestronglyMeasurable]
  have h_in_meas : TendstoInMeasure PStar (Y - X) atTop 0 := by
    rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    have h_lim : Tendsto (fun N : ℕ ↦ 2 * Real.exp (-(N : ℝ) / 2)) atTop (𝓝 0) := by
      have h_atBot :=
        (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_div_const
          (by norm_num : (0 : ℝ) < 2)
      simpa using (Real.tendsto_exp_atBot.comp h_atBot).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_lim
      (fun _ ↦ measureReal_nonneg) (fun N ↦ (measureReal_mono ?_).trans
        (measureReal_abs_wYbar_gt_one_le hw hq hf eta₁ N))
    intro ω hω; by_contra hle; change ¬(1 < |wYbar N ω|) at hle; rw [not_lt] at hle
    obtain ⟨h1, h2⟩ := abs_le.mp hle
    have h_eq : wThetaHat N ω = e1 (wYbar N ω) := by
      ext i; fin_cases i
      simp only [wThetaHat, min_eq_right (by linarith : wYbar N ω ≤ 2),
        max_eq_right (by linarith : -2 ≤ wYbar N ω)]; rfl
    have hYX : Y N ω = X N ω := by
      simp only [Y, X, Function.comp_apply, sub_zero, h_eq]; ext i; fin_cases i; rfl
    have h0 : ‖(Y - X) N ω - 0‖ = 0 := by simp [hYX]
    change ε ≤ ‖(Y - X) N ω - 0‖ at hω; linarith
  exact MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub Y id hX_clt h_in_meas
    (fun N ↦ (hY_meas N).aemeasurable)

private lemma wVarpi_pos (a b : Fin 2) : 0 < wVarpi a b := by
  fin_cases a <;> fin_cases b <;> norm_num [wVarpi]

private lemma w_likN_mul_prior_eq (p : E1 → ℝ) (hp_mem : ∀ θ ∈ wTheta, p θ = 1 / 4)
    (xi : ℕ → E1) (eta : ℕ → Fin 2) {N : ℕ} (hN : 1 ≤ N) (θ : E1) (hθ : θ ∈ wTheta) :
    let y : ℝ := (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (wCtx (eta i)).ofLp 0 * (xi i).ofLp 0
    let A : ℝ := (∏ i ∈ Finset.range (N - 1), wVarpi (eta i) (eta (i + 1))) *
      ((Real.sqrt (2 * Real.pi))⁻¹) ^ N *
      Real.exp (-(∑ i ∈ Finset.range N, (xi i).ofLp 0 ^ 2 - (N : ℝ) * y ^ 2) / 2) * (1 / 4)
    likN wF wVarpi xi eta N θ * p θ = A * Real.exp (-(N : ℝ) * (θ.ofLp 0 - y) ^ 2 / 2) := by
  intro y A
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have h_sum_sq : (∑ i ∈ Finset.range N, ((xi i).ofLp 0 - (wCtx (eta i)).ofLp 0 * θ.ofLp 0) ^ 2) =
      (∑ i ∈ Finset.range N, (xi i).ofLp 0 ^ 2 - (N : ℝ) * y ^ 2) +
        (N : ℝ) * (θ.ofLp 0 - y) ^ 2 := by
    have h_exp : (∑ i ∈ Finset.range N, ((xi i).ofLp 0 - (wCtx (eta i)).ofLp 0 * θ.ofLp 0) ^ 2) =
        (∑ i ∈ Finset.range N, (xi i).ofLp 0 ^ 2) -
          2 * (∑ i ∈ Finset.range N, (wCtx (eta i)).ofLp 0 * (xi i).ofLp 0) * θ.ofLp 0 +
          (∑ i ∈ Finset.range N, (wCtx (eta i)).ofLp 0 ^ 2) * θ.ofLp 0 ^ 2 := by
      rw [Finset.sum_congr rfl fun i _ ↦ show
        ((xi i).ofLp 0 - (wCtx (eta i)).ofLp 0 * θ.ofLp 0) ^ 2 = (xi i).ofLp 0 ^ 2 -
          2 * ((wCtx (eta i)).ofLp 0 * (xi i).ofLp 0) * θ.ofLp 0 +
          (wCtx (eta i)).ofLp 0 ^ 2 * θ.ofLp 0 ^ 2 by ring]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hy : ∑ i ∈ Finset.range N, (wCtx (eta i)).ofLp 0 * (xi i).ofLp 0 = (N : ℝ) * y := by
      dsimp only [y]; field_simp
    have h_ctx : ∑ i ∈ Finset.range N, (wCtx (eta i)).ofLp 0 ^ 2 = (N : ℝ) := by
      simp_rw [wCtx_sq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [h_exp, hy, h_ctx]; ring
  have h_prod : (∏ i ∈ Finset.range N, wF (eta i) θ (xi i)) =
      ((Real.sqrt (2 * Real.pi))⁻¹) ^ N * Real.exp (-(∑ i ∈ Finset.range N,
        ((xi i).ofLp 0 - (wCtx (eta i)).ofLp 0 * θ.ofLp 0) ^ 2) / 2) := by
    rw [Finset.prod_congr rfl (fun i _ ↦ by
        rw [wF_eq_gaussianPDFReal, ProbabilityTheory.gaussianPDFReal_def]
        simp [NNReal.coe_one, neg_div] :
      ∀ i ∈ Finset.range N, wF (eta i) θ (xi i) = (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-((xi i).ofLp 0 - (wCtx (eta i)).ofLp 0 * θ.ofLp 0) ^ 2 / 2)),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Real.exp_sum]
    congr 2; rw [← Finset.sum_neg_distrib, ← Finset.sum_div]
  rw [likN_def, h_prod, h_sum_sq, hp_mem θ hθ, show Real.exp (-((∑ i ∈ Finset.range N,
      (xi i).ofLp 0 ^ 2 - (N : ℝ) * y ^ 2) + (N : ℝ) * (θ.ofLp 0 - y) ^ 2) / 2) =
      Real.exp (-(∑ i ∈ Finset.range N, (xi i).ofLp 0 ^ 2 - (N : ℝ) * y ^ 2) / 2) *
        Real.exp (-(N : ℝ) * (θ.ofLp 0 - y) ^ 2 / 2) by rw [← Real.exp_add]; congr 1; ring]
  dsimp only [A]; ring

private lemma w_postNormN_eq (p : E1 → ℝ) (hp_mem : ∀ θ ∈ wTheta, p θ = 1 / 4)
    (xi : ℕ → E1) (eta : ℕ → Fin 2) {N : ℕ} (hN : 1 ≤ N) :
    let y : ℝ := (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (wCtx (eta i)).ofLp 0 * (xi i).ofLp 0
    let A : ℝ := (∏ i ∈ Finset.range (N - 1), wVarpi (eta i) (eta (i + 1))) *
      ((Real.sqrt (2 * Real.pi))⁻¹) ^ N *
      Real.exp (-(∑ i ∈ Finset.range N, (xi i).ofLp 0 ^ 2 - (N : ℝ) * y ^ 2) / 2) * (1 / 4)
    postNormN wTheta wF wVarpi p xi eta N =
      A * (√↑N)⁻¹ * ∫ u : ℝ,
        (Set.Icc (√↑N * (-2 - y)) (√↑N * (2 - y))).indicator
          (fun u ↦ Real.exp (-u ^ 2 / 2)) u := by
  intro y A
  have hTheta_meas : MeasurableSet wTheta := p0.continuous.measurable measurableSet_Icc
  rw [postNormN_def, setIntegral_congr_fun hTheta_meas (fun θ hθ ↦
    w_likN_mul_prior_eq p hp_mem xi eta hN θ hθ), integral_const_mul,
    ← MeasureTheory.integral_indicator hTheta_meas]
  have h_e1 : (∫ θ : E1, wTheta.indicator (fun θ ↦ Real.exp (-(N : ℝ) * (θ.ofLp 0 -
    y) ^ 2 / 2)) θ) =
      ∫ r : ℝ, (Set.Icc (-2 : ℝ) 2).indicator (fun r ↦ Real.exp (-(N : ℝ) * (r -
        y) ^ 2 / 2)) r := by
    rw [show (fun θ : E1 ↦ wTheta.indicator
          (fun θ ↦ Real.exp (-(N : ℝ) * (θ.ofLp 0 - y) ^ 2 / 2)) θ) =
        fun θ ↦ (Set.Icc (-2 : ℝ) 2).indicator (fun r ↦ Real.exp (-(N : ℝ) * (r - y) ^ 2 / 2))
          (e1.symm θ) from funext fun θ ↦ by
      have h_mem : θ ∈ wTheta ↔ e1.symm θ ∈ Set.Icc (-2 : ℝ) 2 := Iff.rfl
      by_cases hθ : e1.symm θ ∈ Set.Icc (-2 : ℝ) 2
      · simp only [Set.indicator_of_mem (h_mem.mpr hθ), Set.indicator_of_mem hθ]; rfl
      · simp [mt h_mem.mp hθ, hθ], volume_preserving_e1.symm.integral_comp']
  have h_shift : (∫ r : ℝ, (Set.Icc (-2 : ℝ) 2).indicator
      (fun r ↦ Real.exp (-(N : ℝ) * (r - y) ^ 2 / 2)) r) =
      ∫ r : ℝ, (Set.Icc (-2 - y) (2 - y)).indicator
        (fun r ↦ Real.exp (-(N : ℝ) * r ^ 2 / 2)) r := by
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun r ↦ (Set.Icc (-2 : ℝ) 2).indicator (fun r ↦ Real.exp (-(N : ℝ) * (r - y) ^ 2 / 2)) r) y]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    have h_iff : r + y ∈ Set.Icc (-2 : ℝ) 2 ↔ r ∈ Set.Icc (-2 - y) (2 - y) :=
      ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
       fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    by_cases hr : r ∈ Set.Icc (-2 - y) (2 - y)
    · simp [hr, h_iff.mpr hr]
    · simp [hr, mt h_iff.mp hr]
  have h_scale : (∫ r : ℝ, (Set.Icc (-2 - y) (2 - y)).indicator
      (fun r ↦ Real.exp (-(N : ℝ) * r ^ 2 / 2)) r) =
      (√↑N)⁻¹ * ∫ u : ℝ, (Set.Icc (√↑N * (-2 - y)) (√↑N * (2 - y))).indicator
        (fun u ↦ Real.exp (-u ^ 2 / 2)) u := by
    have h_mul := MeasureTheory.Measure.integral_comp_mul_left
      (fun r : ℝ ↦ (Set.Icc (-2 - y) (2 - y)).indicator
        (fun r ↦ Real.exp (-(N : ℝ) * r ^ 2 / 2)) r) (√↑N)⁻¹
    have hs_pos : 0 < √↑N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
    rw [inv_inv, abs_of_pos hs_pos, smul_eq_mul] at h_mul
    have h_rew : (fun u : ℝ ↦ (Set.Icc (-2 - y) (2 - y)).indicator
        (fun r ↦ Real.exp (-(N : ℝ) * r ^ 2 / 2)) ((√↑N)⁻¹ * u)) =
        (Set.Icc (√↑N * (-2 - y)) (√↑N * (2 - y))).indicator (fun u ↦ Real.exp (-u ^ 2 / 2)) := by
      ext u
      have h_iff : (√↑N)⁻¹ * u ∈ Set.Icc (-2 - y) (2 - y) ↔
          u ∈ Set.Icc (√↑N * (-2 - y)) (√↑N * (2 - y)) := by
        simp only [Set.mem_Icc, inv_mul_eq_div, div_le_iff₀ hs_pos, le_div_iff₀ hs_pos]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      by_cases hu : u ∈ Set.Icc (√↑N * (-2 - y)) (√↑N * (2 - y))
      · simp only [Set.indicator_of_mem hu, Set.indicator_of_mem (h_iff.mpr hu)]
        congr 1; rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN); field_simp
      · simp [hu, mt h_iff.mp hu]
    rw [h_rew] at h_mul
    rw [show (∫ r : ℝ, (Set.Icc (-2 - y) (2 - y)).indicator
        (fun r ↦ Real.exp (-(N : ℝ) * r ^ 2 / 2)) r) = (√↑N)⁻¹ * (√↑N * ∫ r : ℝ,
          (Set.Icc (-2 - y) (2 - y)).indicator (fun r ↦ Real.exp (-(N : ℝ) * r ^ 2 / 2)) r) by
      field_simp [hs_pos.ne'], ← h_mul]
  rw [h_e1, h_shift, h_scale]; dsimp only [A, y]; ring

/-- Local weighted $L^1$ Bernstein--von Mises convergence for the 2-regime Gaussian witness. -/
lemma w_local_bvm_l1 (hw : IsMarkovTransition wVarpi) (hq : IsCondDensity Set.univ wQ)
    (hf : IsParamDensityFamily Set.univ wTheta wF) (p : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hp_mem : ∀ θ ∈ wTheta, p θ = 1 / 4) (eta₁ : Fin 2) :
    let _ : MeasurableSpace (Fin 2) := ⊤
    ∀ᵐ ω ∂trueProcessLaw Set.univ wQ hw eta₁,
      Tendsto (fun N ↦ ∫ τ : EuclideanSpace ℝ (Fin 1), (1 + ‖τ‖ ^ 2) *
          |localPostDensity wTheta
            (postDensityN wTheta wF wVarpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N)
            (wThetaHat N ω) N τ -
          TauCeti.Probability.multivariateGaussianPDFReal 0
            (fisherMatrix Set.univ wF wNu 0)⁻¹ τ|) atTop (𝓝 0) := by
  let _ : MeasurableSpace (Fin 2) := ⊤
  filter_upwards [ae_eventually_abs_wYbar_le_one hw hq hf eta₁] with ω hω
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hω
  let N₁ := max N₀ 1
  have hω_le : ∀ N ≥ N₁, |wYbar N ω| ≤ 1 := fun N hN ↦ hN₀ N (le_trans (le_max_left _ _) hN)
  let xi := fun i ↦ (ω i).1
  let eta := fun i ↦ (ω i).2
  let aN : ℕ → ℝ := fun N ↦ √↑N * (-2 - wYbar N ω)
  let bN : ℕ → ℝ := fun N ↦ √↑N * (2 - wYbar N ω)
  let Z : ℕ → ℝ := fun N ↦
    ∫ u : ℝ, (Set.Icc (aN N) (bN N)).indicator (fun u ↦ Real.exp (-u ^ 2 / 2)) u
  let Z₀ : ℝ := ∫ u : ℝ, (Set.Icc (-1 : ℝ) 1).indicator (fun u ↦ Real.exp (-u ^ 2 / 2)) u
  let g0 := TauCeti.Probability.multivariateGaussianPDFReal (0 : E1) 1
  let fN : ℕ → E1 → ℝ := fun N τ ↦
    if τ.ofLp 0 ∈ Set.Icc (aN N) (bN N) then Real.exp (-(τ.ofLp 0) ^ 2 / 2) / Z N else 0
  have hZ₀_pos : 0 < Z₀ := by
    have h_low : ∫ u : ℝ, (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ Real.exp (-1 / 2)) u ≤ Z₀ :=
      MeasureTheory.integral_mono_of_nonneg (ae_of_all _ fun u ↦ Set.indicator_nonneg
        (fun _ _ ↦ (Real.exp_pos _).le) _) (integrable_exp_neg_sq_half.indicator measurableSet_Icc)
        (ae_of_all _ fun u ↦ by
          by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
          · simp only [Set.indicator_of_mem hu]
            exact Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2])
          · simp only [Set.indicator_of_notMem hu, le_rfl])
    have h_val : ∫ u : ℝ, (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ Real.exp (-1 / 2)) u =
        2 * Real.exp (-1 / 2) := by
      rw [MeasureTheory.integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; ring
    linarith [Real.exp_pos (-1 / 2 : ℝ)]
  have hZ_ge : ∀ N ≥ N₁, Z₀ ≤ Z N := fun N hN ↦ by
    have hs1 : 1 ≤ √↑N := by
      simpa using Real.sqrt_le_sqrt (by exact_mod_cast le_trans (le_max_right _ _) hN : (1 : ℝ) ≤ N)
    have h_abs := abs_le.mp (hω_le N hN)
    refine MeasureTheory.integral_mono_of_nonneg (ae_of_all _ fun u ↦ Set.indicator_nonneg
      (fun _ _ ↦ (Real.exp_pos _).le) _) (integrable_exp_neg_sq_half.indicator measurableSet_Icc)
      (ae_of_all _ fun u ↦ ?_)
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · have hu' : u ∈ Set.Icc (aN N) (bN N) :=
        ⟨by nlinarith [hu.1, h_abs.2, hs1], by nlinarith [hu.2, h_abs.1, hs1]⟩
      simp only [Set.indicator_of_mem hu, Set.indicator_of_mem hu', le_rfl]
    · simp only [Set.indicator_of_notMem hu]
      exact Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _
  have hs_top : Tendsto (fun N : ℕ ↦ √↑N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hZ_lim : Tendsto Z atTop (𝓝 (Real.sqrt (2 * Real.pi))) := by
    rw [← integral_exp_neg_sq_half_eq]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ Real.exp (-u ^ 2 / 2)) (Eventually.of_forall fun N ↦
        (Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const 2)).aestronglyMeasurable
          |>.indicator measurableSet_Icc)
      (Eventually.of_forall fun N ↦ ae_of_all _ fun u ↦ by
        by_cases hu : u ∈ Set.Icc (aN N) (bN N)
        · simp only [Set.indicator_of_mem hu, Real.norm_of_nonneg (Real.exp_pos _).le, le_rfl]
        · simp only [Set.indicator_of_notMem hu, norm_zero]; positivity)
      integrable_exp_neg_sq_half (ae_of_all _ fun u ↦ ?_)
    have hu_ev : ∀ᶠ N in atTop, u ∈ Set.Icc (aN N) (bN N) := by
      filter_upwards [eventually_ge_atTop N₁, hs_top.eventually_ge_atTop |u|] with N hN hu
      have h_abs := abs_le.mp (hω_le N hN)
      exact ⟨by nlinarith [abs_le.mp hu, h_abs.2], by nlinarith [abs_le.mp hu, h_abs.1]⟩
    exact tendsto_const_nhds.congr' (hu_ev.mono fun N hN ↦ (Set.indicator_of_mem hN _).symm)
  have h_loc_eq : ∀ N ≥ N₁, ∀ τ : E1,
      localPostDensity wTheta (postDensityN wTheta wF wVarpi p xi eta N) (wThetaHat N ω) N τ =
        fN N τ := fun N hN τ ↦ by
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hs_pos : 0 < √↑N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN1)
    have h_abs := abs_le.mp (hω_le N hN)
    have h_hat : (wThetaHat N ω).ofLp 0 = wYbar N ω := by
      simp [wThetaHat, min_eq_right (by linarith : wYbar N ω ≤ 2),
        max_eq_right (by linarith : -2 ≤ wYbar N ω)]
    have h_mem_iff : wThetaHat N ω + (√↑N)⁻¹ • τ ∈ wTheta ↔ τ.ofLp 0 ∈ Set.Icc (aN N) (bN N) := by
      change (wThetaHat N ω + (√↑N)⁻¹ • τ).ofLp 0 ∈ Set.Icc (-2 : ℝ) 2 ↔ _
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h_hat]
      have h_lo : -2 ≤ wYbar N ω + (√↑N)⁻¹ * τ.ofLp 0 ↔ aN N ≤ τ.ofLp 0 := by
        rw [inv_mul_eq_div, ← sub_le_iff_le_add',
          le_div_iff₀ hs_pos]; dsimp only [aN]; rw [mul_comm]
      have h_hi : wYbar N ω + (√↑N)⁻¹ * τ.ofLp 0 ≤ 2 ↔ τ.ofLp 0 ≤ bN N := by
        rw [inv_mul_eq_div, ← le_sub_iff_add_le',
          div_le_iff₀ hs_pos]; dsimp only [bN]; rw [mul_comm]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h_lo.mp h1, h_hi.mp h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h_lo.mpr h1, h_hi.mpr h2⟩⟩
    by_cases hτ : τ.ofLp 0 ∈ Set.Icc (aN N) (bN N)
    · have hmem := h_mem_iff.mpr hτ
      dsimp only [fN]; rw [ite_eq_left_iff.mpr fun h ↦ (h hτ).elim,
        localPostDensity_of_mem hN1 hmem, postDensityN_def,
        w_likN_mul_prior_eq p hp_mem xi eta hN1 _ hmem, w_postNormN_eq p hp_mem xi eta hN1]
      have h_markov_pos : 0 < ∏ i ∈ Finset.range (N - 1), wVarpi (eta i) (eta (i + 1)) :=
        Finset.prod_pos fun i _ ↦ wVarpi_pos _ _
      have hA_pos : 0 < (∏ i ∈ Finset.range (N - 1), wVarpi (eta i) (eta (i + 1))) *
          ((Real.sqrt (2 * Real.pi))⁻¹) ^ N *
          Real.exp (-(∑ i ∈ Finset.range N, (xi i).ofLp 0 ^ 2 - (N : ℝ) * wYbar N ω ^ 2) / 2) *
            (1 / 4) := by positivity
      have hZN_pos : 0 < Z N := lt_of_lt_of_le hZ₀_pos (hZ_ge N hN)
      have h_y : (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (wCtx (eta i)).ofLp 0 * (xi i).ofLp 0 =
          wYbar N ω := rfl
      have h_exp : Real.exp (-(N : ℝ) *
          ((wThetaHat N ω + (√↑N)⁻¹ • τ).ofLp 0 - wYbar N ω) ^ 2 / 2) =
          Real.exp (-(τ.ofLp 0) ^ 2 / 2) := by
        rw [show ((wThetaHat N ω + (√↑N)⁻¹ • τ).ofLp 0 - wYbar N ω) ^ 2 =
            (√↑N)⁻¹ ^ 2 * (τ.ofLp 0) ^ 2 by
          rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h_hat]; ring,
          inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN1)
        congr 1; field_simp
      rw [h_y, h_exp, Nat.cast_one, Real.rpow_neg_one]
      change (√↑N)⁻¹ * (_ * Real.exp (-(τ.ofLp 0) ^ 2 / 2) / (_ * (√↑N)⁻¹ * Z N)) = _
      field_simp [hs_pos.ne', hA_pos.ne', hZN_pos.ne']
    · dsimp only [fN]; rw [ite_eq_right_iff.mpr fun h ↦ (hτ h).elim,
        localPostDensity_of_not_mem (fun ⟨_, hm⟩ ↦ hτ (h_mem_iff.mp hm))]
  have h_inv_one : (fisherMatrix Set.univ wF wNu 0)⁻¹ = 1 := by rw [w_fisher_eq_one.1, inv_one]
  simp_rw [h_inv_one]
  let bound : E1 → ℝ := fun τ ↦
    ((Z₀⁻¹ + (Real.sqrt (2 * Real.pi))⁻¹) * Real.sqrt (2 * Real.pi)) * ((1 + ‖τ‖ ^ 2) * g0 τ)
  rw [← integral_zero (α := E1) (G := ℝ) (μ := volume)]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_
    (integrable_one_add_sq_mul_stdGaussian.const_mul _) ?_
  · refine eventually_atTop.2 ⟨N₁, fun N hN ↦ ?_⟩
    rw [show (fun τ : E1 ↦ (1 + ‖τ‖ ^ 2) *
        |localPostDensity wTheta (postDensityN wTheta wF wVarpi p xi eta N)
            (wThetaHat N ω) N τ - g0 τ|) =
        fun τ ↦ (1 + ‖τ‖ ^ 2) * |fN N τ - g0 τ| from funext fun τ ↦ by rw [h_loc_eq N hN τ]]
    have hm1 : Measurable (fN N) :=
      Measurable.ite (measurableSet_Icc.preimage p0.continuous.measurable)
      ((Real.continuous_exp.measurable.comp
        ((p0.continuous.measurable.pow_const 2).neg.div_const 2)).div_const _) measurable_const
    exact ((continuous_const.add (continuous_norm.pow 2)).measurable.mul
      (continuous_abs.measurable.comp
        (hm1.sub (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 1))))
      |>.aestronglyMeasurable
  · refine eventually_atTop.2 ⟨N₁, fun N hN ↦ ae_of_all _ fun τ ↦ ?_⟩
    change ‖(1 + ‖τ‖ ^ 2) * |localPostDensity wTheta (postDensityN wTheta wF wVarpi p xi eta N)
      (wThetaHat N ω) N τ - g0 τ|‖ ≤ bound τ
    rw [h_loc_eq N hN τ, Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
    have hZN_nn : 0 ≤ Z N := (lt_of_lt_of_le hZ₀_pos (hZ_ge N hN)).le
    have hfN_nn : 0 ≤ fN N τ := by dsimp only [fN]; split_ifs <;> positivity
    have hfN_le : fN N τ ≤ Real.exp (-(τ.ofLp 0) ^ 2 / 2) / Z₀ := by
      dsimp only [fN]; split_ifs
      · exact div_le_div_of_nonneg_left (Real.exp_pos _).le hZ₀_pos (hZ_ge N hN)
      · positivity
    have h_std := stdGaussianPDF_eq_exp_div τ
    have h_abs : |fN N τ - g0 τ| ≤
        (Z₀⁻¹ + (Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-(τ.ofLp 0) ^ 2 / 2) := by
      change |fN N τ - TauCeti.Probability.multivariateGaussianPDFReal 0 1 τ| ≤ _; rw [h_std]
      calc |fN N τ - Real.exp (-(τ.ofLp 0) ^ 2 / 2) / Real.sqrt (2 * Real.pi)|
          ≤ |fN N τ| + |Real.exp (-(τ.ofLp 0) ^ 2 / 2) / Real.sqrt (2 * Real.pi)| := abs_sub _ _
        _ ≤ Real.exp (-(τ.ofLp 0) ^ 2 / 2) / Z₀ +
              Real.exp (-(τ.ofLp 0) ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by
            rw [abs_of_nonneg hfN_nn, abs_of_nonneg (by positivity)]; exact add_le_add hfN_le le_rfl
        _ = (Z₀⁻¹ + (Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-(τ.ofLp 0) ^ 2 / 2) := by ring
    calc (1 + ‖τ‖ ^ 2) * |fN N τ - g0 τ|
        ≤ (1 + ‖τ‖ ^ 2) *
            ((Z₀⁻¹ + (Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-(τ.ofLp 0) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left h_abs (by positivity)
      _ = bound τ := by
          dsimp only [bound, g0]; rw [h_std]
          field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
  · refine ae_of_all _ fun τ ↦ ?_
    have hτ_ev : ∀ᶠ N in atTop, N ≥ N₁ ∧ τ.ofLp 0 ∈ Set.Icc (aN N) (bN N) := by
      filter_upwards [eventually_ge_atTop N₁, hs_top.eventually_ge_atTop |τ.ofLp 0|] with N hN hτ
      have h_abs := abs_le.mp (hω_le N hN)
      exact ⟨hN, ⟨by nlinarith [abs_le.mp hτ, h_abs.2], by nlinarith [abs_le.mp hτ, h_abs.1]⟩⟩
    have h_tend : Tendsto (fun N ↦ localPostDensity wTheta
          (postDensityN wTheta wF wVarpi p xi eta N) (wThetaHat N ω) N τ) atTop (𝓝 (g0 τ)) := by
      change Tendsto _ _ (𝓝 (TauCeti.Probability.multivariateGaussianPDFReal 0 1 τ))
      rw [stdGaussianPDF_eq_exp_div]
      refine (tendsto_const_nhds.div hZ_lim (Real.sqrt_pos.mpr (by positivity :
        0 < 2 * Real.pi)).ne').congr' (hτ_ev.mono fun N ⟨hN, hτ⟩ ↦ ?_)
      symm; dsimp only; rw [h_loc_eq N hN τ]; dsimp only [fN]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hτ).elim]; rfl
    simpa only [sub_self, abs_zero, mul_zero] using
      (tendsto_const_nhds (x := 1 + ‖τ‖ ^ 2)).mul (h_tend.sub (tendsto_const_nhds (x := g0 τ))).abs

end WitnessBvMProofs

/-! ### 4. Joint Non-Vacuity Theorem -/

/-- Explicit non-degenerate 2-regime contextual SOC model witnessing every Markov, consistency,
identifiability, Bellman optimality, Fisher nonsingularity, `BvMAssumptions`,
`ContextualWeightedBvMAssumptions`, and `WeightedBvMAssumptions` hypothesis simultaneously. -/
theorem exists_contextual_soc_bvm_nonvacuous_witness :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1)))
      (U : Set (EuclideanSpace ℝ (Fin 1)))
      (Xi : Set (EuclideanSpace ℝ (Fin 1)))
      (Theta : Set (EuclideanSpace ℝ (Fin 1)))
      (varpi : Matrix (Fin 2) (Fin 2) ℝ)
      (nu : Fin 2 → ℝ)
      (q : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (f : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (p : EuclideanSpace ℝ (Fin 1) → ℝ)
      (c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1))
      (thetaStar : EuclideanSpace ℝ (Fin 1))
      (eta₁ : Fin 2)
      (thetaHat : ℕ → (ℕ → EuclideanSpace ℝ (Fin 1) × Fin 2) → EuclideanSpace ℝ (Fin 1)),
      IsMarkovTransition varpi ∧
        varpi.IsIrreducible ∧
        IsAperiodicTransition varpi ∧
        IsStationaryDist varpi nu ∧
        IsCondDensity Xi q ∧
        IsParamDensityFamily Xi Theta f ∧
        IsPriorDensity Theta p ∧
        IsCompact Theta ∧
        ConsistencyAssumptions Xi Theta q f varpi p ∧
        SpecAndIdentAssumptions Xi Theta q f thetaStar ∧
        Measurable (fun q_p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
          EuclideanSpace ℝ (Fin 1) ↦ c q_p.1 q_p.2.1 q_p.2.2) ∧
        Measurable (fun q_p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
          EuclideanSpace ℝ (Fin 1) ↦ F q_p.1 q_p.2.1 q_p.2.2) ∧
        (∀ h : Fin 2, Measurable (Function.uncurry (f h))) ∧
        IsUnit (fisherMatrix Xi f nu thetaStar).det ∧
        ∃ (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
          (hXi : MeasurableSet Xi)
          (hw : IsMarkovTransition varpi)
          (hq : IsCondDensity Xi q)
          (hc_meas : ∀ x u, Measurable fun ξ ↦ c x u ξ)
          (hF_meas : ∀ x u, Measurable fun ξ ↦ F x u ξ)
          (hU : U.Nonempty)
          (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ (3 / 2 : ℝ))
          (hT_meas : ∀ V : BoundedContextFun (↑X) (Fin 2), ∀ h : Fin 2,
            Measurable fun x : ↑X ↦
              ⨅ u : ↑U, bellmanActionVal (Xi := Xi) c F hF varpi q (1 / 2) V x h u)
          (piStar : ↑X → Fin 2 → ↑U),
          (∀ h : Fin 2, Measurable fun x : ↑X ↦ (piStar x h).1) ∧
          (∀ h, ∀ ξ ∈ Xi, f h thetaStar ξ = q h ξ) ∧
          let VStar := optValue c F hF hXi varpi hw q hq (1 / 2) (3 / 2) (by norm_num) (by norm_num)
            hC hc_meas hF_meas hU hT_meas
          (∀ x h, bellmanActionVal (Xi := Xi) c F hF varpi q (1 / 2) VStar x h (piStar x h) =
            ⨅ u : ↑U, bellmanActionVal (Xi := Xi) c F hF varpi q (1 / 2) VStar x h u) ∧
          (∃ hbvm : BvMAssumptions Xi Theta c F hF q f hw (1 / 2) VStar piStar thetaStar,
            ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar hbvm.eps, 0 < f h θ ξ) ∧
          ContextualWeightedBvMAssumptions Xi Theta hq f hw nu p eta₁ thetaHat thetaStar ∧
          (let _ : MeasurableSpace (Fin 2) := ⊤
           have _ : IsProbabilityMeasure (trueProcessLaw Xi q hw eta₁) :=
             isProbabilityMeasure_trueProcessLaw_aux Xi hq hw eta₁
           WeightedBvMAssumptions Theta (fun z θ ↦ f z.2 θ z.1)
             (fun z z' θ ↦ varpi z.2 z'.2 * f z'.2 θ z'.1) p
             (trueProcessLaw Xi q hw eta₁) (fisherMatrix Xi f nu thetaStar)
             thetaHat thetaStar) := by
  classical
  let p : E1 → ℝ := fun θ ↦ if θ ∈ wTheta then 1 / 4 else 0
  have hp_meas : Measurable p :=
    Measurable.ite (p0.continuous.measurable measurableSet_Icc) measurable_const measurable_const
  have hp_mem : ∀ θ ∈ wTheta, p θ = 1 / 4 := fun θ hθ ↦ ite_eq_left_iff.mpr fun h ↦ (h hθ).elim
  have hp_nonneg : ∀ θ, 0 ≤ p θ := fun θ ↦ by dsimp only [p]; split_ifs <;> norm_num
  obtain ⟨hw, hIrr, hAp, hnu, hq, hf, hp, hTheta_compact, h_cons, h_spec⟩ :=
    w_markov_and_prior p hp_meas hp_mem hp_nonneg
  obtain ⟨hc_joint, hF_joint, hf_joint, hpi_meas, hpos_all,
      hF, hw', hq', hf', hc_meas, hF_meas, hU, hT_meas, hpiStar, ⟨hbvm⟩⟩ :=
    w_bellman_and_bvm p hp_meas hp_mem hp_nonneg
  have hcbvm : ContextualWeightedBvMAssumptions Set.univ wTheta hq' wF hw' wNu p 0 wThetaHat 0 :=
    ⟨w_fisher_eq_one.2, fun N ↦ e1.measurable.comp
      (measurable_const.max (measurable_const.min (measurable_wYbar N))),
      w_clt_thetaHat hw' hq' hf' 0, w_local_bvm_l1 hw' hq' hf' p hp_mem 0⟩
  have hpos_bvm : ∀ h, ∀ ξ ∈ (Set.univ : Set E1), ∀ θ ∈ Metric.ball 0 hbvm.eps, 0 < wF h θ ξ :=
    fun h ξ hξ θ _ ↦ hpos_all h ξ hξ θ
  refine ⟨Set.univ, Set.univ, Set.univ, wTheta, wVarpi, wNu, wQ, wF, p, wC, wDyn, 0, 0, wThetaHat,
    hw, hIrr, hAp, hnu, hq, hf, hp, hTheta_compact, h_cons, h_spec, hc_joint, hF_joint, hf_joint,
    w_fisher_eq_one.2, hF, MeasurableSet.univ, hw', hq', hc_meas, hF_meas, hU,
    (fun x _ u _ ξ _ ↦ w_cost_abs_le x u ξ), hT_meas, wPiStar, hpi_meas, (fun _ _ _ ↦ rfl),
    hpiStar, ⟨hbvm, hpos_bvm⟩, hcbvm,
    hcbvm.toWeightedBvMAssumptions MeasurableSet.univ hnu hf' hf_joint hp hbvm hpos_bvm⟩

end Papers.arxiv_2602_22047
