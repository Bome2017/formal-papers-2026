module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Molodtsov, Alexander Miasnikov,
   Aleksandr Beznosikov, "Hierarchical Mixture-of-Experts with Two-Stage Optimization",
   arXiv:2605.08292 (v1), https://arxiv.org/abs/2605.08292v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08292.Routing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.InformationTheory.Renyi.Entropy

/-!
# Collision Routing Information and Lagrangian Objective Relaxation

Information-theoretic analysis of intra-group concentration regularization and the constrained
optimization formulation of the `Hi-MoE` training objective under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_08292.marginalExpertProb`, `Papers.arxiv_2605_08292.marginalExpertDist`,
  `Papers.arxiv_2605_08292.collisionEntropy`,
  `Papers.arxiv_2605_08292.ofReal_collisionEntropy_eq_pmfRenyiEntropy_two`:
  marginal expert usage probabilities and distribution, collision entropy, and bridge to
  `InformationTheory.pmfRenyiEntropy 2`.
* `Papers.arxiv_2605_08292.expectedRouterNormSq`,
  `Papers.arxiv_2605_08292.condCollisionEntropy`,
  `Papers.arxiv_2605_08292.collisionMutualInfo`,
  `Papers.arxiv_2605_08292.collisionMutualInfo_eq_log_div`,
  `Papers.arxiv_2605_08292.collisionMutualInfo_nonneg`,
  `Papers.arxiv_2605_08292.collisionMutualInfo_eq_log_card_mul`,
  `Papers.arxiv_2605_08292.collisionMutualInfo_lt_iff_of_balanced`:
  conditional collision entropy, collision mutual information, log-ratio identity, nonnegativity,
  and strict monotonicity under balanced expert marginals.
* `Papers.arxiv_2605_08292.uniformRouter`,
  `Papers.arxiv_2605_08292.collisionMutualInfo_uniformRouter`,
  `Papers.arxiv_2605_08292.collisionMutualInfo_eq_zero_iff_ae_uniform_of_balanced`,
  `Papers.arxiv_2605_08292.collisionMutualInfo_pos_iff_inv_card_lt_of_balanced`:
  uniform router baseline and almost-everywhere characterization of specialized balanced routing.
* `Papers.arxiv_2605_08292.systemImbalanceCost`,
  `Papers.arxiv_2605_08292.routingOverlapCost`,
  `Papers.arxiv_2605_08292.IsConstrainedFeasible`,
  `Papers.arxiv_2605_08292.constrainedLagrangian`,
  `Papers.arxiv_2605_08292.lagrangianRelaxation`,
  `Papers.arxiv_2605_08292.expectedHiMoEObjective`,
  `Papers.arxiv_2605_08292.lagrangianRelaxation_eq_expectedHiMoEObjective_add`,
  `Papers.arxiv_2605_08292.lagrangianRelaxation_postTopKWeights_eq`,
  `Papers.arxiv_2605_08292.isMinOn_constrained_of_isMinOn_expectedHiMoEObjective`,
  `Papers.arxiv_2605_08292.exists_joint_nonvacuous_hiMoE_router`:
  constrained imbalance-overlap formulation, Lagrangian relaxation equivalence, weak duality and
  constrained optimality, and intended-domain grouped softmax non-vacuity witness.

## Source correspondence

* `arXiv:2605.08292v1` (`main_arxiv.tex` Sections 4.3--4.4 and Appendix B.2):
  `\label{sec:main:theory-mi}`, and
  `\label{eq:main:constrained}` (`main_arxiv.tex:511-596`, `main_arxiv.tex:1324-1365`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_08292

open MeasureTheory
open scoped BigOperators ENNReal

private theorem norm_toLp_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ ^ 2 = ∑ i : ι, v i ^ 2 := by
  simpa using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)

/-! ### Collision entropy, conditional collision entropy, and collision mutual information -/

/-- Rényi-`2` collision entropy `H_2(p) = -log (∑_{i=1}^N p_i^2)` on `Fin N → ℝ`. -/
noncomputable def collisionEntropy {N : ℕ} (p : Fin N → ℝ) : ℝ := -Real.log (∑ i : Fin N, p i ^ 2)

theorem collisionEntropy_def {N : ℕ} (p : Fin N → ℝ) :
    collisionEntropy p = -Real.log (∑ i : Fin N, p i ^ 2) := by rfl

/-- Casting `collisionEntropy` of `p : PMF (Fin N)` into `ℝ≥0∞` agrees with
`InformationTheory.pmfRenyiEntropy 2 p`. -/
theorem ofReal_collisionEntropy_eq_pmfRenyiEntropy_two {N : ℕ} (p : PMF (Fin N)) :
    ENNReal.ofReal (collisionEntropy fun i ↦ (p i).toReal) =
      InformationTheory.pmfRenyiEntropy 2 p := by
  rw [InformationTheory.pmfRenyiEntropy_fintype (α := 2) two_ne_zero (by norm_num)
    ENNReal.ofNat_ne_top p, collisionEntropy_def]
  congr 1
  have h2 : (2 : ℝ≥0∞).toReal = 2 := rfl
  have hsum : (∑ x : Fin N, (p x).toReal ^ (2 : ℝ)) = ∑ x : Fin N, (p x).toReal ^ 2 :=
    Finset.sum_congr rfl fun x _ ↦ Real.rpow_two (p x).toReal
  rw [h2, hsum]; ring

/-- For `N ≥ 1`, the map `s ↦ log (N · s)` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_log_card_mul (N : ℕ) [NeZero N] :
    StrictMonoOn (fun s : ℝ ↦ Real.log ((N : ℝ) * s)) (Set.Ioi 0) := by
  intro _ hs₁ _ _ hlt
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  exact Real.log_lt_log (mul_pos hN hs₁) (mul_lt_mul_of_pos_left hlt hN)

/-- Token-independent uniform router assigning the simplex barycenter `(N⁻¹) · 1` to each token. -/
noncomputable def uniformRouter {X : Type*} {N : ℕ} [NeZero N] :
    X → Convexity.StdSimplex ℝ (Fin N) := fun _ ↦ Convexity.StdSimplex.barycenter

theorem uniformRouter_def {X : Type*} {N : ℕ} [NeZero N] :
    uniformRouter (X := X) (N := N) = fun _ ↦ Convexity.StdSimplex.barycenter := by rfl

@[simp] theorem weights_uniformRouter_apply {X : Type*} {N : ℕ} [NeZero N] (x : X) (i : Fin N) :
    (uniformRouter (X := X) (N := N) x).weights i = (N : ℝ)⁻¹ := by
  rw [uniformRouter_def]; simp [Convexity.StdSimplex.weights_barycenter_apply]

section MeasureRouting

variable {Ω X : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- Marginal expert usage probability `p(i) = E_X[π_i(X)]` under token law `tok` on `(Ω, μ)`. -/
noncomputable def marginalExpertProb (μ : Measure Ω) (tok : Ω → X)
    (π : X → Fin N → ℝ) (i : Fin N) : ℝ := ∫ ω, π (tok ω) i ∂μ

theorem marginalExpertProb_def (μ : Measure Ω) (tok : Ω → X) (π : X → Fin N → ℝ) :
    marginalExpertProb μ tok π = fun i ↦ ∫ ω, π (tok ω) i ∂μ := by rfl

@[simp] theorem marginalExpertProb_apply (μ : Measure Ω) (tok : Ω → X)
    (π : X → Fin N → ℝ) (i : Fin N) : marginalExpertProb μ tok π i = ∫ ω, π (tok ω) i ∂μ := by rfl

/-- Marginal expert usage probability is nonnegative for nonnegative router weights. -/
theorem marginalExpertProb_nonneg (μ : Measure Ω) (tok : Ω → X) (π : X → Fin N → ℝ)
    (hπ : ∀ x : X, ∀ i : Fin N, 0 ≤ π x i) (i : Fin N) : 0 ≤ marginalExpertProb μ tok π i := by
  rw [marginalExpertProb_apply]; exact integral_nonneg fun ω ↦ hπ (tok ω) i

private theorem neZero_of_prob_stdSimplex (μ : Measure Ω) [IsProbabilityMeasure μ] (tok : Ω → X)
    (π : X → Convexity.StdSimplex ℝ (Fin N)) : NeZero N := by
  have hΩ : Nonempty Ω := by
    by_contra h; rw [not_nonempty_iff] at h
    have h1 : μ Set.univ = 1 := measure_univ
    rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty] at h1; exact zero_ne_one h1
  obtain ⟨ω₀⟩ := hΩ
  have : Nonempty (Fin N) := (π (tok ω₀)).nonempty
  exact ⟨Nat.ne_of_gt (Fintype.card_pos (α := Fin N) |>.trans_eq (Fintype.card_fin N))⟩

private theorem integrable_router_weight (μ : Measure Ω) [IsFiniteMeasure μ] (tok : Ω → X)
    (π : X → Convexity.StdSimplex ℝ (Fin N))
    {i : Fin N} (hmeas : AEMeasurable (fun ω ↦ (π (tok ω)).weights i) μ) :
    Integrable (fun ω ↦ (π (tok ω)).weights i) μ :=
  Integrable.of_mem_Icc 0 1 hmeas <| Filter.Eventually.of_forall fun ω ↦
    ⟨(π (tok ω)).weights_nonneg i, (π (tok ω)).weights_apply_le_one i⟩

private theorem integrable_router_weight_sq (μ : Measure Ω) [IsFiniteMeasure μ] (tok : Ω → X)
    (π : X → Convexity.StdSimplex ℝ (Fin N))
    {i : Fin N} (hmeas : AEMeasurable (fun ω ↦ (π (tok ω)).weights i) μ) :
    Integrable (fun ω ↦ (π (tok ω)).weights i ^ 2) μ := by
  refine Integrable.of_mem_Icc 0 1 (hmeas.pow_const 2) <| Filter.Eventually.of_forall fun ω ↦ ?_
  have h0 := (π (tok ω)).weights_nonneg i
  have h1 := (π (tok ω)).weights_apply_le_one i
  exact ⟨sq_nonneg _, by nlinarith⟩

private theorem integrable_router_norm_sq (μ : Measure Ω) [IsFiniteMeasure μ] (tok : Ω → X)
    (π : X → Convexity.StdSimplex ℝ (Fin N))
    (hmeas : ∀ i : Fin N, AEMeasurable (fun ω ↦ (π (tok ω)).weights i) μ) :
    Integrable
      (fun ω ↦ ‖(WithLp.toLp 2 ⇑(π (tok ω)).weights : EuclideanSpace ℝ (Fin N))‖ ^ 2) μ :=
  (integrable_finsetSum Finset.univ fun i _ ↦ integrable_router_weight_sq μ tok π (hmeas i)).congr
    (Filter.Eventually.of_forall fun ω ↦ (norm_toLp_sq ⇑(π (tok ω)).weights).symm)

/-- Under a probability measure, marginal expert probabilities of a simplex router sum to `1`. -/
theorem sum_marginalExpertProb_eq_one (μ : Measure Ω) [IsProbabilityMeasure μ] (tok : Ω → X)
    (π : X → Convexity.StdSimplex ℝ (Fin N))
    (hmeas : ∀ i : Fin N, AEMeasurable (fun ω ↦ (π (tok ω)).weights i) μ) :
    ∑ i : Fin N, marginalExpertProb μ tok (fun x ↦ ⇑(π x).weights) i = 1 := by
  simp_rw [marginalExpertProb_apply]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ integrable_router_weight μ tok π (hmeas i)]
  have htot : (fun ω ↦ ∑ i : Fin N, (π (tok ω)).weights i) = fun _ ↦ (1 : ℝ) :=
    funext fun ω ↦ (π (tok ω)).total_of_fintype
  rw [htot, integral_const]; simp

/-- Marginal expert usage distribution in `Convexity.StdSimplex ℝ (Fin N)`. -/
noncomputable def marginalExpertDist (μ : Measure Ω) [IsProbabilityMeasure μ] (tok : Ω → X)
    (π : X → Convexity.StdSimplex ℝ (Fin N))
    (hmeas : ∀ i : Fin N, AEMeasurable (fun ω ↦ (π (tok ω)).weights i) μ) :
    Convexity.StdSimplex ℝ (Fin N) :=
  mkStdSimplex (marginalExpertProb μ tok fun x ↦ ⇑(π x).weights)
    (fun i ↦ marginalExpertProb_nonneg μ tok (fun x ↦ ⇑(π x).weights)
      (fun x j ↦ (π x).weights_nonneg j) i)
    (sum_marginalExpertProb_eq_one μ tok π hmeas)

@[simp] theorem weights_marginalExpertDist_apply (μ : Measure Ω) [IsProbabilityMeasure μ]
    (tok : Ω → X) (π : X → Convexity.StdSimplex ℝ (Fin N))
    (hmeas : ∀ i : Fin N, AEMeasurable (fun ω ↦ (π (tok ω)).weights i) μ) (i : Fin N) :
    (marginalExpertDist μ tok π hmeas).weights i =
      marginalExpertProb μ tok (fun x ↦ ⇑(π x).weights) i := by
  unfold marginalExpertDist; rw [weights_mkStdSimplex_apply]

/-- Expected squared Euclidean `ℓ₂` router norm `E_X[‖π(X)‖₂²]`. -/
noncomputable def expectedRouterNormSq (μ : Measure Ω) (tok : Ω → X) (π : X → Fin N → ℝ) : ℝ :=
  ∫ ω, ‖(WithLp.toLp 2 (π (tok ω)) : EuclideanSpace ℝ (Fin N))‖ ^ 2 ∂μ

theorem expectedRouterNormSq_def (μ : Measure Ω) (tok : Ω → X) (π : X → Fin N → ℝ) :
    expectedRouterNormSq μ tok π =
      ∫ ω, ‖(WithLp.toLp 2 (π (tok ω)) : EuclideanSpace ℝ (Fin N))‖ ^ 2 ∂μ := by rfl

/-- `expectedRouterNormSq` equals the expected coordinatewise sum of squared routing weights. -/
theorem expectedRouterNormSq_eq_integral_sum_sq (μ : Measure Ω) (tok : Ω → X)
    (π : X → Fin N → ℝ) : expectedRouterNormSq μ tok π = ∫ ω, ∑ i : Fin N, π (tok ω) i ^ 2 ∂μ := by
  simp_rw [expectedRouterNormSq_def, norm_toLp_sq]

/-- Domain-guard lower bound `N⁻¹ ≤ expectedRouterNormSq` for a measurable simplex router. -/
theorem inv_card_le_expectedRouterNormSq (μ : Measure Ω) [IsProbabilityMeasure μ] (tok : Ω → X)
    (π : X → Convexity.StdSimplex ℝ (Fin N))
    (hmeas : ∀ i : Fin N, AEMeasurable (fun ω ↦ (π (tok ω)).weights i) μ) :
    (N : ℝ)⁻¹ ≤ expectedRouterNormSq μ tok (fun x ↦ ⇑(π x).weights) := by
  rw [expectedRouterNormSq_def]
  refine (by simp [integral_const] : (N : ℝ)⁻¹ = ∫ _ : Ω, (N : ℝ)⁻¹ ∂μ).trans_le ?_
  exact integral_mono (integrable_const _) (integrable_router_norm_sq μ tok π hmeas) fun ω ↦ by
    simpa using inv_card_le_norm_sq_of_stdSimplex (π (tok ω))

/-- Domain-guard upper bound `expectedRouterNormSq ≤ 1` for a measurable simplex router. -/
theorem expectedRouterNormSq_le_one (μ : Measure Ω) [IsProbabilityMeasure μ] (tok : Ω → X)
    (π : X → Convexity.StdSimplex ℝ (Fin N))
    (hmeas : ∀ i : Fin N, AEMeasurable (fun ω ↦ (π (tok ω)).weights i) μ) :
    expectedRouterNormSq μ tok (fun x ↦ ⇑(π x).weights) ≤ 1 := by
  rw [expectedRouterNormSq_def]
  exact (integral_mono (integrable_router_norm_sq μ tok π hmeas) (integrable_const 1)
    fun ω ↦ norm_sq_le_one_of_stdSimplex (π (tok ω))).trans_eq (by simp [integral_const])

/-- Strict positivity `0 < expectedRouterNormSq` guarding `Real.log` away from `≤ 0`. -/
theorem expectedRouterNormSq_pos (μ : Measure Ω) [IsProbabilityMeasure μ] (tok : Ω → X)
    (π : X → Convexity.StdSimplex ℝ (Fin N))
    (hmeas : ∀ i : Fin N, AEMeasurable (fun ω ↦ (π (tok ω)).weights i) μ) :
    0 < expectedRouterNormSq μ tok (fun x ↦ ⇑(π x).weights) := by
  have : NeZero N := neZero_of_prob_stdSimplex μ tok π
  exact (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).trans_le
    (inv_card_le_expectedRouterNormSq μ tok π hmeas)

private theorem inv_card_le_sum_marginalExpertProb_sq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (tok : Ω → X) (π : X → Convexity.StdSimplex ℝ (Fin N))
    (hmeas : ∀ i : Fin N, AEMeasurable (fun ω ↦ (π (tok ω)).weights i) μ) :
    (N : ℝ)⁻¹ ≤ ∑ i : Fin N, marginalExpertProb μ tok (fun x ↦ ⇑(π x).weights) i ^ 2 := by
  simpa [norm_toLp_sq, weights_marginalExpertDist_apply] using
    inv_card_le_norm_sq_of_stdSimplex (marginalExpertDist μ tok π hmeas)

/-- Conditional collision entropy `H_2(E | X) = -log E_X[‖π(X)‖₂²]`. -/
noncomputable def condCollisionEntropy (μ : Measure Ω) (tok : Ω → X) (π : X → Fin N → ℝ) : ℝ :=
  -Real.log (expectedRouterNormSq μ tok π)

theorem condCollisionEntropy_def (μ : Measure Ω) (tok : Ω → X) (π : X → Fin N → ℝ) :
    condCollisionEntropy μ tok π = -Real.log (expectedRouterNormSq μ tok π) := by rfl

/-- Sum-of-squares form `H_2(E | X) = -log E_X[∑_{i=1}^N π_i(X)^2]` of `condCollisionEntropy`. -/
theorem condCollisionEntropy_eq_neg_log_integral_sum_sq (μ : Measure Ω) (tok : Ω → X)
    (π : X → Fin N → ℝ) :
    condCollisionEntropy μ tok π = -Real.log (∫ ω, ∑ i : Fin N, π (tok ω) i ^ 2 ∂μ) := by
  rw [condCollisionEntropy_def, expectedRouterNormSq_eq_integral_sum_sq]

/-- Collision mutual information `I_2(X; E) = H_2(E) - H_2(E | X)`. -/
noncomputable def collisionMutualInfo (μ : Measure Ω) (tok : Ω → X) (π : X → Fin N → ℝ) : ℝ :=
  collisionEntropy (marginalExpertProb μ tok π) - condCollisionEntropy μ tok π

theorem collisionMutualInfo_def (μ : Measure Ω) (tok : Ω → X) (π : X → Fin N → ℝ) :
    collisionMutualInfo μ tok π =
      collisionEntropy (marginalExpertProb μ tok π) - condCollisionEntropy μ tok π := by rfl

/-- Expected squared router norm dominates the sum of squared marginal expert probabilities. -/
theorem sum_marginalExpertProb_sq_le_expectedRouterNormSq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (tok : Ω → X) (π : X → Convexity.StdSimplex ℝ (Fin N))
    (hmeas : ∀ i : Fin N, AEMeasurable (fun ω ↦ (π (tok ω)).weights i) μ) :
    ∑ i : Fin N, marginalExpertProb μ tok (fun x ↦ ⇑(π x).weights) i ^ 2 ≤
      expectedRouterNormSq μ tok (fun x ↦ ⇑(π x).weights) := by
  have hsum_eq : expectedRouterNormSq μ tok (fun x ↦ ⇑(π x).weights) =
      ∑ i : Fin N, ∫ ω, (π (tok ω)).weights i ^ 2 ∂μ := by
    rw [expectedRouterNormSq_eq_integral_sum_sq]
    exact integral_finsetSum Finset.univ fun i _ ↦ integrable_router_weight_sq μ tok π (hmeas i)
  have hdiff : expectedRouterNormSq μ tok (fun x ↦ ⇑(π x).weights) -
      ∑ i : Fin N, marginalExpertProb μ tok (fun x ↦ ⇑(π x).weights) i ^ 2 =
      ∑ i : Fin N, ∫ ω,
        ((π (tok ω)).weights i - marginalExpertProb μ tok (fun x ↦ ⇑(π x).weights) i) ^ 2 ∂μ := by
    rw [hsum_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set m := marginalExpertProb μ tok (fun x ↦ ⇑(π x).weights) i
    have hf := integrable_router_weight μ tok π (hmeas i)
    have hf2 := integrable_router_weight_sq μ tok π (hmeas i)
    have hlin : Integrable (fun ω ↦ 2 * m * (π (tok ω)).weights i) μ := hf.const_mul (2 * m)
    have hsub : Integrable (fun ω ↦
        (π (tok ω)).weights i ^ 2 - 2 * m * (π (tok ω)).weights i) μ := hf2.sub hlin
    have hexp : (fun ω ↦ ((π (tok ω)).weights i - m) ^ 2) =
        fun ω ↦ ((π (tok ω)).weights i ^ 2 - 2 * m * (π (tok ω)).weights i) + m ^ 2 :=
      funext fun _ ↦ by ring
    rw [hexp, integral_add hsub (integrable_const (m ^ 2)), integral_sub hf2 hlin,
      integral_const_mul, integral_const]
    have hm : ∫ ω, (π (tok ω)).weights i ∂μ = m := rfl
    simp only [probReal_univ, smul_eq_mul, one_mul, hm]; ring
  have hnn : 0 ≤ ∑ i : Fin N, ∫ ω,
      ((π (tok ω)).weights i - marginalExpertProb μ tok (fun x ↦ ⇑(π x).weights) i) ^ 2 ∂μ :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- Log-ratio identity `I_2(X; E) = log (E[‖π(X)‖₂²] / ∑_i p(i)^2)`. -/
theorem collisionMutualInfo_eq_log_div (μ : Measure Ω) [IsProbabilityMeasure μ] (tok : Ω → X)
    (π : X → Convexity.StdSimplex ℝ (Fin N))
    (hmeas : ∀ i : Fin N, AEMeasurable (fun ω ↦ (π (tok ω)).weights i) μ) :
    collisionMutualInfo μ tok (fun x ↦ ⇑(π x).weights) =
      Real.log (expectedRouterNormSq μ tok (fun x ↦ ⇑(π x).weights) /
        ∑ i : Fin N, marginalExpertProb μ tok (fun x ↦ ⇑(π x).weights) i ^ 2) := by
  have : NeZero N := neZero_of_prob_stdSimplex μ tok π
  have hnum_pos := expectedRouterNormSq_pos μ tok π hmeas
  have hden_pos := (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).trans_le
    (inv_card_le_sum_marginalExpertProb_sq μ tok π hmeas)
  rw [collisionMutualInfo_def, collisionEntropy_def, condCollisionEntropy_def,
    Real.log_div hnum_pos.ne' hden_pos.ne']; ring

/-- Nonnegativity `0 ≤ I_2(X; E)` of collision mutual information on a probability space. -/
theorem collisionMutualInfo_nonneg (μ : Measure Ω) [IsProbabilityMeasure μ] (tok : Ω → X)
    (π : X → Convexity.StdSimplex ℝ (Fin N))
    (hmeas : ∀ i : Fin N, AEMeasurable (fun ω ↦ (π (tok ω)).weights i) μ) :
    0 ≤ collisionMutualInfo μ tok (fun x ↦ ⇑(π x).weights) := by
  have : NeZero N := neZero_of_prob_stdSimplex μ tok π
  have hden_pos := (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).trans_le
    (inv_card_le_sum_marginalExpertProb_sq μ tok π hmeas)
  rw [collisionMutualInfo_eq_log_div μ tok π hmeas]
  exact Real.log_nonneg
    ((one_le_div hden_pos).mpr (sum_marginalExpertProb_sq_le_expectedRouterNormSq μ tok π hmeas))

/-! ### Balanced marginals and uniform routing baseline -/

/-- Under balanced marginal expert usage `p(i) = N⁻¹`, `I_2(X; E) = log (N · E_X[‖π(X)‖₂²])`. -/
theorem collisionMutualInfo_eq_log_card_mul (μ : Measure Ω) [IsProbabilityMeasure μ] (tok : Ω → X)
    (π : X → Convexity.StdSimplex ℝ (Fin N))
    (hmeas : ∀ i : Fin N, AEMeasurable (fun ω ↦ (π (tok ω)).weights i) μ)
    (hbal : ∀ i : Fin N, marginalExpertProb μ tok (fun x ↦ ⇑(π x).weights) i = (N : ℝ)⁻¹) :
    collisionMutualInfo μ tok (fun x ↦ ⇑(π x).weights) =
      Real.log ((N : ℝ) * expectedRouterNormSq μ tok (fun x ↦ ⇑(π x).weights)) := by
  have : NeZero N := neZero_of_prob_stdSimplex μ tok π
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum :
      ∑ i : Fin N, marginalExpertProb μ tok (fun x ↦ ⇑(π x).weights) i ^ 2 = (N : ℝ)⁻¹ := by
    calc
      ∑ i : Fin N, marginalExpertProb μ tok (fun x ↦ ⇑(π x).weights) i ^ 2
          = ∑ _i : Fin N, ((N : ℝ)⁻¹) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by rw [hbal i]
      _ = (N : ℝ) * ((N : ℝ)⁻¹) ^ 2 := by simp
      _ = (N : ℝ)⁻¹ := by field_simp [hN]
  rw [collisionMutualInfo_eq_log_div μ tok π hmeas, hsum, div_inv_eq_mul, mul_comm]

/-- Between any two balanced-marginal simplex routers, collision mutual information is strictly
larger if and only if `expectedRouterNormSq` is strictly larger. -/
theorem collisionMutualInfo_lt_iff_of_balanced (μ : Measure Ω) [IsProbabilityMeasure μ]
    (tok : Ω → X) (π₁ π₂ : X → Convexity.StdSimplex ℝ (Fin N))
    (hmeas₁ : ∀ i : Fin N, AEMeasurable (fun ω ↦ (π₁ (tok ω)).weights i) μ)
    (hmeas₂ : ∀ i : Fin N, AEMeasurable (fun ω ↦ (π₂ (tok ω)).weights i) μ)
    (hbal₁ : ∀ i : Fin N, marginalExpertProb μ tok (fun x ↦ ⇑(π₁ x).weights) i = (N : ℝ)⁻¹)
    (hbal₂ : ∀ i : Fin N, marginalExpertProb μ tok (fun x ↦ ⇑(π₂ x).weights) i = (N : ℝ)⁻¹) :
    collisionMutualInfo μ tok (fun x ↦ ⇑(π₁ x).weights) <
        collisionMutualInfo μ tok (fun x ↦ ⇑(π₂ x).weights) ↔
      expectedRouterNormSq μ tok (fun x ↦ ⇑(π₁ x).weights) <
        expectedRouterNormSq μ tok (fun x ↦ ⇑(π₂ x).weights) := by
  have : NeZero N := neZero_of_prob_stdSimplex μ tok π₁
  rw [collisionMutualInfo_eq_log_card_mul μ tok π₁ hmeas₁ hbal₁,
    collisionMutualInfo_eq_log_card_mul μ tok π₂ hmeas₂ hbal₂]
  exact (strictMonoOn_log_card_mul N).lt_iff_lt
    (expectedRouterNormSq_pos μ tok π₁ hmeas₁) (expectedRouterNormSq_pos μ tok π₂ hmeas₂)

/-- Uniform routing has balanced marginal expert usage `N⁻¹` on every probability space. -/
theorem marginalExpertProb_uniformRouter [NeZero N] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (tok : Ω → X) (i : Fin N) :
    marginalExpertProb μ tok (fun x ↦ ⇑(uniformRouter (X := X) (N := N) x).weights) i =
      (N : ℝ)⁻¹ := by simp [marginalExpertProb_apply, integral_const]

/-- Uniform routing attains the minimum expected squared Euclidean norm `N⁻¹`. -/
theorem expectedRouterNormSq_uniformRouter [NeZero N] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (tok : Ω → X) :
    expectedRouterNormSq μ tok (fun x ↦ ⇑(uniformRouter (X := X) (N := N) x).weights) =
      (N : ℝ)⁻¹ := by
  have : Nonempty (Fin N) := ⟨0⟩
  rw [expectedRouterNormSq_def]
  have hconst : (fun ω : Ω ↦
      ‖(WithLp.toLp 2 ⇑(uniformRouter (X := X) (N := N) (tok ω)).weights :
        EuclideanSpace ℝ (Fin N))‖ ^ 2) = fun _ ↦ (N : ℝ)⁻¹ :=
    funext fun _ ↦ by
      rw [uniformRouter_def]
      exact (norm_toLp_barycenter_sq (ι := Fin N)).trans (by simp)
  rw [hconst, integral_const]; simp

/-- Token-independent uniform routing yields zero collision mutual information `I_2(X; E) = 0`. -/
theorem collisionMutualInfo_uniformRouter [NeZero N] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (tok : Ω → X) :
    collisionMutualInfo μ tok (fun x ↦ ⇑(uniformRouter (X := X) (N := N) x).weights) = 0 := by
  have hmeas : ∀ i : Fin N,
      AEMeasurable (fun ω : Ω ↦ (uniformRouter (X := X) (N := N) (tok ω)).weights i) μ :=
    fun _ ↦ by simp only [weights_uniformRouter_apply]; exact aemeasurable_const
  rw [collisionMutualInfo_eq_log_card_mul μ tok uniformRouter hmeas
    (marginalExpertProb_uniformRouter μ tok), expectedRouterNormSq_uniformRouter μ tok,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), Real.log_one]

/-- Under balanced marginals `p(i) = N⁻¹`, collision mutual information vanishes if and only if
`expectedRouterNormSq = N⁻¹`, and if and only if the router is `μ`-almost everywhere uniform. -/
theorem collisionMutualInfo_eq_zero_iff_ae_uniform_of_balanced (μ : Measure Ω)
    [IsProbabilityMeasure μ] (tok : Ω → X) (π : X → Convexity.StdSimplex ℝ (Fin N))
    (hmeas : ∀ i : Fin N, AEMeasurable (fun ω ↦ (π (tok ω)).weights i) μ)
    (hbal : ∀ i : Fin N, marginalExpertProb μ tok (fun x ↦ ⇑(π x).weights) i = (N : ℝ)⁻¹) :
    (collisionMutualInfo μ tok (fun x ↦ ⇑(π x).weights) = 0 ↔
        expectedRouterNormSq μ tok (fun x ↦ ⇑(π x).weights) = (N : ℝ)⁻¹) ∧
      (collisionMutualInfo μ tok (fun x ↦ ⇑(π x).weights) = 0 ↔
        ∀ᵐ ω ∂μ, ∀ i : Fin N, (π (tok ω)).weights i = (N : ℝ)⁻¹) := by
  have : NeZero N := neZero_of_prob_stdSimplex μ tok π
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hprod_pos := mul_pos hNpos (expectedRouterNormSq_pos μ tok π hmeas)
  have hfirst : collisionMutualInfo μ tok (fun x ↦ ⇑(π x).weights) = 0 ↔
      expectedRouterNormSq μ tok (fun x ↦ ⇑(π x).weights) = (N : ℝ)⁻¹ := by
    rw [collisionMutualInfo_eq_log_card_mul μ tok π hmeas hbal, Real.log_eq_zero]
    refine ⟨?_, fun hs ↦ Or.inr (Or.inl (by rw [hs, mul_inv_cancel₀ hNpos.ne']))⟩
    rintro (h0 | h1 | hneg1)
    · linarith
    · exact eq_inv_of_mul_eq_one_right h1
    · linarith
  have hae_iff : expectedRouterNormSq μ tok (fun x ↦ ⇑(π x).weights) = (N : ℝ)⁻¹ ↔
      ∀ᵐ ω ∂μ, ∀ i : Fin N, (π (tok ω)).weights i = (N : ℝ)⁻¹ := by
    rw [expectedRouterNormSq_def]
    have hle : (fun _ : Ω ↦ (N : ℝ)⁻¹) ≤ᵐ[μ]
        fun ω ↦ ‖(WithLp.toLp 2 ⇑(π (tok ω)).weights : EuclideanSpace ℝ (Fin N))‖ ^ 2 :=
      Filter.Eventually.of_forall fun ω ↦ by
        simpa using inv_card_le_norm_sq_of_stdSimplex (π (tok ω))
    have hint_const : ∫ _ : Ω, (N : ℝ)⁻¹ ∂μ = (N : ℝ)⁻¹ := by simp [integral_const]
    constructor
    · intro heq
      have hae := (integral_eq_iff_of_ae_le (integrable_const _)
        (integrable_router_norm_sq μ tok π hmeas) hle).mp (hint_const.trans heq.symm)
      filter_upwards [hae] with ω hω
      simpa using (norm_sq_eq_inv_card_iff (π (tok ω))).mp (by simpa using hω.symm)
    · intro hae
      have hae_norm :
          (fun ω ↦ ‖(WithLp.toLp 2 ⇑(π (tok ω)).weights : EuclideanSpace ℝ (Fin N))‖ ^ 2)
            =ᵐ[μ] fun _ : Ω ↦ (N : ℝ)⁻¹ := by
        filter_upwards [hae] with ω hω
        simpa using (norm_sq_eq_inv_card_iff (π (tok ω))).mpr (by simpa using hω)
      rw [integral_congr_ae hae_norm, hint_const]
  exact ⟨hfirst, hfirst.trans hae_iff⟩

/-- Under balanced marginals `p(i) = N⁻¹`, collision mutual information is strictly positive if
and only if `expectedRouterNormSq` strictly exceeds `N⁻¹`. -/
theorem collisionMutualInfo_pos_iff_inv_card_lt_of_balanced (μ : Measure Ω)
    [IsProbabilityMeasure μ] (tok : Ω → X) (π : X → Convexity.StdSimplex ℝ (Fin N))
    (hmeas : ∀ i : Fin N, AEMeasurable (fun ω ↦ (π (tok ω)).weights i) μ)
    (hbal : ∀ i : Fin N, marginalExpertProb μ tok (fun x ↦ ⇑(π x).weights) i = (N : ℝ)⁻¹) :
    0 < collisionMutualInfo μ tok (fun x ↦ ⇑(π x).weights) ↔
      (N : ℝ)⁻¹ < expectedRouterNormSq μ tok (fun x ↦ ⇑(π x).weights) := by
  have h0 := (collisionMutualInfo_eq_zero_iff_ae_uniform_of_balanced μ tok π hmeas hbal).1
  exact ⟨fun hpos ↦ lt_of_le_of_ne (inv_card_le_expectedRouterNormSq μ tok π hmeas)
      fun hEq ↦ hpos.ne' (h0.mpr hEq.symm),
    fun hlt ↦ lt_of_le_of_ne (collisionMutualInfo_nonneg μ tok π hmeas)
      fun hEq ↦ hlt.ne' (h0.mp hEq.symm)⟩

/-! ### Constrained balance-specialization problem and Lagrangian relaxation -/

/-- System/group imbalance proxy cost `𝒞_sys = E[‖π̃(X)‖₂²]`. -/
noncomputable def systemImbalanceCost (μ : Measure Ω) (tok : Ω → X) (πTilde : X → Fin N → ℝ) : ℝ :=
  ∫ ω, ‖(WithLp.toLp 2 (πTilde (tok ω)) : EuclideanSpace ℝ (Fin N))‖ ^ 2 ∂μ

theorem systemImbalanceCost_def (μ : Measure Ω) (tok : Ω → X) (πTilde : X → Fin N → ℝ) :
    systemImbalanceCost μ tok πTilde =
      ∫ ω, ‖(WithLp.toLp 2 (πTilde (tok ω)) : EuclideanSpace ℝ (Fin N))‖ ^ 2 ∂μ := by rfl

/-- `systemImbalanceCost` is nonnegative. -/
theorem systemImbalanceCost_nonneg (μ : Measure Ω) (tok : Ω → X) (πTilde : X → Fin N → ℝ) :
    0 ≤ systemImbalanceCost μ tok πTilde := by
  rw [systemImbalanceCost_def]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Routing overlap cost `𝒞_ov = E[1 - ‖π(X)‖₂²]`. -/
noncomputable def routingOverlapCost (μ : Measure Ω) (tok : Ω → X) (π : X → Fin N → ℝ) : ℝ :=
  ∫ ω, (1 - ‖(WithLp.toLp 2 (π (tok ω)) : EuclideanSpace ℝ (Fin N))‖ ^ 2) ∂μ

theorem routingOverlapCost_def (μ : Measure Ω) (tok : Ω → X) (π : X → Fin N → ℝ) :
    routingOverlapCost μ tok π =
      ∫ ω, (1 - ‖(WithLp.toLp 2 (π (tok ω)) : EuclideanSpace ℝ (Fin N))‖ ^ 2) ∂μ := by rfl

/-- On a probability space, `routingOverlapCost` equals `1 - expectedRouterNormSq` whenever the
squared router norm is integrable. -/
theorem routingOverlapCost_eq_one_sub_expectedRouterNormSq (μ : Measure Ω)
    [IsProbabilityMeasure μ] (tok : Ω → X) (π : X → Fin N → ℝ)
    (hInt : Integrable
      (fun ω ↦ ‖(WithLp.toLp 2 (π (tok ω)) : EuclideanSpace ℝ (Fin N))‖ ^ 2) μ) :
    routingOverlapCost μ tok π = 1 - expectedRouterNormSq μ tok π := by
  rw [routingOverlapCost_def, expectedRouterNormSq_def, integral_sub (integrable_const 1) hInt,
    integral_const]; simp

/-- Feasibility predicate for the constrained optimization problem: integrable squared-norm
routing costs satisfying `𝒞_sys ≤ εSys` and `𝒞_ov ≤ εOv`. -/
def IsConstrainedFeasible (μ : Measure Ω) (tok : Ω → X) (εSys εOv : ℝ)
    (πTilde π : X → Fin N → ℝ) : Prop :=
  Integrable (fun ω ↦ ‖(WithLp.toLp 2 (πTilde (tok ω)) : EuclideanSpace ℝ (Fin N))‖ ^ 2) μ ∧
    Integrable
      (fun ω ↦ 1 - ‖(WithLp.toLp 2 (π (tok ω)) : EuclideanSpace ℝ (Fin N))‖ ^ 2) μ ∧
    systemImbalanceCost μ tok πTilde ≤ εSys ∧
    routingOverlapCost μ tok π ≤ εOv

@[simp] theorem isConstrainedFeasible_iff (μ : Measure Ω) (tok : Ω → X) (εSys εOv : ℝ)
    (πTilde π : X → Fin N → ℝ) :
    IsConstrainedFeasible μ tok εSys εOv πTilde π ↔
      Integrable (fun ω ↦ ‖(WithLp.toLp 2 (πTilde (tok ω)) : EuclideanSpace ℝ (Fin N))‖ ^ 2) μ ∧
        Integrable
          (fun ω ↦ 1 - ‖(WithLp.toLp 2 (π (tok ω)) : EuclideanSpace ℝ (Fin N))‖ ^ 2) μ ∧
        systemImbalanceCost μ tok πTilde ≤ εSys ∧
        routingOverlapCost μ tok π ≤ εOv := by rfl

/-- Full Lagrangian `ℒ_task + ℒ_load + lamInter · (𝒞_sys - εSys) + lamIntra · (𝒞_ov - εOv)`. -/
noncomputable def constrainedLagrangian (μ : Measure Ω) (tok : Ω → X)
    (lossTask lossLoad εSys εOv lamInter lamIntra : ℝ) (πTilde π : X → Fin N → ℝ) : ℝ :=
  lossTask + lossLoad + lamInter * (systemImbalanceCost μ tok πTilde - εSys) +
    lamIntra * (routingOverlapCost μ tok π - εOv)

theorem constrainedLagrangian_def (μ : Measure Ω) (tok : Ω → X)
    (lossTask lossLoad εSys εOv lamInter lamIntra : ℝ) (πTilde π : X → Fin N → ℝ) :
    constrainedLagrangian μ tok lossTask lossLoad εSys εOv lamInter lamIntra πTilde π =
      lossTask + lossLoad + lamInter * (systemImbalanceCost μ tok πTilde - εSys) +
        lamIntra * (routingOverlapCost μ tok π - εOv) := by rfl

/-- Threshold-free Lagrangian relaxation
`ℒ_task + ℒ_load + lamInter · E[‖π̃(X)‖₂²] + lamIntra · E[1 - ‖π(X)‖₂²]`. -/
noncomputable def lagrangianRelaxation (μ : Measure Ω) (tok : Ω → X)
    (lossTask lossLoad lamInter lamIntra : ℝ) (πTilde π : X → Fin N → ℝ) : ℝ :=
  lossTask + lossLoad + lamInter * systemImbalanceCost μ tok πTilde +
    lamIntra * routingOverlapCost μ tok π

theorem lagrangianRelaxation_def (μ : Measure Ω) (tok : Ω → X)
    (lossTask lossLoad lamInter lamIntra : ℝ) (πTilde π : X → Fin N → ℝ) :
    lagrangianRelaxation μ tok lossTask lossLoad lamInter lamIntra πTilde π =
      lossTask + lossLoad + lamInter * systemImbalanceCost μ tok πTilde +
        lamIntra * routingOverlapCost μ tok π := by rfl

/-- Population `Hi-MoE` objective `ℒ_task + ℒ_load + E[ℛ_inter(X) + ℛ_intra(X)]`. -/
noncomputable def expectedHiMoEObjective (μ : Measure Ω) (tok : Ω → X)
    (lossTask lossLoad lamInter lamIntra : ℝ) (πTilde π : X → Fin N → ℝ) : ℝ :=
  lossTask + lossLoad +
    ∫ ω, (interGroupReg lamInter (πTilde (tok ω)) + intraGroupReg lamIntra (π (tok ω))) ∂μ

theorem expectedHiMoEObjective_def (μ : Measure Ω) (tok : Ω → X)
    (lossTask lossLoad lamInter lamIntra : ℝ) (πTilde π : X → Fin N → ℝ) :
    expectedHiMoEObjective μ tok lossTask lossLoad lamInter lamIntra πTilde π =
      lossTask + lossLoad +
        ∫ ω, (interGroupReg lamInter (πTilde (tok ω)) +
          intraGroupReg lamIntra (π (tok ω))) ∂μ := by rfl

/-- Under integrability of both squared routing norms, `expectedHiMoEObjective` splits via
`hiMoEObjective` into task loss, load loss, expected `intraGroupReg`, and expected
`interGroupReg`. -/
theorem expectedHiMoEObjective_eq_hiMoEObjective (μ : Measure Ω) (tok : Ω → X)
    (lossTask lossLoad lamInter lamIntra : ℝ) (πTilde π : X → Fin N → ℝ)
    (hIntSys : Integrable
      (fun ω ↦ ‖(WithLp.toLp 2 (πTilde (tok ω)) : EuclideanSpace ℝ (Fin N))‖ ^ 2) μ)
    (hInt : Integrable
      (fun ω ↦ ‖(WithLp.toLp 2 (π (tok ω)) : EuclideanSpace ℝ (Fin N))‖ ^ 2) μ) :
    expectedHiMoEObjective μ tok lossTask lossLoad lamInter lamIntra πTilde π =
      hiMoEObjective lossTask lossLoad
        (∫ ω, intraGroupReg lamIntra (π (tok ω)) ∂μ)
        (∫ ω, interGroupReg lamInter (πTilde (tok ω)) ∂μ) := by
  have h1 : Integrable (fun ω ↦ interGroupReg lamInter (πTilde (tok ω))) μ := by
    simp_rw [interGroupReg_def]; exact hIntSys.const_mul lamInter
  have h2 : Integrable (fun ω ↦ intraGroupReg lamIntra (π (tok ω))) μ := by
    simp_rw [intraGroupReg_def]; exact hInt.const_mul (-lamIntra)
  rw [expectedHiMoEObjective_def, hiMoEObjective_def, integral_add h1 h2]
  ring

/-- On a probability space, `lagrangianRelaxation` equals `expectedHiMoEObjective + lamIntra`
whenever both squared routing norms are integrable. -/
theorem lagrangianRelaxation_eq_expectedHiMoEObjective_add (μ : Measure Ω)
    [IsProbabilityMeasure μ] (tok : Ω → X) (lossTask lossLoad lamInter lamIntra : ℝ)
    (πTilde π : X → Fin N → ℝ)
    (hIntSys : Integrable
      (fun ω ↦ ‖(WithLp.toLp 2 (πTilde (tok ω)) : EuclideanSpace ℝ (Fin N))‖ ^ 2) μ)
    (hInt : Integrable
      (fun ω ↦ ‖(WithLp.toLp 2 (π (tok ω)) : EuclideanSpace ℝ (Fin N))‖ ^ 2) μ) :
    lagrangianRelaxation μ tok lossTask lossLoad lamInter lamIntra πTilde π =
      expectedHiMoEObjective μ tok lossTask lossLoad lamInter lamIntra πTilde π + lamIntra := by
  rw [lagrangianRelaxation_def, routingOverlapCost_eq_one_sub_expectedRouterNormSq μ tok π hInt,
    expectedHiMoEObjective_eq_hiMoEObjective μ tok lossTask lossLoad lamInter lamIntra πTilde π
      hIntSys hInt,
    hiMoEObjective_def]
  simp_rw [intraGroupReg_def, interGroupReg_def]
  rw [integral_const_mul, integral_const_mul,
    ← expectedRouterNormSq_def, ← systemImbalanceCost_def]
  ring

private theorem measurableSet_eq_groupTopKSet {N : ℕ} (G : Finset (Fin N)) :
    ∀ (k : ℕ) (S : Finset (Fin N)),
      MeasurableSet {p : Fin N → ℝ | groupTopKSet p G k = S}
  | 0, S => by
    have hEq : {p : Fin N → ℝ | groupTopKSet p G 0 = S} =
        {p : Fin N → ℝ | (∅ : Finset (Fin N)) = S} := by
      ext p; simp
    rw [hEq]; exact MeasurableSet.const (∅ = S)
  | k + 1, S => by
    classical
    have hEq : {p : Fin N → ℝ | groupTopKSet p G (k + 1) = S} =
        ⋃ T : Finset (Fin N),
          {p : Fin N → ℝ | groupTopKSet p G k = T} ∩
            ({p : Fin N → ℝ | G \ T = ∅ ∧ T = S} ∪
              ⋃ i₀ ∈ G \ T,
                (⋂ j ∈ G \ T, {p : Fin N → ℝ | p j ≤ p i₀}) ∩
                  (⋂ j ∈ (G \ T).filter (· < i₀), {p : Fin N → ℝ | p j < p i₀}) ∩
                  {p : Fin N → ℝ | insert i₀ T = S}) := by
      ext p
      simp only [Set.mem_ofPred, groupTopKSet_succ_eq_iff, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_union, Set.mem_iInter, Finset.mem_filter]
      constructor
      · intro h
        refine ⟨groupTopKSet p G k, rfl, ?_⟩
        rcases h with h1 | ⟨i₀, hi₀, hle, hlt, hins⟩
        · exact Or.inl h1
        · exact Or.inr ⟨i₀, hi₀, ⟨hle, fun j ⟨hj, hjlt⟩ ↦ hlt j hj hjlt⟩, hins⟩
      · rintro ⟨T, rfl, h1 | ⟨i₀, hi₀, ⟨hle, hlt⟩, hins⟩⟩
        · exact Or.inl h1
        · exact Or.inr ⟨i₀, hi₀, hle, fun j hj hjlt ↦ hlt j ⟨hj, hjlt⟩, hins⟩
    rw [hEq]
    refine MeasurableSet.iUnion fun T ↦ (measurableSet_eq_groupTopKSet G k T).inter ?_
    refine (MeasurableSet.const _).union
      (MeasurableSet.biUnion (G \ T).countable_toSet fun i₀ _ ↦ ?_)
    have hm1 : MeasurableSet (⋂ j ∈ G \ T, {p : Fin N → ℝ | p j ≤ p i₀}) :=
      MeasurableSet.biInter (G \ T).countable_toSet fun j _ ↦
        measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i₀)
    have hm2 : MeasurableSet (⋂ j ∈ (G \ T).filter (· < i₀), {p : Fin N → ℝ | p j < p i₀}) :=
      MeasurableSet.biInter ((G \ T).filter (· < i₀)).countable_toSet fun j _ ↦
        measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i₀)
    exact (hm1.inter hm2).inter (MeasurableSet.const _)

private theorem measurable_postTopKWeights_apply {M N : ℕ}
    (P : ExpertGroupPartition M N) (K : Fin M → ℕ) (e : Fin N) :
    Measurable fun p : Fin N → ℝ ↦ postTopKWeights P K p e := by
  classical
  simp_rw [postTopKWeights_def]
  refine Finset.measurable_sum Finset.univ fun m _ ↦ ?_
  have hmemSet : {p : Fin N → ℝ | e ∈ groupTopKSet p (P.groups m) (K m)} =
      ⋃ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (e ∈ ·),
        {p : Fin N → ℝ | groupTopKSet p (P.groups m) (K m) = S} := by
    ext p; simp
  have hmeas : MeasurableSet {p : Fin N → ℝ | e ∈ groupTopKSet p (P.groups m) (K m)} := by
    rw [hmemSet]
    exact MeasurableSet.biUnion
      ((Finset.univ : Finset (Finset (Fin N))).filter (e ∈ ·)).countable_toSet
      fun S _ ↦ measurableSet_eq_groupTopKSet (P.groups m) (K m) S
  exact Measurable.ite hmeas (measurable_pi_apply e) measurable_const

private theorem integrable_postTopKWeights_norm_sq {M : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ]
    (tok : Ω → X) (P : ExpertGroupPartition M N) (K : Fin M → ℕ)
    (π : X → Convexity.StdSimplex ℝ (Fin N))
    (hmeas : ∀ i : Fin N, AEMeasurable (fun ω ↦ (π (tok ω)).weights i) μ) :
    Integrable (fun ω ↦
      ‖(WithLp.toLp 2 (postTopKWeights P K ⇑(π (tok ω)).weights) :
        EuclideanSpace ℝ (Fin N))‖ ^ 2) μ := by
  have hv : AEMeasurable (fun ω i ↦ (π (tok ω)).weights i) μ := aemeasurable_pi_iff.mpr hmeas
  refine (integrable_finsetSum Finset.univ fun e _ ↦ ?_).congr
    (Filter.Eventually.of_forall fun ω ↦
      (norm_toLp_sq (postTopKWeights P K ⇑(π (tok ω)).weights)).symm)
  have he_meas : AEMeasurable (fun ω ↦ postTopKWeights P K ⇑(π (tok ω)).weights e) μ :=
    (measurable_postTopKWeights_apply P K e).comp_aemeasurable hv
  refine Integrable.of_mem_Icc 0 1 (he_meas.pow_const 2) <| Filter.Eventually.of_forall fun ω ↦ ?_
  have h0 : 0 ≤ postTopKWeights P K ⇑(π (tok ω)).weights e :=
    postTopKWeights_nonneg P K (fun j ↦ (π (tok ω)).weights_nonneg j) e
  have h1 : postTopKWeights P K ⇑(π (tok ω)).weights e ≤ 1 :=
    (postTopKWeights_le_of_nonneg P K (fun j ↦ (π (tok ω)).weights_nonneg j) e).trans
      ((π (tok ω)).weights_apply_le_one e)
  exact ⟨sq_nonneg _, by nlinarith⟩

/-- For any measurable simplex router `π` and group-local `postTopKWeights P K`,
`lagrangianRelaxation` equals `expectedHiMoEObjective + lamIntra` without extra integrability
assumptions. -/
theorem lagrangianRelaxation_postTopKWeights_eq {M : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (tok : Ω → X) (P : ExpertGroupPartition M N) (K : Fin M → ℕ)
    (lossTask lossLoad lamInter lamIntra : ℝ) (π : X → Convexity.StdSimplex ℝ (Fin N))
    (hmeas : ∀ i : Fin N, AEMeasurable (fun ω ↦ (π (tok ω)).weights i) μ) :
    lagrangianRelaxation μ tok lossTask lossLoad lamInter lamIntra
        (fun x ↦ postTopKWeights P K ⇑(π x).weights) (fun x ↦ ⇑(π x).weights) =
      expectedHiMoEObjective μ tok lossTask lossLoad lamInter lamIntra
        (fun x ↦ postTopKWeights P K ⇑(π x).weights) (fun x ↦ ⇑(π x).weights) + lamIntra := by
  exact lagrangianRelaxation_eq_expectedHiMoEObjective_add μ tok lossTask lossLoad lamInter
    lamIntra _ _ (integrable_postTopKWeights_norm_sq μ tok P K π hmeas)
    (integrable_router_norm_sq μ tok π hmeas)

/-- Constant-shift relation between `constrainedLagrangian`, `lagrangianRelaxation`, and
`expectedHiMoEObjective`. -/
theorem constrainedLagrangian_eq (μ : Measure Ω) [IsProbabilityMeasure μ] (tok : Ω → X)
    (lossTask lossLoad εSys εOv lamInter lamIntra : ℝ) (πTilde π : X → Fin N → ℝ)
    (hIntSys : Integrable
      (fun ω ↦ ‖(WithLp.toLp 2 (πTilde (tok ω)) : EuclideanSpace ℝ (Fin N))‖ ^ 2) μ)
    (hInt : Integrable
      (fun ω ↦ ‖(WithLp.toLp 2 (π (tok ω)) : EuclideanSpace ℝ (Fin N))‖ ^ 2) μ) :
    constrainedLagrangian μ tok lossTask lossLoad εSys εOv lamInter lamIntra πTilde π =
        lagrangianRelaxation μ tok lossTask lossLoad lamInter lamIntra πTilde π -
          (lamInter * εSys + lamIntra * εOv) ∧
      constrainedLagrangian μ tok lossTask lossLoad εSys εOv lamInter lamIntra πTilde π =
        expectedHiMoEObjective μ tok lossTask lossLoad lamInter lamIntra πTilde π + lamIntra -
          (lamInter * εSys + lamIntra * εOv) := by
  have h1 : constrainedLagrangian μ tok lossTask lossLoad εSys εOv lamInter lamIntra πTilde π =
      lagrangianRelaxation μ tok lossTask lossLoad lamInter lamIntra πTilde π -
        (lamInter * εSys + lamIntra * εOv) := by
    rw [constrainedLagrangian_def, lagrangianRelaxation_def]; ring
  exact ⟨h1, by rw [h1, lagrangianRelaxation_eq_expectedHiMoEObjective_add μ tok lossTask lossLoad
    lamInter lamIntra πTilde π hIntSys hInt]⟩

private theorem isMinOn_congr_add_const {Θ : Type*} {f g : Θ → ℝ} {S : Set Θ} {θStar : Θ}
    (hθStar : θStar ∈ S) (c : ℝ) (hfg : ∀ θ ∈ S, f θ = g θ + c) :
    IsMinOn f S θStar ↔ IsMinOn g S θStar := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal]
  refine ⟨fun h θ hθ ↦ ?_, fun h θ hθ ↦ ?_⟩ <;>
    have hle := h θ hθ <;> have h0 := hfg θStar hθStar <;> have h1 := hfg θ hθ <;> linarith

/-- Over any model parameter set `S ⊆ Θ`, minimizing `lagrangianRelaxation` and minimizing
`constrainedLagrangian` are both equivalent to minimizing `expectedHiMoEObjective`. -/
theorem isMinOn_lagrangian_iff_expectedHiMoEObjective {Θ : Type*} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (tok : Ω → X) (lossTask lossLoad : Θ → ℝ)
    (εSys εOv lamInter lamIntra : ℝ) (πTilde π : Θ → X → Fin N → ℝ)
    {S : Set Θ} {θStar : Θ} (hθStar : θStar ∈ S)
    (hIntSys : ∀ θ ∈ S, Integrable
      (fun ω ↦ ‖(WithLp.toLp 2 (πTilde θ (tok ω)) : EuclideanSpace ℝ (Fin N))‖ ^ 2) μ)
    (hInt : ∀ θ ∈ S, Integrable
      (fun ω ↦ ‖(WithLp.toLp 2 (π θ (tok ω)) : EuclideanSpace ℝ (Fin N))‖ ^ 2) μ) :
    (IsMinOn (fun θ ↦ lagrangianRelaxation μ tok (lossTask θ) (lossLoad θ) lamInter lamIntra
          (πTilde θ) (π θ)) S θStar ↔
        IsMinOn (fun θ ↦ expectedHiMoEObjective μ tok (lossTask θ) (lossLoad θ) lamInter lamIntra
          (πTilde θ) (π θ)) S θStar) ∧
      (IsMinOn (fun θ ↦ constrainedLagrangian μ tok (lossTask θ) (lossLoad θ) εSys εOv lamInter
          lamIntra (πTilde θ) (π θ)) S θStar ↔
        IsMinOn (fun θ ↦ expectedHiMoEObjective μ tok (lossTask θ) (lossLoad θ) lamInter lamIntra
          (πTilde θ) (π θ)) S θStar) := by
  exact ⟨isMinOn_congr_add_const hθStar lamIntra fun θ hθ ↦
      lagrangianRelaxation_eq_expectedHiMoEObjective_add μ tok _ _ _ _ _ _
        (hIntSys θ hθ) (hInt θ hθ),
    isMinOn_congr_add_const hθStar (lamIntra - (lamInter * εSys + lamIntra * εOv)) fun θ hθ ↦ by
      rw [(constrainedLagrangian_eq μ tok _ _ εSys εOv _ _ _ _ (hIntSys θ hθ) (hInt θ hθ)).2,
        add_sub_assoc]⟩

/-- Weak Lagrangian duality: for `0 ≤ lamInter` and `0 ≤ lamIntra`, `constrainedLagrangian`
lower-bounds `lossTask + lossLoad` on every feasible routing pair. -/
theorem constrainedLagrangian_le_of_feasible (μ : Measure Ω) (tok : Ω → X)
    (lossTask lossLoad εSys εOv : ℝ) {lamInter lamIntra : ℝ}
    (hInter : 0 ≤ lamInter) (hIntra : 0 ≤ lamIntra)
    {πTilde π : X → Fin N → ℝ} (hfeas : IsConstrainedFeasible μ tok εSys εOv πTilde π) :
    constrainedLagrangian μ tok lossTask lossLoad εSys εOv lamInter lamIntra πTilde π ≤
      lossTask + lossLoad := by
  rcases hfeas with ⟨_, _, hSys, hOv⟩; rw [constrainedLagrangian_def]
  have h1 := mul_nonpos_of_nonneg_of_nonpos hInter (sub_nonpos.mpr hSys)
  have h2 := mul_nonpos_of_nonneg_of_nonpos hIntra (sub_nonpos.mpr hOv)
  linarith

/-- Lagrangian sufficiency and saddle optimality: any feasible minimizer `θStar ∈ S` of
`expectedHiMoEObjective` with `lamInter, lamIntra ≥ 0` satisfying complementary slackness belongs
to the constrained-feasible set and globally minimizes `lossTask + lossLoad` over it. -/
theorem isMinOn_constrained_of_isMinOn_expectedHiMoEObjective {Θ : Type*} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (tok : Ω → X) (lossTask lossLoad : Θ → ℝ) (εSys εOv : ℝ)
    {lamInter lamIntra : ℝ} (hInter : 0 ≤ lamInter) (hIntra : 0 ≤ lamIntra)
    (πTilde π : Θ → X → Fin N → ℝ) {S : Set Θ} {θStar : Θ} (hθStar : θStar ∈ S)
    (hIntSys : ∀ θ ∈ S, Integrable
      (fun ω ↦ ‖(WithLp.toLp 2 (πTilde θ (tok ω)) : EuclideanSpace ℝ (Fin N))‖ ^ 2) μ)
    (hInt : ∀ θ ∈ S, Integrable
      (fun ω ↦ ‖(WithLp.toLp 2 (π θ (tok ω)) : EuclideanSpace ℝ (Fin N))‖ ^ 2) μ)
    (hmin : IsMinOn (fun θ ↦ expectedHiMoEObjective μ tok (lossTask θ) (lossLoad θ)
      lamInter lamIntra (πTilde θ) (π θ)) S θStar)
    (hfeasStar : IsConstrainedFeasible μ tok εSys εOv (πTilde θStar) (π θStar))
    (hslackSys : lamInter * (systemImbalanceCost μ tok (πTilde θStar) - εSys) = 0)
    (hslackOv : lamIntra * (routingOverlapCost μ tok (π θStar) - εOv) = 0) :
    θStar ∈ {θ ∈ S | IsConstrainedFeasible μ tok εSys εOv (πTilde θ) (π θ)} ∧
      IsMinOn (fun θ ↦ lossTask θ + lossLoad θ)
        {θ ∈ S | IsConstrainedFeasible μ tok εSys εOv (πTilde θ) (π θ)} θStar := by
  have hminL := (isMinOn_lagrangian_iff_expectedHiMoEObjective μ tok lossTask lossLoad εSys εOv
    lamInter lamIntra πTilde π hθStar hIntSys hInt).2.mpr hmin
  refine ⟨⟨hθStar, hfeasStar⟩, fun θ ⟨hθS, hθFeas⟩ ↦ ?_⟩
  have hStarEq : lossTask θStar + lossLoad θStar =
      constrainedLagrangian μ tok (lossTask θStar) (lossLoad θStar) εSys εOv
        lamInter lamIntra (πTilde θStar) (π θStar) := by
    rw [constrainedLagrangian_def, hslackSys, hslackOv]; ring
  exact hStarEq.trans_le ((hminL hθS).trans (constrainedLagrangian_le_of_feasible μ tok
    (lossTask θ) (lossLoad θ) εSys εOv hInter hIntra hθFeas))

end MeasureRouting

/-! ### Intended-domain joint non-vacuity witness -/

private noncomputable def twoPointUniformMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

private theorem isProbabilityMeasure_twoPointUniformMeasure :
    IsProbabilityMeasure twoPointUniformMeasure := by
  refine ⟨?_⟩
  simp only [twoPointUniformMeasure, smul_apply, add_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

private theorem integral_twoPointUniformMeasure (f : Bool → ℝ) :
    ∫ b : Bool, f b ∂twoPointUniformMeasure = (f false + f true) / 2 := by
  rw [twoPointUniformMeasure, integral_smul_measure,
    integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac]
  have h2 : ((2 : ℝ≥0∞)⁻¹).toReal = (2 : ℝ)⁻¹ := by norm_num
  rw [h2, smul_eq_mul]; ring

private def witnessGroupPartition : ExpertGroupPartition 2 4 where
  groups g := if g = 0 then {0, 1} else {2, 3}
  pairwiseDisjoint := by
    intro g₁ _ g₂ _ hne
    fin_cases g₁ <;> fin_cases g₂
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne
  biUnion_eq_univ := by decide
  groups_nonempty := by decide

private noncomputable def witnessTok (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then (if b then -1 else 1) else 0

private def witnessGate (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 4) : ℝ :=
  if i = 0 ∨ i = 2 then x 0 else -x 0

private theorem witness_marginal_balanced (i : Fin 4) :
    marginalExpertProb twoPointUniformMeasure witnessTok
      (fun x ↦ ⇑(softmax (witnessGate x)).weights) i = (4 : ℝ)⁻¹ := by
  set D : ℝ := 2 * (Real.exp 1 + Real.exp (-1))
  have hsum_pos : 0 < Real.exp 1 + Real.exp (-1) := add_pos (Real.exp_pos 1) (Real.exp_pos (-1))
  have hD_ne : D ≠ 0 := (mul_pos zero_lt_two hsum_pos).ne'
  have hdenF : ∑ j : Fin 4, Real.exp (witnessGate (witnessTok false) j) = D := by
    rw [Fin.sum_univ_four]; simp only [witnessGate, witnessTok, Fin.isValue]; norm_num; ring
  have hdenT : ∑ j : Fin 4, Real.exp (witnessGate (witnessTok true) j) = D := by
    rw [Fin.sum_univ_four]; simp only [witnessGate, witnessTok, Fin.isValue]; norm_num; ring
  rw [marginalExpertProb_apply, integral_twoPointUniformMeasure,
    weights_softmax_apply, weights_softmax_apply, hdenF, hdenT]
  fin_cases i <;>
    · simp only [witnessGate, witnessTok, Fin.isValue]
      norm_num; field_simp [hD_ne, hsum_pos.ne']; ring

private theorem witness_expectedRouterNormSq_gt :
    (4 : ℝ)⁻¹ < expectedRouterNormSq twoPointUniformMeasure witnessTok
      (fun x ↦ ⇑(softmax (witnessGate x)).weights) := by
  rw [expectedRouterNormSq_def, integral_twoPointUniformMeasure]
  have hle (b : Bool) : (4 : ℝ)⁻¹ ≤
      ‖(WithLp.toLp 2 ⇑(softmax (witnessGate (witnessTok b))).weights :
        EuclideanSpace ℝ (Fin 4))‖ ^ 2 := by
    simpa using inv_card_le_norm_sq_of_stdSimplex (softmax (witnessGate (witnessTok b)))
  have hneF : ‖(WithLp.toLp 2 ⇑(softmax (witnessGate (witnessTok false))).weights :
      EuclideanSpace ℝ (Fin 4))‖ ^ 2 ≠ (4 : ℝ)⁻¹ := by
    intro hEq
    have hunif : ∀ i : Fin 4, (softmax (witnessGate (witnessTok false))).weights i = (4 : ℝ)⁻¹ :=
      by simpa using (norm_sq_eq_inv_card_iff (softmax (witnessGate (witnessTok false)))).mp hEq
    have h01 := (hunif 0).trans (hunif 1).symm
    rw [weights_softmax_apply, weights_softmax_apply] at h01
    have hden_pos : 0 < ∑ j : Fin 4, Real.exp (witnessGate (witnessTok false) j) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hgate := Real.exp_injective ((div_left_inj₀ hden_pos.ne').mp h01)
    simp [witnessGate, witnessTok] at hgate; norm_num at hgate
  have hltF := lt_of_le_of_ne (hle false) hneF.symm
  have hleT := hle true
  linarith

/-- Joint non-vacuity witness in the intended grouped `Hi-MoE` domain: there exist an
`ExpertGroupPartition 2 4` into `2` groups of size `2`, a uniform probability measure on `Bool`,
distinct tokens in `EuclideanSpace ℝ (Fin 2)`, and a linear gate `g` whose genuine `softmax`
router has balanced marginals `1/4`, `expectedRouterNormSq > 1/4`, `collisionMutualInfo > 0`,
`routingOverlapCost < 3/4`, and satisfies `IsConstrainedFeasible` together with its group-local
Top-`1` `postTopKWeights`. -/
theorem exists_joint_nonvacuous_hiMoE_router :
    ∃ (P : ExpertGroupPartition 2 4) (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (tok : Bool → EuclideanSpace ℝ (Fin 2)) (g : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ),
      (∀ m : Fin 2, (P.groups m).card = 2) ∧
      tok false ≠ tok true ∧
      (∀ i : Fin 4, AEMeasurable (fun ω ↦ (softmax (g (tok ω))).weights i) μ) ∧
      (∀ i : Fin 4,
        marginalExpertProb μ tok (fun x ↦ ⇑(softmax (g x)).weights) i = (4 : ℝ)⁻¹) ∧
      (4 : ℝ)⁻¹ < expectedRouterNormSq μ tok (fun x ↦ ⇑(softmax (g x)).weights) ∧
      0 < collisionMutualInfo μ tok (fun x ↦ ⇑(softmax (g x)).weights) ∧
      routingOverlapCost μ tok (fun x ↦ ⇑(softmax (g x)).weights) < 3 / 4 ∧
      IsConstrainedFeasible μ tok 1 (3 / 4)
        (fun x ↦ postTopKWeights P (fun _ ↦ 1) ⇑(softmax (g x)).weights)
        (fun x ↦ ⇑(softmax (g x)).weights) := by
  let hprob : IsProbabilityMeasure twoPointUniformMeasure :=
    isProbabilityMeasure_twoPointUniformMeasure
  have hmeas : ∀ i : Fin 4,
      AEMeasurable (fun ω ↦ (softmax (witnessGate (witnessTok ω))).weights i)
        twoPointUniformMeasure := fun _ ↦ (Measurable.of_discrete).aemeasurable
  have hInt := integrable_router_norm_sq twoPointUniformMeasure witnessTok
    (fun x ↦ softmax (witnessGate x)) hmeas
  have hovLt : routingOverlapCost twoPointUniformMeasure witnessTok
      (fun x ↦ ⇑(softmax (witnessGate x)).weights) < 3 / 4 := by
    rw [routingOverlapCost_eq_one_sub_expectedRouterNormSq twoPointUniformMeasure witnessTok
      (fun x ↦ ⇑(softmax (witnessGate x)).weights) hInt]
    have hgt := witness_expectedRouterNormSq_gt
    linarith
  refine ⟨witnessGroupPartition, twoPointUniformMeasure, hprob, witnessTok, witnessGate,
    ?_, ?_, hmeas, witness_marginal_balanced, witness_expectedRouterNormSq_gt, ?_, hovLt, ?_⟩
  · intro m; fin_cases m <;> decide
  · intro hEq
    have h0 := congrArg (fun v ↦ v 0) hEq
    simp [witnessTok] at h0; norm_num at h0
  · exact (collisionMutualInfo_pos_iff_inv_card_lt_of_balanced twoPointUniformMeasure witnessTok
      (fun x ↦ softmax (witnessGate x)) hmeas witness_marginal_balanced).mpr
      witness_expectedRouterNormSq_gt
  · refine ⟨integrable_postTopKWeights_norm_sq twoPointUniformMeasure witnessTok
      witnessGroupPartition (fun _ ↦ 1) (fun x ↦ softmax (witnessGate x)) hmeas,
      (integrable_const 1).sub hInt, ?_, hovLt.le⟩
    rw [systemImbalanceCost_def, integral_twoPointUniformMeasure]
    have hpt (b : Bool) :
        ‖(WithLp.toLp 2 (postTopKWeights witnessGroupPartition (fun _ ↦ 1)
          ⇑(softmax (witnessGate (witnessTok b))).weights) :
          EuclideanSpace ℝ (Fin 4))‖ ^ 2 ≤ 1 := by
      set q := softmax (witnessGate (witnessTok b))
      rw [norm_toLp_sq]
      have hsum : ∑ e : Fin 4,
          (postTopKWeights witnessGroupPartition (fun _ ↦ 1) ⇑q.weights e) ^ 2 ≤
          ∑ e : Fin 4, (q.weights e) ^ 2 := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        have h0 := postTopKWeights_nonneg witnessGroupPartition (fun _ ↦ 1) q.weights_nonneg e
        have h1 := postTopKWeights_le_of_nonneg witnessGroupPartition (fun _ ↦ 1)
          q.weights_nonneg e
        nlinarith
      have hq1 : ∑ e : Fin 4, (q.weights e) ^ 2 ≤ 1 := by
        rw [← norm_toLp_sq]
        exact norm_sq_le_one_of_stdSimplex q
      exact hsum.trans hq1
    have hF := hpt false
    have hT := hpt true
    linarith

end Papers.arxiv_2605_08292
