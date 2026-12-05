module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Alvo, Daniel Russo, Yash Kanoria,
   "Policy Optimization in Hybrid Discrete-Continuous Action Spaces via Mixed Gradients",
   arXiv:2605.14297 (v1), https://arxiv.org/abs/2605.14297. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14297.Bellman
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Bases

/-!
# Mixed Policy Gradients, Regularity, and Stagewise Cost Differentiation

Score-function and pathwise trajectory gradient components (`eq:grad-phi`, `eq:grad-kappa`),
repaired local neighborhood policy regularity `HasMixedGradientRegularity`, and stagewise
differentiation (`eq:single-cost-grad`) over separable real Hilbert parameter spaces.

## Source correspondence

Corresponds to `neurips_2026.tex` (`arXiv:2605.14297v1`):
`\label{thm:mixed-gradient}`, `\label{eq:grad-phi}`, `\label{eq:grad-kappa}` (lines 387--410),
`\label{ass:policy-regularity}` (lines 978--995), and `\label{eq:single-cost-grad}`
(lines 1022--1120).
-/

public section
noncomputable section

namespace Papers.arxiv_2605_14297

open Filter Function InnerProductSpace MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology ENNReal NNReal Papers.arxiv_2605_14297

/-! ### 1. Separable Hilbert Measurability and Null-Set Prefix Transfer -/

private lemma hilbertBasis_tendsto_sum (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] (h₀ : H) :
    ∃ (w : Set H) (b : HilbertBasis w ℝ H) (S : ℕ → Finset w), ∀ g : H → ℝ,
      Tendsto (fun n : ℕ ↦ ∑ i ∈ S n, (fderiv ℝ g h₀ (b i)) • (b i : H))
        atTop (𝓝 (gradient g h₀)) := by
  classical
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ H
  have hc : Countable w := by
    refine Pairwise.countable_of_isOpen_disjoint (s := fun i : w ↦ Metric.ball (b i) (1 / 2)) ?_
      (fun _ ↦ Metric.isOpen_ball) (fun i ↦ ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
    intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro z hzi hzj
    have hsq : ‖b i - b j‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, b.orthonormal.norm_eq_one i, b.orthonormal.norm_eq_one j,
        b.orthonormal.inner_eq_zero hij]; ring
    have hnorm : 1 ≤ ‖b i - b j‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hdist := (dist_triangle (b i) z (b j)).trans_lt (by
      rw [dist_comm (b i) z]; exact add_lt_add (Metric.mem_ball.1 hzi) (Metric.mem_ball.1 hzj))
    rw [dist_eq_norm] at hdist; linarith
  let enc : Encodable w := Encodable.ofCountable w
  let S : ℕ → Finset w := fun n ↦ (Finset.range n).biUnion
    (fun k ↦ match enc.decode k with | some i => {i} | none => ∅)
  refine ⟨w, b, S, fun g ↦ ?_⟩
  have hsum : Tendsto (fun s : Finset w ↦ ∑ i ∈ s, (fderiv ℝ g h₀ (b i)) • (b i : H))
      atTop (𝓝 (gradient g h₀)) := by
    have h0 := b.hasSum_repr (gradient g h₀)
    simp_rw [fun i : w ↦ show b.repr (gradient g h₀) i = fderiv ℝ g h₀ (b i) from by
      rw [b.repr_apply_apply, real_inner_comm, inner_gradient_left]] at h0
    rwa [HasSum, SummationFilter.unconditional_filter] at h0
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hsum ε hε
  refine ⟨T.sup (fun i ↦ enc.encode i) + 1, fun n hn ↦ hT _ fun i hi ↦ ?_⟩
  simp only [S, Finset.mem_biUnion, Finset.mem_range]
  exact ⟨enc.encode i, Nat.lt_of_le_of_lt (Finset.le_sup hi) hn, by simp [enc.encodek]⟩
private lemma tendsto_fderiv_eval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} {h₀ : H} (hf : DifferentiableAt ℝ f h₀) (v : H) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (f (h₀ + (((n : ℝ) + 1)⁻¹) • v) - f h₀))
      atTop (𝓝 (fderiv ℝ f h₀ v)) := by
  have hc : HasDerivAt (fun t : ℝ ↦ h₀ + t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add h₀
  have hfd : HasFDerivAt f (fderiv ℝ f h₀) (h₀ + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  have htend : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹)) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall fun _ ↦ inv_ne_zero (by positivity))
  rw [show (fun n : ℕ ↦ ((n : ℝ) + 1) * (f (h₀ + (((n : ℝ) + 1)⁻¹) • v) - f h₀)) =
      (fun t : ℝ ↦ t⁻¹ • (f (h₀ + (0 + t) • v) - f (h₀ + (0 : ℝ) • v))) ∘
        (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹)) from funext fun _ ↦ by simp [smul_eq_mul]]
  exact (hasDerivAt_iff_tendsto_slope_zero.1 (hfd.comp_hasDerivAt 0 hc)).comp htend
lemma aestronglyMeasurable_gradient_of_ae_diff {α H : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] {g : α → H → ℝ} {h₀ : H}
    (hg : ∀ h, Measurable (fun a ↦ g a h)) (hdiff : ∀ᵐ a ∂μ, DifferentiableAt ℝ (g a) h₀) :
    AEStronglyMeasurable (fun a ↦ gradient (g a) h₀) μ := by
  obtain ⟨w, b, S, hlim⟩ := hilbertBasis_tendsto_sum H h₀
  have hfe : ∀ v : H, AEStronglyMeasurable (fun a ↦ fderiv ℝ (g a) h₀ v) μ := fun v ↦
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun _ ↦ (measurable_const.mul ((hg _).sub (hg _))).aestronglyMeasurable)
      (hdiff.mono fun a ha ↦ tendsto_fderiv_eval ha v)
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ ?_)
    (Eventually.of_forall fun a ↦ hlim (g a))
  convert Finset.aestronglyMeasurable_sum (S n) fun i _ ↦ (hfe (b i)).smul_const (b i) using 1
  ext1 a; simp
private lemma measure_finsetSum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with | empty => simp | @insert a s ha ih => simp [*]
lemma ae_prefix_of_ae_noiseLaw {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (n : ℕ) {P : (Fin n → X) → (Fin n → Ξ) → Prop}
    (hP : ∀ x : Fin n → X, ∀ᵐ ξ ∂(Measure.pi (fun _ : Fin n ↦ M.noiseLaw)), P x ξ) :
    ∀ᵐ ω ∂(hybridTrajMeasure M πX πB s₀),
      P (fun k : Fin n ↦ (ω k.1).1) (fun k : Fin n ↦ (ω k.1).2) := by
  have hproj : Measurable (fun ω : ℕ → X × Ξ ↦
      (fun k : Fin n ↦ (ω k.1).1, fun k : Fin n ↦ (ω k.1).2)) :=
    (Measurable.of_eval fun k ↦ measurable_fst.comp (measurable_pi_apply k.1)).prodMk
      (Measurable.of_eval fun k ↦ measurable_snd.comp (measurable_pi_apply k.1))
  refine ae_of_ae_map (p := fun q : (Fin n → X) × (Fin n → Ξ) ↦ P q.1 q.2) hproj.aemeasurable ?_
  rw [ae_iff, hybridTrajMeasure_map_prefix M πX πB s₀ n, measure_finsetSum_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  let ν := Measure.pi (fun _ : Fin n ↦ M.noiseLaw)
  let Sx : Set (Fin n → Ξ) := toMeasurable ν {ξ : Fin n → Ξ | ¬ P x ξ}
  have hcov : {q : (Fin n → X) × (Fin n → Ξ) | ¬ P q.1 q.2} ⊆ {q | q.1 ≠ x} ∪ (Prod.mk x) '' Sx :=
    by rintro ⟨x', ξ'⟩ hq; by_cases hx' : x' = x
       · subst hx'; exact Or.inr ⟨ξ', subset_toMeasurable _ _ hq, rfl⟩
       · exact Or.inl hx'
  have hm1 : MeasurableSet {q : (Fin n → X) × (Fin n → Ξ) | q.1 ≠ x} :=
    ((measurableSet_singleton x).preimage measurable_fst).compl
  have hm2 : MeasurableSet ((Prod.mk x) '' Sx) := by
    rw [show (Prod.mk x : (Fin n → Ξ) → (Fin n → X) × (Fin n → Ξ)) '' Sx = {x} ×ˢ Sx by
      ext ⟨y, ξ⟩; simp [and_comm, eq_comm]]
    exact (measurableSet_singleton x).prod (measurableSet_toMeasurable _ _)
  refine le_antisymm ((measure_mono hcov).trans ((measure_union_le _ _).trans ?_)) (by positivity)
  rw [Measure.map_apply measurable_prodMk_left hm1, Measure.map_apply measurable_prodMk_left hm2,
    show (Prod.mk x : (Fin n → Ξ) → (Fin n → X) × (Fin n → Ξ)) ⁻¹' {q | q.1 ≠ x} = ∅ by ext; simp,
    show (Prod.mk x : (Fin n → Ξ) → (Fin n → X) × (Fin n → Ξ)) ⁻¹' ((Prod.mk x) '' Sx) = Sx by
      ext; simp,
    measure_empty, zero_add, withDensity_apply _ (measurableSet_toMeasurable _ _)]
  exact le_of_eq (setLIntegral_measure_zero _ _
    (by rw [measure_toMeasurable]; exact ae_iff.1 (hP x)))

lemma summable_geom_mul_linear {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (A B : ℝ) :
    Summable (fun t : ℕ ↦ γ ^ t * (((t : ℝ) + 1) * A + B)) := by
  have h1 := summable_pow_mul_geometric_of_norm_lt_one (r := γ) 1
    (by simpa [Real.norm_of_nonneg hγ0] using hγ1)
  simp only [pow_one] at h1
  rw [show (fun t : ℕ ↦ γ ^ t * (((t : ℝ) + 1) * A + B)) =
      fun t : ℕ ↦ A * ((t : ℝ) * γ ^ t) + (A + B) * γ ^ t from funext fun _ ↦ by ring]
  exact (h1.mul_left A).add ((summable_geometric_of_lt_one hγ0 hγ1).mul_left (A + B))

private lemma norm_gradient_eq_norm_fderiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (x : H) :
    ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  rw [← (toDual ℝ H).norm_map (gradient f x), toDual_gradient]

/-! ### 2. Score Functions and Mixed Gradient Components (`eq:grad-phi`, `eq:grad-kappa`) -/

section Components
variable {Φ K : Type*} {dS p : ℕ} {X : Type*} [Fintype X]

section PhiScore
variable [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
  (P : ParamHybridPolicy Φ K dS p X) (φ : Φ) (s : EuclideanSpace ℝ (Fin dS)) (x : X)
/-- Discrete policy log-probability score $\nabla_\phi \log \pi^{\mathcal{X}}_\phi(x \mid s)$. -/
def discLogScorePhi : Φ := gradient (fun φ' ↦ Real.log ((P.disc φ').prob s x)) φ
lemma discLogScorePhi_def :
    discLogScorePhi P φ s x = gradient (fun φ' ↦ Real.log ((P.disc φ').prob s x)) φ := by rfl
@[simp] lemma discLogScorePhi_apply :
    discLogScorePhi P φ s x = gradient (fun φ' ↦ Real.log ((P.disc φ').prob s x)) φ := by rfl
end PhiScore

section TrajScores
variable {Ξ : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [CompleteSpace K] (M : HybridMDP dS p X Ξ) (P : ParamHybridPolicy Φ K dS p X)
  (φ : Φ) (κ : K) (s₀ : EuclideanSpace ℝ (Fin dS)) (ω : ℕ → X × Ξ) (t : ℕ)
/-- Discrete cross-score $\nabla_\kappa \log \pi^{\mathcal{X}}_\phi(x_t \mid s_t(\kappa))$. -/
def trajLogScoreKappa : K :=
  gradient (fun κ' ↦ Real.log ((P.disc φ).prob (trajState M (P.cont κ') s₀ ω t) (ω t).1)) κ
lemma trajLogScoreKappa_def : trajLogScoreKappa M P φ κ s₀ ω t = gradient (fun κ' ↦
    Real.log ((P.disc φ).prob (trajState M (P.cont κ') s₀ ω t) (ω t).1)) κ := by rfl
@[simp] lemma trajLogScoreKappa_apply : trajLogScoreKappa M P φ κ s₀ ω t = gradient (fun κ' ↦
    Real.log ((P.disc φ).prob (trajState M (P.cont κ') s₀ ω t) (ω t).1)) κ := by rfl
/-- Pathwise stage-cost gradient $\nabla_\kappa c(s_t(\kappa), (x_t, b_t(\kappa)), \xi_t)$. -/
def trajCostGradKappa : K := gradient (fun κ' ↦ trajStepCost M (P.cont κ') s₀ ω t) κ
lemma trajCostGradKappa_def : trajCostGradKappa M P κ s₀ ω t =
    gradient (fun κ' ↦ trajStepCost M (P.cont κ') s₀ ω t) κ := by rfl
@[simp] lemma trajCostGradKappa_apply : trajCostGradKappa M P κ s₀ ω t =
    gradient (fun κ' ↦ trajStepCost M (P.cont κ') s₀ ω t) κ := by rfl
end TrajScores

section ExpectedGradPhi
variable {Ξ : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
  (M : HybridMDP dS p X Ξ) (P : ParamHybridPolicy Φ K dS p X) (γ : ℝ)
  (s₀ : EuclideanSpace ℝ (Fin dS)) (θ : Φ × K)
  [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]

/-- Discrete-parameter score-function gradient (`\label{eq:grad-phi}`, lines 392--398). -/
def discretePolicyGrad : Φ :=
  ∫ ω, (∑' t : ℕ, (γ ^ t * actionValueFn M γ (P.disc θ.1) (P.cont θ.2)
    (trajState M (P.cont θ.2) s₀ ω t) (trajAction M (P.cont θ.2) s₀ ω t)) •
    discLogScorePhi P θ.1 (trajState M (P.cont θ.2) s₀ ω t) (ω t).1)
    ∂(hybridTrajMeasure M (P.disc θ.1) (P.cont θ.2) s₀)
lemma discretePolicyGrad_def : discretePolicyGrad M P γ s₀ θ = ∫ ω, (∑' t : ℕ, (γ ^ t *
    actionValueFn M γ (P.disc θ.1) (P.cont θ.2) (trajState M (P.cont θ.2) s₀ ω t)
    (trajAction M (P.cont θ.2) s₀ ω t)) • discLogScorePhi P θ.1 (trajState M (P.cont θ.2)
    s₀ ω t) (ω t).1) ∂(hybridTrajMeasure M (P.disc θ.1) (P.cont θ.2) s₀) := by rfl
@[simp] lemma discretePolicyGrad_apply : discretePolicyGrad M P γ s₀ θ = ∫ ω, (∑' t : ℕ, (γ ^ t *
    actionValueFn M γ (P.disc θ.1) (P.cont θ.2) (trajState M (P.cont θ.2) s₀ ω t)
    (trajAction M (P.cont θ.2) s₀ ω t)) • discLogScorePhi P θ.1 (trajState M (P.cont θ.2)
    s₀ ω t) (ω t).1) ∂(hybridTrajMeasure M (P.disc θ.1) (P.cont θ.2) s₀) := by rfl
end ExpectedGradPhi

section ExpectedGradKappa
variable {Ξ : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
  (M : HybridMDP dS p X Ξ) (P : ParamHybridPolicy Φ K dS p X) (γ : ℝ)
  (s₀ : EuclideanSpace ℝ (Fin dS)) (θ : Φ × K)
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Pathwise continuous-parameter gradient term (`\label{eq:grad-kappa}`, lines 401--403). -/
def pathwiseContGrad : K :=
  ∫ ω, (∑' t : ℕ, γ ^ t • trajCostGradKappa M P θ.2 s₀ ω t)
    ∂(hybridTrajMeasure M (P.disc θ.1) (P.cont θ.2) s₀)
lemma pathwiseContGrad_def : pathwiseContGrad M P γ s₀ θ = ∫ ω, (∑' t : ℕ, γ ^ t •
    trajCostGradKappa M P θ.2 s₀ ω t) ∂(hybridTrajMeasure M (P.disc θ.1) (P.cont θ.2) s₀) := by
  rfl
@[simp] lemma pathwiseContGrad_apply : pathwiseContGrad M P γ s₀ θ = ∫ ω, (∑' t : ℕ, γ ^ t •
    trajCostGradKappa M P θ.2 s₀ ω t) ∂(hybridTrajMeasure M (P.disc θ.1) (P.cont θ.2) s₀) := by
  rfl

/-- Cross-term continuous-parameter gradient (`\label{eq:grad-kappa}`, lines 403--407). -/
def crossTermContGrad : K :=
  ∫ ω, (∑' t : ℕ, (γ ^ t * actionValueFn M γ (P.disc θ.1) (P.cont θ.2)
    (trajState M (P.cont θ.2) s₀ ω t) (trajAction M (P.cont θ.2) s₀ ω t)) •
    trajLogScoreKappa M P θ.1 θ.2 s₀ ω t) ∂(hybridTrajMeasure M (P.disc θ.1) (P.cont θ.2) s₀)
lemma crossTermContGrad_def : crossTermContGrad M P γ s₀ θ = ∫ ω, (∑' t : ℕ, (γ ^ t *
    actionValueFn M γ (P.disc θ.1) (P.cont θ.2) (trajState M (P.cont θ.2) s₀ ω t)
    (trajAction M (P.cont θ.2) s₀ ω t)) • trajLogScoreKappa M P θ.1 θ.2 s₀ ω t)
    ∂(hybridTrajMeasure M (P.disc θ.1) (P.cont θ.2) s₀) := by rfl
@[simp] lemma crossTermContGrad_apply : crossTermContGrad M P γ s₀ θ = ∫ ω, (∑' t : ℕ, (γ ^ t *
    actionValueFn M γ (P.disc θ.1) (P.cont θ.2) (trajState M (P.cont θ.2) s₀ ω t)
    (trajAction M (P.cont θ.2) s₀ ω t)) • trajLogScoreKappa M P θ.1 θ.2 s₀ ω t)
    ∂(hybridTrajMeasure M (P.disc θ.1) (P.cont θ.2) s₀) := by rfl
end ExpectedGradKappa
end Components

/-! ### 3. Sharp Repaired Policy Regularity (`ass:policy-regularity`) -/

/-- Sharp local neighborhood regularity repairing Assumption 3 (`\label{ass:policy-regularity}`)
on open preconnected neighborhoods $U_\Phi \ni \phi_0$ and $U_K \ni \kappa_0$. -/
structure HasMixedGradientRegularity
    {Φ K : Type*} [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {dS p : ℕ} {X Ξ : Type*} [Fintype X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (P : ParamHybridPolicy Φ K dS p X) (γ : ℝ)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (U_Φ : Set Φ) (U_K : Set K)
    (φ₀ : Φ) (κ₀ : K) (B_c B_score_phi B_score_kappa B_grad_cost : ℝ) : Prop where
  hasBoundedCost : M.HasBoundedCost B_c
  gamma_nonneg : 0 ≤ γ
  gamma_lt_one : γ < 1
  isOpen_U_phi : IsOpen U_Φ
  isPreconnected_U_phi : IsPreconnected U_Φ
  mem_U_phi : φ₀ ∈ U_Φ
  isOpen_U_kappa : IsOpen U_K
  isPreconnected_U_kappa : IsPreconnected U_K
  mem_U_kappa : κ₀ ∈ U_K
  score_phi_nonneg : 0 ≤ B_score_phi
  score_kappa_nonneg : 0 ≤ B_score_kappa
  grad_cost_nonneg : 0 ≤ B_grad_cost
  prob_pos : ∀ φ ∈ U_Φ, ∀ s x, 0 < (P.disc φ).prob s x
  differentiableAt_prob_phi : ∀ φ ∈ U_Φ, ∀ s x, DifferentiableAt ℝ (fun φ' ↦ (P.disc φ').prob s x) φ
  norm_fderiv_log_prob_phi_le : ∀ φ ∈ U_Φ, ∀ s x,
    ‖fderiv ℝ (fun φ' ↦ Real.log ((P.disc φ').prob s x)) φ‖ ≤ B_score_phi
  ae_regular_kappa : ∀ (t : ℕ) (x : Fin (t + 1) → X),
    ∀ᵐ ξ ∂(Measure.pi (fun _ : Fin (t + 1) ↦ M.noiseLaw)), ∀ φ ∈ U_Φ, ∀ κ ∈ U_K,
      (∀ u : Fin (t + 1), DifferentiableAt ℝ (fun θ' : Φ × K ↦ (P.disc θ'.1).prob
          (prefixState M (P.cont θ'.2) s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) (φ, κ) ∧
        ‖fderiv ℝ (fun κ' ↦ Real.log ((P.disc φ).prob
          (prefixState M (P.cont κ') s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u))) κ‖ ≤
          B_score_kappa) ∧
      DifferentiableAt ℝ (fun κ' ↦ M.cost (prefixState M (P.cont κ') s₀ x ξ t (Nat.le_succ t))
        (x (Fin.last t), (P.cont κ').act
          (prefixState M (P.cont κ') s₀ x ξ t (Nat.le_succ t)) (x (Fin.last t)))
        (ξ (Fin.last t))) κ ∧
      ‖fderiv ℝ (fun κ' ↦ M.cost (prefixState M (P.cont κ') s₀ x ξ t (Nat.le_succ t))
        (x (Fin.last t), (P.cont κ').act
          (prefixState M (P.cont κ') s₀ x ξ t (Nat.le_succ t)) (x (Fin.last t)))
        (ξ (Fin.last t))) κ‖ ≤ B_grad_cost

/-! ### 4. Stagewise Gradient Components and Differentiation (`eq:single-cost-grad`) -/

section Stagewise
variable {Φ K : Type*} {dS p : ℕ} {X Ξ : Type*} [Fintype X] [MeasurableSpace Ξ]

section StageDefPhi
variable [MeasurableSpace X] [DiscreteMeasurableSpace X] (M : HybridMDP dS p X Ξ)
  (P : ParamHybridPolicy Φ K dS p X) (s₀ : EuclideanSpace ℝ (Fin dS)) (t : ℕ) (φ : Φ) (κ : K)
  [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
/-- Period-$t$ discrete-parameter score-function gradient contribution. -/
def stageGradPhi : Φ :=
  ∫ ω, (trajStepCost M (P.cont κ) s₀ ω t) • (∑ u : Fin (t + 1),
    discLogScorePhi P φ (trajState M (P.cont κ) s₀ ω u.1) (ω u.1).1)
    ∂(hybridTrajMeasure M (P.disc φ) (P.cont κ) s₀)
lemma stageGradPhi_def : stageGradPhi M P s₀ t φ κ = ∫ ω, (trajStepCost M (P.cont κ) s₀ ω t) •
    (∑ u : Fin (t + 1), discLogScorePhi P φ (trajState M (P.cont κ) s₀ ω u.1) (ω u.1).1)
    ∂(hybridTrajMeasure M (P.disc φ) (P.cont κ) s₀) := by rfl
@[simp] lemma stageGradPhi_apply : stageGradPhi M P s₀ t φ κ = ∫ ω,
    (trajStepCost M (P.cont κ) s₀ ω t) • (∑ u : Fin (t + 1), discLogScorePhi P φ
      (trajState M (P.cont κ) s₀ ω u.1) (ω u.1).1)
    ∂(hybridTrajMeasure M (P.disc φ) (P.cont κ) s₀) := by rfl
end StageDefPhi

section StageDefKappa
variable [MeasurableSpace X] [DiscreteMeasurableSpace X] (M : HybridMDP dS p X Ξ)
  (P : ParamHybridPolicy Φ K dS p X) (s₀ : EuclideanSpace ℝ (Fin dS)) (t : ℕ) (φ : Φ) (κ : K)
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
/-- Period-$t$ continuous-parameter cross-term gradient contribution. -/
def stageCrossKappa : K :=
  ∫ ω, (trajStepCost M (P.cont κ) s₀ ω t) • (∑ u : Fin (t + 1),
    trajLogScoreKappa M P φ κ s₀ ω u.1) ∂(hybridTrajMeasure M (P.disc φ) (P.cont κ) s₀)
lemma stageCrossKappa_def : stageCrossKappa M P s₀ t φ κ = ∫ ω,
    (trajStepCost M (P.cont κ) s₀ ω t) • (∑ u : Fin (t + 1), trajLogScoreKappa M P φ κ s₀ ω u.1)
    ∂(hybridTrajMeasure M (P.disc φ) (P.cont κ) s₀) := by rfl
@[simp] lemma stageCrossKappa_apply : stageCrossKappa M P s₀ t φ κ = ∫ ω,
    (trajStepCost M (P.cont κ) s₀ ω t) • (∑ u : Fin (t + 1), trajLogScoreKappa M P φ κ s₀ ω u.1)
    ∂(hybridTrajMeasure M (P.disc φ) (P.cont κ) s₀) := by rfl
/-- Period-$t$ continuous-parameter pathwise gradient contribution. -/
def stagePWKappa : K :=
  ∫ ω, trajCostGradKappa M P κ s₀ ω t ∂(hybridTrajMeasure M (P.disc φ) (P.cont κ) s₀)
lemma stagePWKappa_def : stagePWKappa M P s₀ t φ κ = ∫ ω, trajCostGradKappa M P κ s₀ ω t
    ∂(hybridTrajMeasure M (P.disc φ) (P.cont κ) s₀) := by rfl
@[simp] lemma stagePWKappa_apply : stagePWKappa M P s₀ t φ κ = ∫ ω, trajCostGradKappa M P κ s₀ ω t
    ∂(hybridTrajMeasure M (P.disc φ) (P.cont κ) s₀) := by rfl
end StageDefKappa

section PfxDefs
variable (M : HybridMDP dS p X Ξ) (P : ParamHybridPolicy Φ K dS p X)
  (s₀ : EuclideanSpace ℝ (Fin dS)) {t : ℕ} (x : Fin (t + 1) → X)
private def pfxProbProd (ξ : Fin (t + 1) → Ξ) (z : WithLp 2 (Φ × K)) : ℝ :=
  ∏ u : Fin (t + 1), (P.disc (WithLp.ofLp z).1).prob
    (prefixState M (P.cont (WithLp.ofLp z).2) s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)
private def pfxCost (ξ : Fin (t + 1) → Ξ) (z : WithLp 2 (Φ × K)) : ℝ :=
  M.cost (prefixState M (P.cont (WithLp.ofLp z).2) s₀ x ξ t (Nat.le_succ t))
    (x (Fin.last t), (P.cont (WithLp.ofLp z).2).act
      (prefixState M (P.cont (WithLp.ofLp z).2) s₀ x ξ t (Nat.le_succ t)) (x (Fin.last t)))
    (ξ (Fin.last t))
private def pfxLogProb (ξ : Fin (t + 1) → Ξ) (u : Fin (t + 1)) (z : WithLp 2 (Φ × K)) : ℝ :=
  Real.log ((P.disc (WithLp.ofLp z).1).prob
    (prefixState M (P.cont (WithLp.ofLp z).2) s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u))
private lemma measurable_pfxProbProd (z : WithLp 2 (Φ × K)) :
    Measurable (fun ξ : Fin (t + 1) → Ξ ↦ pfxProbProd M P s₀ x ξ z) :=
  Finset.measurable_prod Finset.univ fun u _ ↦ ((P.disc (WithLp.ofLp z).1).measurable_prob
    (x u)).comp ((measurable_prefixState M (P.cont (WithLp.ofLp z).2) x u.1
      (Nat.le_of_lt u.2)).comp ((measurable_const (a := s₀)).prodMk measurable_id))
private lemma measurable_pfxCost (z : WithLp 2 (Φ × K)) :
    Measurable (fun ξ : Fin (t + 1) → Ξ ↦ pfxCost M P s₀ x ξ z) :=
  have hst := (measurable_prefixState M (P.cont (WithLp.ofLp z).2) x t (Nat.le_succ t)).comp
    ((measurable_const (a := s₀)).prodMk measurable_id)
  (M.measurable_cost (x (Fin.last t))).comp ((hst.prodMk
    (((P.cont (WithLp.ofLp z).2).measurable_act (x (Fin.last t))).comp hst)).prodMk
      (measurable_pi_apply (Fin.last t)))
private lemma pfxProbProd_range (ξ : Fin (t + 1) → Ξ) (z : WithLp 2 (Φ × K)) :
    0 ≤ pfxProbProd M P s₀ x ξ z ∧ pfxProbProd M P s₀ x ξ z ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ ↦ (P.disc _).prob_nonneg _ _,
   Finset.prod_le_one₀ (fun _ _ ↦ (P.disc _).prob_nonneg _ _) fun _ _ ↦ (P.disc _).prob_le_one _ _⟩
private lemma integrable_pfxProbProd_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Φ) (κ : K) {F : (Fin (t + 1) → Ξ) → E}
    (hsm : AEStronglyMeasurable F (Measure.pi (fun _ : Fin (t + 1) ↦ M.noiseLaw))) {C : ℝ}
    (hbd : ∀ᵐ ξ ∂(Measure.pi (fun _ : Fin (t + 1) ↦ M.noiseLaw)), ‖F ξ‖ ≤ C) :
    Integrable (fun ξ ↦ pfxProbProd M P s₀ x ξ (WithLp.toLp 2 (φ, κ)) • F ξ)
      (Measure.pi (fun _ : Fin (t + 1) ↦ M.noiseLaw)) := by
  refine Integrable.of_bound
    ((measurable_pfxProbProd M P s₀ x (WithLp.toLp 2 (φ, κ))).aestronglyMeasurable.smul hsm) C
    (hbd.mono fun ξ hξ ↦ ?_)
  have hr := pfxProbProd_range M P s₀ x ξ (WithLp.toLp 2 (φ, κ))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans hξ
end PfxDefs

private lemma pfx_traj_log_eq (M : HybridMDP dS p X Ξ) (P : ParamHybridPolicy Φ K dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (φ : Φ) (ω : ℕ → X × Ξ) {t : ℕ} (u : Fin (t + 1)) :
    (fun κ' ↦ Real.log ((P.disc φ).prob (trajState M (P.cont κ') s₀ ω u.1) (ω u.1).1)) =
      fun κ' ↦ pfxLogProb M P s₀ (fun k : Fin (t + 1) ↦ (ω k.1).1)
        (fun k : Fin (t + 1) ↦ (ω k.1).2) u (WithLp.toLp 2 (φ, κ')) :=
  funext fun κ' ↦ by simp [pfxLogProb, prefixState_eq_trajState M (P.cont κ') s₀ ω u.1
    (Nat.le_of_lt u.2)]
private lemma pfx_traj_cost_eq (M : HybridMDP dS p X Ξ) (P : ParamHybridPolicy Φ K dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (φ : Φ) (ω : ℕ → X × Ξ) (t : ℕ) :
    (fun κ' ↦ trajStepCost M (P.cont κ') s₀ ω t) = fun κ' ↦ pfxCost M P s₀
      (fun k : Fin (t + 1) ↦ (ω k.1).1) (fun k : Fin (t + 1) ↦ (ω k.1).2)
      (WithLp.toLp 2 (φ, κ')) :=
  funext fun κ' ↦ by simp [pfxCost, trajStepCost_apply,
    prefixState_eq_trajState M (P.cont κ') s₀ ω t (Nat.le_succ t)]

section HilbertStage
variable [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
private lemma toDual_symm_fderiv_prod {g : WithLp 2 (Φ × K) → ℝ} {φ : Φ} {κ : K}
    (hg : DifferentiableAt ℝ g (WithLp.toLp 2 (φ, κ))) :
    (toDual ℝ (WithLp 2 (Φ × K))).symm (fderiv ℝ g (WithLp.toLp 2 (φ, κ))) =
      WithLp.toLp 2 (gradient (fun φ' ↦ g (WithLp.toLp 2 (φ', κ))) φ,
        gradient (fun κ' ↦ g (WithLp.toLp 2 (φ, κ'))) κ) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ Φ K
  let inlL : Φ →L[ℝ] WithLp 2 (Φ × K) := e.symm.toContinuousLinearMap.comp (.inl ℝ Φ K)
  let inrL : K →L[ℝ] WithLp 2 (Φ × K) := e.symm.toContinuousLinearMap.comp (.inr ℝ Φ K)
  have hφ : HasFDerivAt (fun φ' ↦ WithLp.toLp 2 (φ', κ)) inlL φ := by
    rw [show (fun φ' ↦ WithLp.toLp 2 (φ', κ)) = fun φ' ↦ WithLp.toLp 2 (0, κ) + inlL φ' from
      funext fun _ ↦ WithLp.ofLp_injective (p := 2) (by ext <;> simp [inlL, e])]
    exact inlL.hasFDerivAt.const_add _
  have hκ : HasFDerivAt (fun κ' ↦ WithLp.toLp 2 (φ, κ')) inrL κ := by
    rw [show (fun κ' ↦ WithLp.toLp 2 (φ, κ')) = fun κ' ↦ WithLp.toLp 2 (φ, 0) + inrL κ' from
      funext fun _ ↦ WithLp.ofLp_injective (p := 2) (by ext <;> simp [inrL, e])]
    exact inrL.hasFDerivAt.const_add _
  refine ext_inner_right ℝ fun w ↦ ?_; rw [toDual_symm_apply, WithLp.prod_inner_apply]
  rw [show w = inlL (WithLp.ofLp w).1 + inrL (WithLp.ofLp w).2 from
    WithLp.ofLp_injective (p := 2) (by ext <;> simp [inlL, inrL, e]), map_add]
  have h1 : (fderiv ℝ g (WithLp.toLp 2 (φ, κ))) (inlL (WithLp.ofLp w).1) =
      ⟪gradient (fun φ' ↦ g (WithLp.toLp 2 (φ', κ))) φ, (WithLp.ofLp w).1⟫_ℝ := by
    rw [← ContinuousLinearMap.comp_apply, ← (hg.hasFDerivAt.comp φ hφ).fderiv]
    exact inner_gradient_left.symm
  have h2 : (fderiv ℝ g (WithLp.toLp 2 (φ, κ))) (inrL (WithLp.ofLp w).2) =
      ⟪gradient (fun κ' ↦ g (WithLp.toLp 2 (φ, κ'))) κ, (WithLp.ofLp w).2⟫_ℝ := by
    rw [← ContinuousLinearMap.comp_apply, ← (hg.hasFDerivAt.comp κ hκ).fderiv]
    exact inner_gradient_left.symm
  rw [h1, h2, real_inner_comm (WithLp.ofLp w).1, real_inner_comm (WithLp.ofLp w).2]
  simp [inlL, inrL, e]

variable {M : HybridMDP dS p X Ξ} {P : ParamHybridPolicy Φ K dS p X} {γ : ℝ}
  {s₀ : EuclideanSpace ℝ (Fin dS)} {U_Φ : Set Φ} {U_K : Set K} {φ₀ : Φ} {κ₀ : K}
  {B_c B_phi B_kappa B_grad_c : ℝ}

private lemma norm_sum_fin_succ_le {E : Type*} [SeminormedAddCommGroup E] {t : ℕ}
    (f : Fin (t + 1) → E) {B : ℝ} (hf : ∀ u, ‖f u‖ ≤ B) : ‖∑ u, f u‖ ≤ ((t : ℝ) + 1) * B :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum fun u _ ↦ hf u).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]))

/-- Stagewise uniform operator/vector norm bounds under `HasMixedGradientRegularity`. -/
lemma stageGrad_bounds [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c)
    {φ : Φ} (hφ : φ ∈ U_Φ) {κ : K} (hκ : κ ∈ U_K) (t : ℕ) :
    ‖stageGradPhi M P s₀ t φ κ‖ ≤ ((t : ℝ) + 1) * B_c * B_phi ∧
    ‖stageCrossKappa M P s₀ t φ κ‖ ≤ ((t : ℝ) + 1) * B_c * B_kappa ∧
    ‖stagePWKappa M P s₀ t φ κ‖ ≤ B_grad_c := by
  have hae : ∀ᵐ ω ∂(hybridTrajMeasure M (P.disc φ) (P.cont κ) s₀),
      (∀ u : Fin (t + 1), ‖trajLogScoreKappa M P φ κ s₀ ω u.1‖ ≤ B_kappa) ∧
      ‖trajCostGradKappa M P κ s₀ ω t‖ ≤ B_grad_c := by
    filter_upwards [ae_prefix_of_ae_noiseLaw M (P.disc φ) (P.cont κ) s₀ (t + 1)
      (fun x ↦ hReg.ae_regular_kappa t x)] with ω hω
    obtain ⟨hprobs, _, hcbd⟩ := hω φ hφ κ hκ
    exact ⟨fun u ↦ by
        rw [trajLogScoreKappa_apply, pfx_traj_log_eq M P s₀ φ ω u, norm_gradient_eq_norm_fderiv]
        exact (hprobs u).2,
      by rw [trajCostGradKappa_apply, pfx_traj_cost_eq M P s₀ φ ω t, norm_gradient_eq_norm_fderiv]
         exact hcbd⟩
  refine ⟨(norm_integral_le_of_norm_le_const (C := ((t : ℝ) + 1) * B_c * B_phi)
      (Eventually.of_forall fun ω ↦ ?_)).trans (by simp),
    (norm_integral_le_of_norm_le_const (C := ((t : ℝ) + 1) * B_c * B_kappa)
      (hae.mono fun ω ⟨h, _⟩ ↦ ?_)).trans (by simp),
    (norm_integral_le_of_norm_le_const (hae.mono fun _ h ↦ h.2)).trans (by simp)⟩
  · rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (abs_trajStepCost_le hReg.hasBoundedCost _ _ _ _)
      (norm_sum_fin_succ_le _ fun u ↦ by
        rw [discLogScorePhi_apply, norm_gradient_eq_norm_fderiv]
        exact hReg.norm_fderiv_log_prob_phi_le φ hφ _ _)
      (norm_nonneg _) hReg.hasBoundedCost.nonneg).trans_eq (by ring)
  · rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (abs_trajStepCost_le hReg.hasBoundedCost _ _ _ _) (norm_sum_fin_succ_le _ h)
      (norm_nonneg _) hReg.hasBoundedCost.nonneg).trans_eq (by ring)

private def pfxSliceVec (P : ParamHybridPolicy Φ K dS p X) (M : HybridMDP dS p X Ξ)
    (s₀ : EuclideanSpace ℝ (Fin dS)) {t : ℕ} (x : Fin (t + 1) → X)
    (z : WithLp 2 (Φ × K)) (ξ : Fin (t + 1) → Ξ) : WithLp 2 (Φ × K) :=
  let φ := (WithLp.ofLp z).1; let κ := (WithLp.ofLp z).2
  let c := pfxCost M P s₀ x ξ z; let w := pfxProbProd M P s₀ x ξ z
  WithLp.toLp 2 ((w * c) • ∑ u : Fin (t + 1),
      discLogScorePhi P φ (prefixState M (P.cont κ) s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u),
    (w * c) • ∑ u : Fin (t + 1),
      gradient (fun κ' ↦ pfxLogProb M P s₀ x ξ u (WithLp.toLp 2 (φ, κ'))) κ +
    w • gradient (fun κ' ↦ pfxCost M P s₀ x ξ (WithLp.toLp 2 (φ, κ'))) κ)

private lemma pfxGrad_integrable [SeparableSpace Φ] [SeparableSpace K]
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c)
    (t : ℕ) {φ : Φ} (hφ : φ ∈ U_Φ) {κ : K} (hκ : κ ∈ U_K) (x : Fin (t + 1) → X) :
    Integrable (fun ξ ↦ (pfxProbProd M P s₀ x ξ (WithLp.toLp 2 (φ, κ)) *
        pfxCost M P s₀ x ξ (WithLp.toLp 2 (φ, κ))) • ∑ u : Fin (t + 1),
        discLogScorePhi P φ (prefixState M (P.cont κ) s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u))
      (Measure.pi (fun _ : Fin (t + 1) ↦ M.noiseLaw)) ∧
    Integrable (fun ξ ↦ (pfxProbProd M P s₀ x ξ (WithLp.toLp 2 (φ, κ)) *
        pfxCost M P s₀ x ξ (WithLp.toLp 2 (φ, κ))) • ∑ u : Fin (t + 1),
        gradient (fun κ' ↦ pfxLogProb M P s₀ x ξ u (WithLp.toLp 2 (φ, κ'))) κ)
      (Measure.pi (fun _ : Fin (t + 1) ↦ M.noiseLaw)) ∧
    Integrable (fun ξ ↦ pfxProbProd M P s₀ x ξ (WithLp.toLp 2 (φ, κ)) •
        gradient (fun κ' ↦ pfxCost M P s₀ x ξ (WithLp.toLp 2 (φ, κ'))) κ)
      (Measure.pi (fun _ : Fin (t + 1) ↦ M.noiseLaw)) := by
  let ν := Measure.pi (fun _ : Fin (t + 1) ↦ M.noiseLaw)
  have hΦ_sm : AEStronglyMeasurable (fun ξ ↦ ∑ u : Fin (t + 1), discLogScorePhi P φ
      (prefixState M (P.cont κ) s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) ν :=
    (Finset.aestronglyMeasurable_sum (μ := ν) Finset.univ fun u _ ↦
      aestronglyMeasurable_gradient_of_ae_diff (μ := ν) (fun φ' ↦ ((P.disc φ').measurable_prob
        (x u) |>.comp ((measurable_prefixState M (P.cont κ) x u.1 (Nat.le_of_lt u.2)).comp
          ((measurable_const (a := s₀)).prodMk measurable_id))).log)
        (Eventually.of_forall fun _ ↦ (hReg.differentiableAt_prob_phi φ hφ _ _).log
          (hReg.prob_pos φ hφ _ _).ne')).congr (Eventually.of_forall fun _ ↦ Finset.sum_apply _ _ _)
  have hKc_sm : AEStronglyMeasurable (fun ξ ↦ ∑ u : Fin (t + 1),
      gradient (fun κ' ↦ pfxLogProb M P s₀ x ξ u (WithLp.toLp 2 (φ, κ'))) κ) ν :=
    (Finset.aestronglyMeasurable_sum (μ := ν) Finset.univ fun u _ ↦
      aestronglyMeasurable_gradient_of_ae_diff (μ := ν) (fun κ' ↦ ((P.disc φ).measurable_prob
        (x u) |>.comp ((measurable_prefixState M (P.cont κ') x u.1 (Nat.le_of_lt u.2)).comp
          ((measurable_const (a := s₀)).prodMk measurable_id))).log)
        ((hReg.ae_regular_kappa t x).mono fun ξ hξ ↦ ((hξ φ hφ κ hκ).1 u).1.comp κ
          (differentiableAt_const _ |>.prodMk differentiableAt_id) |>.log
            (hReg.prob_pos φ hφ _ _).ne')).congr
      (Eventually.of_forall fun _ ↦ Finset.sum_apply _ _ _)
  simp_rw [mul_smul]
  refine ⟨integrable_pfxProbProd_smul M P s₀ x φ κ
      ((measurable_pfxCost M P s₀ x (WithLp.toLp 2 (φ, κ))).aestronglyMeasurable.smul hΦ_sm)
      (C := ((t : ℝ) + 1) * B_c * B_phi) (Eventually.of_forall fun ξ ↦ by
        rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_mul (hReg.hasBoundedCost.abs_cost_le _ _ _)
          (norm_sum_fin_succ_le _ fun u ↦ by
            rw [discLogScorePhi_apply, norm_gradient_eq_norm_fderiv]
            exact hReg.norm_fderiv_log_prob_phi_le φ hφ _ _)
          (norm_nonneg _) hReg.hasBoundedCost.nonneg).trans_eq (by ring)),
    integrable_pfxProbProd_smul M P s₀ x φ κ
      ((measurable_pfxCost M P s₀ x (WithLp.toLp 2 (φ, κ))).aestronglyMeasurable.smul hKc_sm)
      (C := ((t : ℝ) + 1) * B_c * B_kappa) ((hReg.ae_regular_kappa t x).mono fun ξ hξ ↦ by
        rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_mul (hReg.hasBoundedCost.abs_cost_le _ _ _)
          (norm_sum_fin_succ_le _ fun u ↦ by
            rw [norm_gradient_eq_norm_fderiv]; exact ((hξ φ hφ κ hκ).1 u).2)
          (norm_nonneg _) hReg.hasBoundedCost.nonneg).trans_eq (by ring)),
    integrable_pfxProbProd_smul M P s₀ x φ κ (aestronglyMeasurable_gradient_of_ae_diff
      (fun κ' ↦ measurable_pfxCost M P s₀ x (WithLp.toLp 2 (φ, κ')))
      ((hReg.ae_regular_kappa t x).mono fun ξ hξ ↦ (hξ φ hφ κ hκ).2.1)) (C := B_grad_c)
      ((hReg.ae_regular_kappa t x).mono fun ξ hξ ↦ by
        rw [norm_gradient_eq_norm_fderiv]; exact (hξ φ hφ κ hκ).2.2)⟩

private lemma pfx_pointwise_deriv_and_bound
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c)
    {t : ℕ} {x : Fin (t + 1) → X} {ξ : Fin (t + 1) → Ξ}
    (hξ : ∀ φ ∈ U_Φ, ∀ κ ∈ U_K,
      (∀ u : Fin (t + 1), DifferentiableAt ℝ (fun θ' : Φ × K ↦ (P.disc θ'.1).prob
          (prefixState M (P.cont θ'.2) s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) (φ, κ) ∧
        ‖fderiv ℝ (fun κ' ↦ Real.log ((P.disc φ).prob
          (prefixState M (P.cont κ') s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u))) κ‖ ≤ B_kappa) ∧
      DifferentiableAt ℝ (fun κ' ↦ M.cost (prefixState M (P.cont κ') s₀ x ξ t (Nat.le_succ t))
        (x (Fin.last t), (P.cont κ').act
          (prefixState M (P.cont κ') s₀ x ξ t (Nat.le_succ t)) (x (Fin.last t)))
        (ξ (Fin.last t))) κ ∧
      ‖fderiv ℝ (fun κ' ↦ M.cost (prefixState M (P.cont κ') s₀ x ξ t (Nat.le_succ t))
        (x (Fin.last t), (P.cont κ').act
          (prefixState M (P.cont κ') s₀ x ξ t (Nat.le_succ t)) (x (Fin.last t)))
        (ξ (Fin.last t))) κ‖ ≤ B_grad_c)
    {z : WithLp 2 (Φ × K)} (hz : (WithLp.ofLp z).1 ∈ U_Φ ∧ (WithLp.ofLp z).2 ∈ U_K) :
    HasFDerivAt (fun z' ↦ pfxProbProd M P s₀ x ξ z' * pfxCost M P s₀ x ξ z')
      (toDual ℝ (WithLp 2 (Φ × K)) (pfxSliceVec P M s₀ x z ξ)) z ∧
    ‖toDual ℝ (WithLp 2 (Φ × K)) (pfxSliceVec P M s₀ x z ξ)‖ ≤
      ((t : ℝ) + 1) * B_c * (B_phi + B_kappa) + B_grad_c := by
  rcases z with ⟨⟨φz, κz⟩⟩
  let z : WithLp 2 (Φ × K) := WithLp.toLp 2 (φz, κz)
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ Φ K
  obtain ⟨hprobs, hck, hcbd⟩ := hξ φz hz.1 κz hz.2
  let p : Fin (t + 1) → WithLp 2 (Φ × K) → ℝ := fun u z' ↦ (P.disc (WithLp.ofLp z').1).prob
    (prefixState M (P.cont (WithLp.ofLp z').2) s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)
  have hp_diff : ∀ u, DifferentiableAt ℝ (p u) z := fun u ↦ ((hprobs u).1.comp z
    e.differentiableAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hp_pos : ∀ u, 0 < p u z := fun u ↦ hReg.prob_pos φz hz.1 _ _
  have hlog_fd : ∀ u : Fin (t + 1),
      p u z • fderiv ℝ (pfxLogProb M P s₀ x ξ u) z = fderiv ℝ (p u) z := fun u ↦ by
    have hdl := (hp_diff u).hasFDerivAt.log (hp_pos u).ne'
    change HasFDerivAt (pfxLogProb M P s₀ x ξ u) ((p u z)⁻¹ • fderiv ℝ (p u) z) z at hdl
    rw [hdl.fderiv, smul_smul, mul_inv_cancel₀ (hp_pos u).ne', one_smul]
  have hprod_fd : HasFDerivAt (pfxProbProd M P s₀ x ξ)
      (pfxProbProd M P s₀ x ξ z • ∑ u : Fin (t + 1), fderiv ℝ (pfxLogProb M P s₀ x ξ u) z) z := by
    refine (HasFDerivAt.finsetProd fun u _ ↦ (hp_diff u).hasFDerivAt).congr_fderiv ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← hlog_fd u, smul_smul, mul_comm (∏ v ∈ Finset.univ.erase u, p v z),
      Finset.mul_prod_erase Finset.univ (fun v ↦ p v z) (Finset.mem_univ u)]; rfl
  let sndL : WithLp 2 (Φ × K) →L[ℝ] K :=
    (ContinuousLinearMap.snd ℝ Φ K).comp e.toContinuousLinearMap
  have hcost_fd : HasFDerivAt (pfxCost M P s₀ x ξ) ((fderiv ℝ (fun κ' ↦ M.cost
      (prefixState M (P.cont κ') s₀ x ξ t (Nat.le_succ t)) (x (Fin.last t), (P.cont κ').act
        (prefixState M (P.cont κ') s₀ x ξ t (Nat.le_succ t)) (x (Fin.last t)))
      (ξ (Fin.last t))) κz).comp sndL) z := (hck.hasFDerivAt.comp z
    sndL.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  let rawD : StrongDual ℝ (WithLp 2 (Φ × K)) := pfxProbProd M P s₀ x ξ z •
    (pfxCost M P s₀ x ξ z • ∑ u : Fin (t + 1), fderiv ℝ (pfxLogProb M P s₀ x ξ u) z +
      fderiv ℝ (pfxCost M P s₀ x ξ) z)
  have hraw_fd :
      HasFDerivAt (fun z' ↦ pfxProbProd M P s₀ x ξ z' * pfxCost M P s₀ x ξ z') rawD z := by
    refine (hprod_fd.mul hcost_fd.differentiableAt.hasFDerivAt).congr_fderiv ?_; dsimp only [rawD]
    rw [add_comm, smul_add, smul_smul, mul_comm (pfxCost _ _ _ _ _ _), ← smul_smul]
  have hlog_grad : ∀ u : Fin (t + 1),
      (toDual ℝ (WithLp 2 (Φ × K))).symm (fderiv ℝ (pfxLogProb M P s₀ x ξ u) z) =
        WithLp.toLp 2 (discLogScorePhi P φz (prefixState M (P.cont κz) s₀ x ξ u.1
          (Nat.le_of_lt u.2)) (x u), gradient (fun κ' ↦ Real.log ((P.disc φz).prob
          (prefixState M (P.cont κ') s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u))) κz) := fun u ↦
    toDual_symm_fderiv_prod ((hp_diff u).log (hp_pos u).ne')
  have hcost_grad : (toDual ℝ (WithLp 2 (Φ × K))).symm (fderiv ℝ (pfxCost M P s₀ x ξ) z) =
      WithLp.toLp 2 (0, gradient (fun κ' ↦ pfxCost M P s₀ x ξ (WithLp.toLp 2 (φz, κ'))) κz) := by
    rw [toDual_symm_fderiv_prod hcost_fd.differentiableAt]
    have hg0 : gradient (fun φ' ↦ pfxCost M P s₀ x ξ (WithLp.toLp 2 (φ', κz))) φz = 0 := by
      change gradient (Function.const Φ (M.cost (prefixState M (P.cont κz) s₀ x ξ t (Nat.le_succ t))
        (x (Fin.last t), (P.cont κz).act (prefixState M (P.cont κz) s₀ x ξ t (Nat.le_succ t))
          (x (Fin.last t))) (ξ (Fin.last t)))) φz = 0
      exact gradient_const _ _
    rw [hg0]
  have hraw_eq : rawD = toDual ℝ (WithLp 2 (Φ × K)) (pfxSliceVec P M s₀ x z ξ) := by
    apply (toDual ℝ (WithLp 2 (Φ × K))).symm.injective
    simp only [rawD, map_add, map_smul, map_sum, hlog_grad, hcost_grad,
      LinearIsometryEquiv.symm_apply_apply]
    refine WithLp.ofLp_injective (p := 2) ?_
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sum]
    refine Prod.ext ?_ ?_ <;>
      simp [pfxSliceVec, z, pfxLogProb, discLogScorePhi_apply, mul_smul, Finset.smul_sum,
        Prod.fst_sum, Prod.snd_sum]
  rw [hraw_eq] at hraw_fd; refine ⟨hraw_fd, ?_⟩
  rw [(toDual ℝ (WithLp 2 (Φ × K))).norm_map]
  have hlp : ∀ (a : Φ) (b : K), ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := fun a b ↦ by
    rw [← Real.sqrt_sq (add_nonneg (norm_nonneg a) (norm_nonneg b)), ← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_; rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2; nlinarith [norm_nonneg a, norm_nonneg b]
  have hr := pfxProbProd_range M P s₀ x ξ z
  have hwc : |pfxProbProd M P s₀ x ξ z * pfxCost M P s₀ x ξ z| ≤ B_c := by
    rw [abs_mul, abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans (hReg.hasBoundedCost.abs_cost_le _ _ _)
  have hb1 : ‖(pfxProbProd M P s₀ x ξ z * pfxCost M P s₀ x ξ z) • ∑ u : Fin (t + 1),
      discLogScorePhi P φz (prefixState M (P.cont κz) s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)‖ ≤
      ((t : ℝ) + 1) * B_c * B_phi := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hwc (norm_sum_fin_succ_le _ fun u ↦ by
        rw [discLogScorePhi_apply, norm_gradient_eq_norm_fderiv]
        exact hReg.norm_fderiv_log_prob_phi_le φz hz.1 _ _)
      (norm_nonneg _) hReg.hasBoundedCost.nonneg).trans_eq (by ring)
  have hb2 : ‖(pfxProbProd M P s₀ x ξ z * pfxCost M P s₀ x ξ z) • ∑ u : Fin (t + 1),
      gradient (fun κ' ↦ pfxLogProb M P s₀ x ξ u (WithLp.toLp 2 (φz, κ'))) κz‖ ≤
      ((t : ℝ) + 1) * B_c * B_kappa := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hwc (norm_sum_fin_succ_le _ fun u ↦ by
        rw [norm_gradient_eq_norm_fderiv]; exact (hprobs u).2)
      (norm_nonneg _) hReg.hasBoundedCost.nonneg).trans_eq (by ring)
  have hb3 : ‖pfxProbProd M P s₀ x ξ z •
      gradient (fun κ' ↦ pfxCost M P s₀ x ξ (WithLp.toLp 2 (φz, κ'))) κz‖ ≤ B_grad_c := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans ?_
    rw [norm_gradient_eq_norm_fderiv]; exact hcbd
  exact (hlp _ _).trans ((add_le_add hb1 ((norm_add_le _ _).trans
    (add_le_add hb2 hb3))).trans_eq (by ring))

/-- Stagewise differentiation (`\label{eq:single-cost-grad}`, lines 1022--1120): the period-$t$
expected cost has joint Fréchet derivative equal to
`(stageGradPhi, stageCrossKappa + stagePWKappa)`. -/
theorem hasFDerivAt_stageExpectedCost_eq [SeparableSpace Φ] [SeparableSpace K]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c)
    (t : ℕ) {φ : Φ} (hφ : φ ∈ U_Φ) {κ : K} (hκ : κ ∈ U_K) :
    HasFDerivAt (fun z : WithLp 2 (Φ × K) ↦
        stageExpectedCost M (P.disc (WithLp.ofLp z).1) (P.cont (WithLp.ofLp z).2) s₀ t)
      (toDual ℝ (WithLp 2 (Φ × K)) (WithLp.toLp 2 (stageGradPhi M P s₀ t φ κ,
        stageCrossKappa M P s₀ t φ κ + stagePWKappa M P s₀ t φ κ)))
      (WithLp.toLp 2 (φ, κ)) := by
  let ν := Measure.pi (fun _ : Fin (t + 1) ↦ M.noiseLaw)
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ Φ K
  let D : WithLp 2 (Φ × K) →L[ℝ] StrongDual ℝ (WithLp 2 (Φ × K)) :=
    (toDual ℝ (WithLp 2 (Φ × K))).toContinuousLinearEquiv.toContinuousLinearMap
  let inlLp : Φ →L[ℝ] WithLp 2 (Φ × K) := e.symm.toContinuousLinearMap.comp (.inl ℝ Φ K)
  let inrLp : K →L[ℝ] WithLp 2 (Φ × K) := e.symm.toContinuousLinearMap.comp (.inr ℝ Φ K)
  have hsum_pair : ∀ (u : Φ) (v : K), inlLp u + inrLp v = WithLp.toLp 2 (u, v) := fun u v ↦
    WithLp.ofLp_injective (p := 2) (by ext <;> simp [inlLp, inrLp, e])
  have hvec_z : ∀ (x : Fin (t + 1) → X) (ξ : Fin (t + 1) → Ξ),
      pfxSliceVec P M s₀ x (WithLp.toLp 2 (φ, κ)) ξ =
        inlLp ((pfxProbProd M P s₀ x ξ (WithLp.toLp 2 (φ, κ)) *
          pfxCost M P s₀ x ξ (WithLp.toLp 2 (φ, κ))) • ∑ u : Fin (t + 1),
          discLogScorePhi P φ (prefixState M (P.cont κ) s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) +
        inrLp ((pfxProbProd M P s₀ x ξ (WithLp.toLp 2 (φ, κ)) *
          pfxCost M P s₀ x ξ (WithLp.toLp 2 (φ, κ))) • ∑ u : Fin (t + 1),
          gradient (fun κ' ↦ pfxLogProb M P s₀ x ξ u (WithLp.toLp 2 (φ, κ'))) κ +
          pfxProbProd M P s₀ x ξ (WithLp.toLp 2 (φ, κ)) •
          gradient (fun κ' ↦ pfxCost M P s₀ x ξ (WithLp.toLp 2 (φ, κ'))) κ) :=
    fun _ _ ↦ (hsum_pair _ _).symm
  have hslice_fd : ∀ x : Fin (t + 1) → X, HasFDerivAt (fun z : WithLp 2 (Φ × K) ↦
      ∫ ξ : Fin (t + 1) → Ξ, pfxProbProd M P s₀ x ξ z * pfxCost M P s₀ x ξ z ∂ν)
      (toDual ℝ (WithLp 2 (Φ × K))
        (∫ ξ : Fin (t + 1) → Ξ, pfxSliceVec P M s₀ x (WithLp.toLp 2 (φ, κ)) ξ ∂ν))
      (WithLp.toLp 2 (φ, κ)) := fun x ↦ by
    obtain ⟨h1, h2, h3⟩ := pfxGrad_integrable hReg t hφ hκ x; change Integrable _ ν at h1 h2 h3
    have hvec_int : Integrable (fun ξ ↦ pfxSliceVec P M s₀ x (WithLp.toLp 2 (φ, κ)) ξ) ν :=
      ((inlLp.integrable_comp h1).add (inrLp.integrable_comp (h2.add h3))).congr
        (Eventually.of_forall fun ξ ↦ (hvec_z x ξ).symm)
    exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (s := e ⁻¹' (U_Φ ×ˢ U_K))
      (F' := fun z ξ ↦ toDual ℝ (WithLp 2 (Φ × K)) (pfxSliceVec P M s₀ x z ξ))
      (bound := fun _ ↦ ((t : ℝ) + 1) * B_c * (B_phi + B_kappa) + B_grad_c)
      (((hReg.isOpen_U_phi.prod hReg.isOpen_U_kappa).preimage e.continuous).mem_nhds
        (by simpa [e] using And.intro hφ hκ))
      (Eventually.of_forall fun z ↦ ((measurable_pfxProbProd M P s₀ x z).mul
        (measurable_pfxCost M P s₀ x z)).aestronglyMeasurable)
      (Integrable.of_bound ((measurable_pfxProbProd M P s₀ x (WithLp.toLp 2 (φ, κ))).mul
        (measurable_pfxCost M P s₀ x (WithLp.toLp 2 (φ, κ)))).aestronglyMeasurable B_c
        (Eventually.of_forall fun ξ ↦ by
          have hr := pfxProbProd_range M P s₀ x ξ (WithLp.toLp 2 (φ, κ))
          rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hr.1]
          exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans
            (hReg.hasBoundedCost.abs_cost_le _ _ _)))
      (D.continuous.comp_aestronglyMeasurable hvec_int.aestronglyMeasurable)
      ((hReg.ae_regular_kappa t x).mono fun ξ hξ z hz ↦
        (pfx_pointwise_deriv_and_bound hReg hξ hz).2) (integrable_const _)
      ((hReg.ae_regular_kappa t x).mono fun ξ hξ z hz ↦
        (pfx_pointwise_deriv_and_bound hReg hξ hz).1)).congr_fderiv
      ((toDual ℝ (WithLp 2 (Φ × K))).toLinearIsometry.integral_comp_comm _)
  have hsum_fd : HasFDerivAt (fun z : WithLp 2 (Φ × K) ↦
      stageExpectedCost M (P.disc (WithLp.ofLp z).1) (P.cont (WithLp.ofLp z).2) s₀ t)
      (∑ x : Fin (t + 1) → X, toDual ℝ (WithLp 2 (Φ × K))
        (∫ ξ : Fin (t + 1) → Ξ, pfxSliceVec P M s₀ x (WithLp.toLp 2 (φ, κ)) ξ ∂ν))
      (WithLp.toLp 2 (φ, κ)) := by
    rw [show (fun z : WithLp 2 (Φ × K) ↦ stageExpectedCost M (P.disc (WithLp.ofLp z).1)
        (P.cont (WithLp.ofLp z).2) s₀ t) = fun z ↦ ∑ x : Fin (t + 1) → X,
          ∫ ξ : Fin (t + 1) → Ξ, pfxProbProd M P s₀ x ξ z * pfxCost M P s₀ x ξ z ∂ν from
      funext fun z ↦ stageExpectedCost_eq_prefix hReg.hasBoundedCost _ _ s₀ t]
    exact HasFDerivAt.fun_sum fun x _ ↦ hslice_fd x
  refine hsum_fd.congr_fderiv ?_
  have hslice_eq : ∀ x : Fin (t + 1) → X,
      ∫ ξ, pfxSliceVec P M s₀ x (WithLp.toLp 2 (φ, κ)) ξ ∂ν =
      inlLp (∫ ξ, pfxProbProd M P s₀ x ξ (WithLp.toLp 2 (φ, κ)) • (pfxCost M P s₀ x ξ
        (WithLp.toLp 2 (φ, κ)) • ∑ u : Fin (t + 1), discLogScorePhi P φ
          (prefixState M (P.cont κ) s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) ∂ν) +
        inrLp ((∫ ξ, pfxProbProd M P s₀ x ξ (WithLp.toLp 2 (φ, κ)) • (pfxCost M P s₀ x ξ
          (WithLp.toLp 2 (φ, κ)) • ∑ u : Fin (t + 1), gradient (fun κ' ↦
            pfxLogProb M P s₀ x ξ u (WithLp.toLp 2 (φ, κ'))) κ) ∂ν) +
        ∫ ξ, pfxProbProd M P s₀ x ξ (WithLp.toLp 2 (φ, κ)) •
          gradient (fun κ' ↦ pfxCost M P s₀ x ξ (WithLp.toLp 2 (φ, κ'))) κ ∂ν) := fun x ↦ by
    obtain ⟨h1, h2, h3⟩ := pfxGrad_integrable hReg t hφ hκ x
    change Integrable _ ν at h1 h2 h3; simp_rw [mul_smul] at h1 h2; simp_rw [hvec_z x, mul_smul]
    exact (integral_add (inlLp.integrable_comp h1) (inrLp.integrable_comp (h2.add h3))).trans
      (congrArg₂ (· + ·) (inlLp.integral_comp_comm h1)
        ((inrLp.integral_comp_comm (h2.add h3)).trans (congrArg inrLp (integral_add h2 h3))))
  rw [← map_sum]; congr 1
  simp_rw [hslice_eq, Finset.sum_add_distrib, ← map_sum, Finset.sum_add_distrib, hsum_pair]
  have hi := fun x ↦ pfxGrad_integrable hReg t hφ hκ x
  have h1 : (∑ x : Fin (t + 1) → X, ∫ ξ, pfxProbProd M P s₀ x ξ (WithLp.toLp 2 (φ, κ)) •
      (pfxCost M P s₀ x ξ (WithLp.toLp 2 (φ, κ)) • ∑ u : Fin (t + 1), discLogScorePhi P φ
        (prefixState M (P.cont κ) s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) ∂ν) =
      stageGradPhi M P s₀ t φ κ :=
    (integral_hybridTrajMeasure_prefix M (P.disc φ) (P.cont κ) s₀ (t + 1) fun x ↦
      (hi x).1.congr (Eventually.of_forall fun _ ↦ mul_smul _ _ _)).symm.trans
      (integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only [pfxCost]; rw [trajStepCost_apply,
          prefixState_eq_trajState M (P.cont κ) s₀ ω t (Nat.le_succ t), Fin.val_last]
        congr 1; exact Finset.sum_congr rfl fun u _ ↦ by
          rw [prefixState_eq_trajState M (P.cont κ) s₀ ω u.1 (Nat.le_of_lt u.2)]))
  have h2 : (∑ x : Fin (t + 1) → X, ∫ ξ, pfxProbProd M P s₀ x ξ (WithLp.toLp 2 (φ, κ)) •
      (pfxCost M P s₀ x ξ (WithLp.toLp 2 (φ, κ)) • ∑ u : Fin (t + 1),
        gradient (fun κ' ↦ pfxLogProb M P s₀ x ξ u (WithLp.toLp 2 (φ, κ'))) κ) ∂ν) =
      stageCrossKappa M P s₀ t φ κ :=
    (integral_hybridTrajMeasure_prefix M (P.disc φ) (P.cont κ) s₀ (t + 1) fun x ↦
      (hi x).2.1.congr (Eventually.of_forall fun _ ↦ mul_smul _ _ _)).symm.trans
      (integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only [pfxCost]; rw [trajStepCost_apply,
          prefixState_eq_trajState M (P.cont κ) s₀ ω t (Nat.le_succ t), Fin.val_last]
        congr 1; exact Finset.sum_congr rfl fun u _ ↦ by
          rw [trajLogScoreKappa_apply, pfx_traj_log_eq]))
  have h3 : (∑ x : Fin (t + 1) → X, ∫ ξ, pfxProbProd M P s₀ x ξ (WithLp.toLp 2 (φ, κ)) •
      gradient (fun κ' ↦ pfxCost M P s₀ x ξ (WithLp.toLp 2 (φ, κ'))) κ ∂ν) =
      stagePWKappa M P s₀ t φ κ :=
    (integral_hybridTrajMeasure_prefix M (P.disc φ) (P.cont κ) s₀ (t + 1)
      fun x ↦ (hi x).2.2).symm.trans (integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [trajCostGradKappa_apply, pfx_traj_cost_eq]))
  rw [h1, h2, h3]

end HilbertStage
end Stagewise
end Papers.arxiv_2605_14297
