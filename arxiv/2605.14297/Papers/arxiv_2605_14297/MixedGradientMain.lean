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

public import Papers.arxiv_2605_14297.MixedGradient
public import Papers.arxiv_2605_14297.PolicyRegularityErrata

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Calculus.Gradient

/-!
# Mixed Policy Gradient Theorem (`thm:mixed-gradient`)

Proves Theorem 1 (`\label{thm:mixed-gradient}`, `\label{eq:grad-phi}`, `\label{eq:grad-kappa}`)
from stagewise differentiation via discounted series differentiation (`hasFDerivAt_tsum`), Fubini
summation swap, and the Markov tower identity `markov_tower_hybridTrajMeasure`, plus
baseline-subtracted advantage (`Q - V`) corollaries and a non-vacuity witness instantiation.

## Main declarations

- `Papers.«arxiv-2605.14297».hasFDerivAt_objectiveJ`,
  `Papers.«arxiv-2605.14297».hasGradientAt_objectiveJ`,
  `Papers.«arxiv-2605.14297».hasGradientAt_objectiveJ_phi`,
  `Papers.«arxiv-2605.14297».hasGradientAt_objectiveJ_kappa`: full infinite-horizon mixed policy
  gradient theorem (`thm:mixed-gradient`, `eq:grad-phi`, `eq:grad-kappa`).
- `Papers.«arxiv-2605.14297».discretePolicyGrad_eq_sub_baseline`,
  `Papers.«arxiv-2605.14297».discretePolicyGrad_eq_sub_valueFn`,
  `Papers.«arxiv-2605.14297».crossTermContGrad_eq_sub_baseline`,
  `Papers.«arxiv-2605.14297».crossTermContGrad_eq_sub_valueFn`: baseline subtraction
  (including `Q - V`).
- `Papers.«arxiv-2605.14297».hasGradientAt_objectiveJ_witness`: concrete non-degenerate
  instantiation of `hasGradientAt_objectiveJ` on `mgWitnessMDP` and `mgWitnessPolicy`.

## Source correspondence

Corresponds to `neurips_2026.tex` (`arXiv:2605.14297v1`):
Section 2.2 (`\label{sec:policy-and-gradient}`, lines 387--415), Appendix B.3
(`\label{appendix:hybrid-gradient-proof}`, lines 998--1170), and Appendix D.3 (line 1749).
-/

public section
noncomputable section

namespace Papers.arxiv_2605_14297

open Filter Function InnerProductSpace MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology ENNReal NNReal Papers.arxiv_2605_14297

section Helpers
variable {Φ K : Type*} [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {dS p : ℕ} {X Ξ : Type*} [Fintype X] [MeasurableSpace Ξ]
  {M : HybridMDP dS p X Ξ} {P : ParamHybridPolicy Φ K dS p X} {γ : ℝ}
  {s₀ : EuclideanSpace ℝ (Fin dS)} {U_Φ : Set Φ} {U_K : Set K} {φ₀ : Φ} {κ₀ : K}
  {B_c B_phi B_kappa B_grad_c : ℝ}

private lemma hilbertBasis_tendsto_sum_local (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] (h₀ : H) :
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

private lemma tendsto_fderiv_eval_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {h₀ : H} (hf : DifferentiableAt ℝ f h₀) (v : H) :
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

private lemma stronglyMeasurable_gradient_of_diff {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    {g : α → H → ℝ} {h₀ : H} (hg : ∀ h, Measurable (fun a ↦ g a h))
    (hdiff : ∀ a, DifferentiableAt ℝ (g a) h₀) :
    StronglyMeasurable (fun a ↦ gradient (g a) h₀) := by
  obtain ⟨w, b, S, hlim⟩ := hilbertBasis_tendsto_sum_local H h₀
  have hfe : ∀ v : H, StronglyMeasurable (fun a ↦ fderiv ℝ (g a) h₀ v) := fun v ↦
    stronglyMeasurable_of_tendsto atTop
      (fun _ ↦ (measurable_const.mul ((hg _).sub (hg _))).stronglyMeasurable)
      (tendsto_pi_nhds.2 fun a ↦ tendsto_fderiv_eval_local (hdiff a) v)
  refine stronglyMeasurable_of_tendsto atTop (fun n ↦ ?_)
    (tendsto_pi_nhds.2 fun a ↦ hlim (g a))
  convert Finset.stronglyMeasurable_fun_sum (S n) fun i _ ↦ (hfe (b i)).smul_const (b i)

private lemma measurable_traj_actionValueFn [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c)
    (t : ℕ) :
    Measurable (fun ω : ℕ → X × Ξ ↦ actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
      (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) := by
  classical
  have hxt : Measurable (fun ω : ℕ → X × Ξ ↦ (ω t).1) := measurable_fst.comp (measurable_pi_apply t)
  have hst : Measurable (fun ω : ℕ → X × Ξ ↦ trajState M (P.cont κ₀) s₀ ω t) :=
    (measurable_trajState M (P.cont κ₀) t).comp ((measurable_const (a := s₀)).prodMk measurable_id)
  rw [show (fun ω : ℕ → X × Ξ ↦ actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
        (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) =
      fun ω ↦ ∑ x : X, (if (ω t).1 = x then (1 : ℝ) else 0) *
        postDiscreteQ M γ (P.disc φ₀) (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω t) x from
    funext fun _ ↦ by simp [trajAction_apply, postDiscreteQ_apply]]
  refine Finset.measurable_sum Finset.univ fun x _ ↦ ?_
  have hQ : Measurable (fun s ↦ postDiscreteQ M γ (P.disc φ₀) (P.cont κ₀) s x) := by
    simp_rw [postDiscreteQ_def]
    exact (measurable_actionValueFn hReg.hasBoundedCost hReg.gamma_nonneg hReg.gamma_lt_one
      (P.disc φ₀) (P.cont κ₀) x).comp (measurable_id.prodMk ((P.cont κ₀).measurable_act x))
  exact (Measurable.ite (hxt (measurableSet_singleton x)) measurable_const measurable_const).mul
    (hQ.comp hst)

private lemma integrable_tsum_geom_bound {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [CompleteSpace E] {f : ℕ → α → E}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (B : ℝ)
    (hsm : ∀ t : ℕ, AEStronglyMeasurable (f t) μ)
    (hbd : ∀ t : ℕ, ∀ᵐ a ∂μ, ‖f t a‖ ≤ γ ^ t * B) :
    Integrable (fun a ↦ ∑' t : ℕ, f t a) μ := by
  have hg := (summable_geometric_of_lt_one hγ0 hγ1).mul_right B
  have hsum : ∀ᵐ a ∂μ, ∀ t : ℕ, ‖f t a‖ ≤ γ ^ t * B := ae_all_iff.2 hbd
  refine Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun N a ↦ ∑ t ∈ Finset.range N, f t a)
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun t _ ↦ hsm t) (by
      filter_upwards [hsum] with a ha
      exact (Summable.of_norm_bounded hg ha).hasSum.tendsto_sum_nat))
    (B / (1 - γ)) ?_
  filter_upwards [hsum] with a ha
  have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ha hg
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum ha hg).trans_eq (by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hγ0 hγ1, div_eq_mul_inv, mul_comm]))

private lemma ae_prefix_prob_diff_kappa
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c)
    (v : ℕ) (x₀ : Fin v → X) (xLast : X) :
    ∀ᵐ ξ₀ ∂(Measure.pi (fun _ : Fin v ↦ M.noiseLaw)),
      DifferentiableAt ℝ (fun κ' ↦ Real.log ((P.disc φ₀).prob
        (prefixState M (P.cont κ') s₀ x₀ ξ₀ v le_rfl) xLast)) κ₀ ∧
      ‖fderiv ℝ (fun κ' ↦ Real.log ((P.disc φ₀).prob
        (prefixState M (P.cont κ') s₀ x₀ ξ₀ v le_rfl) xLast)) κ₀‖ ≤ B_kappa := by
  let x : Fin (v + 1) → X := Fin.snoc x₀ xLast
  let ν₀ : Measure (Fin v → Ξ) := Measure.pi (fun _ : Fin v ↦ M.noiseLaw)
  let ν₁ : Measure (Fin (v + 1) → Ξ) := Measure.pi (fun _ : Fin (v + 1) ↦ M.noiseLaw)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (v + 1) ↦ Ξ) (Fin.last v)).symm
  let P_good : (Fin (v + 1) → Ξ) → Prop := fun ξ ↦
    DifferentiableAt ℝ (fun θ' : Φ × K ↦ (P.disc θ'.1).prob
      (prefixState M (P.cont θ'.2) s₀ x ξ v (Nat.le_of_lt (Fin.last v).2)) (x (Fin.last v)))
      (φ₀, κ₀) ∧
    ‖fderiv ℝ (fun κ' ↦ Real.log ((P.disc φ₀).prob
      (prefixState M (P.cont κ') s₀ x ξ v (Nat.le_of_lt (Fin.last v).2))
      (x (Fin.last v)))) κ₀‖ ≤ B_kappa
  have hae₁ : ∀ᵐ ξ ∂ν₁, P_good ξ :=
    (hReg.ae_regular_kappa v x).mono fun ξ hξ ↦ (hξ φ₀ hReg.mem_U_phi κ₀ hReg.mem_U_kappa).1
      (Fin.last v)
  have he_mp : MeasurePreserving e (M.noiseLaw.prod ν₀) ν₁ :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (v + 1) ↦ M.noiseLaw) (Fin.last v)).symm
  have he_eq : ∀ (ξ₀ : Fin v → Ξ) (ξl : Ξ), e (ξl, ξ₀) = Fin.snoc ξ₀ ξl := fun ξ₀ ξl ↦ by
    ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [e, MeasurableEquiv.piFinSuccAbove]
  have hae_prod : ∀ᵐ p : Ξ × (Fin v → Ξ) ∂(M.noiseLaw.prod ν₀), P_good (Fin.snoc p.2 p.1) := by
    have hq := he_mp.quasiMeasurePreserving.ae hae₁
    refine hq.mono fun p hp ↦ ?_
    rwa [← he_eq p.2 p.1]
  have hae_swap : ∀ᵐ q : (Fin v → Ξ) × Ξ ∂(ν₀.prod M.noiseLaw), P_good (Fin.snoc q.1 q.2) :=
    (Measure.measurePreserving_swap (μ := ν₀) (ν := M.noiseLaw)).quasiMeasurePreserving.ae hae_prod
  filter_upwards [Measure.ae_ae_of_ae_prod hae_swap] with ξ₀ hξ₀
  obtain ⟨ξl, hP⟩ := hξ₀.exists
  have hps : ∀ κ' : K, prefixState M (P.cont κ') s₀ x (Fin.snoc ξ₀ ξl) v
      (Nat.le_of_lt (Fin.last v).2) = prefixState M (P.cont κ') s₀ x₀ ξ₀ v le_rfl := fun κ' ↦ by
    simpa [x] using prefixState_snoc_le M (P.cont κ') s₀ x₀ xLast ξ₀ ξl v le_rfl
  have hd : DifferentiableAt ℝ (fun κ' ↦ Real.log ((P.disc φ₀).prob
      (prefixState M (P.cont κ') s₀ x₀ ξ₀ v le_rfl) xLast)) κ₀ := by
    have h0 := (hP.1.comp κ₀ ((differentiableAt_const φ₀).prodMk differentiableAt_id)).log
      (hReg.prob_pos φ₀ hReg.mem_U_phi _ _).ne'
    refine h0.congr_of_eventuallyEq (Eventually.of_forall fun κ' ↦ ?_)
    simp [hps κ', x]
  refine ⟨hd, ?_⟩
  have heq : (fun κ' ↦ Real.log ((P.disc φ₀).prob (prefixState M (P.cont κ') s₀ x₀ ξ₀ v le_rfl)
      xLast)) = fun κ' ↦ Real.log ((P.disc φ₀).prob
      (prefixState M (P.cont κ') s₀ x (Fin.snoc ξ₀ ξl) v (Nat.le_of_lt (Fin.last v).2))
      (x (Fin.last v))) := funext fun κ' ↦ by simp [hps κ', x]
  rw [heq]; exact hP.2

private lemma integral_tsum_tower_eq [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c)
    {sc : (ℕ → X × Ξ) → ℕ → E} {B_sc : ℝ} (hB_sc : 0 ≤ B_sc)
    (hsc_sm : ∀ v : ℕ, AEStronglyMeasurable (fun ω ↦ sc ω v)
      (hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀))
    (hsc_bd : ∀ᵐ ω ∂(hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀), ∀ v : ℕ, ‖sc ω v‖ ≤ B_sc)
    (hsc_psi : ∀ v : ℕ, ∃ (ψ : (Fin v → X) → (Fin v → Ξ) → X → E),
      (∀ x₀ xLast, StronglyMeasurable (fun ξ₀ : Fin v → Ξ ↦ ψ x₀ ξ₀ xLast)) ∧
      (∀ x₀ ξ₀ xLast, ‖ψ x₀ ξ₀ xLast‖ ≤ B_sc) ∧
      (∀ᵐ ω ∂(hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀),
        sc ω v = ψ (fun i : Fin v ↦ (ω i.1).1) (fun i : Fin v ↦ (ω i.1).2) (ω v).1)) :
    (∑' t : ℕ, γ ^ t • ∫ ω, (trajStepCost M (P.cont κ₀) s₀ ω t) • (∑ u : Fin (t + 1), sc ω u.1)
        ∂(hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀)) =
      ∫ ω, (∑' v : ℕ, (γ ^ v * actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
        (trajState M (P.cont κ₀) s₀ ω v) (trajAction M (P.cont κ₀) s₀ ω v)) • sc ω v)
        ∂(hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀) := by
  let μ := hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀
  let F : ℕ × ℕ → (ℕ → X × Ξ) → E := fun p ω ↦
    if h : p.2 ≤ p.1 then (γ ^ p.1 * trajStepCost M (P.cont κ₀) s₀ ω p.1) • sc ω p.2 else 0
  have hF_bd : ∀ p : ℕ × ℕ, ∀ᵐ ω ∂μ, ‖F p ω‖ ≤ if p.2 ≤ p.1 then γ ^ p.1 * (B_c * B_sc) else 0 :=
    fun p ↦ hsc_bd.mono fun ω hω ↦ by
      dsimp only [F]; split_ifs with h
      · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg p.1),
          mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (abs_trajStepCost_le hReg.hasBoundedCost
          _ _ _ _) (hω p.2) (norm_nonneg _) hReg.hasBoundedCost.nonneg)
          (pow_nonneg hReg.gamma_nonneg p.1)
      · simp
  have hF_int : ∀ p : ℕ × ℕ, Integrable (F p) μ := fun p ↦ by
    dsimp only [F]; split_ifs with h
    · refine Integrable.of_bound
        (((measurable_const.mul ((measurable_trajStepCost M (P.cont κ₀) p.1).comp
          ((measurable_const (a := s₀)).prodMk measurable_id))).aestronglyMeasurable).smul
            (hsc_sm p.2))
        (γ ^ p.1 * (B_c * B_sc)) ((hF_bd p).mono fun ω hω ↦ by simpa [F, h] using hω)
    · exact integrable_zero _ _ _
  have hMaj_sum : Summable (fun p : ℕ × ℕ ↦
      if p.2 ≤ p.1 then γ ^ p.1 * (B_c * B_sc) else 0) := by
    let e : (Σ t : ℕ, Fin (t + 1)) ≃ {p : ℕ × ℕ // p.2 ≤ p.1} :=
      { toFun := fun ⟨t, u⟩ ↦ ⟨(t, u.1), Nat.le_of_lt_succ u.2⟩
        invFun := fun ⟨p, hp⟩ ↦ ⟨p.1, ⟨p.2, Nat.lt_succ_of_le hp⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    have hsig : Summable (fun q : Σ t : ℕ, Fin (t + 1) ↦ γ ^ q.1 * (B_c * B_sc)) := by
      refine (summable_sigma_of_nonneg fun q ↦ mul_nonneg (pow_nonneg hReg.gamma_nonneg q.1)
        (mul_nonneg hReg.hasBoundedCost.nonneg hB_sc)).2 ⟨fun _ ↦ Summable.of_finite, ?_⟩
      simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simpa [Nat.cast_add, Nat.cast_one, mul_mul_mul_comm, mul_comm, mul_left_comm, mul_assoc] using
        summable_geom_mul_linear hReg.gamma_nonneg hReg.gamma_lt_one (B_c * B_sc) 0
    have hsub : Summable (fun q : {p : ℕ × ℕ // p.2 ≤ p.1} ↦ γ ^ q.1.1 * (B_c * B_sc)) :=
      e.summable_iff.1 hsig
    exact (summable_subtype_iff_indicator (s := {p : ℕ × ℕ | p.2 ≤ p.1})
      (f := fun p : ℕ × ℕ ↦ γ ^ p.1 * (B_c * B_sc)).1 hsub).congr fun p ↦ by
      by_cases hp : p.2 ≤ p.1 <;> simp [Set.indicator, hp]
  have hF_sum : Summable (fun p : ℕ × ℕ ↦ ∫ ω, ‖F p ω‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun p ↦ (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const _) (hF_bd p)).trans (by simp [probReal_univ]))
      hMaj_sum
  have hlhs : (∑' t : ℕ, γ ^ t • ∫ ω, (trajStepCost M (P.cont κ₀) s₀ ω t) •
      (∑ u : Fin (t + 1), sc ω u.1) ∂μ) = ∫ ω, (∑' p : ℕ × ℕ, F p ω) ∂μ := by
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
    have hswap : (∑' p : ℕ × ℕ, ∫ ω, F p ω ∂μ) =
        ∑' t : ℕ, ∑' v : ℕ, ∫ ω, F (t, v) ω ∂μ := Summable.tsum_prod'
      (Summable.of_norm_bounded hF_sum fun p ↦ norm_integral_le_integral_norm _)
      fun t ↦ summable_of_ne_finset_zero (s := Finset.range (t + 1)) fun v hv ↦ by
        simp only [Finset.mem_range, not_lt] at hv
        have hFv : ∀ ω, F (t, v) ω = 0 := fun ω ↦ by
          simp [F, Nat.not_le_of_gt (Nat.lt_of_succ_le hv)]
        simp [hFv]
    rw [hswap]; refine tsum_congr fun t ↦ ?_
    have hfin : (∑' v : ℕ, ∫ ω, F (t, v) ω ∂μ) =
        ∑ v ∈ Finset.range (t + 1), ∫ ω, F (t, v) ω ∂μ :=
      tsum_eq_sum fun v hv ↦ by
        simp only [Finset.mem_range, not_lt] at hv
        simp [F, Nat.not_le_of_gt (Nat.lt_of_succ_le hv)]
    rw [hfin, ← integral_finsetSum _ (fun _ _ ↦ hF_int _), ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [← Fin.sum_univ_eq_sum_range (n := t + 1) (fun i ↦ F (t, i) ω)]
    have hFt : ∀ u : Fin (t + 1),
        F (t, u.1) ω = (γ ^ t * trajStepCost M (P.cont κ₀) s₀ ω t) • sc ω u.1 := fun u ↦ by
      simp [F, Nat.le_of_lt_succ u.2]
    simp_rw [hFt, ← Finset.smul_sum, smul_smul]
  have hcol_int : ∀ v : ℕ, Integrable (fun ω ↦
      (γ ^ v • (∑' k : ℕ, γ ^ k * trajStepCost M (P.cont κ₀) s₀ ω (v + k))) • sc ω v) μ :=
    fun v ↦ by
    have hs_sm : AEStronglyMeasurable (fun ω ↦
        (γ ^ v • (∑' k : ℕ, γ ^ k * trajStepCost M (P.cont κ₀) s₀ ω (v + k))) • sc ω v) μ := by
      have hm_ts : Measurable (fun ω : ℕ → X × Ξ ↦
          ∑' k : ℕ, γ ^ k * trajStepCost M (P.cont κ₀) s₀ ω (v + k)) :=
        measurable_of_tendsto_metrizable
          (fun N ↦ Finset.measurable_sum (Finset.range N) fun k _ ↦
            measurable_const.mul ((measurable_trajStepCost M (P.cont κ₀) (v + k)).comp
              ((measurable_const (a := s₀)).prodMk measurable_id)))
          (tendsto_pi_nhds.2 fun ω ↦ by
            have hsh : (fun k : ℕ ↦ γ ^ k * trajStepCost M (P.cont κ₀) s₀ ω (v + k)) =
                fun k ↦ γ ^ k * trajStepCost M (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω v)
                  (fun i ↦ ω (v + i)) k := funext fun k ↦ by
              congr 1; exact trajStepCost_shift _ _ _ _ _ _
            have hten := (summable_discountedStepCost hReg.hasBoundedCost hReg.gamma_nonneg
              hReg.gamma_lt_one (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω v)
              (fun i ↦ ω (v + i))).hasSum.tendsto_sum_nat
            change Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
                γ ^ k * trajStepCost M (P.cont κ₀) s₀ ω (v + k))
              atTop (𝓝 (∑' k : ℕ, γ ^ k * trajStepCost M (P.cont κ₀) s₀ ω (v + k)))
            simpa only [← hsh] using hten)
      exact ((measurable_const.mul hm_ts).aestronglyMeasurable).smul (hsc_sm v)
    refine Integrable.of_bound hs_sm (γ ^ v * (B_c / (1 - γ) * B_sc)) (hsc_bd.mono fun ω hω ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, smul_eq_mul, abs_mul,
      abs_of_nonneg (pow_nonneg hReg.gamma_nonneg v)]
    have hts := abs_tsum_discountedStepCost_le hReg.hasBoundedCost hReg.gamma_nonneg
      hReg.gamma_lt_one (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω v) (fun i ↦ ω (v + i))
    simp_rw [← trajStepCost_shift] at hts
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hts (pow_nonneg hReg.gamma_nonneg v)) (hω v)
      (norm_nonneg _) (mul_nonneg (pow_nonneg hReg.gamma_nonneg v)
        (div_nonneg hReg.hasBoundedCost.nonneg (sub_nonneg.2 hReg.gamma_lt_one.le)))).trans_eq
      (by ring)
  have hq_int : ∀ v : ℕ, Integrable (fun ω ↦
      (γ ^ v * actionValueFn M γ (P.disc φ₀) (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω v)
        (trajAction M (P.cont κ₀) s₀ ω v)) • sc ω v) μ := fun v ↦
    Integrable.of_bound
      (((measurable_const.mul (measurable_traj_actionValueFn hReg v)).aestronglyMeasurable).smul
        (hsc_sm v))
      (γ ^ v * (B_c / (1 - γ) * B_sc)) (hsc_bd.mono fun ω hω ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg v)]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_actionValueFn_le hReg.hasBoundedCost
            hReg.gamma_nonneg hReg.gamma_lt_one _ _ _ _) (pow_nonneg hReg.gamma_nonneg v))
          (hω v) (norm_nonneg _) (mul_nonneg (pow_nonneg hReg.gamma_nonneg v)
            (div_nonneg hReg.hasBoundedCost.nonneg (sub_nonneg.2 hReg.gamma_lt_one.le)))).trans_eq
          (by ring))
  have hcol_sum : Summable (fun v : ℕ ↦
      ∫ ω, ‖(γ ^ v • (∑' k : ℕ, γ ^ k * trajStepCost M (P.cont κ₀) s₀ ω (v + k))) • sc ω v‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun v ↦ (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const (γ ^ v * (B_c / (1 - γ) * B_sc)))
        (hsc_bd.mono fun ω hω ↦ by
          dsimp only
          rw [norm_smul, Real.norm_eq_abs, smul_eq_mul, abs_mul,
            abs_of_nonneg (pow_nonneg hReg.gamma_nonneg v)]
          have hts := abs_tsum_discountedStepCost_le hReg.hasBoundedCost hReg.gamma_nonneg
            hReg.gamma_lt_one (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω v) (fun i ↦ ω (v + i))
          simp_rw [← trajStepCost_shift] at hts
          exact (mul_le_mul (mul_le_mul_of_nonneg_left hts (pow_nonneg hReg.gamma_nonneg v))
            (hω v) (norm_nonneg _) (mul_nonneg (pow_nonneg hReg.gamma_nonneg v)
              (div_nonneg hReg.hasBoundedCost.nonneg (sub_nonneg.2 hReg.gamma_lt_one.le)))).trans_eq
            (by ring))).trans (by simp [probReal_univ]))
      ((summable_geometric_of_lt_one hReg.gamma_nonneg hReg.gamma_lt_one).mul_right
        (B_c / (1 - γ) * B_sc))
  have hq_sum : Summable (fun v : ℕ ↦ ∫ ω,
      ‖(γ ^ v * actionValueFn M γ (P.disc φ₀) (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω v)
        (trajAction M (P.cont κ₀) s₀ ω v)) • sc ω v‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun v ↦ (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const (γ ^ v * (B_c / (1 - γ) * B_sc)))
        (hsc_bd.mono fun ω hω ↦ by
          dsimp only
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg v)]
          exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_actionValueFn_le hReg.hasBoundedCost
              hReg.gamma_nonneg hReg.gamma_lt_one _ _ _ _) (pow_nonneg hReg.gamma_nonneg v))
            (hω v) (norm_nonneg _) (mul_nonneg (pow_nonneg hReg.gamma_nonneg v)
              (div_nonneg hReg.hasBoundedCost.nonneg (sub_nonneg.2 hReg.gamma_lt_one.le)))).trans_eq
            (by ring))).trans (by simp [probReal_univ]))
      ((summable_geometric_of_lt_one hReg.gamma_nonneg hReg.gamma_lt_one).mul_right
        (B_c / (1 - γ) * B_sc))
  have hcol_swap : ∀ᵐ ω ∂μ, (∑' p : ℕ × ℕ, F p ω) = ∑' v : ℕ,
      (γ ^ v • (∑' k : ℕ, γ ^ k * trajStepCost M (P.cont κ₀) s₀ ω (v + k))) • sc ω v := by
    filter_upwards [hsc_bd] with ω hω
    have hsum_ω : Summable (fun p : ℕ × ℕ ↦ F p ω) :=
      Summable.of_norm_bounded hMaj_sum fun p ↦ by
        dsimp only [F]; split_ifs with h
        · rw [norm_smul, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (pow_nonneg hReg.gamma_nonneg p.1), mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (abs_trajStepCost_le hReg.hasBoundedCost
            _ _ _ _) (hω p.2) (norm_nonneg _) hReg.hasBoundedCost.nonneg)
            (pow_nonneg hReg.gamma_nonneg p.1)
        · simp
    have hsw : (∑' p : ℕ × ℕ, F p ω) = ∑' q : ℕ × ℕ, F q.swap ω :=
      (Equiv.prodComm ℕ ℕ).symm.tsum_eq (fun p ↦ F p ω) |>.symm
    have hsum_sw : Summable (fun q : ℕ × ℕ ↦ F q.swap ω) :=
      (Equiv.prodComm ℕ ℕ).summable_iff.2 hsum_ω
    have hs_col : ∀ v : ℕ, Summable (fun t : ℕ ↦ F (t, v) ω) := fun v ↦
      (summable_geom_mul_linear hReg.gamma_nonneg hReg.gamma_lt_one 0 (B_c * B_sc)).of_norm_bounded
        fun t ↦ by
          dsimp only [F]; split_ifs with h
          · rw [norm_smul, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t), mul_assoc]
            exact (mul_le_mul_of_nonneg_left (mul_le_mul
              (abs_trajStepCost_le hReg.hasBoundedCost _ _ _ _) (hω v) (norm_nonneg _)
              hReg.hasBoundedCost.nonneg) (pow_nonneg hReg.gamma_nonneg t)).trans_eq (by ring)
          · simp [mul_nonneg (pow_nonneg hReg.gamma_nonneg t)
              (mul_nonneg hReg.hasBoundedCost.nonneg hB_sc)]
    rw [hsw, hsum_sw.tsum_prod' (fun v ↦ hs_col v)]
    refine tsum_congr fun v ↦ ?_
    change (∑' t : ℕ, F (t, v) ω) = _
    rw [← (hs_col v).sum_add_tsum_nat_add v]
    have hzero : ∑ t ∈ Finset.range v, F (t, v) ω = 0 := Finset.sum_eq_zero fun t ht ↦ by
      simp [F, Nat.not_le_of_gt (Finset.mem_range.1 ht)]
    rw [hzero, zero_add]
    have hs_k : Summable (fun k : ℕ ↦
        γ ^ v * (γ ^ k * trajStepCost M (P.cont κ₀) s₀ ω (v + k))) := by
      have hs0 : Summable (fun k : ℕ ↦ γ ^ k * trajStepCost M (P.cont κ₀) s₀ ω (v + k)) := by
        have htr : (fun k : ℕ ↦ γ ^ k * trajStepCost M (P.cont κ₀) s₀ ω (v + k)) =
            fun k ↦ γ ^ k * trajStepCost M (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω v)
              (fun i ↦ ω (v + i)) k := funext fun k ↦ by
          congr 1; exact trajStepCost_shift _ _ _ _ _ _
        rw [htr]
        exact summable_discountedStepCost hReg.hasBoundedCost hReg.gamma_nonneg
          hReg.gamma_lt_one _ _ _
      exact hs0.mul_left _
    have hsmul_eq : (fun k : ℕ ↦ F (k + v, v) ω) = fun k ↦
        (γ ^ v * (γ ^ k * trajStepCost M (P.cont κ₀) s₀ ω (v + k))) • sc ω v := funext fun k ↦ by
      dsimp only [F]
      rw [dite_eq_left (Nat.le_add_left v k), Nat.add_comm k v, pow_add, mul_assoc]
    rw [hsmul_eq, hs_k.tsum_smul_const, tsum_mul_left, smul_eq_mul]
  rw [hlhs, integral_congr_ae hcol_swap,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hcol_int hcol_sum,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hq_int hq_sum]
  refine tsum_congr fun v ↦ ?_
  obtain ⟨ψ, hψ_sm, hψ_bd, hψ_ae⟩ := hsc_psi v
  have hl : (∫ ω, (γ ^ v • (∑' k : ℕ, γ ^ k * trajStepCost M (P.cont κ₀) s₀ ω (v + k))) • sc ω v
      ∂μ) = γ ^ v • ∫ ω, (∑' k : ℕ, γ ^ k * trajStepCost M (P.cont κ₀) s₀ ω (v + k)) •
        ψ (fun i : Fin v ↦ (ω i.1).1) (fun i : Fin v ↦ (ω i.1).2) (ω v).1 ∂μ := by
    rw [← integral_smul]
    refine integral_congr_ae (hψ_ae.mono fun ω hω ↦ ?_)
    dsimp only; rw [hω, smul_eq_mul, mul_smul]
  have hr : (∫ ω, (γ ^ v * actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
        (trajState M (P.cont κ₀) s₀ ω v) (trajAction M (P.cont κ₀) s₀ ω v)) • sc ω v ∂μ) =
      γ ^ v • ∫ ω, actionValueFn M γ (P.disc φ₀) (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω v)
        (trajAction M (P.cont κ₀) s₀ ω v) •
        ψ (fun i : Fin v ↦ (ω i.1).1) (fun i : Fin v ↦ (ω i.1).2) (ω v).1 ∂μ := by
    rw [← integral_smul]
    refine integral_congr_ae (hψ_ae.mono fun ω hω ↦ ?_)
    dsimp only; rw [hω, mul_smul]
  rw [hl, hr, markov_tower_hybridTrajMeasure hReg.hasBoundedCost hReg.gamma_nonneg hReg.gamma_lt_one
    (P.disc φ₀) (P.cont κ₀) s₀ v hψ_sm hψ_bd]

end Helpers

/-! ### 1. Infinite-Horizon Differentiation and Theorem 1 (`thm:mixed-gradient`) -/

section Theorem1
variable {Φ K : Type*} [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
  [SeparableSpace Φ] [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [SeparableSpace K] {dS p : ℕ} {X Ξ : Type*} [Fintype X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
  {M : HybridMDP dS p X Ξ} {P : ParamHybridPolicy Φ K dS p X} {γ : ℝ}
  {s₀ : EuclideanSpace ℝ (Fin dS)} {U_Φ : Set Φ} {U_K : Set K} {φ₀ : Φ} {κ₀ : K}
  {B_c B_phi B_kappa B_grad_c : ℝ}

private lemma joint_tsum_fderiv
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c) :
    HasFDerivAt (fun z : WithLp 2 (Φ × K) ↦
        P.objectiveJ M γ s₀ (WithLp.ofLp z))
      (toDual ℝ (WithLp 2 (Φ × K)) (WithLp.toLp 2
        (∑' t : ℕ, γ ^ t • stageGradPhi M P s₀ t φ₀ κ₀,
         ∑' t : ℕ, γ ^ t • (stageCrossKappa M P s₀ t φ₀ κ₀ +
           stagePWKappa M P s₀ t φ₀ κ₀))))
      (WithLp.toLp 2 (φ₀, κ₀)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ Φ K
  let D : WithLp 2 (Φ × K) →L[ℝ] StrongDual ℝ (WithLp 2 (Φ × K)) :=
    (toDual ℝ (WithLp 2 (Φ × K))).toContinuousLinearEquiv.toContinuousLinearMap
  let S := e ⁻¹' (U_Φ ×ˢ U_K)
  let z₀ := WithLp.toLp 2 (φ₀, κ₀)
  let A : ℝ := B_c * (B_phi + B_kappa)
  let B : ℝ := B_c * (B_phi + B_kappa) + B_grad_c
  let u : ℕ → ℝ := fun t ↦ γ ^ t * (((t : ℝ) + 1) * A + B)
  have hu : Summable u := summable_geom_mul_linear hReg.gamma_nonneg hReg.gamma_lt_one A B
  have hS_open : IsOpen S := (hReg.isOpen_U_phi.prod hReg.isOpen_U_kappa).preimage e.continuous
  have hS_conn : IsPreconnected S := by
    have hprod : IsPreconnected (U_Φ ×ˢ U_K) :=
      hReg.isPreconnected_U_phi.prod hReg.isPreconnected_U_kappa
    have him : e.symm '' (U_Φ ×ˢ U_K) = S := by
      ext z; simp only [S, e, Set.mem_image, Set.mem_preimage, Set.mem_prod,
        WithLp.prodContinuousLinearEquiv_apply, Prod.exists]
      exact ⟨fun ⟨a, b, hab, hz⟩ ↦ by subst hz; simpa using hab,
        fun h ↦ ⟨(WithLp.ofLp z).1, (WithLp.ofLp z).2, h,
          WithLp.ofLp_injective (p := 2) rfl⟩⟩
    rw [← him]
    exact hprod.image e.symm e.symm.continuous.continuousOn
  let f : ℕ → WithLp 2 (Φ × K) → ℝ := fun t z ↦
    γ ^ t * stageExpectedCost M (P.disc (WithLp.ofLp z).1) (P.cont (WithLp.ofLp z).2) s₀ t
  let gvec : ℕ → WithLp 2 (Φ × K) → WithLp 2 (Φ × K) := fun t z ↦
    WithLp.toLp 2 (γ ^ t • stageGradPhi M P s₀ t (WithLp.ofLp z).1 (WithLp.ofLp z).2,
      γ ^ t • (stageCrossKappa M P s₀ t (WithLp.ofLp z).1 (WithLp.ofLp z).2 +
        stagePWKappa M P s₀ t (WithLp.ofLp z).1 (WithLp.ofLp z).2))
  let f' : ℕ → WithLp 2 (Φ × K) → StrongDual ℝ (WithLp 2 (Φ × K)) := fun t z ↦
    toDual ℝ (WithLp 2 (Φ × K)) (gvec t z)
  have hf_diff : ∀ t z, z ∈ S → HasFDerivAt (f t) (f' t z) z := fun t z hz ↦ by
    have hz' : (WithLp.ofLp z).1 ∈ U_Φ ∧ (WithLp.ofLp z).2 ∈ U_K := by simpa [S, e] using hz
    have hst := hasFDerivAt_stageExpectedCost_eq hReg t hz'.1 hz'.2
    have hsm := hst.const_mul (γ ^ t)
    refine hsm.congr_fderiv ?_
    ext1 w
    simp only [f', gvec, smul_apply, toDual_apply_apply, WithLp.prod_inner_apply,
      inner_add_left, inner_smul_left, smul_eq_mul, starRingEnd_apply, star_trivial]
    ring
  have hf_bd : ∀ t z, z ∈ S → ‖f' t z‖ ≤ u t := fun t z hz ↦ by
    have hz' : (WithLp.ofLp z).1 ∈ U_Φ ∧ (WithLp.ofLp z).2 ∈ U_K := by simpa [S, e] using hz
    obtain ⟨hb1, hb2, hb3⟩ := stageGrad_bounds hReg hz'.1 hz'.2 t
    rw [show f' t z = toDual ℝ (WithLp 2 (Φ × K)) (gvec t z) from rfl,
      (toDual ℝ (WithLp 2 (Φ × K))).norm_map]
    have hlp : ∀ (a : Φ) (b : K), ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := fun a b ↦ by
      rw [← Real.sqrt_sq (add_nonneg (norm_nonneg a) (norm_nonneg b)),
        ← Real.sqrt_sq (norm_nonneg _)]
      refine Real.sqrt_le_sqrt ?_; rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2; nlinarith [norm_nonneg a, norm_nonneg b]
    have hn1 : ‖γ ^ t • stageGradPhi M P s₀ t (WithLp.ofLp z).1 (WithLp.ofLp z).2‖ ≤
        γ ^ t * (((t : ℝ) + 1) * B_c * B_phi) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t)]
      exact mul_le_mul_of_nonneg_left hb1 (pow_nonneg hReg.gamma_nonneg t)
    have hn2 : ‖γ ^ t • (stageCrossKappa M P s₀ t (WithLp.ofLp z).1 (WithLp.ofLp z).2 +
        stagePWKappa M P s₀ t (WithLp.ofLp z).1 (WithLp.ofLp z).2)‖ ≤
        γ ^ t * (((t : ℝ) + 1) * B_c * B_kappa + B_grad_c) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t)]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hb2 hb3))
        (pow_nonneg hReg.gamma_nonneg t)
    have hnn : 0 ≤ γ ^ t * (B_c * (B_phi + B_kappa)) := mul_nonneg
      (pow_nonneg hReg.gamma_nonneg t) (mul_nonneg hReg.hasBoundedCost.nonneg
        (add_nonneg hReg.score_phi_nonneg hReg.score_kappa_nonneg))
    refine (hlp _ _).trans ((add_le_add hn1 hn2).trans ?_)
    dsimp only [u, A, B]; linarith
  have hz₀_mem : z₀ ∈ S := by simp [S, e, z₀, hReg.mem_U_phi, hReg.mem_U_kappa]
  have hf0_sum : Summable (fun t ↦ f t z₀) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hReg.gamma_nonneg
      hReg.gamma_lt_one).mul_right B_c) fun t ↦ by
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t)]
      exact mul_le_mul_of_nonneg_left (abs_stageExpectedCost_le hReg.hasBoundedCost _ _ _ _)
        (pow_nonneg hReg.gamma_nonneg t)
  have htsum := hasFDerivAt_tsum_of_isPreconnected hu hS_open hS_conn hf_diff hf_bd hz₀_mem
    hf0_sum hz₀_mem
  have hobj : (fun z : WithLp 2 (Φ × K) ↦ P.objectiveJ M γ s₀ (WithLp.ofLp z)) =
      fun z ↦ ∑' t, f t z := funext fun z ↦ by
    rw [ParamHybridPolicy.objectiveJ_apply]
    exact valueFn_eq_tsum_stageExpectedCost hReg.hasBoundedCost hReg.gamma_nonneg
      hReg.gamma_lt_one _ _ s₀
  rw [hobj]
  refine htsum.congr_fderiv ?_
  have hs_phi : Summable (fun t : ℕ ↦ γ ^ t • stageGradPhi M P s₀ t φ₀ κ₀) :=
    Summable.of_norm_bounded
      (summable_geom_mul_linear hReg.gamma_nonneg hReg.gamma_lt_one (B_c * B_phi) 0) fun t ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t)]
        exact (mul_le_mul_of_nonneg_left (stageGrad_bounds hReg hReg.mem_U_phi hReg.mem_U_kappa t).1
          (pow_nonneg hReg.gamma_nonneg t)).trans_eq (by ring)
  have hs_kap : Summable (fun t : ℕ ↦
      γ ^ t • (stageCrossKappa M P s₀ t φ₀ κ₀ + stagePWKappa M P s₀ t φ₀ κ₀)) :=
    Summable.of_norm_bounded
      (summable_geom_mul_linear hReg.gamma_nonneg hReg.gamma_lt_one (B_c * B_kappa) B_grad_c)
      fun t ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t)]
        obtain ⟨_, h2, h3⟩ := stageGrad_bounds hReg hReg.mem_U_phi hReg.mem_U_kappa t
        exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h2 h3))
          (pow_nonneg hReg.gamma_nonneg t)).trans_eq (by ring)
  let inlL : Φ →L[ℝ] WithLp 2 (Φ × K) := e.symm.toContinuousLinearMap.comp (.inl ℝ Φ K)
  let inrL : K →L[ℝ] WithLp 2 (Φ × K) := e.symm.toContinuousLinearMap.comp (.inr ℝ Φ K)
  have hdec : (fun t : ℕ ↦ gvec t z₀) = fun t ↦
      inlL (γ ^ t • stageGradPhi M P s₀ t φ₀ κ₀) +
      inrL (γ ^ t • (stageCrossKappa M P s₀ t φ₀ κ₀ + stagePWKappa M P s₀ t φ₀ κ₀)) :=
    funext fun t ↦ WithLp.ofLp_injective (p := 2) (by ext <;> simp [gvec, z₀, inlL, inrL, e])
  have hsum_g : (∑' t : ℕ, gvec t z₀) = WithLp.toLp 2
      (∑' t : ℕ, γ ^ t • stageGradPhi M P s₀ t φ₀ κ₀,
       ∑' t : ℕ, γ ^ t • (stageCrossKappa M P s₀ t φ₀ κ₀ + stagePWKappa M P s₀ t φ₀ κ₀)) := by
    rw [hdec, (inlL.hasSum hs_phi.hasSum).summable.tsum_add (inrL.hasSum hs_kap.hasSum).summable]
    rw [← inlL.map_tsum hs_phi, ← inrL.map_tsum hs_kap]
    exact WithLp.ofLp_injective (p := 2) (by ext <;> simp [inlL, inrL, e])
  have hsum_gvec : Summable (fun t : ℕ ↦ gvec t z₀) := by
    rw [hdec]
    exact (inlL.hasSum hs_phi.hasSum).summable.add (inrL.hasSum hs_kap.hasSum).summable
  change ∑' t : ℕ, D (gvec t z₀) = D _
  rw [← D.map_tsum hsum_gvec, hsum_g]

omit [SeparableSpace K] in
private lemma tsum_stageGradPhi_eq
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c) :
    (∑' t : ℕ, γ ^ t • stageGradPhi M P s₀ t φ₀ κ₀) =
      discretePolicyGrad M P γ s₀ (φ₀, κ₀) := by
  let μ := hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀
  let scPhi (ω : ℕ → X × Ξ) (v : ℕ) : Φ :=
    discLogScorePhi P φ₀ (trajState M (P.cont κ₀) s₀ ω v) (ω v).1
  have hsc_sm : ∀ v : ℕ, AEStronglyMeasurable (fun ω ↦ scPhi ω v) μ := fun v ↦ by
    have hae : AEStronglyMeasurable (fun ω ↦ gradient (fun φ' ↦ Real.log ((P.disc φ').prob
        (trajState M (P.cont κ₀) s₀ ω v) (ω v).1)) φ₀) μ := by
      refine aestronglyMeasurable_gradient_of_ae_diff (μ := μ) (fun φ' ↦ ?_)
        (Eventually.of_forall fun ω ↦ (hReg.differentiableAt_prob_phi φ₀ hReg.mem_U_phi _ _).log
          (hReg.prob_pos φ₀ hReg.mem_U_phi _ _).ne')
      classical
      have hxt : Measurable (fun ω : ℕ → X × Ξ ↦ (ω v).1) :=
        measurable_fst.comp (measurable_pi_apply v)
      have hst : Measurable (fun ω : ℕ → X × Ξ ↦ trajState M (P.cont κ₀) s₀ ω v) :=
        (measurable_trajState M (P.cont κ₀) v).comp
          ((measurable_const (a := s₀)).prodMk measurable_id)
      rw [show (fun ω : ℕ → X × Ξ ↦ Real.log ((P.disc φ').prob (trajState M (P.cont κ₀) s₀ ω v)
            (ω v).1)) = fun ω ↦ ∑ x : X, (if (ω v).1 = x then (1 : ℝ) else 0) *
              Real.log ((P.disc φ').prob (trajState M (P.cont κ₀) s₀ ω v) x) from
        funext fun _ ↦ by simp]
      exact Finset.measurable_sum Finset.univ fun x _ ↦
        (Measurable.ite (hxt (measurableSet_singleton x)) measurable_const measurable_const).mul
          (((P.disc φ').measurable_prob x |>.comp hst).log)
    simpa only [scPhi, discLogScorePhi_apply] using hae
  have hsc_bd : ∀ᵐ ω ∂μ, ∀ v : ℕ, ‖scPhi ω v‖ ≤ B_phi := Eventually.of_forall fun ω v ↦ by
    dsimp only [scPhi]; rw [discLogScorePhi_apply, TauCeti.norm_gradient_eq_norm_fderiv]
    exact hReg.norm_fderiv_log_prob_phi_le φ₀ hReg.mem_U_phi _ _
  have hsc_psi : ∀ v : ℕ, ∃ (ψ : (Fin v → X) → (Fin v → Ξ) → X → Φ),
      (∀ x₀ xLast, StronglyMeasurable (fun ξ₀ : Fin v → Ξ ↦ ψ x₀ ξ₀ xLast)) ∧
      (∀ x₀ ξ₀ xLast, ‖ψ x₀ ξ₀ xLast‖ ≤ B_phi) ∧
      (∀ᵐ ω ∂μ, scPhi ω v = ψ (fun i : Fin v ↦ (ω i.1).1) (fun i : Fin v ↦ (ω i.1).2) (ω v).1) :=
    fun v ↦ ⟨fun x₀ ξ₀ xLast ↦ discLogScorePhi P φ₀ (prefixState M (P.cont κ₀) s₀ x₀ ξ₀ v le_rfl)
      xLast, fun x₀ xLast ↦ by
        have hsm : StronglyMeasurable (fun ξ₀ : Fin v → Ξ ↦ gradient (fun φ' ↦ Real.log
            ((P.disc φ').prob (prefixState M (P.cont κ₀) s₀ x₀ ξ₀ v le_rfl) xLast)) φ₀) :=
          stronglyMeasurable_gradient_of_diff
            (fun φ' ↦ ((P.disc φ').measurable_prob xLast |>.comp
              ((measurable_prefixState M (P.cont κ₀) x₀ v le_rfl).comp
                ((measurable_const (a := s₀)).prodMk measurable_id))).log)
            (fun _ ↦ (hReg.differentiableAt_prob_phi φ₀ hReg.mem_U_phi _ _).log
              (hReg.prob_pos φ₀ hReg.mem_U_phi _ _).ne')
        simpa only [discLogScorePhi_apply] using hsm,
      fun _ _ _ ↦ by
        dsimp only
        rw [discLogScorePhi_apply, TauCeti.norm_gradient_eq_norm_fderiv]
        exact hReg.norm_fderiv_log_prob_phi_le φ₀ hReg.mem_U_phi _ _,
      Eventually.of_forall fun ω ↦ by
        simp only [scPhi, prefixState_eq_trajState M (P.cont κ₀) s₀ ω v le_rfl]⟩
  simpa only [stageGradPhi_def, discretePolicyGrad_def] using
    integral_tsum_tower_eq hReg hReg.score_phi_nonneg hsc_sm hsc_bd hsc_psi

omit [SeparableSpace Φ] in
private lemma tsum_stageCrossKappa_eq
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c) :
    (∑' t : ℕ, γ ^ t • stageCrossKappa M P s₀ t φ₀ κ₀) =
      crossTermContGrad M P γ s₀ (φ₀, κ₀) := by
  let μ := hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀
  let scK (ω : ℕ → X × Ξ) (v : ℕ) : K := trajLogScoreKappa M P φ₀ κ₀ s₀ ω v
  have hsc_sm : ∀ v : ℕ, AEStronglyMeasurable (fun ω ↦ scK ω v) μ := fun v ↦ by
    have hae_diff : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (fun κ' ↦ Real.log ((P.disc φ₀).prob
        (trajState M (P.cont κ') s₀ ω v) (ω v).1)) κ₀ := by
      filter_upwards [ae_prefix_of_ae_noiseLaw M (P.disc φ₀) (P.cont κ₀) s₀ (v + 1)
        (fun x ↦ hReg.ae_regular_kappa v x)] with ω hω
      have hd := ((hω φ₀ hReg.mem_U_phi κ₀ hReg.mem_U_kappa).1 (Fin.last v)).1.comp κ₀
        ((differentiableAt_const φ₀).prodMk differentiableAt_id)
      have hlog := hd.log (hReg.prob_pos φ₀ hReg.mem_U_phi _ _).ne'
      refine hlog.congr_of_eventuallyEq (Eventually.of_forall fun κ' ↦ ?_)
      simp only [Function.comp_apply, Fin.val_last,
        prefixState_eq_trajState M (P.cont κ') s₀ ω v (Nat.le_succ v)]
    have hae : AEStronglyMeasurable (fun ω ↦ gradient (fun κ' ↦ Real.log ((P.disc φ₀).prob
        (trajState M (P.cont κ') s₀ ω v) (ω v).1)) κ₀) μ := by
      refine aestronglyMeasurable_gradient_of_ae_diff (μ := μ) (fun κ' ↦ ?_) hae_diff
      classical
      have hxt : Measurable (fun ω : ℕ → X × Ξ ↦ (ω v).1) :=
        measurable_fst.comp (measurable_pi_apply v)
      have hst : Measurable (fun ω : ℕ → X × Ξ ↦ trajState M (P.cont κ') s₀ ω v) :=
        (measurable_trajState M (P.cont κ') v).comp
          ((measurable_const (a := s₀)).prodMk measurable_id)
      rw [show (fun ω : ℕ → X × Ξ ↦ Real.log ((P.disc φ₀).prob (trajState M (P.cont κ') s₀ ω v)
            (ω v).1)) = fun ω ↦ ∑ x : X, (if (ω v).1 = x then (1 : ℝ) else 0) *
              Real.log ((P.disc φ₀).prob (trajState M (P.cont κ') s₀ ω v) x) from
        funext fun _ ↦ by simp]
      exact Finset.measurable_sum Finset.univ fun x _ ↦
        (Measurable.ite (hxt (measurableSet_singleton x)) measurable_const measurable_const).mul
          (((P.disc φ₀).measurable_prob x |>.comp hst).log)
    simpa only [scK, trajLogScoreKappa_apply] using hae
  have hsc_bd : ∀ᵐ ω ∂μ, ∀ v : ℕ, ‖scK ω v‖ ≤ B_kappa := by
    rw [ae_all_iff]; intro v
    filter_upwards [ae_prefix_of_ae_noiseLaw M (P.disc φ₀) (P.cont κ₀) s₀ (v + 1)
      (fun x ↦ hReg.ae_regular_kappa v x)] with ω hω
    have hb := ((hω φ₀ hReg.mem_U_phi κ₀ hReg.mem_U_kappa).1 (Fin.last v)).2
    have heq : (fun κ' ↦ Real.log ((P.disc φ₀).prob (trajState M (P.cont κ') s₀ ω v) (ω v).1)) =
        fun κ' ↦ Real.log ((P.disc φ₀).prob (prefixState M (P.cont κ') s₀
          (fun k : Fin (v + 1) ↦ (ω k.1).1) (fun k : Fin (v + 1) ↦ (ω k.1).2) v
          (Nat.le_of_lt (Fin.last v).2)) (ω v).1) := funext fun κ' ↦ by
      rw [prefixState_eq_trajState M (P.cont κ') s₀ ω v (Nat.le_of_lt (Fin.last v).2)]
    dsimp only [scK]
    rw [trajLogScoreKappa_apply, TauCeti.norm_gradient_eq_norm_fderiv, heq]
    exact hb
  have hsc_psi : ∀ v : ℕ, ∃ (ψ : (Fin v → X) → (Fin v → Ξ) → X → K),
      (∀ x₀ xLast, StronglyMeasurable (fun ξ₀ : Fin v → Ξ ↦ ψ x₀ ξ₀ xLast)) ∧
      (∀ x₀ ξ₀ xLast, ‖ψ x₀ ξ₀ xLast‖ ≤ B_kappa) ∧
      (∀ᵐ ω ∂μ, scK ω v = ψ (fun i : Fin v ↦ (ω i.1).1) (fun i : Fin v ↦ (ω i.1).2) (ω v).1) := by
    intro v
    let raw (x₀ : Fin v → X) (ξ₀ : Fin v → Ξ) (xLast : X) : K :=
      gradient (fun κ' ↦ Real.log ((P.disc φ₀).prob
        (prefixState M (P.cont κ') s₀ x₀ ξ₀ v le_rfl) xLast)) κ₀
    have hae_sm : ∀ (x₀ : Fin v → X) (xLast : X), AEStronglyMeasurable (fun ξ₀ ↦ raw x₀ ξ₀ xLast)
        (Measure.pi (fun _ : Fin v ↦ M.noiseLaw)) := fun x₀ xLast ↦
      aestronglyMeasurable_gradient_of_ae_diff
        (fun κ' ↦ ((P.disc φ₀).measurable_prob xLast |>.comp
          ((measurable_prefixState M (P.cont κ') x₀ v le_rfl).comp
            ((measurable_const (a := s₀)).prodMk measurable_id))).log)
        ((ae_prefix_prob_diff_kappa hReg v x₀ xLast).mono fun _ h ↦ h.1)
    let ψ (x₀ : Fin v → X) (ξ₀ : Fin v → Ξ) (xLast : X) : K :=
      let g := (hae_sm x₀ xLast).mk (fun ξ₀ ↦ raw x₀ ξ₀ xLast) ξ₀
      if ‖g‖ ≤ B_kappa then g else 0
    refine ⟨ψ, fun x₀ xLast ↦ ?_, fun x₀ ξ₀ xLast ↦ ?_, ?_⟩
    · have hsm := (hae_sm x₀ xLast).stronglyMeasurable_mk
      have hm_set : MeasurableSet {ξ₀ : Fin v → Ξ | ‖(hae_sm x₀ xLast).mk _ ξ₀‖ ≤ B_kappa} :=
        (hsm.norm.measurable measurableSet_Iic)
      exact hsm.ite hm_set stronglyMeasurable_const
    · dsimp only [ψ]; split_ifs with h
      · exact h
      · simpa using hReg.score_kappa_nonneg
    · have hae_x : ∀ x₀ : Fin v → X, ∀ᵐ ξ₀ ∂(Measure.pi (fun _ : Fin v ↦ M.noiseLaw)),
          ∀ xLast : X, raw x₀ ξ₀ xLast = ψ x₀ ξ₀ xLast := fun x₀ ↦ by
        rw [ae_all_iff]; intro xLast
        filter_upwards [(hae_sm x₀ xLast).ae_eq_mk, ae_prefix_prob_diff_kappa hReg v x₀ xLast]
          with ξ₀ hmk hdiff
        have hbd : ‖(hae_sm x₀ xLast).mk (fun ξ₀ ↦ raw x₀ ξ₀ xLast) ξ₀‖ ≤ B_kappa := by
          rw [← hmk]; dsimp only [raw]; rw [TauCeti.norm_gradient_eq_norm_fderiv]; exact hdiff.2
        simp [ψ, hbd, hmk]
      filter_upwards [ae_prefix_of_ae_noiseLaw M (P.disc φ₀) (P.cont κ₀) s₀ v hae_x] with ω hω
      have hω_eq := hω (ω v).1
      simpa only [scK, trajLogScoreKappa_apply, raw,
        prefixState_eq_trajState M (P.cont _) s₀ ω v le_rfl] using hω_eq
  simpa only [stageCrossKappa_def, crossTermContGrad_def] using
    integral_tsum_tower_eq hReg hReg.score_kappa_nonneg hsc_sm hsc_bd hsc_psi

omit [SeparableSpace Φ] in
private lemma tsum_stagePWKappa_eq
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c) :
    (∑' t : ℕ, γ ^ t • stagePWKappa M P s₀ t φ₀ κ₀) =
      pathwiseContGrad M P γ s₀ (φ₀, κ₀) := by
  let μ := hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀
  let F : ℕ → (ℕ → X × Ξ) → K := fun t ω ↦ γ ^ t • trajCostGradKappa M P κ₀ s₀ ω t
  have hF_sm : ∀ t : ℕ, AEStronglyMeasurable (F t) μ := fun t ↦ by
    have hae_diff : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (fun κ' ↦ trajStepCost M (P.cont κ') s₀ ω t)
        κ₀ := by
      filter_upwards [ae_prefix_of_ae_noiseLaw M (P.disc φ₀) (P.cont κ₀) s₀ (t + 1)
        (fun x ↦ hReg.ae_regular_kappa t x)] with ω hω
      have hd := (hω φ₀ hReg.mem_U_phi κ₀ hReg.mem_U_kappa).2.1
      refine hd.congr_of_eventuallyEq (Eventually.of_forall fun κ' ↦ ?_)
      simp [trajStepCost_apply, prefixState_eq_trajState M (P.cont κ') s₀ ω t (Nat.le_succ t)]
    have hae : AEStronglyMeasurable (fun ω ↦ trajCostGradKappa M P κ₀ s₀ ω t) μ := by
      have hg := aestronglyMeasurable_gradient_of_ae_diff (μ := μ)
        (g := fun ω κ' ↦ trajStepCost M (P.cont κ') s₀ ω t)
        (fun κ' ↦ (measurable_trajStepCost M (P.cont κ') t).comp
          ((measurable_const (a := s₀)).prodMk measurable_id)) hae_diff
      simpa only [trajCostGradKappa_apply] using hg
    exact hae.const_smul (γ ^ t)
  have hF_bd : ∀ t : ℕ, ∀ᵐ ω ∂μ, ‖F t ω‖ ≤ γ ^ t * B_grad_c := fun t ↦ by
    filter_upwards [ae_prefix_of_ae_noiseLaw M (P.disc φ₀) (P.cont κ₀) s₀ (t + 1)
      (fun x ↦ hReg.ae_regular_kappa t x)] with ω hω
    have hb := (hω φ₀ hReg.mem_U_phi κ₀ hReg.mem_U_kappa).2.2
    have heq : (fun κ' ↦ trajStepCost M (P.cont κ') s₀ ω t) = fun κ' ↦ M.cost
        (prefixState M (P.cont κ') s₀ (fun k : Fin (t + 1) ↦ (ω k.1).1)
          (fun k : Fin (t + 1) ↦ (ω k.1).2) t (Nat.le_succ t))
        ((ω t).1, (P.cont κ').act (prefixState M (P.cont κ') s₀ (fun k : Fin (t + 1) ↦ (ω k.1).1)
          (fun k : Fin (t + 1) ↦ (ω k.1).2) t (Nat.le_succ t)) (ω t).1) (ω t).2 :=
      funext fun κ' ↦ by
        simp [trajStepCost_apply, prefixState_eq_trajState M (P.cont κ') s₀ ω t (Nat.le_succ t)]
    dsimp only [F]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t),
      trajCostGradKappa_apply, TauCeti.norm_gradient_eq_norm_fderiv, heq]
    exact mul_le_mul_of_nonneg_left hb (pow_nonneg hReg.gamma_nonneg t)
  have hF_int : ∀ t : ℕ, Integrable (F t) μ := fun t ↦
    Integrable.of_bound (hF_sm t) (γ ^ t * B_grad_c) (hF_bd t)
  have hF_sum : Summable (fun t : ℕ ↦ ∫ ω, ‖F t ω‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun t ↦ (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const (γ ^ t * B_grad_c)) (hF_bd t)).trans (by simp [probReal_univ]))
      ((summable_geometric_of_lt_one hReg.gamma_nonneg hReg.gamma_lt_one).mul_right B_grad_c)
  simp_rw [stagePWKappa_def, ← integral_smul]
  rw [show (∑' t : ℕ, ∫ ω, F t ω ∂μ) = ∫ ω, ∑' t : ℕ, F t ω ∂μ from
    MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum, pathwiseContGrad_def]

/-- Joint Fréchet differentiability of $J(\theta)$ under `HasMixedGradientRegularity`
(`\label{thm:mixed-gradient}`). -/
theorem hasFDerivAt_objectiveJ
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c) :
    HasFDerivAt (fun z : WithLp 2 (Φ × K) ↦ P.objectiveJ M γ s₀ (WithLp.ofLp z))
      (toDual ℝ (WithLp 2 (Φ × K)) (WithLp.toLp 2
        (discretePolicyGrad M P γ s₀ (φ₀, κ₀),
         crossTermContGrad M P γ s₀ (φ₀, κ₀) + pathwiseContGrad M P γ s₀ (φ₀, κ₀))))
      (WithLp.toLp 2 (φ₀, κ₀)) := by
  have h := joint_tsum_fderiv hReg
  have hadd : (∑' t : ℕ, γ ^ t • (stageCrossKappa M P s₀ t φ₀ κ₀ + stagePWKappa M P s₀ t φ₀ κ₀)) =
      (∑' t : ℕ, γ ^ t • stageCrossKappa M P s₀ t φ₀ κ₀) +
      ∑' t : ℕ, γ ^ t • stagePWKappa M P s₀ t φ₀ κ₀ := by
    simp_rw [smul_add]
    exact Summable.tsum_add
      (Summable.of_norm_bounded
        (summable_geom_mul_linear hReg.gamma_nonneg hReg.gamma_lt_one (B_c * B_kappa) 0)
        fun t ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t)]
          exact (mul_le_mul_of_nonneg_left
            (stageGrad_bounds hReg hReg.mem_U_phi hReg.mem_U_kappa t).2.1
            (pow_nonneg hReg.gamma_nonneg t)).trans_eq (by ring))
      (Summable.of_norm_bounded
        ((summable_geometric_of_lt_one hReg.gamma_nonneg hReg.gamma_lt_one).mul_right B_grad_c)
        fun t ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t)]
          exact mul_le_mul_of_nonneg_left
            (stageGrad_bounds hReg hReg.mem_U_phi hReg.mem_U_kappa t).2.2
            (pow_nonneg hReg.gamma_nonneg t))
  rw [tsum_stageGradPhi_eq hReg, hadd, tsum_stageCrossKappa_eq hReg,
    tsum_stagePWKappa_eq hReg] at h
  exact h

/-- Joint gradient theorem for $J(\theta)$ (`\label{thm:mixed-gradient}`, lines 387--410):
$\nabla_\theta J(\theta_0) = (\nabla_\phi J(\theta_0), \nabla_\kappa^{\mathrm{cross}} J(\theta_0)
+ \nabla_\kappa^{\mathrm{PW}} J(\theta_0))$. -/
theorem hasGradientAt_objectiveJ
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c) :
    HasGradientAt (fun z : WithLp 2 (Φ × K) ↦ P.objectiveJ M γ s₀ (WithLp.ofLp z))
      (WithLp.toLp 2 (discretePolicyGrad M P γ s₀ (φ₀, κ₀),
        crossTermContGrad M P γ s₀ (φ₀, κ₀) + pathwiseContGrad M P γ s₀ (φ₀, κ₀)))
      (WithLp.toLp 2 (φ₀, κ₀)) :=
  hasFDerivAt_objectiveJ hReg

/-- Theorem 1 discrete-parameter gradient (`\label{eq:grad-phi}`, lines 392--398). -/
theorem hasGradientAt_objectiveJ_phi
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c) :
    HasGradientAt (fun φ' ↦ P.objectiveJ M γ s₀ (φ', κ₀))
      (discretePolicyGrad M P γ s₀ (φ₀, κ₀)) φ₀ := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ Φ K
  let inlL : Φ →L[ℝ] WithLp 2 (Φ × K) := e.symm.toContinuousLinearMap.comp (.inl ℝ Φ K)
  have hφ : HasFDerivAt (fun φ' ↦ WithLp.toLp 2 (φ', κ₀)) inlL φ₀ := by
    rw [show (fun φ' ↦ WithLp.toLp 2 (φ', κ₀)) = fun φ' ↦ WithLp.toLp 2 (0, κ₀) + inlL φ' from
      funext fun _ ↦ WithLp.ofLp_injective (p := 2) (by ext <;> simp [inlL, e])]
    exact inlL.hasFDerivAt.const_add _
  have hcomp := (hasFDerivAt_objectiveJ hReg).comp φ₀ hφ
  refine hcomp.congr_fderiv ?_
  ext1 w
  simp only [ContinuousLinearMap.comp_apply, toDual_apply_apply]
  have hw : inlL w = WithLp.toLp 2 (w, (0 : K)) :=
    WithLp.ofLp_injective (p := 2) (by ext <;> simp [inlL, e])
  rw [hw, WithLp.prod_inner_apply]
  exact (congrArg (⟪discretePolicyGrad M P γ s₀ (φ₀, κ₀), w⟫_ℝ + ·)
    (inner_zero_right _)).trans (add_zero _)

/-- Theorem 1 continuous-parameter gradient (`\label{eq:grad-kappa}`, lines 400--409). -/
theorem hasGradientAt_objectiveJ_kappa
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c) :
    HasGradientAt (fun κ' ↦ P.objectiveJ M γ s₀ (φ₀, κ'))
      (pathwiseContGrad M P γ s₀ (φ₀, κ₀) + crossTermContGrad M P γ s₀ (φ₀, κ₀)) κ₀ := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ Φ K
  let inrL : K →L[ℝ] WithLp 2 (Φ × K) := e.symm.toContinuousLinearMap.comp (.inr ℝ Φ K)
  have hκ : HasFDerivAt (fun κ' ↦ WithLp.toLp 2 (φ₀, κ')) inrL κ₀ := by
    rw [show (fun κ' ↦ WithLp.toLp 2 (φ₀, κ')) = fun κ' ↦ WithLp.toLp 2 (φ₀, 0) + inrL κ' from
      funext fun _ ↦ WithLp.ofLp_injective (p := 2) (by ext <;> simp [inrL, e])]
    exact inrL.hasFDerivAt.const_add _
  have hcomp := (hasFDerivAt_objectiveJ hReg).comp κ₀ hκ
  refine hcomp.congr_fderiv ?_
  ext1 w
  simp only [ContinuousLinearMap.comp_apply, toDual_apply_apply]
  have hw : inrL w = WithLp.toLp 2 ((0 : Φ), w) :=
    WithLp.ofLp_injective (p := 2) (by ext <;> simp [inrL, e])
  rw [hw, WithLp.prod_inner_apply]
  exact (congrArg (· + ⟪crossTermContGrad M P γ s₀ (φ₀, κ₀) +
      pathwiseContGrad M P γ s₀ (φ₀, κ₀), w⟫_ℝ) (inner_zero_right _)).trans
    ((zero_add _).trans (by rw [add_comm]))

end Theorem1

/-! ### 2. Baseline Subtraction (Q - V) Corollaries -/

section Corollaries
variable {Φ K : Type*} [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
  [SeparableSpace Φ] [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [SeparableSpace K] {dS p : ℕ} {X Ξ : Type*} [Fintype X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
  {M : HybridMDP dS p X Ξ} {P : ParamHybridPolicy Φ K dS p X} {γ : ℝ}
  {s₀ : EuclideanSpace ℝ (Fin dS)} {U_Φ : Set Φ} {U_K : Set K} {φ₀ : Φ} {κ₀ : K}
  {B_c B_phi B_kappa B_grad_c : ℝ}

omit [SeparableSpace Φ] [SeparableSpace K] [MeasurableSpace X] [DiscreteMeasurableSpace X] in
private lemma sum_prob_smul_discLogScorePhi_eq_zero
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c)
    (s : EuclideanSpace ℝ (Fin dS)) :
    ∑ x : X, (P.disc φ₀).prob s x • discLogScorePhi P φ₀ s x = 0 := by
  have hg : ∀ x : X, HasGradientAt (fun φ' ↦ (P.disc φ').prob s x)
      ((P.disc φ₀).prob s x • discLogScorePhi P φ₀ s x) φ₀ := fun x ↦ by
    have hp := (hReg.differentiableAt_prob_phi φ₀ hReg.mem_U_phi s x).hasFDerivAt
    have hlog := hp.log (hReg.prob_pos φ₀ hReg.mem_U_phi s x).ne'
    have hg_log := hlog.hasGradientAt
    have hsc : discLogScorePhi P φ₀ s x =
        ((P.disc φ₀).prob s x)⁻¹ • gradient (fun φ' ↦ (P.disc φ').prob s x) φ₀ := by
      rw [discLogScorePhi_apply, hg_log.gradient]
      apply (toDual ℝ Φ).injective
      rw [LinearIsometryEquiv.apply_symm_apply, map_smul, toDual_gradient]
    have hsm : (P.disc φ₀).prob s x • discLogScorePhi P φ₀ s x =
        gradient (fun φ' ↦ (P.disc φ').prob s x) φ₀ := by
      rw [hsc, smul_smul, mul_inv_cancel₀ (hReg.prob_pos φ₀ hReg.mem_U_phi s x).ne', one_smul]
    rw [hsm]
    exact hp.hasGradientAt
  have hsum : HasGradientAt (fun φ' ↦ ∑ x : X, (P.disc φ').prob s x)
      (∑ x : X, (P.disc φ₀).prob s x • discLogScorePhi P φ₀ s x) φ₀ := by
    change HasFDerivAt _ (toDual ℝ Φ (∑ x : X, (P.disc φ₀).prob s x • discLogScorePhi P φ₀ s x)) φ₀
    rw [map_sum]
    exact HasFDerivAt.fun_sum fun x _ ↦ (hg x).hasFDerivAt
  have hconst : (fun φ' ↦ ∑ x : X, (P.disc φ').prob s x) = fun _ ↦ (1 : ℝ) :=
    funext fun φ' ↦ (P.disc φ').prob_sum_one s
  rw [hconst] at hsum
  exact ((hasGradientAt_const φ₀ (1 : ℝ)).unique hsum).symm

omit [SeparableSpace K] in
/-- State-dependent baseline subtraction for `discretePolicyGrad` (`eq:grad-phi`). -/
theorem discretePolicyGrad_eq_sub_baseline
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c)
    (b : EuclideanSpace ℝ (Fin dS) → ℝ) {B_b : ℝ} (hb_m : Measurable b)
    (hb_bd : ∀ s, |b s| ≤ B_b) :
    discretePolicyGrad M P γ s₀ (φ₀, κ₀) =
      ∫ ω, (∑' t : ℕ, (γ ^ t * (actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
        (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t) -
        b (trajState M (P.cont κ₀) s₀ ω t))) •
        discLogScorePhi P φ₀ (trajState M (P.cont κ₀) s₀ ω t) (ω t).1)
        ∂(hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀) := by
  let μ := hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀
  let B_b' := max B_b 0
  have hB_b' : 0 ≤ B_b' := le_max_right _ _
  have hb_bd' : ∀ s, |b s| ≤ B_b' := fun s ↦ (hb_bd s).trans (le_max_left _ _)
  let fQ : ℕ → (ℕ → X × Ξ) → Φ := fun t ω ↦ (γ ^ t * actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
    (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) •
    discLogScorePhi P φ₀ (trajState M (P.cont κ₀) s₀ ω t) (ω t).1
  let fb : ℕ → (ℕ → X × Ξ) → Φ := fun t ω ↦ (γ ^ t * b (trajState M (P.cont κ₀) s₀ ω t)) •
    discLogScorePhi P φ₀ (trajState M (P.cont κ₀) s₀ ω t) (ω t).1
  have hsc_sm : ∀ t : ℕ, AEStronglyMeasurable (fun ω ↦
      discLogScorePhi P φ₀ (trajState M (P.cont κ₀) s₀ ω t) (ω t).1) μ := fun t ↦ by
    have hae := aestronglyMeasurable_gradient_of_ae_diff (μ := μ) (fun φ' ↦ by
      classical
      have hxt : Measurable (fun ω : ℕ → X × Ξ ↦ (ω t).1) :=
        measurable_fst.comp (measurable_pi_apply t)
      have hst : Measurable (fun ω : ℕ → X × Ξ ↦ trajState M (P.cont κ₀) s₀ ω t) :=
        (measurable_trajState M (P.cont κ₀) t).comp
          ((measurable_const (a := s₀)).prodMk measurable_id)
      rw [show (fun ω : ℕ → X × Ξ ↦ Real.log ((P.disc φ').prob (trajState M (P.cont κ₀) s₀ ω t)
            (ω t).1)) = fun ω ↦ ∑ x : X, (if (ω t).1 = x then (1 : ℝ) else 0) *
              Real.log ((P.disc φ').prob (trajState M (P.cont κ₀) s₀ ω t) x) from
        funext fun _ ↦ by simp]
      exact Finset.measurable_sum Finset.univ fun x _ ↦
        (Measurable.ite (hxt (measurableSet_singleton x)) measurable_const measurable_const).mul
          (((P.disc φ').measurable_prob x |>.comp hst).log))
      (Eventually.of_forall fun ω ↦ (hReg.differentiableAt_prob_phi φ₀ hReg.mem_U_phi _ _).log
        (hReg.prob_pos φ₀ hReg.mem_U_phi _ _).ne')
    simpa only [discLogScorePhi_apply] using hae
  have hfQ_bd : ∀ t : ℕ, ∀ᵐ ω ∂μ, ‖fQ t ω‖ ≤ γ ^ t * (B_c / (1 - γ) * B_phi) := fun t ↦
    Eventually.of_forall fun ω ↦ by
      dsimp only [fQ]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t),
        discLogScorePhi_apply, TauCeti.norm_gradient_eq_norm_fderiv]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_actionValueFn_le hReg.hasBoundedCost
          hReg.gamma_nonneg hReg.gamma_lt_one _ _ _ _) (pow_nonneg hReg.gamma_nonneg t))
        (hReg.norm_fderiv_log_prob_phi_le φ₀ hReg.mem_U_phi _ _) (norm_nonneg _)
        (mul_nonneg (pow_nonneg hReg.gamma_nonneg t)
          (div_nonneg hReg.hasBoundedCost.nonneg (sub_nonneg.2 hReg.gamma_lt_one.le)))).trans_eq
        (by ring)
  have hfb_bd : ∀ t : ℕ, ∀ᵐ ω ∂μ, ‖fb t ω‖ ≤ γ ^ t * (B_b' * B_phi) := fun t ↦
    Eventually.of_forall fun ω ↦ by
      dsimp only [fb]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t),
        discLogScorePhi_apply, TauCeti.norm_gradient_eq_norm_fderiv]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hb_bd' _) (pow_nonneg hReg.gamma_nonneg t))
        (hReg.norm_fderiv_log_prob_phi_le φ₀ hReg.mem_U_phi _ _) (norm_nonneg _)
        (mul_nonneg (pow_nonneg hReg.gamma_nonneg t) hB_b')).trans_eq (by ring)
  have hfQ_sm : ∀ t : ℕ, AEStronglyMeasurable (fQ t) μ := fun t ↦
    ((measurable_const.mul (measurable_traj_actionValueFn hReg t)).aestronglyMeasurable).smul
      (hsc_sm t)
  have hfb_sm : ∀ t : ℕ, AEStronglyMeasurable (fb t) μ := fun t ↦
    ((measurable_const.mul (hb_m.comp ((measurable_trajState M (P.cont κ₀) t).comp
      ((measurable_const (a := s₀)).prodMk measurable_id)))).aestronglyMeasurable).smul (hsc_sm t)
  have hfQ_int : ∀ t : ℕ, Integrable (fQ t) μ := fun t ↦
    Integrable.of_bound (hfQ_sm t) (γ ^ t * (B_c / (1 - γ) * B_phi)) (hfQ_bd t)
  have hfb_int : ∀ t : ℕ, Integrable (fb t) μ := fun t ↦
    Integrable.of_bound (hfb_sm t) (γ ^ t * (B_b' * B_phi)) (hfb_bd t)
  have hfb_sum : Summable (fun t ↦ ∫ ω, ‖fb t ω‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun t ↦ (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const (γ ^ t * (B_b' * B_phi))) (hfb_bd t)).trans (by simp [probReal_univ]))
      ((summable_geometric_of_lt_one hReg.gamma_nonneg hReg.gamma_lt_one).mul_right (B_b' * B_phi))
  have hfb_zero : (∫ ω, ∑' t : ℕ, fb t ω ∂μ) = 0 := by
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hfb_int hfb_sum]
    have hz : ∀ t : ℕ, ∫ ω, fb t ω ∂μ = 0 := fun t ↦
      integral_zero_of_sum_prob_smul_eq_zero M (P.disc φ₀) (P.cont κ₀) s₀ t
        (Φ := fun s x ↦ (γ ^ t * b s) • discLogScorePhi P φ₀ s x) (B := γ ^ t * (B_b' * B_phi))
        (fun x ↦ by
          have hg := stronglyMeasurable_gradient_of_diff
            (fun φ' ↦ ((P.disc φ').measurable_prob x).log)
            (fun _ ↦ (hReg.differentiableAt_prob_phi φ₀ hReg.mem_U_phi _ _).log
              (hReg.prob_pos φ₀ hReg.mem_U_phi _ _).ne')
          have hb_sm : StronglyMeasurable (fun s ↦ γ ^ t * b s) :=
            (measurable_const.mul hb_m).stronglyMeasurable
          simp_rw [discLogScorePhi_apply]
          exact hb_sm.smul hg)
        (fun s x ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t),
            discLogScorePhi_apply, TauCeti.norm_gradient_eq_norm_fderiv]
          exact (mul_le_mul (mul_le_mul_of_nonneg_left (hb_bd' _) (pow_nonneg hReg.gamma_nonneg t))
            (hReg.norm_fderiv_log_prob_phi_le φ₀ hReg.mem_U_phi _ _) (norm_nonneg _)
            (mul_nonneg (pow_nonneg hReg.gamma_nonneg t) hB_b')).trans_eq (by ring))
        (fun s ↦ by
          simp_rw [smul_comm ((P.disc φ₀).prob s _), ← Finset.smul_sum,
            sum_prob_smul_discLogScorePhi_eq_zero hReg s, smul_zero])
    simp only [hz, tsum_zero]
  have hsub_ae : ∀ᵐ ω ∂μ, (∑' t : ℕ, (fQ t ω - fb t ω)) = (∑' t : ℕ, fQ t ω) - ∑' t : ℕ, fb t ω :=
    Eventually.of_forall fun ω ↦ by
      have h1 : Summable (fun t ↦ fQ t ω) := Summable.of_norm_bounded
        ((summable_geometric_of_lt_one hReg.gamma_nonneg hReg.gamma_lt_one).mul_right
          (B_c / (1 - γ) * B_phi)) fun t ↦ by
        dsimp only [fQ]
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t),
          discLogScorePhi_apply, TauCeti.norm_gradient_eq_norm_fderiv]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_actionValueFn_le hReg.hasBoundedCost
            hReg.gamma_nonneg hReg.gamma_lt_one _ _ _ _) (pow_nonneg hReg.gamma_nonneg t))
          (hReg.norm_fderiv_log_prob_phi_le φ₀ hReg.mem_U_phi _ _) (norm_nonneg _)
          (mul_nonneg (pow_nonneg hReg.gamma_nonneg t)
            (div_nonneg hReg.hasBoundedCost.nonneg (sub_nonneg.2 hReg.gamma_lt_one.le)))).trans_eq
          (by ring)
      have h2 : Summable (fun t ↦ fb t ω) := Summable.of_norm_bounded
        ((summable_geometric_of_lt_one hReg.gamma_nonneg hReg.gamma_lt_one).mul_right
          (B_b' * B_phi)) fun t ↦ by
          dsimp only [fb]
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t),
            discLogScorePhi_apply, TauCeti.norm_gradient_eq_norm_fderiv]
          exact (mul_le_mul (mul_le_mul_of_nonneg_left (hb_bd' _) (pow_nonneg hReg.gamma_nonneg t))
            (hReg.norm_fderiv_log_prob_phi_le φ₀ hReg.mem_U_phi _ _) (norm_nonneg _)
            (mul_nonneg (pow_nonneg hReg.gamma_nonneg t) hB_b')).trans_eq (by ring)
      exact h1.tsum_sub h2
  have hQ_int := integrable_tsum_geom_bound hReg.gamma_nonneg hReg.gamma_lt_one
    (B_c / (1 - γ) * B_phi) hfQ_sm hfQ_bd
  have hb_int := integrable_tsum_geom_bound hReg.gamma_nonneg hReg.gamma_lt_one
    (B_b' * B_phi) hfb_sm hfb_bd
  rw [discretePolicyGrad_def]
  change (∫ ω, ∑' t : ℕ, fQ t ω ∂μ) = _
  rw [← sub_zero (∫ ω, ∑' t : ℕ, fQ t ω ∂μ), ← hfb_zero, ← integral_sub hQ_int hb_int]
  refine integral_congr_ae (hsub_ae.mono fun ω hω ↦ ?_)
  change (∑' t : ℕ, fQ t ω) - ∑' t : ℕ, fb t ω = _
  rw [← hω]
  refine tsum_congr fun t ↦ ?_
  dsimp only [fQ, fb]
  rw [← sub_smul, mul_sub]

omit [SeparableSpace K] in
/-- Advantage form (`Q - V`) of `discretePolicyGrad` (`eq:grad-phi`, Appendix D.3 line 1749). -/
theorem discretePolicyGrad_eq_sub_valueFn
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c) :
    discretePolicyGrad M P γ s₀ (φ₀, κ₀) =
      ∫ ω, (∑' t : ℕ, (γ ^ t * (actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
        (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t) -
        valueFn M γ (P.disc φ₀) (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω t))) •
        discLogScorePhi P φ₀ (trajState M (P.cont κ₀) s₀ ω t) (ω t).1)
        ∂(hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀) :=
  discretePolicyGrad_eq_sub_baseline hReg (valueFn M γ (P.disc φ₀) (P.cont κ₀))
    (measurable_valueFn hReg.hasBoundedCost hReg.gamma_nonneg hReg.gamma_lt_one _ _)
    (abs_valueFn_le hReg.hasBoundedCost hReg.gamma_nonneg hReg.gamma_lt_one _ _)

omit [SeparableSpace Φ] in
/-- State-dependent baseline subtraction for `crossTermContGrad` (`eq:grad-kappa`, `Q - V` form).
At each epoch $v$, $\sum_{x_v} \pi^{\mathcal{X}}_{\phi_0}(x_v \mid s_v(\kappa_0)) \nabla_\kappa
\log \pi^{\mathcal{X}}_{\phi_0}(x_v \mid s_v(\kappa_0)) = 0$ even though $s_v(\kappa)$ depends on
$\kappa$, because $s_v(\kappa)$ does not depend on $x_v$. -/
theorem crossTermContGrad_eq_sub_baseline
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c)
    (b : EuclideanSpace ℝ (Fin dS) → ℝ) {B_b : ℝ} (hb_m : Measurable b)
    (hb_bd : ∀ s, |b s| ≤ B_b) :
    crossTermContGrad M P γ s₀ (φ₀, κ₀) =
      ∫ ω, (∑' t : ℕ, (γ ^ t * (actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
        (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t) -
        b (trajState M (P.cont κ₀) s₀ ω t))) •
        trajLogScoreKappa M P φ₀ κ₀ s₀ ω t)
        ∂(hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀) := by
  let μ := hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀
  let B_b' := max B_b 0
  have hB_b' : 0 ≤ B_b' := le_max_right _ _
  have hb_bd' : ∀ s, |b s| ≤ B_b' := fun s ↦ (hb_bd s).trans (le_max_left _ _)
  let scK (ω : ℕ → X × Ξ) (t : ℕ) : K := trajLogScoreKappa M P φ₀ κ₀ s₀ ω t
  let fQ : ℕ → (ℕ → X × Ξ) → K := fun t ω ↦ (γ ^ t * actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
    (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) • scK ω t
  let fb : ℕ → (ℕ → X × Ξ) → K := fun t ω ↦ (γ ^ t * b (trajState M (P.cont κ₀) s₀ ω t)) • scK ω t
  have hsc_sm : ∀ t : ℕ, AEStronglyMeasurable (fun ω ↦ scK ω t) μ := fun t ↦ by
    have hae_diff : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (fun κ' ↦ Real.log ((P.disc φ₀).prob
        (trajState M (P.cont κ') s₀ ω t) (ω t).1)) κ₀ := by
      filter_upwards [ae_prefix_of_ae_noiseLaw M (P.disc φ₀) (P.cont κ₀) s₀ (t + 1)
        (fun x ↦ hReg.ae_regular_kappa t x)] with ω hω
      have hd := ((hω φ₀ hReg.mem_U_phi κ₀ hReg.mem_U_kappa).1 (Fin.last t)).1.comp κ₀
        ((differentiableAt_const φ₀).prodMk differentiableAt_id)
      have hlog := hd.log (hReg.prob_pos φ₀ hReg.mem_U_phi _ _).ne'
      refine hlog.congr_of_eventuallyEq (Eventually.of_forall fun κ' ↦ ?_)
      simp only [Function.comp_apply, Fin.val_last,
        prefixState_eq_trajState M (P.cont κ') s₀ ω t (Nat.le_succ t)]
    have hae : AEStronglyMeasurable (fun ω ↦ gradient (fun κ' ↦ Real.log ((P.disc φ₀).prob
        (trajState M (P.cont κ') s₀ ω t) (ω t).1)) κ₀) μ := by
      refine aestronglyMeasurable_gradient_of_ae_diff (μ := μ) (fun κ' ↦ ?_) hae_diff
      classical
      have hxt : Measurable (fun ω : ℕ → X × Ξ ↦ (ω t).1) :=
        measurable_fst.comp (measurable_pi_apply t)
      have hst : Measurable (fun ω : ℕ → X × Ξ ↦ trajState M (P.cont κ') s₀ ω t) :=
        (measurable_trajState M (P.cont κ') t).comp
          ((measurable_const (a := s₀)).prodMk measurable_id)
      rw [show (fun ω : ℕ → X × Ξ ↦ Real.log ((P.disc φ₀).prob (trajState M (P.cont κ') s₀ ω t)
            (ω t).1)) = fun ω ↦ ∑ x : X, (if (ω t).1 = x then (1 : ℝ) else 0) *
              Real.log ((P.disc φ₀).prob (trajState M (P.cont κ') s₀ ω t) x) from
        funext fun _ ↦ by simp]
      exact Finset.measurable_sum Finset.univ fun x _ ↦
        (Measurable.ite (hxt (measurableSet_singleton x)) measurable_const measurable_const).mul
          (((P.disc φ₀).measurable_prob x |>.comp hst).log)
    simpa only [scK, trajLogScoreKappa_apply] using hae
  have hsc_bd : ∀ t : ℕ, ∀ᵐ ω ∂μ, ‖scK ω t‖ ≤ B_kappa := fun t ↦ by
    filter_upwards [ae_prefix_of_ae_noiseLaw M (P.disc φ₀) (P.cont κ₀) s₀ (t + 1)
      (fun x ↦ hReg.ae_regular_kappa t x)] with ω hω
    have hb := ((hω φ₀ hReg.mem_U_phi κ₀ hReg.mem_U_kappa).1 (Fin.last t)).2
    have heq : (fun κ' ↦ Real.log ((P.disc φ₀).prob (trajState M (P.cont κ') s₀ ω t) (ω t).1)) =
        fun κ' ↦ Real.log ((P.disc φ₀).prob (prefixState M (P.cont κ') s₀
          (fun k : Fin (t + 1) ↦ (ω k.1).1) (fun k : Fin (t + 1) ↦ (ω k.1).2) t
          (Nat.le_of_lt (Fin.last t).2)) (ω t).1) := funext fun κ' ↦ by
      rw [prefixState_eq_trajState M (P.cont κ') s₀ ω t (Nat.le_of_lt (Fin.last t).2)]
    dsimp only [scK]
    rw [trajLogScoreKappa_apply, TauCeti.norm_gradient_eq_norm_fderiv, heq]
    exact hb
  have hfQ_bd : ∀ t : ℕ, ∀ᵐ ω ∂μ, ‖fQ t ω‖ ≤ γ ^ t * (B_c / (1 - γ) * B_kappa) := fun t ↦
    (hsc_bd t).mono fun ω hω ↦ by
      dsimp only [fQ]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_actionValueFn_le hReg.hasBoundedCost
          hReg.gamma_nonneg hReg.gamma_lt_one _ _ _ _) (pow_nonneg hReg.gamma_nonneg t))
        hω (norm_nonneg _) (mul_nonneg (pow_nonneg hReg.gamma_nonneg t)
          (div_nonneg hReg.hasBoundedCost.nonneg (sub_nonneg.2 hReg.gamma_lt_one.le)))).trans_eq
        (by ring)
  have hfb_bd : ∀ t : ℕ, ∀ᵐ ω ∂μ, ‖fb t ω‖ ≤ γ ^ t * (B_b' * B_kappa) := fun t ↦
    (hsc_bd t).mono fun ω hω ↦ by
      dsimp only [fb]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hb_bd' _) (pow_nonneg hReg.gamma_nonneg t))
        hω (norm_nonneg _) (mul_nonneg (pow_nonneg hReg.gamma_nonneg t) hB_b')).trans_eq (by ring)
  have hfQ_sm : ∀ t : ℕ, AEStronglyMeasurable (fQ t) μ := fun t ↦
    ((measurable_const.mul (measurable_traj_actionValueFn hReg t)).aestronglyMeasurable).smul
      (hsc_sm t)
  have hfb_sm : ∀ t : ℕ, AEStronglyMeasurable (fb t) μ := fun t ↦
    ((measurable_const.mul (hb_m.comp ((measurable_trajState M (P.cont κ₀) t).comp
      ((measurable_const (a := s₀)).prodMk measurable_id)))).aestronglyMeasurable).smul (hsc_sm t)
  have hfb_int : ∀ t : ℕ, Integrable (fb t) μ := fun t ↦
    Integrable.of_bound (hfb_sm t) (γ ^ t * (B_b' * B_kappa)) (hfb_bd t)
  have hfb_sum : Summable (fun t ↦ ∫ ω, ‖fb t ω‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun t ↦ (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const (γ ^ t * (B_b' * B_kappa))) (hfb_bd t)).trans (by simp [probReal_univ]))
      ((summable_geometric_of_lt_one hReg.gamma_nonneg hReg.gamma_lt_one).mul_right
        (B_b' * B_kappa))
  have hfb_zero : (∫ ω, ∑' t : ℕ, fb t ω ∂μ) = 0 := by
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hfb_int hfb_sum]
    have hz : ∀ t : ℕ, ∫ ω, fb t ω ∂μ = 0 := fun t ↦ by
      let raw (x₀ : Fin t → X) (ξ₀ : Fin t → Ξ) (xLast : X) : K :=
        gradient (fun κ' ↦ Real.log ((P.disc φ₀).prob
          (prefixState M (P.cont κ') s₀ x₀ ξ₀ t le_rfl) xLast)) κ₀
      have hae_sm : ∀ (x₀ : Fin t → X) (xLast : X), AEStronglyMeasurable (fun ξ₀ ↦ raw x₀ ξ₀ xLast)
          (Measure.pi (fun _ : Fin t ↦ M.noiseLaw)) := fun x₀ xLast ↦
        aestronglyMeasurable_gradient_of_ae_diff
          (fun κ' ↦ ((P.disc φ₀).measurable_prob xLast |>.comp
            ((measurable_prefixState M (P.cont κ') x₀ t le_rfl).comp
              ((measurable_const (a := s₀)).prodMk measurable_id))).log)
          ((ae_prefix_prob_diff_kappa hReg t x₀ xLast).mono fun _ h ↦ h.1)
      let Ψ (x₀ : Fin t → X) (ξ₀ : Fin t → Ξ) (xLast : X) : K :=
        let g := (hae_sm x₀ xLast).mk (fun ξ₀ ↦ raw x₀ ξ₀ xLast) ξ₀
        (γ ^ t * b (prefixState M (P.cont κ₀) s₀ x₀ ξ₀ t le_rfl)) •
          (if ‖g‖ ≤ B_kappa then g else 0)
      have hΨ_sm : ∀ x₀ xLast, StronglyMeasurable (fun ξ₀ : Fin t → Ξ ↦ Ψ x₀ ξ₀ xLast) :=
        fun x₀ xLast ↦ by
          have hb_s : StronglyMeasurable
              (fun ξ₀ : Fin t → Ξ ↦ γ ^ t * b (prefixState M (P.cont κ₀) s₀ x₀ ξ₀ t le_rfl)) :=
            (measurable_const.mul (hb_m.comp
              ((measurable_prefixState M (P.cont κ₀) x₀ t le_rfl).comp
                ((measurable_const (a := s₀)).prodMk measurable_id)))).stronglyMeasurable
          have hsm := (hae_sm x₀ xLast).stronglyMeasurable_mk
          have hm_set : MeasurableSet {ξ₀ : Fin t → Ξ | ‖(hae_sm x₀ xLast).mk _ ξ₀‖ ≤ B_kappa} :=
            hsm.norm.measurable measurableSet_Iic
          exact hb_s.smul (hsm.ite hm_set stronglyMeasurable_const)
      have hΨ_bd : ∀ x₀ ξ₀ xLast, ‖Ψ x₀ ξ₀ xLast‖ ≤ γ ^ t * (B_b' * B_kappa) :=
        fun x₀ ξ₀ xLast ↦ by
          dsimp only [Ψ]
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t)]
          have hif : ‖if ‖(hae_sm x₀ xLast).mk (fun ξ₀ ↦ raw x₀ ξ₀ xLast) ξ₀‖ ≤ B_kappa then
              (hae_sm x₀ xLast).mk (fun ξ₀ ↦ raw x₀ ξ₀ xLast) ξ₀ else 0‖ ≤ B_kappa := by
            split_ifs with h
            · exact h
            · simpa using hReg.score_kappa_nonneg
          exact (mul_le_mul (mul_le_mul_of_nonneg_left (hb_bd' _) (pow_nonneg hReg.gamma_nonneg t))
            hif (norm_nonneg _) (mul_nonneg (pow_nonneg hReg.gamma_nonneg t) hB_b')).trans_eq
            (by ring)
      have hae_x : ∀ x₀ : Fin t → X, ∀ᵐ ξ₀ ∂(Measure.pi (fun _ : Fin t ↦ M.noiseLaw)),
          ∀ xLast : X,
            (γ ^ t * b (prefixState M (P.cont κ₀) s₀ x₀ ξ₀ t le_rfl)) • raw x₀ ξ₀ xLast =
              Ψ x₀ ξ₀ xLast ∧
            DifferentiableAt ℝ (fun κ' ↦ (P.disc φ₀).prob
              (prefixState M (P.cont κ') s₀ x₀ ξ₀ t le_rfl) xLast) κ₀ := fun x₀ ↦ by
        rw [ae_all_iff]; intro xLast
        filter_upwards [(hae_sm x₀ xLast).ae_eq_mk, ae_prefix_prob_diff_kappa hReg t x₀ xLast]
          with ξ₀ hmk hdiff
        have hbd : ‖(hae_sm x₀ xLast).mk (fun ξ₀ ↦ raw x₀ ξ₀ xLast) ξ₀‖ ≤ B_kappa := by
          rw [← hmk]; dsimp only [raw]; rw [TauCeti.norm_gradient_eq_norm_fderiv]; exact hdiff.2
        have hd_p : DifferentiableAt ℝ (fun κ' ↦ (P.disc φ₀).prob
            (prefixState M (P.cont κ') s₀ x₀ ξ₀ t le_rfl) xLast) κ₀ := by
          have hexp := hdiff.1.exp
          refine hexp.congr_of_eventuallyEq (Eventually.of_forall fun κ' ↦ ?_)
          exact (Real.exp_log (hReg.prob_pos φ₀ hReg.mem_U_phi _ _)).symm
        refine ⟨?_, hd_p⟩
        simp [Ψ, hbd, hmk]
      have hae_eq : ∀ᵐ ω ∂μ, fb t ω =
          Ψ (fun i : Fin t ↦ (ω i.1).1) (fun i : Fin t ↦ (ω i.1).2) (ω t).1 := by
        filter_upwards [ae_prefix_of_ae_noiseLaw M (P.disc φ₀) (P.cont κ₀) s₀ t hae_x] with ω hω
        have hω_eq := (hω (ω t).1).1
        simpa only [fb, scK, trajLogScoreKappa_apply, raw,
          prefixState_eq_trajState M (P.cont _) s₀ ω t le_rfl] using hω_eq
      rw [integral_congr_ae hae_eq, integral_hybridTrajMeasure_cond_lastAction M (P.disc φ₀)
        (P.cont κ₀) s₀ t hΨ_sm hΨ_bd]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_prefix_of_ae_noiseLaw M (P.disc φ₀) (P.cont κ₀) s₀ t hae_x] with ω hω
      let x₀ : Fin t → X := fun i ↦ (ω i.1).1
      let ξ₀ : Fin t → Ξ := fun i ↦ (ω i.1).2
      have hsum_0 : ∑ xLast : X, (P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) xLast •
          raw x₀ ξ₀ xLast = 0 := by
        have hg : ∀ xLast : X, HasGradientAt (fun κ' ↦ (P.disc φ₀).prob
              (prefixState M (P.cont κ') s₀ x₀ ξ₀ t le_rfl) xLast)
            ((P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) xLast • raw x₀ ξ₀ xLast) κ₀ :=
          fun xLast ↦ by
            have hd := (hω xLast).2
            have hp := hd.hasFDerivAt
            have hlog := hp.log (hReg.prob_pos φ₀ hReg.mem_U_phi _ _).ne'
            have hg_log := hlog.hasGradientAt
            have hsc : raw x₀ ξ₀ xLast = ((P.disc φ₀).prob
                (trajState M (P.cont κ₀) s₀ ω t) xLast)⁻¹ • gradient (fun κ' ↦ (P.disc φ₀).prob
                  (prefixState M (P.cont κ') s₀ x₀ ξ₀ t le_rfl) xLast) κ₀ := by
              dsimp only [raw]
              rw [hg_log.gradient]
              apply (toDual ℝ K).injective
              rw [LinearIsometryEquiv.apply_symm_apply, map_smul, toDual_gradient,
                prefixState_eq_trajState M (P.cont κ₀) s₀ ω t le_rfl]
            have hsm : (P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) xLast • raw x₀ ξ₀ xLast =
                gradient (fun κ' ↦ (P.disc φ₀).prob
                  (prefixState M (P.cont κ') s₀ x₀ ξ₀ t le_rfl) xLast) κ₀ := by
              rw [hsc, smul_smul, mul_inv_cancel₀ (hReg.prob_pos φ₀ hReg.mem_U_phi _ _).ne',
                one_smul]
            rw [hsm]
            exact hp.hasGradientAt
        have hsum : HasGradientAt (fun κ' ↦ ∑ xLast : X, (P.disc φ₀).prob
              (prefixState M (P.cont κ') s₀ x₀ ξ₀ t le_rfl) xLast)
            (∑ xLast : X, (P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) xLast •
              raw x₀ ξ₀ xLast) κ₀ := by
          change HasFDerivAt _ (toDual ℝ K (∑ xLast : X,
            (P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) xLast • raw x₀ ξ₀ xLast)) κ₀
          rw [map_sum]
          exact HasFDerivAt.fun_sum fun xLast _ ↦ (hg xLast).hasFDerivAt
        have hconst : (fun κ' ↦ ∑ xLast : X, (P.disc φ₀).prob
            (prefixState M (P.cont κ') s₀ x₀ ξ₀ t le_rfl) xLast) = fun _ ↦ (1 : ℝ) :=
          funext fun κ' ↦ (P.disc φ₀).prob_sum_one _
        rw [hconst] at hsum
        exact ((hasGradientAt_const κ₀ (1 : ℝ)).unique hsum).symm
      have hterm_eq : ∀ xLast : X, (P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) xLast •
            Ψ x₀ ξ₀ xLast =
          (γ ^ t * b (trajState M (P.cont κ₀) s₀ ω t)) •
            ((P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) xLast • raw x₀ ξ₀ xLast) :=
        fun xLast ↦ by
          rw [← (hω xLast).1, prefixState_eq_trajState M (P.cont κ₀) s₀ ω t le_rfl, smul_comm]
      change ∑ xLast : X, (P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) xLast •
          Ψ x₀ ξ₀ xLast = 0
      simp_rw [hterm_eq, ← Finset.smul_sum, hsum_0, smul_zero]
    simp only [hz, tsum_zero]
  have hsub_ae : ∀ᵐ ω ∂μ, (∑' t : ℕ, (fQ t ω - fb t ω)) = (∑' t : ℕ, fQ t ω) - ∑' t : ℕ, fb t ω :=
    by
    rw [← ae_all_iff] at hsc_bd
    filter_upwards [hsc_bd] with ω hω
    have h1 : Summable (fun t ↦ fQ t ω) := Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hReg.gamma_nonneg hReg.gamma_lt_one).mul_right
        (B_c / (1 - γ) * B_kappa)) fun t ↦ by
      dsimp only [fQ]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_actionValueFn_le hReg.hasBoundedCost
          hReg.gamma_nonneg hReg.gamma_lt_one _ _ _ _) (pow_nonneg hReg.gamma_nonneg t))
        (hω t) (norm_nonneg _) (mul_nonneg (pow_nonneg hReg.gamma_nonneg t)
          (div_nonneg hReg.hasBoundedCost.nonneg (sub_nonneg.2 hReg.gamma_lt_one.le)))).trans_eq
        (by ring)
    have h2 : Summable (fun t ↦ fb t ω) := Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hReg.gamma_nonneg hReg.gamma_lt_one).mul_right
        (B_b' * B_kappa)) fun t ↦ by
        dsimp only [fb]
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t)]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (hb_bd' _) (pow_nonneg hReg.gamma_nonneg t))
          (hω t) (norm_nonneg _) (mul_nonneg (pow_nonneg hReg.gamma_nonneg t) hB_b')).trans_eq
          (by ring)
    exact h1.tsum_sub h2
  have hQ_int := integrable_tsum_geom_bound hReg.gamma_nonneg hReg.gamma_lt_one
    (B_c / (1 - γ) * B_kappa) hfQ_sm hfQ_bd
  have hb_int := integrable_tsum_geom_bound hReg.gamma_nonneg hReg.gamma_lt_one
    (B_b' * B_kappa) hfb_sm hfb_bd
  rw [crossTermContGrad_def]
  change (∫ ω, ∑' t : ℕ, fQ t ω ∂μ) = _
  rw [← sub_zero (∫ ω, ∑' t : ℕ, fQ t ω ∂μ), ← hfb_zero, ← integral_sub hQ_int hb_int]
  refine integral_congr_ae (hsub_ae.mono fun ω hω ↦ ?_)
  change (∑' t : ℕ, fQ t ω) - ∑' t : ℕ, fb t ω = _
  rw [← hω]
  refine tsum_congr fun t ↦ ?_
  dsimp only [fQ, fb, scK]
  rw [← sub_smul, mul_sub]

omit [SeparableSpace Φ] in
/-- Advantage form (`Q - V`) of `crossTermContGrad`. -/
theorem crossTermContGrad_eq_sub_valueFn
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c) :
    crossTermContGrad M P γ s₀ (φ₀, κ₀) =
      ∫ ω, (∑' t : ℕ, (γ ^ t * (actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
        (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t) -
        valueFn M γ (P.disc φ₀) (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω t))) •
        trajLogScoreKappa M P φ₀ κ₀ s₀ ω t)
        ∂(hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀) :=
  crossTermContGrad_eq_sub_baseline hReg (valueFn M γ (P.disc φ₀) (P.cont κ₀))
    (measurable_valueFn hReg.hasBoundedCost hReg.gamma_nonneg hReg.gamma_lt_one _ _)
    (abs_valueFn_le hReg.hasBoundedCost hReg.gamma_nonneg hReg.gamma_lt_one _ _)

end Corollaries

/-! ### 3. Joint Non-Vacuity Instantiation -/

/-- Concrete non-degenerate instantiation of Theorem 1 (`hasGradientAt_objectiveJ`) on
`mgWitnessMDP` and `mgWitnessPolicy`. -/
theorem hasGradientAt_objectiveJ_witness (s₀ : EuclideanSpace ℝ (Fin 1)) (φ₀ κ₀ : ℝ) :
    HasGradientAt
      (fun z : WithLp 2 (ℝ × ℝ) ↦ mgWitnessPolicy.objectiveJ mgWitnessMDP (1 / 2) s₀
        (WithLp.ofLp z))
      (WithLp.toLp 2
        (discretePolicyGrad mgWitnessMDP mgWitnessPolicy (1 / 2) s₀ (φ₀, κ₀),
         crossTermContGrad mgWitnessMDP mgWitnessPolicy (1 / 2) s₀ (φ₀, κ₀) +
           pathwiseContGrad mgWitnessMDP mgWitnessPolicy (1 / 2) s₀ (φ₀, κ₀)))
      (WithLp.toLp 2 (φ₀, κ₀)) :=
  hasGradientAt_objectiveJ (hasMixedGradientRegularity_witness s₀ φ₀ κ₀)

end Papers.arxiv_2605_14297
