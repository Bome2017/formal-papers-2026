/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Mohamad Fakhouri, "RanSOM:
   Second-Order Momentum with Randomized Scaling for Constrained and Unconstrained
   Optimization", arXiv:2602.06824 (v3), https://arxiv.org/abs/2602.06824v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06824.Smoothness
public import Papers.arxiv_2602_06824.SteinIdentities
public import Papers.arxiv_2602_06824.ErrorRecursion
public import Papers.arxiv_2602_06824.TrajectoryConvergence
public import Papers.arxiv_2602_06824.ConstrainedTrajectory
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Independence.InfinitePi

/-!
# Real-Trajectory Non-Vacuity Witnesses

Constructs explicit stochastic trajectories on infinite product probability spaces
(`Measure.infinitePi`) witnessing joint satisfiability of all standing assumptions and
integrability hypotheses for **RanSOM-E** (`ransomeWitnessTraj`, `ransome_nonvacuous_quadratic`,
`ransome_witness_integrable`) and **RanSOM-B** (`ransombWitnessTraj`, `ransomb_nonvacuous_ball`,
`ransomb_witness_integrable`), together with shared filtration and quadratic objective helpers
also used by `Papers.arxiv_2602_06824.Counterexamples` and
`Papers.arxiv_2602_06824.PointwiseWitnesses`.

## Main declarations

- **Filtration & helpers**: `coordFiltration`, `coordFiltration_measurable_eval`,
  `coordFiltration_indep_eval`, `measurable_l2BallLmo`, `gradient_half_norm_sq`,
  `fderiv_gradient_half_norm_sq`, `hasGlobalHessianBound_half_norm_sq`,
  `zero_residual_affine_noise`.
- **Trajectory witnesses & integrability**: `ransomeWitnessTraj`, `ransombWitnessTraj`,
  `ransome_nonvacuous_quadratic`, `ransomb_nonvacuous_ball`,
  `ransome_witness_integrable`, `ransomb_witness_integrable`,
  `ransome_end_to_end_nonvacuous`, `ransome_general_end_to_end_nonvacuous`,
  `ransomb_end_to_end_nonvacuous`.

## Source correspondence

Formalizes intended-domain non-vacuity for Section 4 and Appendix C of
`preprint.tex` and `appendix_body.tex` (`arXiv:2602.06824v3`).
Additional witnesses for pointwise `(L_0, L_1)` (`L_1 > 0`), oracle complexity, and unknown-horizon
restarts live in `PointwiseWitnesses.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_06824

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal RealInnerProductSpace Topology

/-! ### Coordinate filtration & shared quadratic objective helpers -/

section Helpers

/-- Canonical coordinate filtration `ℱ_t = σ(ω_0, …, ω_{t-1})` on `ℕ → ℝ`. -/
@[expose]
def coordFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) where
  seq t := ⨆ i < t, MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω i) inferInstance
  mono' _ _ hij := iSup₂_mono' fun k hk ↦ ⟨k, Nat.lt_of_lt_of_le hk hij, le_rfl⟩
  le' _ := iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le

/-- Coordinate evaluation `ω ↦ ω k` is measurable with respect to `coordFiltration t`
whenever `k < t`. -/
lemma coordFiltration_measurable_eval {t k : ℕ} (hk : k < t) :
    Measurable[coordFiltration t] (fun ω : ℕ → ℝ ↦ ω k) :=
  Measurable.of_comap_le (le_iSup_of_le k (le_iSup_of_le hk le_rfl))

/-- Coordinate `ω ↦ ω t` is independent of `coordFiltration t` under `Measure.infinitePi`. -/
lemma coordFiltration_indep_eval {μ : Measure ℝ} [IsProbabilityMeasure μ] (t : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω t) inferInstance)
      (coordFiltration t) (Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
  have hindep : iIndep (fun i : ℕ ↦ MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω i) inferInstance)
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) :=
    iIndepFun_infinitePi (fun _ : ℕ ↦ measurable_id)
  have hdisj : Disjoint ({t} : Set ℕ) {i : ℕ | i < t} := by
    rw [Set.disjoint_singleton_left]
    simp
  have hbi := ProbabilityTheory.indep_iSup_of_disjoint
    (fun i ↦ (measurable_pi_apply i).comap_le) hindep hdisj
  have hleft : (⨆ i ∈ ({t} : Set ℕ),
      MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω i) inferInstance) =
      MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω t) inferInstance := by
    simp
  have hright : (⨆ i ∈ ({i : ℕ | i < t} : Set ℕ),
      MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω i) inferInstance) = coordFiltration t := rfl
  rwa [hleft, hright] at hbi

/-- The Euclidean-ball LMO map `l2BallLmo ρ` is Borel measurable. -/
lemma measurable_l2BallLmo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : ℝ) :
    Measurable (l2BallLmo ρ : E → E) := by
  classical
  have hfun : (l2BallLmo ρ : E → E) = fun m ↦ if m = 0 then 0 else -(ρ / ‖m‖) • m := by
    ext m; rfl
  rw [hfun]
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  have hscalar : Measurable (fun m : E ↦ -(ρ / ‖m‖)) :=
    (measurable_const.div continuous_norm.measurable).neg
  exact hscalar.smul measurable_id

private lemma isSetLmo_closedBall_l2BallLmo {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m : E) :
    IsSetLmo (Metric.closedBall (0 : E) 1) m (l2BallLmo 1 m) := by
  have hlmo := isBallLmo_l2BallLmo zero_le_one m
  have hiff := (isBallLmo_iff_argmin (fun x hx ↦ norm_eq_zero.mp hx) zero_le_one
    ((hasNormCompatibility_normSeminorm (E := E)).bddAbove m)).mp hlmo
  refine ⟨?_, fun z hz ↦ hiff.2 z ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact hlmo.1
  · rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact hz

/-- Gradient of `z ↦ (1 / 2) * ‖z‖^2` on a real Hilbert space is `x`. -/
lemma gradient_half_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E) :
    gradient (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x = x := by
  have hd : HasGradientAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
    rw [hasGradientAt_iff_isLittleO]
    have hrem : (fun z : E ↦
        (1 / 2 : ℝ) * ‖z‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 - inner ℝ x (z - x)) =
        fun z ↦ (1 / 2 : ℝ) * ‖z - x‖ ^ 2 := by
      ext z
      have h1 : ‖z‖ ^ 2 = ‖x + (z - x)‖ ^ 2 := by rw [add_sub_cancel]
      rw [h1, norm_add_sq_real]
      ring
    rw [hrem, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds x (mul_pos zero_lt_two hc)] with z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg (z - x)]
  exact hd.gradient

/-- Fréchet derivative of the gradient of `z ↦ (1 / 2) * ‖z‖^2` is the identity map. -/
lemma fderiv_gradient_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x : E) :
    fderiv ℝ (gradient (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)) x =
      ContinuousLinearMap.id ℝ E := by
  have hgrad : gradient (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) = fun z ↦ z := by
    ext z; exact gradient_half_norm_sq z
  rw [hgrad, fderiv_fun_id]

/-- `z ↦ (1 / 2) * ‖z‖^2` satisfies `HasGlobalHessianBound` with constant `1`. -/
lemma hasGlobalHessianBound_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    HasGlobalHessianBound (normSeminorm ℝ E) 1 (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
  refine ⟨zero_le_one, ?_, fun x ↦ ?_⟩
  · have hnormsq : ContDiff ℝ 2 (fun z : E ↦ ‖z‖ ^ 2) := contDiff_norm_sq ℝ
    exact contDiff_const.mul hnormsq
  · rw [fderiv_gradient_half_norm_sq]
    refine csSup_le ⟨0, ⟨0, 0, by simp, by simp, by simp⟩⟩ ?_
    rintro r ⟨u, v, hu, hv, rfl⟩
    have hu' : ‖u‖ ≤ 1 := hu
    have hv' : ‖v‖ ≤ 1 := hv
    calc
      inner ℝ (ContinuousLinearMap.id ℝ E u) v = inner ℝ u v := rfl
      _ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
      _ ≤ 1 * 1 := mul_le_mul hu' hv' (norm_nonneg v) zero_le_one
      _ = 1 := one_mul 1

/-- Any noiseless trajectory with zero gradient and HVP residuals satisfies
`HasAffineHeavyTailedNoise` with zero noise parameters. -/
lemma zero_residual_affine_noise {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : Seminorm ℝ E} {f : E → ℝ} {p q : ℝ} {B : ℕ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq1 : 1 < q) (hq2 : q ≤ 2) (hB : 1 ≤ B)
    {s : ℕ → Ω → ℝ} {x d gBar hBar : ℕ → Ω → E}
    (hg_zero : ∀ t ω, gBar (t + 1) ω - gradient f (x (t + 1) ω) = 0)
    (hh_zero : ∀ t ω, hBar (t + 1) ω - fderiv ℝ (gradient f) (x (t + 1) ω) (d t ω) = 0) :
    HasAffineHeavyTailedNoise P ℱ N f p q 0 0 0 0 B s x d gBar hBar where
  batch_pos := hB
  p_gt_one := hp1
  p_le_two := hp2
  q_gt_one := hq1
  q_le_two := hq2
  σg_nonneg := le_rfl
  αg_nonneg := le_rfl
  σh_nonneg := le_rfl
  αh_nonneg := le_rfl
  grad_unbiased t := by
    have hfun : (fun ω ↦ gBar (t + 1) ω - gradient f (x (t + 1) ω)) = 0 := by
      ext ω; exact hg_zero t ω
    rw [hfun, condExp_zero]
  hess_unbiased t := by
    have hfun :
        (fun ω ↦ hBar (t + 1) ω - fderiv ℝ (gradient f) (x (t + 1) ω) (d t ω)) = 0 := by
      ext ω; exact hh_zero t ω
    rw [hfun, condExp_zero]
  grad_moment t := by
    have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
    have hfun : (fun ω ↦ ‖gBar (t + 1) ω - gradient f (x (t + 1) ω)‖ ^ p) = 0 := by
      ext ω; simp [hg_zero t ω, Real.zero_rpow hp0.ne']
    rw [hfun, condExp_zero]
    refine ae_of_all _ fun ω ↦ ?_
    simp [Real.zero_rpow hp0.ne']
  hess_moment t := by
    have hq0 : (0 : ℝ) < q := zero_lt_one.trans hq1
    have hfun :
        (fun ω ↦ ‖hBar (t + 1) ω - fderiv ℝ (gradient f) (x (t + 1) ω) (d t ω)‖ ^ q) = 0 := by
      ext ω; simp [hh_zero t ω, Real.zero_rpow hq0.ne']
    rw [hfun, condExp_zero]
    refine ae_of_all _ fun ω ↦ ?_
    simp [Real.zero_rpow hq0.ne']

private lemma integrable_rpow_of_memLp_two {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E]
    {g : Ω → E} (hg : MemLp g 2 P) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    Integrable (fun ω ↦ ‖g ω‖ ^ r) P := by
  have hsq : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  refine ((integrable_const (1 : ℝ)).add hsq).mono'
    ((Real.continuous_rpow_const hr0).comp_aestronglyMeasurable hg.norm.aestronglyMeasurable) ?_
  refine ae_of_all _ fun ω ↦ ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r)]
  rcases le_total ‖g ω‖ 1 with hu1 | hu1
  · exact (Real.rpow_le_one (norm_nonneg _) hu1 hr0).trans
      (le_add_of_nonneg_right (sq_nonneg ‖g ω‖))
  · calc
      ‖g ω‖ ^ r ≤ ‖g ω‖ ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 hr2
      _ = ‖g ω‖ ^ 2 := Real.rpow_two _
      _ ≤ 1 + ‖g ω‖ ^ 2 := by linarith

private lemma half_sq_witness_integrable_suite {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hq1 : 1 < q) (hq2 : q ≤ 2)
    {tx tm td tgBar thBar : ℕ → Ω → E}
    (hx_mem : ∀ t : ℕ, MemLp (tx t) 2 P)
    (hm_mem : ∀ t : ℕ, MemLp (tm t) 2 P)
    (hinner_int : ∀ t : ℕ, Integrable (fun ω ↦ inner ℝ (tx t ω) (td t ω)) P)
    (hhBar_int : ∀ t : ℕ, Integrable (thBar (t + 1)) P)
    (hg_eq : ∀ t ω, tgBar (t + 1) ω = tx (t + 1) ω)
    (hh_eq : ∀ t ω, thBar (t + 1) ω = td t ω) :
    let f : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let N := normSeminorm ℝ E
    (∀ t : ℕ, Integrable (fun ω ↦ f (tx t ω)) P) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ ‖tm t ω‖) P) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ dualNorm N (gradient f (tx t ω))) P) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ dualNorm N (gradient f (tx t ω)) ^ p) P) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ dualNorm N (gradient f (tx t ω)) ^ q) P) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ ‖tm t ω - gradient f (tx t ω)‖) P) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ inner ℝ (gradient f (tx t ω)) (td t ω)) P) ∧
    (∀ t : ℕ, Integrable (thBar (t + 1)) P) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ tgBar (t + 1) ω - gradient f (tx (t + 1) ω)) P) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ ‖tgBar (t + 1) ω - gradient f (tx (t + 1) ω)‖ ^ p) P) ∧
    (∀ t : ℕ, Integrable (fun ω ↦
      thBar (t + 1) ω - fderiv ℝ (gradient f) (tx (t + 1) ω) (td t ω)) P) ∧
    (∀ t : ℕ, Integrable (fun ω ↦
      ‖thBar (t + 1) ω - fderiv ℝ (gradient f) (tx (t + 1) ω) (td t ω)‖ ^ q) P) := by
  intro f N
  refine ⟨fun t ↦ ((memLp_two_iff_integrable_sq_norm (hx_mem t).aestronglyMeasurable).1
      (hx_mem t)).const_mul (1 / 2 : ℝ),
    fun t ↦ (hm_mem t).norm.integrable one_le_two,
    fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, hhBar_int,
    fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [show (fun ω ↦ dualNorm N (gradient f (tx t ω))) = fun ω ↦ ‖tx t ω‖ from
      funext fun ω ↦ by rw [gradient_half_norm_sq, dualNorm_normSeminorm]]
    exact (hx_mem t).norm.integrable one_le_two
  · rw [show (fun ω ↦ dualNorm N (gradient f (tx t ω)) ^ p) = fun ω ↦ ‖tx t ω‖ ^ p from
      funext fun ω ↦ by rw [gradient_half_norm_sq, dualNorm_normSeminorm]]
    exact integrable_rpow_of_memLp_two (hx_mem t) (zero_lt_one.trans hp1).le hp2
  · rw [show (fun ω ↦ dualNorm N (gradient f (tx t ω)) ^ q) = fun ω ↦ ‖tx t ω‖ ^ q from
      funext fun ω ↦ by rw [gradient_half_norm_sq, dualNorm_normSeminorm]]
    exact integrable_rpow_of_memLp_two (hx_mem t) (zero_lt_one.trans hq1).le hq2
  · rw [show (fun ω ↦ ‖tm t ω - gradient f (tx t ω)‖) = fun ω ↦ ‖tm t ω - tx t ω‖ from
      funext fun ω ↦ by rw [gradient_half_norm_sq]]
    exact ((hm_mem t).sub (hx_mem t)).norm.integrable one_le_two
  · rw [show (fun ω ↦ inner ℝ (gradient f (tx t ω)) (td t ω)) =
        fun ω ↦ inner ℝ (tx t ω) (td t ω) from
      funext fun ω ↦ by rw [gradient_half_norm_sq]]
    exact hinner_int t
  · rw [show (fun ω ↦ tgBar (t + 1) ω - gradient f (tx (t + 1) ω)) = fun _ ↦ 0 from
      funext fun ω ↦ by rw [hg_eq, gradient_half_norm_sq, sub_self]]
    exact integrable_zero _ _ P
  · have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
    rw [show (fun ω ↦ ‖tgBar (t + 1) ω - gradient f (tx (t + 1) ω)‖ ^ p) = fun _ ↦ 0 from
      funext fun ω ↦ by rw [hg_eq, gradient_half_norm_sq, sub_self, norm_zero,
        Real.zero_rpow hp0.ne']]
    exact integrable_zero _ _ P
  · rw [show (fun ω ↦ thBar (t + 1) ω - fderiv ℝ (gradient f) (tx (t + 1) ω) (td t ω)) =
        fun _ ↦ 0 from
      funext fun ω ↦ by rw [hh_eq, fderiv_gradient_half_norm_sq, ContinuousLinearMap.id_apply,
        sub_self]]
    exact integrable_zero _ _ P
  · have hq0 : (0 : ℝ) < q := zero_lt_one.trans hq1
    rw [show (fun ω ↦ ‖thBar (t + 1) ω - fderiv ℝ (gradient f) (tx (t + 1) ω) (td t ω)‖ ^ q) =
        fun _ ↦ 0 from
      funext fun ω ↦ by
        rw [hh_eq, fderiv_gradient_half_norm_sq, ContinuousLinearMap.id_apply, sub_self, norm_zero,
          Real.zero_rpow hq0.ne']]
    exact integrable_zero _ _ P

end Helpers

/-! ### 1. Real `Measure.infinitePi` RanSOM-E trajectory witness -/

section RansomeWitness

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def ransomeState (η β : ℝ) : ℕ → (ℕ → ℝ) → E2 × E2
  | 0, _ => (WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 0])
  | t + 1, ω =>
    let prev := ransomeState η β t ω
    let dt := l2BallLmo 1 prev.2
    let xNext := prev.1 + ω t • dt
    let mNext := (1 - β) • (prev.2 + η • dt) + β • xNext
    (xNext, mNext)

private lemma measurable_ransomeState (η β : ℝ) (t : ℕ) :
    Measurable[coordFiltration t] (ransomeState η β t) := by
  induction t with
  | zero =>
    change Measurable[coordFiltration 0] (fun _ ↦ _)
    exact measurable_const
  | succ k ih =>
    have ih' : Measurable[coordFiltration (k + 1)] (ransomeState η β k) :=
      ih.mono (coordFiltration.mono (Nat.le_succ k)) le_rfl
    have hxt : Measurable[coordFiltration (k + 1)] (fun ω ↦ (ransomeState η β k ω).1) :=
      measurable_fst.comp ih'
    have hmt : Measurable[coordFiltration (k + 1)] (fun ω ↦ (ransomeState η β k ω).2) :=
      measurable_snd.comp ih'
    have hdt : Measurable[coordFiltration (k + 1)]
        (fun ω ↦ l2BallLmo 1 (ransomeState η β k ω).2) :=
      (measurable_l2BallLmo (E := E2) 1).comp hmt
    have hst : Measurable[coordFiltration (k + 1)] (fun ω : ℕ → ℝ ↦ ω k) :=
      coordFiltration_measurable_eval (Nat.lt_succ_self k)
    have hxNext : Measurable[coordFiltration (k + 1)]
        (fun ω ↦ (ransomeState η β k ω).1 + ω k • l2BallLmo 1 (ransomeState η β k ω).2) :=
      hxt.add (hst.smul hdt)
    have hmNext : Measurable[coordFiltration (k + 1)]
        (fun ω ↦ (1 - β) • ((ransomeState η β k ω).2 + η • l2BallLmo 1 (ransomeState η β k ω).2) +
          β • ((ransomeState η β k ω).1 + ω k • l2BallLmo 1 (ransomeState η β k ω).2)) :=
      ((hmt.add (hdt.const_smul η)).const_smul (1 - β)).add (hxNext.const_smul β)
    exact hxNext.prodMk hmNext

/-- Explicit `Measure.infinitePi` trajectory witnessing unconstrained **RanSOM-E**
(Algorithm 1) with `s_t ~ Exp(1 / η)` and `L₂`-ball LMO of radius `1` on
`EuclideanSpace ℝ (Fin 2)`. -/
def ransomeWitnessTraj {η β : ℝ} (hη : 0 < η) :
    RanSomeTrajectory (Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.expMeasure (1 / η)))
      coordFiltration (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) 1 (fun _ ↦ η) β where
  x t ω := (ransomeState η β t ω).1
  m t ω := (ransomeState η β t ω).2
  d t ω := l2BallLmo 1 (ransomeState η β t ω).2
  s t ω := ω t
  gBar t ω := (ransomeState η β t ω).1
  hBar t ω := l2BallLmo 1 (ransomeState η β (t - 1) ω).2
  x_adapted t := (measurable_fst.comp (measurable_ransomeState η β t)).stronglyMeasurable
  m_adapted t := (measurable_snd.comp (measurable_ransomeState η β t)).stronglyMeasurable
  d_adapted t :=
    ((measurable_l2BallLmo (E := E2) 1).comp
      (measurable_snd.comp (measurable_ransomeState η β t))).stronglyMeasurable
  s_adapted t := coordFiltration_measurable_eval (Nat.lt_succ_self t)
  gBar_adapted t :=
    (measurable_fst.comp (measurable_ransomeState η β (t + 1))).stronglyMeasurable
  hBar_adapted t := by
    have hm := (measurable_l2BallLmo (E := E2) 1).comp
      (measurable_snd.comp (measurable_ransomeState η β t))
    exact (hm.mono (coordFiltration.mono (Nat.le_succ t)) le_rfl).stronglyMeasurable
  lmo_spec t ω := isBallLmo_l2BallLmo zero_le_one (ransomeState η β t ω).2
  step_law t := by
    have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 / η)) :=
      ProbabilityTheory.isProbabilityMeasure_expMeasure (one_div_pos.2 hη)
    exact (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ ProbabilityTheory.expMeasure (1 / η)) t).hasLaw
  step_indep t := by
    have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 / η)) :=
      ProbabilityTheory.isProbabilityMeasure_expMeasure (one_div_pos.2 hη)
    exact coordFiltration_indep_eval t
  x_step _ _ := rfl
  m_step _ _ := rfl

/-- Initial iterate of `ransomeWitnessTraj` is `(1, 0)`. -/
@[simp]
theorem ransomeWitnessTraj_x_zero {η β : ℝ} (hη : 0 < η) (ω : ℕ → ℝ) :
    (ransomeWitnessTraj (β := β) hη).x 0 ω = WithLp.toLp 2 ![1, 0] := by
  unfold ransomeWitnessTraj ransomeState; rfl

/-- Initial momentum state of `ransomeWitnessTraj` is `(1, 0)`. -/
@[simp]
theorem ransomeWitnessTraj_m_zero {η β : ℝ} (hη : 0 < η) (ω : ℕ → ℝ) :
    (ransomeWitnessTraj (β := β) hη).m 0 ω = WithLp.toLp 2 ![1, 0] := by
  unfold ransomeWitnessTraj ransomeState; rfl

private lemma memLp_ransomeState {η β : ℝ} (hη : 0 < η) (t : ℕ) :
    MemLp (fun ω ↦ (ransomeState η β t ω).1) 2
      (Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.expMeasure (1 / η))) ∧
    MemLp (fun ω ↦ (ransomeState η β t ω).2) 2
      (Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.expMeasure (1 / η))) := by
  have hr : 0 < 1 / η := one_div_pos.2 hη
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 / η)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  let P := Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.expMeasure (1 / η))
  have hω_mem : ∀ k : ℕ, MemLp (fun ω : ℕ → ℝ ↦ ω k) 2 P := fun k ↦
    (memLp_two_iff_integrable_sq (measurable_pi_apply k).aestronglyMeasurable).2
      ((measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ ProbabilityTheory.expMeasure (1 / η)) k).hasLaw.integrable_comp
          (TauCeti.Probability.integrable_pow_expMeasure hr 2))
  induction t with
  | zero => exact ⟨memLp_const _, memLp_const _⟩
  | succ k ih =>
    have hm_meas : Measurable (fun ω ↦ (ransomeState η β k ω).2) :=
      (measurable_snd.comp (measurable_ransomeState η β k)).mono (coordFiltration.le k) le_rfl
    have hd_meas : Measurable (fun ω ↦ l2BallLmo 1 (ransomeState η β k ω).2) :=
      (measurable_l2BallLmo (E := E2) 1).comp hm_meas
    have hd_mem : MemLp (fun ω ↦ l2BallLmo 1 (ransomeState η β k ω).2) 2 P :=
      MemLp.of_bound hd_meas.aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ (isBallLmo_l2BallLmo zero_le_one (ransomeState η β k ω).2).1)
    have hstep_mem : MemLp (fun ω ↦ ω k • l2BallLmo 1 (ransomeState η β k ω).2) 2 P := by
      refine (hω_mem k).norm.mono' ((measurable_pi_apply k).smul hd_meas).aestronglyMeasurable ?_
      refine ae_of_all _ fun ω ↦ ?_
      rw [norm_smul]
      calc
        ‖ω k‖ * ‖l2BallLmo 1 (ransomeState η β k ω).2‖ ≤ ‖ω k‖ * 1 :=
          mul_le_mul_of_nonneg_left
            (isBallLmo_l2BallLmo zero_le_one (ransomeState η β k ω).2).1 (norm_nonneg _)
        _ = ‖ω k‖ := mul_one _
    have hxNext : MemLp (fun ω ↦ (ransomeState η β (k + 1) ω).1) 2 P := ih.1.add hstep_mem
    have hmNext : MemLp (fun ω ↦ (ransomeState η β (k + 1) ω).2) 2 P :=
      ((ih.2.add (hd_mem.const_smul η)).const_smul (1 - β)).add (hxNext.const_smul β)
    exact ⟨hxNext, hmNext⟩

/-- **Real-Trajectory Non-Vacuity Witness for Unconstrained RanSOM-E**:
on the infinite product space `(ℕ → ℝ, Measure.infinitePi (fun _ ↦ expMeasure (1 / η)))` with
the canonical coordinate filtration `ℱ_t = σ(ω_0, …, ω_{t-1})`, `E = EuclideanSpace ℝ (Fin 2)`,
`f(x) = (1 / 2) ‖x‖^2`, `N = normSeminorm ℝ E`, `ρ = 1`, and nonzero initialization `x_0 = (1, 0)`,
there exists an explicit `RanSomeTrajectory` satisfying all regularity, norm-compatibility,
heavy-tailed noise, and non-degeneracy hypotheses simultaneously. -/
theorem ransome_nonvacuous_quadratic {η β p q : ℝ} {B : ℕ}
    (hη : 0 < η)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq1 : 1 < q) (hq2 : q ≤ 2) (hB : 1 ≤ B) :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ inferInstance)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (N : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)))
      (traj : RanSomeTrajectory P ℱ N 1 (fun _ ↦ η) β),
      IsWellDefinedObjective f 0 ∧
      HasNormCompatibility N 1 ∧
      HasGlobalHessianBound N 1 f ∧
      HasAffineHeavyTailedNoise P ℱ N f p q 0 0 0 0 B
        traj.s traj.x traj.d traj.gBar traj.hBar ∧
      (∀ ω, traj.x 0 ω ≠ 0) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 / η)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (one_div_pos.2 hη)
  let P := Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.expMeasure (1 / η))
  let f : E2 → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let N := normSeminorm ℝ E2
  let traj := ransomeWitnessTraj (β := β) hη
  refine ⟨P, inferInstance, coordFiltration, f, N, traj, ?_, hasNormCompatibility_normSeminorm,
    hasGlobalHessianBound_half_norm_sq, ?_, ?_⟩
  · intro x; positivity
  · exact zero_residual_affine_noise hp1 hp2 hq1 hq2 hB
      (fun t ω ↦ by
        change (ransomeState η β (t + 1) ω).1 - gradient f (ransomeState η β (t + 1) ω).1 = 0
        rw [gradient_half_norm_sq, sub_self])
      (fun t ω ↦ by
        change l2BallLmo 1 (ransomeState η β t ω).2 -
          fderiv ℝ (gradient f) (ransomeState η β (t + 1) ω).1
            (l2BallLmo 1 (ransomeState η β t ω).2) = 0
        rw [fderiv_gradient_half_norm_sq, ContinuousLinearMap.id_apply, sub_self])
  · intro ω hzero
    have h0 : (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)).ofLp 0 = (0 : E2).ofLp 0 :=
      congr_arg (fun z : E2 ↦ z.ofLp 0) hzero
    simp at h0

/-- **Integrability Witness for Unconstrained RanSOM-E (`ransomeWitnessTraj`)**:
all objective, momentum, dual-gradient-norm, inner-product, HVP, and zero-residual quantities
along `ransomeWitnessTraj` are `Integrable` under
`P = Measure.infinitePi (fun _ ↦ expMeasure (1 / η))` for every step `t : ℕ`
(in particular at `t = 0`). -/
theorem ransome_witness_integrable {η β p q : ℝ} (hη : 0 < η)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq1 : 1 < q) (hq2 : q ≤ 2) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.expMeasure (1 / η))
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let N := normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))
    let traj := ransomeWitnessTraj (β := β) hη
    (∀ t : ℕ, Integrable (fun ω ↦ f (traj.x t ω)) P) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ ‖traj.m t ω‖) P) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω))) P) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω)) ^ p) P) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω)) ^ q) P) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ ‖traj.m t ω - gradient f (traj.x t ω)‖) P) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ inner ℝ (gradient f (traj.x t ω)) (traj.d t ω)) P) ∧
    (∀ t : ℕ, Integrable (traj.hBar (t + 1)) P) ∧
    (∀ t : ℕ, Integrable
      (fun ω ↦ traj.gBar (t + 1) ω - gradient f (traj.x (t + 1) ω)) P) ∧
    (∀ t : ℕ, Integrable
      (fun ω ↦ ‖traj.gBar (t + 1) ω - gradient f (traj.x (t + 1) ω)‖ ^ p) P) ∧
    (∀ t : ℕ, Integrable (fun ω ↦
      traj.hBar (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω)) P) ∧
    (∀ t : ℕ, Integrable (fun ω ↦
      ‖traj.hBar (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω)‖ ^ q) P) := by
  intro P f N traj
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 / η)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (one_div_pos.2 hη)
  have hx_mem : ∀ t : ℕ, MemLp (traj.x t) 2 P := fun t ↦ (memLp_ransomeState hη t).1
  refine half_sq_witness_integrable_suite hp1 hp2 hq1 hq2 hx_mem
    (fun t ↦ (memLp_ransomeState hη t).2) (fun t ↦ ?_) (fun t ↦ ?_)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · refine ((hx_mem t).norm.integrable one_le_two).mono'
      (((traj.x_adapted t).mono (coordFiltration.le t)).inner
        ((traj.d_adapted t).mono (coordFiltration.le t))).aestronglyMeasurable ?_
    refine ae_of_all _ fun ω ↦ ?_
    rw [Real.norm_eq_abs]
    calc
      |inner ℝ (traj.x t ω) (traj.d t ω)| ≤ ‖traj.x t ω‖ * ‖traj.d t ω‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ ‖traj.x t ω‖ * 1 := mul_le_mul_of_nonneg_left (traj.lmo_spec t ω).1 (norm_nonneg _)
      _ = ‖traj.x t ω‖ := mul_one _
  · exact Integrable.of_bound
      ((traj.hBar_adapted t).mono (coordFiltration.le (t + 1))).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ (traj.lmo_spec t ω).1)

end RansomeWitness

/-! ### 2. Real `Measure.infinitePi` RanSOM-B trajectory witness -/

section RansombWitness

private def ransombState (η β : ℝ) : ℕ → (ℕ → ℝ) → E2 × E2
  | 0, _ => (WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 0])
  | t + 1, ω =>
    let prev := ransombState η β t ω
    let vt := l2BallLmo 1 prev.2
    let xNext := prev.1 + ω t • (vt - prev.1)
    let mNext :=
      (1 - β) • (prev.2 + ((1 - ω t) / (1 / η - 1)) • (vt - prev.1)) + β • xNext
    (xNext, mNext)

private lemma measurable_ransombState (η β : ℝ) (t : ℕ) :
    Measurable[coordFiltration t] (ransombState η β t) := by
  induction t with
  | zero =>
    change Measurable[coordFiltration 0] (fun _ ↦ _)
    exact measurable_const
  | succ k ih =>
    have ih' : Measurable[coordFiltration (k + 1)] (ransombState η β k) :=
      ih.mono (coordFiltration.mono (Nat.le_succ k)) le_rfl
    have hxt : Measurable[coordFiltration (k + 1)] (fun ω ↦ (ransombState η β k ω).1) :=
      measurable_fst.comp ih'
    have hmt : Measurable[coordFiltration (k + 1)] (fun ω ↦ (ransombState η β k ω).2) :=
      measurable_snd.comp ih'
    have hvt : Measurable[coordFiltration (k + 1)]
        (fun ω ↦ l2BallLmo 1 (ransombState η β k ω).2) :=
      (measurable_l2BallLmo (E := E2) 1).comp hmt
    have hdir : Measurable[coordFiltration (k + 1)]
        (fun ω ↦ l2BallLmo 1 (ransombState η β k ω).2 - (ransombState η β k ω).1) :=
      hvt.sub hxt
    have hst : Measurable[coordFiltration (k + 1)] (fun ω : ℕ → ℝ ↦ ω k) :=
      coordFiltration_measurable_eval (Nat.lt_succ_self k)
    have hw : Measurable[coordFiltration (k + 1)]
        (fun ω : ℕ → ℝ ↦ (1 - ω k) / (1 / η - 1)) :=
      ((measurable_const (a := (1 : ℝ))).sub hst).div_const (1 / η - 1)
    have hxNext : Measurable[coordFiltration (k + 1)]
        (fun ω ↦ (ransombState η β k ω).1 +
          ω k • (l2BallLmo 1 (ransombState η β k ω).2 - (ransombState η β k ω).1)) :=
      hxt.add (hst.smul hdir)
    have hmNext : Measurable[coordFiltration (k + 1)]
        (fun ω ↦ (1 - β) • ((ransombState η β k ω).2 +
          ((1 - ω k) / (1 / η - 1)) •
            (l2BallLmo 1 (ransombState η β k ω).2 - (ransombState η β k ω).1)) +
          β • ((ransombState η β k ω).1 +
            ω k • (l2BallLmo 1 (ransombState η β k ω).2 - (ransombState η β k ω).1))) :=
      ((hmt.add (hw.smul hdir)).const_smul (1 - β)).add (hxNext.const_smul β)
    exact hxNext.prodMk hmNext

/-- Explicit `Measure.infinitePi` trajectory witnessing constrained **RanSOM-B**
(Algorithm 2) with `s_t ~ Beta(1, 1 / η - 1)` on the closed Euclidean unit ball in
`EuclideanSpace ℝ (Fin 2)`. -/
def ransombWitnessTraj {η β : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    RanSombTrajectory
      (Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.betaMeasure 1 (1 / η - 1)))
      coordFiltration (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ η) β where
  x t ω := (ransombState η β t ω).1
  m t ω := (ransombState η β t ω).2
  v t ω := l2BallLmo 1 (ransombState η β t ω).2
  s t ω := ω t
  gBar t ω := (ransombState η β t ω).1
  hBar t ω :=
    l2BallLmo 1 (ransombState η β (t - 1) ω).2 - (ransombState η β (t - 1) ω).1
  x_init _ := by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp [ransombState, Fin.sum_univ_two]
  x_adapted t := (measurable_fst.comp (measurable_ransombState η β t)).stronglyMeasurable
  m_adapted t := (measurable_snd.comp (measurable_ransombState η β t)).stronglyMeasurable
  v_adapted t :=
    ((measurable_l2BallLmo (E := E2) 1).comp
      (measurable_snd.comp (measurable_ransombState η β t))).stronglyMeasurable
  s_adapted t := coordFiltration_measurable_eval (Nat.lt_succ_self t)
  gBar_adapted t :=
    (measurable_fst.comp (measurable_ransombState η β (t + 1))).stronglyMeasurable
  hBar_adapted t := by
    have hv := (measurable_l2BallLmo (E := E2) 1).comp
      (measurable_snd.comp (measurable_ransombState η β t))
    have hx := measurable_fst.comp (measurable_ransombState η β t)
    exact ((hv.sub hx).mono (coordFiltration.mono (Nat.le_succ t)) le_rfl).stronglyMeasurable
  lmo_spec t ω := isSetLmo_closedBall_l2BallLmo (ransombState η β t ω).2
  step_law t := by
    have hK : 0 < 1 / η - 1 := sub_pos.2 (one_lt_one_div hη0 hη1)
    have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 1 (1 / η - 1)) :=
      ProbabilityTheory.isProbabilityMeasureBeta zero_lt_one hK
    exact (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ ProbabilityTheory.betaMeasure 1 (1 / η - 1)) t).hasLaw
  step_indep t := by
    have hK : 0 < 1 / η - 1 := sub_pos.2 (one_lt_one_div hη0 hη1)
    have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 1 (1 / η - 1)) :=
      ProbabilityTheory.isProbabilityMeasureBeta zero_lt_one hK
    exact coordFiltration_indep_eval t
  x_step _ _ := rfl
  m_step _ _ := rfl

/-- Initial iterate of `ransombWitnessTraj` is `(1, 0)`. -/
@[simp]
theorem ransombWitnessTraj_x_zero {η β : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (ω : ℕ → ℝ) :
    (ransombWitnessTraj (β := β) hη0 hη1).x 0 ω = WithLp.toLp 2 ![1, 0] := by
  unfold ransombWitnessTraj ransombState; rfl

/-- Initial momentum state of `ransombWitnessTraj` is `(1, 0)`. -/
@[simp]
theorem ransombWitnessTraj_m_zero {η β : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (ω : ℕ → ℝ) :
    (ransombWitnessTraj (β := β) hη0 hη1).m 0 ω = WithLp.toLp 2 ![1, 0] := by
  unfold ransombWitnessTraj ransombState; rfl

private lemma memLp_ransombState {η β : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (t : ℕ) :
    MemLp (fun ω ↦ (ransombState η β t ω).1) 2
      (Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.betaMeasure 1 (1 / η - 1))) ∧
    MemLp (fun ω ↦ (ransombState η β t ω).2) 2
      (Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.betaMeasure 1 (1 / η - 1))) := by
  have hK : 0 < 1 / η - 1 := sub_pos.2 (one_lt_one_div hη0 hη1)
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 1 (1 / η - 1)) :=
    ProbabilityTheory.isProbabilityMeasureBeta zero_lt_one hK
  let P := Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.betaMeasure 1 (1 / η - 1))
  have hω_ae : ∀ k : ℕ, ∀ᵐ ω ∂P, ω k ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    have hlaw := (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ ProbabilityTheory.betaMeasure 1 (1 / η - 1)) k).hasLaw
    have hnull : ProbabilityTheory.betaMeasure 1 (1 / η - 1) (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
      ae_iff.mp (TauCeti.Probability.ae_mem_Icc_betaMeasure 1 (1 / η - 1))
    have hset : {a : ℕ → ℝ | a k ∉ Set.Icc (0 : ℝ) 1} =
        (Function.eval k) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ := rfl
    rw [ae_iff, hset, ← Measure.map_apply (measurable_pi_apply k) measurableSet_Icc.compl,
      hlaw.map_eq]
    exact hnull
  induction t with
  | zero => exact ⟨memLp_const _, memLp_const _⟩
  | succ k ih =>
    have hx_meas : Measurable (fun ω ↦ (ransombState η β k ω).1) :=
      (measurable_fst.comp (measurable_ransombState η β k)).mono (coordFiltration.le k) le_rfl
    have hm_meas : Measurable (fun ω ↦ (ransombState η β k ω).2) :=
      (measurable_snd.comp (measurable_ransombState η β k)).mono (coordFiltration.le k) le_rfl
    have hv_meas : Measurable (fun ω ↦ l2BallLmo 1 (ransombState η β k ω).2) :=
      (measurable_l2BallLmo (E := E2) 1).comp hm_meas
    have hdir_meas : Measurable (fun ω ↦ l2BallLmo 1 (ransombState η β k ω).2 -
        (ransombState η β k ω).1) := hv_meas.sub hx_meas
    have hv_mem : MemLp (fun ω ↦ l2BallLmo 1 (ransombState η β k ω).2) 2 P :=
      MemLp.of_bound hv_meas.aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ (isBallLmo_l2BallLmo zero_le_one (ransombState η β k ω).2).1)
    have hdir_mem : MemLp (fun ω ↦ l2BallLmo 1 (ransombState η β k ω).2 -
        (ransombState η β k ω).1) 2 P := hv_mem.sub ih.1
    have hxstep_mem : MemLp (fun ω ↦ ω k • (l2BallLmo 1 (ransombState η β k ω).2 -
        (ransombState η β k ω).1)) 2 P := by
      refine hdir_mem.norm.mono' ((measurable_pi_apply k).smul hdir_meas).aestronglyMeasurable ?_
      filter_upwards [hω_ae k] with ω hω
      rw [norm_smul, Real.norm_of_nonneg hω.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hω.2
    have hmstep_mem : MemLp (fun ω ↦ ((1 - ω k) / (1 / η - 1)) •
        (l2BallLmo 1 (ransombState η β k ω).2 - (ransombState η β k ω).1)) 2 P := by
      have hw_meas : Measurable (fun ω : ℕ → ℝ ↦ (1 - ω k) / (1 / η - 1)) :=
        ((measurable_const (a := (1 : ℝ))).sub (measurable_pi_apply k)).div_const (1 / η - 1)
      refine (hdir_mem.norm.const_mul (1 / η - 1)⁻¹).mono'
        (hw_meas.smul hdir_meas).aestronglyMeasurable ?_
      filter_upwards [hω_ae k] with ω hω
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 hω.2) hK.le)]
      have hle : (1 - ω k) / (1 / η - 1) ≤ (1 / η - 1)⁻¹ := by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right (sub_le_self 1 hω.1) hK.le
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    have hxNext : MemLp (fun ω ↦ (ransombState η β (k + 1) ω).1) 2 P := ih.1.add hxstep_mem
    have hmNext : MemLp (fun ω ↦ (ransombState η β (k + 1) ω).2) 2 P :=
      ((ih.2.add hmstep_mem).const_smul (1 - β)).add (hxNext.const_smul β)
    exact ⟨hxNext, hmNext⟩

/-- **Real-Trajectory Non-Vacuity Witness for Constrained RanSOM-B**:
on `(ℕ → ℝ, Measure.infinitePi (fun _ ↦ betaMeasure 1 (1 / η - 1)))` with the canonical
coordinate filtration, `E = EuclideanSpace ℝ (Fin 2)`, closed unit ball
`C = Metric.closedBall 0 1` (compact, convex, diameter `≤ 2`), `f(x) = (1 / 2) ‖x‖^2`, and
nonzero initialization `x_0 = (1, 0)`, there exists an explicit `RanSombTrajectory` satisfying all
constraint, regularity, norm-compatibility, heavy-tailed noise, and non-degeneracy hypotheses
simultaneously. -/
theorem ransomb_nonvacuous_ball {η β p q : ℝ} {B : ℕ}
    (hη0 : 0 < η) (hη1 : η < 1)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq1 : 1 < q) (hq2 : q ≤ 2) (hB : 1 ≤ B) :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ inferInstance)
      (C : Set (EuclideanSpace ℝ (Fin 2)))
      (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (N : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)))
      (traj : RanSombTrajectory P ℱ C (fun _ ↦ η) β),
      Convex ℝ C ∧ IsCompact C ∧ (∀ y ∈ C, ∀ z ∈ C, N (y - z) ≤ 2) ∧
      IsWellDefinedObjective f 0 ∧
      HasNormCompatibility N 1 ∧
      HasGlobalHessianBound N 1 f ∧
      HasAffineHeavyTailedNoise P ℱ N f p q 0 0 0 0 B
        traj.s traj.x (fun t ω ↦ traj.v t ω - traj.x t ω) traj.gBar traj.hBar ∧
      (∀ ω, traj.x 0 ω ≠ 0) := by
  have hK : 0 < 1 / η - 1 := sub_pos.2 (one_lt_one_div hη0 hη1)
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 1 (1 / η - 1)) :=
    ProbabilityTheory.isProbabilityMeasureBeta zero_lt_one hK
  let P := Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.betaMeasure 1 (1 / η - 1))
  let C := Metric.closedBall (0 : E2) 1
  let f : E2 → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let N := normSeminorm ℝ E2
  let traj := ransombWitnessTraj (β := β) hη0 hη1
  refine ⟨P, inferInstance, coordFiltration, C, f, N, traj, convex_closedBall 0 1,
    isCompact_closedBall 0 1, ?_, ?_, hasNormCompatibility_normSeminorm,
    hasGlobalHessianBound_half_norm_sq, ?_, ?_⟩
  · intro y hy z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hy hz
    change ‖y - z‖ ≤ 2
    calc
      ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le y z
      _ ≤ 2 := by linarith
  · intro x; positivity
  · exact zero_residual_affine_noise hp1 hp2 hq1 hq2 hB
      (fun t ω ↦ by
        change (ransombState η β (t + 1) ω).1 - gradient f (ransombState η β (t + 1) ω).1 = 0
        rw [gradient_half_norm_sq, sub_self])
      (fun t ω ↦ by
        change (l2BallLmo 1 (ransombState η β t ω).2 - (ransombState η β t ω).1) -
          fderiv ℝ (gradient f) (ransombState η β (t + 1) ω).1
            (l2BallLmo 1 (ransombState η β t ω).2 - (ransombState η β t ω).1) = 0
        rw [fderiv_gradient_half_norm_sq, ContinuousLinearMap.id_apply, sub_self])
  · intro ω hzero
    have h0 : (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)).ofLp 0 = (0 : E2).ofLp 0 :=
      congr_arg (fun z : E2 ↦ z.ofLp 0) hzero
    simp at h0

/-- **Integrability Witness for Constrained RanSOM-B (`ransombWitnessTraj`)**:
all objective, momentum, dual-gradient-norm, inner-product, HVP, and zero-residual quantities
along `ransombWitnessTraj` are `Integrable` under
`P = Measure.infinitePi (fun _ ↦ betaMeasure 1 (1 / η - 1))` for every step `t : ℕ`
(in particular at `t = 0`). -/
theorem ransomb_witness_integrable {η β p q : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq1 : 1 < q) (hq2 : q ≤ 2) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.betaMeasure 1 (1 / η - 1))
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let N := normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))
    let traj := ransombWitnessTraj (β := β) hη0 hη1
    (∀ t : ℕ, Integrable (fun ω ↦ f (traj.x t ω)) P) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ ‖traj.m t ω‖) P) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω))) P) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω)) ^ p) P) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω)) ^ q) P) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ ‖traj.m t ω - gradient f (traj.x t ω)‖) P) ∧
    (∀ t : ℕ, Integrable
      (fun ω ↦ inner ℝ (gradient f (traj.x t ω)) (traj.v t ω - traj.x t ω)) P) ∧
    (∀ t : ℕ, Integrable (traj.hBar (t + 1)) P) ∧
    (∀ t : ℕ, Integrable
      (fun ω ↦ traj.gBar (t + 1) ω - gradient f (traj.x (t + 1) ω)) P) ∧
    (∀ t : ℕ, Integrable
      (fun ω ↦ ‖traj.gBar (t + 1) ω - gradient f (traj.x (t + 1) ω)‖ ^ p) P) ∧
    (∀ t : ℕ, Integrable (fun ω ↦
      traj.hBar (t + 1) ω -
        fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)) P) ∧
    (∀ t : ℕ, Integrable (fun ω ↦
      ‖traj.hBar (t + 1) ω -
        fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ^ q) P) := by
  intro P f N traj
  have hK : 0 < 1 / η - 1 := sub_pos.2 (one_lt_one_div hη0 hη1)
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 1 (1 / η - 1)) :=
    ProbabilityTheory.isProbabilityMeasureBeta zero_lt_one hK
  have hx_mem : ∀ t : ℕ, MemLp (traj.x t) 2 P := fun t ↦ (memLp_ransombState hη0 hη1 t).1
  have hv_mem : ∀ t : ℕ, MemLp (traj.v t) 2 P := fun t ↦
    MemLp.of_bound ((traj.v_adapted t).mono (coordFiltration.le t)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        have hmem := (traj.lmo_spec t ω).1
        rwa [Metric.mem_closedBall, dist_zero_right] at hmem)
  refine half_sq_witness_integrable_suite hp1 hp2 hq1 hq2 hx_mem
    (fun t ↦ (memLp_ransombState hη0 hη1 t).2) (fun t ↦ ?_)
    (fun t ↦ ((hv_mem t).sub (hx_mem t)).integrable one_le_two)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hx_sq : Integrable (fun ω ↦ ‖traj.x t ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hx_mem t).aestronglyMeasurable).1 (hx_mem t)
  refine (((hx_mem t).norm.integrable one_le_two).add hx_sq).mono'
    (((traj.x_adapted t).mono (coordFiltration.le t)).inner
      (((traj.v_adapted t).sub (traj.x_adapted t)).mono
        (coordFiltration.le t))).aestronglyMeasurable ?_
  refine ae_of_all _ fun ω ↦ ?_
  rw [Real.norm_eq_abs]
  have hv1 : ‖traj.v t ω‖ ≤ 1 := by
    have hmem := (traj.lmo_spec t ω).1
    rwa [Metric.mem_closedBall, dist_zero_right] at hmem
  calc
    |inner ℝ (traj.x t ω) (traj.v t ω - traj.x t ω)| ≤
        ‖traj.x t ω‖ * ‖traj.v t ω - traj.x t ω‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖traj.x t ω‖ * (‖traj.v t ω‖ + ‖traj.x t ω‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ ‖traj.x t ω‖ * (1 + ‖traj.x t ω‖) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hv1 _) (norm_nonneg _)
    _ = ‖traj.x t ω‖ + ‖traj.x t ω‖ ^ 2 := by ring

end RansombWitness

/-! ### 3. Joint end-to-end hypothesis non-vacuity witnesses -/

section EndToEndWitnesses

/-- **Unconditional Joint Non-Vacuity Witness for End-to-End RanSOM-E Convergence**:
instantiates all standing and trajectory-level hypotheses of
`ransome_trajectory_convergence_finite_variance` simultaneously on `(ℕ → ℝ, Measure.infinitePi)`
with `E = EuclideanSpace ℝ (Fin 2)`, `f(x) = (1 / 2) ‖x‖^2`, `x_0 = m_0 = (1, 0) ≠ 0`, `ρ = 1`,
`L₀ = 1`, `σg = 1`, `σh = 0`, `B = 1`, `T = 1`, and the canonical optimal step size `η` and
momentum `β`, yielding the explicit convergence inequality unconditionally. -/
theorem ransome_end_to_end_nonvacuous :
    let C_δ := correctionConst 2 1 5
    let sigmaEff := effectiveHessSigmaSplit 1 1 0 1 2 1
    let C_init_gap : ℝ := 4 * (1 / 2 : ℝ) / 1
    let c₁ := 32 * 1 * 1 / (1 : ℝ) ^ (1 / 2 : ℝ)
    let c₂ := 32 * 1 * C_δ * sigmaEff
    let C_smooth : ℝ := 4 * 1 * 1
    let C_mom := Real.sqrt (c₁ * c₂)
    let η₁ := (C_init_gap / (2 * C_mom * (1 : ℝ))) ^ (2 / 3 : ℝ)
    let η₃ := Real.sqrt (C_init_gap / (C_smooth * (1 : ℝ)))
    let η₄ := min (1 : ℝ) (c₁ / c₂)
    let η := min η₁ (min η₃ η₄)
    let β := c₂ * η / c₁
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ inferInstance)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (N : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)))
      (traj : RanSomeTrajectory P ℱ N 1 (fun _ ↦ η) β),
      IsWellDefinedObjective f 0 ∧
      HasNormCompatibility N 1 ∧
      HasGlobalHessianBound N 1 f ∧
      HasAffineHeavyTailedNoise P ℱ N f 2 2 1 0 0 0 1
        traj.s traj.x traj.d traj.gBar traj.hBar ∧
      RanSomeOracleIntegrable P ℱ N 1 (fun _ ↦ η) β traj f 2 2 ∧
      (∀ ω, traj.x 0 ω ≠ 0) ∧
      (1 / (1 : ℝ)) * ∑ t ∈ Finset.range 1, ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P ≤
        2 * C_init_gap * (C_init_gap / (2 * C_mom)) ^ (-(2 / 3 : ℝ)) *
          (1 : ℝ) ^ (-(1 / 3 : ℝ)) +
        2 * Real.sqrt (C_init_gap * C_smooth) * (1 : ℝ) ^ (-(1 / 2 : ℝ)) +
        (C_init_gap / η₄) * (1 : ℝ) ^ (-1 : ℝ) := by
  intro C_δ sigmaEff C_init_gap c₁ c₂ C_smooth C_mom η₁ η₃ η₄ η β
  let c₁' := 32 * 1 * 1 / ((1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)
  let C_mom' := Real.sqrt (c₁' * c₂)
  let η₁' := (C_init_gap / (2 * C_mom' * ((1 : ℕ) : ℝ))) ^ (2 / 3 : ℝ)
  let η₃' := Real.sqrt (C_init_gap / (C_smooth * ((1 : ℕ) : ℝ)))
  let η₄' := min (1 : ℝ) (c₁' / c₂)
  let η' := min η₁' (min η₃' η₄')
  let β' := c₂ * η' / c₁'
  have hc₁_eq : c₁' = c₁ := by dsimp [c₁', c₁]; rw [Nat.cast_one]
  have hCmom_eq : C_mom' = C_mom := by dsimp [C_mom', C_mom]; rw [hc₁_eq]
  have hη₁_eq : η₁' = η₁ := by dsimp [η₁', η₁]; rw [hCmom_eq, Nat.cast_one]
  have hη₃_eq : η₃' = η₃ := by dsimp [η₃', η₃]; rw [Nat.cast_one]
  have hη₄_eq : η₄' = η₄ := by dsimp [η₄', η₄]; rw [hc₁_eq]
  have hη_eq : η' = η := by dsimp [η', η]; rw [hη₁_eq, hη₃_eq, hη₄_eq]
  have hβ_eq : β' = β := by dsimp [β', β]; rw [hη_eq, hc₁_eq]
  have hCδ : 0 < C_δ := by dsimp [C_δ]; rw [correctionConst_def]; positivity
  have hsig : 0 < sigmaEff := by
    dsimp [sigmaEff]; rw [effectiveHessSigmaSplit_def]; positivity
  have hc₁' : 0 < c₁' := by dsimp [c₁']; positivity
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  have hCmom' : 0 < C_mom' := Real.sqrt_pos.2 (mul_pos hc₁' hc₂)
  have hη₁' : 0 < η₁' := Real.rpow_pos_of_pos (by dsimp [C_init_gap]; positivity) _
  have hη₃' : 0 < η₃' := Real.sqrt_pos.2 (by dsimp [C_init_gap, C_smooth]; positivity)
  have hη₄' : 0 < η₄' := lt_min zero_lt_one (div_pos hc₁' hc₂)
  have hη0' : 0 < η' := lt_min hη₁' (lt_min hη₃' hη₄')
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 / η')) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (one_div_pos.2 hη0')
  let P := Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.expMeasure (1 / η'))
  let f : E2 → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let N := normSeminorm ℝ E2
  let traj := ransomeWitnessTraj (β := β') hη0'
  have hnoise0 := zero_residual_affine_noise (P := P) (ℱ := coordFiltration) (N := N) (f := f)
    (s := traj.s) one_lt_two le_rfl one_lt_two le_rfl le_rfl
    (fun t ω ↦ by
      change traj.gBar (t + 1) ω - gradient f (traj.x (t + 1) ω) = 0
      dsimp [traj, ransomeWitnessTraj]
      rw [gradient_half_norm_sq, sub_self])
    (fun t ω ↦ by
      change traj.hBar (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω) = 0
      dsimp [traj, ransomeWitnessTraj]
      rw [fderiv_gradient_half_norm_sq, ContinuousLinearMap.id_apply, sub_self])
  have hnoise : HasAffineHeavyTailedNoise P coordFiltration N f 2 2 1 0 0 0 1
      traj.s traj.x traj.d traj.gBar traj.hBar := by
    refine ⟨hnoise0.batch_pos, hnoise0.p_gt_one, hnoise0.p_le_two, hnoise0.q_gt_one,
      hnoise0.q_le_two, zero_le_one, le_rfl, le_rfl, le_rfl,
      hnoise0.grad_unbiased, hnoise0.hess_unbiased, fun t ↦ ?_, hnoise0.hess_moment⟩
    filter_upwards [hnoise0.grad_moment t] with ω hω
    refine hω.trans ?_
    have hz : (0 : ℝ) ^ (2 : ℝ) = 0 := Real.zero_rpow two_ne_zero
    simp only [Nat.cast_one, Real.one_rpow, div_one, hz, zero_mul, add_zero, sub_self,
      Real.rpow_zero, one_mul]
    positivity
  have hwit := ransome_witness_integrable (β := β') hη0' one_lt_two le_rfl one_lt_two le_rfl
  have hint : RanSomeOracleIntegrable P coordFiltration N 1 (fun _ ↦ η') β' traj f 2 2 :=
    ⟨hwit.1 0, hwit.2.1 0, hwit.2.2.1 0, hwit.2.2.2.2.2.2.2.2.2.1,
      hwit.2.2.2.2.2.2.2.2.2.2.2⟩
  have hΔ : ∫ ω, f (traj.x 0 ω) ∂P - 0 ≤ (1 / 2 : ℝ) := by
    have hx0 : ∀ ω, f (traj.x 0 ω) = (1 / 2 : ℝ) := fun ω ↦ by
      dsimp [f]
      rw [ransomeWitnessTraj_x_zero]
      have hnorm : ‖(WithLp.toLp 2 ![1, 0] : E2)‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
      rw [hnorm]; norm_num
    simp_rw [hx0, integral_const, probReal_univ, one_smul, sub_zero, le_rfl]
  have hm0 : ∀ ω, traj.m 0 ω = gradient f (traj.x 0 ω) := fun ω ↦ by
    rw [ransomeWitnessTraj_m_zero, ransomeWitnessTraj_x_zero, gradient_half_norm_sq]
  have hconv := ransome_trajectory_convergence_finite_variance (P := P) (ℱ := coordFiltration)
    (fun x hx ↦ norm_eq_zero.1 hx) (hasNormCompatibility_normSeminorm (E := E2))
    zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one zero_lt_one le_rfl zero_lt_one
    le_rfl le_rfl (fun x ↦ by positivity) hasGlobalHessianBound_half_norm_sq
    traj hnoise hΔ hm0 hint
  rw [← hβ_eq, ← hη_eq]
  refine ⟨P, inferInstance, coordFiltration, f, N, traj, fun x ↦ by positivity,
    hasNormCompatibility_normSeminorm, hasGlobalHessianBound_half_norm_sq, hnoise, hint,
    fun ω hzero ↦ ?_, ?_⟩
  · have h0 : (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)).ofLp 0 = (0 : E2).ofLp 0 :=
      congr_arg (fun z : E2 ↦ z.ofLp 0) hzero
    simp at h0
  · rw [← hCmom_eq, ← hη₄_eq]
    dsimp only [C_δ, sigmaEff, C_init_gap, c₁', c₂, C_smooth, C_mom', η₁', η₃', η₄', η', β', N, f]
    simp only [Nat.cast_one] at hconv ⊢
    exact hconv

/-- **Unconditional Joint Non-Vacuity Witness for the Full 5-Rate General RanSOM-E Theorem**:
instantiates all standing, smoothness, heavy-tailed noise, and trajectory-level hypotheses of
`ransome_trajectory_convergence` simultaneously on `(ℕ → ℝ, Measure.infinitePi)` with
`E = EuclideanSpace ℝ (Fin 2)`, `f(x) = (1 / 2) ‖x‖^2`, `x_0 = m_0 = (1, 0) ≠ 0`, and strictly
positive parameters `L₀ = 1`, `L₁ = 1`, `M_H = 1`, `ρ = 1`, `p = 3 / 2`, `q = 3 / 2`, `σg = 1`,
`αg = 1 / 96`, `σh = 1`, `αh = 1`, `η_bar = 1 / 4`, `β_init = 1 / 2`, `B = 2`, `T = 2` with
endogenous `C_cond`, yielding the full five-term convergence rate bound unconditionally. -/
theorem ransome_general_end_to_end_nonvacuous :
    let p : ℝ := 3 / 2
    let q : ℝ := 3 / 2
    let A := (p - 1) / p
    let K := 1 / q
    let C_δ := correctionConst q 1 5
    let sigmaEff := effectiveHessSigmaSplit 1 1 1 1 q 2
    let C_cond := (2 : ℝ) ^ ((q - 1) / q) / (96 * 1 * C_δ * 1 * (1 : ℝ))
    let C_init_gap : ℝ := 4 * (1 / 2 : ℝ) / 1
    let c₁ := 48 * 1 * 1 / (2 : ℝ) ^ A
    let c₂ := 48 * 1 * C_δ * sigmaEff
    let C_mom := (c₁ ^ K * c₂ ^ A) ^ (1 / (A + K))
    let η₁ := (C_init_gap / (2 * C_mom * (2 : ℝ))) ^ ((A + K) / (2 * A + K))
    let η₂ := (C_init_gap * C_cond ^ A / (c₁ * (2 : ℝ))) ^ (1 / (1 + A))
    let η₃ := Real.sqrt (C_init_gap / (4 * 1 * 1 * (2 : ℝ)))
    let η₄ := min (1 / 4 : ℝ) (c₁ / c₂)
    let η := min η₁ (min η₂ (min η₃ (min η₄ (C_cond * (1 / 2 : ℝ)))))
    let β := max ((c₂ * η / c₁) ^ (1 / (A + K))) (η / C_cond)
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ inferInstance)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (N : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)))
      (traj : RanSomeTrajectory P ℱ N 1 (fun _ ↦ η) β),
      IsWellDefinedObjective f 0 ∧
      HasNormCompatibility N 1 ∧
      HasStepQuadraticBound N 1 1 f ∧
      HasGlobalHessianBound N 1 f ∧
      HasAffineHeavyTailedNoise P ℱ N f p q 1 (1 / 96) 1 1 2
        traj.s traj.x traj.d traj.gBar traj.hBar ∧
      RanSomeOracleIntegrable P ℱ N 1 (fun _ ↦ η) β traj f p q ∧
      (∀ ω, traj.x 0 ω ≠ 0) ∧
      (1 / (2 : ℝ)) * ∑ t ∈ Finset.range 2, ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P ≤
        3 * C_init_gap * (C_init_gap / (2 * C_mom)) ^ (-(A + K) / (2 * A + K)) *
          (2 : ℝ) ^ (-(q * (p - 1) / (2 * q * (p - 1) + p))) +
        3 * (C_init_gap * c₁ ^ (1 / A) * C_cond⁻¹) ^ (A / (1 + A)) *
          (2 : ℝ) ^ (-((p - 1) / (2 * p - 1))) +
        3 * Real.sqrt (C_init_gap * (4 * 1 * 1)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) +
        2 * (C_init_gap / η₄) * (2 : ℝ) ^ (-1 : ℝ) +
        2 * (C_init_gap / ((1 / 2 : ℝ) * C_cond)) * (2 : ℝ) ^ (-1 : ℝ) := by
  intro p q A K C_δ sigmaEff C_cond C_init_gap c₁ c₂ C_mom η₁ η₂ η₃ η₄ η β
  let C_cond' := ((2 : ℕ) : ℝ) ^ ((q - 1) / q) / (96 * 1 * C_δ * 1 * (1 : ℝ))
  let c₁' := 48 * 1 * 1 / ((2 : ℕ) : ℝ) ^ A
  let C_mom' := (c₁' ^ K * c₂ ^ A) ^ (1 / (A + K))
  let η₁' := (C_init_gap / (2 * C_mom' * ((2 : ℕ) : ℝ))) ^ ((A + K) / (2 * A + K))
  let η₂' := (C_init_gap * C_cond' ^ A / (c₁' * ((2 : ℕ) : ℝ))) ^ (1 / (1 + A))
  let η₃' := Real.sqrt (C_init_gap / (4 * 1 * 1 * ((2 : ℕ) : ℝ)))
  let η₄' := min (1 / 4 : ℝ) (c₁' / c₂)
  let η' := min η₁' (min η₂' (min η₃' (min η₄' (C_cond' * (1 / 2 : ℝ)))))
  let β' := max ((c₂ * η' / c₁') ^ (1 / (A + K))) (η' / C_cond')
  have hCc_eq : C_cond' = C_cond := by dsimp [C_cond', C_cond]
  have hc₁_eq : c₁' = c₁ := by dsimp [c₁', c₁]
  have hCmom_eq : C_mom' = C_mom := by dsimp [C_mom', C_mom]; rw [hc₁_eq]
  have hη₁_eq : η₁' = η₁ := by dsimp [η₁', η₁]; rw [hCmom_eq]
  have hη₂_eq : η₂' = η₂ := by dsimp [η₂', η₂]; rw [hCc_eq, hc₁_eq]
  have hη₃_eq : η₃' = η₃ := by dsimp [η₃', η₃]
  have hη₄_eq : η₄' = η₄ := by dsimp [η₄', η₄]; rw [hc₁_eq]
  have hη_eq : η' = η := by dsimp [η', η]; rw [hη₁_eq, hη₂_eq, hη₃_eq, hη₄_eq, hCc_eq]
  have hβ_eq : β' = β := by dsimp [β', β]; rw [hη_eq, hc₁_eq, hCc_eq]
  have hp1 : 1 < p := by dsimp [p]; norm_num
  have hp2 : p ≤ 2 := by dsimp [p]; norm_num
  have hq1 : 1 < q := by dsimp [q]; norm_num
  have hq2 : q ≤ 2 := by dsimp [q]; norm_num
  have hCδ : 0 < C_δ := by dsimp [C_δ, q]; rw [correctionConst_def]; positivity
  have hsig : 0 < sigmaEff := by
    dsimp [sigmaEff, q]; rw [effectiveHessSigmaSplit_def]; positivity
  have hCc' : 0 < C_cond' := by dsimp [C_cond']; positivity
  have hc₁' : 0 < c₁' := by dsimp [c₁']; positivity
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  have hCmom' : 0 < C_mom' := Real.rpow_pos_of_pos (by positivity) _
  have hη₁' : 0 < η₁' := Real.rpow_pos_of_pos (by dsimp [C_init_gap]; positivity) _
  have hη₂' : 0 < η₂' := Real.rpow_pos_of_pos (by dsimp [C_init_gap]; positivity) _
  have hη₃' : 0 < η₃' := Real.sqrt_pos.2 (by dsimp [C_init_gap]; positivity)
  have hη₄' : 0 < η₄' := lt_min (by norm_num) (div_pos hc₁' hc₂)
  have hη0' : 0 < η' :=
    lt_min hη₁' (lt_min hη₂' (lt_min hη₃' (lt_min hη₄' (mul_pos hCc' (by norm_num)))))
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 / η')) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (one_div_pos.2 hη0')
  let P := Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.expMeasure (1 / η'))
  let f : E2 → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let N := normSeminorm ℝ E2
  let traj := ransomeWitnessTraj (β := β') hη0'
  have hf_quad : HasStepQuadraticBound N 1 1 f := by
    have hq0 := (hasGlobalHessianBound_half_norm_sq (E := E2)).hasStepQuadraticBound
      (fun x hx ↦ norm_eq_zero.1 hx) hasNormCompatibility_normSeminorm
    refine ⟨zero_le_one, zero_le_one, fun x y ↦ ?_⟩
    have hxy : f y ≤ f x + inner ℝ (gradient f x) (y - x) +
        (1 + 0 * dualNorm N (gradient f x)) / 2 * N (y - x) ^ 2 := hq0.2.2 x y
    have hgn : 0 ≤ dualNorm N (gradient f x) :=
      dualNorm_nonneg ((hasNormCompatibility_normSeminorm (E := E2)).bddAbove _)
    nlinarith [sq_nonneg (N (y - x))]
  have hnoise0 := zero_residual_affine_noise (P := P) (ℱ := coordFiltration) (N := N) (f := f)
    (s := traj.s) hp1 hp2 hq1 hq2 (by omega : 1 ≤ 2)
    (fun t ω ↦ by
      change traj.gBar (t + 1) ω - gradient f (traj.x (t + 1) ω) = 0
      dsimp [traj, ransomeWitnessTraj]
      rw [gradient_half_norm_sq, sub_self])
    (fun t ω ↦ by
      change traj.hBar (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω) = 0
      dsimp [traj, ransomeWitnessTraj]
      rw [fderiv_gradient_half_norm_sq, ContinuousLinearMap.id_apply, sub_self])
  have hnoise : HasAffineHeavyTailedNoise P coordFiltration N f p q 1 (1 / 96) 1 1 2
      traj.s traj.x traj.d traj.gBar traj.hBar := by
    have hpz : (0 : ℝ) ^ p = 0 := Real.zero_rpow (zero_lt_one.trans hp1).ne'
    have hqz : (0 : ℝ) ^ q = 0 := Real.zero_rpow (zero_lt_one.trans hq1).ne'
    refine ⟨hnoise0.batch_pos, hnoise0.p_gt_one, hnoise0.p_le_two, hnoise0.q_gt_one,
      hnoise0.q_le_two, zero_le_one, (by norm_num), zero_le_one, zero_le_one,
      hnoise0.grad_unbiased, hnoise0.hess_unbiased, fun t ↦ ?_, fun t ↦ ?_⟩
    · filter_upwards [hnoise0.grad_moment t] with ω hω
      refine hω.trans ?_
      have hdn : 0 ≤ dualNorm N (gradient f (traj.x (t + 1) ω)) :=
        dualNorm_nonneg ((hasNormCompatibility_normSeminorm (E := E2)).bddAbove _)
      simp only [hpz, zero_mul, add_zero, mul_zero]
      positivity
    · filter_upwards [hnoise0.hess_moment t] with ω hω
      refine hω.trans ?_
      have hdn : 0 ≤ dualNorm N (gradient f (traj.x (t + 1) ω)) :=
        dualNorm_nonneg ((hasNormCompatibility_normSeminorm (E := E2)).bddAbove _)
      have hdq : 0 ≤ N (traj.d t ω) ^ q := Real.rpow_nonneg (apply_nonneg N _) q
      simp only [hqz, zero_mul, add_zero, mul_zero]
      positivity
  have hwit := ransome_witness_integrable (β := β') hη0' hp1 hp2 hq1 hq2
  have hint : RanSomeOracleIntegrable P coordFiltration N 1 (fun _ ↦ η') β' traj f p q :=
    ⟨hwit.1 0, hwit.2.1 0, hwit.2.2.1 0, hwit.2.2.2.2.2.2.2.2.2.1,
      hwit.2.2.2.2.2.2.2.2.2.2.2⟩
  have hΔ : ∫ ω, f (traj.x 0 ω) ∂P - 0 ≤ (1 / 2 : ℝ) := by
    have hx0 : ∀ ω, f (traj.x 0 ω) = (1 / 2 : ℝ) := fun ω ↦ by
      dsimp [f]
      rw [ransomeWitnessTraj_x_zero]
      have hnorm : ‖(WithLp.toLp 2 ![1, 0] : E2)‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
      rw [hnorm]; norm_num
    simp_rw [hx0, integral_const, probReal_univ, one_smul, sub_zero, le_rfl]
  have he0_supp :
      (8 * 1 * ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) / (((2 : ℕ) : ℝ) * β') ≤
        C_init_gap / (((2 : ℕ) : ℝ) * η') := by
    have he0 : ∀ ω, traj.m 0 ω - gradient f (traj.x 0 ω) = 0 := fun ω ↦ by
      rw [ransomeWitnessTraj_m_zero, ransomeWitnessTraj_x_zero, gradient_half_norm_sq, sub_self]
    simp_rw [he0, norm_zero, integral_zero, mul_zero, zero_div]
    exact div_nonneg (by dsimp [C_init_gap]; norm_num) (mul_nonneg (by positivity) hη0'.le)
  have hB_abs : (96 * (1 : ℝ) * (1 / 96)) ^ (p / (p - 1)) ≤ ((2 : ℕ) : ℝ) := by
    have h96 : (96 : ℝ) * 1 * (1 / 96) = 1 := by norm_num
    rw [h96, Real.one_rpow]
    norm_num
  have hconv := ransome_trajectory_convergence (P := P) (ℱ := coordFiltration)
    (fun x hx ↦ norm_eq_zero.1 hx) (hasNormCompatibility_normSeminorm (E := E2))
    zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one (Or.inl zero_lt_one)
    zero_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 96) zero_le_one zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : 4 * (1 : ℝ) * 1 * (1 / 4) ≤ 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    hp1 hp2 hq1 hq2 (by omega : 1 ≤ 2) (by omega : 1 ≤ 2) hB_abs
    (fun x ↦ by positivity) hf_quad hasGlobalHessianBound_half_norm_sq
    traj hnoise hΔ he0_supp hint
  rw [← hβ_eq, ← hη_eq]
  refine ⟨P, inferInstance, coordFiltration, f, N, traj, fun x ↦ by positivity,
    hasNormCompatibility_normSeminorm, hf_quad, hasGlobalHessianBound_half_norm_sq, hnoise, hint,
    fun ω hzero ↦ ?_, ?_⟩
  · have h0 : (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)).ofLp 0 = (0 : E2).ofLp 0 :=
      congr_arg (fun z : E2 ↦ z.ofLp 0) hzero
    simp at h0
  · rw [← hc₁_eq, ← hCc_eq, ← hCmom_eq, ← hη₄_eq]
    dsimp only [A, K, C_δ, sigmaEff, C_cond', C_init_gap, c₁', c₂, C_mom', η₄', N, f]
    simp only [Nat.cast_ofNat] at hconv ⊢
    exact hconv

/-- **Unconditional Joint Non-Vacuity Witness for End-to-End Constrained RanSOM-B Convergence**:
instantiates all standing and trajectory-level hypotheses of
`ransomb_trajectory_convergence_finite_variance` simultaneously on `(ℕ → ℝ, Measure.infinitePi)`
over `C = Metric.closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 2)` (`D = 2`, `L₀ = 1`, `L₁ = 1`
witnessing `L₁ * D = 2 > 1`, `f(x) = (1 / 2) ‖x‖^2`, `x_0 = m_0 = (1, 0) ≠ 0`, `σg = 1`, `αg = 1`,
`σh = 1`, `αh = 1`, `B = 1`, `T = 1`) with the optimal schedule `(η, β)`, yielding the explicit
Frank–Wolfe gap convergence bound unconditionally. -/
theorem ransomb_end_to_end_nonvacuous :
    let C := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    let N := normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let G_C := sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦ dualNorm N (gradient f x)) '' C)
    let L_eff := 1 + 1 * G_C
    let σg_eff := 1 + 1 * G_C
    let σh_eff := 1 + 1 * G_C
    let C_δ := correctionConst 2 4 7
    let sigmaEff := effectiveHessSigmaSplit 1 2 σh_eff L_eff 2 1
    let c₁ := 2 * 1 * 2 * 4 * σg_eff / (1 : ℝ) ^ (1 / 2 : ℝ)
    let c₂ := 2 * 1 * 2 * 4 * C_δ * sigmaEff
    let C_smooth := (2 : ℝ) ^ 2 * L_eff
    let C_mom := Real.sqrt (c₁ * c₂)
    let η₁ := ((1 / 2 : ℝ) / (2 * C_mom * (1 : ℝ))) ^ (2 / 3 : ℝ)
    let η₂ := Real.sqrt ((1 / 2 : ℝ) / (C_smooth * (1 : ℝ)))
    let η_bar := min (1 / 2) (c₁ / c₂)
    let η := min η₁ (min η₂ η_bar)
    let β := c₂ * η / c₁
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ inferInstance)
      (traj : RanSombTrajectory P ℱ C (fun _ ↦ η) β),
      Convex ℝ C ∧ IsCompact C ∧ (∀ y ∈ C, ∀ z ∈ C, N (y - z) ≤ 2) ∧
      IsWellDefinedObjective f 0 ∧
      HasNormCompatibility N 1 ∧
      HasLocalL0L1HessianBound N 1 1 f ∧
      HasAffineHeavyTailedNoise P ℱ N f 2 2 1 1 1 1 1
        traj.s traj.x (fun t ω ↦ traj.v t ω - traj.x t ω) traj.gBar traj.hBar ∧
      (∀ ω, traj.x 0 ω ≠ 0) ∧
      (1 / (1 : ℝ)) * ∑ t ∈ Finset.range 1, ∫ ω, frankWolfeGapGrad C f (traj.x t ω) ∂P ≤
        3 * (1 / 2 : ℝ) * ((1 / 2 : ℝ) / (2 * C_mom)) ^ (-(2 / 3 : ℝ)) *
          (1 : ℝ) ^ (-(1 / 3 : ℝ)) +
        3 * Real.sqrt ((1 / 2 : ℝ) * C_smooth) * (1 : ℝ) ^ (-(1 / 2 : ℝ)) +
        (2 * (1 / 2 : ℝ) / η_bar) * (1 : ℝ) ^ (-1 : ℝ) := by
  intro C N f G_C L_eff σg_eff σh_eff C_δ sigmaEff c₁ c₂ C_smooth C_mom η₁ η₂ η_bar η β
  let c₁' := 2 * 1 * 2 * 4 * σg_eff / ((1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)
  let C_mom' := Real.sqrt (c₁' * c₂)
  let η₁' := ((1 / 2 : ℝ) / (2 * C_mom' * ((1 : ℕ) : ℝ))) ^ (2 / 3 : ℝ)
  let η₂' := Real.sqrt ((1 / 2 : ℝ) / (C_smooth * ((1 : ℕ) : ℝ)))
  let η_bar' := min (1 / 2) (c₁' / c₂)
  let η' := min η₁' (min η₂' η_bar')
  let β' := c₂ * η' / c₁'
  have hc₁_eq : c₁' = c₁ := by dsimp [c₁', c₁]; rw [Nat.cast_one]
  have hCmom_eq : C_mom' = C_mom := by dsimp [C_mom', C_mom]; rw [hc₁_eq]
  have hη₁_eq : η₁' = η₁ := by dsimp [η₁', η₁]; rw [hCmom_eq, Nat.cast_one]
  have hη₂_eq : η₂' = η₂ := by dsimp [η₂', η₂]; rw [Nat.cast_one]
  have hηb_eq : η_bar' = η_bar := by dsimp [η_bar', η_bar]; rw [hc₁_eq]
  have hη_eq : η' = η := by dsimp [η', η]; rw [hη₁_eq, hη₂_eq, hηb_eq]
  have hβ_eq : β' = β := by dsimp [β', β]; rw [hη_eq, hc₁_eq]
  have hGC_bdd : BddAbove ((fun x : E2 ↦ dualNorm N (gradient f x)) '' C) := by
    refine ⟨1, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    dsimp [N, f]
    rw [gradient_half_norm_sq, dualNorm_normSeminorm]
    rwa [Metric.mem_closedBall, dist_zero_right] at hx
  have hGC_nn : 0 ≤ G_C := by
    have h0 : dualNorm N (gradient f 0) ∈ (fun x : E2 ↦ dualNorm N (gradient f x)) '' C :=
      ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩
    exact (dualNorm_nonneg (hasNormCompatibility_normSeminorm.bddAbove _)).trans
      (le_csSup hGC_bdd h0)
  have hLeff : 0 < L_eff := by dsimp [L_eff]; linarith
  have hσg_eff : 0 < σg_eff := by dsimp [σg_eff]; linarith
  have hσh_eff : 0 ≤ σh_eff := by dsimp [σh_eff]; linarith
  have hCδ : 0 < C_δ := by dsimp [C_δ]; rw [correctionConst_def]; positivity
  have hsig : 0 < sigmaEff := by
    dsimp [sigmaEff]; rw [effectiveHessSigmaSplit_def]; positivity
  have hc₁' : 0 < c₁' := by dsimp [c₁']; positivity
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  have hsm : 0 < C_smooth := by dsimp [C_smooth]; positivity
  have hCmom' : 0 < C_mom' := Real.sqrt_pos.2 (mul_pos hc₁' hc₂)
  have hη₁' : 0 < η₁' := Real.rpow_pos_of_pos (by positivity) _
  have hη₂' : 0 < η₂' := Real.sqrt_pos.2 (by positivity)
  have hηb' : 0 < η_bar' := lt_min (by norm_num) (div_pos hc₁' hc₂)
  have hη0' : 0 < η' := lt_min hη₁' (lt_min hη₂' hηb')
  have hη1' : η' < 1 := lt_of_le_of_lt
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (by norm_num)
  have hK : 0 < 1 / η' - 1 := sub_pos.2 (one_lt_one_div hη0' hη1')
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 1 (1 / η' - 1)) :=
    ProbabilityTheory.isProbabilityMeasureBeta zero_lt_one hK
  let P := Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.betaMeasure 1 (1 / η' - 1))
  let traj := ransombWitnessTraj (β := β') hη0' hη1'
  have hdiam : ∀ y ∈ C, ∀ z ∈ C, N (y - z) ≤ 2 := fun y hy z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hy hz
    change ‖y - z‖ ≤ 2
    exact (norm_sub_le y z).trans (by linarith)
  have hf_loc : HasLocalL0L1HessianBound N 1 1 f := by
    refine ⟨zero_le_one, zero_le_one, (hasGlobalHessianBound_half_norm_sq (E := E2)).2.1,
      fun x y _ ↦ ?_⟩
    have hgn : 0 ≤ dualNorm N (gradient f x) :=
      dualNorm_nonneg ((hasNormCompatibility_normSeminorm (E := E2)).bddAbove _)
    linarith [(hasGlobalHessianBound_half_norm_sq (E := E2)).2.2 y]
  have hnoise0 := zero_residual_affine_noise (P := P) (ℱ := coordFiltration) (N := N) (f := f)
    (s := traj.s) one_lt_two le_rfl one_lt_two le_rfl le_rfl
    (fun t ω ↦ by
      change traj.gBar (t + 1) ω - gradient f (traj.x (t + 1) ω) = 0
      dsimp [traj, ransombWitnessTraj]
      rw [gradient_half_norm_sq, sub_self])
    (fun t ω ↦ by
      change traj.hBar (t + 1) ω -
        fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω) = 0
      dsimp [traj, ransombWitnessTraj]
      rw [fderiv_gradient_half_norm_sq, ContinuousLinearMap.id_apply, sub_self])
  have hnoise : HasAffineHeavyTailedNoise P coordFiltration N f 2 2 1 1 1 1 1
      traj.s traj.x (fun t ω ↦ traj.v t ω - traj.x t ω) traj.gBar traj.hBar := by
    refine ⟨hnoise0.batch_pos, hnoise0.p_gt_one, hnoise0.p_le_two, hnoise0.q_gt_one,
      hnoise0.q_le_two, zero_le_one, zero_le_one, zero_le_one, zero_le_one,
      hnoise0.grad_unbiased, hnoise0.hess_unbiased, fun t ↦ ?_, fun t ↦ ?_⟩
    · filter_upwards [hnoise0.grad_moment t] with ω hω
      refine hω.trans ?_
      have hz : (0 : ℝ) ^ (2 : ℝ) = 0 := Real.zero_rpow two_ne_zero
      have hdn : 0 ≤ dualNorm N (gradient f (traj.x (t + 1) ω)) :=
        dualNorm_nonneg ((hasNormCompatibility_normSeminorm (E := E2)).bddAbove _)
      simp only [Nat.cast_one, Real.one_rpow, div_one, hz, zero_mul, add_zero, sub_self,
        Real.rpow_zero, one_mul]
      positivity
    · filter_upwards [hnoise0.hess_moment t] with ω hω
      refine hω.trans ?_
      have hz : (0 : ℝ) ^ (2 : ℝ) = 0 := Real.zero_rpow two_ne_zero
      have hdn : 0 ≤ dualNorm N (gradient f (traj.x (t + 1) ω)) :=
        dualNorm_nonneg ((hasNormCompatibility_normSeminorm (E := E2)).bddAbove _)
      have hnq : 0 ≤ N (traj.v t ω - traj.x t ω) ^ (2 : ℝ) :=
        Real.rpow_nonneg (apply_nonneg N _) 2
      simp only [Nat.cast_one, Real.one_rpow, div_one, hz, zero_mul, add_zero, sub_self,
        Real.rpow_zero, one_mul]
      positivity
  have hΔ : ∫ ω, f (traj.x 0 ω) ∂P - 0 ≤ (1 / 2 : ℝ) := by
    have hx0 : ∀ ω, f (traj.x 0 ω) = (1 / 2 : ℝ) := fun ω ↦ by
      dsimp [f]
      rw [ransombWitnessTraj_x_zero]
      have hnorm : ‖(WithLp.toLp 2 ![1, 0] : E2)‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
      rw [hnorm]; norm_num
    simp_rw [hx0, integral_const, probReal_univ, one_smul, sub_zero, le_rfl]
  have hm0 : ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P = 0 := by
    have he0 : ∀ ω, traj.m 0 ω - gradient f (traj.x 0 ω) = 0 := fun ω ↦ by
      rw [ransombWitnessTraj_m_zero, ransombWitnessTraj_x_zero, gradient_half_norm_sq, sub_self]
    simp_rw [he0, norm_zero, integral_zero]
  have hm0_le :
      (2 * 1 * 2 * ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) / ((1 : ℕ) * β') ≤
        (1 / 2 : ℝ) / ((1 : ℕ) * η') := by
    rw [hm0, mul_zero, zero_div]
    exact div_nonneg (by norm_num) (mul_nonneg (by positivity) hη0'.le)
  have hwit := ransomb_witness_integrable (β := β') hη0' hη1' one_lt_two le_rfl one_lt_two le_rfl
  have hconv := ransomb_trajectory_convergence_finite_variance (P := P) (ℱ := coordFiltration)
    (isCompact_closedBall 0 1) (convex_closedBall 0 1) (fun x hx ↦ norm_eq_zero.1 hx)
    (hasNormCompatibility_normSeminorm (E := E2)) (by norm_num : (0 : ℝ) < 1 / 2)
    zero_lt_one (by norm_num : (0 : ℝ) < 2) zero_lt_one zero_le_one zero_le_one zero_le_one
    le_rfl le_rfl hdiam (fun x ↦ by positivity) hf_loc
    traj hnoise hΔ hm0_le (hwit.2.1 0)
    (fun t ↦ hwit.2.2.2.2.2.2.2.2.2.1 t) (fun t ↦ hwit.2.2.2.2.2.2.2.2.2.2.2 t)
  rw [← hβ_eq, ← hη_eq]
  refine ⟨P, inferInstance, coordFiltration, traj, convex_closedBall 0 1, isCompact_closedBall 0 1,
    hdiam, fun x ↦ by positivity, hasNormCompatibility_normSeminorm, hf_loc, hnoise,
    fun ω hzero ↦ ?_, ?_⟩
  · have h0 : (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)).ofLp 0 = (0 : E2).ofLp 0 :=
      congr_arg (fun z : E2 ↦ z.ofLp 0) hzero
    simp at h0
  · rw [← hCmom_eq, ← hηb_eq]
    dsimp only [C, N, f, G_C, L_eff, σg_eff, σh_eff, C_δ, sigmaEff, c₁', c₂, C_smooth, C_mom',
      η₁', η₂', η_bar', η', β']
    simp only [Nat.cast_one] at hconv ⊢
    exact hconv

end EndToEndWitnesses

end Papers.arxiv_2602_06824

