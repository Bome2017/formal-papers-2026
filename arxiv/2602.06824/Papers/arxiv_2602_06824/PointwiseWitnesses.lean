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

public import Papers.arxiv_2602_06824.Witnesses
public import Papers.arxiv_2602_06824.PointwiseConvergence
public import Papers.arxiv_2602_06824.MainConvergence
public import Papers.arxiv_2602_06824.ConstrainedPointwiseConvergence

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Pointwise `(L₀, L₁)`, Main-Text, Complexity, and Restart Non-Vacuity Witnesses

Unconditional joint-hypothesis witnesses on `Measure.infinitePi` over `EuclideanSpace ℝ (Fin 2)`
(`N = normSeminorm ℝ _`, `T ≥ 1`, `B ≥ 1`, `Δ₀ > 0`, `e₀ > 0`, `σg > 0`, `σh > 0` where allowed):
`expCoshObj x = exp(x₀) + exp(-x₀)` (`L₁ = 1 > 0`) witnesses `ransome_pointwise_convergence_*`
and `ransomb_pointwise_convergence_master`; quadratic objectives witness `ransome_main_*`,
`ransome_oracle_complexity`, `ransomb_main_convergence`, and `ransome_restart_convergence`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_06824

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal RealInnerProductSpace Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev PExp : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.expMeasure (1 : ℝ))
private abbrev PBeta (η : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.betaMeasure 1 (1 / η - 1))

/-! ### 1. Unbounded-Hessian `(L₀, L₁)` objective `exp(x₀) + exp(-x₀)` -/

section ExpCoshObjective

/-- Canonical non-zero initialization `(1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def expCoshInit : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

/-- Definitional unfolding of `expCoshInit`. -/
theorem expCoshInit_def : (expCoshInit : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![1, 0] := rfl

/-- `expCoshInit` is nonzero. -/
theorem expCoshInit_ne_zero : expCoshInit ≠ 0 := fun hzero ↦ by
  have h0 : expCoshInit.ofLp 0 = (0 : E2).ofLp 0 := congr_arg (fun z : E2 ↦ z.ofLp 0) hzero
  simp [expCoshInit_def] at h0

/-- Euclidean norm of `expCoshInit` equals `1`. -/
theorem norm_expCoshInit : ‖expCoshInit‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [expCoshInit_def]

/-- Unbounded-Hessian `(L₀, L₁)` test objective `f(x) = exp(x₀) + exp(-x₀)`. -/
@[expose] def expCoshObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.exp (x 0) + Real.exp (-(x 0))

/-- Definitional unfolding of `expCoshObj`. -/
theorem expCoshObj_def :
    expCoshObj = fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 0) + Real.exp (-(x 0)) := rfl

private lemma inner_expCoshInit (x : E2) : inner ℝ expCoshInit x = x 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [expCoshInit_def]

private lemma hasGradientAt_expCoshObj (x : E2) :
    HasGradientAt expCoshObj ((Real.exp (x 0) - Real.exp (-(x 0))) • expCoshInit) x := by
  have hcoord := (innerSL ℝ expCoshInit).hasFDerivAt (x := x)
  have hsum := ((Real.hasDerivAt_exp (innerSL ℝ expCoshInit x)).comp_hasFDerivAt x hcoord).add
    ((Real.hasDerivAt_exp ((-⇑(innerSL ℝ expCoshInit)) x)).comp_hasFDerivAt x hcoord.neg)
  rw [show (Real.exp ∘ ⇑(innerSL ℝ expCoshInit) + Real.exp ∘ (-⇑(innerSL ℝ expCoshInit))) =
      expCoshObj from funext fun y ↦ by simp [expCoshObj, inner_expCoshInit]] at hsum
  exact hasGradientAt_iff_hasFDerivAt.2 (hsum.congr_fderiv (by
    ext v; simp [inner_expCoshInit, sub_eq_add_neg, add_mul]))

/-- Exact gradient of `expCoshObj`. -/
theorem gradient_expCoshObj (x : EuclideanSpace ℝ (Fin 2)) :
    gradient expCoshObj x = (Real.exp (x 0) - Real.exp (-(x 0))) • expCoshInit :=
  (hasGradientAt_expCoshObj x).gradient

/-- Exact Fréchet derivative of `gradient expCoshObj`. -/
theorem fderiv_gradient_expCoshObj (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (gradient expCoshObj) x =
      (Real.exp (x 0) + Real.exp (-(x 0))) • ((innerSL ℝ expCoshInit).smulRight expCoshInit) := by
  have hcoord := (innerSL ℝ expCoshInit).hasFDerivAt (x := x)
  have hscal := ((Real.hasDerivAt_exp (innerSL ℝ expCoshInit x)).comp_hasFDerivAt x hcoord).sub
    ((Real.hasDerivAt_exp ((-⇑(innerSL ℝ expCoshInit)) x)).comp_hasFDerivAt x hcoord.neg)
  rw [show (Real.exp ∘ ⇑(innerSL ℝ expCoshInit) - Real.exp ∘ (-⇑(innerSL ℝ expCoshInit))) =
      fun y : E2 ↦ Real.exp (y 0) - Real.exp (-(y 0)) from
    funext fun y ↦ by simp [inner_expCoshInit]] at hscal
  have hsmul := hscal.smul_const expCoshInit
  rw [show (fun z : E2 ↦ (Real.exp (z 0) - Real.exp (-(z 0))) • expCoshInit) =
      gradient expCoshObj from funext fun z ↦ (gradient_expCoshObj z).symm] at hsmul
  rw [hsmul.fderiv]; ext v
  simp [inner_expCoshInit, ContinuousLinearMap.smulRight_apply, sub_neg_eq_add, add_smul]; ring

/-- `expCoshObj` is globally bounded below by `2`. -/
theorem isWellDefinedObjective_expCoshObj : IsWellDefinedObjective expCoshObj 2 := fun x ↦ by
  have ha : 0 < Real.exp (x 0) := Real.exp_pos _
  have hsq : 0 ≤ (Real.exp (x 0) - 1) ^ 2 := sq_nonneg _
  dsimp [expCoshObj]; rw [Real.exp_neg]
  exact le_of_mul_le_mul_right (by rw [add_mul, inv_mul_cancel₀ ha.ne']; nlinarith) ha

/-- `expCoshObj` satisfies `HasPointwiseL0L1HessianBound` with `L₀ = 2` and `L₁ = 1 > 0`. -/
theorem hasPointwiseL0L1HessianBound_expCoshObj :
    HasPointwiseL0L1HessianBound (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) 2 1 expCoshObj := by
  refine ⟨by norm_num, zero_le_one, ?_, fun x ↦ ?_⟩
  · have hlin := (innerSL ℝ expCoshInit).contDiff (𝕜 := ℝ) (n := 2)
    rw [show expCoshObj = fun z : E2 ↦
        Real.exp (inner ℝ expCoshInit z) + Real.exp (-(inner ℝ expCoshInit z)) from
      funext fun z ↦ by simp [expCoshObj, inner_expCoshInit]]
    exact (Real.contDiff_exp.comp hlin).add (Real.contDiff_exp.comp hlin.neg)
  · rw [dualNorm_normSeminorm, gradient_expCoshObj, norm_smul, Real.norm_eq_abs, norm_expCoshInit,
      mul_one, fderiv_gradient_expCoshObj, geomOpNorm_def]
    have hcs : sSup {r : ℝ | ∃ u v : E2, normSeminorm ℝ E2 u ≤ 1 ∧ normSeminorm ℝ E2 v ≤ 1 ∧
        r = inner ℝ ((Real.exp (x 0) + Real.exp (-(x 0))) •
          ((innerSL ℝ expCoshInit).smulRight expCoshInit) u) v} ≤
        Real.exp (x 0) + Real.exp (-(x 0)) := by
      refine csSup_le ⟨0, 0, 0, by simp, by simp, by simp⟩ ?_
      rintro r ⟨u, v, hu, hv, rfl⟩
      have hbd : ∀ w : E2, normSeminorm ℝ E2 w ≤ 1 → |inner ℝ expCoshInit w| ≤ 1 := fun w hw ↦
        (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul norm_expCoshInit.le hw (norm_nonneg w) zero_le_one).trans_eq (one_mul _))
      have hprod : inner ℝ expCoshInit u * inner ℝ expCoshInit v ≤ 1 :=
        ((le_abs_self _).trans_eq (abs_mul _ _)).trans
          ((mul_le_mul (hbd u hu) (hbd v hv) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
      rw [show inner ℝ ((Real.exp (x 0) + Real.exp (-(x 0))) •
          ((innerSL ℝ expCoshInit).smulRight expCoshInit) u) v =
          (Real.exp (x 0) + Real.exp (-(x 0))) *
            (inner ℝ expCoshInit u * inner ℝ expCoshInit v) by
        simp [inner_smul_left, real_inner_comm]]
      exact mul_le_of_le_one_right (by positivity) hprod
    refine hcs.trans ?_; rw [Real.exp_neg, one_mul]
    set a : ℝ := Real.exp (x 0); have ha : 0 < a := Real.exp_pos _
    rcases le_total 1 a with ha1 | ha1
    · rw [abs_of_nonneg (sub_nonneg.2 ((inv_le_one_of_one_le₀ ha1).trans ha1))]
      linarith [inv_le_one_of_one_le₀ ha1]
    · rw [abs_of_nonpos (sub_nonpos.2 (ha1.trans ((one_le_inv₀ ha).2 ha1)))]
      linarith [(one_le_inv₀ ha).2 ha1]

/-- `expCoshObj` does not satisfy `HasGlobalHessianBound` for any `L : ℝ`. -/
theorem not_hasGlobalHessianBound_expCoshObj (L : ℝ) :
    ¬ HasGlobalHessianBound (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) L expCoshObj := by
  intro hL; set t : ℝ := max L 0 + 1; let x : E2 := t • expCoshInit
  have hge : Real.exp (x 0) + Real.exp (-(x 0)) ≤
      geomOpNorm (normSeminorm ℝ E2) (fderiv ℝ (gradient expCoshObj) x) := by
    refine le_csSup ((hasNormCompatibility_normSeminorm (E := E2)).bddAbove_geomOpNormSet
      (fun z hz ↦ norm_eq_zero.1 hz) _) ⟨expCoshInit, expCoshInit,
        norm_expCoshInit.le, norm_expCoshInit.le, ?_⟩
    rw [fderiv_gradient_expCoshObj]
    simp [ContinuousLinearMap.smulRight_apply, norm_expCoshInit, inner_smul_left]
  have hx0 : x 0 = t := by simp [x, expCoshInit_def]
  linarith [hL.2.2 x, hx0 ▸ hge, lt_of_le_of_lt (le_max_left L 0) (lt_add_one _),
    Real.add_one_le_exp t, Real.exp_pos (-t)]

private lemma expCosh_gap_pos : 0 < expCoshObj expCoshInit - 2 := by
  dsimp [expCoshObj]; rw [show expCoshInit 0 = 1 by simp [expCoshInit_def]]
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0), Real.exp_pos (-1)]

private lemma expCosh_int_gap_pos {P : Measure (ℕ → ℝ)} [IsProbabilityMeasure P] :
    0 < ∫ _, expCoshObj expCoshInit ∂P - 2 := by
  rw [integral_const, probReal_univ, one_smul]; exact expCosh_gap_pos

private lemma expCosh_int_err_pos {P : Measure (ℕ → ℝ)} [IsProbabilityMeasure P] :
    0 < ∫ _, ‖(0 : E2) - gradient expCoshObj expCoshInit‖ ∂P := by
  rw [integral_const, probReal_univ, one_smul, zero_sub, norm_neg, gradient_expCoshObj,
    norm_smul, Real.norm_eq_abs, norm_expCoshInit, mul_one,
    show expCoshInit 0 = 1 by simp [expCoshInit_def]]
  exact abs_pos.2 (sub_ne_zero.2 (by
    linarith [Real.one_lt_exp_iff.2 zero_lt_one,
      Real.exp_lt_one_iff.2 (by norm_num : (-1 : ℝ) < 0)]))

private lemma expCosh_grad_closedBall_le {x : E2} (hx : x ∈ Metric.closedBall (0 : E2) 1) :
    dualNorm (normSeminorm ℝ E2) (gradient expCoshObj x) ≤ 3 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rw [dualNorm_normSeminorm, gradient_expCoshObj, norm_smul, Real.norm_eq_abs, norm_expCoshInit,
    mul_one]
  have hx0 : |x 0| ≤ 1 := (inner_expCoshInit x ▸ abs_real_inner_le_norm expCoshInit x).trans
    ((mul_le_mul norm_expCoshInit.le hx (norm_nonneg x) zero_le_one).trans_eq (one_mul _))
  rw [abs_le] at hx0
  have he1 : Real.exp (x 0) ≤ Real.exp 1 := Real.exp_le_exp.2 hx0.2
  have he2 : Real.exp (-(x 0)) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
  rw [abs_le]; constructor <;>
    linarith [Real.exp_pos (x 0), Real.exp_pos (-(x 0)), Real.exp_one_lt_d9]

end ExpCoshObjective

/-! ### 2. Generalized exact-oracle trajectories on `Measure.infinitePi` -/

section GeneralTrajectories

private lemma isProb_PExp : IsProbabilityMeasure PExp :=
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one; inferInstance

private lemma isProb_beta_step {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    IsProbabilityMeasure (ProbabilityTheory.betaMeasure 1 (1 / η - 1)) :=
  ProbabilityTheory.isProbabilityMeasureBeta zero_lt_one (sub_pos.2 (one_lt_one_div hη0 hη1))

private lemma isProb_PBeta {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) : IsProbabilityMeasure (PBeta η) :=
  have := isProb_beta_step hη0 hη1; inferInstance

private lemma continuous_hess_apply {f : E2 → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fun p : E2 × E2 ↦ fderiv ℝ (gradient f) p.1 p.2) :=
  ((continuous_hess_two hf).comp continuous_fst).clm_apply continuous_snd

private lemma integrable_zero_rpow {P : Measure (ℕ → ℝ)} {g : (ℕ → ℝ) → E2} {r : ℝ}
    (hr : r ≠ 0) (hg : ∀ ω, g ω = 0) : Integrable (fun ω ↦ ‖g ω‖ ^ r) P := by
  rw [show (fun ω ↦ ‖g ω‖ ^ r) = 0 from funext fun ω ↦ by
    simp only [hg ω, norm_zero, Real.zero_rpow hr]; rfl]
  exact integrable_zero _ _ P

private lemma affine_noise_of_exact {P : Measure (ℕ → ℝ)}
    {f : E2 → ℝ} {s : ℕ → (ℕ → ℝ) → ℝ} {x d gBar hBar : ℕ → (ℕ → ℝ) → E2}
    {p q σg αg σh αh : ℝ} {B : ℕ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hσg : 0 ≤ σg) (hαg : 0 ≤ αg) (hσh : 0 ≤ σh) (hαh : 0 ≤ αh) (hB : 1 ≤ B)
    (hg : ∀ t ω, gBar (t + 1) ω - gradient f (x (t + 1) ω) = 0)
    (hh : ∀ t ω, hBar (t + 1) ω - fderiv ℝ (gradient f) (x (t + 1) ω) (d t ω) = 0) :
    HasAffineHeavyTailedNoise P coordFiltration (normSeminorm ℝ E2) f p q σg αg σh αh B
      s x d gBar hBar := by
  have hp0 : 0 < p := zero_lt_one.trans hp1; have hq0 : 0 < q := zero_lt_one.trans hq1
  have h0 := zero_residual_affine_noise (P := P) (ℱ := coordFiltration)
    (N := normSeminorm ℝ E2) (f := f) (s := s) (x := x) (d := d) (gBar := gBar) (hBar := hBar)
    hp1 hp2 hq1 hq2 hB hg hh
  refine ⟨hB, hp1, hp2, hq1, hq2, hσg, hαg, hσh, hαh, h0.grad_unbiased, h0.hess_unbiased,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · filter_upwards [h0.grad_moment t] with ω hω
    have := dualNorm_nonneg (hasNormCompatibility_normSeminorm.bddAbove (gradient f (x (t + 1) ω)))
    refine hω.trans ?_; simp only [Real.zero_rpow hp0.ne', zero_mul, add_zero, mul_zero]; positivity
  · filter_upwards [h0.hess_moment t] with ω hω
    have := dualNorm_nonneg (hasNormCompatibility_normSeminorm.bddAbove (gradient f (x (t + 1) ω)))
    have := Real.rpow_nonneg (apply_nonneg (normSeminorm ℝ E2) (d t ω)) q
    refine hω.trans ?_; simp only [Real.zero_rpow hq0.ne', zero_mul, add_zero, mul_zero]; positivity

private def rgState (f : E2 → ℝ) (x₀ m₀ : E2) (η : ℕ → ℝ) (β : ℝ) : ℕ → (ℕ → ℝ) → E2 × E2
  | 0, _ => (x₀, m₀)
  | t + 1, ω =>
    let prev := rgState f x₀ m₀ η β t ω; let dt := l2BallLmo 1 prev.2
    let xNext := prev.1 + (η t * ω t) • dt
    (xNext, (1 - β) • (prev.2 + η t • fderiv ℝ (gradient f) xNext dt) + β • gradient f xNext)

private lemma measurable_rgState {f : E2 → ℝ} (hf : ContDiff ℝ 2 f)
    (x₀ m₀ : E2) (η : ℕ → ℝ) (β : ℝ) (t : ℕ) :
    Measurable[coordFiltration t] (rgState f x₀ m₀ η β t) := by
  induction t with
  | zero => simp only [rgState]; exact measurable_const
  | succ k ih =>
    have ih' := ih.mono (coordFiltration.mono (Nat.le_succ k)) le_rfl
    have hdt := (measurable_l2BallLmo (E := E2) 1).comp (measurable_snd.comp ih')
    have hst := (coordFiltration_measurable_eval (t := k + 1) (Nat.lt_succ_self k)).const_mul (η k)
    have hx := (measurable_fst.comp ih').add (hst.smul hdt)
    exact hx.prodMk ((((measurable_snd.comp ih').add (((continuous_hess_apply hf).measurable.comp
      (hx.prodMk hdt)).const_smul (η k))).const_smul (1 - β)).add
      (((continuous_grad_two hf).measurable.comp hx).const_smul β))

private def ransomeGeneralTraj {f : E2 → ℝ} (hf : ContDiff ℝ 2 f) (x₀ m₀ : E2)
    (η : ℕ → ℝ) (β : ℝ) (hη : ∀ t, 0 < η t) :
    RanSomeTrajectory PExp coordFiltration (normSeminorm ℝ E2) 1 η β where
  x t ω := (rgState f x₀ m₀ η β t ω).1
  m t ω := (rgState f x₀ m₀ η β t ω).2
  d t ω := l2BallLmo 1 (rgState f x₀ m₀ η β t ω).2
  s t ω := η t * ω t
  gBar t ω := gradient f (rgState f x₀ m₀ η β t ω).1
  hBar t ω :=
    fderiv ℝ (gradient f) (rgState f x₀ m₀ η β t ω).1 (l2BallLmo 1 (rgState f x₀ m₀ η β (t -
      1) ω).2)
  x_adapted t := (measurable_fst.comp (measurable_rgState hf x₀ m₀ η β t)).stronglyMeasurable
  m_adapted t := (measurable_snd.comp (measurable_rgState hf x₀ m₀ η β t)).stronglyMeasurable
  d_adapted t := ((measurable_l2BallLmo (E := E2) 1).comp
    (measurable_snd.comp (measurable_rgState hf x₀ m₀ η β t))).stronglyMeasurable
  s_adapted t := (coordFiltration_measurable_eval (Nat.lt_succ_self t)).const_mul (η t)
  gBar_adapted t := ((continuous_grad_two hf).measurable.comp
    (measurable_fst.comp (measurable_rgState hf x₀ m₀ η β (t + 1)))).stronglyMeasurable
  hBar_adapted t := ((continuous_hess_apply hf).measurable.comp
    ((measurable_fst.comp (measurable_rgState hf x₀ m₀ η β (t + 1))).prodMk
      (((measurable_l2BallLmo (E := E2) 1).comp (measurable_snd.comp
        (measurable_rgState hf x₀ m₀ η β t))).mono
          (coordFiltration.mono (Nat.le_succ t)) le_rfl))).stronglyMeasurable
  lmo_spec t ω := isBallLmo_l2BallLmo zero_le_one (rgState f x₀ m₀ η β t ω).2
  step_law t := by
    have := ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
    have heval := (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ ProbabilityTheory.expMeasure (1 : ℝ)) t).hasLaw
    refine ⟨(measurable_const.mul (measurable_pi_apply t)).aemeasurable, ?_⟩
    rw [show (fun ω : ℕ → ℝ ↦ η t * ω t) = (η t * ·) ∘ Function.eval t from rfl,
      ← Measure.map_map (measurable_const_mul (η t)) (measurable_pi_apply t),
      heval.map_eq, TauCeti.Probability.expMeasure_map_const_mul (hη t)]
  step_indep t := by
    have := ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
    exact ProbabilityTheory.indep_of_indep_of_le_left (coordFiltration_indep_eval t)
      ((comap_measurable (fun ω : ℕ → ℝ ↦ ω t)).const_mul (η t)).comap_le
  x_step _ _ := rfl
  m_step _ _ := rfl

private lemma ransomeGeneralTraj_exact {f : E2 → ℝ} (hf : ContDiff ℝ 2 f) (x₀ m₀ : E2)
    (η : ℕ → ℝ) (β : ℝ) (hη : ∀ t, 0 < η t) (p q σg αg σh αh : ℝ) (B : ℕ)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hσg : 0 ≤ σg) (hαg : 0 ≤ αg) (hσh : 0 ≤ σh) (hαh : 0 ≤ αh) (hB : 1 ≤ B) :
    let traj := ransomeGeneralTraj hf x₀ m₀ η β hη
    HasAffineHeavyTailedNoise PExp coordFiltration (normSeminorm ℝ E2) f p q σg αg σh αh B
      traj.s traj.x traj.d traj.gBar traj.hBar ∧
    RanSomeOracleIntegrable PExp coordFiltration (normSeminorm ℝ E2) 1 η β traj f p q := by
  have := isProb_PExp
  refine ⟨affine_noise_of_exact hp1 hp2 hq1 hq2 hσg hαg hσh hαh hB
    (fun _ _ ↦ sub_self _) (fun _ _ ↦ sub_self _),
    by change Integrable (fun _ ↦ f x₀) PExp; exact integrable_const _,
    by change Integrable (fun _ ↦ ‖m₀‖) PExp; exact integrable_const _,
    by change Integrable (fun _ ↦ dualNorm (normSeminorm ℝ E2) (gradient f x₀)) PExp
       exact integrable_const _,
    fun t ↦ integrable_zero_rpow (zero_lt_one.trans hp1).ne' fun _ ↦ sub_self _,
    fun t ↦ integrable_zero_rpow (zero_lt_one.trans hq1).ne' fun _ ↦ by
      dsimp only [ransomeGeneralTraj]; rw [Nat.add_sub_cancel, sub_self]⟩

private lemma isSetLmo_closedBall_l2 {m : E2} :
    IsSetLmo (Metric.closedBall (0 : E2) 1) m (l2BallLmo 1 m) := by
  have hlmo := isBallLmo_l2BallLmo zero_le_one m
  have hiff := (isBallLmo_iff_argmin (fun x hx ↦ norm_eq_zero.mp hx) zero_le_one
    ((hasNormCompatibility_normSeminorm (E := E2)).bddAbove m)).mp hlmo
  exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hlmo.1,
    fun z hz ↦ hiff.2 z (by rw [Metric.mem_closedBall, dist_zero_right] at hz; exact hz)⟩

private lemma closedBall_diam_le_two :
    ∀ x ∈ Metric.closedBall (0 : E2) 1, ∀ y ∈ Metric.closedBall (0 : E2) 1,
      normSeminorm ℝ E2 (x - y) ≤ 2 := fun x hx y hy ↦ by
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  change ‖x - y‖ ≤ 2; exact (norm_sub_le x y).trans (by linarith)

private def rbgState (f : E2 → ℝ) (x₀ m₀ : E2) (η β : ℝ) : ℕ → (ℕ → ℝ) → E2 × E2
  | 0, _ => (x₀, m₀)
  | t + 1, ω =>
    let prev := rbgState f x₀ m₀ η β t ω; let vt := l2BallLmo 1 prev.2
    let xNext := prev.1 + ω t • (vt - prev.1)
    let hNext := fderiv ℝ (gradient f) xNext (vt - prev.1)
    (xNext, (1 - β) • (prev.2 + ((1 - ω t) / (1 / η - 1)) • hNext) + β • gradient f xNext)

private lemma measurable_rbgState {f : E2 → ℝ} (hf : ContDiff ℝ 2 f)
    (x₀ m₀ : E2) (η β : ℝ) (t : ℕ) :
    Measurable[coordFiltration t] (rbgState f x₀ m₀ η β t) := by
  induction t with
  | zero => simp only [rbgState]; exact measurable_const
  | succ k ih =>
    have ih' := ih.mono (coordFiltration.mono (Nat.le_succ k)) le_rfl
    have hxt := measurable_fst.comp ih'; have hmt := measurable_snd.comp ih'
    have hdir := ((measurable_l2BallLmo (E := E2) 1).comp hmt).sub hxt
    have hst := coordFiltration_measurable_eval (t := k + 1) (Nat.lt_succ_self k)
    have hw := ((measurable_const (a := (1 : ℝ))).sub hst).div_const (1 / η - 1)
    have hx := hxt.add (hst.smul hdir)
    exact hx.prodMk (((hmt.add (hw.smul ((continuous_hess_apply hf).measurable.comp
      (hx.prodMk hdir)))).const_smul (1 - β)).add
      (((continuous_grad_two hf).measurable.comp hx).const_smul β))

private def ransombGeneralTraj {f : E2 → ℝ} (hf : ContDiff ℝ 2 f) (x₀ m₀ : E2)
    (hx₀ : x₀ ∈ Metric.closedBall (0 : E2) 1) {η β : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    RanSombTrajectory (PBeta η) coordFiltration (Metric.closedBall (0 : E2) 1) (fun _ ↦ η) β where
  x t ω := (rbgState f x₀ m₀ η β t ω).1
  m t ω := (rbgState f x₀ m₀ η β t ω).2
  v t ω := l2BallLmo 1 (rbgState f x₀ m₀ η β t ω).2
  s t ω := ω t
  gBar t ω := gradient f (rbgState f x₀ m₀ η β t ω).1
  hBar t ω := fderiv ℝ (gradient f) (rbgState f x₀ m₀ η β t ω).1
    (l2BallLmo 1 (rbgState f x₀ m₀ η β (t - 1) ω).2 - (rbgState f x₀ m₀ η β (t - 1) ω).1)
  x_init _ := hx₀
  x_adapted t := (measurable_fst.comp (measurable_rbgState hf x₀ m₀ η β t)).stronglyMeasurable
  m_adapted t := (measurable_snd.comp (measurable_rbgState hf x₀ m₀ η β t)).stronglyMeasurable
  v_adapted t := ((measurable_l2BallLmo (E := E2) 1).comp
    (measurable_snd.comp (measurable_rbgState hf x₀ m₀ η β t))).stronglyMeasurable
  s_adapted t := coordFiltration_measurable_eval (Nat.lt_succ_self t)
  gBar_adapted t := ((continuous_grad_two hf).measurable.comp
    (measurable_fst.comp (measurable_rbgState hf x₀ m₀ η β (t + 1)))).stronglyMeasurable
  hBar_adapted t := by
    have hx := measurable_fst.comp (measurable_rbgState hf x₀ m₀ η β (t + 1))
    have hdir := ((measurable_l2BallLmo (E := E2) 1).comp (measurable_snd.comp
      (measurable_rbgState hf x₀ m₀ η β t))).sub
      (measurable_fst.comp (measurable_rbgState hf x₀ m₀ η β t))
    exact ((continuous_hess_apply hf).measurable.comp
      (hx.prodMk (hdir.mono (coordFiltration.mono (Nat.le_succ t)) le_rfl))).stronglyMeasurable
  lmo_spec _ _ := isSetLmo_closedBall_l2
  step_law t := have := isProb_beta_step hη0 hη1; (measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ ProbabilityTheory.betaMeasure 1 (1 / η - 1)) t).hasLaw
  step_indep t := have := isProb_beta_step hη0 hη1; coordFiltration_indep_eval t
  x_step _ _ := rfl
  m_step _ _ := rfl

private lemma ransombGeneralTraj_exact {f : E2 → ℝ} (hf : ContDiff ℝ 2 f) (x₀ m₀ : E2)
    (hx₀ : x₀ ∈ Metric.closedBall (0 : E2) 1) {η β : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (p q σg αg σh αh : ℝ) (B : ℕ) (hp1 : 1 < p) (hp2 : p ≤ 2) (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hσg : 0 ≤ σg) (hαg : 0 ≤ αg) (hσh : 0 ≤ σh) (hαh : 0 ≤ αh) (hB : 1 ≤ B) :
    let traj := ransombGeneralTraj hf x₀ m₀ hx₀ hη0 hη1 (β := β)
    HasAffineHeavyTailedNoise (PBeta η) coordFiltration (normSeminorm ℝ E2) f p q σg αg σh αh B
      traj.s traj.x (fun k ω ↦ traj.v k ω - traj.x k ω) traj.gBar traj.hBar ∧
    Integrable (fun ω ↦ ‖traj.m 0 ω‖) (PBeta η) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ ‖traj.gBar (t + 1) ω - gradient f (traj.x (t + 1) ω)‖ ^ p)
      (PBeta η)) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ ‖traj.hBar (t + 1) ω -
      fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ^ q) (PBeta η)) := by
  have := isProb_PBeta hη0 hη1
  refine ⟨affine_noise_of_exact hp1 hp2 hq1 hq2 hσg hαg hσh hαh hB
    (fun _ _ ↦ sub_self _) (fun _ _ ↦ sub_self _),
    by change Integrable (fun _ ↦ ‖m₀‖) (PBeta η); exact integrable_const _,
    fun t ↦ integrable_zero_rpow (zero_lt_one.trans hp1).ne' fun _ ↦ sub_self _,
    fun t ↦ integrable_zero_rpow (zero_lt_one.trans hq1).ne' fun _ ↦ by
      dsimp only [ransombGeneralTraj]; rw [Nat.add_sub_cancel, sub_self]⟩

end GeneralTrajectories

/-! ### 3. Unbounded-Hessian `(L₀, L₁)` (`L₁ > 0`) joint non-vacuity witnesses -/

section PointwiseL0L1Witnesses

private lemma convELambdaG_quarter {p : ℝ} (hp : 1 < p) :
    8 * 1 * convELambdaG p (1 / 64) 2 ≤ 1 / 4 := by
  rw [convELambdaG_def]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((p - 1) / p) :=
    Real.one_le_rpow one_le_two (div_nonneg (sub_nonneg.2 hp.le) (zero_lt_one.trans hp).le)
  have hdiv : 2 * (1 / 64 : ℝ) / ((2 : ℕ) : ℝ) ^ ((p - 1) / p) ≤ 1 / 32 := by
    norm_num; exact (div_le_self (by norm_num) h1).trans (by norm_num)
  linarith

private lemma steinTildeCB_quarter_pos_w {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) :
    0 < steinTildeCB q (1 / 4) := by
  rw [steinTildeCB_def]; have := Real.Gamma_pos_of_pos (by linarith : 0 < q + 1)
  have : 0 < 1 - q * (1 / 4 : ℝ) := by linarith
  positivity

private lemma steinTildeCA_quarter_pos_w {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) :
    0 < steinTildeCA q (1 / 4) 5 := by
  rw [steinTildeCA_def]; have := Real.Gamma_pos_of_pos (by linarith : 0 < q + 1)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < 2 * q + 1)
  have : 0 < 1 - q * (1 / 4 : ℝ) := by linarith
  positivity

private lemma tuning_eta_pos_aux {A K a b c d ηBar T : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d) (hηBar : 0 < ηBar) (hT : 0 < T) :
    0 < tuningEta A K a b c d ηBar T := by
  rw [tuningEta_def, tuningEtaStar_def, tuningZ_def]
  exact lt_min hηBar (lt_min (mul_pos (div_pos hb hc) (Real.rpow_pos_of_pos (by positivity) _))
    (Real.sqrt_pos.2 (div_pos ha (mul_pos (add_pos_of_pos_of_nonneg
      (mul_pos (Real.rpow_pos_of_pos zero_lt_two K) hc) hd) hT))))

private lemma expCosh_grad_q_const_int (q : ℝ) :
    Integrable (fun _ ↦ dualNorm (normSeminorm ℝ E2) (gradient expCoshObj expCoshInit) ^ q) PExp :=
  have := isProb_PExp; integrable_const _

/-- **Joint Non-Vacuity Witness for `ransome_pointwise_convergence_master`** (`L₁ = 1 > 0`). -/
theorem ransome_pointwise_master_nonvacuous :
    let L₀ : ℝ := 2; let L₁ : ℝ := 1; let fStar : ℝ := 2; let ρ : ℝ := 1
    let η : ℝ := 1 / 2048; let β : ℝ := 1 / 2; let p : ℝ := 2; let q : ℝ := 2
    let σg : ℝ := 1; let αg : ℝ := 1 / 64; let σh : ℝ := 1; let αh : ℝ := 1
    let B : ℕ := 2; let T : ℕ := 2
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (ℱ : Filtration ℕ inferInstance)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ) (N : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)))
      (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β),
      0 < L₁ ∧ (∀ L : ℝ, ¬ HasGlobalHessianBound N L f) ∧ IsWellDefinedObjective f fStar ∧
      HasNormCompatibility N 1 ∧ HasPointwiseL0L1HessianBound N L₀ L₁ f ∧
      HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
        traj.s traj.x traj.d traj.gBar traj.hBar ∧
      RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q ∧
      (0 < ∫ ω, f (traj.x 0 ω) ∂P - fStar) ∧
      (0 < ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) ∧ (∀ ω, traj.x 0 ω ≠ 0) ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P ≤
        4 * (∫ ω, f (traj.x 0 ω) ∂P - fStar) / (ρ * η * (T : ℝ)) +
          8 * 1 * (∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) * min 1 (1 / (β * (T : ℝ))) +
          8 * 1 * convESigmaG p σg B * β ^ ((p - 1) / p) +
          8 * 1 * convESigmaH 1 ρ L₀ σh q (1 / 4) 5 B * η * β ^ (-(1 / q)) +
          (16 / 3 : ℝ) * ρ * L₀ * η := by
  intro L₀ L₁ fStar ρ η β p q σg αg σh αh B T
  have := isProb_PExp; have hη : 0 < η := by dsimp [η]; norm_num
  let traj := ransomeGeneralTraj hasPointwiseL0L1HessianBound_expCoshObj.contDiff
    expCoshInit 0 (fun _ ↦ η) β (fun _ ↦ hη)
  obtain ⟨hnoise, hint⟩ := ransomeGeneralTraj_exact hasPointwiseL0L1HessianBound_expCoshObj.contDiff
    expCoshInit 0 (fun _ ↦ η) β (fun _ ↦ hη) p q σg αg σh αh B one_lt_two le_rfl one_lt_two
    le_rfl zero_le_one (by norm_num) zero_le_one zero_le_one (by omega)
  have habs_hess : 32 * 1 * convELambdaH 1 ρ L₁ αh q (1 / 4) B * η ≤ β := by
    have hcb : steinTildeCB 2 (1 / 4) = 48 := by
      rw [steinTildeCB_def, show (2 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num,
        Real.Gamma_nat_eq_factorial]; norm_num
    have h48 : (48 : ℝ) ^ (1 / 2 : ℝ) ≤ 7 :=
      Real.sqrt_eq_rpow 48 ▸ Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := (Real.rpow_le_rpow_of_exponent_le one_le_two
      (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
    have hdiv : (2 : ℝ) / (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 :=
      (div_le_self (by norm_num) (Real.one_le_rpow one_le_two (by norm_num))).trans (by norm_num)
    dsimp [ρ, L₁, αh, q, B, η, β]; rw [convELambdaH_def, pathAlpha_def, hcb]
    norm_num [Nat.cast_ofNat] at *; nlinarith [mul_le_mul h2 h48 (by positivity) (by norm_num)]
  exact ⟨PExp, inferInstance, coordFiltration, expCoshObj, normSeminorm ℝ E2, traj, zero_lt_one,
    not_hasGlobalHessianBound_expCoshObj, isWellDefinedObjective_expCoshObj,
    hasNormCompatibility_normSeminorm, hasPointwiseL0L1HessianBound_expCoshObj, hnoise, hint,
    expCosh_int_gap_pos, expCosh_int_err_pos, fun _ ↦ expCoshInit_ne_zero,
    ransome_pointwise_convergence_master (P := PExp) (ℱ := coordFiltration)
      (fun z hz ↦ norm_eq_zero.1 hz) hasNormCompatibility_normSeminorm zero_lt_one
      (by norm_num : (0 : ℝ) < 1 / 2) le_rfl hη (by dsimp [L₁, ρ, η]; norm_num)
      (by omega : 1 ≤ T) traj hasPointwiseL0L1HessianBound_expCoshObj
      isWellDefinedObjective_expCoshObj hnoise hint (Or.inr (expCosh_grad_q_const_int q))
      (convELambdaG_quarter one_lt_two) habs_hess⟩

/-- **Non-Vacuity Witness for `ransome_pointwise_convergence_tuned_q_le_p`** (`L₁ = 1 > 0`). -/
theorem ransome_pointwise_tuned_q_le_p_nonvacuous :
    let L₀ : ℝ := 2; let L₁ : ℝ := 1; let fStar : ℝ := 2; let ρ : ℝ := 1
    let Δ₀ : ℝ := expCoshObj expCoshInit - fStar; let p : ℝ := 2; let q : ℝ := 3 / 2
    let σg : ℝ := 1; let αg : ℝ := 1 / 64; let σh : ℝ := 1; let αh : ℝ := 1
    let ηBar : ℝ := 1 / 4; let B : ℕ := 2; let T : ℕ := 2
    let A := (p - 1) / p; let K := 1 / q; let D₀ := 2 * A + K; let a := 4 * Δ₀ / ρ
    let b := 8 * 1 * convESigmaG p σg B; let c := 8 * 1 * convESigmaH 1 ρ L₀ σh q (1 / 4) 5 B
    let d := (16 / 3 : ℝ) * ρ * L₀; let c₀ := 1 / (32 * 1 * convELambdaH 1 ρ L₁ αh q (1 / 4) B)
    let cβ := (a * c / b ^ 2) ^ (1 / D₀); let β := tuningBeta A K a b c (T : ℝ)
    let η := min (tuningEta A K a b c d ηBar (T : ℝ)) (c₀ * β)
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (ℱ : Filtration ℕ inferInstance)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ) (N : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)))
      (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β),
      0 < L₁ ∧ 0 < Δ₀ ∧ (∀ L : ℝ, ¬ HasGlobalHessianBound N L f) ∧
      IsWellDefinedObjective f fStar ∧ HasNormCompatibility N 1 ∧
      HasPointwiseL0L1HessianBound N L₀ L₁ f ∧ HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
        traj.s traj.x traj.d traj.gBar traj.hBar ∧
      RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q ∧
      (0 < ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) ∧ (∀ ω, traj.x 0 ω ≠ 0) ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P ≤
        (3 * (a ^ A * b ^ K * c ^ A) ^ (1 / D₀) + max (2 * a / c₀) (a / (c₀ * cβ))) *
          (T : ℝ) ^ (-(A / D₀)) +
          2 * Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / (T : ℝ)) + a / (ηBar * (T : ℝ)) +
          8 * 1 * (∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) * min 1 (1 / (β * (T : ℝ))) := by
  intro L₀ L₁ fStar ρ Δ₀ p q σg αg σh αh ηBar B T A K D₀ a b c d c₀ cβ β η
  have := isProb_PExp; have hΔ_pos : 0 < Δ₀ := expCosh_gap_pos
  have ha : 0 < a := by dsimp [a, ρ]; positivity
  have hb : 0 < b := by dsimp [b]; rw [convESigmaG_def]; dsimp [p, σg, B]; positivity
  have hc : 0 < c := by
    have := steinTildeCA_quarter_pos_w (q := q) (by dsimp [q]; norm_num) (by dsimp [q]; norm_num)
    have := steinTildeCB_quarter_pos_w (q := q) (by dsimp [q]; norm_num) (by dsimp [q]; norm_num)
    dsimp [c]; rw [convESigmaH_def, pathSigma_def]; dsimp [ρ, L₀, σh, q, B]; positivity
  have hc₀ : 0 < c₀ := by
    have := steinTildeCB_quarter_pos_w (q := q) (by dsimp [q]; norm_num) (by dsimp [q]; norm_num)
    dsimp [c₀]; rw [convELambdaH_def, pathAlpha_def]; dsimp [ρ, L₁, αh, q, B]; positivity
  have hβ_pos : 0 < β := by
    dsimp [β]; rw [tuningBeta_def, tuningZ_def]
    exact lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hη_pos : 0 < η := lt_min (tuning_eta_pos_aux ha hb hc (by dsimp [d, ρ, L₀]; norm_num)
    (by dsimp [ηBar]; norm_num) (by dsimp [T]; norm_num)) (mul_pos hc₀ hβ_pos)
  let traj := ransomeGeneralTraj hasPointwiseL0L1HessianBound_expCoshObj.contDiff
    expCoshInit 0 (fun _ ↦ η) β (fun _ ↦ hη_pos)
  obtain ⟨hnoise, hint⟩ := ransomeGeneralTraj_exact hasPointwiseL0L1HessianBound_expCoshObj.contDiff
    expCoshInit 0 (fun _ ↦ η) β (fun _ ↦ hη_pos) p q σg αg σh αh B (by dsimp [p]; norm_num)
    (by dsimp [p]; norm_num) (by dsimp [q]; norm_num) (by dsimp [q]; norm_num) zero_le_one
    (by norm_num) zero_le_one zero_le_one (by omega)
  have hΔ : ∫ ω, expCoshObj (traj.x 0 ω) ∂PExp - fStar ≤ Δ₀ := by
    rw [show (fun ω ↦ expCoshObj (traj.x 0 ω)) = fun _ ↦ expCoshObj expCoshInit from rfl,
      integral_const, probReal_univ, one_smul]
  exact ⟨PExp, inferInstance, coordFiltration, expCoshObj, normSeminorm ℝ E2, traj, zero_lt_one,
    hΔ_pos, not_hasGlobalHessianBound_expCoshObj, isWellDefinedObjective_expCoshObj,
    hasNormCompatibility_normSeminorm, hasPointwiseL0L1HessianBound_expCoshObj, hnoise, hint,
    expCosh_int_err_pos, fun _ ↦ expCoshInit_ne_zero,
    ransome_pointwise_convergence_tuned_q_le_p (P := PExp) (ℱ := coordFiltration)
      (fun z hz ↦ norm_eq_zero.1 hz) (L₀ := L₀) (L₁ := L₁) (ρ := ρ) (Δ₀ := Δ₀) (p := p) (q := q)
      (σg := σg) (αg := αg) (σh := σh) (αh := αh) (ηBar := ηBar) (B := B) (T := T)
      hasNormCompatibility_normSeminorm zero_lt_one hΔ_pos zero_lt_one zero_le_one
      (Or.inl (by dsimp [L₀]; norm_num)) (Or.inl (by dsimp [L₁]; norm_num))
      (by dsimp [ηBar]; norm_num) (by dsimp [L₁, ρ, ηBar]; norm_num) (by dsimp [p]; norm_num)
      (by dsimp [q]; norm_num) (by dsimp [p, q]; norm_num) (by dsimp [q]; norm_num) (by omega)
      (by omega) (convELambdaG_quarter (by dsimp [p]; norm_num))
      hasPointwiseL0L1HessianBound_expCoshObj isWellDefinedObjective_expCoshObj traj hnoise hΔ
      hint (Or.inr (expCosh_grad_q_const_int q))⟩

/-- **Non-Vacuity Witness for `ransome_pointwise_convergence_tuned_q_gt_p`** (`L₁ = 1 > 0`). -/
theorem ransome_pointwise_tuned_q_gt_p_nonvacuous :
    let L₀ : ℝ := 2; let L₁ : ℝ := 1; let fStar : ℝ := 2; let ρ : ℝ := 1
    let Δ₀ : ℝ := expCoshObj expCoshInit - fStar; let p : ℝ := 3 / 2; let q : ℝ := 2
    let σg : ℝ := 1; let αg : ℝ := 1 / 64; let σh : ℝ := 1; let αh : ℝ := 1
    let ηBar : ℝ := 1 / 4; let B : ℕ := 2; let T : ℕ := 2
    let A := (p - 1) / p; let a := 4 * Δ₀ / ρ; let b := 8 * 1 * convESigmaG p σg B
    let c := 8 * 1 * convESigmaH 1 ρ L₀ σh q (1 / 4) 5 B; let d := (16 / 3 : ℝ) * ρ * L₀
    let c₀ := 1 / (32 * 1 * convELambdaH 1 ρ L₁ αh q (1 / 4) B)
    let β := min (1 / 2) (min (ηBar / c₀) ((a / (b * c₀ * (T : ℝ))) ^ (1 / (1 + A))))
    let η := c₀ * β; let C_rate := 2 * (a / c₀) ^ (A / (1 + A)) * b ^ (1 / (1 + A)) +
      2 * a / c₀ + a / ηBar + (c + d) * c₀ * (a / (b * c₀)) ^ (A / (1 + A))
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (ℱ : Filtration ℕ inferInstance)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ) (N : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)))
      (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β),
      0 < L₁ ∧ 0 < Δ₀ ∧ (∀ L : ℝ, ¬ HasGlobalHessianBound N L f) ∧
      IsWellDefinedObjective f fStar ∧ HasNormCompatibility N 1 ∧
      HasPointwiseL0L1HessianBound N L₀ L₁ f ∧ HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
        traj.s traj.x traj.d traj.gBar traj.hBar ∧
      RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q ∧
      (0 < ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) ∧ (∀ ω, traj.x 0 ω ≠ 0) ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P ≤
        C_rate * (T : ℝ) ^ (-((p - 1) / (2 * p - 1))) +
          8 * 1 * (∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) * min 1 (1 / (β * (T : ℝ))) := by
  intro L₀ L₁ fStar ρ Δ₀ p q σg αg σh αh ηBar B T A a b c d c₀ β η C_rate
  have := isProb_PExp; have hΔ_pos : 0 < Δ₀ := expCosh_gap_pos
  have ha : 0 < a := by dsimp [a, ρ]; positivity
  have hb : 0 < b := by dsimp [b]; rw [convESigmaG_def]; dsimp [p, σg, B]; positivity
  have hc₀ : 0 < c₀ := by
    have := steinTildeCB_quarter_pos_w (q := q) (by dsimp [q]; norm_num) (by dsimp [q]; norm_num)
    dsimp [c₀]; rw [convELambdaH_def, pathAlpha_def]; dsimp [ρ, L₁, αh, q, B]; positivity
  have hη_pos : 0 < η := mul_pos hc₀ (lt_min (by norm_num)
    (lt_min (div_pos (by dsimp [ηBar]; norm_num) hc₀) (Real.rpow_pos_of_pos (by positivity) _)))
  let traj := ransomeGeneralTraj hasPointwiseL0L1HessianBound_expCoshObj.contDiff
    expCoshInit 0 (fun _ ↦ η) β (fun _ ↦ hη_pos)
  obtain ⟨hnoise, hint⟩ := ransomeGeneralTraj_exact hasPointwiseL0L1HessianBound_expCoshObj.contDiff
    expCoshInit 0 (fun _ ↦ η) β (fun _ ↦ hη_pos) p q σg αg σh αh B (by dsimp [p]; norm_num)
    (by dsimp [p]; norm_num) (by dsimp [q]; norm_num) (by dsimp [q]; norm_num) zero_le_one
    (by norm_num) zero_le_one zero_le_one (by omega)
  have hΔ : ∫ ω, expCoshObj (traj.x 0 ω) ∂PExp - fStar ≤ Δ₀ := by
    rw [show (fun ω ↦ expCoshObj (traj.x 0 ω)) = fun _ ↦ expCoshObj expCoshInit from rfl,
      integral_const, probReal_univ, one_smul]
  exact ⟨PExp, inferInstance, coordFiltration, expCoshObj, normSeminorm ℝ E2, traj, zero_lt_one,
    hΔ_pos, not_hasGlobalHessianBound_expCoshObj, isWellDefinedObjective_expCoshObj,
    hasNormCompatibility_normSeminorm, hasPointwiseL0L1HessianBound_expCoshObj, hnoise, hint,
    expCosh_int_err_pos, fun _ ↦ expCoshInit_ne_zero,
    ransome_pointwise_convergence_tuned_q_gt_p (P := PExp) (ℱ := coordFiltration)
      (fun z hz ↦ norm_eq_zero.1 hz) (L₀ := L₀) (L₁ := L₁) (ρ := ρ) (Δ₀ := Δ₀) (p := p) (q := q)
      (σg := σg) (αg := αg) (σh := σh) (αh := αh) (ηBar := ηBar) (B := B) (T := T)
      hasNormCompatibility_normSeminorm zero_lt_one hΔ_pos zero_lt_one zero_le_one
      (Or.inl (by dsimp [L₁]; norm_num)) (by dsimp [ηBar]; norm_num)
      (by dsimp [L₁, ρ, ηBar]; norm_num) (by dsimp [p]; norm_num) (by dsimp [q]; norm_num)
      (by dsimp [p, q]; norm_num) (by dsimp [q]; norm_num) (by omega) (by omega)
      (convELambdaG_quarter (by dsimp [p]; norm_num))
      hasPointwiseL0L1HessianBound_expCoshObj isWellDefinedObjective_expCoshObj traj hnoise hΔ
      hint (Or.inr (expCosh_grad_q_const_int q))⟩

/-- **Joint Non-Vacuity Witness for `ransomb_pointwise_convergence_master`** (`L₁ = 1 > 0`). -/
theorem ransomb_pointwise_master_nonvacuous :
    let C := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    let L₀ : ℝ := 2; let L₁ : ℝ := 1; let fStar : ℝ := 2; let D : ℝ := 2; let Gc : ℝ := 3
    let η : ℝ := 1 / 4; let β : ℝ := 1 / 2; let p : ℝ := 2; let q : ℝ := 2
    let σg : ℝ := 1; let αg : ℝ := 1; let σh : ℝ := 1; let αh : ℝ := 1
    let B : ℕ := 2; let T : ℕ := 2
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (ℱ : Filtration ℕ inferInstance)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ) (N : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)))
      (traj : RanSombTrajectory P ℱ C (fun _ ↦ η) β),
      0 < L₁ ∧ 0 < D ∧ (∀ L : ℝ, ¬ HasGlobalHessianBound N L f) ∧
      Convex ℝ C ∧ IsCompact C ∧ (∀ x ∈ C, ∀ y ∈ C, N (x - y) ≤ D) ∧
      IsWellDefinedObjective f fStar ∧ HasNormCompatibility N 1 ∧
      HasPointwiseL0L1HessianBound N L₀ L₁ f ∧ (∀ x ∈ C, dualNorm N (gradient f x) ≤ Gc) ∧
      HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
        traj.s traj.x (fun k ω ↦ traj.v k ω - traj.x k ω) traj.gBar traj.hBar ∧
      (0 < ∫ ω, f (traj.x 0 ω) ∂P - fStar) ∧
      (0 < ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) ∧ (∀ ω, traj.x 0 ω ≠ 0) ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, frankWolfeGapGrad C f (traj.x t ω) ∂P ≤
        (∫ ω, f (traj.x 0 ω) ∂P - fStar) / (η * (T : ℝ)) +
          2 * 1 * D * (∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) *
            min 1 (1 / (β * (T : ℝ))) +
          2 * 1 * D * convBSigmaG p σg αg Gc B * β ^ ((p - 1) / p) +
          2 * 1 * D * convBSigmaH 1 D L₀ L₁ σh αh Gc q B * η * β ^ (-(1 / q)) +
          (L₀ + L₁ * Gc) * D ^ 2 * η := by
  intro C L₀ L₁ fStar D Gc η β p q σg αg σh αh B T
  have hη0 : 0 < η := by dsimp [η]; norm_num
  have hη1 : η < 1 := by dsimp [η]; norm_num
  have := isProb_PBeta hη0 hη1
  have hx₀ : expCoshInit ∈ C := by rw [Metric.mem_closedBall, dist_zero_right, norm_expCoshInit]
  let traj := ransombGeneralTraj hasPointwiseL0L1HessianBound_expCoshObj.contDiff
    expCoshInit 0 hx₀ hη0 hη1 (β := β)
  obtain ⟨hnoise, hm0_int, hg_int, hh_int⟩ := ransombGeneralTraj_exact
    hasPointwiseL0L1HessianBound_expCoshObj.contDiff expCoshInit 0 hx₀ hη0 hη1 (β := β)
    p q σg αg σh αh B one_lt_two le_rfl one_lt_two le_rfl zero_le_one zero_le_one zero_le_one
    zero_le_one (by omega)
  exact ⟨PBeta η, inferInstance, coordFiltration, expCoshObj, normSeminorm ℝ E2, traj, zero_lt_one,
    by norm_num, not_hasGlobalHessianBound_expCoshObj, convex_closedBall 0 1,
    isCompact_closedBall 0 1, closedBall_diam_le_two, isWellDefinedObjective_expCoshObj,
    hasNormCompatibility_normSeminorm, hasPointwiseL0L1HessianBound_expCoshObj,
    fun x hx ↦ expCosh_grad_closedBall_le hx, hnoise, expCosh_int_gap_pos, expCosh_int_err_pos,
    fun _ ↦ expCoshInit_ne_zero, ransomb_pointwise_convergence_master (P := PBeta η)
      (ℱ := coordFiltration) (isCompact_closedBall 0 1) (convex_closedBall 0 1)
      (fun z hz ↦ norm_eq_zero.1 hz) hasNormCompatibility_normSeminorm closedBall_diam_le_two
      (by norm_num : (0 : ℝ) < 1 / 2) le_rfl hη0 (by dsimp [η]; norm_num) (by omega : 1 ≤ T) traj
      hasPointwiseL0L1HessianBound_expCoshObj isWellDefinedObjective_expCoshObj
      (fun x hx ↦ expCosh_grad_closedBall_le hx) hnoise hm0_int hg_int hh_int⟩

end PointwiseL0L1Witnesses

/-! ### 4. Main-text, random-output, complexity, constrained, and restart witnesses -/

section MainAndRestartWitnesses

private lemma half_norm_sq_contDiff : ContDiff ℝ 2 (fun x : E2 ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) :=
  (hasGlobalHessianBound_half_norm_sq (E := E2)).2.1

private lemma half_norm_sq_init_gap {P : Measure (ℕ → ℝ)} [IsProbabilityMeasure P] :
    ∫ _, (1 / 2 : ℝ) * ‖expCoshInit‖ ^ 2 ∂P - 0 = 1 / 2 := by
  rw [integral_const, probReal_univ, one_smul, norm_expCoshInit]; norm_num

private lemma half_norm_sq_init_err {P : Measure (ℕ → ℝ)} [IsProbabilityMeasure P] :
    ∫ _, ‖(0 : E2) - gradient (fun x : E2 ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) expCoshInit‖ ∂P = 1 := by
  rw [zero_sub, norm_neg, gradient_half_norm_sq, norm_expCoshInit, integral_const,
    probReal_univ, one_smul]

private lemma ransome_main_schedule_pos_wit {κ L₀ ρ Δ₀ p q σg σh : ℝ} {T : ℕ}
    (hκ1 : 1 ≤ κ) (hρ : 0 < ρ) (hΔ₀ : 0 < Δ₀) (hL₀ : 0 ≤ L₀) (hσh : 0 ≤ σh)
    (hLh : 0 < L₀ ∨ 0 < σh) (_hp1 : 1 < p) (_hq1 : 1 < q) (hT : 1 ≤ T) :
    let h := effectiveHessH κ L₀ σh; let A := (p - 1) / p; let K := 1 / q
    let a := Δ₀ / ρ; let b := 16 * κ * σg; let c := 80 * κ * ρ * h; let d := ρ * L₀
    0 < if 0 < σg then tuningEtaUnbounded A K a b c d (T : ℝ) else
      Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * (T : ℝ))) := by
  intro h A K a b c d
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ1
  have hh_pos : 0 < h := by
    dsimp [h]; rw [effectiveHessH_def]
    rcases hLh with h1 | h2 <;> [linarith [mul_pos hκ0 h1]; linarith [mul_nonneg hκ0.le hL₀]]
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hsqrt : 0 < Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * (T : ℝ))) :=
    Real.sqrt_pos.2 (div_pos ha (mul_pos (add_pos_of_pos_of_nonneg
      (mul_pos (Real.rpow_pos_of_pos zero_lt_two K) hc) hd) hTpos))
  split_ifs with hσg_pos
  · rw [tuningEtaUnbounded_def, tuningEtaStar_def, tuningZ_def]; dsimp [b]
    exact lt_min (mul_pos (div_pos (by positivity) hc) (Real.rpow_pos_of_pos (by positivity) _))
      hsqrt
  · exact hsqrt

/-- **Joint Non-Vacuity Witness for `ransome_main_convergence`** (`Δ₀ > 0`, `e₀ > 0`). -/
theorem ransome_main_convergence_nonvacuous :
    let L₀ : ℝ := 1; let fStar : ℝ := 0; let ρ : ℝ := 1; let Δ₀ : ℝ := 1 / 2
    let p : ℝ := 2; let q : ℝ := 2; let σg : ℝ := 1; let σh : ℝ := 1; let T : ℕ := 2
    let h := effectiveHessH 1 L₀ σh; let A := (p - 1) / p; let K := 1 / q
    let D₀ := 2 * A + K; let r := A / D₀; let a := Δ₀ / ρ; let b := 16 * 1 * σg
    let c := 80 * 1 * ρ * h; let d := ρ * L₀
    let β := if 0 < σg then tuningBeta A K a b c (T : ℝ) else (1 / 2 : ℝ)
    let η := if 0 < σg then tuningEtaUnbounded A K a b c d (T : ℝ) else
      Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * (T : ℝ)))
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (ℱ : Filtration ℕ inferInstance)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ) (N : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)))
      (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β),
      0 < Δ₀ ∧ IsWellDefinedObjective f fStar ∧ HasNormCompatibility N 1 ∧
      HasGlobalHessianBound N L₀ f ∧ HasAffineHeavyTailedNoise P ℱ N f p q σg 0 σh 0 1
        traj.s traj.x traj.d traj.gBar traj.hBar ∧
      RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q ∧
      (0 < ∫ ω, f (traj.x 0 ω) ∂P - fStar) ∧
      (0 < ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) ∧ (∀ ω, traj.x 0 ω ≠ 0) ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P ≤
        240 * 1 * (Δ₀ * h) ^ r * σg ^ (K / D₀) * (T : ℝ) ^ (-r) +
          26 * Real.sqrt (Δ₀ * (L₀ + 1 * h) / (T : ℝ)) +
          2 * 1 * (∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) * min 1 (1 / (β * (T : ℝ))) := by
  intro L₀ fStar ρ Δ₀ p q σg σh T h A K D₀ r a b c d β η
  have hη : 0 < η := ransome_main_schedule_pos_wit le_rfl zero_lt_one (by dsimp [Δ₀]; norm_num)
    zero_le_one zero_le_one (Or.inl zero_lt_one) one_lt_two one_lt_two (by omega)
  have := isProb_PExp; let f : E2 → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let traj := ransomeGeneralTraj half_norm_sq_contDiff expCoshInit 0 (fun _ ↦ η) β (fun _ ↦ hη)
  obtain ⟨hnoise, hint⟩ := ransomeGeneralTraj_exact half_norm_sq_contDiff expCoshInit 0
    (fun _ ↦ η) β (fun _ ↦ hη) p q σg 0 σh 0 1 one_lt_two le_rfl one_lt_two le_rfl
    zero_le_one le_rfl zero_le_one le_rfl le_rfl
  have hΔ : ∫ ω, f (traj.x 0 ω) ∂PExp - fStar = 1 / 2 := half_norm_sq_init_gap
  have he : ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂PExp = 1 := half_norm_sq_init_err
  exact ⟨PExp, inferInstance, coordFiltration, f, normSeminorm ℝ E2, traj, by dsimp [Δ₀]; norm_num,
    fun x ↦ by positivity, hasNormCompatibility_normSeminorm, hasGlobalHessianBound_half_norm_sq,
    hnoise, hint, by rw [hΔ]; norm_num, by rw [he]; norm_num, fun _ ↦ expCoshInit_ne_zero,
    ransome_main_convergence (P := PExp) (ℱ := coordFiltration) (fun z hz ↦ norm_eq_zero.1 hz)
      hasNormCompatibility_normSeminorm zero_lt_one (by dsimp [Δ₀]; norm_num) zero_le_one
      zero_le_one (Or.inl zero_lt_one) one_lt_two one_lt_two (by omega : 1 ≤ T)
      (hasGlobalHessianBound_half_norm_sq (E := E2)) (fun x ↦ by positivity) traj hnoise
      (by rw [hΔ]) hint⟩

/-- **Joint Non-Vacuity Witness for `ransome_main_random_output_eq`** (`Δ₀ > 0`, `e₀ > 0`). -/
theorem ransome_main_random_output_nonvacuous :
    let T : ℕ := 2; let hT : 1 ≤ T := by omega
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (ℱ : Filtration ℕ inferInstance)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ) (N : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)))
      (traj : RanSomeTrajectory P ℱ N 1 (fun _ ↦ (1 / 2 : ℝ)) (1 / 2 : ℝ)),
      (0 < ∫ ω, f (traj.x 0 ω) ∂P - 0) ∧
      (0 < ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) ∧ (∀ ω, traj.x 0 ω ≠ 0) ∧
      (0 < ∫ rω : (ℕ → ℝ) × Fin T, dualNorm N (gradient f (traj.x rω.2.1 rω.1))
          ∂(P.prod (uniformFinPMF T hT).toMeasure)) ∧
      ∫ rω : (ℕ → ℝ) × Fin T, dualNorm N (gradient f (traj.x rω.2.1 rω.1))
          ∂(P.prod (uniformFinPMF T hT).toMeasure) =
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P := by
  intro T hT
  have := isProb_PExp; let f : E2 → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2; let N := normSeminorm ℝ E2
  let traj := ransomeGeneralTraj half_norm_sq_contDiff expCoshInit 0
    (fun _ ↦ (1 / 2 : ℝ)) (1 / 2) (fun _ ↦ by norm_num)
  have hint := (ransomeGeneralTraj_exact half_norm_sq_contDiff expCoshInit 0
    (fun _ ↦ (1 / 2 : ℝ)) (1 / 2) (fun _ ↦ by norm_num) 2 2 0 0 0 0 1 one_lt_two le_rfl
    one_lt_two le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl).2
  have hInt : ∀ t : ℕ, Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω))) PExp := fun t ↦
    (ransome_pointwise_integrable (fun z hz ↦ norm_eq_zero.1 hz) hasNormCompatibility_normSeminorm
      one_lt_two one_lt_two (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) traj
      ((hasGlobalHessianBound_iff_pointwise N 1 f).1 hasGlobalHessianBound_half_norm_sq)
      hint (Or.inl rfl) t).2.1
  have heq := ransome_main_random_output_eq hT traj f fun t _ ↦ hInt t
  have hpos : 0 < (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂PExp := by
    have ht0 : ∫ ω, dualNorm N (gradient f (traj.x 0 ω)) ∂PExp = 1 := by
      rw [show (fun ω ↦ dualNorm N (gradient f (traj.x 0 ω))) =
          fun _ ↦ dualNorm N (gradient f expCoshInit) from rfl,
        gradient_half_norm_sq, dualNorm_normSeminorm, norm_expCoshInit, integral_const,
        probReal_univ, one_smul]
    have ht1 : 0 ≤ ∫ ω, dualNorm N (gradient f (traj.x 1 ω)) ∂PExp :=
      integral_nonneg fun _ ↦ dualNorm_nonneg (hasNormCompatibility_normSeminorm.bddAbove _)
    dsimp [T]; rw [Finset.sum_range_succ, Finset.sum_range_one, ht0]; linarith
  exact ⟨PExp, inferInstance, coordFiltration, f, N, traj,
    by rw [show ∫ ω, f (traj.x 0 ω) ∂PExp - 0 = 1 / 2 from half_norm_sq_init_gap]; norm_num,
    by rw [show ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂PExp = 1 from half_norm_sq_init_err]
       norm_num, fun _ ↦ expCoshInit_ne_zero, heq ▸ hpos, heq⟩

/-- **Non-Vacuity Witness for `ransome_oracle_complexity`**. -/
theorem ransome_oracle_complexity_nonvacuous :
    let L₀ : ℝ := 1; let fStar : ℝ := 0; let ρ : ℝ := 1; let Δ₀ : ℝ := 1 / 2
    let p : ℝ := 2; let q : ℝ := 2; let σg : ℝ := 1; let σh : ℝ := 1; let ε : ℝ := 1
    let h := effectiveHessH 1 L₀ σh; let A := (p - 1) / p; let K := 1 / q
    let D₀ := 2 * A + K; let r := A / D₀; let a := Δ₀ / ρ; let b := 16 * 1 * σg
    let c := 80 * 1 * ρ * h; let d := ρ * L₀
    let β : ℕ → ℝ := fun T ↦ if 0 < σg then tuningBeta A K a b c (T : ℝ) else (1 / 2 : ℝ)
    let η : ℕ → ℝ := fun T ↦ if 0 < σg then tuningEtaUnbounded A K a b c d (T : ℝ) else
      Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * (T : ℝ)))
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (ℱ : Filtration ℕ inferInstance)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ) (N : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)))
      (traj : ∀ B_init T : ℕ, 1 ≤ B_init → 1 ≤ T →
        RanSomeTrajectory P ℱ N ρ (fun _ ↦ η T) (β T)),
      0 < Δ₀ ∧ 0 < σg ∧ 0 < σh ∧ 0 < ε ∧ IsWellDefinedObjective f fStar ∧
      HasNormCompatibility N 1 ∧ HasGlobalHessianBound N L₀ f ∧
      (∀ B_init T (hB : 1 ≤ B_init) (hT : 1 ≤ T), (∀ ω, (traj B_init T hB hT).x 0 ω ≠ 0)) ∧
      (∀ B_init T (hB : 1 ≤ B_init) (hT : 1 ≤ T),
        HasAffineHeavyTailedNoise P ℱ N f p q σg 0 σh 0 1
          (traj B_init T hB hT).s (traj B_init T hB hT).x (traj B_init T hB hT).d
          (traj B_init T hB hT).gBar (traj B_init T hB hT).hBar) ∧
      (∀ B_init T (hB : 1 ≤ B_init) (hT : 1 ≤ T),
        ∫ ω, f ((traj B_init T hB hT).x 0 ω) ∂P - fStar ≤ Δ₀) ∧
      (∀ B_init T (hB : 1 ≤ B_init) (hT : 1 ≤ T),
        RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η T) (β T) (traj B_init T hB hT) f p q) ∧
      ∃ B_init T : ℕ, ∃ (hB : 1 ≤ B_init) (hT : 1 ≤ T),
        ∫ rω : (ℕ → ℝ) × Fin T, dualNorm N (gradient f ((traj B_init T hB hT).x rω.2.1 rω.1))
            ∂(P.prod (uniformFinPMF T hT).toMeasure) ≤ ε ∧
          (B_init : ℝ) + (T : ℝ) ≤
            (2 + (3 * 2 * 2 ^ (1 / p)) ^ (1 / A) + (3 * 26) ^ 2 + (3 * 240) ^ (1 / r)) *
              (1 + (1 * σg / ε) ^ (p / (p - 1)) +
                Δ₀ * (L₀ + 1 * h) / ε ^ 2 * (1 + (1 * σg / ε) ^ (p / (q * (p - 1))))) := by
  intro L₀ fStar ρ Δ₀ p q σg σh ε h A K D₀ r a b c d β η
  have hη : ∀ T : ℕ, 1 ≤ T → 0 < η T := fun T hT ↦ ransome_main_schedule_pos_wit le_rfl zero_lt_one
    (by dsimp [Δ₀]; norm_num) zero_le_one zero_le_one (Or.inl zero_lt_one) one_lt_two one_lt_two hT
  have := isProb_PExp; let f : E2 → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let traj : ∀ B_init T : ℕ, 1 ≤ B_init → 1 ≤ T →
      RanSomeTrajectory PExp coordFiltration (normSeminorm ℝ E2) ρ (fun _ ↦ η T) (β T) :=
    fun _ T _ hT ↦ ransomeGeneralTraj half_norm_sq_contDiff expCoshInit expCoshInit (fun _ ↦ η T)
      (β T) (fun _ ↦ hη T hT)
  have hex : ∀ B_init T (hB : 1 ≤ B_init) (hT : 1 ≤ T), _ := fun _ T _ hT ↦
    ransomeGeneralTraj_exact half_norm_sq_contDiff expCoshInit expCoshInit (fun _ ↦ η T) (β T)
      (fun _ ↦ hη T hT) p q σg 0 σh 0 1 one_lt_two le_rfl one_lt_two le_rfl zero_le_one le_rfl
      zero_le_one le_rfl le_rfl
  have hΔ : ∀ B_init T (hB : 1 ≤ B_init) (hT : 1 ≤ T),
      ∫ ω, f ((traj B_init T hB hT).x 0 ω) ∂PExp - fStar ≤ Δ₀ :=
    fun _ _ _ _ ↦ (half_norm_sq_init_gap (P := PExp)).le
  have hbatch : ∀ B_init T (hB : 1 ≤ B_init) (hT : 1 ≤ T),
      ∃ (𝒢 : Filtration ℕ inferInstance) (ζ : ℕ → (ℕ → ℝ) → E2),
        (∀ ω, (traj B_init T hB hT).m 0 ω - gradient f ((traj B_init T hB hT).x 0 ω) =
          (1 / (B_init : ℝ)) • ∑ i ∈ Finset.range B_init, ζ i ω) ∧
        MeasureTheory.IsMartingaleDifference
          (fun i ω ↦ if i < B_init then (1 / (B_init : ℝ)) • ζ i ω else 0) 𝒢 PExp ∧
        (∀ i < B_init, Integrable (fun ω ↦ ‖ζ i ω‖ ^ p) PExp) ∧
        (∀ i < B_init, ∫ ω, ‖ζ i ω‖ ^ p ∂PExp ≤ σg ^ p) := fun B_init _ _ _ ↦ by
    refine ⟨coordFiltration, fun _ _ ↦ 0, fun _ ↦ ?_, ?_, fun _ _ ↦ by simp [p],
      fun _ _ ↦ by simp [p, σg]⟩
    · change expCoshInit - gradient f expCoshInit = _; rw [gradient_half_norm_sq, sub_self]; simp
    · rw [MeasureTheory.isMartingaleDifference_iff]
      refine ⟨fun _ ↦ by simp [stronglyMeasurable_const], fun _ ↦ ?_, fun i ↦ ?_⟩
      · simp only [smul_zero, ite_self]; exact integrable_zero _ _ PExp
      · simp only [smul_zero, ite_self]; exact ae_of_all _ fun _ ↦ by
          rw [show (fun _ : ℕ → ℝ ↦ (0 : E2)) = 0 from rfl, condExp_zero]
  exact ⟨PExp, inferInstance, coordFiltration, f, normSeminorm ℝ E2, traj, by dsimp [Δ₀]; norm_num,
    zero_lt_one, zero_lt_one, zero_lt_one, fun x ↦ by positivity, hasNormCompatibility_normSeminorm,
    hasGlobalHessianBound_half_norm_sq, fun _ _ _ _ _ ↦ expCoshInit_ne_zero,
    fun B T hB hT ↦ (hex B T hB hT).1, hΔ, fun B T hB hT ↦ (hex B T hB hT).2,
    ransome_oracle_complexity (P := PExp) (ℱ := coordFiltration) (fun z hz ↦ norm_eq_zero.1 hz)
      hasNormCompatibility_normSeminorm zero_lt_one (by dsimp [Δ₀]; norm_num) zero_le_one
      zero_le_one (Or.inl zero_lt_one) one_lt_two le_rfl one_lt_two zero_lt_one
      (hasGlobalHessianBound_half_norm_sq (E := E2)) (fun x ↦ by positivity) traj
      (fun B T hB hT ↦ (hex B T hB hT).1) hΔ (fun B T hB hT ↦ (hex B T hB hT).2) hbatch⟩

/-- **Non-Vacuity Witness for `ransomb_main_convergence`**. -/
theorem ransomb_main_convergence_nonvacuous :
    let C := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    let L₀ : ℝ := 1; let fStar : ℝ := 0; let D : ℝ := 2; let Δ₀ : ℝ := 1 / 2
    let p : ℝ := 2; let q : ℝ := 2; let σg : ℝ := 1; let σh : ℝ := 1; let T : ℕ := 2
    let h := effectiveHessH 1 L₀ σh; let A := (p - 1) / p; let K := 1 / q
    let D₀ := 2 * A + K; let r := A / D₀; let a := Δ₀; let b := 16 * 1 * D * σg
    let c := 64 * 1 * D ^ 2 * h; let d := L₀ * D ^ 2
    let β := if 0 < σg then tuningBeta A K a b c (T : ℝ) else (1 / 2 : ℝ)
    let η := if 0 < σg then tuningEta A K a b c d (1 / 2) (T : ℝ) else
      min (1 / 2 : ℝ) (Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * (T : ℝ))))
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (ℱ : Filtration ℕ inferInstance)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ) (N : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)))
      (traj : RanSombTrajectory P ℱ C (fun _ ↦ η) β),
      0 < D ∧ 0 < Δ₀ ∧ Convex ℝ C ∧ IsCompact C ∧ (∀ x ∈ C, ∀ y ∈ C, N (x - y) ≤ D) ∧
      IsWellDefinedObjective f fStar ∧ HasNormCompatibility N 1 ∧ HasGlobalHessianBound N L₀ f ∧
      HasAffineHeavyTailedNoise P ℱ N f p q σg 0 σh 0 1
        traj.s traj.x (fun k ω ↦ traj.v k ω - traj.x k ω) traj.gBar traj.hBar ∧
      (0 < ∫ ω, f (traj.x 0 ω) ∂P - fStar) ∧
      (0 < ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) ∧ (∀ ω, traj.x 0 ω ≠ 0) ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, frankWolfeGapGrad C f (traj.x t ω) ∂P ≤
        192 * 1 * Δ₀ ^ r * (D * σg) ^ (K / D₀) * (D ^ 2 * h) ^ r * (T : ℝ) ^ (-r) +
          24 * D * Real.sqrt (Δ₀ * (L₀ + 1 * h) / (T : ℝ)) + 2 * Δ₀ / (T : ℝ) +
          2 * 1 * D * (∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) *
            min 1 (1 / (β * (T : ℝ))) := by
  intro C L₀ fStar D Δ₀ p q σg σh T h A K D₀ r a b c d β η
  have hη_eq : η = tuningEta A K a b c d (1 / 2) (T : ℝ) := by
    dsimp only [η]; split_ifs with h0 <;> [rfl; exact absurd (by dsimp [σg]; norm_num : 0 < σg) h0]
  have hη0 : 0 < η := hη_eq ▸ tuning_eta_pos_aux (by dsimp [a, Δ₀]; norm_num)
    (by dsimp [b, D, σg]; norm_num)
    (by dsimp [c, D, h]; rw [effectiveHessH_def]; dsimp [L₀, σh]; norm_num)
    (by dsimp [d, L₀, D]; norm_num) (by norm_num) (by dsimp [T]; norm_num)
  have hη1 : η < 1 := by
    rw [hη_eq, tuningEta_def]; exact (min_le_left _ _).trans_lt (by norm_num)
  have := isProb_PBeta hη0 hη1; let f : E2 → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hx₀ : expCoshInit ∈ C := by rw [Metric.mem_closedBall, dist_zero_right, norm_expCoshInit]
  let traj := ransombGeneralTraj half_norm_sq_contDiff expCoshInit 0 hx₀ hη0 hη1 (β := β)
  obtain ⟨hnoise, hm0_int, hg_int, hh_int⟩ := ransombGeneralTraj_exact half_norm_sq_contDiff
    expCoshInit 0 hx₀ hη0 hη1 (β := β) p q σg 0 σh 0 1 one_lt_two le_rfl one_lt_two le_rfl
    zero_le_one le_rfl zero_le_one le_rfl le_rfl
  have hΔ : ∫ ω, f (traj.x 0 ω) ∂PBeta η - fStar = 1 / 2 := half_norm_sq_init_gap
  have he : ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂PBeta η = 1 := half_norm_sq_init_err
  exact ⟨PBeta η, inferInstance, coordFiltration, f, normSeminorm ℝ E2, traj,
    by dsimp [D]; norm_num, by dsimp [Δ₀]; norm_num, convex_closedBall 0 1,
    isCompact_closedBall 0 1, closedBall_diam_le_two, fun x ↦ by positivity,
    hasNormCompatibility_normSeminorm, hasGlobalHessianBound_half_norm_sq, hnoise,
    by rw [hΔ]; norm_num, by rw [he]; norm_num, fun _ ↦ expCoshInit_ne_zero,
    ransomb_main_convergence (P := PBeta η) (ℱ := coordFiltration) (isCompact_closedBall 0 1)
      (convex_closedBall 0 1) (fun z hz ↦ norm_eq_zero.1 hz) (L₀ := L₀) (D := D) (Δ₀ := Δ₀)
      (p := p) (q := q) (σg := σg) (σh := σh) (T := T) hasNormCompatibility_normSeminorm
      closedBall_diam_le_two (by dsimp [D]; norm_num) (by dsimp [Δ₀]; norm_num) zero_le_one
      zero_le_one (Or.inl zero_lt_one) one_lt_two one_lt_two (by omega : 1 ≤ T)
      (hasGlobalHessianBound_half_norm_sq (E := E2)) (fun x ↦ by positivity)
      traj hnoise (by rw [hΔ]) hm0_int hg_int hh_int⟩

/-- **Non-Vacuity Witness for `ransome_restart_convergence`** (`T₀ = 1`, `T = 4`, `B_init = 1`). -/
theorem ransome_restart_convergence_nonvacuous :
    let L₀ : ℝ := 1; let fStar : ℝ := 0; let ρ : ℝ := 1; let Δ₀ : ℝ := 1 / 2
    let p : ℝ := 2; let q : ℝ := 2; let σg : ℝ := 1; let σh : ℝ := 1; let e₀ : ℝ := 1
    let T₀ : ℕ := 1; let T : ℕ := 4; let B_init : ℕ := 1
    let h := effectiveHessH 1 L₀ σh; let A := (p - 1) / p; let Kexp := 1 / q
    let D₀ := 2 * A + Kexp; let r := A / D₀; let θ := 1 - 1 / D₀; let a := Δ₀ / ρ
    let b := 16 * 1 * σg; let c := 80 * 1 * ρ * h; let d := ρ * L₀
    let cβ := if 0 < σg then (a * c / b ^ 2) ^ (1 / D₀) else 1
    let C₁ := 240 * 1 * (Δ₀ * h) ^ r * σg ^ (Kexp / D₀)
    let C₂ := 26 * Real.sqrt (Δ₀ * (L₀ + 1 * h)); let C₄ := 2 * 1 * e₀
    let β : ℕ → ℝ := fun k ↦
      if 0 < σg then tuningBeta A Kexp a b c (restartEpochLen T₀ k : ℝ) else (1 / 2 : ℝ)
    let η : ℕ → ℝ := fun k ↦
      if 0 < σg then tuningEtaUnbounded A Kexp a b c d (restartEpochLen T₀ k : ℝ) else
        Real.sqrt (a / (((2 : ℝ) ^ Kexp * c + d) * (restartEpochLen T₀ k : ℝ)))
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (ℱ : Filtration ℕ inferInstance)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ) (N : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)))
      (traj : ∀ k : ℕ, RanSomeTrajectory P ℱ N ρ (fun _ ↦ η k) (β k)),
      0 < Δ₀ ∧ 0 < e₀ ∧ IsWellDefinedObjective f fStar ∧ HasNormCompatibility N 1 ∧
      HasGlobalHessianBound N L₀ f ∧ (∀ k ω, (traj k).x 0 ω ≠ 0) ∧
      (∀ k, HasAffineHeavyTailedNoise P ℱ N f p q σg 0 σh 0 1
        (traj k).s (traj k).x (traj k).d (traj k).gBar (traj k).hBar) ∧
      (∀ k, ∫ ω, f ((traj k).x 0 ω) ∂P - fStar ≤ Δ₀) ∧
      (∀ k, ∫ ω, ‖(traj k).m 0 ω - gradient f ((traj k).x 0 ω)‖ ∂P ≤ e₀) ∧
      (∀ k, RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η k) (β k) (traj k) f p q) ∧
      ∃ K : ℕ, ∃ (hTK : 1 ≤ restartEpochLen T₀ K),
        restartCumSteps T₀ K ≤ T ∧ T < restartCumSteps T₀ (K + 1) ∧
        (T : ℝ) / 4 < (restartEpochLen T₀ K : ℝ) ∧
        ∫ rω : (ℕ → ℝ) × Fin (restartEpochLen T₀ K),
            dualNorm N (gradient f ((traj K).x rω.2.1 rω.1))
            ∂(P.prod (uniformFinPMF (restartEpochLen T₀ K) hTK).toMeasure) ≤
          restartPhi C₁ C₂ 0 C₄ r θ cβ σg (restartEpochLen T₀ K : ℝ) ∧
        restartPhi C₁ C₂ 0 C₄ r θ cβ σg (restartEpochLen T₀ K : ℝ) ≤
          4 * restartPhi C₁ C₂ 0 C₄ r θ cβ σg (T : ℝ) ∧
        ((K + 2) * B_init : ℝ) ≤ (Real.logb 2 ((T : ℝ) / (T₀ : ℝ)) + 2) * (B_init : ℝ) := by
  intro L₀ fStar ρ Δ₀ p q σg σh e₀ T₀ T B_init h A Kexp D₀ r θ a b c d cβ C₁ C₂ C₄ β η
  have hη : ∀ k : ℕ, 0 < η k := fun k ↦ ransome_main_schedule_pos_wit le_rfl zero_lt_one
    (by dsimp [Δ₀]; norm_num) zero_le_one zero_le_one (Or.inl zero_lt_one) one_lt_two one_lt_two
    (by rw [restartEpochLen_def]; exact Nat.mul_pos (pow_pos zero_lt_two k) (by omega))
  have := isProb_PExp; let f : E2 → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let traj := fun k : ℕ ↦ ransomeGeneralTraj half_norm_sq_contDiff expCoshInit 0
    (fun _ ↦ η k) (β k) (fun _ ↦ hη k)
  have hex : ∀ k, _ := fun k ↦ ransomeGeneralTraj_exact half_norm_sq_contDiff expCoshInit 0
    (fun _ ↦ η k) (β k) (fun _ ↦ hη k) p q σg 0 σh 0 1 one_lt_two le_rfl one_lt_two le_rfl
    zero_le_one le_rfl zero_le_one le_rfl le_rfl
  have hΔ : ∀ k, ∫ ω, f ((traj k).x 0 ω) ∂PExp - fStar ≤ Δ₀ := fun _ ↦ half_norm_sq_init_gap.le
  have he : ∀ k, ∫ ω, ‖(traj k).m 0 ω - gradient f ((traj k).x 0 ω)‖ ∂PExp ≤ e₀ :=
    fun _ ↦ (half_norm_sq_init_err (P := PExp)).le
  exact ⟨PExp, inferInstance, coordFiltration, f, normSeminorm ℝ E2, traj, by dsimp [Δ₀]; norm_num,
    by dsimp [e₀]; norm_num, fun x ↦ by positivity, hasNormCompatibility_normSeminorm,
    hasGlobalHessianBound_half_norm_sq, fun _ _ ↦ expCoshInit_ne_zero, fun k ↦ (hex k).1,
    hΔ, he, fun k ↦ (hex k).2, ransome_restart_convergence (P := PExp) (ℱ := coordFiltration)
      (B_init := B_init) (fun z hz ↦ norm_eq_zero.1 hz) hasNormCompatibility_normSeminorm
      zero_lt_one (by dsimp [Δ₀]; norm_num) zero_le_one zero_le_one (Or.inl zero_lt_one)
      (by dsimp [e₀]; norm_num) one_lt_two one_lt_two (by omega : 1 ≤ T₀) (by omega : T₀ ≤ T)
      (hasGlobalHessianBound_half_norm_sq (E := E2)) (fun x ↦ by positivity)
      traj (fun k ↦ (hex k).1) hΔ he (fun k ↦ (hex k).2)⟩

end MainAndRestartWitnesses

end Papers.arxiv_2602_06824
