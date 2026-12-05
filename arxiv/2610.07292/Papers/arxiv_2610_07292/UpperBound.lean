module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyotishka Ray Choudhury, Kabir Aladin
   Verchand, Richard J. Samworth, Ashwin Pananjady, "Assumption-lean logistic regression with
   missing covariates", arXiv:2610.07292 (v1), https://arxiv.org/abs/2610.07292. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07292.HomogeneousRate

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Projected Stochastic Approximation Upper Bounds and Minimax Rates

Finite-sample mean-squared error upper bounds for projected stochastic approximation on the
exponential surrogate under missing-completely-at-random (MCAR) covariates, established under
standard Lean axioms (`arXiv:2610.07292v1`, Sections 2.2–2.3, Section 3, and Appendices A.3–A.4):

- Hyperbolic-exponential identity relating $(e^R + 1)^2 / \mu^2$ to $e^R / \alpha_R^2$
  (`exp_add_one_sq_div_mu_sq_eq`).
- Measurability and squared-error Bochner integrability of the projected stochastic approximation
  iterates `projSAIterate` (`measurable_projSAIterate`, `integrable_norm_projSAIterate_sub_sq`).
- Single-step conditional mean-squared error contraction, product-measure step recursion over
  `iidObservedLaw`, and the inductive $O(1 / (t + 1))$ bound
  (`integral_norm_projClosedBall_stochOp_sub_sq_le`, `integral_norm_projSAIterate_succ_sub_sq_le`,
  `integral_norm_projSAIterate_sub_sq_le_div_succ`).
- General inhomogeneous-MCAR mean-squared error upper bound and complete-case product comparison
  (`projSAIterate_mse_le`, `varianceProxy_le_inv_prod`, `projSAIterate_mse_le_inv_prod`).
- Homogeneous-MCAR corollaries via the least concave majorant $\overline{\phi}_q$, low-dimensional
  complete-case recovery for $R > 2(d - 1)$, perspective comparison to $(1 / \mu)\overline{\phi}_q
  (R\mu / 2)$, universal three-regime rate bound, and minimax risk upper bound on
  $\mathfrak{R}_n(R, \mu, q)$ (`projSAIterate_mse_homog_le`,
  `projSAIterate_mse_homog_of_two_mul_sub_one_lt`, `mul_sub_one_phiBar_le_div_mu`,
  `exists_projSAIterate_mse_homog_simplified`, `exists_minimaxRiskHomog_upper_bound`).

## Main declarations

- `Papers.arxiv_2610_07292.exp_add_one_sq_div_mu_sq_eq`
- `Papers.arxiv_2610_07292.measurable_projSAIterate`,
  `Papers.arxiv_2610_07292.integrable_norm_projSAIterate_sub_sq`
- `Papers.arxiv_2610_07292.integral_norm_projClosedBall_stochOp_sub_sq_le`,
  `Papers.arxiv_2610_07292.integral_norm_projSAIterate_succ_sub_sq_le`,
  `Papers.arxiv_2610_07292.integral_norm_projSAIterate_sub_sq_le_div_succ`
- `Papers.arxiv_2610_07292.projSAIterate_mse_le`,
  `Papers.arxiv_2610_07292.varianceProxy_le_inv_prod`,
  `Papers.arxiv_2610_07292.projSAIterate_mse_le_inv_prod`
- `Papers.arxiv_2610_07292.projSAIterate_mse_homog_le`,
  `Papers.arxiv_2610_07292.projSAIterate_mse_homog_of_two_mul_sub_one_lt`,
  `Papers.arxiv_2610_07292.mul_sub_one_phiBar_le_div_mu`,
  `Papers.arxiv_2610_07292.exists_projSAIterate_mse_homog_simplified`,
  `Papers.arxiv_2610_07292.exists_minimaxRiskHomog_upper_bound`

## Source correspondence

- `main.tex` (`arXiv:2610.07292v1`):
  -  (lines 785–790): `exp_add_one_sq_div_mu_sq_eq`.
  - , ,
    (lines 738–798): `integral_norm_projClosedBall_stochOp_sub_sq_le`,
    `integral_norm_projSAIterate_succ_sub_sq_le`,
    `integral_norm_projSAIterate_sub_sq_le_div_succ`.
  -  (line 480) and  (line 494):
    `projSAIterate_mse_le`, `varianceProxy_le_inv_prod`, `projSAIterate_mse_le_inv_prod`.
  -  (line 539) and low-dimensional display (line 551):
    `projSAIterate_mse_homog_le`, `projSAIterate_mse_homog_of_two_mul_sub_one_lt`.
  -  (lines 2566–2573), ,
     (lines 581–595), and :
    `mul_sub_one_phiBar_le_div_mu`, `exists_projSAIterate_mse_homog_simplified`,
    `exists_minimaxRiskHomog_upper_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07292

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace

/-! ### Strong-monotonicity modulus identity -/

private lemma four_mul_exp_mul_cosh_half_sq (R : ℝ) :
    4 * Real.exp R * Real.cosh (R / 2) ^ 2 = (Real.exp R + 1) ^ 2 := by
  let a := Real.exp (R / 2)
  let b := Real.exp (-(R / 2))
  have ha2 : a ^ 2 = Real.exp R := by
    dsimp only [a]
    rw [sq, ← Real.exp_add, add_halves]
  have hab : a * b = 1 := by
    dsimp only [a, b]
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [Real.cosh_eq, ← ha2]
  calc 4 * a ^ 2 * ((a + b) / 2) ^ 2
      = (a ^ 2 + a * b) ^ 2 := by ring
    _ = (a ^ 2 + 1) ^ 2 := by rw [hab]

/-- Identity relating $(e^R + 1)^2 / \mu^2$ to $e^R / \alpha_R^2$ for $\mu \ne 0$, where
$\alpha_R = \frac{\mu}{2 \cosh(R / 2)}$. -/
theorem exp_add_one_sq_div_mu_sq_eq {R μ : ℝ} (hμ : μ ≠ 0) :
    (Real.exp R + 1) ^ 2 / μ ^ 2 = Real.exp R / alphaModulus R μ ^ 2 := by
  rw [alphaModulus_def, ← four_mul_exp_mul_cosh_half_sq R]
  have hc : Real.cosh (R / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hμ2 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ
  have hα2 : (μ / (2 * Real.cosh (R / 2))) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (div_ne_zero hμ (mul_ne_zero two_ne_zero hc))
  rw [div_eq_div_iff hμ2 hα2, div_pow]
  field_simp [hc]
  ring

/-! ### Measurability and integrability of projected SA iterates -/

/-- Measurability of the $n$-step projected stochastic approximation estimator `projSAIterate` with
respect to the $n$-sample product $\sigma$-algebra. -/
@[fun_prop] theorem measurable_projSAIterate {d : ℕ} (R μ : ℝ) (q : Fin d → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    Measurable (projSAIterate R μ q θ₀ n) := by
  induction n with
  | zero =>
    rw [show projSAIterate R μ q θ₀ 0 = fun _ ↦ θ₀ from funext (projSAIterate_zero R μ q θ₀)]
    exact measurable_const
  | succ t ih =>
    rw [show projSAIterate R μ q θ₀ (t + 1) = fun samples ↦
        TauCeti.projClosedBall 0 R (projSAIterate R μ q θ₀ t (Fin.init samples) -
          saStepSize R μ t •
            stochOp q (projSAIterate R μ q θ₀ t (Fin.init samples)) (samples (Fin.last t)))
      from funext (projSAIterate_succ R μ q θ₀ t)]
    let Obs := Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d)
    have hinit : Measurable (Fin.init : (Fin (t + 1) → Obs) → (Fin t → Obs)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castSucc i)
    have hθt : Measurable fun samples : Fin (t + 1) → Obs ↦
        projSAIterate R μ q θ₀ t (Fin.init samples) :=
      ih.comp hinit
    have hlast : Measurable fun samples : Fin (t + 1) → Obs ↦ samples (Fin.last t) :=
      measurable_pi_apply (Fin.last t)
    have hstoch : Measurable fun samples : Fin (t + 1) → Obs ↦
        stochOp q (projSAIterate R μ q θ₀ t (Fin.init samples)) (samples (Fin.last t)) :=
      (measurable_stochOp_uncurry q).comp (hθt.prodMk hlast)
    exact (TauCeti.measurable_projClosedBall 0 R).comp
      (hθt.sub (hstoch.const_smul (saStepSize R μ t)))

/-- Squared-error Bochner integrability of `projSAIterate` under the $n$-sample i.i.d. observed-data
law when the initialization lies in the closed ball of radius $R \ge 0$. -/
theorem integrable_norm_projSAIterate_sub_sq {d : ℕ} {R μ : ℝ} (hR : 0 ≤ R) {q : Fin d → ℝ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P_X]
    (θStar : EuclideanSpace ℝ (Fin d)) {θ₀ : EuclideanSpace ℝ (Fin d)}
    (hθ₀ : θ₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) (n : ℕ) :
    Integrable (fun samples ↦ ‖projSAIterate R μ q θ₀ n samples - θStar‖ ^ 2)
      (iidObservedLaw n P_X θStar q) := by
  have hmeas : Measurable fun samples ↦ ‖projSAIterate R μ q θ₀ n samples - θStar‖ ^ 2 :=
    (((measurable_projSAIterate R μ q θ₀ n).sub measurable_const).norm).pow_const 2
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((R + ‖θStar‖) ^ 2)
    (ae_of_all _ fun samples ↦ ?_)
  have hmem := projSAIterate_mem_closedBall hR μ q hθ₀ n samples
  have hnorm : ‖projSAIterate R μ q θ₀ n samples‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  have hsub : ‖projSAIterate R μ q θ₀ n samples - θStar‖ ≤ R + ‖θStar‖ :=
    (norm_sub_le _ _).trans (add_le_add hnorm le_rfl)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hsub 2

/-! ### Single-step contraction and projected SA recursion -/

private lemma nonneg_of_mem_closedBall_zero {d : ℕ} {R : ℝ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) : 0 ≤ R :=
  (norm_nonneg θ).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hθ)

private lemma varianceProxy_nonneg {d : ℕ} {R μ : ℝ} (hR : 0 ≤ R) {q : Fin d → ℝ}
    (hq : ∀ j, q j ∈ Set.Ioc (0 : ℝ) 1) {P_X : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : IsCovariateLaw μ P_X) : 0 ≤ varianceProxy P_X q R := by
  let _ := hP.isProb
  rw [varianceProxy_def]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (integral_nonneg fun x ↦ sq_nonneg _) ?_
  exact (div_nonneg zero_le_one (hq j).1.le).trans (one_div_le_coordVarFactor hq hR j)

/-- Single-observation expected squared-distance contraction for a projected stochastic
approximation update from $\theta \in \Theta_R$ with step size $\eta \ge 0$. -/
theorem integral_norm_projClosedBall_stochOp_sub_sq_le {d : ℕ} {R μ η : ℝ} (hη : 0 ≤ η)
    {q : Fin d → ℝ} (hq : ∀ j, q j ∈ Set.Ioc (0 : ℝ) 1)
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsCovariateLaw μ P_X)
    {θStar θ : EuclideanSpace ℝ (Fin d)}
    (hθStar : θStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (hθ : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :
    (∫ obs, ‖TauCeti.projClosedBall 0 R (θ - η • stochOp q θ obs) - θStar‖ ^ 2
      ∂(observedLaw P_X θStar q)) ≤
      (1 - 2 * alphaModulus R μ * η) * ‖θ - θStar‖ ^ 2 +
        η ^ 2 * Real.exp R * varianceProxy P_X q R := by
  let _ := hP.isProb
  have hR : 0 ≤ R := nonneg_of_mem_closedBall_zero hθStar
  let ν := observedLaw P_X θStar q
  have hint_lhs : Integrable
      (fun obs ↦ ‖TauCeti.projClosedBall 0 R (θ - η • stochOp q θ obs) - θStar‖ ^ 2) ν := by
    have hm : Measurable
        fun obs ↦ ‖TauCeti.projClosedBall 0 R (θ - η • stochOp q θ obs) - θStar‖ ^ 2 :=
      ((((TauCeti.measurable_projClosedBall 0 R).comp
        (measurable_const.sub ((measurable_stochOp q θ).const_smul η))).sub
        measurable_const).norm).pow_const 2
    refine Integrable.of_bound hm.aestronglyMeasurable ((R + ‖θStar‖) ^ 2)
      (ae_of_all _ fun obs ↦ ?_)
    have hmem := TauCeti.mem_closedBall_projClosedBall
      (c := (0 : EuclideanSpace ℝ (Fin d))) hR (θ - η • stochOp q θ obs)
    have hnorm : ‖TauCeti.projClosedBall 0 R (θ - η • stochOp q θ obs)‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    have hsub : ‖TauCeti.projClosedBall 0 R (θ - η • stochOp q θ obs) - θStar‖ ≤ R + ‖θStar‖ :=
      (norm_sub_le _ _).trans (add_le_add hnorm le_rfl)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hsub 2
  have hint_stoch := integrable_stochOp_observedLaw hP.norm_le_one θStar q θ
  have hint_inner : Integrable (fun obs ↦ ⟪θ - θStar, stochOp q θ obs⟫_ℝ) ν :=
    (innerSL ℝ (θ - θStar)).integrable_comp hint_stoch
  have hint_sq := integrable_norm_stochOp_sq_observedLaw hP.norm_le_one θStar q θ
  have hint_sub : Integrable
      (fun obs ↦ ‖θ - θStar‖ ^ 2 - 2 * η * ⟪θ - θStar, stochOp q θ obs⟫_ℝ) ν :=
    Integrable.sub (integrable_const (‖θ - θStar‖ ^ 2)) (hint_inner.const_mul (2 * η))
  have hint_rhs : Integrable
      (fun obs ↦ ‖θ - θStar‖ ^ 2 - 2 * η * ⟪θ - θStar, stochOp q θ obs⟫_ℝ +
        η ^ 2 * ‖stochOp q θ obs‖ ^ 2) ν :=
    Integrable.add hint_sub (hint_sq.const_mul (η ^ 2))
  have hpt : ∀ obs,
      ‖TauCeti.projClosedBall 0 R (θ - η • stochOp q θ obs) - θStar‖ ^ 2 ≤
        ‖θ - θStar‖ ^ 2 - 2 * η * ⟪θ - θStar, stochOp q θ obs⟫_ℝ +
          η ^ 2 * ‖stochOp q θ obs‖ ^ 2 := fun obs ↦ by
    have hproj : ‖TauCeti.projClosedBall 0 R (θ - η • stochOp q θ obs) - θStar‖ ≤
        ‖(θ - θStar) - η • stochOp q θ obs‖ :=
      (TauCeti.norm_projClosedBall_sub_le_norm_sub 0 R _ hθStar).trans_eq
        (by rw [sub_right_comm])
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hproj 2
    refine hsq.trans_eq ?_
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hint_le :
      (∫ obs, ‖TauCeti.projClosedBall 0 R (θ - η • stochOp q θ obs) - θStar‖ ^ 2 ∂ν) ≤
      ‖θ - θStar‖ ^ 2 - 2 * η * (∫ obs, ⟪θ - θStar, stochOp q θ obs⟫_ℝ ∂ν) +
        η ^ 2 * (∫ obs, ‖stochOp q θ obs‖ ^ 2 ∂ν) := by
    refine (integral_mono hint_lhs hint_rhs hpt).trans_eq ?_
    have hadd := integral_add hint_sub (hint_sq.const_mul (η ^ 2))
    have hsub := integral_sub (integrable_const (‖θ - θStar‖ ^ 2)) (hint_inner.const_mul (2 * η))
    rw [hadd, hsub, integral_const, integral_const_mul, integral_const_mul]
    simp [probReal_univ]
  have hinner_eq : (∫ obs, ⟪θ - θStar, stochOp q θ obs⟫_ℝ ∂ν) =
      ⟪popOp P_X θStar θ - popOp P_X θStar θStar, θ - θStar⟫_ℝ := by
    change (∫ obs, (innerSL ℝ (θ - θStar)) (stochOp q θ obs) ∂ν) = _
    rw [(innerSL ℝ (θ - θStar)).integral_comp_comm hint_stoch, innerSL_apply_apply,
      integral_stochOp_observedLaw hP.norm_le_one hq θStar θ, popOp_self_eq_zero hP θStar,
      sub_zero, real_inner_comm]
  have hmono : alphaModulus R μ * ‖θ - θStar‖ ^ 2 ≤
      ⟪popOp P_X θStar θ - popOp P_X θStar θStar, θ - θStar⟫_ℝ :=
    GameTheory.isStronglyMonotoneOperatorOn_iff.mp
      (isStronglyMonotoneOperatorOn_popOp hP hθStar) θ hθ θStar hθStar
  have hvar := integral_norm_stochOp_sq_le hP.norm_le_one hq θStar hθ
  rw [hinner_eq] at hint_le
  have hterm1 : -2 * η * ⟪popOp P_X θStar θ - popOp P_X θStar θStar, θ - θStar⟫_ℝ ≤
      -2 * η * (alphaModulus R μ * ‖θ - θStar‖ ^ 2) := by
    nlinarith
  have hterm2 : η ^ 2 * (∫ obs, ‖stochOp q θ obs‖ ^ 2 ∂ν) ≤
      η ^ 2 * (Real.exp R * varianceProxy P_X q R) :=
    mul_le_mul_of_nonneg_left hvar (sq_nonneg η)
  linarith

/-- One-step mean-squared error recursion for `projSAIterate` with step size
$\eta_t = \{\alpha_R (t + 2)\}^{-1}$ across sample size $t \mapsto t + 1$. -/
theorem integral_norm_projSAIterate_succ_sub_sq_le {d : ℕ} {R μ : ℝ} (hμ : 0 < μ)
    {q : Fin d → ℝ} (hq : ∀ j, q j ∈ Set.Ioc (0 : ℝ) 1)
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsCovariateLaw μ P_X)
    {θStar θ₀ : EuclideanSpace ℝ (Fin d)}
    (hθStar : θStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (hθ₀ : θ₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) (t : ℕ) :
    (∫ samples, ‖projSAIterate R μ q θ₀ (t + 1) samples - θStar‖ ^ 2
      ∂(iidObservedLaw (t + 1) P_X θStar q)) ≤
      ((t : ℝ) / ((t : ℝ) + 2)) *
        (∫ samples, ‖projSAIterate R μ q θ₀ t samples - θStar‖ ^ 2
          ∂(iidObservedLaw t P_X θStar q)) +
        (Real.exp R / (alphaModulus R μ ^ 2 * ((t : ℝ) + 2) ^ 2)) * varianceProxy P_X q R := by
  let _ := hP.isProb
  have hR : 0 ≤ R := nonneg_of_mem_closedBall_zero hθStar
  let Obs := Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d)
  let ν := observedLaw P_X θStar q
  let μ_t := iidObservedLaw t P_X θStar q
  let e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ Obs) (Fin.last t)
  have mp₀ : MeasurePreserving e₀ (iidObservedLaw (t + 1) P_X θStar q) (ν.prod μ_t) := by
    rw [iidObservedLaw_def, show μ_t = Measure.pi fun _ : Fin t ↦ ν from iidObservedLaw_def ..]
    exact measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ ν) (Fin.last t)
  let g : Obs × (Fin t → Obs) → ℝ := fun p ↦
    ‖TauCeti.projClosedBall 0 R (projSAIterate R μ q θ₀ t p.2 -
      saStepSize R μ t • stochOp q (projSAIterate R μ q θ₀ t p.2) p.1) - θStar‖ ^ 2
  have hg_comp : ∀ samples : Fin (t + 1) → Obs,
      ‖projSAIterate R μ q θ₀ (t + 1) samples - θStar‖ ^ 2 = g (e₀ samples) := fun samples ↦ by
    have hinit : (e₀ samples).2 = Fin.init samples := by
      dsimp only [e₀]
      simp
    have hlast : (e₀ samples).1 = samples (Fin.last t) := by
      dsimp only [e₀]
      simp
    dsimp only [g]
    rw [projSAIterate_succ, hinit, hlast]
  simp_rw [hg_comp]
  rw [mp₀.integral_comp e₀.measurableEmbedding g]
  have hint_g : Integrable g (ν.prod μ_t) := by
    have hint_succ :=
      integrable_norm_projSAIterate_sub_sq (μ := μ) (q := q) (P_X := P_X) hR θStar hθ₀ (t + 1)
    simp_rw [hg_comp] at hint_succ
    exact (mp₀.integrable_comp_emb e₀.measurableEmbedding).mp hint_succ
  rw [integral_prod_symm _ hint_g]
  have hα_pos : 0 < alphaModulus R μ := alphaModulus_pos hμ
  have ht2_pos : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  have hα_ne : alphaModulus R μ ≠ 0 := hα_pos.ne'
  have ht2_ne : (t : ℝ) + 2 ≠ 0 := ht2_pos.ne'
  have hη_nn : 0 ≤ saStepSize R μ t := by
    rw [saStepSize_def]
    positivity
  have hcoeff1 : 1 - 2 * alphaModulus R μ * saStepSize R μ t = (t : ℝ) / ((t : ℝ) + 2) := by
    rw [saStepSize_def]
    field_simp [hα_ne, ht2_ne]
    ring
  have hcoeff2 : saStepSize R μ t ^ 2 * Real.exp R * varianceProxy P_X q R =
      (Real.exp R / (alphaModulus R μ ^ 2 * ((t : ℝ) + 2) ^ 2)) * varianceProxy P_X q R := by
    rw [saStepSize_def]
    field_simp [hα_ne, ht2_ne]
  let C₂ := (Real.exp R / (alphaModulus R μ ^ 2 * ((t : ℝ) + 2) ^ 2)) * varianceProxy P_X q R
  have hint_t := integrable_norm_projSAIterate_sub_sq (μ := μ) (q := q) (P_X := P_X) hR θStar hθ₀ t
  have hint_rhs : Integrable
      (fun initS : Fin t → Obs ↦
        ((t : ℝ) / ((t : ℝ) + 2)) * ‖projSAIterate R μ q θ₀ t initS - θStar‖ ^ 2 + C₂) μ_t :=
    Integrable.add (hint_t.const_mul _) (integrable_const C₂)
  have hfiber : ∀ initS : Fin t → Obs,
      (∫ obs, g (obs, initS) ∂ν) ≤
        ((t : ℝ) / ((t : ℝ) + 2)) * ‖projSAIterate R μ q θ₀ t initS - θStar‖ ^ 2 + C₂ := by
    intro initS
    have hθ_mem := projSAIterate_mem_closedBall hR μ q hθ₀ t initS
    have hstep := integral_norm_projClosedBall_stochOp_sub_sq_le hη_nn hq hP hθStar hθ_mem
    rwa [hcoeff1, hcoeff2] at hstep
  refine (integral_mono hint_g.integral_prod_right hint_rhs hfiber).trans_eq ?_
  have hadd := integral_add (μ := μ_t) (hint_t.const_mul ((t : ℝ) / ((t : ℝ) + 2)))
    (integrable_const C₂)
  rw [hadd, integral_const_mul, integral_const]
  simp [probReal_univ]
  rfl

private lemma four_mul_sq_le_exp_add_one_sq {R : ℝ} (hR : 0 ≤ R) :
    4 * R ^ 2 ≤ (Real.exp R + 1) ^ 2 := by
  have h1 : 1 + R / 2 ≤ Real.exp (R / 2) := by
    linarith [Real.add_one_le_exp (R / 2)]
  have h2 : (1 + R / 2) ^ 2 ≤ Real.exp R := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + R / 2) h1 2
    have hexp : Real.exp (R / 2) ^ 2 = Real.exp R := by
      rw [sq, ← Real.exp_add, add_halves]
    rwa [hexp] at hsq
  have h3 : 2 * R ≤ (1 + R / 2) ^ 2 + 1 := by
    nlinarith [sq_nonneg (R / 2 - 1)]
  have h4 : 2 * R ≤ Real.exp R + 1 := by linarith
  calc 4 * R ^ 2 = (2 * R) ^ 2 := by ring
    _ ≤ (Real.exp R + 1) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2

/-- Inductive finite-sample bound $\mathbb{E}\|\widehat{\theta}^{(t)} - \theta^\star\|^2 \le
\frac{e^R}{t + 1} \frac{V_{\boldsymbol{q}, R}}{\alpha_R^2}$ for all iterations $t \ge 0$. -/
theorem integral_norm_projSAIterate_sub_sq_le_div_succ {d : ℕ} {R μ : ℝ} (hμ : 0 < μ)
    {q : Fin d → ℝ} (hq : ∀ j, q j ∈ Set.Ioc (0 : ℝ) 1)
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsCovariateLaw μ P_X)
    {θStar θ₀ : EuclideanSpace ℝ (Fin d)}
    (hθStar : θStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (hθ₀ : θ₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) (t : ℕ) :
    (∫ samples, ‖projSAIterate R μ q θ₀ t samples - θStar‖ ^ 2
      ∂(iidObservedLaw t P_X θStar q)) ≤
      (Real.exp R / ((t : ℝ) + 1)) * (varianceProxy P_X q R / alphaModulus R μ ^ 2) := by
  let _ := hP.isProb
  have hR : 0 ≤ R := nonneg_of_mem_closedBall_zero hθStar
  induction t with
  | zero =>
    simp only [projSAIterate_zero, integral_const, probReal_univ, one_smul,
      Nat.cast_zero, zero_add, div_one]
    have hrhs_eq : Real.exp R * (varianceProxy P_X q R / alphaModulus R μ ^ 2) =
        ((Real.exp R + 1) ^ 2 / μ ^ 2) * varianceProxy P_X q R := by
      calc Real.exp R * (varianceProxy P_X q R / alphaModulus R μ ^ 2)
          = (Real.exp R / alphaModulus R μ ^ 2) * varianceProxy P_X q R := by ring
        _ = ((Real.exp R + 1) ^ 2 / μ ^ 2) * varianceProxy P_X q R := by
            rw [exp_add_one_sq_div_mu_sq_eq hμ.ne']
    rw [hrhs_eq]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [EuclideanSpace.real_norm_sq_eq, varianceProxy_def]
      simp
    · have hθ₀_norm : ‖θ₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hθ₀
      have hθStar_norm : ‖θStar‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hθStar
      have hdiff_sq : ‖θ₀ - θStar‖ ^ 2 ≤ 4 * R ^ 2 := by
        have hsub : ‖θ₀ - θStar‖ ≤ 2 * R := by
          linarith [norm_sub_le θ₀ θStar]
        calc ‖θ₀ - θStar‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsub 2
          _ = 4 * R ^ 2 := by ring
      have hd_one : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
      have hdμ : (d : ℝ) * μ ≤ 1 := by
        have hdim := dim_mul_mu_le_one hP
        linarith [hdim.1, hdim.2.1, hdim.2.2]
      have hμ_le_one : μ ≤ 1 := by nlinarith
      let j₀ : Fin d := ⟨0, hd⟩
      have h1_le_b : 1 ≤ coordVarFactor q R j₀ :=
        ((one_le_div (hq j₀).1).mpr (hq j₀).2).trans (one_div_le_coordVarFactor hq hR j₀)
      have hμ_le_term : μ ≤ (∫ x, x j₀ ^ 2 ∂P_X) * coordVarFactor q R j₀ := by
        have hcoord := hP.mu_le_coord_sq j₀
        nlinarith
      have hterm_le_vp : (∫ x, x j₀ ^ 2 ∂P_X) * coordVarFactor q R j₀ ≤
          varianceProxy P_X q R := by
        rw [varianceProxy_def]
        refine Finset.single_le_sum
          (f := fun j : Fin d ↦ (∫ x, x j ^ 2 ∂P_X) * coordVarFactor q R j)
          (fun j _ ↦ ?_) (Finset.mem_univ j₀)
        exact mul_nonneg (integral_nonneg fun x ↦ sq_nonneg _)
          ((div_nonneg zero_le_one (hq j).1.le).trans (one_div_le_coordVarFactor hq hR j))
      have hμ2_le_vp : μ ^ 2 ≤ varianceProxy P_X q R := by
        have hμ2_le_μ : μ ^ 2 ≤ μ := by nlinarith
        linarith
      have h1_le_div : 1 ≤ varianceProxy P_X q R / μ ^ 2 :=
        (one_le_div (sq_pos_of_pos hμ)).mpr hμ2_le_vp
      calc ‖θ₀ - θStar‖ ^ 2
          ≤ (Real.exp R + 1) ^ 2 * 1 := by
            linarith [four_mul_sq_le_exp_add_one_sq hR]
        _ ≤ (Real.exp R + 1) ^ 2 * (varianceProxy P_X q R / μ ^ 2) :=
            mul_le_mul_of_nonneg_left h1_le_div (sq_nonneg _)
        _ = ((Real.exp R + 1) ^ 2 / μ ^ 2) * varianceProxy P_X q R := by ring
  | succ t ih =>
    have hrec := integral_norm_projSAIterate_succ_sub_sq_le hμ hq hP hθStar hθ₀ t
    let K := Real.exp R * (varianceProxy P_X q R / alphaModulus R μ ^ 2)
    have hK_nn : 0 ≤ K :=
      mul_nonneg (Real.exp_pos R).le
        (div_nonneg (varianceProxy_nonneg hR hq hP) (sq_nonneg _))
    have hα_ne : alphaModulus R μ ≠ 0 := (alphaModulus_pos hμ).ne'
    have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have ht2_pos : (0 : ℝ) < (t : ℝ) + 2 := by positivity
    have ht1_ne : (t : ℝ) + 1 ≠ 0 := ht1_pos.ne'
    have ht2_ne : (t : ℝ) + 2 ≠ 0 := ht2_pos.ne'
    have hstep1 : ((t : ℝ) / ((t : ℝ) + 2)) *
          (∫ samples, ‖projSAIterate R μ q θ₀ t samples - θStar‖ ^ 2
            ∂(iidObservedLaw t P_X θStar q)) +
          (Real.exp R / (alphaModulus R μ ^ 2 * ((t : ℝ) + 2) ^ 2)) * varianceProxy P_X q R ≤
        K * ((t : ℝ) / (((t : ℝ) + 1) * ((t : ℝ) + 2)) + 1 / ((t : ℝ) + 2) ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left ih (div_nonneg (Nat.cast_nonneg t) ht2_pos.le)
      have hrew : ((t : ℝ) / ((t : ℝ) + 2)) *
            ((Real.exp R / ((t : ℝ) + 1)) * (varianceProxy P_X q R / alphaModulus R μ ^ 2)) +
            (Real.exp R / (alphaModulus R μ ^ 2 * ((t : ℝ) + 2) ^ 2)) * varianceProxy P_X q R =
          K * ((t : ℝ) / (((t : ℝ) + 1) * ((t : ℝ) + 2)) + 1 / ((t : ℝ) + 2) ^ 2) := by
        dsimp only [K]
        field_simp [hα_ne, ht1_ne, ht2_ne]
      linarith
    have hfrac : (t : ℝ) / (((t : ℝ) + 1) * ((t : ℝ) + 2)) + 1 / ((t : ℝ) + 2) ^ 2 ≤
        1 / ((t : ℝ) + 2) := by
      have hdiff : 1 / ((t : ℝ) + 2) -
          ((t : ℝ) / (((t : ℝ) + 1) * ((t : ℝ) + 2)) + 1 / ((t : ℝ) + 2) ^ 2) =
          1 / (((t : ℝ) + 1) * ((t : ℝ) + 2) ^ 2) := by
        field_simp [ht1_ne, ht2_ne]
        ring
      have hpos : 0 ≤ 1 / (((t : ℝ) + 1) * ((t : ℝ) + 2) ^ 2) := by positivity
      linarith
    refine (hrec.trans hstep1).trans ?_
    calc K * ((t : ℝ) / (((t : ℝ) + 1) * ((t : ℝ) + 2)) + 1 / ((t : ℝ) + 2) ^ 2)
        ≤ K * (1 / ((t : ℝ) + 2)) := mul_le_mul_of_nonneg_left hfrac hK_nn
      _ = (Real.exp R / (((t + 1 : ℕ) : ℝ) + 1)) *
            (varianceProxy P_X q R / alphaModulus R μ ^ 2) := by
          dsimp only [K]
          push_cast
          ring

/-! ### General inhomogeneous-MCAR rate and complete-case comparison -/

/-- General finite-sample mean-squared error upper bound for `projSAIterate` under inhomogeneous
MCAR observation probabilities $q \in (0, 1]^d$:
$$\mathbb{E}\|\widehat{\theta}^{(n)} - \theta^\star\|^2 \le
\frac{(e^R + 1)^2}{n \mu^2} V_{\boldsymbol{q}, R}.$$ -/
theorem projSAIterate_mse_le {d n : ℕ} (hn : 1 ≤ n) {R μ : ℝ} (hμ : 0 < μ)
    {q : Fin d → ℝ} (hq : ∀ j, q j ∈ Set.Ioc (0 : ℝ) 1)
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsCovariateLaw μ P_X)
    {θStar θ₀ : EuclideanSpace ℝ (Fin d)}
    (hθStar : θStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (hθ₀ : θ₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :
    (∫ samples, ‖projSAIterate R μ q θ₀ n samples - θStar‖ ^ 2
      ∂(iidObservedLaw n P_X θStar q)) ≤
      ((Real.exp R + 1) ^ 2 / ((n : ℝ) * μ ^ 2)) * varianceProxy P_X q R := by
  have hR : 0 ≤ R := nonneg_of_mem_closedBall_zero hθStar
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hinv_le : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) :=
    one_div_le_one_div_of_le hn_pos (by linarith)
  have hvp_nn := varianceProxy_nonneg hR hq hP
  refine (integral_norm_projSAIterate_sub_sq_le_div_succ hμ hq hP hθStar hθ₀ n).trans ?_
  calc (Real.exp R / ((n : ℝ) + 1)) * (varianceProxy P_X q R / alphaModulus R μ ^ 2)
      = (1 / ((n : ℝ) + 1)) * (Real.exp R / alphaModulus R μ ^ 2) * varianceProxy P_X q R := by
        ring
    _ = (1 / ((n : ℝ) + 1)) * ((Real.exp R + 1) ^ 2 / μ ^ 2) * varianceProxy P_X q R := by
        rw [exp_add_one_sq_div_mu_sq_eq hμ.ne']
    _ ≤ (1 / (n : ℝ)) * ((Real.exp R + 1) ^ 2 / μ ^ 2) * varianceProxy P_X q R := by
        refine mul_le_mul_of_nonneg_right ?_ hvp_nn
        exact mul_le_mul_of_nonneg_right hinv_le (div_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = ((Real.exp R + 1) ^ 2 / ((n : ℝ) * μ ^ 2)) * varianceProxy P_X q R := by ring

private lemma sum_integral_coord_sq_le_one {d : ℕ} {μ : ℝ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsCovariateLaw μ P_X) :
    ∑ j : Fin d, (∫ x, x j ^ 2 ∂P_X) ≤ 1 := by
  let _ := hP.isProb
  rw [← integral_finsetSum Finset.univ fun j _ ↦ hP.integrable_coord_sq j]
  have heq : (∫ x, (∑ j : Fin d, x j ^ 2) ∂P_X) = ∫ x, ‖x‖ ^ 2 ∂P_X := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [EuclideanSpace.real_norm_sq_eq]
  rw [heq]
  exact (dim_mul_mu_le_one hP).2.2

/-- Complete-case upper bound $V_{\boldsymbol{q}, R} \le (\prod_{j=1}^d q_j)^{-1}$ on the variance
proxy for any covariate law $P_X \in \mathcal{P}_\mu$. -/
theorem varianceProxy_le_inv_prod {d : ℕ} {R μ : ℝ} (hR : 0 ≤ R)
    {q : Fin d → ℝ} (hq : ∀ j, q j ∈ Set.Ioc (0 : ℝ) 1)
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsCovariateLaw μ P_X) :
    varianceProxy P_X q R ≤ 1 / ∏ j : Fin d, q j := by
  let _ := hP.isProb
  rw [varianceProxy_def]
  have hprod_pos : 0 < ∏ j : Fin d, q j := Finset.prod_pos fun j _ ↦ (hq j).1
  calc ∑ j : Fin d, (∫ x, x j ^ 2 ∂P_X) * coordVarFactor q R j
      ≤ ∑ j : Fin d, (∫ x, x j ^ 2 ∂P_X) * (1 / ∏ k : Fin d, q k) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun x ↦ sq_nonneg _)
        simpa only [one_div] using coordVarFactor_le_inv_prod hq hR j
    _ = (∑ j : Fin d, ∫ x, x j ^ 2 ∂P_X) * (1 / ∏ k : Fin d, q k) :=
        (Finset.sum_mul ..).symm
    _ ≤ 1 * (1 / ∏ k : Fin d, q k) :=
        mul_le_mul_of_nonneg_right (sum_integral_coord_sq_le_one hP)
          (div_nonneg zero_le_one hprod_pos.le)
    _ = 1 / ∏ j : Fin d, q j := one_mul _

/-- Complete-case product-probability comparison bound on the mean-squared error of
`projSAIterate`:
$$\mathbb{E}\|\widehat{\theta}^{(n)} - \theta^\star\|^2 \le
\frac{(e^R + 1)^2}{n \mu^2} \frac{1}{\prod_{j=1}^d q_j}.$$ -/
theorem projSAIterate_mse_le_inv_prod {d n : ℕ} (hn : 1 ≤ n) {R μ : ℝ} (hμ : 0 < μ)
    {q : Fin d → ℝ} (hq : ∀ j, q j ∈ Set.Ioc (0 : ℝ) 1)
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsCovariateLaw μ P_X)
    {θStar θ₀ : EuclideanSpace ℝ (Fin d)}
    (hθStar : θStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (hθ₀ : θ₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :
    (∫ samples, ‖projSAIterate R μ q θ₀ n samples - θStar‖ ^ 2
      ∂(iidObservedLaw n P_X θStar q)) ≤
      ((Real.exp R + 1) ^ 2 / ((n : ℝ) * μ ^ 2)) * (1 / ∏ j : Fin d, q j) := by
  have hR : 0 ≤ R := nonneg_of_mem_closedBall_zero hθStar
  refine (projSAIterate_mse_le hn hμ hq hP hθStar hθ₀).trans ?_
  exact mul_le_mul_of_nonneg_left (varianceProxy_le_inv_prod hR hq hP)
    (div_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg μ)))

/-! ### Homogeneous-MCAR rate corollaries and minimax risk upper bound -/

/-- Homogeneous-MCAR mean-squared error upper bound in terms of the least concave majorant
$\overline{\phi}_q$:
$$\mathbb{E}\|\widehat{\theta}^{(n)} - \theta^\star\|^2 \le
\frac{(e^R + 1)^2}{n q \mu^2} \exp\Bigl\{ (d - 1)\,\overline{\phi}_q\Bigl(
\frac{R}{2(d - 1)}\Bigr)\Bigr\}.$$ -/
theorem projSAIterate_mse_homog_le {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {R μ q : ℝ}
    (hμ : 0 < μ) (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsCovariateLaw μ P_X)
    {θStar θ₀ : EuclideanSpace ℝ (Fin d)}
    (hθStar : θStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (hθ₀ : θ₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :
    (∫ samples, ‖projSAIterate R μ (fun _ ↦ q) θ₀ n samples - θStar‖ ^ 2
      ∂(iidObservedLaw n P_X θStar (fun _ ↦ q))) ≤
      ((Real.exp R + 1) ^ 2 / ((n : ℝ) * q * μ ^ 2)) *
        Real.exp (((d : ℝ) - 1) * phiBar q (R / (2 * ((d : ℝ) - 1)))) := by
  let _ := hP.isProb
  have hR : 0 ≤ R := nonneg_of_mem_closedBall_zero hθStar
  let B := (1 / q) * Real.exp (((d : ℝ) - 1) * phiBar q (R / (2 * ((d : ℝ) - 1))))
  have hB_nn : 0 ≤ B := mul_nonneg (div_nonneg zero_le_one hq.1.le) (Real.exp_pos _).le
  have hvp_le : varianceProxy P_X (fun _ ↦ q) R ≤ B := by
    rw [varianceProxy_def]
    calc ∑ j : Fin d, (∫ x, x j ^ 2 ∂P_X) * coordVarFactor (fun _ ↦ q) R j
        ≤ ∑ j : Fin d, (∫ x, x j ^ 2 ∂P_X) * B := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (coordVarFactor_const_le hd hR hq j)
            (integral_nonneg fun x ↦ sq_nonneg _)
      _ = (∑ j : Fin d, ∫ x, x j ^ 2 ∂P_X) * B := (Finset.sum_mul ..).symm
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right (sum_integral_coord_sq_le_one hP) hB_nn
      _ = B := one_mul B
  refine (projSAIterate_mse_le hn hμ (fun _ ↦ hq) hP hθStar hθ₀).trans ?_
  calc ((Real.exp R + 1) ^ 2 / ((n : ℝ) * μ ^ 2)) * varianceProxy P_X (fun _ ↦ q) R
      ≤ ((Real.exp R + 1) ^ 2 / ((n : ℝ) * μ ^ 2)) * B :=
        mul_le_mul_of_nonneg_left hvp_le
          (div_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg μ)))
    _ = ((Real.exp R + 1) ^ 2 / ((n : ℝ) * q * μ ^ 2)) *
          Real.exp (((d : ℝ) - 1) * phiBar q (R / (2 * ((d : ℝ) - 1)))) := by
        dsimp only [B]
        ring

/-- Low-dimensional homogeneous-MCAR rate bound: when $R > 2(d - 1)$, the least concave majorant
saturates at $\log(1 / q)$ and the upper bound simplifies to $(e^R + 1)^2 / (n q^d \mu^2)$. -/
theorem projSAIterate_mse_homog_of_two_mul_sub_one_lt {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {R μ q : ℝ} (hlow : 2 * ((d : ℝ) - 1) < R) (hμ : 0 < μ) (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} (hP : IsCovariateLaw μ P_X)
    {θStar θ₀ : EuclideanSpace ℝ (Fin d)}
    (hθStar : θStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (hθ₀ : θ₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :
    (∫ samples, ‖projSAIterate R μ (fun _ ↦ q) θ₀ n samples - θStar‖ ^ 2
      ∂(iidObservedLaw n P_X θStar (fun _ ↦ q))) ≤
      (Real.exp R + 1) ^ 2 / ((n : ℝ) * q ^ d * μ ^ 2) := by
  refine (projSAIterate_mse_homog_le hd hn hμ hq hP hθStar hθ₀).trans_eq ?_
  rcases eq_or_lt_of_le hd with rfl | hd2
  · simp
  · have hd_sub_pos : (0 : ℝ) < 2 * ((d : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      linarith
    have hgt1 : 1 < R / (2 * ((d : ℝ) - 1)) := (one_lt_div hd_sub_pos).mpr hlow
    rw [phiBar_of_one_le hq hgt1.le]
    have hcast : (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hd, Nat.cast_one]
    have hexp : Real.exp (((d : ℝ) - 1) * Real.log (1 / q)) = 1 / q ^ (d - 1) := by
      rw [hcast, Real.exp_nat_mul, Real.exp_log (div_pos zero_lt_one hq.1), one_div_pow]
    have hqpow : q * q ^ (d - 1) = q ^ d := by
      conv_rhs => rw [← Nat.sub_add_cancel hd]
      rw [pow_succ, mul_comm]
    rw [hexp]
    have hq_ne : q ≠ 0 := hq.1.ne'
    have hqd_ne : q ^ (d - 1) ≠ 0 := pow_ne_zero (d - 1) hq_ne
    rw [← hqpow]
    field_simp [hq_ne, hqd_ne]

/-- Perspective monotonicity inequality $(d - 1)\,\overline{\phi}_q\bigl(\frac{R}{2(d - 1)}\bigr)
\le \frac{1}{\mu}\,\overline{\phi}_q\bigl(\frac{R\mu}{2}\bigr)$ whenever $1 \le d$ and
$d \mu \le 1$. -/
theorem mul_sub_one_phiBar_le_div_mu {d : ℕ} (hd : 1 ≤ d) {R μ q : ℝ} (hR : 0 ≤ R)
    (hμ : 0 < μ) (hq : q ∈ Set.Ioc (0 : ℝ) 1) (hdμ : (d : ℝ) * μ ≤ 1) :
    ((d : ℝ) - 1) * phiBar q (R / (2 * ((d : ℝ) - 1))) ≤
      (1 / μ) * phiBar q (R * μ / 2) := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · simp only [Nat.cast_one, sub_self, zero_mul]
    exact mul_nonneg (div_nonneg zero_le_one hμ.le)
      (phiBar_nonneg hq (div_nonneg (mul_nonneg hR hμ.le) zero_le_two))
  · have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      linarith
    have hd_le_inv : (d : ℝ) ≤ 1 / μ := (le_div_iff₀ hμ).mpr hdμ
    have hmono := monotoneOn_Ioi_xiEnvelope hR hq hd1_pos (div_pos zero_lt_one hμ)
      (by linarith)
    rw [xiEnvelope_def, xiEnvelope_def] at hmono
    have harg : R / (2 * (1 / μ)) = R * μ / 2 := by
      field_simp [hμ.ne']
    rwa [harg] at hmono

private lemma exp_add_one_sq_le_four_mul_exp_two_mul {R : ℝ} (hR : 0 ≤ R) :
    (Real.exp R + 1) ^ 2 ≤ 4 * Real.exp (2 * R) := by
  have hle : Real.exp R + 1 ≤ 2 * Real.exp R := by
    linarith [Real.one_le_exp hR]
  have hsq : (Real.exp R + 1) ^ 2 ≤ (2 * Real.exp R) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hle 2
  have hexp2 : Real.exp (2 * R) = Real.exp R ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  linarith

/-- Universal three-regime homogeneous-MCAR mean-squared error upper bound for `projSAIterate`
across all regimes of $(R\mu, \sqrt{q}, 1)$. -/
theorem exists_projSAIterate_mse_homog_simplified :
    ∃ C > 0, ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
      ∀ {R μ q : ℝ}, 0 < μ → q ∈ Set.Ioc (0 : ℝ) 1 →
      ∀ {P_X : Measure (EuclideanSpace ℝ (Fin d))}, IsCovariateLaw μ P_X →
      ∀ {θStar θ₀ : EuclideanSpace ℝ (Fin d)},
        θStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R →
        θ₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R →
        (∫ samples, ‖projSAIterate R μ (fun _ ↦ q) θ₀ n samples - θStar‖ ^ 2
          ∂(iidObservedLaw n P_X θStar (fun _ ↦ q))) ≤
          (4 * Real.exp (2 * R) / ((n : ℝ) * q * μ ^ 2)) *
            Real.exp (simplifiedRegimeExponent C R μ q) := by
  rcases div_mu_mul_phiBar_le_simplified with ⟨C, hC_pos, hC_simpl⟩
  refine ⟨C, hC_pos, ?_⟩
  intro d n hd hn R μ q hμ hq P_X hP θStar θ₀ hθStar hθ₀
  have hR : 0 ≤ R := nonneg_of_mem_closedBall_zero hθStar
  have hdμ : (d : ℝ) * μ ≤ 1 := by
    have hdim := dim_mul_mu_le_one hP
    linarith [hdim.1, hdim.2.1, hdim.2.2]
  have hexp_le : Real.exp (((d : ℝ) - 1) * phiBar q (R / (2 * ((d : ℝ) - 1)))) ≤
      Real.exp (simplifiedRegimeExponent C R μ q) :=
    Real.exp_le_exp.mpr ((mul_sub_one_phiBar_le_div_mu hd hR hμ hq hdμ).trans
      (hC_simpl hR hμ hq))
  have hden_nn : 0 ≤ (n : ℝ) * q * μ ^ 2 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hq.1.le) (sq_nonneg μ)
  have hpref_le : (Real.exp R + 1) ^ 2 / ((n : ℝ) * q * μ ^ 2) ≤
      4 * Real.exp (2 * R) / ((n : ℝ) * q * μ ^ 2) :=
    div_le_div_of_nonneg_right (exp_add_one_sq_le_four_mul_exp_two_mul hR) hden_nn
  refine (projSAIterate_mse_homog_le hd hn hμ hq hP hθStar hθ₀).trans ?_
  exact mul_le_mul hpref_le hexp_le (Real.exp_pos _).le
    (div_nonneg (by positivity) hden_nn)

/-- Dimension-free minimax risk upper bound on $\mathfrak{R}_n(R, \mu, q)$ attained by zero-
initialized projected stochastic approximation across all dimensions $d \ge 1$. -/
theorem exists_minimaxRiskHomog_upper_bound :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      ∀ {R μ q : ℝ}, 0 ≤ R → 0 < μ → q ∈ Set.Ioc (0 : ℝ) 1 →
        minimaxRiskHomog n R μ q ≤
          (4 * Real.exp (2 * R) / ((n : ℝ) * q * μ ^ 2)) *
            Real.exp (simplifiedRegimeExponent C R μ q) := by
  rcases exists_projSAIterate_mse_homog_simplified with ⟨C, hC_pos, hC_mse⟩
  refine ⟨C, hC_pos, ?_⟩
  intro n hn R μ q hR hμ hq
  let B := (4 * Real.exp (2 * R) / ((n : ℝ) * q * μ ^ 2)) *
    Real.exp (simplifiedRegimeExponent C R μ q)
  have hB_nn : 0 ≤ B :=
    mul_nonneg
      (div_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hq.1.le) (sq_nonneg μ)))
      (Real.exp_pos _).le
  refine minimaxRiskHomog_le_of_deterministic_family n R μ q hB_nn
    (fun d ↦ projSAIterate R μ (fun _ ↦ q) 0 n)
    (fun d ↦ measurable_projSAIterate R μ (fun _ ↦ q) 0 n)
    (fun d _ m ↦ ?_)
    (fun d hd m ↦ ?_)
  · let _ := m.2.1.isProb
    exact integrable_norm_projSAIterate_sub_sq hR m.1.2 (Metric.mem_closedBall_self hR) n
  · exact hC_mse hd hn hμ hq m.2.1 m.2.2 (Metric.mem_closedBall_self hR)

end Papers.arxiv_2610_07292
