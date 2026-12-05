module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Oikonomou, Nicolas Loizou,
   "Curvature-Scaled Sharpness-Aware Minimization: Convergence Beyond Smoothness",
   arXiv:2610.29192 (arXiv:2610.29192v1), https://arxiv.org/abs/2610.29192. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2610_29192.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Admissible Curvature Step Geometry, Descent, and Recursion (`arXiv:2610.29192v1`)

Local exponential remainder bounds, optimality gap lower bounds, perturbation geometry, uniform
relative gradient distortion control, per-step objective descent, convex Fejér contraction, and
quadratic-decrease sequence recursion for Curvature-Scaled Sharpness-Aware Minimization (CS-SAM)
under an arbitrary $\kappa$-admissible curvature scale, from Dimitris Oikonomou and Nicolas
Loizou, *Curvature-Scaled Sharpness-Aware Minimization: Convergence Beyond Smoothness*
(`arXiv:2610.29192v1`, `main.tex`). All declarations are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Exponential remainders: `expSlope_eq_integral`, `expSlope_pos`, `monotone_expSlope`,
  `monotoneOn_expSlope_Ici`, `expRemOmega_eq_integral_mul_expSlope`, `expRemOmega_pos`,
  `monotone_expRemOmega`, `monotoneOn_expRemOmega_Ici`, `rho_lt_log_two_of_csSamChi_pos`.
- Local bounds & optimality gap: `norm_gradient_add_sub_le`, `abs_apply_add_sub_sub_inner_le`,
  `apply_add_le_add_inner_add`, `lem_local`, `lem_gap`, `norm_gradient_sq_div_le_sub_infVal_div`.
- Perturbation geometry & distortion: `csSamPerturb_scale_le`,
  `exp_neg_mul_le_csSamPerturb_scale`, `norm_gradient_csSamPerturb_sub_le`,
  `norm_gradient_csSamPerturb_le`, `inner_gradient_csSamPerturb_ge`, `lem_geometry`,
  `relGradDistortion_csSamPerturb_le`, `thm_relative_control`,
  `relGradDistortion_csSamIter_lt_one`.
- Descent, Fejér contraction & recursion: `apply_csSamStep_le`, `apply_csSamStep_le_sub_div`,
  `lem_descent`, `antitone_csSamIter_sub_infVal`, `add_inner_gradient_le_of_convexOn`,
  `norm_csSamStep_sub_sq_le`, `lem_fejer`, `norm_csSamIter_sub_le`, `lem_recursion`.

## Source correspondence

- ,  (`main.tex` L315, L332, L573–577):
  `expSlope_pos`, `monotoneOn_expSlope_Ici`, `expRemOmega_pos`, `monotoneOn_expRemOmega_Ici`,
  `rho_lt_log_two_of_csSamChi_pos`.
- ,  (`main.tex` L596–635): `expSlope_eq_integral`,
  `expRemOmega_eq_integral_mul_expSlope`, `norm_gradient_add_sub_le`,
  `abs_apply_add_sub_sub_inner_le`, `apply_add_le_add_inner_add`, `lem_local`.
- ,  (`main.tex` L637–663): `lem_gap`,
  `norm_gradient_sq_div_le_sub_infVal_div`.
- , ,  (`main.tex` L665–703):
  `exp_neg_mul_le_csSamPerturb_scale`, `csSamPerturb_scale_le`,
  `norm_gradient_csSamPerturb_sub_le`, `norm_gradient_csSamPerturb_le`,
  `inner_gradient_csSamPerturb_ge`, `lem_geometry`.
-  (`main.tex` L305–315, L1108–1120):
  `relGradDistortion_csSamPerturb_le`, `thm_relative_control`,
  `relGradDistortion_csSamIter_lt_one`.
- ,  (`main.tex` L705–739): `apply_csSamStep_le`,
  `apply_csSamStep_le_sub_div`, `lem_descent`, `antitone_csSamIter_sub_infVal`.
- ,  (`main.tex` L741–791):
  `add_inner_gradient_le_of_convexOn`, `norm_csSamStep_sub_sq_le`, `lem_fejer`,
  `norm_csSamIter_sub_le`.
-  (`main.tex` L883–905): `lem_recursion`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2610_29192

/-! ### Exponential remainder integral formulas, positivity, and monotonicity -/

section ExpRemainders

/-- Integral representation $\mathrm{expSlope}(u) = \int_0^1 e^{su}\,ds$ on $\mathbb{R}$. -/
theorem expSlope_eq_integral (u : ℝ) : expSlope u = ∫ s in (0 : ℝ)..1, Real.exp (s * u) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · rw [expSlope_of_ne_zero hu]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ Real.exp (t * u) / u) (Real.exp (s * u)) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun t ↦ t * u) u s := by simpa using (hasDerivAt_id s).mul_const u
      have h2 := ((Real.hasDerivAt_exp (s * u)).comp s h1).div_const u
      rwa [mul_div_cancel_right₀ _ hu] at h2
    have hint : IntervalIntegrable (fun s ↦ Real.exp (s * u)) volume 0 1 :=
      (Real.continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp [sub_div]

/-- Strict positivity $0 < \mathrm{expSlope}(u)$ for every $u \in \mathbb{R}$. -/
theorem expSlope_pos (u : ℝ) : 0 < expSlope u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [expSlope_of_ne_zero hu.ne]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hu)) hu
  · simp
  · rw [expSlope_of_ne_zero hu.ne']
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)) hu

/-- Global monotonicity of `expSlope` on `ℝ`. -/
theorem monotone_expSlope : Monotone expSlope := fun u v huv ↦ by
  rw [expSlope_eq_integral u, expSlope_eq_integral v]
  exact intervalIntegral.integral_mono_on zero_le_one
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1)
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1)
    fun _ hs ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huv hs.1)

/-- Monotonicity of `expSlope` on `[0, ∞)`. -/
theorem monotoneOn_expSlope_Ici : MonotoneOn expSlope (Ici 0) :=
  monotone_expSlope.monotoneOn (Ici 0)

private lemma mul_expSlope_scale {u : ℝ} (hu : u ≠ 0) (s : ℝ) :
    s * expSlope (s * u) = (Real.exp (s * u) - 1) / u := by
  rw [eq_div_iff hu]; linear_combination mul_expSlope (s * u)

private lemma continuous_mul_expSlope_scale (u : ℝ) :
    Continuous (fun s : ℝ ↦ s * expSlope (s * u)) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simpa using continuous_id'
  · rw [show (fun s : ℝ ↦ s * expSlope (s * u)) = fun s ↦ (Real.exp (s * u) - 1) / u from
      funext (mul_expSlope_scale hu)]
    exact ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).sub
      continuous_const).div_const u

/-- Integral formula $\omega(u) = \int_0^1 s\,\mathrm{expSlope}(su)\,ds$ on $\mathbb{R}$. -/
theorem expRemOmega_eq_integral_mul_expSlope (u : ℝ) :
    expRemOmega u = ∫ s in (0 : ℝ)..1, s * expSlope (s * u) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [integral_id]
  · rw [expRemOmega_of_ne_zero hu]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ (Real.exp (t * u) / u - t) / u) (s * expSlope (s * u)) s :=
      fun s _ ↦ by
        have h1 : HasDerivAt (fun t ↦ t * u) u s := by simpa using (hasDerivAt_id s).mul_const u
        have h2 := ((Real.hasDerivAt_exp (s * u)).comp s h1).div_const u
        rw [mul_div_cancel_right₀ _ hu] at h2
        have h3 := (h2.sub (hasDerivAt_id s)).div_const u
        rwa [← mul_expSlope_scale hu s] at h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_mul_expSlope_scale u).intervalIntegrable 0 1)]
    simp only [one_mul, zero_mul, Real.exp_zero, sub_zero]; field_simp [hu]; ring

/-- Strict positivity $0 < \omega(u)$ of `expRemOmega` for every $u \in \mathbb{R}$. -/
theorem expRemOmega_pos (u : ℝ) : 0 < expRemOmega u := by
  rcases eq_or_ne u 0 with rfl | hu
  · norm_num [expRemOmega_zero]
  · rw [expRemOmega_of_ne_zero hu]
    exact div_pos (by linarith [Real.add_one_lt_exp hu]) (sq_pos_of_ne_zero hu)

/-- Global monotonicity of `expRemOmega` on `ℝ`. -/
theorem monotone_expRemOmega : Monotone expRemOmega := fun u v huv ↦ by
  rw [expRemOmega_eq_integral_mul_expSlope u, expRemOmega_eq_integral_mul_expSlope v]
  exact intervalIntegral.integral_mono_on zero_le_one
    ((continuous_mul_expSlope_scale u).intervalIntegrable 0 1)
    ((continuous_mul_expSlope_scale v).intervalIntegrable 0 1)
    fun _ hs ↦ mul_le_mul_of_nonneg_left
      (monotone_expSlope (mul_le_mul_of_nonneg_left huv hs.1)) hs.1

/-- Monotonicity of `expRemOmega` on `[0, ∞)`. -/
theorem monotoneOn_expRemOmega_Ici : MonotoneOn expRemOmega (Ici 0) :=
  monotone_expRemOmega.monotoneOn (Ici 0)

/-- Positivity of $\chi(\rho, \gamma) > 0$ with $\gamma > 0$ forces $\rho < \log 2$. -/
theorem rho_lt_log_two_of_csSamChi_pos {ρ γ : ℝ} (hγ : 0 < γ) (hχ : 0 < csSamChi ρ γ) :
    ρ < Real.log 2 := by
  rw [csSamChi_apply] at hχ
  have hprod := mul_pos (mul_pos hγ (expRemOmega_pos γ)) (Real.exp_pos (3 * ρ))
  have hlog := Real.log_lt_log (Real.exp_pos ρ) (by linarith : Real.exp ρ < 2)
  rwa [Real.log_exp] at hlog

end ExpRemainders

/-! ### Local gradient difference and Taylor remainder under an admissible scale -/

section LocalBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma kappa_mul_div_mul_norm_gradient_le {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (hM : IsAdmissibleCurvatureScale κ f M) {c : ℝ} (hc : 0 ≤ c) (z : H) :
    κ * ((c / M z) * ‖gradient f z‖) ≤ c := by
  have hMz : 0 < M z := hM.pos z
  calc κ * ((c / M z) * ‖gradient f z‖) = c * (κ * ‖gradient f z‖ / M z) := by ring
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left ((div_le_one hMz).mpr (hM.mul_norm_gradient_le z)) hc
    _ = c := mul_one c

/-- Under a $\kappa$-admissible scale $M$ for $f$, the gradient increment along $d$ satisfies
$\|\nabla f(x + d) - \nabla f(x)\| \le M(x)\,\mathrm{expSlope}(\kappa\|d\|)\,\|d\|$. -/
theorem norm_gradient_add_sub_le {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (hM : IsAdmissibleCurvatureScale κ f M) (x d : H) :
    ‖gradient f (x + d) - gradient f x‖ ≤ M x * expSlope (κ * ‖d‖) * ‖d‖ := by
  let γ : ℝ → H := fun s ↦ x + s • d
  have hgrad_c1 : ContDiff ℝ 1 (gradient f) := hM.contDiff.gradient_right (m := 1) (by norm_num)
  have hgrad_diff : Differentiable ℝ (gradient f) := hgrad_c1.differentiable one_ne_zero
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ d s := fun s ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const d).const_add x
  have hhess_cont : Continuous (fun s ↦ fderiv ℝ (gradient f) (γ s) d) :=
    ((hgrad_c1.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hftc : gradient f (x + d) - gradient f x =
      ∫ s in (0 : ℝ)..1, fderiv ℝ (gradient f) (γ s) d := by
    simpa [γ] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hgrad_diff (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s))
      (hhess_cont.intervalIntegrable 0 1)).symm
  have hbound_cont : Continuous (fun s : ℝ ↦ M x * ‖d‖ * Real.exp (s * (κ * ‖d‖))) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))
  calc ‖gradient f (x + d) - gradient f x‖
      ≤ ∫ s in (0 : ℝ)..1, ‖fderiv ℝ (gradient f) (γ s) d‖ := by
        rw [hftc]; exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ s in (0 : ℝ)..1, M x * ‖d‖ * Real.exp (s * (κ * ‖d‖)) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hhess_cont.norm.intervalIntegrable 0 1) (hbound_cont.intervalIntegrable 0 1)
          fun s hs ↦ ?_
        have hMs : M (γ s) ≤ M x * Real.exp (s * (κ * ‖d‖)) := by
          have hn : ‖γ s - x‖ = s * ‖d‖ := by
            simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
          simpa [hn, mul_left_comm, mul_assoc] using hM.apply_le_mul_exp x (γ s)
        exact ((ContinuousLinearMap.le_opNorm _ d).trans (mul_le_mul_of_nonneg_right
          ((hM.norm_fderiv_gradient_le (γ s)).trans hMs) (norm_nonneg d))).trans_eq (by ring)
    _ = M x * expSlope (κ * ‖d‖) * ‖d‖ := by
        rw [intervalIntegral.integral_const_mul, ← expSlope_eq_integral]; ring

/-- Under a $\kappa$-admissible scale $M$ for $f$, the first-order Taylor remainder satisfies
$|f(x + d) - f(x) - \langle \nabla f(x), d \rangle| \le M(x)\,\omega(\kappa\|d\|)\,\|d\|^2$. -/
theorem abs_apply_add_sub_sub_inner_le {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (hM : IsAdmissibleCurvatureScale κ f M) (x d : H) :
    |f (x + d) - f x - ⟪gradient f x, d⟫_ℝ| ≤ M x * expRemOmega (κ * ‖d‖) * ‖d‖ ^ 2 := by
  let γ : ℝ → H := fun s ↦ x + s • d
  let ψ : ℝ → ℝ := fun s ↦ f (γ s) - s * ⟪gradient f x, d⟫_ℝ
  have hf_diff : Differentiable ℝ f := hM.contDiff.differentiable (by norm_num)
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt ψ ⟪gradient f (γ s) - gradient f x, d⟫_ℝ s :=
    fun s _ ↦ by
      have hγ_d : HasDerivAt γ d s := by
        simpa only [one_smul] using ((hasDerivAt_id' s).smul_const d).const_add x
      have hf_d := (hf_diff (γ s)).hasGradientAt.hasFDerivAt.comp_hasDerivAt s hγ_d
      rw [InnerProductSpace.toDual_apply_apply] at hf_d
      have hlin_d : HasDerivAt (fun t : ℝ ↦ t * ⟪gradient f x, d⟫_ℝ) ⟪gradient f x, d⟫_ℝ s := by
        simpa using (hasDerivAt_id s).mul_const ⟪gradient f x, d⟫_ℝ
      rw [inner_sub_left]; exact hf_d.sub hlin_d
  have hψ'_cont : Continuous (fun s ↦ ⟪gradient f (γ s) - gradient f x, d⟫_ℝ) :=
    (((hM.contDiff.continuous_gradient (by norm_num)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const).inner
      continuous_const
  have hftc : f (x + d) - f x - ⟪gradient f x, d⟫_ℝ =
      ∫ s in (0 : ℝ)..1, ⟪gradient f (γ s) - gradient f x, d⟫_ℝ := by
    have hsub := (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hψ'_cont.intervalIntegrable 0 1)).symm
    dsimp only [ψ, γ] at hsub
    rw [one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero] at hsub; linarith
  have hbound_cont : Continuous (fun s : ℝ ↦ M x * ‖d‖ ^ 2 * (s * expSlope (s * (κ * ‖d‖)))) :=
    continuous_const.mul (continuous_mul_expSlope_scale (κ * ‖d‖))
  calc |f (x + d) - f x - ⟪gradient f x, d⟫_ℝ|
      ≤ ∫ s in (0 : ℝ)..1, ‖⟪gradient f (γ s) - gradient f x, d⟫_ℝ‖ := by
        rw [hftc, ← Real.norm_eq_abs]
        exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ s in (0 : ℝ)..1, M x * ‖d‖ ^ 2 * (s * expSlope (s * (κ * ‖d‖))) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hψ'_cont.norm.intervalIntegrable 0 1) (hbound_cont.intervalIntegrable 0 1)
          fun s hs ↦ ?_
        have hsd : ‖s • d‖ = s * ‖d‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
        have hg_le := norm_gradient_add_sub_le hM x (s • d)
        rw [hsd, show κ * (s * ‖d‖) = s * (κ * ‖d‖) by ring] at hg_le
        rw [Real.norm_eq_abs]
        exact ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right hg_le (norm_nonneg d))).trans_eq (by ring)
    _ = M x * expRemOmega (κ * ‖d‖) * ‖d‖ ^ 2 := by
        rw [intervalIntegral.integral_const_mul, ← expRemOmega_eq_integral_mul_expSlope]; ring

/-- Upper Taylor bound $f(x + d) \le f(x) + \langle \nabla f(x), d \rangle + M(x)\,\omega(\kappa
\|d\|)\,\|d\|^2$ under a $\kappa$-admissible curvature scale $M$. -/
theorem apply_add_le_add_inner_add {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (hM : IsAdmissibleCurvatureScale κ f M) (x d : H) :
    f (x + d) ≤ f x + ⟪gradient f x, d⟫_ℝ + M x * expRemOmega (κ * ‖d‖) * ‖d‖ ^ 2 := by
  linarith [(le_abs_self _).trans (abs_apply_add_sub_sub_inner_le hM x d)]

/-- Combined local gradient-increment and Taylor-remainder bounds for $\kappa$-admissible $M$. -/
theorem lem_local {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (hM : IsAdmissibleCurvatureScale κ f M) (x d : H) :
    ‖gradient f (x + d) - gradient f x‖ ≤ M x * expSlope (κ * ‖d‖) * ‖d‖ ∧
      |f (x + d) - f x - ⟪gradient f x, d⟫_ℝ| ≤ M x * expRemOmega (κ * ‖d‖) * ‖d‖ ^ 2 :=
  ⟨norm_gradient_add_sub_le hM x d, abs_apply_add_sub_sub_inner_le hM x d⟩

end LocalBounds

/-! ### Optimality gap lower bound under an admissible curvature scale -/

section GapBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma mul_norm_gradient_sq_div_le_sub_infVal_of_nonneg {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (hM : IsAdmissibleCurvatureScale κ f M) (hbdd : BddBelow (range f)) {α : ℝ} (hα : 0 ≤ α)
    (x : H) : (1 + 2 * α - Real.exp α) * (‖gradient f x‖ ^ 2 / M x) ≤ f x - infVal f := by
  let d : H := -(α / M x) • gradient f x
  have hMx_pos : 0 < M x := hM.pos x
  have hd_norm : ‖d‖ = (α / M x) * ‖gradient f x‖ := by
    dsimp only [d]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg hα hMx_pos.le)]
  have homega : expRemOmega (κ * ‖d‖) ≤ expRemOmega α :=
    monotoneOn_expRemOmega_Ici (mul_nonneg hM.κ_nonneg (norm_nonneg d)) hα
      (hd_norm ▸ kappa_mul_div_mul_norm_gradient_le hM hα x)
  have hinner : ⟪gradient f x, d⟫_ℝ = -α * (‖gradient f x‖ ^ 2 / M x) := by
    simp only [d, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hquad : M x * expRemOmega (κ * ‖d‖) * ‖d‖ ^ 2 ≤
      (α ^ 2 * expRemOmega α) * (‖gradient f x‖ ^ 2 / M x) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left homega hMx_pos.le)
      (sq_nonneg _)).trans_eq (by rw [hd_norm]; field_simp [hMx_pos.ne'])
  have hident : (1 + 2 * α - Real.exp α) * (‖gradient f x‖ ^ 2 / M x) =
      (α - α ^ 2 * expRemOmega α) * (‖gradient f x‖ ^ 2 / M x) := by rw [sub_sq_mul_expRemOmega]
  linarith [apply_add_le_add_inner_add hM x d, infVal_le hbdd (x + d)]

/-- Optimality gap lower bound $(2 \log 2 - 1)\,\|\nabla f(x)\|^2 / M(x) \le f(x) - f_\star$
for every $\kappa$-admissible curvature scale $M$ on a lower-bounded objective $f$. -/
theorem lem_gap {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (hM : IsAdmissibleCurvatureScale κ f M) (hbdd : BddBelow (range f)) (x : H) :
    (2 * Real.log 2 - 1) * (‖gradient f x‖ ^ 2 / M x) ≤ f x - infVal f := by
  have h := mul_norm_gradient_sq_div_le_sub_infVal_of_nonneg hM hbdd
    (Real.log_nonneg one_le_two) x
  rw [Real.exp_log two_pos] at h; linarith

/-- Divided optimality gap bound $\|\nabla f(x)\|^2 / M(x) \le (f(x) - f_\star) / (2\log 2 - 1)$.
-/
theorem norm_gradient_sq_div_le_sub_infVal_div {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (hM : IsAdmissibleCurvatureScale κ f M) (hbdd : BddBelow (range f)) (x : H) :
    ‖gradient f x‖ ^ 2 / M x ≤ (f x - infVal f) / (2 * Real.log 2 - 1) :=
  (le_div_iff₀' two_mul_log_two_sub_one_pos).mpr (lem_gap hM hbdd x)

end GapBound

/-! ### Perturbation geometry and uniform relative gradient distortion control -/

section PerturbationGeometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma mul_norm_csSamPerturb_sub_le {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (hM : IsAdmissibleCurvatureScale κ f M) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : H) :
    κ * ‖csSamPerturb f M ρ x - x‖ ≤ ρ := by
  rw [csSamPerturb_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hρ (hM.nonneg x))]
  exact kappa_mul_div_mul_norm_gradient_le hM hρ x

/-- Upper scale stability $M(y) \le e^\rho M(x)$ at $y = \mathrm{csSamPerturb}\,f\,M\,\rho\,x$. -/
theorem csSamPerturb_scale_le {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (hM : IsAdmissibleCurvatureScale κ f M) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : H) :
    M (csSamPerturb f M ρ x) ≤ Real.exp ρ * M x :=
  ((hM.apply_le_mul_exp x (csSamPerturb f M ρ x)).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_norm_csSamPerturb_sub_le hM hρ x)) (hM.nonneg x))).trans_eq
    (mul_comm _ _)

/-- Lower scale stability $e^{-\rho} M(x) \le M(y)$ at $y = \mathrm{csSamPerturb}\,f\,M\,\rho\,x$.
-/
theorem exp_neg_mul_le_csSamPerturb_scale {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (hM : IsAdmissibleCurvatureScale κ f M) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : H) :
    Real.exp (-ρ) * M x ≤ M (csSamPerturb f M ρ x) := by
  let y := csSamPerturb f M ρ x
  have hrev : M x ≤ M y * Real.exp ρ := by
    have h1 := hM.apply_le_mul_exp y x; rw [norm_sub_rev] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_norm_csSamPerturb_sub_le hM hρ x)) (hM.nonneg y))
  exact (mul_le_mul_of_nonneg_left hrev (Real.exp_nonneg (-ρ))).trans_eq
    (by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one])

/-- Gradient perturbation error $\|\nabla f(y) - \nabla f(x)\| \le (e^\rho - 1)\|\nabla f(x)\|$
at $y = \mathrm{csSamPerturb}\,f\,M\,\rho\,x$ for $\rho \ge 0$ and $\kappa$-admissible $M$. -/
theorem norm_gradient_csSamPerturb_sub_le {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (hM : IsAdmissibleCurvatureScale κ f M) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : H) :
    ‖gradient f (csSamPerturb f M ρ x) - gradient f x‖ ≤ (Real.exp ρ - 1) * ‖gradient f x‖ := by
  let d : H := (ρ / M x) • gradient f x
  have hMx_pos : 0 < M x := hM.pos x
  have hd_eq : csSamPerturb f M ρ x = x + d := csSamPerturb_apply f M ρ x
  have hd_norm : ‖d‖ = (ρ / M x) * ‖gradient f x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hρ hMx_pos.le)]
  have hslope : expSlope (κ * ‖d‖) ≤ expSlope ρ :=
    monotone_expSlope (by simpa [hd_eq] using mul_norm_csSamPerturb_sub_le hM hρ x)
  calc ‖gradient f (csSamPerturb f M ρ x) - gradient f x‖
      ≤ M x * expSlope (κ * ‖d‖) * ‖d‖ := by rw [hd_eq]; exact norm_gradient_add_sub_le hM x d
    _ ≤ M x * expSlope ρ * ‖d‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hslope hMx_pos.le) (norm_nonneg d)
    _ = (Real.exp ρ - 1) * ‖gradient f x‖ := by
        rw [hd_norm, ← mul_expSlope]; field_simp [hMx_pos.ne']

/-- Perturbed gradient norm bound $\|\nabla f(y)\| \le e^\rho \|\nabla f(x)\|$ at
$y = \mathrm{csSamPerturb}\,f\,M\,\rho\,x$ for $\rho \ge 0$ and $\kappa$-admissible $M$. -/
theorem norm_gradient_csSamPerturb_le {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (hM : IsAdmissibleCurvatureScale κ f M) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : H) :
    ‖gradient f (csSamPerturb f M ρ x)‖ ≤ Real.exp ρ * ‖gradient f x‖ := by
  have htri := norm_add_le (gradient f x) (gradient f (csSamPerturb f M ρ x) - gradient f x)
  rw [add_sub_cancel] at htri; linarith [norm_gradient_csSamPerturb_sub_le hM hρ x]

private lemma norm_gradient_csSamPerturb_sq_le {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (hM : IsAdmissibleCurvatureScale κ f M) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : H) :
    ‖gradient f (csSamPerturb f M ρ x)‖ ^ 2 ≤ Real.exp (2 * ρ) * ‖gradient f x‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_csSamPerturb_le hM hρ x) 2
  exact (show ‖gradient f (csSamPerturb f M ρ x)‖ ^ 2 ≤ Real.exp ρ ^ 2 * ‖gradient f x‖ ^ 2 by
    linarith).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)

/-- Perturbed gradient alignment $(2 - e^\rho)\|\nabla f(x)\|^2 \le \langle \nabla f(x),
\nabla f(y) \rangle$ at $y = \mathrm{csSamPerturb}\,f\,M\,\rho\,x$ for $\rho \ge 0$. -/
theorem inner_gradient_csSamPerturb_ge {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (hM : IsAdmissibleCurvatureScale κ f M) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : H) :
    (2 - Real.exp ρ) * ‖gradient f x‖ ^ 2 ≤
      ⟪gradient f x, gradient f (csSamPerturb f M ρ x)⟫_ℝ := by
  let y := csSamPerturb f M ρ x
  have hdecomp : ⟪gradient f x, gradient f y⟫_ℝ =
      ‖gradient f x‖ ^ 2 + ⟪gradient f x, gradient f y - gradient f x⟫_ℝ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
  have hcs : -⟪gradient f x, gradient f y - gradient f x⟫_ℝ ≤
      ‖gradient f x‖ * ‖gradient f y - gradient f x‖ := by
    rw [← inner_neg_right]; exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
  nlinarith [mul_le_mul_of_nonneg_left (norm_gradient_csSamPerturb_sub_le hM hρ x)
    (norm_nonneg (gradient f x))]

/-- Perturbation geometry along the CS-SAM trajectory $(x_t)_{t \ge 0}$: scale stability,
gradient perturbation error, perturbed gradient norm, and inner-product alignment. -/
theorem lem_geometry {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (hM : IsAdmissibleCurvatureScale κ f M) {ρ : ℝ} (hρ : 0 ≤ ρ) (γ : ℝ) (x₀ : H) (t : ℕ) :
    Real.exp (-ρ) * M (csSamIter f M ρ γ x₀ t) ≤
        M (csSamPerturb f M ρ (csSamIter f M ρ γ x₀ t)) ∧
      M (csSamPerturb f M ρ (csSamIter f M ρ γ x₀ t)) ≤
        Real.exp ρ * M (csSamIter f M ρ γ x₀ t) ∧
      ‖gradient f (csSamPerturb f M ρ (csSamIter f M ρ γ x₀ t)) -
          gradient f (csSamIter f M ρ γ x₀ t)‖ ≤
        (Real.exp ρ - 1) * ‖gradient f (csSamIter f M ρ γ x₀ t)‖ ∧
      ‖gradient f (csSamPerturb f M ρ (csSamIter f M ρ γ x₀ t))‖ ≤
        Real.exp ρ * ‖gradient f (csSamIter f M ρ γ x₀ t)‖ ∧
      (2 - Real.exp ρ) * ‖gradient f (csSamIter f M ρ γ x₀ t)‖ ^ 2 ≤
        ⟪gradient f (csSamIter f M ρ γ x₀ t),
          gradient f (csSamPerturb f M ρ (csSamIter f M ρ γ x₀ t))⟫_ℝ :=
  let x := csSamIter f M ρ γ x₀ t
  ⟨exp_neg_mul_le_csSamPerturb_scale hM hρ x, csSamPerturb_scale_le hM hρ x,
    norm_gradient_csSamPerturb_sub_le hM hρ x, norm_gradient_csSamPerturb_le hM hρ x,
    inner_gradient_csSamPerturb_ge hM hρ x⟩

/-- Pointwise relative gradient distortion bound $D(x, (\rho / M(x)) \nabla f(x)) \le e^\rho - 1$
at any nonstationary point $\nabla f(x) \ne 0$ for $\rho \ge 0$ and $\kappa$-admissible $M$. -/
theorem relGradDistortion_csSamPerturb_le {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (hM : IsAdmissibleCurvatureScale κ f M) {ρ : ℝ} (hρ : 0 ≤ ρ) {x : H}
    (hg : gradient f x ≠ 0) :
    relGradDistortion f x ((ρ / M x) • gradient f x) ≤ Real.exp ρ - 1 := by
  rw [relGradDistortion_apply, ← csSamPerturb_apply f M ρ x, div_le_iff₀ (norm_pos_iff.mpr hg)]
  exact norm_gradient_csSamPerturb_sub_le hM hρ x

/-- Uniform scale stability and relative gradient distortion control along CS-SAM: at every
nonstationary iterate $\nabla f(x_t) \ne 0$, $e^{-\rho} M(x_t) \le M(y_t) \le e^\rho M(x_t)$
and $D(x_t, y_t - x_t) \le e^\rho - 1$. -/
theorem thm_relative_control {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (hM : IsAdmissibleCurvatureScale κ f M) {ρ : ℝ} (hρ : 0 ≤ ρ) (γ : ℝ) (x₀ : H) (t : ℕ)
    (hg : gradient f (csSamIter f M ρ γ x₀ t) ≠ 0) :
    Real.exp (-ρ) * M (csSamIter f M ρ γ x₀ t) ≤
        M (csSamPerturb f M ρ (csSamIter f M ρ γ x₀ t)) ∧
      M (csSamPerturb f M ρ (csSamIter f M ρ γ x₀ t)) ≤
        Real.exp ρ * M (csSamIter f M ρ γ x₀ t) ∧
      relGradDistortion f (csSamIter f M ρ γ x₀ t)
        (csSamPerturb f M ρ (csSamIter f M ρ γ x₀ t) - csSamIter f M ρ γ x₀ t) ≤
          Real.exp ρ - 1 := by
  let x_t := csSamIter f M ρ γ x₀ t
  refine ⟨exp_neg_mul_le_csSamPerturb_scale hM hρ x_t, csSamPerturb_scale_le hM hρ x_t, ?_⟩
  rw [csSamPerturb_apply f M ρ x_t, add_sub_cancel_left]
  exact relGradDistortion_csSamPerturb_le hM hρ hg

/-- Whenever $0 \le \rho < \log 2$, the CS-SAM relative gradient distortion at any nonstationary
iterate satisfies $D(x_t, (\rho / M(x_t)) \nabla f(x_t)) < 1$. -/
theorem relGradDistortion_csSamIter_lt_one {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (hM : IsAdmissibleCurvatureScale κ f M) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ2 : ρ < Real.log 2)
    (γ : ℝ) (x₀ : H) (t : ℕ) (hg : gradient f (csSamIter f M ρ γ x₀ t) ≠ 0) :
    relGradDistortion f (csSamIter f M ρ γ x₀ t)
      ((ρ / M (csSamIter f M ρ γ x₀ t)) • gradient f (csSamIter f M ρ γ x₀ t)) < 1 := by
  have hexp : Real.exp ρ < 2 := by simpa [Real.exp_log two_pos] using Real.exp_lt_exp.mpr hρ2
  exact (relGradDistortion_csSamPerturb_le hM hρ hg).trans_lt (by linarith)

end PerturbationGeometry

/-! ### Per-step objective descent and nonincreasing optimality gap -/

section Descent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Single-step CS-SAM objective bound
$f(x^+) \le f(x) - \chi(\rho, \gamma)\,(\gamma / M(y))\,\|\nabla f(x)\|^2$
for any $\kappa$-admissible curvature scale $M$, $\rho \ge 0$, and $\gamma > 0$. -/
theorem apply_csSamStep_le {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (hM : IsAdmissibleCurvatureScale κ f M) {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 < γ) (x : H) :
    f (csSamStep f M ρ γ x) ≤
      f x - csSamChi ρ γ * (γ / M (csSamPerturb f M ρ x)) * ‖gradient f x‖ ^ 2 := by
  let y := csSamPerturb f M ρ x
  let d : H := -(γ / M y) • gradient f y
  have hMy_pos : 0 < M y := hM.pos y
  have hstep_pos : 0 < γ / M y := div_pos hγ hMy_pos
  have hd_eq : csSamStep f M ρ γ x = x + d := by simp [csSamStep_apply, y, d, sub_eq_add_neg]
  have hd_norm : ‖d‖ = (γ / M y) * ‖gradient f y‖ := by
    dsimp only [d]; rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hstep_pos]
  have homega : expRemOmega (κ * ‖d‖) ≤ expRemOmega γ :=
    monotoneOn_expRemOmega_Ici (mul_nonneg hM.κ_nonneg (norm_nonneg d)) hγ.le
      (hd_norm ▸ kappa_mul_div_mul_norm_gradient_le hM hγ.le y)
  have hMx_div : M x / M y ≤ Real.exp ρ := by
    rw [div_le_iff₀ hMy_pos]
    have hm := mul_le_mul_of_nonneg_left (exp_neg_mul_le_csSamPerturb_scale hM hρ x)
      (Real.exp_nonneg ρ)
    have hid : Real.exp ρ * (Real.exp (-ρ) * M x) = M x := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith [show Real.exp ρ * M (csSamPerturb f M ρ x) = M y * Real.exp ρ from mul_comm _ _]
  have hquad : M x * expRemOmega (κ * ‖d‖) * ‖d‖ ^ 2 ≤
      (γ / M y) * (γ * expRemOmega γ * Real.exp (3 * ρ)) * ‖gradient f x‖ ^ 2 := by
    have h1 : M x * expRemOmega (κ * ‖d‖) * ‖d‖ ^ 2 =
        ((γ / M y) * γ) * ((expRemOmega (κ * ‖d‖) * (M x / M y)) * ‖gradient f y‖ ^ 2) := by
      rw [hd_norm]; field_simp [hMy_pos.ne']
    have h2 := mul_le_mul homega hMx_div (div_nonneg (hM.nonneg x) hMy_pos.le)
      (expRemOmega_pos γ).le
    have h3 := mul_le_mul h2 (norm_gradient_csSamPerturb_sq_le hM hρ x) (sq_nonneg _)
      (mul_nonneg (expRemOmega_pos γ).le (Real.exp_nonneg ρ))
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hstep_pos.le hγ.le)
    have hexp3 : Real.exp ρ * Real.exp (2 * ρ) = Real.exp (3 * ρ) := by
      rw [← Real.exp_add]; ring_nf
    rw [h1]; exact h4.trans_eq (by rw [← hexp3]; ring)
  have hinner : ⟪gradient f x, d⟫_ℝ ≤ -(γ / M y) * ((2 - Real.exp ρ) * ‖gradient f x‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left (inner_gradient_csSamPerturb_ge hM hρ x) hstep_pos.le
    have hd_in : ⟪gradient f x, d⟫_ℝ = -(γ / M y) * ⟪gradient f x, gradient f y⟫_ℝ := by
      simp only [d, inner_smul_right]
    linarith
  have htaylor := apply_add_le_add_inner_add hM x d
  rw [← hd_eq] at htaylor; rw [csSamChi_apply]; linarith

private lemma sub_csSamChi_le_sub_div {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (hM : IsAdmissibleCurvatureScale κ f M) {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 < γ)
    (hχ : 0 < csSamChi ρ γ) (x : H) :
    f x - csSamChi ρ γ * (γ / M (csSamPerturb f M ρ x)) * ‖gradient f x‖ ^ 2 ≤
      f x - γ * Real.exp (-ρ) * csSamChi ρ γ * (‖gradient f x‖ ^ 2 / M x) := by
  let y := csSamPerturb f M ρ x
  have hdiv : γ * Real.exp (-ρ) / M x ≤ γ / M y := by
    have h1 := div_le_div_of_nonneg_left hγ.le (hM.pos y) (csSamPerturb_scale_le hM hρ x)
    have h2 : γ * Real.exp (-ρ) / M x = γ / (Real.exp ρ * M x) := by
      rw [Real.exp_neg]; field_simp [(Real.exp_pos ρ).ne', hM.ne_zero x]
    rwa [← h2] at h1
  have hmul := mul_le_mul_of_nonneg_left hdiv (mul_nonneg hχ.le (sq_nonneg ‖gradient f x‖))
  linarith [show csSamChi ρ γ * ‖gradient f x‖ ^ 2 * (γ * Real.exp (-ρ) / M x) =
      γ * Real.exp (-ρ) * csSamChi ρ γ * (‖gradient f x‖ ^ 2 / M x) by ring,
    show csSamChi ρ γ * ‖gradient f x‖ ^ 2 * (γ / M y) =
      csSamChi ρ γ * (γ / M y) * ‖gradient f x‖ ^ 2 by ring]

/-- Single-step CS-SAM descent in terms of $M(x)$ when $\chi(\rho, \gamma) > 0$:
$f(x^+) \le f(x) - \gamma e^{-\rho} \chi(\rho, \gamma)\,\|\nabla f(x)\|^2 / M(x)$. -/
theorem apply_csSamStep_le_sub_div {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (hM : IsAdmissibleCurvatureScale κ f M) {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 < γ)
    (hχ : 0 < csSamChi ρ γ) (x : H) :
    f (csSamStep f M ρ γ x) ≤
      f x - γ * Real.exp (-ρ) * csSamChi ρ γ * (‖gradient f x‖ ^ 2 / M x) :=
  (apply_csSamStep_le hM hρ hγ x).trans (sub_csSamChi_le_sub_div hM hρ hγ hχ x)

/-- Per-iteration CS-SAM objective descent chain along $(x_t)_{t \ge 0}$ under a
$\kappa$-admissible scale $M$ with $\rho \ge 0$, $\gamma > 0$, and $\chi(\rho, \gamma) > 0$. -/
theorem lem_descent {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (hM : IsAdmissibleCurvatureScale κ f M) {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 < γ)
    (hχ : 0 < csSamChi ρ γ) (x₀ : H) (t : ℕ) :
    f (csSamIter f M ρ γ x₀ (t + 1)) ≤
        f (csSamIter f M ρ γ x₀ t) -
          csSamChi ρ γ * (γ / M (csSamPerturb f M ρ (csSamIter f M ρ γ x₀ t))) *
            ‖gradient f (csSamIter f M ρ γ x₀ t)‖ ^ 2 ∧
      f (csSamIter f M ρ γ x₀ t) -
          csSamChi ρ γ * (γ / M (csSamPerturb f M ρ (csSamIter f M ρ γ x₀ t))) *
            ‖gradient f (csSamIter f M ρ γ x₀ t)‖ ^ 2 ≤
        f (csSamIter f M ρ γ x₀ t) -
          γ * Real.exp (-ρ) * csSamChi ρ γ *
            (‖gradient f (csSamIter f M ρ γ x₀ t)‖ ^ 2 / M (csSamIter f M ρ γ x₀ t)) :=
  ⟨by rw [csSamIter_succ]; exact apply_csSamStep_le hM hρ hγ _,
    sub_csSamChi_le_sub_div hM hρ hγ hχ _⟩

/-- Under a $\kappa$-admissible scale $M$ with $\rho \ge 0$, $\gamma > 0$, and
$\chi(\rho, \gamma) > 0$, the optimality gap $t \mapsto f(x_t) - f_\star$ is nonincreasing. -/
theorem antitone_csSamIter_sub_infVal {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (hM : IsAdmissibleCurvatureScale κ f M) {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 < γ)
    (hχ : 0 < csSamChi ρ γ) (x₀ : H) :
    Antitone (fun t ↦ f (csSamIter f M ρ γ x₀ t) - infVal f) :=
  antitone_nat_of_succ_le fun t ↦ by
    let x := csSamIter f M ρ γ x₀ t
    have hd := (lem_descent hM hρ hγ hχ x₀ t).1
    have hnn := mul_nonneg
      (mul_nonneg hχ.le (div_nonneg hγ.le (hM.nonneg (csSamPerturb f M ρ x))))
      (sq_nonneg ‖gradient f x‖)
    linarith

end Descent

/-! ### First-order convexity and Fejér contraction for CS-SAM -/

section Fejer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- First-order convexity inequality on a real Hilbert space: if $f$ is convex on `Set.univ` and
differentiable at $z$, then $f(z) + \langle \nabla f(z), w - z \rangle \le f(w)$. -/
theorem add_inner_gradient_le_of_convexOn {f : H → ℝ} (hconv : ConvexOn ℝ univ f) {z : H}
    (hf : DifferentiableAt ℝ f z) (w : H) : f z + ⟪gradient f z, w - z⟫_ℝ ≤ f w := by
  let g : ℝ → ℝ := fun t ↦ f (z + t • (w - z))
  have hg_deriv : HasDerivAt g ⟪gradient f z, w - z⟫_ℝ 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ z + t • (w - z)) (w - z) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (w - z)).const_add z
    have hf0 : DifferentiableAt ℝ f (z + (0 : ℝ) • (w - z)) := by simpa using hf
    have hcomp := hf0.hasGradientAt.hasFDerivAt.comp_hasDerivAt 0 hlin
    rw [InnerProductSpace.toDual_apply_apply, zero_smul, add_zero] at hcomp; exact hcomp
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (g t - g 0)) (𝓝[>] 0) (𝓝 ⟪gradient f z, w - z⟫_ℝ) := by
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hg_deriv).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ Set.mem_compl_singleton_iff.mpr (Set.mem_Ioi.mp ht).ne')
    simpa [zero_add, smul_eq_mul] using hs
  have hsec : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (g t - g 0) ≤ f w - f z := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb : (1 - t) • z + t • w = z + t • (w - z) := by module
    have hc := hconv.2 (mem_univ z) (mem_univ w) (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    rw [hcomb] at hc; simp only [g, zero_smul, add_zero, smul_eq_mul] at hc ⊢
    rw [inv_mul_eq_div, div_le_iff₀ ht.1]; linarith
  linarith [le_of_tendsto htend hsec]

/-- Single-step Fejér inequality for CS-SAM on a convex objective $f$ with global minimizer
$x_\star$: $\|x^+ - x_\star\|^2 \le \|x - x_\star\|^2 - 2 c_0(\rho, \gamma)\,(\gamma / M(y))\,
(f(x) - f_\star)$. -/
theorem norm_csSamStep_sub_sq_le {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (hconv : ConvexOn ℝ univ f) {xStar : H} (hmin : IsMinOn f univ xStar)
    (hM : IsAdmissibleCurvatureScale κ f M) {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 < γ) (x : H) :
    ‖csSamStep f M ρ γ x - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 -
        2 * csSamC0 ρ γ * (γ / M (csSamPerturb f M ρ x)) * (f x - infVal f) := by
  let y := csSamPerturb f M ρ x
  let clog := 2 * Real.log 2 - 1
  have hclog : 0 < clog := two_mul_log_two_sub_one_pos
  have hbdd : BddBelow (range f) := bddBelow_range_of_isMinOn hmin
  have hf_diff : Differentiable ℝ f := hM.contDiff.differentiable (by norm_num)
  have hMx_pos : 0 < M x := hM.pos x
  have hMy_pos : 0 < M y := hM.pos y
  have hstep_pos : 0 < γ / M y := div_pos hγ hMy_pos
  have hexpand : ‖csSamStep f M ρ γ x - xStar‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - 2 * (γ / M y) * ⟪gradient f y, x - xStar⟫_ℝ +
        (γ / M y) ^ 2 * ‖gradient f y‖ ^ 2 := by
    have hsub : csSamStep f M ρ γ x - xStar = (x - xStar) - (γ / M y) • gradient f y := by
      rw [csSamStep_apply, sub_right_comm]
    rw [hsub, norm_sub_sq_real, inner_smul_right, real_inner_comm (x - xStar),
      norm_smul, Real.norm_eq_abs, abs_of_pos hstep_pos]; ring
  have hconv_y : f y - infVal f ≤ ⟪gradient f y, y - xStar⟫_ℝ := by
    have h := add_inner_gradient_le_of_convexOn hconv (hf_diff y) xStar
    have hneg : ⟪gradient f y, xStar - y⟫_ℝ = -⟪gradient f y, y - xStar⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    linarith [infVal_eq_of_isMinOn hmin]
  have hconv_x : f x + (ρ / M x) * ‖gradient f x‖ ^ 2 ≤ f y := by
    have h := add_inner_gradient_le_of_convexOn hconv (hf_diff x) y
    have hyx : y - x = (ρ / M x) • gradient f x := by simp [y, csSamPerturb_apply]
    rwa [hyx, inner_smul_right, real_inner_self_eq_norm_sq] at h
  have hgap_x : ‖gradient f x‖ ^ 2 / M x ≤ (f x - infVal f) / clog :=
    norm_gradient_sq_div_le_sub_infVal_div hM hbdd x
  have hin_lower :
      (1 - ρ * (Real.exp ρ - 1) / clog) * (f x - infVal f) ≤ ⟪gradient f y, x - xStar⟫_ℝ := by
    have hdecomp : x - xStar = (y - xStar) - (ρ / M x) • gradient f x := by
      dsimp only [y]; rw [csSamPerturb_apply]; abel
    have h1 : ⟪gradient f y, x - xStar⟫_ℝ =
        ⟪gradient f y, y - xStar⟫_ℝ - (ρ / M x) * ⟪gradient f y, gradient f x⟫_ℝ := by
      rw [hdecomp, inner_sub_right, inner_smul_right]
    have h2 : (ρ / M x) * ⟪gradient f y, gradient f x⟫_ℝ - (ρ / M x) * ‖gradient f x‖ ^ 2 =
        (ρ / M x) * ⟪gradient f y - gradient f x, gradient f x⟫_ℝ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
    have hdiff_in : ⟪gradient f y - gradient f x, gradient f x⟫_ℝ ≤
        (Real.exp ρ - 1) * ‖gradient f x‖ ^ 2 :=
      (real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_right
        (norm_gradient_csSamPerturb_sub_le hM hρ x) (norm_nonneg _)).trans_eq (by ring)
    have hm1 := mul_le_mul_of_nonneg_left hdiff_in (div_nonneg hρ hMx_pos.le)
    have hm2 := mul_le_mul_of_nonneg_left hgap_x
      (mul_nonneg hρ (sub_nonneg.mpr (Real.one_le_exp hρ)))
    linarith [show (ρ / M x) * ((Real.exp ρ - 1) * ‖gradient f x‖ ^ 2) =
        ρ * (Real.exp ρ - 1) * (‖gradient f x‖ ^ 2 / M x) by ring,
      show ρ * (Real.exp ρ - 1) * ((f x - infVal f) / clog) =
        (ρ * (Real.exp ρ - 1) / clog) * (f x - infVal f) by ring]
  have hgy_div : ‖gradient f y‖ ^ 2 / M y ≤ (Real.exp (3 * ρ) / clog) * (f x - infVal f) := by
    calc ‖gradient f y‖ ^ 2 / M y
        ≤ (Real.exp (2 * ρ) * ‖gradient f x‖ ^ 2) / M y :=
          div_le_div_of_nonneg_right (norm_gradient_csSamPerturb_sq_le hM hρ x) hMy_pos.le
      _ ≤ (Real.exp (2 * ρ) * ‖gradient f x‖ ^ 2) / (Real.exp (-ρ) * M x) :=
          div_le_div_of_nonneg_left (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
            (mul_pos (Real.exp_pos (-ρ)) hMx_pos) (exp_neg_mul_le_csSamPerturb_scale hM hρ x)
      _ = Real.exp (3 * ρ) * (‖gradient f x‖ ^ 2 / M x) := by
          rw [mul_div_mul_comm, ← Real.exp_sub]; ring_nf
      _ ≤ (Real.exp (3 * ρ) / clog) * (f x - infVal f) := by
          have hm := mul_le_mul_of_nonneg_left hgap_x (Real.exp_nonneg (3 * ρ))
          linarith [show Real.exp (3 * ρ) * ((f x - infVal f) / clog) =
            (Real.exp (3 * ρ) / clog) * (f x - infVal f) by ring]
  have hquad_upper : (γ / M y) ^ 2 * ‖gradient f y‖ ^ 2 ≤
      2 * (γ / M y) * (γ * Real.exp (3 * ρ) / (2 * clog)) * (f x - infVal f) := by
    have hm := mul_le_mul_of_nonneg_left hgy_div (mul_nonneg hstep_pos.le hγ.le)
    exact ((show (γ / M y) ^ 2 * ‖gradient f y‖ ^ 2 = ((γ / M y) * γ) * (‖gradient f y‖ ^ 2 / M y)
      by field_simp [hMy_pos.ne']).trans_le hm).trans_eq (by field_simp [hclog.ne'])
  have hin_mul := mul_le_mul_of_nonneg_left hin_lower (mul_nonneg zero_le_two hstep_pos.le)
  rw [hexpand, csSamC0_apply]
  linarith [show (2 * (γ / M y)) * ((1 - ρ * (Real.exp ρ - 1) / clog) * (f x - infVal f)) =
    2 * (γ / M y) * (1 - ρ * (Real.exp ρ - 1) / clog) * (f x - infVal f) by ring]

/-- Per-iteration Fejér inequality along the CS-SAM trajectory $(x_t)_{t \ge 0}$ for a convex
objective $f$ with global minimizer $x_\star$. -/
theorem lem_fejer {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (hconv : ConvexOn ℝ univ f) {xStar : H} (hmin : IsMinOn f univ xStar)
    (hM : IsAdmissibleCurvatureScale κ f M) {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 < γ)
    (x₀ : H) (t : ℕ) :
    ‖csSamIter f M ρ γ x₀ (t + 1) - xStar‖ ^ 2 ≤
      ‖csSamIter f M ρ γ x₀ t - xStar‖ ^ 2 -
        2 * csSamC0 ρ γ *
          (γ / M (csSamPerturb f M ρ (csSamIter f M ρ γ x₀ t))) *
          (f (csSamIter f M ρ γ x₀ t) - infVal f) := by
  rw [csSamIter_succ]; exact norm_csSamStep_sub_sq_le hconv hmin hM hρ hγ _

/-- When $c_0(\rho, \gamma) \ge 0$, every CS-SAM iterate on a convex objective $f$ with global
minimizer $x_\star$ stays within $\|x_t - x_\star\| \le \|x_0 - x_\star\|$. -/
theorem norm_csSamIter_sub_le {κ : ℝ} {f : H → ℝ} {M : H → ℝ}
    (hconv : ConvexOn ℝ univ f) {xStar : H} (hmin : IsMinOn f univ xStar)
    (hM : IsAdmissibleCurvatureScale κ f M) {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 < γ)
    (hc₀ : 0 ≤ csSamC0 ρ γ) (x₀ : H) (t : ℕ) :
    ‖csSamIter f M ρ γ x₀ t - xStar‖ ≤ ‖x₀ - xStar‖ := by
  have hbdd : BddBelow (range f) := bddBelow_range_of_isMinOn hmin
  induction t with
  | zero => simp
  | succ t ih =>
    let x := csSamIter f M ρ γ x₀ t
    have hf := lem_fejer hconv hmin hM hρ hγ x₀ t
    have hnn := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hc₀)
      (div_nonneg hγ.le (hM.nonneg (csSamPerturb f M ρ x)))) (sub_infVal_nonneg hbdd x)
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)).trans ih

end Fejer

/-! ### Quadratic-decrease sequence recursion -/

section Recursion

/-- If $t \mapsto f(x_t) - f_\star$ is nonincreasing and satisfies
$f(x_{t+1}) - f_\star \le (f(x_t) - f_\star) - \beta (f(x_t) - f_\star)^2$ for all $t \ge 0$
with $\beta > 0$, then $f(x_T) - f_\star \le 1 / (\beta T)$ for every $T \ge 1$. -/
theorem lem_recursion {X : Type*} {f : X → ℝ} {x : ℕ → X} {β : ℝ}
    (hant : Antitone (fun t ↦ f (x t) - infVal f))
    (hrec : ∀ t : ℕ,
      f (x (t + 1)) - infVal f ≤ (f (x t) - infVal f) - β * (f (x t) - infVal f) ^ 2)
    (hβ : 0 < β) {T : ℕ} (hT : 1 ≤ T) :
    f (x T) - infVal f ≤ 1 / (β * (T : ℝ)) := by
  let g : ℕ → ℝ := fun t ↦ f (x t) - infVal f
  have hβT_pos : 0 < β * (T : ℝ) := mul_pos hβ (Nat.cast_pos.mpr hT)
  rcases le_or_gt (g T) 0 with hgT | hgT
  · exact hgT.trans (div_nonneg zero_le_one hβT_pos.le)
  · have hg_pos : ∀ t : ℕ, t ≤ T → 0 < g t := fun t ht ↦ hgT.trans_le (hant ht)
    have hstep : ∀ t ∈ Finset.range T, β ≤ 1 / g (t + 1) - 1 / g t := fun t ht ↦ by
      have ht_lt : t < T := Finset.mem_range.mp ht
      have hgt : 0 < g t := hg_pos t ht_lt.le
      have hgt1 : 0 < g (t + 1) := hg_pos (t + 1) ht_lt
      calc β = β * 1 := (mul_one β).symm
        _ ≤ β * (g t / g (t + 1)) := mul_le_mul_of_nonneg_left
            ((one_le_div hgt1).mpr (hant (Nat.le_succ t))) hβ.le
        _ = (β * g t ^ 2) / (g t * g (t + 1)) := by field_simp [hgt.ne', hgt1.ne']
        _ ≤ (g t - g (t + 1)) / (g t * g (t + 1)) :=
            div_le_div_of_nonneg_right (by linarith [hrec t]) (mul_pos hgt hgt1).le
        _ = 1 / g (t + 1) - 1 / g t := by field_simp [hgt.ne', hgt1.ne']
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_range_sub (fun t ↦ 1 / g t) T] at hsum
    have hg0_nonneg : 0 ≤ 1 / g 0 := div_nonneg zero_le_one (hg_pos 0 (Nat.zero_le T)).le
    exact (le_div_iff₀' hβT_pos).mpr ((le_div_iff₀ hgT).mp (by linarith))

end Recursion

end Papers.arxiv_2610_29192
