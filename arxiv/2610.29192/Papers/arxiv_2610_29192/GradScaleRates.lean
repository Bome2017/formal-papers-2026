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

public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2610_29192.AdmissibleStep
public import Papers.arxiv_2610_29192.CurvatureScales

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Gradient-Scale Distortion Bounds and CS-SAM Convergence Rates (`arXiv:2610.29192v1`)

Pointwise relative gradient distortion bounds for standard SAM and unnormalized SAM (USAM) under
classical $L$-smoothness and $(L_0, L_1)$-smoothness, per-step objective descent for
Curvature-Scaled Sharpness-Aware Minimization (CS-SAM) with the gradient-dependent curvature scale
$M_L(x) = L_0 + L_1 \|\nabla f(x)\|$, nonconvex, convex, and Polyak–Łojasiewicz (PL) convergence
rates, and exact recovery of Curvature-Scaled Gradient Descent (CS-GD) at $\rho = 0$ (including
the $\gamma = \log 2$ step size), from Dimitris Oikonomou and Nicolas Loizou, *Curvature-Scaled
Sharpness-Aware Minimization: Convergence Beyond Smoothness* (`arXiv:2610.29192v1`,
`main.tex`). All declarations are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- SAM and USAM distortion bounds: `relGradDistortion_samPerturb_le_of_isSmoothObjective`,
  `relGradDistortion_usamPerturb_le_of_isSmoothObjective`,
  `relGradDistortion_samPerturb_le_of_isL0L1Objective`,
  `relGradDistortion_usamPerturb_le_of_isL0L1Objective`.
- Monotonicity and gradient-scale per-step descent: `monotoneOn_sq_div_linear`,
  `descent_gradScale`, `le_add_sqrt_of_sq_le`.
- Gradient-scale CS-SAM convergence rates: `thm_L_rates_nonconvex`,
  `exists_lt_norm_gradient_sq_le_of_gradScale`, `thm_L_rates_convex`, `thm_L_rates_pl`,
  `thm_L_rates`.
- Zero-perturbation CS-GD recovery: `mul_csSamChi_zero_log_two`, `csSamChi_zero_log_two_pos`,
  `csSamC0_zero_log_two_nonneg`, `exp_div_mul_csSamChi_zero_rho`,
  `exp_div_mul_csSamChi_zero_log_two`, `csGd_L_rates`, `csGd_L_rates_log_two`.

## Source correspondence

- ,  (`main.tex` L165–180,
  L914–928): `relGradDistortion_samPerturb_le_of_isSmoothObjective`,
  `relGradDistortion_usamPerturb_le_of_isSmoothObjective`,
  `relGradDistortion_samPerturb_le_of_isL0L1Objective`,
  `relGradDistortion_usamPerturb_le_of_isL0L1Objective`.
-  (`main.tex` L1136–1144): `monotoneOn_sq_div_linear`, `descent_gradScale`.
- , , ,
  (`main.tex` L347–378, L1146–1241): `le_add_sqrt_of_sq_le`, `thm_L_rates_nonconvex`,
  `exists_lt_norm_gradient_sq_le_of_gradScale`, `thm_L_rates_convex`, `thm_L_rates_pl`,
  `thm_L_rates`.
- Comparison with gradient methods at $\rho = 0$ and $\gamma = \log 2$ (`main.tex` L381–383):
  `mul_csSamChi_zero_log_two`, `csSamChi_zero_log_two_pos`, `csSamC0_zero_log_two_nonneg`,
  `exp_div_mul_csSamChi_zero_rho`, `exp_div_mul_csSamChi_zero_log_two`, `csGd_L_rates`,
  `csGd_L_rates_log_two`.

## Formalization Notes

None.
-/

public section

open Set
open scoped InnerProductSpace

namespace Papers.arxiv_2610_29192

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### Relative gradient distortion bounds for SAM and USAM -/

private lemma norm_samPerturb_sub {f : H → ℝ} {r : ℝ} (hr : 0 ≤ r) {x : H}
    (hg : gradient f x ≠ 0) : ‖samPerturb f r x - x‖ = r := by
  rw [samPerturb_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hr (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hg)]

private lemma norm_usamPerturb_sub {f : H → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (x : H) :
    ‖usamPerturb f ρ x - x‖ = ρ * ‖gradient f x‖ := by
  rw [usamPerturb_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ]

/-- Under classical $L$-smoothness, the relative gradient distortion of the standard SAM
perturbation of radius $r \ge 0$ at any nonstationary point $\nabla f(x) \ne 0$ satisfies
$D(x, y_{\mathrm{SAM}} - x) \le L r / \|\nabla f(x)\|$. -/
theorem relGradDistortion_samPerturb_le_of_isSmoothObjective {L : ℝ} {f : H → ℝ}
    (hf : IsSmoothObjective L f) {r : ℝ} (hr : 0 ≤ r) {x : H} (hg : gradient f x ≠ 0) :
    relGradDistortion f x (samPerturb f r x - x) ≤ L * r / ‖gradient f x‖ := by
  have hinc := norm_gradient_add_sub_le (prop_admissible_smooth hf) x (samPerturb f r x - x)
  simp only [zero_mul, expSlope_zero, mul_one, norm_samPerturb_sub hr hg] at hinc
  rw [relGradDistortion_apply]
  exact div_le_div_of_nonneg_right hinc (norm_nonneg _)

/-- Under classical $L$-smoothness, the relative gradient distortion of the unnormalized SAM
perturbation with parameter $\rho \ge 0$ at any nonstationary point $\nabla f(x) \ne 0$ satisfies
$D(x, y_{\mathrm{USAM}} - x) \le L \rho$. -/
theorem relGradDistortion_usamPerturb_le_of_isSmoothObjective {L : ℝ} {f : H → ℝ}
    (hf : IsSmoothObjective L f) {ρ : ℝ} (hρ : 0 ≤ ρ) {x : H} (hg : gradient f x ≠ 0) :
    relGradDistortion f x (usamPerturb f ρ x - x) ≤ L * ρ := by
  have hinc := norm_gradient_add_sub_le (prop_admissible_smooth hf) x (usamPerturb f ρ x - x)
  simp only [zero_mul, expSlope_zero, mul_one, norm_usamPerturb_sub hρ x] at hinc
  rw [relGradDistortion_apply, div_le_iff₀ (norm_pos_iff.mpr hg)]; linarith

/-- Under $(L_0, L_1)$-smoothness with $L_1 > 0$, the relative gradient distortion of the standard
SAM perturbation of radius $r \ge 0$ at any nonstationary point $\nabla f(x) \ne 0$ satisfies
$D(x, y_{\mathrm{SAM}} - x) \le (e^{L_1 r} - 1) (1 + L_0 / (L_1 \|\nabla f(x)\|))$. -/
theorem relGradDistortion_samPerturb_le_of_isL0L1Objective {L₀ L₁ : ℝ} {f : H → ℝ}
    (hf : IsL0L1Objective L₀ L₁ f) (hL₁ : 0 < L₁) {r : ℝ} (hr : 0 ≤ r) {x : H}
    (hg : gradient f x ≠ 0) :
    relGradDistortion f x (samPerturb f r x - x) ≤
      (Real.exp (L₁ * r) - 1) * (1 + L₀ / (L₁ * ‖gradient f x‖)) := by
  let d := samPerturb f r x - x
  have hnorm_pos : 0 < ‖gradient f x‖ := norm_pos_iff.mpr hg
  have hinc := norm_gradient_add_sub_le (prop_admissible_gradScale hf) x d
  rw [gradCurvatureScale_apply, norm_samPerturb_sub hr hg] at hinc
  have hrhs : (L₀ + L₁ * ‖gradient f x‖) * expSlope (L₁ * r) * r =
      (Real.exp (L₁ * r) - 1) * (1 + L₀ / (L₁ * ‖gradient f x‖)) * ‖gradient f x‖ := by
    have hms := mul_expSlope (L₁ * r)
    field_simp [hL₁.ne', hnorm_pos.ne']
    linear_combination (L₀ + L₁ * ‖gradient f x‖) * hms
  rw [relGradDistortion_apply, div_le_iff₀ hnorm_pos]
  exact hinc.trans_eq hrhs

/-- Under $(L_0, L_1)$-smoothness with $L_1 > 0$, the relative gradient distortion of the
unnormalized SAM perturbation with parameter $\rho \ge 0$ at any nonstationary point
$\nabla f(x) \ne 0$ satisfies
$D(x, y_{\mathrm{USAM}} - x) \le \frac{L_0 + L_1 \|\nabla f(x)\|}{L_1 \|\nabla f(x)\|}
(e^{L_1 \rho \|\nabla f(x)\|} - 1)$. -/
theorem relGradDistortion_usamPerturb_le_of_isL0L1Objective {L₀ L₁ : ℝ} {f : H → ℝ}
    (hf : IsL0L1Objective L₀ L₁ f) (hL₁ : 0 < L₁) {ρ : ℝ} (hρ : 0 ≤ ρ) {x : H}
    (hg : gradient f x ≠ 0) :
    relGradDistortion f x (usamPerturb f ρ x - x) ≤
      (L₀ + L₁ * ‖gradient f x‖) / (L₁ * ‖gradient f x‖) *
        (Real.exp (L₁ * ρ * ‖gradient f x‖) - 1) := by
  let d := usamPerturb f ρ x - x
  have hnorm_pos : 0 < ‖gradient f x‖ := norm_pos_iff.mpr hg
  set u := L₁ * ρ * ‖gradient f x‖
  have hinc := norm_gradient_add_sub_le (prop_admissible_gradScale hf) x d
  rw [gradCurvatureScale_apply, norm_usamPerturb_sub hρ x,
    show L₁ * (ρ * ‖gradient f x‖) = u by dsimp [u]; ring] at hinc
  have hrhs : (L₀ + L₁ * ‖gradient f x‖) * expSlope u * (ρ * ‖gradient f x‖) =
      (L₀ + L₁ * ‖gradient f x‖) / (L₁ * ‖gradient f x‖) *
        (Real.exp u - 1) * ‖gradient f x‖ := by
    have hms : u * expSlope u = Real.exp u - 1 := mul_expSlope u
    field_simp [hL₁.ne', hnorm_pos.ne']
    dsimp only [u] at hms
    linear_combination (L₀ + L₁ * ‖gradient f x‖) * hms
  rw [relGradDistortion_apply, div_le_iff₀ hnorm_pos]
  exact hinc.trans_eq hrhs

/-! ### Monotonicity of `s ↦ s^2 / (L₀ + L₁ * s)` and per-step gradient-scale descent -/

/-- For $L_0 > 0$ and $L_1 \ge 0$, the rational function $s \mapsto s^2 / (L_0 + L_1 s)$ is
nondecreasing on $[0, \infty)$. -/
theorem monotoneOn_sq_div_linear {L₀ L₁ : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 ≤ L₁) :
    MonotoneOn (fun s : ℝ ↦ s ^ 2 / (L₀ + L₁ * s)) (Ici 0) := by
  intro a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg hL₀ (mul_nonneg hL₁ ha))
    (add_pos_of_pos_of_nonneg hL₀ (mul_nonneg hL₁ hb))]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have h1 := mul_nonneg (mul_nonneg hL₀.le hba) (add_nonneg hb ha)
  have h2 := mul_nonneg (mul_nonneg (mul_nonneg hL₁ ha) hb) hba
  linarith [show b ^ 2 * (L₀ + L₁ * a) - a ^ 2 * (L₀ + L₁ * b) =
    L₀ * (b - a) * (b + a) + L₁ * a * b * (b - a) by ring]

/-- Under $(L_0, L_1)$-smoothness with $\rho \ge 0$, $\gamma > 0$, and $\chi(\rho, \gamma) > 0$,
each step of CS-SAM with the gradient curvature scale $M_L(x) = L_0 + L_1 \|\nabla f(x)\|$
satisfies $f(x_{t+1}) - f_\star \le (f(x_t) - f_\star) - \gamma e^{-\rho} \chi(\rho, \gamma)\,
\|\nabla f(x_t)\|^2 / (L_0 + L_1 \|\nabla f(x_t)\|)$. -/
theorem descent_gradScale {L₀ L₁ : ℝ} {f : H → ℝ} (hf : IsL0L1Objective L₀ L₁ f)
    {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hχ : 0 < csSamChi ρ γ) (x₀ : H) (t : ℕ) :
    f (csSamIter f (gradCurvatureScale L₀ L₁ f) ρ γ x₀ (t + 1)) - infVal f ≤
      (f (csSamIter f (gradCurvatureScale L₀ L₁ f) ρ γ x₀ t) - infVal f) -
        γ * Real.exp (-ρ) * csSamChi ρ γ *
          (‖gradient f (csSamIter f (gradCurvatureScale L₀ L₁ f) ρ γ x₀ t)‖ ^ 2 /
            (L₀ + L₁ * ‖gradient f (csSamIter f (gradCurvatureScale L₀ L₁ f) ρ γ x₀ t)‖)) := by
  have hd := lem_descent (prop_admissible_gradScale hf) hρ hγ hχ x₀ t
  have hstep := hd.1.trans hd.2
  rw [gradCurvatureScale_apply] at hstep
  linarith

/-! ### Convergence rates for CS-SAM with the $(L_0, L_1)$ gradient curvature scale -/

/-- Quadratic root bound: if $s^2 \le A + B s$ with $A \ge 0$ and $B \ge 0$, then
$s \le B + \sqrt{A}$. -/
theorem le_add_sqrt_of_sq_le {s A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsq : s ^ 2 ≤ A + B * s) : s ≤ B + Real.sqrt A := by
  by_contra! hlt
  let r := Real.sqrt A
  have hr : 0 ≤ r := Real.sqrt_nonneg A
  have hr2 : r ^ 2 = A := Real.sq_sqrt hA
  have hpos : 0 < (s - (B + r)) * (s + r) := mul_pos (by linarith) (by linarith)
  linarith [mul_nonneg hB hr,
    show (s - (B + r)) * (s + r) = s ^ 2 - (A + B * s) - B * r + (A - r ^ 2) by ring]

/-- Nonconvex convergence rate for CS-SAM under $(L_0, L_1)$-smoothness with scale $M_L$: for
$\rho \ge 0$, $\gamma > 0$, $\chi(\rho, \gamma) > 0$, and $T \ge 1$, the minimum squared gradient
norm over $0 \le t < T$ is bounded by
$\bigl(\sqrt{e^\rho L_0 (f(x_0) - f_\star) / (\gamma \chi(\rho, \gamma) T)} +
e^\rho L_1 (f(x_0) - f_\star) / (\gamma \chi(\rho, \gamma) T)\bigr)^2$. -/
theorem thm_L_rates_nonconvex {L₀ L₁ : ℝ} {f : H → ℝ} (hf : IsL0L1Objective L₀ L₁ f)
    {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hχ : 0 < csSamChi ρ γ) (x₀ : H) {T : ℕ} (hT : 1 ≤ T) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.one_le_iff_ne_zero.mp hT))
        (fun t ↦ ‖gradient f (csSamIter f (gradCurvatureScale L₀ L₁ f) ρ γ x₀ t)‖ ^ 2) ≤
      (Real.sqrt (Real.exp ρ * L₀ * (f x₀ - infVal f) / (γ * csSamChi ρ γ * (T : ℝ))) +
        Real.exp ρ * L₁ * (f x₀ - infVal f) / (γ * csSamChi ρ γ * (T : ℝ))) ^ 2 := by
  let x : ℕ → H := csSamIter f (gradCurvatureScale L₀ L₁ f) ρ γ x₀
  let φ : ℝ → ℝ := fun s ↦ s ^ 2 / (L₀ + L₁ * s)
  have hne := Finset.nonempty_range_iff.mpr (Nat.one_le_iff_ne_zero.mp hT)
  obtain ⟨tMin, htMin_mem, htMin_le⟩ :=
    Finset.exists_min_image (Finset.range T) (fun t ↦ ‖gradient f (x t)‖) hne
  set sMin := ‖gradient f (x tMin)‖
  have hsMin : 0 ≤ sMin := norm_nonneg _
  have hc_pos : 0 < γ * Real.exp (-ρ) * csSamChi ρ γ :=
    mul_pos (mul_pos hγ (Real.exp_pos (-ρ))) hχ
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsum_lower : (T : ℝ) * φ sMin ≤ ∑ t ∈ Finset.range T, φ ‖gradient f (x t)‖ := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum fun t ht ↦
      monotoneOn_sq_div_linear hf.L₀_pos hf.L₁_nonneg hsMin (norm_nonneg _) (htMin_le t ht)
  have hsum_upper :
      (γ * Real.exp (-ρ) * csSamChi ρ γ) * ∑ t ∈ Finset.range T, φ ‖gradient f (x t)‖ ≤
        f x₀ - infVal f := by
    calc (γ * Real.exp (-ρ) * csSamChi ρ γ) * ∑ t ∈ Finset.range T, φ ‖gradient f (x t)‖
        = ∑ t ∈ Finset.range T, (γ * Real.exp (-ρ) * csSamChi ρ γ) * φ ‖gradient f (x t)‖ :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ t ∈ Finset.range T, (f (x t) - f (x (t + 1))) := Finset.sum_le_sum fun t _ ↦ by
          have hd := descent_gradScale hf hρ hγ hχ x₀ t; dsimp only [x, φ] at hd ⊢; linarith
      _ = f (x 0) - f (x T) := Finset.sum_range_sub' (fun t ↦ f (x t)) T
      _ ≤ f x₀ - infVal f := by
          rw [show x 0 = x₀ from csSamIter_zero _ _ _ _ _]; linarith [infVal_le hf.bddBelow (x T)]
  have hprod_le := (mul_le_mul_of_nonneg_left hsum_lower hc_pos.le).trans hsum_upper
  set K := Real.exp ρ * (f x₀ - infVal f) / (γ * csSamChi ρ γ * (T : ℝ))
  have hφ_le : φ sMin ≤ K := by
    have hm := mul_le_mul_of_nonneg_left hprod_le
      (div_nonneg (Real.exp_nonneg ρ) (mul_pos (mul_pos hγ hχ) hT_pos).le)
    have hcancel : (Real.exp ρ / (γ * csSamChi ρ γ * (T : ℝ))) *
        ((γ * Real.exp (-ρ) * csSamChi ρ γ) * ((T : ℝ) * φ sMin)) = φ sMin := by
      rw [Real.exp_neg]; field_simp [hγ.ne', hχ.ne', (Real.exp_pos ρ).ne', hT_pos.ne']
    linarith [show (Real.exp ρ / (γ * csSamChi ρ γ * (T : ℝ))) * (f x₀ - infVal f) = K by
      dsimp only [K]; ring]
  have hden_pos := add_pos_of_pos_of_nonneg hf.L₀_pos (mul_nonneg hf.L₁_nonneg hsMin)
  have hK_nonneg : 0 ≤ K := div_nonneg
    (mul_nonneg (Real.exp_nonneg ρ) (sub_infVal_nonneg hf.bddBelow x₀))
    (mul_pos (mul_pos hγ hχ) hT_pos).le
  set A := Real.exp ρ * L₀ * (f x₀ - infVal f) / (γ * csSamChi ρ γ * (T : ℝ))
  set B := Real.exp ρ * L₁ * (f x₀ - infVal f) / (γ * csSamChi ρ γ * (T : ℝ))
  have hAB : K * L₀ = A ∧ K * L₁ = B := ⟨by dsimp [K, A]; ring, by dsimp [K, B]; ring⟩
  have hsq_lin : sMin ^ 2 ≤ A + B * sMin :=
    ((div_le_iff₀ hden_pos).mp hφ_le).trans_eq (by dsimp [K, A, B]; ring)
  have hs_le : sMin ≤ Real.sqrt A + B := by
    linarith [le_add_sqrt_of_sq_le (hAB.1 ▸ mul_nonneg hK_nonneg hf.L₀_pos.le)
      (hAB.2 ▸ mul_nonneg hK_nonneg hf.L₁_nonneg) hsq_lin]
  exact (Finset.inf'_le (fun t ↦ ‖gradient f (x t)‖ ^ 2) htMin_mem).trans
    (pow_le_pow_left₀ hsMin hs_le 2)

/-- Existential form of the nonconvex gradient-scale CS-SAM convergence rate: for every $T \ge 1$,
some iterate $0 \le t < T$ achieves the squared gradient norm bound. -/
theorem exists_lt_norm_gradient_sq_le_of_gradScale {L₀ L₁ : ℝ} {f : H → ℝ}
    (hf : IsL0L1Objective L₀ L₁ f) {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hχ : 0 < csSamChi ρ γ)
    (x₀ : H) {T : ℕ} (hT : 1 ≤ T) :
    ∃ t < T,
      ‖gradient f (csSamIter f (gradCurvatureScale L₀ L₁ f) ρ γ x₀ t)‖ ^ 2 ≤
        (Real.sqrt (Real.exp ρ * L₀ * (f x₀ - infVal f) / (γ * csSamChi ρ γ * (T : ℝ))) +
          Real.exp ρ * L₁ * (f x₀ - infVal f) / (γ * csSamChi ρ γ * (T : ℝ))) ^ 2 := by
  have hne := Finset.nonempty_range_iff.mpr (Nat.one_le_iff_ne_zero.mp hT)
  obtain ⟨t, ht_mem, ht_eq⟩ := Finset.exists_mem_eq_inf' hne
    (fun t ↦ ‖gradient f (csSamIter f (gradCurvatureScale L₀ L₁ f) ρ γ x₀ t)‖ ^ 2)
  exact ⟨t, Finset.mem_range.mp ht_mem, ht_eq ▸ thm_L_rates_nonconvex hf hρ hγ hχ x₀ hT⟩

/-- Convex last-iterate convergence rate for CS-SAM under $(L_0, L_1)$-smoothness with scale
$M_L$: if $f$ is convex with a global minimizer $x_\star$ and $\rho \ge 0$, $\gamma > 0$,
$\chi(\rho, \gamma) > 0$, $c_0(\rho, \gamma) \ge 0$, then for every $T \ge 1$,
$f(x_T) - f_\star \le e^\rho \bigl(L_0 \|x_0 - x_\star\|^2 +
L_1 \|x_0 - x_\star\| (f(x_0) - f_\star)\bigr) / (\gamma \chi(\rho, \gamma) T)$. -/
theorem thm_L_rates_convex {L₀ L₁ : ℝ} {f : H → ℝ} (hf : IsL0L1Objective L₀ L₁ f)
    (hconv : ConvexOn ℝ univ f) {xStar : H} (hmin : IsMinOn f univ xStar)
    {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hχ : 0 < csSamChi ρ γ) (hc₀ : 0 ≤ csSamC0 ρ γ)
    (x₀ : H) {T : ℕ} (hT : 1 ≤ T) :
    f (csSamIter f (gradCurvatureScale L₀ L₁ f) ρ γ x₀ T) - infVal f ≤
      Real.exp ρ * (L₀ * ‖x₀ - xStar‖ ^ 2 + L₁ * ‖x₀ - xStar‖ * (f x₀ - infVal f)) /
        (γ * csSamChi ρ γ * (T : ℝ)) := by
  let M := gradCurvatureScale L₀ L₁ f
  have hM : IsAdmissibleCurvatureScale L₁ f M := prop_admissible_gradScale hf
  let x : ℕ → H := csSamIter f M ρ γ x₀
  have hant : Antitone (fun t ↦ f (x t) - infVal f) :=
    antitone_csSamIter_sub_infVal hM hρ hγ hχ x₀
  rcases eq_or_ne x₀ xStar with rfl | hx₀
  · have hle : f (x T) - infVal f ≤ f (x 0) - infVal f := hant (Nat.zero_le T)
    have h0 : f (x 0) - infVal f = 0 := by
      rw [show x 0 = x₀ from csSamIter_zero _ _ _ _ _, infVal_eq_of_isMinOn hmin, sub_self]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_mul, add_zero, zero_div]; linarith
  · set D := ‖x₀ - xStar‖
    have hD_pos : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hx₀)
    have hf_diff : Differentiable ℝ f := hf.contDiff.differentiable (by norm_num)
    set Den := L₀ * D ^ 2 + L₁ * D * (f x₀ - infVal f)
    have hDen_pos : 0 < Den := add_pos_of_pos_of_nonneg (mul_pos hf.L₀_pos (sq_pos_of_pos hD_pos))
      (mul_nonneg (mul_nonneg hf.L₁_nonneg hD_pos.le) (sub_infVal_nonneg hf.bddBelow x₀))
    set β := γ * Real.exp (-ρ) * csSamChi ρ γ / Den
    have hβ_pos : 0 < β := div_pos (mul_pos (mul_pos hγ (Real.exp_pos (-ρ))) hχ) hDen_pos
    have hrec : ∀ t : ℕ,
        f (x (t + 1)) - infVal f ≤ (f (x t) - infVal f) - β * (f (x t) - infVal f) ^ 2 :=
      fun t ↦ by
      set gt := f (x t) - infVal f
      have hgt_nonneg : 0 ≤ gt := sub_infVal_nonneg hf.bddBelow (x t)
      have hgt_le_zero : gt ≤ f x₀ - infVal f := by
        have h := hant (Nat.zero_le t); dsimp only at h
        rwa [show x 0 = x₀ from csSamIter_zero _ _ _ _ _] at h
      have hfejer : ‖x t - xStar‖ ≤ D := norm_csSamIter_sub_le hconv hmin hM hρ hγ hc₀ x₀ t
      have hgt_le_grad : gt ≤ ‖gradient f (x t)‖ * D := by
        have hc := add_inner_gradient_le_of_convexOn hconv (hf_diff (x t)) xStar
        have hneg : ⟪gradient f (x t), xStar - x t⟫_ℝ = -⟪gradient f (x t), x t - xStar⟫_ℝ := by
          rw [← inner_neg_right, neg_sub]
        exact (by linarith [infVal_eq_of_isMinOn hmin] :
          gt ≤ ⟪gradient f (x t), x t - xStar⟫_ℝ).trans
          ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hfejer (norm_nonneg _)))
      have hmono := monotoneOn_sq_div_linear hf.L₀_pos hf.L₁_nonneg
        (div_nonneg hgt_nonneg hD_pos.le) (norm_nonneg _) ((div_le_iff₀ hD_pos).mpr hgt_le_grad)
      have hden_t_pos : 0 < L₀ * D ^ 2 + L₁ * D * gt := add_pos_of_pos_of_nonneg
        (mul_pos hf.L₀_pos (sq_pos_of_pos hD_pos))
        (mul_nonneg (mul_nonneg hf.L₁_nonneg hD_pos.le) hgt_nonneg)
      have hden_t_le : L₀ * D ^ 2 + L₁ * D * gt ≤ Den := by
        dsimp only [Den]
        linarith [mul_le_mul_of_nonneg_left hgt_le_zero (mul_nonneg hf.L₁_nonneg hD_pos.le)]
      have hrewrite : (gt / D) ^ 2 / (L₀ + L₁ * (gt / D)) =
          gt ^ 2 / (L₀ * D ^ 2 + L₁ * D * gt) := by field_simp [hD_pos.ne']
      have hfrac_lower : gt ^ 2 / Den ≤
          ‖gradient f (x t)‖ ^ 2 / (L₀ + L₁ * ‖gradient f (x t)‖) :=
        (div_le_div_of_nonneg_left (sq_nonneg gt) hden_t_pos hden_t_le).trans (hrewrite ▸ hmono)
      have hdesc := descent_gradScale hf hρ hγ hχ x₀ t
      have hmul := mul_le_mul_of_nonneg_left hfrac_lower
        (mul_pos (mul_pos hγ (Real.exp_pos (-ρ))) hχ).le
      dsimp only [x, M, gt, β] at hdesc hmul ⊢
      linarith [show (γ * Real.exp (-ρ) * csSamChi ρ γ) * (gt ^ 2 / Den) =
        (γ * Real.exp (-ρ) * csSamChi ρ γ / Den) * gt ^ 2 by ring]
    have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
    refine (lem_recursion hant hrec hβ_pos hT).trans_eq ?_
    dsimp only [β, Den, D]; rw [Real.exp_neg]
    field_simp [hγ.ne', hχ.ne', (Real.exp_pos ρ).ne', hDen_pos.ne', hT_pos.ne']

/-- Linear convergence rate for CS-SAM under $(L_0, L_1)$-smoothness and the $\mu$-PL condition
with scale $M_L$: for $\rho \ge 0$, $\gamma > 0$, $\chi(\rho, \gamma) > 0$, and every $T \ge 0$,
$f(x_T) - f_\star \le \bigl(1 - 2 \mu \gamma e^{-\rho} \chi(\rho, \gamma) /
(L_0 + L_1 \sqrt{2 \mu (f(x_0) - f_\star)})\bigr)^T (f(x_0) - f_\star)$. -/
theorem thm_L_rates_pl {L₀ L₁ : ℝ} {f : H → ℝ} (hf : IsL0L1Objective L₀ L₁ f)
    {μ : ℝ} (hPL : IsPLObjective μ f) {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 < γ)
    (hχ : 0 < csSamChi ρ γ) (x₀ : H) (T : ℕ) :
    f (csSamIter f (gradCurvatureScale L₀ L₁ f) ρ γ x₀ T) - infVal f ≤
      (1 - 2 * μ * γ * Real.exp (-ρ) * csSamChi ρ γ /
        (L₀ + L₁ * Real.sqrt (2 * μ * (f x₀ - infVal f)))) ^ T *
        (f x₀ - infVal f) := by
  let M := gradCurvatureScale L₀ L₁ f
  have hM : IsAdmissibleCurvatureScale L₁ f M := prop_admissible_gradScale hf
  let x : ℕ → H := csSamIter f M ρ γ x₀
  let g : ℕ → ℝ := fun t ↦ f (x t) - infVal f
  obtain ⟨hμ, hPL_pt⟩ := isPLObjective_iff.mp hPL
  have hant : Antitone g := antitone_csSamIter_sub_infVal hM hρ hγ hχ x₀
  have hg_nonneg : ∀ t : ℕ, 0 ≤ g t := fun t ↦ sub_infVal_nonneg hf.bddBelow (x t)
  have hg0_eq : g 0 = f x₀ - infVal f := by simp [g, x]
  rcases eq_or_lt_of_le (hg_nonneg 0) with hg0 | hg0_pos
  · rw [← hg0_eq, ← hg0, mul_zero]; linarith [hant (Nat.zero_le T)]
  · set rate := 2 * μ * γ * Real.exp (-ρ) * csSamChi ρ γ /
      (L₀ + L₁ * Real.sqrt (2 * μ * (f x₀ - infVal f)))
    have hstep : ∀ t : ℕ, g (t + 1) ≤ (1 - rate) * g t := fun t ↦ by
      have h2μ_nonneg : 0 ≤ 2 * μ * g t :=
        mul_nonneg (mul_nonneg zero_le_two hμ.le) (hg_nonneg t)
      have hsqrt_le_grad : Real.sqrt (2 * μ * g t) ≤ ‖gradient f (x t)‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (gradient f (x t)))]
        exact Real.sqrt_le_sqrt (hPL_pt (x t)).2
      have hmono := monotoneOn_sq_div_linear hf.L₀_pos hf.L₁_nonneg
        (Real.sqrt_nonneg _) (norm_nonneg _) hsqrt_le_grad
      dsimp only at hmono; rw [Real.sq_sqrt h2μ_nonneg] at hmono
      have hsqrt_le_init :
          Real.sqrt (2 * μ * g t) ≤ Real.sqrt (2 * μ * (f x₀ - infVal f)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hg0_eq ▸ hant (Nat.zero_le t))
          (mul_nonneg zero_le_two hμ.le))
      have hden_pos : 0 < L₀ + L₁ * Real.sqrt (2 * μ * g t) :=
        add_pos_of_pos_of_nonneg hf.L₀_pos (mul_nonneg hf.L₁_nonneg (Real.sqrt_nonneg _))
      have hden_le : L₀ + L₁ * Real.sqrt (2 * μ * g t) ≤
          L₀ + L₁ * Real.sqrt (2 * μ * (f x₀ - infVal f)) := by
        linarith [mul_le_mul_of_nonneg_left hsqrt_le_init hf.L₁_nonneg]
      have hfrac_lower := (div_le_div_of_nonneg_left h2μ_nonneg hden_pos hden_le).trans hmono
      have hdesc := descent_gradScale hf hρ hγ hχ x₀ t
      have hmul := mul_le_mul_of_nonneg_left hfrac_lower
        (mul_pos (mul_pos hγ (Real.exp_pos (-ρ))) hχ).le
      dsimp only [g, x, M, rate] at hdesc hmul ⊢
      linarith [show (γ * Real.exp (-ρ) * csSamChi ρ γ) *
          ((2 * μ * (f (csSamIter f (gradCurvatureScale L₀ L₁ f) ρ γ x₀ t) - infVal f)) /
            (L₀ + L₁ * Real.sqrt (2 * μ * (f x₀ - infVal f)))) =
        (2 * μ * γ * Real.exp (-ρ) * csSamChi ρ γ /
          (L₀ + L₁ * Real.sqrt (2 * μ * (f x₀ - infVal f)))) *
            (f (csSamIter f (gradCurvatureScale L₀ L₁ f) ρ γ x₀ t) - infVal f) by ring]
    have h1_nonneg : 0 ≤ 1 - rate := by nlinarith [hstep 0, hg_nonneg 1]
    have hind : ∀ n : ℕ, g n ≤ (1 - rate) ^ n * g 0 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        calc g (n + 1) ≤ (1 - rate) * g n := hstep n
          _ ≤ (1 - rate) * ((1 - rate) ^ n * g 0) := mul_le_mul_of_nonneg_left ih h1_nonneg
          _ = (1 - rate) ^ (n + 1) * g 0 := by rw [pow_succ', mul_assoc]
    simpa [g, x, M, hg0_eq] using hind T

/-- Bundled nonconvex, convex, and Polyak–Łojasiewicz convergence rates for CS-SAM run with the
gradient curvature scale $M_L(x) = L_0 + L_1 \|\nabla f(x)\|$ under $(L_0, L_1)$-smoothness for
every $T \ge 1$. -/
theorem thm_L_rates {L₀ L₁ : ℝ} {f : H → ℝ} (hf : IsL0L1Objective L₀ L₁ f)
    {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hχ : 0 < csSamChi ρ γ) (x₀ : H) {T : ℕ} (hT : 1 ≤ T) :
    ((Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.one_le_iff_ne_zero.mp hT))
        (fun t ↦ ‖gradient f (csSamIter f (gradCurvatureScale L₀ L₁ f) ρ γ x₀ t)‖ ^ 2) ≤
      (Real.sqrt (Real.exp ρ * L₀ * (f x₀ - infVal f) / (γ * csSamChi ρ γ * (T : ℝ))) +
        Real.exp ρ * L₁ * (f x₀ - infVal f) / (γ * csSamChi ρ γ * (T : ℝ))) ^ 2) ∧
    (ConvexOn ℝ univ f → ∀ xStar : H, IsMinOn f univ xStar → 0 ≤ csSamC0 ρ γ →
      f (csSamIter f (gradCurvatureScale L₀ L₁ f) ρ γ x₀ T) - infVal f ≤
        Real.exp ρ * (L₀ * ‖x₀ - xStar‖ ^ 2 + L₁ * ‖x₀ - xStar‖ * (f x₀ - infVal f)) /
          (γ * csSamChi ρ γ * (T : ℝ))) ∧
    (∀ μ : ℝ, IsPLObjective μ f →
      f (csSamIter f (gradCurvatureScale L₀ L₁ f) ρ γ x₀ T) - infVal f ≤
        (1 - 2 * μ * γ * Real.exp (-ρ) * csSamChi ρ γ /
          (L₀ + L₁ * Real.sqrt (2 * μ * (f x₀ - infVal f)))) ^ T *
          (f x₀ - infVal f)) :=
  ⟨thm_L_rates_nonconvex hf hρ hγ hχ x₀ hT,
    fun hconv _ hmin hc₀ ↦ thm_L_rates_convex hf hconv hmin hρ hγ hχ hc₀ x₀ hT,
    fun _ hPL ↦ thm_L_rates_pl hf hPL hρ hγ hχ x₀ T⟩

/-! ### Recovery of curvature-scaled gradient descent at `ρ = 0` and `γ = log 2` -/

/-- At $\rho = 0$ and $\gamma = \log 2$, the product $\gamma \chi(0, \gamma)$ simplifies to
$2 \log 2 - 1$. -/
theorem mul_csSamChi_zero_log_two :
    Real.log 2 * csSamChi 0 (Real.log 2) = 2 * Real.log 2 - 1 := by
  rw [mul_csSamChi_zero_rho, Real.exp_log two_pos]; ring

/-- Strict positivity $0 < \chi(0, \log 2)$ of the CS-SAM descent factor at $\rho = 0$ and
$\gamma = \log 2$. -/
theorem csSamChi_zero_log_two_pos : 0 < csSamChi 0 (Real.log 2) :=
  (mul_pos_iff_of_pos_left (Real.log_pos one_lt_two)).mp
    (mul_csSamChi_zero_log_two ▸ two_mul_log_two_sub_one_pos)

/-- Nonnegativity $0 \le c_0(0, \log 2)$ of the Fejér constant at $\rho = 0$ and
$\gamma = \log 2$. -/
theorem csSamC0_zero_log_two_nonneg : 0 ≤ csSamC0 0 (Real.log 2) := by
  rw [csSamC0_zero_rho]
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he2_lt : Real.exp 2 < (2 : ℝ) ^ 3 := by
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9]
  have hlog : 2 < Real.log ((2 : ℝ) ^ 3) := by
    have h := Real.log_lt_log (Real.exp_pos 2) he2_lt; rwa [Real.log_exp] at h
  rw [Real.log_pow] at hlog; push_cast at hlog
  have hdiv : Real.log 2 / (2 * (2 * Real.log 2 - 1)) ≤ 1 :=
    (div_le_one (mul_pos two_pos two_mul_log_two_sub_one_pos)).mpr (by linarith)
  linarith

/-- At $\rho = 0$, the rate prefactor $e^\rho / (\gamma \chi(\rho, \gamma))$ equals
$1 / (1 + 2\gamma - e^\gamma)$. -/
theorem exp_div_mul_csSamChi_zero_rho (γ : ℝ) :
    Real.exp 0 / (γ * csSamChi 0 γ) = 1 / (1 + 2 * γ - Real.exp γ) := by
  rw [Real.exp_zero, mul_csSamChi_zero_rho]

/-- At $\rho = 0$ and $\gamma = \log 2$, the rate prefactor $e^\rho / (\gamma \chi(\rho, \gamma))$
equals $1 / (2 \log 2 - 1)$. -/
theorem exp_div_mul_csSamChi_zero_log_two :
    Real.exp 0 / (Real.log 2 * csSamChi 0 (Real.log 2)) = 1 / (2 * Real.log 2 - 1) := by
  rw [Real.exp_zero, mul_csSamChi_zero_log_two]

/-- Specialization of the gradient-scale CS-SAM convergence rates to $\rho = 0$, recovering the
nonconvex, convex, and PL convergence rates of gradient-scale CS-GD (`csGdIter`) with step size
$\gamma / (L_0 + L_1 \|\nabla f(x_t)\|)$ whenever $\gamma > 0$ and $1 + 2\gamma - e^\gamma > 0$. -/
theorem csGd_L_rates {L₀ L₁ : ℝ} {f : H → ℝ} (hf : IsL0L1Objective L₀ L₁ f)
    {γ : ℝ} (hγ : 0 < γ) (hγ_exp : 0 < 1 + 2 * γ - Real.exp γ) (x₀ : H) {T : ℕ} (hT : 1 ≤ T) :
    ((Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.one_le_iff_ne_zero.mp hT))
        (fun t ↦ ‖gradient f (csGdIter f (gradCurvatureScale L₀ L₁ f) γ x₀ t)‖ ^ 2) ≤
      (Real.sqrt (L₀ * (f x₀ - infVal f) / ((1 + 2 * γ - Real.exp γ) * (T : ℝ))) +
        L₁ * (f x₀ - infVal f) / ((1 + 2 * γ - Real.exp γ) * (T : ℝ))) ^ 2) ∧
    (ConvexOn ℝ univ f → ∀ xStar : H, IsMinOn f univ xStar → 0 ≤ csSamC0 0 γ →
      f (csGdIter f (gradCurvatureScale L₀ L₁ f) γ x₀ T) - infVal f ≤
        (L₀ * ‖x₀ - xStar‖ ^ 2 + L₁ * ‖x₀ - xStar‖ * (f x₀ - infVal f)) /
          ((1 + 2 * γ - Real.exp γ) * (T : ℝ))) ∧
    (∀ μ : ℝ, IsPLObjective μ f →
      f (csGdIter f (gradCurvatureScale L₀ L₁ f) γ x₀ T) - infVal f ≤
        (1 - 2 * μ * (1 + 2 * γ - Real.exp γ) /
          (L₀ + L₁ * Real.sqrt (2 * μ * (f x₀ - infVal f)))) ^ T *
          (f x₀ - infVal f)) := by
  have hχ : 0 < csSamChi 0 γ := (mul_pos_iff_of_pos_left hγ).mp (by rwa [mul_csSamChi_zero_rho])
  obtain ⟨hncv, hcvx, hpl⟩ := thm_L_rates hf le_rfl hγ hχ x₀ hT
  simp only [csSamIter_zero_rho, Real.exp_zero, one_mul, mul_csSamChi_zero_rho] at hncv hcvx
  refine ⟨hncv, hcvx, fun μ hPL ↦ ?_⟩
  have hp := hpl μ hPL
  simp only [csSamIter_zero_rho, neg_zero, Real.exp_zero, mul_one] at hp
  rwa [show 2 * μ * γ * csSamChi 0 γ = 2 * μ * (γ * csSamChi 0 γ) by ring,
    mul_csSamChi_zero_rho] at hp

/-- Unconditional nonconvex, convex, and PL convergence rates for gradient-scale CS-GD at the
optimal zero-perturbation step parameter $\gamma = \log 2$, with rate constant
$1 / (2 \log 2 - 1)$. -/
theorem csGd_L_rates_log_two {L₀ L₁ : ℝ} {f : H → ℝ} (hf : IsL0L1Objective L₀ L₁ f)
    (x₀ : H) {T : ℕ} (hT : 1 ≤ T) :
    ((Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.one_le_iff_ne_zero.mp hT))
        (fun t ↦ ‖gradient f (csGdIter f (gradCurvatureScale L₀ L₁ f) (Real.log 2) x₀ t)‖ ^ 2) ≤
      (Real.sqrt (L₀ * (f x₀ - infVal f) / ((2 * Real.log 2 - 1) * (T : ℝ))) +
        L₁ * (f x₀ - infVal f) / ((2 * Real.log 2 - 1) * (T : ℝ))) ^ 2) ∧
    (ConvexOn ℝ univ f → ∀ xStar : H, IsMinOn f univ xStar →
      f (csGdIter f (gradCurvatureScale L₀ L₁ f) (Real.log 2) x₀ T) - infVal f ≤
        (L₀ * ‖x₀ - xStar‖ ^ 2 + L₁ * ‖x₀ - xStar‖ * (f x₀ - infVal f)) /
          ((2 * Real.log 2 - 1) * (T : ℝ))) ∧
    (∀ μ : ℝ, IsPLObjective μ f →
      f (csGdIter f (gradCurvatureScale L₀ L₁ f) (Real.log 2) x₀ T) - infVal f ≤
        (1 - 2 * μ * (2 * Real.log 2 - 1) /
          (L₀ + L₁ * Real.sqrt (2 * μ * (f x₀ - infVal f)))) ^ T *
          (f x₀ - infVal f)) := by
  have h_id : 1 + 2 * Real.log 2 - Real.exp (Real.log 2) = 2 * Real.log 2 - 1 := by
    rw [Real.exp_log two_pos]; ring
  obtain ⟨hncv, hcvx, hpl⟩ := csGd_L_rates hf (Real.log_pos one_lt_two)
    (h_id ▸ two_mul_log_two_sub_one_pos) x₀ hT
  rw [h_id] at hncv
  refine ⟨hncv, fun hconv xStar hmin ↦ ?_, fun μ hPL ↦ ?_⟩
  · have hc := hcvx hconv xStar hmin csSamC0_zero_log_two_nonneg; rwa [h_id] at hc
  · have hp := hpl μ hPL; rwa [h_id] at hp

end Papers.arxiv_2610_29192
