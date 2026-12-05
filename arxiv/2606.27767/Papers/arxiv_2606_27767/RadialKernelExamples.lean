module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Pierre-Cyril
   Aubin-Frankowski, Youssef Mroueh, "Difference of Convex Programming in the Wasserstein Space
   with Applications to MMD Optimization", arXiv:2606.27767 (v2),
   https://arxiv.org/abs/2606.27767. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27767.RadialHessianBounds

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Explicit Radial Kernel DC Decompositions and Eigenvalue Bounds

This module formalizes the explicit radial kernel DC decompositions and radial Hessian
eigenvalue bounds from Appendix C.1 (`appendix.tex`, lines 206–331; `neurips_2026.tex`,
lines 438–525, 614, Table 1) of Clément Bonet, Pierre-Cyril Aubin-Frankowski, and Youssef Mroueh,
*Difference of Convex Programming in the Wasserstein Space with Applications to MMD Optimization*
(`arXiv:2606.27767v2`):

- **Example 1**: for the Gaussian kernel
  $k(x, y) = e^{-\|x - y\|_2^2 / (2h)}$, `example_decomposition_luu` gives the $(1/h)$-Lipschitz
  bound on $\nabla\psi$ and the Luu et al. DC decomposition for $\alpha \ge 1/h$, while
  `example_decomposition_luu_joint_smooth` proves the v2 joint-gradient $L$-smoothness bound
  with $L = 2/h$ (`appendix.tex`, lines 206–214; `neurips_2026.tex`, lines 438–441, 614) and
  strict strong total convexity for $\alpha \ge 2/h$ (in particular $\alpha = 2/h$).
- **Lemma 5**: $\cosh/\sinh$ DC decomposition of the Gaussian
  kernel $e^{-\alpha\|x - y\|_2^2} = \cosh(\alpha\|x - y\|_2^2) - \sinh(\alpha\|x - y\|_2^2)$
  and exact radial Hessian eigenvalue bounds $\lambda_\pm, \Lambda_\pm$ on $[0, R]$
  (`appendix.tex`, lines 236–248).
- **Lemma**: both the 1D Jordan decomposition
  $(e^{-\alpha t} + \alpha t) - \alpha t$ and the algebraic power-series `HasSum` decomposition
  into $\cosh(\alpha t) - \sinh(\alpha t)$ for $t \ge 0$ (`neurips_2026.tex`, lines 523–525;
  `appendix.tex`, lines 261–263 and Proof E.4, lines 982–1003).
- **Proposition 8**: Jordan DC decomposition
  $e^{-\alpha\|x - y\|_2^2} = (e^{-\alpha\|x - y\|_2^2} + \alpha\|x - y\|_2^2) -
  \alpha\|x - y\|_2^2$ on $[0, \infty)$ with $\lambda_+ = 0$,
  $\Lambda_+ = 2\alpha(1 + 2e^{-3/2})$, $\lambda_- = \Lambda_- = 2\alpha$
  (`appendix.tex`, lines 270–282; `neurips_2026.tex`, Table 1 lines 490–498).
- **Lemma 6**: DC decomposition of the smoothed Riesz kernel
  $-\sqrt{\varepsilon + \|x - y\|_2^2}$ on $[0, R]$ with $\lambda_+ = \Lambda_+ = 0$,
  $\lambda_- = \varepsilon / (\varepsilon + R)^{3/2}$, $\Lambda_- = 1 / \sqrt{\varepsilon}$
  (`appendix.tex`, lines 301–309).
- **Lemma 7**: Jordan DC decomposition of the rational quadratic
  kernel $(c^2 + \|x - y\|_2^2)^{-\alpha}$ ($\alpha \ge 1, c > 0$) on $[0, \infty)$ with
  $\lambda_+ = 0$, $\Lambda_+ = f(s^*)$ at $s^* = \frac{6c^2}{4(\alpha + 2) - 6}$, and
  $\lambda_- = \Lambda_- = 2\alpha c^{-2(\alpha + 1)}$ (`appendix.tex`, lines 317–326).

## Formalization notes

- In `neurips_2026.tex` (lines 531–534) and `appendix.tex` (lines 131–163, 241–248, 306–309),
  the upper endpoint for $s = \|x - y\|_2^2$ is written $S_*$ rather than $S_*^2$ (and
  `appendix.tex` Proof E.6, lines 1119 and 1124, omits the factor $S_*$ included in Lemma 5,
  lines 243 and 247); our theorems parameterize by the squared-distance bound $R \ge 0$ (e.g.
  $R = \mathrm{sqDiam}(\Omega)$) and prove the exact Lemma 5 formulas with the $R$ factor.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2606_27767

/-! ### 1. Gaussian Kernel: Luu et al. Optimal Constant (Example 1) -/

section GaussianLuu

/-- **Example 1**: for the Gaussian kernel
$k(x, y) = e^{-\|x - y\|_2^2 / (2h)}$ ($h > 0$), the radial profile
$\psi(z) = e^{-\|z\|_2^2 / (2h)}$ is $C^1$, even, and has $(1/h)$-Lipschitz gradient
$\nabla\psi(z) = -\frac{1}{h}e^{-\|z\|_2^2/(2h)} z$, so the Luu et al. decomposition
(`luuMmd_isTotallyConvex`) applies for any $\alpha \ge 1/h$ (`appendix.tex`, lines 212–214). -/
theorem example_decomposition_luu {d : ℕ} {h α : ℝ} (hh : 0 < h) (hα : 1 / h ≤ α) (ν : P2 d) :
    let ψ : Euc d → ℝ := fun z ↦ Real.exp (-‖z‖ ^ 2 / (2 * h))
    (∀ x y : Euc d, ‖∇ ψ x - ∇ ψ y‖ ≤ (1 / h) * ‖x - y‖) ∧
      0 ≤ 2 * (α - 1 / h) ∧ 0 ≤ 2 * α - 1 / h ∧
      IsTotallyConvex (2 * (α - 1 / h)) (luuMmdFp (fun x y ↦ ψ (x - y)) ν α) ∧
      IsTotallyConvex (2 * α - 1 / h) (luuMmdFm (fun x y ↦ ψ (x - y)) ν α) := by
  dsimp only
  let q : ℝ → ℝ := fun s ↦ Real.exp (-s / (2 * h))
  let q' : ℝ → ℝ := fun s ↦ -(1 / (2 * h)) * Real.exp (-s / (2 * h))
  let q'' : ℝ → ℝ := fun s ↦ (1 / (2 * h)) ^ 2 * Real.exp (-s / (2 * h))
  have hq : ∀ s : ℝ, HasDerivAt q (q' s) s := fun s ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ -u / (2 * h)) (-(1 / (2 * h))) s := by
      simpa [div_eq_mul_inv, mul_comm] using (hasDerivAt_id s).const_mul (-(1 / (2 * h)))
    simpa [q, q', mul_comm] using hd.exp
  have hq' : ∀ s : ℝ, HasDerivAt q' (q'' s) s := fun s ↦ by
    convert (hq s).const_mul (-(1 / (2 * h))) using 1
    dsimp only [q'']; ring
  have hψ_grad : ∀ z : Euc d,
      HasGradientAt (fun x : Euc d ↦ Real.exp (-‖x‖ ^ 2 / (2 * h)))
        ((2 * q' (‖z‖ ^ 2)) • z) z := fun z ↦ hasGradientAt_radial (hq (‖z‖ ^ 2))
  have hop : ∀ z : Euc d, ‖radialHessianOp (q' (‖z‖ ^ 2)) (q'' (‖z‖ ^ 2)) z‖ ≤ 1 / h := fun z ↦ by
    refine (radialHessianOp_opNorm_le (q' (‖z‖ ^ 2)) (q'' (‖z‖ ^ 2)) z).trans ?_
    let t : ℝ := ‖z‖ ^ 2 / h
    have ht : 0 ≤ t := by positivity
    have hexp_nn : 0 ≤ Real.exp (-t / 2) := Real.exp_nonneg _
    have hexp_le : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have harg : -‖z‖ ^ 2 / (2 * h) = -t / 2 := by dsimp only [t]; ring
    have h1 : |2 * q' (‖z‖ ^ 2)| ≤ 1 / h := by
      have heq : 2 * q' (‖z‖ ^ 2) = -(1 / h) * Real.exp (-t / 2) := by
        dsimp only [q']; rw [harg]; field_simp
      rw [heq, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / h),
        abs_of_nonneg hexp_nn]
      nlinarith [show (0 : ℝ) ≤ 1 / h by positivity]
    have h2 : |2 * q' (‖z‖ ^ 2) + 4 * ‖z‖ ^ 2 * q'' (‖z‖ ^ 2)| ≤ 1 / h := by
      have heq : 2 * q' (‖z‖ ^ 2) + 4 * ‖z‖ ^ 2 * q'' (‖z‖ ^ 2) =
          (1 / h) * ((t - 1) * Real.exp (-t / 2)) := by
        dsimp only [q', q'']; rw [harg]; dsimp only [t]; field_simp; ring
      rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / h), abs_mul,
        abs_of_nonneg hexp_nn]
      have habs_t1 : |t - 1| * Real.exp (-t / 2) ≤ 1 := by
        have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hexp_x : t / 2 ≤ Real.exp (t / 2 - 1) := by
          linarith [Real.add_one_le_exp (t / 2 - 1)]
        have hexp_half : t ≤ Real.exp (t / 2) := by
          have hsplit : Real.exp (t / 2) = Real.exp 1 * Real.exp (t / 2 - 1) := by
            rw [← Real.exp_add]; ring_nf
          rw [hsplit]
          nlinarith [Real.exp_nonneg (t / 2 - 1)]
        have hexp_ge1 : (1 : ℝ) ≤ Real.exp (t / 2) := Real.one_le_exp (by positivity)
        have habs_le : |t - 1| ≤ Real.exp (t / 2) :=
          abs_le.mpr ⟨by linarith [show (0 : ℝ) ≤ t from ht], by linarith⟩
        have hprod : Real.exp (t / 2) * Real.exp (-t / 2) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        calc |t - 1| * Real.exp (-t / 2)
            ≤ Real.exp (t / 2) * Real.exp (-t / 2) := mul_le_mul_of_nonneg_right habs_le hexp_nn
          _ = 1 := hprod
      nlinarith [show (0 : ℝ) ≤ 1 / h by positivity]
    exact max_le h1 h2
  have hψ_lip : ∀ x y : Euc d,
      ‖∇ (fun z : Euc d ↦ Real.exp (-‖z‖ ^ 2 / (2 * h))) x -
        ∇ (fun z : Euc d ↦ Real.exp (-‖z‖ ^ 2 / (2 * h))) y‖ ≤ (1 / h) * ‖x - y‖ := fun x y ↦ by
    rw [(hψ_grad x).gradient, (hψ_grad y).gradient]
    exact lipschitz_radialGrad_of_opNorm_le hq' hop x y
  have hψ_cd : ContDiff ℝ 1 (fun z : Euc d ↦ Real.exp (-‖z‖ ^ 2 / (2 * h))) := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun z ↦ (hψ_grad z).differentiableAt, ?_⟩
    have hg_cont : Continuous (fun z : Euc d ↦ (2 * q' (‖z‖ ^ 2)) • z) :=
      Differentiable.continuous fun z ↦ (hasFDerivAt_radialGrad (hq' (‖z‖ ^ 2))).differentiableAt
    refine ((InnerProductSpace.toDual ℝ (Euc d)).continuous.comp hg_cont).congr fun z ↦ ?_
    exact ((hψ_grad z).hasFDerivAt.fderiv).symm
  have hψ_even : ∀ z : Euc d, Real.exp (-‖-z‖ ^ 2 / (2 * h)) = Real.exp (-‖z‖ ^ 2 / (2 * h)) :=
    fun z ↦ by simp
  have hpos1 : 0 ≤ 2 * (α - 1 / h) := by linarith
  have hpos2 : 0 ≤ 2 * α - 1 / h := by
    have hinv_pos : 0 < 1 / h := by positivity
    linarith
  exact ⟨hψ_lip, hpos1, hpos2, luuMmd_isTotallyConvex hψ_cd hψ_even (by positivity) hψ_lip ν⟩

/-- **Example 1 (`\label{example:decomposition_luu}` — Joint-Gradient Smoothness and
$\alpha \ge 2/h$ Choice)**: for the Gaussian kernel $k(x, y) = \psi(x - y) =
e^{-\|x - y\|_2^2 / (2h)}$ ($h > 0$), the joint gradient
$(\nabla_x k(x, y), \nabla_y k(x, y)) = (\nabla\psi(x - y), -\nabla\psi(x - y))$ satisfies the
joint $L$-smoothness inequality (`neurips_2026.tex`, lines 438–441; `appendix.tex`, line 206) with
$L = 2/h$:
$$\|\nabla\psi(x - y) - \nabla\psi(x' - y')\|_2^2 +
    \|(-\nabla\psi(x - y)) - (-\nabla\psi(x' - y'))\|_2^2
  \le (2/h)^2 \bigl(\|x - x'\|_2^2 + \|y - y'\|_2^2\bigr).$$
Consequently, for any $\alpha \ge 2/h$ (in particular $\alpha = 2/h$, `neurips_2026.tex`, line 614;
`appendix.tex`, line 214), `luuMmdFp` is strictly $2(\alpha - 1/h)$-totally convex and `luuMmdFm` is
strictly $(2\alpha - 1/h)$-totally convex. -/
theorem example_decomposition_luu_joint_smooth {d : ℕ} {h α : ℝ} (hh : 0 < h)
    (hα : 2 / h ≤ α) (ν : P2 d) :
    let ψ : Euc d → ℝ := fun z ↦ Real.exp (-‖z‖ ^ 2 / (2 * h))
    (∀ x y : Euc d,
      HasGradientAt (fun u : Euc d ↦ ψ (u - y)) (∇ ψ (x - y)) x ∧
      HasGradientAt (fun v : Euc d ↦ ψ (x - v)) (-∇ ψ (x - y)) y) ∧
      (∀ x x' y y' : Euc d,
        ‖∇ ψ (x - y) - ∇ ψ (x' - y')‖ ^ 2 +
            ‖(-∇ ψ (x - y)) - (-∇ ψ (x' - y'))‖ ^ 2 ≤
          (2 / h) ^ 2 * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2)) ∧
      0 < 2 * (α - 1 / h) ∧ 0 < 2 * α - 1 / h ∧
      IsTotallyConvex (2 * (α - 1 / h)) (luuMmdFp (fun x y ↦ ψ (x - y)) ν α) ∧
      IsTotallyConvex (2 * α - 1 / h) (luuMmdFm (fun x y ↦ ψ (x - y)) ν α) := by
  dsimp only
  let ψ : Euc d → ℝ := fun z ↦ Real.exp (-‖z‖ ^ 2 / (2 * h))
  have hinv_pos : 0 < 1 / h := by positivity
  have h2div : 2 / h = 2 * (1 / h) := by ring
  have hα_two : 2 * (1 / h) ≤ α := h2div ▸ hα
  have hα_ge : 1 / h ≤ α := by linarith
  obtain ⟨hψ_lip, _, _, hFp_tc, hFm_tc⟩ := example_decomposition_luu hh hα_ge ν
  have hψ_diff : Differentiable ℝ ψ := fun z ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ -u / (2 * h)) (-(1 / (2 * h))) (‖z‖ ^ 2) := by
      simpa [div_eq_mul_inv, mul_comm] using (hasDerivAt_id (‖z‖ ^ 2)).const_mul (-(1 / (2 * h)))
    have hq : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / (2 * h)))
        (-(1 / (2 * h)) * Real.exp (-‖z‖ ^ 2 / (2 * h))) (‖z‖ ^ 2) := by
      simpa [mul_comm] using hd.exp
    exact (hasGradientAt_radial hq).differentiableAt
  have hpart : ∀ x y : Euc d,
      HasGradientAt (fun u : Euc d ↦ ψ (u - y)) (∇ ψ (x - y)) x ∧
      HasGradientAt (fun v : Euc d ↦ ψ (x - v)) (-∇ ψ (x - y)) y := fun x y ↦ by
    have hbase := (hψ_diff (x - y)).hasGradientAt.hasFDerivAt
    refine ⟨?_, ?_⟩
    · rw [hasGradientAt_iff_hasFDerivAt]
      have hsub1 : HasFDerivAt (fun u : Euc d ↦ u - y) (ContinuousLinearMap.id ℝ (Euc d)) x :=
        (hasFDerivAt_id x).sub_const y
      refine (hbase.comp x hsub1).congr_fderiv ?_
      ext v
      simp
    · rw [hasGradientAt_iff_hasFDerivAt]
      have hsub2 : HasFDerivAt (fun v : Euc d ↦ x - v) (-ContinuousLinearMap.id ℝ (Euc d)) y :=
        (hasFDerivAt_id y).const_sub x
      refine (hbase.comp y hsub2).congr_fderiv ?_
      ext v
      simp
  have hjoint : ∀ x x' y y' : Euc d,
      ‖∇ ψ (x - y) - ∇ ψ (x' - y')‖ ^ 2 +
          ‖(-∇ ψ (x - y)) - (-∇ ψ (x' - y'))‖ ^ 2 ≤
        (2 / h) ^ 2 * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2) := fun x x' y y' ↦ by
    have hneg_eq : (-∇ ψ (x - y)) - (-∇ ψ (x' - y')) = -(∇ ψ (x - y) - ∇ ψ (x' - y')) := by abel
    rw [hneg_eq, norm_neg]
    have hlip := hψ_lip (x - y) (x' - y')
    have hdiff_eq : (x - y) - (x' - y') = (x - x') - (y - y') := by abel
    rw [hdiff_eq] at hlip
    have hsq_lip : ‖∇ ψ (x - y) - ∇ ψ (x' - y')‖ ^ 2 ≤
        ((1 / h) * ‖(x - x') - (y - y')‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hlip 2
    have htri := norm_sub_le (x - x') (y - y')
    have hsq_sum : ‖(x - x') - (y - y')‖ ^ 2 ≤ 2 * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2) := by
      nlinarith [sq_nonneg (‖x - x'‖ - ‖y - y'‖), norm_nonneg (x - x'), norm_nonneg (y - y'),
        norm_nonneg ((x - x') - (y - y'))]
    calc ‖∇ ψ (x - y) - ∇ ψ (x' - y')‖ ^ 2 + ‖∇ ψ (x - y) - ∇ ψ (x' - y')‖ ^ 2
        = 2 * ‖∇ ψ (x - y) - ∇ ψ (x' - y')‖ ^ 2 := by ring
      _ ≤ 2 * ((1 / h) * ‖(x - x') - (y - y')‖) ^ 2 := by linarith
      _ = 2 * (1 / h) ^ 2 * ‖(x - x') - (y - y')‖ ^ 2 := by ring
      _ ≤ 2 * (1 / h) ^ 2 * (2 * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2)) := by
          gcongr
      _ = (2 / h) ^ 2 * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2) := by ring
  exact ⟨hpart, hjoint, by linarith, by linarith, hFp_tc, hFm_tc⟩

end GaussianLuu

/-! ### 2. Gaussian Kernel: $\cosh/\sinh$ and Jordan DC Decompositions (Lemma 5, Lemma, Prop. 8) -/

section GaussianDC

/-- **Lemma 5 (`\label{lem:DCGaussian}` — $\cosh/\sinh$ DC Decomposition of Gaussian Kernel)**:
for $\alpha > 0$ and $R \ge 0$, $e^{-\alpha s} = \cosh(\alpha s) - \sinh(\alpha s)$ on
$[0, R]$ satisfies $\lambda_+ = 0$, $\Lambda_+ = 2\alpha\sinh(\alpha R) + 4\alpha^2 R
\cosh(\alpha R)$, $\lambda_- = 2\alpha$, and $\Lambda_- = 2\alpha\cosh(\alpha R) +
4\alpha^2 R \sinh(\alpha R)$ (`appendix.tex`, lines 236–248). -/
theorem lem_DCGaussian {α R : ℝ} (hα : 0 < α) (hR : 0 ≤ R) :
    let qp : ℝ → ℝ := fun s ↦ Real.cosh (α * s)
    let q'p : ℝ → ℝ := fun s ↦ α * Real.sinh (α * s)
    let q''p : ℝ → ℝ := fun s ↦ α ^ 2 * Real.cosh (α * s)
    let qm : ℝ → ℝ := fun s ↦ Real.sinh (α * s)
    let q'm : ℝ → ℝ := fun s ↦ α * Real.cosh (α * s)
    let q''m : ℝ → ℝ := fun s ↦ α ^ 2 * Real.sinh (α * s)
    (∀ s : ℝ, Real.exp (-α * s) = qp s - qm s) ∧
      (∀ s : ℝ, HasDerivAt qp (q'p s) s) ∧ (∀ s : ℝ, HasDerivAt q'p (q''p s) s) ∧
      (∀ s : ℝ, HasDerivAt qm (q'm s) s) ∧ (∀ s : ℝ, HasDerivAt q'm (q''m s) s) ∧
      radialLowerEigOn q'p q''p (Set.Icc 0 R) = 0 ∧
      radialUpperEigOn q'p q''p (Set.Icc 0 R) =
        2 * α * Real.sinh (α * R) + 4 * α ^ 2 * R * Real.cosh (α * R) ∧
      radialLowerEigOn q'm q''m (Set.Icc 0 R) = 2 * α ∧
      radialUpperEigOn q'm q''m (Set.Icc 0 R) =
        2 * α * Real.cosh (α * R) + 4 * α ^ 2 * R * Real.sinh (α * R) := by
  dsimp only
  have hdecomp : ∀ s : ℝ, Real.exp (-α * s) = Real.cosh (α * s) - Real.sinh (α * s) := fun s ↦ by
    rw [neg_mul]
    exact (Real.cosh_sub_sinh (α * s)).symm
  have hqp : ∀ s : ℝ, HasDerivAt (fun u ↦ Real.cosh (α * u)) (α * Real.sinh (α * s)) s :=
    fun s ↦ by
      have hd : HasDerivAt (fun u : ℝ ↦ α * u) α s := by
        simpa using (hasDerivAt_id s).const_mul α
      have h1 := (Real.hasDerivAt_cosh (α * s)).comp s hd
      rw [Function.comp_def] at h1
      convert h1 using 1
      ring
  have hq'p : ∀ s : ℝ, HasDerivAt (fun u ↦ α * Real.sinh (α * u))
      (α ^ 2 * Real.cosh (α * s)) s := fun s ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ α * u) α s := by
      simpa using (hasDerivAt_id s).const_mul α
    have h1 := ((Real.hasDerivAt_sinh (α * s)).comp s hd).const_mul α
    rw [Function.comp_def] at h1
    convert h1 using 1
    ring
  have hqm : ∀ s : ℝ, HasDerivAt (fun u ↦ Real.sinh (α * u)) (α * Real.cosh (α * s)) s :=
    fun s ↦ by
      have hd : HasDerivAt (fun u : ℝ ↦ α * u) α s := by
        simpa using (hasDerivAt_id s).const_mul α
      have h1 := (Real.hasDerivAt_sinh (α * s)).comp s hd
      rw [Function.comp_def] at h1
      convert h1 using 1
      ring
  have hq'm : ∀ s : ℝ, HasDerivAt (fun u ↦ α * Real.cosh (α * u))
      (α ^ 2 * Real.sinh (α * s)) s := fun s ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ α * u) α s := by
      simpa using (hasDerivAt_id s).const_mul α
    have h1 := ((Real.hasDerivAt_cosh (α * s)).comp s hd).const_mul α
    rw [Function.comp_def] at h1
    convert h1 using 1
    ring
  have hlamp : radialLowerEigOn (fun s ↦ α * Real.sinh (α * s))
      (fun s ↦ α ^ 2 * Real.cosh (α * s)) (Set.Icc 0 R) = 0 := by
    rw [radialLowerEigOn_def]
    refine le_antisymm ?_ (Real.sInf_nonneg ?_)
    · have hbdd : BddBelow (Set.image (fun s : ℝ ↦ min (2 * (α * Real.sinh (α * s)))
          (2 * (α * Real.sinh (α * s)) + 4 * s * (α ^ 2 * Real.cosh (α * s)))) (Set.Icc 0 R)) :=
        ⟨0, by
          rintro _ ⟨s, hs, rfl⟩
          have h1 : 0 ≤ Real.sinh (α * s) := Real.sinh_nonneg_iff.mpr (mul_nonneg hα.le hs.1)
          have h2 : 0 ≤ Real.cosh (α * s) := (Real.cosh_pos _).le
          have hs0 := hs.1
          exact le_min (by positivity) (by positivity)⟩
      calc sInf (Set.image (fun s : ℝ ↦ min (2 * (α * Real.sinh (α * s)))
            (2 * (α * Real.sinh (α * s)) + 4 * s * (α ^ 2 * Real.cosh (α * s)))) (Set.Icc 0 R))
          ≤ min (2 * (α * Real.sinh (α * 0)))
              (2 * (α * Real.sinh (α * 0)) + 4 * 0 * (α ^ 2 * Real.cosh (α * 0))) :=
            csInf_le hbdd ⟨0, Set.left_mem_Icc.2 hR, rfl⟩
        _ = 0 := by simp
    · rintro _ ⟨s, hs, rfl⟩
      have h1 : 0 ≤ Real.sinh (α * s) := Real.sinh_nonneg_iff.mpr (mul_nonneg hα.le hs.1)
      have h2 : 0 ≤ Real.cosh (α * s) := (Real.cosh_pos _).le
      have hs0 := hs.1
      exact le_min (by positivity) (by positivity)
  have hΛp : radialUpperEigOn (fun s ↦ α * Real.sinh (α * s))
      (fun s ↦ α ^ 2 * Real.cosh (α * s)) (Set.Icc 0 R) =
      2 * α * Real.sinh (α * R) + 4 * α ^ 2 * R * Real.cosh (α * R) := by
    rw [radialUpperEigOn_def]
    have hub : ∀ s ∈ Set.Icc 0 R,
        max (2 * (α * Real.sinh (α * s)))
          (2 * (α * Real.sinh (α * s)) + 4 * s * (α ^ 2 * Real.cosh (α * s))) ≤
        2 * α * Real.sinh (α * R) + 4 * α ^ 2 * R * Real.cosh (α * R) := fun s hs ↦ by
      have hs0 := hs.1
      have hsinh_nn : 0 ≤ Real.sinh (α * s) := Real.sinh_nonneg_iff.mpr (mul_nonneg hα.le hs0)
      have hcosh_pos : 0 ≤ Real.cosh (α * s) := (Real.cosh_pos _).le
      have hnn : 0 ≤ 4 * s * (α ^ 2 * Real.cosh (α * s)) := by positivity
      have hmax : max (2 * (α * Real.sinh (α * s)))
          (2 * (α * Real.sinh (α * s)) + 4 * s * (α ^ 2 * Real.cosh (α * s))) =
          2 * α * Real.sinh (α * s) + 4 * α ^ 2 * s * Real.cosh (α * s) := by
        rw [max_eq_right (by linarith)]
        ring
      rw [hmax]
      have hsinh_le : Real.sinh (α * s) ≤ Real.sinh (α * R) :=
        Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hs.2 hα.le)
      have hcosh_le : Real.cosh (α * s) ≤ Real.cosh (α * R) := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hα.le hs0),
          abs_of_nonneg (mul_nonneg hα.le hR)]
        exact mul_le_mul_of_nonneg_left hs.2 hα.le
      have hsc_le : s * Real.cosh (α * s) ≤ R * Real.cosh (α * R) :=
        mul_le_mul hs.2 hcosh_le hcosh_pos hR
      nlinarith [show (0 : ℝ) ≤ 2 * α by positivity, show (0 : ℝ) ≤ 4 * α ^ 2 by positivity]
    refine le_antisymm (csSup_le (Set.Nonempty.image _ (Set.nonempty_Icc.mpr hR)) ?_) ?_
    · rintro _ ⟨s, hs, rfl⟩; exact hub s hs
    · have hbdd : BddAbove (Set.image (fun s : ℝ ↦ max (2 * (α * Real.sinh (α * s)))
          (2 * (α * Real.sinh (α * s)) + 4 * s * (α ^ 2 * Real.cosh (α * s)))) (Set.Icc 0 R)) :=
        ⟨2 * α * Real.sinh (α * R) + 4 * α ^ 2 * R * Real.cosh (α * R),
          by rintro _ ⟨s, hs, rfl⟩; exact hub s hs⟩
      have hcosh_pos : 0 ≤ Real.cosh (α * R) := (Real.cosh_pos _).le
      have hnn : 0 ≤ 4 * R * (α ^ 2 * Real.cosh (α * R)) := by positivity
      have hR_val : max (2 * (α * Real.sinh (α * R)))
          (2 * (α * Real.sinh (α * R)) + 4 * R * (α ^ 2 * Real.cosh (α * R))) =
          2 * α * Real.sinh (α * R) + 4 * α ^ 2 * R * Real.cosh (α * R) := by
        rw [max_eq_right (by linarith)]
        ring
      rw [← hR_val]
      exact le_csSup hbdd ⟨R, Set.right_mem_Icc.2 hR, rfl⟩
  have hlamm : radialLowerEigOn (fun s ↦ α * Real.cosh (α * s))
      (fun s ↦ α ^ 2 * Real.sinh (α * s)) (Set.Icc 0 R) = 2 * α := by
    rw [radialLowerEigOn_def]
    have hlb : ∀ s ∈ Set.Icc 0 R,
        2 * α ≤ min (2 * (α * Real.cosh (α * s)))
          (2 * (α * Real.cosh (α * s)) + 4 * s * (α ^ 2 * Real.sinh (α * s))) := fun s hs ↦ by
      have hs0 := hs.1
      have hsinh_nn : 0 ≤ Real.sinh (α * s) := Real.sinh_nonneg_iff.mpr (mul_nonneg hα.le hs0)
      have hcosh_ge : 1 ≤ Real.cosh (α * s) := Real.one_le_cosh _
      have hnn : 0 ≤ 4 * s * (α ^ 2 * Real.sinh (α * s)) := by positivity
      have hmin : min (2 * (α * Real.cosh (α * s)))
          (2 * (α * Real.cosh (α * s)) + 4 * s * (α ^ 2 * Real.sinh (α * s))) =
          2 * α * Real.cosh (α * s) := by
        rw [min_eq_left (by linarith)]
        ring
      rw [hmin]
      nlinarith
    refine le_antisymm ?_ (le_csInf (Set.Nonempty.image _ (Set.nonempty_Icc.mpr hR)) ?_)
    · have hbdd : BddBelow (Set.image (fun s : ℝ ↦ min (2 * (α * Real.cosh (α * s)))
          (2 * (α * Real.cosh (α * s)) + 4 * s * (α ^ 2 * Real.sinh (α * s)))) (Set.Icc 0 R)) :=
        ⟨2 * α, by rintro _ ⟨s, hs, rfl⟩; exact hlb s hs⟩
      calc sInf (Set.image (fun s : ℝ ↦ min (2 * (α * Real.cosh (α * s)))
            (2 * (α * Real.cosh (α * s)) + 4 * s * (α ^ 2 * Real.sinh (α * s)))) (Set.Icc 0 R))
          ≤ min (2 * (α * Real.cosh (α * 0)))
              (2 * (α * Real.cosh (α * 0)) + 4 * 0 * (α ^ 2 * Real.sinh (α * 0))) :=
            csInf_le hbdd ⟨0, Set.left_mem_Icc.2 hR, rfl⟩
        _ = 2 * α := by simp
    · rintro _ ⟨s, hs, rfl⟩; exact hlb s hs
  have hΛm : radialUpperEigOn (fun s ↦ α * Real.cosh (α * s))
      (fun s ↦ α ^ 2 * Real.sinh (α * s)) (Set.Icc 0 R) =
      2 * α * Real.cosh (α * R) + 4 * α ^ 2 * R * Real.sinh (α * R) := by
    rw [radialUpperEigOn_def]
    have hub : ∀ s ∈ Set.Icc 0 R,
        max (2 * (α * Real.cosh (α * s)))
          (2 * (α * Real.cosh (α * s)) + 4 * s * (α ^ 2 * Real.sinh (α * s))) ≤
        2 * α * Real.cosh (α * R) + 4 * α ^ 2 * R * Real.sinh (α * R) := fun s hs ↦ by
      have hs0 := hs.1
      have hsinh_nn : 0 ≤ Real.sinh (α * s) := Real.sinh_nonneg_iff.mpr (mul_nonneg hα.le hs0)
      have hcosh_pos : 0 ≤ Real.cosh (α * s) := (Real.cosh_pos _).le
      have hnn : 0 ≤ 4 * s * (α ^ 2 * Real.sinh (α * s)) := by positivity
      have hmax : max (2 * (α * Real.cosh (α * s)))
          (2 * (α * Real.cosh (α * s)) + 4 * s * (α ^ 2 * Real.sinh (α * s))) =
          2 * α * Real.cosh (α * s) + 4 * α ^ 2 * s * Real.sinh (α * s) := by
        rw [max_eq_right (by linarith)]
        ring
      rw [hmax]
      have hsinh_le : Real.sinh (α * s) ≤ Real.sinh (α * R) :=
        Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hs.2 hα.le)
      have hcosh_le : Real.cosh (α * s) ≤ Real.cosh (α * R) := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hα.le hs0),
          abs_of_nonneg (mul_nonneg hα.le hR)]
        exact mul_le_mul_of_nonneg_left hs.2 hα.le
      have hss_le : s * Real.sinh (α * s) ≤ R * Real.sinh (α * R) :=
        mul_le_mul hs.2 hsinh_le hsinh_nn hR
      nlinarith [show (0 : ℝ) ≤ 2 * α by positivity, show (0 : ℝ) ≤ 4 * α ^ 2 by positivity]
    refine le_antisymm (csSup_le (Set.Nonempty.image _ (Set.nonempty_Icc.mpr hR)) ?_) ?_
    · rintro _ ⟨s, hs, rfl⟩; exact hub s hs
    · have hbdd : BddAbove (Set.image (fun s : ℝ ↦ max (2 * (α * Real.cosh (α * s)))
          (2 * (α * Real.cosh (α * s)) + 4 * s * (α ^ 2 * Real.sinh (α * s)))) (Set.Icc 0 R)) :=
        ⟨2 * α * Real.cosh (α * R) + 4 * α ^ 2 * R * Real.sinh (α * R),
          by rintro _ ⟨s, hs, rfl⟩; exact hub s hs⟩
      have hsinh_nn : 0 ≤ Real.sinh (α * R) := Real.sinh_nonneg_iff.mpr (mul_nonneg hα.le hR)
      have hnn : 0 ≤ 4 * R * (α ^ 2 * Real.sinh (α * R)) := by positivity
      have hR_val : max (2 * (α * Real.cosh (α * R)))
          (2 * (α * Real.cosh (α * R)) + 4 * R * (α ^ 2 * Real.sinh (α * R))) =
          2 * α * Real.cosh (α * R) + 4 * α ^ 2 * R * Real.sinh (α * R) := by
        rw [max_eq_right (by linarith)]
        ring
      rw [← hR_val]
      exact le_csSup hbdd ⟨R, Set.right_mem_Icc.2 hR, rfl⟩
  exact ⟨hdecomp, hqp, hq'p, hqm, hq'm, hlamp, hΛp, hlamm, hΛm⟩

/-- **Lemma (`\label{lemma:dc_gaussian_jordan}` — Jordan and Algebraic Power-Series DC
Decompositions of Gaussian Profile)**: for $\alpha > 0$ and $t \ge 0$, the radial profile
$q(t) = e^{-\alpha t}$ admits:
1. the 1D Jordan decomposition (`jordanDecomp_exp`, `appendix.tex`, lines 261–263, 984–991)
   $q_+(t) = e^{-\alpha t} + \alpha t$ and $q_-(t) = \alpha t$;
2. the algebraic power-series decomposition (`neurips_2026.tex`, lines 523–525; `appendix.tex`,
   Proof E.4, lines 993–1003) separating the alternating Taylor series
   $e^{-\alpha t} = \sum_{k=0}^\infty \frac{(-1)^k (\alpha t)^k}{k!}$ into even and odd subseries
   $q_+(t) = \cosh(\alpha t) = \sum_{\ell=0}^\infty \frac{(\alpha t)^{2\ell}}{(2\ell)!}$ and
   $q_-(t) = \sinh(\alpha t) = \sum_{\ell=0}^\infty \frac{(\alpha t)^{2\ell+1}}{(2\ell+1)!}$ with
   nonnegative summands for $t \ge 0$ and $e^{-\alpha t} = \cosh(\alpha t) - \sinh(\alpha t)$. -/
theorem lemma_dc_gaussian_jordan {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 ≤ t) :
    let q : ℝ → ℝ := fun s ↦ Real.exp (-α * s)
    let q' : ℝ → ℝ := fun s ↦ -α * Real.exp (-α * s)
    let q'' : ℝ → ℝ := fun s ↦ α ^ 2 * Real.exp (-α * s)
    jordanDecompPos q q' q'' α t = Real.exp (-α * t) + α * t ∧
      jordanDecompNeg q'' α t = α * t ∧
      HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (α * t) ^ k / (k.factorial : ℝ))
        (Real.exp (-α * t)) ∧
      HasSum (fun ℓ : ℕ ↦ (α * t) ^ (2 * ℓ) / ((2 * ℓ).factorial : ℝ))
        (Real.cosh (α * t)) ∧
      HasSum (fun ℓ : ℕ ↦ (α * t) ^ (2 * ℓ + 1) / ((2 * ℓ + 1).factorial : ℝ))
        (Real.sinh (α * t)) ∧
      Real.exp (-α * t) = Real.cosh (α * t) - Real.sinh (α * t) ∧
      (∀ ℓ : ℕ, 0 ≤ (α * t) ^ (2 * ℓ) / ((2 * ℓ).factorial : ℝ) ∧
        0 ≤ (α * t) ^ (2 * ℓ + 1) / ((2 * ℓ + 1).factorial : ℝ)) := by
  dsimp only
  obtain ⟨hjp, hjn⟩ := jordanDecomp_exp hα t
  have hαt : 0 ≤ α * t := mul_nonneg hα.le ht
  have hexp : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (α * t) ^ k / (k.factorial : ℝ))
      (Real.exp (-α * t)) := by
    have hs := NormedSpace.expSeries_div_hasSum_exp (-(α * t))
    rw [← Real.exp_eq_exp_ℝ, ← neg_mul] at hs
    have heq : (fun k : ℕ ↦ (-α * t) ^ k / (k.factorial : ℝ)) =
        fun k : ℕ ↦ (-1 : ℝ) ^ k * (α * t) ^ k / (k.factorial : ℝ) :=
      funext fun k ↦ by rw [show -α * t = (-1 : ℝ) * (α * t) by ring, mul_pow]
    rwa [heq] at hs
  have hcosh : HasSum (fun ℓ : ℕ ↦ (α * t) ^ (2 * ℓ) / ((2 * ℓ).factorial : ℝ))
      (Real.cosh (α * t)) :=
    Real.hasSum_cosh (α * t)
  have hsinh : HasSum (fun ℓ : ℕ ↦ (α * t) ^ (2 * ℓ + 1) / ((2 * ℓ + 1).factorial : ℝ))
      (Real.sinh (α * t)) :=
    Real.hasSum_sinh (α * t)
  have hsub : Real.exp (-α * t) = Real.cosh (α * t) - Real.sinh (α * t) := by
    have hdiv := (Nat.divModEquiv 2).symm.hasSum_iff.mpr hexp
    have hpair_eq : ((fun k : ℕ ↦ (-1 : ℝ) ^ k * (α * t) ^ k / (k.factorial : ℝ)) ∘
          (Nat.divModEquiv 2).symm) =
        fun p : ℕ × Fin 2 ↦
          (-1 : ℝ) ^ (2 * p.1 + (p.2 : ℕ)) * (α * t) ^ (2 * p.1 + (p.2 : ℕ)) /
            ((2 * p.1 + (p.2 : ℕ)).factorial : ℝ) := by
      ext p
      simp [Nat.divModEquiv_symm_apply, mul_comm p.1 2]
    have hpair : HasSum (fun p : ℕ × Fin 2 ↦
        (-1 : ℝ) ^ (2 * p.1 + (p.2 : ℕ)) * (α * t) ^ (2 * p.1 + (p.2 : ℕ)) /
          ((2 * p.1 + (p.2 : ℕ)).factorial : ℝ)) (Real.exp (-α * t)) :=
      hpair_eq ▸ hdiv
    have hfib_eq : (fun ℓ : ℕ ↦ ∑ j : Fin 2,
          (-1 : ℝ) ^ (2 * ℓ + (j : ℕ)) * (α * t) ^ (2 * ℓ + (j : ℕ)) /
            ((2 * ℓ + (j : ℕ)).factorial : ℝ)) =
        fun ℓ : ℕ ↦ (α * t) ^ (2 * ℓ) / ((2 * ℓ).factorial : ℝ) -
          (α * t) ^ (2 * ℓ + 1) / ((2 * ℓ + 1).factorial : ℝ) := by
      ext ℓ
      rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero]
      have h1 : (-1 : ℝ) ^ (2 * ℓ) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
      have h2 : (-1 : ℝ) ^ (2 * ℓ + 1) = -1 := by rw [pow_succ, h1, one_mul]
      rw [h1, h2]
      ring
    have hfib : HasSum (fun ℓ : ℕ ↦
        (α * t) ^ (2 * ℓ) / ((2 * ℓ).factorial : ℝ) -
          (α * t) ^ (2 * ℓ + 1) / ((2 * ℓ + 1).factorial : ℝ))
        (Real.exp (-α * t)) :=
      hfib_eq ▸ hpair.prod_fiberwise fun ℓ ↦ hasSum_fintype _
    exact hfib.unique (hcosh.sub hsinh)
  have hnonneg : ∀ ℓ : ℕ, 0 ≤ (α * t) ^ (2 * ℓ) / ((2 * ℓ).factorial : ℝ) ∧
      0 ≤ (α * t) ^ (2 * ℓ + 1) / ((2 * ℓ + 1).factorial : ℝ) := fun ℓ ↦
    ⟨div_nonneg (pow_nonneg hαt _) (Nat.cast_nonneg _),
      div_nonneg (pow_nonneg hαt _) (Nat.cast_nonneg _)⟩
  exact ⟨hjp, hjn, hexp, hcosh, hsinh, hsub, hnonneg⟩

/-- **Proposition 8 (`\label{prop:DCGaussian_Jordan}` — Jordan DC Decomposition of Gaussian
Kernel)**: for $\alpha > 0$, $e^{-\alpha s} = (e^{-\alpha s} + \alpha s) - \alpha s$ on
$[0, \infty)$ satisfies $\lambda_+ = 0$, $\Lambda_+ = 2\alpha(1 + 2e^{-3/2})$,
$\lambda_- = 2\alpha$, and $\Lambda_- = 2\alpha$ (`appendix.tex`, lines 270–282). -/
theorem prop_DCGaussian_Jordan {α : ℝ} (hα : 0 < α) :
    let qp : ℝ → ℝ := fun s ↦ Real.exp (-α * s) + α * s
    let q'p : ℝ → ℝ := fun s ↦ α * (1 - Real.exp (-α * s))
    let q''p : ℝ → ℝ := fun s ↦ α ^ 2 * Real.exp (-α * s)
    let qm : ℝ → ℝ := fun s ↦ α * s
    let q'm : ℝ → ℝ := fun _ ↦ α
    let q''m : ℝ → ℝ := fun _ ↦ 0
    (∀ s : ℝ, Real.exp (-α * s) = qp s - qm s) ∧
      (∀ s : ℝ, HasDerivAt qp (q'p s) s) ∧ (∀ s : ℝ, HasDerivAt q'p (q''p s) s) ∧
      (∀ s : ℝ, HasDerivAt qm (q'm s) s) ∧ (∀ s : ℝ, HasDerivAt q'm (q''m s) s) ∧
      radialLowerEigOn q'p q''p (Set.Ici 0) = 0 ∧
      radialUpperEigOn q'p q''p (Set.Ici 0) = 2 * α * (1 + 2 * Real.exp (-(3 / 2 : ℝ))) ∧
      radialLowerEigOn q'm q''m (Set.Ici 0) = 2 * α ∧
      radialUpperEigOn q'm q''m (Set.Ici 0) = 2 * α := by
  dsimp only
  have hqp : ∀ s : ℝ, HasDerivAt (fun u ↦ Real.exp (-α * u) + α * u)
      (α * (1 - Real.exp (-α * s))) s := fun s ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ -α * u) (-α) s := by
      simpa using (hasDerivAt_id s).const_mul (-α)
    have hd2 : HasDerivAt (fun u : ℝ ↦ α * u) α s := by
      simpa using (hasDerivAt_id s).const_mul α
    convert hd1.exp.add hd2 using 1
    ring
  have hq'p : ∀ s : ℝ, HasDerivAt (fun u ↦ α * (1 - Real.exp (-α * u)))
      (α ^ 2 * Real.exp (-α * s)) s := fun s ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ -α * u) (-α) s := by
      simpa using (hasDerivAt_id s).const_mul (-α)
    convert ((hasDerivAt_const s (1 : ℝ)).sub hd1.exp).const_mul α using 1
    ring
  have hqm : ∀ s : ℝ, HasDerivAt (fun u ↦ α * u) α s := fun s ↦ by
    simpa using (hasDerivAt_id s).const_mul α
  have hq'm : ∀ s : ℝ, HasDerivAt (fun _ : ℝ ↦ α) 0 s := fun s ↦ hasDerivAt_const s α
  have hlamp : radialLowerEigOn (fun s ↦ α * (1 - Real.exp (-α * s)))
      (fun s ↦ α ^ 2 * Real.exp (-α * s)) (Set.Ici 0) = 0 := by
    rw [radialLowerEigOn_def]
    have hpt_nn : ∀ s ∈ Set.Ici (0 : ℝ),
        0 ≤ min (2 * (α * (1 - Real.exp (-α * s))))
          (2 * (α * (1 - Real.exp (-α * s))) + 4 * s * (α ^ 2 * Real.exp (-α * s))) := fun s hs ↦ by
      have hs0 : 0 ≤ s := hs
      have hexp_le : Real.exp (-α * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hexp_nn : 0 ≤ Real.exp (-α * s) := Real.exp_nonneg _
      have hnn : 0 ≤ 4 * s * (α ^ 2 * Real.exp (-α * s)) := by positivity
      exact le_min (by nlinarith) (by nlinarith)
    refine le_antisymm ?_ (Real.sInf_nonneg fun _ ⟨s, hs, h⟩ ↦ h ▸ hpt_nn s hs)
    have hbdd : BddBelow (Set.image (fun s : ℝ ↦ min (2 * (α * (1 - Real.exp (-α * s))))
        (2 * (α * (1 - Real.exp (-α * s))) + 4 * s * (α ^ 2 * Real.exp (-α * s)))) (Set.Ici 0)) :=
      ⟨0, fun _ ⟨s, hs, h⟩ ↦ h ▸ hpt_nn s hs⟩
    calc sInf (Set.image (fun s : ℝ ↦ min (2 * (α * (1 - Real.exp (-α * s))))
          (2 * (α * (1 - Real.exp (-α * s))) + 4 * s * (α ^ 2 * Real.exp (-α * s)))) (Set.Ici 0))
        ≤ min (2 * (α * (1 - Real.exp (-α * 0))))
            (2 * (α * (1 - Real.exp (-α * 0))) + 4 * 0 * (α ^ 2 * Real.exp (-α * 0))) :=
          csInf_le hbdd ⟨0, Set.self_mem_Ici, rfl⟩
      _ = 0 := by simp
  have hΛp : radialUpperEigOn (fun s ↦ α * (1 - Real.exp (-α * s)))
      (fun s ↦ α ^ 2 * Real.exp (-α * s)) (Set.Ici 0) =
      2 * α * (1 + 2 * Real.exp (-(3 / 2 : ℝ))) := by
    rw [radialUpperEigOn_def]
    have hub : ∀ s ∈ Set.Ici (0 : ℝ),
        max (2 * (α * (1 - Real.exp (-α * s))))
          (2 * (α * (1 - Real.exp (-α * s))) + 4 * s * (α ^ 2 * Real.exp (-α * s))) ≤
        2 * α * (1 + 2 * Real.exp (-(3 / 2 : ℝ))) := fun s hs ↦ by
      have hs0 : 0 ≤ s := hs
      have hexp_nn : 0 ≤ Real.exp (-α * s) := Real.exp_nonneg _
      have hnn : 0 ≤ 4 * s * (α ^ 2 * Real.exp (-α * s)) := by positivity
      have hmax : max (2 * (α * (1 - Real.exp (-α * s))))
          (2 * (α * (1 - Real.exp (-α * s))) + 4 * s * (α ^ 2 * Real.exp (-α * s))) =
          2 * α * (1 + (2 * (α * s) - 1) * Real.exp (-α * s)) := by
        rw [max_eq_right (by linarith)]
        ring
      rw [hmax]
      have hlin := Real.add_one_le_exp (α * s - 3 / 2)
      have hexp_split : Real.exp (α * s - 3 / 2) =
          Real.exp (α * s) * Real.exp (-(3 / 2 : ℝ)) := by
        rw [← Real.exp_add]; ring_nf
      have hprod : Real.exp (α * s) * Real.exp (-α * s) = 1 := by
        rw [← Real.exp_add]; simp
      have hbound1 : (2 * (α * s) - 1) * Real.exp (-α * s) ≤
          (2 * Real.exp (α * s - 3 / 2)) * Real.exp (-α * s) :=
        mul_le_mul_of_nonneg_right (by linarith) hexp_nn
      rw [hexp_split] at hbound1
      have hbound2 : (2 * (α * s) - 1) * Real.exp (-α * s) ≤ 2 * Real.exp (-(3 / 2 : ℝ)) := by
        calc (2 * (α * s) - 1) * Real.exp (-α * s)
            ≤ 2 * (Real.exp (α * s) * Real.exp (-(3 / 2 : ℝ))) * Real.exp (-α * s) := hbound1
          _ = 2 * Real.exp (-(3 / 2 : ℝ)) * (Real.exp (α * s) * Real.exp (-α * s)) := by ring
          _ = 2 * Real.exp (-(3 / 2 : ℝ)) := by rw [hprod, mul_one]
      nlinarith
    refine le_antisymm (csSup_le (Set.Nonempty.image _ Set.nonempty_Ici)
      (fun _ ⟨s, hs, h⟩ ↦ h ▸ hub s hs)) ?_
    have hbdd : BddAbove (Set.image (fun s : ℝ ↦ max (2 * (α * (1 - Real.exp (-α * s))))
        (2 * (α * (1 - Real.exp (-α * s))) + 4 * s * (α ^ 2 * Real.exp (-α * s)))) (Set.Ici 0)) :=
      ⟨2 * α * (1 + 2 * Real.exp (-(3 / 2 : ℝ))), fun _ ⟨s, hs, h⟩ ↦ h ▸ hub s hs⟩
    let s₀ : ℝ := 3 / (2 * α)
    have hs₀ : s₀ ∈ Set.Ici (0 : ℝ) := by change 0 ≤ 3 / (2 * α); positivity
    have hexp_nn : 0 ≤ Real.exp (-α * s₀) := Real.exp_nonneg _
    have hs₀_nn : 0 ≤ s₀ := hs₀
    have hnn0 : 0 ≤ 4 * s₀ * (α ^ 2 * Real.exp (-α * s₀)) := by positivity
    have hval : max (2 * (α * (1 - Real.exp (-α * s₀))))
        (2 * (α * (1 - Real.exp (-α * s₀))) + 4 * s₀ * (α ^ 2 * Real.exp (-α * s₀))) =
        2 * α * (1 + 2 * Real.exp (-(3 / 2 : ℝ))) := by
      rw [max_eq_right (by linarith)]
      have harg : -α * s₀ = -(3 / 2 : ℝ) := by dsimp only [s₀]; field_simp
      rw [harg]
      dsimp only [s₀]
      field_simp
      ring
    rw [← hval]
    exact le_csSup hbdd ⟨s₀, hs₀, rfl⟩
  have hlamm : radialLowerEigOn (fun _ : ℝ ↦ α) (fun _ : ℝ ↦ 0) (Set.Ici 0) = 2 * α := by
    have hset : Set.image (fun s : ℝ ↦ min (2 * α) (2 * α + 4 * s * 0)) (Set.Ici 0) = {2 * α} := by
      ext y; simp
    rw [radialLowerEigOn_def, hset, csInf_singleton]
  have hΛm : radialUpperEigOn (fun _ : ℝ ↦ α) (fun _ : ℝ ↦ 0) (Set.Ici 0) = 2 * α := by
    have hset : Set.image (fun s : ℝ ↦ max (2 * α) (2 * α + 4 * s * 0)) (Set.Ici 0) = {2 * α} := by
      ext y; simp
    rw [radialUpperEigOn_def, hset, csSup_singleton]
  exact ⟨fun s ↦ by ring, hqp, hq'p, hqm, hq'm, hlamp, hΛp, hlamm, hΛm⟩

end GaussianDC

/-! ### 3. Smoothed Riesz and Rational Quadratic Kernels (Lemmas 6 and 7) -/

section RieszAndRational

/-- **Lemma 6 (`\label{lem:DCRiesz}` — DC Decomposition of Smoothed Riesz Kernel)**:
for $\varepsilon > 0$ and $R \ge 0$, $-\sqrt{\varepsilon + s} = 0 - \sqrt{\varepsilon + s}$ on
$[0, R]$ satisfies $\lambda_+ = \Lambda_+ = 0$, $\lambda_- = \frac{\varepsilon}{(\varepsilon +
R)^{3/2}}$, and $\Lambda_- = \frac{1}{\sqrt{\varepsilon}}$ (`appendix.tex`, lines 301–309). -/
theorem lem_DCRiesz {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) :
    let qm : ℝ → ℝ := fun s ↦ Real.sqrt (ε + s)
    let q'm : ℝ → ℝ := fun s ↦ 1 / (2 * Real.sqrt (ε + s))
    let q''m : ℝ → ℝ := fun s ↦ -(1 / (4 * ((ε + s) * Real.sqrt (ε + s))))
    (∀ s ≥ 0, HasDerivAt qm (q'm s) s) ∧
      (∀ s ≥ 0, HasDerivAt q'm (q''m s) s) ∧
      radialLowerEigOn (fun _ ↦ 0) (fun _ ↦ 0) (Set.Icc 0 R) = 0 ∧
      radialUpperEigOn (fun _ ↦ 0) (fun _ ↦ 0) (Set.Icc 0 R) = 0 ∧
      radialLowerEigOn q'm q''m (Set.Icc 0 R) = ε / ((ε + R) * Real.sqrt (ε + R)) ∧
      radialUpperEigOn q'm q''m (Set.Icc 0 R) = 1 / Real.sqrt ε := by
  dsimp only
  have hqm : ∀ s ≥ 0, HasDerivAt (fun u ↦ Real.sqrt (ε + u))
      (1 / (2 * Real.sqrt (ε + s))) s := fun s hs ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ ε + u) 1 s := (hasDerivAt_id s).const_add ε
    simpa [one_div] using hd.sqrt (by linarith : ε + s ≠ 0)
  have hq'm : ∀ s ≥ 0, HasDerivAt (fun u ↦ 1 / (2 * Real.sqrt (ε + u)))
      (-(1 / (4 * ((ε + s) * Real.sqrt (ε + s))))) s := fun s hs ↦ by
    have hpos : 0 < ε + s := by linarith
    have hsq_pos : 0 < Real.sqrt (ε + s) := Real.sqrt_pos.mpr hpos
    have hden : HasDerivAt (fun u : ℝ ↦ 2 * Real.sqrt (ε + u))
        (2 * (1 / (2 * Real.sqrt (ε + s)))) s := (hqm s hs).const_mul 2
    have hinv := hden.inv (by positivity : 2 * Real.sqrt (ε + s) ≠ 0)
    convert hinv using 1
    · ext u; simp [one_div]
    · have hsq_id : Real.sqrt (ε + s) ^ 2 = ε + s := Real.sq_sqrt hpos.le
      field_simp
      nlinarith
  have hlamp : radialLowerEigOn (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ 0) (Set.Icc 0 R) = 0 := by
    have hset : Set.image (fun s : ℝ ↦ min (2 * (0 : ℝ)) (2 * 0 + 4 * s * 0)) (Set.Icc 0 R) =
        {0} := by
      ext y; simp [Set.nonempty_Icc.mpr hR]
    rw [radialLowerEigOn_def, hset, csInf_singleton]
  have hΛp : radialUpperEigOn (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ 0) (Set.Icc 0 R) = 0 := by
    have hset : Set.image (fun s : ℝ ↦ max (2 * (0 : ℝ)) (2 * 0 + 4 * s * 0)) (Set.Icc 0 R) =
        {0} := by
      ext y; simp [Set.nonempty_Icc.mpr hR]
    rw [radialUpperEigOn_def, hset, csSup_singleton]
  have hformula : ∀ s : ℝ, 0 ≤ s →
      2 * (1 / (2 * Real.sqrt (ε + s))) +
        4 * s * (-(1 / (4 * ((ε + s) * Real.sqrt (ε + s))))) =
      ε / ((ε + s) * Real.sqrt (ε + s)) := fun s hs ↦ by
    have hpos : 0 < ε + s := by linarith
    have hsq_pos : 0 < Real.sqrt (ε + s) := Real.sqrt_pos.mpr hpos
    field_simp
    ring
  have hlamm : radialLowerEigOn (fun s ↦ 1 / (2 * Real.sqrt (ε + s)))
      (fun s ↦ -(1 / (4 * ((ε + s) * Real.sqrt (ε + s))))) (Set.Icc 0 R) =
      ε / ((ε + R) * Real.sqrt (ε + R)) := by
    rw [radialLowerEigOn_def]
    have hlb : ∀ s ∈ Set.Icc 0 R,
        ε / ((ε + R) * Real.sqrt (ε + R)) ≤
          min (2 * (1 / (2 * Real.sqrt (ε + s))))
            (2 * (1 / (2 * Real.sqrt (ε + s))) +
              4 * s * (-(1 / (4 * ((ε + s) * Real.sqrt (ε + s)))))) := fun s hs ↦ by
      have hs0 := hs.1
      have hpos : 0 < ε + s := by linarith
      have hsq_pos : 0 < Real.sqrt (ε + s) := Real.sqrt_pos.mpr hpos
      have hmin : min (2 * (1 / (2 * Real.sqrt (ε + s))))
          (2 * (1 / (2 * Real.sqrt (ε + s))) +
            4 * s * (-(1 / (4 * ((ε + s) * Real.sqrt (ε + s)))))) =
          ε / ((ε + s) * Real.sqrt (ε + s)) := by
        rw [min_eq_right, hformula s hs0]
        rw [hformula s hs0]
        have hle : ε / ((ε + s) * Real.sqrt (ε + s)) ≤ 1 / Real.sqrt (ε + s) := by
          rw [div_le_div_iff₀ (by positivity) hsq_pos]
          nlinarith
        exact hle.trans_eq (by field_simp)
      rw [hmin]
      refine div_le_div_of_nonneg_left hε.le (by positivity) ?_
      exact mul_le_mul (by linarith [hs.2]) (Real.sqrt_le_sqrt (by linarith [hs.2]))
        hsq_pos.le (by linarith [hs.2])
    refine le_antisymm ?_ (le_csInf (Set.Nonempty.image _ (Set.nonempty_Icc.mpr hR))
      (fun _ ⟨s, hs, h⟩ ↦ h ▸ hlb s hs))
    have hbdd : BddBelow (Set.image (fun s : ℝ ↦ min (2 * (1 / (2 * Real.sqrt (ε + s))))
        (2 * (1 / (2 * Real.sqrt (ε + s))) +
          4 * s * (-(1 / (4 * ((ε + s) * Real.sqrt (ε + s))))))) (Set.Icc 0 R)) :=
      ⟨ε / ((ε + R) * Real.sqrt (ε + R)), fun _ ⟨s, hs, h⟩ ↦ h ▸ hlb s hs⟩
    have hR_val : min (2 * (1 / (2 * Real.sqrt (ε + R))))
        (2 * (1 / (2 * Real.sqrt (ε + R))) +
          4 * R * (-(1 / (4 * ((ε + R) * Real.sqrt (ε + R)))))) =
        ε / ((ε + R) * Real.sqrt (ε + R)) := by
      have hpos : 0 < ε + R := by linarith
      have hsq_pos : 0 < Real.sqrt (ε + R) := Real.sqrt_pos.mpr hpos
      rw [min_eq_right, hformula R hR]
      rw [hformula R hR]
      have hle : ε / ((ε + R) * Real.sqrt (ε + R)) ≤ 1 / Real.sqrt (ε + R) := by
        rw [div_le_div_iff₀ (by positivity) hsq_pos]
        nlinarith
      exact hle.trans_eq (by field_simp)
    rw [← hR_val]
    exact csInf_le hbdd ⟨R, Set.right_mem_Icc.2 hR, rfl⟩
  have hΛm : radialUpperEigOn (fun s ↦ 1 / (2 * Real.sqrt (ε + s)))
      (fun s ↦ -(1 / (4 * ((ε + s) * Real.sqrt (ε + s))))) (Set.Icc 0 R) =
      1 / Real.sqrt ε := by
    rw [radialUpperEigOn_def]
    have hub : ∀ s ∈ Set.Icc 0 R,
        max (2 * (1 / (2 * Real.sqrt (ε + s))))
          (2 * (1 / (2 * Real.sqrt (ε + s))) +
            4 * s * (-(1 / (4 * ((ε + s) * Real.sqrt (ε + s)))))) ≤
        1 / Real.sqrt ε := fun s hs ↦ by
      have hs0 := hs.1
      have hpos : 0 < ε + s := by linarith
      have hsq_pos : 0 < Real.sqrt (ε + s) := Real.sqrt_pos.mpr hpos
      have hmax : max (2 * (1 / (2 * Real.sqrt (ε + s))))
          (2 * (1 / (2 * Real.sqrt (ε + s))) +
            4 * s * (-(1 / (4 * ((ε + s) * Real.sqrt (ε + s)))))) =
          1 / Real.sqrt (ε + s) := by
        rw [max_eq_left]
        · field_simp
        · rw [hformula s hs0]
          have hle : ε / ((ε + s) * Real.sqrt (ε + s)) ≤ 1 / Real.sqrt (ε + s) := by
            rw [div_le_div_iff₀ (by positivity) hsq_pos]
            nlinarith
          exact hle.trans_eq (by field_simp)
      rw [hmax]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hε) (Real.sqrt_le_sqrt (by linarith))
    refine le_antisymm (csSup_le (Set.Nonempty.image _ (Set.nonempty_Icc.mpr hR))
      (fun _ ⟨s, hs, h⟩ ↦ h ▸ hub s hs)) ?_
    have hbdd : BddAbove (Set.image (fun s : ℝ ↦ max (2 * (1 / (2 * Real.sqrt (ε + s))))
        (2 * (1 / (2 * Real.sqrt (ε + s))) +
          4 * s * (-(1 / (4 * ((ε + s) * Real.sqrt (ε + s))))))) (Set.Icc 0 R)) :=
      ⟨1 / Real.sqrt ε, fun _ ⟨s, hs, h⟩ ↦ h ▸ hub s hs⟩
    have h0_val : max (2 * (1 / (2 * Real.sqrt (ε + 0))))
        (2 * (1 / (2 * Real.sqrt (ε + 0))) +
          4 * 0 * (-(1 / (4 * ((ε + 0) * Real.sqrt (ε + 0)))))) =
        1 / Real.sqrt ε := by
      have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
      simp only [add_zero, mul_zero, zero_mul]
      rw [max_self]
      field_simp
    rw [← h0_val]
    exact le_csSup hbdd ⟨0, Set.left_mem_Icc.2 hR, rfl⟩
  exact ⟨hqm, hq'm, hlamp, hΛp, hlamm, hΛm⟩

/-- **Lemma 7 (`\label{lemma:DC_rational}` — Rational Quadratic Kernel Jordan DC
Decomposition)**: for $\alpha \ge 1$ and $c > 0$, $(c^2 + s)^{-\alpha} = q_+(s) - q_-(s)$ on
$[0, \infty)$ with $q_+(s) = (c^2 + s)^{-\alpha} + \alpha c^{-2(\alpha + 1)} s$ and
$q_-(s) = \alpha c^{-2(\alpha + 1)} s$ satisfies $\lambda_+ = 0$, $\Lambda_+ = f(s^*)$ where
$f(s) = 2q'_+(s) + 4s q''_+(s)$ and $s^* = \frac{6c^2}{4(\alpha + 2) - 6}$, and
$\lambda_- = \Lambda_- = 2\alpha c^{-2(\alpha + 1)}$ (`appendix.tex`, lines 317–326). -/
theorem lemma_DC_rational {α c : ℝ} (hα : 1 ≤ α) (hc : 0 < c) :
    let A : ℝ := α * (c ^ 2) ^ (-α - 1)
    let qp : ℝ → ℝ := fun s ↦ (c ^ 2 + s) ^ (-α) + A * s
    let q'p : ℝ → ℝ := fun s ↦ -α * (c ^ 2 + s) ^ (-α - 1) + A
    let q''p : ℝ → ℝ := fun s ↦ α * (α + 1) * (c ^ 2 + s) ^ (-α - 2)
    let qm : ℝ → ℝ := fun s ↦ A * s
    let q'm : ℝ → ℝ := fun _ ↦ A
    let q''m : ℝ → ℝ := fun _ ↦ 0
    let sStar : ℝ := 6 * c ^ 2 / (4 * (α + 2) - 6)
    (∀ s : ℝ, (c ^ 2 + s) ^ (-α) = qp s - qm s) ∧
      (∀ s ≥ 0, HasDerivAt qp (q'p s) s) ∧
      (∀ s ≥ 0, HasDerivAt q'p (q''p s) s) ∧
      radialLowerEigOn q'p q''p (Set.Ici 0) = 0 ∧
      radialUpperEigOn q'p q''p (Set.Ici 0) = 2 * q'p sStar + 4 * sStar * q''p sStar ∧
      radialLowerEigOn q'm q''m (Set.Ici 0) = 2 * A ∧
      radialUpperEigOn q'm q''m (Set.Ici 0) = 2 * A := by
  dsimp only
  let A : ℝ := α * (c ^ 2) ^ (-α - 1)
  let qp : ℝ → ℝ := fun s ↦ (c ^ 2 + s) ^ (-α) + A * s
  let q'p : ℝ → ℝ := fun s ↦ -α * (c ^ 2 + s) ^ (-α - 1) + A
  let q''p : ℝ → ℝ := fun s ↦ α * (α + 1) * (c ^ 2 + s) ^ (-α - 2)
  let sStar : ℝ := 6 * c ^ 2 / (4 * (α + 2) - 6)
  have hqp : ∀ s ≥ 0, HasDerivAt qp (q'p s) s := fun s hs ↦ by
    have hpos : 0 < c ^ 2 + s := by positivity
    have hd1 : HasDerivAt (fun u : ℝ ↦ (c ^ 2 + u) ^ (-α)) (-α * (c ^ 2 + s) ^ (-α - 1)) s := by
      have hbase : HasDerivAt (fun u : ℝ ↦ c ^ 2 + u) 1 s := (hasDerivAt_id s).const_add (c ^ 2)
      convert hbase.rpow_const (p := -α) (Or.inl hpos.ne') using 1
      ring
    have hd2 : HasDerivAt (fun u : ℝ ↦ A * u) A s := by
      simpa using (hasDerivAt_id s).const_mul A
    exact hd1.add hd2
  have hq'p : ∀ s ≥ 0, HasDerivAt q'p (q''p s) s := fun s hs ↦ by
    have hpos : 0 < c ^ 2 + s := by positivity
    have hd1 : HasDerivAt (fun u : ℝ ↦ (c ^ 2 + u) ^ (-α - 1))
        ((-α - 1) * (c ^ 2 + s) ^ ((-α - 1) - 1)) s := by
      have hbase : HasDerivAt (fun u : ℝ ↦ c ^ 2 + u) 1 s := (hasDerivAt_id s).const_add (c ^ 2)
      convert hbase.rpow_const (p := -α - 1) (Or.inl hpos.ne') using 1
      ring
    convert (hd1.const_mul (-α)).add (hasDerivAt_const s A) using 1
    dsimp only [q''p]
    have hexp : (-α - 1) - 1 = -α - 2 := by ring
    rw [hexp]
    ring
  have hq'p_nn : ∀ s ≥ 0, 0 ≤ q'p s := fun s hs ↦ by
    have hbase : c ^ 2 ≤ c ^ 2 + s := by linarith
    have hexp_nonpos : -α - 1 ≤ 0 := by linarith
    have hrpow : (c ^ 2 + s) ^ (-α - 1) ≤ (c ^ 2) ^ (-α - 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hbase hexp_nonpos
    dsimp only [q'p, A]
    nlinarith [show (0 : ℝ) ≤ α by linarith]
  have hq''p_nn : ∀ s ≥ 0, 0 ≤ q''p s := fun s hs ↦ by
    dsimp only [q''p]
    have hpos : 0 ≤ (c ^ 2 + s) ^ (-α - 2) := Real.rpow_nonneg (by positivity) _
    positivity
  have hlamp : radialLowerEigOn q'p q''p (Set.Ici 0) = 0 := by
    rw [radialLowerEigOn_def]
    have hpt_nn : ∀ s ∈ Set.Ici (0 : ℝ),
        0 ≤ min (2 * q'p s) (2 * q'p s + 4 * s * q''p s) := fun s hs ↦ by
      have hs0 : 0 ≤ s := hs
      have h1 := hq'p_nn s hs0
      have h2 := hq''p_nn s hs0
      have hnn : 0 ≤ 4 * s * q''p s := by positivity
      exact le_min (by linarith) (by linarith)
    refine le_antisymm ?_ (Real.sInf_nonneg fun _ ⟨s, hs, h⟩ ↦ h ▸ hpt_nn s hs)
    have hbdd : BddBelow (Set.image (fun s : ℝ ↦ min (2 * q'p s) (2 * q'p s + 4 * s * q''p s))
        (Set.Ici 0)) :=
      ⟨0, fun _ ⟨s, hs, h⟩ ↦ h ▸ hpt_nn s hs⟩
    calc sInf (Set.image (fun s : ℝ ↦ min (2 * q'p s) (2 * q'p s + 4 * s * q''p s)) (Set.Ici 0))
        ≤ min (2 * q'p 0) (2 * q'p 0 + 4 * 0 * q''p 0) :=
          csInf_le hbdd ⟨0, Set.self_mem_Ici, rfl⟩
      _ = 0 := by simp [q'p, A]
  let f : ℝ → ℝ := fun s ↦ 2 * q'p s + 4 * s * q''p s
  let f' : ℝ → ℝ := fun s ↦
    α * (α + 1) * (c ^ 2 + s) ^ (-α - 3) * (6 * (c ^ 2 + s) - 4 * (α + 2) * s)
  have hf_deriv : ∀ s ≥ 0, HasDerivAt f (f' s) s := fun s hs ↦ by
    have hpos : 0 < c ^ 2 + s := by positivity
    have hq'''p : HasDerivAt q''p (-α * (α + 1) * (α + 2) * (c ^ 2 + s) ^ (-α - 3)) s := by
      have hbase : HasDerivAt (fun u : ℝ ↦ c ^ 2 + u) 1 s := (hasDerivAt_id s).const_add (c ^ 2)
      have hrp : HasDerivAt (fun u : ℝ ↦ (c ^ 2 + u) ^ (-α - 2))
          ((-α - 2) * (c ^ 2 + s) ^ ((-α - 2) - 1)) s := by
        convert hbase.rpow_const (p := -α - 2) (Or.inl hpos.ne') using 1
        ring
      convert hrp.const_mul (α * (α + 1)) using 1
      have hexp : (-α - 2) - 1 = -α - 3 := by ring
      rw [hexp]; ring
    have h4s : HasDerivAt (fun u : ℝ ↦ 4 * u) 4 s := by
      simpa using (hasDerivAt_id s).const_mul (4 : ℝ)
    convert ((hq'p s hs).const_mul 2).add (h4s.mul hq'''p) using 1
    dsimp only [q''p, f']
    have hrpow_id : (c ^ 2 + s) ^ (-α - 2) = (c ^ 2 + s) ^ (-α - 3) * (c ^ 2 + s) := by
      have h1 := Real.rpow_add hpos (-α - 3) 1
      have hexp : -α - 3 + 1 = -α - 2 := by ring
      rw [hexp, Real.rpow_one] at h1
      exact h1
    rw [hrpow_id]
    ring
  have hsStar_nn : 0 ≤ sStar := by
    dsimp only [sStar]
    have hden : 0 < 4 * (α + 2) - 6 := by linarith
    positivity
  have hf_le_sStar : ∀ s ≥ 0, f s ≤ f sStar := fun s hs ↦ by
    rcases le_total s sStar with hle | hge
    · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 sStar)
        (fun u hu ↦ (hf_deriv u hu.1).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hf_deriv u (interior_subset hu).1).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ ?_) (Set.mem_Icc.2 ⟨hs, hle⟩) (Set.right_mem_Icc.2 hsStar_nn) hle
      rw [interior_Icc] at hu
      have hu0 : 0 ≤ u := hu.1.le
      rw [(hf_deriv u hu0).deriv]
      dsimp only [f', sStar] at hu ⊢
      have hpos : 0 < (c ^ 2 + u) ^ (-α - 3) := Real.rpow_pos_of_pos (by positivity) _
      have hu_lt := hu.2
      rw [lt_div_iff₀ (by linarith)] at hu_lt
      have hlin : 0 ≤ 6 * (c ^ 2 + u) - 4 * (α + 2) * u := by linarith
      positivity
    · refine antitoneOn_of_deriv_nonpos (convex_Ici sStar)
        (fun u hu ↦ (hf_deriv u (hsStar_nn.trans hu)).continuousAt.continuousWithinAt)
        (fun u hu ↦
          (hf_deriv u
            (hsStar_nn.trans (interior_subset hu))).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ ?_) Set.self_mem_Ici (Set.mem_Ici.2 hge) hge
      rw [interior_Ici] at hu
      have hu0 : 0 ≤ u := hsStar_nn.trans hu.le
      rw [(hf_deriv u hu0).deriv]
      dsimp only [f', sStar] at hu ⊢
      have hpos : 0 < (c ^ 2 + u) ^ (-α - 3) := Real.rpow_pos_of_pos (by positivity) _
      have hu_gt : 6 * c ^ 2 / (4 * (α + 2) - 6) < u := hu
      rw [div_lt_iff₀ (by linarith)] at hu_gt
      have hlin : 6 * (c ^ 2 + u) - 4 * (α + 2) * u ≤ 0 := by linarith
      nlinarith [show 0 ≤ α * (α + 1) * (c ^ 2 + u) ^ (-α - 3) by positivity]
  have hΛp : radialUpperEigOn q'p q''p (Set.Ici 0) = f sStar := by
    rw [radialUpperEigOn_def]
    have hub : ∀ s ∈ Set.Ici (0 : ℝ),
        max (2 * q'p s) (2 * q'p s + 4 * s * q''p s) ≤ f sStar := fun s hs ↦ by
      have hs0 : 0 ≤ s := hs
      have h2 := hq''p_nn s hs0
      have hnn : 0 ≤ 4 * s * q''p s := by positivity
      have hmax : max (2 * q'p s) (2 * q'p s + 4 * s * q''p s) = f s :=
        max_eq_right (by linarith)
      rw [hmax]
      exact hf_le_sStar s hs0
    refine le_antisymm (csSup_le (Set.Nonempty.image _ Set.nonempty_Ici)
      (fun _ ⟨s, hs, h⟩ ↦ h ▸ hub s hs)) ?_
    have hbdd : BddAbove (Set.image (fun s : ℝ ↦ max (2 * q'p s) (2 * q'p s + 4 * s * q''p s))
        (Set.Ici 0)) :=
      ⟨f sStar, fun _ ⟨s, hs, h⟩ ↦ h ▸ hub s hs⟩
    have h2 := hq''p_nn sStar hsStar_nn
    have hnn : 0 ≤ 4 * sStar * q''p sStar := by positivity
    have hstar_val : max (2 * q'p sStar) (2 * q'p sStar + 4 * sStar * q''p sStar) = f sStar :=
      max_eq_right (by linarith)
    rw [← hstar_val]
    exact le_csSup hbdd ⟨sStar, Set.mem_Ici.2 hsStar_nn, rfl⟩
  have hlamm : radialLowerEigOn (fun _ : ℝ ↦ A) (fun _ : ℝ ↦ 0) (Set.Ici 0) = 2 * A := by
    have hset : Set.image (fun s : ℝ ↦ min (2 * A) (2 * A + 4 * s * 0)) (Set.Ici 0) = {2 * A} := by
      ext y; simp
    rw [radialLowerEigOn_def, hset, csInf_singleton]
  have hΛm : radialUpperEigOn (fun _ : ℝ ↦ A) (fun _ : ℝ ↦ 0) (Set.Ici 0) = 2 * A := by
    have hset : Set.image (fun s : ℝ ↦ max (2 * A) (2 * A + 4 * s * 0)) (Set.Ici 0) = {2 * A} := by
      ext y; simp
    rw [radialUpperEigOn_def, hset, csSup_singleton]
  exact ⟨fun s ↦ by ring, hqp, hq'p, hlamp, hΛp, hlamm, hΛm⟩

end RieszAndRational

end Papers.arxiv_2606_27767
