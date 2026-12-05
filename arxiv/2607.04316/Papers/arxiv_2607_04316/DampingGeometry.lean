module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "A Gaussian-Perron
   Prime-Side Defect and Local Profiles Near Critical-Line Zeros of the Riemann Zeta Function",
   arXiv:2607.04316, https://arxiv.org/abs/2607.04316. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2607_04316.PrimeSmoothing

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Gaussian Damping Geometry, Finite-Window Certificate, Tail Bound, and Pole Damping

This module formalizes the Gaussian damping functional, damping geometry, finite-window damping
certificate, pole-damping asymptotics and explicit smoothing-width criterion, and the large-height
Gaussian tail bound from Section 7 and Appendix A1 of Netzer Moriya, *"A Gaussian–Perron Prime-Side
Defect and Local Profiles Near Critical-Line Zeros of the Riemann Zeta Function"*
(`arXiv:2607.04316`), proved entirely under standard Lean axioms.

## Main declarations

- `gaussianDamping`, `gaussianDamping_def`, `gaussianDamping_self`,
  `norm_gaussianPerronKernel_eq_exp_gaussianDamping`, and
  `log_norm_gaussianPerronKernel_sub_scaled`: the Gaussian damping functional
  $Q_\alpha(\rho'; \rho_0) = \mathrm{Re}(\rho' - \rho_0) + \alpha^2
  \mathrm{Re}((\rho' - \rho_0)^2)$, its exact relation to $\|H_{X,\alpha}(\rho' - s)\|$, and the
  scaled-coordinate expansion at $s = \rho_0 + \lambda / \log X$.
- `gaussianDamping_eq`, `gaussianDamping_lt_zero_iff`, `gaussianDamping_eq_zero_iff`,
  `gaussianDamping_lt_zero_of_re_mem_Ioo`, `gaussianDamping_of_re_eq`, and
  `gaussianDamping_lt_zero_of_re_eq`: geometric description of the damping region
  $Q_\alpha(\rho'; \rho_0) < 0$, its hyperbolic boundary $y^2 = x^2 + x / \alpha^2$, the
  left-strip negativity $-1 / \alpha^2 < x < 0$, and strict critical-line negativity.
- `finiteWindowMargin`, `finiteWindowMargin_def`, `gaussianDamping_le_neg_finiteWindowMargin`,
  `finiteWindowMargin_pos_iff`, `finiteWindowMargin_pos_of_re_eq`,
  `finite_window_damping_of_margin`, and `finite_window_damping_certificate`: the finite-window
  damping margin $\eta_{\alpha,M}(\rho_0) = -\max_{\rho' \in \mathcal{Z}_M(\rho_0)}
  Q_\alpha(\rho'; \rho_0)$ and uniform exponential damping of finite zero sums on compact sets.
- `largeHeightThreshold`, `largeHeightThreshold_def`, `one_le_largeHeightThreshold`,
  `large_height_gaussian_tail`, and `norm_gaussianPerronKernel_large_height_le`: the explicit
  height threshold $M_0(\alpha) = \max(1, \sqrt{2 / \alpha^2 + 1})$ and uniform Gaussian tail
  suppression for critical-strip zeros with $|\mathrm{Im}(\rho' - \rho_0)| \ge M_0(\alpha)$.
- `gaussianDamping_one_of_re_eq_half`, `pole_damping_asymp`, `pole_damping_of_sufficient`,
  `sufficient_pole_damping_iff`, and `sufficient_pole_damping_of_one_le`: uniform
  $O_K(1 / \log X)$ asymptotics of the pole exponent $Q_\alpha(1; s)$ near
  $\mathrm{Re}(\rho_0) = \frac{1}{2}$, exponential pole damping from
  $\frac{1}{2} + \alpha^2(\frac{1}{4} - \gamma_0^2) < 0$, and its equivalence to the explicit
  lower bound $\alpha > 1 / \sqrt{2(\gamma_0^2 - 1 / 4)}$.

## Source correspondence

In `nRHD_8.tex`:

- Section 7, Definition (Gaussian damping functional): `gaussianDamping`, `gaussianDamping_def`,
  `norm_gaussianPerronKernel_eq_exp_gaussianDamping`, `log_norm_gaussianPerronKernel_sub_scaled`
- Section 7, Proposition, Eqs. `\eqref{eq:Q-geometry}`,
  `\eqref{eq:damping-region}`, and `\eqref{eq:damping-boundary}`:
  `gaussianDamping_eq`, `gaussianDamping_lt_zero_iff`, `gaussianDamping_eq_zero_iff`,
  `gaussianDamping_lt_zero_of_re_mem_Ioo`, `gaussianDamping_of_re_eq`,
  `gaussianDamping_lt_zero_of_re_eq`
- Section 7, Proposition, Eqs.
  `\eqref{eq:finite-window-margin}` and `\eqref{eq:finite-window-certificate}`:
  `finiteWindowMargin`, `finiteWindowMargin_def`, `gaussianDamping_le_neg_finiteWindowMargin`,
  `finiteWindowMargin_pos_iff`, `finiteWindowMargin_pos_of_re_eq`,
  `finite_window_damping_of_margin`, `finite_window_damping_certificate`
- Section 7, Eqs. `\eqref{eq:pole-damping-condition}` and `\eqref{eq:sufficient-pole-damping}`:
  `gaussianDamping_one_of_re_eq_half`, `pole_damping_asymp`, `pole_damping_of_sufficient`
- Section 7, Remark after Theorem:
  `sufficient_pole_damping_iff`, `sufficient_pole_damping_of_one_le`
- Appendix A1, Lemma:
  `largeHeightThreshold`, `largeHeightThreshold_def`, `one_le_largeHeightThreshold`,
  `large_height_gaussian_tail`, `norm_gaussianPerronKernel_large_height_le`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_04316

section DampingGeometry

/-! ### Auxiliary bounds and algebraic identities -/

/-- Every compact subset of $\mathbb{C}$ is contained in a closed disk of positive radius around
the origin. -/
private lemma exists_pos_norm_le_of_isCompact {K : Set ℂ} (hK : IsCompact K) :
    ∃ R > 0, ∀ lam ∈ K, ‖lam‖ ≤ R := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1), fun lam hlam ↦ ?_⟩
  have hmem : lam ∈ Metric.closedBall (0 : ℂ) R := hR hlam
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  exact le_trans hmem (le_max_left R 1)

/-- If $Y_0 > 0$ and $\exp(Y_0) \le X$, then $X > 1$, $X > 0$, and $Y_0 \le \log X$. -/
private lemma exp_le_props {Y₀ X : ℝ} (hY₀ : 0 < Y₀) (hX : Real.exp Y₀ ≤ X) :
    1 < X ∧ 0 < X ∧ Y₀ ≤ Real.log X := by
  have hX1 : 1 < X := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr hY₀) hX
  have hlog : Y₀ ≤ Real.log X := by
    rw [← Real.log_exp Y₀]
    exact Real.log_le_log (Real.exp_pos Y₀) hX
  exact ⟨hX1, lt_trans zero_lt_one hX1, hlog⟩

/-- Uniform bound on the three perturbation terms in the scaled damping expansion for
$Y \ge 1$. -/
private lemma abs_scaled_damping_rem_le {α Y D R : ℝ} (hY : 1 ≤ Y) (hD : 0 ≤ D)
    {δ lam : ℂ} (hδ : ‖δ‖ ≤ D) (hlam : ‖lam‖ ≤ R) :
    |-lam.re - 2 * α ^ 2 * (δ * lam).re + α ^ 2 / Y * (lam ^ 2).re| ≤
      R + 2 * α ^ 2 * D * R + α ^ 2 * R ^ 2 := by
  have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have h1 : |-lam.re| ≤ R := by
    rw [abs_neg]
    exact le_trans (Complex.abs_re_le_norm lam) hlam
  have h2 : |-(2 * α ^ 2 * (δ * lam).re)| ≤ 2 * α ^ 2 * D * R := by
    rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * α ^ 2)]
    have hre : |(δ * lam).re| ≤ D * R := by
      calc
        |(δ * lam).re| ≤ ‖δ * lam‖ := Complex.abs_re_le_norm _
        _ = ‖δ‖ * ‖lam‖ := norm_mul _ _
        _ ≤ D * R := mul_le_mul hδ hlam (norm_nonneg _) hD
    have := mul_le_mul_of_nonneg_left hre (by positivity : (0 : ℝ) ≤ 2 * α ^ 2)
    linarith
  have h3 : |α ^ 2 / Y * (lam ^ 2).re| ≤ α ^ 2 * R ^ 2 := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg α) hYpos.le)]
    have hre : |(lam ^ 2).re| ≤ R ^ 2 := by
      calc
        |(lam ^ 2).re| ≤ ‖lam ^ 2‖ := Complex.abs_re_le_norm _
        _ = ‖lam‖ ^ 2 := norm_pow _ _
        _ ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlam 2
    exact le_trans
      (mul_le_mul_of_nonneg_left hre (div_nonneg (sq_nonneg α) hYpos.le))
      (mul_le_mul_of_nonneg_right (div_le_self (sq_nonneg α) hY) (sq_nonneg R))
  have htri1 := abs_add_le (-lam.re - 2 * α ^ 2 * (δ * lam).re) (α ^ 2 / Y * (lam ^ 2).re)
  have htri2 :
      |-lam.re - 2 * α ^ 2 * (δ * lam).re| ≤ |-lam.re| + |-(2 * α ^ 2 * (δ * lam).re)| := by
    simpa only [sub_eq_add_neg] using abs_add_le (-lam.re) (-(2 * α ^ 2 * (δ * lam).re))
  linarith

/-! ### 1. Gaussian damping functional and kernel norm identities -/

/-- The Gaussian damping functional for a complex point $\rho'$ relative to $\rho_0$:
$$Q_\alpha(\rho'; \rho_0)
  = \mathrm{Re}(\rho' - \rho_0) + \alpha^2 \mathrm{Re}\!\left((\rho' - \rho_0)^2\right).$$ -/
noncomputable def gaussianDamping (α : ℝ) (ρ' ρ₀ : ℂ) : ℝ :=
  (ρ' - ρ₀).re + α ^ 2 * ((ρ' - ρ₀) ^ 2).re

/-- Unfolding lemma for `gaussianDamping`. -/
theorem gaussianDamping_def (α : ℝ) (ρ' ρ₀ : ℂ) :
    gaussianDamping α ρ' ρ₀ = (ρ' - ρ₀).re + α ^ 2 * ((ρ' - ρ₀) ^ 2).re := by
  rfl

/-- The Gaussian damping functional vanishes when $\rho' = \rho_0$. -/
@[simp, grind =]
theorem gaussianDamping_self (α : ℝ) (ρ₀ : ℂ) : gaussianDamping α ρ₀ ρ₀ = 0 := by
  simp [gaussianDamping_def]

/-- Exact modulus formula expressing $\|H_{X,\alpha}(\rho' - s)\|$ in terms of the Gaussian
damping functional:
$$\|H_{X,\alpha}(\rho' - s)\| = \exp\!\left((\log X)\,Q_\alpha(\rho'; s)\right).$$ -/
theorem norm_gaussianPerronKernel_eq_exp_gaussianDamping {X : ℝ} (hX : 0 < X) (α : ℝ)
    (ρ' s : ℂ) :
    ‖gaussianPerronKernel X α (ρ' - s)‖ = Real.exp (Real.log X * gaussianDamping α ρ' s) := by
  rw [gaussianPerronKernel_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX,
    Real.rpow_def_of_pos hX, Complex.norm_exp, ← Real.exp_add]
  congr 1
  have hmul : (α : ℂ) ^ 2 * (Real.log X : ℂ) = ((α ^ 2 * Real.log X : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hmul, Complex.re_ofReal_mul, gaussianDamping_def]
  ring

/-- Scaled-coordinate algebraic expansion of $Y\,Q_\alpha(\rho'; \rho_0 + \lambda / Y)$ for any
nonzero real scale $Y$. -/
private lemma mul_gaussianDamping_sub_scaled {Y : ℝ} (hY : Y ≠ 0) (α : ℝ) (ρ' ρ₀ lam : ℂ) :
    Y * gaussianDamping α ρ' (ρ₀ + lam / (Y : ℂ)) =
      Y * gaussianDamping α ρ' ρ₀ - lam.re -
        2 * α ^ 2 * ((ρ' - ρ₀) * lam).re + α ^ 2 / Y * (lam ^ 2).re := by
  have hYℂ : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY
  have hsub : ρ' - (ρ₀ + lam / (Y : ℂ)) = (ρ' - ρ₀) - lam / (Y : ℂ) := by ring
  have hre_div : (lam / (Y : ℂ)).re = lam.re / Y := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, div_eq_inv_mul]
  have hre_lin : ((ρ' - ρ₀) - lam / (Y : ℂ)).re = (ρ' - ρ₀).re - lam.re / Y := by
    rw [Complex.sub_re, hre_div]
  have hsq :
      ((ρ' - ρ₀) - lam / (Y : ℂ)) ^ 2 =
        (ρ' - ρ₀) ^ 2 - ((2 / Y : ℝ) : ℂ) * ((ρ' - ρ₀) * lam) +
          ((1 / Y ^ 2 : ℝ) : ℂ) * lam ^ 2 := by
    push_cast
    field_simp [hYℂ]
    ring
  have hre_sq :
      (((ρ' - ρ₀) - lam / (Y : ℂ)) ^ 2).re =
        ((ρ' - ρ₀) ^ 2).re - 2 / Y * ((ρ' - ρ₀) * lam).re + 1 / Y ^ 2 * (lam ^ 2).re := by
    rw [hsq, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rw [gaussianDamping_def, gaussianDamping_def, hsub, hre_lin, hre_sq]
  field_simp [hY]
  ring

/-- Scaled-coordinate expansion of $(\log X)\,Q_\alpha(\rho'; \rho_0 + \lambda / \log X)$ for
$X > 1$:
$$(\log X)\,Q_\alpha\!\left(\rho'; \rho_0 + \frac{\lambda}{\log X}\right)
  = (\log X)\,Q_\alpha(\rho'; \rho_0) - \mathrm{Re}(\lambda)
    - 2\alpha^2 \mathrm{Re}((\rho' - \rho_0)\lambda)
    + \frac{\alpha^2}{\log X}\mathrm{Re}(\lambda^2).$$ -/
theorem log_norm_gaussianPerronKernel_sub_scaled {X : ℝ} (hX : 1 < X) (α : ℝ) (ρ' ρ₀ lam : ℂ) :
    Real.log X * gaussianDamping α ρ' (ρ₀ + lam / (Real.log X : ℂ)) =
      Real.log X * gaussianDamping α ρ' ρ₀ - lam.re -
        2 * α ^ 2 * ((ρ' - ρ₀) * lam).re + α ^ 2 / Real.log X * (lam ^ 2).re :=
  mul_gaussianDamping_sub_scaled (Real.log_pos hX).ne' α ρ' ρ₀ lam

/-! ### 2. Geometry of the Gaussian damping functional -/

/-- Cartesian coordinate form of the Gaussian damping functional: writing
$\rho' - \rho_0 = x + i y$,
$$Q_\alpha(\rho'; \rho_0) = x + \alpha^2(x^2 - y^2).$$ -/
theorem gaussianDamping_eq (α : ℝ) (ρ' ρ₀ : ℂ) :
    gaussianDamping α ρ' ρ₀ =
      (ρ' - ρ₀).re + α ^ 2 * ((ρ' - ρ₀).re ^ 2 - (ρ' - ρ₀).im ^ 2) := by
  rw [gaussianDamping_def, sq (ρ' - ρ₀), Complex.mul_re]
  ring

/-- Characterization of the strict damping region $Q_\alpha(\rho'; \rho_0) < 0$ for
$\alpha \neq 0$:
$$Q_\alpha(\rho'; \rho_0) < 0 \iff x^2 + \frac{x}{\alpha^2} < y^2.$$ -/
theorem gaussianDamping_lt_zero_iff {α : ℝ} (hα : α ≠ 0) (ρ' ρ₀ : ℂ) :
    gaussianDamping α ρ' ρ₀ < 0 ↔
      (ρ' - ρ₀).re ^ 2 + (ρ' - ρ₀).re / α ^ 2 < (ρ' - ρ₀).im ^ 2 := by
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have hcancel : α ^ 2 * ((ρ' - ρ₀).re / α ^ 2) = (ρ' - ρ₀).re := mul_div_cancel₀ _ hα2.ne'
  rw [gaussianDamping_eq]
  constructor
  · intro h
    have hmul :
        α ^ 2 * ((ρ' - ρ₀).re ^ 2 + (ρ' - ρ₀).re / α ^ 2) < α ^ 2 * (ρ' - ρ₀).im ^ 2 := by
      rw [mul_add, hcancel]
      linarith
    exact lt_of_mul_lt_mul_left hmul hα2.le
  · intro h
    have hmul := mul_lt_mul_of_pos_left h hα2
    rw [mul_add, hcancel] at hmul
    linarith

/-- Characterization of the zero locus $Q_\alpha(\rho'; \rho_0) = 0$ for $\alpha \neq 0$:
$$Q_\alpha(\rho'; \rho_0) = 0 \iff y^2 = x^2 + \frac{x}{\alpha^2}.$$ -/
theorem gaussianDamping_eq_zero_iff {α : ℝ} (hα : α ≠ 0) (ρ' ρ₀ : ℂ) :
    gaussianDamping α ρ' ρ₀ = 0 ↔
      (ρ' - ρ₀).im ^ 2 = (ρ' - ρ₀).re ^ 2 + (ρ' - ρ₀).re / α ^ 2 := by
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have hcancel : α ^ 2 * ((ρ' - ρ₀).re / α ^ 2) = (ρ' - ρ₀).re := mul_div_cancel₀ _ hα2.ne'
  rw [gaussianDamping_eq]
  constructor
  · intro h
    apply mul_left_cancel₀ hα2.ne'
    rw [mul_add, hcancel]
    linarith
  · intro h
    have hmul := congrArg (fun t ↦ α ^ 2 * t) h
    rw [mul_add, hcancel] at hmul
    linarith

/-- In the vertical strip $-1 / \alpha^2 < \mathrm{Re}(\rho' - \rho_0) < 0$ (with $\alpha > 0$),
the Gaussian damping functional is strictly negative for every imaginary part. -/
theorem gaussianDamping_lt_zero_of_re_mem_Ioo {α : ℝ} (hα : 0 < α) {ρ' ρ₀ : ℂ}
    (hlo : -1 / α ^ 2 < (ρ' - ρ₀).re) (hhi : (ρ' - ρ₀).re < 0) :
    gaussianDamping α ρ' ρ₀ < 0 := by
  have h1 : -1 < (ρ' - ρ₀).re * α ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hα)).mp hlo
  rw [gaussianDamping_eq]
  nlinarith [sq_nonneg (ρ' - ρ₀).im]

/-- Along the vertical line $\mathrm{Re}(\rho') = \mathrm{Re}(\rho_0)$, the Gaussian damping
functional simplifies to $-\alpha^2 (\mathrm{Im}(\rho') - \mathrm{Im}(\rho_0))^2$. -/
theorem gaussianDamping_of_re_eq (α : ℝ) {ρ' ρ₀ : ℂ} (hre : ρ'.re = ρ₀.re) :
    gaussianDamping α ρ' ρ₀ = -(α ^ 2 * (ρ'.im - ρ₀.im) ^ 2) := by
  rw [gaussianDamping_eq, Complex.sub_re, Complex.sub_im, hre, sub_self]
  ring

/-- Along the vertical line $\mathrm{Re}(\rho') = \mathrm{Re}(\rho_0)$, every point $\rho'$ with
$\mathrm{Im}(\rho') \neq \mathrm{Im}(\rho_0)$ satisfies $Q_\alpha(\rho'; \rho_0) < 0$ for
$\alpha > 0$. -/
theorem gaussianDamping_lt_zero_of_re_eq {α : ℝ} (hα : 0 < α) {ρ' ρ₀ : ℂ}
    (hre : ρ'.re = ρ₀.re) (him : ρ'.im ≠ ρ₀.im) :
    gaussianDamping α ρ' ρ₀ < 0 := by
  rw [gaussianDamping_of_re_eq α hre]
  have hpos : 0 < α ^ 2 * (ρ'.im - ρ₀.im) ^ 2 :=
    mul_pos (sq_pos_of_pos hα) (sq_pos_of_ne_zero (sub_ne_zero.mpr him))
  linarith

/-! ### 3. Finite-window damping certificate -/

/-- The finite-window damping margin for a nonempty finite set $Z \subset \mathbb{C}$ relative to
$\rho_0$:
$$\eta_\alpha(\rho_0; Z) = -\max_{\rho' \in Z} Q_\alpha(\rho'; \rho_0).$$ -/
noncomputable def finiteWindowMargin (α : ℝ) (ρ₀ : ℂ) (Z : Finset ℂ) (hZ : Z.Nonempty) : ℝ :=
  -(Z.sup' hZ fun ρ' ↦ gaussianDamping α ρ' ρ₀)

/-- Unfolding lemma for `finiteWindowMargin`. -/
theorem finiteWindowMargin_def (α : ℝ) (ρ₀ : ℂ) (Z : Finset ℂ) (hZ : Z.Nonempty) :
    finiteWindowMargin α ρ₀ Z hZ = -(Z.sup' hZ fun ρ' ↦ gaussianDamping α ρ' ρ₀) := by
  rfl

/-- Every point $\rho' \in Z$ satisfies $Q_\alpha(\rho'; \rho_0) \le -\eta_\alpha(\rho_0; Z)$. -/
theorem gaussianDamping_le_neg_finiteWindowMargin (α : ℝ) (ρ₀ : ℂ) (Z : Finset ℂ)
    (hZ : Z.Nonempty) {ρ' : ℂ} (hρ' : ρ' ∈ Z) :
    gaussianDamping α ρ' ρ₀ ≤ -finiteWindowMargin α ρ₀ Z hZ := by
  rw [finiteWindowMargin_def, neg_neg]
  exact Finset.le_sup' (fun ρ' ↦ gaussianDamping α ρ' ρ₀) hρ'

/-- The finite-window damping margin is strictly positive if and only if
$Q_\alpha(\rho'; \rho_0) < 0$ for every $\rho' \in Z$. -/
theorem finiteWindowMargin_pos_iff (α : ℝ) (ρ₀ : ℂ) (Z : Finset ℂ) (hZ : Z.Nonempty) :
    0 < finiteWindowMargin α ρ₀ Z hZ ↔ ∀ ρ' ∈ Z, gaussianDamping α ρ' ρ₀ < 0 := by
  rw [finiteWindowMargin_def, neg_pos, Finset.sup'_lt_iff]

/-- If every point of a nonempty finite set $Z$ excluding $\rho_0$ shares the real part of
$\rho_0$, then the finite-window damping margin is strictly positive for all $\alpha > 0$. -/
theorem finiteWindowMargin_pos_of_re_eq {α : ℝ} (hα : 0 < α) {ρ₀ : ℂ} {Z : Finset ℂ}
    (hZ : Z.Nonempty) (hρ₀ : ρ₀ ∉ Z) (hre : ∀ ρ' ∈ Z, ρ'.re = ρ₀.re) :
    0 < finiteWindowMargin α ρ₀ Z hZ := by
  rw [finiteWindowMargin_pos_iff]
  intro ρ' hρ'
  have hne : ρ' ≠ ρ₀ := fun h ↦ hρ₀ (h ▸ hρ')
  exact gaussianDamping_lt_zero_of_re_eq hα (hre ρ' hρ')
    fun him ↦ hne (Complex.ext (hre ρ' hρ') him)

/-- Uniform exponential damping of a finite sum of Gaussian–Perron zero terms over any finite set
$Z \subset \mathbb{C} \setminus \{\rho_0\}$ admitting a positive damping margin $\kappa > 0$. -/
theorem finite_window_damping_of_margin {K : Set ℂ} (hK : IsCompact K) (α : ℝ) (ρ₀ : ℂ)
    (Z : Finset ℂ) (hρ₀ : ρ₀ ∉ Z) (m : ℂ → ℕ) {κ : ℝ} (hκ : 0 < κ)
    (hdamp : ∀ ρ' ∈ Z, gaussianDamping α ρ' ρ₀ ≤ -κ) :
    ∃ C > 0, ∃ Y₀ > 0, ∀ X : ℝ, Real.exp Y₀ ≤ X → ∀ lam ∈ K,
      ∑ ρ' ∈ Z,
        ‖(m ρ' : ℂ) * gaussianPerronKernel X α (ρ' - (ρ₀ + lam / (Real.log X : ℂ))) /
          (ρ' - (ρ₀ + lam / (Real.log X : ℂ)))‖ ≤
        C * Real.exp (-κ * Real.log X / 2) := by
  rcases Z.eq_empty_or_nonempty with rfl | hZ
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun X _ lam _ ↦ ?_⟩
    simp only [Finset.sum_empty, one_mul]
    exact (Real.exp_pos _).le
  · obtain ⟨R, _, hR⟩ := exists_pos_norm_le_of_isCompact hK
    set μ : ℝ := Z.inf' hZ fun ρ' ↦ ‖ρ' - ρ₀‖
    have hμ_pos : 0 < μ := by
      rw [Finset.lt_inf'_iff]
      intro ρ' hρ'
      exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hρ₀ (h ▸ hρ'))
    set D : ℝ := Z.sup' hZ fun ρ' ↦ ‖ρ' - ρ₀‖
    have hD_nonneg : 0 ≤ D := by
      obtain ⟨ρ', hρ'⟩ := hZ
      exact le_trans (norm_nonneg _) (Finset.le_sup' (fun ρ' ↦ ‖ρ' - ρ₀‖) hρ')
    set B : ℝ := R + 2 * α ^ 2 * D * R + α ^ 2 * R ^ 2
    set Y₀ : ℝ := max 1 (max (2 * R / μ) (2 * B / κ))
    have hY₀_ge1 : 1 ≤ Y₀ := le_max_left _ _
    have hY₀_pos : 0 < Y₀ := lt_of_lt_of_le zero_lt_one hY₀_ge1
    set S : ℝ := ∑ ρ' ∈ Z, (m ρ' : ℝ) / (μ / 2)
    have hS_nonneg : 0 ≤ S :=
      Finset.sum_nonneg fun ρ' _ ↦ div_nonneg (Nat.cast_nonneg _) (by linarith)
    refine ⟨S + 1, by linarith, Y₀, hY₀_pos, fun X hX lam hlam ↦ ?_⟩
    obtain ⟨hX1, hX0, hlog_ge⟩ := exp_le_props hY₀_pos hX
    set Y : ℝ := Real.log X
    have hY1 : 1 ≤ Y := le_trans hY₀_ge1 hlog_ge
    have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
    have hlamR : ‖lam‖ ≤ R := hR lam hlam
    have hRY_le : R / Y ≤ μ / 2 := by
      have h1 : 2 * R ≤ Y * μ :=
        (div_le_iff₀ hμ_pos).mp (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlog_ge)
      rw [div_le_iff₀ hYpos]
      linarith
    have hBY_le : B ≤ κ * Y / 2 := by
      have h1 : 2 * B ≤ Y * κ :=
        (div_le_iff₀ hκ).mp (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlog_ge)
      linarith
    have hterm : ∀ ρ' ∈ Z,
        ‖(m ρ' : ℂ) * gaussianPerronKernel X α (ρ' - (ρ₀ + lam / (Y : ℂ))) /
          (ρ' - (ρ₀ + lam / (Y : ℂ)))‖ ≤
        ((m ρ' : ℝ) / (μ / 2)) * Real.exp (-κ * Y / 2) := by
      intro ρ' hρ'
      set s : ℂ := ρ₀ + lam / (Y : ℂ)
      have hμ_le : μ ≤ ‖ρ' - ρ₀‖ := Finset.inf'_le (fun ρ' ↦ ‖ρ' - ρ₀‖) hρ'
      have hD_ge : ‖ρ' - ρ₀‖ ≤ D := Finset.le_sup' (fun ρ' ↦ ‖ρ' - ρ₀‖) hρ'
      have hdenom : μ / 2 ≤ ‖ρ' - s‖ := by
        have hsub : ρ' - s = (ρ' - ρ₀) - lam / (Y : ℂ) := by
          dsimp only [s]
          ring
        have htri : ‖ρ' - ρ₀‖ - ‖lam / (Y : ℂ)‖ ≤ ‖ρ' - s‖ := by
          rw [hsub]
          exact norm_sub_norm_le (ρ' - ρ₀) (lam / (Y : ℂ))
        have hdiv : ‖lam / (Y : ℂ)‖ ≤ R / Y := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hYpos.le]
          exact div_le_div_of_nonneg_right hlamR hYpos.le
        linarith
      have hexp_le : Y * gaussianDamping α ρ' s ≤ -κ * Y / 2 := by
        have hexpand := log_norm_gaussianPerronKernel_sub_scaled hX1 α ρ' ρ₀ lam
        change Y * gaussianDamping α ρ' s =
          Y * gaussianDamping α ρ' ρ₀ - lam.re -
            2 * α ^ 2 * ((ρ' - ρ₀) * lam).re + α ^ 2 / Y * (lam ^ 2).re at hexpand
        have hQ : Y * gaussianDamping α ρ' ρ₀ ≤ -κ * Y := by
          have := mul_le_mul_of_nonneg_left (hdamp ρ' hρ') hYpos.le
          linarith
        have hrem := le_trans (le_abs_self _)
          (abs_scaled_damping_rem_le (α := α) hY1 hD_nonneg hD_ge hlamR)
        linarith
      have hkern : ‖gaussianPerronKernel X α (ρ' - s)‖ ≤ Real.exp (-κ * Y / 2) := by
        rw [norm_gaussianPerronKernel_eq_exp_gaussianDamping hX0]
        exact Real.exp_le_exp.mpr hexp_le
      rw [norm_div, norm_mul, Complex.norm_natCast]
      have hdiv_le := div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hkern (Nat.cast_nonneg (m ρ')))
        (by linarith : (0 : ℝ) < μ / 2) hdenom
      simpa only [mul_div_right_comm] using hdiv_le
    calc
      ∑ ρ' ∈ Z,
          ‖(m ρ' : ℂ) * gaussianPerronKernel X α (ρ' - (ρ₀ + lam / (Y : ℂ))) /
            (ρ' - (ρ₀ + lam / (Y : ℂ)))‖
        ≤ ∑ ρ' ∈ Z, ((m ρ' : ℝ) / (μ / 2)) * Real.exp (-κ * Y / 2) :=
          Finset.sum_le_sum hterm
      _ = S * Real.exp (-κ * Y / 2) := by rw [Finset.sum_mul]
      _ ≤ (S + 1) * Real.exp (-κ * Y / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- Finite-window damping certificate: if a nonempty finite set $Z \subset \mathbb{C} \setminus
\{\rho_0\}$ has strictly positive finite-window margin $\eta = \eta_\alpha(\rho_0; Z) > 0$, then
the finite sum of Gaussian–Perron zero terms is uniformly $O(e^{-\eta (\log X) / 2})$ on compact
sets $K \subset \mathbb{C}$. -/
theorem finite_window_damping_certificate {K : Set ℂ} (hK : IsCompact K) (α : ℝ) (ρ₀ : ℂ)
    (Z : Finset ℂ) (hZ : Z.Nonempty) (hρ₀ : ρ₀ ∉ Z) (m : ℂ → ℕ)
    (hη : 0 < finiteWindowMargin α ρ₀ Z hZ) :
    ∃ C > 0, ∃ Y₀ > 0, ∀ X : ℝ, Real.exp Y₀ ≤ X → ∀ lam ∈ K,
      ∑ ρ' ∈ Z,
        ‖(m ρ' : ℂ) * gaussianPerronKernel X α (ρ' - (ρ₀ + lam / (Real.log X : ℂ))) /
          (ρ' - (ρ₀ + lam / (Real.log X : ℂ)))‖ ≤
        C * Real.exp (-finiteWindowMargin α ρ₀ Z hZ * Real.log X / 2) :=
  finite_window_damping_of_margin hK α ρ₀ Z hρ₀ m hη fun _ hρ' ↦
    gaussianDamping_le_neg_finiteWindowMargin α ρ₀ Z hZ hρ'

/-! ### 4. Large-height Gaussian tail lemma -/

/-- Explicit vertical-separation threshold $M_0(\alpha) = \max\!\left(1,
\sqrt{2 / \alpha^2 + 1}\right)$ ensuring quadratic Gaussian tail dominance across the critical
strip. -/
noncomputable def largeHeightThreshold (α : ℝ) : ℝ :=
  max 1 (Real.sqrt (2 / α ^ 2 + 1))

/-- Unfolding lemma for `largeHeightThreshold`. -/
theorem largeHeightThreshold_def (α : ℝ) :
    largeHeightThreshold α = max 1 (Real.sqrt (2 / α ^ 2 + 1)) := by
  rfl

/-- The explicit large-height threshold satisfies $1 \le M_0(\alpha)$ for every
$\alpha \in \mathbb{R}$. -/
theorem one_le_largeHeightThreshold (α : ℝ) : 1 ≤ largeHeightThreshold α := by
  rw [largeHeightThreshold_def]
  exact le_max_left _ _

/-- Large-height Gaussian tail inequality: for $\mathrm{Re}(\rho_0) = \frac{1}{2}$, compact
$K \subset \mathbb{C}$, and $\alpha > 0$, there exists $Y_0 > 0$ such that for all $Y \ge Y_0$,
$\lambda \in K$, and critical-strip points $\rho'$ with $|\mathrm{Im}(\rho' - \rho_0)| \ge
M_0(\alpha)$, the Gaussian–Perron exponent is bounded above by
$-\frac{\alpha^2}{2} Y (\mathrm{Im}(\rho' - \rho_0))^2$. -/
theorem large_height_gaussian_tail {ρ₀ : ℂ} (hρ₀ : ρ₀.re = 1 / 2) {K : Set ℂ} (hK : IsCompact K)
    {α : ℝ} (hα : 0 < α) :
    ∃ Y₀ > 0, ∀ Y : ℝ, Y₀ ≤ Y → ∀ lam ∈ K, ∀ ρ' : ℂ,
      0 < ρ'.re → ρ'.re < 1 → largeHeightThreshold α ≤ |ρ'.im - ρ₀.im| →
      Y * (ρ' - (ρ₀ + lam / (Y : ℂ))).re +
          α ^ 2 * Y * ((ρ' - (ρ₀ + lam / (Y : ℂ))) ^ 2).re ≤
        -(α ^ 2 / 2) * Y * (ρ'.im - ρ₀.im) ^ 2 := by
  obtain ⟨R, hRpos, hR⟩ := exists_pos_norm_le_of_isCompact hK
  have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
  set C₀ : ℝ := R + 3 * α ^ 2 * R + α ^ 2 * R ^ 2
  set Y₀ : ℝ := max 1 (4 * C₀ / α ^ 2)
  have hY₀_ge1 : 1 ≤ Y₀ := le_max_left _ _
  refine ⟨Y₀, lt_of_lt_of_le zero_lt_one hY₀_ge1, fun Y hY lam hlam ρ' hre0 hre1 him ↦ ?_⟩
  have hY1 : 1 ≤ Y := le_trans hY₀_ge1 hY
  have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
  have hlamR : ‖lam‖ ≤ R := hR lam hlam
  set δ : ℂ := ρ' - ρ₀
  set x : ℝ := δ.re
  set y : ℝ := δ.im
  have hx_eq : x = ρ'.re - 1 / 2 := by simp only [x, δ, Complex.sub_re, hρ₀]
  have hy_eq : y = ρ'.im - ρ₀.im := by simp only [y, δ, Complex.sub_im]
  have hx_abs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hx2_le : x ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
    rw [sq_abs] at this
    linarith
  have hy_ge1 : 1 ≤ |y| := by
    rw [hy_eq]
    exact le_trans (one_le_largeHeightThreshold α) him
  have hy_le_sq : |y| ≤ y ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hy_ge1 (abs_nonneg y)
    have hsq : |y| * |y| = y ^ 2 := by rw [← sq, sq_abs]
    linarith
  have h1_le_sq : 1 ≤ y ^ 2 := le_trans hy_ge1 hy_le_sq
  have hquad_dom : 1 / 2 + α ^ 2 / 4 ≤ α ^ 2 / 4 * y ^ 2 := by
    have hrt : Real.sqrt (2 / α ^ 2 + 1) ≤ |y| := by
      rw [hy_eq]
      exact le_trans (le_max_right _ _) him
    have hsq_lb : 2 / α ^ 2 + 1 ≤ y ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
      rw [Real.sq_sqrt (by positivity), sq_abs] at hsq
      exact hsq
    have hmul := mul_le_mul_of_nonneg_left hsq_lb (by positivity : (0 : ℝ) ≤ α ^ 2 / 4)
    have hsimp : α ^ 2 / 4 * (2 / α ^ 2 + 1) = 1 / 2 + α ^ 2 / 4 := by
      field_simp [hα2.ne']
      ring
    linarith
  have hC₀_dom : C₀ ≤ α ^ 2 / 4 * Y := by
    have hmul : 4 * C₀ ≤ Y * α ^ 2 := (div_le_iff₀ hα2).mp (le_trans (le_max_right _ _) hY)
    linarith
  have hhead : Y * gaussianDamping α ρ' ρ₀ ≤ -(3 * α ^ 2 / 4) * Y * y ^ 2 := by
    have hQ : gaussianDamping α ρ' ρ₀ ≤ -(3 * α ^ 2 / 4) * y ^ 2 := by
      rw [gaussianDamping_eq]
      change x + α ^ 2 * (x ^ 2 - y ^ 2) ≤ -(3 * α ^ 2 / 4) * y ^ 2
      nlinarith
    have := mul_le_mul_of_nonneg_left hQ hYpos.le
    linarith
  have hrem1 : -lam.re ≤ R :=
    le_trans (neg_le_abs _) (le_trans (Complex.abs_re_le_norm lam) hlamR)
  have hrem2 : -2 * α ^ 2 * (δ * lam).re ≤ α ^ 2 * R + 2 * α ^ 2 * R * |y| := by
    have hre_lam : |lam.re| ≤ R := le_trans (Complex.abs_re_le_norm lam) hlamR
    have him_lam : |lam.im| ≤ R := le_trans (Complex.abs_im_le_norm lam) hlamR
    have hprod : -(δ * lam).re ≤ 1 / 2 * R + R * |y| := by
      rw [Complex.mul_re]
      have ha : -(x * lam.re) ≤ 1 / 2 * R := by
        have h1 : -(x * lam.re) ≤ |x| * |lam.re| := by
          simpa only [abs_mul] using neg_le_abs (x * lam.re)
        exact le_trans h1 (mul_le_mul hx_abs hre_lam (abs_nonneg _) (by positivity))
      have hb : y * lam.im ≤ R * |y| := by
        have h1 : y * lam.im ≤ |y| * |lam.im| := by
          simpa only [abs_mul] using le_abs_self (y * lam.im)
        have h2 := mul_le_mul_of_nonneg_left him_lam (abs_nonneg y)
        linarith
      change -(x * lam.re - y * lam.im) ≤ 1 / 2 * R + R * |y|
      linarith
    have := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 2 * α ^ 2)
    linarith
  have hrem3 : α ^ 2 / Y * (lam ^ 2).re ≤ α ^ 2 * R ^ 2 := by
    have hre : (lam ^ 2).re ≤ R ^ 2 := by
      calc
        (lam ^ 2).re ≤ |(lam ^ 2).re| := le_abs_self _
        _ ≤ ‖lam ^ 2‖ := Complex.abs_re_le_norm _
        _ = ‖lam‖ ^ 2 := norm_pow _ _
        _ ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlamR 2
    exact le_trans
      (mul_le_mul_of_nonneg_left hre (div_nonneg hα2.le hYpos.le))
      (mul_le_mul_of_nonneg_right (div_le_self hα2.le hY1) (sq_nonneg R))
  have hrem_tot :
      -lam.re - 2 * α ^ 2 * (δ * lam).re + α ^ 2 / Y * (lam ^ 2).re ≤
        α ^ 2 / 4 * Y * y ^ 2 := by
    have h1 : R + α ^ 2 * R + α ^ 2 * R ^ 2 ≤ (R + α ^ 2 * R + α ^ 2 * R ^ 2) * y ^ 2 := by
      nlinarith [sq_nonneg R, hα2, hRpos]
    have h2 : 2 * α ^ 2 * R * |y| ≤ 2 * α ^ 2 * R * y ^ 2 :=
      mul_le_mul_of_nonneg_left hy_le_sq (by positivity)
    have hC₀_eq : C₀ = (R + α ^ 2 * R + α ^ 2 * R ^ 2) + 2 * α ^ 2 * R := by
      dsimp only [C₀]
      ring
    have hcomb : -lam.re - 2 * α ^ 2 * (δ * lam).re + α ^ 2 / Y * (lam ^ 2).re ≤ C₀ * y ^ 2 := by
      rw [hC₀_eq]
      linarith
    exact le_trans hcomb (mul_le_mul_of_nonneg_right hC₀_dom (sq_nonneg y))
  have hlhs_eq :
      Y * (ρ' - (ρ₀ + lam / (Y : ℂ))).re +
          α ^ 2 * Y * ((ρ' - (ρ₀ + lam / (Y : ℂ))) ^ 2).re =
        Y * gaussianDamping α ρ' (ρ₀ + lam / (Y : ℂ)) := by
    rw [gaussianDamping_def]
    ring
  rw [hlhs_eq, mul_gaussianDamping_sub_scaled hYpos.ne' α ρ' ρ₀ lam, ← hy_eq]
  linarith

/-- Large-height Gaussian tail bound expressed directly on the modulus of the Gaussian–Perron
kernel at $s = \rho_0 + \lambda / \log X$. -/
theorem norm_gaussianPerronKernel_large_height_le {ρ₀ : ℂ} (hρ₀ : ρ₀.re = 1 / 2) {K : Set ℂ}
    (hK : IsCompact K) {α : ℝ} (hα : 0 < α) :
    ∃ Y₀ > 0, ∀ X : ℝ, Real.exp Y₀ ≤ X → ∀ lam ∈ K, ∀ ρ' : ℂ,
      0 < ρ'.re → ρ'.re < 1 → largeHeightThreshold α ≤ |ρ'.im - ρ₀.im| →
      ‖gaussianPerronKernel X α (ρ' - (ρ₀ + lam / (Real.log X : ℂ)))‖ ≤
        Real.exp (-(α ^ 2 / 2) * Real.log X * (ρ'.im - ρ₀.im) ^ 2) := by
  obtain ⟨Y₀, hY₀_pos, htail⟩ := large_height_gaussian_tail hρ₀ hK hα
  refine ⟨Y₀, hY₀_pos, fun X hX lam hlam ρ' hre0 hre1 him ↦ ?_⟩
  obtain ⟨_, hX0, hlog_ge⟩ := exp_le_props hY₀_pos hX
  rw [norm_gaussianPerronKernel_eq_exp_gaussianDamping hX0]
  apply Real.exp_le_exp.mpr
  have h := htail (Real.log X) hlog_ge lam hlam ρ' hre0 hre1 him
  rw [gaussianDamping_def]
  linarith

/-! ### 5. Pole-damping asymptotics and explicit smoothing-width criterion -/

/-- Exact value of the Gaussian damping functional at the pole $\rho' = 1$ for a critical-line
reference point $\rho_0$ with $\mathrm{Re}(\rho_0) = \frac{1}{2}$:
$$Q_\alpha(1; \rho_0) = \frac{1}{2} + \alpha^2 \left(\frac{1}{4} - \mathrm{Im}(\rho_0)^2\right).$$
-/
theorem gaussianDamping_one_of_re_eq_half (α : ℝ) {ρ₀ : ℂ} (hρ₀ : ρ₀.re = 1 / 2) :
    gaussianDamping α 1 ρ₀ = 1 / 2 + α ^ 2 * (1 / 4 - ρ₀.im ^ 2) := by
  rw [gaussianDamping_eq, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hρ₀]
  ring

/-- Uniform $O_K(1 / \log X)$ asymptotic expansion of the pole exponent
$Q_\alpha(1; \rho_0 + \lambda / \log X)$ for $\mathrm{Re}(\rho_0) = \frac{1}{2}$ and $\lambda$ in
a compact set $K \subset \mathbb{C}$. -/
theorem pole_damping_asymp {ρ₀ : ℂ} (hρ₀ : ρ₀.re = 1 / 2) {K : Set ℂ} (hK : IsCompact K) (α : ℝ) :
    ∃ C > 0, ∃ Y₀ > 0, ∀ X : ℝ, Real.exp Y₀ ≤ X → ∀ lam ∈ K,
      |gaussianDamping α 1 (ρ₀ + lam / (Real.log X : ℂ)) -
          (1 / 2 + α ^ 2 * (1 / 4 - ρ₀.im ^ 2))| ≤
        C / Real.log X := by
  obtain ⟨R, hRpos, hR⟩ := exists_pos_norm_le_of_isCompact hK
  set C : ℝ := R + 2 * α ^ 2 * ‖(1 : ℂ) - ρ₀‖ * R + α ^ 2 * R ^ 2 with hC_def
  have hC_pos : 0 < C := by
    have h2 : 0 ≤ 2 * α ^ 2 * ‖(1 : ℂ) - ρ₀‖ * R := by positivity
    have h3 : 0 ≤ α ^ 2 * R ^ 2 := by positivity
    linarith
  refine ⟨C, hC_pos, 1, zero_lt_one, fun X hX lam hlam ↦ ?_⟩
  obtain ⟨hX1, _, hlog_ge⟩ := exp_le_props zero_lt_one hX
  set Y : ℝ := Real.log X
  have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one hlog_ge
  have hdiff :
      gaussianDamping α 1 (ρ₀ + lam / (Y : ℂ)) - (1 / 2 + α ^ 2 * (1 / 4 - ρ₀.im ^ 2)) =
        (-lam.re - 2 * α ^ 2 * (((1 : ℂ) - ρ₀) * lam).re + α ^ 2 / Y * (lam ^ 2).re) / Y := by
    have hexpand := log_norm_gaussianPerronKernel_sub_scaled hX1 α 1 ρ₀ lam
    change Y * gaussianDamping α 1 (ρ₀ + lam / (Y : ℂ)) =
      Y * gaussianDamping α 1 ρ₀ - lam.re -
        2 * α ^ 2 * (((1 : ℂ) - ρ₀) * lam).re + α ^ 2 / Y * (lam ^ 2).re at hexpand
    rw [gaussianDamping_one_of_re_eq_half α hρ₀] at hexpand
    rw [eq_div_iff hYpos.ne']
    linarith
  rw [hdiff, abs_div, abs_of_pos hYpos]
  exact div_le_div_of_nonneg_right
    (abs_scaled_damping_rem_le (α := α) hlog_ge (norm_nonneg _) le_rfl (hR lam hlam)) hYpos.le

/-- Uniform exponential pole damping: if
$\frac{1}{2} + \alpha^2(\frac{1}{4} - \mathrm{Im}(\rho_0)^2) < 0$ with
$\mathrm{Re}(\rho_0) = \frac{1}{2}$, then $Q_\alpha(1; \rho_0 + \lambda / \log X) \le -\eta$
uniformly on compact sets $K \subset \mathbb{C}$ for sufficiently large $X$. -/
theorem pole_damping_of_sufficient {ρ₀ : ℂ} (hρ₀ : ρ₀.re = 1 / 2) {K : Set ℂ} (hK : IsCompact K)
    {α : ℝ} (hsuff : 1 / 2 + α ^ 2 * (1 / 4 - ρ₀.im ^ 2) < 0) :
    ∃ η > 0, ∃ Y₀ > 0, ∀ X : ℝ, Real.exp Y₀ ≤ X → ∀ lam ∈ K,
      gaussianDamping α 1 (ρ₀ + lam / (Real.log X : ℂ)) ≤ -η := by
  set L : ℝ := 1 / 2 + α ^ 2 * (1 / 4 - ρ₀.im ^ 2) with hL_def
  set η : ℝ := -L / 2 with hη_def
  have hη : 0 < η := by linarith
  obtain ⟨C, _, Y₁, hY₁, hasymp⟩ := pole_damping_asymp hρ₀ hK α
  set Y₀ : ℝ := max Y₁ (C / η)
  have hY₀ : 0 < Y₀ := lt_of_lt_of_le hY₁ (le_max_left _ _)
  refine ⟨η, hη, Y₀, hY₀, fun X hX lam hlam ↦ ?_⟩
  have hX₁ : Real.exp Y₁ ≤ X := le_trans (Real.exp_le_exp.mpr (le_max_left _ _)) hX
  obtain ⟨_, _, hlog_ge⟩ := exp_le_props hY₀ hX
  have hlog_pos : 0 < Real.log X := lt_of_lt_of_le hY₀ hlog_ge
  have hCdiv : C / Real.log X ≤ η := by
    have h2 : C ≤ Real.log X * η := (div_le_iff₀ hη).mp (le_trans (le_max_right _ _) hlog_ge)
    rw [div_le_iff₀ hlog_pos]
    linarith
  have hsub : gaussianDamping α 1 (ρ₀ + lam / (Real.log X : ℂ)) - L ≤ C / Real.log X :=
    le_trans (le_abs_self _) (hasymp X hX₁ lam hlam)
  linarith

/-- Equivalence of the sufficient pole-damping condition with the explicit lower bound on the
smoothing width $\alpha > 0$:
$$\frac{1}{2} + \alpha^2\left(\frac{1}{4} - \gamma_0^2\right) < 0
  \iff \frac{1}{4} < \gamma_0^2 \;\wedge\; \frac{1}{\sqrt{2(\gamma_0^2 - 1/4)}} < \alpha.$$ -/
theorem sufficient_pole_damping_iff {α γ₀ : ℝ} (hα : 0 < α) :
    1 / 2 + α ^ 2 * (1 / 4 - γ₀ ^ 2) < 0 ↔
      1 / 4 < γ₀ ^ 2 ∧ 1 / Real.sqrt (2 * (γ₀ ^ 2 - 1 / 4)) < α := by
  constructor
  · intro h
    have hγ : 1 / 4 < γ₀ ^ 2 := by
      by_contra hle
      push Not at hle
      nlinarith [sq_nonneg α]
    have hpos : 0 < 2 * (γ₀ ^ 2 - 1 / 4) := by linarith
    have hsq_pos : 0 < Real.sqrt (2 * (γ₀ ^ 2 - 1 / 4)) := Real.sqrt_pos.mpr hpos
    refine ⟨hγ, (div_lt_iff₀ hsq_pos).mpr ?_⟩
    have hprod_sq :
        (α * Real.sqrt (2 * (γ₀ ^ 2 - 1 / 4))) ^ 2 = α ^ 2 * (2 * (γ₀ ^ 2 - 1 / 4)) := by
      rw [mul_pow, Real.sq_sqrt hpos.le]
    have hprod_pos : 0 < α * Real.sqrt (2 * (γ₀ ^ 2 - 1 / 4)) := mul_pos hα hsq_pos
    nlinarith
  · rintro ⟨hγ, hα_lb⟩
    have hpos : 0 < 2 * (γ₀ ^ 2 - 1 / 4) := by linarith
    have hsq_pos : 0 < Real.sqrt (2 * (γ₀ ^ 2 - 1 / 4)) := Real.sqrt_pos.mpr hpos
    have hprod : 1 < α * Real.sqrt (2 * (γ₀ ^ 2 - 1 / 4)) := (div_lt_iff₀ hsq_pos).mp hα_lb
    have hprod_sq :
        (α * Real.sqrt (2 * (γ₀ ^ 2 - 1 / 4))) ^ 2 = α ^ 2 * (2 * (γ₀ ^ 2 - 1 / 4)) := by
      rw [mul_pow, Real.sq_sqrt hpos.le]
    nlinarith

/-- Whenever $\alpha \ge 1$ and $\gamma_0^2 > 3 / 4$, the sufficient pole-damping condition
$\frac{1}{2} + \alpha^2(\frac{1}{4} - \gamma_0^2) < 0$ holds automatically. -/
theorem sufficient_pole_damping_of_one_le {α γ₀ : ℝ} (hα : 1 ≤ α) (hγ : 3 / 4 < γ₀ ^ 2) :
    1 / 2 + α ^ 2 * (1 / 4 - γ₀ ^ 2) < 0 := by
  have hα2 : 1 ≤ α ^ 2 := by nlinarith
  nlinarith

end DampingGeometry

end Papers.arxiv_2607_04316
