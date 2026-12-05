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

public import Papers.arxiv_2607_04316.PrimeSmoothing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Section 5: Single-Zero Local Profiles and Real-Shift Evaluation

This module formalizes Section 5 (`Single-Zero Profiles`, lines 740–892) and the real positive
shift identity from Section 8 (lines 1348–1361) of Netzer Moriya, *"A Gaussian–Perron Prime-Side
Defect and Local Profiles Near Critical-Line Zeros of the Riemann Zeta Function"*
(`arXiv:2607.04316`), proved entirely under standard Lean axioms.

## Main declarations

- `singleZeroLocal`, `singleZeroLocal_def`: the selected-zero residue contribution
  $\mathcal{L}_{\rho_0,X,\alpha}(s) = (\mathrm{Re}(s) - \frac{1}{2})\,
  \mathrm{Re}\!\left(H_{X,\alpha}(\rho_0 - s)/(\rho_0 - s)\right)$.
- `criticalLineProfile`, `criticalLineProfile_def`: the universal $\alpha$-independent leading
  critical-line profile $-\mathrm{Re}(\lambda)\,\mathrm{Re}(e^{-\lambda}/\lambda)$, together with
  its real-axis evaluations `criticalLineProfile_ofReal`, `criticalLineProfile_ofReal_pos`, and
  `criticalLineProfile_ofReal_lt_zero`.
- `gaussianPerronKernel_neg_div_log` and `singleZeroLocal_eq_exact`: exact algebraic evaluation
  at the scaled coordinate $s = \rho_0 + \lambda / \log X$.
- `singleZeroLocal_critical_eq`, `singleZeroLocal_critical_asymp`, and
  `tendstoUniformlyOn_singleZeroLocal_critical`: exact finite-$X$ critical-line profile and
  uniform $O_K(1 / \log X)$ convergence on compact subsets $K \subset \mathbb{C} \setminus \{0\}$.
- `inv_log_mul_singleZeroLocal_eq`, `inv_log_mul_singleZeroLocal_asymp`,
  `tendstoUniformlyOn_inv_log_mul_singleZeroLocal`, `offline_spike_limit_ofReal_ne_zero`,
  `tendsto_abs_singleZeroLocal_atTop_of_ne_half`, and
  `tendsto_abs_singleZeroLocal_ofReal_atTop_of_ne_half`: the $\log X$-scaled off-line limit and
  linear selected-zero spike when $\mathrm{Re}(\rho_0) \neq \frac{1}{2}$.
- `singleZeroLocal_critical_ofReal`, `singleZeroLocal_critical_ofReal_pos`,
  `singleZeroLocal_critical_ofReal_pos_lt_zero`, and
  `tendsto_singleZeroLocal_critical_ofReal_pos`: real-shift specialization of the finite-$X$
  critical-line selected-zero profile.

## Source correspondence

In `nRHD_8.tex`:

- Section 5 (`Single-Zero Profiles`), Definition (Single-zero local contribution):
  `singleZeroLocal`, `singleZeroLocal_def`
- Lemma, Eq. `\eqref{eq:exact-local}`:
  `gaussianPerronKernel_neg_div_log`, `singleZeroLocal_eq_exact`
- Theorem, Eqs. `\eqref{eq:central-profile-exact}` and
  `\eqref{eq:central-profile}`:
  `criticalLineProfile`, `singleZeroLocal_critical_eq`, `singleZeroLocal_critical_asymp`,
  `tendstoUniformlyOn_singleZeroLocal_critical`
- Theorem, Eqs. `\eqref{eq:offline-spike}` and
  `\eqref{eq:offline-spike-limit}`:
  `inv_log_mul_singleZeroLocal_eq`, `inv_log_mul_singleZeroLocal_asymp`,
  `tendstoUniformlyOn_inv_log_mul_singleZeroLocal`, `offline_spike_limit_ofReal_ne_zero`,
  `tendsto_abs_singleZeroLocal_atTop_of_ne_half`,
  `tendsto_abs_singleZeroLocal_ofReal_atTop_of_ne_half`
- Section 8 (real positive $\lambda$ evaluation of $\mathcal{L}_{\rho_0,X,\alpha}(s_\lambda)$):
  `singleZeroLocal_critical_ofReal`, `singleZeroLocal_critical_ofReal_pos`,
  `criticalLineProfile_ofReal`, `criticalLineProfile_ofReal_pos`,
  `singleZeroLocal_critical_ofReal_pos_lt_zero`, `tendsto_singleZeroLocal_critical_ofReal_pos`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_04316

section LocalProfiles

open Filter
open scoped Topology

/-! ### Definitions -/

/-- The single-zero local contribution to the Gaussian–Perron prime-force defect at $s \neq \rho_0$:
$$\mathcal{L}_{\rho_0,X,\alpha}(s)
  = \left(\mathrm{Re}(s) - \frac{1}{2}\right)
    \mathrm{Re}\!\left(\frac{H_{X,\alpha}(\rho_0 - s)}{\rho_0 - s}\right),$$
where $H_{X,\alpha}(z) = X^z \exp(\alpha^2 (\log X) z^2)$ is the Gaussian–Perron kernel. -/
noncomputable def singleZeroLocal (ρ₀ : ℂ) (X α : ℝ) (s : ℂ) : ℝ :=
  (s.re - 1 / 2) * (gaussianPerronKernel X α (ρ₀ - s) / (ρ₀ - s)).re

/-- Unfolding lemma for `singleZeroLocal`. -/
theorem singleZeroLocal_def (ρ₀ : ℂ) (X α : ℝ) (s : ℂ) :
    singleZeroLocal ρ₀ X α s =
      (s.re - 1 / 2) * (gaussianPerronKernel X α (ρ₀ - s) / (ρ₀ - s)).re := by
  rfl

/-- The universal $\alpha$-independent leading profile at a simple critical-line zero,
$$-\mathrm{Re}(\lambda)\,\mathrm{Re}\!\left(\frac{e^{-\lambda}}{\lambda}\right).$$ -/
noncomputable def criticalLineProfile (lam : ℂ) : ℝ :=
  -lam.re * (Complex.exp (-lam) / lam).re

/-- Unfolding lemma for `criticalLineProfile`. -/
theorem criticalLineProfile_def (lam : ℂ) :
    criticalLineProfile lam = -lam.re * (Complex.exp (-lam) / lam).re := by
  rfl

/-- Along the nonzero real axis $\lambda \in \mathbb{R} \setminus \{0\}$, the leading critical-line
profile simplifies to $-e^{-\lambda}$. -/
theorem criticalLineProfile_ofReal {lam : ℝ} (hlam : lam ≠ 0) :
    criticalLineProfile (lam : ℂ) = -Real.exp (-lam) := by
  rw [criticalLineProfile_def, Complex.ofReal_re]
  have hexp : Complex.exp (-(lam : ℂ)) / (lam : ℂ) = ((Real.exp (-lam) / lam : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_div]
  rw [hexp, Complex.ofReal_re, neg_mul, mul_div_cancel₀ _ hlam]

/-- For real positive $\lambda > 0$, the leading critical-line profile equals $-e^{-\lambda}$. -/
theorem criticalLineProfile_ofReal_pos {lam : ℝ} (hlam : 0 < lam) :
    criticalLineProfile (lam : ℂ) = -Real.exp (-lam) :=
  criticalLineProfile_ofReal hlam.ne'

/-- Along the nonzero real axis, the leading critical-line profile is strictly negative. -/
theorem criticalLineProfile_ofReal_lt_zero {lam : ℝ} (hlam : lam ≠ 0) :
    criticalLineProfile (lam : ℂ) < 0 := by
  rw [criticalLineProfile_ofReal hlam]
  exact neg_lt_zero.mpr (Real.exp_pos (-lam))

/-! ### Exact selected-zero evaluation -/

/-- Evaluation of the Gaussian–Perron smoothing kernel at the scaled argument $-\lambda / \log X$
for $X > 1$:
$$H_{X,\alpha}\!\left(-\frac{\lambda}{\log X}\right)
  = \exp\!\left(-\lambda + \frac{\alpha^2 \lambda^2}{\log X}\right).$$ -/
theorem gaussianPerronKernel_neg_div_log {X : ℝ} (hX : 1 < X) (α : ℝ) (lam : ℂ) :
    gaussianPerronKernel X α (-lam / (Real.log X : ℂ)) =
      Complex.exp (-lam + (α : ℂ) ^ 2 * lam ^ 2 / (Real.log X : ℂ)) := by
  have hX_pos : 0 < X := lt_trans zero_lt_one hX
  have hX_ne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
  have hY_pos : 0 < Real.log X := Real.log_pos hX
  have hY_ne : (Real.log X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY_pos.ne'
  rw [gaussianPerronKernel_def, Complex.cpow_def_of_ne_zero hX_ne,
    ← Complex.ofReal_log hX_pos.le, ← Complex.exp_add]
  congr 1
  field_simp [hY_ne]

/-- Exact algebraic evaluation of the single-zero local contribution at
$s = \rho_0 + \lambda / \log X$ for $X > 1$ and $\lambda \neq 0$:
$$\mathcal{L}_{\rho_0,X,\alpha}\!\left(\rho_0 + \frac{\lambda}{\log X}\right)
  = -\left(\mathrm{Re}(\rho_0) - \frac{1}{2} + \frac{\mathrm{Re}(\lambda)}{\log X}\right)
    (\log X)\,\mathrm{Re}\!\left(
      \frac{\exp(-\lambda + \alpha^2 \lambda^2 / \log X)}{\lambda}\right).$$ -/
theorem singleZeroLocal_eq_exact {X : ℝ} (hX : 1 < X) (α : ℝ) (ρ₀ : ℂ) {lam : ℂ}
    (hlam : lam ≠ 0) :
    singleZeroLocal ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ)) =
      -(ρ₀.re - 1 / 2 + lam.re / Real.log X) * Real.log X *
        (Complex.exp (-lam + (α : ℂ) ^ 2 * lam ^ 2 / (Real.log X : ℂ)) / lam).re := by
  have hY_pos : 0 < Real.log X := Real.log_pos hX
  have hY_ne : (Real.log X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY_pos.ne'
  rw [singleZeroLocal_def]
  have hdiff : ρ₀ - (ρ₀ + lam / (Real.log X : ℂ)) = -lam / (Real.log X : ℂ) := by ring
  rw [hdiff, gaussianPerronKernel_neg_div_log hX α lam]
  have hquot :
      Complex.exp (-lam + (α : ℂ) ^ 2 * lam ^ 2 / (Real.log X : ℂ)) /
          (-lam / (Real.log X : ℂ)) =
        -((Real.log X : ℂ) *
          (Complex.exp (-lam + (α : ℂ) ^ 2 * lam ^ 2 / (Real.log X : ℂ)) / lam)) := by
    field_simp [hlam, hY_ne]
  rw [hquot, Complex.neg_re, Complex.re_ofReal_mul, Complex.add_re, Complex.div_ofReal_re]
  ring

/-! ### Uniform compact-set estimates -/

/-- Any compact subset $K \subset \mathbb{C} \setminus \{0\}$ admits uniform positive lower and
upper bounds on the modulus $\|\lambda\|$ for $\lambda \in K$. -/
private lemma exists_norm_bounds_of_isCompact_notMem_zero {K : Set ℂ} (hK : IsCompact K)
    (hK0 : (0 : ℂ) ∉ K) :
    ∃ r > 0, ∃ R > 0, ∀ lam ∈ K, r ≤ ‖lam‖ ∧ ‖lam‖ ≤ R := by
  by_cases hne : K.Nonempty
  · obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨lam₀, hlam₀K, hmin⟩ := hK.exists_isMinOn hne continuous_norm.continuousOn
    have hlam₀_ne : lam₀ ≠ 0 := fun h ↦ hK0 (h ▸ hlam₀K)
    refine ⟨‖lam₀‖, norm_pos_iff.mpr hlam₀_ne, max R₀ 1,
      lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1), fun lam hlam ↦ ?_⟩
    refine ⟨hmin hlam, ?_⟩
    have hle : ‖lam‖ ≤ R₀ := by
      simpa [dist_zero_right] using Metric.mem_closedBall.mp (hR₀ hlam)
    exact le_trans hle (le_max_left R₀ 1)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨1, zero_lt_one, 1, zero_lt_one, fun _ h ↦ False.elim h⟩

/-- Norm bound on the Gaussian perturbation argument $\alpha^2 \lambda^2 / Y$. -/
private lemma norm_gaussian_shift_le {α Y R : ℝ} (hY : 0 < Y) {lam : ℂ} (hlam_hi : ‖lam‖ ≤ R) :
    ‖(α : ℂ) ^ 2 * lam ^ 2 / (Y : ℂ)‖ ≤ α ^ 2 * R ^ 2 / Y := by
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, abs_of_pos hY]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hlam_hi 2) (sq_nonneg α)) hY.le

/-- Uniform $O(1 / Y)$ control of the Gaussian perturbation
$\mathrm{Re}(\exp(-\lambda + \alpha^2 \lambda^2 / Y)/\lambda) - \mathrm{Re}(e^{-\lambda}/\lambda)$
on an annulus $r \le \|\lambda\| \le R$ once $Y \ge \max(1, \alpha^2 R^2)$. -/
private lemma abs_re_exp_perturbed_div_sub_le {α Y r R : ℝ} (hr : 0 < r)
    (hY : max 1 (α ^ 2 * R ^ 2) ≤ Y) {lam : ℂ} (hlam_lo : r ≤ ‖lam‖) (hlam_hi : ‖lam‖ ≤ R) :
    |(Complex.exp (-lam + (α : ℂ) ^ 2 * lam ^ 2 / (Y : ℂ)) / lam).re -
        (Complex.exp (-lam) / lam).re| ≤
      2 * α ^ 2 * R ^ 2 * Real.exp R / r / Y := by
  have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hY)
  have hαR_le : α ^ 2 * R ^ 2 ≤ Y := le_trans (le_max_right _ _) hY
  set w : ℂ := (α : ℂ) ^ 2 * lam ^ 2 / (Y : ℂ)
  have hw_bound : ‖w‖ ≤ α ^ 2 * R ^ 2 / Y := norm_gaussian_shift_le hY_pos hlam_hi
  have hw_le_one : ‖w‖ ≤ 1 := le_trans hw_bound ((div_le_one hY_pos).mpr hαR_le)
  have hexp_sub : ‖Complex.exp w - 1‖ ≤ 2 * (α ^ 2 * R ^ 2 / Y) :=
    le_trans (Complex.norm_exp_sub_one_le hw_le_one)
      (mul_le_mul_of_nonneg_left hw_bound (by norm_num))
  have hexp_lam : ‖Complex.exp (-lam) / lam‖ ≤ Real.exp R / r := by
    rw [norm_div, Complex.norm_exp, Complex.neg_re]
    have hre_le : -lam.re ≤ R :=
      le_trans (neg_le_abs lam.re) (le_trans (Complex.abs_re_le_norm lam) hlam_hi)
    exact div_le_div₀ (Real.exp_nonneg R) (Real.exp_le_exp.mpr hre_le) hr hlam_lo
  have hfac : Complex.exp (-lam + w) / lam - Complex.exp (-lam) / lam =
      (Complex.exp (-lam) / lam) * (Complex.exp w - 1) := by
    rw [Complex.exp_add]; ring
  rw [← Complex.sub_re, hfac]
  calc
    |((Complex.exp (-lam) / lam) * (Complex.exp w - 1)).re|
      ≤ ‖(Complex.exp (-lam) / lam) * (Complex.exp w - 1)‖ := Complex.abs_re_le_norm _
    _ = ‖Complex.exp (-lam) / lam‖ * ‖Complex.exp w - 1‖ := norm_mul _ _
    _ ≤ (Real.exp R / r) * (2 * (α ^ 2 * R ^ 2 / Y)) :=
      mul_le_mul hexp_lam hexp_sub (norm_nonneg _) (div_nonneg (Real.exp_nonneg R) hr.le)
    _ = 2 * α ^ 2 * R ^ 2 * Real.exp R / r / Y := by ring

/-- Uniform bound on $|\mathrm{Re}(\exp(-\lambda + \alpha^2 \lambda^2 / Y)/\lambda)|$ on an
annulus $r \le \|\lambda\| \le R$ once $Y \ge \max(1, \alpha^2 R^2)$. -/
private lemma abs_re_exp_perturbed_div_le {α Y r R : ℝ} (hr : 0 < r)
    (hY : max 1 (α ^ 2 * R ^ 2) ≤ Y) {lam : ℂ} (hlam_lo : r ≤ ‖lam‖) (hlam_hi : ‖lam‖ ≤ R) :
    |(Complex.exp (-lam + (α : ℂ) ^ 2 * lam ^ 2 / (Y : ℂ)) / lam).re| ≤
      Real.exp (R + 1) / r := by
  have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hY)
  have hαR_le : α ^ 2 * R ^ 2 ≤ Y := le_trans (le_max_right _ _) hY
  set w : ℂ := (α : ℂ) ^ 2 * lam ^ 2 / (Y : ℂ)
  have hw_le_one : ‖w‖ ≤ 1 :=
    le_trans (norm_gaussian_shift_le hY_pos hlam_hi) ((div_le_one hY_pos).mpr hαR_le)
  calc
    |(Complex.exp (-lam + w) / lam).re|
      ≤ ‖Complex.exp (-lam + w) / lam‖ := Complex.abs_re_le_norm _
    _ = Real.exp (-lam.re + w.re) / ‖lam‖ := by
      rw [norm_div, Complex.norm_exp, Complex.add_re, Complex.neg_re]
    _ ≤ Real.exp (R + 1) / r := by
      have hre1 : -lam.re ≤ R :=
        le_trans (neg_le_abs lam.re) (le_trans (Complex.abs_re_le_norm lam) hlam_hi)
      have hre2 : w.re ≤ 1 :=
        le_trans (le_abs_self w.re) (le_trans (Complex.abs_re_le_norm w) hw_le_one)
      exact div_le_div₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr (add_le_add hre1 hre2)) hr hlam_lo

/-- From $e^{Y_0} \le X$ with $Y_0 > 0$, deduce both $1 < X$ and $Y_0 \le \log X$. -/
private lemma one_lt_and_le_log_of_exp_le {Y₀ X : ℝ} (hY₀ : 0 < Y₀) (hX : Real.exp Y₀ ≤ X) :
    1 < X ∧ Y₀ ≤ Real.log X := by
  refine ⟨lt_of_lt_of_le (Real.one_lt_exp_iff.mpr hY₀) hX, ?_⟩
  have hlog := Real.log_le_log (Real.exp_pos Y₀) hX
  rwa [Real.log_exp] at hlog

/-- A uniform $O(1 / \log X)$ error bound on $K$ implies uniform convergence on $K$ as
$X \to \infty$. -/
private lemma tendstoUniformlyOn_of_abs_sub_le_div_log {K : Set ℂ} {F : ℝ → ℂ → ℝ} {f : ℂ → ℝ}
    (h : ∃ C > 0, ∃ Y₀ > 0, ∀ X : ℝ, Real.exp Y₀ ≤ X → ∀ lam ∈ K,
      |F X lam - f lam| ≤ C / Real.log X) :
    TendstoUniformlyOn F f atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases h with ⟨C, hC, Y₀, hY₀, hbound⟩
  rw [eventually_atTop]
  have hM_pos : 0 < max Y₀ (C / ε + 1) := lt_of_lt_of_le hY₀ (le_max_left _ _)
  refine ⟨Real.exp (max Y₀ (C / ε + 1)), fun X hX lam hlam ↦ ?_⟩
  have hY₀_le : Real.exp Y₀ ≤ X := le_trans (Real.exp_le_exp.mpr (le_max_left _ _)) hX
  obtain ⟨_, hlog_ge⟩ := one_lt_and_le_log_of_exp_le hM_pos hX
  have hlog_pos : 0 < Real.log X := lt_of_lt_of_le hM_pos hlog_ge
  have hC_div_lt : C / ε < Real.log X :=
    lt_of_lt_of_le (lt_add_one (C / ε)) (le_trans (le_max_right _ _) hlog_ge)
  have hdiv_lt : C / Real.log X < ε := by
    rw [div_lt_iff₀ hlog_pos]
    linarith [(div_lt_iff₀ hε).mp hC_div_lt]
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (hbound X hY₀_le lam hlam) hdiv_lt

/-! ### Universal bounded selected-zero profile at a critical-line zero -/

/-- Exact finite-$X$ selected-zero profile at a critical-line point $\mathrm{Re}(\rho_0) = 1/2$
for $X > 1$ and $\lambda \neq 0$:
$$\mathcal{L}_{\rho_0,X,\alpha}\!\left(\rho_0 + \frac{\lambda}{\log X}\right)
  = -\mathrm{Re}(\lambda)\,\mathrm{Re}\!\left(
      \frac{\exp(-\lambda + \alpha^2 \lambda^2 / \log X)}{\lambda}\right).$$ -/
theorem singleZeroLocal_critical_eq {X : ℝ} (hX : 1 < X) (α : ℝ) {ρ₀ : ℂ}
    (hρ₀ : ρ₀.re = 1 / 2) {lam : ℂ} (hlam : lam ≠ 0) :
    singleZeroLocal ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ)) =
      -lam.re *
        (Complex.exp (-lam + (α : ℂ) ^ 2 * lam ^ 2 / (Real.log X : ℂ)) / lam).re := by
  rw [singleZeroLocal_eq_exact hX α ρ₀ hlam, hρ₀]
  have hY_ne : Real.log X ≠ 0 := (Real.log_pos hX).ne'
  have hcoeff : -(1 / 2 - 1 / 2 + lam.re / Real.log X) * Real.log X = -lam.re := by
    field_simp [hY_ne]; ring
  rw [hcoeff]

/-- Uniform $O_K(1 / \log X)$ asymptotic approximation of the selected-zero contribution at a
critical-line point $\mathrm{Re}(\rho_0) = 1/2$ on any compact set
$K \subset \mathbb{C} \setminus \{0\}$:
$$\left|\mathcal{L}_{\rho_0,X,\alpha}\!\left(\rho_0 + \frac{\lambda}{\log X}\right)
  - \left(-\mathrm{Re}(\lambda)\,\mathrm{Re}\!\left(\frac{e^{-\lambda}}{\lambda}\right)\right)
  \right| \le \frac{C}{\log X}$$
for all $X \ge e^{Y_0}$ and $\lambda \in K$. The leading term is independent of $\alpha$. -/
theorem singleZeroLocal_critical_asymp {K : Set ℂ} (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K)
    (α : ℝ) {ρ₀ : ℂ} (hρ₀ : ρ₀.re = 1 / 2) :
    ∃ C > 0, ∃ Y₀ > 0, ∀ X : ℝ, Real.exp Y₀ ≤ X → ∀ lam ∈ K,
      |singleZeroLocal ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ)) -
        criticalLineProfile lam| ≤ C / Real.log X := by
  obtain ⟨r, hr, R, hR, hbounds⟩ := exists_norm_bounds_of_isCompact_notMem_zero hK hK0
  have hY₀_pos : 0 < max 1 (α ^ 2 * R ^ 2) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨(2 * α ^ 2 + 1) * R ^ 3 * Real.exp R / r, by positivity, max 1 (α ^ 2 * R ^ 2),
    hY₀_pos, fun X hX lam hlamK ↦ ?_⟩
  obtain ⟨hX_gt_one, hY_ge⟩ := one_lt_and_le_log_of_exp_le hY₀_pos hX
  have hY_pos : 0 < Real.log X := Real.log_pos hX_gt_one
  have hlam_ne : lam ≠ 0 := fun h ↦ hK0 (h ▸ hlamK)
  obtain ⟨hlam_lo, hlam_hi⟩ := hbounds lam hlamK
  rw [singleZeroLocal_critical_eq hX_gt_one α hρ₀ hlam_ne, criticalLineProfile_def]
  set P : ℝ := (Complex.exp (-lam + (α : ℂ) ^ 2 * lam ^ 2 / (Real.log X : ℂ)) / lam).re
  set Q : ℝ := (Complex.exp (-lam) / lam).re
  rw [show -lam.re * P - (-lam.re * Q) = -lam.re * (P - Q) by ring, abs_mul, abs_neg]
  have hre_le : |lam.re| ≤ R := le_trans (Complex.abs_re_le_norm lam) hlam_hi
  have hpert := abs_re_exp_perturbed_div_sub_le hr hY_ge hlam_lo hlam_hi
  calc
    |lam.re| * |P - Q| ≤ R * (2 * α ^ 2 * R ^ 2 * Real.exp R / r / Real.log X) :=
      mul_le_mul hre_le hpert (abs_nonneg _) hR.le
    _ = 2 * α ^ 2 * R ^ 3 * Real.exp R / r / Real.log X := by ring
    _ ≤ (2 * α ^ 2 + 1) * R ^ 3 * Real.exp R / r / Real.log X := by
      refine div_le_div_of_nonneg_right ?_ hY_pos.le
      have hadd : 0 ≤ R ^ 3 * Real.exp R / r := by positivity
      linarith [show (2 * α ^ 2 + 1) * R ^ 3 * Real.exp R / r =
        2 * α ^ 2 * R ^ 3 * Real.exp R / r + R ^ 3 * Real.exp R / r by ring]

/-- Uniform convergence of the critical-line selected-zero profile to the universal leading
profile `criticalLineProfile` on every compact subset $K \subset \mathbb{C} \setminus \{0\}$ as
$X \to \infty$. -/
theorem tendstoUniformlyOn_singleZeroLocal_critical {K : Set ℂ} (hK : IsCompact K)
    (hK0 : (0 : ℂ) ∉ K) (α : ℝ) {ρ₀ : ℂ} (hρ₀ : ρ₀.re = 1 / 2) :
    TendstoUniformlyOn
      (fun X lam ↦ singleZeroLocal ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ)))
      criticalLineProfile atTop K :=
  tendstoUniformlyOn_of_abs_sub_le_div_log (singleZeroLocal_critical_asymp hK hK0 α hρ₀)

/-! ### Linear selected-zero spike at an off-line zero -/

/-- Exact $\log X$-scaled evaluation of the single-zero local contribution for $X > 1$ and
$\lambda \neq 0$:
$$\frac{1}{\log X}\mathcal{L}_{\rho_0,X,\alpha}\!\left(\rho_0 + \frac{\lambda}{\log X}\right)
  = -\left(\mathrm{Re}(\rho_0) - \frac{1}{2} + \frac{\mathrm{Re}(\lambda)}{\log X}\right)
    \mathrm{Re}\!\left(
      \frac{\exp(-\lambda + \alpha^2 \lambda^2 / \log X)}{\lambda}\right).$$ -/
theorem inv_log_mul_singleZeroLocal_eq {X : ℝ} (hX : 1 < X) (α : ℝ) (ρ₀ : ℂ) {lam : ℂ}
    (hlam : lam ≠ 0) :
    (Real.log X)⁻¹ * singleZeroLocal ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ)) =
      -(ρ₀.re - 1 / 2 + lam.re / Real.log X) *
        (Complex.exp (-lam + (α : ℂ) ^ 2 * lam ^ 2 / (Real.log X : ℂ)) / lam).re := by
  rw [singleZeroLocal_eq_exact hX α ρ₀ hlam]
  have hY_ne : Real.log X ≠ 0 := (Real.log_pos hX).ne'
  field_simp [hY_ne]

/-- Uniform $O_K(1 / \log X)$ asymptotic approximation for the $\log X$-scaled single-zero local
contribution on any compact set $K \subset \mathbb{C} \setminus \{0\}$. -/
theorem inv_log_mul_singleZeroLocal_asymp {K : Set ℂ} (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K)
    (α : ℝ) (ρ₀ : ℂ) :
    ∃ C > 0, ∃ Y₀ > 0, ∀ X : ℝ, Real.exp Y₀ ≤ X → ∀ lam ∈ K,
      |(Real.log X)⁻¹ * singleZeroLocal ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ)) -
        (-(ρ₀.re - 1 / 2) * (Complex.exp (-lam) / lam).re)| ≤ C / Real.log X := by
  obtain ⟨r, hr, R, hR, hbounds⟩ := exists_norm_bounds_of_isCompact_notMem_zero hK hK0
  have hY₀_pos : 0 < max 1 (α ^ 2 * R ^ 2) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set C : ℝ := (|ρ₀.re - 1 / 2| * (2 * α ^ 2 * R ^ 2 * Real.exp R) + R * Real.exp (R + 1)) / r
  refine ⟨C, ?_, max 1 (α ^ 2 * R ^ 2), hY₀_pos, fun X hX lam hlamK ↦ ?_⟩
  · have hterm1 : 0 ≤ |ρ₀.re - 1 / 2| * (2 * α ^ 2 * R ^ 2 * Real.exp R) := by positivity
    exact div_pos (add_pos_of_nonneg_of_pos hterm1 (mul_pos hR (Real.exp_pos _))) hr
  · obtain ⟨hX_gt_one, hY_ge⟩ := one_lt_and_le_log_of_exp_le hY₀_pos hX
    have hY_pos : 0 < Real.log X := Real.log_pos hX_gt_one
    have hlam_ne : lam ≠ 0 := fun h ↦ hK0 (h ▸ hlamK)
    obtain ⟨hlam_lo, hlam_hi⟩ := hbounds lam hlamK
    rw [inv_log_mul_singleZeroLocal_eq hX_gt_one α ρ₀ hlam_ne]
    set P : ℝ := (Complex.exp (-lam + (α : ℂ) ^ 2 * lam ^ 2 / (Real.log X : ℂ)) / lam).re
    set Q : ℝ := (Complex.exp (-lam) / lam).re
    rw [show -(ρ₀.re - 1 / 2 + lam.re / Real.log X) * P - (-(ρ₀.re - 1 / 2) * Q) =
      -(ρ₀.re - 1 / 2) * (P - Q) + -(lam.re / Real.log X) * P by ring]
    have hpert := abs_re_exp_perturbed_div_sub_le hr hY_ge hlam_lo hlam_hi
    have hP_le := abs_re_exp_perturbed_div_le hr hY_ge hlam_lo hlam_hi
    have hre_le : |lam.re| ≤ R := le_trans (Complex.abs_re_le_norm lam) hlam_hi
    have hpart1 : |-(ρ₀.re - 1 / 2) * (P - Q)| ≤
        |ρ₀.re - 1 / 2| * (2 * α ^ 2 * R ^ 2 * Real.exp R / r / Real.log X) := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left hpert (abs_nonneg _)
    have hpart2 : |-(lam.re / Real.log X) * P| ≤ (R / Real.log X) * (Real.exp (R + 1) / r) := by
      rw [abs_mul, abs_neg, abs_div, abs_of_pos hY_pos]
      exact mul_le_mul (div_le_div_of_nonneg_right hre_le hY_pos.le) hP_le
        (abs_nonneg P) (div_nonneg hR.le hY_pos.le)
    calc
      |-(ρ₀.re - 1 / 2) * (P - Q) + -(lam.re / Real.log X) * P|
        ≤ |-(ρ₀.re - 1 / 2) * (P - Q)| + |-(lam.re / Real.log X) * P| := abs_add_le _ _
      _ ≤ |ρ₀.re - 1 / 2| * (2 * α ^ 2 * R ^ 2 * Real.exp R / r / Real.log X) +
            (R / Real.log X) * (Real.exp (R + 1) / r) := add_le_add hpart1 hpart2
      _ = C / Real.log X := by simp only [C]; ring

/-- Uniform convergence of the $\log X$-scaled single-zero local contribution
$(\log X)^{-1}\mathcal{L}_{\rho_0,X,\alpha}(\rho_0 + \lambda / \log X)$ to
$-(\mathrm{Re}(\rho_0) - 1/2)\,\mathrm{Re}(e^{-\lambda}/\lambda)$ on every compact set
$K \subset \mathbb{C} \setminus \{0\}$ as $X \to \infty$. -/
theorem tendstoUniformlyOn_inv_log_mul_singleZeroLocal {K : Set ℂ} (hK : IsCompact K)
    (hK0 : (0 : ℂ) ∉ K) (α : ℝ) (ρ₀ : ℂ) :
    TendstoUniformlyOn
      (fun X lam ↦ (Real.log X)⁻¹ * singleZeroLocal ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ)))
      (fun lam ↦ -(ρ₀.re - 1 / 2) * (Complex.exp (-lam) / lam).re)
      atTop K :=
  tendstoUniformlyOn_of_abs_sub_le_div_log (inv_log_mul_singleZeroLocal_asymp hK hK0 α ρ₀)

/-- For an off-line point $\mathrm{Re}(\rho_0) \neq 1/2$ and any nonzero real shift $\lambda$,
the limiting off-line amplitude $-(\mathrm{Re}(\rho_0) - 1/2)\,\mathrm{Re}(e^{-\lambda}/\lambda)$
is nonzero. -/
theorem offline_spike_limit_ofReal_ne_zero {ρ₀ : ℂ} (hρ₀ : ρ₀.re ≠ 1 / 2) {lam : ℝ}
    (hlam : lam ≠ 0) :
    -(ρ₀.re - 1 / 2) * (Complex.exp (-(lam : ℂ)) / (lam : ℂ)).re ≠ 0 := by
  have hexp : Complex.exp (-(lam : ℂ)) / (lam : ℂ) = ((Real.exp (-lam) / lam : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_div]
  rw [hexp, Complex.ofReal_re]
  exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hρ₀))
    (div_ne_zero (Real.exp_pos (-lam)).ne' hlam)

/-- Linear growth of the isolated off-line selected-zero contribution: whenever
$\mathrm{Re}(\rho_0) \neq 1/2$ and $\mathrm{Re}(e^{-\lambda}/\lambda) \neq 0$,
$|\mathcal{L}_{\rho_0,X,\alpha}(\rho_0 + \lambda / \log X)| \to \infty$ as $X \to \infty$. -/
theorem tendsto_abs_singleZeroLocal_atTop_of_ne_half (α : ℝ) {ρ₀ : ℂ} (hρ₀ : ρ₀.re ≠ 1 / 2)
    {lam : ℂ} (hre : (Complex.exp (-lam) / lam).re ≠ 0) :
    Tendsto (fun X : ℝ ↦ |singleZeroLocal ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ))|) atTop atTop := by
  have hlam : lam ≠ 0 := by
    intro h
    apply hre
    simp [h]
  have hK0 : (0 : ℂ) ∉ ({lam} : Set ℂ) := by
    simpa [Set.mem_singleton_iff] using hlam.symm
  have hunif := tendstoUniformlyOn_inv_log_mul_singleZeroLocal isCompact_singleton hK0 α ρ₀
  have hpt : Tendsto
      (fun X : ℝ ↦ (Real.log X)⁻¹ * singleZeroLocal ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ)))
      atTop (𝓝 (-(ρ₀.re - 1 / 2) * (Complex.exp (-lam) / lam).re)) :=
    hunif.tendsto_at (Set.mem_singleton lam)
  have habs : Tendsto
      (fun X : ℝ ↦ |(Real.log X)⁻¹ * singleZeroLocal ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ))|)
      atTop (𝓝 (|-(ρ₀.re - 1 / 2) * (Complex.exp (-lam) / lam).re|)) :=
    (continuous_abs.continuousAt.tendsto).comp hpt
  have hlim_pos : 0 < |-(ρ₀.re - 1 / 2) * (Complex.exp (-lam) / lam).re| :=
    abs_pos.mpr (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hρ₀)) hre)
  have hmul : Tendsto
      (fun X : ℝ ↦ Real.log X *
        |(Real.log X)⁻¹ * singleZeroLocal ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ))|)
      atTop atTop :=
    Filter.Tendsto.atTop_mul_pos hlim_pos Real.tendsto_log_atTop habs
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  have hY_pos : 0 < Real.log X := Real.log_pos hX
  rw [abs_mul, abs_of_pos (inv_pos.mpr hY_pos), ← mul_assoc, mul_inv_cancel₀ hY_pos.ne', one_mul]

/-- For an off-line point $\mathrm{Re}(\rho_0) \neq 1/2$ and any real shift $\lambda > 0$,
$|\mathcal{L}_{\rho_0,X,\alpha}(\rho_0 + \lambda / \log X)| \to \infty$ as $X \to \infty$. -/
theorem tendsto_abs_singleZeroLocal_ofReal_atTop_of_ne_half (α : ℝ) {ρ₀ : ℂ}
    (hρ₀ : ρ₀.re ≠ 1 / 2) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun X : ℝ ↦ |singleZeroLocal ρ₀ X α (ρ₀ + (lam : ℂ) / (Real.log X : ℂ))|)
      atTop atTop := by
  have hre : (Complex.exp (-(lam : ℂ)) / (lam : ℂ)).re ≠ 0 := by
    have hexp : Complex.exp (-(lam : ℂ)) / (lam : ℂ) = ((Real.exp (-lam) / lam : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_div]
    rw [hexp, Complex.ofReal_re]
    exact div_ne_zero (Real.exp_pos (-lam)).ne' hlam.ne'
  exact tendsto_abs_singleZeroLocal_atTop_of_ne_half α hρ₀ hre

/-! ### Real-shift evaluation at a critical-line zero -/

/-- Exact evaluation of the critical-line selected-zero profile along the nonzero real axis
$\lambda \in \mathbb{R} \setminus \{0\}$ for $X > 1$:
$$\mathcal{L}_{\rho_0,X,\alpha}\!\left(\rho_0 + \frac{\lambda}{\log X}\right)
  = -\exp\!\left(-\lambda + \frac{\alpha^2 \lambda^2}{\log X}\right).$$ -/
theorem singleZeroLocal_critical_ofReal {X : ℝ} (hX : 1 < X) (α : ℝ) {ρ₀ : ℂ}
    (hρ₀ : ρ₀.re = 1 / 2) {lam : ℝ} (hlam : lam ≠ 0) :
    singleZeroLocal ρ₀ X α (ρ₀ + (lam : ℂ) / (Real.log X : ℂ)) =
      -Real.exp (-lam + α ^ 2 * lam ^ 2 / Real.log X) := by
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  rw [singleZeroLocal_critical_eq hX α hρ₀ hlamC, Complex.ofReal_re]
  have harg : -(lam : ℂ) + (α : ℂ) ^ 2 * (lam : ℂ) ^ 2 / (Real.log X : ℂ) =
      ((-lam + α ^ 2 * lam ^ 2 / Real.log X : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [harg, ← Complex.ofReal_exp, ← Complex.ofReal_div, Complex.ofReal_re,
    neg_mul, mul_div_cancel₀ _ hlam]

/-- Exact finite-$X$ selected-zero prediction at a critical-line point $\mathrm{Re}(\rho_0) = 1/2$
for real positive shift $\lambda > 0$ and $X > 1$:
$$\mathcal{L}_{\rho_0,X,\alpha}\!\left(\rho_0 + \frac{\lambda}{\log X}\right)
  = -\exp\!\left(-\lambda + \frac{\alpha^2 \lambda^2}{\log X}\right).$$ -/
theorem singleZeroLocal_critical_ofReal_pos {X : ℝ} (hX : 1 < X) (α : ℝ) {ρ₀ : ℂ}
    (hρ₀ : ρ₀.re = 1 / 2) {lam : ℝ} (hlam : 0 < lam) :
    singleZeroLocal ρ₀ X α (ρ₀ + (lam : ℂ) / (Real.log X : ℂ)) =
      -Real.exp (-lam + α ^ 2 * lam ^ 2 / Real.log X) :=
  singleZeroLocal_critical_ofReal hX α hρ₀ hlam.ne'

/-- For $X > 1$, $\mathrm{Re}(\rho_0) = 1/2$, and real $\lambda > 0$, the finite-$X$ critical-line
selected-zero profile is strictly negative. -/
theorem singleZeroLocal_critical_ofReal_pos_lt_zero {X : ℝ} (hX : 1 < X) (α : ℝ) {ρ₀ : ℂ}
    (hρ₀ : ρ₀.re = 1 / 2) {lam : ℝ} (hlam : 0 < lam) :
    singleZeroLocal ρ₀ X α (ρ₀ + (lam : ℂ) / (Real.log X : ℂ)) < 0 := by
  rw [singleZeroLocal_critical_ofReal_pos hX α hρ₀ hlam]
  exact neg_lt_zero.mpr (Real.exp_pos _)

/-- For $\mathrm{Re}(\rho_0) = 1/2$ and real $\lambda > 0$, the finite-$X$ critical-line
selected-zero profile converges to $-e^{-\lambda}$ as $X \to \infty$. -/
theorem tendsto_singleZeroLocal_critical_ofReal_pos (α : ℝ) {ρ₀ : ℂ} (hρ₀ : ρ₀.re = 1 / 2)
    {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun X : ℝ ↦ singleZeroLocal ρ₀ X α (ρ₀ + (lam : ℂ) / (Real.log X : ℂ)))
      atTop (𝓝 (-Real.exp (-lam))) := by
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hK0 : (0 : ℂ) ∉ ({(lam : ℂ)} : Set ℂ) := by
    simpa [Set.mem_singleton_iff] using hlamC.symm
  have hunif := tendstoUniformlyOn_singleZeroLocal_critical isCompact_singleton hK0 α hρ₀
  have hpt := hunif.tendsto_at (Set.mem_singleton (lam : ℂ))
  rwa [criticalLineProfile_ofReal_pos hlam] at hpt

end LocalProfiles

end Papers.arxiv_2607_04316
