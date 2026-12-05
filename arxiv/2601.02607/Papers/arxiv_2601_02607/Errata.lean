module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisio Juvenal Muchave, Pedro Henrique
   Silva Coutinho, Tiago Roux Oliveira, Miroslav Krstić, "Extremum Seeking Control for Wave-PDE
   Actuation with Distributed Effects", arXiv:2601.02607v1, https://arxiv.org/abs/2601.02607.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02607.Backstepping
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Errata Counterexamples for `arXiv:2601.02607v1`

Formal verification under standard Lean axioms of concrete counterexamples demonstrating the
mathematical discrepancies in Muchave, Coutinho, Oliveira, and Krstić (`arXiv:2601.02607v1`),
*Extremum Seeking Control for Wave-PDE Actuation with Distributed Effects*:

1. **Lyapunov cross-term weight and boundary dissipation (`\eqref{eq:64}`, `\eqref{eq:V1dot}`)**:
   In Lemma 2 (`\label{Lema:2}`, lines 647–656), differentiating $E(t)$ with weight $(y - 2)$
   along $\partial_{tt} w = \partial_{yy} w$, $\partial_y w(0, t) = c_0 \partial_t w(0, t)$, and
   $w(D, t) = 0$ yields $+\frac{\delta}{2}(D - 2)\,\partial_x w(D, t)^2 > 0$ at $y = D$ for all
   $D > 2$ (rather than $-\frac{\delta}{2}\,\partial_x w(D, t)^2$) and
   $-[c_0 - \delta(1 + c_0^2)]\,\partial_t w(0, t)^2$ at $y = 0$ (with $1 + c_0^2$ rather than
   $1 - c_0^2$). Replacing $(y - 2)$ by $(y - 2D)$ restores non-positivity for all $D > 0$.
2. **Sign of $D\hat{\theta}(t)$ in the kernel IBP identity (Section 3.3, line 854)**:
   For $g(y) = \frac{D^2 - y^2}{2}$, $g'(D) = -D$, so double integration by parts gives
   $\int_0^D g(y)\,\partial_t u(y, t)\,dy = +D\hat{\theta}(t) - \Theta(t) + a\sin(\omega t)$
   rather than $-D\hat{\theta}(t) - \Theta(t) + a\sin(\omega t)$.
3. **Theorem 1 periodic-orbit derivative bound (`\eqref{vasco}`), inside-filter resonance
   (`\eqref{filteredcontrolreal2026}`/`\eqref{eq:23_2}`), and boundary equilibrium scaling
   (`\eqref{eq:output1}`)**:
   - **3A**: Along $\omega_m = \frac{(2m + 1)\pi}{2D} \to +\infty$ (`oddHalfPiFreq`), every $C^2$
     $\Pi_m$-periodic wave solution satisfies $\int_0^{\Pi_m} U(t)\cos(3\omega_m t)\,dt =
     \int_0^{\Pi_m} U(t)\sin(3\omega_m t)\,dt = 0$, whereas the third harmonic of $K\hat{G}(t)$
     drives the boundary filter with amplitude $-\frac{1}{8}KHa > 0$, refuting `\eqref{vasco}` for
     both the repaired $+D\hat{\theta}$ and literal $-D\hat{\theta}$ filter equations.
   - **3B**: Since $\Theta(t) = \int_0^D \alpha(y, t)\,dy$, the constant boundary equilibrium at
     $\vartheta = 0$ is $\Theta^\ast / D$ rather than $\Theta^\ast$ when $D \neq 1$,
     $\Theta^\ast \neq 0$.
4. **Zero-order Dirichlet trace compatibility in Lemma 2 (`\label{Lema:2}`, line 505)**:
   On $\mathbb{R} \times H^1(0, 1) \times L^2(0, 1)$ with admissible parameters $D = 1$,
   $c_0 = \frac{1}{2}$, $\overline{K} = -1$, initial data $(\vartheta_0, u_0, v_0) = (0, 1, 0)$
   has trace $u_0(1) = 1$ whereas $U(0) = -\frac{1}{2} \neq 1$, precluding any continuous
   trajectory on $[0, \infty)$ satisfying $u(1, t) = U(t)$ for $t > 0$.

## Main declarations

- `Papers.arxiv_2601_02607.paperBoundaryTermD_pos_of_gt_two`,
  `Papers.arxiv_2601_02607.paperLyapunovEnergy_counterexample_D4`: `\eqref{eq:64}`,
  `\eqref{eq:V1dot}` counterexamples at $D = 4 > 2$.
- `Papers.arxiv_2601_02607.ibp_kernel_counterexample_eq_854`: `\eqref{eq:854}` counterexample.
- `Papers.arxiv_2601_02607.oddHalfPiFreq`,
  `Papers.arxiv_2601_02607.isNonResonantFreq_oddHalfPiFreq`,
  `Papers.arxiv_2601_02607.periodic_wave_boundary_third_harmonic_orthogonality`,
  `Papers.arxiv_2601_02607.not_periodic_vasco_at_oddHalfPiFreq`: refutation of `\eqref{vasco}`.
- `Papers.arxiv_2601_02607.theta_sub_thetaStar_div_D_eq`,
  `Papers.arxiv_2601_02607.boundary_equilibrium_offset_counterexample_D2`,
  `Papers.arxiv_2601_02607.abs_theta_sub_two_ge_half_of_actuation_D2`: `\eqref{eq:output1}`
  boundary scaling identity and $D = 2, \Theta^\ast = 2$ counterexample.
- `Papers.arxiv_2601_02607.lemma2_incompatibility_counterexample_D1`: Lemma 2 zero-order
  Dirichlet trace compatibility counterexample in $H^1(0, 1) \times L^2(0, 1)$.

## Source correspondence

- `SCL_two_column_template.tex` (`arXiv:2601.02607v1`):
  Lemma 2 (`\label{Lema:2}`, line 505; `\eqref{eq:64}`, `\eqref{eq:V1dot}`, lines 647–656),
  Section 3.3 (line 854, `\eqref{filteredcontrolreal2026}`, `\eqref{eq:20_2}`–`\eqref{eq:23_2}`),
  and Theorem 1 (`\label{teor}`, `\eqref{vasco}`, `\eqref{eq:output1}`, lines 932–946).

## Formalization Notes

Documents and formally refutes the compiled discrepancies above; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_02607

open MeasureTheory Set Filter Topology
open scoped Interval

noncomputable section

/-! ### Discrepancy 1: Lyapunov Cross-Term Weight `(y - 2)` vs `(y - 2D)` (`\eqref{eq:64}`) -/

/-- Wave-PDE energy candidate $E(t)$ as written in `\eqref{eq:64}` with weight $(y - 2)$. -/
@[expose] def paperLyapunovEnergy (D δ : ℝ) (wx wt : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ y in (0 : ℝ)..D, (wx y) ^ 2) +
    (1 / 2 : ℝ) * (∫ y in (0 : ℝ)..D, (wt y) ^ 2) +
    δ * ∫ y in (0 : ℝ)..D, (y - 2) * wx y * wt y

theorem paperLyapunovEnergy_def (D δ : ℝ) (wx wt : ℝ → ℝ) :
    paperLyapunovEnergy D δ wx wt =
      (1 / 2 : ℝ) * (∫ y in (0 : ℝ)..D, (wx y) ^ 2) +
        (1 / 2 : ℝ) * (∫ y in (0 : ℝ)..D, (wt y) ^ 2) +
        δ * ∫ y in (0 : ℝ)..D, (y - 2) * wx y * wt y := rfl

@[simp, grind =] theorem paperLyapunovEnergy_apply (D δ : ℝ) (wx wt : ℝ → ℝ) :
    paperLyapunovEnergy D δ wx wt =
      (1 / 2 : ℝ) * (∫ y in (0 : ℝ)..D, (wx y) ^ 2) +
        (1 / 2 : ℝ) * (∫ y in (0 : ℝ)..D, (wt y) ^ 2) +
        δ * ∫ y in (0 : ℝ)..D, (y - 2) * wx y * wt y := rfl

/-- Repaired wave-PDE energy $E_{\mathrm{rep}}(t)$ using the domain-scaled weight $(y - 2D)$. -/
@[expose] def repairedLyapunovEnergy (D δ : ℝ) (wx wt : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ y in (0 : ℝ)..D, (wx y) ^ 2) +
    (1 / 2 : ℝ) * (∫ y in (0 : ℝ)..D, (wt y) ^ 2) +
    δ * ∫ y in (0 : ℝ)..D, (y - 2 * D) * wx y * wt y

theorem repairedLyapunovEnergy_def (D δ : ℝ) (wx wt : ℝ → ℝ) :
    repairedLyapunovEnergy D δ wx wt =
      (1 / 2 : ℝ) * (∫ y in (0 : ℝ)..D, (wx y) ^ 2) +
        (1 / 2 : ℝ) * (∫ y in (0 : ℝ)..D, (wt y) ^ 2) +
        δ * ∫ y in (0 : ℝ)..D, (y - 2 * D) * wx y * wt y := rfl

@[simp, grind =] theorem repairedLyapunovEnergy_apply (D δ : ℝ) (wx wt : ℝ → ℝ) :
    repairedLyapunovEnergy D δ wx wt =
      (1 / 2 : ℝ) * (∫ y in (0 : ℝ)..D, (wx y) ^ 2) +
        (1 / 2 : ℝ) * (∫ y in (0 : ℝ)..D, (wt y) ^ 2) +
        δ * ∫ y in (0 : ℝ)..D, (y - 2 * D) * wx y * wt y := rfl

/-- Claimed $y = D$ term $-\frac{\delta}{2}\,\partial_x w(D, t)^2$ in `\eqref{eq:V1dot}`. -/
@[expose] def paperBoundaryTermD (δ wxD : ℝ) : ℝ := -(δ / 2) * wxD ^ 2
theorem paperBoundaryTermD_def (δ wxD : ℝ) : paperBoundaryTermD δ wxD = -(δ / 2) * wxD ^ 2 := rfl
@[simp, grind =] theorem paperBoundaryTermD_apply (δ wxD : ℝ) :
    paperBoundaryTermD δ wxD = -(δ / 2) * wxD ^ 2 := rfl

/-- Exact $y = D$ term $\frac{\delta}{2}(D - 2)\,\partial_x w(D, t)^2$ from `\eqref{eq:64}`. -/
@[expose] def exactBoundaryTermD (D δ wxD : ℝ) : ℝ := (δ / 2) * (D - 2) * wxD ^ 2
theorem exactBoundaryTermD_def (D δ wxD : ℝ) :
    exactBoundaryTermD D δ wxD = (δ / 2) * (D - 2) * wxD ^ 2 := rfl
@[simp, grind =] theorem exactBoundaryTermD_apply (D δ wxD : ℝ) :
    exactBoundaryTermD D δ wxD = (δ / 2) * (D - 2) * wxD ^ 2 := rfl

/-- Repaired $y = D$ term $-\frac{\delta D}{2}\,\partial_x w(D, t)^2$ for $(y - 2D)$. -/
@[expose] def repairedBoundaryTermD (D δ wxD : ℝ) : ℝ := -(δ * D / 2) * wxD ^ 2
theorem repairedBoundaryTermD_def (D δ wxD : ℝ) :
    repairedBoundaryTermD D δ wxD = -(δ * D / 2) * wxD ^ 2 := rfl
@[simp, grind =] theorem repairedBoundaryTermD_apply (D δ wxD : ℝ) :
    repairedBoundaryTermD D δ wxD = -(δ * D / 2) * wxD ^ 2 := rfl

/-- Claimed $y = 0$ term $-[c_0 - \delta(1 - c_0^2)]\,\partial_t w(0, t)^2$ (`\eqref{eq:V1dot}`). -/
@[expose] def paperBoundaryTermZero (c₀ δ wt0 : ℝ) : ℝ := -(c₀ - δ * (1 - c₀ ^ 2)) * wt0 ^ 2
theorem paperBoundaryTermZero_def (c₀ δ wt0 : ℝ) :
    paperBoundaryTermZero c₀ δ wt0 = -(c₀ - δ * (1 - c₀ ^ 2)) * wt0 ^ 2 := rfl
@[simp, grind =] theorem paperBoundaryTermZero_apply (c₀ δ wt0 : ℝ) :
    paperBoundaryTermZero c₀ δ wt0 = -(c₀ - δ * (1 - c₀ ^ 2)) * wt0 ^ 2 := rfl

/-- Exact $y = 0$ term $-[c_0 - \delta(1 + c_0^2)]\,\partial_t w(0, t)^2$ (`\eqref{eq:64}`). -/
@[expose] def exactBoundaryTermZero (c₀ δ wt0 : ℝ) : ℝ := -(c₀ - δ * (1 + c₀ ^ 2)) * wt0 ^ 2
theorem exactBoundaryTermZero_def (c₀ δ wt0 : ℝ) :
    exactBoundaryTermZero c₀ δ wt0 = -(c₀ - δ * (1 + c₀ ^ 2)) * wt0 ^ 2 := rfl
@[simp, grind =] theorem exactBoundaryTermZero_apply (c₀ δ wt0 : ℝ) :
    exactBoundaryTermZero c₀ δ wt0 = -(c₀ - δ * (1 + c₀ ^ 2)) * wt0 ^ 2 := rfl

/-- Repaired $y = 0$ term $-[c_0 - \delta D(1 + c_0^2)]\,\partial_t w(0, t)^2$ for $(y - 2D)$. -/
@[expose] def repairedBoundaryTermZero (D c₀ δ wt0 : ℝ) : ℝ :=
  -(c₀ - δ * D * (1 + c₀ ^ 2)) * wt0 ^ 2
theorem repairedBoundaryTermZero_def (D c₀ δ wt0 : ℝ) :
    repairedBoundaryTermZero D c₀ δ wt0 = -(c₀ - δ * D * (1 + c₀ ^ 2)) * wt0 ^ 2 := rfl
@[simp, grind =] theorem repairedBoundaryTermZero_apply (D c₀ δ wt0 : ℝ) :
    repairedBoundaryTermZero D c₀ δ wt0 = -(c₀ - δ * D * (1 + c₀ ^ 2)) * wt0 ^ 2 := rfl

/-- **Counterexample 1a (`\eqref{eq:64}` and `\eqref{eq:V1dot}` at $D = 4 > 2$)**:
For $D = 4 > 2$ and any $\delta > 0$, evaluating the exact $y = D$ boundary dissipation rate from
`\eqref{eq:64}` at $\partial_x w(4, t) = 1$ gives $(\delta / 2)(4 - 2) \cdot 1^2 = +\delta > 0$,
directly contradicting the claimed negative term $-(\delta / 2) \cdot 1^2 < 0$ in
`\eqref{eq:V1dot}`. -/
theorem paperBoundaryTermD_pos_of_gt_two {δ : ℝ} (hδ : 0 < δ) :
    exactBoundaryTermD 4 δ 1 = δ ∧ 0 < exactBoundaryTermD 4 δ 1 ∧
      paperBoundaryTermD δ 1 < 0 := by
  rw [exactBoundaryTermD_apply, paperBoundaryTermD_apply]
  refine ⟨by ring, ?_, by linarith⟩
  calc
    (0 : ℝ) < δ := hδ
    _ = (δ / 2) * (4 - 2) * 1 ^ 2 := by ring

/-- General sign reversal at $y = D$ for every $D > 2$, $\delta > 0$, and
$\partial_x w(D, t) \neq 0$, contrasted with the strictly negative repaired rate
$-\frac{\delta D}{2}\partial_x w(D, t)^2$. -/
theorem exactBoundaryTermD_pos_of_two_lt {D δ wxD : ℝ} (hD : 2 < D) (hδ : 0 < δ)
    (hw : wxD ≠ 0) :
    0 < exactBoundaryTermD D δ wxD ∧ repairedBoundaryTermD D δ wxD < 0 := by
  rw [exactBoundaryTermD_apply, repairedBoundaryTermD_apply]
  have hD2 : 0 < D - 2 := by linarith
  have hD0 : 0 < D := by linarith
  have hw2 : 0 < wxD ^ 2 := sq_pos_of_ne_zero hw
  refine ⟨mul_pos (mul_pos (half_pos hδ) hD2) hw2, ?_⟩
  have hpos : 0 < (δ * D / 2) * wxD ^ 2 :=
    mul_pos (half_pos (mul_pos hδ hD0)) hw2
  linarith

/-- Exact algebraic discrepancy at $y = 0$: the true boundary contribution from `\eqref{eq:64}`
exceeds the paper's claimed `paperBoundaryTermZero` in `\eqref{eq:V1dot}` by
$2\delta c_0^2\,\partial_t w(0, t)^2$. -/
theorem exactBoundaryTermZero_sub_paperBoundaryTermZero (c₀ δ wt0 : ℝ) :
    exactBoundaryTermZero c₀ δ wt0 - paperBoundaryTermZero c₀ δ wt0 =
      2 * δ * c₀ ^ 2 * wt0 ^ 2 := by
  rw [exactBoundaryTermZero_apply, paperBoundaryTermZero_apply]
  ring

/-- With the repaired cross-term weight $(y - 2D)$, both boundary dissipation terms at $y = D$
and $y = 0$ are non-positive for every $D > 0$ and every
$0 < \delta \le \frac{c_0}{D(1 + c_0^2)}$. -/
theorem repairedBoundaryTerms_nonpos {D c₀ δ : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    (hδ_le : δ ≤ c₀ / (D * (1 + c₀ ^ 2))) (wxD wt0 : ℝ) :
    repairedBoundaryTermD D δ wxD ≤ 0 ∧ repairedBoundaryTermZero D c₀ δ wt0 ≤ 0 := by
  rw [repairedBoundaryTermD_apply, repairedBoundaryTermZero_apply]
  have h1c : 0 < D * (1 + c₀ ^ 2) := mul_pos hD (by positivity)
  have hδc : δ * D * (1 + c₀ ^ 2) ≤ c₀ := by
    have hmul : δ * (D * (1 + c₀ ^ 2)) ≤ c₀ := (le_div_iff₀ h1c).mp hδ_le
    linarith [show δ * D * (1 + c₀ ^ 2) = δ * (D * (1 + c₀ ^ 2)) by ring]
  refine ⟨?_, ?_⟩
  · have hnonneg : 0 ≤ (δ * D / 2) * wxD ^ 2 := by positivity
    linarith
  · have hcoeff : 0 ≤ c₀ - δ * D * (1 + c₀ ^ 2) := sub_nonneg.mpr hδc
    have hnonneg : 0 ≤ (c₀ - δ * D * (1 + c₀ ^ 2)) * wt0 ^ 2 := mul_nonneg hcoeff (sq_nonneg wt0)
    linarith

/-- **Counterexample 1b (Explicit `[0, 4]` profile for `\eqref{eq:64}` and `\eqref{eq:V1dot}`)**:
On $[0, 4]$ with $D = 4$, $\delta = 1$, $w(y) = y - 4$ (satisfying $w(4) = 0$ and
$\partial_y w(y) = 1$), $w_x(y) = 1$, and $w_t(y) = -2$:
1. $\int_0^4 (y - 2)\,w_x(y)\,w_t(y)\,dy = 0$, so $E(t) = 10 > 0$;
2. the exact $y = 4$ boundary dissipation rate has the destabilizing sign $+\delta = 1 > 0$
   (and $+\delta > 0$ for every $\delta > 0$);
3. with the repaired weight $(y - 2D) = (y - 8)$, the $y = 4$ boundary rate is
   $-(\delta \cdot 4 / 2) = -2\delta < 0$. -/
theorem paperLyapunovEnergy_counterexample_D4 :
    let w : ℝ → ℝ := fun y ↦ y - 4
    let wx : ℝ → ℝ := fun _ ↦ 1
    let wt : ℝ → ℝ := fun _ ↦ -2
    w 4 = 0 ∧
      (∀ y : ℝ, deriv w y = 1) ∧
      (∫ y in (0 : ℝ)..4, (y - 2) * wx y * wt y) = 0 ∧
      paperLyapunovEnergy 4 1 wx wt = 10 ∧
      (∀ {δ : ℝ}, 0 < δ →
        exactBoundaryTermD 4 δ (deriv w 4) = δ ∧
          0 < exactBoundaryTermD 4 δ (deriv w 4) ∧
          repairedBoundaryTermD 4 δ (deriv w 4) = -(δ * 4 / 2) ∧
          repairedBoundaryTermD 4 δ (deriv w 4) < 0) := by
  dsimp only
  have hderiv : ∀ y : ℝ, deriv (fun z : ℝ ↦ z - 4) y = 1 := fun y ↦ by simp
  have hint_cross : (∫ y in (0 : ℝ)..4, (y - 2) * (1 : ℝ) * (-2 : ℝ)) = 0 := by
    have hcongr : (∫ y in (0 : ℝ)..4, (y - 2) * (1 : ℝ) * (-2 : ℝ)) =
        ∫ y in (0 : ℝ)..4, ((-2 : ℝ) * y + 4) :=
      intervalIntegral.integral_congr fun y _ ↦ by ring
    rw [hcongr, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 4)
      (Continuous.intervalIntegrable (by fun_prop) 0 4),
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]; norm_num
  have hint_one : (∫ y in (0 : ℝ)..4, ((1 : ℝ) ^ 2)) = 4 := by
    rw [intervalIntegral.integral_const]; norm_num
  have hint_four : (∫ y in (0 : ℝ)..4, ((-2 : ℝ) ^ 2)) = 16 := by
    rw [intervalIntegral.integral_const]; norm_num
  refine ⟨by norm_num, hderiv, hint_cross, ?_, ?_⟩
  · rw [paperLyapunovEnergy_apply, hint_one, hint_four, hint_cross]; norm_num
  · intro δ hδ
    rw [hderiv 4, exactBoundaryTermD_apply, repairedBoundaryTermD_apply]
    refine ⟨by ring, ?_, by ring, by linarith⟩
    calc (0 : ℝ) < δ := hδ
      _ = (δ / 2) * (4 - 2) * 1 ^ 2 := by ring

/-! ### Discrepancy 2: Sign of `D θ̂(t)` in the Distributed IBP Identity (Section 3.3, line 854) -/

/-- Polynomial integration-by-parts kernel $g(y) = \frac{D^2 - y^2}{2}$ used in Section 3.3. -/
@[expose] def ibpKernelG (D y : ℝ) : ℝ := (D ^ 2 - y ^ 2) / 2
theorem ibpKernelG_def (D : ℝ) : ibpKernelG D = fun y ↦ (D ^ 2 - y ^ 2) / 2 := rfl
@[simp, grind =] theorem ibpKernelG_apply (D y : ℝ) :
    ibpKernelG D y = (D ^ 2 - y ^ 2) / 2 := rfl

theorem hasDerivAt_ibpKernelG (D y : ℝ) : HasDerivAt (ibpKernelG D) (-y) y := by
  rw [ibpKernelG_def]
  have hy2 : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by simpa using (hasDerivAt_pow 2 y)
  exact ((hy2.const_sub (D ^ 2)).div_const (2 : ℝ)).congr_deriv (by ring)

theorem deriv_ibpKernelG (D y : ℝ) : deriv (ibpKernelG D) y = -y :=
  (hasDerivAt_ibpKernelG D y).deriv

/-- **Counterexample 2 (Section 3.3, line 854)**:
On $[0, 1]$ with $D = 1$, $\bar{\alpha}(y) = \frac{1}{2}y^2$, $\hat{\theta} = \frac{1}{2}$,
$\Theta = \frac{1}{6}$, and $a = 0$:
1. $\partial_y\bar{\alpha}(0) = 0$, $\bar{\alpha}(1) = \frac{1}{2} = \hat{\theta}$, and
   $\partial_{yy}\bar{\alpha}(y) = 1 = \partial_t u(y)$;
2. $\int_0^1 \bar{\alpha}(y)\,dy = \frac{1}{6} = \Theta - a\sin(\omega t)$;
3. $\int_0^1 g(y)\,\partial_{yy}\bar{\alpha}(y)\,dy = \frac{1}{3}$, which equals
   $+D\hat{\theta} - \Theta + a\sin(\omega t) = 1 \cdot \frac{1}{2} - \frac{1}{6} + 0 = \frac{1}{3}$
   and strictly differs from the paper's claimed
   $-D\hat{\theta} - \Theta + a\sin(\omega t) = -\frac{2}{3}$. -/
theorem ibp_kernel_counterexample_eq_854 :
    let αBar : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * y ^ 2
    let D : ℝ := 1
    let θHat : ℝ := 1 / 2
    let Θ : ℝ := 1 / 6
    let a : ℝ := 0
    deriv αBar 0 = 0 ∧ αBar D = θHat ∧
      (∀ y : ℝ, deriv (fun z ↦ deriv αBar z) y = 1) ∧
      (∫ y in (0 : ℝ)..D, αBar y) = Θ - a ∧
      (∫ y in (0 : ℝ)..D, ibpKernelG D y * 1) = 1 / 3 ∧
      (∫ y in (0 : ℝ)..D, ibpKernelG D y * 1) = D * θHat - Θ + a ∧
      (∫ y in (0 : ℝ)..D, ibpKernelG D y * 1) ≠ -(D * θHat) - Θ + a := by
  dsimp only
  have hderiv1 : ∀ y : ℝ, deriv (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) y = y := fun y ↦ by
    have hp : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by simpa using (hasDerivAt_pow 2 y)
    exact ((hp.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)).deriv
  have hderiv2 : ∀ y : ℝ, deriv (fun z ↦ deriv (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) z) y = 1 :=
    fun y ↦ by
      rw [show (fun z ↦ deriv (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) z) = fun z : ℝ ↦ z from
        funext hderiv1]
      exact (hasDerivAt_id y).deriv
  have hint_α : (∫ y in (0 : ℝ)..1, (1 / 2 : ℝ) * y ^ 2) = 1 / 6 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num
  have hint_g : (∫ y in (0 : ℝ)..1, ibpKernelG 1 y * 1) = 1 / 3 := by
    have hcongr : (∫ y in (0 : ℝ)..1, ibpKernelG 1 y * 1) =
        ∫ y in (0 : ℝ)..1, ((1 / 2 : ℝ) + (-1 / 2 : ℝ) * y ^ 2) :=
      intervalIntegral.integral_congr fun y _ ↦ by rw [ibpKernelG_apply]; ring
    rw [hcongr, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]; norm_num
  refine ⟨by rw [hderiv1 0], by norm_num, hderiv2, ?_, hint_g, ?_, ?_⟩
  · rw [hint_α]; norm_num
  · rw [hint_g]; norm_num
  · rw [hint_g]; norm_num

/-! ### Discrepancy 3A: Periodic-Orbit Derivative Norm and Inside-Filter Resonance -/

/-- Odd half-integer multiple frequency sequence $\omega_m = \frac{(2m + 1)\pi}{2D}$. -/
@[expose] def oddHalfPiFreq (D : ℝ) (m : ℕ) : ℝ := (2 * (m : ℝ) + 1) * Real.pi / (2 * D)

theorem oddHalfPiFreq_def (D : ℝ) :
    oddHalfPiFreq D = fun m : ℕ ↦ (2 * (m : ℝ) + 1) * Real.pi / (2 * D) := rfl

@[simp, grind =] theorem oddHalfPiFreq_apply (D : ℝ) (m : ℕ) :
    oddHalfPiFreq D m = (2 * (m : ℝ) + 1) * Real.pi / (2 * D) := rfl

/-- Positivity of `oddHalfPiFreq D m` for $D > 0$. -/
theorem oddHalfPiFreq_pos {D : ℝ} (hD : 0 < D) (m : ℕ) : 0 < oddHalfPiFreq D m := by
  rw [oddHalfPiFreq_apply]; exact div_pos (mul_pos (by positivity) Real.pi_pos) (by linarith)

private theorem oddHalfPiFreq_mul_D {D : ℝ} (hD : D ≠ 0) (m : ℕ) :
    oddHalfPiFreq D m * D = Real.pi / 2 + (m : ℝ) * Real.pi := by
  rw [oddHalfPiFreq_apply]; field_simp [hD]; ring

/-- Vanishing cosine $\cos(\omega_m D) = 0$ along `oddHalfPiFreq`. -/
theorem cos_oddHalfPiFreq_mul_D {D : ℝ} (hD : 0 < D) (m : ℕ) :
    Real.cos (oddHalfPiFreq D m * D) = 0 := by
  rw [oddHalfPiFreq_mul_D hD.ne' m, Real.cos_add, Real.cos_pi_div_two, Real.sin_nat_mul_pi]; ring

/-- Every `oddHalfPiFreq D m` satisfies the probing non-resonance condition for $D > 0$. -/
theorem isNonResonantFreq_oddHalfPiFreq {D : ℝ} (hD : 0 < D) (m : ℕ) :
    IsNonResonantFreq D (oddHalfPiFreq D m) := by
  rw [isNonResonantFreq_iff_sin_ne_zero hD (oddHalfPiFreq_pos hD m)]; intro hsin
  have h1 := Real.sin_sq_add_cos_sq (oddHalfPiFreq D m * D)
  rw [hsin, cos_oddHalfPiFreq_mul_D hD m] at h1; norm_num at h1

/-- Divergence $\omega_m \to +\infty$ as $m \to \infty$ for $D > 0$. -/
theorem tendsto_oddHalfPiFreq_atTop {D : ℝ} (hD : 0 < D) :
    Tendsto (oddHalfPiFreq D) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro b; obtain ⟨m, hm⟩ := exists_nat_gt (b * D / Real.pi)
  refine ⟨m, fun n hmn ↦ ?_⟩
  have hmn_cast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  have hlt : b * D < (m : ℝ) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hm
  rw [oddHalfPiFreq_apply, le_div_iff₀ (by linarith : (0 : ℝ) < 2 * D)]; nlinarith [Real.pi_pos]

/-- Vanishing cotangent $\cot(\omega_m D) = 0$ along `oddHalfPiFreq`. -/
theorem cot_oddHalfPiFreq_mul_D {D : ℝ} (hD : 0 < D) (m : ℕ) :
    Real.cot (oddHalfPiFreq D m * D) = 0 := by
  rw [Real.cot_eq_cos_div_sin, cos_oddHalfPiFreq_mul_D hD m, zero_div]

/-- Identically zero boundary probing signal $S(t) = 0$ along `oddHalfPiFreq`. -/
theorem perturbationSignal_oddHalfPiFreq {D : ℝ} (hD : 0 < D) (a : ℝ) (m : ℕ) (t : ℝ) :
    perturbationSignal D a (oddHalfPiFreq D m) t = 0 := by
  rw [perturbationSignal_apply, cos_oddHalfPiFreq_mul_D hD m]; ring

/-- Vanishing third-harmonic cosine $\cos(3\omega_m D) = 0$ along `oddHalfPiFreq`. -/
theorem cos_three_mul_oddHalfPiFreq_mul_D {D : ℝ} (hD : 0 < D) (m : ℕ) :
    Real.cos (3 * oddHalfPiFreq D m * D) = 0 := by
  have h3 : 3 * oddHalfPiFreq D m * D = Real.pi / 2 + ((3 * m + 1 : ℕ) : ℝ) * Real.pi := by
    rw [mul_assoc, oddHalfPiFreq_mul_D hD.ne' m, Nat.cast_add, Nat.cast_mul]; ring
  rw [h3, Real.cos_add, Real.cos_pi_div_two, Real.sin_nat_mul_pi]; ring

/-- Unit magnitude $|\sin(3\omega_m D)| = 1$ along `oddHalfPiFreq`. -/
theorem abs_sin_three_mul_oddHalfPiFreq_mul_D {D : ℝ} (hD : 0 < D) (m : ℕ) :
    |Real.sin (3 * oddHalfPiFreq D m * D)| = 1 := by
  have h1 := Real.sin_sq_add_cos_sq (3 * oddHalfPiFreq D m * D)
  rw [cos_three_mul_oddHalfPiFreq_mul_D hD m] at h1
  nlinarith [abs_nonneg (Real.sin (3 * oddHalfPiFreq D m * D)),
    sq_abs (Real.sin (3 * oddHalfPiFreq D m * D))]

private theorem periodic_deriv_of_periodic {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T) :
    Function.Periodic (deriv f) T := fun t ↦ by
  simpa using (deriv_comp_add_const f T t).symm.trans (congrArg (fun g ↦ deriv g t) (funext hf))

private theorem contDiff_dt_of_contDiff_succ {n : ℕ∞} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ deriv (fun s ↦ f (p.1, s)) p.2) := by
  have hEq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ f (p.1, s)) p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ f p (0, 1) := funext fun p ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 hp).deriv
  rw [hEq]; exact (hf.fderiv_right le_rfl).clm_apply contDiff_const

private theorem contDiff_dx_of_contDiff_succ {n : ℕ∞} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ deriv (fun z ↦ f (z, p.2)) p.1) := by
  have hEq : (fun p : ℝ × ℝ ↦ deriv (fun z ↦ f (z, p.2)) p.1) =
      fun p : ℝ × ℝ ↦ fderiv ℝ f p (1, 0) := funext fun p ↦ by
    have hp : HasDerivAt (fun z : ℝ ↦ (z, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 hp).deriv
  rw [hEq]; exact (hf.fderiv_right le_rfl).clm_apply contDiff_const

private theorem hasDerivAt_spatial_integral {D : ℝ} {v : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ}
    (hv : ContDiff ℝ 1 (Function.uncurry v)) (hψ : ContDiff ℝ 1 ψ) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..D, v x s * ψ x)
      (∫ x in (0 : ℝ)..D, deriv (fun s ↦ v x s) t * ψ x) t := by
  let g : ℝ → ℝ → ℝ := fun s x ↦ v x s * ψ x
  have hg : ContDiff ℝ 1 (Function.uncurry g) := by
    have hfun : Function.uncurry g = fun p : ℝ × ℝ ↦ Function.uncurry v (p.2, p.1) * ψ p.2 := rfl
    rw [hfun]; exact (hv.comp (contDiff_snd.prodMk contDiff_fst)).mul (hψ.comp contDiff_snd)
  have hInt := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := g) (x₀ := t) (u := univ) Filter.univ_mem (a := 0) (b := D) hg.contDiffOn).hasDerivAt
  have hFderivInt : IntervalIntegrable (fun x ↦ fderiv ℝ (fun s ↦ g s x) t) volume 0 D := by
    have heq : (fun x ↦ fderiv ℝ (fun s ↦ g s x) t) =
        fun x ↦ (fderiv ℝ (Function.uncurry g) (t, x)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
      refine funext fun x ↦ ?_
      have hpair : HasFDerivAt (fun s : ℝ ↦ (s, x)) (ContinuousLinearMap.inl ℝ ℝ ℝ) t :=
        (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
      exact ((hg.differentiable (by decide) (t, x)).hasFDerivAt.comp t hpair).fderiv
    rw [heq]
    exact (((hg.fderiv_right (m := 0) le_rfl).continuous.comp
      ((continuous_const (y := t)).prodMk continuous_id)).clm_comp
      continuous_const).intervalIntegrable 0 D
  have hpt : ∀ x, (fderiv ℝ (fun s ↦ g s x) t) 1 = deriv (fun s ↦ v x s) t * ψ x := fun x ↦ by
    have hd : HasDerivAt (fun s ↦ v x s) (deriv (fun s ↦ v x s) t) t :=
      (((hv.differentiable (by decide)).comp
        ((differentiable_const x).prodMk differentiable_id)).differentiableAt).hasDerivAt
    have hgd : (fderiv ℝ (fun s ↦ g s x) t) 1 = deriv (fun s ↦ g s x) t :=
      (((hg.differentiable (by decide)).comp
        (differentiable_id.prodMk (differentiable_const x))).differentiableAt
        ).hasFDerivAt.hasDerivAt.deriv.symm
    exact hgd.trans (hd.mul_const (ψ x)).deriv
  have hEval : (∫ x in (0 : ℝ)..D, fderiv ℝ (fun s ↦ g s x) t) 1 =
      ∫ x in (0 : ℝ)..D, deriv (fun s ↦ v x s) t * ψ x := by
    simp only [intervalIntegral, sub_apply, ContinuousLinearMap.integral_apply hFderivInt.1,
      ContinuousLinearMap.integral_apply hFderivInt.2, hpt]
  rwa [hEval] at hInt

private theorem spatial_third_harmonic_ode {D : ℝ} (hD : 0 < D) (m : ℕ)
    {ϑ U : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hSys : IsDistributedErrorSystem D ϑ u U)
    (huSmooth : ContDiff ℝ 2 (Function.uncurry u)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in (0 : ℝ)..D,
        deriv (fun s ↦ deriv (fun r ↦ u x r) s) t * Real.cos (3 * oddHalfPiFreq D m * x)) +
      9 * oddHalfPiFreq D m ^ 2 *
        (∫ x in (0 : ℝ)..D, u x t * Real.cos (3 * oddHalfPiFreq D m * x)) =
      3 * oddHalfPiFreq D m * Real.sin (3 * oddHalfPiFreq D m * D) * U t := by
  set ω := oddHalfPiFreq D m
  have huIcc : [[(0 : ℝ), D]] = Icc (0 : ℝ) D := uIcc_of_le hD.le
  have huxx0 : ContDiff ℝ 0 (fun p : ℝ × ℝ ↦ deriv (fun z ↦ deriv (fun w ↦ u w p.2) z) p.1) :=
    contDiff_dx_of_contDiff_succ (n := 0) (contDiff_dx_of_contDiff_succ (n := 1) huSmooth)
  have hutt0 : ContDiff ℝ 0 (fun p : ℝ × ℝ ↦ deriv (fun s ↦ deriv (fun r ↦ u p.1 r) s) p.2) :=
    contDiff_dt_of_contDiff_succ (n := 0) (contDiff_dt_of_contDiff_succ (n := 1) huSmooth)
  let W : ℝ → ℝ := fun x ↦
    deriv (fun z ↦ u z t) x * Real.cos (3 * ω * x) + 3 * ω * u x t * Real.sin (3 * ω * x)
  let W' : ℝ → ℝ := fun x ↦
    (deriv (fun z ↦ deriv (fun w ↦ u w t) z) x + 9 * ω ^ 2 * u x t) * Real.cos (3 * ω * x)
  have hWDeriv : ∀ x ∈ [[(0 : ℝ), D]], HasDerivAt W (W' x) x := fun x hx ↦ by
    have hdu : HasDerivAt (fun z ↦ u z t) (deriv (fun z ↦ u z t) x) x :=
      (((huSmooth.differentiable (by decide)).comp
        (differentiable_id.prodMk (differentiable_const t))).differentiableAt).hasDerivAt
    have hdcos : HasDerivAt (fun z ↦ Real.cos (3 * ω * z)) (-Real.sin (3 * ω * x) * (3 * ω)) x :=
      (Real.hasDerivAt_cos (3 * ω * x)).comp x (hasDerivAt_const_mul (3 * ω))
    have hdsin : HasDerivAt (fun z ↦ Real.sin (3 * ω * z)) (Real.cos (3 * ω * x) * (3 * ω)) x :=
      (Real.hasDerivAt_sin (3 * ω * x)).comp x (hasDerivAt_const_mul (3 * ω))
    exact (((hSys.hasDeriv_xx x (huIcc ▸ hx) t ht).mul hdcos).add
      ((hdu.const_mul (3 * ω)).mul hdsin)).congr_deriv (by ring)
  have huxxCont : Continuous (fun x ↦ deriv (fun z ↦ deriv (fun w ↦ u w t) z) x) :=
    huxx0.continuous.comp (continuous_id.prodMk continuous_const)
  have huttCont : Continuous (fun x ↦ deriv (fun s ↦ deriv (fun r ↦ u x r) s) t) :=
    hutt0.continuous.comp (continuous_id.prodMk continuous_const)
  have huCont : Continuous (fun x ↦ u x t) :=
    huSmooth.continuous.comp (continuous_id.prodMk continuous_const)
  have hcCont : Continuous (fun x : ℝ ↦ Real.cos (3 * ω * x)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hWDeriv
    (((huxxCont.add (continuous_const.mul huCont)).mul hcCont).intervalIntegrable 0 D)
  have hcosD : Real.cos (3 * ω * D) = 0 := cos_three_mul_oddHalfPiFreq_mul_D hD m
  rw [show W D = 3 * ω * Real.sin (3 * ω * D) * U t by
      simp only [W, hcosD, hSys.dirichlet_D t ht]; ring,
    show W 0 = 0 by simp only [W, hSys.neumann_zero t ht, mul_zero, Real.sin_zero, zero_mul,
      add_zero], sub_zero] at hftc
  have hWaveCongr : ∫ x in (0 : ℝ)..D, W' x = ∫ x in (0 : ℝ)..D,
      (deriv (fun s ↦ deriv (fun r ↦ u x r) s) t * Real.cos (3 * ω * x) +
        9 * ω ^ 2 * (u x t * Real.cos (3 * ω * x))) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      simp only [W', ← hSys.wave_eq x (huIcc ▸ hx) t ht]; ring
  have hi1 : IntervalIntegrable
      (fun x ↦ deriv (fun s ↦ deriv (fun r ↦ u x r) s) t * Real.cos (3 * ω * x)) volume 0 D :=
    (huttCont.mul hcCont).intervalIntegrable 0 D
  have hi2 : IntervalIntegrable
      (fun x ↦ 9 * ω ^ 2 * (u x t * Real.cos (3 * ω * x))) volume 0 D :=
    (continuous_const.mul (huCont.mul hcCont)).intervalIntegrable 0 D
  rw [hWaveCongr, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul] at hftc
  exact hftc

/-- **Wave third-harmonic boundary orthogonality**: for any $C^2$ $\Pi_m$-periodic wave solution
at $\omega_m = \frac{(2m + 1)\pi}{2D}$, the boundary input $U(t) = u(D, t)$ is orthogonal to both
$\cos(3\omega_m t)$ and $\sin(3\omega_m t)$ over one period $[0, \Pi_m]$. -/
theorem periodic_wave_boundary_third_harmonic_orthogonality {D : ℝ} (hD : 0 < D) (m : ℕ)
    {ϑ U : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hSys : IsDistributedErrorSystem D ϑ u U)
    (huSmooth : ContDiff ℝ 2 (Function.uncurry u))
    (huPer : ∀ x ∈ Icc (0 : ℝ) D,
      Function.Periodic (u x) (ODE.ditherPeriod (oddHalfPiFreq D m))) :
    let ω := oddHalfPiFreq D m
    let T := ODE.ditherPeriod ω
    (∫ t in (0 : ℝ)..T, U t * Real.cos (3 * ω * t) = 0) ∧
      (∫ t in (0 : ℝ)..T, U t * Real.sin (3 * ω * t) = 0) := by
  intro ω T
  have hω : 0 < ω := oddHalfPiFreq_pos hD m
  have hT : 0 < T := ODE.ditherPeriod_pos hω
  have huIccD : [[(0 : ℝ), D]] = Icc (0 : ℝ) D := uIcc_of_le hD.le
  have huIccT : [[(0 : ℝ), T]] = Icc (0 : ℝ) T := uIcc_of_le hT.le
  let F : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..D, u x t * Real.cos (3 * ω * x)
  let F₁ : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..D, deriv (fun s ↦ u x s) t * Real.cos (3 * ω * x)
  let F₂ : ℝ → ℝ := fun t ↦
    ∫ x in (0 : ℝ)..D, deriv (fun s ↦ deriv (fun r ↦ u x r) s) t * Real.cos (3 * ω * x)
  have hut1 : ContDiff ℝ 1 (Function.uncurry fun x t ↦ deriv (fun s ↦ u x s) t) :=
    contDiff_dt_of_contDiff_succ (n := 1) huSmooth
  have hutt0 : ContDiff ℝ 0
      (Function.uncurry fun x t ↦ deriv (fun s ↦ deriv (fun r ↦ u x r) s) t) :=
    contDiff_dt_of_contDiff_succ (n := 0) hut1
  have hFDeriv : ∀ t, HasDerivAt F (F₁ t) t :=
    hasDerivAt_spatial_integral (huSmooth.of_le (by decide)) (by fun_prop)
  have hF₁Deriv : ∀ t, HasDerivAt F₁ (F₂ t) t := hasDerivAt_spatial_integral hut1 (by fun_prop)
  have hFCont : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (hFDeriv t).continuousAt
  have hF₂Cont : Continuous F₂ := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t x ↦ deriv (fun s ↦ deriv (fun r ↦ u x r) s) t * Real.cos (3 * ω * x)) ?_ 0 D
    have hfun : (Function.uncurry fun t x ↦
        deriv (fun s ↦ deriv (fun r ↦ u x r) s) t * Real.cos (3 * ω * x)) =
        fun p : ℝ × ℝ ↦ (Function.uncurry fun x t ↦
          deriv (fun s ↦ deriv (fun r ↦ u x r) s) t) (p.2, p.1) * Real.cos (3 * ω * p.2) := by
      ext ⟨t, x⟩; simp
    rw [hfun]
    exact (hutt0.continuous.comp (continuous_snd.prodMk continuous_fst)).mul (by fun_prop)
  have hFT : F T = F 0 := intervalIntegral.integral_congr fun x hx ↦ by
    have hp := huPer x (huIccD ▸ hx) 0; rw [zero_add] at hp; rw [hp]
  have hF₁T : F₁ T = F₁ 0 := intervalIntegral.integral_congr fun x hx ↦ by
    have hp := periodic_deriv_of_periodic (huPer x (huIccD ▸ hx)) 0
    rw [zero_add] at hp; change deriv (u x) T * _ = deriv (u x) 0 * _; rw [hp]
  have h3ωT : 3 * ω * T = 0 + (3 : ℕ) * (2 * Real.pi) := by
    have hm := ODE.mul_ditherPeriod hω.ne'; push_cast; linarith
  have hsinT : Real.sin (3 * ω * T) = 0 := by rw [h3ωT, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  have hcosT : Real.cos (3 * ω * T) = 1 := by rw [h3ωT, Real.cos_add_nat_mul_two_pi, Real.cos_zero]
  have hsinD_ne : 3 * ω * Real.sin (3 * ω * D) ≠ 0 :=
    mul_ne_zero (by positivity) fun hzero ↦ by
      have habs := abs_sin_three_mul_oddHalfPiFreq_mul_D hD m
      change |Real.sin (3 * ω * D)| = 1 at habs; rw [hzero, abs_zero] at habs; norm_num at habs
  have hWronskian : ∀ (φ φ' : ℝ → ℝ), Continuous φ → (∀ t, HasDerivAt φ (φ' t) t) →
      (∀ t, HasDerivAt φ' (-9 * ω ^ 2 * φ t) t) → φ T = φ 0 → φ' T = φ' 0 →
      ∫ t in (0 : ℝ)..T, U t * φ t = 0 := by
    intro φ φ' hφCont hφ hφ' hφT hφ'T
    let Wt : ℝ → ℝ := fun t ↦ F₁ t * φ t - F t * φ' t
    let Wt' : ℝ → ℝ := fun t ↦ (F₂ t + 9 * ω ^ 2 * F t) * φ t
    have hWtDeriv : ∀ t ∈ [[(0 : ℝ), T]], HasDerivAt Wt (Wt' t) t := fun t _ ↦
      (((hF₁Deriv t).mul (hφ t)).sub ((hFDeriv t).mul (hφ' t))).congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hWtDeriv
      (((hF₂Cont.add (continuous_const.mul hFCont)).mul hφCont).intervalIntegrable 0 T)
    have hsub : Wt T - Wt 0 = 0 := by simp only [Wt, hFT, hF₁T, hφT, hφ'T, sub_self]
    rw [hsub] at hftc
    have hCongr : ∫ t in (0 : ℝ)..T, Wt' t =
        (3 * ω * Real.sin (3 * ω * D)) * ∫ t in (0 : ℝ)..T, U t * φ t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have hode : F₂ t + 9 * ω ^ 2 * F t = 3 * ω * Real.sin (3 * ω * D) * U t :=
        spatial_third_harmonic_ode hD m hSys huSmooth (huIccT ▸ ht).1
      simp only [Wt', hode]; ring
    rw [hCongr] at hftc; exact (mul_eq_zero.mp hftc).resolve_left hsinD_ne
  exact ⟨hWronskian (fun t ↦ Real.cos (3 * ω * t)) (fun t ↦ -3 * ω * Real.sin (3 * ω * t))
      (by fun_prop) (fun t ↦ ((Real.hasDerivAt_cos (3 * ω * t)).comp t
        (hasDerivAt_const_mul (3 * ω))).congr_deriv (by ring))
      (fun t ↦ (((Real.hasDerivAt_sin (3 * ω * t)).comp t
        (hasDerivAt_const_mul (3 * ω))).const_mul (-3 * ω)).congr_deriv (by ring))
      (by simp [hcosT]) (by simp [hsinT]),
    hWronskian (fun t ↦ Real.sin (3 * ω * t)) (fun t ↦ 3 * ω * Real.cos (3 * ω * t))
      (by fun_prop) (fun t ↦ ((Real.hasDerivAt_sin (3 * ω * t)).comp t
        (hasDerivAt_const_mul (3 * ω))).congr_deriv (by ring))
      (fun t ↦ (((Real.hasDerivAt_cos (3 * ω * t)).comp t
        (hasDerivAt_const_mul (3 * ω))).const_mul (3 * ω)).congr_deriv (by ring))
      (by simp [hsinT]) (by simp [hcosT])⟩

private theorem filter_target_third_harmonic_zero {D c : ℝ} (hD : 0 < D) (hc : 0 < c) (m : ℕ)
    {ϑ U V : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hSys : IsDistributedErrorSystem D ϑ u U)
    (huSmooth : ContDiff ℝ 2 (Function.uncurry u))
    (huPer : ∀ x ∈ Icc (0 : ℝ) D,
      Function.Periodic (u x) (ODE.ditherPeriod (oddHalfPiFreq D m)))
    (hFilter : ∀ t ≥ 0, HasDerivAt U (-c * U t + c * V t) t) :
    let ω := oddHalfPiFreq D m
    let T := ODE.ditherPeriod ω
    IntervalIntegrable (fun t ↦ V t * Real.sin (3 * ω * t)) volume 0 T ∧
      ∫ t in (0 : ℝ)..T, V t * Real.sin (3 * ω * t) = 0 := by
  intro ω T
  have hω : 0 < ω := oddHalfPiFreq_pos hD m
  have hT : 0 < T := ODE.ditherPeriod_pos hω
  have huIccT : [[(0 : ℝ), T]] = Icc (0 : ℝ) T := uIcc_of_le hT.le
  have hut1 : ContDiff ℝ 1 (Function.uncurry fun x t ↦ deriv (fun s ↦ u x s) t) :=
    contDiff_dt_of_contDiff_succ (n := 1) huSmooth
  have huDCont : Continuous (fun t ↦ u D t) :=
    huSmooth.continuous.comp ((continuous_const (y := D)).prodMk continuous_id)
  have hduDCont : Continuous (fun t ↦ deriv (u D) t) :=
    hut1.continuous.comp ((continuous_const (y := D)).prodMk continuous_id)
  have hsCont : Continuous (fun t : ℝ ↦ Real.sin (3 * ω * t)) := by fun_prop
  have hcCont : Continuous (fun t : ℝ ↦ Real.cos (3 * ω * t)) := by fun_prop
  have hVEq : ∀ t ≥ 0, -c * U t + c * V t = deriv (u D) t := fun t ht ↦ by
    have h1 := (hFilter t ht).hasDerivWithinAt (s := Ici (0 : ℝ))
    have huD : HasDerivAt (u D) (deriv (u D) t) t :=
      (((huSmooth.differentiable (by decide)).comp
        ((differentiable_const D).prodMk differentiable_id)).differentiableAt).hasDerivAt
    have h2 := huD.hasDerivWithinAt.congr (s := Ici (0 : ℝ))
      (fun s hs ↦ (hSys.dirichlet_D s hs).symm) (hSys.dirichlet_D t ht).symm
    exact (h1.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm.trans
      (h2.derivWithin (uniqueDiffOn_Ici 0 t ht))
  have hVSinInt : IntervalIntegrable (fun t ↦ V t * Real.sin (3 * ω * t)) volume 0 T := by
    refine IntervalIntegrable.congr
      (f := fun t ↦ c⁻¹ * (deriv (u D) t + c * u D t) * Real.sin (3 * ω * t))
      (fun t ht ↦ ?_)
      (((continuous_const.mul (hduDCont.add (continuous_const.mul huDCont))).mul
        hsCont).intervalIntegrable 0 T)
    rw [uIoc_of_le hT.le] at ht
    have heq := hVEq t ht.1.le; rw [← hSys.dirichlet_D t ht.1.le] at heq
    have hV : c⁻¹ * (deriv (u D) t + c * u D t) = V t := by field_simp [hc.ne']; linarith
    dsimp only; rw [hV]
  let G : ℝ → ℝ := fun t ↦ u D t * Real.sin (3 * ω * t)
  let G' : ℝ → ℝ := fun t ↦
    deriv (u D) t * Real.sin (3 * ω * t) + 3 * ω * (u D t * Real.cos (3 * ω * t))
  have hGDeriv : ∀ t ∈ [[(0 : ℝ), T]], HasDerivAt G (G' t) t := fun t _ ↦ by
    have huD : HasDerivAt (u D) (deriv (u D) t) t :=
      (((huSmooth.differentiable (by decide)).comp
        ((differentiable_const D).prodMk differentiable_id)).differentiableAt).hasDerivAt
    have hdsin : HasDerivAt (fun s ↦ Real.sin (3 * ω * s)) (Real.cos (3 * ω * t) * (3 * ω)) t :=
      (Real.hasDerivAt_sin (3 * ω * t)).comp t (hasDerivAt_const_mul (3 * ω))
    exact (huD.mul hdsin).congr_deriv (by simp only [G']; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hGDeriv
    (((hduDCont.mul hsCont).add (continuous_const.mul (huDCont.mul hcCont))).intervalIntegrable 0 T)
  have h3ωT : 3 * ω * T = 0 + (3 : ℕ) * (2 * Real.pi) := by
    have hm := ODE.mul_ditherPeriod hω.ne'; push_cast; linarith
  rw [show G T - G 0 = 0 by
    simp only [G, h3ωT, Real.sin_add_nat_mul_two_pi, mul_zero, Real.sin_zero, sub_self] ] at hftc
  have ⟨hUCos0, hUSin0⟩ :=
    periodic_wave_boundary_third_harmonic_orthogonality hD m hSys huSmooth huPer
  have huDCos0 : ∫ t in (0 : ℝ)..T, u D t * Real.cos (3 * ω * t) = 0 :=
    (intervalIntegral.integral_congr fun t ht ↦ by
      rw [hSys.dirichlet_D t (huIccT ▸ ht).1]).trans hUCos0
  have huDSin0 : ∫ t in (0 : ℝ)..T, u D t * Real.sin (3 * ω * t) = 0 :=
    (intervalIntegral.integral_congr fun t ht ↦ by
      rw [hSys.dirichlet_D t (huIccT ▸ ht).1]).trans hUSin0
  have hcV : ∫ t in (0 : ℝ)..T, c * (V t * Real.sin (3 * ω * t)) =
      ∫ t in (0 : ℝ)..T, ((G' t + c * (u D t * Real.sin (3 * ω * t))) +
        (-3 * ω) * (u D t * Real.cos (3 * ω * t))) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      have ht0 : 0 ≤ t := (huIccT ▸ ht).1
      have heq := hVEq t ht0; rw [← hSys.dirichlet_D t ht0] at heq
      simp only [G']; linear_combination heq * Real.sin (3 * ω * t)
  have hiG' : IntervalIntegrable G' volume 0 T :=
    ((hduDCont.mul hsCont).add (continuous_const.mul (huDCont.mul hcCont))).intervalIntegrable 0 T
  have hiSin : IntervalIntegrable (fun t ↦ c * (u D t * Real.sin (3 * ω * t))) volume 0 T :=
    (continuous_const.mul (huDCont.mul hsCont)).intervalIntegrable 0 T
  have hiCos : IntervalIntegrable (fun t ↦ (-3 * ω) * (u D t * Real.cos (3 * ω * t))) volume 0 T :=
    (continuous_const.mul (huDCont.mul hcCont)).intervalIntegrable 0 T
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hiG'.add hiSin) hiCos,
    intervalIntegral.integral_add hiG' hiSin, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hftc, huDSin0, huDCos0] at hcV
  exact ⟨hVSinInt, (mul_eq_zero.mp (by linarith : c * ∫ t in (0 : ℝ)..T,
    V t * Real.sin (3 * ω * t) = 0)).resolve_left hc.ne'⟩

private theorem integral_zeroError_third_harmonic {a ω : ℝ} (ha : a ≠ 0) (hω : 0 < ω)
    (K yStar H b₀ : ℝ) :
    ∫ t in (0 : ℝ)..(ODE.ditherPeriod ω),
      (K * (ODE.gradientDemodulator a ω t * ODE.ditheredQuadraticOutput yStar H 0 a ω t) +
        K * b₀ * (ODE.hessianDemodulator a ω t * ODE.ditheredQuadraticOutput yStar H 0 a ω t)) *
        Real.sin (3 * ω * t) = -(K * H * a / 8) * ODE.ditherPeriod ω := by
  set T := ODE.ditherPeriod ω
  let c₁ := K * ((2 * yStar + H * 0 ^ 2) / a + (3 / 4) * H * a) / 2
  let c₂ := K * b₀ * ((8 * yStar + 4 * H * 0 ^ 2) / a ^ 2 + 2 * H) / 2
  let c₄ := K * b₀ * H / 2
  let Φ : ℝ → ℝ := fun t ↦ -(K * H * a / 8) * t +
    (c₁ / (2 * ω)) * Real.sin (2 * ω * t) - (c₁ / (4 * ω)) * Real.sin (4 * ω * t) +
    (K * H * a / (48 * ω)) * Real.sin (6 * ω * t) -
    ((-c₂ - c₄) / ω) * Real.cos (ω * t) - (K * b₀ * H / (3 * ω)) * Real.cos (3 * ω * t) +
    (c₂ / (5 * ω)) * Real.cos (5 * ω * t) - (c₄ / (7 * ω)) * Real.cos (7 * ω * t)
  let F₀ : ℝ → ℝ := fun t ↦
    (K * (ODE.gradientDemodulator a ω t * ODE.ditheredQuadraticOutput yStar H 0 a ω t) +
      K * b₀ * (ODE.hessianDemodulator a ω t * ODE.ditheredQuadraticOutput yStar H 0 a ω t)) *
      Real.sin (3 * ω * t)
  have hds : ∀ (r t : ℝ), HasDerivAt (fun s ↦ Real.sin (r * s)) (r * Real.cos (r * t)) t :=
    fun r t ↦ ((Real.hasDerivAt_sin (r * t)).comp t (hasDerivAt_const_mul r)).congr_deriv (by ring)
  have hdc : ∀ (r t : ℝ), HasDerivAt (fun s ↦ Real.cos (r * s)) (-(r * Real.sin (r * t))) t :=
    fun r t ↦ ((Real.hasDerivAt_cos (r * t)).comp t (hasDerivAt_const_mul r)).congr_deriv (by ring)
  have hΦDeriv : ∀ t ∈ [[(0 : ℝ), T]], HasDerivAt Φ (F₀ t) t := fun t _ ↦ by
    have hd := (((((((((hasDerivAt_id t).const_mul (-(K * H * a / 8))).add
      ((hds (2 * ω) t).const_mul (c₁ / (2 * ω)))).sub
      ((hds (4 * ω) t).const_mul (c₁ / (4 * ω)))).add
      ((hds (6 * ω) t).const_mul (K * H * a / (48 * ω)))).sub
      ((hdc ω t).const_mul ((-c₂ - c₄) / ω))).sub
      ((hdc (3 * ω) t).const_mul (K * b₀ * H / (3 * ω)))).add
      ((hdc (5 * ω) t).const_mul (c₂ / (5 * ω)))).sub
      ((hdc (7 * ω) t).const_mul (c₄ / (7 * ω))))
    refine hd.congr_deriv ?_
    have hstep1 : -(K * H * a / 8) * 1 + c₁ / (2 * ω) * (2 * ω * Real.cos (2 * ω * t)) -
        c₁ / (4 * ω) * (4 * ω * Real.cos (4 * ω * t)) +
        K * H * a / (48 * ω) * (6 * ω * Real.cos (6 * ω * t)) -
        (-c₂ - c₄) / ω * -(ω * Real.sin (ω * t)) -
        K * b₀ * H / (3 * ω) * -(3 * ω * Real.sin (3 * ω * t)) +
        c₂ / (5 * ω) * -(5 * ω * Real.sin (5 * ω * t)) -
        c₄ / (7 * ω) * -(7 * ω * Real.sin (7 * ω * t)) =
        -(K * H * a / 8) + c₁ * Real.cos (2 * ω * t) - c₁ * Real.cos (4 * ω * t) +
        (K * H * a / 8) * Real.cos (6 * ω * t) + (-c₂ - c₄) * Real.sin (ω * t) +
        K * b₀ * H * Real.sin (3 * ω * t) - c₂ * Real.sin (5 * ω * t) +
        c₄ * Real.sin (7 * ω * t) := by field_simp [hω.ne']; ring
    rw [hstep1]; simp only [F₀, ODE.gradientDemodulator_mul_ditheredQuadraticOutput ha,
      ODE.hessianDemodulator_mul_ditheredQuadraticOutput ha, c₁, c₂, c₄]
    have hs13 : 2 * (Real.sin (ω * t) * Real.sin (3 * ω * t)) =
        Real.cos (2 * ω * t) - Real.cos (4 * ω * t) := by
      have h1 := Real.cos_sub (3 * ω * t) (ω * t); have h2 := Real.cos_add (3 * ω * t) (ω * t)
      rw [show 3 * ω * t - ω * t = 2 * ω * t by ring] at h1
      rw [show 3 * ω * t + ω * t = 4 * ω * t by ring] at h2; linarith
    have hc23 : 2 * (Real.cos (2 * ω * t) * Real.sin (3 * ω * t)) =
        Real.sin (5 * ω * t) + Real.sin (ω * t) := by
      have h1 := Real.sin_add (3 * ω * t) (2 * ω * t)
      have h2 := Real.sin_sub (3 * ω * t) (2 * ω * t)
      rw [show 3 * ω * t + 2 * ω * t = 5 * ω * t by ring] at h1
      rw [show 3 * ω * t - 2 * ω * t = ω * t by ring] at h2; linarith
    have hc43 : 2 * (Real.cos (4 * ω * t) * Real.sin (3 * ω * t)) =
        Real.sin (7 * ω * t) - Real.sin (ω * t) := by
      have h1 := Real.sin_add (3 * ω * t) (4 * ω * t)
      have h2 := Real.sin_sub (4 * ω * t) (3 * ω * t)
      rw [show 3 * ω * t + 4 * ω * t = 7 * ω * t by ring] at h1
      rw [show 4 * ω * t - 3 * ω * t = ω * t by ring] at h2; linarith
    have hs33 : 2 * (Real.sin (3 * ω * t) * Real.sin (3 * ω * t)) =
        1 - Real.cos (6 * ω * t) := by
      have h1 := ODE.two_mul_sin_sq (3 * ω * t)
      rw [show 2 * (3 * ω * t) = 6 * ω * t by ring, sq] at h1; linarith
    linear_combination -(K * ((2 * yStar + H * 0 ^ 2) / a + 3 / 4 * H * a) / 2) * hs13 +
      (K * b₀ * ((8 * yStar + 4 * H * 0 ^ 2) / a ^ 2 + 2 * H) / 2) * hc23 -
      (K * b₀ * H / 2) * hc43 + (K * H * a / 8) * hs33
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦDeriv
    (Continuous.intervalIntegrable (by
      simp only [F₀, ODE.gradientDemodulator_apply, ODE.hessianDemodulator_apply,
        ODE.ditheredQuadraticOutput_apply]
      fun_prop) 0 T)
  have hsinK : ∀ k : ℕ, Real.sin ((k : ℝ) * ω * T) = 0 := fun k ↦ by
    rw [show (k : ℝ) * ω * T = 0 + (k : ℕ) * (2 * Real.pi) by
      linarith [congrArg ((k : ℝ) * ·) (ODE.mul_ditherPeriod hω.ne')],
      Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  have hcosK : ∀ k : ℕ, Real.cos ((k : ℝ) * ω * T) = 1 := fun k ↦ by
    rw [show (k : ℝ) * ω * T = 0 + (k : ℕ) * (2 * Real.pi) by
      linarith [congrArg ((k : ℝ) * ·) (ODE.mul_ditherPeriod hω.ne')],
      Real.cos_add_nat_mul_two_pi, Real.cos_zero]
  have hs1 := hcosK 1; rw [Nat.cast_one, one_mul] at hs1
  rw [hftc]; simp only [Φ, mul_zero, Real.sin_zero, Real.cos_zero, hs1,
    show (2 : ℝ) * ω * T = ((2 : ℕ) : ℝ) * ω * T by norm_num,
    show (3 : ℝ) * ω * T = ((3 : ℕ) : ℝ) * ω * T by norm_num,
    show (4 : ℝ) * ω * T = ((4 : ℕ) : ℝ) * ω * T by norm_num,
    show (5 : ℝ) * ω * T = ((5 : ℕ) : ℝ) * ω * T by norm_num,
    show (6 : ℝ) * ω * T = ((6 : ℕ) : ℝ) * ω * T by norm_num,
    show (7 : ℝ) * ω * T = ((7 : ℕ) : ℝ) * ω * T by norm_num, hsinK, hcosK]; ring

private theorem integral_abs_le_of_integral_sq_le {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε)
    {f : ℝ → ℝ} (hf : Continuous f) (hsq : (∫ y in (0 : ℝ)..D, (f y) ^ 2) ≤ ε ^ 2) :
    (∫ y in (0 : ℝ)..D, |f y|) ≤ ((D + 1) / 2) * ε := by
  have hpt : ∀ y, |f y| ≤ ε / 2 + (2 * ε)⁻¹ * (f y) ^ 2 := fun y ↦ by
    have h1 : 2 * ε * |f y| ≤ ε ^ 2 + (f y) ^ 2 := by
      nlinarith [sq_nonneg (|f y| - ε), sq_abs (f y)]
    calc |f y| = (2 * ε)⁻¹ * (2 * ε * |f y|) := by field_simp [hε.ne']
      _ ≤ (2 * ε)⁻¹ * (ε ^ 2 + (f y) ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε / 2 + (2 * ε)⁻¹ * (f y) ^ 2 := by field_simp [hε.ne']
  have hi2 : IntervalIntegrable (fun y ↦ (2 * ε)⁻¹ * (f y) ^ 2) volume 0 D :=
    (continuous_const.mul (hf.pow 2)).intervalIntegrable 0 D
  have hmono := intervalIntegral.integral_mono hD.le (hf.abs.intervalIntegrable 0 D)
    (intervalIntegrable_const.add hi2) hpt
  rw [intervalIntegral.integral_add intervalIntegrable_const hi2, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul] at hmono
  have hmul : (2 * ε)⁻¹ * (∫ y in (0 : ℝ)..D, (f y) ^ 2) ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by field_simp [hε.ne'])
  linarith

private theorem periodic_energy_bounds {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) (m : ℕ)
    {ϑ U : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hSys : IsDistributedErrorSystem D ϑ u U)
    (huSmooth : ContDiff ℝ 2 (Function.uncurry u))
    (hϑPer : Function.Periodic ϑ (ODE.ditherPeriod (oddHalfPiFreq D m)))
    (hEnergy : ∀ t ≥ 0, (ϑ t) ^ 2 + (∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t ^ 2) +
      (∫ y in (0 : ℝ)..D, deriv (fun z ↦ u z t) y ^ 2) ≤ ε ^ 2) :
    let T := ODE.ditherPeriod (oddHalfPiFreq D m)
    ∀ t ∈ Icc (0 : ℝ) T, |ϑ t| ≤ ε ∧
      |∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t| ≤ ((D + 1) / 2) * ε ∧
      |∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u y s) t| ≤
        (D ^ 2 / 2) * (((D + 1) / 2) * ε) ∧
      |∫ y in (0 : ℝ)..D, u y t| ≤ 2 * D * (D + 1) * ε := by
  intro T
  have hT : 0 < T := ODE.ditherPeriod_pos (oddHalfPiFreq_pos hD m)
  have huIccT : [[(0 : ℝ), T]] = Icc (0 : ℝ) T := uIcc_of_le hT.le
  have hut1 : ContDiff ℝ 1 (Function.uncurry fun x t ↦ deriv (fun s ↦ u x s) t) :=
    contDiff_dt_of_contDiff_succ (n := 1) huSmooth
  have hdtL1 : ∀ r ≥ 0, (∫ y in (0 : ℝ)..D, |deriv (fun s ↦ u y s) r|) ≤ ((D + 1) / 2) * ε := by
    intro r hr; have hE := hEnergy r hr
    have hux_nn : 0 ≤ ∫ y in (0 : ℝ)..D, deriv (fun z ↦ u z r) y ^ 2 :=
      intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
    exact integral_abs_le_of_integral_sq_le hD hε
      (hut1.continuous.comp (continuous_id.prodMk continuous_const)) (by linarith [sq_nonneg (ϑ r)])
  let I : ℝ → ℝ := fun s ↦ ∫ y in (0 : ℝ)..D, u y s
  let I' : ℝ → ℝ := fun s ↦ ∫ y in (0 : ℝ)..D, deriv (fun r ↦ u y r) s
  have hIDeriv : ∀ s, HasDerivAt I (I' s) s := fun s ↦ by
    simpa [I, I'] using hasDerivAt_spatial_integral (D := D) (v := u) (ψ := fun _ ↦ 1)
      (huSmooth.of_le (by decide)) contDiff_const s
  have hICont : Continuous I := continuous_iff_continuousAt.mpr fun s ↦ (hIDeriv s).continuousAt
  have hI'Cont : Continuous I' := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s y ↦ deriv (fun r ↦ u y r) s) ?_ 0 D
    have hfun : (Function.uncurry fun s y ↦ deriv (fun r ↦ u y r) s) =
        fun p : ℝ × ℝ ↦ (Function.uncurry fun x t ↦ deriv (fun r ↦ u x r) t) (p.2, p.1) := by
      ext ⟨s, y⟩; simp
    rw [hfun]; exact hut1.continuous.comp (continuous_snd.prodMk continuous_fst)
  have hIntI : ∫ s in (0 : ℝ)..T, I s = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hSys.dot_vartheta s (huIccT ▸ hs).1) (hICont.intervalIntegrable 0 T)]
    have hp := hϑPer 0; rw [zero_add] at hp; linarith
  have hT_le : T ≤ 4 * D := by
    have hTeq : T = 4 * D / (2 * (m : ℝ) + 1) := by
      change 2 * Real.pi / ((2 * (m : ℝ) + 1) * Real.pi / (2 * D)) = _
      field_simp [Real.pi_pos.ne', hD.ne']; ring
    rw [hTeq, div_le_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  intro t ht
  have hE := hEnergy t ht.1
  have hut_nn : 0 ≤ ∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t ^ 2 :=
    intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
  have hux_nn : 0 ≤ ∫ y in (0 : ℝ)..D, deriv (fun z ↦ u z t) y ^ 2 :=
    intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
  have hϑ_le : |ϑ t| ≤ ε := by
    have hsq : |ϑ t| ^ 2 ≤ ε ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (ϑ t)]
  have hdt_abs := (intervalIntegral.abs_integral_le_integral_abs hD.le).trans (hdtL1 t ht.1)
  have hg_abs : |∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u y s) t| ≤
      (D ^ 2 / 2) * (((D + 1) / 2) * ε) := by
    have hcontDt : Continuous (fun y ↦ deriv (fun s ↦ u y s) t) :=
      hut1.continuous.comp (continuous_id.prodMk continuous_const)
    have hgCont : Continuous (backsteppingG D) := by rw [backsteppingG_def]; fun_prop
    have h2 : (∫ y in (0 : ℝ)..D, |backsteppingG D y * deriv (fun s ↦ u y s) t|) ≤
        ∫ y in (0 : ℝ)..D, (D ^ 2 / 2) * |deriv (fun s ↦ u y s) t| := by
      refine intervalIntegral.integral_mono_on hD.le
        ((hgCont.mul hcontDt).abs.intervalIntegrable 0 D)
        ((continuous_const.mul hcontDt.abs).intervalIntegrable 0 D) fun y hy ↦ ?_
      rw [abs_mul, backsteppingG_apply]
      exact mul_le_mul_of_nonneg_right
        (by rw [abs_of_nonneg (by nlinarith [hy.1, hy.2])]; nlinarith [sq_nonneg y]) (abs_nonneg _)
    rw [intervalIntegral.integral_const_mul] at h2
    exact (intervalIntegral.abs_integral_le_integral_abs hD.le).trans
      (h2.trans (mul_le_mul_of_nonneg_left (hdtL1 t ht.1) (by positivity)))
  have hI_diff : ∀ s ∈ uIoc (0 : ℝ) T, ‖I t - I s‖ ≤ (((D + 1) / 2) * ε) * T := by
    intro s hs; rw [uIoc_of_le hT.le] at hs
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := t)
      (fun r _ ↦ hIDeriv r) (hI'Cont.intervalIntegrable s t)]
    have hbd : ∀ r ∈ uIoc s t, ‖I' r‖ ≤ ((D + 1) / 2) * ε := fun r hr ↦ by
      have hr0 : 0 ≤ r := by linarith [le_min hs.1.le ht.1, hr.1]
      simpa [Real.norm_eq_abs, I'] using
        (intervalIntegral.abs_integral_le_integral_abs hD.le).trans (hdtL1 r hr0)
    have hts : |t - s| ≤ T := abs_sub_le_iff.mpr ⟨by linarith [ht.2, hs.1],
      by linarith [hs.2, ht.1]⟩
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans
      (mul_le_mul_of_nonneg_left hts (by positivity))
  have hTI : T * I t = ∫ s in (0 : ℝ)..T, (I t - I s) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hICont.intervalIntegrable 0 T),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, hIntI, sub_zero]
  have hTI_le : T * |I t| ≤ T * (T * (((D + 1) / 2) * ε)) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hI_diff
    rw [← hTI, Real.norm_eq_abs, abs_mul, abs_of_pos hT, sub_zero, abs_of_pos hT] at h1; linarith
  have hI_le : |I t| ≤ 2 * D * (D + 1) * ε := by
    have h1 := (le_of_mul_le_mul_left hTI_le hT).trans
      (mul_le_mul_of_nonneg_right hT_le (by positivity : 0 ≤ ((D + 1) / 2) * ε))
    linarith
  exact ⟨hϑ_le, hdt_abs, hg_abs, hI_le⟩

/-- **Refutation of the periodic-orbit derivative-norm bound at `oddHalfPiFreq`**:
for every admissible parameter set ($D, c, c_0, K, a > 0$, $H < 0$, $y^\ast, \Theta^\ast \in
\mathbb{R}$), threshold $\bar{\omega} > 0$, and constant $M > 0$, there exists $m \in \mathbb{N}$
such that $\omega = \mathrm{oddHalfPiFreq}\,D\,m > \bar{\omega}$ satisfies `IsNonResonantFreq D ω`,
yet no $C^2$ $T$-periodic closed-loop trajectory ($T = 2\pi/\omega$) for the PDE-coordinate filter,
the repaired `IsImplementableFilteredController`, or the literal $-D\hat{\theta}$ filter satisfies
the $M / \omega$ derivative-norm bound. -/
theorem not_periodic_vasco_at_oddHalfPiFreq
    {D c c₀ K yStar thetaStar H a ωBar M : ℝ}
    (hD : 0 < D) (hc : 0 < c) (hc₀ : 0 < c₀) (hK : 0 < K) (hH : H < 0) (ha : 0 < a)
    (_hωBar : 0 < ωBar) (hM : 0 < M) :
    ∃ m : ℕ,
      let ω := oddHalfPiFreq D m
      let T := ODE.ditherPeriod ω
      ωBar < ω ∧ IsNonResonantFreq D ω ∧
      ∀ (ϑ U : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
        Function.Periodic ϑ T → (∀ x ∈ Icc (0 : ℝ) D, Function.Periodic (u x) T) →
        ContDiff ℝ 2 (Function.uncurry u) → IsDistributedErrorSystem D ϑ u U →
        ((∀ t ≥ 0, HasDerivAt U (-c * U t + c * averagedControlLaw D c₀ K
            (fun s ↦ ODE.gradientDemodulator a ω s *
              ODE.ditheredQuadraticOutput yStar H (ϑ s) a ω s)
            (fun s ↦ ODE.hessianDemodulator a ω s *
              ODE.ditheredQuadraticOutput yStar H (ϑ s) a ω s) u t) t) ∨
          (∃ θ Θ : ℝ → ℝ, (∀ t ≥ 0, ϑ t = vartheta a ω thetaStar Θ t) ∧
            (∀ t ≥ 0, ∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u y s) t =
              D * thetaHat D a ω θ t - Θ t + ODE.sinusoidalDither a ω t) ∧
            (IsImplementableFilteredController D a ω c c₀ K yStar thetaStar H θ Θ u U ∨
              ∀ t ≥ 0, HasDerivAt U (-c * U t + c *
                (let y := staticMap yStar thetaStar H (Θ t)
                 K * (ODE.gradientDemodulator a ω t * y) + K * (ODE.hessianDemodulator a ω t * y) *
                   (-deriv (backsteppingG D) D * c₀ * (∫ y' in (0 : ℝ)..D, u y' t) -
                     D * thetaHat D a ω θ t - Θ t + ODE.sinusoidalDither a ω t) -
                   c₀ * ∫ y' in (0 : ℝ)..D, deriv (fun s ↦ u y' s) t)) t))) →
        ¬ (∀ t ≥ 0, Real.sqrt ((ϑ t) ^ 2 + (∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t ^ 2) +
            (∫ y in (0 : ℝ)..D, deriv (fun z ↦ u z t) y ^ 2)) ≤ M / ω) := by
  let B₀ : ℝ := 2 * |thetaStar|
  let C₁ : ℝ := 2 + D * c₀ * (2 * D * (D + 1)) + (D ^ 2 / 2) * ((D + 1) / 2)
  let Cy : ℝ := |yStar| + (|H| / 2) * a ^ 2 + (|H| / 2) * (1 + 2 * a)
  let Cerr : ℝ := K * |H| * (1 + 2 * a) / a + 4 * K * B₀ * |H| * (1 + 2 * a) / a ^ 2 +
    8 * K * C₁ * Cy / a ^ 2 + c₀ * ((D + 1) / 2)
  have hAmp_pos : 0 < -(K * H * a / 8) := by
    have : K * H * a < 0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hK hH) ha; linarith
  let ωTarget : ℝ := max (ωBar + 1) (max (M + 1) (M * (Cerr + 1) / (-(K * H * a / 8)) + 1))
  obtain ⟨m, hm⟩ := ((tendsto_oddHalfPiFreq_atTop hD).eventually
    (eventually_ge_atTop ωTarget)).exists
  refine ⟨m, ?_⟩; dsimp only; set ω := oddHalfPiFreq D m; set T := ODE.ditherPeriod ω
  have hm' : max (ωBar + 1) (max (M + 1) (M * (Cerr + 1) / (-(K * H * a / 8)) + 1)) ≤ ω := hm
  have hω : 0 < ω := oddHalfPiFreq_pos hD m
  have hT : 0 < T := ODE.ditherPeriod_pos hω
  have hω_gt_bar : ωBar < ω := by
    linarith [hm', le_max_left (ωBar + 1) (max (M + 1) (M * (Cerr + 1) / (-(K * H * a / 8)) + 1))]
  have hω_gt_M : M < ω := by
    linarith [hm', (le_max_left (M + 1) (M * (Cerr + 1) / (-(K * H * a / 8)) + 1)).trans
      (le_max_right (ωBar + 1) _)]
  have hω_gt_err : M * (Cerr + 1) / (-(K * H * a / 8)) < ω := by
    linarith [hm', (le_max_right (M + 1) (M * (Cerr + 1) / (-(K * H * a / 8)) + 1)).trans
      (le_max_right (ωBar + 1) _)]
  refine ⟨hω_gt_bar, isNonResonantFreq_oddHalfPiFreq hD m, ?_⟩
  intro ϑ U u hϑPer huPer huSmooth hSys hBranch hBound
  set ε := M / ω; have hε_pos : 0 < ε := div_pos hM hω
  have hε_le_one : ε ≤ 1 := (div_le_one hω).mpr hω_gt_M.le
  have hEnergy : ∀ t ≥ 0, (ϑ t) ^ 2 + (∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t ^ 2) +
      (∫ y in (0 : ℝ)..D, deriv (fun z ↦ u z t) y ^ 2) ≤ ε ^ 2 := fun t ht ↦ by
    have hut_nn : 0 ≤ ∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t ^ 2 :=
      intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
    have hux_nn : 0 ≤ ∫ y in (0 : ℝ)..D, deriv (fun z ↦ u z t) y ^ 2 :=
      intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
    have hnn : 0 ≤ (ϑ t) ^ 2 + (∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t ^ 2) +
        (∫ y in (0 : ℝ)..D, deriv (fun z ↦ u z t) y ^ 2) := by linarith [sq_nonneg (ϑ t)]
    simpa only [Real.sq_sqrt hnn] using pow_le_pow_left₀ (Real.sqrt_nonneg _) (hBound t ht) 2
  have hBds := periodic_energy_bounds hD hε_pos m hSys huSmooth hϑPer hEnergy
  have hBrep_le : ∀ t ∈ Icc (0 : ℝ) T, |D * c₀ * (∫ y in (0 : ℝ)..D, u y t) +
      ∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u y s) t| ≤ C₁ * ε := fun t ht ↦ by
    obtain ⟨_, _, hg_le, hI_le⟩ := hBds t ht
    have h1 := abs_add_le (D * c₀ * ∫ y in (0 : ℝ)..D, u y t)
      (∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u y s) t)
    rw [abs_mul, abs_of_pos (mul_pos hD hc₀)] at h1
    have h2 := mul_le_mul_of_nonneg_left hI_le (mul_pos hD hc₀).le; simp only [C₁]; linarith
  have hUnified : ∃ (b₀ : ℝ) (Btilde V : ℝ → ℝ), |b₀| ≤ B₀ ∧
      (∀ t ∈ Icc (0 : ℝ) T, |Btilde t| ≤ C₁ * ε) ∧
      (∀ t ≥ 0, V t = K * (ODE.gradientDemodulator a ω t *
          ODE.ditheredQuadraticOutput yStar H (ϑ t) a ω t) +
        K * (ODE.hessianDemodulator a ω t *
          ODE.ditheredQuadraticOutput yStar H (ϑ t) a ω t) * (b₀ + Btilde t) -
        c₀ * ∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t) ∧
      (∀ t ≥ 0, HasDerivAt U (-c * U t + c * V t) t) := by
    rcases hBranch with hAv | ⟨θ, Θ, hϑEq, hibp, hImp | hLit⟩
    · refine ⟨0, fun t ↦ D * c₀ * (∫ y in (0 : ℝ)..D, u y t) +
          ∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u y s) t, _,
        by simp only [abs_zero]; positivity, hBrep_le, fun t _ ↦ ?_, hAv⟩
      simp only [averagedControlLaw_apply, deriv_backsteppingG_self]; ring
    · refine ⟨0, fun t ↦ D * c₀ * (∫ y in (0 : ℝ)..D, u y t) +
          ∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u y s) t,
        implementableControlTarget D a ω c₀ K yStar thetaStar H θ Θ u,
        by simp only [abs_zero]; positivity, hBrep_le, fun t ht ↦ ?_,
        (isImplementableFilteredController_iff D a ω c c₀ K yStar thetaStar H θ Θ u U).mp hImp⟩
      simp only [implementableControlTarget_apply,
        staticMap_eq_ditheredQuadraticOutput yStar thetaStar H a ω Θ t, ← hϑEq t ht,
        deriv_backsteppingG_self, zero_add]
      linear_combination
        -K * (ODE.hessianDemodulator a ω t * ODE.ditheredQuadraticOutput yStar H (ϑ t) a ω t) *
          (hibp t ht)
    · refine ⟨-2 * thetaStar, fun t ↦ -2 * ϑ t + D * c₀ * (∫ y in (0 : ℝ)..D, u y t) -
          ∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u y s) t, _,
        by simp only [B₀, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), le_rfl],
        fun t ht ↦ ?_, fun t ht ↦ ?_, hLit⟩
      · obtain ⟨hϑ_le, _, hg_le, hI_le⟩ := hBds t ht
        have h1 := (abs_sub (-2 * ϑ t + D * c₀ * ∫ y in (0 : ℝ)..D, u y t)
          (∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u y s) t)).trans
          (add_le_add (abs_add_le _ _) le_rfl)
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_mul, abs_of_pos (mul_pos hD hc₀)] at h1
        have h2 := mul_le_mul_of_nonneg_left hI_le (mul_pos hD hc₀).le; simp only [C₁]; linarith
      · simp only [staticMap_eq_ditheredQuadraticOutput yStar thetaStar H a ω Θ t, ← hϑEq t ht,
          deriv_backsteppingG_self]
        rw [show - -D * c₀ * (∫ y' in (0 : ℝ)..D, u y' t) - D * thetaHat D a ω θ t - Θ t +
            ODE.sinusoidalDither a ω t = -2 * thetaStar + (-2 * ϑ t +
              D * c₀ * (∫ y' in (0 : ℝ)..D, u y' t) -
              ∫ y' in (0 : ℝ)..D, backsteppingG D y' * deriv (fun s ↦ u y' s) t) by
          linarith [hϑEq t ht, hibp t ht, vartheta_add_dither_eq a ω thetaStar Θ t] ]
  obtain ⟨b₀, Btilde, V, hb₀, hBtilde, hVDef, hVFilter⟩ := hUnified
  obtain ⟨hVSinInt, hVSin0⟩ :=
    filter_target_third_harmonic_zero hD hc m hSys huSmooth huPer hVFilter
  let U₀ : ℝ → ℝ := fun t ↦
    K * (ODE.gradientDemodulator a ω t * ODE.ditheredQuadraticOutput yStar H 0 a ω t) +
      K * b₀ * (ODE.hessianDemodulator a ω t * ODE.ditheredQuadraticOutput yStar H 0 a ω t)
  have hU₀Int := integral_zeroError_third_harmonic ha.ne' hω K yStar H b₀
  have hRIntEq : ∫ t in (0 : ℝ)..T, (V t - U₀ t) * Real.sin (3 * ω * t) = (K * H * a / 8) * T := by
    rw [show (fun t ↦ (V t - U₀ t) * Real.sin (3 * ω * t)) =
        fun t ↦ V t * Real.sin (3 * ω * t) - U₀ t * Real.sin (3 * ω * t) from
          funext fun _ ↦ by ring,
      intervalIntegral.integral_sub hVSinInt (Continuous.intervalIntegrable (by
        simp only [U₀, ODE.gradientDemodulator_apply, ODE.hessianDemodulator_apply,
          ODE.ditheredQuadraticOutput_apply]
        fun_prop) 0 T),
      hVSin0, hU₀Int]; ring
  have hRPt : ∀ t ∈ uIoc (0 : ℝ) T, ‖(V t - U₀ t) * Real.sin (3 * ω * t)‖ ≤ Cerr * ε := by
    intro t ht; rw [uIoc_of_le hT.le] at ht; have htIcc : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
    obtain ⟨hϑ_le, hdt_le, _, _⟩ := hBds t htIcc
    let y₁ := ODE.ditheredQuadraticOutput yStar H (ϑ t) a ω t
    let y₀ := ODE.ditheredQuadraticOutput yStar H 0 a ω t
    have hy_diff : |y₁ - y₀| ≤ (|H| / 2) * (1 + 2 * a) * ε := by
      rw [show y₁ - y₀ = (H / 2) * ϑ t * (ϑ t + 2 * a * Real.sin (ω * t)) by
        simp only [y₁, y₀, ODE.ditheredQuadraticOutput_apply]; ring,
        abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h3 := abs_add_le (ϑ t) (2 * a * Real.sin (ω * t))
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * a)] at h3
      have h2 : |ϑ t + 2 * a * Real.sin (ω * t)| ≤ 1 + 2 * a := by
        nlinarith [Real.abs_sin_le_one (ω * t)]
      linarith [mul_le_mul (mul_le_mul_of_nonneg_left hϑ_le (by positivity : 0 ≤ |H| / 2)) h2
        (abs_nonneg _) (by positivity)]
    have hy₁_le : |y₁| ≤ Cy := by
      have h1 := abs_add_le yStar ((H / 2) * (a * Real.sin (ω * t)) ^ 2)
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_pow, abs_mul,
        abs_of_nonneg (sq_nonneg a), abs_of_nonneg (sq_nonneg (Real.sin (ω * t)))] at h1
      have htr : |y₁| ≤ |y₀| + |y₁ - y₀| := by simpa using abs_add_le y₀ (y₁ - y₀)
      rw [show yStar + H / 2 * (a ^ 2 * Real.sin (ω * t) ^ 2) = y₀ by
        simp only [y₀, ODE.ditheredQuadraticOutput_apply, zero_add]; ring] at h1
      have hy₀_le : |y₀| ≤ |yStar| + (|H| / 2) * a ^ 2 := by
        have hs : a ^ 2 * Real.sin (ω * t) ^ 2 ≤ a ^ 2 :=
          mul_le_of_le_one_right (sq_nonneg a) (Real.sin_sq_le_one (ω * t))
        have hm : (|H| / 2) * (a ^ 2 * Real.sin (ω * t) ^ 2) ≤ (|H| / 2) * a ^ 2 :=
          mul_le_mul_of_nonneg_left hs (by positivity)
        linarith
      have hy_diff1 : |y₁ - y₀| ≤ (|H| / 2) * (1 + 2 * a) :=
        hy_diff.trans (mul_le_of_le_one_right (by positivity) hε_le_one)
      simp only [Cy]; linarith
    have hM_le : |ODE.gradientDemodulator a ω t| ≤ 2 / a := by
      rw [ODE.gradientDemodulator_apply, abs_mul, abs_of_pos (div_pos zero_lt_two ha)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    have hN_le : |ODE.hessianDemodulator a ω t| ≤ 8 / a ^ 2 := by
      rw [ODE.hessianDemodulator_apply, abs_mul, abs_neg, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    have ht1 : |K * ODE.gradientDemodulator a ω t * (y₁ - y₀)| ≤
        (K * |H| * (1 + 2 * a) / a) * ε := by
      rw [abs_mul, abs_mul, abs_of_pos hK]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hM_le hK.le) hy_diff
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ht2 : |K * b₀ * ODE.hessianDemodulator a ω t * (y₁ - y₀)| ≤
        (4 * K * B₀ * |H| * (1 + 2 * a) / a ^ 2) * ε := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hK]
      exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hb₀ hK.le) hN_le
        (abs_nonneg _) (by positivity)) hy_diff (abs_nonneg _) (by positivity)).trans_eq
        (by ring)
    have ht3 : |K * (ODE.hessianDemodulator a ω t * y₁) * Btilde t| ≤
        (8 * K * C₁ * Cy / a ^ 2) * ε := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hK]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul hN_le hy₁_le (abs_nonneg _) (by positivity)) hK.le)
        (hBtilde t htIcc) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ht4 : |c₀ * ∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t| ≤ (c₀ * ((D + 1) / 2)) * ε := by
      rw [abs_mul, abs_of_pos hc₀]
      exact (mul_le_mul_of_nonneg_left hdt_le hc₀.le).trans_eq (by ring)
    have hR_abs : |V t - U₀ t| ≤ Cerr * ε := by
      have hVsub : V t - U₀ t = K * ODE.gradientDemodulator a ω t * (y₁ - y₀) +
          K * b₀ * ODE.hessianDemodulator a ω t * (y₁ - y₀) +
          K * (ODE.hessianDemodulator a ω t * y₁) * Btilde t -
          c₀ * ∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t := by
        rw [hVDef t htIcc.1]; simp only [U₀, y₁, y₀]; ring
      rw [hVsub]
      have htri1 := abs_sub
        (K * ODE.gradientDemodulator a ω t * (y₁ - y₀) +
          K * b₀ * ODE.hessianDemodulator a ω t * (y₁ - y₀) +
          K * (ODE.hessianDemodulator a ω t * y₁) * Btilde t)
        (c₀ * ∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t)
      have htri2 := abs_add_le
        (K * ODE.gradientDemodulator a ω t * (y₁ - y₀) +
          K * b₀ * ODE.hessianDemodulator a ω t * (y₁ - y₀))
        (K * (ODE.hessianDemodulator a ω t * y₁) * Btilde t)
      have htri3 := abs_add_le
        (K * ODE.gradientDemodulator a ω t * (y₁ - y₀))
        (K * b₀ * ODE.hessianDemodulator a ω t * (y₁ - y₀))
      simp only [Cerr]; linarith
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hR_abs
  have hIntNorm := intervalIntegral.norm_integral_le_of_norm_le_const hRPt
  rw [hRIntEq, Real.norm_eq_abs, abs_mul, abs_of_pos hT, sub_zero, abs_of_pos hT,
    abs_of_neg (by linarith : K * H * a / 8 < 0)] at hIntNorm
  have hAmpLe : -(K * H * a / 8) ≤ Cerr * ε :=
    le_of_mul_le_mul_right (by linarith : (-(K * H * a / 8)) * T ≤ (Cerr * ε) * T) hT
  have hCerrLt : (Cerr + 1) * ε < -(K * H * a / 8) := by
    have h1 := (div_lt_iff₀ hAmp_pos).mp hω_gt_err
    calc (Cerr + 1) * ε = (M * (Cerr + 1)) / ω := by simp only [ε]; ring
      _ < (-(K * H * a / 8)) * ω / ω := (div_lt_div_iff_of_pos_right hω).mpr (by linarith)
      _ = -(K * H * a / 8) := mul_div_cancel_right₀ _ hω.ne'
  have hCerr_nn : 0 ≤ Cerr := by positivity
  nlinarith

/-! ### Discrepancy 3B: Boundary Equilibrium Scaling `Θ* / D` vs `Θ*` -/

/-- **Exact boundary actuation error identity**: for $D > 0$, any trajectory satisfying the double
integration-by-parts hypotheses obeys
$\theta(t) - \frac{\Theta^\ast}{D} = S(t) + \frac{1}{D}\vartheta(t) +
\frac{1}{D}\int_0^D g(y)\,\partial_t u(y, t)\,dy$. -/
theorem theta_sub_thetaStar_div_D_eq {D a ω thetaStar t : ℝ} (hD : 0 < D)
    {αBar u : ℝ → ℝ → ℝ} {θ Θ : ℝ → ℝ}
    (hWave : ∀ y ∈ Icc (0 : ℝ) D,
      deriv (fun s ↦ u y s) t = deriv (fun z ↦ deriv (fun w ↦ αBar w t) z) y)
    (hDeriv1 : ∀ y ∈ Icc (0 : ℝ) D, HasDerivAt (fun w ↦ αBar w t) (deriv (fun w ↦ αBar w t) y) y)
    (hDeriv2 : ∀ y ∈ Icc (0 : ℝ) D,
      HasDerivAt (fun z ↦ deriv (fun w ↦ αBar w t) z)
        (deriv (fun z ↦ deriv (fun w ↦ αBar w t) z) y) y)
    (hCont2 : ContinuousOn (fun y ↦ deriv (fun z ↦ deriv (fun w ↦ αBar w t) z) y) (Icc (0 : ℝ) D))
    (hNeumann : deriv (fun w ↦ αBar w t) 0 = 0) (hDirichlet : αBar D t = thetaHat D a ω θ t)
    (hVartheta : vartheta a ω thetaStar Θ t = (∫ y in (0 : ℝ)..D, αBar y t) - thetaStar) :
    θ t - thetaStar / D = perturbationSignal D a ω t + (1 / D) * vartheta a ω thetaStar Θ t +
      (1 / D) * ∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u y s) t := by
  have hibp := integral_backsteppingG_mul_dt_u_eq_sub_input (a := a) (ω := ω)
    (thetaStar := thetaStar) hD.le hWave hDeriv1 hDeriv2 hCont2 hNeumann hDirichlet hVartheta
  have hd := vartheta_add_dither_eq a ω thetaStar Θ t
  rw [thetaHat_apply] at hibp; field_simp [hD.ne']; linarith

/-- **Counterexample 3B (Zero-error trajectory on $D = 2, \Theta^\ast = 2$)**:
at $\omega_m = \mathrm{oddHalfPiFreq}\,2\,m = \frac{(2m + 1)\pi}{4}$, $\cot(2\omega_m) = 0$ and
$S(t) \equiv 0$, while $\alpha(x, t) = 1 + \beta(x, t)$ with $\theta(t) \equiv 1$ and
$\Theta(t) = 2 + a\sin(\omega_m t)$ achieves $\vartheta(t) \equiv 0$ and
$u(x, t) = \partial_t\bar{\alpha}(x, t) \equiv 0$, yet $|\theta(t) - \Theta^\ast| = |1 - 2| = 1$
(whereas $|\theta(t) - \Theta^\ast / D| = 0$). -/
theorem boundary_equilibrium_offset_counterexample_D2 (a : ℝ) (m : ℕ) :
    let ω := oddHalfPiFreq 2 m
    let α : ℝ → ℝ → ℝ := fun x t ↦ 1 + trajectoryBeta 2 a ω x t
    let θ : ℝ → ℝ := fun _ ↦ 1
    let Θ : ℝ → ℝ := fun t ↦ 2 + ODE.sinusoidalDither a ω t
    IsNonResonantFreq 2 ω ∧ Real.cot (ω * 2) = 0 ∧ (∀ t, perturbationSignal 2 a ω t = 0) ∧
      IsDistributedWaveActuation 2 α θ Θ ∧ (∀ t, vartheta a ω 2 Θ t = 0) ∧
      (∀ x t, alphaBar 2 a ω α x t = 1) ∧ (∀ x t, deriv (fun s ↦ alphaBar 2 a ω α x s) t = 0) ∧
      (∀ t, |θ t - 2| = 1) ∧ (∀ t, |θ t - (2 : ℝ) / 2| = 0) := by
  dsimp only; set ω := oddHalfPiFreq 2 m
  have hD2 : (0 : ℝ) < 2 := by norm_num
  have hFreq : IsNonResonantFreq 2 ω := isNonResonantFreq_oddHalfPiFreq hD2 m
  have hBeta := trajectoryBeta_solves_motionPlanning hFreq a
  have hPert0 : ∀ t, perturbationSignal 2 a ω t = 0 := perturbationSignal_oddHalfPiFreq hD2 a m
  have hdx : ∀ x t, deriv (fun z ↦ 1 + trajectoryBeta 2 a ω z t) x =
      deriv (fun z ↦ trajectoryBeta 2 a ω z t) x := fun x t ↦ by
    rw [deriv_trajectoryBeta_x]; exact ((hasDerivAt_trajectoryBeta_x 2 a ω x t).const_add 1).deriv
  have hdt : ∀ x t, deriv (fun s ↦ 1 + trajectoryBeta 2 a ω x s) t =
      deriv (fun s ↦ trajectoryBeta 2 a ω x s) t := fun x t ↦ by
    rw [deriv_trajectoryBeta_t]; exact ((hasDerivAt_trajectoryBeta_t 2 a ω x t).const_add 1).deriv
  have hAct : IsDistributedWaveActuation 2 (fun x t ↦ 1 + trajectoryBeta 2 a ω x t)
      (fun _ ↦ 1) (fun t ↦ 2 + ODE.sinusoidalDither a ω t) := by
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ intervalIntegrable_const.add (hBeta.integrable_space t ht),
      fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_, fun t ht ↦ ?_, fun t _ ↦ ?_⟩
    · rw [intervalIntegral.integral_add intervalIntegrable_const (hBeta.integrable_space t ht),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
        ← hBeta.input_eq_integral t ht]
    · simp_rw [hdx]; exact hBeta.hasDeriv_xx x hx t ht
    · simp_rw [hdt]; exact hBeta.hasDeriv_tt x hx t ht
    · simp_rw [hdx, hdt]; exact hBeta.wave_eq x hx t ht
    · rw [hdx]; exact hBeta.neumann_zero t ht
    · change 1 + perturbationSignal 2 a ω t = 1; rw [hPert0 t, add_zero]
  refine ⟨hFreq, cot_oddHalfPiFreq_mul_D hD2 m, hPert0, hAct, fun t ↦ ?_, fun x t ↦ by
    simp only [alphaBar_apply]; ring, fun x t ↦ ?_, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  · simp only [vartheta_apply, capThetaHat_apply]; ring
  · rw [show (fun s ↦ alphaBar 2 a ω (fun x r ↦ 1 + trajectoryBeta 2 a ω x r) x s) = fun _ ↦ 1 from
      funext fun s ↦ by simp only [alphaBar_apply]; ring, deriv_const]

/-- **General lower bound on $|\theta(t) - \Theta^\ast|$ at $D = 2, \Theta^\ast = 2$**:
for any smooth distributed wave actuation trajectory at $\omega_m = \mathrm{oddHalfPiFreq}\,2\,m$,
$|\theta(t) - 1| \le \frac{1}{2}|\vartheta(t)| + \frac{1}{2}\left|\int_0^2 g(y)\,\partial_t u(y, t)
\,dy\right|$; consequently, whenever $|\vartheta(t)| + \left|\int_0^2 g(y)\,\partial_t u(y, t)\,dy
\right| \le 1$, $|\theta(t) - 2| \ge \frac{1}{2} > 0$. -/
theorem abs_theta_sub_two_ge_half_of_actuation_D2 {a t : ℝ} (m : ℕ)
    {αBar u : ℝ → ℝ → ℝ} {θ Θ : ℝ → ℝ}
    (hWave : ∀ y ∈ Icc (0 : ℝ) 2,
      deriv (fun s ↦ u y s) t = deriv (fun z ↦ deriv (fun w ↦ αBar w t) z) y)
    (hDeriv1 : ∀ y ∈ Icc (0 : ℝ) 2, HasDerivAt (fun w ↦ αBar w t) (deriv (fun w ↦ αBar w t) y) y)
    (hDeriv2 : ∀ y ∈ Icc (0 : ℝ) 2,
      HasDerivAt (fun z ↦ deriv (fun w ↦ αBar w t) z)
        (deriv (fun z ↦ deriv (fun w ↦ αBar w t) z) y) y)
    (hCont2 : ContinuousOn (fun y ↦ deriv (fun z ↦ deriv (fun w ↦ αBar w t) z) y) (Icc (0 : ℝ) 2))
    (hNeumann : deriv (fun w ↦ αBar w t) 0 = 0)
    (hDirichlet : αBar 2 t = thetaHat 2 a (oddHalfPiFreq 2 m) θ t)
    (hVartheta : vartheta a (oddHalfPiFreq 2 m) 2 Θ t = (∫ y in (0 : ℝ)..2, αBar y t) - 2) :
    (|θ t - 1| ≤ (1 / 2) * |vartheta a (oddHalfPiFreq 2 m) 2 Θ t| +
        (1 / 2) * |∫ y in (0 : ℝ)..2, backsteppingG 2 y * deriv (fun s ↦ u y s) t|) ∧
      (|vartheta a (oddHalfPiFreq 2 m) 2 Θ t| +
          |∫ y in (0 : ℝ)..2, backsteppingG 2 y * deriv (fun s ↦ u y s) t| ≤ 1 →
        (1 / 2 : ℝ) ≤ |θ t - 2|) := by
  have hD2 : (0 : ℝ) < 2 := by norm_num
  have hid := theta_sub_thetaStar_div_D_eq (a := a) (ω := oddHalfPiFreq 2 m) (thetaStar := 2)
    hD2 hWave hDeriv1 hDeriv2 hCont2 hNeumann hDirichlet hVartheta
  rw [show (2 : ℝ) / 2 = 1 by norm_num, perturbationSignal_oddHalfPiFreq hD2 a m t, zero_add] at hid
  have hle : |θ t - 1| ≤ (1 / 2) * |vartheta a (oddHalfPiFreq 2 m) 2 Θ t| +
      (1 / 2) * |∫ y in (0 : ℝ)..2, backsteppingG 2 y * deriv (fun s ↦ u y s) t| := by
    rw [hid]
    have htri := abs_add_le ((1 / 2) * vartheta a (oddHalfPiFreq 2 m) 2 Θ t)
      ((1 / 2) * ∫ y in (0 : ℝ)..2, backsteppingG 2 y * deriv (fun s ↦ u y s) t)
    rwa [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
  refine ⟨hle, fun hsmall ↦ ?_⟩
  have hrev := abs_add_le (θ t - 2) (1 - θ t)
  rw [show (θ t - 2) + (1 - θ t) = -1 by ring, abs_neg, abs_one, abs_sub_comm 1 (θ t)] at hrev
  linarith

/-! ### Discrepancy 4: Zero-Order Dirichlet Trace Compatibility in Lemma 2 -/

local instance instIsFiniteMeasureRestrictOpensIooErrata (a b : ℝ) :
    IsFiniteMeasure (volume.restrict
      ((⟨Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ)) :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne

private theorem continuous_setIntegral_mul_lp_Ioo {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (fun w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) ↦
      ∫ y in Ioo (0 : ℝ) 1, φ y * w y) := by
  have hφLp : MemLp φ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact hφ.continuousOn isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  let φL2 : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) := hφLp.toLp φ
  have hEq : (fun w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) ↦
      ∫ y in Ioo (0 : ℝ) 1, φ y * w y) = fun w ↦ @inner ℝ _ _ φL2 w := by
    ext w; rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hφLp.coeFn_toLp] with y hy
    simp [φL2, hy, RCLike.inner_apply, mul_comm]
  rw [hEq]; exact continuous_const.inner continuous_id

/-- **Counterexample 4 (Lemma 2 zero-order Dirichlet trace compatibility, line 505)**:
for $D = 1$, $c_0 = \frac{1}{2}$, and $\overline{K} = -1$, `IsAdmissibleBacksteppingParams`
holds, yet for $(\vartheta_0, u_0, v_0) = (0, 1, 0) \in \mathbb{R} \times H^1(0, 1) \times
L^2(0, 1)$ the right-endpoint trace is $u_0(1) = 1$ whereas the controller target `\eqref{eq:30}`
at $t = 0$ equals $-\frac{1}{2} \neq 1$; consequently, no trajectory continuous on $[0, \infty)$
in $\mathbb{R} \times H^1(0, 1) \times L^2(0, 1)$ from $(0, u_0, 0)$ can satisfy $u(1, t) = U(t)$
for all $t > 0$. -/
theorem lemma2_incompatibility_counterexample_D1 :
    let u₀ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := TauCeti.W1p.const 1
    let v₀ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) := 0
    let ctrlTarget : ℝ → TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 →
        Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) → ℝ :=
      fun ϑ u v ↦ (-1 : ℝ) * (ϑ - deriv (backsteppingG 1) 1 * (1 / 2) *
          (∫ y in Ioo (0 : ℝ) 1, TauCeti.W1p.value u y) +
          ∫ y in Ioo (0 : ℝ) 1, backsteppingG 1 y * v y) - (1 / 2) * ∫ y in Ioo (0 : ℝ) 1, v y
    IsAdmissibleBacksteppingParams 1 (1 / 2) (-1) ∧
      (TauCeti.W1p.intervalRepresentativeL zero_lt_one u₀) ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 1 ∧
      ctrlTarget 0 u₀ v₀ = -(1 / 2) ∧
      ctrlTarget 0 u₀ v₀ ≠
        (TauCeti.W1p.intervalRepresentativeL zero_lt_one u₀) ⟨1, right_mem_Icc.mpr zero_le_one⟩ ∧
      ¬ ∃ (ϑ : ℝ → ℝ) (u : ℝ → TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
          (v : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))),
          ContinuousOn (fun t ↦ (ϑ t, u t, v t)) (Ici (0 : ℝ)) ∧ (ϑ 0, u 0, v 0) = (0, u₀, v₀) ∧
            ∀ t > 0, (TauCeti.W1p.intervalRepresentativeL zero_lt_one (u t))
              ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ctrlTarget (ϑ t) (u t) (v t) := by
  dsimp only
  set u₀ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := TauCeti.W1p.const 1
  set v₀ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) := 0
  have hAdm : IsAdmissibleBacksteppingParams 1 (1 / 2) (-1) :=
    isAdmissibleBacksteppingParams_of_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hTrace : (TauCeti.W1p.intervalRepresentativeL zero_lt_one u₀)
      ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 1 := by simp [u₀]
  have hIntU : (∫ y in Ioo (0 : ℝ) 1, TauCeti.W1p.value u₀ y) = 1 := by
    have hval : TauCeti.W1p.value u₀ = Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) 1 :=
      TauCeti.W1p.value_const 1
    rw [hval, integral_congr_ae (Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) 1)]
    change (∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ)) = 1
    rw [setIntegral_const, Measure.real, Real.volume_Ioo]; norm_num
  have hIntGV : (∫ y in Ioo (0 : ℝ) 1, backsteppingG 1 y * v₀ y) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with y hy
    rw [show v₀ = 0 from rfl, hy, Pi.zero_apply, mul_zero]
  have hIntV : (∫ y in Ioo (0 : ℝ) 1, v₀ y) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with y hy
    rw [show v₀ = 0 from rfl, hy, Pi.zero_apply]
  have hCtrl0 : (-1 : ℝ) * ((0 : ℝ) - deriv (backsteppingG 1) 1 * (1 / 2) *
        (∫ y in Ioo (0 : ℝ) 1, TauCeti.W1p.value u₀ y) +
        ∫ y in Ioo (0 : ℝ) 1, backsteppingG 1 y * v₀ y) -
      (1 / 2) * (∫ y in Ioo (0 : ℝ) 1, v₀ y) = -(1 / 2) := by
    rw [deriv_backsteppingG_self, hIntU, hIntGV, hIntV]; norm_num
  refine ⟨hAdm, hTrace, hCtrl0, by rw [hCtrl0, hTrace]; norm_num, ?_⟩
  rintro ⟨ϑ, u, v, hCont, hInit, hDirichlet⟩
  have hInitϑ : ϑ 0 = 0 := congrArg Prod.fst hInit
  have hInitu : u 0 = u₀ := congrArg (fun p ↦ p.2.1) hInit
  have hInitv : v 0 = v₀ := congrArg (fun p ↦ p.2.2) hInit
  have hϑCont : ContinuousOn ϑ (Ici (0 : ℝ)) := continuous_fst.comp_continuousOn hCont
  have huCont : ContinuousOn u (Ici (0 : ℝ)) :=
    (continuous_fst.comp continuous_snd).comp_continuousOn hCont
  have hvCont : ContinuousOn v (Ici (0 : ℝ)) :=
    (continuous_snd.comp continuous_snd).comp_continuousOn hCont
  have hIntOneCont : Continuous (fun w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) ↦
      ∫ y in Ioo (0 : ℝ) 1, w y) := by
    simpa only [one_mul] using continuous_setIntegral_mul_lp_Ioo (φ := fun _ ↦ 1) continuous_const
  have hlhsCont : ContinuousOn
      (fun t ↦ (TauCeti.W1p.intervalRepresentativeL zero_lt_one (u t))
        ⟨1, right_mem_Icc.mpr zero_le_one⟩) (Ici (0 : ℝ)) :=
    ((ContinuousMap.evalCLM ℝ (⟨1, right_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1)).continuous.comp
      (TauCeti.W1p.intervalRepresentativeL zero_lt_one).continuous).comp_continuousOn huCont
  have hrhsCont : ContinuousOn
      (fun t ↦ (-1 : ℝ) * (ϑ t - deriv (backsteppingG 1) 1 * (1 / 2) *
          (∫ y in Ioo (0 : ℝ) 1, TauCeti.W1p.value (u t) y) +
          ∫ y in Ioo (0 : ℝ) 1, backsteppingG 1 y * v t y) -
        (1 / 2) * ∫ y in Ioo (0 : ℝ) 1, v t y) (Ici (0 : ℝ)) := by
    have huIntCont : ContinuousOn
        (fun t ↦ ∫ y in Ioo (0 : ℝ) 1, TauCeti.W1p.value (u t) y) (Ici (0 : ℝ)) := by
      simp_rw [← TauCeti.W1p.valueL_apply]
      exact (hIntOneCont.comp TauCeti.W1p.valueL.continuous).comp_continuousOn huCont
    have hgvIntCont : ContinuousOn
        (fun t ↦ ∫ y in Ioo (0 : ℝ) 1, backsteppingG 1 y * v t y) (Ici (0 : ℝ)) :=
      (continuous_setIntegral_mul_lp_Ioo (by rw [backsteppingG_def]; fun_prop)).comp_continuousOn
        hvCont
    exact (continuousOn_const.mul ((hϑCont.sub (continuousOn_const.mul huIntCont)).add
      hgvIntCont)).sub (continuousOn_const.mul (hIntOneCont.comp_continuousOn hvCont))
  have hlhsLim := (hlhsCont 0 (le_rfl : (0 : ℝ) ∈ Ici 0)).mono Ioi_subset_Ici_self
  have hrhsLim := (hrhsCont 0 (le_rfl : (0 : ℝ) ∈ Ici 0)).mono Ioi_subset_Ici_self
  have hEq0 := tendsto_nhds_unique hlhsLim
    (hrhsLim.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hDirichlet t ht).symm))
  dsimp only at hEq0; rw [hInitu, hInitϑ, hInitv, hTrace, hCtrl0] at hEq0; norm_num at hEq0

end

end Papers.arxiv_2601_02607
