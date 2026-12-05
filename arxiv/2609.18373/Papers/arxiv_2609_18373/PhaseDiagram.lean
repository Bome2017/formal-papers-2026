module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yekini Shehu, "The sharp step-size constant for
one-call reflection splittings on monotone inclusions", arXiv:2609.18373 (v1),
https://arxiv.org/abs/2609.18373. Original paper copyright (c) 2026 Yekini Shehu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Optimization.MonotoneOperator.ReflectedSplitting
public import Papers.arxiv_2609_18373.PlaneOperators

import Mathlib.Topology.Algebra.Polynomial

/-!
# Phase Diagram for the Normal Planar Family $A = a I + \gamma J$, $B = J$

This module formalizes Section 2 of Yekini Shehu, *"The sharp step-size constant for one-call
reflection splittings on monotone inclusions"* (`arXiv:2609.18373v1`), establishing the complete
stability phase diagram on `EuclideanSpace ℝ (Fin 2)` for forward-reflected-backward (`frbIter`)
and reflected-forward-backward (`rfbIter`) splittings applied to $A = a I + \gamma J$ (`a ≥ 0`,
`γ ∈ ℝ`) and $B = J$:

1. **Complex two-step recurrence reduction**:
   exact coincidence `rfbIter = frbIter` for $B = J$ and exact conjugation of
   `frbIter (normalPlaneOp a γ) ⇑planeRotJ lam x₀ xPrev` under `planeComplexEquiv` to
   `Complex.twoStepRec` with characteristic quadratic
   $(1 + \lambda(a + i\gamma)) r^2 - (1 - 2 i \lambda) r - i \lambda = 0$.
2. **Phase cubic $P(\lambda)$, Schur–Cohn Bezoutian identity, and exact threshold
   $\lambda^\star(a, \gamma)$**:
   the cubic `phaseCubic a γ` with coefficients `phaseA3`, `phaseA2`, `phaseA1`, `phaseA0`, the
   exact Schur–Cohn Bezoutian factorization
   $\Delta_{\mathrm{SC}} = \lambda P(\lambda)$, the threshold `phaseThreshold a γ : ℝ≥0∞`, and its
   complete root dichotomy over $a \ge 0$.
3. **Complete phase-diagram convergence, boundary oscillation, and geometric divergence**:
   universal convergence to `zeroSet (opAdd (normalPlaneOp a γ) (ofFun ⇑planeRotJ))` for every
   $\lambda \in (0, \lambda^\star(a, \gamma))$ (including the semisimple $r_1 = 1$ degenerate case
   $(a, \gamma) = (0, -1)$ where $A + B = 0$ and $\mathrm{zer}(A + B) = \mathbb{R}^2$), persistent
   non-convergence on an open dense generic initial-data set at finite boundaries
   $\lambda = \lambda^\star(a, \gamma)$, and geometric norm divergence on an open dense generic
   initial-data set for every $\lambda > \lambda^\star(a, \gamma)$.
4. **Global minimum $\lambda^\star(0, 1) = 1/2$ and phase-diagram sections**:
   the global bound $\lambda^\star(a, \gamma) \ge 1/2$ over all $a \ge 0, \gamma \in \mathbb{R}$
   with unique equality at the matched skew $(a, \gamma) = (0, 1)$, strict enlargement
   $\lambda^\star(a, \gamma) > 1/2$ for $a > 0$, closed-form section formulas along $a = 0$, the
   solvable cubic factorization at $(a, \gamma) = (1, 0)$ giving $\lambda^\star(1, 0) = 1$, and
   strict growth of $\lambda^\star(a, 0)$ with the symmetric parameter $a \ge 0$.

## Main declarations

* `MonotoneOperator.rfbIter_eq_frbIter_normalPlaneOp`,
  `MonotoneOperator.planeComplexEquiv_frbIter_normalPlaneOp`.
* `MonotoneOperator.phaseA3`, `MonotoneOperator.phaseA2`, `MonotoneOperator.phaseA1`,
  `MonotoneOperator.phaseA0`, `MonotoneOperator.phaseCubic`, `MonotoneOperator.eval_phaseCubic`,
  `MonotoneOperator.phaseThreshold`, `MonotoneOperator.schurCohnBezoutian_normalPlane`.
* `MonotoneOperator.phaseCubic_eq_zero_iff`, `MonotoneOperator.phaseThreshold_zero_neg_one`,
  `MonotoneOperator.existsUnique_pos_root_phaseCubic_of_phaseA3_neg`,
  `MonotoneOperator.phaseThreshold_eq_top_iff`,
  `MonotoneOperator.ofReal_lt_phaseThreshold_iff`,
  `MonotoneOperator.phaseThreshold_lt_ofReal_iff`.
* `MonotoneOperator.tendsto_frbIter_normalPlaneOp_zero_neg_one`,
  `MonotoneOperator.tendsto_zero_frbIter_normalPlaneOp_of_lt_phaseThreshold`,
  `MonotoneOperator.tendsto_frbIter_normalPlaneOp_of_lt_phaseThreshold`,
  `MonotoneOperator.geom_diverge_frbIter_normalPlaneOp_of_gt_phaseThreshold`,
  `MonotoneOperator.not_converge_frbIter_normalPlaneOp_at_phaseThreshold`.
* `MonotoneOperator.eight_mul_eval_phaseCubic_half`,
  `MonotoneOperator.phaseThreshold_zero_one`,
  `MonotoneOperator.half_le_phaseThreshold`,
  `MonotoneOperator.phaseThreshold_eq_half_iff`,
  `MonotoneOperator.half_lt_phaseThreshold_of_pos`,
  `MonotoneOperator.sInf_phaseThreshold_halfPlane`.
* `MonotoneOperator.phaseThreshold_zero_of_mem_Ioo`,
  `MonotoneOperator.phaseThreshold_zero_of_le_neg_one`,
  `MonotoneOperator.phaseThreshold_zero_of_three_le`,
  `MonotoneOperator.phaseThreshold_zero_zero`,
  `MonotoneOperator.phaseThreshold_zero_two`,
  `MonotoneOperator.phaseCubic_one_zero`,
  `MonotoneOperator.phaseThreshold_one_zero`,
  `MonotoneOperator.strictMono_phaseThreshold_zero_of_lt_top`,
  `MonotoneOperator.monotoneOn_phaseThreshold_zero`.

## Source correspondence

In `main.tex` (`arXiv:2609.18373v1`, Section 2):

* `\label{thm:phase}` (phase cubic $P(\lambda)$, exact threshold $\lambda^\star(a, \gamma)$,
  degenerate semisimple point $(a, \gamma) = (0, -1)$ with $|r_2| = \lambda / \sqrt{1 + \lambda^2}$,
  subcritical convergence on $(0, \lambda^\star(a, \gamma))$, and supercritical divergence for
  $\lambda > \lambda^\star(a, \gamma)$):
  `MonotoneOperator.phaseA3`, `MonotoneOperator.phaseA2`, `MonotoneOperator.phaseA1`,
  `MonotoneOperator.phaseA0`, `MonotoneOperator.phaseCubic`, `MonotoneOperator.phaseThreshold`,
  `MonotoneOperator.schurCohnBezoutian_normalPlane`,
  `MonotoneOperator.phaseCubic_eq_zero_iff`, `MonotoneOperator.phaseThreshold_zero_neg_one`,
  `MonotoneOperator.tendsto_frbIter_normalPlaneOp_zero_neg_one`,
  `MonotoneOperator.tendsto_zero_frbIter_normalPlaneOp_of_lt_phaseThreshold`,
  `MonotoneOperator.tendsto_frbIter_normalPlaneOp_of_lt_phaseThreshold`,
  `MonotoneOperator.geom_diverge_frbIter_normalPlaneOp_of_gt_phaseThreshold`,
  `MonotoneOperator.not_converge_frbIter_normalPlaneOp_at_phaseThreshold`.
* `\eqref{eq:min}` and `\label{rem:landscape}`(i) (global worst-case minimum
  $\min_{a \ge 0, \gamma \in \mathbb{R}} \lambda^\star(a, \gamma) = \lambda^\star(0, 1) = 1/2$ and
  strict threshold enlargement for $a > 0$):
  `MonotoneOperator.eight_mul_eval_phaseCubic_half`,
  `MonotoneOperator.phaseThreshold_zero_one`,
  `MonotoneOperator.half_le_phaseThreshold`,
  `MonotoneOperator.phaseThreshold_eq_half_iff`,
  `MonotoneOperator.half_lt_phaseThreshold_of_pos`,
  `MonotoneOperator.sInf_phaseThreshold_halfPlane`.
* `\label{rem:diag}` (infinite-threshold region, $a = 0$ section recovering
  $1 / \sqrt{(1 + \gamma)(3 - \gamma)}$ with
  $\lambda^\star(0, 0) = \lambda^\star(0, 2) = 1/\sqrt{3}$, solvable factorization
  $P = -2(\lambda - 1)(2\lambda + 1)^2$ giving $\lambda^\star(1, 0) = 1$, and growth of
  $\lambda^\star(a, 0)$ with $a \ge 0$):
  `MonotoneOperator.phaseThreshold_eq_top_iff`,
  `MonotoneOperator.phaseThreshold_zero_of_mem_Ioo`,
  `MonotoneOperator.phaseThreshold_zero_of_le_neg_one`,
  `MonotoneOperator.phaseThreshold_zero_of_three_le`,
  `MonotoneOperator.phaseThreshold_zero_zero`,
  `MonotoneOperator.phaseThreshold_zero_two`,
  `MonotoneOperator.phaseCubic_one_zero`,
  `MonotoneOperator.phaseThreshold_one_zero`,
  `MonotoneOperator.strictMono_phaseThreshold_zero_of_lt_top`,
  `MonotoneOperator.monotoneOn_phaseThreshold_zero`.

-/

@[expose] public section

open Filter MonotoneOperator Polynomial Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2609_18373

/-! ### 1. Complex Two-Step Recurrence Bridge for $A = a I + \gamma J$, $B = J$ -/

/-- On the normal planar family `A = normalPlaneOp a γ` and linear forward operator `B = planeRotJ`,
the Cevher–Vũ reflected-forward-backward (`rfbIter`) and Malitsky–Tam forward-reflected-backward
(`frbIter`) iterate sequences coincide identically. -/
theorem rfbIter_eq_frbIter_normalPlaneOp (a γ lam : ℝ)
    (x₀ xPrev : EuclideanSpace ℝ (Fin 2)) :
    rfbIter (normalPlaneOp a γ) ⇑planeRotJ lam x₀ xPrev =
      frbIter (normalPlaneOp a γ) ⇑planeRotJ lam x₀ xPrev := by
  funext k
  exact rfbIter_eq_frbIter_continuousLinearMap (normalPlaneOp a γ) planeRotJ lam x₀ xPrev k

private lemma planeComplexEquiv_resolvent_frb_step {a : ℝ} (ha : 0 ≤ a) (γ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (u v : EuclideanSpace ℝ (Fin 2)) :
    planeComplexEquiv
        (resolvent (normalPlaneOp a γ) lam (u - (2 * lam) • planeRotJ u + lam • planeRotJ v)) =
      ((1 - 2 * Complex.I * (lam : ℂ)) /
          (1 + (lam : ℂ) * ((a : ℂ) + (γ : ℂ) * Complex.I))) *
        planeComplexEquiv u +
      ((Complex.I * (lam : ℂ)) /
          (1 + (lam : ℂ) * ((a : ℂ) + (γ : ℂ) * Complex.I))) *
        planeComplexEquiv v := by
  rw [planeComplexEquiv_resolvent_normalPlaneOp ha γ hlam, map_add, map_sub, map_smul, map_smul,
    planeComplexEquiv_planeRotJ, planeComplexEquiv_planeRotJ, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

/-- **Complex two-step recurrence reduction for `frbIter` on $A = a I + \gamma J$, $B = J$**: for
`a ≥ 0`, `γ : ℝ`, and `lam > 0`, `planeComplexEquiv` conjugates `frbIter` to `Complex.twoStepRec`
with coefficients
`α = (1 - 2 i lam) / (1 + lam (a + i γ))` and `β = (i lam) / (1 + lam (a + i γ))`. -/
theorem planeComplexEquiv_frbIter_normalPlaneOp {a : ℝ} (ha : 0 ≤ a) (γ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (x₀ xPrev : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    planeComplexEquiv (frbIter (normalPlaneOp a γ) ⇑planeRotJ lam x₀ xPrev k) =
      Complex.twoStepRec
        ((1 - 2 * Complex.I * (lam : ℂ)) /
          (1 + (lam : ℂ) * ((a : ℂ) + (γ : ℂ) * Complex.I)))
        ((Complex.I * (lam : ℂ)) /
          (1 + (lam : ℂ) * ((a : ℂ) + (γ : ℂ) * Complex.I)))
        (planeComplexEquiv x₀) (planeComplexEquiv xPrev) k := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [frbIter_zero, Complex.twoStepRec_zero]
  | one =>
    rw [frbIter_one, Complex.twoStepRec_one, planeComplexEquiv_resolvent_frb_step ha γ hlam]
  | more n ih0 ih1 =>
    rw [frbIter_add_two, planeComplexEquiv_resolvent_frb_step ha γ hlam, ih0, ih1,
      Complex.twoStepRec_add_two]

/-! ### 2. Phase Cubic $P(\lambda)$, Schur–Cohn Bezoutian Identity, and Threshold Dichotomy -/

/-- Leading coefficient $A_3(a, \gamma) = a^4 + 2 a^2 \gamma^2 - 6 a^2 + \gamma^4 - 6 \gamma^2
- 8 \gamma - 3$ of the phase-diagram cubic. -/
def phaseA3 (a γ : ℝ) : ℝ :=
  a ^ 4 + 2 * a ^ 2 * γ ^ 2 - 6 * a ^ 2 + γ ^ 4 - 6 * γ ^ 2 - 8 * γ - 3

/-- Definitional formula for `MonotoneOperator.phaseA3`. -/
theorem phaseA3_def (a γ : ℝ) :
    phaseA3 a γ = a ^ 4 + 2 * a ^ 2 * γ ^ 2 - 6 * a ^ 2 + γ ^ 4 - 6 * γ ^ 2 - 8 * γ - 3 := rfl

/-- Quadratic coefficient $A_2(a, \gamma) = 4 a^3 + 4 a \gamma^2 - 4 a$ of the phase-diagram
cubic. -/
def phaseA2 (a γ : ℝ) : ℝ :=
  4 * a ^ 3 + 4 * a * γ ^ 2 - 4 * a

/-- Definitional formula for `MonotoneOperator.phaseA2`. -/
theorem phaseA2_def (a γ : ℝ) :
    phaseA2 a γ = 4 * a ^ 3 + 4 * a * γ ^ 2 - 4 * a := rfl

/-- Linear coefficient $A_1(a, \gamma) = 5 a^2 + \gamma^2 + 2 \gamma + 1$ of the phase-diagram
cubic. -/
def phaseA1 (a γ : ℝ) : ℝ :=
  5 * a ^ 2 + γ ^ 2 + 2 * γ + 1

/-- Definitional formula for `MonotoneOperator.phaseA1`. -/
theorem phaseA1_def (a γ : ℝ) :
    phaseA1 a γ = 5 * a ^ 2 + γ ^ 2 + 2 * γ + 1 := rfl

/-- Constant term $A_0(a) = 2 a$ of the phase-diagram cubic. -/
def phaseA0 (a : ℝ) : ℝ :=
  2 * a

/-- Definitional formula for `MonotoneOperator.phaseA0`. -/
theorem phaseA0_def (a : ℝ) : phaseA0 a = 2 * a := rfl

/-- The **phase-diagram cubic** $P(\lambda) = A_3 \lambda^3 + A_2 \lambda^2 + A_1 \lambda + A_0$
governing the unit-circle stability boundary of `frbIter` on $A = a I + \gamma J$, $B = J$. -/
noncomputable def phaseCubic (a γ : ℝ) : ℝ[X] :=
  Polynomial.C (phaseA3 a γ) * Polynomial.X ^ 3 +
    Polynomial.C (phaseA2 a γ) * Polynomial.X ^ 2 +
    Polynomial.C (phaseA1 a γ) * Polynomial.X +
    Polynomial.C (phaseA0 a)

/-- Definitional formula for `MonotoneOperator.phaseCubic`. -/
theorem phaseCubic_def (a γ : ℝ) :
    phaseCubic a γ =
      Polynomial.C (phaseA3 a γ) * Polynomial.X ^ 3 +
        Polynomial.C (phaseA2 a γ) * Polynomial.X ^ 2 +
        Polynomial.C (phaseA1 a γ) * Polynomial.X +
        Polynomial.C (phaseA0 a) := rfl

/-- Pointwise evaluation formula for `MonotoneOperator.phaseCubic`. -/
@[simp, grind =]
theorem eval_phaseCubic (a γ lam : ℝ) :
    (phaseCubic a γ).eval lam =
      phaseA3 a γ * lam ^ 3 + phaseA2 a γ * lam ^ 2 + phaseA1 a γ * lam + phaseA0 a := by
  simp [phaseCubic_def]

/-- The **exact FRB/RFB stability threshold** $\lambda^\star(a, \gamma) \in [0, \infty]$ for the
normal family $A = a I + \gamma J$, $B = J$: equal to `⊤` when `phaseCubic a γ = 0` or when
`phaseCubic a γ` has no positive root, and otherwise equal to the smallest positive root of
`phaseCubic a γ`. -/
noncomputable def phaseThreshold (a γ : ℝ) : ℝ≥0∞ :=
  if phaseCubic a γ = 0 then ⊤
  else sInf {μ : ℝ≥0∞ | ∃ lam : ℝ, 0 < lam ∧ (phaseCubic a γ).eval lam = 0 ∧
    μ = ENNReal.ofReal lam}

/-- Definitional formula for `MonotoneOperator.phaseThreshold`. -/
theorem phaseThreshold_def (a γ : ℝ) :
    phaseThreshold a γ =
      if phaseCubic a γ = 0 then ⊤
      else sInf {μ : ℝ≥0∞ | ∃ lam : ℝ, 0 < lam ∧ (phaseCubic a γ).eval lam = 0 ∧
        μ = ENNReal.ofReal lam} := rfl

/-- **Exact Schur–Cohn Bezoutian identity for the normal planar family**: the Schur–Cohn Bezoutian
determinant of $(1 + \lambda(a + i\gamma)) r^2 - (1 - 2 i \lambda) r - i \lambda = 0$ equals
$\lambda P(\lambda)$. -/
theorem schurCohnBezoutian_normalPlane (a γ lam : ℝ) :
    Complex.schurCohnBezoutian
        (1 + (lam : ℂ) * ((a : ℂ) + (γ : ℂ) * Complex.I))
        (-(1 - 2 * Complex.I * (lam : ℂ)))
        (-Complex.I * (lam : ℂ)) =
      lam * (phaseCubic a γ).eval lam := by
  rw [Complex.schurCohnBezoutian_def, eval_phaseCubic, phaseA3_def, phaseA2_def, phaseA1_def,
    phaseA0_def]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

private lemma mul_eval_phaseCubic_eq_sq_sub (a γ lam : ℝ) :
    lam * (phaseCubic a γ).eval lam =
      ((1 + a * lam) ^ 2 + (γ ^ 2 - 1) * lam ^ 2) ^ 2 -
        ((1 + a * lam - 2 * (1 + γ) * lam ^ 2) ^ 2 +
          lam ^ 2 * (1 + γ + 2 * a * lam) ^ 2) := by
  rw [eval_phaseCubic, phaseA3_def, phaseA2_def, phaseA1_def, phaseA0_def]
  ring

/-- `phaseCubic a γ = 0` holds if and only if `(a, γ) = (0, -1)`. -/
theorem phaseCubic_eq_zero_iff {a γ : ℝ} :
    phaseCubic a γ = 0 ↔ a = 0 ∧ γ = -1 := by
  constructor
  · intro h0
    have hev0 : (phaseCubic a γ).eval 0 = 0 := by rw [h0, Polynomial.eval_zero]
    rw [eval_phaseCubic, phaseA0_def] at hev0
    have ha0 : a = 0 := by linarith
    have hc1 : (phaseCubic a γ).coeff 1 = 0 := by rw [h0, Polynomial.coeff_zero]
    have hc1_eq : (phaseCubic a γ).coeff 1 = phaseA1 a γ := by
      simp [phaseCubic_def]
    rw [hc1_eq, phaseA1_def, ha0] at hc1
    have hsq : (γ + 1) ^ 2 = 0 := by linarith
    exact ⟨ha0, by nlinarith⟩
  · rintro ⟨rfl, rfl⟩
    rw [phaseCubic_def, phaseA3_def, phaseA2_def, phaseA1_def, phaseA0_def]
    norm_num

/-- Evaluation at the degenerate point `(a, γ) = (0, -1)`: `phaseThreshold 0 (-1) = ⊤`. -/
@[simp]
theorem phaseThreshold_zero_neg_one : phaseThreshold 0 (-1) = ⊤ := by
  have hz : phaseCubic 0 (-1) = 0 := phaseCubic_eq_zero_iff.mpr ⟨rfl, rfl⟩
  simp only [phaseThreshold_def, hz, ↓reduceIte]

private lemma phaseA1_pos_of_ne_zero_neg_one {a γ : ℝ} (h : ¬ (a = 0 ∧ γ = -1)) :
    0 < phaseA1 a γ := by
  have hsq : phaseA1 a γ = 5 * a ^ 2 + (γ + 1) ^ 2 := by rw [phaseA1_def]; ring
  rw [hsq]
  by_contra hle
  push Not at hle
  have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg (γ + 1)]
  have hγ1 : γ = -1 := by nlinarith [sq_nonneg a, sq_nonneg (γ + 1)]
  exact h ⟨ha0, hγ1⟩

private lemma one_lt_sq_add_sq_of_phaseA3_nonneg {a γ : ℝ} (h : ¬ (a = 0 ∧ γ = -1))
    (h3 : 0 ≤ phaseA3 a γ) :
    1 < a ^ 2 + γ ^ 2 := by
  by_contra hle
  push Not at hle
  have hid : phaseA3 a γ = (γ + 1) ^ 3 * (γ - 3) + a ^ 2 * (a ^ 2 + 2 * γ ^ 2 - 6) := by
    rw [phaseA3_def]; ring
  have hγ_sq : γ ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
  have hγ_lb : -1 ≤ γ := by nlinarith
  have hγ_ub : γ ≤ 1 := by nlinarith
  have hterm1 : (γ + 1) ^ 3 * (γ - 3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by linarith) 3) (by linarith)
  have hterm2 : a ^ 2 * (a ^ 2 + 2 * γ ^ 2 - 6) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) (by linarith)
  have ha0 : a = 0 := by
    by_contra hane
    have ha2_pos : 0 < a ^ 2 := sq_pos_of_ne_zero hane
    have hlt2 : a ^ 2 * (a ^ 2 + 2 * γ ^ 2 - 6) < 0 :=
      mul_neg_of_pos_of_neg ha2_pos (by linarith)
    linarith
  have hγm1 : γ = -1 := by
    by_contra hγne
    have hgp : 0 < γ + 1 := lt_of_le_of_ne (by linarith) (fun heq ↦ hγne (by linarith))
    have hlt1 : (γ + 1) ^ 3 * (γ - 3) < 0 :=
      mul_neg_of_pos_of_neg (pow_pos hgp 3) (by linarith)
    linarith
  exact h ⟨ha0, hγm1⟩

private lemma eval_phaseCubic_pos_of_phaseA3_nonneg {a : ℝ} (ha : 0 ≤ a) {γ : ℝ}
    (h : ¬ (a = 0 ∧ γ = -1)) (h3 : 0 ≤ phaseA3 a γ) {lam : ℝ} (hlam : 0 < lam) :
    0 < (phaseCubic a γ).eval lam := by
  have h1 : 1 < a ^ 2 + γ ^ 2 := one_lt_sq_add_sq_of_phaseA3_nonneg h h3
  have ha2 : 0 ≤ phaseA2 a γ := by
    have hid : phaseA2 a γ = 4 * a * (a ^ 2 + γ ^ 2 - 1) := by rw [phaseA2_def]; ring
    rw [hid]
    exact mul_nonneg (by linarith) (by linarith)
  have ha1 : 0 < phaseA1 a γ := phaseA1_pos_of_ne_zero_neg_one h
  have ha0 : 0 ≤ phaseA0 a := by rw [phaseA0_def]; linarith
  rw [eval_phaseCubic]
  have hp3 : 0 ≤ phaseA3 a γ * lam ^ 3 := mul_nonneg h3 (pow_nonneg hlam.le 3)
  have hp2 : 0 ≤ phaseA2 a γ * lam ^ 2 := mul_nonneg ha2 (sq_nonneg lam)
  have hp1 : 0 < phaseA1 a γ * lam := mul_pos ha1 hlam
  linarith

/-- **Unique positive root of `phaseCubic a γ` when `phaseA3 a γ < 0`**: for `a ≥ 0` and
`phaseA3 a γ < 0`, there exists a unique `lamStar > 0` with `(phaseCubic a γ).eval lamStar = 0`;
moreover `0 < (phaseCubic a γ).eval lam` for `0 < lam < lamStar`,
`(phaseCubic a γ).eval lam < 0` for `lamStar < lam`, and
`phaseThreshold a γ = ENNReal.ofReal lamStar`. -/
theorem existsUnique_pos_root_phaseCubic_of_phaseA3_neg {a : ℝ} (ha : 0 ≤ a) {γ : ℝ}
    (h3 : phaseA3 a γ < 0) :
    ∃! lamStar : ℝ, 0 < lamStar ∧ (phaseCubic a γ).eval lamStar = 0 ∧
      (∀ lam : ℝ, 0 < lam → lam < lamStar → 0 < (phaseCubic a γ).eval lam) ∧
      (∀ lam : ℝ, lamStar < lam → (phaseCubic a γ).eval lam < 0) ∧
      phaseThreshold a γ = ENNReal.ofReal lamStar := by
  have hne : ¬ (a = 0 ∧ γ = -1) := by
    rintro ⟨rfl, rfl⟩
    norm_num [phaseA3_def] at h3
  have ha1 : 0 < phaseA1 a γ := phaseA1_pos_of_ne_zero_neg_one hne
  have ha0 : 0 ≤ phaseA0 a := by rw [phaseA0_def]; linarith
  let Q : ℝ → ℝ := fun t ↦
    phaseA3 a γ * t + phaseA2 a γ + phaseA1 a γ / t + phaseA0 a / t ^ 2
  have hQ_eq : ∀ t : ℝ, 0 < t → (phaseCubic a γ).eval t = t ^ 2 * Q t := fun t ht ↦ by
    dsimp [Q]
    rw [eval_phaseCubic]
    field_simp [ht.ne']
  have hQ_anti : StrictAntiOn Q (Set.Ioi 0) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    change Q t₂ < Q t₁
    dsimp [Q]
    have ht1_pos : 0 < t₁ := ht₁
    have ht2_pos : 0 < t₂ := ht₂
    have hd3 : phaseA3 a γ * t₂ < phaseA3 a γ * t₁ := mul_lt_mul_of_neg_left hlt h3
    have hd1 : phaseA1 a γ / t₂ < phaseA1 a γ / t₁ :=
      div_lt_div_of_pos_left ha1 ht1_pos hlt
    have hd0 : phaseA0 a / t₂ ^ 2 ≤ phaseA0 a / t₁ ^ 2 := by
      rcases eq_or_lt_of_le ha0 with h0 | h0pos
      · simp [← h0]
      · exact le_of_lt (div_lt_div_of_pos_left h0pos (pow_pos ht1_pos 2)
          (pow_lt_pow_left₀ hlt ht1_pos.le (by decide)))
    linarith
  let M : ℝ := |phaseA3 a γ| + |phaseA2 a γ| + 1
  have hM_pos : 0 < M := by positivity
  let lamL : ℝ := min 1 (phaseA1 a γ / (2 * M))
  have hlamL_pos : 0 < lamL := lt_min zero_lt_one (div_pos ha1 (by positivity))
  have hlamL_le1 : lamL ≤ 1 := min_le_left _ _
  have hlamL_leM : lamL ≤ phaseA1 a γ / (2 * M) := min_le_right _ _
  have hP_lamL : 0 < (phaseCubic a γ).eval lamL := by
    rw [hQ_eq lamL hlamL_pos]
    refine mul_pos (pow_pos hlamL_pos 2) ?_
    dsimp [Q]
    have hdiv : 2 * M ≤ phaseA1 a γ / lamL :=
      (le_div_iff₀ hlamL_pos).mpr
        (by simpa [mul_comm] using (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp hlamL_leM)
    have habs3 : -(lamL * |phaseA3 a γ|) ≤ phaseA3 a γ * lamL := by
      have h1 := neg_abs_le (phaseA3 a γ * lamL)
      rwa [abs_mul, abs_of_pos hlamL_pos, mul_comm] at h1
    have hle3 : lamL * |phaseA3 a γ| ≤ |phaseA3 a γ| :=
      mul_le_of_le_one_left (abs_nonneg _) hlamL_le1
    have habs2 : -|phaseA2 a γ| ≤ phaseA2 a γ := neg_abs_le _
    have h0_nn : 0 ≤ phaseA0 a / lamL ^ 2 := div_nonneg ha0 (sq_nonneg _)
    dsimp [M] at hdiv
    linarith
  let lamU : ℝ := max (lamL + 1) ((|phaseA2 a γ| + phaseA1 a γ + phaseA0 a + 1) / (-phaseA3 a γ))
  have hlamL_lt_U : lamL < lamU := lt_of_lt_of_le (lt_add_one lamL) (le_max_left _ _)
  have hlamU_ge1 : 1 ≤ lamU := le_trans (by linarith) (le_max_left _ _)
  have hlamU_pos : 0 < lamU := by linarith
  have hP_lamU : (phaseCubic a γ).eval lamU < 0 := by
    rw [hQ_eq lamU hlamU_pos]
    refine mul_neg_of_pos_of_neg (pow_pos hlamU_pos 2) ?_
    dsimp [Q]
    have hge : (|phaseA2 a γ| + phaseA1 a γ + phaseA0 a + 1) / (-phaseA3 a γ) ≤ lamU :=
      le_max_right _ _
    have hmul : |phaseA2 a γ| + phaseA1 a γ + phaseA0 a + 1 ≤ lamU * (-phaseA3 a γ) :=
      (div_le_iff₀ (neg_pos.mpr h3)).mp hge
    have hd1 : phaseA1 a γ / lamU ≤ phaseA1 a γ := div_le_self ha1.le hlamU_ge1
    have hd0 : phaseA0 a / lamU ^ 2 ≤ phaseA0 a :=
      div_le_self ha0 (one_le_pow₀ hlamU_ge1)
    have habs2 : phaseA2 a γ ≤ |phaseA2 a γ| := le_abs_self _
    linarith
  have hcont : ContinuousOn (fun t ↦ (phaseCubic a γ).eval t) (Set.Icc lamL lamU) :=
    (phaseCubic a γ).continuousOn
  obtain ⟨lamStar, hmem, hroot⟩ :=
    intermediate_value_Icc' hlamL_lt_U.le hcont ⟨hP_lamU.le, hP_lamL.le⟩
  dsimp only at hroot
  have hlamStar_pos : 0 < lamStar := lt_of_lt_of_le hlamL_pos hmem.1
  have hQ_star : Q lamStar = 0 := by
    have h0 := hQ_eq lamStar hlamStar_pos
    rw [hroot] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (pow_ne_zero 2 hlamStar_pos.ne')
  have hpos_lt : ∀ lam : ℝ, 0 < lam → lam < lamStar → 0 < (phaseCubic a γ).eval lam := by
    intro lam hlam hlt
    rw [hQ_eq lam hlam]
    exact mul_pos (pow_pos hlam 2) (by rw [← hQ_star]; exact hQ_anti hlam hlamStar_pos hlt)
  have hneg_gt : ∀ lam : ℝ, lamStar < lam → (phaseCubic a γ).eval lam < 0 := by
    intro lam hgt
    have hlam : 0 < lam := lt_trans hlamStar_pos hgt
    rw [hQ_eq lam hlam]
    exact mul_neg_of_pos_of_neg (pow_pos hlam 2)
      (by rw [← hQ_star]; exact hQ_anti hlamStar_pos hlam hgt)
  have huniq_root : ∀ lam : ℝ, 0 < lam → (phaseCubic a γ).eval lam = 0 → lam = lamStar := by
    intro lam hlam hz
    rcases lt_trichotomy lam lamStar with hlt | heq | hgt
    · exact False.elim ((hpos_lt lam hlam hlt).ne' hz)
    · exact heq
    · exact False.elim ((hneg_gt lam hgt).ne hz)
  have hthresh : phaseThreshold a γ = ENNReal.ofReal lamStar := by
    have hpc_ne : phaseCubic a γ ≠ 0 := fun hz ↦ hne (phaseCubic_eq_zero_iff.mp hz)
    simp only [phaseThreshold_def, hpc_ne, ↓reduceIte]
    have hset :
        {μ : ℝ≥0∞ | ∃ lam : ℝ, 0 < lam ∧ (phaseCubic a γ).eval lam = 0 ∧
          μ = ENNReal.ofReal lam} = {ENNReal.ofReal lamStar} := by
      ext μ
      rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨lam, hlam, hz, hμ⟩ ↦ hμ.trans (congrArg ENNReal.ofReal (huniq_root lam hlam hz)),
        fun hμ ↦ ⟨lamStar, hlamStar_pos, hroot, hμ⟩⟩
    rw [hset, sInf_singleton]
  exact ⟨lamStar, ⟨hlamStar_pos, hroot, hpos_lt, hneg_gt, hthresh⟩,
    fun y hy ↦ huniq_root y hy.1 hy.2.1⟩

/-- **Infinite-threshold characterization**: for `a ≥ 0`, `phaseThreshold a γ = ⊤` if and only if
`(a, γ) = (0, -1)` or `0 ≤ phaseA3 a γ`. -/
theorem phaseThreshold_eq_top_iff {a : ℝ} (ha : 0 ≤ a) {γ : ℝ} :
    phaseThreshold a γ = ⊤ ↔ (a = 0 ∧ γ = -1) ∨ 0 ≤ phaseA3 a γ := by
  constructor
  · intro htop
    by_cases hdeg : a = 0 ∧ γ = -1
    · exact Or.inl hdeg
    · refine Or.inr ?_
      by_contra hneg
      push Not at hneg
      obtain ⟨lamStar, ⟨_, _, _, _, hth⟩, _⟩ :=
        existsUnique_pos_root_phaseCubic_of_phaseA3_neg ha hneg
      rw [hth] at htop
      exact ENNReal.ofReal_ne_top htop
  · rintro (⟨rfl, rfl⟩ | h3)
    · exact phaseThreshold_zero_neg_one
    · by_cases hdeg : a = 0 ∧ γ = -1
      · rcases hdeg with ⟨rfl, rfl⟩
        exact phaseThreshold_zero_neg_one
      · have hpc_ne : phaseCubic a γ ≠ 0 := fun hz ↦ hdeg (phaseCubic_eq_zero_iff.mp hz)
        simp only [phaseThreshold_def, hpc_ne, ↓reduceIte]
        have hempty :
            {μ : ℝ≥0∞ | ∃ lam : ℝ, 0 < lam ∧ (phaseCubic a γ).eval lam = 0 ∧
              μ = ENNReal.ofReal lam} = ∅ := by
          ext μ
          rw [Set.mem_ofPred_eq]
          simp only [Set.mem_empty_iff_false, iff_false]
          rintro ⟨lam, hlam, hz, _⟩
          exact (eval_phaseCubic_pos_of_phaseA3_nonneg ha hdeg h3 hlam).ne' hz
        rw [hempty, sInf_empty]

/-- For `a ≥ 0`, `(a, γ) ≠ (0, -1)`, and `lam > 0`, `ENNReal.ofReal lam < phaseThreshold a γ`
holds if and only if `0 < (phaseCubic a γ).eval lam`. -/
theorem ofReal_lt_phaseThreshold_iff {a : ℝ} (ha : 0 ≤ a) {γ : ℝ} (hne : ¬ (a = 0 ∧ γ = -1))
    {lam : ℝ} (hlam : 0 < lam) :
    ENNReal.ofReal lam < phaseThreshold a γ ↔ 0 < (phaseCubic a γ).eval lam := by
  rcases le_or_gt 0 (phaseA3 a γ) with h3 | h3
  · have htop : phaseThreshold a γ = ⊤ := (phaseThreshold_eq_top_iff ha).mpr (Or.inr h3)
    rw [htop]
    exact ⟨fun _ ↦ eval_phaseCubic_pos_of_phaseA3_nonneg ha hne h3 hlam,
      fun _ ↦ ENNReal.ofReal_lt_top⟩
  · obtain ⟨lamStar, ⟨hstar_pos, hroot, hpos_lt, hneg_gt, hth⟩, _⟩ :=
      existsUnique_pos_root_phaseCubic_of_phaseA3_neg ha h3
    rw [hth, ENNReal.ofReal_lt_ofReal_iff hstar_pos]
    constructor
    · exact hpos_lt lam hlam
    · intro hpos
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · exact hpos.ne' hroot
      · exact not_lt_of_gt hpos (hneg_gt lam hgt)

/-- For `a ≥ 0`, `phaseThreshold a γ < ENNReal.ofReal lam` holds if and only if `0 < lam` and
`(phaseCubic a γ).eval lam < 0`. -/
theorem phaseThreshold_lt_ofReal_iff {a : ℝ} (ha : 0 ≤ a) {γ lam : ℝ} :
    phaseThreshold a γ < ENNReal.ofReal lam ↔ 0 < lam ∧ (phaseCubic a γ).eval lam < 0 := by
  by_cases hdeg : a = 0 ∧ γ = -1
  · rcases hdeg with ⟨rfl, rfl⟩
    rw [phaseThreshold_zero_neg_one, phaseCubic_eq_zero_iff.mpr ⟨rfl, rfl⟩, Polynomial.eval_zero]
    simp
  · rcases le_or_gt 0 (phaseA3 a γ) with h3 | h3
    · have htop : phaseThreshold a γ = ⊤ := (phaseThreshold_eq_top_iff ha).mpr (Or.inr h3)
      rw [htop]
      simp only [not_top_lt, false_iff, not_and, not_lt]
      intro hlam
      exact (eval_phaseCubic_pos_of_phaseA3_nonneg ha hdeg h3 hlam).le
    · obtain ⟨lamStar, ⟨hstar_pos, hroot, hpos_lt, hneg_gt, hth⟩, _⟩ :=
        existsUnique_pos_root_phaseCubic_of_phaseA3_neg ha h3
      rw [hth]
      constructor
      · intro hlt
        have hlam : 0 < lam := by
          by_contra hle
          push Not at hle
          rw [ENNReal.ofReal_of_nonpos hle] at hlt
          exact not_lt_zero hlt
        have hgt : lamStar < lam := (ENNReal.ofReal_lt_ofReal_iff hlam).mp hlt
        exact ⟨hlam, hneg_gt lam hgt⟩
      · rintro ⟨hlam, hneg⟩
        rw [ENNReal.ofReal_lt_ofReal_iff hlam]
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hneg.ne hroot
        · exact not_lt_of_gt (hpos_lt lam hlam hlt) hneg

private lemma norm_const_lt_norm_lead_normalPlane {a : ℝ} (ha : 0 ≤ a) {γ lam : ℝ}
    (hlam : 0 < lam) (hP : 0 ≤ (phaseCubic a γ).eval lam) :
    ‖(-Complex.I * (lam : ℂ))‖ <
      ‖(1 : ℂ) + (lam : ℂ) * ((a : ℂ) + (γ : ℂ) * Complex.I)‖ := by
  let D : ℝ → ℝ := fun t ↦ (1 + a * t) ^ 2 + (γ ^ 2 - 1) * t ^ 2
  suffices hD_pos : 0 < D lam by
    have hsq :
        ‖(-Complex.I * (lam : ℂ))‖ ^ 2 <
          ‖(1 : ℂ) + (lam : ℂ) * ((a : ℂ) + (γ : ℂ) * Complex.I)‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      dsimp [D] at hD_pos
      nlinarith
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hP_nonneg_on : ∀ t ∈ Set.Icc (0 : ℝ) lam, 0 < t → 0 ≤ (phaseCubic a γ).eval t := by
    intro t ht ht_pos
    by_cases hdeg : a = 0 ∧ γ = -1
    · rcases hdeg with ⟨rfl, rfl⟩
      rw [phaseCubic_eq_zero_iff.mpr ⟨rfl, rfl⟩, Polynomial.eval_zero]
    · rcases le_or_gt 0 (phaseA3 a γ) with h3 | h3
      · exact (eval_phaseCubic_pos_of_phaseA3_nonneg ha hdeg h3 ht_pos).le
      · obtain ⟨lamStar, ⟨_, _, hpos_lt, hneg_gt, _⟩, _⟩ :=
          existsUnique_pos_root_phaseCubic_of_phaseA3_neg ha h3
        have hlam_le : lam ≤ lamStar := by
          by_contra hgt
          push Not at hgt
          exact not_lt_of_ge hP (hneg_gt lam hgt)
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact hP
        · exact (hpos_lt t ht_pos (lt_of_lt_of_le hlt hlam_le)).le
  have hD_ne : ∀ t ∈ Set.Icc (0 : ℝ) lam, D t ≠ 0 := by
    intro t ht hDt0
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · dsimp [D] at hDt0
      norm_num at hDt0
    · have hid := mul_eval_phaseCubic_eq_sq_sub a γ t
      have hDt_sq : (D t) ^ 2 = 0 := by rw [hDt0]; norm_num
      have hid0 :
          t * (phaseCubic a γ).eval t =
            -((1 + a * t - 2 * (1 + γ) * t ^ 2) ^ 2 + t ^ 2 * (1 + γ + 2 * a * t) ^ 2) := by
        dsimp [D] at hDt_sq
        linarith
      have hnn : 0 ≤ t * (phaseCubic a γ).eval t :=
        mul_nonneg ht_pos.le (hP_nonneg_on t ht ht_pos)
      have hs1 : 1 + a * t - 2 * (1 + γ) * t ^ 2 = 0 := by
        nlinarith [sq_nonneg (1 + a * t - 2 * (1 + γ) * t ^ 2),
          sq_nonneg (t * (1 + γ + 2 * a * t))]
      have hs2 : t * (1 + γ + 2 * a * t) = 0 := by
        nlinarith [sq_nonneg (1 + a * t - 2 * (1 + γ) * t ^ 2),
          sq_nonneg (t * (1 + γ + 2 * a * t))]
      have hγ_eq : 1 + γ = -2 * a * t := by
        have h20 := (mul_eq_zero.mp hs2).resolve_left ht_pos.ne'
        linarith
      rw [hγ_eq] at hs1
      nlinarith [mul_nonneg ha ht_pos.le, pow_pos ht_pos 3]
  by_contra hle
  push Not at hle
  have hD_cont : ContinuousOn D (Set.Icc 0 lam) := by
    dsimp [D]
    fun_prop
  have hD0 : (0 : ℝ) ≤ D 0 := by dsimp [D]; norm_num
  obtain ⟨t, ht_mem, ht0⟩ := intermediate_value_Icc' hlam.le hD_cont ⟨hle, hD0⟩
  exact hD_ne t ht_mem ht0

/-! ### 3. Complete Phase-Diagram Convergence, Boundary Oscillation, and Divergence -/

/-- **Degenerate semisimple convergence at `(a, γ) = (0, -1)`**: for every `lam > 0`, the
characteristic quadratic has simple root `r₁ = 1` and subdominant root
`r₂ = -(i lam) / (1 - i lam)` of modulus `lam / √(1 + lam ^ 2) < 1`, and for every initial pair
`(x₀, xPrev)`, `frbIter (normalPlaneOp 0 (-1)) ⇑planeRotJ lam x₀ xPrev` converges to an element of
`zeroSet (opAdd (normalPlaneOp 0 (-1)) (ofFun ⇑planeRotJ))` (`= Set.univ`). -/
theorem tendsto_frbIter_normalPlaneOp_zero_neg_one {lam : ℝ} (hlam : 0 < lam)
    (x₀ xPrev : EuclideanSpace ℝ (Fin 2)) :
    let r₂ : ℂ := -(Complex.I * (lam : ℂ)) / (1 - Complex.I * (lam : ℂ))
    ‖r₂‖ = lam / Real.sqrt (1 + lam ^ 2) ∧ ‖r₂‖ < 1 ∧
      ∃ xStar ∈ zeroSet (opAdd (normalPlaneOp 0 (-1)) (ofFun ⇑planeRotJ)),
        Tendsto (frbIter (normalPlaneOp 0 (-1)) ⇑planeRotJ lam x₀ xPrev) atTop (𝓝 xStar) := by
  dsimp only
  let r₂ : ℂ := -(Complex.I * (lam : ℂ)) / (1 - Complex.I * (lam : ℂ))
  have hden_norm : ‖(1 : ℂ) - Complex.I * (lam : ℂ)‖ = Real.sqrt (1 + lam ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    congr 1
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.ofReal_re, Complex.I_im, one_mul, Complex.ofReal_im, mul_zero, sub_self, sub_zero,
      Complex.sub_im, Complex.one_im, Complex.mul_im, zero_add, zero_sub]
    ring
  have hr₂_norm : ‖r₂‖ = lam / Real.sqrt (1 + lam ^ 2) := by
    dsimp [r₂]
    rw [norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hlam, hden_norm]
  have hr₂_lt : ‖r₂‖ < 1 := by
    rw [hr₂_norm, div_lt_one (Real.sqrt_pos.mpr (by positivity))]
    rw [← sq_lt_sq₀ hlam.le (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    linarith
  have hden_ne : (1 : ℂ) - Complex.I * (lam : ℂ) ≠ 0 := by
    have h := one_add_mul_normalComplex_ne_zero (le_refl (0 : ℝ)) (-1) hlam
    convert h using 1
    push_cast
    ring
  have hd_eq :
      (1 : ℂ) + (lam : ℂ) * (((0 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) =
        1 - Complex.I * (lam : ℂ) := by
    push_cast
    ring
  have hα :
      (1 - 2 * Complex.I * (lam : ℂ)) /
          (1 + (lam : ℂ) * (((0 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I)) = 1 + r₂ := by
    rw [hd_eq]
    dsimp [r₂]
    field_simp [hden_ne]
    ring
  have hβ :
      (Complex.I * (lam : ℂ)) /
          (1 + (lam : ℂ) * (((0 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I)) = -r₂ := by
    rw [hd_eq]
    dsimp [r₂]
    ring
  let w : ℂ := (planeComplexEquiv x₀ - r₂ * planeComplexEquiv xPrev) / (1 - r₂)
  have hc :
      Tendsto
        (fun k ↦ planeComplexEquiv (frbIter (normalPlaneOp 0 (-1)) ⇑planeRotJ lam x₀ xPrev k))
        atTop (𝓝 w) := by
    have ht := Complex.tendsto_twoStepRec_of_one_and_norm_lt_one hr₂_lt
      (planeComplexEquiv x₀) (planeComplexEquiv xPrev)
    refine ht.congr fun k ↦ ?_
    rw [planeComplexEquiv_frbIter_normalPlaneOp le_rfl (-1) hlam x₀ xPrev k, hα, hβ]
  refine ⟨hr₂_norm, hr₂_lt, planeComplexEquiv.symm w, ?_, ?_⟩
  · rw [zeroSet_opAdd_normalPlaneOp_zero_neg_one_planeRotJ]
    exact Set.mem_univ _
  · rw [tendsto_plane_iff_tendsto_planeComplexEquiv, planeComplexEquiv.apply_symm_apply]
    exact hc

/-- **Subcritical convergence to `0` away from `(0, -1)`**: for `a ≥ 0`, `(a, γ) ≠ (0, -1)`,
`lam > 0`, and `ENNReal.ofReal lam < phaseThreshold a γ`, every FRB trajectory on
`A = normalPlaneOp a γ`, `B = planeRotJ` converges to `0`. -/
theorem tendsto_zero_frbIter_normalPlaneOp_of_lt_phaseThreshold {a : ℝ} (ha : 0 ≤ a) {γ : ℝ}
    (hne : ¬ (a = 0 ∧ γ = -1)) {lam : ℝ} (hlam₀ : 0 < lam)
    (hlam : ENNReal.ofReal lam < phaseThreshold a γ)
    (x₀ xPrev : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (frbIter (normalPlaneOp a γ) ⇑planeRotJ lam x₀ xPrev) atTop (𝓝 0) := by
  have hP_pos : 0 < (phaseCubic a γ).eval lam :=
    (ofReal_lt_phaseThreshold_iff ha hne hlam₀).mp hlam
  have hp₂ : (1 : ℂ) + (lam : ℂ) * ((a : ℂ) + (γ : ℂ) * Complex.I) ≠ 0 :=
    one_add_mul_normalComplex_ne_zero ha γ hlam₀
  have h02 :
      ‖(-Complex.I * (lam : ℂ))‖ <
        ‖(1 : ℂ) + (lam : ℂ) * ((a : ℂ) + (γ : ℂ) * Complex.I)‖ :=
    norm_const_lt_norm_lead_normalPlane ha hlam₀ hP_pos.le
  have hsc :
      0 < Complex.schurCohnBezoutian
        (1 + (lam : ℂ) * ((a : ℂ) + (γ : ℂ) * Complex.I))
        (-(1 - 2 * Complex.I * (lam : ℂ)))
        (-Complex.I * (lam : ℂ)) := by
    rw [schurCohnBezoutian_normalPlane]
    exact mul_pos hlam₀ hP_pos
  have hc :=
    Complex.tendsto_twoStepRec_zero_of_schurCohn hp₂ h02 hsc
      (planeComplexEquiv x₀) (planeComplexEquiv xPrev)
  rw [tendsto_plane_iff_tendsto_planeComplexEquiv, map_zero]
  refine hc.congr fun k ↦ ?_
  rw [planeComplexEquiv_frbIter_normalPlaneOp ha γ hlam₀ x₀ xPrev k, neg_neg, neg_mul, neg_neg]

/-- **Subcritical phase-diagram convergence theorem**: for all `a ≥ 0`, `γ : ℝ`, `lam > 0` with
`ENNReal.ofReal lam < phaseThreshold a γ`, and all initial pairs `(x₀, xPrev)`, the FRB sequence
(and identically RFB) converges to a zero in
`zeroSet (opAdd (normalPlaneOp a γ) (ofFun ⇑planeRotJ))`. -/
theorem tendsto_frbIter_normalPlaneOp_of_lt_phaseThreshold {a : ℝ} (ha : 0 ≤ a) (γ : ℝ)
    {lam : ℝ} (hlam₀ : 0 < lam) (hlam : ENNReal.ofReal lam < phaseThreshold a γ)
    (x₀ xPrev : EuclideanSpace ℝ (Fin 2)) :
    ∃ xStar ∈ zeroSet (opAdd (normalPlaneOp a γ) (ofFun ⇑planeRotJ)),
      Tendsto (frbIter (normalPlaneOp a γ) ⇑planeRotJ lam x₀ xPrev) atTop (𝓝 xStar) := by
  by_cases hdeg : a = 0 ∧ γ = -1
  · rcases hdeg with ⟨rfl, rfl⟩
    exact (tendsto_frbIter_normalPlaneOp_zero_neg_one hlam₀ x₀ xPrev).2.2
  · refine ⟨0, ?_,
      tendsto_zero_frbIter_normalPlaneOp_of_lt_phaseThreshold ha hdeg hlam₀ hlam x₀ xPrev⟩
    rw [zeroSet_opAdd_normalPlaneOp_planeRotJ hdeg]
    exact Set.mem_singleton 0

private lemma vieta_frb_normalPlane {p₂ p₁ p₀ r₁ r₂ : ℂ} (hp₂ : p₂ ≠ 0)
    (hfac : ∀ r : ℂ, p₂ * r ^ 2 + p₁ * r + p₀ = p₂ * (r - r₁) * (r - r₂)) :
    (-p₁ / p₂ = r₁ + r₂) ∧ (-p₀ / p₂ = -(r₁ * r₂)) := by
  have hcoeff1 : p₁ = -p₂ * (r₁ + r₂) := by
    have h0 := hfac 0
    have h1 := hfac 1
    linear_combination h1 - h0
  have hcoeff0 : p₀ = p₂ * (r₁ * r₂) := by
    have h0 := hfac 0
    linear_combination h0
  constructor
  · rw [hcoeff1]
    field_simp [hp₂]
  · rw [hcoeff0]
    field_simp [hp₂]

/-- **Supercritical phase-diagram geometric divergence theorem**: for all `a ≥ 0`, `γ : ℝ`, and
`lam : ℝ` satisfying `phaseThreshold a γ < ENNReal.ofReal lam`, there exist an expansion rate
`ρ > 1` and an open, dense initial-data set `U` (containing `(x₀, 0)` and `(x₀, x₀)` for every
`x₀ ≠ 0`) on which `frbIter` (and `rfbIter`) grows geometrically as `c * ρ ^ k` and diverges in
norm to `+∞`. -/
theorem geom_diverge_frbIter_normalPlaneOp_of_gt_phaseThreshold {a : ℝ} (ha : 0 ≤ a) (γ : ℝ)
    {lam : ℝ} (hlam : phaseThreshold a γ < ENNReal.ofReal lam) :
    ∃ ρ > 1, ∃ U : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      IsOpen U ∧ Dense U ∧
      (∀ x₀ : EuclideanSpace ℝ (Fin 2), x₀ ≠ 0 → (x₀, 0) ∈ U ∧ (x₀, x₀) ∈ U) ∧
      ∀ p ∈ U,
        (∃ c > 0, ∃ N : ℕ, ∀ k ≥ N,
          c * ρ ^ k ≤ ‖frbIter (normalPlaneOp a γ) ⇑planeRotJ lam p.1 p.2 k‖) ∧
        Tendsto (fun k : ℕ ↦ ‖frbIter (normalPlaneOp a γ) ⇑planeRotJ lam p.1 p.2 k‖)
          atTop atTop ∧
        ¬ ∃ xStar : EuclideanSpace ℝ (Fin 2),
          Tendsto (frbIter (normalPlaneOp a γ) ⇑planeRotJ lam p.1 p.2) atTop (𝓝 xStar) := by
  obtain ⟨hlam₀, hP_neg⟩ := (phaseThreshold_lt_ofReal_iff ha).mp hlam
  let p₂ : ℂ := 1 + (lam : ℂ) * ((a : ℂ) + (γ : ℂ) * Complex.I)
  let p₁ : ℂ := -(1 - 2 * Complex.I * (lam : ℂ))
  let p₀ : ℂ := -Complex.I * (lam : ℂ)
  have hp₂ : p₂ ≠ 0 := one_add_mul_normalComplex_ne_zero ha γ hlam₀
  have hsc_neg : Complex.schurCohnBezoutian p₂ p₁ p₀ < 0 := by
    dsimp [p₂, p₁, p₀]
    rw [schurCohnBezoutian_normalPlane]
    exact mul_neg_of_pos_of_neg hlam₀ hP_neg
  obtain ⟨r₁, r₂, _, hfac, hr₁_gt, hr₂_lt⟩ :=
    Complex.exists_distinct_roots_saddle_of_schurCohnBezoutian_neg hp₂ hsc_neg
  obtain ⟨hα0, hβ0⟩ := vieta_frb_normalPlane hp₂ hfac
  have hα : (1 - 2 * Complex.I * (lam : ℂ)) / p₂ = r₁ + r₂ := by
    simpa only [p₁, neg_neg] using hα0
  have hβ : (Complex.I * (lam : ℂ)) / p₂ = -(r₁ * r₂) := by
    simpa only [p₀, neg_mul, neg_neg] using hβ0
  have hr₂_ne1 : r₂ ≠ 1 := fun heq ↦ by simp [heq] at hr₂_lt
  refine ⟨‖r₁‖, hr₁_gt, planeGenericPairSet r₂, isOpen_planeGenericPairSet r₂,
    dense_planeGenericPairSet r₂,
    fun x₀ hx₀ ↦ ⟨mem_planeGenericPairSet_zero_right hx₀ r₂,
      mem_planeGenericPairSet_diag hx₀ hr₂_ne1⟩,
    fun p hp ↦ ?_⟩
  have hpc : (planeComplexEquiv p.1, planeComplexEquiv p.2) ∈ Complex.genericTwoStepSet r₂ :=
    mem_planeGenericPairSet_iff.mp hp
  have hnorm_eq : ∀ k : ℕ,
      ‖frbIter (normalPlaneOp a γ) ⇑planeRotJ lam p.1 p.2 k‖ =
        ‖Complex.twoStepRec ((1 - 2 * Complex.I * (lam : ℂ)) / p₂)
          ((Complex.I * (lam : ℂ)) / p₂) (planeComplexEquiv p.1) (planeComplexEquiv p.2) k‖ := by
    intro k
    rw [← norm_planeComplexEquiv, planeComplexEquiv_frbIter_normalPlaneOp ha γ hlam₀ p.1 p.2 k]
  obtain ⟨c, hc, N, hN⟩ :=
    Complex.exists_geom_lower_bound_twoStepRec_of_saddle hr₁_gt hr₂_lt hα hβ hpc
  have hdiv := Complex.tendsto_norm_twoStepRec_atTop_of_saddle hr₁_gt hr₂_lt hα hβ hpc
  have hnot := Complex.not_exists_tendsto_twoStepRec_of_saddle hr₁_gt hr₂_lt hα hβ hpc
  refine ⟨⟨c, hc, N, fun k hk ↦ by rw [hnorm_eq k]; exact hN k hk⟩,
    hdiv.congr fun k ↦ (hnorm_eq k).symm, ?_⟩
  rw [exists_tendsto_plane_iff]
  rintro ⟨w, hw⟩
  exact hnot ⟨w, hw.congr fun k ↦ planeComplexEquiv_frbIter_normalPlaneOp ha γ hlam₀ p.1 p.2 k⟩

/-- **Boundary non-convergence at finite thresholds $\lambda = \lambda^\star(a, \gamma)$**: if
`a ≥ 0`, `lam > 0`, and `phaseThreshold a γ = ENNReal.ofReal lam`, then on an open, dense
initial-data set `U` (containing `(x₀, 0)` and `(x₀, x₀)` for every `x₀ ≠ 0`), `frbIter` (and
`rfbIter`) fails to converge to any point in `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_converge_frbIter_normalPlaneOp_at_phaseThreshold {a : ℝ} (ha : 0 ≤ a) (γ : ℝ)
    {lam : ℝ} (hlam₀ : 0 < lam) (hbd : phaseThreshold a γ = ENNReal.ofReal lam) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      IsOpen U ∧ Dense U ∧
      (∀ x₀ : EuclideanSpace ℝ (Fin 2), x₀ ≠ 0 → (x₀, 0) ∈ U ∧ (x₀, x₀) ∈ U) ∧
      ∀ p ∈ U, ¬ ∃ xStar : EuclideanSpace ℝ (Fin 2),
        Tendsto (frbIter (normalPlaneOp a γ) ⇑planeRotJ lam p.1 p.2) atTop (𝓝 xStar) := by
  have hnot_top : phaseThreshold a γ ≠ ⊤ := by rw [hbd]; exact ENNReal.ofReal_ne_top
  have hne : ¬ (a = 0 ∧ γ = -1) := fun hdeg ↦
    hnot_top ((phaseThreshold_eq_top_iff ha).mpr (Or.inl hdeg))
  have h3 : phaseA3 a γ < 0 := by
    by_contra hge; push Not at hge
    exact hnot_top ((phaseThreshold_eq_top_iff ha).mpr (Or.inr hge))
  obtain ⟨lamStar, ⟨hstar_pos, hroot, _, _, hth⟩, _⟩ :=
    existsUnique_pos_root_phaseCubic_of_phaseA3_neg ha h3
  have hlam_eq : lam = lamStar :=
    (ENNReal.ofReal_eq_ofReal_iff hlam₀.le hstar_pos.le).mp (hbd.symm.trans hth)
  subst hlam_eq
  let p₂ : ℂ := 1 + (lam : ℂ) * ((a : ℂ) + (γ : ℂ) * Complex.I)
  let p₁ : ℂ := -(1 - 2 * Complex.I * (lam : ℂ))
  let p₀ : ℂ := -Complex.I * (lam : ℂ)
  have hp₂ : p₂ ≠ 0 := one_add_mul_normalComplex_ne_zero ha γ hlam₀
  have h02 : ‖p₀‖ < ‖p₂‖ := norm_const_lt_norm_lead_normalPlane ha hlam₀ hroot.ge
  have hsc0 : Complex.schurCohnBezoutian p₂ p₁ p₀ = 0 := by
    dsimp [p₂, p₁, p₀]; rw [schurCohnBezoutian_normalPlane, hroot, mul_zero]
  obtain ⟨r₁, r₂, _, hfac, hr₁_norm, _, hr₂_lt⟩ :=
    Complex.exists_distinct_roots_unitCircle_of_schurCohnBezoutian_eq_zero hp₂ h02 hsc0
  have hr₁_ne1 : r₁ ≠ 1 := by
    intro hr1
    have hev1 := hfac 1
    rw [hr1, sub_self, mul_zero, zero_mul] at hev1
    have hsum :
        p₂ * 1 ^ 2 + p₁ * 1 + p₀ = (lam : ℂ) * ((a : ℂ) + ((γ + 1 : ℝ) : ℂ) * Complex.I) := by
      dsimp [p₂, p₁, p₀]; push_cast; ring
    rw [hsum] at hev1
    have hz : (a : ℂ) + ((γ + 1 : ℝ) : ℂ) * Complex.I = 0 :=
      (mul_eq_zero.mp hev1).resolve_left (Complex.ofReal_ne_zero.mpr hlam₀.ne')
    have ha0 : a = 0 := by simpa using congrArg Complex.re hz
    have him : γ + 1 = 0 := by simpa using congrArg Complex.im hz
    exact hne ⟨ha0, by linarith⟩
  obtain ⟨hα0, hβ0⟩ := vieta_frb_normalPlane hp₂ hfac
  have hα : (1 - 2 * Complex.I * (lam : ℂ)) / p₂ = r₁ + r₂ := by
    simpa only [p₁, neg_neg] using hα0
  have hβ : (Complex.I * (lam : ℂ)) / p₂ = -(r₁ * r₂) := by
    simpa only [p₀, neg_mul, neg_neg] using hβ0
  have hr₂_ne1 : r₂ ≠ 1 := fun heq ↦ by simp [heq] at hr₂_lt
  refine ⟨planeGenericPairSet r₂, isOpen_planeGenericPairSet r₂, dense_planeGenericPairSet r₂,
    fun x₀ hx₀ ↦ ⟨mem_planeGenericPairSet_zero_right hx₀ r₂,
      mem_planeGenericPairSet_diag hx₀ hr₂_ne1⟩,
    fun p hp hex ↦ ?_⟩
  have hpc : (planeComplexEquiv p.1, planeComplexEquiv p.2) ∈ Complex.genericTwoStepSet r₂ :=
    mem_planeGenericPairSet_iff.mp hp
  have hnot :=
    Complex.not_exists_tendsto_twoStepRec_of_unitCircle hr₁_norm hr₁_ne1 hr₂_lt hα hβ hpc
  obtain ⟨w, hw⟩ := exists_tendsto_plane_iff.mp hex
  exact hnot ⟨w, hw.congr fun k ↦ planeComplexEquiv_frbIter_normalPlaneOp ha γ hlam₀ p.1 p.2 k⟩

/-! ### 4. Global Worst-Case Minimum $\lambda^\star(0, 1) = 1/2$ -/

/-- Exact sum-of-nonnegative-terms identity at $\lambda = 1/2$:
`8 * (phaseCubic a γ).eval (1 / 2) =`
`a ^ 4 + 8 * a ^ 3 + (14 + 2 * γ ^ 2) * a ^ 2 + 8 * (1 + γ ^ 2) * a + (γ ^ 2 - 1) ^ 2`. -/
theorem eight_mul_eval_phaseCubic_half (a γ : ℝ) :
    8 * (phaseCubic a γ).eval (1 / 2) =
      a ^ 4 + 8 * a ^ 3 + (14 + 2 * γ ^ 2) * a ^ 2 + 8 * (1 + γ ^ 2) * a +
        (γ ^ 2 - 1) ^ 2 := by
  rw [eval_phaseCubic, phaseA3_def, phaseA2_def, phaseA1_def, phaseA0_def]
  ring

/-- At the matched skew `(a, γ) = (0, 1)`, the exact stability threshold is `1 / 2`. -/
@[simp]
theorem phaseThreshold_zero_one : phaseThreshold 0 1 = ENNReal.ofReal (1 / 2) := by
  have h3 : phaseA3 0 1 < 0 := by norm_num [phaseA3_def]
  obtain ⟨lamStar, ⟨_, _, hpos_lt, hneg_gt, hth⟩, _⟩ :=
    existsUnique_pos_root_phaseCubic_of_phaseA3_neg (le_refl (0 : ℝ)) h3
  have hhalf_root : (phaseCubic 0 1).eval (1 / 2) = 0 := by
    have h8 := eight_mul_eval_phaseCubic_half 0 1
    linarith
  have heq : (1 / 2 : ℝ) = lamStar := by
    rcases lt_trichotomy (1 / 2) lamStar with hlt | heq | hgt
    · exact False.elim ((hpos_lt (1 / 2) (by norm_num) hlt).ne' hhalf_root)
    · exact heq
    · exact False.elim ((hneg_gt (1 / 2) hgt).ne hhalf_root)
  rw [hth, ← heq]

/-- **Global lower bound on `phaseThreshold`**: for all `a ≥ 0` and `γ : ℝ`,
`ENNReal.ofReal (1 / 2) ≤ phaseThreshold a γ`. -/
theorem half_le_phaseThreshold {a : ℝ} (ha : 0 ≤ a) (γ : ℝ) :
    ENNReal.ofReal (1 / 2) ≤ phaseThreshold a γ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨_, hneg⟩ := (phaseThreshold_lt_ofReal_iff ha).mp hlt
  have h8 := eight_mul_eval_phaseCubic_half a γ
  have hnn :
      0 ≤ a ^ 4 + 8 * a ^ 3 + (14 + 2 * γ ^ 2) * a ^ 2 + 8 * (1 + γ ^ 2) * a +
        (γ ^ 2 - 1) ^ 2 := by positivity
  linarith

/-- **Unique global worst case**: for `a ≥ 0`,
`phaseThreshold a γ = ENNReal.ofReal (1 / 2)` holds if and only if `a = 0` and `γ = 1`. -/
theorem phaseThreshold_eq_half_iff {a : ℝ} (ha : 0 ≤ a) {γ : ℝ} :
    phaseThreshold a γ = ENNReal.ofReal (1 / 2) ↔ a = 0 ∧ γ = 1 := by
  constructor
  · intro heq
    have hdeg : ¬ (a = 0 ∧ γ = -1) := by
      rintro ⟨rfl, rfl⟩
      rw [phaseThreshold_zero_neg_one] at heq
      exact ENNReal.ofReal_ne_top heq.symm
    have hnot_lt : ¬ ENNReal.ofReal (1 / 2) < phaseThreshold a γ := by rw [heq]; exact lt_irrefl _
    rw [ofReal_lt_phaseThreshold_iff ha hdeg (by norm_num)] at hnot_lt
    push Not at hnot_lt
    have h8 := eight_mul_eval_phaseCubic_half a γ
    have ha0 : a = 0 := by
      by_contra hane
      have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm hane)
      have hpos :
          0 < a ^ 4 + 8 * a ^ 3 + (14 + 2 * γ ^ 2) * a ^ 2 + 8 * (1 + γ ^ 2) * a +
            (γ ^ 2 - 1) ^ 2 := by positivity
      linarith
    subst ha0
    have hsq0 : (γ ^ 2 - 1) ^ 2 ≤ 0 := by linarith
    have hγ2 : γ ^ 2 = 1 := by nlinarith [sq_nonneg (γ ^ 2 - 1)]
    have h_or : γ = 1 ∨ γ = -1 := by
      have hfac : (γ - 1) * (γ + 1) = 0 := by linear_combination hγ2
      rcases mul_eq_zero.mp hfac with h1 | hm1
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    exact ⟨rfl, h_or.resolve_right fun hm1 ↦ hdeg ⟨rfl, hm1⟩⟩
  · rintro ⟨rfl, rfl⟩
    exact phaseThreshold_zero_one

/-- **Symmetric part strictly enlarges the stability threshold**: whenever `a > 0`, for every
`γ : ℝ`, `ENNReal.ofReal (1 / 2) < phaseThreshold a γ`. -/
theorem half_lt_phaseThreshold_of_pos {a : ℝ} (ha : 0 < a) (γ : ℝ) :
    ENNReal.ofReal (1 / 2) < phaseThreshold a γ :=
  lt_of_le_of_ne (half_le_phaseThreshold ha.le γ) fun heq ↦
    ha.ne' ((phaseThreshold_eq_half_iff ha.le).mp heq.symm).1

/-- **Global minimum formula**: the infimum of `phaseThreshold a γ` over all `a ≥ 0` and `γ : ℝ`
equals `ENNReal.ofReal (1 / 2)`. -/
theorem sInf_phaseThreshold_halfPlane :
    sInf {μ : ℝ≥0∞ | ∃ a ≥ 0, ∃ γ : ℝ, μ = phaseThreshold a γ} = ENNReal.ofReal (1 / 2) := by
  refine le_antisymm ?_ ?_
  · refine sInf_le ?_
    exact ⟨0, le_rfl, 1, phaseThreshold_zero_one.symm⟩
  · refine le_sInf ?_
    rintro μ ⟨a, ha, γ, rfl⟩
    exact half_le_phaseThreshold ha γ

/-! ### 5. Phase-Diagram Sections (`a = 0`, `(1, 0)`, and Symmetric-Axis Monotonicity) -/

/-- Along the pure skew section `a = 0` for `-1 < γ < 3`,
`phaseThreshold 0 γ = ENNReal.ofReal (1 / Real.sqrt ((1 + γ) * (3 - γ)))`. -/
theorem phaseThreshold_zero_of_mem_Ioo {γ : ℝ} (hγ₁ : -1 < γ) (hγ₂ : γ < 3) :
    phaseThreshold 0 γ = ENNReal.ofReal (1 / Real.sqrt ((1 + γ) * (3 - γ))) := by
  have hprod_pos : 0 < (1 + γ) * (3 - γ) := mul_pos (by linarith) (by linarith)
  have h3 : phaseA3 0 γ < 0 := by
    have hid : phaseA3 0 γ = -((1 + γ) ^ 3 * (3 - γ)) := by rw [phaseA3_def]; ring
    rw [hid]
    exact neg_neg_of_pos (mul_pos (pow_pos (by linarith) 3) (by linarith))
  obtain ⟨lamStar, ⟨_, _, hpos_lt, hneg_gt, hth⟩, _⟩ :=
    existsUnique_pos_root_phaseCubic_of_phaseA3_neg (le_refl (0 : ℝ)) h3
  let c : ℝ := 1 / Real.sqrt ((1 + γ) * (3 - γ))
  have hc_pos : 0 < c := div_pos zero_lt_one (Real.sqrt_pos.mpr hprod_pos)
  have hc_sq : c ^ 2 = 1 / ((1 + γ) * (3 - γ)) := by
    dsimp [c]
    rw [div_pow, one_pow, Real.sq_sqrt hprod_pos.le]
  have hc_root : (phaseCubic 0 γ).eval c = 0 := by
    have hid :
        (phaseCubic 0 γ).eval c =
          (1 + γ) ^ 2 * c * (1 - (1 + γ) * (3 - γ) * c ^ 2) := by
      rw [eval_phaseCubic, phaseA3_def, phaseA2_def, phaseA1_def, phaseA0_def]
      ring
    rw [hid, hc_sq, mul_one_div_cancel hprod_pos.ne', sub_self, mul_zero]
  have heq : c = lamStar := by
    rcases lt_trichotomy c lamStar with hlt | heq | hgt
    · exact False.elim ((hpos_lt c hc_pos hlt).ne' hc_root)
    · exact heq
    · exact False.elim ((hneg_gt c hgt).ne hc_root)
  rw [hth, ← heq]

/-- Along `a = 0` for `γ ≤ -1`, `phaseThreshold 0 γ = ⊤`. -/
theorem phaseThreshold_zero_of_le_neg_one {γ : ℝ} (hγ : γ ≤ -1) :
    phaseThreshold 0 γ = ⊤ := by
  rw [phaseThreshold_eq_top_iff le_rfl]
  rcases eq_or_lt_of_le hγ with rfl | hlt
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr ?_
    have hid : phaseA3 0 γ = (-(γ + 1)) ^ 3 * (3 - γ) := by rw [phaseA3_def]; ring
    rw [hid]
    exact mul_nonneg (pow_nonneg (by linarith) 3) (by linarith)

/-- Along `a = 0` for `3 ≤ γ`, `phaseThreshold 0 γ = ⊤`. -/
theorem phaseThreshold_zero_of_three_le {γ : ℝ} (hγ : 3 ≤ γ) :
    phaseThreshold 0 γ = ⊤ := by
  rw [phaseThreshold_eq_top_iff le_rfl]
  refine Or.inr ?_
  have hid : phaseA3 0 γ = (γ + 1) ^ 3 * (γ - 3) := by rw [phaseA3_def]; ring
  rw [hid]
  exact mul_nonneg (pow_nonneg (by linarith) 3) (by linarith)

/-- At `(a, γ) = (0, 0)` (the reflected-gradient point), `phaseThreshold 0 0 = 1 / √3`. -/
theorem phaseThreshold_zero_zero :
    phaseThreshold 0 0 = ENNReal.ofReal (1 / Real.sqrt 3) := by
  rw [phaseThreshold_zero_of_mem_Ioo (by norm_num) (by norm_num)]
  norm_num

/-- At `(a, γ) = (0, 2)`, `phaseThreshold 0 2 = 1 / √3`. -/
theorem phaseThreshold_zero_two :
    phaseThreshold 0 2 = ENNReal.ofReal (1 / Real.sqrt 3) := by
  rw [phaseThreshold_zero_of_mem_Ioo (by norm_num) (by norm_num)]
  norm_num

/-- Solvable factorization of the phase cubic at `(a, γ) = (1, 0)`:
`phaseCubic 1 0 = -2 * (X - 1) * (2 * X + 1) ^ 2`. -/
theorem phaseCubic_one_zero :
    phaseCubic 1 0 = -2 * (Polynomial.X - 1) * (2 * Polynomial.X + 1) ^ 2 := by
  rw [phaseCubic_def, phaseA3_def, phaseA2_def, phaseA1_def, phaseA0_def]
  norm_num
  simp only [map_ofNat]
  ring

/-- At `(a, γ) = (1, 0)`, the exact stability threshold is `phaseThreshold 1 0 = 1`. -/
theorem phaseThreshold_one_zero : phaseThreshold 1 0 = 1 := by
  have h3 : phaseA3 1 0 < 0 := by norm_num [phaseA3_def]
  obtain ⟨lamStar, ⟨_, _, hpos_lt, hneg_gt, hth⟩, _⟩ :=
    existsUnique_pos_root_phaseCubic_of_phaseA3_neg zero_le_one h3
  have hroot1 : (phaseCubic 1 0).eval 1 = 0 := by
    rw [phaseCubic_one_zero]
    simp
  have heq : (1 : ℝ) = lamStar := by
    rcases lt_trichotomy 1 lamStar with hlt | heq | hgt
    · exact False.elim ((hpos_lt 1 zero_lt_one hlt).ne' hroot1)
    · exact heq
    · exact False.elim ((hneg_gt 1 hgt).ne hroot1)
  rw [hth, ← heq, ENNReal.ofReal_one]

/-- **Strict growth of `phaseThreshold a 0` with `a ≥ 0` on the finite-threshold region**: if
`0 ≤ a₁ < a₂` and `phaseThreshold a₁ 0 < ⊤`, then `phaseThreshold a₁ 0 < phaseThreshold a₂ 0`. -/
theorem strictMono_phaseThreshold_zero_of_lt_top {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (hlt : a₁ < a₂)
    (htop : phaseThreshold a₁ 0 < ⊤) :
    phaseThreshold a₁ 0 < phaseThreshold a₂ 0 := by
  have ha₂ : 0 ≤ a₂ := le_trans ha₁ hlt.le
  have h3 : phaseA3 a₁ 0 < 0 := by
    by_contra hge
    push Not at hge
    have heq := (phaseThreshold_eq_top_iff ha₁ (γ := 0)).mpr (Or.inr hge)
    exact htop.ne heq
  obtain ⟨lam₁, ⟨hlam₁_pos, hroot₁, _, _, hth₁⟩, _⟩ :=
    existsUnique_pos_root_phaseCubic_of_phaseA3_neg ha₁ h3
  rw [hth₁]
  have hne₂ : ¬ (a₂ = 0 ∧ (0 : ℝ) = -1) := by norm_num
  rw [ofReal_lt_phaseThreshold_iff ha₂ hne₂ hlam₁_pos]
  let u₁ : ℝ := a₁ * lam₁
  let w : ℝ := lam₁ ^ 2
  have hu₁ : 0 ≤ u₁ := mul_nonneg ha₁ hlam₁_pos.le
  have hid_gen : ∀ a : ℝ,
      lam₁ * (phaseCubic a 0).eval lam₁ =
        (a * lam₁) * (a * lam₁ + 2) * (a * lam₁ + 1) ^ 2 -
          (6 * (a * lam₁) ^ 2 + 4 * (a * lam₁) - 1) * w - 3 * w ^ 2 := by
    intro a
    dsimp [w]
    rw [eval_phaseCubic, phaseA3_def, phaseA2_def, phaseA1_def, phaseA0_def]
    ring
  have heq₁ :
      u₁ * (u₁ + 2) * (u₁ + 1) ^ 2 - (6 * u₁ ^ 2 + 4 * u₁ - 1) * w - 3 * w ^ 2 = 0 := by
    have h0 := hid_gen a₁
    rw [hroot₁, mul_zero] at h0
    exact h0.symm
  have hw_lt : w < (u₁ ^ 2 + 2 * u₁ + 6 / 5) / 3 := by
    by_contra hge
    push Not at hge
    let t : ℝ := w - (u₁ ^ 2 + 2 * u₁ + 6 / 5) / 3
    have ht : 0 ≤ t := sub_nonneg.mpr hge
    have hw_eq : w = (u₁ ^ 2 + 2 * u₁ + 6 / 5) / 3 + t := by dsimp [t]; ring
    have hpos_quad :
        0 < 3 * w ^ 2 + (6 * u₁ ^ 2 + 4 * u₁ - 1) * w - u₁ * (u₁ + 2) * (u₁ + 1) ^ 2 := by
      have hexp :
          3 * ((u₁ ^ 2 + 2 * u₁ + 6 / 5) / 3 + t) ^ 2 +
              (6 * u₁ ^ 2 + 4 * u₁ - 1) * ((u₁ ^ 2 + 2 * u₁ + 6 / 5) / 3 + t) -
              u₁ * (u₁ + 2) * (u₁ + 1) ^ 2 =
            (4 / 3) * u₁ ^ 4 + (8 / 3) * u₁ ^ 3 + (28 / 15) * u₁ ^ 2 + (8 / 15) * u₁ + 2 / 25 +
              (8 * u₁ ^ 2 + 8 * u₁ + 7 / 5) * t + 3 * t ^ 2 := by ring
      rw [hw_eq, hexp]
      positivity
    linarith
  let d : ℝ := (a₂ - a₁) * lam₁
  have hd : 0 < d := mul_pos (sub_pos.mpr hlt) hlam₁_pos
  let s : ℝ := (u₁ ^ 2 + 2 * u₁ + 6 / 5) / 3 - w
  have hs : 0 < s := sub_pos.mpr hw_lt
  have hw_s : w = (u₁ ^ 2 + 2 * u₁ + 6 / 5) / 3 - s := by dsimp [s]; ring
  have hu₂ : a₂ * lam₁ = u₁ + d := by dsimp [u₁, d]; ring
  have hdiff_pos : 0 < lam₁ * (phaseCubic a₂ 0).eval lam₁ := by
    have hdiff_id :
        lam₁ * (phaseCubic a₂ 0).eval lam₁ =
          (lam₁ * (phaseCubic a₂ 0).eval lam₁) -
            (u₁ * (u₁ + 2) * (u₁ + 1) ^ 2 - (6 * u₁ ^ 2 + 4 * u₁ - 1) * w - 3 * w ^ 2) := by
      rw [heq₁, sub_zero]
    rw [hdiff_id, hid_gen a₂, hu₂, hw_s]
    have hpoly :
        ((u₁ + d) * (u₁ + d + 2) * (u₁ + d + 1) ^ 2 -
            (6 * (u₁ + d) ^ 2 + 4 * (u₁ + d) - 1) * ((u₁ ^ 2 + 2 * u₁ + 6 / 5) / 3 - s) -
            3 * ((u₁ ^ 2 + 2 * u₁ + 6 / 5) / 3 - s) ^ 2) -
          (u₁ * (u₁ + 2) * (u₁ + 1) ^ 2 -
            (6 * u₁ ^ 2 + 4 * u₁ - 1) * ((u₁ ^ 2 + 2 * u₁ + 6 / 5) / 3 - s) -
            3 * ((u₁ ^ 2 + 2 * u₁ + 6 / 5) / 3 - s) ^ 2) =
          d * ((8 / 3) * u₁ ^ 2 + (38 / 15) * u₁ + 2 / 5 +
            d * (4 * u₁ ^ 2 + 8 * u₁ + 13 / 5) +
            d ^ 2 * (4 * u₁ + 4) + d ^ 3 +
            (12 * u₁ + 4 + 6 * d) * s) := by ring
    rw [hpoly]
    positivity
  exact pos_of_mul_pos_right hdiff_pos hlam₁_pos.le

/-- **Monotonicity of `phaseThreshold a 0` over `a ≥ 0`**: increasing the symmetric parameter `a`
monotonically enlarges the stability threshold along `γ = 0`. -/
theorem monotoneOn_phaseThreshold_zero :
    MonotoneOn (fun a ↦ phaseThreshold a 0) (Set.Ici 0) := by
  intro a₁ ha₁ a₂ ha₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · rcases eq_top_or_lt_top (phaseThreshold a₁ 0) with htop | hlt_top
    · have h3_1 : 0 ≤ phaseA3 a₁ 0 := by
        rcases (phaseThreshold_eq_top_iff ha₁).mp htop with ⟨_, h01⟩ | h3
        · norm_num at h01
        · exact h3
      have ha1_sq : 6 < a₁ ^ 2 + a₂ ^ 2 := by
        have h1 : 6 < 2 * a₁ ^ 2 := by
          rw [phaseA3_def] at h3_1
          nlinarith [sq_nonneg (a₁ ^ 2 - 3)]
        have h2 : a₁ ^ 2 < a₂ ^ 2 :=
          pow_lt_pow_left₀ hlt ha₁ (by decide)
        linarith
      have h3_2 : 0 ≤ phaseA3 a₂ 0 := by
        have hdiff : phaseA3 a₂ 0 - phaseA3 a₁ 0 =
            (a₂ ^ 2 - a₁ ^ 2) * (a₁ ^ 2 + a₂ ^ 2 - 6) := by
          rw [phaseA3_def, phaseA3_def]; ring
        have h2 : a₁ ^ 2 < a₂ ^ 2 := pow_lt_pow_left₀ hlt ha₁ (by decide)
        have hpos : 0 < (a₂ ^ 2 - a₁ ^ 2) * (a₁ ^ 2 + a₂ ^ 2 - 6) :=
          mul_pos (by linarith) (by linarith)
        linarith
      dsimp only
      rw [(phaseThreshold_eq_top_iff ha₂).mpr (Or.inr h3_2)]
      exact le_top
    · exact (strictMono_phaseThreshold_zero_of_lt_top ha₁ hlt hlt_top).le

end Papers.arxiv_2609_18373
