module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Planat, Patrick Solé, "Second-Level
   Concavity of the Riemann Ξ Kernel", arXiv:2608.19160, https://arxiv.org/abs/2608.19160.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2608_19160.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2608_19160.IntervalCert

/-!
# Section 4.1: Direct Proof First-Summand Identities and Certified Bounds

This module formalizes Section 4.1 of the direct proof (Proof I), studying the leading summand
$\phi_1(r) = \pi (2\pi e^{4r} - 3) \exp(5r - \pi e^{4r})$ of the Riemann theta kernel $\Phi(r)$
and its logarithmic-derivative invariants $A_1(r)$, $B_1(r)$, and $\mathcal{G}_1(r)$:

- Exact closed-form expressions for $A_1, A_1', A_1'', A_1''', B_1, B_1', B_1''$ in terms of
  $L = 4r$ and $y = \pi e^{4r}$.
- Strict positivity and monotonicity of $A_1''$, $B_1$, and $B_1'$ for $L \ge 0.5932$
  ($y \ge 5.68$).
- Certified rational-interval bounds on $0.5932 \le L \le 1$ and $1 \le L \le 4$ via adaptive
  1D bisection (`bisect1D`), and an analytic asymptotic bound for all $L \ge 4$.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_19160

open Filter Set Topology

/-! ### 1. First-Summand Definitions and Basic Properties -/

/-- The leading summand $\phi_1(r)$ of the Csordas-normalized Riemann theta kernel. -/
noncomputable def phi1 (r : ℝ) : ℝ := riemannThetaKernelTerm 0 r

/-- Definitional expansion of `phi1`. -/
theorem phi1_def (r : ℝ) : phi1 r = riemannThetaKernelTerm 0 r := by rfl

/-- Explicit closed form $\phi_1(r) = \pi (2\pi e^{4r} - 3) \exp(5r - \pi e^{4r})$. -/
theorem phi1_eq (r : ℝ) :
    phi1 r =
      Real.pi * (2 * Real.pi * Real.exp (4 * r) - 3) *
        Real.exp (5 * r - Real.pi * Real.exp (4 * r)) := by
  rw [phi1_def, riemannThetaKernelTerm_def]; norm_num

private lemma two_mul_y_sub_three_pos_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 < 2 * (Real.pi * Real.exp (4 * r)) - 3 := by
  have h1 : (1 : ℝ) ≤ Real.exp (4 * r) := Real.one_le_exp (by linarith)
  nlinarith [Real.pi_gt_three]

/-- `phi1 r` is strictly positive whenever $2\pi e^{4r} > 3$. -/
theorem phi1_pos_of_gt {r : ℝ} (hy : 3 / 2 < Real.pi * Real.exp (4 * r)) : 0 < phi1 r := by
  rw [phi1_eq]
  have h1 : 0 < 2 * Real.pi * Real.exp (4 * r) - 3 := by linarith
  positivity [Real.pi_pos, h1, Real.exp_pos (5 * r - Real.pi * Real.exp (4 * r))]

/-- `phi1 r` is strictly positive for every $r \ge 0$. -/
theorem phi1_pos {r : ℝ} (hr : 0 ≤ r) : 0 < phi1 r :=
  phi1_pos_of_gt (by linarith [two_mul_y_sub_three_pos_of_nonneg hr])

/-- `phi1 r` is nonzero for every $r \ge 0$. -/
theorem phi1_ne_zero {r : ℝ} (hr : 0 ≤ r) : phi1 r ≠ 0 := (phi1_pos hr).ne'

/-- `phi1` is smooth on $\mathbb{R}$. -/
theorem contDiff_phi1 : ContDiff ℝ ⊤ phi1 := by
  rw [show phi1 = fun r : ℝ ↦ Real.pi * (2 * Real.pi * Real.exp (4 * r) - 3) *
      Real.exp (5 * r - Real.pi * Real.exp (4 * r)) from funext phi1_eq]
  have he4 : ContDiff ℝ ⊤ (fun r : ℝ ↦ Real.exp (4 * r)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  exact ((contDiff_const.mul ((contDiff_const.mul he4).sub contDiff_const)).mul
    (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).sub (contDiff_const.mul he4))))

/-- First-summand negative logarithmic derivative $A_1(r) = -(\log \phi_1)'(r)$. -/
noncomputable def logNegDerivA1 (r : ℝ) : ℝ := -deriv (fun x ↦ Real.log (phi1 x)) r

/-- Definitional expansion of `logNegDerivA1`. -/
theorem logNegDerivA1_def (r : ℝ) :
    logNegDerivA1 r = -deriv (fun x ↦ Real.log (phi1 x)) r := by rfl

/-- First-summand concavity quantity $B_1(r) = r A_1'(r) - A_1(r)$. -/
noncomputable def firstLevelB1 (r : ℝ) : ℝ := r * deriv logNegDerivA1 r - logNegDerivA1 r

/-- Definitional expansion of `firstLevelB1`. -/
theorem firstLevelB1_def (r : ℝ) :
    firstLevelB1 r = r * deriv logNegDerivA1 r - logNegDerivA1 r := by rfl

/-- First-summand direct-proof curvature functional
$$\mathcal{G}_1(r) = 2 r B_1(r) - r^2 (\log B_1)''(r) + r (\log B_1)'(r) - 6.$$ -/
noncomputable def proofIG1 (r : ℝ) : ℝ :=
  2 * r * firstLevelB1 r - r ^ 2 * deriv (deriv (fun x ↦ Real.log (firstLevelB1 x))) r +
    r * deriv (fun x ↦ Real.log (firstLevelB1 x)) r - 6

/-- Definitional expansion of `proofIG1`. -/
theorem proofIG1_def (r : ℝ) :
    proofIG1 r =
      2 * r * firstLevelB1 r - r ^ 2 * deriv (deriv (fun x ↦ Real.log (firstLevelB1 x))) r +
        r * deriv (fun x ↦ Real.log (firstLevelB1 x)) r - 6 := by rfl

/-! ### 2. Exact Closed Forms for $A_1, A_1', A_1'', A_1''', B_1, B_1', B_1''$ -/

private def yPosDomain : Set ℝ := {r : ℝ | 3 / 2 < Real.pi * Real.exp (4 * r)}

private lemma isOpen_yPosDomain : IsOpen yPosDomain :=
  isOpen_lt continuous_const (continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)))

private lemma mem_yPosDomain_of_nonneg {r : ℝ} (hr : 0 ≤ r) : r ∈ yPosDomain := by
  change 3 / 2 < Real.pi * Real.exp (4 * r)
  linarith [two_mul_y_sub_three_pos_of_nonneg hr]

private lemma hasDerivAt_y (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.pi * Real.exp (4 * x))
      (4 * (Real.pi * Real.exp (4 * r))) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 r := by
    simpa using (hasDerivAt_id r).const_mul (4 : ℝ)
  have h2 := (Real.hasDerivAt_exp (4 * r)).comp r h1
  simpa [mul_assoc, mul_left_comm, mul_comm] using h2.const_mul Real.pi

private lemma hasDerivAt_d (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 2 * (Real.pi * Real.exp (4 * x)) - 3)
      (8 * (Real.pi * Real.exp (4 * r))) r :=
  (((hasDerivAt_y r).const_mul 2).sub_const 3).congr_deriv (by ring)

private lemma logNegDerivA1_formula_of_mem {r : ℝ} (hr : r ∈ yPosDomain) :
    logNegDerivA1 r =
      4 * (Real.pi * Real.exp (4 * r)) - 9 -
        12 / (2 * (Real.pi * Real.exp (4 * r)) - 3) := by
  set y : ℝ := Real.pi * Real.exp (4 * r)
  have hd : 2 * y - 3 ≠ 0 := by
    change 3 / 2 < y at hr; linarith
  have hphi : HasDerivAt phi1
      (Real.pi * (8 * y) * Real.exp (5 * r - y) +
        Real.pi * (2 * y - 3) * (Real.exp (5 * r - y) * (5 - 4 * y))) r := by
    rw [show phi1 = fun x ↦ Real.pi * (2 * (Real.pi * Real.exp (4 * x)) - 3) *
        Real.exp (5 * x - Real.pi * Real.exp (4 * x)) from
      funext fun x ↦ by rw [phi1_eq]; ring]
    have h1 : HasDerivAt (fun x ↦ Real.pi * (2 * (Real.pi * Real.exp (4 * x)) - 3))
        (Real.pi * (8 * y)) r := (hasDerivAt_d r).const_mul Real.pi
    have h5 : HasDerivAt (fun x : ℝ ↦ 5 * x - Real.pi * Real.exp (4 * x)) (5 - 4 * y) r := by
      have h5x : HasDerivAt (fun x : ℝ ↦ 5 * x) 5 r := by
        simpa using (hasDerivAt_id r).const_mul (5 : ℝ)
      exact h5x.fun_sub (hasDerivAt_y r)
    have h2 := (Real.hasDerivAt_exp (5 * r - y)).comp r h5
    exact h1.fun_mul h2
  rw [logNegDerivA1_def, (hphi.log (phi1_pos_of_gt hr).ne').deriv, phi1_eq]
  have hy_eq : 2 * Real.pi * Real.exp (4 * r) - 3 = 2 * y - 3 := by dsimp [y]; ring
  have hy_eq2 : Real.pi * Real.exp (4 * r) = y := rfl
  have hden : Real.pi * (2 * y - 3) * Real.exp (5 * r - y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero Real.pi_pos.ne' hd) (Real.exp_pos _).ne'
  have hcancel : 12 / (2 * y - 3) * (Real.pi * (2 * y - 3) * Real.exp (5 * r - y)) =
      12 * Real.pi * Real.exp (5 * r - y) := by
    rw [div_mul_eq_mul_div, mul_div_assoc,
      show Real.pi * (2 * y - 3) * Real.exp (5 * r - y) / (2 * y - 3) =
        Real.pi * Real.exp (5 * r - y) by rw [mul_right_comm, mul_div_cancel_right₀ _ hd]]; ring
  rw [hy_eq, hy_eq2, ← neg_div, div_eq_iff hden, sub_mul, hcancel]; ring

/-- Closed form $A_1(r) = 4y - 9 - 12/(2y - 3)$ for $r \ge 0$, where $y = \pi e^{4r}$. -/
theorem logNegDerivA1_formula {r : ℝ} (hr : 0 ≤ r) :
    logNegDerivA1 r =
      4 * (Real.pi * Real.exp (4 * r)) - 9 -
        12 / (2 * (Real.pi * Real.exp (4 * r)) - 3) :=
  logNegDerivA1_formula_of_mem (mem_yPosDomain_of_nonneg hr)

private lemma deriv_logNegDerivA1_formula_of_mem {r : ℝ} (hr : r ∈ yPosDomain) :
    deriv logNegDerivA1 r =
      16 * (Real.pi * Real.exp (4 * r)) +
        96 * (Real.pi * Real.exp (4 * r)) /
          (2 * (Real.pi * Real.exp (4 * r)) - 3) ^ 2 := by
  have hd : 2 * (Real.pi * Real.exp (4 * r)) - 3 ≠ 0 := by change 3 / 2 < _ at hr; linarith
  have heq : logNegDerivA1 =ᶠ[𝓝 r]
      fun x ↦ 4 * (Real.pi * Real.exp (4 * x)) - 9 -
        12 / (2 * (Real.pi * Real.exp (4 * x)) - 3) :=
    Filter.eventually_of_mem (isOpen_yPosDomain.mem_nhds hr) fun _ hx ↦
      logNegDerivA1_formula_of_mem hx
  have hderiv := (((hasDerivAt_y r).const_mul 4).sub_const 9).fun_sub
    ((hasDerivAt_const r 12).fun_div (hasDerivAt_d r) hd)
  rw [heq.deriv_eq, hderiv.deriv]
  generalize Real.pi * Real.exp (4 * r) = y at hd ⊢
  field_simp [hd]; ring

/-- Closed form $A_1'(r) = 16y + 96y/(2y - 3)^2$ for $r \ge 0$, where $y = \pi e^{4r}$. -/
theorem deriv_logNegDerivA1_formula {r : ℝ} (hr : 0 ≤ r) :
    deriv logNegDerivA1 r =
      16 * (Real.pi * Real.exp (4 * r)) +
        96 * (Real.pi * Real.exp (4 * r)) /
          (2 * (Real.pi * Real.exp (4 * r)) - 3) ^ 2 :=
  deriv_logNegDerivA1_formula_of_mem (mem_yPosDomain_of_nonneg hr)

private lemma deriv2_logNegDerivA1_formula_of_mem {r : ℝ} (hr : r ∈ yPosDomain) :
    deriv (deriv logNegDerivA1) r =
      64 * (Real.pi * Real.exp (4 * r)) -
        384 * (Real.pi * Real.exp (4 * r)) * (2 * (Real.pi * Real.exp (4 * r)) + 3) /
          (2 * (Real.pi * Real.exp (4 * r)) - 3) ^ 3 := by
  have hd : 2 * (Real.pi * Real.exp (4 * r)) - 3 ≠ 0 := by change 3 / 2 < _ at hr; linarith
  have heq : deriv logNegDerivA1 =ᶠ[𝓝 r]
      fun x ↦ 16 * (Real.pi * Real.exp (4 * x)) +
        96 * (Real.pi * Real.exp (4 * x)) /
          (2 * (Real.pi * Real.exp (4 * x)) - 3) ^ 2 :=
    Filter.eventually_of_mem (isOpen_yPosDomain.mem_nhds hr) fun _ hx ↦
      deriv_logNegDerivA1_formula_of_mem hx
  have hd2 := (hasDerivAt_d r).fun_pow 2
  have hderiv := ((hasDerivAt_y r).const_mul 16).fun_add
    (((hasDerivAt_y r).const_mul 96).fun_div hd2 (pow_ne_zero 2 hd))
  rw [heq.deriv_eq, hderiv.deriv]
  generalize Real.pi * Real.exp (4 * r) = y at hd ⊢
  apply mul_right_cancel₀ (pow_ne_zero 4 hd)
  have h4 : ((2 * y - 3) ^ 2) ^ 2 = (2 * y - 3) ^ 4 := by ring
  have h3 : ∀ a : ℝ, a / (2 * y - 3) ^ 3 * (2 * y - 3) ^ 4 = a * (2 * y - 3) := fun a ↦ by
    rw [show (2 * y - 3) ^ 4 = (2 * y - 3) ^ 3 * (2 * y - 3) by ring,
      ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 3 hd)]
  simp only [add_mul, sub_mul, h4, div_mul_cancel₀ _ (pow_ne_zero 4 hd), h3]; ring

/-- Closed form $A_1''(r) = 64y - 384y(2y + 3)/(2y - 3)^3$ for $r \ge 0$, where $y = \pi e^{4r}$. -/
theorem deriv2_logNegDerivA1_formula {r : ℝ} (hr : 0 ≤ r) :
    deriv (deriv logNegDerivA1) r =
      64 * (Real.pi * Real.exp (4 * r)) -
        384 * (Real.pi * Real.exp (4 * r)) * (2 * (Real.pi * Real.exp (4 * r)) + 3) /
          (2 * (Real.pi * Real.exp (4 * r)) - 3) ^ 3 :=
  deriv2_logNegDerivA1_formula_of_mem (mem_yPosDomain_of_nonneg hr)

private lemma deriv3_logNegDerivA1_formula_of_mem {r : ℝ} (hr : r ∈ yPosDomain) :
    deriv (deriv (deriv logNegDerivA1)) r =
      256 * (Real.pi * Real.exp (4 * r)) +
        1536 * (Real.pi * Real.exp (4 * r)) *
          (4 * (Real.pi * Real.exp (4 * r)) ^ 2 + 24 * (Real.pi * Real.exp (4 * r)) + 9) /
            (2 * (Real.pi * Real.exp (4 * r)) - 3) ^ 4 := by
  have hd : 2 * (Real.pi * Real.exp (4 * r)) - 3 ≠ 0 := by change 3 / 2 < _ at hr; linarith
  have heq : deriv (deriv logNegDerivA1) =ᶠ[𝓝 r]
      fun x ↦ 64 * (Real.pi * Real.exp (4 * x)) -
        384 * (Real.pi * Real.exp (4 * x)) * (2 * (Real.pi * Real.exp (4 * x)) + 3) /
          (2 * (Real.pi * Real.exp (4 * x)) - 3) ^ 3 :=
    Filter.eventually_of_mem (isOpen_yPosDomain.mem_nhds hr) fun _ hx ↦
      deriv2_logNegDerivA1_formula_of_mem hx
  have hnum := ((hasDerivAt_y r).const_mul 384).fun_mul (((hasDerivAt_y r).const_mul 2).add_const 3)
  have hden := (hasDerivAt_d r).fun_pow 3
  have hderiv := ((hasDerivAt_y r).const_mul 64).fun_sub (hnum.fun_div hden (pow_ne_zero 3 hd))
  rw [heq.deriv_eq, hderiv.deriv]
  generalize Real.pi * Real.exp (4 * r) = y at hd ⊢
  apply mul_right_cancel₀ (pow_ne_zero 6 hd)
  have h6 : ((2 * y - 3) ^ 3) ^ 2 = (2 * y - 3) ^ 6 := by ring
  have h4 : ∀ a : ℝ, a / (2 * y - 3) ^ 4 * (2 * y - 3) ^ 6 = a * (2 * y - 3) ^ 2 := fun a ↦ by
    rw [show (2 * y - 3) ^ 6 = (2 * y - 3) ^ 4 * (2 * y - 3) ^ 2 by ring,
      ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 4 hd)]
  simp only [add_mul, sub_mul, h6, div_mul_cancel₀ _ (pow_ne_zero 6 hd), h4]; ring

/-- Closed form $A_1'''(r) = 256y + 1536y(4y^2 + 24y + 9)/(2y - 3)^4$ for $r \ge 0$, where
$y = \pi e^{4r}$. -/
theorem deriv3_logNegDerivA1_formula {r : ℝ} (hr : 0 ≤ r) :
    deriv (deriv (deriv logNegDerivA1)) r =
      256 * (Real.pi * Real.exp (4 * r)) +
        1536 * (Real.pi * Real.exp (4 * r)) *
          (4 * (Real.pi * Real.exp (4 * r)) ^ 2 + 24 * (Real.pi * Real.exp (4 * r)) + 9) /
            (2 * (Real.pi * Real.exp (4 * r)) - 3) ^ 4 :=
  deriv3_logNegDerivA1_formula_of_mem (mem_yPosDomain_of_nonneg hr)

private lemma contDiffOn_logNegDerivA1_yPosDomain : ContDiffOn ℝ ⊤ logNegDerivA1 yPosDomain := by
  have hy : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ Real.pi * Real.exp (4 * x)) yPosDomain :=
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffOn
  have hd : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ 2 * (Real.pi * Real.exp (4 * x)) - 3) yPosDomain :=
    (contDiffOn_const.mul hy).sub contDiffOn_const
  have hrhs : ContDiffOn ℝ ⊤
      (fun x : ℝ ↦ 4 * (Real.pi * Real.exp (4 * x)) - 9 -
        12 / (2 * (Real.pi * Real.exp (4 * x)) - 3)) yPosDomain :=
    ((contDiffOn_const.mul hy).sub contDiffOn_const).sub
      (contDiffOn_const.div hd fun _ hx ↦ by change 3 / 2 < _ at hx; linarith)
  exact hrhs.congr fun _ hx ↦ logNegDerivA1_formula_of_mem hx

private lemma contDiffOn_firstLevelB1_yPosDomain : ContDiffOn ℝ ⊤ firstLevelB1 yPosDomain := by
  rw [show firstLevelB1 = fun r ↦ r * deriv logNegDerivA1 r - logNegDerivA1 r from
    funext firstLevelB1_def]
  exact (contDiffOn_id.mul
    (contDiffOn_logNegDerivA1_yPosDomain.deriv_of_isOpen (m := ⊤) isOpen_yPosDomain (by simp))).sub
      contDiffOn_logNegDerivA1_yPosDomain

/-- `firstLevelB1` is smooth on $[0, \infty)$. -/
theorem contDiffOn_firstLevelB1 : ContDiffOn ℝ ⊤ firstLevelB1 (Set.Ici 0) :=
  contDiffOn_firstLevelB1_yPosDomain.mono fun _ hr ↦ mem_yPosDomain_of_nonneg hr

/-- Closed form of $B_1(r)$ in terms of $L = 4r$ and $y = \pi e^{4r}$ for $r \ge 0$:
$$B_1(r) = y (4L - 4) + 9 + \frac{12(L + 1)}{2y - 3} + \frac{36L}{(2y - 3)^2}.$$ -/
theorem firstLevelB1_formula {r : ℝ} (hr : 0 ≤ r) :
    firstLevelB1 r =
      Real.pi * Real.exp (4 * r) * (4 * (4 * r) - 4) + 9 +
        12 * (4 * r + 1) / (2 * (Real.pi * Real.exp (4 * r)) - 3) +
        36 * (4 * r) / (2 * (Real.pi * Real.exp (4 * r)) - 3) ^ 2 := by
  have hd : 2 * (Real.pi * Real.exp (4 * r)) - 3 ≠ 0 :=
    (two_mul_y_sub_three_pos_of_nonneg hr).ne'
  rw [firstLevelB1_def, deriv_logNegDerivA1_formula hr, logNegDerivA1_formula hr]
  generalize Real.pi * Real.exp (4 * r) = y at hd ⊢
  grind

private lemma deriv_firstLevelB1_eq_of_mem {r : ℝ} (hr : r ∈ yPosDomain) :
    deriv firstLevelB1 r = r * deriv (deriv logNegDerivA1) r := by
  have hcd := contDiffOn_logNegDerivA1_yPosDomain
  have hd0 : DifferentiableAt ℝ logNegDerivA1 r :=
    (hcd.differentiableOn (by simp)).differentiableAt (isOpen_yPosDomain.mem_nhds hr)
  have hd1 : DifferentiableAt ℝ (deriv logNegDerivA1) r :=
    ((hcd.deriv_of_isOpen (m := ⊤) isOpen_yPosDomain (by simp)).differentiableOn
      (by simp)).differentiableAt (isOpen_yPosDomain.mem_nhds hr)
  rw [show firstLevelB1 = fun x ↦ x * deriv logNegDerivA1 x - logNegDerivA1 x from
    funext firstLevelB1_def]
  rw [(((hasDerivAt_id' r).fun_mul hd1.hasDerivAt).fun_sub hd0.hasDerivAt).deriv]; ring

/-- First derivative identity $B_1'(r) = r A_1''(r)$ for $r \ge 0$. -/
theorem deriv_firstLevelB1_eq {r : ℝ} (hr : 0 ≤ r) :
    deriv firstLevelB1 r = r * deriv (deriv logNegDerivA1) r :=
  deriv_firstLevelB1_eq_of_mem (mem_yPosDomain_of_nonneg hr)

/-- Second derivative identity $B_1''(r) = A_1''(r) + r A_1'''(r)$ for $r \ge 0$. -/
theorem deriv2_firstLevelB1_eq {r : ℝ} (hr : 0 ≤ r) :
    deriv (deriv firstLevelB1) r =
      deriv (deriv logNegDerivA1) r + r * deriv (deriv (deriv logNegDerivA1)) r := by
  have hmem := mem_yPosDomain_of_nonneg hr
  have heq : deriv firstLevelB1 =ᶠ[𝓝 r] fun x ↦ x * deriv (deriv logNegDerivA1) x :=
    Filter.eventually_of_mem (isOpen_yPosDomain.mem_nhds hmem) fun _ hx ↦
      deriv_firstLevelB1_eq_of_mem hx
  have hcd1 : ContDiffOn ℝ ⊤ (deriv logNegDerivA1) yPosDomain :=
    contDiffOn_logNegDerivA1_yPosDomain.deriv_of_isOpen (m := ⊤) isOpen_yPosDomain (by simp)
  have hcd2 : ContDiffOn ℝ ⊤ (deriv (deriv logNegDerivA1)) yPosDomain :=
    hcd1.deriv_of_isOpen (m := ⊤) isOpen_yPosDomain (by simp)
  have hd2 : DifferentiableAt ℝ (deriv (deriv logNegDerivA1)) r :=
    (hcd2.differentiableOn (by simp)).differentiableAt (isOpen_yPosDomain.mem_nhds hmem)
  rw [heq.deriv_eq, ((hasDerivAt_id' r).fun_mul hd2.hasDerivAt).deriv]; ring

/-- Expanded quotient form of $\mathcal{G}_1(r)$ whenever $r \ge 0$ and $B_1(r) > 0$. -/
theorem proofIG1_eq_of_pos {r : ℝ} (hr : 0 ≤ r) (hB1 : 0 < firstLevelB1 r) :
    proofIG1 r =
      2 * r * firstLevelB1 r -
        r ^ 2 * (deriv (deriv firstLevelB1) r / firstLevelB1 r -
          (deriv firstLevelB1 r / firstLevelB1 r) ^ 2) +
        r * (deriv firstLevelB1 r / firstLevelB1 r) - 6 := by
  have hmem := mem_yPosDomain_of_nonneg hr
  have hcd := contDiffOn_firstLevelB1_yPosDomain
  have hB1_at := hcd.contDiffAt (isOpen_yPosDomain.mem_nhds hmem)
  have hd1_eq : deriv (fun x ↦ Real.log (firstLevelB1 x)) =ᶠ[𝓝 r]
      fun x ↦ deriv firstLevelB1 x / firstLevelB1 x := by
    filter_upwards [(isOpen_yPosDomain.eventually_mem hmem).and
      (hB1_at.continuousAt.eventually (isOpen_Ioi.mem_nhds hB1))] with x ⟨hx, hBx⟩
    exact (((hcd.differentiableOn (by simp)).differentiableAt
      (isOpen_yPosDomain.mem_nhds hx)).hasDerivAt.log hBx.ne').deriv
  have hdB1_at : DifferentiableAt ℝ (deriv firstLevelB1) r :=
    ((hcd.deriv_of_isOpen (m := ⊤) isOpen_yPosDomain (by simp)).differentiableOn
      (by simp)).differentiableAt (isOpen_yPosDomain.mem_nhds hmem)
  have hd2_val : deriv (deriv (fun x ↦ Real.log (firstLevelB1 x))) r =
      deriv (deriv firstLevelB1) r / firstLevelB1 r -
        (deriv firstLevelB1 r / firstLevelB1 r) ^ 2 := by
    rw [hd1_eq.deriv_eq,
      (hdB1_at.hasDerivAt.fun_div (hB1_at.differentiableAt (by simp)).hasDerivAt hB1.ne').deriv]
    field_simp [hB1.ne']
  rw [proofIG1_def, hd1_eq.eq_of_nhds, hd2_val]

/-! ### 3. Positivity and Monotonicity on $L \ge 0.5932$ -/

private lemma y_ge_handoff {r : ℝ} (hL : 5932 / 10000 ≤ 4 * r) :
    568 / 100 ≤ Real.pi * Real.exp (4 * r) :=
  le_trans pi_mul_exp_handoff_ge
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL) Real.pi_pos.le)

/-- For $r \ge 0$, $A_1'''(r) > 0$. -/
theorem deriv3_logNegDerivA1_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < deriv (deriv (deriv logNegDerivA1)) r := by
  rw [deriv3_logNegDerivA1_formula hr]
  have hy : 0 < Real.pi * Real.exp (4 * r) := mul_pos Real.pi_pos (Real.exp_pos _)
  have hd : 0 < 2 * (Real.pi * Real.exp (4 * r)) - 3 := two_mul_y_sub_three_pos_of_nonneg hr
  positivity

/-- For $4r \ge 0.5932$ (so $y = \pi e^{4r} \ge 5.68$), $A_1''(r) > 0$. -/
theorem deriv2_logNegDerivA1_pos {r : ℝ} (hL : 5932 / 10000 ≤ 4 * r) :
    0 < deriv (deriv logNegDerivA1) r := by
  have hr : 0 ≤ r := by linarith
  have hy : 568 / 100 ≤ Real.pi * Real.exp (4 * r) := y_ge_handoff hL
  set y : ℝ := Real.pi * Real.exp (4 * r)
  have hd : 0 < 2 * y - 3 := by linarith
  rw [deriv2_logNegDerivA1_formula hr]
  change 0 < 64 * y - 384 * y * (2 * y + 3) / (2 * y - 3) ^ 3
  rw [sub_pos, div_lt_iff₀ (pow_pos hd 3)]
  have hpoly : 384 * (2 * y + 3) < 64 * (2 * y - 3) ^ 3 := by
    have hv : 0 ≤ y - 568 / 100 := by linarith
    nlinarith [sq_nonneg (y - 568 / 100), pow_nonneg hv 3]
  nlinarith

/-- $A_1''$ is monotone on $[0, \infty)$. -/
theorem monotoneOn_deriv2_logNegDerivA1 :
    MonotoneOn (deriv (deriv logNegDerivA1)) (Set.Ici 0) := by
  have hcd1 : ContDiffOn ℝ ⊤ (deriv logNegDerivA1) yPosDomain :=
    contDiffOn_logNegDerivA1_yPosDomain.deriv_of_isOpen (m := ⊤) isOpen_yPosDomain (by simp)
  have hcd2 : ContDiffOn ℝ ⊤ (deriv (deriv logNegDerivA1)) yPosDomain :=
    hcd1.deriv_of_isOpen (m := ⊤) isOpen_yPosDomain (by simp)
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (hcd2.continuousOn.mono fun _ hr ↦ mem_yPosDomain_of_nonneg hr)
    ((hcd2.differentiableOn (by simp)).mono fun _ hr ↦
      mem_yPosDomain_of_nonneg (interior_subset hr)) ?_
  intro r hr
  exact (deriv3_logNegDerivA1_pos (interior_subset hr)).le

/-- $B_1$ is monotone on $[0.5932 / 4, \infty)$. -/
theorem monotoneOn_firstLevelB1 : MonotoneOn firstLevelB1 (Set.Ici (5932 / 40000)) := by
  have hsub : Set.Ici (5932 / 40000 : ℝ) ⊆ yPosDomain := fun _ hr ↦
    mem_yPosDomain_of_nonneg (by change 5932 / 40000 ≤ _ at hr; linarith)
  refine monotoneOn_of_deriv_nonneg (convex_Ici _)
    (contDiffOn_firstLevelB1_yPosDomain.continuousOn.mono hsub)
    ((contDiffOn_firstLevelB1_yPosDomain.differentiableOn (by simp)).mono
      (interior_subset.trans hsub)) ?_
  intro r hr
  have hr' : 5932 / 40000 ≤ r := interior_subset hr
  rw [deriv_firstLevelB1_eq (by linarith)]
  exact mul_nonneg (by linarith) (deriv2_logNegDerivA1_pos (by linarith)).le

/-- $B_1'$ is monotone on $[0.5932 / 4, \infty)$. -/
theorem monotoneOn_deriv_firstLevelB1 :
    MonotoneOn (deriv firstLevelB1) (Set.Ici (5932 / 40000)) := by
  intro r1 hr1 r2 hr2 h12
  have h1 : 5932 / 40000 ≤ r1 := hr1
  have h2 : 5932 / 40000 ≤ r2 := hr2
  rw [deriv_firstLevelB1_eq (by linarith), deriv_firstLevelB1_eq (by linarith)]
  exact mul_le_mul h12
    (monotoneOn_deriv2_logNegDerivA1 (Set.mem_Ici.mpr (by linarith))
      (Set.mem_Ici.mpr (by linarith)) h12)
    (deriv2_logNegDerivA1_pos (by linarith)).le (by linarith)

/-! ### 4. Certified Rational-Interval Bounds on $[0.5932, 1]$ and $[1, 4]$ -/

private def certS : ℕ := 10 ^ 6
private def certPi : ScaledInterval := piIv certS

private structure FirstTermPtIv where
  yIv : ScaledInterval
  b1Iv : ScaledInterval
  a1ppIv : ScaledInterval
  b1pIv : ScaledInterval

private def evalFirstTermPt (kExp : ℕ) (Lpt : ℤ) : Option FirstTermPtIv :=
  let LIv : ScaledInterval := ⟨Lpt, Lpt⟩
  let yIv := certPi.mul certS (expNonnegIv certS 12 kExp LIv)
  let dIv := (mulNat yIv 2).sub (ScaledInterval.ofInt certS 3)
  let d2Iv := dIv.sq certS
  let d3Iv := d2Iv.mul certS dIv
  let t1 := yIv.mul certS ((mulNat LIv 4).sub (ScaledInterval.ofInt certS 4))
  match (mulNat (LIv.add (ScaledInterval.ofInt certS 1)) 12).div? certS dIv,
        (mulNat LIv 36).div? certS d2Iv,
        ((mulNat yIv 384).mul certS ((mulNat yIv 2).add (ScaledInterval.ofInt certS 3))).div?
          certS d3Iv with
  | some t2, some t3, some aSub =>
    let b1Iv := ((t1.add (ScaledInterval.ofInt certS 9)).add t2).add t3
    let a1ppIv := (mulNat yIv 64).sub aSub
    let rIv := divNat LIv 4
    let b1pIv := rIv.mul certS a1ppIv
    some ⟨yIv, b1Iv, a1ppIv, b1pIv⟩
  | _, _, _ => none

private def checkFirstTermBox (kExp : ℕ) (Gnum Gden Bnum Bden q1Max q2Max : ℤ)
    (LIv : ScaledInterval) : Bool :=
  if !(decide (593200 ≤ LIv.lo) && decide (LIv.hi ≤ (2 : ℤ) ^ kExp * (certS : ℤ))) then false
  else
    match evalFirstTermPt kExp LIv.lo, evalFirstTermPt kExp LIv.hi with
    | some p0, some p1 =>
      let b1Iv : ScaledInterval := ⟨p0.b1Iv.lo, p1.b1Iv.hi⟩
      let b1pIv : ScaledInterval := ⟨p0.b1pIv.lo, p1.b1pIv.hi⟩
      let a1ppIv : ScaledInterval := ⟨p0.a1ppIv.lo, p1.a1ppIv.hi⟩
      let yIv : ScaledInterval := ⟨p0.yIv.lo, p1.yIv.hi⟩
      let dIv := (mulNat yIv 2).sub (ScaledInterval.ofInt certS 3)
      let d4Iv := (dIv.sq certS).sq certS
      let qPoly := ((mulNat (yIv.sq certS) 4).add (mulNat yIv 24)).add
        (ScaledInterval.ofInt certS 9)
      match ((mulNat yIv 1536).mul certS qPoly).div? certS d4Iv with
      | some a3Add =>
        let a1pppIv := (mulNat yIv 256).add a3Add
        let rIv := divNat LIv 4
        let b1ppIv := a1ppIv.add (rIv.mul certS a1pppIv)
        match b1pIv.div? certS b1Iv, b1ppIv.div? certS b1Iv with
        | some q1Iv, some q2Iv =>
          let g1Iv := ((((mulNat rIv 2).mul certS b1Iv).sub
            ((rIv.sq certS).mul certS (q2Iv.sub (q1Iv.sq certS)))).add
            (rIv.mul certS q1Iv)).sub (ScaledInterval.ofInt certS 6)
          decide (0 < b1Iv.lo) && decide (0 < b1pIv.lo) && decide (0 < b1ppIv.lo) &&
            decide (Gnum * (certS : ℤ) < g1Iv.lo * Gden) &&
            decide (Bnum * (certS : ℤ) < b1Iv.lo * Bden) &&
            decide (q1Iv.hi < q1Max * (certS : ℤ)) &&
            decide (q2Iv.hi < q2Max * (certS : ℤ))
        | _, _ => false
      | none => false
    | _, _ => false

private lemma evalFirstTermPt_sound {kExp : ℕ} {Lpt : ℤ} {pt : FirstTermPtIv}
    (hpt : evalFirstTermPt kExp Lpt = some pt)
    (hlo : 0 ≤ Lpt) (hhi : Lpt ≤ (2 : ℤ) ^ kExp * (certS : ℤ)) :
    let r : ℝ := ((Lpt : ℝ) / certS) / 4
    pt.yIv.mem certS (Real.pi * Real.exp (4 * r)) ∧
      pt.b1Iv.mem certS (firstLevelB1 r) ∧
      pt.a1ppIv.mem certS (deriv (deriv logNegDerivA1) r) ∧
      pt.b1pIv.mem certS (deriv firstLevelB1 r) := by
  have hS : 0 < certS := by decide
  have hS' : (0 : ℝ) < certS := Nat.cast_pos.mpr hS
  set L : ℝ := (Lpt : ℝ) / certS
  set r : ℝ := L / 4
  have hL_eq : 4 * r = L := by dsimp [r]; ring
  have hr0 : 0 ≤ r := by
    have : 0 ≤ L := div_nonneg (by exact_mod_cast hlo) hS'.le
    dsimp [r]; linarith
  have hLIv : (ScaledInterval.mk Lpt Lpt).mem certS L :=
    (ScaledInterval.mem_mk certS Lpt Lpt L).mpr ⟨le_rfl, le_rfl⟩
  have hy : (certPi.mul certS (expNonnegIv certS 12 kExp ⟨Lpt, Lpt⟩)).mem certS
      (Real.pi * Real.exp (4 * r)) := by
    rw [hL_eq]
    exact ScaledInterval.mem_mul hS (mem_piIv hS)
      (mem_expNonnegIv hS (by decide) hlo hhi hLIv)
  have hd : ((mulNat (certPi.mul certS (expNonnegIv certS 12 kExp ⟨Lpt, Lpt⟩)) 2).sub
      (ScaledInterval.ofInt certS 3)).mem certS (2 * (Real.pi * Real.exp (4 * r)) - 3) := by
    simpa [mul_comm] using ScaledInterval.mem_sub (mem_mulNat 2 hy) (ScaledInterval.mem_ofInt hS 3)
  have hd2 := ScaledInterval.mem_sq hS hd
  have hd3 : (((mulNat (certPi.mul certS (expNonnegIv certS 12 kExp ⟨Lpt, Lpt⟩)) 2).sub
      (ScaledInterval.ofInt certS 3)).sq certS |>.mul certS
      ((mulNat (certPi.mul certS (expNonnegIv certS 12 kExp ⟨Lpt, Lpt⟩)) 2).sub
        (ScaledInterval.ofInt certS 3))).mem certS
      ((2 * (Real.pi * Real.exp (4 * r)) - 3) ^ 3) := by
    simpa [pow_succ] using ScaledInterval.mem_mul hS hd2 hd
  unfold evalFirstTermPt at hpt; dsimp only at hpt
  split at hpt <;> try contradiction
  rename_i t2 t3 aSub ht2 ht3 haSub
  obtain rfl := Option.some.inj hpt
  refine ⟨hy, ?_, ?_, ?_⟩
  · rw [firstLevelB1_formula hr0, hL_eq]
    have h4L : ((mulNat ⟨Lpt, Lpt⟩ 4).sub (ScaledInterval.ofInt certS 4)).mem certS
        (4 * L - 4) := by
      simpa [mul_comm] using ScaledInterval.mem_sub (mem_mulNat 4 hLIv)
        (ScaledInterval.mem_ofInt hS 4)
    have ht1 := ScaledInterval.mem_mul hS (hL_eq ▸ hy) h4L
    have ht2' : t2.mem certS (12 * (L + 1) / (2 * (Real.pi * Real.exp L) - 3)) := by
      simpa [mul_comm] using ScaledInterval.mem_div? hS ht2
        (by simpa [mul_comm] using
          mem_mulNat 12 (ScaledInterval.mem_add hLIv (ScaledInterval.mem_ofInt hS 1)))
        (hL_eq ▸ hd)
    have ht3' : t3.mem certS (36 * L / (2 * (Real.pi * Real.exp L) - 3) ^ 2) := by
      simpa [mul_comm] using ScaledInterval.mem_div? hS ht3
        (by simpa [mul_comm] using mem_mulNat 36 hLIv) (hL_eq ▸ hd2)
    simpa using ScaledInterval.mem_add
      (ScaledInterval.mem_add (ScaledInterval.mem_add ht1 (ScaledInterval.mem_ofInt hS 9)) ht2')
      ht3'
  · rw [deriv2_logNegDerivA1_formula hr0]
    have hnum := ScaledInterval.mem_mul hS (by simpa [mul_comm] using mem_mulNat 384 hy)
      (ScaledInterval.mem_add (by simpa [mul_comm] using mem_mulNat 2 hy)
        (ScaledInterval.mem_ofInt hS 3))
    simpa using ScaledInterval.mem_sub (by simpa [mul_comm] using mem_mulNat 64 hy)
      (ScaledInterval.mem_div? hS haSub hnum hd3)
  · rw [deriv_firstLevelB1_eq hr0]
    have hrIv : (divNat ⟨Lpt, Lpt⟩ 4).mem certS r := by
      simpa [r] using mem_divNat (by decide : 0 < 4) hLIv
    have hnum := ScaledInterval.mem_mul hS (by simpa [mul_comm] using mem_mulNat 384 hy)
      (ScaledInterval.mem_add (by simpa [mul_comm] using mem_mulNat 2 hy)
        (ScaledInterval.mem_ofInt hS 3))
    have ha1pp : ((mulNat (certPi.mul certS (expNonnegIv certS 12 kExp ⟨Lpt, Lpt⟩)) 64).sub
        aSub).mem certS (deriv (deriv logNegDerivA1) r) := by
      rw [deriv2_logNegDerivA1_formula hr0]
      simpa using ScaledInterval.mem_sub (by simpa [mul_comm] using mem_mulNat 64 hy)
        (ScaledInterval.mem_div? hS haSub hnum hd3)
    exact ScaledInterval.mem_mul hS hrIv ha1pp

private lemma checkFirstTermBox_sound {kExp : ℕ} {Gnum Gden Bnum Bden q1Max q2Max : ℤ}
    (hGden : 0 < Gden) (hBden : 0 < Bden)
    {LIv : ScaledInterval}
    (hchk : checkFirstTermBox kExp Gnum Gden Bnum Bden q1Max q2Max LIv = true)
    {L : ℝ} (hL : LIv.mem certS L) :
    let r : ℝ := L / 4
    (Gnum : ℝ) / Gden < proofIG1 r ∧
      (Bnum : ℝ) / Bden < firstLevelB1 r ∧
      0 < deriv firstLevelB1 r ∧
      deriv firstLevelB1 r / firstLevelB1 r < (q1Max : ℝ) ∧
      0 < deriv (deriv firstLevelB1) r ∧
      deriv (deriv firstLevelB1) r / firstLevelB1 r < (q2Max : ℝ) := by
  have hS : 0 < certS := by decide
  have hS' : (0 : ℝ) < certS := Nat.cast_pos.mpr hS
  have hle_int : LIv.lo ≤ LIv.hi :=
    Int.cast_le.mp ((div_le_div_iff_of_pos_right hS').mp (le_trans hL.1 hL.2))
  unfold checkFirstTermBox at hchk
  split_ifs at hchk with hdom
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or,
    not_not] at hdom
  obtain ⟨hlo, hhi⟩ := hdom
  split at hchk <;> try contradiction
  rename_i p0 p1 hp0 hp1
  dsimp only at hchk
  split at hchk <;> try contradiction
  rename_i a3Add ha3
  split at hchk <;> try contradiction
  rename_i q1Iv q2Iv hq1 hq2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hb1_pos, hb1p_pos⟩, hb1pp_pos⟩, hg1_ok⟩, hb1_ok⟩, hq1_ok⟩, hq2_ok⟩ := hchk
  have h0 := evalFirstTermPt_sound hp0 (by omega) (le_trans hle_int hhi)
  have h1 := evalFirstTermPt_sound hp1 (by omega) hhi
  set r0 : ℝ := ((LIv.lo : ℝ) / certS) / 4
  set r1 : ℝ := ((LIv.hi : ℝ) / certS) / 4
  set r : ℝ := L / 4
  have hr_mem : r ∈ Set.Icc r0 r1 := ⟨by dsimp [r, r0]; linarith [hL.1],
    by dsimp [r, r1]; linarith [hL.2]⟩
  have hr0_ge : (5932 / 40000 : ℝ) ≤ r0 := by
    have h1' : (593200 : ℝ) ≤ (LIv.lo : ℝ) := by exact_mod_cast hlo
    dsimp [r0, certS]; linarith
  have hsub_icc : Set.Icc r0 r1 ⊆ Set.Ici (5932 / 40000) := fun _ hx ↦ le_trans hr0_ge hx.1
  have hsub_zero : Set.Icc r0 r1 ⊆ Set.Ici 0 :=
    fun _ hx ↦ Set.mem_Ici.mpr (by linarith [hr0_ge, hx.1])
  have hr_nonneg : 0 ≤ r := hsub_zero hr_mem
  have hy_mono : MonotoneOn (fun x : ℝ ↦ Real.pi * Real.exp (4 * x)) (Set.Icc r0 r1) :=
    fun _ _ _ _ hxy ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) Real.pi_pos.le
  have hyIv := mem_of_monotone hy_mono h0.1 h1.1 hr_mem
  have hb1Iv := mem_of_monotone (monotoneOn_firstLevelB1.mono hsub_icc) h0.2.1 h1.2.1 hr_mem
  have ha1ppIv := mem_of_monotone (monotoneOn_deriv2_logNegDerivA1.mono hsub_zero)
    h0.2.2.1 h1.2.2.1 hr_mem
  have hb1pIv := mem_of_monotone (monotoneOn_deriv_firstLevelB1.mono hsub_icc)
    h0.2.2.2 h1.2.2.2 hr_mem
  have hrIv : (divNat LIv 4).mem certS r := by simpa [r] using mem_divNat (by decide : 0 < 4) hL
  have hdIv := by
    simpa [mul_comm] using
      ScaledInterval.mem_sub (mem_mulNat 2 hyIv) (ScaledInterval.mem_ofInt hS 3)
  have hd4Iv : ((((mulNat (ScaledInterval.mk p0.yIv.lo p1.yIv.hi) 2).sub
      (ScaledInterval.ofInt certS 3)).sq certS).sq certS).mem certS
      ((2 * (Real.pi * Real.exp (4 * r)) - 3) ^ 4) := by
    have h4 : (((2 * (Real.pi * Real.exp (4 * r)) - 3) ^ 2) ^ 2) =
        (2 * (Real.pi * Real.exp (4 * r)) - 3) ^ 4 := by ring
    exact h4 ▸ ScaledInterval.mem_sq hS (ScaledInterval.mem_sq hS hdIv)
  have hqPoly := ScaledInterval.mem_add
    (ScaledInterval.mem_add (by simpa [mul_comm] using mem_mulNat 4 (ScaledInterval.mem_sq hS hyIv))
      (by simpa [mul_comm] using mem_mulNat 24 hyIv))
    (ScaledInterval.mem_ofInt hS 9)
  push_cast at hqPoly
  have ha1pppIv : ((mulNat (ScaledInterval.mk p0.yIv.lo p1.yIv.hi) 256).add a3Add).mem certS
      (deriv (deriv (deriv logNegDerivA1)) r) := by
    rw [deriv3_logNegDerivA1_formula hr_nonneg]
    exact ScaledInterval.mem_add (by simpa [mul_comm] using mem_mulNat 256 hyIv)
      (ScaledInterval.mem_div? hS ha3
        (ScaledInterval.mem_mul hS (by simpa [mul_comm] using mem_mulNat 1536 hyIv) hqPoly) hd4Iv)
  have hb1ppIv : ((ScaledInterval.mk p0.a1ppIv.lo p1.a1ppIv.hi).add
      ((divNat LIv 4).mul certS
        ((mulNat (ScaledInterval.mk p0.yIv.lo p1.yIv.hi) 256).add a3Add))).mem certS
      (deriv (deriv firstLevelB1) r) := by
    rw [deriv2_firstLevelB1_eq hr_nonneg]
    exact ScaledInterval.mem_add ha1ppIv (ScaledInterval.mem_mul hS hrIv ha1pppIv)
  have hq1Iv := ScaledInterval.mem_div? hS hq1 hb1pIv hb1Iv
  have hq2Iv := ScaledInterval.mem_div? hS hq2 hb1ppIv hb1Iv
  have hB1_pos : 0 < firstLevelB1 r :=
    lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hb1_pos) hS') hb1Iv.1
  have hB1p_pos : 0 < deriv firstLevelB1 r :=
    lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hb1p_pos) hS') hb1pIv.1
  have hB1pp_pos : 0 < deriv (deriv firstLevelB1) r :=
    lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hb1pp_pos) hS') hb1ppIv.1
  have hg1Iv := ScaledInterval.mem_sub
    (ScaledInterval.mem_add
      (ScaledInterval.mem_sub
        (ScaledInterval.mem_mul hS (by simpa [mul_comm] using mem_mulNat 2 hrIv) hb1Iv)
        (ScaledInterval.mem_mul hS (ScaledInterval.mem_sq hS hrIv)
          (ScaledInterval.mem_sub hq2Iv (ScaledInterval.mem_sq hS hq1Iv))))
      (ScaledInterval.mem_mul hS hrIv hq1Iv))
    (ScaledInterval.mem_ofInt hS 6)
  push_cast at hg1Iv
  rw [← proofIG1_eq_of_pos hr_nonneg hB1_pos] at hg1Iv
  have hGden' : (0 : ℝ) < Gden := Int.cast_pos.mpr hGden
  have hBden' : (0 : ℝ) < Bden := Int.cast_pos.mpr hBden
  refine ⟨?_, ?_, hB1p_pos, ?_, hB1pp_pos, ?_⟩
  · exact lt_of_lt_of_le ((div_lt_div_iff₀ hGden' hS').mpr (by exact_mod_cast hg1_ok)) hg1Iv.1
  · exact lt_of_lt_of_le ((div_lt_div_iff₀ hBden' hS').mpr (by exact_mod_cast hb1_ok)) hb1Iv.1
  · exact lt_of_le_of_lt hq1Iv.2 ((div_lt_iff₀ hS').mpr (by exact_mod_cast hq1_ok))
  · exact lt_of_le_of_lt hq2Iv.2 ((div_lt_iff₀ hS').mpr (by exact_mod_cast hq2_ok))

private theorem cert_first_term_low :
    bisect1D 12 (checkFirstTermBox 0 48 100 23 10 20 260) 593200 1000000 = true := by
  decide

private theorem cert_first_term_mid :
    bisect1D 10 (checkFirstTermBox 2 1 1 9 1 13 110) 1000000 4000000 = true := by
  decide

/-- Certified first-summand bounds on $0.5932 \le 4r \le 1$:
$\mathcal{G}_1 > 0.48$, $B_1 > 2.3$, $0 < B_1'$, $B_1'/B_1 < 20$, $0 < B_1''$, $B_1''/B_1 < 260$. -/
theorem first_term_bounds_low {r : ℝ} (hlo : 5932 / 10000 ≤ 4 * r) (hhi : 4 * r ≤ 1) :
    48 / 100 < proofIG1 r ∧ 23 / 10 < firstLevelB1 r ∧
      0 < deriv firstLevelB1 r ∧ deriv firstLevelB1 r / firstLevelB1 r < 20 ∧
      0 < deriv (deriv firstLevelB1) r ∧ deriv (deriv firstLevelB1) r / firstLevelB1 r < 260 := by
  have h := bisect1D_sound (S := certS)
    (fun _ hI _ hx ↦ checkFirstTermBox_sound (by decide) (by decide) hI hx)
    cert_first_term_low (x := 4 * r)
    (by dsimp [certS]; norm_num; linarith) (by dsimp [certS]; norm_num; linarith)
  simpa [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)] using h

/-- Certified first-summand bounds on $1 \le 4r \le 4$:
$\mathcal{G}_1 > 1$, $B_1 > 9$, $0 < B_1'$, $B_1'/B_1 < 13$, $0 < B_1''$, $B_1''/B_1 < 110$. -/
theorem first_term_bounds_mid {r : ℝ} (hlo : 1 ≤ 4 * r) (hhi : 4 * r ≤ 4) :
    1 < proofIG1 r ∧ 9 < firstLevelB1 r ∧
      0 < deriv firstLevelB1 r ∧ deriv firstLevelB1 r / firstLevelB1 r < 13 ∧
      0 < deriv (deriv firstLevelB1) r ∧ deriv (deriv firstLevelB1) r / firstLevelB1 r < 110 := by
  have h := bisect1D_sound (S := certS)
    (fun _ hI _ hx ↦ checkFirstTermBox_sound (by decide) (by decide) hI hx)
    cert_first_term_mid (x := 4 * r)
    (by dsimp [certS]; norm_num; linarith) (by dsimp [certS]; norm_num; linarith)
  simpa [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)] using h

/-! ### 5. Analytic Bounds for $L = 4r \ge 4$ -/

/-- Analytic first-summand bounds for $4r \ge 4$:
$\mathcal{G}_1 > 1$, $B_1 > 2000$, $0 < B_1'$, $B_1'/B_1 < 10$, $0 < B_1''$, $B_1''/B_1 < 40$. -/
theorem first_term_bounds_large {r : ℝ} (hL : 4 ≤ 4 * r) :
    1 < proofIG1 r ∧ 2000 < firstLevelB1 r ∧
      0 < deriv firstLevelB1 r ∧ deriv firstLevelB1 r / firstLevelB1 r < 10 ∧
      0 < deriv (deriv firstLevelB1) r ∧ deriv (deriv firstLevelB1) r / firstLevelB1 r < 40 := by
  have hr : 1 ≤ r := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hy : 170 ≤ Real.pi * Real.exp (4 * r) :=
    le_trans pi_mul_exp_four_ge
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL) Real.pi_pos.le)
  set L : ℝ := 4 * r
  set y : ℝ := Real.pi * Real.exp (4 * r)
  have hd : 337 ≤ 2 * y - 3 := by linarith
  have hd_pos : 0 < 2 * y - 3 := by linarith
  have hB1_ge : 3 * L * y < firstLevelB1 r := by
    rw [firstLevelB1_formula hr0]
    have h1 : 0 < 12 * (L + 1) / (2 * y - 3) := by positivity
    have h2 : 0 < 36 * L / (2 * y - 3) ^ 2 := by positivity
    nlinarith
  have hB1_gt : 2000 < firstLevelB1 r := by nlinarith
  have hB1_pos : 0 < firstLevelB1 r := by linarith
  have hA1pp_pos : 0 < deriv (deriv logNegDerivA1) r := deriv2_logNegDerivA1_pos (by linarith)
  have hA1pp_lt : deriv (deriv logNegDerivA1) r < 64 * y := by
    rw [deriv2_logNegDerivA1_formula hr0]
    have hsub : 0 < 384 * y * (2 * y + 3) / (2 * y - 3) ^ 3 := by positivity
    linarith
  have hB1p_pos : 0 < deriv firstLevelB1 r := by
    rw [deriv_firstLevelB1_eq hr0]; positivity
  have hq1_lt : deriv firstLevelB1 r / firstLevelB1 r < 10 := by
    rw [div_lt_iff₀ hB1_pos, deriv_firstLevelB1_eq hr0]
    nlinarith
  have hA1ppp_lt : deriv (deriv (deriv logNegDerivA1)) r < 257 * y := by
    rw [deriv3_logNegDerivA1_formula hr0]
    have hfrac : 1536 * y * (4 * y ^ 2 + 24 * y + 9) / (2 * y - 3) ^ 4 < y := by
      rw [div_lt_iff₀ (pow_pos hd_pos 4)]
      have hdy : y ≤ 2 * y - 3 := by linarith
      have hd4 : y ^ 4 ≤ (2 * y - 3) ^ 4 := pow_le_pow_left₀ (by linarith) hdy 4
      nlinarith [sq_nonneg y, pow_nonneg (by linarith : (0 : ℝ) ≤ y) 3]
    linarith
  have hB1pp_pos : 0 < deriv (deriv firstLevelB1) r := by
    rw [deriv2_firstLevelB1_eq hr0]
    have hA1ppp_pos := deriv3_logNegDerivA1_pos hr0
    positivity
  have hq2_lt : deriv (deriv firstLevelB1) r / firstLevelB1 r < 40 := by
    rw [div_lt_iff₀ hB1_pos, deriv2_firstLevelB1_eq hr0]
    nlinarith
  have hG1_gt : 1 < proofIG1 r := by
    rw [proofIG1_eq_of_pos hr0 hB1_pos]
    have hsq : 0 ≤ r ^ 2 * (deriv firstLevelB1 r / firstLevelB1 r) ^ 2 := by positivity
    have hlin : 0 < r * (deriv firstLevelB1 r / firstLevelB1 r) := by positivity
    nlinarith
  exact ⟨hG1_gt, hB1_gt, hB1p_pos, hq1_lt, hB1pp_pos, hq2_lt⟩

/-- For every $L = 4r \ge 1$, the first-summand curvature functional satisfies
$\mathcal{G}_1(r) > 1$. -/
theorem proofIG1_gt_one_of_ge_one {r : ℝ} (hL : 1 ≤ 4 * r) : 1 < proofIG1 r := by
  rcases le_total (4 * r) 4 with hle | hge
  · exact (first_term_bounds_mid hL hle).1
  · exact (first_term_bounds_large hge).1

end Papers.arxiv_2608_19160
