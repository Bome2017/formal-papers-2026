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

public import PaperLib.NumberTheory.LSeries.RiemannXi.MellinTheta
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.RealTheta
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Complex.ParameterSeries

/-!
# Core Definitions and Equivalent Curvature Quantities

This module defines the Csordas-normalized Riemann theta kernel $\Phi(r)$, its complex analytic
extension, the rescaled kernel $s(t) = \Phi(\sqrt{t})$ extending analytically across $t = 0$,
the first Laguerre expression $f(t) = s'(t)^2 - s(t) s''(t)$, the curvature numerator
$\mathcal{C}(t) = f(t) f''(t) - f'(t)^2$, and the logarithmic-derivative quantities
$A_0(r), B_0(r), \mathcal{G}(r)$ used in the direct proof.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_19160

open Filter Set Topology
open scoped NNReal ENNReal

/-! ### 1. The Riemann Theta Kernel $\Phi$ -/

/-- The $(m + 1)$-th summand $\phi_{m+1}(r)$ of the Csordas-normalized Riemann theta kernel:
$$\phi_{m+1}(r) = \pi (m+1)^2 \bigl(2 \pi (m+1)^2 e^{4r} - 3\bigr)
  \exp\bigl(5r - \pi (m+1)^2 e^{4r}\bigr).$$ -/
noncomputable def riemannThetaKernelTerm (m : ℕ) (r : ℝ) : ℝ :=
  Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 *
    (2 * Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (4 * r) - 3) *
    Real.exp (5 * r - Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (4 * r))

/-- Definitional expansion of `riemannThetaKernelTerm`. -/
theorem riemannThetaKernelTerm_def (m : ℕ) (r : ℝ) :
    riemannThetaKernelTerm m r =
      Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 *
        (2 * Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (4 * r) - 3) *
        Real.exp (5 * r - Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (4 * r)) := by rfl

/-- The Csordas-normalized Riemann theta kernel
$$\Phi(r) = \sum_{m=1}^{\infty} \pi m^2 \bigl(2 \pi m^2 e^{4r} - 3\bigr)
  \exp\bigl(5r - \pi m^2 e^{4r}\bigr).$$ -/
noncomputable def riemannThetaKernel (r : ℝ) : ℝ := ∑' m : ℕ, riemannThetaKernelTerm m r

/-- Definitional series expansion of `riemannThetaKernel`. -/
theorem riemannThetaKernel_def (r : ℝ) :
    riemannThetaKernel r = ∑' m : ℕ, riemannThetaKernelTerm m r := by rfl

/-- The series defining `riemannThetaKernel` is summable for every real $r$. -/
theorem summable_riemannThetaKernelTerm (r : ℝ) :
    Summable fun m : ℕ ↦ riemannThetaKernelTerm m r := by
  have hx : 0 < Real.exp (4 * r) := Real.exp_pos (4 * r)
  refine (((Real.summable_pow_mul_exp_neg_pi_mul_sq_nat 4 hx).mul_left
      (2 * Real.pi ^ 2 * Real.exp (9 * r))).sub
    ((Real.summable_pow_mul_exp_neg_pi_mul_sq_nat 2 hx).mul_left
      (3 * Real.pi * Real.exp (5 * r)))).congr fun m ↦ ?_
  rw [riemannThetaKernelTerm_def, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg,
    show Real.exp (9 * r) = Real.exp (4 * r) * Real.exp (5 * r) by
      rw [← Real.exp_add]; congr 1; ring,
    show -Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (4 * r) =
      -(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (4 * r)) by ring]
  ring

/-- Canonical link between `riemannThetaKernel` and `riemannXiKernel`:
$$\Phi(r) = \frac{1}{2} e^r \Phi_{\Xi}(e^{2r}).$$ -/
theorem riemannThetaKernel_eq_riemannXiKernel (r : ℝ) :
    riemannThetaKernel r = (1 / 2 : ℝ) * Real.exp r * riemannXiKernel (Real.exp (2 * r)) := by
  rw [riemannThetaKernel_def, riemannXiKernel_eq_tsum (Real.exp_pos (2 * r)),
    show ∀ s : ℝ, (1 / 2 : ℝ) * Real.exp r * (2 * s) = Real.exp r * s from fun _ ↦ by ring,
    ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [riemannThetaKernelTerm_def, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg,
    show Real.exp (2 * r) ^ 2 = Real.exp (4 * r) by rw [← Real.exp_nat_mul]; congr 1; ring,
    show Real.exp (2 * r) ^ 4 = Real.exp (4 * r) * Real.exp (4 * r) by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring,
    show Real.exp (5 * r) = Real.exp r * Real.exp (4 * r) by rw [← Real.exp_add]; congr 1; ring,
    show -Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (4 * r) =
      -(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (4 * r)) by ring]
  ring

/-- `riemannThetaKernel` is even on $\mathbb{R}$. -/
@[simp]
theorem riemannThetaKernel_neg (r : ℝ) : riemannThetaKernel (-r) = riemannThetaKernel r := by
  rw [riemannThetaKernel_eq_riemannXiKernel, riemannThetaKernel_eq_riemannXiKernel]
  have h := exp_half_mul_riemannXiKernel_exp_neg (2 * r)
  rw [show -(2 * r) / 2 = -r by ring, show 2 * r / 2 = r by ring,
    show -(2 * r) = 2 * -r by ring] at h
  rw [mul_assoc, h, ← mul_assoc]

/-- `riemannThetaKernel` satisfies `Function.Even`. -/
theorem riemannThetaKernel_even : Function.Even riemannThetaKernel := riemannThetaKernel_neg

/-- `riemannThetaKernel` is strictly positive on $\mathbb{R}$. -/
theorem riemannThetaKernel_pos (r : ℝ) : 0 < riemannThetaKernel r := by
  rw [riemannThetaKernel_eq_riemannXiKernel]
  positivity [Real.exp_pos r, riemannXiKernel_pos (Real.exp_pos (2 * r))]

/-- `riemannThetaKernel` is everywhere nonzero on $\mathbb{R}$. -/
theorem riemannThetaKernel_ne_zero (r : ℝ) : riemannThetaKernel r ≠ 0 :=
  (riemannThetaKernel_pos r).ne'

/-- `riemannThetaKernel` is real-analytic (and hence smooth) on $\mathbb{R}$. -/
theorem contDiff_riemannThetaKernel : ContDiff ℝ ⊤ riemannThetaKernel := by
  rw [show riemannThetaKernel =
      fun r : ℝ ↦ (1 / 2 : ℝ) * Real.exp r * riemannXiKernel (Real.exp (2 * r)) from
    funext riemannThetaKernel_eq_riemannXiKernel]
  exact (contDiff_const.mul Real.contDiff_exp).mul
    (contDiffOn_riemannXiKernel.comp_contDiff
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)) fun r ↦ Real.exp_pos (2 * r))

/-- Differential operator representation of `riemannThetaKernel` in terms of `Real.jacobiTheta₃`:
with $x = e^{4r}$, $\Phi(r) = x^{5/4} \bigl(x \theta_3''(x) + \frac{3}{2} \theta_3'(x)\bigr)$. -/
theorem riemannThetaKernel_eq_theta3_op (r : ℝ) :
    riemannThetaKernel r =
      (Real.exp (4 * r)) ^ ((5 : ℝ) / 4) *
        (Real.exp (4 * r) * deriv (deriv Real.jacobiTheta₃) (Real.exp (4 * r)) +
          (3 / 2 : ℝ) * deriv Real.jacobiTheta₃ (Real.exp (4 * r))) := by
  have hx : 0 < Real.exp (4 * r) := Real.exp_pos (4 * r)
  have hEq : Real.jacobiTheta₃ =ᶠ[𝓝 (Real.exp (4 * r))] fun y ↦ 1 + 2 * Real.riemannPsi y :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun _ hy ↦
      Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi hy
  have hd1_eq : deriv Real.jacobiTheta₃ =ᶠ[𝓝 (Real.exp (4 * r))]
      fun y ↦ 2 * deriv Real.riemannPsi y := by
    filter_upwards [hEq.eventuallyEq_nhds, isOpen_Ioi.mem_nhds hx] with y hy hy_pos
    have hd := (Real.contDiffOn_riemannPsi.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioi.mem_nhds hy_pos)
    rw [hy.deriv_eq]; simp [((hasDerivAt_const y 1).fun_add (hd.hasDerivAt.const_mul 2)).deriv]
  have hd2 : deriv (deriv Real.jacobiTheta₃) (Real.exp (4 * r)) =
      2 * deriv (deriv Real.riemannPsi) (Real.exp (4 * r)) := by
    rw [hd1_eq.deriv_eq]
    have hcd1 := Real.contDiffOn_riemannPsi.deriv_of_isOpen (m := ⊤) isOpen_Ioi (by simp)
    exact (((hcd1.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioi.mem_nhds hx)).hasDerivAt.const_mul 2).deriv
  rw [riemannThetaKernel_eq_riemannXiKernel, riemannXiKernel_def, hd1_eq.eq_of_nhds, hd2,
    show (Real.exp (4 * r)) ^ ((5 : ℝ) / 4) = Real.exp r * Real.exp (4 * r) by
      rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring,
    show Real.exp (2 * r) ^ 2 = Real.exp (4 * r) by rw [← Real.exp_nat_mul]; congr 1; ring,
    show Real.exp (2 * r) ^ 4 = Real.exp (4 * r) * Real.exp (4 * r) by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring]; ring

/-! ### 2. Complex Analytic Extension and the Rescaled Kernel $s(t) = \Phi(\sqrt{t})$ -/

/-- Complex $(m + 1)$-th summand $\phi_{m+1}(r)$ of the Riemann theta kernel. -/
noncomputable def riemannThetaKernelComplexTerm (m : ℕ) (r : ℂ) : ℂ :=
  (Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 *
    (2 * (Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 * Complex.exp (4 * r) - 3) *
    Complex.exp (5 * r - (Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 * Complex.exp (4 * r))

/-- Definitional expansion of `riemannThetaKernelComplexTerm`. -/
theorem riemannThetaKernelComplexTerm_def (m : ℕ) (r : ℂ) :
    riemannThetaKernelComplexTerm m r =
      (Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 *
        (2 * (Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 * Complex.exp (4 * r) - 3) *
        Complex.exp (5 * r - (Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 * Complex.exp (4 * r)) := by
  rfl

/-- Complex analytic extension $\Phi_{\mathbb{C}}(r)$ of the Riemann theta kernel on the domain
$\{r \in \mathbb{C} \mid \mathrm{Re}(e^{4r}) > 0\}$. -/
noncomputable def riemannThetaKernelComplex (r : ℂ) : ℂ :=
  ∑' m : ℕ, riemannThetaKernelComplexTerm m r

/-- Definitional series expansion of `riemannThetaKernelComplex`. -/
theorem riemannThetaKernelComplex_def (r : ℂ) :
    riemannThetaKernelComplex r = ∑' m : ℕ, riemannThetaKernelComplexTerm m r := by rfl

/-- Along the real axis, `riemannThetaKernelComplexTerm` agrees with `riemannThetaKernelTerm`. -/
theorem riemannThetaKernelComplexTerm_ofReal (m : ℕ) (r : ℝ) :
    riemannThetaKernelComplexTerm m (r : ℂ) = (riemannThetaKernelTerm m r : ℂ) := by
  rw [riemannThetaKernelComplexTerm_def, riemannThetaKernelTerm_def]; push_cast; rfl

/-- Along the real axis, `riemannThetaKernelComplex` agrees with `riemannThetaKernel`. -/
theorem riemannThetaKernelComplex_ofReal (r : ℝ) :
    riemannThetaKernelComplex (r : ℂ) = (riemannThetaKernel r : ℂ) := by
  rw [riemannThetaKernelComplex_def, riemannThetaKernel_def, Complex.ofReal_tsum]
  exact tsum_congr fun m ↦ riemannThetaKernelComplexTerm_ofReal m r

private lemma norm_riemannThetaKernelComplexTerm_le {m : ℕ} {r : ℂ} {δ M4 M5 : ℝ}
    (hδ : δ ≤ (Complex.exp (4 * r)).re) (hM4 : ‖Complex.exp (4 * r)‖ ≤ M4)
    (hM5 : ‖Complex.exp (5 * r)‖ ≤ M5) :
    ‖riemannThetaKernelComplexTerm m r‖ ≤
      (2 * Real.pi ^ 2 * M4 * M5) *
        (((m + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * δ)) +
      (3 * Real.pi * M5) *
        (((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * δ)) := by
  have hM4_nn : 0 ≤ M4 := (norm_nonneg _).trans hM4
  have hM5_nn : 0 ≤ M5 := (norm_nonneg _).trans hM5
  set q : ℝ := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2
  have hq_nn : 0 ≤ q := by positivity
  rw [riemannThetaKernelComplexTerm_def, mul_assoc (2 : ℂ),
    show (Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 = (q : ℂ) by simp [q], norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hq_nn]
  have hlin : ‖2 * (q : ℂ) * Complex.exp (4 * r) - 3‖ ≤ 2 * q * M4 + 3 :=
    (norm_sub_le _ _).trans <| by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hq_nn,
        Complex.norm_ofNat]; gcongr
  have hexp : ‖Complex.exp (5 * r - (q : ℂ) * Complex.exp (4 * r))‖ ≤ M5 * Real.exp (-q * δ) := by
    rw [Complex.exp_sub, norm_div, Complex.norm_exp, Complex.norm_exp, Complex.re_ofReal_mul,
      div_eq_mul_inv, ← Real.exp_neg]
    exact mul_le_mul (by simpa [Complex.norm_exp] using hM5)
      (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le hM5_nn
  calc q * ‖2 * (q : ℂ) * Complex.exp (4 * r) - 3‖ *
        ‖Complex.exp (5 * r - (q : ℂ) * Complex.exp (4 * r))‖
      ≤ q * (2 * q * M4 + 3) * (M5 * Real.exp (-q * δ)) := by gcongr
    _ = _ := by
      dsimp only [q]
      rw [show -(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2) * δ =
        -Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * δ by ring]; ring

/-- The complex theta-kernel series is summable whenever $\mathrm{Re}(e^{4r}) > 0$. -/
theorem summable_riemannThetaKernelComplexTerm {r : ℂ}
    (hr : 0 < (Complex.exp (4 * r)).re) :
    Summable fun m : ℕ ↦ riemannThetaKernelComplexTerm m r :=
  Summable.of_norm_bounded
    (((Real.summable_pow_mul_exp_neg_pi_mul_sq_nat 4 hr).mul_left _).add
      ((Real.summable_pow_mul_exp_neg_pi_mul_sq_nat 2 hr).mul_left _))
    fun _ ↦ norm_riemannThetaKernelComplexTerm_le le_rfl le_rfl le_rfl

/-- `riemannThetaKernelComplex` is holomorphic on
$\{r \in \mathbb{C} \mid \mathrm{Re}(e^{4r}) > 0\}$. -/
theorem differentiableOn_riemannThetaKernelComplex :
    DifferentiableOn ℂ riemannThetaKernelComplex {r : ℂ | 0 < (Complex.exp (4 * r)).re} := by
  let U : Set ℂ := {r : ℂ | 0 < (Complex.exp (4 * r)).re}
  have hc4 : Continuous fun r : ℂ ↦ Complex.exp (4 * r) := by fun_prop
  have hU_open : IsOpen U := isOpen_lt continuous_const (Complex.continuous_re.comp hc4)
  have hpart : ∀ N : ℕ, DifferentiableOn ℂ
      (fun r : ℂ ↦ ∑ m ∈ Finset.range N, riemannThetaKernelComplexTerm m r) U := fun N ↦
    (Differentiable.fun_sum fun m _ ↦ by
      change Differentiable ℂ (fun r : ℂ ↦ riemannThetaKernelComplexTerm m r)
      simp only [riemannThetaKernelComplexTerm_def]; fun_prop).differentiableOn
  refine TendstoLocallyUniformlyOn.differentiableOn (φ := atTop) ?_
    (Eventually.of_forall hpart) hU_open
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU_open]
  intro K hKU hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact tendstoUniformlyOn_empty
  · obtain ⟨r0, hr0K, hr0min⟩ :=
      hK.exists_isMinOn hKne (Complex.continuous_re.comp hc4).continuousOn
    obtain ⟨r4, _, hr4max⟩ := hK.exists_isMaxOn hKne (continuous_norm.comp hc4).continuousOn
    obtain ⟨r5, _, hr5max⟩ := hK.exists_isMaxOn hKne
      (by fun_prop : Continuous fun r : ℂ ↦ ‖Complex.exp (5 * r)‖).continuousOn
    have hδ : 0 < (Complex.exp (4 * r0)).re := hKU hr0K
    exact tendstoUniformlyOn_tsum_nat
      (((Real.summable_pow_mul_exp_neg_pi_mul_sq_nat 4 hδ).mul_left
          (2 * Real.pi ^ 2 * ‖Complex.exp (4 * r4)‖ * ‖Complex.exp (5 * r5)‖)).add
        ((Real.summable_pow_mul_exp_neg_pi_mul_sq_nat 2 hδ).mul_left
          (3 * Real.pi * ‖Complex.exp (5 * r5)‖)))
      fun _ _ hrK ↦ norm_riemannThetaKernelComplexTerm_le (hr0min hrK) (hr4max hrK) (hr5max hrK)

private lemma exp_four_re_pos_of_abs_im_lt {r : ℂ} (hr : |r.im| < Real.pi / 8) :
    0 < (Complex.exp (4 * r)).re := by
  rw [Complex.exp_re, show (4 * r).im = 4 * r.im by simp]
  exact mul_pos (Real.exp_pos _)
    (Real.cos_pos_of_mem_Ioo (by rw [abs_lt] at hr; constructor <;> linarith))

/-- `riemannThetaKernelComplex` is even on the horizontal strip $|\mathrm{Im} r| < \pi / 8$. -/
theorem riemannThetaKernelComplex_neg {r : ℂ} (hr : |r.im| < Real.pi / 8) :
    riemannThetaKernelComplex (-r) = riemannThetaKernelComplex r := by
  let S : Set ℂ := Complex.imCLM ⁻¹' Set.Ioo (-(Real.pi / 8)) (Real.pi / 8)
  have hS_mem : ∀ z : ℂ, z ∈ S ↔ |z.im| < Real.pi / 8 := fun z ↦ by simp [S, abs_lt]
  have hS_open : IsOpen S := isOpen_Ioo.preimage Complex.imCLM.continuous
  have hf_diff : DifferentiableOn ℂ riemannThetaKernelComplex S :=
    differentiableOn_riemannThetaKernelComplex.mono fun _ hz ↦
      exp_four_re_pos_of_abs_im_lt ((hS_mem _).mp hz)
  have hg_diff : DifferentiableOn ℂ (fun z : ℂ ↦ riemannThetaKernelComplex (-z)) S :=
    hf_diff.comp (differentiableOn_neg S) fun z hz ↦
      (hS_mem (-z)).mpr (by simpa [abs_neg] using (hS_mem z).mp hz)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ),
      riemannThetaKernelComplex (-z) = riemannThetaKernelComplex z := by
    rw [frequently_nhdsWithin_iff, Filter.Frequently, Metric.eventually_nhds_iff]; push Not
    intro ε hε
    refine ⟨((ε / 2 : ℝ) : ℂ), by
      simp only [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith, ?_, by simp [hε.ne']⟩
    rw [← Complex.ofReal_neg, riemannThetaKernelComplex_ofReal,
      riemannThetaKernelComplex_ofReal, riemannThetaKernel_neg]
  exact (hg_diff.analyticOnNhd hS_open).eqOn_of_preconnected_of_frequently_eq
    (hf_diff.analyticOnNhd hS_open)
    ((convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap).isPreconnected
    ((hS_mem 0).mpr (by simp [Real.pi_pos])) hfreq ((hS_mem r).mpr hr)

/-- Complex rescaled kernel $s_{\mathbb{C}}(z) = \Phi_{\mathbb{C}}(z^{1/2})$, which is holomorphic
on the disk $|z| < (\pi / 8)^2$ and equals $\Phi(\sqrt{t})$ on $[0, \infty)$. -/
noncomputable def sFunComplex (z : ℂ) : ℂ := riemannThetaKernelComplex (z ^ ((1 : ℂ) / 2))

/-- Definitional expansion of `sFunComplex`. -/
theorem sFunComplex_def (z : ℂ) :
    sFunComplex z = riemannThetaKernelComplex (z ^ ((1 : ℂ) / 2)) := by rfl

/-- The rescaled kernel $s(t) = \mathrm{Re}\, s_{\mathbb{C}}(t)$, which equals
$\Phi(\sqrt{t})$ for all $t \ge 0$ and is real-analytic on $(-(\pi/8)^2, \infty)$. -/
noncomputable def sFun (t : ℝ) : ℝ := (sFunComplex (t : ℂ)).re

/-- Definitional expansion of `sFun`. -/
theorem sFun_def (t : ℝ) : sFun t = (sFunComplex (t : ℂ)).re := by rfl

private lemma cpow_half_sq (z : ℂ) : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz; rw [Complex.zero_cpow (by norm_num)]; norm_num
  · rw [Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul,
      show (2 : ℕ) * (Complex.log z * ((1 : ℂ) / 2)) = Complex.log z by push_cast; ring,
      Complex.exp_log hz]

private lemma norm_cpow_half (z : ℂ) : ‖z ^ ((1 : ℂ) / 2)‖ = Real.sqrt ‖z‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← norm_pow, cpow_half_sq]

/-- On $[0, \infty)$, `sFunComplex` coincides with `riemannThetaKernel (Real.sqrt t)`. -/
theorem sFunComplex_ofReal_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    sFunComplex (t : ℂ) = (riemannThetaKernel (Real.sqrt t) : ℂ) := by
  rw [sFunComplex_def, ← riemannThetaKernelComplex_ofReal]
  congr 1; rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ht]; norm_num

/-- On $[0, \infty)$, `sFun t = riemannThetaKernel (Real.sqrt t)`. -/
theorem sFun_eq_of_nonneg {t : ℝ} (ht : 0 ≤ t) : sFun t = riemannThetaKernel (Real.sqrt t) := by
  rw [sFun_def, sFunComplex_ofReal_of_nonneg ht, Complex.ofReal_re]

/-- For every real $r$, $s(r^2) = \Phi(r)$. -/
theorem sFun_sq (r : ℝ) : sFun (r ^ 2) = riemannThetaKernel r := by
  rw [sFun_eq_of_nonneg (sq_nonneg r), Real.sqrt_sq_eq_abs]
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
  · rw [abs_of_nonpos hr, riemannThetaKernel_neg]

/-- On the strip $|\mathrm{Im} r| < \pi / 8$, $s_{\mathbb{C}}(r^2) = \Phi_{\mathbb{C}}(r)$. -/
theorem sFunComplex_sq {r : ℂ} (hr : |r.im| < Real.pi / 8) :
    sFunComplex (r ^ 2) = riemannThetaKernelComplex r := by
  rw [sFunComplex_def]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (cpow_half_sq (r ^ 2)) with h | h
  · rw [h]
  · rw [h, riemannThetaKernelComplex_neg hr]

/-- Power-series expansion of `sFunComplex` at $0$ on every open disk of radius $R^2$ with
$0 < R < \pi / 8$. -/
theorem hasFPowerSeriesOnBall_sFunComplex {R : ℝ} (hR0 : 0 < R) (hR : R < Real.pi / 8) :
    HasFPowerSeriesOnBall sFunComplex
      (FormalMultilinearSeries.ofScalars ℂ
        (fun k ↦ iteratedDeriv (2 * k) riemannThetaKernelComplex 0 / ((2 * k).factorial : ℂ)))
      0 (ENNReal.ofReal (R ^ 2)) := by
  have hcb : Metric.closedBall (0 : ℂ) R ⊆ {z : ℂ | 0 < (Complex.exp (4 * z)).re} := fun z hz ↦
    exp_four_re_pos_of_abs_im_lt ((Complex.abs_im_le_norm z).trans_lt
      ((by simpa [Metric.mem_closedBall, dist_zero_right] using hz : ‖z‖ ≤ R).trans_lt hR))
  let Rnn : ℝ≥0 := ⟨R, hR0.le⟩
  let P := cauchyPowerSeries riemannThetaKernelComplex 0 Rnn
  have hdiff_cb := differentiableOn_riemannThetaKernelComplex.mono hcb
  have hp : HasFPowerSeriesOnBall riemannThetaKernelComplex P 0 (Rnn : ℝ≥0∞) :=
    hdiff_cb.hasFPowerSeriesOnBall hR0
  let c : ℕ → ℂ := fun n ↦ iteratedDeriv n riemannThetaKernelComplex 0 / (n.factorial : ℂ)
  let q := FormalMultilinearSeries.ofScalars ℂ (fun k ↦ c (2 * k))
  have hnorm_le : ∀ k : ℕ, ‖q k‖ ≤ ‖P (2 * k)‖ := fun k ↦ by
    have hfac := hp.factorial_smul (y := (1 : ℂ)) (2 * k)
    rw [nsmul_eq_mul, ← iteratedDeriv_eq_iteratedFDeriv] at hfac
    have hc : P (2 * k) (fun _ ↦ 1) = c (2 * k) := by
      dsimp [c]; rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), mul_comm, hfac]
    rw [FormalMultilinearSeries.ofScalars_norm, ← hc]
    exact (P (2 * k)).le_opNorm (fun _ : Fin (2 * k) ↦ (1 : ℂ)) |>.trans_eq (by simp)
  have hrad : ENNReal.ofReal (R ^ 2) ≤ q.radius := by
    obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn
      (hdiff_cb.continuousOn.mono Metric.sphere_subset_closedBall)
    rw [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg R)]
    refine q.le_radius_of_bound (r := ⟨R ^ 2, sq_nonneg R⟩) M fun k ↦ ?_
    change ‖q k‖ * (R ^ 2) ^ k ≤ M; rw [← pow_mul]
    calc _ ≤ ‖P (2 * k)‖ * R ^ (2 * k) := mul_le_mul_of_nonneg_right (hnorm_le k) (by positivity)
      _ ≤ (M * R⁻¹ ^ (2 * k)) * R ^ (2 * k) := mul_le_mul_of_nonneg_right
          (TauCeti.norm_cauchyPowerSeries_le_of_bound hR0 hM (2 * k)) (by positivity)
      _ = M := by rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hR0.ne', one_pow, mul_one]
  refine ⟨hrad, ENNReal.ofReal_pos.mpr (sq_pos_of_pos hR0), fun {z} hz ↦ ?_⟩
  simp only [zero_add]
  have hz_norm : ‖z‖ < R ^ 2 := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm,
      ENNReal.ofReal_eq_coe_nnreal (sq_nonneg R), ENNReal.coe_lt_coe] at hz; exact hz
  set w : ℂ := z ^ ((1 : ℂ) / 2)
  have hw_norm : ‖w‖ < R := by
    rw [norm_cpow_half]
    exact (Real.sqrt_lt_sqrt (norm_nonneg z) hz_norm).trans_eq (Real.sqrt_sq hR0.le)
  have hw_ball : w ∈ Metric.eball (0 : ℂ) (Rnn : ℝ≥0∞) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe]; exact hw_norm
  have hsum_of : ∀ u ∈ Metric.eball (0 : ℂ) (Rnn : ℝ≥0∞),
      HasSum (fun n ↦ c n * u ^ n) (riemannThetaKernelComplex u) := fun u hu ↦ by
    have h := hp.hasSum_iteratedFDeriv hu; simp only [zero_add] at h
    refine h.congr_fun fun n ↦ ?_
    have hdiag : iteratedFDeriv ℂ n riemannThetaKernelComplex 0 (fun _ ↦ u) =
        u ^ n * iteratedDeriv n riemannThetaKernelComplex 0 := by
      rw [iteratedDeriv_eq_iteratedFDeriv]
      simpa [smul_eq_mul, Finset.prod_const] using
        (iteratedFDeriv ℂ n riemannThetaKernelComplex 0).map_smul_univ
          (fun _ : Fin n ↦ u) (fun _ : Fin n ↦ (1 : ℂ))
    rw [hdiag, smul_eq_mul]; dsimp [c]; ring
  have hsum_neg : HasSum (fun n ↦ c n * (-w) ^ n) (riemannThetaKernelComplex w) := by
    rw [← riemannThetaKernelComplex_neg ((Complex.abs_im_le_norm w).trans_lt (hw_norm.trans hR))]
    exact hsum_of (-w) (by simpa [Metric.mem_eball, edist_zero_right] using hw_ball)
  have hsum_avg : HasSum (fun n ↦ ((1 + (-1 : ℂ) ^ n) / 2) * (c n * w ^ n))
      (riemannThetaKernelComplex w) := by
    have hadd := ((hsum_of w hw_ball).add hsum_neg).div_const (2 : ℂ)
    rw [add_self_div_two] at hadd
    exact hadd.congr_fun fun n ↦ by rw [neg_eq_neg_one_mul, mul_pow]; ring
  have hzero : ∀ n ∉ Set.range (fun k : ℕ ↦ 2 * k),
      ((1 + (-1 : ℂ) ^ n) / 2) * (c n * w ^ n) = 0 := fun n hn ↦ by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
    · exact (hn ⟨k, by dsimp; omega⟩).elim
    · rw [hodd.neg_one_pow]; ring
  rw [sFunComplex_def]
  refine (((show Function.Injective (fun k : ℕ ↦ 2 * k) from fun _ _ h ↦ by dsimp at h; omega
    ).hasSum_iff hzero).mpr hsum_avg).congr_fun fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Even.neg_one_pow ⟨k, by omega⟩,
    pow_mul, cpow_half_sq z]; ring

/-- `sFunComplex` is analytic on the open disk $|z| < (\pi / 8)^2$. -/
theorem analyticOnNhd_sFunComplex :
    AnalyticOnNhd ℂ sFunComplex (Metric.ball (0 : ℂ) ((Real.pi / 8) ^ 2)) := by
  intro z hz
  have hz_norm : ‖z‖ < (Real.pi / 8) ^ 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  set R := (Real.sqrt ‖z‖ + Real.pi / 8) / 2 with hR_def
  have hsqrt_lt : Real.sqrt ‖z‖ < Real.pi / 8 :=
    (Real.sqrt_lt_sqrt (norm_nonneg z) hz_norm).trans_eq (Real.sqrt_sq (by positivity))
  have hR0 : 0 < R := by linarith [Real.sqrt_nonneg ‖z‖, Real.pi_pos]
  exact (hasFPowerSeriesOnBall_sFunComplex hR0 (by linarith)).analyticOnNhd z (by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm,
      ENNReal.ofReal_eq_coe_nnreal (sq_nonneg R), ENNReal.coe_lt_coe]
    exact (Real.sq_sqrt (norm_nonneg z)).symm.trans_lt
      (sq_lt_sq' (by linarith [Real.sqrt_nonneg ‖z‖]) (by linarith)))

/-- `sFunComplex` is holomorphic on the open disk $|z| < (\pi / 8)^2$. -/
theorem differentiableOn_sFunComplex :
    DifferentiableOn ℂ sFunComplex (Metric.ball (0 : ℂ) ((Real.pi / 8) ^ 2)) :=
  analyticOnNhd_sFunComplex.differentiableOn

private lemma conj_riemannThetaKernelComplex (r : ℂ) :
    starRingEnd ℂ (riemannThetaKernelComplex r) =
      riemannThetaKernelComplex (starRingEnd ℂ r) := by
  rw [riemannThetaKernelComplex_def, riemannThetaKernelComplex_def, Complex.conj_tsum]
  exact tsum_congr fun _ ↦ by
    simp only [riemannThetaKernelComplexTerm_def, map_mul, map_sub, map_pow, Complex.conj_ofReal,
      map_natCast, map_ofNat, ← Complex.exp_conj]

/-- On the real interval $(-(\pi/8)^2, (\pi/8)^2)$, `sFunComplex (t : ℂ)` is real and equals
`(sFun t : ℂ)`. -/
theorem ofReal_sFun_eq_sFunComplex {t : ℝ} (ht : |t| < (Real.pi / 8) ^ 2) :
    (sFun t : ℂ) = sFunComplex (t : ℂ) := by
  rcases le_total 0 t with ht0 | ht0
  · rw [sFun_eq_of_nonneg ht0, sFunComplex_ofReal_of_nonneg ht0]
  · have hconj : starRingEnd ℂ (sFunComplex (t : ℂ)) = sFunComplex (t : ℂ) := by
      rw [sFunComplex_def, conj_riemannThetaKernelComplex]
      have hcpow : (t : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt (-t) : ℂ) * Complex.I := by
        rw [Complex.ofReal_cpow_of_nonpos ht0, ← Complex.ofReal_neg,
          show ((-t : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt (-t) : ℂ) by
            rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (neg_nonneg.mpr ht0)]; norm_num,
          show Real.pi * Complex.I * ((1 : ℂ) / 2) = (Real.pi / 2 : ℂ) * Complex.I by ring,
          Complex.exp_mul_I]; simp
      rw [hcpow, show starRingEnd ℂ ((Real.sqrt (-t) : ℂ) * Complex.I) =
          -((Real.sqrt (-t) : ℂ) * Complex.I) by simp [Complex.conj_I]]
      refine riemannThetaKernelComplex_neg ?_
      rw [abs_of_nonpos ht0] at ht
      rw [show ((Real.sqrt (-t) : ℂ) * Complex.I).im = Real.sqrt (-t) by simp,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (Real.sqrt_lt_sqrt (neg_nonneg.mpr ht0) ht).trans_eq (Real.sqrt_sq (by positivity))
    exact Complex.ext (by simp [sFun_def]) (by simp [Complex.conj_eq_iff_im.mp hconj])

private lemma ofReal_iteratedDeriv_of_differentiableOn {U : Set ℂ} {I : Set ℝ}
    (hU : IsOpen U) (hI : IsOpen I) (hmaps : ∀ x ∈ I, (x : ℂ) ∈ U) (n : ℕ) :
    ∀ {f : ℝ → ℝ} {F : ℂ → ℂ}, DifferentiableOn ℂ F U → ContDiffOn ℝ ⊤ f I →
      (∀ x ∈ I, (f x : ℂ) = F (x : ℂ)) →
      ∀ x ∈ I, ((iteratedDeriv n f x : ℝ) : ℂ) = iteratedDeriv n F (x : ℂ) := by
  induction n with
  | zero => intro f F _ _ heq x hx; simpa using heq x hx
  | succ n ih =>
    intro f F hF hf heq x hx
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hF_cd0 : ContDiffOn ℂ ⊤ F U := hF.contDiffOn hU
    have hF_cd : ContDiffOn ℂ ⊤ (deriv F) U := hF_cd0.deriv_of_isOpen hU (by simp)
    refine ih (hF_cd.differentiableOn (by simp))
      (hf.deriv_of_isOpen hI (by simp)) (fun y hy ↦ ?_) x hx
    have hc := (hF.differentiableAt (hU.mem_nhds (hmaps y hy))).hasDerivAt.comp_ofReal
    have hr := ((hf.differentiableOn (by simp)).differentiableAt
      (hI.mem_nhds hy)).hasDerivAt.ofReal_comp
    have hloc : (fun z : ℝ ↦ (f z : ℂ)) =ᶠ[𝓝 y] fun z : ℝ ↦ F (z : ℂ) :=
      Filter.eventually_of_mem (hI.mem_nhds hy) fun z hz ↦ heq z hz
    exact (hr.congr_of_eventuallyEq hloc.symm).unique hc

/-- Along the real axis, real iterated derivatives of `riemannThetaKernel` match complex iterated
derivatives of `riemannThetaKernelComplex`. -/
theorem ofReal_iteratedDeriv_riemannThetaKernel (r : ℝ) (n : ℕ) :
    ((iteratedDeriv n riemannThetaKernel r : ℝ) : ℂ) =
      iteratedDeriv n riemannThetaKernelComplex (r : ℂ) :=
  ofReal_iteratedDeriv_of_differentiableOn
    (isOpen_lt continuous_const (Complex.continuous_re.comp (Complex.continuous_exp.comp
      (continuous_const.mul continuous_id)))) isOpen_univ
    (fun x _ ↦ by
      change 0 < (Complex.exp (4 * (x : ℂ))).re
      rw [show (4 : ℂ) * (x : ℂ) = ((4 * x : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_exp, Complex.ofReal_re]; exact Real.exp_pos (4 * x)) n
    differentiableOn_riemannThetaKernelComplex contDiff_riemannThetaKernel.contDiffOn
    (fun x _ ↦ (riemannThetaKernelComplex_ofReal x).symm) r trivial

/-- `sFun` is real-analytic (and hence smooth) on $(-(\pi/8)^2, \infty)$. -/
theorem contDiffOn_sFun_Ioi_neg : ContDiffOn ℝ ⊤ sFun (Set.Ioi (-((Real.pi / 8) ^ 2))) := by
  have h1 : ContDiffOn ℝ ⊤ sFun (Set.Ioo (-((Real.pi / 8) ^ 2)) ((Real.pi / 8) ^ 2)) :=
    (Complex.reCLM.contDiff.comp_contDiffOn
      (((differentiableOn_sFunComplex.contDiffOn Metric.isOpen_ball).restrict_scalars ℝ).comp
        Complex.ofRealCLM.contDiff.contDiffOn fun t ht ↦ by
          rw [Metric.mem_ball, dist_zero_right, Complex.ofRealCLM_apply, Complex.norm_real,
            Real.norm_eq_abs, abs_lt]; exact ht)).congr fun _ _ ↦ rfl
  have h2 : ContDiffOn ℝ ⊤ sFun (Set.Ioi (0 : ℝ)) :=
    (contDiff_riemannThetaKernel.comp_contDiffOn fun _ ht ↦
      (Real.contDiffAt_sqrt (ne_of_gt ht)).contDiffWithinAt).congr fun _ ht ↦
        sFun_eq_of_nonneg (le_of_lt ht)
  intro t ht
  by_cases hlt : t < (Real.pi / 8) ^ 2
  · exact (h1.contDiffAt (isOpen_Ioo.mem_nhds ⟨ht, hlt⟩)).contDiffWithinAt
  · exact (h2.contDiffAt (isOpen_Ioi.mem_nhds
      (lt_of_lt_of_le (sq_pos_of_pos (by positivity)) (not_lt.mp hlt)))).contDiffWithinAt

private lemma neg_pi_div_eight_sq_lt_zero : -((Real.pi / 8) ^ 2) < 0 :=
  neg_lt_zero.mpr (sq_pos_of_pos (by positivity))

/-- `sFun` is real-analytic (and hence smooth) on $(0, \infty)$. -/
theorem contDiffOn_sFun_Ioi : ContDiffOn ℝ ⊤ sFun (Set.Ioi (0 : ℝ)) :=
  contDiffOn_sFun_Ioi_neg.mono fun _ ht ↦ lt_trans neg_pi_div_eight_sq_lt_zero ht

/-- `sFun` is real-analytic (and hence smooth) at $0$. -/
theorem contDiffAt_sFun_zero : ContDiffAt ℝ ⊤ sFun 0 :=
  contDiffOn_sFun_Ioi_neg.contDiffAt (isOpen_Ioi.mem_nhds neg_pi_div_eight_sq_lt_zero)

/-- On $(-(\pi/8)^2, (\pi/8)^2)$, real iterated derivatives of `sFun` match complex iterated
derivatives of `sFunComplex`. -/
theorem ofReal_iteratedDeriv_sFun {t : ℝ} (ht : |t| < (Real.pi / 8) ^ 2) (n : ℕ) :
    ((iteratedDeriv n sFun t : ℝ) : ℂ) = iteratedDeriv n sFunComplex (t : ℂ) :=
  ofReal_iteratedDeriv_of_differentiableOn Metric.isOpen_ball isOpen_Ioo
    (fun _ hx ↦ by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact hx) n
    differentiableOn_sFunComplex (contDiffOn_sFun_Ioi_neg.mono fun _ hx ↦ hx.1)
    (fun _ hx ↦ ofReal_sFun_eq_sFunComplex (abs_lt.mpr hx)) t (abs_lt.mp ht)

/-- The $k$-th Taylor coefficient of $s(t)$ at $t = 0$ equals the $(2k)$-th Taylor coefficient
of $\Phi(r)$ at $r = 0$. -/
theorem iteratedDeriv_sFun_zero_div_factorial (k : ℕ) :
    iteratedDeriv k sFun 0 / (k.factorial : ℝ) =
      iteratedDeriv (2 * k) riemannThetaKernel 0 / ((2 * k).factorial : ℝ) := by
  have hfac := (hasFPowerSeriesOnBall_sFunComplex (by positivity : 0 < Real.pi / 16)
    (by linarith [Real.pi_pos] : Real.pi / 16 < Real.pi / 8)).factorial_smul (y := (1 : ℂ)) k
  rw [nsmul_eq_mul, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, one_pow, mul_one,
    ← iteratedDeriv_eq_iteratedFDeriv] at hfac
  have h0 : |(0 : ℝ)| < (Real.pi / 8) ^ 2 := by
    simp [sq_pos_of_pos (by positivity : 0 < Real.pi / 8)]
  apply Complex.ofReal_injective; push_cast
  rw [ofReal_iteratedDeriv_sFun h0 k, ofReal_iteratedDeriv_riemannThetaKernel 0 (2 * k),
    Complex.ofReal_zero, div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)),
    mul_comm, hfac]

/-! ### 3. Laguerre Expression, Curvature Numerator, and Proof I Quantities -/

/-- The first Laguerre expression $f(t) = s'(t)^2 - s(t) s''(t)$. -/
noncomputable def laguerreF (t : ℝ) : ℝ := (deriv sFun t) ^ 2 - sFun t * deriv (deriv sFun) t

/-- Definitional expansion of `laguerreF`. -/
theorem laguerreF_def (t : ℝ) :
    laguerreF t = (deriv sFun t) ^ 2 - sFun t * deriv (deriv sFun) t := by rfl

/-- `laguerreF` is real-analytic (and hence smooth) on $(-(\pi/8)^2, \infty)$. -/
theorem contDiffOn_laguerreF_Ioi_neg :
    ContDiffOn ℝ ⊤ laguerreF (Set.Ioi (-((Real.pi / 8) ^ 2))) := by
  have hd1 : ContDiffOn ℝ ⊤ (deriv sFun) (Set.Ioi (-((Real.pi / 8) ^ 2))) :=
    contDiffOn_sFun_Ioi_neg.deriv_of_isOpen isOpen_Ioi (by simp)
  rw [show laguerreF = fun t ↦ (deriv sFun t) ^ 2 - sFun t * deriv (deriv sFun) t from
    funext laguerreF_def]
  exact (hd1.pow 2).sub (contDiffOn_sFun_Ioi_neg.mul (hd1.deriv_of_isOpen isOpen_Ioi (by simp)))

/-- `laguerreF` is real-analytic (and hence smooth) on $(0, \infty)$. -/
theorem contDiffOn_laguerreF_Ioi : ContDiffOn ℝ ⊤ laguerreF (Set.Ioi (0 : ℝ)) :=
  contDiffOn_laguerreF_Ioi_neg.mono fun _ ht ↦ lt_trans neg_pi_div_eight_sq_lt_zero ht

/-- The curvature numerator $\mathcal{C}(t) = f(t) f''(t) - f'(t)^2$. -/
noncomputable def curvatureC (t : ℝ) : ℝ :=
  laguerreF t * deriv (deriv laguerreF) t - (deriv laguerreF t) ^ 2

/-- Definitional expansion of `curvatureC`. -/
theorem curvatureC_def (t : ℝ) :
    curvatureC t = laguerreF t * deriv (deriv laguerreF) t - (deriv laguerreF t) ^ 2 := by rfl

/-- `curvatureC` is real-analytic (and hence smooth) on $(-(\pi/8)^2, \infty)$. -/
theorem contDiffOn_curvatureC_Ioi_neg :
    ContDiffOn ℝ ⊤ curvatureC (Set.Ioi (-((Real.pi / 8) ^ 2))) := by
  have hd1 : ContDiffOn ℝ ⊤ (deriv laguerreF) (Set.Ioi (-((Real.pi / 8) ^ 2))) :=
    contDiffOn_laguerreF_Ioi_neg.deriv_of_isOpen isOpen_Ioi (by simp)
  rw [show curvatureC = fun t ↦ laguerreF t * deriv (deriv laguerreF) t - (deriv laguerreF t) ^ 2
    from funext curvatureC_def]
  exact (contDiffOn_laguerreF_Ioi_neg.mul
    (hd1.deriv_of_isOpen isOpen_Ioi (by simp))).sub (hd1.pow 2)

/-- `curvatureC` is real-analytic (and hence smooth) on $(0, \infty)$. -/
theorem contDiffOn_curvatureC_Ioi : ContDiffOn ℝ ⊤ curvatureC (Set.Ioi (0 : ℝ)) :=
  contDiffOn_curvatureC_Ioi_neg.mono fun _ ht ↦ lt_trans neg_pi_div_eight_sq_lt_zero ht

/-- Second-derivative identity $(\log f)''(t) = \mathcal{C}(t) / f(t)^2$ whenever
$t > -(\pi/8)^2$ and $f(t) > 0$. -/
theorem deriv_deriv_log_laguerreF_eq_of_gt {t : ℝ} (ht : -((Real.pi / 8) ^ 2) < t)
    (hf : 0 < laguerreF t) :
    deriv (deriv (fun x ↦ Real.log (laguerreF x))) t = curvatureC t / (laguerreF t) ^ 2 := by
  have hcd_f := contDiffOn_laguerreF_Ioi_neg.contDiffAt (isOpen_Ioi.mem_nhds ht)
  have hd1_eq : deriv (fun x ↦ Real.log (laguerreF x)) =ᶠ[𝓝 t]
      fun x ↦ deriv laguerreF x / laguerreF x := by
    filter_upwards [(isOpen_Ioi.eventually_mem ht).and
      (hcd_f.continuousAt.eventually (isOpen_Ioi.mem_nhds hf))] with x ⟨hx, hfx⟩
    exact (((contDiffOn_laguerreF_Ioi_neg.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioi.mem_nhds hx)).hasDerivAt.log hfx.ne').deriv
  have hcd_df : ContDiffOn ℝ ⊤ (deriv laguerreF) (Set.Ioi (-((Real.pi / 8) ^ 2))) :=
    contDiffOn_laguerreF_Ioi_neg.deriv_of_isOpen isOpen_Ioi (by simp)
  rw [hd1_eq.deriv_eq, (((hcd_df.differentiableOn (by simp)).differentiableAt
    (isOpen_Ioi.mem_nhds ht)).hasDerivAt.fun_div
    (hcd_f.differentiableAt (by simp)).hasDerivAt hf.ne').deriv, curvatureC_def]; ring

/-- Second-derivative identity $(\log f)''(t) = \mathcal{C}(t) / f(t)^2$ for $t > 0$ with
$f(t) > 0$. -/
theorem deriv_deriv_log_laguerreF_eq {t : ℝ} (ht : 0 < t) (hf : 0 < laguerreF t) :
    deriv (deriv (fun x ↦ Real.log (laguerreF x))) t = curvatureC t / (laguerreF t) ^ 2 :=
  deriv_deriv_log_laguerreF_eq_of_gt (lt_trans neg_pi_div_eight_sq_lt_zero ht) hf

/-- Negative logarithmic derivative $A_0(r) = -\frac{\mathrm{d}}{\mathrm{d}r} \log \Phi(r)$. -/
noncomputable def logNegDerivA0 (r : ℝ) : ℝ := -deriv (fun x ↦ Real.log (riemannThetaKernel x)) r

/-- Definitional expansion of `logNegDerivA0`. -/
theorem logNegDerivA0_def (r : ℝ) :
    logNegDerivA0 r = -deriv (fun x ↦ Real.log (riemannThetaKernel x)) r := by rfl

/-- Explicit quotient form $A_0(r) = -\Phi'(r) / \Phi(r)$. -/
theorem logNegDerivA0_eq_neg_deriv_div (r : ℝ) :
    logNegDerivA0 r = -deriv riemannThetaKernel r / riemannThetaKernel r := by
  rw [logNegDerivA0_def,
    (((contDiff_riemannThetaKernel.differentiable (by simp)) r).hasDerivAt.log
      (riemannThetaKernel_ne_zero r)).deriv, neg_div]

/-- `logNegDerivA0` is real-analytic (and hence smooth) on $\mathbb{R}$. -/
theorem contDiff_logNegDerivA0 : ContDiff ℝ ⊤ logNegDerivA0 := by
  rw [show logNegDerivA0 = fun r ↦ -deriv riemannThetaKernel r / riemannThetaKernel r from
    funext logNegDerivA0_eq_neg_deriv_div]
  have hd1 : ContDiff ℝ ⊤ (deriv riemannThetaKernel) := contDiff_riemannThetaKernel.deriv'
  exact hd1.neg.div contDiff_riemannThetaKernel riemannThetaKernel_ne_zero

/-- First-level concavity quantity $B_0(r) = r A_0'(r) - A_0(r)$. -/
noncomputable def firstLevelB0 (r : ℝ) : ℝ := r * deriv logNegDerivA0 r - logNegDerivA0 r

/-- Definitional expansion of `firstLevelB0`. -/
theorem firstLevelB0_def (r : ℝ) :
    firstLevelB0 r = r * deriv logNegDerivA0 r - logNegDerivA0 r := by rfl

/-- `firstLevelB0` is real-analytic (and hence smooth) on $\mathbb{R}$. -/
theorem contDiff_firstLevelB0 : ContDiff ℝ ⊤ firstLevelB0 := by
  rw [show firstLevelB0 = fun r ↦ r * deriv logNegDerivA0 r - logNegDerivA0 r from
    funext firstLevelB0_def]
  exact (contDiff_id.mul contDiff_logNegDerivA0.deriv').sub contDiff_logNegDerivA0

/-- Direct-proof curvature functional
$$\mathcal{G}(r) = 2 r B_0(r) - r^2 (\log B_0)''(r) + r (\log B_0)'(r) - 6.$$ -/
noncomputable def proofIG (r : ℝ) : ℝ :=
  2 * r * firstLevelB0 r - r ^ 2 * deriv (deriv (fun x ↦ Real.log (firstLevelB0 x))) r +
    r * deriv (fun x ↦ Real.log (firstLevelB0 x)) r - 6

/-- Definitional expansion of `proofIG`. -/
theorem proofIG_def (r : ℝ) :
    proofIG r =
      2 * r * firstLevelB0 r - r ^ 2 * deriv (deriv (fun x ↦ Real.log (firstLevelB0 x))) r +
        r * deriv (fun x ↦ Real.log (firstLevelB0 x)) r - 6 := by rfl

private lemma differentiableAt_deriv_of_contDiffAt {f : ℝ → ℝ} {x : ℝ}
    (h : ContDiffAt ℝ ⊤ f x) : DifferentiableAt ℝ (deriv f) x := by
  obtain ⟨s, hs, hcd⟩ := h.contDiffOn (m := ⊤) (by simp) (by simp)
  obtain ⟨u, hu_sub, hu_open, hxu⟩ := mem_nhds_iff.mp hs
  have h1 : ContDiffOn ℝ ⊤ (deriv f) u := (hcd.mono hu_sub).deriv_of_isOpen hu_open (by simp)
  exact (h1.differentiableOn (by simp)).differentiableAt (hu_open.mem_nhds hxu)

private lemma hasDerivAt_comp_sq {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f (x ^ 2)) :
    HasDerivAt (fun y : ℝ ↦ f (y ^ 2)) (2 * x * deriv f (x ^ 2)) x := by
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hcomp : HasDerivAt (f ∘ fun y : ℝ ↦ y ^ 2) (deriv f (x ^ 2) * (2 * x)) x :=
    HasDerivAt.comp x hf.hasDerivAt hsq
  exact hcomp.congr_deriv (mul_comm _ _)

private lemma deriv_deriv_comp_sq {f : ℝ → ℝ} {r : ℝ} (hf : ContDiffAt ℝ ⊤ f (r ^ 2)) :
    deriv (deriv (fun y : ℝ ↦ f (y ^ 2))) r =
      2 * deriv f (r ^ 2) + 4 * r ^ 2 * deriv (deriv f) (r ^ 2) := by
  have hd1 : deriv (fun y : ℝ ↦ f (y ^ 2)) =ᶠ[𝓝 r] fun x ↦ 2 * x * deriv f (x ^ 2) := by
    filter_upwards [(continuous_pow 2).continuousAt.eventually
      (hf.eventually (by simp))] with x hx
    exact (hasDerivAt_comp_sq (hx.differentiableAt (by simp))).deriv
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 r := by simpa using (hasDerivAt_id r).const_mul 2
  have h2 := hasDerivAt_comp_sq (differentiableAt_deriv_of_contDiffAt hf)
  rw [hd1.deriv_eq, (h1.fun_mul h2).deriv]; ring

/-- Relation between the first Laguerre expression $f(r^2)$ and $B_0(r)$ for $r > 0$:
$$f(r^2) = \frac{\Phi(r)^2 B_0(r)}{4 r^3}.$$ -/
theorem laguerreF_sq_eq_firstLevelB0 {r : ℝ} (hr : 0 < r) :
    laguerreF (r ^ 2) = (riemannThetaKernel r) ^ 2 * firstLevelB0 r / (4 * r ^ 3) := by
  have hs_cd := contDiffOn_sFun_Ioi.contDiffAt (isOpen_Ioi.mem_nhds (sq_pos_of_pos hr))
  have hfun : (fun y : ℝ ↦ sFun (y ^ 2)) = riemannThetaKernel := funext sFun_sq
  have hd1_r : deriv riemannThetaKernel r = 2 * r * deriv sFun (r ^ 2) := by
    rw [← hfun]; exact (hasDerivAt_comp_sq (hs_cd.differentiableAt (by simp))).deriv
  have hd2_r : deriv (deriv riemannThetaKernel) r =
      2 * deriv sFun (r ^ 2) + 4 * r ^ 2 * deriv (deriv sFun) (r ^ 2) := by
    rw [← hfun]; exact deriv_deriv_comp_sq hs_cd
  have hdA0 : deriv logNegDerivA0 r =
      ((deriv riemannThetaKernel r) ^ 2 -
        riemannThetaKernel r * deriv (deriv riemannThetaKernel) r) /
        (riemannThetaKernel r) ^ 2 := by
    rw [show logNegDerivA0 = fun x ↦ -deriv riemannThetaKernel x / riemannThetaKernel x from
      funext logNegDerivA0_eq_neg_deriv_div]
    have hdPhi : ContDiff ℝ ⊤ (deriv riemannThetaKernel) := contDiff_riemannThetaKernel.deriv'
    rw [((((hdPhi.differentiable (by simp)) r).hasDerivAt.fun_neg).fun_div
      ((contDiff_riemannThetaKernel.differentiable (by simp)) r).hasDerivAt
      (riemannThetaKernel_ne_zero r)).deriv]; ring
  rw [laguerreF_def, firstLevelB0_def, hdA0, logNegDerivA0_eq_neg_deriv_div,
    sFun_sq, hd1_r, hd2_r]
  field_simp [riemannThetaKernel_ne_zero r, hr.ne']; ring

/-- For $r > 0$, positivity of $f(r^2)$ is equivalent to positivity of $B_0(r)$. -/
theorem laguerreF_pos_iff_firstLevelB0_pos {r : ℝ} (hr : 0 < r) :
    0 < laguerreF (r ^ 2) ↔ 0 < firstLevelB0 r := by
  rw [laguerreF_sq_eq_firstLevelB0 hr,
    div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 4 * r ^ 3),
    mul_pos_iff_of_pos_left (sq_pos_of_pos (riemannThetaKernel_pos r))]

/-- Direct-proof curvature identity: for $r > 0$ with $B_0(r) > 0$,
$$(\log f)''(r^2) = -\frac{\mathcal{G}(r)}{4 r^4}.$$ -/
theorem deriv_deriv_log_laguerreF_eq_proofIG {r : ℝ} (hr : 0 < r) (hB : 0 < firstLevelB0 r) :
    deriv (deriv (fun x ↦ Real.log (laguerreF x))) (r ^ 2) = -proofIG r / (4 * r ^ 4) := by
  let h : ℝ → ℝ := fun t ↦ Real.log (laguerreF t)
  let H : ℝ → ℝ := fun x ↦ h (x ^ 2)
  have hh_cd : ContDiffAt ℝ ⊤ h (r ^ 2) :=
    (Real.contDiffAt_log.mpr ((laguerreF_pos_iff_firstLevelB0_pos hr).mpr hB).ne').comp (r ^ 2)
      (contDiffOn_laguerreF_Ioi.contDiffAt (isOpen_Ioi.mem_nhds (sq_pos_of_pos hr)))
  have hnhds : ∀ᶠ x in 𝓝 r, 0 < x ∧ 0 < firstLevelB0 x :=
    (isOpen_Ioi.eventually_mem hr).and
      (contDiff_firstLevelB0.continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds hB))
  have hH_eq : H =ᶠ[𝓝 r] fun x ↦
      2 * Real.log (riemannThetaKernel x) + Real.log (firstLevelB0 x) - Real.log 4 -
        3 * Real.log x := by
    filter_upwards [hnhds] with x ⟨hx, hBx⟩
    dsimp [H, h]; rw [laguerreF_sq_eq_firstLevelB0 hx]
    have hPhi_ne : (riemannThetaKernel x) ^ 2 ≠ 0 := pow_ne_zero 2 (riemannThetaKernel_ne_zero x)
    rw [Real.log_div (mul_ne_zero hPhi_ne hBx.ne') (by positivity), Real.log_mul hPhi_ne hBx.ne',
      Real.log_pow, Real.log_mul (by norm_num) (pow_ne_zero 3 hx.ne'), Real.log_pow]
    push_cast; ring
  have hH1_eq : deriv H =ᶠ[𝓝 r] fun x ↦
      -2 * logNegDerivA0 x + deriv (fun y ↦ Real.log (firstLevelB0 y)) x - 3 * x⁻¹ := by
    filter_upwards [hH_eq.eventuallyEq_nhds, hnhds] with x hx_eq ⟨hx, hBx⟩
    rw [hx_eq.deriv_eq,
      ((((((contDiff_riemannThetaKernel.differentiable (by simp)) x).log
        (riemannThetaKernel_ne_zero x)).hasDerivAt.const_mul 2).fun_add
        (((contDiff_firstLevelB0.differentiable (by simp)) x).log hBx.ne').hasDerivAt).fun_sub
        (hasDerivAt_const x (Real.log 4))).fun_sub
        ((Real.hasDerivAt_log hx.ne').const_mul 3) |>.deriv, logNegDerivA0_def]; ring
  have hH2_val : deriv (deriv H) r =
      -2 * deriv logNegDerivA0 r + deriv (deriv (fun y ↦ Real.log (firstLevelB0 y))) r +
        3 * (r ^ 2)⁻¹ := by
    rw [hH1_eq.deriv_eq]
    have hlogB_cd : ContDiffAt ℝ ⊤ (fun y ↦ Real.log (firstLevelB0 y)) r :=
      (Real.contDiffAt_log.mpr hB.ne').comp r contDiff_firstLevelB0.contDiffAt
    rw [((((contDiff_logNegDerivA0.differentiable (by simp)) r).hasDerivAt.const_mul (-2)).fun_add
      (differentiableAt_deriv_of_contDiffAt hlogB_cd).hasDerivAt).fun_sub
      ((hasDerivAt_inv hr.ne').const_mul 3) |>.deriv]; ring
  change deriv (deriv h) (r ^ 2) = -proofIG r / (4 * r ^ 4)
  rw [eq_div_iff (by positivity : (4 * r ^ 4 : ℝ) ≠ 0)]
  have hcomb : 4 * r ^ 4 * deriv (deriv h) (r ^ 2) = -proofIG r := by
    rw [proofIG_def, firstLevelB0_def,
      show 4 * r ^ 4 * deriv (deriv h) (r ^ 2) = r ^ 2 * deriv (deriv H) r - r * deriv H r by
        rw [show deriv H r = 2 * r * deriv h (r ^ 2) from
            (hasDerivAt_comp_sq (hh_cd.differentiableAt (by simp))).deriv,
          show deriv (deriv H) r = 2 * deriv h (r ^ 2) + 4 * r ^ 2 * deriv (deriv h) (r ^ 2) from
            deriv_deriv_comp_sq hh_cd]; ring,
      hH1_eq.eq_of_nhds, hH2_val]; field_simp [hr.ne']; ring
  linarith

end Papers.arxiv_2608_19160
