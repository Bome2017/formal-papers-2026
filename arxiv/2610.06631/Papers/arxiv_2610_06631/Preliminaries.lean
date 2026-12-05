module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anis Bel Hadj Hassin and Matthias Ehrhardt, "Transparent Boundary Conditions for the
Time-Fractional Heat Equation on Metric Graphs", arXiv:2610.06631 (2026-10-05),
https://arxiv.org/abs/2610.06631. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2610.06631/README.md. -/

public import PaperLib.Analysis.FractionalCalculus.Substantial
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.FractionalCalculus.PrabhakarOperator
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Fractional-Calculus, Laplace, and ODE Preliminaries

Formalizes Section 2 (`\label{sec:prelim}`) of Anis Bel Hadj Hassin and Matthias Ehrhardt,
"Transparent Boundary Conditions for the Time-Fractional Heat Equation on Metric Graphs"
(`arXiv:2610.06631`), together with the supporting differentiation-under-the-integral,
Lerch uniqueness, and complex second-order constant-coefficient ODE results used in the
subsequent half-line and star-graph sections.

## Main declarations

- `Papers.«arxiv-2610.06631».caputoTimeDeriv`, `Papers.«arxiv-2610.06631».caputoTimeDeriv_def`,
  `Papers.«arxiv-2610.06631».caputoTimeDeriv_one`,
  `Papers.«arxiv-2610.06631».caputoTimeDeriv_of_lt_one`,
  `Papers.«arxiv-2610.06631».caputoTimeDeriv_of_ne_one`,
  `Papers.«arxiv-2610.06631».caputoTimeDeriv_eq_setIntegral`,
  `Papers.«arxiv-2610.06631».caputoTimeDeriv_eq_integral`,
  `Papers.«arxiv-2610.06631».caputoTimeDeriv_zero_fun`,
  `Papers.«arxiv-2610.06631».caputoTimeDeriv_neg`,
  `Papers.«arxiv-2610.06631».caputoTimeDeriv_const_smul`,
  `Papers.«arxiv-2610.06631».caputoTimeDeriv_const`,
  `Papers.«arxiv-2610.06631».riemannLiouvilleIntegrable_deriv_of_contDiffOn`,
  `Papers.«arxiv-2610.06631».caputoTimeDeriv_add`, `Papers.«arxiv-2610.06631».caputoTimeDeriv_sub`,
  `Papers.«arxiv-2610.06631».caputoTimeDeriv_congr`,
  `Papers.«arxiv-2610.06631».continuousOn_caputoTimeDeriv_of_lt_one`,
  `Papers.«arxiv-2610.06631».caputoTimeDeriv_one_rpow`,
  `Papers.«arxiv-2610.06631».caputoTimeDeriv_rpow_of_lt_one`,
  `Papers.«arxiv-2610.06631».caputoTimeDeriv_rpow`,
  `Papers.«arxiv-2610.06631».ofReal_caputoTimeDeriv`:
  Caputo time derivative on $(0, 1]$ extending `MeasureTheory.caputoDeriv α 0` to $\alpha = 1$.
- `Papers.«arxiv-2610.06631».integrableOn_cexp_neg_mul_of_expOrder`,
  `Papers.«arxiv-2610.06631».integrableOn_cexp_neg_mul_ofReal_of_expOrder`,
  `Papers.«arxiv-2610.06631».integrableOn_cexp_neg_mul_caputoTimeDeriv`,
  `Papers.«arxiv-2610.06631».integrableOn_cexp_neg_mul_ofReal_caputoTimeDeriv`,
  `Papers.«arxiv-2610.06631».oneSidedLaplace_deriv_of_ac`,
  `Papers.«arxiv-2610.06631».oneSidedLaplace_ofReal_deriv_of_ac`,
  `Papers.«arxiv-2610.06631».oneSidedLaplace_caputoTimeDeriv`,
  `Papers.«arxiv-2610.06631».oneSidedLaplace_caputoTimeDeriv_of_zero`,
  `Papers.«arxiv-2610.06631».oneSidedLaplace_ofReal_caputoTimeDeriv`,
  `Papers.«arxiv-2610.06631».oneSidedLaplace_ofReal_caputoTimeDeriv_of_zero`:
  unilateral Laplace transform of ordinary and Caputo derivatives for locally absolutely
  continuous functions of exponential order.
- `Papers.«arxiv-2610.06631».cpow_re_pos_of_re_pos`,
`Papers.«arxiv-2610.06631».cpow_ne_zero_of_re_pos`,
  `Papers.«arxiv-2610.06631».cpow_half_sq_of_re_pos`,
  `Papers.«arxiv-2610.06631».cpow_cpow_half_of_re_pos`,
  `Papers.«arxiv-2610.06631».exists_cpow_re_neg_of_one_lt`,
  `Papers.«arxiv-2610.06631».cpow_two_re_neg_witness`:
  right-half-plane positivity and principal square-root compatibility of $s^\gamma$ for
  $0 < \gamma \le 1$, together with sharpness witnesses for $\gamma > 1$.
- `Papers.«arxiv-2610.06631».hasDerivWithinAt_oneSidedLaplace_param`,
  `Papers.«arxiv-2610.06631».hasDerivAt_oneSidedLaplace_param`,
  `Papers.«arxiv-2610.06631».hasDerivWithinAt_oneSidedLaplace_param_of_expOrder`,
  `Papers.«arxiv-2610.06631».hasDerivAt_oneSidedLaplace_param_of_expOrder`,
  `Papers.«arxiv-2610.06631».eqOn_Ioi_of_oneSidedLaplace_eq`,
  `Papers.«arxiv-2610.06631».eqOn_Ici_of_oneSidedLaplace_eq`,
  `Papers.«arxiv-2610.06631».eqOn_Ioi_of_oneSidedLaplace_eq_of_re_pos`,
  `Papers.«arxiv-2610.06631».eqOn_Ici_of_oneSidedLaplace_eq_of_re_pos`:
  parametric differentiation under `PaleyWiener.oneSidedLaplace` and Lerch uniqueness.
- `Papers.«arxiv-2610.06631».eq_add_exp_of_second_deriv_eq_sq_mul`,
  `Papers.«arxiv-2610.06631».eq_add_exp_and_deriv_of_second_deriv_eq_sq_mul`,
  `Papers.«arxiv-2610.06631».eq_mul_exp_neg_of_bounded_atTop`,
  `Papers.«arxiv-2610.06631».eq_mul_exp_neg_and_deriv_of_bounded_atTop`,
  `Papers.«arxiv-2610.06631».eq_mul_exp_of_bounded_atBot`,
  `Papers.«arxiv-2610.06631».eq_mul_exp_and_deriv_of_bounded_atBot`,
  `Papers.«arxiv-2610.06631».eq_mul_exp_neg_of_Ioi_of_bounded_atTop`,
  `Papers.«arxiv-2610.06631».eq_mul_exp_of_Iio_of_bounded_atBot`:
  general solution and bounded-tail selection for $y'' = \lambda^2 y$.

## Source correspondence

* `paper-6.tex`, Section 2 (`\label{sec:prelim}`):
  - `\label{def:caputo}`: `MeasureTheory.riemannLiouvilleIntegral`,
    `Papers.«arxiv-2610.06631».caputoTimeDeriv` and its algebraic, integral, continuity, and power
    API.
  - `\label{lem:LTcaputo}`: `Papers.«arxiv-2610.06631».oneSidedLaplace_deriv_of_ac`,
    `Papers.«arxiv-2610.06631».oneSidedLaplace_caputoTimeDeriv`,
    `Papers.«arxiv-2610.06631».oneSidedLaplace_caputoTimeDeriv_of_zero`,
    `Papers.«arxiv-2610.06631».oneSidedLaplace_ofReal_caputoTimeDeriv`,
    `Papers.«arxiv-2610.06631».oneSidedLaplace_ofReal_caputoTimeDeriv_of_zero`,
    `Papers.«arxiv-2610.06631».integrableOn_cexp_neg_mul_of_expOrder`,
    `Papers.«arxiv-2610.06631».integrableOn_cexp_neg_mul_caputoTimeDeriv`.
  - `\label{lem:branch}`: `Papers.«arxiv-2610.06631».cpow_re_pos_of_re_pos`,
    `Papers.«arxiv-2610.06631».cpow_ne_zero_of_re_pos`,
    `Papers.«arxiv-2610.06631».cpow_half_sq_of_re_pos`,
    `Papers.«arxiv-2610.06631».cpow_cpow_half_of_re_pos`,
    `Papers.«arxiv-2610.06631».exists_cpow_re_neg_of_one_lt`,
    `Papers.«arxiv-2610.06631».cpow_two_re_neg_witness`.
  - Interchange & Lerch uniqueness (`paper-6.tex`, lines 276--282):
    `Papers.«arxiv-2610.06631».hasDerivWithinAt_oneSidedLaplace_param`,
    `Papers.«arxiv-2610.06631».hasDerivAt_oneSidedLaplace_param`,
    `Papers.«arxiv-2610.06631».eqOn_Ioi_of_oneSidedLaplace_eq`,
    `Papers.«arxiv-2610.06631».eqOn_Ici_of_oneSidedLaplace_eq`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2610_06631

/-! ### Definition 1: Caputo Time Derivative on $(0, 1]$ -/

section CaputoTimeDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Time-Caputo fractional derivative of order $\alpha$ anchored at $t = 0$: at $\alpha = 1$
it coincides with the ordinary derivative `deriv f t`, and for $\alpha \neq 1$ (in particular
$0 < \alpha < 1$) it equals `MeasureTheory.caputoDeriv α 0 f t`. -/
noncomputable def caputoTimeDeriv (α : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  if α = 1 then deriv f t else MeasureTheory.caputoDeriv α 0 f t

/-- Definitional unfolding of `Papers.«arxiv-2610.06631».caputoTimeDeriv`. -/
lemma caputoTimeDeriv_def (α : ℝ) (f : ℝ → E) (t : ℝ) :
    caputoTimeDeriv α f t =
      if α = 1 then deriv f t else MeasureTheory.caputoDeriv α 0 f t := rfl

/-- At $\alpha = 1$, `caputoTimeDeriv 1 f t` reduces to the ordinary derivative `deriv f t`. -/
@[simp, grind =] theorem caputoTimeDeriv_one (f : ℝ → E) (t : ℝ) :
    caputoTimeDeriv 1 f t = deriv f t := by
  rw [caputoTimeDeriv_def, ite_eq_left rfl]

/-- Whenever $\alpha \neq 1$, `caputoTimeDeriv α f t` equals `MeasureTheory.caputoDeriv α 0 f t`. -/
theorem caputoTimeDeriv_of_ne_one {α : ℝ} (hα : α ≠ 1) (f : ℝ → E) (t : ℝ) :
    caputoTimeDeriv α f t = MeasureTheory.caputoDeriv α 0 f t := by
  rw [caputoTimeDeriv_def, ite_eq_right hα]

/-- Whenever $\alpha < 1$, `caputoTimeDeriv α f t` equals `MeasureTheory.caputoDeriv α 0 f t`. -/
@[simp, grind =] theorem caputoTimeDeriv_of_lt_one {α : ℝ} (hα : α < 1) (f : ℝ → E) (t : ℝ) :
    caputoTimeDeriv α f t = MeasureTheory.caputoDeriv α 0 f t :=
  caputoTimeDeriv_of_ne_one hα.ne f t

/-- Set-integral representation of `caputoTimeDeriv` for $\alpha < 1$:
$$D_t^\alpha f(t) = \frac{1}{\Gamma(1 - \alpha)} \int_{(0, t)} (t - \tau)^{-\alpha} f'(\tau)\,
\mathrm{d}\tau.$$ -/
theorem caputoTimeDeriv_eq_setIntegral {α t : ℝ} (hα1 : α < 1) (f : ℝ → E) :
    caputoTimeDeriv α f t =
      (Real.Gamma (1 - α))⁻¹ • ∫ τ in Ioo 0 t, (t - τ) ^ (-α) • deriv f τ := by
  rw [caputoTimeDeriv_of_lt_one hα1, MeasureTheory.caputoDeriv_def,
    MeasureTheory.riemannLiouvilleIntegral_def, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  rw [show (1 - α) - 1 = -α by ring, div_eq_inv_mul, smul_smul, mul_comm]

/-- Interval-integral representation of `caputoTimeDeriv` for $\alpha < 1$ and $t \ge 0$:
$$D_t^\alpha f(t) = \frac{1}{\Gamma(1 - \alpha)} \int_0^t (t - \tau)^{-\alpha} f'(\tau)\,
\mathrm{d}\tau.$$ -/
theorem caputoTimeDeriv_eq_integral {α t : ℝ} (hα1 : α < 1) (ht : 0 ≤ t) (f : ℝ → E) :
    caputoTimeDeriv α f t =
      (Real.Gamma (1 - α))⁻¹ • ∫ τ in (0 : ℝ)..t, (t - τ) ^ (-α) • deriv f τ := by
  rw [caputoTimeDeriv_eq_setIntegral hα1, intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo]

/-- `caputoTimeDeriv` maps the zero function to `0`. -/
@[simp, grind =] theorem caputoTimeDeriv_zero_fun (α t : ℝ) :
    caputoTimeDeriv α (0 : ℝ → E) t = 0 := by
  by_cases hα : α = 1
  · subst hα
    simp [caputoTimeDeriv_one]
  · rw [caputoTimeDeriv_of_ne_one hα]
    exact MeasureTheory.caputoDeriv_const α 0 (0 : E) t

/-- `caputoTimeDeriv` commutes with negation. -/
@[simp, grind =] theorem caputoTimeDeriv_neg (α : ℝ) (f : ℝ → E) (t : ℝ) :
    caputoTimeDeriv α (-f) t = -caputoTimeDeriv α f t := by
  by_cases hα : α = 1
  · subst hα
    rw [caputoTimeDeriv_one, caputoTimeDeriv_one, deriv.neg]
  · rw [caputoTimeDeriv_of_ne_one hα, caputoTimeDeriv_of_ne_one hα,
      MeasureTheory.caputoDeriv_def, MeasureTheory.caputoDeriv_def]
    have hd : deriv (-f) = -deriv f := funext fun τ ↦ deriv.neg
    rw [hd, MeasureTheory.riemannLiouvilleIntegral_neg]

/-- `caputoTimeDeriv` commutes with real scalar multiplication. -/
@[simp, grind =] theorem caputoTimeDeriv_const_smul (α c : ℝ) (f : ℝ → E) (t : ℝ) :
    caputoTimeDeriv α (c • f) t = c • caputoTimeDeriv α f t := by
  have hd : deriv (c • f) = c • deriv f := by
    ext τ
    exact deriv_const_smul_field c f
  by_cases hα : α = 1
  · subst hα
    rw [caputoTimeDeriv_one, caputoTimeDeriv_one, hd, Pi.smul_apply]
  · rw [caputoTimeDeriv_of_ne_one hα, caputoTimeDeriv_of_ne_one hα,
      MeasureTheory.caputoDeriv_def, MeasureTheory.caputoDeriv_def, hd,
      MeasureTheory.riemannLiouvilleIntegral_const_smul]

/-- `caputoTimeDeriv` vanishes identically on constant functions. -/
@[simp] theorem caputoTimeDeriv_const (α : ℝ) (c : E) (t : ℝ) :
    caputoTimeDeriv α (fun _ ↦ c) t = 0 := by
  by_cases hα : α = 1
  · subst hα
    rw [caputoTimeDeriv_one, deriv_const]
  · rw [caputoTimeDeriv_of_ne_one hα]
    exact MeasureTheory.caputoDeriv_const α 0 c t

/-- A function that is $C^1$ on $[0, b]$ has a Riemann–Liouville integrable derivative of order
$1 - \alpha$ at every $t \in [0, b]$ whenever $\alpha < 1$. -/
theorem riemannLiouvilleIntegrable_deriv_of_contDiffOn {α b t : ℝ} {f : ℝ → E}
    (hα : α < 1) (hf : ContDiffOn ℝ 1 f (Icc 0 b)) (ht : t ∈ Icc 0 b) :
    MeasureTheory.RiemannLiouvilleIntegrable (1 - α) 0 (deriv f) t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · exact MeasureTheory.riemannLiouvilleIntegrable_of_le le_rfl (deriv f)
  · have hb : 0 < b := ht_pos.trans_le ht.2
    have hg_cont : ContinuousOn (derivWithin f (Icc 0 b)) (Icc 0 t) :=
      (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hb) le_rfl).mono (Icc_subset_Icc_right ht.2)
    have hg_int := ContinuousOn.riemannLiouvilleIntegrable (by linarith : 0 < 1 - α) hg_cont
    rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hg_int ⊢
    refine hg_int.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2))]

/-- Additivity of `caputoTimeDeriv` under differentiability and Riemann–Liouville integrability
for $\alpha \neq 1$. -/
theorem caputoTimeDeriv_add {α t : ℝ} {f g : ℝ → E}
    (hf_diff : ∀ τ ∈ Ioo 0 t, DifferentiableAt ℝ f τ)
    (hg_diff : ∀ τ ∈ Ioo 0 t, DifferentiableAt ℝ g τ)
    (hf_at : α = 1 → DifferentiableAt ℝ f t)
    (hg_at : α = 1 → DifferentiableAt ℝ g t)
    (hf_int : α ≠ 1 → MeasureTheory.RiemannLiouvilleIntegrable (1 - α) 0 (deriv f) t)
    (hg_int : α ≠ 1 → MeasureTheory.RiemannLiouvilleIntegrable (1 - α) 0 (deriv g) t) :
    caputoTimeDeriv α (f + g) t = caputoTimeDeriv α f t + caputoTimeDeriv α g t := by
  by_cases hα : α = 1
  · subst hα
    simp only [caputoTimeDeriv_one]
    exact deriv_add (hf_at rfl) (hg_at rfl)
  · rw [caputoTimeDeriv_of_ne_one hα, caputoTimeDeriv_of_ne_one hα,
      caputoTimeDeriv_of_ne_one hα, MeasureTheory.caputoDeriv_def,
      MeasureTheory.caputoDeriv_def, MeasureTheory.caputoDeriv_def]
    have hcongr : MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (deriv (f + g)) t =
        MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (deriv f + deriv g) t :=
      MeasureTheory.riemannLiouvilleIntegral_congr fun τ hτ ↦
        deriv_add (hf_diff τ hτ) (hg_diff τ hτ)
    rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_add (hf_int hα) (hg_int hα)]

/-- Subtractivity of `caputoTimeDeriv` under differentiability and Riemann–Liouville
integrability for $\alpha \neq 1$. -/
theorem caputoTimeDeriv_sub {α t : ℝ} {f g : ℝ → E}
    (hf_diff : ∀ τ ∈ Ioo 0 t, DifferentiableAt ℝ f τ)
    (hg_diff : ∀ τ ∈ Ioo 0 t, DifferentiableAt ℝ g τ)
    (hf_at : α = 1 → DifferentiableAt ℝ f t)
    (hg_at : α = 1 → DifferentiableAt ℝ g t)
    (hf_int : α ≠ 1 → MeasureTheory.RiemannLiouvilleIntegrable (1 - α) 0 (deriv f) t)
    (hg_int : α ≠ 1 → MeasureTheory.RiemannLiouvilleIntegrable (1 - α) 0 (deriv g) t) :
    caputoTimeDeriv α (f - g) t = caputoTimeDeriv α f t - caputoTimeDeriv α g t := by
  by_cases hα : α = 1
  · subst hα
    simp only [caputoTimeDeriv_one]
    exact deriv_sub (hf_at rfl) (hg_at rfl)
  · rw [caputoTimeDeriv_of_ne_one hα, caputoTimeDeriv_of_ne_one hα,
      caputoTimeDeriv_of_ne_one hα, MeasureTheory.caputoDeriv_def,
      MeasureTheory.caputoDeriv_def, MeasureTheory.caputoDeriv_def]
    have hcongr : MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (deriv (f - g)) t =
        MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (deriv f - deriv g) t :=
      MeasureTheory.riemannLiouvilleIntegral_congr fun τ hτ ↦
        deriv_sub (hf_diff τ hτ) (hg_diff τ hτ)
    rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_sub (hf_int hα) (hg_int hα)]

/-- Local congruence for `caputoTimeDeriv` when two functions agree on an open interval
$(0, b)$ containing $t$ (or globally for $\alpha = 1$ at $t$). -/
theorem caputoTimeDeriv_congr {α b t : ℝ} {f g : ℝ → E}
    (ht : t ∈ Ioo 0 b) (h : EqOn f g (Ioo 0 b)) :
    caputoTimeDeriv α f t = caputoTimeDeriv α g t := by
  by_cases hα : α = 1
  · subst hα
    rw [caputoTimeDeriv_one, caputoTimeDeriv_one]
    exact Filter.EventuallyEq.deriv_eq (h.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2))
  · rw [caputoTimeDeriv_of_ne_one hα, caputoTimeDeriv_of_ne_one hα,
      MeasureTheory.caputoDeriv_def, MeasureTheory.caputoDeriv_def]
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun τ hτ ↦ ?_
    have hmem : τ ∈ Ioo 0 b := ⟨hτ.1, hτ.2.trans ht.2⟩
    exact Filter.EventuallyEq.deriv_eq (h.eventuallyEq_of_mem (Ioo_mem_nhds hmem.1 hmem.2))

/-- For $\alpha < 1$, $b \ge 0$, and $f \in C^1([0, b]; E)$, the Caputo time derivative
$t \mapsto D_t^\alpha f(t)$ is continuous on $[0, b]$. -/
theorem continuousOn_caputoTimeDeriv_of_lt_one {α b : ℝ} {f : ℝ → E}
    (hα : α < 1) (hb : 0 ≤ b) (hf : ContDiffOn ℝ 1 f (Icc 0 b)) :
    ContinuousOn (caputoTimeDeriv α f) (Icc 0 b) := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [continuousOn_singleton]
  · have hg_cont : ContinuousOn (derivWithin f (Icc 0 b)) (Icc 0 b) :=
      hf.continuousOn_derivWithin (uniqueDiffOn_Icc hb_pos) le_rfl
    have hI_cont :
        ContinuousOn (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (derivWithin f (Icc 0 b)))
          (Icc 0 b) :=
      MeasureTheory.continuousOn_riemannLiouvilleIntegral (by linarith) hb hg_cont
    refine hI_cont.congr fun t ht ↦ ?_
    rw [caputoTimeDeriv_of_lt_one hα, MeasureTheory.caputoDeriv_def]
    exact MeasureTheory.riemannLiouvilleIntegral_congr fun τ hτ ↦
      (derivWithin_of_mem_nhds (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2))).symm

/-- Order-$1$ power rule: for $t > 0$ and any $p \in \mathbb{R}$,
$D_t^1 (t^p) = p t^{p - 1}$. -/
theorem caputoTimeDeriv_one_rpow (p : ℝ) {t : ℝ} (ht : 0 < t) :
    caputoTimeDeriv 1 (fun τ : ℝ ↦ τ ^ p) t = p * t ^ (p - 1) := by
  rw [caputoTimeDeriv_one, (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).deriv]

/-- Fractional power rule for $\beta < 1$, $p > 0$, and $t > 0$. -/
theorem caputoTimeDeriv_rpow_of_lt_one {β p t : ℝ} (hβ : β < 1) (hp : 0 < p) (ht : 0 < t) :
    caputoTimeDeriv β (fun τ : ℝ ↦ τ ^ p) t =
      Real.Gamma (p + 1) / Real.Gamma (p + 1 - β) * t ^ (p - β) := by
  rw [caputoTimeDeriv_of_lt_one hβ]
  simpa only [sub_zero] using MeasureTheory.caputoDeriv_sub_rpow (a := 0) hβ hp ht

/-- Power rule for the Caputo time derivative across $\beta \le 1$: for $p > 0$ and $t > 0$,
$$D_t^\beta (t^p) = \frac{\Gamma(p + 1)}{\Gamma(p + 1 - \beta)} t^{p - \beta}.$$ -/
theorem caputoTimeDeriv_rpow {β p t : ℝ} (hβ1 : β ≤ 1) (hp : 0 < p) (ht : 0 < t) :
    caputoTimeDeriv β (fun τ : ℝ ↦ τ ^ p) t =
      Real.Gamma (p + 1) / Real.Gamma (p + 1 - β) * t ^ (p - β) := by
  rcases hβ1.eq_or_lt with rfl | hlt
  · rw [caputoTimeDeriv_one_rpow p ht, add_sub_cancel_right,
      Real.Gamma_add_one hp.ne', mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hp).ne']
  · exact caputoTimeDeriv_rpow_of_lt_one hlt hp ht

end CaputoTimeDeriv

/-- Real-to-complex coercion bridge for `deriv`: for every $f : \mathbb{R} \to \mathbb{R}$ and
$t \in \mathbb{R}$, `deriv (fun τ ↦ (f τ : ℂ)) t = ((deriv f t : ℝ) : ℂ)`. -/
private lemma deriv_ofReal_eq (f : ℝ → ℝ) (t : ℝ) :
    deriv (fun τ : ℝ ↦ (f τ : ℂ)) t = ((deriv f t : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f t
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv
  · have hnc : ¬ DifferentiableAt ℝ (fun τ : ℝ ↦ (f τ : ℂ)) t := fun hc ↦
      hf (by simpa [Function.comp_def] using Complex.reCLM.differentiableAt.comp t hc)
    rw [deriv_zero_of_not_differentiableAt hnc, deriv_zero_of_not_differentiableAt hf,
      Complex.ofReal_zero]

/-- Real-to-complex coercion bridge for `caputoTimeDeriv`: for every $\alpha, t \in \mathbb{R}$ and
$f : \mathbb{R} \to \mathbb{R}$,
`((caputoTimeDeriv α f t : ℝ) : ℂ) = caputoTimeDeriv α (fun τ ↦ (f τ : ℂ)) t`. -/
theorem ofReal_caputoTimeDeriv (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    ((caputoTimeDeriv α f t : ℝ) : ℂ) = caputoTimeDeriv α (fun τ ↦ (f τ : ℂ)) t := by
  by_cases hα : α = 1
  · subst hα
    rw [caputoTimeDeriv_one, caputoTimeDeriv_one, deriv_ofReal_eq]
  · rw [caputoTimeDeriv_of_ne_one hα, caputoTimeDeriv_of_ne_one hα,
      MeasureTheory.caputoDeriv_def, MeasureTheory.caputoDeriv_def,
      MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def,
      ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    simp [Complex.real_smul, deriv_ofReal_eq]

/-! ### Lemma 1: Laplace Transform of the Caputo Derivative -/

section LaplaceCaputo

/-- Exponential-order integrability on $(0, \infty)$: if $f : \mathbb{R} \to \mathbb{C}$ is
measurable on $(0, \infty)$ and satisfies $\|f(t)\| \le M \mathrm{e}^{c t}$ for $t > 0$, then
$t \mapsto \mathrm{e}^{-s t} f(t)$ is integrable on $(0, \infty)$ whenever $c < \mathrm{Re}(s)$. -/
theorem integrableOn_cexp_neg_mul_of_expOrder {f : ℝ → ℂ} {s : ℂ} {M c : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    (hbound : ∀ t > 0, ‖f t‖ ≤ M * Real.exp (c * t)) (hs : c < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f t) (Ioi 0) := by
  have hexp_meas : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (Continuous.aestronglyMeasurable (by fun_prop))
  have hdom : IntegrableOn (fun t : ℝ ↦ M * Real.exp (-(s.re - c) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -(s.re - c)) (by linarith) 0).const_mul M
  refine hdom.mono' (hexp_meas.mul hf_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, Complex.norm_exp]
  have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
  rw [hre]
  calc Real.exp (-s.re * t) * ‖f t‖
      ≤ Real.exp (-s.re * t) * (M * Real.exp (c * t)) :=
        mul_le_mul_of_nonneg_left (hbound t ht) (Real.exp_pos _).le
    _ = M * (Real.exp (-s.re * t) * Real.exp (c * t)) := by ring
    _ = M * Real.exp (-(s.re - c) * t) := by rw [← Real.exp_add]; congr 2; ring

/-- Real-valued exponential-order integrability for `fun t ↦ (f t : ℂ)`. -/
theorem integrableOn_cexp_neg_mul_ofReal_of_expOrder {f : ℝ → ℝ} {s : ℂ} {M c : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    (hbound : ∀ t > 0, |f t| ≤ M * Real.exp (c * t)) (hs : c < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) (Ioi 0) :=
  integrableOn_cexp_neg_mul_of_expOrder
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas)
    (fun t ht ↦ by simpa [Complex.norm_real, Real.norm_eq_abs] using hbound t ht) hs

/-- For $\alpha \le 1$ and $\mathrm{Re}(s) > 0$, if $t \mapsto \mathrm{e}^{-s t} f'(t)$ is
integrable on $(0, \infty)$, then $t \mapsto \mathrm{e}^{-s t} D_t^\alpha f(t)$ is also
integrable on $(0, \infty)$. -/
theorem integrableOn_cexp_neg_mul_caputoTimeDeriv {α : ℝ} {s : ℂ} {f : ℝ → ℂ}
    (hα1 : α ≤ 1) (hs : 0 < s.re)
    (hf'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * deriv f t) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * caputoTimeDeriv α f t) (Ioi 0) := by
  rcases hα1.eq_or_lt with rfl | hlt
  · simpa only [caputoTimeDeriv_one] using hf'_int
  · have hμ : 0 < ((1 - α : ℝ) : ℂ).re := by simp [hlt]
    have hdom : ‖(0 : ℂ)‖ * Real.exp (Real.pi * |(1 : ℂ).im| / 2) < s.re ^ (1 : ℂ).re := by
      simpa using hs
    have hint := MeasureTheory.integrableOn_cexp_neg_mul_complexPrabhakarIntegral_zero
      (ρ := (1 : ℂ)) (μ := ((1 - α : ℝ) : ℂ)) (ω := 0) (γ := 0)
      (by simp) hμ hs hdom hf'_int
    refine hint.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    congr 1
    rw [MeasureTheory.complexPrabhakarIntegral_zero_gamma, caputoTimeDeriv_of_lt_one hlt,
      MeasureTheory.caputoDeriv_def, MeasureTheory.riemannLiouvilleIntegral_def,
      ← integral_const_mul, Complex.Gamma_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_cpow (sub_pos.mpr hτ.2).le]
    push_cast
    ring

/-- Real-valued Laplace integrability of `caputoTimeDeriv α f` on $(0, \infty)$ for
$\alpha \le 1$ and $\mathrm{Re}(s) > 0$. -/
theorem integrableOn_cexp_neg_mul_ofReal_caputoTimeDeriv {α : ℝ} {s : ℂ} {f : ℝ → ℝ}
    (hα1 : α ≤ 1) (hs : 0 < s.re)
    (hf'_int :
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((deriv f t : ℝ) : ℂ)) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((caputoTimeDeriv α f t : ℝ) : ℂ))
      (Ioi 0) := by
  have hf'_c : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * deriv (fun τ : ℝ ↦ (f τ : ℂ)) t) (Ioi 0) :=
    hf'_int.congr_fun (fun t _ ↦ by dsimp only; rw [deriv_ofReal_eq]) measurableSet_Ioi
  exact (integrableOn_cexp_neg_mul_caputoTimeDeriv hα1 hs hf'_c).congr_fun
    (fun t _ ↦ by dsimp only; rw [ofReal_caputoTimeDeriv]) measurableSet_Ioi

/-- **Integration by parts for `PaleyWiener.oneSidedLaplace` on locally absolutely continuous
functions**: if $f : \mathbb{R} \to \mathbb{C}$ is absolutely continuous on $[0, T]$ for every
$T > 0$ and both $t \mapsto \mathrm{e}^{-s t} f(t)$ and $t \mapsto \mathrm{e}^{-s t} f'(t)$ are
integrable on $(0, \infty)$, then
$$(\mathcal{L} f')(s) = s\,(\mathcal{L} f)(s) - f(0).$$ -/
theorem oneSidedLaplace_deriv_of_ac {f : ℝ → ℂ} {s : ℂ}
    (hf_ac : ∀ T > 0, AbsolutelyContinuousOnInterval f 0 T)
    (hf_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f t) (Ioi 0))
    (hf'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * deriv f t) (Ioi 0)) :
    PaleyWiener.oneSidedLaplace (deriv f) s = s * PaleyWiener.oneSidedLaplace f s - f 0 := by
  let e : ℝ → ℂ := fun t ↦ Complex.exp (-s * (t : ℂ))
  have he_cd : ContDiff ℝ 1 e :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hT_eq : ∀ T > 0, e T * f T = f 0 + (∫ t in (0 : ℝ)..T, e t * deriv f t) -
      s * (∫ t in (0 : ℝ)..T, e t * f t) := fun T hT ↦ by
    have he_ac : AbsolutelyContinuousOnInterval e 0 T :=
      he_cd.contDiffOn.absolutelyContinuousOnInterval
    have hee' : ∀ᵐ t, t ∈ uIoc 0 T → HasDerivAt e (-s * e t) t :=
      Eventually.of_forall fun t _ ↦ by
        simpa [e, mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-s)).cexp
    have hff' : ∀ᵐ t, t ∈ uIoc 0 T → HasDerivAt f (deriv f t) t := by
      filter_upwards [(hf_ac T hT).boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with
        t ht hmem
      exact (ht (uIoc_subset_uIcc hmem)).hasDerivAt
    have hibp := he_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt (hf_ac T hT) hee' hff'
    have he0 : e 0 = 1 := by simp [e]
    have hmul : (∫ t in (0 : ℝ)..T, (-s * e t) * f t) = -s * (∫ t in (0 : ℝ)..T, e t * f t) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [he0, one_mul, hmul] at hibp
    linear_combination -hibp
  let L : ℂ := f 0 + PaleyWiener.oneSidedLaplace (deriv f) s - s * PaleyWiener.oneSidedLaplace f s
  have hlim_rhs : Tendsto (fun T : ℝ ↦ f 0 + (∫ t in (0 : ℝ)..T, e t * deriv f t) -
      s * (∫ t in (0 : ℝ)..T, e t * f t)) atTop (𝓝 L) :=
    ((tendsto_const_nhds.add
      (intervalIntegral_tendsto_integral_Ioi 0 hf'_int tendsto_id)).sub
      ((intervalIntegral_tendsto_integral_Ioi 0 hf_int tendsto_id).const_mul s))
  have hlim_g : Tendsto (fun T : ℝ ↦ e T * f T) atTop (𝓝 L) :=
    hlim_rhs.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact (hT_eq T hT).symm)
  have hL0 : L = 0 := by
    have hint_atTop : IntegrableAtFilter (fun t : ℝ ↦ e t * f t) atTop :=
      ⟨Ioi 0, Ioi_mem_atTop 0, hf_int⟩
    refine hint_atTop.eq_zero_of_tendsto (fun A hA ↦ ?_) hlim_g
    rcases mem_atTop_sets.mp hA with ⟨b, hb⟩
    rw [← top_le_iff, ← Real.volume_Ici (a := b)]
    exact measure_mono hb
  linear_combination hL0

/-- Real-valued version of `oneSidedLaplace_deriv_of_ac`. -/
theorem oneSidedLaplace_ofReal_deriv_of_ac {f : ℝ → ℝ} {s : ℂ}
    (hf_ac : ∀ T > 0, AbsolutelyContinuousOnInterval f 0 T)
    (hf_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) (Ioi 0))
    (hf'_int :
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((deriv f t : ℝ) : ℂ)) (Ioi 0)) :
    PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ ((deriv f t : ℝ) : ℂ)) s =
      s * PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (f t : ℂ)) s - (f 0 : ℂ) := by
  have h_ac_c : ∀ T > 0, AbsolutelyContinuousOnInterval (fun τ : ℝ ↦ (f τ : ℂ)) 0 T := fun T hT ↦
    Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval (hf_ac T hT)
  have hf'_c : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * deriv (fun τ : ℝ ↦ (f τ : ℂ)) t) (Ioi 0) :=
    hf'_int.congr_fun (fun t _ ↦ by dsimp only; rw [deriv_ofReal_eq]) measurableSet_Ioi
  have h := oneSidedLaplace_deriv_of_ac h_ac_c hf_int hf'_c
  rw [show PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ ((deriv f t : ℝ) : ℂ)) s =
      PaleyWiener.oneSidedLaplace (deriv (fun τ : ℝ ↦ (f τ : ℂ))) s from
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [deriv_ofReal_eq]]
  exact h

/-- **Laplace transform of the Caputo derivative** ($\alpha \le 1$, $\mathrm{Re}(s) > 0$):
for locally absolutely continuous $f : \mathbb{R} \to \mathbb{C}$ such that
$t \mapsto \mathrm{e}^{-s t} f(t)$ and $t \mapsto \mathrm{e}^{-s t} f'(t)$ are integrable on
$(0, \infty)$,
$$\mathcal{L}\{D_t^\alpha f\}(s) = s^\alpha \widehat{f}(s) - s^{\alpha - 1} f(0).$$ -/
theorem oneSidedLaplace_caputoTimeDeriv {α : ℝ} {s : ℂ} {f : ℝ → ℂ}
    (hα1 : α ≤ 1) (hs : 0 < s.re)
    (hf_ac : ∀ T > 0, AbsolutelyContinuousOnInterval f 0 T)
    (hf_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f t) (Ioi 0))
    (hf'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * deriv f t) (Ioi 0)) :
    PaleyWiener.oneSidedLaplace (caputoTimeDeriv α f) s =
      s ^ (α : ℂ) * PaleyWiener.oneSidedLaplace f s - s ^ ((α - 1 : ℝ) : ℂ) * f 0 := by
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  rcases hα1.eq_or_lt with rfl | hlt
  · rw [show caputoTimeDeriv 1 f = deriv f from funext (caputoTimeDeriv_one f),
      oneSidedLaplace_deriv_of_ac hf_ac hf_int hf'_int]
    simp
  · have hcongr : PaleyWiener.oneSidedLaplace (caputoTimeDeriv α f) s =
        PaleyWiener.oneSidedLaplace
          (MeasureTheory.riemannLiouvilleSubstantialIntegral (1 - α) 0 (deriv f)) s :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [caputoTimeDeriv_of_lt_one hlt, MeasureTheory.caputoDeriv_def,
          MeasureTheory.riemannLiouvilleSubstantialIntegral_lam_zero]
    rw [hcongr,
      MeasureTheory.oneSidedLaplace_riemannLiouvilleSubstantialIntegral (α := 1 - α)
        (lam := 0) (z := s) (g := deriv f) (by linarith) (by simpa using hs) hf'_int,
      add_zero, oneSidedLaplace_deriv_of_ac hf_ac hf_int hf'_int,
      show -((1 - α : ℝ) : ℂ) = ((α - 1 : ℝ) : ℂ) by push_cast; ring, mul_sub, ← mul_assoc]
    congr 2
    nth_rewrite 2 [← Complex.cpow_one s]
    rw [← Complex.cpow_add _ _ hs_ne]
    congr 1
    push_cast
    ring

/-- Homogeneous initial-value case of `oneSidedLaplace_caputoTimeDeriv`: when $f(0) = 0$,
$\mathcal{L}\{D_t^\alpha f\}(s) = s^\alpha \widehat{f}(s)$. -/
theorem oneSidedLaplace_caputoTimeDeriv_of_zero {α : ℝ} {s : ℂ} {f : ℝ → ℂ}
    (hα1 : α ≤ 1) (hs : 0 < s.re)
    (hf0 : f 0 = 0)
    (hf_ac : ∀ T > 0, AbsolutelyContinuousOnInterval f 0 T)
    (hf_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f t) (Ioi 0))
    (hf'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * deriv f t) (Ioi 0)) :
    PaleyWiener.oneSidedLaplace (caputoTimeDeriv α f) s =
      s ^ (α : ℂ) * PaleyWiener.oneSidedLaplace f s := by
  rw [oneSidedLaplace_caputoTimeDeriv hα1 hs hf_ac hf_int hf'_int, hf0, mul_zero, sub_zero]

/-- Real-valued version of `oneSidedLaplace_caputoTimeDeriv`. -/
theorem oneSidedLaplace_ofReal_caputoTimeDeriv {α : ℝ} {s : ℂ} {f : ℝ → ℝ}
    (hα1 : α ≤ 1) (hs : 0 < s.re)
    (hf_ac : ∀ T > 0, AbsolutelyContinuousOnInterval f 0 T)
    (hf_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) (Ioi 0))
    (hf'_int :
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((deriv f t : ℝ) : ℂ)) (Ioi 0)) :
    PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ ((caputoTimeDeriv α f t : ℝ) : ℂ)) s =
      s ^ (α : ℂ) * PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (f t : ℂ)) s -
        s ^ ((α - 1 : ℝ) : ℂ) * (f 0 : ℂ) := by
  have h_ac_c : ∀ T > 0, AbsolutelyContinuousOnInterval (fun τ : ℝ ↦ (f τ : ℂ)) 0 T := fun T hT ↦
    Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval (hf_ac T hT)
  have hf'_c : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * deriv (fun τ : ℝ ↦ (f τ : ℂ)) t) (Ioi 0) :=
    hf'_int.congr_fun (fun t _ ↦ by dsimp only; rw [deriv_ofReal_eq]) measurableSet_Ioi
  have h := oneSidedLaplace_caputoTimeDeriv hα1 hs h_ac_c hf_int hf'_c
  rw [show PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ ((caputoTimeDeriv α f t : ℝ) : ℂ)) s =
      PaleyWiener.oneSidedLaplace (caputoTimeDeriv α (fun τ : ℝ ↦ (f τ : ℂ))) s from
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp only; rw [ofReal_caputoTimeDeriv]]
  exact h

/-- Homogeneous initial-value case of `oneSidedLaplace_ofReal_caputoTimeDeriv`: when $f(0) = 0$,
$\mathcal{L}\{D_t^\alpha f\}(s) = s^\alpha \widehat{f}(s)$. -/
theorem oneSidedLaplace_ofReal_caputoTimeDeriv_of_zero {α : ℝ} {s : ℂ} {f : ℝ → ℝ}
    (hα1 : α ≤ 1) (hs : 0 < s.re)
    (hf0 : f 0 = 0)
    (hf_ac : ∀ T > 0, AbsolutelyContinuousOnInterval f 0 T)
    (hf_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) (Ioi 0))
    (hf'_int :
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((deriv f t : ℝ) : ℂ)) (Ioi 0)) :
    PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ ((caputoTimeDeriv α f t : ℝ) : ℂ)) s =
      s ^ (α : ℂ) * PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (f t : ℂ)) s := by
  rw [oneSidedLaplace_ofReal_caputoTimeDeriv hα1 hs hf_ac hf_int hf'_int, hf0,
    Complex.ofReal_zero, mul_zero, sub_zero]

end LaplaceCaputo

/-! ### Lemma 2: Positivity of $\mathrm{Re}(s^\gamma)$ in the Right Half-Plane -/

section BranchPositivity

/-- For $0 < \gamma \le 1$ and $\mathrm{Re}(s) > 0$, the principal branch $s^\gamma$ satisfies
$\mathrm{Re}(s^\gamma) > 0$. -/
theorem cpow_re_pos_of_re_pos {γ : ℝ} {s : ℂ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hs : 0 < s.re) :
    0 < (s ^ (γ : ℂ)).re := by
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hnorm : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
  have harg : |s.arg| < Real.pi / 2 :=
    (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs))
  have hmul : |s.arg * γ| < Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hγ0]
    calc |s.arg| * γ ≤ |s.arg| * 1 := mul_le_mul_of_nonneg_left hγ1 (abs_nonneg _)
      _ = |s.arg| := mul_one _
      _ < Real.pi / 2 := harg
  rw [Complex.cpow_ofReal_re]
  exact mul_pos (Real.rpow_pos_of_pos hnorm γ) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hmul))

/-- In the open right half-plane $\mathrm{Re}(s) > 0$, every complex power $s^z$ is nonzero. -/
theorem cpow_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) (z : ℂ) : s ^ z ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl fun h ↦ by simp [h] at hs)

/-- Squaring $s^{\gamma / 2}$ recovers $s^\gamma$ for $\mathrm{Re}(s) > 0$. -/
theorem cpow_half_sq_of_re_pos {γ : ℝ} {s : ℂ} (hs : 0 < s.re) :
    (s ^ ((γ / 2 : ℝ) : ℂ)) ^ 2 = s ^ (γ : ℂ) := by
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  rw [Complex.cpow_def_of_ne_zero hs_ne, Complex.cpow_def_of_ne_zero hs_ne, sq, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- For $0 < \gamma \le 1$ and $\mathrm{Re}(s) > 0$, the principal square root of $s^\gamma$
coincides with $s^{\gamma / 2}$: $(s^\gamma)^{1/2} = s^{\gamma / 2}$. -/
theorem cpow_cpow_half_of_re_pos {γ : ℝ} {s : ℂ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hs : 0 < s.re) :
    (s ^ (γ : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) = s ^ ((γ / 2 : ℝ) : ℂ) := by
  have hre : 0 < (s ^ ((γ / 2 : ℝ) : ℂ)).re :=
    cpow_re_pos_of_re_pos (half_pos hγ0) (by linarith) hs
  rw [← cpow_half_sq_of_re_pos hs (γ := γ),
    show ((1 / 2 : ℝ) : ℂ) = (2⁻¹ : ℂ) by push_cast; ring]
  exact Complex.sq_cpow_two_inv hre

/-- Sharpness of $\gamma \le 1$: for every $\gamma \in (1, 2)$, there exists $s \in \mathbb{C}$
with $\mathrm{Re}(s) > 0$ and $\mathrm{Re}(s^\gamma) < 0$. -/
theorem exists_cpow_re_neg_of_one_lt {γ : ℝ} (hγ : γ ∈ Ioo 1 2) :
    ∃ s : ℂ, 0 < s.re ∧ (s ^ (γ : ℂ)).re < 0 := by
  let θ : ℝ := (Real.pi / (2 * γ) + Real.pi / 2) / 2
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ.1
  have hθ_lo : Real.pi / (2 * γ) < θ := by
    dsimp [θ]
    have hlt : Real.pi / (2 * γ) < Real.pi / 2 :=
      div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by linarith [hγ.1])
    linarith
  have hθ_hi : θ < Real.pi / 2 := by
    dsimp [θ]
    have hlt : Real.pi / (2 * γ) < Real.pi / 2 :=
      div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by linarith [hγ.1])
    linarith
  have hθ_pos : 0 < θ := lt_trans (by positivity) hθ_lo
  let s : ℂ := (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I
  have hs_re : 0 < s.re := by
    dsimp only [s]
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_hi⟩
  have hs_arg : s.arg = θ := by
    dsimp only [s]
    rw [Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_cos_add_sin_mul_I
      ⟨by linarith [Real.pi_pos], hθ_hi.le.trans (by linarith [Real.pi_pos])⟩
  have hs_norm : ‖s‖ = 1 := by
    simp [s, ← Complex.exp_mul_I]
  have hθγ_lo : Real.pi / 2 < θ * γ := by
    calc Real.pi / 2 = (Real.pi / (2 * γ)) * γ := by field_simp [hγ_pos.ne']
      _ < θ * γ := mul_lt_mul_of_pos_right hθ_lo hγ_pos
  have hθγ_hi : θ * γ < Real.pi + Real.pi / 2 := by
    calc θ * γ < (Real.pi / 2) * γ := mul_lt_mul_of_pos_right hθ_hi hγ_pos
      _ < (Real.pi / 2) * 2 := mul_lt_mul_of_pos_left hγ.2 (by positivity)
      _ < Real.pi + Real.pi / 2 := by linarith [Real.pi_pos]
  refine ⟨s, hs_re, ?_⟩
  rw [Complex.cpow_ofReal_re, hs_norm, Real.one_rpow, one_mul, hs_arg]
  exact Real.cos_neg_of_pi_div_two_lt_of_lt hθγ_lo hθγ_hi

/-- Sharpness witness at $\gamma = 2$: $s = 1 + 2\mathrm{i}$ has $\mathrm{Re}(s) = 1 > 0$
and $\mathrm{Re}(s^2) = -3 < 0$. -/
theorem cpow_two_re_neg_witness :
    ∃ s : ℂ, 0 < s.re ∧ (s ^ (2 : ℂ)).re < 0 := by
  refine ⟨1 + 2 * Complex.I, by simp, ?_⟩
  rw [Complex.cpow_two]
  norm_num [sq]

end BranchPositivity

/-! ### Interchange of Differentiation and Lerch Uniqueness -/

section ParametricLaplaceAndLerch

/-- Differentiation under `PaleyWiener.oneSidedLaplace` within a convex set $S \subseteq \mathbb{R}$
at $x_0 \in S$, under local domination by an integrable function on $(0, \infty)$. -/
theorem hasDerivWithinAt_oneSidedLaplace_param {u u' : ℝ → ℝ → ℝ} {s : ℂ} {S U : Set ℝ}
    {x₀ : ℝ} {bound : ℝ → ℝ}
    (hS : Convex ℝ S) (hx₀ : x₀ ∈ S) (hU : U ∈ 𝓝[S] x₀)
    (hu_meas : ∀ x ∈ U, AEStronglyMeasurable (u x) (volume.restrict (Ioi (0 : ℝ))))
    (hu₀_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (u x₀ t : ℂ)) (Ioi 0))
    (hu'_meas : AEStronglyMeasurable (u' x₀) (volume.restrict (Ioi (0 : ℝ))))
    (hbound_int : IntegrableOn bound (Ioi 0))
    (hbound : ∀ x ∈ U, ∀ t : ℝ, 0 < t → ‖Complex.exp (-s * (t : ℂ)) * (u' x t : ℂ)‖ ≤ bound t)
    (hderiv : ∀ t : ℝ, 0 < t → ∀ x ∈ U, HasDerivWithinAt (fun y ↦ u y t) (u' x t) S x) :
    HasDerivWithinAt (fun x ↦ PaleyWiener.oneSidedLaplace (fun t ↦ (u x t : ℂ)) s)
      (PaleyWiener.oneSidedLaplace (fun t ↦ (u' x₀ t : ℂ)) s) S x₀ := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℂ := fun x t ↦ Complex.exp (-s * (t : ℂ)) * (u x t : ℂ)
  let F' : ℝ → ℝ → ℂ := fun x t ↦ Complex.exp (-s * (t : ℂ)) * (u' x t : ℂ)
  rcases Metric.mem_nhdsWithin_iff.mp hU with ⟨δ, hδ, hδ_sub⟩
  let V : Set ℝ := Metric.ball x₀ δ ∩ S
  have hV_conv : Convex ℝ V := (convex_ball x₀ δ).inter hS
  have hx₀_V : x₀ ∈ V := ⟨Metric.mem_ball_self hδ, hx₀⟩
  have hV_sub_U : V ⊆ U := hδ_sub
  have hV_sub_S : V ⊆ S := inter_subset_right
  have hV_nhds : V ∈ 𝓝[S] x₀ := by
    rw [show V = S ∩ Metric.ball x₀ δ from inter_comm _ _]
    exact inter_mem_nhdsWithin S (Metric.ball_mem_nhds x₀ hδ)
  have hF_deriv : ∀ t : ℝ, 0 < t → ∀ x ∈ V, HasDerivWithinAt (F · t) (F' x t) V x :=
      fun t ht x hx ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt x
      ((hderiv t ht x (hV_sub_U hx)).mono hV_sub_S)).const_mul (Complex.exp (-s * (t : ℂ)))
  have hF_lip : ∀ t : ℝ, 0 < t → ∀ x ∈ V, ‖F x t - F x₀ t‖ ≤ bound t * ‖x - x₀‖ :=
      fun t ht x hx ↦
    hV_conv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy ↦ hF_deriv t ht y hy) (fun y hy ↦ hbound y (hV_sub_U hy) t ht) hx₀_V hx
  have hF_int : ∀ x ∈ V, Integrable (F x) μ := fun x hx ↦ by
    have hmeas : AEStronglyMeasurable (F x) μ :=
      (Continuous.aestronglyMeasurable (by fun_prop)).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (hu_meas x (hV_sub_U hx)))
    refine (hu₀_int.norm.add (hbound_int.const_mul δ)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hxd : ‖x - x₀‖ ≤ δ := (Metric.mem_ball.mp hx.1).le
    have hbd_nn : 0 ≤ bound t := (norm_nonneg _).trans (hbound x (hV_sub_U hx) t ht)
    have h1 : ‖F x t - F x₀ t‖ ≤ bound t * δ :=
      (hF_lip t ht x hx).trans (mul_le_mul_of_nonneg_left hxd hbd_nn)
    calc ‖F x t‖ = ‖F x₀ t + (F x t - F x₀ t)‖ := by ring_nf
      _ ≤ ‖F x₀ t‖ + ‖F x t - F x₀ t‖ := norm_add_le _ _
      _ ≤ ‖F x₀ t‖ + δ * bound t := by linarith
  have hF'_int : Integrable (F' x₀) μ := by
    have hx₀_U : x₀ ∈ U := hV_sub_U hx₀_V
    have hmeas : AEStronglyMeasurable (F' x₀) μ :=
      (Continuous.aestronglyMeasurable (by fun_prop)).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hu'_meas)
    refine hbound_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact hbound x₀ hx₀_U t ht
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hV_diff : V \ {x₀} ∈ 𝓝[S \ {x₀}] x₀ := by
    rw [mem_nhdsWithin]
    obtain ⟨W, hW_open, hx₀_W, hW_sub⟩ := mem_nhdsWithin.mp hV_nhds
    exact ⟨W, hW_open, hx₀_W, fun y ⟨hyW, hyS, hyne⟩ ↦ ⟨hW_sub ⟨hyW, hyS⟩, hyne⟩⟩
  have hslope_eq : (fun x ↦ slope (fun y ↦ ∫ t, F y t ∂μ) x₀ x) =ᶠ[𝓝[S \ {x₀}] x₀]
      fun x ↦ ∫ t, (x - x₀)⁻¹ • (F x t - F x₀ t) ∂μ := by
    filter_upwards [hV_diff] with x hx
    rw [slope_def_module, ← integral_sub (hF_int x hx.1) hu₀_int, ← integral_smul]
  refine Tendsto.congr' hslope_eq.symm ?_
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ bound t) ?_ ?_ hbound_int ?_
  · filter_upwards [hV_diff] with x hx
    have hmeas_x : AEStronglyMeasurable (F x) μ :=
      (Continuous.aestronglyMeasurable (by fun_prop)).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (hu_meas x (hV_sub_U hx.1)))
    have hmeas_x₀ : AEStronglyMeasurable (F x₀) μ := hu₀_int.1
    exact ((hmeas_x.sub hmeas_x₀).const_smul (x - x₀)⁻¹)
  · filter_upwards [hV_diff] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx.2
    rw [norm_smul, Real.norm_eq_abs, abs_inv, ← Real.norm_eq_abs]
    calc ‖x - x₀‖⁻¹ * ‖F x t - F x₀ t‖
        ≤ ‖x - x₀‖⁻¹ * (bound t * ‖x - x₀‖) :=
          mul_le_mul_of_nonneg_left (hF_lip t ht x hx.1) (by positivity)
      _ = bound t := by field_simp [norm_ne_zero_iff.mpr hne]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hd_S : HasDerivWithinAt (F · t) (F' x₀ t) S x₀ :=
      (hF_deriv t ht x₀ hx₀_V).mono_of_mem_nhdsWithin hV_nhds
    have htend := hasDerivWithinAt_iff_tendsto_slope.mp hd_S
    rw [show (fun x ↦ (x - x₀)⁻¹ • (F x t - F x₀ t)) = slope (F · t) x₀ from
      funext fun x ↦ (slope_def_module (F · t) x₀ x).symm]
    exact htend

/-- Two-sided derivative under `PaleyWiener.oneSidedLaplace` at $x_0 \in \mathbb{R}$, under local
domination by an integrable function on $(0, \infty)$. -/
theorem hasDerivAt_oneSidedLaplace_param {u u' : ℝ → ℝ → ℝ} {s : ℂ} {U : Set ℝ} {x₀ : ℝ}
    {bound : ℝ → ℝ}
    (hU : U ∈ 𝓝 x₀)
    (hu_meas : ∀ x ∈ U, AEStronglyMeasurable (u x) (volume.restrict (Ioi (0 : ℝ))))
    (hu₀_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (u x₀ t : ℂ)) (Ioi 0))
    (hu'_meas : AEStronglyMeasurable (u' x₀) (volume.restrict (Ioi (0 : ℝ))))
    (hbound_int : IntegrableOn bound (Ioi 0))
    (hbound : ∀ x ∈ U, ∀ t : ℝ, 0 < t → ‖Complex.exp (-s * (t : ℂ)) * (u' x t : ℂ)‖ ≤ bound t)
    (hderiv : ∀ t : ℝ, 0 < t → ∀ x ∈ U, HasDerivAt (fun y ↦ u y t) (u' x t) x) :
    HasDerivAt (fun x ↦ PaleyWiener.oneSidedLaplace (fun t ↦ (u x t : ℂ)) s)
      (PaleyWiener.oneSidedLaplace (fun t ↦ (u' x₀ t : ℂ)) s) x₀ := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℂ := fun x t ↦ Complex.exp (-s * (t : ℂ)) * (u x t : ℂ)
  let F' : ℝ → ℝ → ℂ := fun x t ↦ Complex.exp (-s * (t : ℂ)) * (u' x t : ℂ)
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) μ :=
    Filter.Eventually.mono hU fun x hx ↦ (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (hu_meas x hx))
  have hF'_meas : AEStronglyMeasurable (F' x₀) μ :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hu'_meas)
  have h_bound : ∀ᵐ t ∂μ, ∀ x ∈ U, ‖F' x t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
    exact hbound x hx t ht
  have h_diff : ∀ᵐ t ∂μ, ∀ x ∈ U, HasDerivAt (F · t) (F' x t) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hderiv t ht x hx)).const_mul
      (Complex.exp (-s * (t : ℂ)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hF_meas hu₀_int hF'_meas
    h_bound hbound_int h_diff).2

/-- Exponential-order specialization of `hasDerivWithinAt_oneSidedLaplace_param`. -/
theorem hasDerivWithinAt_oneSidedLaplace_param_of_expOrder
    {u u' : ℝ → ℝ → ℝ} {s : ℂ} {S U : Set ℝ} {x₀ M c : ℝ}
    (hS : Convex ℝ S) (hx₀ : x₀ ∈ S) (hU : U ∈ 𝓝[S] x₀) (hs : c < s.re)
    (hu_meas : ∀ x ∈ U, AEStronglyMeasurable (u x) (volume.restrict (Ioi (0 : ℝ))))
    (hu₀_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (u x₀ t : ℂ)) (Ioi 0))
    (hu'_meas : AEStronglyMeasurable (u' x₀) (volume.restrict (Ioi (0 : ℝ))))
    (hbound : ∀ x ∈ U, ∀ t : ℝ, 0 < t → |u' x t| ≤ M * Real.exp (c * t))
    (hderiv : ∀ t : ℝ, 0 < t → ∀ x ∈ U, HasDerivWithinAt (fun y ↦ u y t) (u' x t) S x) :
    HasDerivWithinAt (fun x ↦ PaleyWiener.oneSidedLaplace (fun t ↦ (u x t : ℂ)) s)
      (PaleyWiener.oneSidedLaplace (fun t ↦ (u' x₀ t : ℂ)) s) S x₀ := by
  let bound : ℝ → ℝ := fun t ↦ M * Real.exp (-(s.re - c) * t)
  have hbound_int : IntegrableOn bound (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -(s.re - c)) (by linarith) 0).const_mul M
  refine hasDerivWithinAt_oneSidedLaplace_param hS hx₀ hU hu_meas hu₀_int hu'_meas hbound_int
    (fun x hx t ht ↦ ?_) hderiv
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
  rw [hre]
  calc Real.exp (-s.re * t) * |u' x t|
      ≤ Real.exp (-s.re * t) * (M * Real.exp (c * t)) :=
        mul_le_mul_of_nonneg_left (hbound x hx t ht) (Real.exp_pos _).le
    _ = M * Real.exp (-(s.re - c) * t) := by rw [mul_comm M, ← mul_assoc, ← Real.exp_add]; ring_nf

/-- Exponential-order specialization of `hasDerivAt_oneSidedLaplace_param`. -/
theorem hasDerivAt_oneSidedLaplace_param_of_expOrder
    {u u' : ℝ → ℝ → ℝ} {s : ℂ} {U : Set ℝ} {x₀ M c : ℝ}
    (hU : U ∈ 𝓝 x₀) (hs : c < s.re)
    (hu_meas : ∀ x ∈ U, AEStronglyMeasurable (u x) (volume.restrict (Ioi (0 : ℝ))))
    (hu₀_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (u x₀ t : ℂ)) (Ioi 0))
    (hu'_meas : AEStronglyMeasurable (u' x₀) (volume.restrict (Ioi (0 : ℝ))))
    (hbound : ∀ x ∈ U, ∀ t : ℝ, 0 < t → |u' x t| ≤ M * Real.exp (c * t))
    (hderiv : ∀ t : ℝ, 0 < t → ∀ x ∈ U, HasDerivAt (fun y ↦ u y t) (u' x t) x) :
    HasDerivAt (fun x ↦ PaleyWiener.oneSidedLaplace (fun t ↦ (u x t : ℂ)) s)
      (PaleyWiener.oneSidedLaplace (fun t ↦ (u' x₀ t : ℂ)) s) x₀ := by
  let bound : ℝ → ℝ := fun t ↦ M * Real.exp (-(s.re - c) * t)
  have hbound_int : IntegrableOn bound (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -(s.re - c)) (by linarith) 0).const_mul M
  refine hasDerivAt_oneSidedLaplace_param hU hu_meas hu₀_int hu'_meas hbound_int
    (fun x hx t ht ↦ ?_) hderiv
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
  rw [hre]
  calc Real.exp (-s.re * t) * |u' x t|
      ≤ Real.exp (-s.re * t) * (M * Real.exp (c * t)) :=
        mul_le_mul_of_nonneg_left (hbound x hx t ht) (Real.exp_pos _).le
    _ = M * Real.exp (-(s.re - c) * t) := by rw [mul_comm M, ← mul_assoc, ← Real.exp_add]; ring_nf

private lemma integrableOn_real_exp_of_cexp {f : ℝ → ℝ} {s₀ : ℝ}
    (hf_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s₀ : ℂ) * (t : ℂ)) * (f t : ℂ)) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(s₀ * t)) * f t) (Ioi 0) := by
  have hre : IntegrableOn (fun t : ℝ ↦ Complex.reCLM
      (Complex.exp (-(s₀ : ℂ) * (t : ℂ)) * (f t : ℂ))) (Ioi 0) :=
    Complex.reCLM.integrable_comp hf_int
  refine hre.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [Complex.reCLM_apply]
  rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  ring_nf

private lemma oneSidedLaplace_ofReal_eq {f : ℝ → ℝ} (r : ℝ) :
    PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (f t : ℂ)) (r : ℂ) =
      ((∫ t in Ioi (0 : ℝ), Real.exp (-(r * t)) * f t : ℝ) : ℂ) := by
  rw [PaleyWiener.oneSidedLaplace_def, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  congr 2
  ring_nf

/-- **Lerch's uniqueness theorem on $(0, \infty)$ for `PaleyWiener.oneSidedLaplace`**: if
$f, g : \mathbb{R} \to \mathbb{R}$ are continuous on $(0, \infty)$, Laplace-integrable at
$s_0 \in \mathbb{R}$, and share the same one-sided Laplace transform on $\{\mathrm{Re}(s) > s_0\}$,
then $f(t) = g(t)$ for all $t > 0$. -/
theorem eqOn_Ioi_of_oneSidedLaplace_eq {f g : ℝ → ℝ} {s₀ : ℝ}
    (hf_cont : ContinuousOn f (Ioi 0)) (hg_cont : ContinuousOn g (Ioi 0))
    (hf_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s₀ : ℂ) * (t : ℂ)) * (f t : ℂ)) (Ioi 0))
    (hg_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s₀ : ℂ) * (t : ℂ)) * (g t : ℂ)) (Ioi 0))
    (hlap : ∀ s : ℂ, s₀ < s.re →
      PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (f t : ℂ)) s =
        PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (g t : ℂ)) s) :
    EqOn f g (Ioi 0) := by
  have hf_r := integrableOn_exp_neg_mul_of_le (integrableOn_real_exp_of_cexp hf_int)
    (show s₀ ≤ s₀ + 1 by linarith)
  have hg_r := integrableOn_exp_neg_mul_of_le (integrableOn_real_exp_of_cexp hg_int)
    (show s₀ ≤ s₀ + 1 by linarith)
  refine eq_of_laplace_eq_of_continuousOn hf_cont hg_cont hf_r hg_r fun r hr ↦ ?_
  apply Complex.ofReal_injective
  rw [← oneSidedLaplace_ofReal_eq, ← oneSidedLaplace_ofReal_eq]
  exact hlap (r : ℂ) (by simp; linarith)

/-- **Lerch's uniqueness theorem on $[0, \infty)$ for `PaleyWiener.oneSidedLaplace`**: extends
`eqOn_Ioi_of_oneSidedLaplace_eq` to $t = 0$ when $f$ and $g$ are continuous on $[0, \infty)$. -/
theorem eqOn_Ici_of_oneSidedLaplace_eq {f g : ℝ → ℝ} {s₀ : ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hg_cont : ContinuousOn g (Ici 0))
    (hf_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s₀ : ℂ) * (t : ℂ)) * (f t : ℂ)) (Ioi 0))
    (hg_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s₀ : ℂ) * (t : ℂ)) * (g t : ℂ)) (Ioi 0))
    (hlap : ∀ s : ℂ, s₀ < s.re →
      PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (f t : ℂ)) s =
        PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (g t : ℂ)) s) :
    EqOn f g (Ici 0) := by
  have hIoi : EqOn f g (Ioi 0) :=
    eqOn_Ioi_of_oneSidedLaplace_eq (hf_cont.mono Ioi_subset_Ici_self)
      (hg_cont.mono Ioi_subset_Ici_self) hf_int hg_int hlap
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
      (hf_cont 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hg0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
      (hg_cont 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    exact tendsto_nhds_unique hf0 (hg0.congr' (by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact (hIoi hτ).symm))
  · exact hIoi ht_pos

/-- Lerch uniqueness on $(0, \infty)$ under Laplace integrability and equality on the entire
open right half-plane $\mathrm{Re}(s) > 0$. -/
theorem eqOn_Ioi_of_oneSidedLaplace_eq_of_re_pos {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ioi 0)) (hg_cont : ContinuousOn g (Ioi 0))
    (hf_int : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) (Ioi 0))
    (hg_int : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (g t : ℂ)) (Ioi 0))
    (hlap : ∀ s : ℂ, 0 < s.re →
      PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (f t : ℂ)) s =
        PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (g t : ℂ)) s) :
    EqOn f g (Ioi 0) :=
  eqOn_Ioi_of_oneSidedLaplace_eq (s₀ := 1) hf_cont hg_cont
    (hf_int 1 (by simp)) (hg_int 1 (by simp)) fun s hs ↦ hlap s (zero_lt_one.trans hs)

/-- Lerch uniqueness on $[0, \infty)$ under Laplace integrability and equality on the entire
open right half-plane $\mathrm{Re}(s) > 0$. -/
theorem eqOn_Ici_of_oneSidedLaplace_eq_of_re_pos {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hg_cont : ContinuousOn g (Ici 0))
    (hf_int : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) (Ioi 0))
    (hg_int : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (g t : ℂ)) (Ioi 0))
    (hlap : ∀ s : ℂ, 0 < s.re →
      PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (f t : ℂ)) s =
        PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (g t : ℂ)) s) :
    EqOn f g (Ici 0) :=
  eqOn_Ici_of_oneSidedLaplace_eq (s₀ := 1) hf_cont hg_cont
    (hf_int 1 (by simp)) (hg_int 1 (by simp)) fun s hs ↦ hlap s (zero_lt_one.trans hs)

end ParametricLaplaceAndLerch

/-! ### Complex Second-Order Constant-Coefficient ODE Solver -/

section SecondOrderComplexODE

/-- General solution (both value and first derivative) of $y'' = \lambda^2 y$ on a convex
interval $I \subseteq \mathbb{R}$ for $\lambda \neq 0$. -/
theorem eq_add_exp_and_deriv_of_second_deriv_eq_sq_mul {y y' : ℝ → ℂ} {I : Set ℝ} {lam : ℂ}
    (hI : Convex ℝ I) (hlam : lam ≠ 0)
    (hy : ∀ x ∈ I, HasDerivWithinAt y (y' x) I x)
    (hy' : ∀ x ∈ I, HasDerivWithinAt y' (lam ^ 2 * y x) I x) :
    ∃ A B : ℂ, ∀ x ∈ I,
      y x = A * Complex.exp (lam * (x : ℂ)) + B * Complex.exp (-lam * (x : ℂ)) ∧
      y' x = A * lam * Complex.exp (lam * (x : ℂ)) - B * lam * Complex.exp (-lam * (x : ℂ)) := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, 0, fun _ h ↦ h.elim⟩
  · let u₁ : ℝ → ℂ := fun x ↦ Complex.exp (-lam * (x : ℂ)) * (y' x + lam * y x)
    let u₂ : ℝ → ℂ := fun x ↦ Complex.exp (lam * (x : ℂ)) * (y' x - lam * y x)
    have hu₁_deriv : ∀ x ∈ I, HasDerivWithinAt u₁ 0 I x := fun x hx ↦ by
      have he : HasDerivWithinAt (fun t : ℝ ↦ Complex.exp (-lam * (t : ℂ)))
          (-lam * Complex.exp (-lam * (x : ℂ))) I x := by
        simpa [mul_comm] using
          (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-lam)).cexp).hasDerivWithinAt
      have hf : HasDerivWithinAt (fun t : ℝ ↦ y' t + lam * y t)
          (lam ^ 2 * y x + lam * y' x) I x :=
        (hy' x hx).add ((hy x hx).const_mul lam)
      refine (he.mul hf).congr_deriv ?_
      ring
    have hu₂_deriv : ∀ x ∈ I, HasDerivWithinAt u₂ 0 I x := fun x hx ↦ by
      have he : HasDerivWithinAt (fun t : ℝ ↦ Complex.exp (lam * (t : ℂ)))
          (lam * Complex.exp (lam * (x : ℂ))) I x := by
        simpa [mul_comm] using
          (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul lam).cexp).hasDerivWithinAt
      have hf : HasDerivWithinAt (fun t : ℝ ↦ y' t - lam * y t)
          (lam ^ 2 * y x - lam * y' x) I x :=
        (hy' x hx).sub ((hy x hx).const_mul lam)
      refine (he.mul hf).congr_deriv ?_
      ring
    have hu₁_const : ∀ x ∈ I, u₁ x = u₁ x₀ := fun x hx ↦ by
      have h := hI.norm_image_sub_le_of_norm_hasDerivWithin_le hu₁_deriv
        (fun _ _ ↦ norm_zero.le) hx₀ hx
      rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
    have hu₂_const : ∀ x ∈ I, u₂ x = u₂ x₀ := fun x hx ↦ by
      have h := hI.norm_image_sub_le_of_norm_hasDerivWithin_le hu₂_deriv
        (fun _ _ ↦ norm_zero.le) hx₀ hx
      rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
    let A : ℂ := u₁ x₀ / (2 * lam)
    let B : ℂ := -u₂ x₀ / (2 * lam)
    refine ⟨A, B, fun x hx ↦ ?_⟩
    have h1 : y' x + lam * y x = u₁ x₀ * Complex.exp (lam * (x : ℂ)) := by
      have h := congr_arg (fun z : ℂ ↦ Complex.exp (lam * (x : ℂ)) * z) (hu₁_const x hx)
      calc y' x + lam * y x
          = (Complex.exp (lam * (x : ℂ)) * Complex.exp (-lam * (x : ℂ))) * (y' x + lam * y x) := by
            rw [← Complex.exp_add, show lam * (x : ℂ) + -lam * (x : ℂ) = 0 by ring,
              Complex.exp_zero, one_mul]
        _ = Complex.exp (lam * (x : ℂ)) * u₁ x := by dsimp only [u₁]; ring
        _ = Complex.exp (lam * (x : ℂ)) * u₁ x₀ := h
        _ = u₁ x₀ * Complex.exp (lam * (x : ℂ)) := mul_comm _ _
    have h2 : y' x - lam * y x = u₂ x₀ * Complex.exp (-lam * (x : ℂ)) := by
      have h := congr_arg (fun z : ℂ ↦ Complex.exp (-lam * (x : ℂ)) * z) (hu₂_const x hx)
      calc y' x - lam * y x
          = (Complex.exp (-lam * (x : ℂ)) * Complex.exp (lam * (x : ℂ))) * (y' x - lam * y x) := by
            rw [← Complex.exp_add, show -lam * (x : ℂ) + lam * (x : ℂ) = 0 by ring,
              Complex.exp_zero, one_mul]
        _ = Complex.exp (-lam * (x : ℂ)) * u₂ x := by dsimp only [u₂]; ring
        _ = Complex.exp (-lam * (x : ℂ)) * u₂ x₀ := h
        _ = u₂ x₀ * Complex.exp (-lam * (x : ℂ)) := mul_comm _ _
    have h2lam : (2 * lam : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hlam
    constructor
    · calc y x = ((y' x + lam * y x) - (y' x - lam * y x)) / (2 * lam) := by
            rw [show (y' x + lam * y x) - (y' x - lam * y x) = 2 * lam * y x by ring,
              mul_div_cancel_left₀ _ h2lam]
        _ = (u₁ x₀ * Complex.exp (lam * (x : ℂ)) - u₂ x₀ * Complex.exp (-lam * (x : ℂ))) /
              (2 * lam) := by rw [h1, h2]
        _ = A * Complex.exp (lam * (x : ℂ)) + B * Complex.exp (-lam * (x : ℂ)) := by
            dsimp only [A, B]; ring
    · calc y' x = ((y' x + lam * y x) + (y' x - lam * y x)) / 2 := by ring
        _ = (u₁ x₀ * Complex.exp (lam * (x : ℂ)) + u₂ x₀ * Complex.exp (-lam * (x : ℂ))) / 2 := by
            rw [h1, h2]
        _ = A * lam * Complex.exp (lam * (x : ℂ)) - B * lam * Complex.exp (-lam * (x : ℂ)) := by
            dsimp only [A, B]; field_simp [hlam]; ring

/-- General solution of $y'' = \lambda^2 y$ on a convex interval $I \subseteq \mathbb{R}$ for
$\lambda \neq 0$: $y(x) = A \mathrm{e}^{\lambda x} + B \mathrm{e}^{-\lambda x}$. -/
theorem eq_add_exp_of_second_deriv_eq_sq_mul {y y' : ℝ → ℂ} {I : Set ℝ} {lam : ℂ}
    (hI : Convex ℝ I) (hlam : lam ≠ 0)
    (hy : ∀ x ∈ I, HasDerivWithinAt y (y' x) I x)
    (hy' : ∀ x ∈ I, HasDerivWithinAt y' (lam ^ 2 * y x) I x) :
    ∃ A B : ℂ, ∀ x ∈ I,
      y x = A * Complex.exp (lam * (x : ℂ)) + B * Complex.exp (-lam * (x : ℂ)) := by
  obtain ⟨A, B, hAB⟩ := eq_add_exp_and_deriv_of_second_deriv_eq_sq_mul hI hlam hy hy'
  exact ⟨A, B, fun x hx ↦ (hAB x hx).1⟩

private lemma eq_zero_of_exp_add_exp_neg_bounded_atTop {A B : ℂ} {lam : ℂ} (hlam : 0 < lam.re)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun x : ℝ ↦ ‖A * Complex.exp (lam * (x : ℂ)) + B * Complex.exp (-lam * (x : ℂ))‖)) :
    A = 0 := by
  by_contra hA
  obtain ⟨M, hM_ev⟩ := hbdd
  rw [Filter.eventually_map, Filter.eventually_atTop] at hM_ev
  obtain ⟨a, ha⟩ := hM_ev
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hlim : Tendsto (fun x : ℝ ↦ Real.exp (lam.re * x)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hlam)
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp (hlim.eventually_gt_atTop ((M + ‖B‖) / ‖A‖))
  let x := max (max a 0) x₁
  have hx_ge_a : a ≤ x := (le_max_left a 0).trans (le_max_left _ _)
  have hx_nonneg : 0 ≤ x := (le_max_right a 0).trans (le_max_left _ _)
  have hx_ge_x₁ : x₁ ≤ x := le_max_right _ _
  have hMx : ‖A * Complex.exp (lam * (x : ℂ)) + B * Complex.exp (-lam * (x : ℂ))‖ ≤ M :=
    ha x hx_ge_a
  have hneg_le : ‖B * Complex.exp (-lam * (x : ℂ))‖ ≤ ‖B‖ := by
    rw [norm_mul, Complex.norm_exp]
    have hre : (-lam * (x : ℂ)).re = -lam.re * x := by simp
    rw [hre]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith))
  have hpos_norm : ‖A * Complex.exp (lam * (x : ℂ))‖ = ‖A‖ * Real.exp (lam.re * x) := by
    rw [norm_mul, Complex.norm_exp]
    have hre : (lam * (x : ℂ)).re = lam.re * x := by simp
    rw [hre]
  have hsub : ‖A * Complex.exp (lam * (x : ℂ))‖ - ‖B * Complex.exp (-lam * (x : ℂ))‖ ≤
      ‖A * Complex.exp (lam * (x : ℂ)) + B * Complex.exp (-lam * (x : ℂ))‖ := by
    simpa [sub_neg_eq_add, norm_neg] using
      norm_sub_norm_le (A * Complex.exp (lam * (x : ℂ))) (-(B * Complex.exp (-lam * (x : ℂ))))
  have htri : ‖A‖ * Real.exp (lam.re * x) - ‖B‖ ≤ M := by linarith
  have hgt : (M + ‖B‖) / ‖A‖ < Real.exp (lam.re * x) := hx₁ x hx_ge_x₁
  have hlt : M + ‖B‖ < ‖A‖ * Real.exp (lam.re * x) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hA_pos).mp hgt
  linarith

private lemma isBoundedUnder_exp_atTop_of_Ici {y : ℝ → ℂ} {A B lam : ℂ} {c : ℝ}
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun x ↦ ‖y x‖))
    (hy : ∀ x ≥ c, y x = A * Complex.exp (lam * (x : ℂ)) + B * Complex.exp (-lam * (x : ℂ))) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun x : ℝ ↦ ‖A * Complex.exp (lam * (x : ℂ)) + B * Complex.exp (-lam * (x : ℂ))‖) := by
  obtain ⟨M, hM_ev⟩ := hbdd
  rw [Filter.eventually_map, Filter.eventually_atTop] at hM_ev
  obtain ⟨a, ha⟩ := hM_ev
  refine ⟨M, Filter.eventually_map.mpr
    (Filter.eventually_atTop.mpr ⟨max a c, fun x hx ↦ ?_⟩)⟩
  dsimp only
  rw [← hy x ((le_max_right a c).trans hx)]
  exact ha x ((le_max_left a c).trans hx)

private lemma isBoundedUnder_exp_atTop_of_Iic {y : ℝ → ℂ} {A B lam : ℂ} {c : ℝ}
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atBot (fun x ↦ ‖y x‖))
    (hy : ∀ x ≤ c, y x = A * Complex.exp (lam * (x : ℂ)) + B * Complex.exp (-lam * (x : ℂ))) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun u : ℝ ↦ ‖B * Complex.exp (lam * (u : ℂ)) + A * Complex.exp (-lam * (u : ℂ))‖) := by
  obtain ⟨M, hM_ev⟩ := hbdd
  rw [Filter.eventually_map, Filter.eventually_atBot] at hM_ev
  obtain ⟨a, ha⟩ := hM_ev
  refine ⟨M, Filter.eventually_map.mpr
    (Filter.eventually_atTop.mpr ⟨max (-a) (-c), fun u hu ↦ ?_⟩)⟩
  have hnu : -u ≤ c := neg_le.mp ((le_max_right (-a) (-c)).trans hu)
  have h_norm : ‖B * Complex.exp (lam * (u : ℂ)) + A * Complex.exp (-lam * (u : ℂ))‖ =
      ‖y (-u)‖ := by
    rw [hy (-u) hnu]
    congr 1
    push_cast
    ring_nf
  dsimp only
  rw [h_norm]
  exact ha (-u) (neg_le.mp ((le_max_left (-a) (-c)).trans hu))

/-- Bounded-tail selection on $[0, \infty)$ for $y'' = \lambda^2 y$ with $\mathrm{Re}(\lambda) > 0$:
$y(x) = y(0) \mathrm{e}^{-\lambda x}$ and $y'(x) = -\lambda y(0) \mathrm{e}^{-\lambda x}$ for
all $x \ge 0$. -/
theorem eq_mul_exp_neg_and_deriv_of_bounded_atTop {y y' : ℝ → ℂ} {lam : ℂ} (hlam : 0 < lam.re)
    (hy : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt y (y' x) (Ici 0) x)
    (hy' : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt y' (lam ^ 2 * y x) (Ici 0) x)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun x ↦ ‖y x‖)) :
    ∀ x ≥ 0, y x = y 0 * Complex.exp (-lam * (x : ℂ)) ∧
      y' x = -lam * y 0 * Complex.exp (-lam * (x : ℂ)) := by
  have hlam_ne : lam ≠ 0 := fun h ↦ by simp [h] at hlam
  obtain ⟨A, B, hAB⟩ :=
    eq_add_exp_and_deriv_of_second_deriv_eq_sq_mul (convex_Ici 0) hlam_ne hy hy'
  have hA0 : A = 0 := eq_zero_of_exp_add_exp_neg_bounded_atTop hlam
    (isBoundedUnder_exp_atTop_of_Ici (c := 0) hbdd fun x hx ↦ (hAB x hx).1)
  have hB : B = y 0 := by
    have h0 := (hAB 0 le_rfl).1
    simpa [hA0] using h0.symm
  intro x hx
  have h := hAB x hx
  rw [hA0, hB] at h
  refine ⟨?_, ?_⟩
  · simpa using h.1
  · calc y' x = 0 * lam * Complex.exp (lam * (x : ℂ)) - y 0 * lam * Complex.exp (-lam * (x : ℂ)) :=
        h.2
      _ = -lam * y 0 * Complex.exp (-lam * (x : ℂ)) := by ring

/-- Bounded-tail selection on $[0, \infty)$ for $y'' = \lambda^2 y$ with $\mathrm{Re}(\lambda) > 0$:
$y(x) = y(0) \mathrm{e}^{-\lambda x}$ for all $x \ge 0$. -/
theorem eq_mul_exp_neg_of_bounded_atTop {y y' : ℝ → ℂ} {lam : ℂ} (hlam : 0 < lam.re)
    (hy : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt y (y' x) (Ici 0) x)
    (hy' : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt y' (lam ^ 2 * y x) (Ici 0) x)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun x ↦ ‖y x‖)) :
    ∀ x ≥ 0, y x = y 0 * Complex.exp (-lam * (x : ℂ)) :=
  fun x hx ↦ (eq_mul_exp_neg_and_deriv_of_bounded_atTop hlam hy hy' hbdd x hx).1

/-- Bounded-tail selection on $(-\infty, 0]$ for $y'' = \lambda^2 y$ with
$\mathrm{Re}(\lambda) > 0$: $y(x) = y(0) \mathrm{e}^{\lambda x}$ and
$y'(x) = \lambda y(0) \mathrm{e}^{\lambda x}$ for all $x \le 0$. -/
theorem eq_mul_exp_and_deriv_of_bounded_atBot {y y' : ℝ → ℂ} {lam : ℂ} (hlam : 0 < lam.re)
    (hy : ∀ x ∈ Iic (0 : ℝ), HasDerivWithinAt y (y' x) (Iic 0) x)
    (hy' : ∀ x ∈ Iic (0 : ℝ), HasDerivWithinAt y' (lam ^ 2 * y x) (Iic 0) x)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atBot (fun x ↦ ‖y x‖)) :
    ∀ x ≤ 0, y x = y 0 * Complex.exp (lam * (x : ℂ)) ∧
      y' x = lam * y 0 * Complex.exp (lam * (x : ℂ)) := by
  have hlam_ne : lam ≠ 0 := fun h ↦ by simp [h] at hlam
  obtain ⟨A, B, hAB⟩ :=
    eq_add_exp_and_deriv_of_second_deriv_eq_sq_mul (convex_Iic 0) hlam_ne hy hy'
  have hB0 : B = 0 := eq_zero_of_exp_add_exp_neg_bounded_atTop hlam
    (isBoundedUnder_exp_atTop_of_Iic (c := 0) hbdd fun x hx ↦ (hAB x hx).1)
  have hA : A = y 0 := by
    have h0 := (hAB 0 le_rfl).1
    simpa [hB0] using h0.symm
  intro x hx
  have h := hAB x hx
  rw [hB0, hA] at h
  refine ⟨?_, ?_⟩
  · simpa using h.1
  · calc y' x =
        y 0 * lam * Complex.exp (lam * (x : ℂ)) - 0 * lam * Complex.exp (-lam * (x : ℂ)) := h.2
      _ = lam * y 0 * Complex.exp (lam * (x : ℂ)) := by ring

/-- Bounded-tail selection on $(-\infty, 0]$ for $y'' = \lambda^2 y$ with
$\mathrm{Re}(\lambda) > 0$: $y(x) = y(0) \mathrm{e}^{\lambda x}$ for all $x \le 0$. -/
theorem eq_mul_exp_of_bounded_atBot {y y' : ℝ → ℂ} {lam : ℂ} (hlam : 0 < lam.re)
    (hy : ∀ x ∈ Iic (0 : ℝ), HasDerivWithinAt y (y' x) (Iic 0) x)
    (hy' : ∀ x ∈ Iic (0 : ℝ), HasDerivWithinAt y' (lam ^ 2 * y x) (Iic 0) x)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atBot (fun x ↦ ‖y x‖)) :
    ∀ x ≤ 0, y x = y 0 * Complex.exp (lam * (x : ℂ)) :=
  fun x hx ↦ (eq_mul_exp_and_deriv_of_bounded_atBot hlam hy hy' hbdd x hx).1

/-- Right-continuous open half-line version of `eq_mul_exp_neg_of_bounded_atTop`: if
$y'' = \lambda^2 y$ holds on $(0, \infty)$, $y$ is continuous at $0^+$ within $[0, \infty)$, and
$y$ is bounded as $x \to +\infty$, then $y(x) = y(0) \mathrm{e}^{-\lambda x}$ for all
$x \ge 0$. -/
theorem eq_mul_exp_neg_of_Ioi_of_bounded_atTop {y y' : ℝ → ℂ} {lam : ℂ} (hlam : 0 < lam.re)
    (hcont : ContinuousWithinAt y (Ici 0) 0)
    (hy : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt y (y' x) (Ioi 0) x)
    (hy' : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt y' (lam ^ 2 * y x) (Ioi 0) x)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun x ↦ ‖y x‖)) :
    ∀ x ≥ 0, y x = y 0 * Complex.exp (-lam * (x : ℂ)) := by
  have hlam_ne : lam ≠ 0 := fun h ↦ by simp [h] at hlam
  obtain ⟨A, B, hAB⟩ :=
    eq_add_exp_of_second_deriv_eq_sq_mul (convex_Ioi 0) hlam_ne hy hy'
  have hA0 : A = 0 := eq_zero_of_exp_add_exp_neg_bounded_atTop hlam
    (isBoundedUnder_exp_atTop_of_Ici (c := 1) hbdd fun x hx ↦ hAB x (zero_lt_one.trans_le hx))
  have hIoi_eq : ∀ x > 0, y x = B * Complex.exp (-lam * (x : ℂ)) := fun x hx ↦ by
    simpa [hA0] using hAB x hx
  have hB : B = y 0 := by
    have hy0 : Tendsto y (𝓝[>] 0) (𝓝 (y 0)) :=
      hcont.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hexp0 : Tendsto (fun x : ℝ ↦ B * Complex.exp (-lam * (x : ℂ))) (𝓝[>] 0) (𝓝 B) := by
      have hc : Continuous fun x : ℝ ↦ B * Complex.exp (-lam * (x : ℂ)) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (hexp0.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hIoi_eq x hx).symm)) hy0
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · rw [← hB]
    exact hIoi_eq x hx_pos

/-- Left-continuous open half-line version of `eq_mul_exp_of_bounded_atBot`: if
$y'' = \lambda^2 y$ holds on $(-\infty, 0)$, $y$ is continuous at $0^-$ within $(-\infty, 0]$, and
$y$ is bounded as $x \to -\infty$, then $y(x) = y(0) \mathrm{e}^{\lambda x}$ for all $x \le 0$. -/
theorem eq_mul_exp_of_Iio_of_bounded_atBot {y y' : ℝ → ℂ} {lam : ℂ} (hlam : 0 < lam.re)
    (hcont : ContinuousWithinAt y (Iic 0) 0)
    (hy : ∀ x ∈ Iio (0 : ℝ), HasDerivWithinAt y (y' x) (Iio 0) x)
    (hy' : ∀ x ∈ Iio (0 : ℝ), HasDerivWithinAt y' (lam ^ 2 * y x) (Iio 0) x)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atBot (fun x ↦ ‖y x‖)) :
    ∀ x ≤ 0, y x = y 0 * Complex.exp (lam * (x : ℂ)) := by
  have hlam_ne : lam ≠ 0 := fun h ↦ by simp [h] at hlam
  obtain ⟨A, B, hAB⟩ :=
    eq_add_exp_of_second_deriv_eq_sq_mul (convex_Iio 0) hlam_ne hy hy'
  have hB0 : B = 0 := eq_zero_of_exp_add_exp_neg_bounded_atTop hlam
    (isBoundedUnder_exp_atTop_of_Iic (c := -1) hbdd fun x hx ↦ hAB x (hx.trans_lt (by norm_num)))
  have hIio_eq : ∀ x < 0, y x = A * Complex.exp (lam * (x : ℂ)) := fun x hx ↦ by
    simpa [hB0] using hAB x hx
  have hA : A = y 0 := by
    have hy0 : Tendsto y (𝓝[<] 0) (𝓝 (y 0)) :=
      hcont.mono_left (nhdsWithin_mono 0 Iio_subset_Iic_self)
    have hexp0 : Tendsto (fun x : ℝ ↦ A * Complex.exp (lam * (x : ℂ))) (𝓝[<] 0) (𝓝 A) := by
      have hc : Continuous fun x : ℝ ↦ A * Complex.exp (lam * (x : ℂ)) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (hexp0.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hIio_eq x hx).symm)) hy0
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hx_neg
  · simp
  · rw [← hA]
    exact hIio_eq x hx_neg

end SecondOrderComplexODE

end Papers.arxiv_2610_06631
