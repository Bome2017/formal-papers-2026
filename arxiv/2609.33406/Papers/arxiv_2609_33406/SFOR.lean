module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dakang Cen, Caixia Ou, Seakweng Vong, Zhibo
   Wang, "Some new numerical schemes for delay sub-diffusion equations via the idea of
   symmetry", arXiv:2609.33406, https://arxiv.org/abs/2609.33406. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

import PaperLib.Analysis.FractionalCalculus.CaputoAutonomous
import PaperLib.Analysis.FractionalCalculus.CaputoCeil
import PaperLib.Analysis.FractionalCalculus.CaputoInversion
import PaperLib.Analysis.FractionalEvolution.RightCaputo
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Symmetric Fractional-Order Reduction (SFOR) and Abstract Hilbert-Space Stability

Formalizes the continuous Symmetric Fractional-Order Reduction (SFOR) identities, Caputo
coercivity, and abstract Hilbert-space / semi-discrete bounded-operator coupled-system energy
stability from Dakang Cen, Caixia Ou, Seakweng Vong, and Zhibo Wang, *Some new numerical schemes
for delay sub-diffusion equations via the idea of symmetry*, `arXiv:2609.33406v1`:

1. **SFOR fractional derivative composition identity** (`sfor_caputoDeriv_comp_half`): for
   $\alpha \in (0, 1)$, $\beta = \alpha / 2$, $u \in C^1([0, T], E)$ with
   $v = {}^C D_{0^+}^\beta u \in C^1([0, T], E)$ (note $v(0) = 0$ holds automatically),
   $${}^C D_{0^+}^\alpha u(t) = {}^C D_{0^+}^\beta({}^C D_{0^+}^\beta u)(t)
   \qquad \forall t \in [0, T).$$
   Under global $C^1$ regularity (`sfor_caputoDeriv_comp_half_of_contDiff`), this extends to all
   $t \in [0, T]$.
2. **Continuous Caputo coercivity inequalities** (`caputoDeriv_norm_sq_le_two_mul_inner`,
   `fractional_weighted_coercivity_hilbert`, `fractional_weighted_coercivity`): for
   $\alpha \in (0, 1)$ and $h \in C^1([0, T], H)$ into any real Hilbert space $H$, pointwise at
   every $s \in [0, T)$ we have
   $$\frac{1}{2} {}^C D_{0^+}^\alpha(\|h\|^2)(s) \le \langle h(s), ({}^C D_{0^+}^\alpha h)(s)
   \rangle.$$
   For $W^{1,1}(0, T; H)$ functions `h` with integrable weak derivative `h'`
   (`h x - h 0 = ∫_0^x h'`) (and in particular via `HasWeakLineDerivOn` or `ContDiffOn ℝ 1`),
   integrated on $[0, t]$ ($t \in [0, T]$),
   $$\frac{2}{\Gamma(\alpha)} \int_0^t (t - s)^{\alpha - 1}
   \langle h(s), ({}^C D_{0^+}^\alpha h)(s) \rangle\,\mathrm{d}s \ge \|h(t)\|^2 - \|h(0)\|^2.$$
   For scalar absolutely continuous `h : ℝ → ℝ` (`AbsolutelyContinuousOnInterval h 0 T`), this
   yields the fractional coercivity estimate
   $$\frac{2}{\Gamma(\alpha)} \int_0^t (t - s)^{\alpha - 1} h(s) \partial_t^\alpha h(s)\,\mathrm{d}s
   \ge h^2(t) - h^2(0),$$
   alongside weak-derivative (`*_of_hasWeakLineDerivOn`), `C^1` (`*_contDiffOn`), and non-$C^1$
   $\sqrt{t}$ (`fractional_weighted_coercivity_sqrt_witness`) specializations.
3. **Abstract Hilbert-space / semi-discrete bounded-operator SFOR coupled-system stability**
   (`sfor_coupled_system_energy_stability`, `sfor_coupled_system_energy_stability_sup`,
   `sfor_coupled_system_energy_stability_delay`): for real Hilbert spaces $H_1, H_2$, bounded
   linear operators $D : H_1 \to_{\mathrm{L}} H_2$ and $L : H_1 \to_{\mathrm{L}} H_1$ satisfying
   the abstract Green's identity $\langle L x, y \rangle = \langle D x, D y \rangle$ (instantiated
   for finite-difference spatial discretizations in `DiscreteOperators.lean`), and
   $C^1([0, T], H_1)$ solutions $(u, v)$ to the coupled SFOR system
   $v = {}^C D_{0^+}^\beta u$, ${}^C D_{0^+}^\beta v + L u + u_{\mathrm{delay}} = f$ with
   $v(0) = 0$, commutation $D({}^C D_{0^+}^\beta u) = {}^C D_{0^+}^\beta(D \circ u)$ and weighted
   fractional coercivity yield the a priori energy and uniform-in-time stability bounds. The
   continuous 1D and 2D $L^2(\Omega)$ PDE energy stability theorems with genuine unbounded spatial
   derivatives ($\partial_{xx}$, $\Delta = \partial_{xx} + \partial_{yy}$) and integration by
   parts are proved in `Papers/arxiv-2609.33406/SFORContinuousL2_1D.lean` and
   `Papers/arxiv-2609.33406/SFORContinuousL2_2D.lean`.

## Main declarations

- `Papers.«arxiv-2609.33406».sfor_caputoDeriv_comp_half`,
  `Papers.«arxiv-2609.33406».sfor_caputoDeriv_comp_half_of_contDiff`,
  `Papers.«arxiv-2609.33406».sfor_caputoDeriv_comp_half_witness`: SFOR fractional derivative
  composition identities and concrete non-zero witness on $u(t) = t$ at $\alpha = 1/2$.
- `Papers.«arxiv-2609.33406».caputoDeriv_norm_sq_le_two_mul_inner`,
  `Papers.«arxiv-2609.33406».fractional_weighted_coercivity_hilbert`,
  `Papers.«arxiv-2609.33406».fractional_weighted_coercivity_hilbert_of_hasWeakLineDerivOn`,
  `Papers.«arxiv-2609.33406».fractional_weighted_coercivity_hilbert_contDiffOn`,
  `Papers.«arxiv-2609.33406».fractional_weighted_coercivity`,
  `Papers.«arxiv-2609.33406».fractional_weighted_coercivity_of_hasWeakLineDerivOn`,
  `Papers.«arxiv-2609.33406».fractional_weighted_coercivity_contDiffOn`,
  `Papers.«arxiv-2609.33406».fractional_weighted_coercivity_sqrt_witness`: pointwise and weighted
  Caputo coercivity inequalities in $W^{1,1}(0, T; H)$, $AC([0, T])$, weak-derivative, and
  $C^1([0, T])$ regularities, plus a non-$C^1$ `Real.sqrt` witness.
- `Papers.«arxiv-2609.33406».clm_caputoDeriv_eq`,
  `Papers.«arxiv-2609.33406».supremum_energy_bootstrap`,
  `Papers.«arxiv-2609.33406».sfor_coupled_system_energy_stability`,
  `Papers.«arxiv-2609.33406».sfor_coupled_system_energy_stability_sup`,
  `Papers.«arxiv-2609.33406».sfor_coupled_system_energy_stability_delay`,
  `Papers.«arxiv-2609.33406».sfor_coupled_system_energy_stability_delay_sup`: abstract
  Hilbert-space / semi-discrete bounded-operator coupled-system energy stability and delay-equation
  specializations.

## Source correspondence

- `2026_SFRD_Eqs.tex` (Section 2: SFOR composition identity,
  fractional coercivity, and coupled-system stability).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2609_33406

/-! ### 1. SFOR Fractional Derivative Composition Identity -/

section SFORComposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma riemannLiouvilleIntegral_half_comp_eq {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) {u : ℝ → E} (hu : ContDiffOn ℝ 1 u (Icc 0 T)) :
    ∀ y ∈ Icc 0 T,
      riemannLiouvilleIntegral (1 - α / 2) 0 (caputoDeriv (α / 2) 0 u) y =
        riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ u s - u 0) y := by
  intro y hy
  set β : ℝ := α / 2
  have hβ0 : 0 < β := half_pos hα0
  have hβ1 : β < 1 := by dsimp [β]; linarith
  have hdu_cont : ContinuousOn (derivWithin u (Icc 0 T)) (Icc 0 T) :=
    hu.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  have hdu_eq : ∀ s ∈ Ioo 0 T, derivWithin u (Icc 0 T) s = deriv u s := fun s hs ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
  have hcap_u_eq : ∀ s ∈ Icc 0 y,
      caputoDeriv β 0 u s = riemannLiouvilleIntegral (1 - β) 0 (derivWithin u (Icc 0 T)) s := by
    intro s hs
    rw [caputoDeriv_def]
    exact riemannLiouvilleIntegral_congr fun r hr ↦
      (hdu_eq r ⟨hr.1, hr.2.trans_le (hs.2.trans hy.2)⟩).symm
  have hcongr1 : riemannLiouvilleIntegral (1 - β) 0 (caputoDeriv β 0 u) y =
      riemannLiouvilleIntegral (1 - β) 0
        (riemannLiouvilleIntegral (1 - β) 0 (derivWithin u (Icc 0 T))) y :=
    riemannLiouvilleIntegral_congr fun s hs ↦ hcap_u_eq s ⟨hs.1.le, hs.2.le⟩
  have hrl1_eq : ∀ s ∈ Icc 0 T,
      riemannLiouvilleIntegral 1 0 (derivWithin u (Icc 0 T)) s = u s - u 0 := by
    intro s hs
    rw [riemannLiouvilleIntegral_one]
    have hcongr : ∫ r in Ioo 0 s, derivWithin u (Icc 0 T) r = ∫ r in Ioo 0 s, deriv u r :=
      setIntegral_congr_fun measurableSet_Ioo fun r hr ↦
        hdu_eq r ⟨hr.1, hr.2.trans_le hs.2⟩
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.1]
    exact intervalIntegral.integral_deriv_of_contDiffOn_Icc
      (hu.mono (Icc_subset_Icc_right hs.2)) hs.1
  rw [hcongr1,
    riemannLiouvilleIntegral_riemannLiouvilleIntegral (by linarith) (by linarith) hdu_cont hy,
    show (1 - β) + (1 - β) = (1 - α) + 1 by dsimp [β]; ring,
    ← riemannLiouvilleIntegral_riemannLiouvilleIntegral (by linarith) one_pos hdu_cont hy]
  exact riemannLiouvilleIntegral_congr fun s hs ↦ hrl1_eq s ⟨hs.1.le, hs.2.le.trans hy.2⟩

/-- **SFOR Caputo composition identity on `[0, T)`** (Section 2, Lemma `SFOR-main`): for
$\alpha \in (0, 1)$, $\beta = \alpha / 2$, $T > 0$, $u \in C^1([0, T], E)$ with
$v = {}^C D_{0^+}^\beta u \in C^1([0, T], E)$ (note $v(0) = 0$ holds automatically),
$${}^C D_{0^+}^\alpha u(t) = {}^C D_{0^+}^\beta({}^C D_{0^+}^\beta u)(t)
\qquad \forall t \in [0, T).$$ -/
theorem sfor_caputoDeriv_comp_half {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {u : ℝ → E} (hu : ContDiffOn ℝ 1 u (Icc 0 T))
    (hv : ContDiffOn ℝ 1 (caputoDeriv (α / 2) 0 u) (Icc 0 T)) :
    ∀ t ∈ Ico 0 T,
      caputoDeriv α 0 u t = caputoDeriv (α / 2) 0 (caputoDeriv (α / 2) 0 u) t := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [caputoDeriv_def]
  · have hβ1 : α / 2 < 1 := by linarith
    have hev : riemannLiouvilleIntegral (1 - α / 2) 0 (caputoDeriv (α / 2) 0 u) =ᶠ[𝓝 t]
        riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ u s - u 0) := by
      filter_upwards [Ioo_mem_nhds ht_pos ht.2] with y hy
      exact riemannLiouvilleIntegral_half_comp_eq hα0 hα1 hT hu y (Ioo_subset_Icc_self hy)
    have hrl_eq :
        riemannLiouvilleDeriv (α / 2) 0 (caputoDeriv (α / 2) 0 u) t =
          riemannLiouvilleDeriv α 0 (fun s ↦ u s - u 0) t := by
      rw [riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def]
      exact hev.deriv_eq
    have hrl_lhs := riemannLiouvilleDeriv_eq_caputoDeriv_add hβ1 hv ⟨ht_pos, ht.2⟩
    have hv0 : caputoDeriv (α / 2) 0 u 0 = 0 := by simp [caputoDeriv_def]
    rw [hv0, smul_zero, add_zero] at hrl_lhs
    have h_sub_cd : ContDiffOn ℝ 1 (fun s ↦ u s - u 0) (Icc 0 T) := hu.sub contDiffOn_const
    have hrl_rhs := riemannLiouvilleDeriv_eq_caputoDeriv_add hα1 h_sub_cd ⟨ht_pos, ht.2⟩
    simp only [sub_self, smul_zero, add_zero] at hrl_rhs
    have hcap_congr : caputoDeriv α 0 (fun s ↦ u s - u 0) t = caputoDeriv α 0 u t := by
      rw [caputoDeriv_def, caputoDeriv_def]
      exact riemannLiouvilleIntegral_congr fun s _ ↦ deriv_sub_const (u 0)
    rw [hrl_lhs, hrl_rhs, hcap_congr] at hrl_eq
    exact hrl_eq.symm

/-- **SFOR Caputo composition identity on `[0, T]` (including $t = T$)** for globally
$C^1(\mathbb{R}, E)$ functions $u$ whose half-order Caputo derivative
$v = {}^C D_{0^+}^{\alpha/2} u$ is $C^1([0, T + 1], E)$. -/
theorem sfor_caputoDeriv_comp_half_of_contDiff {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 ≤ T) {u : ℝ → E} (hu : ContDiff ℝ 1 u)
    (hv : ContDiffOn ℝ 1 (caputoDeriv (α / 2) 0 u) (Icc 0 (T + 1))) :
    ∀ t ∈ Icc 0 T,
      caputoDeriv α 0 u t = caputoDeriv (α / 2) 0 (caputoDeriv (α / 2) 0 u) t := by
  intro t ht
  exact sfor_caputoDeriv_comp_half hα0 hα1 (by linarith : 0 < T + 1) hu.contDiffOn hv t
    ⟨ht.1, by linarith [ht.2]⟩

/-- Explicit non-zero witness for `sfor_caputoDeriv_comp_half`: for $u(t) = t$ and $\alpha = 1/2$,
both sides evaluate to $\Gamma(3/2)^{-1} \ne 0$ at $t = 1$. -/
theorem sfor_caputoDeriv_comp_half_witness :
    caputoDeriv (1 / 2 : ℝ) 0 (id : ℝ → ℝ) 1 = (Real.Gamma (3 / 2))⁻¹ ∧
      caputoDeriv (1 / 4 : ℝ) 0 (caputoDeriv (1 / 4 : ℝ) 0 (id : ℝ → ℝ)) 1 =
        (Real.Gamma (3 / 2))⁻¹ ∧
      caputoDeriv (1 / 2 : ℝ) 0 (id : ℝ → ℝ) 1 =
        caputoDeriv (1 / 4 : ℝ) 0 (caputoDeriv (1 / 4 : ℝ) 0 (id : ℝ → ℝ)) 1 ∧
      caputoDeriv (1 / 2 : ℝ) 0 (id : ℝ → ℝ) 1 ≠ 0 := by
  have hlhs : caputoDeriv (1 / 2 : ℝ) 0 (id : ℝ → ℝ) 1 = (Real.Gamma (3 / 2))⁻¹ := by
    rw [← caputoDerivOrder_one, caputoDerivOrder_one_id (by norm_num) zero_le_one,
      Real.one_rpow, show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num, one_div]
  have hv_eq : ∀ s : ℝ, 0 ≤ s →
      caputoDeriv (1 / 4 : ℝ) 0 (id : ℝ → ℝ) s =
        (Real.Gamma (7 / 4))⁻¹ * s ^ (3 / 4 : ℝ) := fun s hs ↦ by
    rw [← caputoDerivOrder_one, caputoDerivOrder_one_id (by norm_num) hs,
      show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
      show (2 : ℝ) - 1 / 4 = 7 / 4 by norm_num, div_eq_inv_mul]
  have hrhs_congr :
      caputoDeriv (1 / 4 : ℝ) 0 (caputoDeriv (1 / 4 : ℝ) 0 (id : ℝ → ℝ)) 1 =
        caputoDeriv (1 / 4 : ℝ) 0 (fun s : ℝ ↦ (Real.Gamma (7 / 4))⁻¹ * s ^ (3 / 4 : ℝ)) 1 := by
    rw [caputoDeriv_def, caputoDeriv_def]
    refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    have hev : caputoDeriv (1 / 4 : ℝ) 0 (id : ℝ → ℝ) =ᶠ[𝓝 s]
        fun r : ℝ ↦ (Real.Gamma (7 / 4))⁻¹ * r ^ (3 / 4 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hs.1] with r hr
      exact hv_eq r (mem_Ioi.mp hr).le
    exact hev.deriv_eq
  have hrhs_eval :
      caputoDeriv (1 / 4 : ℝ) 0 (fun s : ℝ ↦ (Real.Gamma (7 / 4))⁻¹ * s ^ (3 / 4 : ℝ)) 1 =
        (Real.Gamma (3 / 2))⁻¹ := by
    have hsmul :
        caputoDeriv (1 / 4 : ℝ) 0
            ((Real.Gamma (7 / 4))⁻¹ • fun s : ℝ ↦ (s - 0) ^ (3 / 4 : ℝ)) 1 =
          (Real.Gamma (7 / 4))⁻¹ *
            caputoDeriv (1 / 4 : ℝ) 0 (fun s : ℝ ↦ (s - 0) ^ (3 / 4 : ℝ)) 1 := by
      rw [caputoDeriv_def, caputoDeriv_def]
      have hcongr : riemannLiouvilleIntegral (1 - 1 / 4) 0
            (deriv ((Real.Gamma (7 / 4))⁻¹ • fun s : ℝ ↦ (s - 0) ^ (3 / 4 : ℝ))) 1 =
          riemannLiouvilleIntegral (1 - 1 / 4) 0
            ((Real.Gamma (7 / 4))⁻¹ • deriv fun s : ℝ ↦ (s - 0) ^ (3 / 4 : ℝ)) 1 := by
        refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
        have hs0 : (s : ℝ) - 0 ≠ 0 := by linarith [hs.1]
        have hdiff : DifferentiableAt ℝ (fun x : ℝ ↦ (x - 0) ^ (3 / 4 : ℝ)) s :=
          (differentiableAt_id.sub_const 0).rpow_const (Or.inl hs0)
        exact deriv_const_smul _ hdiff
      rw [hcongr, riemannLiouvilleIntegral_const_smul, smul_eq_mul]
    rw [show (fun s : ℝ ↦ (Real.Gamma (7 / 4))⁻¹ * s ^ (3 / 4 : ℝ)) =
        ((Real.Gamma (7 / 4))⁻¹ • fun s : ℝ ↦ (s - 0) ^ (3 / 4 : ℝ)) from by
      ext s; simp, hsmul, caputoDeriv_sub_rpow (by norm_num) (by norm_num) zero_lt_one]
    simp only [sub_zero, Real.one_rpow, mul_one,
      show (3 / 4 : ℝ) + 1 = 7 / 4 by norm_num,
      show (7 / 4 : ℝ) - 1 / 4 = 3 / 2 by norm_num]
    have hG74 : Real.Gamma (7 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    field_simp [hG74]
  have hne : (Real.Gamma (3 / 2))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne'
  refine ⟨hlhs, hrhs_congr.trans hrhs_eval, by rw [hlhs, hrhs_congr, hrhs_eval], ?_⟩
  rw [hlhs]; exact hne

end SFORComposition

/-! ### 2. Continuous Weighted Fractional Coercivity Inequality -/

/-- Integrability of `(t - s) ^ (β - 1) * φ s` on `(0, t)` for `β > 0` and continuous `φ` on
`[0, t]`. -/
theorem integrableOn_rpow_mul_of_continuousOn {β t : ℝ} (hβ0 : 0 < β)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 t)) :
    IntegrableOn (fun s ↦ (t - s) ^ (β - 1) * φ s) (Ioo 0 t) := by
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
  refine IntegrableOn.congr_fun
    ((ContinuousOn.riemannLiouvilleIntegrable hβ0 hφ).const_mul (Real.Gamma β))
    (fun s _ ↦ ?_) measurableSet_Ioo
  rw [smul_eq_mul]; field_simp [hGβ.ne']

/-- Continuity on `[0, T]` of the Caputo fractional derivative of order `α < 1` of a `C¹([0, T], E)`
function. -/
theorem continuousOn_caputoDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α T : ℝ} (hα1 : α < 1) (hT : 0 < T)
    {h : ℝ → E} (hh : ContDiffOn ℝ 1 h (Icc 0 T)) :
    ContinuousOn (caputoDeriv α 0 h) (Icc 0 T) := by
  have hdh_cont : ContinuousOn (derivWithin h (Icc 0 T)) (Icc 0 T) :=
    hh.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  refine (continuousOn_riemannLiouvilleIntegral (by linarith : 0 < 1 - α)
    hT.le hdh_cont).congr fun s hs ↦ ?_
  rw [caputoDeriv_def]
  exact riemannLiouvilleIntegral_congr fun r hr ↦
    (derivWithin_of_mem_nhds (f := h) (Icc_mem_nhds hr.1 (hr.2.trans_le hs.2))).symm

section ContinuousCoercivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Pointwise Caputo inner-product coercivity for `C¹([0, T], H)` curves: for `0 < α < 1`
and `s ∈ [0, T)`, `⟪h s, caputoDeriv α 0 h s⟫_ℝ ≥ (1 / 2) * caputoDeriv α 0 (fun r ↦ ‖h r‖ ^ 2) s`.
-/
theorem caputoDeriv_norm_sq_le_two_mul_inner {α T s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {h : ℝ → H} (hh : ContDiffOn ℝ 1 h (Icc 0 T)) (hs : s ∈ Ico 0 T) :
    caputoDeriv α 0 (fun r ↦ ‖h r‖ ^ 2) s ≤ 2 * ⟪h s, caputoDeriv α 0 h s⟫ := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · simp [caputoDeriv_def]
  · have hT : 0 < T := hs_pos.trans hs.2
    have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
    have hdh_cont : ContinuousOn (derivWithin h (Icc 0 T)) (Icc 0 T) :=
      hh.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
    have hdh_eq : ∀ r ∈ Ioo 0 T, derivWithin h (Icc 0 T) r = deriv h r := fun r hr ↦
      derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)
    have hsub_s : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2.le
    have hint_dh : IntegrableOn (fun r ↦ ((s - r) ^ (-α) / Real.Gamma (1 - α)) • deriv h r)
        (Ioo 0 s) := by
      refine (ContinuousOn.riemannLiouvilleIntegrable (by linarith : 0 < 1 - α)
        (hdh_cont.mono hsub_s)).congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
      dsimp only
      rw [show (1 : ℝ) - α - 1 = -α by ring, hdh_eq r ⟨hr.1, hr.2.trans hs.2⟩]
    have hderiv_sq : ∀ r ∈ Ioo 0 s,
        deriv (fun x ↦ ‖h x‖ ^ 2) r = 2 * ⟪h r, deriv h r⟫ := fun r hr ↦ by
      have hr_mem : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans hs.2⟩
      have hd' : HasDerivAt h (derivWithin h (Icc 0 T) r) r :=
        ((hh.differentiableOn one_ne_zero r
          (Ioo_subset_Icc_self hr_mem)).hasDerivWithinAt).hasDerivAt
          (Icc_mem_nhds hr_mem.1 hr_mem.2)
      rw [hd'.norm_sq.deriv, real_inner_comm, hdh_eq r hr_mem, real_inner_comm]
    have hcap_h :
        ⟪h s, caputoDeriv α 0 h s⟫ =
          (Real.Gamma (1 - α))⁻¹ * ∫ r in Ioo 0 s, (s - r) ^ (-α) * ⟪h s, deriv h r⟫ := by
      rw [caputoDeriv_def, riemannLiouvilleIntegral_def]
      have hint' : IntegrableOn (fun r ↦ ((s - r) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv h r)
          (Ioo 0 s) := by simpa only [show (1 : ℝ) - α - 1 = -α by ring] using hint_dh
      have hcomm := (innerSL ℝ (h s)).integral_comp_comm hint'
      change (innerSL ℝ (h s))
          (∫ r in Ioo 0 s, ((s - r) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv h r) = _
      rw [← hcomm, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
      change (innerSL ℝ (h s)) (((s - r) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv h r) = _
      simp [show (1 : ℝ) - α - 1 = -α by ring, div_eq_mul_inv]; ring
    have hcap_sq :
        caputoDeriv α 0 (fun r ↦ ‖h r‖ ^ 2) s =
          (Real.Gamma (1 - α))⁻¹ *
            ∫ r in Ioo 0 s, (s - r) ^ (-α) * (2 * ⟪h r, deriv h r⟫) := by
      rw [caputoDeriv_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      rw [hderiv_sq r hr, smul_eq_mul, show (1 : ℝ) - α - 1 = -α by ring, div_eq_mul_inv]; ring
    let f : ℝ → ℝ := fun r ↦ (s - r) ^ (-α) * ⟪h s - h r, derivWithin h (Icc 0 T) r⟫
    have hint_rpow : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Icc 0 s) →
        IntegrableOn (fun r ↦ (s - r) ^ (-α) * φ r) (Ioo 0 s) := fun hφ ↦ by
      simpa only [show (1 : ℝ) - α - 1 = -α by ring] using
        integrableOn_rpow_mul_of_continuousOn (by linarith : 0 < 1 - α) hφ
    have hint_f : IntegrableOn f (Ioo 0 s) :=
      hint_rpow ((continuousOn_const.sub (hh.continuousOn.mono hsub_s)).inner
        (hdh_cont.mono hsub_s))
    have hint_eq :
        2 * ⟪h s, caputoDeriv α 0 h s⟫ - caputoDeriv α 0 (fun r ↦ ‖h r‖ ^ 2) s =
          (2 / Real.Gamma (1 - α)) * ∫ r in Ioo 0 s, f r := by
      rw [hcap_h, hcap_sq]
      have hint1 : IntegrableOn (fun r : ℝ ↦ (s - r) ^ (-α) * ⟪h s, deriv h r⟫) (Ioo 0 s) :=
        (hint_rpow (continuousOn_const.inner (hdh_cont.mono hsub_s))).congr_fun
          (fun r hr ↦ by dsimp only; rw [hdh_eq r ⟨hr.1, hr.2.trans hs.2⟩]) measurableSet_Ioo
      have hint2 :
          IntegrableOn (fun r : ℝ ↦ (s - r) ^ (-α) * (2 * ⟪h r, deriv h r⟫)) (Ioo 0 s) :=
        (hint_rpow ((continuousOn_const (c := (2 : ℝ))).mul ((hh.continuousOn.mono hsub_s).inner
          (hdh_cont.mono hsub_s)))).congr_fun
          (fun r hr ↦ by
            dsimp only [Pi.mul_apply]; rw [hdh_eq r ⟨hr.1, hr.2.trans hs.2⟩])
          measurableSet_Ioo
      have hcongr_diff :
          ∫ r in Ioo 0 s, f r =
            ∫ r in Ioo 0 s, ((s - r) ^ (-α) * ⟪h s, deriv h r⟫ -
              (1 / 2 : ℝ) * ((s - r) ^ (-α) * (2 * ⟪h r, deriv h r⟫))) :=
        setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
          dsimp only [f]; rw [hdh_eq r ⟨hr.1, hr.2.trans hs.2⟩, inner_sub_left]; ring
      rw [hcongr_diff, integral_sub hint1 (hint2.const_mul (1 / 2 : ℝ)), integral_const_mul]; ring
    have hibp_bound : ∀ ε ∈ Ioo 0 s,
        -(1 / 2 : ℝ) * (ε ^ (-α) * ‖h s - h (s - ε)‖ ^ 2) ≤ ∫ r in (0 : ℝ)..(s - ε), f r := by
      intro ε hε
      let F : ℝ → ℝ := fun r ↦ (s - r) ^ (-α) * ‖h s - h r‖ ^ 2
      let g1 : ℝ → ℝ := fun r ↦ α * (s - r) ^ (-α - 1) * ‖h s - h r‖ ^ 2
      let F' : ℝ → ℝ := fun r ↦ g1 r - 2 * f r
      have hsub_sε : Icc 0 (s - ε) ⊆ Icc 0 T := Icc_subset_Icc_right (by linarith [hε.1, hs.2])
      have hdiff_cont : ContinuousOn (fun r ↦ h s - h r) (Icc 0 (s - ε)) :=
        continuousOn_const.sub (hh.continuousOn.mono hsub_sε)
      have hnsq_cont : ContinuousOn (fun r ↦ ‖h s - h r‖ ^ 2) (Icc 0 (s - ε)) :=
        hdiff_cont.norm.pow 2
      have hrpow_cont : ∀ p : ℝ, ContinuousOn (fun r : ℝ ↦ (s - r) ^ p) (Icc 0 (s - ε)) := fun p ↦
        (continuousOn_const.sub continuousOn_id).rpow_const fun r hr ↦
          Or.inl (by dsimp; linarith [hr.2, hε.1])
      have hF_cont : ContinuousOn F (Icc 0 (s - ε)) := (hrpow_cont (-α)).mul hnsq_cont
      have hg1_cont : ContinuousOn g1 (Icc 0 (s - ε)) :=
        (continuousOn_const.mul (hrpow_cont (-α - 1))).mul hnsq_cont
      have hf_cont : ContinuousOn f (Icc 0 (s - ε)) :=
        (hrpow_cont (-α)).mul (hdiff_cont.inner (hdh_cont.mono hsub_sε))
      have hF_deriv : ∀ r ∈ Ioo 0 (s - ε), HasDerivWithinAt F (F' r) (Ioi r) r := by
        intro r hr
        have hsr : 0 < s - r := by linarith [hr.2, hε.1]
        have hr_mem : r ∈ Ioo 0 T := ⟨hr.1, by linarith [hr.2, hε.1, hs.2]⟩
        have hd_pow : HasDerivAt (fun x : ℝ ↦ (s - x) ^ (-α)) (α * (s - r) ^ (-α - 1)) r :=
          (((hasDerivAt_const r s).sub (hasDerivAt_id' r)).rpow_const
            (p := -α) (Or.inl hsr.ne')).congr_deriv (by dsimp; ring)
        have hd_h : HasDerivAt h (derivWithin h (Icc 0 T) r) r :=
          ((hh.differentiableOn one_ne_zero r
            (Ioo_subset_Icc_self hr_mem)).hasDerivWithinAt).hasDerivAt
            (Icc_mem_nhds hr_mem.1 hr_mem.2)
        have hd_norm : HasDerivAt (fun x ↦ ‖h s - h x‖ ^ 2)
            (-2 * ⟪h s - h r, derivWithin h (Icc 0 T) r⟫) r := by
          have hd_diff : HasDerivAt (fun x ↦ h s - h x) (-derivWithin h (Icc 0 T) r) r :=
            ((hasDerivAt_const r (h s)).sub hd_h).congr_deriv (by ring_nf; simp)
          simpa [real_inner_comm, inner_neg_right, mul_neg] using hd_diff.norm_sq
        exact (hd_pow.mul hd_norm).hasDerivWithinAt.congr_deriv (by dsimp only [F', g1, f]; ring)
      have hsε_nn : (0 : ℝ) ≤ s - ε := by linarith [hε.2]
      have h1 : IntervalIntegrable g1 volume 0 (s - ε) :=
        ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hsε_nn]; exact hg1_cont)
      have h2 : IntervalIntegrable f volume 0 (s - ε) :=
        ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hsε_nn]; exact hf_cont)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hsε_nn hF_cont
        hF_deriv (h1.sub (h2.const_mul 2))
      have hF'_eq : ∫ r in (0 : ℝ)..(s - ε), F' r =
          (∫ r in (0 : ℝ)..(s - ε), g1 r) - 2 * ∫ r in (0 : ℝ)..(s - ε), f r := by
        rw [intervalIntegral.integral_sub h1 (h2.const_mul 2), intervalIntegral.integral_const_mul]
      have hpos1 : 0 ≤ ∫ r in (0 : ℝ)..(s - ε), g1 r :=
        intervalIntegral.integral_nonneg hsε_nn fun r hr ↦
          mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg (by linarith [hr.2, hε.1]) _))
            (sq_nonneg _)
      have hpos2 : 0 ≤ F 0 :=
        mul_nonneg (Real.rpow_nonneg (by linarith [hs_pos]) _) (sq_nonneg _)
      have hFsε : F (s - ε) = ε ^ (-α) * ‖h s - h (s - ε)‖ ^ 2 := by
        dsimp only [F]; rw [sub_sub_cancel]
      linarith
    have hI_nonneg : 0 ≤ ∫ r in Ioo 0 s, f r := by
      have hint_iv : IntervalIntegrable f volume 0 s :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hs_pos.le).mpr hint_f
      have hlim_int : Tendsto (fun ε : ℝ ↦ ∫ r in (0 : ℝ)..(s - ε), f r)
          (𝓝[>] (0 : ℝ)) (𝓝 (∫ r in Ioo 0 s, f r)) := by
        have hcont_prim : ContinuousOn (fun y ↦ ∫ r in (0 : ℝ)..y, f r) (Icc 0 s) := by
          simpa only [uIcc_of_le hs_pos.le] using
            intervalIntegral.continuousOn_primitive_interval' hint_iv (by simp [hs_pos.le])
        have hsub : Tendsto (fun ε : ℝ ↦ s - ε) (𝓝[>] (0 : ℝ)) (𝓝[Icc 0 s] s) := by
          rw [tendsto_nhdsWithin_iff]
          have hsub0 : Tendsto (fun ε : ℝ ↦ s - ε) (𝓝 (0 : ℝ)) (𝓝 s) := by
            simpa [sub_zero] using (tendsto_const_nhds (x := s)).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
          refine ⟨hsub0.mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [Ioo_mem_nhdsGT hs_pos] with ε hε
          exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
        simpa only [Function.comp_def, intervalIntegral.integral_of_le hs_pos.le,
          integral_Ioc_eq_integral_Ioo] using ((hcont_prim s ⟨hs_pos.le, le_rfl⟩).tendsto).comp hsub
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hdh_cont
      have hlim_bd : Tendsto (fun ε : ℝ ↦ -(1 / 2 : ℝ) * (ε ^ (-α) * ‖h s - h (s - ε)‖ ^ 2))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hzero : Tendsto (fun ε : ℝ ↦ -(1 / 2 : ℝ) * (M ^ 2 * ε ^ (2 - α)))
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hrpow : Tendsto (fun ε : ℝ ↦ ε ^ (2 - α)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have h0 := (Real.continuous_rpow_const (by linarith : 0 ≤ 2 - α)).tendsto 0
            rw [Real.zero_rpow (by linarith)] at h0
            exact h0.mono_left nhdsWithin_le_nhds
          simpa using (hrpow.const_mul (M ^ 2)).const_mul (-(1 / 2 : ℝ))
        have hnonpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            -(1 / 2 : ℝ) * (ε ^ (-α) * ‖h s - h (s - ε)‖ ^ 2) ≤ 0 := by
          filter_upwards [Ioo_mem_nhdsGT hs_pos] with ε hε
          linarith [mul_nonneg (Real.rpow_nonneg hε.1.le (-α)) (sq_nonneg ‖h s - h (s - ε)‖)]
        have hle_zero : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            -(1 / 2 : ℝ) * (M ^ 2 * ε ^ (2 - α)) ≤
              -(1 / 2 : ℝ) * (ε ^ (-α) * ‖h s - h (s - ε)‖ ^ 2) := by
          filter_upwards [Ioo_mem_nhdsGT hs_pos] with ε hε
          have hmvt : ‖h s - h (s - ε)‖ ≤ M * ‖s - (s - ε)‖ :=
            Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := h)
              (f' := derivWithin h (Icc 0 T))
              (fun x hx ↦ (hh.differentiableOn one_ne_zero x hx).hasDerivWithinAt)
              (fun x hx ↦ hM x hx) (convex_Icc 0 T)
              ⟨by linarith [hε.2], by linarith [hε.1, hs.2]⟩ ⟨hs_pos.le, hs.2.le⟩
          have hnorm_le : ‖h s - h (s - ε)‖ ≤ M * ε := by
            simpa only [sub_sub_cancel, Real.norm_eq_abs, abs_of_pos hε.1] using hmvt
          have hsq_le : ‖h s - h (s - ε)‖ ^ 2 ≤ (M * ε) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
          have hrpow_eq : ε ^ (-α) * (M * ε) ^ 2 = M ^ 2 * ε ^ (2 - α) := by
            calc ε ^ (-α) * (M * ε) ^ 2 = M ^ 2 * (ε ^ (-α) * ε ^ (2 : ℝ)) := by
                  rw [Real.rpow_two]; ring
              _ = M ^ 2 * ε ^ (2 - α) := by
                  rw [← Real.rpow_add hε.1, show -α + 2 = 2 - α by ring]
          have hle1 := (mul_le_mul_of_nonneg_left hsq_le (Real.rpow_nonneg hε.1.le _)).trans_eq
            hrpow_eq
          linarith
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero tendsto_const_nhds hle_zero hnonpos
      exact le_of_tendsto_of_tendsto hlim_bd hlim_int
        (by filter_upwards [Ioo_mem_nhdsGT hs_pos] with ε hε; exact hibp_bound ε hε)
    rw [← sub_nonneg, hint_eq]
    exact mul_nonneg (div_nonneg (by norm_num) hG1α.le) hI_nonneg

omit [CompleteSpace H] in
private lemma integrableOn_inner_deriv_of_ftc {T : ℝ}
    {h h' : ℝ → H} (hh_cont : ContinuousOn h (Icc 0 T)) (hh' : IntegrableOn h' (Ioo 0 T)) :
    IntegrableOn (fun r ↦ 2 * ⟪h r, h' r⟫) (Ioo 0 T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh_cont
  have h_meas : AEStronglyMeasurable (fun r ↦ 2 * ⟪h r, h' r⟫) (volume.restrict (Ioo 0 T)) :=
    (continuous_const.mul continuous_inner).comp_aestronglyMeasurable
      (((hh_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).prodMk
        hh'.aestronglyMeasurable)
  refine ((hh'.norm).const_mul (2 * M)).mono' h_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hle : |⟪h r, h' r⟫| ≤ M * ‖h' r‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hM r (Ioo_subset_Icc_self hr)) (norm_nonneg _))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
  linarith

private lemma ae_hasDerivAt_of_ftc {T : ℝ} (hT : 0 < T) {h h' : ℝ → H}
    (hh' : IntegrableOn h' (Ioo 0 T))
    (hftc : ∀ x ∈ Icc 0 T, h x - h 0 = ∫ r in (0 : ℝ)..x, h' r) :
    ∀ᵐ r ∂volume, r ∈ uIoc 0 T → HasDerivAt h (h' r) r := by
  have hint_T : IntervalIntegrable h' volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hh'
  have hne : ∀ᵐ r : ℝ ∂volume, r ≠ T := mem_ae_iff.mpr (by simp)
  filter_upwards [hint_T.ae_hasDerivAt_integral, hne] with r hr hrT hmem
  rw [uIoc_of_le hT.le] at hmem
  have hr_oo : r ∈ Ioo 0 T := ⟨hmem.1, lt_of_le_of_ne hmem.2 hrT⟩
  have hprim : HasDerivAt (fun x ↦ h 0 + ∫ y in (0 : ℝ)..x, h' y) (h' r) r :=
    (hr (by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self hr_oo)
      0 (by rw [uIcc_of_le hT.le]; exact left_mem_Icc.mpr hT.le)).const_add (h 0)
  refine hprim.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hr_oo.1 hr_oo.2] with x hx
  exact sub_eq_iff_eq_add'.mp (hftc x hx)

private lemma ae_caputoDeriv_norm_sq_le_two_mul_inner_of_ftc {α T t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht_pos : 0 < t) (htT : t ≤ T)
    {h h' : ℝ → H} (hh_cont : ContinuousOn h (Icc 0 T))
    (hh_ac : AbsolutelyContinuousOnInterval h 0 T) (hh' : IntegrableOn h' (Ioo 0 T))
    (hh_deriv_ae : ∀ᵐ r ∂volume, r ∈ uIoc 0 T → HasDerivAt h (h' r) r) :
    ∀ᵐ s ∂(volume.restrict (Ioo 0 t)),
      caputoDeriv α 0 (fun r ↦ ‖h r‖ ^ 2) s ≤ 2 * ⟪h s, caputoDeriv α 0 h s⟫ := by
  have hT : 0 < T := ht_pos.trans_le htT
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hh_deriv_Ioo : ∀ᵐ r ∂(volume.restrict (Ioo 0 T)), HasDerivAt h (h' r) r := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hh_deriv_ae] with r hr hr_mem
    rw [uIoc_of_le hT.le] at hr
    exact hr (Ioo_subset_Ioc_self hr_mem)
  have hint_dh : IntegrableOn (deriv h) (Ioo 0 t) := by
    refine Integrable.congr (hh'.mono_set (Ioo_subset_Ioo_right htT)) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right htT) hh_deriv_Ioo]
      with r hr
    exact hr.deriv.symm
  have hint_sq : IntegrableOn (deriv (fun r ↦ ‖h r‖ ^ 2)) (Ioo 0 t) := by
    have h2 := (integrableOn_inner_deriv_of_ftc hh_cont hh').mono_set (Ioo_subset_Ioo_right htT)
    refine Integrable.congr h2 ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right htT) hh_deriv_Ioo]
      with r hr
    exact hr.norm_sq.deriv.symm
  have hrl_h :=
    ae_riemannLiouvilleIntegrable_of_integrableOn (by linarith : 0 < 1 - α) ht_pos hint_dh
  have hrl_sq :=
    ae_riemannLiouvilleIntegrable_of_integrableOn (by linarith : 0 < 1 - α) ht_pos hint_sq
  have hh_deriv_Iot : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), HasDerivAt h (h' s) s :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right htT) hh_deriv_Ioo
  filter_upwards [hh_deriv_Iot, hrl_h, hrl_sq, ae_restrict_mem measurableSet_Ioo]
    with s hs_deriv hs_rl_h hs_rl_sq hs
  have hs_pos : 0 < s := hs.1
  have hsT : s < T := hs.2.trans_le htT
  have hderiv_s : ∀ᵐ r ∂(volume.restrict (Ioo 0 s)), HasDerivAt h (h' r) r :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hsT.le) hh_deriv_Ioo
  have hrl_h' : IntegrableOn (fun r ↦ ((s - r) ^ (-α) / Real.Gamma (1 - α)) • h' r) (Ioo 0 s) := by
    rw [riemannLiouvilleIntegrable_iff] at hs_rl_h
    refine Integrable.congr hs_rl_h ?_
    filter_upwards [hderiv_s] with r hr
    rw [show (1 : ℝ) - α - 1 = -α by ring, hr.deriv]
  have hint_pow_h' : IntegrableOn (fun r ↦ (s - r) ^ (-α) • h' r) (Ioo 0 s) := by
    refine IntegrableOn.congr_fun (hrl_h'.smul (Real.Gamma (1 - α)))
      (fun r _ ↦ ?_) measurableSet_Ioo
    change Real.Gamma (1 - α) • (((s - r) ^ (-α) / Real.Gamma (1 - α)) • h' r) = _
    rw [smul_smul, mul_div_cancel₀ _ hG1α.ne']
  have hint_inner_s : IntegrableOn (fun r ↦ (s - r) ^ (-α) * ⟪h s, h' r⟫) (Ioo 0 s) := by
    have hcomp := (innerSL ℝ (h s)).integrable_comp hint_pow_h'
    refine IntegrableOn.congr_fun hcomp (fun r _ ↦ ?_) measurableSet_Ioo
    change ⟪h s, (s - r) ^ (-α) • h' r⟫ = _
    rw [real_inner_smul_right]
  have hint_sq_s : IntegrableOn (fun r ↦ (s - r) ^ (-α) * (2 * ⟪h r, h' r⟫)) (Ioo 0 s) := by
    rw [riemannLiouvilleIntegrable_iff] at hs_rl_sq
    refine Integrable.congr (hs_rl_sq.const_mul (Real.Gamma (1 - α))) ?_
    filter_upwards [hderiv_s] with r hr
    change Real.Gamma (1 - α) * (((s - r) ^ (1 - α - 1) / Real.Gamma (1 - α)) •
      deriv (fun x ↦ ‖h x‖ ^ 2) r) = _
    rw [smul_eq_mul, show (1 : ℝ) - α - 1 = -α by ring, hr.norm_sq.deriv]
    field_simp [hG1α.ne']
  let f : ℝ → ℝ := fun r ↦ (s - r) ^ (-α) * ⟪h s - h r, h' r⟫
  have hint_f : IntegrableOn f (Ioo 0 s) := by
    refine IntegrableOn.congr_fun (hint_inner_s.sub (hint_sq_s.const_mul (1 / 2 : ℝ)))
      (fun r _ ↦ ?_) measurableSet_Ioo
    dsimp only [f, Pi.sub_apply]
    rw [inner_sub_left]; ring
  have hcap_h :
      ⟪h s, caputoDeriv α 0 h s⟫ =
        (Real.Gamma (1 - α))⁻¹ * ∫ r in Ioo 0 s, (s - r) ^ (-α) * ⟪h s, h' r⟫ := by
    rw [caputoDeriv_def, riemannLiouvilleIntegral_def]
    rw [riemannLiouvilleIntegrable_iff] at hs_rl_h
    have hcomm := (innerSL ℝ (h s)).integral_comp_comm hs_rl_h
    change (innerSL ℝ (h s))
        (∫ r in Ioo 0 s, ((s - r) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv h r) = _
    rw [← hcomm, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hderiv_s] with r hr
    change ⟪h s, ((s - r) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv h r⟫ = _
    rw [hr.deriv, real_inner_smul_right, show (1 : ℝ) - α - 1 = -α by ring, div_eq_mul_inv]
    ring
  have hcap_sq :
      caputoDeriv α 0 (fun r ↦ ‖h r‖ ^ 2) s =
        (Real.Gamma (1 - α))⁻¹ * ∫ r in Ioo 0 s, (s - r) ^ (-α) * (2 * ⟪h r, h' r⟫) := by
    rw [caputoDeriv_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hderiv_s] with r hr
    rw [hr.norm_sq.deriv, smul_eq_mul, show (1 : ℝ) - α - 1 = -α by ring, div_eq_mul_inv]
    ring
  have hint_eq :
      2 * ⟪h s, caputoDeriv α 0 h s⟫ - caputoDeriv α 0 (fun r ↦ ‖h r‖ ^ 2) s =
        (2 / Real.Gamma (1 - α)) * ∫ r in Ioo 0 s, f r := by
    rw [hcap_h, hcap_sq]
    have hcongr_diff :
        ∫ r in Ioo 0 s, f r =
          ∫ r in Ioo 0 s, ((s - r) ^ (-α) * ⟪h s, h' r⟫ -
            (1 / 2 : ℝ) * ((s - r) ^ (-α) * (2 * ⟪h r, h' r⟫))) :=
      setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
        dsimp only [f]; rw [inner_sub_left]; ring
    rw [hcongr_diff, integral_sub hint_inner_s (hint_sq_s.const_mul (1 / 2 : ℝ)),
      integral_const_mul]
    ring
  have hibp_bound : ∀ ε ∈ Ioo 0 s,
      -(1 / 2 : ℝ) * (ε ^ (-α) * ‖h s - h (s - ε)‖ ^ 2) ≤ ∫ r in (0 : ℝ)..(s - ε), f r := by
    intro ε hε
    let k : ℝ → ℝ := fun r ↦ (s - r) ^ (-α)
    let v : ℝ → ℝ := fun r ↦ ‖h s - h r‖ ^ 2
    let g1 : ℝ → ℝ := fun r ↦ α * (s - r) ^ (-α - 1) * ‖h s - h r‖ ^ 2
    have hsε_nn : 0 ≤ s - ε := by linarith [hε.2]
    have hsub_sε : uIcc 0 (s - ε) ⊆ uIcc 0 T := by
      rw [uIcc_of_le hsε_nn, uIcc_of_le hT.le]
      exact Icc_subset_Icc_right (by linarith [hε.1, hsT])
    have hk_cont : ContinuousOn k (uIcc 0 (s - ε)) := by
      rw [uIcc_of_le hsε_nn]
      exact (continuousOn_const.sub continuousOn_id).rpow_const fun r hr ↦
        Or.inl (by dsimp; linarith [hr.2, hε.1])
    have hk'_cont : ContinuousOn (fun r : ℝ ↦ α * (s - r) ^ (-α - 1)) (uIcc 0 (s - ε)) := by
      rw [uIcc_of_le hsε_nn]
      exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun r hr ↦
        Or.inl (by dsimp; linarith [hr.2, hε.1]))
    have hk_ac : AbsolutelyContinuousOnInterval k 0 (s - ε) := by
      refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅)
        hk_cont countable_empty ?_ hk'_cont.intervalIntegrable
      intro r hr
      have hr2 : r < s - ε := (max_eq_right hsε_nn).symm ▸ hr.1.2
      have hsr : 0 < s - r := by linarith [hε.1]
      exact (((hasDerivAt_const r s).sub (hasDerivAt_id' r)).rpow_const
        (p := -α) (Or.inl hsr.ne')).congr_deriv (by dsimp; ring)
    have hv_ac : AbsolutelyContinuousOnInterval v 0 (s - ε) := by
      have hdiff_ac : AbsolutelyContinuousOnInterval (fun r ↦ h s - h r) 0 (s - ε) :=
        ((LipschitzWith.const (h s)).lipschitzOnWith.absolutelyContinuousOnInterval).sub
          (hh_ac.mono hsub_sε)
      exact hdiff_ac.comp_of_contDiffAt fun _ _ ↦ (contDiff_norm_sq (𝕜 := ℝ)).contDiffAt
    have hibp := hk_ac.integral_deriv_mul_eq_sub hv_ac
    have hkv_eq1 : ∫ r in (0 : ℝ)..(s - ε), deriv k r * v r = ∫ r in (0 : ℝ)..(s - ε), g1 r := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne0 : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := mem_ae_iff.mpr (by simp)
      have hne_sε : ∀ᵐ r : ℝ ∂volume, r ≠ s - ε := mem_ae_iff.mpr (by simp)
      filter_upwards [hne0, hne_sε] with r _ _ hr_mem
      rw [uIoc_of_le hsε_nn] at hr_mem
      have hsr : 0 < s - r := by linarith [hr_mem.2, hε.1]
      have hd_k : HasDerivAt k (α * (s - r) ^ (-α - 1)) r :=
        (((hasDerivAt_const r s).sub (hasDerivAt_id' r)).rpow_const
          (p := -α) (Or.inl hsr.ne')).congr_deriv (by dsimp; ring)
      rw [hd_k.deriv]
    have hkv_eq2 : ∫ r in (0 : ℝ)..(s - ε), k r * deriv v r =
        -2 * ∫ r in (0 : ℝ)..(s - ε), f r := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      have hne_sε : ∀ᵐ r : ℝ ∂volume, r ≠ s - ε := mem_ae_iff.mpr (by simp)
      filter_upwards [hh_deriv_ae, hne_sε] with r hr _ hr_mem
      have hr_T : r ∈ uIoc 0 T := by
        rw [uIoc_of_le hsε_nn] at hr_mem
        rw [uIoc_of_le hT.le]
        exact ⟨hr_mem.1, hr_mem.2.trans (by linarith [hε.1, hsT])⟩
      have hd_v : HasDerivAt v (-2 * ⟪h s - h r, h' r⟫) r := by
        have hd_diff : HasDerivAt (fun x ↦ h s - h x) (-h' r) r :=
          ((hasDerivAt_const r (h s)).sub (hr hr_T)).congr_deriv (zero_sub _)
        simpa [real_inner_comm, inner_neg_right, mul_neg] using hd_diff.norm_sq
      rw [hd_v.deriv]; dsimp only [k, f]; ring
    have hg1_int : IntervalIntegrable (fun r ↦ deriv k r * v r) volume 0 (s - ε) :=
      hk_ac.intervalIntegrable_deriv.mul_continuousOn hv_ac.continuousOn
    have hkv_int : IntervalIntegrable (fun r ↦ k r * deriv v r) volume 0 (s - ε) :=
      hv_ac.intervalIntegrable_deriv.continuousOn_mul hk_ac.continuousOn
    rw [intervalIntegral.integral_add hg1_int hkv_int, hkv_eq1, hkv_eq2] at hibp
    have hpos1 : 0 ≤ ∫ r in (0 : ℝ)..(s - ε), g1 r :=
      intervalIntegral.integral_nonneg hsε_nn fun r hr ↦
        mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg (by linarith [hr.2, hε.1]) _))
          (sq_nonneg _)
    have hpos2 : 0 ≤ k 0 * v 0 :=
      mul_nonneg (Real.rpow_nonneg (by linarith [hs_pos]) _) (sq_nonneg _)
    have hksε : k (s - ε) * v (s - ε) = ε ^ (-α) * ‖h s - h (s - ε)‖ ^ 2 := by
      dsimp only [k, v]; rw [sub_sub_cancel]
    linarith
  have hI_nonneg : 0 ≤ ∫ r in Ioo 0 s, f r := by
    have hint_iv : IntervalIntegrable f volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hs_pos.le).mpr hint_f
    have hlim_int : Tendsto (fun ε : ℝ ↦ ∫ r in (0 : ℝ)..(s - ε), f r)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ r in Ioo 0 s, f r)) := by
      have hcont_prim : ContinuousOn (fun y ↦ ∫ r in (0 : ℝ)..y, f r) (Icc 0 s) := by
        simpa only [uIcc_of_le hs_pos.le] using
          intervalIntegral.continuousOn_primitive_interval' hint_iv (by simp [hs_pos.le])
      have hsub : Tendsto (fun ε : ℝ ↦ s - ε) (𝓝[>] (0 : ℝ)) (𝓝[Icc 0 s] s) := by
        rw [tendsto_nhdsWithin_iff]
        have hsub0 : Tendsto (fun ε : ℝ ↦ s - ε) (𝓝 (0 : ℝ)) (𝓝 s) := by
          simpa [sub_zero] using (tendsto_const_nhds (x := s)).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
        refine ⟨hsub0.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT hs_pos] with ε hε
        exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
      simpa only [Function.comp_def, intervalIntegral.integral_of_le hs_pos.le,
        integral_Ioc_eq_integral_Ioo] using ((hcont_prim s ⟨hs_pos.le, le_rfl⟩).tendsto).comp hsub
    have hlim_bd : Tendsto (fun ε : ℝ ↦ -(1 / 2 : ℝ) * (ε ^ (-α) * ‖h s - h (s - ε)‖ ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hneg : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[>] (0 : ℝ)) (𝓝[<] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds), ?_⟩
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact neg_lt_zero.mpr hε
      have hslope : Tendsto (fun ε : ℝ ↦ (-ε)⁻¹ • (h (s + (-ε)) - h s)) (𝓝[>] (0 : ℝ))
          (𝓝 (h' s)) :=
        hs_deriv.tendsto_slope_zero_left.comp hneg
      have hslope_sq : Tendsto (fun ε : ℝ ↦ ‖(-ε)⁻¹ • (h (s + (-ε)) - h s)‖ ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 (‖h' s‖ ^ 2)) :=
        ((continuous_norm.pow 2).tendsto _).comp hslope
      have hrpow : Tendsto (fun ε : ℝ ↦ ε ^ (2 - α)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h0 := (Real.continuous_rpow_const (by linarith : 0 ≤ 2 - α)).tendsto 0
        rw [Real.zero_rpow (by linarith)] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      have hprod : Tendsto (fun ε : ℝ ↦ -(1 / 2 : ℝ) *
            (ε ^ (2 - α) * ‖(-ε)⁻¹ • (h (s + (-ε)) - h s)‖ ^ 2))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (hrpow.mul hslope_sq).const_mul (-(1 / 2 : ℝ))
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      calc -(1 / 2 : ℝ) * (ε ^ (2 - α) * ‖(-ε)⁻¹ • (h (s + (-ε)) - h s)‖ ^ 2)
          = -(1 / 2 : ℝ) * (ε ^ (2 - α) * (ε ^ (-2 : ℝ) * ‖h s - h (s - ε)‖ ^ 2)) := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_neg, abs_of_pos hε, mul_pow,
              ← Real.rpow_two (ε⁻¹), Real.inv_rpow hε.le, ← Real.rpow_neg hε.le,
              show s + (-ε) = s - ε by ring, norm_sub_rev]
        _ = -(1 / 2 : ℝ) * (ε ^ (-α) * ‖h s - h (s - ε)‖ ^ 2) := by
            rw [← mul_assoc (ε ^ (2 - α)), ← Real.rpow_add hε,
              show (2 - α) + -(2 : ℝ) = -α by ring]
    exact le_of_tendsto_of_tendsto hlim_bd hlim_int
      (by filter_upwards [Ioo_mem_nhdsGT hs_pos] with ε hε; exact hibp_bound ε hε)
  rw [← sub_nonneg, hint_eq]
  exact mul_nonneg (div_nonneg (by norm_num) hG1α.le) hI_nonneg

/-- **Weighted fractional energy coercivity in a real Hilbert space** for $W^{1,1}(0, T; H)$
functions (`IntegrableOn h' (Ioo 0 T)` and `h x - h 0 = ∫ r in 0..x, h' r` on `[0, T]`):
for `0 < α < 1` and `t ∈ [0, T]`,
$$\frac{2}{\Gamma(\alpha)} \int_{(0, t)} (t - s)^{\alpha - 1} \langle h(s),
  ({}^C D_{0^+}^\alpha h)(s) \rangle\,\mathrm{d}s \ge \|h(t)\|^2 - \|h(0)\|^2.$$ -/
theorem fractional_weighted_coercivity_hilbert {α T t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {h h' : ℝ → H} (hh' : IntegrableOn h' (Ioo 0 T))
    (hftc : ∀ x ∈ Icc 0 T, h x - h 0 = ∫ r in (0 : ℝ)..x, h' r)
    (ht : t ∈ Icc 0 T) :
    ‖h t‖ ^ 2 - ‖h 0‖ ^ 2 ≤
      (2 / Real.Gamma α) *
        ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * ⟪h s, caputoDeriv α 0 h s⟫ := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  · have hT : 0 < T := ht_pos.trans_le ht.2
    have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
    have hint_T : IntervalIntegrable h' volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hh'
    have hh_cont : ContinuousOn h (Icc 0 T) := by
      have hprim : ContinuousOn (fun x ↦ h 0 + ∫ r in (0 : ℝ)..x, h' r) (Icc 0 T) :=
        continuousOn_const.add
          (by simpa only [uIcc_of_le hT.le] using
            intervalIntegral.continuousOn_primitive_interval' hint_T (by simp [hT.le]))
      exact hprim.congr fun x hx ↦ sub_eq_iff_eq_add'.mp (hftc x hx)
    have hh_ac : AbsolutelyContinuousOnInterval h 0 T := by
      have hprim_ac :
          AbsolutelyContinuousOnInterval (fun x ↦ h 0 + ∫ r in (0 : ℝ)..x, h' r) 0 T :=
        (LipschitzWith.const (h 0)).lipschitzOnWith.absolutelyContinuousOnInterval.add
          (hint_T.absolutelyContinuousOnInterval_intervalIntegral'
            (by rw [uIcc_of_le hT.le]; exact left_mem_Icc.mpr hT.le))
      refine hprim_ac.congr fun x hx ↦ ?_
      rw [uIcc_of_le hT.le] at hx
      exact (sub_eq_iff_eq_add'.mp (hftc x hx)).symm
    have hh_deriv_ae := ae_hasDerivAt_of_ftc hT hh' hftc
    have hh_deriv_Ioo : ∀ᵐ r ∂(volume.restrict (Ioo 0 T)), HasDerivAt h (h' r) r := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hh_deriv_ae] with r hr hr_mem
      rw [uIoc_of_le hT.le] at hr
      exact hr (Ioo_subset_Ioc_self hr_mem)
    have hint_dh : IntegrableOn (deriv h) (Ioo 0 t) := by
      refine Integrable.congr (hh'.mono_set (Ioo_subset_Ioo_right ht.2)) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hh_deriv_Ioo]
        with r hr
      exact hr.deriv.symm
    have hint_2inner : IntegrableOn (fun r ↦ 2 * ⟪h r, h' r⟫) (Ioo 0 T) :=
      integrableOn_inner_deriv_of_ftc hh_cont hh'
    have hint_sq : IntegrableOn (deriv (fun r ↦ ‖h r‖ ^ 2)) (Ioo 0 t) := by
      refine Integrable.congr (hint_2inner.mono_set (Ioo_subset_Ioo_right ht.2)) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hh_deriv_Ioo]
        with r hr
      exact hr.norm_sq.deriv.symm
    have hceil : Nat.ceil α = 1 :=
      (Nat.ceil_eq_iff (by norm_num : (1 : ℕ) ≠ 0)).mpr
        ⟨by norm_num; exact hα0, by norm_num; exact hα1.le⟩
    have hnorm_ftc : ‖h t‖ ^ 2 - ‖h 0‖ ^ 2 = ∫ r in (0 : ℝ)..t, 2 * ⟪h r, h' r⟫ := by
      have hsub : uIcc 0 t ⊆ uIcc 0 T := by
        rw [uIcc_of_le ht.1, uIcc_of_le hT.le]
        exact Icc_subset_Icc_right ht.2
      have hderiv_sub : ∀ᵐ r ∂volume, r ∈ uIoc 0 t → HasDerivAt h (h' r) r := by
        filter_upwards [hh_deriv_ae] with r hr hr_mem
        rw [uIoc_of_le ht.1] at hr_mem
        rw [uIoc_of_le hT.le] at hr
        exact hr ⟨hr_mem.1, hr_mem.2.trans ht.2⟩
      have h_eq := (hh_ac.mono hsub).integral_fderiv_apply_eq_sub hderiv_sub
        (contDiff_norm_sq (𝕜 := ℝ) (n := 1))
      rw [← h_eq]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [(hasStrictFDerivAt_norm_sq (h r)).hasFDerivAt.fderiv]
      simp
    have hinv : riemannLiouvilleIntegral α 0 (caputoDeriv α 0 (fun r ↦ ‖h r‖ ^ 2)) t =
        ‖h t‖ ^ 2 - ‖h 0‖ ^ 2 := by
      have hfg : ∀ᵐ r ∂(volume.restrict (Ioo 0 t)),
          iteratedDeriv (Nat.ceil α) (fun x ↦ ‖h x‖ ^ 2) r = 2 * ⟪h r, h' r⟫ := by
        filter_upwards
          [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hh_deriv_Ioo]
          with r hr
        rw [hceil, iteratedDeriv_one]
        exact hr.norm_sq.deriv
      have htaylor : ‖h t‖ ^ 2 =
          (∑ k ∈ Finset.range (Nat.ceil α),
            ((t - 0) ^ k / (k.factorial : ℝ)) • (fun _ : ℕ ↦ ‖h 0‖ ^ 2) k) +
            riemannLiouvilleIntegral (Nat.ceil α : ℝ) 0 (fun r ↦ 2 * ⟪h r, h' r⟫) t := by
        rw [hceil, Nat.cast_one, Finset.range_one, Finset.sum_singleton, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, one_smul, riemannLiouvilleIntegral_one,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1, ← hnorm_ftc]
        ring
      have h_ceil := riemannLiouvilleIntegral_caputoDerivCeil_of_taylor_remainder
        (f := fun x ↦ ‖h x‖ ^ 2) (g := fun r ↦ 2 * ⟪h r, h' r⟫) (c := fun _ ↦ ‖h 0‖ ^ 2)
        hα0 ht.1 (hint_2inner.mono_set (Ioo_subset_Ioo_right ht.2)) hfg htaylor
      rw [hceil, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, one_smul] at h_ceil
      refine (riemannLiouvilleIntegral_congr fun s _ ↦ ?_).trans h_ceil
      exact (caputoDerivCeil_eq_caputoDeriv hα0 hα1).symm
    have hrl_lhs : RiemannLiouvilleIntegrable α 0 (caputoDeriv α 0 (fun r ↦ ‖h r‖ ^ 2)) t :=
      riemannLiouvilleIntegrable_caputoDeriv_of_integrableOn_deriv hα0 hα1 ht.1 hint_sq
    have hrl_h : RiemannLiouvilleIntegrable α 0 (caputoDeriv α 0 h) t :=
      riemannLiouvilleIntegrable_caputoDeriv_of_integrableOn_deriv hα0 hα1 ht.1 hint_dh
    have hrl_rhs : RiemannLiouvilleIntegrable α 0 (fun s ↦ 2 * ⟪h s, caputoDeriv α 0 h s⟫) t := by
      rw [riemannLiouvilleIntegrable_iff] at hrl_h ⊢
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh_cont
      have h_meas : AEStronglyMeasurable
          (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) • (2 * ⟪h s, caputoDeriv α 0 h s⟫))
          (volume.restrict (Ioo 0 t)) := by
        have h_eq :
            (fun s ↦ 2 * ⟪h s, ((t - s) ^ (α - 1) / Real.Gamma α) • caputoDeriv α 0 h s⟫) =
            fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) • (2 * ⟪h s, caputoDeriv α 0 h s⟫) := by
          ext s; rw [real_inner_smul_right, smul_eq_mul]; ring
        rw [← h_eq]
        have hcont_t := hh_cont.mono ((Ioo_subset_Ioo_right ht.2).trans Ioo_subset_Icc_self)
        have hh_meas : AEStronglyMeasurable h (volume.restrict (Ioo 0 t)) :=
          hcont_t.aestronglyMeasurable measurableSet_Ioo
        exact (continuous_const.mul continuous_inner).comp_aestronglyMeasurable
          (hh_meas.prodMk hrl_h.aestronglyMeasurable)
      refine ((hrl_h.norm).const_mul (2 * M)).mono' h_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have h_eq : ((t - s) ^ (α - 1) / Real.Gamma α) • (2 * ⟪h s, caputoDeriv α 0 h s⟫) =
          2 * ⟪h s, ((t - s) ^ (α - 1) / Real.Gamma α) • caputoDeriv α 0 h s⟫ := by
        rw [real_inner_smul_right, smul_eq_mul]; ring
      rw [h_eq, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
      have hle := (abs_real_inner_le_norm (h s)
          (((t - s) ^ (α - 1) / Real.Gamma α) • caputoDeriv α 0 h s)).trans
        (mul_le_mul_of_nonneg_right (hM s hsT) (norm_nonneg _))
      linarith
    have hae_le := ae_caputoDeriv_norm_sq_le_two_mul_inner_of_ftc hα0 hα1 ht_pos ht.2
      hh_cont hh_ac hh' hh_deriv_ae
    have h_mono :
        riemannLiouvilleIntegral α 0 (caputoDeriv α 0 (fun r ↦ ‖h r‖ ^ 2)) t ≤
          riemannLiouvilleIntegral α 0 (fun s ↦ 2 * ⟪h s, caputoDeriv α 0 h s⟫) t := by
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
      rw [riemannLiouvilleIntegrable_iff] at hrl_lhs hrl_rhs
      refine setIntegral_mono_ae_restrict hrl_lhs hrl_rhs ?_
      filter_upwards [hae_le, ae_restrict_mem measurableSet_Ioo] with s hs_le hs
      have hker : 0 ≤ (t - s) ^ (α - 1) / Real.Gamma α :=
        div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hGα.le
      rw [smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left hs_le hker
    rw [hinv] at h_mono
    refine h_mono.trans_eq ?_
    rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [smul_eq_mul]; ring

/-- **Weak-derivative $W^{1,1}$ Hilbert fractional energy coercivity**: specialization of
`fractional_weighted_coercivity_hilbert` to continuous functions `u` having integrable weak line
derivative `u'` on `(0, T)`. -/
theorem fractional_weighted_coercivity_hilbert_of_hasWeakLineDerivOn {α T t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {u u' : ℝ → H}
    (hu_cont : ContinuousOn u (Icc 0 T)) (hu' : IntegrableOn u' (Ioo 0 T))
    (hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u u' 1)
    (ht : t ∈ Icc 0 T) :
    ‖u t‖ ^ 2 - ‖u 0‖ ^ 2 ≤
      (2 / Real.Gamma α) *
        ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * ⟪u s, caputoDeriv α 0 u s⟫ :=
  fractional_weighted_coercivity_hilbert hα0 hα1 hu'
    (fun _ hx ↦ (hweak.integral_eq_sub hu' hu_cont EventuallyEq.rfl
      (left_mem_Icc.mpr (ht.1.trans ht.2)) hx).symm)
    ht

/-- **$C^1$ Hilbert fractional energy coercivity**: specialization of
`fractional_weighted_coercivity_hilbert` to `ContDiffOn ℝ 1 h (Icc 0 T)`. -/
theorem fractional_weighted_coercivity_hilbert_contDiffOn {α T t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {h : ℝ → H}
    (hh : ContDiffOn ℝ 1 h (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    ‖h t‖ ^ 2 - ‖h 0‖ ^ 2 ≤
      (2 / Real.Gamma α) *
        ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * ⟪h s, caputoDeriv α 0 h s⟫ := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  · have hT : 0 < T := ht_pos.trans_le ht.2
    have hh' : IntegrableOn (derivWithin h (Icc 0 T)) (Ioo 0 T) :=
      (hh.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    refine fractional_weighted_coercivity_hilbert hα0 hα1 hh' (fun x hx ↦ ?_) ht
    rw [← intervalIntegral.integral_deriv_of_contDiffOn_Icc (hh.mono (Icc_subset_Icc_right hx.2))
      hx.1]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ r : ℝ ∂volume, r ≠ x := mem_ae_iff.mpr (by simp)
    filter_upwards [hne] with r hrx hr_mem
    rw [uIoc_of_le hx.1] at hr_mem
    have hr_T : r ∈ Ioo 0 T := ⟨hr_mem.1, (lt_of_le_of_ne hr_mem.2 hrx).trans_le hx.2⟩
    exact (derivWithin_of_mem_nhds (Icc_mem_nhds hr_T.1 hr_T.2)).symm

/-- **Scalar fractional energy coercivity** for absolutely continuous functions
`h ∈ AC([0, T], ℝ)` (`AbsolutelyContinuousOnInterval h 0 T`): for `0 < α < 1` and `t ∈ [0, T]`,
$$\frac{2}{\Gamma(\alpha)} \int_{(0, t)} (t - s)^{\alpha - 1} h(s) ({}^C D_{0^+}^\alpha h)(s)\,
  \mathrm{d}s \ge h(t)^2 - h(0)^2.$$ -/
theorem fractional_weighted_coercivity {α T t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {h : ℝ → ℝ} (hh : AbsolutelyContinuousOnInterval h 0 T) (ht : t ∈ Icc 0 T) :
    h t ^ 2 - h 0 ^ 2 ≤
      (2 / Real.Gamma α) *
        ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * (h s * caputoDeriv α 0 h s) := by
  have hT_le : 0 ≤ T := ht.1.trans ht.2
  have hh' : IntegrableOn (deriv h) (Ioo 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT_le).mp hh.intervalIntegrable_deriv
  have hftc : ∀ x ∈ Icc 0 T, h x - h 0 = ∫ r in (0 : ℝ)..x, deriv h r := fun x hx ↦ by
    have hsub : uIcc 0 x ⊆ uIcc 0 T := by
      rw [uIcc_of_le hx.1, uIcc_of_le hT_le]
      exact Icc_subset_Icc_right hx.2
    exact (hh.mono hsub).integral_deriv_eq_sub.symm
  simpa only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial, mul_comm] using
    fractional_weighted_coercivity_hilbert hα0 hα1 hh' hftc ht

/-- **Weak-derivative scalar fractional energy coercivity**: specialization to
`HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u u' 1`. -/
theorem fractional_weighted_coercivity_of_hasWeakLineDerivOn {α T t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {u u' : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc 0 T)) (hu' : IntegrableOn u' (Ioo 0 T))
    (hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u u' 1)
    (ht : t ∈ Icc 0 T) :
    u t ^ 2 - u 0 ^ 2 ≤
      (2 / Real.Gamma α) *
        ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * (u s * caputoDeriv α 0 u s) := by
  simpa only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial, mul_comm] using
    fractional_weighted_coercivity_hilbert_of_hasWeakLineDerivOn hα0 hα1 hu_cont hu' hweak ht

/-- **$C^1$ scalar fractional energy coercivity**: specialization of
`fractional_weighted_coercivity` to `ContDiffOn ℝ 1 h (Icc 0 T)`. -/
theorem fractional_weighted_coercivity_contDiffOn {α T t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 1 h (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    h t ^ 2 - h 0 ^ 2 ≤
      (2 / Real.Gamma α) *
        ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * (h s * caputoDeriv α 0 h s) :=
  fractional_weighted_coercivity hα0 hα1
    (ContDiffOn.absolutelyContinuousOnInterval (a := 0) (b := T)
      (by simpa only [uIcc_of_le (ht.1.trans ht.2)] using hh))
    ht

/-- Non-$C^1$ witness for `fractional_weighted_coercivity`: $h(t) = \sqrt{t}$ is absolutely
continuous on $[0, 1]$, fails to lie in $C^1([0, 1])$ (unbounded slope near $0$), and satisfies
the coercivity inequality at $\alpha = 1/2, t = 1$ with LHS $= 1$. -/
theorem fractional_weighted_coercivity_sqrt_witness :
    AbsolutelyContinuousOnInterval Real.sqrt 0 1 ∧
      ¬ ContDiffOn ℝ 1 Real.sqrt (Icc 0 1) ∧
      Real.sqrt 1 ^ 2 - Real.sqrt 0 ^ 2 = 1 ∧
      Real.sqrt 1 ^ 2 - Real.sqrt 0 ^ 2 ≤
        (2 / Real.Gamma (1 / 2)) *
          ∫ s in Ioo (0 : ℝ) 1,
            (1 - s) ^ ((1 / 2 : ℝ) - 1) * (Real.sqrt s * caputoDeriv (1 / 2) 0 Real.sqrt s) := by
  have hac : AbsolutelyContinuousOnInterval Real.sqrt 0 1 := by
    refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (f' := fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ (-1 / 2 : ℝ)) (s := ∅)
      Real.continuous_sqrt.continuousOn countable_empty ?_
      ((intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < -1 / 2)).const_mul (1 / 2 : ℝ))
    intro r hr
    have hr0 : 0 < r := (min_eq_left (zero_le_one : (0 : ℝ) ≤ 1)).symm ▸ hr.1.1
    refine (Real.hasDerivAt_sqrt hr0.ne').congr_deriv ?_
    rw [Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hr0.le]
    ring
  have hnot : ¬ ContDiffOn ℝ 1 Real.sqrt (Icc 0 1) := by
    intro hcd
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
    let K : ℝ := max M 0 + 1
    have hK_pos : 0 < K := by dsimp [K]; positivity
    have hK_ge1 : 1 ≤ K := by dsimp [K]; linarith [le_max_right M 0]
    have hMK : M < 2 * K := by dsimp [K]; linarith [le_max_left M 0, le_max_right M 0]
    let x : ℝ := 1 / (2 * K) ^ 2
    have hx_pos : 0 < x := by positivity
    have hx_le1 : x ≤ 1 := by
      dsimp [x]; rw [div_le_one (by positivity)]; nlinarith
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.sqrt)
      (f' := derivWithin Real.sqrt (Icc 0 1))
      (fun y hy ↦ (hcd.differentiableOn one_ne_zero y hy).hasDerivWithinAt)
      (fun y hy ↦ hM y hy) (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨hx_pos.le, hx_le1⟩
    have hsqrt_x : Real.sqrt x = 1 / (2 * K) := by
      dsimp [x]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]
    rw [Real.sqrt_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      hsqrt_x, Real.norm_eq_abs, sub_zero, abs_of_pos hx_pos] at hmvt
    have hmul : 2 * K ≤ M := by
      have h1 : 2 * K ≤ (2 * K) ^ 2 * (M * x) := by
        calc 2 * K = (2 * K) ^ 2 * (1 / (2 * K)) := by field_simp [hK_pos.ne']
          _ ≤ (2 * K) ^ 2 * (M * x) := mul_le_mul_of_nonneg_left hmvt (by positivity)
      have heq : (2 * K) ^ 2 * (M * x) = M := by dsimp [x]; field_simp [hK_pos.ne']
      linarith
    linarith
  have hlhs : Real.sqrt 1 ^ 2 - Real.sqrt 0 ^ 2 = 1 := by norm_num
  exact ⟨hac, hnot, hlhs,
    fractional_weighted_coercivity (by norm_num) (by norm_num) hac ⟨zero_le_one, le_rfl⟩⟩

end ContinuousCoercivity

/-! ### 3. Abstract Hilbert-Space / Semi-Discrete SFOR Coupled-System Energy Stability -/

section CoupledSystemStability

/-- Commutation of a continuous linear map `D : H₁ →L[ℝ] H₂` with the Caputo fractional
derivative on `C¹([0, T], H₁)` curves:
`D (caputoDeriv β 0 u s) = caputoDeriv β 0 (fun r ↦ D (u r)) s` for every `s ∈ [0, T]`. -/
theorem clm_caputoDeriv_eq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [CompleteSpace H₂]
    (D : H₁ →L[ℝ] H₂) {β T s : ℝ} (hβ1 : β < 1)
    {u : ℝ → H₁} (hu : ContDiffOn ℝ 1 u (Icc 0 T)) (hs : s ∈ Icc 0 T) :
    D (caputoDeriv β 0 u s) = caputoDeriv β 0 (fun r ↦ D (u r)) s := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · simp [caputoDeriv_def]
  · have hT : 0 < T := hs_pos.trans_le hs.2
    have hdu_cont : ContinuousOn (derivWithin u (Icc 0 T)) (Icc 0 T) :=
      hu.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
    have hdu_eq : ∀ r ∈ Ioo 0 T, derivWithin u (Icc 0 T) r = deriv u r := fun r hr ↦
      derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)
    have hint_du : IntegrableOn
        (fun r ↦ ((s - r) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • deriv u r)
        (Ioo 0 s) := by
      have hsub : IntegrableOn
          (fun r ↦ ((s - r) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) •
            derivWithin u (Icc 0 T) r) (Ioo 0 s) :=
        ContinuousOn.riemannLiouvilleIntegrable (by linarith)
          (hdu_cont.mono (Icc_subset_Icc_right hs.2))
      refine hsub.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
      dsimp only
      rw [hdu_eq r ⟨hr.1, hr.2.trans_le hs.2⟩]
    rw [caputoDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_def,
      riemannLiouvilleIntegral_def, ← D.integral_comp_comm hint_du]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr_T : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans_le hs.2⟩
    have hdiff : HasDerivAt u (derivWithin u (Icc 0 T) r) r :=
      ((hu.differentiableOn one_ne_zero r
        (Ioo_subset_Icc_self hr_T)).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds hr_T.1 hr_T.2)
    have hderiv_u : deriv u r = derivWithin u (Icc 0 T) r := hdiff.deriv
    have hcomp : HasDerivAt (fun x ↦ D (u x)) (D (derivWithin u (Icc 0 T) r)) r :=
      D.hasFDerivAt.comp_hasDerivAt r hdiff
    rw [map_smul, hcomp.deriv, hderiv_u]

/-- **Abstract Hilbert-space / semi-discrete bounded-operator SFOR coupled-system energy
stability**: let $H_1, H_2$ be real Hilbert spaces, $D : H_1 \to_{\mathrm{L}} H_2$ and
$L : H_1 \to_{\mathrm{L}} H_1$ be bounded linear operators satisfying the abstract Green's
identity $\langle L x, y \rangle = \langle D x, D y \rangle$ (instantiated for 1D and 2D
finite-difference spatial discretizations in `DiscreteOperators.lean`), $\beta \in (0, 1)$, and
$u, v \in C^1([0, T], H_1)$, $u_{\mathrm{delay}}, f \in C([0, T], H_1)$ satisfy $v(0) = 0$ and
the abstract coupled SFOR evolution system
$$v(s) = {}^C D_{0^+}^\beta u(s), \qquad {}^C D_{0^+}^\beta v(s) + L u(s) +
  u_{\mathrm{delay}}(s) = f(s) \qquad \forall s \in (0, T).$$
Then for every $t \in [0, T]$,
$$\|v(t)\|^2 + \|D u(t)\|^2 \le \|D u(0)\|^2 + \frac{2}{\Gamma(\beta)} \int_{(0, t)}
  (t - s)^{\beta - 1} \|f(s) - u_{\mathrm{delay}}(s)\| \|v(s)\|\,\mathrm{d}s.$$
The continuous 1D and 2D $L^2(\Omega)$ PDE stability theorems with genuine unbounded spatial
derivatives and integration by parts are proved in
`Papers/arxiv-2609.33406/SFORContinuousL2_1D.lean` and
`Papers/arxiv-2609.33406/SFORContinuousL2_2D.lean`. -/
theorem sfor_coupled_system_energy_stability {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (D : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₁)
    (hgreen : ∀ x y : H₁, ⟪L x, y⟫ = ⟪D x, D y⟫)
    {β T t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {u v u_delay f : ℝ → H₁}
    (hu : ContDiffOn ℝ 1 u (Icc 0 T)) (hv : ContDiffOn ℝ 1 v (Icc 0 T))
    (hu_delay : ContinuousOn u_delay (Icc 0 T)) (hf : ContinuousOn f (Icc 0 T))
    (hv0 : v 0 = 0)
    (hv_eq : ∀ s ∈ Ioo 0 T, v s = caputoDeriv β 0 u s)
    (hpde : ∀ s ∈ Ioo 0 T, caputoDeriv β 0 v s + L (u s) + u_delay s = f s)
    (ht : t ∈ Icc 0 T) :
    ‖v t‖ ^ 2 + ‖D (u t)‖ ^ 2 ≤
      ‖D (u 0)‖ ^ 2 + (2 / Real.Gamma β) *
        ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * (‖f s - u_delay s‖ * ‖v s‖) := by
  have hDu : ContDiffOn ℝ 1 (fun r ↦ D (u r)) (Icc 0 T) := D.contDiff.comp_contDiffOn hu
  have hv_coer := fractional_weighted_coercivity_hilbert_contDiffOn hβ0 hβ1 hv ht
  have hDu_coer := fractional_weighted_coercivity_hilbert_contDiffOn hβ0 hβ1 hDu ht
  rw [hv0, norm_zero, zero_pow two_ne_zero, sub_zero] at hv_coer
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [hv0]
  · have hT : 0 < T := ht_pos.trans_le ht.2
    have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
    have hint_v :
        IntegrableOn (fun s ↦ (t - s) ^ (β - 1) * ⟪v s, caputoDeriv β 0 v s⟫) (Ioo 0 t) :=
      integrableOn_rpow_mul_of_continuousOn hβ0
        ((hv.continuousOn.inner (continuousOn_caputoDeriv hβ1 hT hv)).mono
          (Icc_subset_Icc_right ht.2))
    have hint_Du :
        IntegrableOn
          (fun s ↦ (t - s) ^ (β - 1) * ⟪D (u s), caputoDeriv β 0 (fun r ↦ D (u r)) s⟫)
          (Ioo 0 t) :=
      integrableOn_rpow_mul_of_continuousOn hβ0
        ((hDu.continuousOn.inner (continuousOn_caputoDeriv hβ1 hT hDu)).mono
          (Icc_subset_Icc_right ht.2))
    have hint_rhs :
        IntegrableOn (fun s ↦ (t - s) ^ (β - 1) * (‖f s - u_delay s‖ * ‖v s‖)) (Ioo 0 t) :=
      integrableOn_rpow_mul_of_continuousOn hβ0
        ((((hf.sub hu_delay).norm).mul hv.continuousOn.norm).mono (Icc_subset_Icc_right ht.2))
    have hsum_int :
        (∫ s in Ioo 0 t, (t - s) ^ (β - 1) * ⟪v s, caputoDeriv β 0 v s⟫) +
          (∫ s in Ioo 0 t,
            (t - s) ^ (β - 1) * ⟪D (u s), caputoDeriv β 0 (fun r ↦ D (u r)) s⟫) ≤
          ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * (‖f s - u_delay s‖ * ‖v s‖) := by
      rw [← integral_add hint_v hint_Du]
      refine setIntegral_mono_on (hint_v.add hint_Du) hint_rhs measurableSet_Ioo fun s hs ↦ ?_
      have hs_T : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
      have hts_nn : 0 ≤ (t - s) ^ (β - 1) := Real.rpow_nonneg (sub_pos.mpr hs.2).le _
      have hcomm := clm_caputoDeriv_eq D hβ1 hu (Ioo_subset_Icc_self hs_T)
      have hDu_inner :
          ⟪D (u s), caputoDeriv β 0 (fun r ↦ D (u r)) s⟫ = ⟪v s, L (u s)⟫ := by
        rw [← hcomm, ← hv_eq s hs_T, ← hgreen (u s) (v s), real_inner_comm]
      have hpde_eq : caputoDeriv β 0 v s + L (u s) = f s - u_delay s :=
        eq_sub_of_add_eq (hpde s hs_T)
      have heq_s :
          (t - s) ^ (β - 1) * ⟪v s, caputoDeriv β 0 v s⟫ +
            (t - s) ^ (β - 1) * ⟪D (u s), caputoDeriv β 0 (fun r ↦ D (u r)) s⟫ =
            (t - s) ^ (β - 1) * ⟪v s, f s - u_delay s⟫ := by
        rw [hDu_inner, ← mul_add, ← inner_add_right, hpde_eq]
      have hcs : ⟪v s, f s - u_delay s⟫ ≤ ‖f s - u_delay s‖ * ‖v s‖ := by
        rw [real_inner_comm]
        exact real_inner_le_norm (f s - u_delay s) (v s)
      rw [heq_s]
      exact mul_le_mul_of_nonneg_left hcs hts_nn
    have hmul :
        (2 / Real.Gamma β) *
            ((∫ s in Ioo 0 t, (t - s) ^ (β - 1) * ⟪v s, caputoDeriv β 0 v s⟫) +
              (∫ s in Ioo 0 t,
                (t - s) ^ (β - 1) * ⟪D (u s), caputoDeriv β 0 (fun r ↦ D (u r)) s⟫)) ≤
          (2 / Real.Gamma β) *
            ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * (‖f s - u_delay s‖ * ‖v s‖) :=
      mul_le_mul_of_nonneg_left hsum_int (div_nonneg two_pos.le hGβ.le)
    linarith

/-- Supremum bootstrap inequality for fractional energy estimates: if continuous nonnegative
functions `A, B, G` on `[0, T]` satisfy `G ≤ M` and
`A t ^ 2 + B t ^ 2 ≤ B 0 ^ 2 + (2 / Γ(β)) ∫_0^t (t - s)^(β - 1) (G s * A s) ds` for all
`t ∈ [0, T]`, then `A t + B t ≤ √2 * B 0 + (4 * T ^ β / Γ(β + 1)) * M` for all `t ∈ [0, T]`. -/
theorem supremum_energy_bootstrap {β T M : ℝ} (hβ0 : 0 < β) (hT : 0 ≤ T) (hM : 0 ≤ M)
    {A B G : ℝ → ℝ} (hA_cont : ContinuousOn A (Icc 0 T)) (hB_cont : ContinuousOn B (Icc 0 T))
    (hG_cont : ContinuousOn G (Icc 0 T))
    (hA_nn : ∀ s ∈ Icc 0 T, 0 ≤ A s) (hB_nn : ∀ s ∈ Icc 0 T, 0 ≤ B s)
    (hG_le : ∀ s ∈ Icc 0 T, G s ≤ M)
    (henergy : ∀ t ∈ Icc 0 T, A t ^ 2 + B t ^ 2 ≤ B 0 ^ 2 +
      (2 / Real.Gamma β) * ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * (G s * A s)) :
    ∀ t ∈ Icc 0 T, A t + B t ≤ Real.sqrt 2 * B 0 + (4 * T ^ β / Real.Gamma (β + 1)) * M := by
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
  have hGβ1 : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
  let phi : ℝ → ℝ := fun s ↦ A s + B s
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT⟩ (hA_cont.add hB_cont)
  have hS_nn : 0 ≤ phi t₀ := add_nonneg (hA_nn t₀ ht₀_mem) (hB_nn t₀ ht₀_mem)
  have hB0_nn : 0 ≤ B 0 := hB_nn 0 (left_mem_Icc.mpr hT)
  have hst₀ := henergy t₀ ht₀_mem
  have hint_t₀ :
      (2 / Real.Gamma β) * ∫ s in Ioo 0 t₀, (t₀ - s) ^ (β - 1) * (G s * A s) ≤
        (2 * T ^ β / Real.Gamma (β + 1)) * M * phi t₀ := by
    have hmono :
        ∫ s in Ioo 0 t₀, (t₀ - s) ^ (β - 1) * (G s * A s) ≤
          ∫ s in Ioo 0 t₀, (t₀ - s) ^ (β - 1) * (M * phi t₀) := by
      refine setIntegral_mono_on
        (integrableOn_rpow_mul_of_continuousOn hβ0
          ((hG_cont.mul hA_cont).mono (Icc_subset_Icc_right ht₀_mem.2)))
        (integrableOn_rpow_mul_of_continuousOn hβ0 continuousOn_const)
        measurableSet_Ioo fun s hs ↦ ?_
      have hs_mem : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht₀_mem.2⟩
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hG_le s hs_mem)
          ((le_add_of_nonneg_right (hB_nn s hs_mem)).trans (ht₀_max hs_mem))
          (hA_nn s hs_mem) hM)
        (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
    have heval :
        (2 / Real.Gamma β) * ∫ s in Ioo 0 t₀, (t₀ - s) ^ (β - 1) * (M * phi t₀) =
          (2 * t₀ ^ β / Real.Gamma (β + 1)) * M * phi t₀ := by
      have hconst := riemannLiouvilleIntegral_const hβ0 ht₀_mem.1 (M * phi t₀)
      rw [riemannLiouvilleIntegral_def, sub_zero, smul_eq_mul] at hconst
      have hpull :
          ∫ s in Ioo 0 t₀, ((t₀ - s) ^ (β - 1) / Real.Gamma β) • (M * phi t₀) =
            (Real.Gamma β)⁻¹ * ∫ s in Ioo 0 t₀, (t₀ - s) ^ (β - 1) * (M * phi t₀) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [smul_eq_mul]; ring
      rw [hpull] at hconst
      have hmul2 := congrArg (2 * ·) hconst
      have heq1 : (2 : ℝ) * ((Real.Gamma β)⁻¹ *
          ∫ s in Ioo 0 t₀, (t₀ - s) ^ (β - 1) * (M * phi t₀)) =
          (2 / Real.Gamma β) * ∫ s in Ioo 0 t₀, (t₀ - s) ^ (β - 1) * (M * phi t₀) := by ring
      rw [heq1] at hmul2; rw [hmul2]; ring
    have hmul_mono := mul_le_mul_of_nonneg_left hmono (div_nonneg two_pos.le hGβ.le)
    rw [heval] at hmul_mono
    refine hmul_mono.trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht₀_mem.1 ht₀_mem.2 hβ0.le) two_pos.le)
        hGβ1.le)
      (mul_nonneg hM hS_nn)
  have hS_sq : phi t₀ ^ 2 ≤ 2 * (A t₀ ^ 2 + B t₀ ^ 2) := by
    dsimp only [phi]; nlinarith [sq_nonneg (A t₀ - B t₀)]
  set K : ℝ := (2 * T ^ β / Real.Gamma (β + 1)) * M
  have hK_nn : 0 ≤ K :=
    mul_nonneg (div_nonneg (mul_nonneg two_pos.le (Real.rpow_nonneg hT _)) hGβ1.le) hM
  have hquad : phi t₀ ^ 2 ≤ 2 * B 0 ^ 2 + 2 * K * phi t₀ := by linarith
  have hcomp_sq : (phi t₀ - K) ^ 2 ≤ (Real.sqrt 2 * B 0 + K) ^ 2 := by
    have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [mul_nonneg hK_nn (mul_nonneg (Real.sqrt_nonneg 2) hB0_nn)]
  have hphi_t₀_le : phi t₀ ≤ Real.sqrt 2 * B 0 + 2 * K := by
    have hrhs_nn : 0 ≤ Real.sqrt 2 * B 0 + K :=
      add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hB0_nn) hK_nn
    have hle := le_trans (le_abs_self _) ((sq_le_sq.mp hcomp_sq).trans_eq (abs_of_nonneg hrhs_nn))
    linarith
  intro t ht
  calc A t + B t = phi t := rfl
    _ ≤ phi t₀ := ht₀_max ht
    _ ≤ Real.sqrt 2 * B 0 + 2 * K := hphi_t₀_le
    _ = Real.sqrt 2 * B 0 + (4 * T ^ β / Real.Gamma (β + 1)) * M := by dsimp only [K]; ring

/-- Uniform-in-time stability bound for the abstract Hilbert-space / semi-discrete bounded-operator
SFOR coupled system: under sup-norm bounds `‖u_delay s‖ ≤ M_d` and `‖f s‖ ≤ M_f` on `[0, T]`,
taking the supremum of `‖v s‖ + ‖D (u s)‖` over `[0, T]` yields
`‖v t‖ + ‖D (u t)‖ ≤ √2 * ‖D (u 0)‖ + (4 * T ^ β / Real.Gamma (β + 1)) * (M_d + M_f)`. -/
theorem sfor_coupled_system_energy_stability_sup {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (D : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₁)
    (hgreen : ∀ x y : H₁, ⟪L x, y⟫ = ⟪D x, D y⟫)
    {β T M_d M_f : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 ≤ T)
    (hMd : 0 ≤ M_d) (hMf : 0 ≤ M_f)
    {u v u_delay f : ℝ → H₁}
    (hu : ContDiffOn ℝ 1 u (Icc 0 T)) (hv : ContDiffOn ℝ 1 v (Icc 0 T))
    (hu_delay : ContinuousOn u_delay (Icc 0 T)) (hf : ContinuousOn f (Icc 0 T))
    (hv0 : v 0 = 0)
    (hv_eq : ∀ s ∈ Ioo 0 T, v s = caputoDeriv β 0 u s)
    (hpde : ∀ s ∈ Ioo 0 T, caputoDeriv β 0 v s + L (u s) + u_delay s = f s)
    (hu_delay_bd : ∀ s ∈ Icc 0 T, ‖u_delay s‖ ≤ M_d)
    (hf_bd : ∀ s ∈ Icc 0 T, ‖f s‖ ≤ M_f) :
    ∀ t ∈ Icc 0 T,
      ‖v t‖ + ‖D (u t)‖ ≤
        Real.sqrt 2 * ‖D (u 0)‖ + (4 * T ^ β / Real.Gamma (β + 1)) * (M_d + M_f) :=
  supremum_energy_bootstrap hβ0 hT (add_nonneg hMd hMf) hv.continuousOn.norm
    (D.contDiff.comp_contDiffOn hu).continuousOn.norm (hf.sub hu_delay).norm
    (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
    (fun s hs ↦ (norm_sub_le (f s) (u_delay s)).trans
      (by linarith [hf_bd s hs, hu_delay_bd s hs]))
    (fun _ ht ↦ sfor_coupled_system_energy_stability D L hgreen hβ0 hβ1
      hu hv hu_delay hf hv0 hv_eq hpde ht)

private lemma continuousOn_delay_of_history {H₁ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] {τ T : ℝ} (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    {u : ℝ → H₁} (hu_hist : ContinuousOn u (Icc (-τ) 0)) (hu : ContDiffOn ℝ 1 u (Icc 0 T)) :
    ContinuousOn (fun s ↦ u (s - τ)) (Icc 0 T) := by
  have hunion : Icc (-τ) 0 ∪ Icc 0 T = Icc (-τ) T := by
    ext x
    simp only [mem_union, mem_Icc]
    constructor
    · rintro (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
      · exact ⟨hx1, hx2.trans hT⟩
      · exact ⟨by linarith, hx2⟩
    · rintro ⟨hx1, hx2⟩
      rcases le_total x 0 with hx0 | hx0
      · exact Or.inl ⟨hx1, hx0⟩
      · exact Or.inr ⟨hx0, hx2⟩
  have hu_all : ContinuousOn u (Icc (-τ) T) := by
    rw [← hunion]
    exact hu_hist.union_of_isClosed hu.continuousOn isClosed_Icc isClosed_Icc
  exact hu_all.comp (continuousOn_id.sub continuousOn_const) fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Specialization of `sfor_coupled_system_energy_stability` to the explicit time-delay system
`caputoDeriv β 0 v s + L (u s) + u (s - τ) = f s` with history `u ∈ C([-τ, 0], H₁)`. -/
theorem sfor_coupled_system_energy_stability_delay {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (D : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₁)
    (hgreen : ∀ x y : H₁, ⟪L x, y⟫ = ⟪D x, D y⟫)
    {β τ T t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : 0 ≤ τ)
    {u v f : ℝ → H₁}
    (hu_hist : ContinuousOn u (Icc (-τ) 0))
    (hu : ContDiffOn ℝ 1 u (Icc 0 T)) (hv : ContDiffOn ℝ 1 v (Icc 0 T))
    (hf : ContinuousOn f (Icc 0 T))
    (hv0 : v 0 = 0)
    (hv_eq : ∀ s ∈ Ioo 0 T, v s = caputoDeriv β 0 u s)
    (hpde : ∀ s ∈ Ioo 0 T, caputoDeriv β 0 v s + L (u s) + u (s - τ) = f s)
    (ht : t ∈ Icc 0 T) :
    ‖v t‖ ^ 2 + ‖D (u t)‖ ^ 2 ≤
      ‖D (u 0)‖ ^ 2 + (2 / Real.Gamma β) *
        ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * (‖f s - u (s - τ)‖ * ‖v s‖) :=
  sfor_coupled_system_energy_stability D L hgreen hβ0 hβ1 hu hv
    (continuousOn_delay_of_history hτ (ht.1.trans ht.2) hu_hist hu)
    hf hv0 hv_eq hpde ht

/-- Uniform-in-time specialization of `sfor_coupled_system_energy_stability_sup` to the explicit
time-delay system `caputoDeriv β 0 v s + L (u s) + u (s - τ) = f s`. -/
theorem sfor_coupled_system_energy_stability_delay_sup {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (D : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₁)
    (hgreen : ∀ x y : H₁, ⟪L x, y⟫ = ⟪D x, D y⟫)
    {β τ T M_d M_f : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    (hMd : 0 ≤ M_d) (hMf : 0 ≤ M_f)
    {u v f : ℝ → H₁}
    (hu_hist : ContinuousOn u (Icc (-τ) 0))
    (hu : ContDiffOn ℝ 1 u (Icc 0 T)) (hv : ContDiffOn ℝ 1 v (Icc 0 T))
    (hf : ContinuousOn f (Icc 0 T))
    (hv0 : v 0 = 0)
    (hv_eq : ∀ s ∈ Ioo 0 T, v s = caputoDeriv β 0 u s)
    (hpde : ∀ s ∈ Ioo 0 T, caputoDeriv β 0 v s + L (u s) + u (s - τ) = f s)
    (hu_delay_bd : ∀ s ∈ Icc 0 T, ‖u (s - τ)‖ ≤ M_d)
    (hf_bd : ∀ s ∈ Icc 0 T, ‖f s‖ ≤ M_f) :
    ∀ t ∈ Icc 0 T,
      ‖v t‖ + ‖D (u t)‖ ≤
        Real.sqrt 2 * ‖D (u 0)‖ + (4 * T ^ β / Real.Gamma (β + 1)) * (M_d + M_f) :=
  sfor_coupled_system_energy_stability_sup D L hgreen hβ0 hβ1 hT hMd hMf hu hv
    (continuousOn_delay_of_history hτ hT hu_hist hu)
    hf hv0 hv_eq hpde hu_delay_bd hf_bd

end CoupledSystemStability

end Papers.arxiv_2609_33406
