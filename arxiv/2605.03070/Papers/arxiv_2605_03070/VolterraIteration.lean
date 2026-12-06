module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nihan Aliyev, Shahin Mamedov, "Solution of
   the boundary problem for the axial-vector field in the hard-wall AdS/QCD model",
   arXiv:2605.03070 (v1), https://arxiv.org/abs/2605.03070v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Volterra.Resolvent
public import Papers.arxiv_2605_03070.Equation

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Volterra Kernel Iterations, Factorial Estimates, and Fredholm Kernel

Formalization of Section 9 and Appendix A of Nihan Aliyev and Shahin Mamedov, "Solution of the
boundary problem for the axial-vector field in the hard-wall AdS/QCD model" (`arXiv:2605.03070v1`),
defining the Volterra kernel `volterraKernelF`, its iterated kernels `iteratedKernelF`, the
finite-stage Volterra–Fredholm iteration identity, simplex factorial bounds, explicit Appendix A
kernel estimates, and the degenerate-kernel Fredholm function `fredholmKernelK` bridged to
`MeasureTheory.volterraNeumannSolution` and `MeasureTheory.IsVolterraSecondKindSolutionOn` under
standard Lean axioms.

## Main declarations

- Volterra kernel and iterated kernels:
  - `Papers.arxiv_2605_03070.volterraKernelF`,
    `Papers.arxiv_2605_03070.volterraKernelF_def`,
    `Papers.arxiv_2605_03070.volterraKernelF_apply`,
    `Papers.arxiv_2605_03070.volterraKernelF_self`,
    `Papers.arxiv_2605_03070.volterraKernelF_zero_right`
  - `Papers.arxiv_2605_03070.iteratedKernelF`,
    `Papers.arxiv_2605_03070.iteratedKernelF_def`,
    `Papers.arxiv_2605_03070.iteratedKernelF_zero`,
    `Papers.arxiv_2605_03070.iteratedKernelF_succ`,
    `Papers.arxiv_2605_03070.iteratedKernelF_succ_left`
- Finite Volterra–Fredholm iteration identity and factorial estimates:
  - `Papers.arxiv_2605_03070.volterraFredholm_iter_eq`
  - `Papers.arxiv_2605_03070.abs_iteratedKernelF_le`
- Appendix A explicit kernel bounds:
  - `Papers.arxiv_2605_03070.abs_volterraKernelF_le_half_z₀`
  - `Papers.arxiv_2605_03070.abs_volterraKernelF_le_endpoint`
  - `Papers.arxiv_2605_03070.explicitKernelBound`,
    `Papers.arxiv_2605_03070.explicitKernelBound_def`,
    `Papers.arxiv_2605_03070.explicitKernelBound_apply`,
    `Papers.arxiv_2605_03070.explicitKernelBound_nonneg`,
    `Papers.arxiv_2605_03070.abs_volterraKernelF_le_explicitKernelBound`
- Fredholm kernel function and Volterra resolvent bridge:
  - `Papers.arxiv_2605_03070.fredholmKernelK`,
    `Papers.arxiv_2605_03070.fredholmKernelK_def`,
    `Papers.arxiv_2605_03070.fredholmKernelK_apply`,
    `Papers.arxiv_2605_03070.fredholmKernelK_self`,
    `Papers.arxiv_2605_03070.fredholmKernelK_eq_volterraNeumannSolution_left`,
    `Papers.arxiv_2605_03070.fredholmKernelK_eq_volterraNeumannSolution_right`,
    `Papers.arxiv_2605_03070.continuousOn_fredholmKernelK`,
    `Papers.arxiv_2605_03070.fredholmKernelK_volterra_eq`,
    `Papers.arxiv_2605_03070.fredholmKernelK_integral_eq`,
    `Papers.arxiv_2605_03070.eq_const_mul_fredholmKernelK_of_volterraEq`,
    `Papers.arxiv_2605_03070.fredholmKernelK_ge_one_of_nonneg`

## Source correspondence

In `main.tex` (`arXiv:2605.03070v1`):
- Section 9, Eqs. (40), (44)–(45), (49): `volterraKernelF`, `iteratedKernelF`,
  `iteratedKernelF_succ_left`.
- Section 9, Eqs. (46), (50)–(52): `volterraFredholm_iter_eq`.
- Section 9, Eqs. (53)–(56): `abs_iteratedKernelF_le`.
- Section 9, Eq. (58): `fredholmKernelK`, `continuousOn_fredholmKernelK`,
  `fredholmKernelK_integral_eq`, `eq_const_mul_fredholmKernelK_of_volterraEq`.
- Appendix A, Eq. (68): `abs_volterraKernelF_le_half_z₀`, `abs_volterraKernelF_le_endpoint`,
  `explicitKernelBound`, `abs_volterraKernelF_le_explicitKernelBound`.

## Formalization Notes

- In Appendix A of `arXiv:2605.03070v1` (Eq. (68) and the Second Case), the bound is written with a
  strict inequality `<` while setting the constant equal to the endpoint value, and the endpoint
  formula `(z₀ / 2) * g₅ ^ 2 * ((1 / (2 * q)) * a * m_q + (1 / (2 * a * q ^ 3)) * σ * z₀ ^ 2) ^ 2`
  requires `0 ≤ m_q * σ` so that the quadratic factor is nondecreasing on `[0, z₀]`. Here
  `abs_volterraKernelF_le_endpoint` includes `0 ≤ m_q * σ` with non-strict `≤`, while
  `explicitKernelBound` takes the maximum over `1` and both endpoints `z = 0` and `z = z₀` so that
  `abs_volterraKernelF_le_explicitKernelBound` holds for arbitrary real `m_q` and `σ`.
-/

public section

namespace Papers.arxiv_2605_03070

open Filter MeasureTheory Set intervalIntegral
open scoped Nat Interval Topology

/-! ### 1. Volterra Kernel, Iterated Kernels, and Triangular Fubini Helpers -/

/-- Volterra integral kernel $F(t, z) = \frac{t^2 - z^2}{2 z^2} f(z)$ appearing in the
Volterra–Fredholm integral formulation of the rescaled axial-vector equation. -/
@[nolint defsWithUnderscore]
noncomputable def volterraKernelF (q g₅ m_q σ a t z : ℝ) : ℝ :=
  ((t ^ 2 - z ^ 2) / (2 * z ^ 2)) * axialPotential q g₅ m_q σ a z

/-- Definitional equation for `volterraKernelF`. -/
theorem volterraKernelF_def :
    volterraKernelF = fun q g₅ m_q σ a t z : ℝ ↦
      ((t ^ 2 - z ^ 2) / (2 * z ^ 2)) * axialPotential q g₅ m_q σ a z := by rfl

/-- Evaluation lemma for `volterraKernelF`. -/
@[simp, grind =]
theorem volterraKernelF_apply (q g₅ m_q σ a t z : ℝ) :
    volterraKernelF q g₅ m_q σ a t z =
      ((t ^ 2 - z ^ 2) / (2 * z ^ 2)) * axialPotential q g₅ m_q σ a z := by rfl

/-- Vanishing of `volterraKernelF` along the diagonal `z = t`. -/
@[grind =]
theorem volterraKernelF_self (q g₅ m_q σ a t : ℝ) :
    volterraKernelF q g₅ m_q σ a t t = 0 := by simp

/-- Vanishing of `volterraKernelF` at `z = 0`. -/
@[grind =]
theorem volterraKernelF_zero_right (q g₅ m_q σ a t : ℝ) :
    volterraKernelF q g₅ m_q σ a t 0 = 0 := by simp

private lemma axialReducedFactor_eq_cleared {q g₅ m_q σ a z : ℝ} (hq : q ≠ 0) (ha : a ≠ 0) :
    axialReducedFactor q g₅ m_q σ a z =
      g₅ ^ 2 * ((a ^ 2 * q ^ 2 * m_q + σ * z ^ 2) / (2 * a * q ^ 3)) ^ 2 - 1 := by
  rw [axialReducedFactor_apply]
  field_simp

private lemma abs_volterraKernelF_le_half_abs_potential {q g₅ m_q σ a t z : ℝ}
    (ht : 0 ≤ t) (htz : t ≤ z) :
    |volterraKernelF q g₅ m_q σ a t z| ≤ (1 / 2 : ℝ) * |axialPotential q g₅ m_q σ a z| := by
  rw [volterraKernelF_apply, abs_mul]
  by_cases hz0 : z = 0
  · subst hz0
    simp
  · have hz_pos : 0 < z := lt_of_le_of_ne (ht.trans htz) (Ne.symm hz0)
    have hnum_nonneg : 0 ≤ z ^ 2 - t ^ 2 := by nlinarith
    have hden_pos : 0 < 2 * z ^ 2 := by positivity
    have hfac : |(t ^ 2 - z ^ 2) / (2 * z ^ 2)| ≤ 1 / 2 := by
      rw [show (t ^ 2 - z ^ 2) / (2 * z ^ 2) = -((z ^ 2 - t ^ 2) / (2 * z ^ 2)) by ring,
        abs_neg, abs_of_nonneg (div_nonneg hnum_nonneg hden_pos.le)]
      rw [div_le_div_iff₀ hden_pos two_pos]
      nlinarith
    exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)

private lemma continuousOn_volterraKernelF_comp {α : Type*} [TopologicalSpace α]
    {q g₅ m_q σ a : ℝ} (hq : q ≠ 0) (ha : a ≠ 0)
    {f g : α → ℝ} {s : Set α} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hf0 : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ContinuousOn (fun x ↦ volterraKernelF q g₅ m_q σ a (f x) (g x)) s := by
  intro x₀ hx₀
  have hfx₀ : 0 ≤ f x₀ := hf0 x₀ hx₀
  have hgx₀ : 0 ≤ g x₀ := hfx₀.trans (hfg x₀ hx₀)
  by_cases hpos : 0 < g x₀
  · have hnum : ContinuousWithinAt (fun x ↦ f x ^ 2 - g x ^ 2) s x₀ :=
      ((hf x₀ hx₀).pow 2).sub ((hg x₀ hx₀).pow 2)
    have hden_c : ContinuousWithinAt (fun x ↦ 2 * g x ^ 2) s x₀ :=
      continuousWithinAt_const.mul ((hg x₀ hx₀).pow 2)
    have hden : (2 * g x₀ ^ 2 : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hpos.ne')
    have hpot : ContinuousWithinAt (fun x ↦ axialPotential q g₅ m_q σ a (g x)) s x₀ := by
      have hcont : Continuous (axialPotential q g₅ m_q σ a) := by
        rw [axialPotential_def]
        simp_rw [axialReducedFactor_eq_cleared hq ha]
        fun_prop
      exact hcont.continuousAt.comp_continuousWithinAt (hg x₀ hx₀)
    exact ContinuousWithinAt.mul (ContinuousWithinAt.div hnum hden_c hden) hpot
  · have hg0 : g x₀ = 0 := le_antisymm (not_lt.mp hpos) hgx₀
    have hf0_eq : f x₀ = 0 := le_antisymm (hg0 ▸ hfg x₀ hx₀) hfx₀
    rw [ContinuousWithinAt, hf0_eq, hg0, volterraKernelF_zero_right,
      tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ x in 𝓝[s] x₀,
        ‖volterraKernelF q g₅ m_q σ a (f x) (g x)‖ ≤
          (1 / 2 : ℝ) * |axialPotential q g₅ m_q σ a (g x)| := by
      refine eventually_nhdsWithin_of_forall fun x hx ↦ ?_
      rw [Real.norm_eq_abs]
      exact abs_volterraKernelF_le_half_abs_potential (hf0 x hx) (hfg x hx)
    have hlim : Tendsto (fun x ↦ (1 / 2 : ℝ) * |axialPotential q g₅ m_q σ a (g x)|)
        (𝓝[s] x₀) (𝓝 0) := by
      have hcont : Continuous (fun y : ℝ ↦ (1 / 2 : ℝ) * |axialPotential q g₅ m_q σ a y|) :=
        continuous_const.mul (continuous_axialPotential q g₅ m_q σ a).abs
      have hcomp : ContinuousWithinAt
          (fun x ↦ (1 / 2 : ℝ) * |axialPotential q g₅ m_q σ a (g x)|) s x₀ :=
        hcont.continuousAt.comp_continuousWithinAt (hg x₀ hx₀)
      rw [ContinuousWithinAt, hg0, axialPotential_zero, abs_zero, mul_zero] at hcomp
      exact hcomp
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim

private lemma continuousOn_volterraKernelF_pos {q g₅ m_q σ a : ℝ} (hq : q ≠ 0) (ha : a ≠ 0) :
    ContinuousOn (volterraKernelF q g₅ m_q σ a).uncurry (Ioi 0 ×ˢ Ioi 0) := by
  rintro ⟨t₀, z₀⟩ ⟨_, hz₀⟩
  have hnum : ContinuousAt (fun p : ℝ × ℝ ↦ p.1 ^ 2 - p.2 ^ 2) (t₀, z₀) :=
    (continuous_fst.pow 2).continuousAt.sub (continuous_snd.pow 2).continuousAt
  have hden_cont : ContinuousAt (fun p : ℝ × ℝ ↦ 2 * p.2 ^ 2) (t₀, z₀) :=
    continuousAt_const.mul (continuous_snd.pow 2).continuousAt
  have hden : (2 * z₀ ^ 2 : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hz₀.ne')
  have hpot : ContinuousAt (fun p : ℝ × ℝ ↦ axialPotential q g₅ m_q σ a p.2) (t₀, z₀) := by
    have hcont : Continuous (axialPotential q g₅ m_q σ a) := by
      rw [axialPotential_def]
      simp_rw [axialReducedFactor_eq_cleared hq ha]
      fun_prop
    exact hcont.continuousAt.comp continuous_snd.continuousAt
  exact ((hnum.div hden_cont hden).mul hpot).continuousWithinAt

private lemma continuousOn_intervalIntegral_square {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ → ℝ → ℝ)
    (hg : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2)
      ((Icc a b ×ˢ Icc a b) ×ˢ Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ τ in p.2..p.1, g p.1 p.2 τ) (Icc a b ×ˢ Icc a b) := by
  let proj := Set.projIcc a b hab
  let G : (ℝ × ℝ) → ℝ → ℝ := fun p τ ↦ g (proj p.1) (proj p.2) (proj τ)
  have hmap : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
      (((proj p.1.1 : ℝ), (proj p.1.2 : ℝ)), (proj p.2 : ℝ))) := by fun_prop
  have hG : Continuous G.uncurry :=
    hg.comp_continuous hmap fun p ↦ ⟨⟨(proj p.1.1).2, (proj p.1.2).2⟩, (proj p.2).2⟩
  have hprim : Continuous fun p : ℝ × ℝ ↦ ∫ τ in p.2..p.1, G p τ := by
    have h1 : Continuous fun p : ℝ × ℝ ↦ ∫ τ in a..p.1, G p τ :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG continuous_fst
    have h2 : Continuous fun p : ℝ × ℝ ↦ ∫ τ in a..p.2, G p τ :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG continuous_snd
    have heq : (fun p : ℝ × ℝ ↦ ∫ τ in p.2..p.1, G p τ) =
        fun p : ℝ × ℝ ↦ (∫ τ in a..p.1, G p τ) - (∫ τ in a..p.2, G p τ) := by
      ext p
      have hint1 : IntervalIntegrable (G p) volume a p.2 :=
        (hG.comp (Continuous.prodMk_right p)).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (G p) volume p.2 p.1 :=
        (hG.comp (Continuous.prodMk_right p)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, add_sub_cancel_left]
    exact heq ▸ h1.sub h2
  refine hprim.continuousOn.congr fun p hp ↦ intervalIntegral.integral_congr fun τ hτ ↦ ?_
  simp [G, proj, Set.projIcc_of_mem hab hp.1, Set.projIcc_of_mem hab hp.2,
    Set.projIcc_of_mem hab (uIcc_subset_Icc hp.2 hp.1 hτ)]

private lemma intervalIntegral_triangular_swap_real {s t : ℝ} (hst : s ≤ t) (g : ℝ → ℝ → ℝ)
    (hg : ContinuousOn g.uncurry (Icc s t ×ˢ Icc s t)) :
    ∫ τ in s..t, ∫ σ in τ..t, g σ τ = ∫ σ in s..t, ∫ τ in s..σ, g σ τ := by
  classical
  let H : ℝ → ℝ → ℝ := fun τ σ ↦ if τ ≤ σ then g σ τ else 0
  have hH_meas : AEStronglyMeasurable H.uncurry (volume.restrict (uIoc s t ×ˢ uIoc s t)) := by
    have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
      (isClosed_le continuous_fst continuous_snd).measurableSet
    have hg_swap : ContinuousOn (fun p : ℝ × ℝ ↦ g p.2 p.1) (Icc s t ×ˢ Icc s t) :=
      hg.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
    have hint_on : IntegrableOn (fun p : ℝ × ℝ ↦ g p.2 p.1) (uIoc s t ×ˢ uIoc s t) volume :=
      (hg_swap.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono (uIoc_of_le hst ▸ Ioc_subset_Icc_self)
          (uIoc_of_le hst ▸ Ioc_subset_Icc_self))
    have h_eq : H.uncurry = Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2} (fun p ↦ g p.2 p.1) := by
      ext ⟨τ, σ⟩; simp [H, Set.indicator_apply]
    exact h_eq ▸ hint_on.aestronglyMeasurable.indicator hmeas_set
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg
  have hH_int : IntegrableOn H.uncurry (uIoc s t ×ˢ uIoc s t) volume := by
    have hfin : volume (uIoc s t ×ˢ uIoc s t) < ⊤ :=
      lt_of_le_of_lt (measure_mono (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
        (isCompact_uIcc.prod isCompact_uIcc).measure_lt_top
    refine Integrable.mono' (integrableOn_const (hs := hfin.ne) (C := max B 0)) hH_meas ?_
    refine ae_restrict_of_forall_mem (measurableSet_uIoc.prod measurableSet_uIoc)
      fun ⟨τ, σ⟩ hmem ↦ ?_
    rw [uIoc_of_le hst] at hmem
    dsimp [H, Function.uncurry]
    split_ifs
    · exact (hB (σ, τ) ⟨Ioc_subset_Icc_self hmem.2, Ioc_subset_Icc_self hmem.1⟩).trans
        (le_max_left _ _)
    · simp
  have hswap := intervalIntegral_intervalIntegral_swap (F := H) (a := s) (b := t) (c := s) (d := t)
    hH_int
  have hL : (∫ τ in s..t, ∫ σ in s..t, H τ σ) = ∫ τ in s..t, ∫ σ in τ..t, g σ τ := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ ↦ ?_)
    rw [uIoc_of_le hst] at hτ
    rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hτ.2,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_left hτ.1.le),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_iff.2 (show volume {σ : ℝ | ¬ σ ≠ τ} = 0 by simp)] with σ hσne hσ
    simp only [H, Set.indicator_apply, mem_Ioc]
    by_cases hle : τ ≤ σ
    · simp [hle, lt_of_le_of_ne hle (Ne.symm hσne), hσ.2]
    · simp [hle, not_lt.2 (le_of_not_ge hle)]
  have hR : (∫ σ in s..t, ∫ τ in s..t, H τ σ) = ∫ σ in s..t, ∫ τ in s..σ, g σ τ := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun σ hσ ↦ ?_)
    rw [uIoc_of_le hst] at hσ
    rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hσ.1.le,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_right hσ.2),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
    simp only [H, Set.indicator_apply, mem_Ioc]
    by_cases hle : τ ≤ σ <;> simp [hle, hτ.1]
  rw [← hL, ← hR, hswap]

/-- Iterated Volterra kernels $F_{n+1}(t, z)$ defined recursively by $F_1(t, z) = F(t, z)$ (index
`0`) and $F_{n+2}(t, z) = \int_z^t F_{n+1}(t, \xi) F(\xi, z)\,d\xi$ (index `n + 1`). -/
@[nolint defsWithUnderscore]
noncomputable def iteratedKernelF (q g₅ m_q σ a : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => volterraKernelF q g₅ m_q σ a
  | n + 1 => fun t z ↦
      ∫ ξ in z..t, iteratedKernelF q g₅ m_q σ a n t ξ * volterraKernelF q g₅ m_q σ a ξ z

/-- Recursive definitional characterization of `iteratedKernelF`. -/
theorem iteratedKernelF_def (q g₅ m_q σ a : ℝ) (n : ℕ) :
    iteratedKernelF q g₅ m_q σ a n =
      Nat.rec (volterraKernelF q g₅ m_q σ a)
        (fun _ ih t z ↦ ∫ ξ in z..t, ih t ξ * volterraKernelF q g₅ m_q σ a ξ z) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iteratedKernelF, ih]

/-- Base evaluation of `iteratedKernelF` at index `0`. -/
@[simp, grind =]
theorem iteratedKernelF_zero (q g₅ m_q σ a : ℝ) :
    iteratedKernelF q g₅ m_q σ a 0 = volterraKernelF q g₅ m_q σ a := by rfl

/-- Step recursion for `iteratedKernelF`. -/
theorem iteratedKernelF_succ (q g₅ m_q σ a : ℝ) (n : ℕ) (t z : ℝ) :
    iteratedKernelF q g₅ m_q σ a (n + 1) t z =
      ∫ ξ in z..t, iteratedKernelF q g₅ m_q σ a n t ξ * volterraKernelF q g₅ m_q σ a ξ z := by
  rfl

/-- Vanishing of `iteratedKernelF` along the diagonal `z = t` for positive iteration index. -/
@[simp, grind =]
theorem iteratedKernelF_self_succ (q g₅ m_q σ a : ℝ) (n : ℕ) (t : ℝ) :
    iteratedKernelF q g₅ m_q σ a (n + 1) t t = 0 := by
  simp [iteratedKernelF_succ]

/-- Vanishing of `iteratedKernelF` at `z = 0` for every iteration index. -/
@[simp, grind =]
theorem iteratedKernelF_zero_right (q g₅ m_q σ a : ℝ) (n : ℕ) (t : ℝ) :
    iteratedKernelF q g₅ m_q σ a n t 0 = 0 := by
  induction n with
  | zero => simp
  | succ n _ => simp [iteratedKernelF_succ]

private lemma continuousOn_iteratedKernelF_upper (q g₅ m_q σ a : ℝ) (hq : q ≠ 0) (ha : a ≠ 0)
    (n : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ContinuousOn (fun p : ℝ × ℝ ↦ iteratedKernelF q g₅ m_q σ a n (min p.1 p.2) p.2)
      (Icc 0 M ×ˢ Icc 0 M) := by
  induction n with
  | zero =>
    exact continuousOn_volterraKernelF_comp hq ha
      (continuous_fst.min continuous_snd).continuousOn continuous_snd.continuousOn
      (fun _ hp ↦ le_min hp.1.1 hp.2.1) (fun _ _ ↦ min_le_right _ _)
  | succ n ih =>
    let G : ℝ → ℝ → ℝ → ℝ := fun t z ξ ↦
      iteratedKernelF q g₅ m_q σ a n (min t (max t ξ)) (max t ξ) *
        volterraKernelF q g₅ m_q σ a (min ξ z) z
    have hG_cont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ G p.1.1 p.1.2 p.2)
        ((Icc 0 M ×ˢ Icc 0 M) ×ˢ Icc 0 M) := by
      have h1_map : ContinuousOn
          (fun p : (ℝ × ℝ) × ℝ ↦ (min p.1.1 (max p.1.1 p.2), max p.1.1 p.2))
          ((Icc 0 M ×ˢ Icc 0 M) ×ˢ Icc 0 M) := by fun_prop
      have h1 : ContinuousOn
          (fun p : (ℝ × ℝ) × ℝ ↦
            iteratedKernelF q g₅ m_q σ a n
              (min (min p.1.1 (max p.1.1 p.2)) (max p.1.1 p.2)) (max p.1.1 p.2))
          ((Icc 0 M ×ˢ Icc 0 M) ×ˢ Icc 0 M) :=
        ih.comp h1_map fun p hp ↦
          ⟨⟨le_min hp.1.1.1 (le_trans hp.1.1.1 (le_max_left _ _)),
              min_le_of_left_le hp.1.1.2⟩,
            ⟨le_trans hp.1.1.1 (le_max_left _ _), max_le hp.1.1.2 hp.2.2⟩⟩
      have h1' : ContinuousOn
          (fun p : (ℝ × ℝ) × ℝ ↦
            iteratedKernelF q g₅ m_q σ a n (min p.1.1 (max p.1.1 p.2)) (max p.1.1 p.2))
          ((Icc 0 M ×ˢ Icc 0 M) ×ˢ Icc 0 M) :=
        h1.congr fun p _ ↦ by
          dsimp only
          rw [min_eq_left (min_le_right p.1.1 (max p.1.1 p.2))]
      have h2 : ContinuousOn
          (fun p : (ℝ × ℝ) × ℝ ↦ volterraKernelF q g₅ m_q σ a (min p.2 p.1.2) p.1.2)
          ((Icc 0 M ×ˢ Icc 0 M) ×ˢ Icc 0 M) :=
        continuousOn_volterraKernelF_comp hq ha
          (continuous_snd.min (continuous_snd.comp continuous_fst)).continuousOn
          (continuous_snd.comp continuous_fst).continuousOn
          (fun _ hp ↦ le_min hp.2.1 hp.1.2.1) (fun _ _ ↦ min_le_right _ _)
      exact h1'.mul h2
    have hint_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ ξ in p.2..p.1, G p.1 p.2 ξ)
        (Icc 0 M ×ˢ Icc 0 M) :=
      continuousOn_intervalIntegral_square hM G hG_cont
    have hcomp_map : ContinuousOn (fun p : ℝ × ℝ ↦ (min p.1 p.2, p.2))
        (Icc 0 M ×ˢ Icc 0 M) := by fun_prop
    have hcomp : ContinuousOn
        (fun p : ℝ × ℝ ↦ ∫ ξ in p.2..(min p.1 p.2), G (min p.1 p.2) p.2 ξ)
        (Icc 0 M ×ˢ Icc 0 M) :=
      hint_cont.comp hcomp_map fun p hp ↦
        ⟨⟨le_min hp.1.1 hp.2.1, le_trans (min_le_right _ _) hp.2.2⟩, hp.2⟩
    refine hcomp.congr fun p hp ↦ ?_
    dsimp only
    rw [iteratedKernelF_succ]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_comm p.2 (min p.1 p.2), uIcc_of_le (min_le_right p.1 p.2)] at hξ
    simp only [G]
    rw [max_eq_right hξ.1, min_eq_left hξ.1, min_eq_left hξ.2]

private lemma continuousOn_iteratedKernelF_comp {α : Type*} [TopologicalSpace α]
    {q g₅ m_q σ a M : ℝ} (hq : q ≠ 0) (ha : a ≠ 0) (hM : 0 ≤ M) (n : ℕ)
    {f g : α → ℝ} {s : Set α} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hf0 : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) (hgM : ∀ x ∈ s, g x ≤ M) :
    ContinuousOn (fun x ↦ iteratedKernelF q g₅ m_q σ a n (f x) (g x)) s := by
  have hcomp := (continuousOn_iteratedKernelF_upper q g₅ m_q σ a hq ha n hM).comp
    (hf.prodMk hg) fun x hx ↦
      ⟨⟨hf0 x hx, (hfg x hx).trans (hgM x hx)⟩, ⟨(hf0 x hx).trans (hfg x hx), hgM x hx⟩⟩
  exact hcomp.congr fun x hx ↦ by rw [Function.comp_apply, min_eq_left (hfg x hx)]

private lemma continuousOn_iteratedKernelF_pos {q g₅ m_q σ a : ℝ} (hq : q ≠ 0) (ha : a ≠ 0)
    (n : ℕ) :
    ContinuousOn (iteratedKernelF q g₅ m_q σ a n).uncurry (Ioi 0 ×ˢ Ioi 0) := by
  induction n with
  | zero => exact continuousOn_volterraKernelF_pos hq ha
  | succ n ih =>
    rintro ⟨t₀, z₀⟩ ⟨ht₀, hz₀⟩
    set c : ℝ := min t₀ z₀ / 2
    set d : ℝ := max t₀ z₀ + 1
    have hc_pos : 0 < c := div_pos (lt_min ht₀ hz₀) two_pos
    have hcd : c ≤ d := by
      calc c ≤ min t₀ z₀ := half_le_self (le_min ht₀.le hz₀.le)
        _ ≤ max t₀ z₀ := min_le_max
        _ ≤ d := by linarith
    have hsub : Icc c d ×ˢ Icc c d ⊆ Ioi 0 ×ˢ Ioi 0 :=
      Set.prod_mono (fun _ hx ↦ lt_of_lt_of_le hc_pos hx.1)
        (fun _ hx ↦ lt_of_lt_of_le hc_pos hx.1)
    have hG : ContinuousOn
        (fun p : (ℝ × ℝ) × ℝ ↦
          iteratedKernelF q g₅ m_q σ a n p.1.1 p.2 * volterraKernelF q g₅ m_q σ a p.2 p.1.2)
        ((Icc c d ×ˢ Icc c d) ×ˢ Icc c d) := by
      have h1 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ iteratedKernelF q g₅ m_q σ a n p.1.1 p.2)
          ((Icc c d ×ˢ Icc c d) ×ˢ Icc c d) :=
        (ih.mono hsub).comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
          fun p hp ↦ ⟨hp.1.1, hp.2⟩
      have h2 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ volterraKernelF q g₅ m_q σ a p.2 p.1.2)
          ((Icc c d ×ˢ Icc c d) ×ˢ Icc c d) :=
        ((continuousOn_volterraKernelF_pos hq ha).mono hsub).comp
          (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).continuousOn
          fun p hp ↦ ⟨hp.2, hp.1.2⟩
      exact h1.mul h2
    have hint : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedKernelF q g₅ m_q σ a (n + 1) p.1 p.2)
        (Icc c d ×ˢ Icc c d) :=
      continuousOn_intervalIntegral_square hcd
        (fun t z ξ ↦ iteratedKernelF q g₅ m_q σ a n t ξ * volterraKernelF q g₅ m_q σ a ξ z) hG
    have hnhds : Icc c d ×ˢ Icc c d ∈ 𝓝 (t₀, z₀) := by
      refine prod_mem_nhds (Icc_mem_nhds ?_ ?_) (Icc_mem_nhds ?_ ?_)
      · calc c < min t₀ z₀ := half_lt_self (lt_min ht₀ hz₀)
          _ ≤ t₀ := min_le_left _ _
      · calc t₀ ≤ max t₀ z₀ := le_max_left _ _
          _ < d := by linarith
      · calc c < min t₀ z₀ := half_lt_self (lt_min ht₀ hz₀)
          _ ≤ z₀ := min_le_right _ _
      · calc z₀ ≤ max t₀ z₀ := le_max_right _ _
          _ < d := by linarith
    exact (hint.continuousAt hnhds).continuousWithinAt

/-- Left-composition recursion for `iteratedKernelF` on `0 ≤ t`, `0 ≤ z`. -/
theorem iteratedKernelF_succ_left {q g₅ m_q σ a : ℝ} (hq : q ≠ 0) (ha : a ≠ 0)
    (n : ℕ) {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) :
    iteratedKernelF q g₅ m_q σ a (n + 1) t z =
      ∫ ξ in z..t, volterraKernelF q g₅ m_q σ a t ξ * iteratedKernelF q g₅ m_q σ a n ξ z := by
  induction n generalizing t z with
  | zero => rfl
  | succ n ih =>
    by_cases hz0 : z = 0
    · subst hz0
      simp
    · have hz_pos : 0 < z := lt_of_le_of_ne hz (Ne.symm hz0)
      rcases le_total t z with htz | hzt
      · have hstep1 :
            iteratedKernelF q g₅ m_q σ a (n + 2) t z =
              ∫ ξ in t..z, ∫ η in t..ξ,
                volterraKernelF q g₅ m_q σ a t η *
                  iteratedKernelF q g₅ m_q σ a n (min η ξ) ξ *
                  volterraKernelF q g₅ m_q σ a ξ z := by
          rw [iteratedKernelF_succ, intervalIntegral.integral_symm t z]
          have hcongr :
              (∫ ξ in t..z,
                iteratedKernelF q g₅ m_q σ a (n + 1) t ξ * volterraKernelF q g₅ m_q σ a ξ z) =
                ∫ ξ in t..z, - ∫ η in t..ξ,
                  volterraKernelF q g₅ m_q σ a t η *
                    iteratedKernelF q g₅ m_q σ a n (min η ξ) ξ *
                    volterraKernelF q g₅ m_q σ a ξ z := by
            refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
            rw [uIcc_of_le htz] at hξ
            rw [ih ht (ht.trans hξ.1), intervalIntegral.integral_symm t ξ, neg_mul,
              ← intervalIntegral.integral_mul_const]
            refine congrArg Neg.neg (intervalIntegral.integral_congr fun η hη ↦ ?_)
            rw [uIcc_of_le hξ.1] at hη
            rw [min_eq_left hη.2]
          rw [hcongr, intervalIntegral.integral_neg, neg_neg]
        have hg_cont : ContinuousOn
            (fun p : ℝ × ℝ ↦
              volterraKernelF q g₅ m_q σ a t p.2 *
                iteratedKernelF q g₅ m_q σ a n (min p.2 p.1) p.1 *
                volterraKernelF q g₅ m_q σ a p.1 z)
            (Icc t z ×ˢ Icc t z) := by
          have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ volterraKernelF q g₅ m_q σ a t p.2)
              (Icc t z ×ˢ Icc t z) :=
            continuousOn_volterraKernelF_comp hq ha continuousOn_const continuous_snd.continuousOn
              (fun _ _ ↦ ht) (fun _ hp ↦ hp.2.1)
          have h2 : ContinuousOn
              (fun p : ℝ × ℝ ↦ iteratedKernelF q g₅ m_q σ a n (min p.2 p.1) p.1)
              (Icc t z ×ˢ Icc t z) :=
            (continuousOn_iteratedKernelF_upper q g₅ m_q σ a hq ha n hz).comp
              continuous_swap.continuousOn
              fun p hp ↦ ⟨⟨ht.trans hp.2.1, hp.2.2⟩, ⟨ht.trans hp.1.1, hp.1.2⟩⟩
          have h3 : ContinuousOn (fun p : ℝ × ℝ ↦ volterraKernelF q g₅ m_q σ a p.1 z)
              (Icc t z ×ˢ Icc t z) :=
            continuousOn_volterraKernelF_comp hq ha continuous_fst.continuousOn continuousOn_const
              (fun _ hp ↦ ht.trans hp.1.1) (fun _ hp ↦ hp.1.2)
          exact (h1.mul h2).mul h3
        rw [hstep1, ← intervalIntegral_triangular_swap_real htz
          (fun ξ η ↦ volterraKernelF q g₅ m_q σ a t η *
            iteratedKernelF q g₅ m_q σ a n (min η ξ) ξ * volterraKernelF q g₅ m_q σ a ξ z)
          hg_cont, intervalIntegral.integral_symm t z, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun η hη ↦ ?_
        rw [uIcc_of_le htz] at hη
        rw [intervalIntegral.integral_symm z η, neg_inj, iteratedKernelF_succ,
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
        rw [uIcc_comm z η, uIcc_of_le hη.2] at hξ
        rw [min_eq_left hξ.1]
        ring
      · have hsub : Icc z t ×ˢ Icc z t ⊆ Ioi 0 ×ˢ Ioi 0 :=
          Set.prod_mono (fun _ hx ↦ lt_of_lt_of_le hz_pos hx.1)
            (fun _ hx ↦ lt_of_lt_of_le hz_pos hx.1)
        have hstep1 :
            iteratedKernelF q g₅ m_q σ a (n + 2) t z =
              ∫ ξ in z..t, ∫ η in ξ..t,
                volterraKernelF q g₅ m_q σ a t η *
                  iteratedKernelF q g₅ m_q σ a n η ξ *
                  volterraKernelF q g₅ m_q σ a ξ z := by
          rw [iteratedKernelF_succ]
          refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
          rw [uIcc_of_le hzt] at hξ
          rw [ih (t := t) (z := ξ) ht (hz.trans hξ.1), ← intervalIntegral.integral_mul_const]
        have hg_cont : ContinuousOn
            (fun p : ℝ × ℝ ↦
              volterraKernelF q g₅ m_q σ a t p.1 *
                iteratedKernelF q g₅ m_q σ a n p.1 p.2 *
                volterraKernelF q g₅ m_q σ a p.2 z)
            (Icc z t ×ˢ Icc z t) := by
          have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ volterraKernelF q g₅ m_q σ a t p.1)
              (Icc z t ×ˢ Icc z t) :=
            ((continuousOn_volterraKernelF_pos hq ha).mono hsub).comp
              (continuousOn_const.prodMk continuous_fst.continuousOn)
              fun p hp ↦ ⟨⟨hzt, le_rfl⟩, hp.1⟩
          have h2 : ContinuousOn
              (fun p : ℝ × ℝ ↦ iteratedKernelF q g₅ m_q σ a n p.1 p.2)
              (Icc z t ×ˢ Icc z t) :=
            (continuousOn_iteratedKernelF_pos hq ha n).mono hsub
          have h3 : ContinuousOn (fun p : ℝ × ℝ ↦ volterraKernelF q g₅ m_q σ a p.2 z)
              (Icc z t ×ˢ Icc z t) :=
            ((continuousOn_volterraKernelF_pos hq ha).mono hsub).comp
              (continuous_snd.continuousOn.prodMk continuousOn_const)
              fun p hp ↦ ⟨hp.2, ⟨le_rfl, hzt⟩⟩
          exact (h1.mul h2).mul h3
        rw [hstep1, intervalIntegral_triangular_swap_real hzt
          (fun η ξ ↦ volterraKernelF q g₅ m_q σ a t η *
            iteratedKernelF q g₅ m_q σ a n η ξ * volterraKernelF q g₅ m_q σ a ξ z)
          hg_cont]
        refine intervalIntegral.integral_congr fun η _ ↦ ?_
        rw [iteratedKernelF_succ, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
        ring

/-! ### 2. Finite Iteration Identity for the Volterra–Fredholm Equation -/

/-- Finite `n`-step iteration identity for solutions of the Volterra–Fredholm integral equation on
`[0, z₀]`. -/
theorem volterraFredholm_iter_eq {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀)
    {A : ℝ → ℝ} (hA : ContinuousOn A (Icc 0 z₀))
    (hEq : ∀ t ∈ Icc 0 z₀,
      A t = (∫ z in z₀..t, volterraKernelF q g₅ m_q σ a t z * A z) -
        (1 / 2 : ℝ) * (∫ ξ in (0 : ℝ)..z₀, axialPotential q g₅ m_q σ a ξ * A ξ) + 1)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 z₀) :
    A t = (∫ z in z₀..t, iteratedKernelF q g₅ m_q σ a n t z * A z) +
      (1 - (1 / 2 : ℝ) * ∫ η in (0 : ℝ)..z₀, axialPotential q g₅ m_q σ a η * A η) *
        (1 + ∑ k ∈ Finset.range n, ∫ z in z₀..t, iteratedKernelF q g₅ m_q σ a k t z) := by
  set C : ℝ := 1 - (1 / 2 : ℝ) * ∫ η in (0 : ℝ)..z₀, axialPotential q g₅ m_q σ a η * A η
  have hEqC : ∀ x ∈ Icc 0 z₀,
      A x = (∫ z in z₀..x, volterraKernelF q g₅ m_q σ a x z * A z) + C := by
    intro x hx
    rw [hEq x hx]
    simp only [C]
    ring
  induction n generalizing t with
  | zero =>
    simp only [iteratedKernelF_zero, Finset.range_zero, Finset.sum_empty, add_zero, mul_one]
    exact hEqC t ht
  | succ n ih =>
    have hFn_slice : ContinuousOn (fun ξ ↦ iteratedKernelF q g₅ m_q σ a n t ξ) (Icc t z₀) :=
      continuousOn_iteratedKernelF_comp hq ha hz₀.le n continuousOn_const continuousOn_id
        (fun _ _ ↦ ht.1) (fun _ hξ ↦ hξ.1) (fun _ hξ ↦ hξ.2)
    have hH_cont : ContinuousOn
        (fun p : ℝ × ℝ ↦
          iteratedKernelF q g₅ m_q σ a n t p.2 *
            volterraKernelF q g₅ m_q σ a (min p.2 p.1) p.1 * A p.1)
        (Icc t z₀ ×ˢ Icc t z₀) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedKernelF q g₅ m_q σ a n t p.2)
          (Icc t z₀ ×ˢ Icc t z₀) :=
        hFn_slice.comp continuous_snd.continuousOn fun p hp ↦ hp.2
      have h2 : ContinuousOn
          (fun p : ℝ × ℝ ↦ volterraKernelF q g₅ m_q σ a (min p.2 p.1) p.1)
          (Icc t z₀ ×ˢ Icc t z₀) :=
        continuousOn_volterraKernelF_comp hq ha
          (continuous_snd.min continuous_fst).continuousOn continuous_fst.continuousOn
          (fun _ hp ↦ le_min (ht.1.trans hp.2.1) (ht.1.trans hp.1.1))
          (fun _ _ ↦ min_le_right _ _)
      have h3 : ContinuousOn (fun p : ℝ × ℝ ↦ A p.1) (Icc t z₀ ×ˢ Icc t z₀) :=
        (hA.mono (Icc_subset_Icc_left ht.1)).comp continuous_fst.continuousOn
          fun p hp ↦ hp.1
      exact (h1.mul h2).mul h3
    have hint1 : IntervalIntegrable
        (fun ξ ↦ ∫ z in z₀..ξ,
          iteratedKernelF q g₅ m_q σ a n t ξ * volterraKernelF q g₅ m_q σ a ξ z * A z)
        volume z₀ t := by
      have hc : ContinuousOn
          (fun ξ ↦ ∫ z in ξ..z₀,
            iteratedKernelF q g₅ m_q σ a n t ξ *
              volterraKernelF q g₅ m_q σ a (min ξ z) z * A z)
          (Icc t z₀) :=
        intervalIntegral.continuousOn_integral_of_continuousOn
          (F := fun z ξ ↦
            iteratedKernelF q g₅ m_q σ a n t ξ *
              volterraKernelF q g₅ m_q σ a (min ξ z) z * A z)
          hH_cont continuousOn_id continuousOn_const
          (fun _ hξ ↦ hξ) (fun _ _ ↦ ⟨ht.2, le_rfl⟩)
      have hc_neg : ContinuousOn
          (fun ξ ↦ ∫ z in z₀..ξ,
            iteratedKernelF q g₅ m_q σ a n t ξ * volterraKernelF q g₅ m_q σ a ξ z * A z)
          (Icc t z₀) := by
        refine hc.neg.congr fun ξ hξ ↦ ?_
        simp only [Pi.neg_apply]
        rw [intervalIntegral.integral_symm ξ z₀]
        refine congrArg Neg.neg (intervalIntegral.integral_congr fun z hz ↦ ?_)
        rw [uIcc_of_le hξ.2] at hz
        rw [min_eq_left hz.1]
      exact (hc_neg.mono (uIcc_comm z₀ t ▸ uIcc_of_le ht.2 ▸ Subset.rfl)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun ξ ↦ iteratedKernelF q g₅ m_q σ a n t ξ * C)
        volume z₀ t :=
      ((hFn_slice.mul continuousOn_const).mono
        (uIcc_comm z₀ t ▸ uIcc_of_le ht.2 ▸ Subset.rfl)).intervalIntegrable
    have hsub_eq :
        (∫ ξ in z₀..t, iteratedKernelF q g₅ m_q σ a n t ξ * A ξ) =
          (∫ ξ in z₀..t, ∫ z in z₀..ξ,
            iteratedKernelF q g₅ m_q σ a n t ξ * volterraKernelF q g₅ m_q σ a ξ z * A z) +
          ∫ ξ in z₀..t, iteratedKernelF q g₅ m_q σ a n t ξ * C := by
      rw [← intervalIntegral.integral_add hint1 hint2]
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_comm z₀ t, uIcc_of_le ht.2] at hξ
      have hξ_ab : ξ ∈ Icc 0 z₀ := ⟨ht.1.trans hξ.1, hξ.2⟩
      rw [hEqC ξ hξ_ab, mul_add, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      ring
    have hfubini :
        (∫ ξ in z₀..t, ∫ z in z₀..ξ,
          iteratedKernelF q g₅ m_q σ a n t ξ * volterraKernelF q g₅ m_q σ a ξ z * A z) =
          ∫ z in z₀..t, iteratedKernelF q g₅ m_q σ a (n + 1) t z * A z := by
      have hL :
          (∫ ξ in z₀..t, ∫ z in z₀..ξ,
            iteratedKernelF q g₅ m_q σ a n t ξ * volterraKernelF q g₅ m_q σ a ξ z * A z) =
            ∫ ξ in t..z₀, ∫ z in ξ..z₀,
              iteratedKernelF q g₅ m_q σ a n t ξ *
                volterraKernelF q g₅ m_q σ a (min ξ z) z * A z := by
        rw [intervalIntegral.integral_symm t z₀, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
        rw [uIcc_of_le ht.2] at hξ
        rw [intervalIntegral.integral_symm ξ z₀, neg_neg]
        refine intervalIntegral.integral_congr fun z hz ↦ ?_
        rw [uIcc_of_le hξ.2] at hz
        rw [min_eq_left hz.1]
      rw [hL, intervalIntegral_triangular_swap_real ht.2
        (fun z ξ ↦ iteratedKernelF q g₅ m_q σ a n t ξ *
          volterraKernelF q g₅ m_q σ a (min ξ z) z * A z)
        hH_cont, intervalIntegral.integral_symm t z₀, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [uIcc_of_le ht.2] at hz
      rw [intervalIntegral.integral_symm z t, neg_inj, iteratedKernelF_succ,
        ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_comm z t, uIcc_of_le hz.1] at hξ
      rw [min_eq_left hξ.2]
    rw [ih ht, hsub_eq, hfubini, intervalIntegral.integral_mul_const, Finset.sum_range_succ]
    ring

/-! ### 3. Factorial Bounds and Explicit Appendix A Kernel Estimates -/

/-- Simplex factorial bound on iterated kernels `iteratedKernelF`:
$|F_{n+1}(t, z)| \le \mathcal{F}^{n+1} \frac{(z - t)^n}{n!}$ for `0 ≤ t ≤ z ≤ z₀`. -/
theorem abs_iteratedKernelF_le {q g₅ m_q σ a z₀ 𝓕 : ℝ}
    (h𝓕0 : 0 ≤ 𝓕)
    (h𝓕 : ∀ t z, 0 ≤ t → t ≤ z → z ≤ z₀ → |volterraKernelF q g₅ m_q σ a t z| ≤ 𝓕)
    (n : ℕ) {t z : ℝ} (ht : 0 ≤ t) (htz : t ≤ z) (hz : z ≤ z₀) :
    |iteratedKernelF q g₅ m_q σ a n t z| ≤ 𝓕 ^ (n + 1) * (z - t) ^ n / n ! := by
  induction n generalizing t z with
  | zero =>
    simpa using h𝓕 t z ht htz hz
  | succ n ih =>
    rw [iteratedKernelF_succ, intervalIntegral.integral_symm t z, abs_neg]
    set B : ℝ := 𝓕 ^ (n + 2) / (n ! : ℝ)
    have hB : 0 ≤ B := by positivity
    have hbound : ∀ ξ ∈ Ι t z,
        ‖iteratedKernelF q g₅ m_q σ a n t ξ * volterraKernelF q g₅ m_q σ a ξ z‖ ≤
          B * (ξ - t) ^ n := by
      intro ξ hξ
      rw [uIoc_of_le htz] at hξ
      have hξt : t ≤ ξ := hξ.1.le
      have hξz : ξ ≤ z := hξ.2
      rw [Real.norm_eq_abs, abs_mul]
      calc |iteratedKernelF q g₅ m_q σ a n t ξ| * |volterraKernelF q g₅ m_q σ a ξ z|
          ≤ (𝓕 ^ (n + 1) * (ξ - t) ^ n / n !) * 𝓕 :=
            mul_le_mul (ih ht hξt (hξz.trans hz)) (h𝓕 ξ z (ht.trans hξt) hξz hz)
              (abs_nonneg _) (by positivity)
        _ = B * (ξ - t) ^ n := by
            simp only [B, pow_succ']
            ring
    have hint_g : IntervalIntegrable (fun ξ : ℝ ↦ B * (ξ - t) ^ n) volume t z :=
      (by fun_prop : Continuous fun ξ : ℝ ↦ B * (ξ - t) ^ n).intervalIntegrable t z
    have hnorm : ‖∫ ξ in t..z,
        iteratedKernelF q g₅ m_q σ a n t ξ * volterraKernelF q g₅ m_q σ a ξ z‖ ≤
        ∫ ξ in t..z, B * (ξ - t) ^ n :=
      intervalIntegral.norm_integral_le_of_norm_le htz
        (ae_of_all _ fun ξ hξ ↦ hbound ξ (uIoc_of_le htz ▸ hξ)) hint_g
    rw [Real.norm_eq_abs] at hnorm
    have hint_eval : (∫ ξ in t..z, B * (ξ - t) ^ n) = B * ((z - t) ^ (n + 1) / (n + 1)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ n) t, sub_self, integral_pow,
        zero_pow (Nat.succ_ne_zero n), sub_zero]
    refine hnorm.trans_eq ?_
    rw [hint_eval, Nat.factorial_succ]
    simp only [B]
    push_cast
    field_simp

private lemma abs_volterraKernelF_le_half_z₀_mul_abs_reduced {q g₅ m_q σ a z₀ t z : ℝ}
    (ht : 0 ≤ t) (htz : t ≤ z) (hz : z ≤ z₀) :
    |volterraKernelF q g₅ m_q σ a t z| ≤
      (z₀ / 2) * |axialReducedFactor q g₅ m_q σ a z| := by
  by_cases hz0 : z = 0
  · subst hz0
    simp only [volterraKernelF_zero_right, abs_zero]
    have hz₀0 : 0 ≤ z₀ := ht.trans (htz.trans hz)
    positivity
  · have hz_pos : 0 < z := lt_of_le_of_ne (ht.trans htz) (Ne.symm hz0)
    have hrew : volterraKernelF q g₅ m_q σ a t z =
        ((t ^ 2 - z ^ 2) / (2 * z)) * axialReducedFactor q g₅ m_q σ a z := by
      rw [volterraKernelF_apply, axialPotential_apply]
      field_simp
    rw [hrew, abs_mul]
    have hnum_nonneg : 0 ≤ z ^ 2 - t ^ 2 := by nlinarith
    have hfac : |(t ^ 2 - z ^ 2) / (2 * z)| ≤ z₀ / 2 := by
      rw [show (t ^ 2 - z ^ 2) / (2 * z) = -((z ^ 2 - t ^ 2) / (2 * z)) by ring,
        abs_neg, abs_of_nonneg (div_nonneg hnum_nonneg (by positivity))]
      rw [div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)

/-- Appendix A, First Case: when the quadratic condensate factor is bounded by `1` on `[0, z₀]`,
the Volterra kernel satisfies $|F(t, z)| \le z_0 / 2$ for `0 ≤ t ≤ z ≤ z₀`. -/
theorem abs_volterraKernelF_le_half_z₀ {q g₅ m_q σ a z₀ : ℝ}
    (hz₀ : 0 < z₀)
    (hBound : ∀ z ∈ Icc 0 z₀,
      g₅ ^ 2 * ((1 / (2 * q)) * a * m_q + (1 / (2 * a * q ^ 3)) * σ * z ^ 2) ^ 2 ≤ 1)
    {t z : ℝ} (ht : 0 ≤ t) (htz : t ≤ z) (hz : z ≤ z₀) :
    |volterraKernelF q g₅ m_q σ a t z| ≤ z₀ / 2 := by
  have hz_mem : z ∈ Icc 0 z₀ := ⟨ht.trans htz, hz⟩
  have hQ1 : g₅ ^ 2 * ((1 / (2 * q)) * a * m_q + (1 / (2 * a * q ^ 3)) * σ * z ^ 2) ^ 2 ≤ 1 :=
    hBound z hz_mem
  have hQ0 : 0 ≤ g₅ ^ 2 * ((1 / (2 * q)) * a * m_q + (1 / (2 * a * q ^ 3)) * σ * z ^ 2) ^ 2 := by
    positivity
  have hred : |axialReducedFactor q g₅ m_q σ a z| ≤ 1 := by
    rw [axialReducedFactor_apply, abs_le]
    constructor <;> linarith
  calc |volterraKernelF q g₅ m_q σ a t z|
      ≤ (z₀ / 2) * |axialReducedFactor q g₅ m_q σ a z| :=
        abs_volterraKernelF_le_half_z₀_mul_abs_reduced ht htz hz
    _ ≤ (z₀ / 2) * 1 := mul_le_mul_of_nonneg_left hred (by positivity)
    _ = z₀ / 2 := mul_one _

/-- Appendix A, Second Case: when `0 ≤ m_q * σ` and the quadratic condensate factor is at least `1`
on `[0, z₀]`, the Volterra kernel is bounded by its endpoint value at `z₀`. -/
theorem abs_volterraKernelF_le_endpoint {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀) (hmσ : 0 ≤ m_q * σ)
    (hBound : ∀ z ∈ Icc 0 z₀,
      1 ≤ g₅ ^ 2 * ((1 / (2 * q)) * a * m_q + (1 / (2 * a * q ^ 3)) * σ * z ^ 2) ^ 2)
    {t z : ℝ} (ht : 0 ≤ t) (htz : t ≤ z) (hz : z ≤ z₀) :
    |volterraKernelF q g₅ m_q σ a t z| ≤
      (z₀ / 2) * g₅ ^ 2 *
        ((1 / (2 * q)) * a * m_q + (1 / (2 * a * q ^ 3)) * σ * z₀ ^ 2) ^ 2 := by
  have hz_nonneg : 0 ≤ z := ht.trans htz
  have hQ1 : 1 ≤ g₅ ^ 2 * ((1 / (2 * q)) * a * m_q + (1 / (2 * a * q ^ 3)) * σ * z ^ 2) ^ 2 :=
    hBound z ⟨hz_nonneg, hz⟩
  have hdiff :
      g₅ ^ 2 * ((1 / (2 * q)) * a * m_q + (1 / (2 * a * q ^ 3)) * σ * z ^ 2) ^ 2 ≤
        g₅ ^ 2 * ((1 / (2 * q)) * a * m_q + (1 / (2 * a * q ^ 3)) * σ * z₀ ^ 2) ^ 2 := by
    have hsub :
        g₅ ^ 2 * ((1 / (2 * q)) * a * m_q + (1 / (2 * a * q ^ 3)) * σ * z₀ ^ 2) ^ 2 -
          g₅ ^ 2 * ((1 / (2 * q)) * a * m_q + (1 / (2 * a * q ^ 3)) * σ * z ^ 2) ^ 2 =
          g₅ ^ 2 * (m_q * σ) * (z₀ ^ 2 - z ^ 2) / (2 * q ^ 4) +
            g₅ ^ 2 * σ ^ 2 * (z₀ ^ 4 - z ^ 4) / (4 * a ^ 2 * q ^ 6) := by
      field_simp
      ring
    have hz2 : 0 ≤ z₀ ^ 2 - z ^ 2 := by nlinarith
    have hz4 : 0 ≤ z₀ ^ 4 - z ^ 4 := by nlinarith [sq_nonneg z, sq_nonneg z₀]
    have h1 : 0 ≤ g₅ ^ 2 * (m_q * σ) * (z₀ ^ 2 - z ^ 2) / (2 * q ^ 4) := by positivity
    have h2 : 0 ≤ g₅ ^ 2 * σ ^ 2 * (z₀ ^ 4 - z ^ 4) / (4 * a ^ 2 * q ^ 6) := by positivity
    linarith
  have hred : |axialReducedFactor q g₅ m_q σ a z| ≤
      g₅ ^ 2 * ((1 / (2 * q)) * a * m_q + (1 / (2 * a * q ^ 3)) * σ * z₀ ^ 2) ^ 2 := by
    rw [axialReducedFactor_apply, abs_of_nonneg (sub_nonneg.mpr hQ1)]
    linarith
  calc |volterraKernelF q g₅ m_q σ a t z|
      ≤ (z₀ / 2) * |axialReducedFactor q g₅ m_q σ a z| :=
        abs_volterraKernelF_le_half_z₀_mul_abs_reduced ht htz hz
    _ ≤ (z₀ / 2) *
          (g₅ ^ 2 * ((1 / (2 * q)) * a * m_q + (1 / (2 * a * q ^ 3)) * σ * z₀ ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hred (by positivity)
    _ = (z₀ / 2) * g₅ ^ 2 *
          ((1 / (2 * q)) * a * m_q + (1 / (2 * a * q ^ 3)) * σ * z₀ ^ 2) ^ 2 := by ring

/-- Explicit unconditional uniform upper bound $\mathcal{F}$ for $|F(t, z)|$ on
`0 ≤ t ≤ z ≤ z₀`. -/
@[nolint defsWithUnderscore]
noncomputable def explicitKernelBound (q g₅ m_q σ a z₀ : ℝ) : ℝ :=
  (z₀ / 2) * max 1
    (max (g₅ ^ 2 * ((1 / (2 * q)) * a * m_q) ^ 2)
      (g₅ ^ 2 * ((1 / (2 * q)) * a * m_q + (1 / (2 * a * q ^ 3)) * σ * z₀ ^ 2) ^ 2))

/-- Definitional equation for `explicitKernelBound`. -/
theorem explicitKernelBound_def :
    explicitKernelBound = fun q g₅ m_q σ a z₀ : ℝ ↦
      (z₀ / 2) * max 1
        (max (g₅ ^ 2 * ((1 / (2 * q)) * a * m_q) ^ 2)
          (g₅ ^ 2 * ((1 / (2 * q)) * a * m_q +
            (1 / (2 * a * q ^ 3)) * σ * z₀ ^ 2) ^ 2)) := by rfl

/-- Evaluation lemma for `explicitKernelBound`. -/
@[simp, grind =]
theorem explicitKernelBound_apply (q g₅ m_q σ a z₀ : ℝ) :
    explicitKernelBound q g₅ m_q σ a z₀ =
      (z₀ / 2) * max 1
        (max (g₅ ^ 2 * ((1 / (2 * q)) * a * m_q) ^ 2)
          (g₅ ^ 2 * ((1 / (2 * q)) * a * m_q +
            (1 / (2 * a * q ^ 3)) * σ * z₀ ^ 2) ^ 2)) := by rfl

/-- Non-negativity of `explicitKernelBound` for `0 < z₀`. -/
theorem explicitKernelBound_nonneg {q g₅ m_q σ a z₀ : ℝ} (hz₀ : 0 < z₀) :
    0 ≤ explicitKernelBound q g₅ m_q σ a z₀ := by
  rw [explicitKernelBound_apply]
  exact mul_nonneg (by positivity) (le_max_of_le_left zero_le_one)

/-- Uniform upper bound $|F(t, z)| \le \mathrm{explicitKernelBound}(q, g_5, m_q, \sigma, a, z_0)$
for all `0 ≤ t ≤ z ≤ z₀`. -/
theorem abs_volterraKernelF_le_explicitKernelBound {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀)
    {t z : ℝ} (ht : 0 ≤ t) (htz : t ≤ z) (hz : z ≤ z₀) :
    |volterraKernelF q g₅ m_q σ a t z| ≤ explicitKernelBound q g₅ m_q σ a z₀ := by
  set α : ℝ := (1 / (2 * q)) * a * m_q
  set β : ℝ := (1 / (2 * a * q ^ 3)) * σ
  have hz_nonneg : 0 ≤ z := ht.trans htz
  have hz_sq : z ^ 2 ≤ z₀ ^ 2 := by nlinarith
  have hquad : g₅ ^ 2 * (α + β * z ^ 2) ^ 2 ≤
      max (g₅ ^ 2 * α ^ 2) (g₅ ^ 2 * (α + β * z₀ ^ 2) ^ 2) := by
    have hsq_le : (α + β * z ^ 2) ^ 2 ≤ max (α ^ 2) ((α + β * z₀ ^ 2) ^ 2) := by
      rcases le_total 0 β with hβ | hβ
      · have hlo : α ≤ α + β * z ^ 2 := by nlinarith [sq_nonneg z]
        have hhi : α + β * z ^ 2 ≤ α + β * z₀ ^ 2 := by nlinarith
        rcases le_total 0 (α + β * z ^ 2) with hs | hs
        · have : (α + β * z ^ 2) ^ 2 ≤ (α + β * z₀ ^ 2) ^ 2 := by nlinarith
          exact this.trans (le_max_right _ _)
        · have : (α + β * z ^ 2) ^ 2 ≤ α ^ 2 := by nlinarith
          exact this.trans (le_max_left _ _)
      · have hlo : α + β * z₀ ^ 2 ≤ α + β * z ^ 2 := by nlinarith
        have hhi : α + β * z ^ 2 ≤ α := by nlinarith [sq_nonneg z]
        rcases le_total 0 (α + β * z ^ 2) with hs | hs
        · have : (α + β * z ^ 2) ^ 2 ≤ α ^ 2 := by nlinarith
          exact this.trans (le_max_left _ _)
        · have : (α + β * z ^ 2) ^ 2 ≤ (α + β * z₀ ^ 2) ^ 2 := by nlinarith
          exact this.trans (le_max_right _ _)
    rw [← mul_max_of_nonneg _ _ (sq_nonneg g₅)]
    exact mul_le_mul_of_nonneg_left hsq_le (sq_nonneg g₅)
  have hQ0 : 0 ≤ g₅ ^ 2 * ((a ^ 2 * q ^ 2 * m_q + σ * z ^ 2) / (2 * a * q ^ 3)) ^ 2 := by
    positivity
  have hq_eq : (a ^ 2 * q ^ 2 * m_q + σ * z ^ 2) / (2 * a * q ^ 3) = α + β * z ^ 2 := by
    simp only [α, β]
    field_simp
  have hred : |axialReducedFactor q g₅ m_q σ a z| ≤
      max 1 (max (g₅ ^ 2 * α ^ 2) (g₅ ^ 2 * (α + β * z₀ ^ 2) ^ 2)) := by
    rw [axialReducedFactor_eq_cleared hq ha, abs_le]
    constructor
    · linarith [le_max_left (1 : ℝ) (max (g₅ ^ 2 * α ^ 2) (g₅ ^ 2 * (α + β * z₀ ^ 2) ^ 2))]
    · rw [hq_eq]
      linarith [hquad.trans (le_max_right (1 : ℝ)
        (max (g₅ ^ 2 * α ^ 2) (g₅ ^ 2 * (α + β * z₀ ^ 2) ^ 2)))]
  calc |volterraKernelF q g₅ m_q σ a t z|
      ≤ (z₀ / 2) * |axialReducedFactor q g₅ m_q σ a z| :=
        abs_volterraKernelF_le_half_z₀_mul_abs_reduced ht htz hz
    _ ≤ explicitKernelBound q g₅ m_q σ a z₀ :=
        mul_le_mul_of_nonneg_left hred (by positivity)

/-! ### 4. Fredholm Kernel Function and Bridge to Volterra Resolvent Theory -/

/-- Degenerate-kernel Fredholm function
$K(t) = 1 + \int_{z_0}^t \sum_{n=0}^{\infty} F_{n+1}(t, z)\,dz$. -/
@[nolint defsWithUnderscore]
noncomputable def fredholmKernelK (q g₅ m_q σ a z₀ t : ℝ) : ℝ :=
  1 + ∫ z in z₀..t, ∑' n : ℕ, iteratedKernelF q g₅ m_q σ a n t z

/-- Definitional equation for `fredholmKernelK`. -/
theorem fredholmKernelK_def :
    fredholmKernelK = fun q g₅ m_q σ a z₀ t : ℝ ↦
      1 + ∫ z in z₀..t, ∑' n : ℕ, iteratedKernelF q g₅ m_q σ a n t z := by rfl

/-- Evaluation lemma for `fredholmKernelK`. -/
@[simp, grind =]
theorem fredholmKernelK_apply (q g₅ m_q σ a z₀ t : ℝ) :
    fredholmKernelK q g₅ m_q σ a z₀ t =
      1 + ∫ z in z₀..t, ∑' n : ℕ, iteratedKernelF q g₅ m_q σ a n t z := by rfl

/-- Evaluation of `fredholmKernelK` at `t = z₀`. -/
@[grind =]
theorem fredholmKernelK_self (q g₅ m_q σ a z₀ : ℝ) :
    fredholmKernelK q g₅ m_q σ a z₀ z₀ = 1 := by simp

private noncomputable def revClampedKernel (q g₅ m_q σ a z₀ s τ : ℝ) : ℝ :=
  if τ ≤ s ∧ τ < z₀ then volterraKernelF q g₅ m_q σ a (z₀ - s) (z₀ - τ) else 0

private lemma revClampedKernel_eq_of_le {q g₅ m_q σ a z₀ s τ : ℝ} (hτs : τ ≤ s) (hsz₀ : s ≤ z₀) :
    revClampedKernel q g₅ m_q σ a z₀ s τ = volterraKernelF q g₅ m_q σ a (z₀ - s) (z₀ - τ) := by
  by_cases hτz₀ : τ < z₀
  · simp [revClampedKernel, hτs, hτz₀]
  · have hτ_eq : τ = z₀ := le_antisymm (hτs.trans hsz₀) (not_lt.mp hτz₀)
    have hs_eq : s = z₀ := le_antisymm hsz₀ (hτ_eq ▸ hτs)
    simp [revClampedKernel, hτ_eq, hs_eq]

private lemma revClampedKernel_eq_min {q g₅ m_q σ a z₀ s τ : ℝ} (hτ : τ ∈ Icc 0 z₀) :
    revClampedKernel q g₅ m_q σ a z₀ s τ =
      volterraKernelF q g₅ m_q σ a (min (z₀ - s) (z₀ - τ)) (z₀ - τ) := by
  rw [revClampedKernel]
  split_ifs with h
  · rw [min_eq_left (sub_le_sub_left h.1 z₀)]
  · by_cases hτz₀ : τ < z₀
    · have hst : s < τ := not_le.mp fun hle ↦ h ⟨hle, hτz₀⟩
      rw [min_eq_right (sub_le_sub_left hst.le z₀), volterraKernelF_self]
    · have hτ_eq : τ = z₀ := le_antisymm hτ.2 (not_lt.mp hτz₀)
      simp [hτ_eq]

private lemma continuousOn_revClampedKernel (q g₅ m_q σ a z₀ : ℝ)
    (hq : q ≠ 0) (ha : a ≠ 0) :
    ContinuousOn (revClampedKernel q g₅ m_q σ a z₀).uncurry (Icc 0 z₀ ×ˢ Icc 0 z₀) := by
  have hcomp : ContinuousOn
      (fun p : ℝ × ℝ ↦ volterraKernelF q g₅ m_q σ a (min (z₀ - p.1) (z₀ - p.2)) (z₀ - p.2))
      (Icc 0 z₀ ×ˢ Icc 0 z₀) :=
    continuousOn_volterraKernelF_comp hq ha
      ((continuous_const.sub continuous_fst).min
        (continuous_const.sub continuous_snd)).continuousOn
      (continuous_const.sub continuous_snd).continuousOn
      (fun _ hp ↦ le_min (sub_nonneg.mpr hp.1.2) (sub_nonneg.mpr hp.2.2))
      (fun _ _ ↦ min_le_right _ _)
  exact hcomp.congr fun p hp ↦ revClampedKernel_eq_min hp.2

private noncomputable def revOpKernel (q g₅ m_q σ a z₀ s τ : ℝ) : ℝ →L[ℝ] ℝ :=
  (-revClampedKernel q g₅ m_q σ a z₀ s τ) • ContinuousLinearMap.id ℝ ℝ

private noncomputable def fwdOpKernel (q g₅ m_q σ a t z : ℝ) : ℝ →L[ℝ] ℝ :=
  volterraKernelF q g₅ m_q σ a t z • ContinuousLinearMap.id ℝ ℝ

private lemma continuousOn_revOpKernel (q g₅ m_q σ a z₀ : ℝ) (hq : q ≠ 0) (ha : a ≠ 0) :
    ContinuousOn (revOpKernel q g₅ m_q σ a z₀).uncurry (Icc 0 z₀ ×ˢ Icc 0 z₀) :=
  (continuousOn_revClampedKernel q g₅ m_q σ a z₀ hq ha).neg.smul continuousOn_const

private lemma continuousOn_fwdOpKernel (q g₅ m_q σ a z₀ : ℝ)
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀) :
    ContinuousOn (fwdOpKernel q g₅ m_q σ a).uncurry (Icc z₀ (2 * z₀) ×ˢ Icc z₀ (2 * z₀)) := by
  have hsub : Icc z₀ (2 * z₀) ×ˢ Icc z₀ (2 * z₀) ⊆ Ioi 0 ×ˢ Ioi 0 :=
    Set.prod_mono (fun _ hx ↦ lt_of_lt_of_le hz₀ hx.1) (fun _ hx ↦ lt_of_lt_of_le hz₀ hx.1)
  exact ((continuousOn_volterraKernelF_pos hq ha).mono hsub).smul continuousOn_const

private lemma iteratedVolterraKernel_revOpKernel {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (n : ℕ) {s τ : ℝ} (hτ : 0 ≤ τ) (hτs : τ ≤ s) (hs : s ≤ z₀) :
    iteratedVolterraKernel (revOpKernel q g₅ m_q σ a z₀) n s τ =
      (-iteratedKernelF q g₅ m_q σ a n (z₀ - s) (z₀ - τ)) • ContinuousLinearMap.id ℝ ℝ := by
  induction n generalizing s τ with
  | zero =>
    rw [iteratedVolterraKernel_zero, iteratedKernelF_zero]
    simp [revOpKernel, revClampedKernel_eq_of_le hτs hs]
  | succ n ih =>
    rw [iteratedVolterraKernel_succ]
    have hcongr :
        (∫ ξ in τ..s,
          revOpKernel q g₅ m_q σ a z₀ s ξ ∘L
            iteratedVolterraKernel (revOpKernel q g₅ m_q σ a z₀) n ξ τ) =
          ∫ ξ in τ..s,
            (volterraKernelF q g₅ m_q σ a (z₀ - s) (z₀ - ξ) *
              iteratedKernelF q g₅ m_q σ a n (z₀ - ξ) (z₀ - τ)) •
              ContinuousLinearMap.id ℝ ℝ := by
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le hτs] at hξ
      rw [ih hτ hξ.1 (hξ.2.trans hs)]
      ext
      simp only [revOpKernel, revClampedKernel_eq_of_le hξ.2 hs, ContinuousLinearMap.comp_apply,
        smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
    rw [hcongr, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_comp_sub_left
        (fun η ↦ volterraKernelF q g₅ m_q σ a (z₀ - s) η *
          iteratedKernelF q g₅ m_q σ a n η (z₀ - τ)),
      intervalIntegral.integral_symm (z₀ - τ) (z₀ - s),
      ← iteratedKernelF_succ_left hq ha n (sub_nonneg.mpr hs) (sub_nonneg.mpr (hτs.trans hs))]

private lemma iteratedVolterraKernel_fwdOpKernel {q g₅ m_q σ a : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (n : ℕ) {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) :
    iteratedVolterraKernel (fwdOpKernel q g₅ m_q σ a) n t z =
      iteratedKernelF q g₅ m_q σ a n t z • ContinuousLinearMap.id ℝ ℝ := by
  induction n generalizing t z with
  | zero => rfl
  | succ n ih =>
    rw [iteratedVolterraKernel_succ]
    have hcongr :
        (∫ ξ in z..t,
          fwdOpKernel q g₅ m_q σ a t ξ ∘L
            iteratedVolterraKernel (fwdOpKernel q g₅ m_q σ a) n ξ z) =
          ∫ ξ in z..t,
            (volterraKernelF q g₅ m_q σ a t ξ * iteratedKernelF q g₅ m_q σ a n ξ z) •
              ContinuousLinearMap.id ℝ ℝ := by
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      have hξ0 : 0 ≤ ξ := by
        rcases le_total z t with hzt | htz
        · rw [uIcc_of_le hzt] at hξ
          exact hz.trans hξ.1
        · rw [uIcc_comm z t, uIcc_of_le htz] at hξ
          exact ht.trans hξ.1
      rw [ih hξ0 hz]
      ext
      simp only [fwdOpKernel, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
    rw [hcongr, intervalIntegral.integral_smul_const, ← iteratedKernelF_succ_left hq ha n ht hz]

private lemma fredholmKernelK_eq_revOpKernel
    {q g₅ m_q σ a z₀ : ℝ} (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀)
    {t : ℝ} (ht : t ∈ Icc 0 z₀) :
    fredholmKernelK q g₅ m_q σ a z₀ t =
      volterraNeumannSolution (revOpKernel q g₅ m_q σ a z₀) 0 (fun _ ↦ 1) (z₀ - t) := by
  have hK := continuousOn_revOpKernel q g₅ m_q σ a z₀ hq ha
  have hs_mem : z₀ - t ∈ Icc 0 z₀ := ⟨sub_nonneg.mpr ht.2, sub_le_self z₀ ht.1⟩
  have hneumann := volterraNeumannSolution_eq_add_integral_volterraResolventKernel
    hz₀.le hK (continuousOn_const (c := (1 : ℝ))) hs_mem
  rw [hneumann]
  have hint_eq :
      (∫ τ in (0 : ℝ)..(z₀ - t),
        volterraResolventKernel (revOpKernel q g₅ m_q σ a z₀) (z₀ - t) τ 1) =
        ∫ τ in (0 : ℝ)..(z₀ - t), - ∑' n : ℕ, iteratedKernelF q g₅ m_q σ a n t (z₀ - τ) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hs_mem.1] at hτ
    have hsum := summable_iteratedVolterraKernel hz₀.le hK hs_mem ⟨hτ.1, hτ.2.trans hs_mem.2⟩
    rw [volterraResolventKernel_apply]
    change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
      (∑' n : ℕ, iteratedVolterraKernel (revOpKernel q g₅ m_q σ a z₀) n (z₀ - t) τ) = _
    rw [(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).map_tsum hsum, ← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    rw [iteratedVolterraKernel_revOpKernel hq ha n hτ.1 hτ.2 hs_mem.2]
    simp
  rw [hint_eq, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left (fun z ↦ ∑' n : ℕ, iteratedKernelF q g₅ m_q σ a n t z),
    sub_zero, sub_sub_cancel, intervalIntegral.integral_symm z₀ t, ← sub_eq_add_neg, sub_neg_eq_add]
  rfl

/-- Representation of `fredholmKernelK` on `[0, z₀]` via the time-reversed Volterra Neumann
series `MeasureTheory.volterraNeumannSolution` at `z₀ - t`. -/
theorem fredholmKernelK_eq_volterraNeumannSolution_left
    {q g₅ m_q σ a z₀ : ℝ} (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀)
    {t : ℝ} (ht : t ∈ Icc 0 z₀) :
    fredholmKernelK q g₅ m_q σ a z₀ t =
      volterraNeumannSolution
        (fun s τ ↦
          (-(if τ ≤ s ∧ τ < z₀ then
            volterraKernelF q g₅ m_q σ a (z₀ - s) (z₀ - τ) else 0)) •
            ContinuousLinearMap.id ℝ ℝ)
        0 (fun _ ↦ 1) (z₀ - t) :=
  fredholmKernelK_eq_revOpKernel hq ha hz₀ ht

private lemma fredholmKernelK_eq_fwdOpKernel
    {q g₅ m_q σ a z₀ : ℝ} (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀)
    {t : ℝ} (ht : t ∈ Icc z₀ (2 * z₀)) :
    fredholmKernelK q g₅ m_q σ a z₀ t =
      volterraNeumannSolution (fwdOpKernel q g₅ m_q σ a) z₀ (fun _ ↦ 1) t := by
  have hz₀2 : z₀ ≤ 2 * z₀ := by linarith
  have hK := continuousOn_fwdOpKernel q g₅ m_q σ a z₀ hq ha hz₀
  have hneumann := volterraNeumannSolution_eq_add_integral_volterraResolventKernel
    hz₀2 hK (continuousOn_const (c := (1 : ℝ))) ht
  rw [hneumann]
  have hint_eq :
      (∫ z in z₀..t, volterraResolventKernel (fwdOpKernel q g₅ m_q σ a) t z 1) =
        ∫ z in z₀..t, ∑' n : ℕ, iteratedKernelF q g₅ m_q σ a n t z := by
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [uIcc_of_le ht.1] at hz
    have hz_mem : z ∈ Icc z₀ (2 * z₀) := ⟨hz.1, hz.2.trans ht.2⟩
    have hsum := summable_iteratedVolterraKernel hz₀2 hK ht hz_mem
    rw [volterraResolventKernel_apply]
    change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
      (∑' n : ℕ, iteratedVolterraKernel (fwdOpKernel q g₅ m_q σ a) n t z) = _
    rw [(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).map_tsum hsum]
    refine tsum_congr fun n ↦ ?_
    rw [iteratedVolterraKernel_fwdOpKernel hq ha n (hz₀.le.trans ht.1) (hz₀.le.trans hz.1)]
    simp
  rw [hint_eq]
  rfl

/-- Representation of `fredholmKernelK` on `[z₀, 2 * z₀]` via the Volterra Neumann series
`MeasureTheory.volterraNeumannSolution` anchored at `z₀`. -/
theorem fredholmKernelK_eq_volterraNeumannSolution_right
    {q g₅ m_q σ a z₀ : ℝ} (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀)
    {t : ℝ} (ht : t ∈ Icc z₀ (2 * z₀)) :
    fredholmKernelK q g₅ m_q σ a z₀ t =
      volterraNeumannSolution
        (fun t' z' ↦ volterraKernelF q g₅ m_q σ a t' z' • ContinuousLinearMap.id ℝ ℝ)
        z₀ (fun _ ↦ 1) t :=
  fredholmKernelK_eq_fwdOpKernel hq ha hz₀ ht

/-- Continuity of `fredholmKernelK q g₅ m_q σ a z₀` on `[0, 2 * z₀]` (hence on `[0, z₀]`). -/
theorem continuousOn_fredholmKernelK {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀) :
    ContinuousOn (fredholmKernelK q g₅ m_q σ a z₀) (Icc 0 (2 * z₀)) := by
  have hleft : ContinuousOn (fredholmKernelK q g₅ m_q σ a z₀) (Icc 0 z₀) := by
    have hneum := continuousOn_volterraNeumannSolution hz₀.le
      (continuousOn_revOpKernel q g₅ m_q σ a z₀ hq ha) (continuousOn_const (c := (1 : ℝ)))
    have hcomp : ContinuousOn
        (fun t ↦ volterraNeumannSolution (revOpKernel q g₅ m_q σ a z₀) 0 (fun _ ↦ 1) (z₀ - t))
        (Icc 0 z₀) :=
      hneum.comp (continuousOn_const.sub continuousOn_id)
        fun t ht ↦ ⟨sub_nonneg.mpr ht.2, sub_le_self z₀ ht.1⟩
    exact hcomp.congr fun t ht ↦ fredholmKernelK_eq_revOpKernel hq ha hz₀ ht
  have hright : ContinuousOn (fredholmKernelK q g₅ m_q σ a z₀) (Icc z₀ (2 * z₀)) := by
    have hz₀2 : z₀ ≤ 2 * z₀ := by linarith
    have hneum := continuousOn_volterraNeumannSolution hz₀2
      (continuousOn_fwdOpKernel q g₅ m_q σ a z₀ hq ha hz₀) (continuousOn_const (c := (1 : ℝ)))
    exact hneum.congr fun t ht ↦ fredholmKernelK_eq_fwdOpKernel hq ha hz₀ ht
  have hunion : Icc (0 : ℝ) (2 * z₀) = Icc 0 z₀ ∪ Icc z₀ (2 * z₀) :=
    (Icc_union_Icc_eq_Icc hz₀.le (by linarith)).symm
  rw [hunion]
  exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc

/-- Volterra integral equation satisfied by `fredholmKernelK` on `[0, 2 * z₀]` in terms of
`volterraKernelF`. -/
theorem fredholmKernelK_volterra_eq {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀)
    {t : ℝ} (ht : t ∈ Icc 0 (2 * z₀)) :
    fredholmKernelK q g₅ m_q σ a z₀ t =
      1 + ∫ z in z₀..t,
        volterraKernelF q g₅ m_q σ a t z * fredholmKernelK q g₅ m_q σ a z₀ z := by
  rcases le_total t z₀ with htz₀ | hz₀t
  · have ht1 : t ∈ Icc 0 z₀ := ⟨ht.1, htz₀⟩
    have hs1 : z₀ - t ∈ Icc 0 z₀ := ⟨sub_nonneg.mpr htz₀, sub_le_self z₀ ht.1⟩
    have hsol := isVolterraSecondKindSolutionOn_volterraNeumannSolution hz₀.le
      (continuousOn_revOpKernel q g₅ m_q σ a z₀ hq ha) (continuousOn_const (c := (1 : ℝ)))
    have heq := eq_add_of_sub_eq (hsol.2 (z₀ - t) hs1)
    dsimp only at heq
    rw [← fredholmKernelK_eq_revOpKernel hq ha hz₀ ht1] at heq
    have hint :
        volterraOp (revOpKernel q g₅ m_q σ a z₀) 0
            (volterraNeumannSolution (revOpKernel q g₅ m_q σ a z₀) 0 (fun _ ↦ 1)) (z₀ - t) =
          ∫ z in z₀..t, volterraKernelF q g₅ m_q σ a t z * fredholmKernelK q g₅ m_q σ a z₀ z := by
      rw [volterraOp_apply]
      have hcongr :
          (∫ τ in (0 : ℝ)..(z₀ - t),
            revOpKernel q g₅ m_q σ a z₀ (z₀ - t) τ
              (volterraNeumannSolution (revOpKernel q g₅ m_q σ a z₀) 0 (fun _ ↦ 1) τ)) =
            ∫ τ in (0 : ℝ)..(z₀ - t),
              - (volterraKernelF q g₅ m_q σ a t (z₀ - τ) *
                fredholmKernelK q g₅ m_q σ a z₀ (z₀ - τ)) := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le hs1.1] at hτ
        have hτ_mem : z₀ - τ ∈ Icc 0 z₀ :=
          ⟨sub_nonneg.mpr (hτ.2.trans hs1.2), sub_le_self z₀ hτ.1⟩
        have hτ_eq := fredholmKernelK_eq_revOpKernel
          (g₅ := g₅) (m_q := m_q) (σ := σ) hq ha hz₀ hτ_mem
        rw [sub_sub_cancel] at hτ_eq
        rw [← hτ_eq]
        simp [revOpKernel, revClampedKernel_eq_of_le hτ.2 hs1.2]
      rw [hcongr, intervalIntegral.integral_neg,
        intervalIntegral.integral_comp_sub_left
          (fun z ↦ volterraKernelF q g₅ m_q σ a t z * fredholmKernelK q g₅ m_q σ a z₀ z),
        sub_zero, sub_sub_cancel, intervalIntegral.integral_symm z₀ t, neg_neg]
    rw [heq, hint, add_comm]
  · have ht2 : t ∈ Icc z₀ (2 * z₀) := ⟨hz₀t, ht.2⟩
    have hz₀2 : z₀ ≤ 2 * z₀ := by linarith
    have hsol := isVolterraSecondKindSolutionOn_volterraNeumannSolution hz₀2
      (continuousOn_fwdOpKernel q g₅ m_q σ a z₀ hq ha hz₀) (continuousOn_const (c := (1 : ℝ)))
    have heq := eq_add_of_sub_eq (hsol.2 t ht2)
    dsimp only at heq
    rw [← fredholmKernelK_eq_fwdOpKernel hq ha hz₀ ht2] at heq
    have hint :
        volterraOp (fwdOpKernel q g₅ m_q σ a) z₀
            (volterraNeumannSolution (fwdOpKernel q g₅ m_q σ a) z₀ (fun _ ↦ 1)) t =
          ∫ z in z₀..t, volterraKernelF q g₅ m_q σ a t z * fredholmKernelK q g₅ m_q σ a z₀ z := by
      rw [volterraOp_apply]
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [uIcc_of_le hz₀t] at hz
      have hz2 : z ∈ Icc z₀ (2 * z₀) := ⟨hz.1, hz.2.trans ht.2⟩
      rw [← fredholmKernelK_eq_fwdOpKernel hq ha hz₀ hz2]
      simp [fwdOpKernel]
    rw [heq, hint, add_comm]

/-- Integral equation satisfied by `fredholmKernelK` on `[0, 2 * z₀]` (hence on `[0, z₀]`). -/
theorem fredholmKernelK_integral_eq {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀)
    {t : ℝ} (ht : t ∈ Icc 0 (2 * z₀)) :
    fredholmKernelK q g₅ m_q σ a z₀ t =
      1 + ∫ z in t..z₀,
        axialPotential q g₅ m_q σ a z * ((z ^ 2 - t ^ 2) / (2 * z ^ 2)) *
          fredholmKernelK q g₅ m_q σ a z₀ z := by
  rw [fredholmKernelK_volterra_eq hq ha hz₀ ht, intervalIntegral.integral_symm t z₀,
    ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  rw [volterraKernelF_apply]
  ring

/-- Uniqueness proportionality on `[0, z₀]`: any continuous solution `u` of the second-kind Volterra
equation with constant forcing `c` on `[0, z₀]` equals `c * fredholmKernelK q g₅ m_q σ a z₀`. -/
theorem eq_const_mul_fredholmKernelK_of_volterraEq {q g₅ m_q σ a z₀ c : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 z₀))
    (hEq : ∀ t ∈ Icc 0 z₀,
      u t = c + ∫ z in t..z₀,
        axialPotential q g₅ m_q σ a z * ((z ^ 2 - t ^ 2) / (2 * z ^ 2)) * u z)
    {t : ℝ} (ht : t ∈ Icc 0 z₀) :
    u t = c * fredholmKernelK q g₅ m_q σ a z₀ t := by
  have hK := continuousOn_revOpKernel q g₅ m_q σ a z₀ hq ha
  have hsol_of : ∀ {v : ℝ → ℝ}, ContinuousOn v (Icc 0 z₀) →
      (∀ t' ∈ Icc 0 z₀,
        v t' = c + ∫ z in t'..z₀,
          axialPotential q g₅ m_q σ a z * ((z ^ 2 - t' ^ 2) / (2 * z ^ 2)) * v z) →
      IsVolterraSecondKindSolutionOn (revOpKernel q g₅ m_q σ a z₀) 0 z₀
        (fun _ ↦ c) (fun s ↦ v (z₀ - s)) := by
    intro v hv hvEq
    refine ⟨hv.comp (continuousOn_const.sub continuousOn_id)
      fun s hs ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self z₀ hs.1⟩, fun s hs ↦ ?_⟩
    dsimp only
    have ht' : z₀ - s ∈ Icc 0 z₀ := ⟨sub_nonneg.mpr hs.2, sub_le_self z₀ hs.1⟩
    have hint :
        volterraOp (revOpKernel q g₅ m_q σ a z₀) 0 (fun τ ↦ v (z₀ - τ)) s =
          ∫ z in (z₀ - s)..z₀,
            axialPotential q g₅ m_q σ a z * ((z ^ 2 - (z₀ - s) ^ 2) / (2 * z ^ 2)) * v z := by
      rw [volterraOp_apply]
      have hcongr :
          (∫ τ in (0 : ℝ)..s, revOpKernel q g₅ m_q σ a z₀ s τ (v (z₀ - τ))) =
            ∫ τ in (0 : ℝ)..s,
              axialPotential q g₅ m_q σ a (z₀ - τ) *
                (((z₀ - τ) ^ 2 - (z₀ - s) ^ 2) / (2 * (z₀ - τ) ^ 2)) * v (z₀ - τ) := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le hs.1] at hτ
        simp only [revOpKernel, revClampedKernel_eq_of_le hτ.2 hs.2, smul_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul, volterraKernelF_apply]
        ring
      rw [hcongr, intervalIntegral.integral_comp_sub_left
        (fun z ↦ axialPotential q g₅ m_q σ a z * ((z ^ 2 - (z₀ - s) ^ 2) / (2 * z ^ 2)) * v z),
        sub_zero]
    rw [hint, sub_eq_iff_eq_add', hvEq (z₀ - s) ht']
    ring
  have hu_sol := hsol_of hu hEq
  have hK_cont : ContinuousOn (fun t' ↦ c * fredholmKernelK q g₅ m_q σ a z₀ t') (Icc 0 z₀) :=
    continuousOn_const.mul ((continuousOn_fredholmKernelK hq ha hz₀).mono
      (Icc_subset_Icc_right (by linarith)))
  have hK_eq : ∀ t' ∈ Icc 0 z₀,
      c * fredholmKernelK q g₅ m_q σ a z₀ t' =
        c + ∫ z in t'..z₀,
          axialPotential q g₅ m_q σ a z * ((z ^ 2 - t' ^ 2) / (2 * z ^ 2)) *
            (c * fredholmKernelK q g₅ m_q σ a z₀ z) := by
    intro t' ht'
    have ht'2 : t' ∈ Icc 0 (2 * z₀) := ⟨ht'.1, ht'.2.trans (by linarith)⟩
    have hK_int := fredholmKernelK_integral_eq (g₅ := g₅) (m_q := m_q) (σ := σ) hq ha hz₀ ht'2
    have hmul :
        (∫ z in t'..z₀,
          axialPotential q g₅ m_q σ a z * ((z ^ 2 - t' ^ 2) / (2 * z ^ 2)) *
            (c * fredholmKernelK q g₅ m_q σ a z₀ z)) =
          c * ∫ z in t'..z₀,
            axialPotential q g₅ m_q σ a z * ((z ^ 2 - t' ^ 2) / (2 * z ^ 2)) *
              fredholmKernelK q g₅ m_q σ a z₀ z := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      ring
    rw [hmul, hK_int]
    ring
  have hK_sol := hsol_of hK_cont hK_eq
  have heqOn := hu_sol.eqOn hK hK_sol
  have hs : z₀ - t ∈ Icc 0 z₀ := ⟨sub_nonneg.mpr ht.2, sub_le_self z₀ ht.1⟩
  simpa using heqOn hs

private lemma iteratedKernelF_nonpos_of_nonneg {q g₅ m_q σ a z₀ : ℝ}
    (hf : ∀ z ∈ Icc 0 z₀, 0 ≤ axialPotential q g₅ m_q σ a z)
    (n : ℕ) {t z : ℝ} (ht : 0 ≤ t) (htz : t ≤ z) (hz : z ≤ z₀) :
    iteratedKernelF q g₅ m_q σ a n t z ≤ 0 := by
  induction n generalizing t z with
  | zero =>
    rw [iteratedKernelF_zero, volterraKernelF_apply]
    have hfac : (t ^ 2 - z ^ 2) / (2 * z ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    exact mul_nonpos_of_nonpos_of_nonneg hfac (hf z ⟨ht.trans htz, hz⟩)
  | succ n ih =>
    rw [iteratedKernelF_succ, intervalIntegral.integral_symm t z, neg_nonpos]
    refine intervalIntegral.integral_nonneg htz fun ξ hξ ↦ ?_
    exact mul_nonneg_of_nonpos_of_nonpos (ih ht hξ.1 (hξ.2.trans hz))
      (mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith [hξ.1, hξ.2, ht]) (by positivity))
        (hf z ⟨ht.trans htz, hz⟩))

/-- Lower bound `1 ≤ fredholmKernelK q g₅ m_q σ a z₀ t` on `[0, z₀]` whenever the rescaled
potential `axialPotential q g₅ m_q σ a` is non-negative on `[0, z₀]`. -/
theorem fredholmKernelK_ge_one_of_nonneg {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀)
    (hf : ∀ z ∈ Icc 0 z₀, 0 ≤ axialPotential q g₅ m_q σ a z)
    {t : ℝ} (ht : t ∈ Icc 0 z₀) :
    1 ≤ fredholmKernelK q g₅ m_q σ a z₀ t := by
  have hK := continuousOn_revOpKernel q g₅ m_q σ a z₀ hq ha
  have hs : z₀ - t ∈ Icc 0 z₀ := ⟨sub_nonneg.mpr ht.2, sub_le_self z₀ ht.1⟩
  rw [fredholmKernelK_apply, intervalIntegral.integral_symm t z₀]
  have hint_nonneg : 0 ≤ ∫ z in t..z₀, - ∑' n : ℕ, iteratedKernelF q g₅ m_q σ a n t z := by
    refine intervalIntegral.integral_nonneg ht.2 fun z hz ↦ ?_
    have hτ : z₀ - z ∈ Icc 0 (z₀ - t) := ⟨sub_nonneg.mpr hz.2, sub_le_sub_left hz.1 z₀⟩
    have hsum_op := summable_iteratedVolterraKernel hz₀.le hK hs ⟨hτ.1, hτ.2.trans hs.2⟩
    have hsum_F : Summable fun n : ℕ ↦ iteratedKernelF q g₅ m_q σ a n t z := by
      have h1 := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).summable hsum_op
      refine h1.neg.congr fun n ↦ ?_
      rw [iteratedVolterraKernel_revOpKernel hq ha n hτ.1 hτ.2 hs.2]
      simp
    rw [neg_nonneg]
    exact tsum_nonpos fun n ↦ iteratedKernelF_nonpos_of_nonneg hf n ht.1 hz.1 hz.2
  rw [intervalIntegral.integral_neg] at hint_nonneg
  linarith

end Papers.arxiv_2605_03070
