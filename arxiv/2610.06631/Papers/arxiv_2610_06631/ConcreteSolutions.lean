module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anis Bel Hadj Hassin and Matthias Ehrhardt, "Transparent Boundary Conditions for the
Time-Fractional Heat Equation on Metric Graphs", arXiv:2610.06631 (2026-10-05),
https://arxiv.org/abs/2610.06631. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2610.06631/README.md. -/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Papers.arxiv_2610_06631.Preliminaries
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Probability.Distributions.MittagLeffler
import Mathlib.Analysis.Calculus.FDeriv.Extend
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Concrete Incoming Bump Datum, Classical Heat-Kernel Solution, and Mittag-Leffler Eigenfunction

Constructs:
1. Smooth compactly supported incoming datum `Papers.«arxiv-2610.06631».bumpNegTwoNegOne` supported
in
   $(-2, -1)$ (hence quiescent on $[0, \infty)$) and its Schwartz wrapper
   `Papers.«arxiv-2610.06631».bumpNegTwoNegOneSchwartz`.
2. Classical ($\beta = 1$) heat-kernel solution `Papers.«arxiv-2610.06631».classicalHeatLineSol` via
   `TauCeti.heatCauchyPotential`, verifying the heat equation, global bounds, local absolute
   continuity, $C^1([0, T])$ boundary regularity at $x = 0$, continuous boundary flux, and strict
   positivity $u(0, t) > 0$ for $t > 0$.
3. Full half-line Laplace transform `Papers.«arxiv-2610.06631».oneSidedLaplace_mittagLefflerOne_neg`
and
   Caputo eigenfunction identity `Papers.«arxiv-2610.06631».caputoTimeDeriv_mittagLefflerOne_neg`
   for
   $t \mapsto E_\alpha(-c \max(t, 0)^\alpha)$.

## Main declarations

- `Papers.«arxiv-2610.06631».bumpNegTwoNegOne`, `Papers.«arxiv-2610.06631».bumpNegTwoNegOne_def`,
  `Papers.«arxiv-2610.06631».bumpNegTwoNegOneSchwartz`,
  `Papers.«arxiv-2610.06631».bumpNegTwoNegOneSchwartz_def`,
  `Papers.«arxiv-2610.06631».bumpNegTwoNegOneSchwartz_apply`,
  `Papers.«arxiv-2610.06631».contDiff_bumpNegTwoNegOne`,
  `Papers.«arxiv-2610.06631».bumpNegTwoNegOne_eq_zero_of_notMem`,
  `Papers.«arxiv-2610.06631».bumpNegTwoNegOne_eq_zero_of_ge`,
  `Papers.«arxiv-2610.06631».bumpNegTwoNegOne_nonneg`,
  `Papers.«arxiv-2610.06631».bumpNegTwoNegOne_le_one`,
  `Papers.«arxiv-2610.06631».bumpNegTwoNegOne_center`,
  `Papers.«arxiv-2610.06631».hasCompactSupport_bumpNegTwoNegOne`,
  `Papers.«arxiv-2610.06631».integrable_bumpNegTwoNegOne`,
  `Papers.«arxiv-2610.06631».support_bumpNegTwoNegOne_subset`,
  `Papers.«arxiv-2610.06631».iteratedDeriv_bumpNegTwoNegOne_zero`,
  `Papers.«arxiv-2610.06631».integral_neg_four_pi_sq_mul_fourier_bump`: smooth compactly supported
  incoming datum on $(-2, -1)$ and Fourier--Laplacian vanishing identity at $0$.
- `Papers.«arxiv-2610.06631».classicalHeatLineSol`,
`Papers.«arxiv-2610.06631».classicalHeatLineSol_def`,
  `Papers.«arxiv-2610.06631».classicalHeatLineSol_of_nonpos`,
  `Papers.«arxiv-2610.06631».classicalHeatLineSol_zero`,
  `Papers.«arxiv-2610.06631».classicalHeatLineSol_zero_right`,
  `Papers.«arxiv-2610.06631».classicalHeatLineSol_bound`,
  `Papers.«arxiv-2610.06631».classicalHeatLineSol_pde`,
  `Papers.«arxiv-2610.06631».classicalHeatLineSol_deriv_bounds`,
  `Papers.«arxiv-2610.06631».continuous_classicalHeatLineSol`,
  `Papers.«arxiv-2610.06631».classicalHeatLineSol_ac`,
  `Papers.«arxiv-2610.06631».classicalHeatLineSol_contDiff_zero`,
  `Papers.«arxiv-2610.06631».classicalHeatLineSol_contDiffOn_zero`,
  `Papers.«arxiv-2610.06631».continuousOn_deriv_space_classicalHeatLineSol_zero`,
  `Papers.«arxiv-2610.06631».differentiableAt_space_classicalHeatLineSol`,
  `Papers.«arxiv-2610.06631».differentiableAt_deriv_space_classicalHeatLineSol`,
  `Papers.«arxiv-2610.06631».classicalHeatLineSol_pos`: classical ($\beta = 1$) heat-kernel
  solution.
- `Papers.«arxiv-2610.06631».oneSidedLaplace_mittagLefflerOne_neg`,
  `Papers.«arxiv-2610.06631».caputoTimeDeriv_mittagLefflerOne_neg`: Laplace transform and Caputo
  eigenfunction identity for $E_\alpha(-c t^\alpha)$.

## Source correspondence

* `paper-6.tex`, Section 2--3 (`\label{ass:regularity}`,
  `\label{thm:exterior}`): non-vacuity of the standing regularity and existence assumptions at
  $\beta = 1$ and Mittag-Leffler building blocks for $\beta \in (0, 1)$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Laplacian Real SchwartzMap Topology

namespace Papers.arxiv_2610_06631

/-! ### Part 1: Smooth Compactly Supported Incoming Bump on `(-2, -1)` -/

section BumpDatum

/-- Smooth compactly supported incoming datum on $\mathbb{R}$, built from `ContDiffBump (-3/2)`
with `rIn = 1/4` and `rOut = 1/2`, equal to `1` on `[-7/4, -5/4]` and `0` outside `(-2, -1)`. -/
noncomputable def bumpNegTwoNegOne (x : ℝ) : ℝ :=
  ({ rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num } :
    ContDiffBump (-3 / 2 : ℝ)) x

/-- Definitional unfolding of `bumpNegTwoNegOne`. -/
lemma bumpNegTwoNegOne_def (x : ℝ) :
    bumpNegTwoNegOne x =
      ({ rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num } :
        ContDiffBump (-3 / 2 : ℝ)) x := rfl

private noncomputable def bumpNegTwoNegOneSpec : ContDiffBump (-3 / 2 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma bumpNegTwoNegOne_eq_spec : bumpNegTwoNegOne = ⇑bumpNegTwoNegOneSpec := rfl

/-- `bumpNegTwoNegOne` is $C^\infty$-smooth on $\mathbb{R}$. -/
theorem contDiff_bumpNegTwoNegOne : ContDiff ℝ ∞ bumpNegTwoNegOne :=
  bumpNegTwoNegOne_eq_spec ▸ bumpNegTwoNegOneSpec.contDiff

/-- `bumpNegTwoNegOne` vanishes outside $(-2, -1)$. -/
theorem bumpNegTwoNegOne_eq_zero_of_notMem {x : ℝ} (hx : x ∉ Ioo (-2) (-1)) :
    bumpNegTwoNegOne x = 0 := by
  rw [bumpNegTwoNegOne_eq_spec]
  refine bumpNegTwoNegOneSpec.zero_of_le_dist ?_
  change (1 / 2 : ℝ) ≤ |x - (-3 / 2)|
  by_contra hlt
  push Not at hlt
  exact hx ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩

/-- `bumpNegTwoNegOne` vanishes on $[-1, \infty)$, and in particular on $[0, \infty)$. -/
theorem bumpNegTwoNegOne_eq_zero_of_ge {x : ℝ} (hx : -1 ≤ x) : bumpNegTwoNegOne x = 0 :=
  bumpNegTwoNegOne_eq_zero_of_notMem fun h ↦ h.2.not_ge hx

/-- `bumpNegTwoNegOne` is everywhere nonnegative. -/
theorem bumpNegTwoNegOne_nonneg (x : ℝ) : 0 ≤ bumpNegTwoNegOne x :=
  bumpNegTwoNegOne_eq_spec ▸ bumpNegTwoNegOneSpec.nonneg

/-- `bumpNegTwoNegOne` is everywhere bounded above by `1`. -/
theorem bumpNegTwoNegOne_le_one (x : ℝ) : bumpNegTwoNegOne x ≤ 1 :=
  bumpNegTwoNegOne_eq_spec ▸ bumpNegTwoNegOneSpec.le_one

/-- `bumpNegTwoNegOne` attains the value `1` at its center `-3 / 2`. -/
theorem bumpNegTwoNegOne_center : bumpNegTwoNegOne (-3 / 2) = 1 := by
  rw [bumpNegTwoNegOne_eq_spec]
  exact bumpNegTwoNegOneSpec.one_of_mem_closedBall
    (Metric.mem_closedBall_self bumpNegTwoNegOneSpec.rIn_pos.le)

/-- `bumpNegTwoNegOne` has compact support on $\mathbb{R}$. -/
theorem hasCompactSupport_bumpNegTwoNegOne : HasCompactSupport bumpNegTwoNegOne :=
  bumpNegTwoNegOne_eq_spec ▸ bumpNegTwoNegOneSpec.hasCompactSupport

/-- `bumpNegTwoNegOne` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_bumpNegTwoNegOne : Integrable bumpNegTwoNegOne :=
  contDiff_bumpNegTwoNegOne.continuous.integrable_of_hasCompactSupport
    hasCompactSupport_bumpNegTwoNegOne

/-- Support of `bumpNegTwoNegOne` is contained in `[-2, -1]`. -/
theorem support_bumpNegTwoNegOne_subset : Function.support bumpNegTwoNegOne ⊆ Icc (-2) (-1) :=
  fun _ hx ↦ by
    by_contra hnot
    exact hx (bumpNegTwoNegOne_eq_zero_of_notMem fun h ↦ hnot (Ioo_subset_Icc_self h))

/-- Every iterated derivative of `bumpNegTwoNegOne` vanishes at `0`. -/
theorem iteratedDeriv_bumpNegTwoNegOne_zero (n : ℕ) :
    iteratedDeriv n bumpNegTwoNegOne 0 = 0 := by
  have hev : bumpNegTwoNegOne =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with x hx
    exact bumpNegTwoNegOne_eq_zero_of_ge (mem_Ioi.mp hx).le
  rw [hev.iteratedDeriv_eq, iteratedDeriv_const_zero]

/-- Schwartz-space wrapper `bumpNegTwoNegOneSchwartz : 𝓢(ℝ, ℂ)` of `(bumpNegTwoNegOne · : ℂ)`. -/
noncomputable def bumpNegTwoNegOneSchwartz : 𝓢(ℝ, ℂ) :=
  (hasCompactSupport_bumpNegTwoNegOne.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp contDiff_bumpNegTwoNegOne)

/-- Definitional unfolding of `Papers.«arxiv-2610.06631».bumpNegTwoNegOneSchwartz`. -/
lemma bumpNegTwoNegOneSchwartz_def :
    bumpNegTwoNegOneSchwartz =
      (hasCompactSupport_bumpNegTwoNegOne.comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp contDiff_bumpNegTwoNegOne) := rfl

/-- Pointwise evaluation of `bumpNegTwoNegOneSchwartz`. -/
@[simp, grind =] theorem bumpNegTwoNegOneSchwartz_apply (x : ℝ) :
    bumpNegTwoNegOneSchwartz x = (bumpNegTwoNegOne x : ℂ) := rfl

private lemma deriv_ofReal_eq_local (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y : ℝ ↦ (f y : ℂ)) x = ((deriv f x : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv
  · have hnc : ¬ DifferentiableAt ℝ (fun y : ℝ ↦ (f y : ℂ)) x := fun hc ↦
      hf (by simpa [Function.comp_def] using Complex.reCLM.differentiableAt.comp x hc)
    rw [deriv_zero_of_not_differentiableAt hnc, deriv_zero_of_not_differentiableAt hf,
      Complex.ofReal_zero]

private lemma iteratedDeriv_ofReal_eq (f : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y : ℝ ↦ (f y : ℂ)) x = ((iteratedDeriv k f x : ℝ) : ℂ) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hfun : iteratedDeriv k (fun y : ℝ ↦ (f y : ℂ)) =
        fun y : ℝ ↦ ((iteratedDeriv k f y : ℝ) : ℂ) := funext ih
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hfun, deriv_ofReal_eq_local]

private lemma norm_fderiv_real_eq_abs_deriv (f : ℝ → ℝ) (y : ℝ) :
    ‖fderiv ℝ f y‖ = |deriv f y| := by
  rw [← Real.norm_eq_abs, ← fderiv_apply_one_eq_deriv]
  refine le_antisymm ?_ (by simpa using (fderiv ℝ f y).le_opNorm (1 : ℝ))
  rw [ContinuousLinearMap.opNorm_le_iff (norm_nonneg _)]
  intro v
  calc ‖fderiv ℝ f y v‖ = ‖v • fderiv ℝ f y 1‖ := by rw [← map_smul, smul_eq_mul, mul_one]
    _ = ‖fderiv ℝ f y 1‖ * ‖v‖ := by rw [norm_smul, mul_comm]
    _ ≤ ‖fderiv ℝ f y 1‖ * ‖v‖ := le_rfl

private lemma norm_fderiv_fderiv_real_eq (f : ℝ → ℝ) (y : ℝ) :
    ‖fderiv ℝ (fderiv ℝ f) y‖ = |iteratedDeriv 2 f y| := by
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv,
    show (1 + 1 : ℕ) = 2 by rfl, norm_iteratedFDeriv_eq_norm_iteratedDeriv]

private lemma hasCompactSupport_iteratedDeriv_bump (k : ℕ) :
    HasCompactSupport (iteratedDeriv k bumpNegTwoNegOne) := by
  induction k with
  | zero => simpa using hasCompactSupport_bumpNegTwoNegOne
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

private lemma bumpNegTwoNegOne_fderiv_bounds :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ y : ℝ, ‖bumpNegTwoNegOne y‖ ≤ 1) ∧
      (∀ y : ℝ, ‖fderiv ℝ bumpNegTwoNegOne y‖ ≤ M₁) ∧
      (∀ y : ℝ, ‖fderiv ℝ (fderiv ℝ bumpNegTwoNegOne) y‖ ≤ M₂) ∧
      (∀ y : ℝ, ‖Δ bumpNegTwoNegOne y‖ ≤ M₂) := by
  have hc1 := contDiff_bumpNegTwoNegOne.continuous_deriv (by simp)
  have hc2 := contDiff_bumpNegTwoNegOne.continuous_iteratedDeriv 2 (by simp)
  obtain ⟨M₁, hM₁⟩ := hc1.bounded_above_of_compact_support hasCompactSupport_bumpNegTwoNegOne.deriv
  obtain ⟨M₂, hM₂⟩ := hc2.bounded_above_of_compact_support (hasCompactSupport_iteratedDeriv_bump 2)
  have h2 : ∀ y : ℝ, ‖fderiv ℝ (fderiv ℝ bumpNegTwoNegOne) y‖ ≤ max M₂ 0 := fun y ↦ by
    rw [norm_fderiv_fderiv_real_eq, ← Real.norm_eq_abs]; exact (hM₂ y).trans (le_max_left M₂ 0)
  refine ⟨max M₁ 0, max M₂ 0, le_max_right _ _, le_max_right _ _,
    fun y ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (bumpNegTwoNegOne_nonneg y)]
               exact bumpNegTwoNegOne_le_one y,
    fun y ↦ by rw [norm_fderiv_real_eq_abs_deriv, ← Real.norm_eq_abs]
               exact (hM₁ y).trans (le_max_left M₁ 0), h2,
    fun y ↦ by rw [Real.norm_eq_abs, InnerProductSpace.laplacian_eq_iteratedDeriv_real,
      ← norm_fderiv_fderiv_real_eq]; exact h2 y⟩

/-- Vanishing of the second-derivative Fourier integral of `bumpNegTwoNegOne` at $x = 0$:
$$\int_{\mathbb{R}} (-4\pi^2 \xi^2)\,\widehat{f_0}(\xi)\,\mathrm{d}\xi = 0.$$ -/
theorem integral_neg_four_pi_sq_mul_fourier_bump :
    ∫ ξ : ℝ, ((-4 * Real.pi ^ 2 * ξ ^ 2 : ℝ) : ℂ) * 𝓕 bumpNegTwoNegOneSchwartz ξ = 0 := by
  let g : ℝ → ℂ := iteratedDeriv 2 (bumpNegTwoNegOneSchwartz : ℝ → ℂ)
  have hg_eq : g = fun x : ℝ ↦ ((iteratedDeriv 2 bumpNegTwoNegOne x : ℝ) : ℂ) :=
    funext (iteratedDeriv_ofReal_eq bumpNegTwoNegOne 2)
  have hg_cont : Continuous g := hg_eq ▸ Complex.continuous_ofReal.comp
    (contDiff_bumpNegTwoNegOne.continuous_iteratedDeriv 2 (by simp))
  have hg_supp : HasCompactSupport g :=
    hg_eq ▸ (hasCompactSupport_iteratedDeriv_bump 2).comp_left Complex.ofReal_zero
  have hF_eq : 𝓕 g = fun ξ : ℝ ↦
      ((-4 * Real.pi ^ 2 * ξ ^ 2 : ℝ) : ℂ) * 𝓕 bumpNegTwoNegOneSchwartz ξ := by
    have hint : ∀ k : ℕ, (k : ℕ∞) ≤ 2 →
        Integrable (iteratedDeriv k (bumpNegTwoNegOneSchwartz : ℝ → ℂ)) := fun k _ ↦ by
      rw [show iteratedDeriv k (bumpNegTwoNegOneSchwartz : ℝ → ℂ) =
          fun x : ℝ ↦ ((iteratedDeriv k bumpNegTwoNegOne x : ℝ) : ℂ) from
        funext (iteratedDeriv_ofReal_eq bumpNegTwoNegOne k)]
      exact (Complex.continuous_ofReal.comp (contDiff_bumpNegTwoNegOne.continuous_iteratedDeriv k
        (by simp))).integrable_of_hasCompactSupport
        ((hasCompactSupport_iteratedDeriv_bump k).comp_left Complex.ofReal_zero)
    have hf2 := Real.fourier_iteratedDeriv (bumpNegTwoNegOneSchwartz.smooth 2) hint (n := 2) le_rfl
    ext ξ
    have hpt := congrFun hf2 ξ
    rw [smul_eq_mul, ← SchwartzMap.fourier_coe] at hpt
    rw [hpt]; push_cast
    linear_combination (4 * (Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2 * 𝓕 bumpNegTwoNegOneSchwartz ξ) *
      Complex.I_sq
  have hFg_int : Integrable (𝓕 g) := by
    rw [hF_eq]
    refine (((𝓕 bumpNegTwoNegOneSchwartz).integrable_pow_mul volume 2).const_mul
      (4 * Real.pi ^ 2)).mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (𝓕 bumpNegTwoNegOneSchwartz).continuous.aestronglyMeasurable) (ae_of_all _ fun ξ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      show (-4 * Real.pi ^ 2 : ℝ) = -(4 * Real.pi ^ 2) by ring, abs_neg,
      abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg ξ), Real.norm_eq_abs, sq_abs]
    ring_nf; exact le_rfl
  have h0 : 𝓕⁻ (𝓕 g) 0 = 0 := by
    rw [hg_cont.fourierInv_fourier_eq (hg_cont.integrable_of_hasCompactSupport hg_supp) hFg_int,
      hg_eq]
    dsimp only; rw [iteratedDeriv_bumpNegTwoNegOne_zero 2, Complex.ofReal_zero]
  rw [← h0, Real.fourierInv_eq', hF_eq]
  exact integral_congr_ae (ae_of_all _ fun ξ ↦ by simp [smul_eq_mul])

/-- Global $C^1(\mathbb{R})$ regularity criterion for a function vanishing on $(-\infty, 0]$,
differentiable on $(0, \infty)$ with continuous derivative $d$ satisfying $d(t) \to 0$ as
$t \to 0^+$. -/
theorem contDiff_one_of_zero_Iic_of_tendsto_deriv {f d : ℝ → ℝ}
    (hf_nonpos : ∀ t ≤ 0, f t = 0) (hf_cont : ContinuousWithinAt f (Ici 0) 0)
    (hf_deriv : ∀ t > 0, HasDerivAt f (d t) t) (hd_cont : ContinuousOn d (Ioi 0))
    (hd_lim : Tendsto d (𝓝[>] 0) (𝓝 0)) :
    ContDiff ℝ 1 f := by
  have hIic0 : HasDerivWithinAt f 0 (Iic 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr (fun s hs ↦ hf_nonpos s hs)
      (hf_nonpos 0 le_rfl)
  have hlim_deriv : Tendsto (deriv f) (𝓝[>] 0) (𝓝 0) :=
    hd_lim.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (hf_deriv s hs).deriv.symm)
  have hIci0 : HasDerivWithinAt f 0 (Ici 0) 0 :=
    hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
      (fun s hs ↦ (hf_deriv s hs).differentiableAt.differentiableWithinAt)
      (hf_cont.mono Ioi_subset_Ici_self) self_mem_nhdsWithin hlim_deriv
  have hd_at0 : HasDerivAt f 0 0 := by
    have hu := hIic0.union hIci0; rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu
  have hdiff : Differentiable ℝ f := fun t ↦ by
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · refine (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq ?_
      exact Filter.Eventually.mono (Iio_mem_nhds ht_neg) fun s hs ↦ hf_nonpos s (mem_Iio.mp hs).le
    · exact hd_at0.differentiableAt
    · exact (hf_deriv t ht_pos).differentiableAt
  have hd_cont_all : Continuous (deriv f) := by
    rw [continuous_iff_continuousAt]; intro t
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 t] deriv f := by
        filter_upwards [Iio_mem_nhds ht_neg] with s hs
        have hev_s : f =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
          Filter.Eventually.mono (Iio_mem_nhds (mem_Iio.mp hs)) fun r hr ↦
            hf_nonpos r (mem_Iio.mp hr).le
        rw [hev_s.deriv_eq, deriv_const]
      exact continuousAt_const.congr hev
    · rw [ContinuousAt, hd_at0.deriv]
      have hIic_lim : Tendsto (deriv f) (𝓝[≤] 0) (𝓝 0) := by
        refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s (hs : s ≤ 0) ↦ ?_)
        rcases hs.eq_or_lt with rfl | hs_neg
        · exact hd_at0.deriv.symm
        · have hev_s : f =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
            Filter.Eventually.mono (Iio_mem_nhds hs_neg) fun r hr ↦
              hf_nonpos r (mem_Iio.mp hr).le
          rw [hev_s.deriv_eq, deriv_const]
      nth_rw 1 [← nhdsWithin_univ, ← Iic_union_Ioi (a := (0 : ℝ)), nhdsWithin_union]
      exact hIic_lim.sup hlim_deriv
    · have hev : deriv f =ᶠ[𝓝 t] d :=
        Filter.Eventually.mono (Ioi_mem_nhds ht_pos) fun s hs ↦ (hf_deriv s hs).deriv
      exact (hd_cont.continuousAt (Ioi_mem_nhds ht_pos)).congr_of_eventuallyEq hev
  exact contDiff_one_iff_deriv.mpr ⟨hdiff, hd_cont_all⟩

end BumpDatum

/-! ### Part 2: Classical Heat-Kernel Solution ($\beta = 1$) -/

section ClassicalSolution

/-- Classical ($\beta = 1$) heat-kernel solution on $\mathbb{R} \times [0, \infty)$ with incoming
datum `bumpNegTwoNegOne`:
$u(x, t) = (K_{\kappa^2 t} \star f_0)(x)$ via `TauCeti.heatCauchyPotential`. -/
noncomputable def classicalHeatLineSol (κ x t : ℝ) : ℝ :=
  TauCeti.heatCauchyPotential bumpNegTwoNegOne (κ ^ 2 * t) x

/-- Definitional unfolding of `classicalHeatLineSol`. -/
lemma classicalHeatLineSol_def (κ x t : ℝ) :
    classicalHeatLineSol κ x t =
      TauCeti.heatCauchyPotential bumpNegTwoNegOne (κ ^ 2 * t) x := rfl

/-- For nonpositive times $t \le 0$, `classicalHeatLineSol κ x t` equals `bumpNegTwoNegOne x`. -/
theorem classicalHeatLineSol_of_nonpos (κ x : ℝ) {t : ℝ} (ht : t ≤ 0) :
    classicalHeatLineSol κ x t = bumpNegTwoNegOne x :=
  TauCeti.heatCauchyPotential_of_nonpos bumpNegTwoNegOne
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg κ) ht) x

/-- At $t = 0$, `classicalHeatLineSol κ x 0 = bumpNegTwoNegOne x`. -/
@[simp, grind =] theorem classicalHeatLineSol_zero (κ x : ℝ) :
    classicalHeatLineSol κ x 0 = bumpNegTwoNegOne x :=
  classicalHeatLineSol_of_nonpos κ x le_rfl

/-- Quiescence of `classicalHeatLineSol` on $[0, \infty)$ at $t = 0$. -/
theorem classicalHeatLineSol_zero_right (κ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    classicalHeatLineSol κ x 0 = 0 := by
  rw [classicalHeatLineSol_zero]; exact bumpNegTwoNegOne_eq_zero_of_ge (by linarith)

/-- Global uniform bound $|u(x, t)| \le 1$ for `classicalHeatLineSol`. -/
theorem classicalHeatLineSol_bound (κ x t : ℝ) : |classicalHeatLineSol κ x t| ≤ 1 := by
  obtain ⟨_, _, _, _, h0, _, _, _⟩ := bumpNegTwoNegOne_fderiv_bounds
  simpa only [classicalHeatLineSol_def, Real.norm_eq_abs] using
    TauCeti.norm_heatCauchyPotential_le h0 (κ ^ 2 * t) x

private lemma hasDerivAt_classicalHeatLineSol_pos {κ : ℝ} (hκ : κ ≠ 0) (x : ℝ) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (classicalHeatLineSol κ x)
      (κ ^ 2 * TauCeti.heatCauchyPotential (Δ bumpNegTwoNegOne) (κ ^ 2 * t) x) t := by
  obtain ⟨_, _, _, _, h0, h1, h2, _⟩ := bumpNegTwoNegOne_fderiv_bounds
  have hd_tau := TauCeti.hasDerivAt_heatCauchyPotential (contDiff_bumpNegTwoNegOne.of_le (by simp))
    h0 h1 h2 (mul_pos (sq_pos_of_ne_zero hκ) ht) x
  have hd_scale : HasDerivAt (fun s : ℝ ↦ κ ^ 2 * s) (κ ^ 2) t := by
    simpa using (hasDerivAt_id t).const_mul (κ ^ 2)
  exact (hd_tau.comp t hd_scale).congr_deriv (mul_comm _ _)

/-- Classical heat equation: for $\kappa > 0$, $x \in \mathbb{R}$, and $t > 0$,
$D_t^1 u(x, t) = \kappa^2 \partial_x^2 u(x, t)$. -/
theorem classicalHeatLineSol_pde {κ : ℝ} (hκ : 0 < κ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    caputoTimeDeriv 1 (classicalHeatLineSol κ x) t =
      κ ^ 2 * iteratedDeriv 2 (fun y ↦ classicalHeatLineSol κ y t) x := by
  obtain ⟨_, _, _, _, _, h1, h2, _⟩ := bumpNegTwoNegOne_fderiv_bounds
  have hlap := congrFun (TauCeti.laplacian_heatCauchyPotential
    (contDiff_bumpNegTwoNegOne.of_le (by simp)) h1 h2 (κ ^ 2 * t)) x
  rw [caputoTimeDeriv_one, (hasDerivAt_classicalHeatLineSol_pos hκ.ne' x ht).deriv, ← hlap,
    InnerProductSpace.laplacian_eq_iteratedDeriv_real]
  rfl

/-- Uniform bounds on the spatial derivatives $\partial_x u$, $\partial_x^2 u$, and time derivative
$\partial_t u$ of `classicalHeatLineSol κ`. -/
theorem classicalHeatLineSol_deriv_bounds (κ : ℝ) :
    ∃ M₁ M₂ M₃ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ M₃ ∧
      (∀ x t : ℝ, |deriv (fun y ↦ classicalHeatLineSol κ y t) x| ≤ M₁) ∧
      (∀ x t : ℝ, |iteratedDeriv 2 (fun y ↦ classicalHeatLineSol κ y t) x| ≤ M₂) ∧
      (∀ x : ℝ, ∀ t > 0, |deriv (classicalHeatLineSol κ x) t| ≤ M₃) := by
  obtain ⟨M₁, M₂, hM₁_nn, hM₂_nn, _, h1, h2, hΔ⟩ := bumpNegTwoNegOne_fderiv_bounds
  have hcd1 : ContDiff ℝ 1 bumpNegTwoNegOne := contDiff_bumpNegTwoNegOne.of_le (by simp)
  have hcd2 : ContDiff ℝ 2 bumpNegTwoNegOne := contDiff_bumpNegTwoNegOne.of_le (by simp)
  refine ⟨M₁, M₂, κ ^ 2 * M₂, hM₁_nn, hM₂_nn, mul_nonneg (sq_nonneg κ) hM₂_nn, ?_, ?_, ?_⟩
  · intro x t
    have hf := TauCeti.fderiv_heatCauchyPotential hcd1 h1 (κ ^ 2 * t)
    change |deriv (TauCeti.heatCauchyPotential bumpNegTwoNegOne (κ ^ 2 * t)) x| ≤ M₁
    rw [← norm_fderiv_real_eq_abs_deriv, hf]
    exact TauCeti.norm_heatCauchyPotential_le h1 (κ ^ 2 * t) x
  · intro x t
    have hlap := congrFun (TauCeti.laplacian_heatCauchyPotential hcd2 h1 h2 (κ ^ 2 * t)) x
    change |iteratedDeriv 2 (TauCeti.heatCauchyPotential bumpNegTwoNegOne (κ ^ 2 * t)) x| ≤ M₂
    rw [← InnerProductSpace.laplacian_eq_iteratedDeriv_real, hlap, ← Real.norm_eq_abs]
    exact TauCeti.norm_heatCauchyPotential_le hΔ (κ ^ 2 * t) x
  · intro x t ht
    rcases eq_or_ne κ 0 with rfl | hκ
    · have hconst : classicalHeatLineSol 0 x = fun _ ↦ bumpNegTwoNegOne x := by
        ext s; simp [classicalHeatLineSol_def]
      rw [hconst, deriv_const, abs_zero]; positivity
    · rw [(hasDerivAt_classicalHeatLineSol_pos hκ x ht).deriv, abs_mul,
        abs_of_nonneg (sq_nonneg κ)]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using
        TauCeti.norm_heatCauchyPotential_le hΔ (κ ^ 2 * t) x) (sq_nonneg κ)

/-- Spatial differentiability of `classicalHeatLineSol κ · t` at every `x : ℝ`. -/
theorem differentiableAt_space_classicalHeatLineSol (κ x t : ℝ) :
    DifferentiableAt ℝ (fun y ↦ classicalHeatLineSol κ y t) x := by
  obtain ⟨_, _, _, _, _, h1, _, _⟩ := bumpNegTwoNegOne_fderiv_bounds
  have hcd1 : ContDiff ℝ 1 bumpNegTwoNegOne := contDiff_bumpNegTwoNegOne.of_le (by simp)
  have hf := TauCeti.hasFDerivAt_heatCauchyPotential
    (fun y ↦ (hcd1.differentiable one_ne_zero y).hasFDerivAt)
    (hcd1.continuous_fderiv one_ne_zero) h1 (κ ^ 2 * t) x
  exact hf.differentiableAt

/-- Spatial differentiability of `deriv (fun y ↦ classicalHeatLineSol κ y t)` at every `x : ℝ`. -/
theorem differentiableAt_deriv_space_classicalHeatLineSol (κ x t : ℝ) :
    DifferentiableAt ℝ (deriv (fun y ↦ classicalHeatLineSol κ y t)) x := by
  obtain ⟨_, _, _, _, _, h1, h2, _⟩ := bumpNegTwoNegOne_fderiv_bounds
  have hcd1 : ContDiff ℝ 1 bumpNegTwoNegOne := contDiff_bumpNegTwoNegOne.of_le (by simp)
  have hcd2 : ContDiff ℝ 2 bumpNegTwoNegOne := contDiff_bumpNegTwoNegOne.of_le (by simp)
  have hcd1' : ContDiff ℝ 1 (fderiv ℝ bumpNegTwoNegOne) := hcd2.fderiv_right (by norm_num)
  have hfd : deriv (fun y ↦ classicalHeatLineSol κ y t) =
      fun y ↦ TauCeti.heatCauchyPotential (fderiv ℝ bumpNegTwoNegOne) (κ ^ 2 * t) y 1 := by
    ext y
    change deriv (TauCeti.heatCauchyPotential bumpNegTwoNegOne (κ ^ 2 * t)) y = _
    rw [← fderiv_apply_one_eq_deriv, TauCeti.fderiv_heatCauchyPotential hcd1 h1 (κ ^ 2 * t)]
  have hf := TauCeti.hasFDerivAt_heatCauchyPotential
    (fun y ↦ (hcd1'.differentiable one_ne_zero y).hasFDerivAt)
    (hcd1'.continuous_fderiv one_ne_zero) h2 (κ ^ 2 * t) x
  rw [hfd]
  exact ((ContinuousLinearMap.apply ℝ ℝ 1).differentiableAt.comp x hf.differentiableAt)

/-- Joint space-time continuity of `classicalHeatLineSol κ`. -/
theorem continuous_classicalHeatLineSol (κ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ classicalHeatLineSol κ p.1 p.2) := by
  obtain ⟨_, _, _, _, h0, _, _, _⟩ := bumpNegTwoNegOne_fderiv_bounds
  exact (TauCeti.continuous_heatCauchyPotential contDiff_bumpNegTwoNegOne.continuous h0).comp
    ((continuous_const.mul continuous_snd).prodMk continuous_fst)

/-- For every $x \in \mathbb{R}$ and $T > 0$, $t \mapsto \mathrm{classicalHeatLineSol}\;\kappa\;x$
is absolutely continuous on $[0, T]$. -/
theorem classicalHeatLineSol_ac (κ x : ℝ) {T : ℝ} (hT : 0 < T) :
    AbsolutelyContinuousOnInterval (classicalHeatLineSol κ x) 0 T := by
  rcases eq_or_ne κ 0 with rfl | hκ
  · have hconst : classicalHeatLineSol 0 x = fun _ ↦ bumpNegTwoNegOne x := by
      ext t; simp [classicalHeatLineSol_def]
    rw [hconst]
    exact (LipschitzWith.const
      (bumpNegTwoNegOne x)).lipschitzOnWith.absolutelyContinuousOnInterval
  · obtain ⟨_, _, _, _, _, _, _, hΔ⟩ := bumpNegTwoNegOne_fderiv_bounds
    have hcont : ContinuousOn (classicalHeatLineSol κ x) (uIcc 0 T) :=
      ((continuous_classicalHeatLineSol κ).comp
        (continuous_const.prodMk continuous_id)).continuousOn
    have hderiv_fun : ∀ t ∈ Ioo (min (0 : ℝ) T) (max (0 : ℝ) T) \ (∅ : Set ℝ),
        HasDerivAt (classicalHeatLineSol κ x)
          (κ ^ 2 * TauCeti.heatCauchyPotential (Δ bumpNegTwoNegOne) (κ ^ 2 * t) x) t := by
      intro t ht; rw [min_eq_left hT.le] at ht
      exact hasDerivAt_classicalHeatLineSol_pos hκ x ht.1.1
    have hc_deriv : Continuous (fun t : ℝ ↦
        κ ^ 2 * TauCeti.heatCauchyPotential (Δ bumpNegTwoNegOne) (κ ^ 2 * t) x) :=
      continuous_const.mul ((TauCeti.continuous_heatCauchyPotential
        (contDiff_bumpNegTwoNegOne.of_le (by simp)).continuous_laplacian hΔ).comp
        ((continuous_const.mul continuous_id).prodMk continuous_const))
    exact hcont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable countable_empty
      hderiv_fun (hc_deriv.intervalIntegrable 0 T)

/-- At $x = 0$, $t \mapsto \mathrm{classicalHeatLineSol}\;\kappa\;0\;t$ is globally $C^1$ on
$\mathbb{R}$. -/
theorem classicalHeatLineSol_contDiff_zero (κ : ℝ) :
    ContDiff ℝ 1 (classicalHeatLineSol κ 0) := by
  rcases eq_or_ne κ 0 with rfl | hκ
  · have hconst : classicalHeatLineSol 0 0 = fun _ ↦ 0 := by
      ext t
      simp [classicalHeatLineSol_def, bumpNegTwoNegOne_eq_zero_of_ge (by norm_num : (-1 : ℝ) ≤ 0)]
    rw [hconst]; exact contDiff_const
  · obtain ⟨_, _, _, _, _, _, _, hΔ⟩ := bumpNegTwoNegOne_fderiv_bounds
    let d : ℝ → ℝ := fun t ↦
      κ ^ 2 * TauCeti.heatCauchyPotential (Δ bumpNegTwoNegOne) (κ ^ 2 * t) 0
    have hc_pos : Continuous d := continuous_const.mul ((TauCeti.continuous_heatCauchyPotential
      (contDiff_bumpNegTwoNegOne.of_le (by simp)).continuous_laplacian hΔ).comp
      ((continuous_const.mul continuous_id).prodMk continuous_const))
    have hd_at0 : d 0 = 0 := by
      dsimp only [d]
      rw [mul_zero, TauCeti.heatCauchyPotential_zero,
        InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_bumpNegTwoNegOne_zero 2,
        mul_zero]
    refine contDiff_one_of_zero_Iic_of_tendsto_deriv
      (fun t ht ↦ by rw [classicalHeatLineSol_of_nonpos κ 0 ht,
        bumpNegTwoNegOne_eq_zero_of_ge (by norm_num : (-1 : ℝ) ≤ 0)])
      ((continuous_classicalHeatLineSol κ).comp
        (continuous_const.prodMk continuous_id)).continuousWithinAt
      (fun t ht ↦ hasDerivAt_classicalHeatLineSol_pos hκ 0 ht) hc_pos.continuousOn ?_
    simpa only [hd_at0] using (hc_pos.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

/-- For every $T \in \mathbb{R}$, $t \mapsto \mathrm{classicalHeatLineSol}\;\kappa\;0\;t$ belongs
to $C^1([0, T])$. -/
theorem classicalHeatLineSol_contDiffOn_zero (κ T : ℝ) :
    ContDiffOn ℝ 1 (classicalHeatLineSol κ 0) (Icc 0 T) :=
  (classicalHeatLineSol_contDiff_zero κ).contDiffOn

/-- The boundary spatial flux
$t \mapsto \partial_x (\mathrm{classicalHeatLineSol}\;\kappa\;\cdot\;t)(0)$
is continuous on $[0, \infty)$. -/
theorem continuousOn_deriv_space_classicalHeatLineSol_zero (κ : ℝ) :
    ContinuousOn (fun t ↦ deriv (fun y ↦ classicalHeatLineSol κ y t) 0) (Ici 0) := by
  obtain ⟨M₁, _, _, _, _, h1, _, _⟩ := bumpNegTwoNegOne_fderiv_bounds
  have hcd1 : ContDiff ℝ 1 bumpNegTwoNegOne := contDiff_bumpNegTwoNegOne.of_le (by simp)
  have heq : (fun t ↦ deriv (fun y ↦ classicalHeatLineSol κ y t) 0) =
      fun t ↦ TauCeti.heatCauchyPotential (deriv bumpNegTwoNegOne) (κ ^ 2 * t) 0 := by
    ext t
    have hf := TauCeti.fderiv_heatCauchyPotential hcd1 h1 (κ ^ 2 * t)
    change deriv (TauCeti.heatCauchyPotential bumpNegTwoNegOne (κ ^ 2 * t)) 0 = _
    rw [← fderiv_apply_one_eq_deriv, hf, TauCeti.heatCauchyPotential_def,
      TauCeti.heatCauchyPotential_def]
    have hint := TauCeti.integrable_heatKernel_one_smul_sub_smul_of_norm_le
      (hcd1.continuous_fderiv one_ne_zero) h1 (0 : ℝ) (√(κ ^ 2 * t))
    rw [ContinuousLinearMap.integral_apply hint 1]; simp
  rw [heq]
  have hd_bd : ∀ y : ℝ, ‖deriv bumpNegTwoNegOne y‖ ≤ M₁ := fun y ↦ by
    rw [Real.norm_eq_abs, ← norm_fderiv_real_eq_abs_deriv]; exact h1 y
  exact ((TauCeti.continuous_heatCauchyPotential
    (contDiff_bumpNegTwoNegOne.continuous_deriv (by simp)) hd_bd).comp
    ((continuous_const.mul continuous_id).prodMk continuous_const)).continuousOn

/-- Strict positivity at the vertex $x = 0$ for all $\kappa > 0$ and $t > 0$:
$0 < \mathrm{classicalHeatLineSol}\;\kappa\;0\;t$. -/
theorem classicalHeatLineSol_pos {κ : ℝ} (hκ : 0 < κ) {t : ℝ} (ht : 0 < t) :
    0 < classicalHeatLineSol κ 0 t := by
  have hkt : 0 < κ ^ 2 * t := mul_pos (sq_pos_of_pos hκ) ht
  rw [classicalHeatLineSol_def, TauCeti.heatCauchyPotential_eq_convolution _ hkt]
  rw [TauCeti.heatKernel_convolution_eq_intervalIntegral support_bumpNegTwoNegOne_subset 0]
  refine intervalIntegral.integral_pos (by norm_num : (-2 : ℝ) < -1) ?_ ?_ ?_
  · refine ((continuous_const.mul contDiff_bumpNegTwoNegOne.continuous).mul ?_).continuousOn
    fun_prop
  · intro y _
    exact mul_nonneg (mul_nonneg (by positivity) (bumpNegTwoNegOne_nonneg y)) (Real.exp_pos _).le
  · refine ⟨-3 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [bumpNegTwoNegOne_center]; positivity

end ClassicalSolution

/-! ### Part 3: Fractional Mittag-Leffler Laplace Transform & Caputo Eigenfunction -/

section MittagLefflerEigen

private lemma absolutelyContinuousOnInterval_mittagLefflerOne_neg {α c T : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hc : 0 < c) (hT : 0 < T) :
    AbsolutelyContinuousOnInterval
      (fun τ : ℝ ↦ Real.mittagLefflerOne α (-c * (max τ 0) ^ α)) 0 T := by
  have hcont : ContinuousOn (fun τ : ℝ ↦ Real.mittagLefflerOne α (-c * (max τ 0) ^ α))
      (uIcc 0 T) :=
    ((Real.contDiff_mittagLefflerOne hα0).continuous.comp (continuous_const.mul
      ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hα0.le))).continuousOn
  have hderiv : ∀ τ ∈ Ioo (min (0 : ℝ) T) (max (0 : ℝ) T) \ (∅ : Set ℝ),
      HasDerivAt (fun s : ℝ ↦ Real.mittagLefflerOne α (-c * (max s 0) ^ α))
        (-ProbabilityTheory.mittagLefflerPDFReal α c τ) τ := by
    intro τ hτ; rw [min_eq_left hT.le] at hτ
    have hev : (fun s : ℝ ↦ Real.mittagLefflerOne α (-c * (max s 0) ^ α)) =ᶠ[𝓝 τ]
        fun s : ℝ ↦ Real.mittagLefflerOne α (-c * s ^ α) :=
      Filter.Eventually.mono (Ioi_mem_nhds hτ.1.1) fun s hs ↦ by
        dsimp only; rw [max_eq_left (mem_Ioi.mp hs).le]
    refine ((Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 (-c) hτ.1.1).congr_of_eventuallyEq
      hev).congr_deriv ?_
    rw [ProbabilityTheory.mittagLefflerPDFReal_of_pos α c hτ.1.1]; ring
  exact hcont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable countable_empty
    hderiv (ProbabilityTheory.integrable_mittagLefflerPDFReal ⟨hα0, hα1⟩ hc).neg.intervalIntegrable

/-- Full half-line Laplace transform of $t \mapsto E_\alpha(-c t^\alpha)$ for $\alpha \in (0, 1]$,
$c \ge 0$, and $s > 0$:
$$\int_0^\infty \mathrm{e}^{-s t} E_\alpha(-c t^\alpha)\,\mathrm{d}t
= \frac{s^{\alpha - 1}}{s^\alpha + c}.$$ -/
theorem oneSidedLaplace_mittagLefflerOne_neg {α c s : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hc : 0 ≤ c) (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.mittagLefflerOne α (-c * t ^ α) =
      s ^ (α - 1) / (s ^ α + c) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp only [neg_zero, zero_mul, Real.mittagLefflerOne_zero, mul_one, add_zero]
    have hint : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) = s⁻¹ := by
      have h := MeasureTheory.integral_comp_mul_left_Ioi (fun x : ℝ ↦ Real.exp (-x)) 0 hs
      simpa only [mul_zero, smul_eq_mul, integral_exp_neg_Ioi_zero, mul_one, neg_mul] using h
    rw [hint, ← Real.rpow_sub hs, show α - 1 - α = -1 by ring, Real.rpow_neg_one]
  · let f : ℝ → ℝ := fun τ ↦ Real.mittagLefflerOne α (-c * (max τ 0) ^ α)
    have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))) :=
      ((Real.contDiff_mittagLefflerOne hα0).continuous.comp (continuous_const.mul
        ((continuous_id.max continuous_const).rpow_const
          fun _ ↦ Or.inr hα0.le))).aestronglyMeasurable
    have hf_bd : ∀ t > 0, |f t| ≤ 1 * Real.exp (0 * t) := fun t _ ↦ by
      have harg : 0 ≤ c * (max t 0) ^ α :=
        mul_nonneg hc_pos.le (Real.rpow_nonneg (le_max_right _ _) _)
      have hnn := ProbabilityTheory.mittagLefflerOne_neg_nonneg ⟨hα0, hα1⟩ harg
      simpa [f, neg_mul, abs_of_nonneg hnn] using ProbabilityTheory.mittagLefflerOne_neg_le_one
        ⟨hα0, hα1⟩ harg
    have hf'_ae : (fun t : ℝ ↦ deriv f t) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t : ℝ ↦ -ProbabilityTheory.mittagLefflerPDFReal α c t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hev : f =ᶠ[𝓝 t] fun τ : ℝ ↦ Real.mittagLefflerOne α (-c * τ ^ α) :=
        Filter.Eventually.mono (Ioi_mem_nhds ht) fun τ hτ ↦ by
          simp only [f, max_eq_left (mem_Ioi.mp hτ).le]
      rw [((Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 (-c) ht).congr_of_eventuallyEq hev).deriv,
        ProbabilityTheory.mittagLefflerPDFReal_of_pos α c ht]; ring
    have hpdf_int := ProbabilityTheory.integrableOn_exp_neg_mul_mittagLefflerPDFReal
      ⟨hα0, hα1⟩ hc_pos hs.le
    have hf'_int : IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * ((deriv f t : ℝ) : ℂ)) (Ioi 0) := by
      have h1 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) *
          ((-ProbabilityTheory.mittagLefflerPDFReal α c t : ℝ) : ℂ)) (Ioi 0) :=
        IntegrableOn.congr_fun (Complex.ofRealCLM.integrable_comp hpdf_int.neg) (fun t _ ↦ by
          dsimp only [Pi.neg_apply, Complex.ofRealCLM_apply]
          push_cast
          rw [show (-(s : ℂ) * (t : ℂ)) = (((-(s * t) : ℝ) : ℂ)) by push_cast; ring,
            ← Complex.ofReal_exp]
          ring) measurableSet_Ioi
      exact h1.congr (hf'_ae.mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht])
    have hibp := oneSidedLaplace_ofReal_deriv_of_ac
      (fun T hT ↦ absolutelyContinuousOnInterval_mittagLefflerOne_neg hα0 hα1 hc_pos hT)
      (integrableOn_cexp_neg_mul_ofReal_of_expOrder hf_meas hf_bd (by simp [hs])) hf'_int
    have hlhs : PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ ((deriv f t : ℝ) : ℂ)) (s : ℂ) =
        ((-(c / (c + s ^ α)) : ℝ) : ℂ) := by
      rw [PaleyWiener.oneSidedLaplace_def]
      have hcongr : (∫ t in Ioi (0 : ℝ), Complex.exp (-(s : ℂ) * (t : ℂ)) * ((deriv f t : ℝ) : ℂ)) =
          ∫ t in Ioi (0 : ℝ),
            ((-(Real.exp (-s * t) * ProbabilityTheory.mittagLefflerPDFReal α c t) : ℝ) : ℂ) := by
        refine integral_congr_ae (hf'_ae.mono fun t ht ↦ ?_)
        dsimp only at ht ⊢
        rw [ht, show (-(s : ℂ) * (t : ℂ)) = (((-s * t : ℝ) : ℂ)) by push_cast; ring,
          ← Complex.ofReal_exp, show -s * t = -(s * t) by ring]
        simp only [Complex.ofReal_neg, Complex.ofReal_mul]
        ring
      rw [hcongr, integral_complex_ofReal, integral_neg,
        ProbabilityTheory.integral_exp_neg_mul_mittagLefflerPDFReal ⟨hα0, hα1⟩ hc_pos hs.le]
    have hrhs_lap : PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (f t : ℂ)) (s : ℂ) =
        ((∫ t in Ioi (0 : ℝ),
          Real.exp (-s * t) * Real.mittagLefflerOne α (-c * t ^ α) : ℝ) : ℂ) := by
      rw [PaleyWiener.oneSidedLaplace_def, ← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      simp only [f, max_eq_left ht.le, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
        ← Complex.ofReal_exp]
    have hf0 : Real.mittagLefflerOne α (-c * max (0 : ℝ) 0 ^ α) = 1 := by
      simp [Real.zero_rpow hα0.ne']
    rw [hlhs, hrhs_lap, hf0, Complex.ofReal_one] at hibp
    have hreal : -(c / (c + s ^ α)) =
        s * (∫ t in Ioi (0 : ℝ),
          Real.exp (-s * t) * Real.mittagLefflerOne α (-c * t ^ α)) - 1 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one]
      exact hibp
    have hsα_pos : 0 < s ^ α := Real.rpow_pos_of_pos hs α
    have hsum_pos : 0 < s ^ α + c := add_pos hsα_pos hc_pos
    have hmul : s * (∫ t in Ioi (0 : ℝ),
          Real.exp (-s * t) * Real.mittagLefflerOne α (-c * t ^ α)) =
        s ^ α / (s ^ α + c) := by
      calc _ = 1 - c / (c + s ^ α) := by linarith
        _ = s ^ α / (s ^ α + c) := by field_simp [hsum_pos.ne']; ring
    have hs_rpow : s ^ α / s = s ^ (α - 1) := by
      conv_lhs => rhs; rw [← Real.rpow_one s]
      rw [← Real.rpow_sub hs]
    calc _ = (s ^ α / (s ^ α + c)) / s := (eq_div_iff hs.ne').mpr (by linarith [hmul])
      _ = (s ^ α / s) / (s ^ α + c) := by ring
      _ = s ^ (α - 1) / (s ^ α + c) := by rw [hs_rpow]

/-- Integral kernel identity for $E_\alpha(-c t^\alpha)$ under Riemann--Liouville convolution of
order $1 - \alpha$:
$$\int_0^t (t - \tau)^{-\alpha}(-c\tau^{\alpha-1} E_{\alpha,\alpha}(-c\tau^\alpha))\,\mathrm{d}\tau
= \Gamma(1 - \alpha)(-c E_\alpha(-c t^\alpha)).$$ -/
theorem integral_caputo_kernel_ml {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (c t : ℝ)
    (ht : 0 < t) :
    (∫ τ in Ioo (0 : ℝ) t, (t - τ) ^ (-α) *
        (-c * τ ^ (α - 1) * Real.mittagLeffler α α (-c * τ ^ α))) =
      Real.Gamma (1 - α) * (-c * Real.mittagLefflerOne α (-c * t ^ α)) := by
  have h1 : (∫ τ in Ioo (0 : ℝ) t, (t - τ) ^ (-α) *
        (-c * τ ^ (α - 1) * Real.mittagLeffler α α (-c * τ ^ α))) =
      t * ∫ u in (0 : ℝ)..1, (t - t * u) ^ (-α) *
        (-c * (t * u) ^ (α - 1) * Real.mittagLeffler α α (-c * (t * u) ^ α)) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
    have h := intervalIntegral.smul_integral_comp_mul_left
      (f := fun τ : ℝ ↦
        (t - τ) ^ (-α) * (-c * τ ^ (α - 1) * Real.mittagLeffler α α (-c * τ ^ α)))
      t (a := (0 : ℝ)) (b := 1)
    simpa only [mul_zero, mul_one, smul_eq_mul] using h.symm
  rw [h1, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  have hchg : (∫ u in Ioo (0 : ℝ) 1, t * ((t - t * u) ^ (-α) *
        (-c * (t * u) ^ (α - 1) * Real.mittagLeffler α α (-c * (t * u) ^ α)))) =
      ∫ u in Ioo (0 : ℝ) 1, -c * ((1 - u) ^ (1 - α - 1) * u ^ (α - 1) *
        Real.mittagLeffler α α (-c * t ^ α * u ^ α)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    rw [show t - t * u = t * (1 - u) by ring, Real.mul_rpow ht.le h1u.le,
      Real.mul_rpow ht.le hu.1.le, Real.mul_rpow ht.le hu.1.le, show 1 - α - 1 = -α by ring,
      show -c * (t ^ α * u ^ α) = -c * t ^ α * u ^ α by ring]
    have htpow : t * t ^ (-α) * t ^ (α - 1) = 1 := by
      have ht_mul : t ^ (-α) * t ^ (α - 1) = t ^ (-1 : ℝ) := by
        rw [← Real.rpow_add ht]; congr 1; ring
      rw [mul_assoc, ht_mul, Real.rpow_neg_one, mul_inv_cancel₀ ht.ne']
    calc t * (t ^ (-α) * (1 - u) ^ (-α) *
          (-c * (t ^ (α - 1) * u ^ (α - 1)) * Real.mittagLeffler α α (-c * t ^ α * u ^ α)))
        = (t * t ^ (-α) * t ^ (α - 1)) * (-c * ((1 - u) ^ (-α) * u ^ (α - 1) *
            Real.mittagLeffler α α (-c * t ^ α * u ^ α))) := by ring
      _ = _ := by rw [htpow, one_mul]
  rw [hchg, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hbeta := Real.mittagLeffler_eq_integral_beta hα0 hα1 (-c * t ^ α)
  rw [Real.mittagLefflerOne_def, hbeta]
  field_simp [(Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne']

/-- Caputo eigenfunction identity for $E_\alpha(-c t^\alpha)$: for $0 < \alpha < 1$, $c \in
\mathbb{R}$, and $t > 0$,
$$D_t^\alpha \bigl(E_\alpha(-c \max(\cdot, 0)^\alpha)\bigr)(t) = -c E_\alpha(-c t^\alpha).$$ -/
theorem caputoTimeDeriv_mittagLefflerOne_neg {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (c : ℝ) {t : ℝ} (ht : 0 < t) :
    caputoTimeDeriv α (fun τ ↦ Real.mittagLefflerOne α (-c * (max τ 0) ^ α)) t =
      -c * Real.mittagLefflerOne α (-c * t ^ α) := by
  let f : ℝ → ℝ := fun τ ↦ Real.mittagLefflerOne α (-c * (max τ 0) ^ α)
  rw [caputoTimeDeriv_eq_setIntegral hα1]
  have hcongr : (∫ τ in Ioo (0 : ℝ) t, (t - τ) ^ (-α) • deriv f τ) =
      ∫ τ in Ioo (0 : ℝ) t, (t - τ) ^ (-α) *
        (-c * τ ^ (α - 1) * Real.mittagLeffler α α (-c * τ ^ α)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    have hev : f =ᶠ[𝓝 τ] fun s : ℝ ↦ Real.mittagLefflerOne α (-c * s ^ α) :=
      Filter.Eventually.mono (Ioi_mem_nhds hτ.1) fun s hs ↦ by
        simp only [f, max_eq_left (mem_Ioi.mp hs).le]
    rw [smul_eq_mul,
      ((Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 (-c) hτ.1).congr_of_eventuallyEq hev).deriv]
  rw [hcongr, integral_caputo_kernel_ml hα0 hα1 c t ht, smul_eq_mul,
    inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne']

end MittagLefflerEigen

end Papers.arxiv_2610_06631
