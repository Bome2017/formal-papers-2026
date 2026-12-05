module

/- Source paper attribution (adapted work):
   Adapted from: Nilo Schwencke and Roland Maier, "Beyond PINNs: A Unified
   Gauss--Newton and Petrov--Galerkin Framework for Neural and Hybrid PDE
   Solvers", arXiv:2609.20641 (v1), https://arxiv.org/abs/2609.20641v1.
   Copyright (c) 2026 Nilo Schwencke, Roland Maier. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors or licensors is implied.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Analytical PDE Benchmarks, Green Sections, and Hybrid Compensators (`arXiv:2609.20641`, Section 5)

Analytical properties of the smooth and singular PDE benchmarks, Riesz point-evaluation Green
sections, variational reference energies, and hybrid finite element--neural compensators from
Section 5 of Nilo Schwencke and Roland Maier, *Beyond PINNs: A Unified Gauss--Newton and
Petrov--Galerkin Framework for Neural and Hybrid PDE Solvers* (`arXiv:2609.20641v1`).

## Main declarations

- **Smooth 1D Neumann benchmarks and $H^1(-1, 1)$ Green section**:
  - `neumannBenchmarkSol`, `neumannBenchmarkForcing`,
    `neumannBenchmarkSol_ode`: smooth manufactured solution $u(x) = \cos(\pi x)$
    with homogeneous Neumann boundary values and exact linear/cubic reaction-diffusion forcing.
  - `neumannGreenKernel`, `integral_h1_neumannGreenKernel`,
    `integral_h1_neumannGreenKernel_split`: symmetric, strictly positive
    $H^1(-1, 1)$ point-evaluation Green kernel and its exact reproducing identity in single-interval
    and split-subinterval forms.
  - `neumannWeakResidual`,
    `integral_strong_eq_neumannWeakResidual`,
    `neumannWeakResidual_neumannBenchmarkSol`: integration-by-parts weak residual
    functional, linear simplification, and exact vanishing on the manufactured solution.
- **Deep Ritz and Energy Natural Gradient functionals**:
  - `deepRitzLinearEnergy`, `energyNonlinearFunctional`,
    `energyNonlinearMetric`,
    `second_variation_energyNonlinearFunctional`: linear Deep Ritz and quartic
    nonlinear reference energies, positive semidefinite state-dependent natural-gradient metric, and
    exact second directional variation identity.
- **Multiscale diffusion, jump forcing, $H_0^1(0, 1)$ Green kernel, and line source**:
  - `multiscaleDiffusionCoeff`, `jumpForcingProfile`,
    `contDiff_jumpForcingProfile`: uniform $[1/3, 1]$ ellipticity bounds for the
    oscillatory diffusion coefficient and $C^1(\mathbb{R})$ regularity with second-derivative jump
    across $x = 1/2$ for the jump-forcing profile.
  - `dirichletUnitGreenKernel`,
    `integral_h01_dirichletUnitGreenKernel`,
    `integral_h01_dirichletUnitGreenKernel_split`: one-dimensional $H_0^1(0, 1)$
    point-evaluation Green kernel $g_t(x) = \min(x, t) - x t$ and exact reproducing identity.
  - `lineSourceSolution`, `lineSourceRegForcing`,
    `lineSourceFunctional`, `lineSourceSolution_weak_green`:
    two-dimensional line-source solution on $(0, 1)^2$ and exact weak Green identity combining the
    volumetric regular forcing with the singular line-source functional along $\{x = 1/2\}$.
- **Piecewise-affine $C^1$ compensator vanishing**:
  - `IsPiecewiseAffineOnUnitPartition`,
    `exists_affine_of_isPiecewiseAffineOnUnitPartition_of_differentiableOn`,
    `eq_zero_of_isPiecewiseAffineOnUnitPartition_of_contDiffOn`,
    `compensator_eq_zero_of_exact_recovery`: global affineness of interior
    differentiable $P_1$ functions on $[0, 1]$, triviality $V_n \cap C^1([0, 1]) = \{0\}$ under
    homogeneous Dirichlet boundary values, and vanishing of the finite element compensator at exact
    smooth recovery.

## Source correspondence

- `\label{subsec:experiments-energy-vs-residual}`, `\label{eq:exp-smooth-weak-residual}`:
  `neumannBenchmarkSol`, `neumannBenchmarkForcing`, `neumannGreenKernel`, `neumannWeakResidual`,
  `integral_h1_neumannGreenKernel`, `integral_strong_eq_neumannWeakResidual`.
- `\label{eq:exp-linear-energy}`,
  `\label{eq:exp-nonlinear-energy-metric}`: `deepRitzLinearEnergy`, `energyNonlinearFunctional`,
  `energyNonlinearMetric`, `second_variation_energyNonlinearFunctional`.
- `\label{subsec:experiments-petrov-hybrid}`, `\label{eq:exp-ls-problem}`:
  `multiscaleDiffusionCoeff`, `jumpForcingProfile`, `dirichletUnitGreenKernel`,
  `lineSourceSolution`, `lineSourceRegForcing`, `lineSourceFunctional`,
  `lineSourceSolution_weak_green`.
- Section 5.2.4 compensator regularity analysis (lines 2718--2744):
  `IsPiecewiseAffineOnUnitPartition`,
  `exists_affine_of_isPiecewiseAffineOnUnitPartition_of_differentiableOn`,
  `eq_zero_of_isPiecewiseAffineOnUnitPartition_of_contDiffOn`,
  `compensator_eq_zero_of_exact_recovery`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_20641

/-! ### Private Calculus and Integration Helpers -/

private lemma hasDerivAt_of_eq {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hfg : ∀ y, g y = f y) (hfg' : g' = f') : HasDerivAt g g' x :=
  hfg' ▸ hf.congr_of_eventuallyEq (Filter.Eventually.of_forall hfg)

private lemma deriv_quartic_zero (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    deriv (fun r : ℝ ↦ c₀ + r * c₁ + r ^ 2 * c₂ + r ^ 3 * c₃ + r ^ 4 * c₄) 0 = c₁ :=
  (hasDerivAt_of_eq
    (((((hasDerivAt_const (0 : ℝ) c₀).add ((hasDerivAt_id (0 : ℝ)).mul_const c₁)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const c₂)).add
      (((hasDerivAt_id (0 : ℝ)).pow 3).mul_const c₃)).add
      (((hasDerivAt_id (0 : ℝ)).pow 4).mul_const c₄))
    (fun r ↦ by simp) (by simp)).deriv

private lemma integral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f₁ f₂ : ℝ → ℝ}
    (h : ∀ x ∈ Set.Ioo a b, f₁ x = f₂ x) :
    (∫ x in a..b, f₁ x) = ∫ x in a..b, f₂ x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume b] with x hxb hx
  rw [Set.uIoc_of_le hab] at hx
  exact h x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩

private lemma intervalIntegrable_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f₁ f₂ : ℝ → ℝ}
    (h : ∀ x ∈ Set.Ioo a b, f₁ x = f₂ x)
    (hf₁ : IntervalIntegrable f₁ MeasureTheory.volume a b) :
    IntervalIntegrable f₂ MeasureTheory.volume a b := by
  refine hf₁.congr_ae ?_
  rw [Set.uIoc_of_le hab]
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc,
    MeasureTheory.ae_restrict_of_ae (MeasureTheory.Measure.ae_ne MeasureTheory.volume b)]
    with x hx hxb
  exact h x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩

private lemma subinterval_h1_ftc {c d a b : ℝ} (hcd : c < d) (hca : c ≤ a) (hab : a ≤ b)
    (hbd : b ≤ d) {v K G G' : ℝ → ℝ} (hv : ContDiffOn ℝ 1 v (Set.Icc c d))
    (hG_cont : Continuous G) (hG'_cont : Continuous G')
    (hG'_deriv : ∀ x, HasDerivAt G' (G x) x)
    (hK_eq : ∀ x ∈ Set.Ioo a b, K x = G x)
    (hdK_eq : ∀ x ∈ Set.Ioo a b, deriv K x = G' x) :
    IntervalIntegrable (fun x ↦ deriv v x * deriv K x + v x * K x) MeasureTheory.volume a b ∧
    (∫ x in a..b, (deriv v x * deriv K x + v x * K x)) = v b * G' b - v a * G' a := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp [IntervalIntegrable]
  · have hsub : Set.Icc a b ⊆ Set.Icc c d := Set.Icc_subset_Icc hca hbd
    let g : ℝ → ℝ := fun x ↦ derivWithin v (Set.Icc c d) x * G' x + v x * G x
    have hg_int : IntervalIntegrable g MeasureTheory.volume a b :=
      ((((hv.continuousOn_derivWithin (uniqueDiffOn_Icc hcd) le_rfl).mono hsub).mul
        hG'_cont.continuousOn).add
        ((hv.continuousOn.mono hsub).mul hG_cont.continuousOn)).intervalIntegrable_of_Icc hlt.le
    have hIoo : ∀ x ∈ Set.Ioo a b, g x = deriv v x * deriv K x + v x * K x := fun x hx ↦ by
      simp [g, derivWithin_of_mem_nhds (Icc_mem_nhds (hca.trans_lt hx.1) (hx.2.trans_le hbd)),
        hdK_eq x hx, hK_eq x hx]
    refine ⟨intervalIntegrable_congr_Ioo hlt.le hIoo hg_int, ?_⟩
    rw [← integral_congr_Ioo hlt.le hIoo]
    have hF_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun x ↦ v x * G' x) (g x) x := fun x hx ↦ by
      have hnhds := Icc_mem_nhds (hca.trans_lt hx.1) (hx.2.trans_le hbd)
      exact hasDerivAt_of_eq
        (((hv.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt.mul (hG'_deriv x))
        (fun _ ↦ rfl) (by simp [g, derivWithin_of_mem_nhds hnhds])
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le
      ((hv.continuousOn.mono hsub).mul hG'_cont.continuousOn) hF_deriv hg_int

private lemma subinterval_ibp_neg_dderiv {a b : ℝ} (hab : a ≤ b) {v K G G' : ℝ → ℝ}
    (hdv : ContDiff ℝ 1 (deriv v)) (hG_cont : Continuous G) (hG'_cont : Continuous G')
    (hG_deriv : ∀ x, HasDerivAt G (G' x) x)
    (hK_Icc : ∀ x ∈ Set.Icc a b, K x = G x)
    (hdK_Ioo : ∀ x ∈ Set.Ioo a b, deriv K x = G' x) :
    (∫ x in a..b, -deriv (deriv v) x * K x) =
      -deriv v b * K b + deriv v a * K a + ∫ x in a..b, deriv v x * deriv K x := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · let g : ℝ → ℝ := fun x ↦ -deriv (deriv v) x * G x - deriv v x * G' x
    have hF : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y ↦ -deriv v y * G y) (g x) x := fun x _ ↦
      hasDerivAt_of_eq ((hdv.differentiable one_ne_zero x).hasDerivAt.neg.mul (hG_deriv x))
        (fun y ↦ by simp) (by simp only [g, Pi.neg_apply]; ring)
    have hA : IntervalIntegrable (fun x ↦ -deriv (deriv v) x * G x) MeasureTheory.volume a b :=
      ((hdv.continuous_deriv le_rfl).neg.mul hG_cont).intervalIntegrable a b
    have hB : IntervalIntegrable (fun x ↦ deriv v x * G' x) MeasureTheory.volume a b :=
      (hdv.continuous.mul hG'_cont).intervalIntegrable a b
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hA.sub hB)
    rw [show g = fun x ↦ -deriv (deriv v) x * G x - deriv v x * G' x from rfl,
      intervalIntegral.integral_sub hA hB] at hftc
    have hcA : (∫ x in a..b, -deriv (deriv v) x * K x) = ∫ x in a..b, -deriv (deriv v) x * G x :=
      integral_congr_Ioo hlt.le fun x hx ↦ by rw [hK_Icc x ⟨hx.1.le, hx.2.le⟩]
    have hcB : (∫ x in a..b, deriv v x * deriv K x) = ∫ x in a..b, deriv v x * G' x :=
      integral_congr_Ioo hlt.le fun x hx ↦ by rw [hdK_Ioo x hx]
    rw [hcA, hcB, hK_Icc b ⟨hlt.le, le_rfl⟩, hK_Icc a ⟨le_rfl, hlt.le⟩]
    linarith

private lemma integral_sum5_cont {a b : ℝ} {f₀ f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (h₃ : Continuous f₃) (h₄ : Continuous f₄) :
    (∫ x in a..b, (f₀ x + f₁ x + f₂ x + f₃ x + f₄ x)) =
      (∫ x in a..b, f₀ x) + (∫ x in a..b, f₁ x) + (∫ x in a..b, f₂ x) +
        (∫ x in a..b, f₃ x) + ∫ x in a..b, f₄ x := by
  have i₀ := h₀.intervalIntegrable (μ := MeasureTheory.volume) a b
  have i₁ := h₁.intervalIntegrable (μ := MeasureTheory.volume) a b
  have i₂ := h₂.intervalIntegrable (μ := MeasureTheory.volume) a b
  have i₃ := h₃.intervalIntegrable (μ := MeasureTheory.volume) a b
  have i₄ := h₄.intervalIntegrable (μ := MeasureTheory.volume) a b
  have h1 := intervalIntegral.integral_add (((i₀.add i₁).add i₂).add i₃) i₄
  have h2 := intervalIntegral.integral_add ((i₀.add i₁).add i₂) i₃
  have h3 := intervalIntegral.integral_add (i₀.add i₁) i₂
  have h4 := intervalIntegral.integral_add i₀ i₁
  simpa only [Pi.add_apply] using (h1.trans (by rw [h2, h3, h4]))

private lemma continuous_uncurry_fubini {G : ℝ → ℝ → ℝ} (hG : Continuous (Function.uncurry G)) :
    (∀ y, Continuous (fun x ↦ G x y)) ∧
    IntervalIntegrable (fun y ↦ ∫ x in (0 : ℝ)..1, G x y) MeasureTheory.volume 0 1 ∧
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, G x y) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, G x y := by
  have hslice : ∀ y, Continuous (fun x ↦ G x y) := fun y ↦ by
    have heq : (fun x ↦ G x y) = fun x ↦ Function.uncurry G (x, y) := rfl
    rw [heq]; fun_prop
  have hint : MeasureTheory.IntegrableOn (Function.uncurry G)
      (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) 1) :=
    (hG.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have hint_swap : MeasureTheory.IntegrableOn (Function.uncurry fun y x ↦ G x y)
      (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) 1) :=
    (((hG.comp continuous_swap : Continuous (Function.uncurry fun y x ↦ G x y)).continuousOn
      ).integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  refine ⟨hslice, ?_, MeasureTheory.intervalIntegral_intervalIntegral_swap hint⟩
  rw [intervalIntegrable_iff, MeasureTheory.IntegrableOn]
  have h1 : (fun y ↦ ∫ x in (0 : ℝ)..1, G x y) = fun y ↦ ∫ x in Set.uIoc (0 : ℝ) 1, G x y := by
    ext y; rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]; norm_num
  rw [h1]
  rw [MeasureTheory.IntegrableOn, MeasureTheory.Measure.volume_eq_prod ℝ ℝ,
    ← MeasureTheory.Measure.prod_restrict] at hint_swap
  exact hint_swap.integral_prod_left

/-! ### §5.1.1 Smooth 1D Neumann Benchmarks and Neumann Green Section -/

/-- Smooth manufactured solution $u(x) = \cos(\pi x)$ for the one-dimensional homogeneous Neumann
reaction-diffusion benchmarks on $(-1, 1)$. -/
def neumannBenchmarkSol (x : ℝ) : ℝ := Real.cos (Real.pi * x)

lemma neumannBenchmarkSol_def (x : ℝ) : neumannBenchmarkSol x = Real.cos (Real.pi * x) := by rfl

@[simp, grind =]
lemma neumannBenchmarkSol_zero : neumannBenchmarkSol 0 = 1 := by simp [neumannBenchmarkSol]

@[simp, grind =]
lemma neumannBenchmarkSol_one : neumannBenchmarkSol 1 = -1 := by simp [neumannBenchmarkSol]

@[simp, grind =]
lemma neumannBenchmarkSol_neg_one : neumannBenchmarkSol (-1) = -1 := by simp [neumannBenchmarkSol]

/-- The manufactured Neumann benchmark solution $u(x) = \cos(\pi x)$ is smooth of every order. -/
theorem contDiff_neumannBenchmarkSol {n : WithTop ℕ∞} : ContDiff ℝ n neumannBenchmarkSol :=
  Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

/-- Exact first derivative $u'(x) = -\pi \sin(\pi x)$ of `neumannBenchmarkSol`. -/
theorem deriv_neumannBenchmarkSol (x : ℝ) :
    deriv neumannBenchmarkSol x = -Real.pi * Real.sin (Real.pi * x) := by
  refine (hasDerivAt_of_eq (((hasDerivAt_id x).const_mul Real.pi).cos)
    (fun y ↦ by simp [neumannBenchmarkSol]) ?_).deriv
  simp only [id_eq]; ring

/-- Homogeneous Neumann boundary value $u'(-1) = 0$ at the left endpoint $x = -1$. -/
@[simp, grind =]
theorem deriv_neumannBenchmarkSol_neg_one : deriv neumannBenchmarkSol (-1) = 0 := by
  simp [deriv_neumannBenchmarkSol]

/-- Homogeneous Neumann boundary value $u'(1) = 0$ at the right endpoint $x = 1$. -/
@[simp, grind =]
theorem deriv_neumannBenchmarkSol_one : deriv neumannBenchmarkSol 1 = 0 := by
  simp [deriv_neumannBenchmarkSol]

/-- Exact second derivative $u''(x) = -\pi^2 \cos(\pi x)$ of `neumannBenchmarkSol`. -/
theorem deriv_deriv_neumannBenchmarkSol (x : ℝ) :
    deriv (deriv neumannBenchmarkSol) x = -Real.pi ^ 2 * Real.cos (Real.pi * x) := by
  rw [funext deriv_neumannBenchmarkSol]
  refine (hasDerivAt_of_eq ((((hasDerivAt_id x).const_mul Real.pi).sin).const_mul (-Real.pi))
    (fun y ↦ by simp) ?_).deriv
  simp only [id_eq]; ring

/-- Manufactured forcing $f(x) = \pi^2 \cos(\pi x) + \rho(\cos(\pi x))$ for $-u'' + \rho(u) = f$
on $(-1, 1)$. -/
def neumannBenchmarkForcing (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.pi ^ 2 * Real.cos (Real.pi * x) + ρ (Real.cos (Real.pi * x))

lemma neumannBenchmarkForcing_def (ρ : ℝ → ℝ) (x : ℝ) :
    neumannBenchmarkForcing ρ x =
      Real.pi ^ 2 * Real.cos (Real.pi * x) + ρ (Real.cos (Real.pi * x)) := by rfl

/-- `neumannBenchmarkSol` satisfies $-u''(x) + \rho(u(x)) = f(x)$ pointwise on $\mathbb{R}$ for
every reaction nonlinearity $\rho : \mathbb{R} \to \mathbb{R}$. -/
theorem neumannBenchmarkSol_ode (ρ : ℝ → ℝ) (x : ℝ) :
    -deriv (deriv neumannBenchmarkSol) x + ρ (neumannBenchmarkSol x) =
      neumannBenchmarkForcing ρ x := by
  rw [deriv_deriv_neumannBenchmarkSol, neumannBenchmarkSol_def, neumannBenchmarkForcing_def]; ring

/-- Linear reaction specialization ($\rho(s) = s$) of $-u'' + \rho(u) = f$ for
`neumannBenchmarkSol`. -/
@[simp, grind =]
theorem neumannBenchmarkSol_linear_ode (x : ℝ) :
    -deriv (deriv neumannBenchmarkSol) x + neumannBenchmarkSol x =
      neumannBenchmarkForcing id x :=
  neumannBenchmarkSol_ode id x

/-- Cubic reaction specialization ($\rho(s) = s^3$) of $-u'' + \rho(u) = f$ for
`neumannBenchmarkSol`. -/
@[simp, grind =]
theorem neumannBenchmarkSol_cubic_ode (x : ℝ) :
    -deriv (deriv neumannBenchmarkSol) x + neumannBenchmarkSol x ^ 3 =
      neumannBenchmarkForcing (· ^ 3) x :=
  neumannBenchmarkSol_ode (· ^ 3) x

/-- Riesz point-evaluation Green kernel on $H^1(-1, 1)$:
$g_t(x) = \cosh(\min(x, t) + 1) \cosh(1 - \max(x, t)) / \sinh(2)$. -/
def neumannGreenKernel (t x : ℝ) : ℝ :=
  Real.cosh (min x t + 1) * Real.cosh (1 - max x t) / Real.sinh 2

lemma neumannGreenKernel_def (t x : ℝ) :
    neumannGreenKernel t x =
      Real.cosh (min x t + 1) * Real.cosh (1 - max x t) / Real.sinh 2 := by rfl

/-- Symmetry $g_t(x) = g_x(t)$ of the $H^1(-1, 1)$ Neumann Green kernel. -/
theorem neumannGreenKernel_comm (t x : ℝ) :
    neumannGreenKernel t x = neumannGreenKernel x t := by
  simp only [neumannGreenKernel, min_comm, max_comm]

/-- Strict positivity $0 < g_t(x)$ of `neumannGreenKernel` for all $t, x \in \mathbb{R}$. -/
theorem neumannGreenKernel_pos (t x : ℝ) : 0 < neumannGreenKernel t x := by
  unfold neumannGreenKernel
  exact div_pos (mul_pos (Real.cosh_pos _) (Real.cosh_pos _))
    (Real.sinh_pos_iff.mpr (by norm_num))

/-- Nonnegativity $0 \le g_t(x)$ of `neumannGreenKernel`. -/
theorem neumannGreenKernel_nonneg (t x : ℝ) : 0 ≤ neumannGreenKernel t x :=
  (neumannGreenKernel_pos t x).le

/-- Continuity of $x \mapsto g_t(x)$ on $\mathbb{R}$. -/
theorem continuous_neumannGreenKernel (t : ℝ) : Continuous (neumannGreenKernel t) := by
  unfold neumannGreenKernel; fun_prop

/-- Joint continuity of $(t, x) \mapsto g_t(x)$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_uncurry_neumannGreenKernel :
    Continuous (Function.uncurry neumannGreenKernel) := by
  have h : Function.uncurry neumannGreenKernel = fun p : ℝ × ℝ ↦
      Real.cosh (min p.2 p.1 + 1) * Real.cosh (1 - max p.2 p.1) / Real.sinh 2 := by
    ext ⟨t, x⟩; rfl
  rw [h]; fun_prop

private def neumannGreenLeft (t x : ℝ) : ℝ := Real.cosh (x + 1) * Real.cosh (1 - t) / Real.sinh 2
private def neumannGreenRight (t x : ℝ) : ℝ := Real.cosh (t + 1) * Real.cosh (1 - x) / Real.sinh 2
private def neumannGreenLeftDeriv (t x : ℝ) : ℝ :=
  Real.sinh (x + 1) * Real.cosh (1 - t) / Real.sinh 2
private def neumannGreenRightDeriv (t x : ℝ) : ℝ :=
  -Real.cosh (t + 1) * Real.sinh (1 - x) / Real.sinh 2

private lemma hasDerivAt_neumannGreenLeft (t x : ℝ) :
    HasDerivAt (neumannGreenLeft t) (neumannGreenLeftDeriv t x) x :=
  hasDerivAt_of_eq (((((hasDerivAt_id x).add_const (1 : ℝ)).cosh).mul_const
    (Real.cosh (1 - t))).div_const (Real.sinh 2))
    (fun y ↦ by simp [neumannGreenLeft]) (by simp [neumannGreenLeftDeriv])

private lemma hasDerivAt_neumannGreenLeftDeriv (t x : ℝ) :
    HasDerivAt (neumannGreenLeftDeriv t) (neumannGreenLeft t x) x :=
  hasDerivAt_of_eq (((((hasDerivAt_id x).add_const (1 : ℝ)).sinh).mul_const
    (Real.cosh (1 - t))).div_const (Real.sinh 2))
    (fun y ↦ by simp [neumannGreenLeftDeriv]) (by simp [neumannGreenLeft])

private lemma hasDerivAt_neumannGreenRight (t x : ℝ) :
    HasDerivAt (neumannGreenRight t) (neumannGreenRightDeriv t x) x :=
  hasDerivAt_of_eq (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).cosh).const_mul
    (Real.cosh (t + 1))).div_const (Real.sinh 2))
    (fun y ↦ by simp [neumannGreenRight]) (by simp [neumannGreenRightDeriv])

private lemma hasDerivAt_neumannGreenRightDeriv (t x : ℝ) :
    HasDerivAt (neumannGreenRightDeriv t) (neumannGreenRight t x) x :=
  hasDerivAt_of_eq (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).sinh).const_mul
    (-Real.cosh (t + 1))).div_const (Real.sinh 2))
    (fun y ↦ by simp [neumannGreenRightDeriv]) (by simp [neumannGreenRight])

/-- Derivative of `neumannGreenKernel t` on the left branch $x < t$. -/
theorem deriv_neumannGreenKernel_of_lt {t x : ℝ} (hxt : x < t) :
    deriv (neumannGreenKernel t) x = Real.sinh (x + 1) * Real.cosh (1 - t) / Real.sinh 2 := by
  have heq : neumannGreenKernel t =ᶠ[nhds x] neumannGreenLeft t := by
    filter_upwards [gt_mem_nhds hxt] with y hyt
    simp [neumannGreenKernel, neumannGreenLeft, min_eq_left hyt.le, max_eq_right hyt.le]
  rw [heq.deriv_eq]; exact (hasDerivAt_neumannGreenLeft t x).deriv

/-- Derivative of `neumannGreenKernel t` on the right branch $t < x$. -/
theorem deriv_neumannGreenKernel_of_gt {t x : ℝ} (htx : t < x) :
    deriv (neumannGreenKernel t) x = -Real.cosh (t + 1) * Real.sinh (1 - x) / Real.sinh 2 := by
  have heq : neumannGreenKernel t =ᶠ[nhds x] neumannGreenRight t := by
    filter_upwards [lt_mem_nhds htx] with y hty
    simp [neumannGreenKernel, neumannGreenRight, min_eq_right hty.le, max_eq_left hty.le]
  rw [heq.deriv_eq]; exact (hasDerivAt_neumannGreenRight t x).deriv

private lemma integral_h1_neumannGreenKernel_left {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    {v : ℝ → ℝ} (hv : ContDiffOn ℝ 1 v (Set.Icc (-1) 1)) :
    IntervalIntegrable
      (fun x ↦ deriv v x * deriv (neumannGreenKernel t) x + v x * neumannGreenKernel t x)
      MeasureTheory.volume (-1) t ∧
    (∫ x in (-1 : ℝ)..t,
        (deriv v x * deriv (neumannGreenKernel t) x + v x * neumannGreenKernel t x)) =
      v t * Real.sinh (t + 1) * Real.cosh (1 - t) / Real.sinh 2 := by
  obtain ⟨hint, hval⟩ := subinterval_h1_ftc (by norm_num) le_rfl ht.1 ht.2 hv
    (by unfold neumannGreenLeft; fun_prop) (by unfold neumannGreenLeftDeriv; fun_prop)
    (hasDerivAt_neumannGreenLeftDeriv t)
    (fun x hx ↦ by
      simp [neumannGreenKernel, neumannGreenLeft, min_eq_left hx.2.le, max_eq_right hx.2.le])
    (fun x hx ↦ deriv_neumannGreenKernel_of_lt hx.2)
  refine ⟨hint, hval.trans ?_⟩
  simp only [neumannGreenLeftDeriv, neg_add_cancel, Real.sinh_zero, zero_mul, zero_div,
    mul_zero, sub_zero]
  ring

private lemma integral_h1_neumannGreenKernel_right {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    {v : ℝ → ℝ} (hv : ContDiffOn ℝ 1 v (Set.Icc (-1) 1)) :
    IntervalIntegrable
      (fun x ↦ deriv v x * deriv (neumannGreenKernel t) x + v x * neumannGreenKernel t x)
      MeasureTheory.volume t 1 ∧
    (∫ x in t..1,
        (deriv v x * deriv (neumannGreenKernel t) x + v x * neumannGreenKernel t x)) =
      v t * Real.cosh (t + 1) * Real.sinh (1 - t) / Real.sinh 2 := by
  obtain ⟨hint, hval⟩ := subinterval_h1_ftc (by norm_num) ht.1 ht.2 le_rfl hv
    (by unfold neumannGreenRight; fun_prop) (by unfold neumannGreenRightDeriv; fun_prop)
    (hasDerivAt_neumannGreenRightDeriv t)
    (fun x hx ↦ by
      simp [neumannGreenKernel, neumannGreenRight, min_eq_right hx.1.le, max_eq_left hx.1.le])
    (fun x hx ↦ deriv_neumannGreenKernel_of_gt hx.1)
  refine ⟨hint, hval.trans ?_⟩
  simp only [neumannGreenRightDeriv, sub_self, Real.sinh_zero, mul_zero, zero_div, zero_sub]
  ring

/-- Split-subinterval $H^1(-1, 1)$ Riesz reproducing identity at $t \in [-1, 1]$ for functions
$v \in C^1([-1, 1])$. -/
theorem integral_h1_neumannGreenKernel_split_of_contDiffOn {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) {v : ℝ → ℝ} (hv : ContDiffOn ℝ 1 v (Set.Icc (-1) 1)) :
    (∫ x in (-1 : ℝ)..t,
        (deriv v x * deriv (neumannGreenKernel t) x + v x * neumannGreenKernel t x)) +
      (∫ x in t..1,
        (deriv v x * deriv (neumannGreenKernel t) x + v x * neumannGreenKernel t x)) = v t := by
  rw [(integral_h1_neumannGreenKernel_left ht hv).2,
    (integral_h1_neumannGreenKernel_right ht hv).2]
  have hsinh_ne : Real.sinh 2 ≠ 0 := (Real.sinh_pos_iff.mpr (by norm_num)).ne'
  have hsum : Real.sinh (t + 1) * Real.cosh (1 - t) +
      Real.cosh (t + 1) * Real.sinh (1 - t) = Real.sinh 2 := by
    have hadd := (Real.sinh_add (t + 1) (1 - t)).symm
    have h2 : (t + 1) + (1 - t) = 2 := by ring
    rwa [h2] at hadd
  calc
    v t * Real.sinh (t + 1) * Real.cosh (1 - t) / Real.sinh 2 +
        v t * Real.cosh (t + 1) * Real.sinh (1 - t) / Real.sinh 2
      = v t * (Real.sinh (t + 1) * Real.cosh (1 - t) +
          Real.cosh (t + 1) * Real.sinh (1 - t)) / Real.sinh 2 := by ring
    _ = v t * Real.sinh 2 / Real.sinh 2 := by rw [hsum]
    _ = v t := mul_div_cancel_right₀ (v t) hsinh_ne

/-- Split-subinterval $H^1(-1, 1)$ Riesz reproducing identity at $t \in [-1, 1]$ for $v \in C^1$. -/
theorem integral_h1_neumannGreenKernel_split {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) :
    (∫ x in (-1 : ℝ)..t,
        (deriv v x * deriv (neumannGreenKernel t) x + v x * neumannGreenKernel t x)) +
      (∫ x in t..1,
        (deriv v x * deriv (neumannGreenKernel t) x + v x * neumannGreenKernel t x)) = v t :=
  integral_h1_neumannGreenKernel_split_of_contDiffOn ht hv.contDiffOn

/-- Single-interval $H^1(-1, 1)$ Riesz reproducing identity for $t \in [-1, 1]$ and
$v \in C^1([-1, 1])$. -/
theorem integral_h1_neumannGreenKernel_of_contDiffOn {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) {v : ℝ → ℝ} (hv : ContDiffOn ℝ 1 v (Set.Icc (-1) 1)) :
    (∫ x in (-1 : ℝ)..1,
        (deriv v x * deriv (neumannGreenKernel t) x + v x * neumannGreenKernel t x)) = v t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (integral_h1_neumannGreenKernel_left ht hv).1
    (integral_h1_neumannGreenKernel_right ht hv).1]
  exact integral_h1_neumannGreenKernel_split_of_contDiffOn ht hv

/-- Exact $H^1(-1, 1)$ Riesz reproducing identity: for every $t \in [-1, 1]$ and $v \in C^1$,
the $H^1(-1, 1)$ inner product of $v$ with `neumannGreenKernel t` equals $v(t)$. -/
theorem integral_h1_neumannGreenKernel {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) :
    (∫ x in (-1 : ℝ)..1,
        (deriv v x * deriv (neumannGreenKernel t) x + v x * neumannGreenKernel t x)) = v t :=
  integral_h1_neumannGreenKernel_of_contDiffOn ht hv.contDiffOn

/-- Weak PDE residual functional tested against `neumannGreenKernel t` on $(-1, 1)$ with retained
boundary derivative terms at $\pm 1$. -/
def neumannWeakResidual (ρ f v : ℝ → ℝ) (t : ℝ) : ℝ :=
  v t + deriv v (-1) * neumannGreenKernel t (-1) - deriv v 1 * neumannGreenKernel t 1 +
    (∫ x in (-1 : ℝ)..1, (ρ (v x) - v x) * neumannGreenKernel t x) -
    ∫ x in (-1 : ℝ)..1, f x * neumannGreenKernel t x

lemma neumannWeakResidual_def (ρ f v : ℝ → ℝ) (t : ℝ) :
    neumannWeakResidual ρ f v t =
      v t + deriv v (-1) * neumannGreenKernel t (-1) - deriv v 1 * neumannGreenKernel t 1 +
        (∫ x in (-1 : ℝ)..1, (ρ (v x) - v x) * neumannGreenKernel t x) -
        ∫ x in (-1 : ℝ)..1, f x * neumannGreenKernel t x := by rfl

/-- Integration-by-parts identity relating the strong reaction-diffusion residual tested against
`neumannGreenKernel t` to `neumannWeakResidual ρ f v t` for $t \in [-1, 1]$ and $v \in C^2$. -/
theorem integral_strong_eq_neumannWeakResidual {ρ f v : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) (hv : ContDiff ℝ 2 v) (hρ : Continuous ρ)
    (hf : ContinuousOn f (Set.Icc (-1) 1)) :
    (∫ x in (-1 : ℝ)..1, (-deriv (deriv v) x + ρ (v x) - f x) * neumannGreenKernel t x) =
      neumannWeakResidual ρ f v t := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hdv1 : ContDiff ℝ 1 (deriv v) := ((contDiff_succ_iff_deriv (n := 1)).mp hv).2.2
  have hg_cont : Continuous (neumannGreenKernel t) := continuous_neumannGreenKernel t
  have hv_cont : Continuous v := hv1.continuous
  have hvg_cont : Continuous (fun x ↦ v x * neumannGreenKernel t x) := hv_cont.mul hg_cont
  have hddvg_cont : Continuous (fun x ↦ -deriv (deriv v) x * neumannGreenKernel t x) :=
    (hdv1.continuous_deriv le_rfl).neg.mul hg_cont
  have hint_ibp_left := subinterval_ibp_neg_dderiv ht.1 hdv1
    (by unfold neumannGreenLeft; fun_prop) (by unfold neumannGreenLeftDeriv; fun_prop)
    (hasDerivAt_neumannGreenLeft t)
    (fun x hx ↦ by
      simp [neumannGreenKernel, neumannGreenLeft, min_eq_left hx.2, max_eq_right hx.2])
    (fun x hx ↦ deriv_neumannGreenKernel_of_lt hx.2)
  have hint_ibp_right := subinterval_ibp_neg_dderiv ht.2 hdv1
    (by unfold neumannGreenRight; fun_prop) (by unfold neumannGreenRightDeriv; fun_prop)
    (hasDerivAt_neumannGreenRight t)
    (fun x hx ↦ by
      simp [neumannGreenKernel, neumannGreenRight, min_eq_right hx.1, max_eq_left hx.1])
    (fun x hx ↦ deriv_neumannGreenKernel_of_gt hx.1)
  have h_ddv_int := hddvg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1
  have h_vg_int := hvg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1
  have h_rhov_int := (by fun_prop : Continuous (fun x ↦ (ρ (v x) - v x) *
    neumannGreenKernel t x)).intervalIntegrable (μ := MeasureTheory.volume) (-1) 1
  have h_fg_int : IntervalIntegrable (fun x ↦ f x * neumannGreenKernel t x)
      MeasureTheory.volume (-1) 1 :=
    (hf.mul hg_cont.continuousOn).intervalIntegrable_of_Icc (by norm_num)
  have h_dg_L : IntervalIntegrable (fun x ↦ deriv v x * deriv (neumannGreenKernel t) x)
      MeasureTheory.volume (-1) t := by
    convert (integral_h1_neumannGreenKernel_left ht hv1.contDiffOn).1.sub
      (hvg_cont.intervalIntegrable (-1) t) using 1
    ext x; ring
  have h_dg_R : IntervalIntegrable (fun x ↦ deriv v x * deriv (neumannGreenKernel t) x)
      MeasureTheory.volume t 1 := by
    convert (integral_h1_neumannGreenKernel_right ht hv1.contDiffOn).1.sub
      (hvg_cont.intervalIntegrable t 1) using 1
    ext x; ring
  have h_ibp_full :
      (∫ x in (-1 : ℝ)..1, -deriv (deriv v) x * neumannGreenKernel t x) =
        deriv v (-1) * neumannGreenKernel t (-1) - deriv v 1 * neumannGreenKernel t 1 +
          ∫ x in (-1 : ℝ)..1, deriv v x * deriv (neumannGreenKernel t) x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hddvg_cont.intervalIntegrable (-1) t) (hddvg_cont.intervalIntegrable t 1),
      hint_ibp_left, hint_ibp_right,
      ← intervalIntegral.integral_add_adjacent_intervals h_dg_L h_dg_R]
    ring
  have heq : (fun x ↦ (-deriv (deriv v) x + ρ (v x) - f x) * neumannGreenKernel t x) =
      fun x ↦ ((-deriv (deriv v) x * neumannGreenKernel t x + v x * neumannGreenKernel t x) +
        (ρ (v x) - v x) * neumannGreenKernel t x) - f x * neumannGreenKernel t x := by
    ext x; ring
  have h_h1_repro := integral_h1_neumannGreenKernel ht hv1
  rw [intervalIntegral.integral_add (h_dg_L.trans h_dg_R) h_vg_int] at h_h1_repro
  rw [heq, intervalIntegral.integral_sub ((h_ddv_int.add h_vg_int).add h_rhov_int) h_fg_int,
    intervalIntegral.integral_add (h_ddv_int.add h_vg_int) h_rhov_int,
    intervalIntegral.integral_add h_ddv_int h_vg_int, h_ibp_full, neumannWeakResidual_def]
  linarith

/-- For the linear reaction $\rho = \mathrm{id}$, the $(\rho(v) - v)$ integral in
`neumannWeakResidual` vanishes identically. -/
@[simp, grind =]
theorem neumannWeakResidual_id (f v : ℝ → ℝ) (t : ℝ) :
    neumannWeakResidual id f v t =
      v t + deriv v (-1) * neumannGreenKernel t (-1) - deriv v 1 * neumannGreenKernel t 1 -
        ∫ x in (-1 : ℝ)..1, f x * neumannGreenKernel t x := by
  simp [neumannWeakResidual]

/-- The weak residual of `neumannBenchmarkSol` with forcing `neumannBenchmarkForcing ρ` vanishes
identically for every continuous $\rho$ and every $t \in [-1, 1]$. -/
theorem neumannWeakResidual_neumannBenchmarkSol {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    neumannWeakResidual ρ (neumannBenchmarkForcing ρ) neumannBenchmarkSol t = 0 := by
  have hf : ContinuousOn (neumannBenchmarkForcing ρ) (Set.Icc (-1) 1) :=
    (by unfold neumannBenchmarkForcing; fun_prop : Continuous _).continuousOn
  rw [← integral_strong_eq_neumannWeakResidual ht contDiff_neumannBenchmarkSol hρ hf]
  simp [neumannBenchmarkSol_ode]

/-- Linear ($\rho = \mathrm{id}$) zero-weak-residual specialization for `neumannBenchmarkSol`. -/
@[grind =]
theorem neumannWeakResidual_id_neumannBenchmarkSol {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    neumannWeakResidual id (neumannBenchmarkForcing id) neumannBenchmarkSol t = 0 :=
  neumannWeakResidual_neumannBenchmarkSol continuous_id ht

/-- Cubic ($\rho(s) = s^3$) zero-weak-residual specialization for `neumannBenchmarkSol`. -/
@[simp, grind =]
theorem neumannWeakResidual_cubic_neumannBenchmarkSol {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    neumannWeakResidual (· ^ 3) (neumannBenchmarkForcing (· ^ 3)) neumannBenchmarkSol t = 0 :=
  neumannWeakResidual_neumannBenchmarkSol (continuous_pow 3) ht

/-! ### §5.1.2 Deep Ritz and Energy Natural Gradient Functionals -/

/-- Deep Ritz variational energy functional for the linear Neumann problem $-u'' + u = f$ on
$(-1, 1)$: $\mathcal{E}_{\mathrm{lin}}(v) = \frac{1}{2} \int_{-1}^1 (v'(x)^2 + v(x)^2)\,dx -
\int_{-1}^1 f(x) v(x)\,dx$. -/
def deepRitzLinearEnergy (f v : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, (deriv v x ^ 2 + v x ^ 2)) -
    ∫ x in (-1 : ℝ)..1, f x * v x

lemma deepRitzLinearEnergy_def (f v : ℝ → ℝ) :
    deepRitzLinearEnergy f v =
      (1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, (deriv v x ^ 2 + v x ^ 2)) -
        ∫ x in (-1 : ℝ)..1, f x * v x := by rfl

/-- First directional variation of `deepRitzLinearEnergy` at $v \in C^1$ along $w \in C^1$. -/
theorem deriv_deepRitzLinearEnergy {f v w : ℝ → ℝ} (hv : ContDiff ℝ 1 v)
    (hw : ContDiff ℝ 1 w) (hf : ContinuousOn f (Set.Icc (-1) 1)) :
    deriv (fun r : ℝ ↦ deepRitzLinearEnergy f (fun x ↦ v x + r * w x)) 0 =
      (∫ x in (-1 : ℝ)..1, (deriv v x * deriv w x + v x * w x)) -
        ∫ x in (-1 : ℝ)..1, f x * w x := by
  have hvc : Continuous v := hv.continuous
  have hwc : Continuous w := hw.continuous
  have hdvc : Continuous (deriv v) := hv.continuous_deriv le_rfl
  have hdwc : Continuous (deriv w) := hw.continuous_deriv le_rfl
  let c₁ := (∫ x in (-1 : ℝ)..1, (deriv v x * deriv w x + v x * w x)) -
    ∫ x in (-1 : ℝ)..1, f x * w x
  let c₂ := (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, (deriv w x ^ 2 + w x ^ 2)
  have hexpand : (fun r : ℝ ↦ deepRitzLinearEnergy f (fun x ↦ v x + r * w x)) =
      fun r : ℝ ↦ deepRitzLinearEnergy f v + r * c₁ + r ^ 2 * c₂ + r ^ 3 * 0 + r ^ 4 * 0 := by
    ext r
    have hdl : ∀ x, deriv (fun y ↦ v y + r * w y) x = deriv v x + r * deriv w x := fun x ↦
      (((hv.differentiable one_ne_zero x).hasDerivAt).add
        (((hw.differentiable one_ne_zero x).hasDerivAt).const_mul r)).deriv
    have hq : (fun x ↦ (deriv v x + r * deriv w x) ^ 2 + (v x + r * w x) ^ 2) = fun x ↦
        (deriv v x ^ 2 + v x ^ 2) + 2 * r * (deriv v x * deriv w x + v x * w x) +
          r ^ 2 * (deriv w x ^ 2 + w x ^ 2) + 0 + 0 := by ext x; ring
    have hf1 : IntervalIntegrable (fun x ↦ f x * v x) MeasureTheory.volume (-1) 1 :=
      (hf.mul hvc.continuousOn).intervalIntegrable_of_Icc (by norm_num)
    have hf2 : IntervalIntegrable (fun x ↦ r * (f x * w x)) MeasureTheory.volume (-1) 1 :=
      (continuousOn_const.mul (hf.mul hwc.continuousOn)).intervalIntegrable_of_Icc (by norm_num)
    simp only [deepRitzLinearEnergy, hdl]
    rw [hq, integral_sum5_cont (by fun_prop) (by fun_prop) (by fun_prop)
      continuous_const continuous_const,
      show (fun x ↦ f x * (v x + r * w x)) = fun x ↦ f x * v x + r * (f x * w x) by ext x; ring,
      intervalIntegral.integral_add hf1 hf2]
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_zero, c₁, c₂]; ring
  rw [hexpand]
  exact deriv_quartic_zero _ c₁ c₂ 0 0

/-- Quartic nonlinear variational energy functional for $-u'' + u^3 = f$ on $(-1, 1)$:
$\mathcal{E}_{\mathrm{nl}}(v) = \frac{1}{2} \int_{-1}^1 v'(x)^2\,dx +
\frac{1}{4} \int_{-1}^1 v(x)^4\,dx - \int_{-1}^1 f(x) v(x)\,dx$. -/
def energyNonlinearFunctional (f v : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, deriv v x ^ 2) +
    (1 / 4 : ℝ) * (∫ x in (-1 : ℝ)..1, v x ^ 4) -
    ∫ x in (-1 : ℝ)..1, f x * v x

lemma energyNonlinearFunctional_def (f v : ℝ → ℝ) :
    energyNonlinearFunctional f v =
      (1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, deriv v x ^ 2) +
        (1 / 4 : ℝ) * (∫ x in (-1 : ℝ)..1, v x ^ 4) -
        ∫ x in (-1 : ℝ)..1, f x * v x := by rfl

/-- State-dependent Energy Natural Gradient bilinear form associated with the second variation of
`energyNonlinearFunctional`:
$D^2 \mathcal{E}_{\mathrm{nl}}(v)[w, z] = \int_{-1}^1 w'(x) z'(x)\,dx +
3 \int_{-1}^1 v(x)^2 w(x) z(x)\,dx$. -/
def energyNonlinearMetric (v w z : ℝ → ℝ) : ℝ :=
  (∫ x in (-1 : ℝ)..1, deriv w x * deriv z x) +
    3 * ∫ x in (-1 : ℝ)..1, v x ^ 2 * w x * z x

lemma energyNonlinearMetric_def (v w z : ℝ → ℝ) :
    energyNonlinearMetric v w z =
      (∫ x in (-1 : ℝ)..1, deriv w x * deriv z x) +
        3 * ∫ x in (-1 : ℝ)..1, v x ^ 2 * w x * z x := by rfl

/-- Symmetry of `energyNonlinearMetric` in the tangent directions $w$ and $z$. -/
theorem energyNonlinearMetric_comm (v w z : ℝ → ℝ) :
    energyNonlinearMetric v w z = energyNonlinearMetric v z w := by
  unfold energyNonlinearMetric
  congr 1
  · congr 1; ext x; ring
  · congr 2; ext x; ring

/-- Positive semidefiniteness $0 \le D^2 \mathcal{E}_{\mathrm{nl}}(v)[w, w]$ of the nonlinear
energy metric. -/
theorem energyNonlinearMetric_self_nonneg (v w : ℝ → ℝ) :
    0 ≤ energyNonlinearMetric v w w := by
  unfold energyNonlinearMetric
  have h1 : 0 ≤ ∫ x in (-1 : ℝ)..1, deriv w x * deriv w x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ mul_self_nonneg (deriv w x)
  have h2 : 0 ≤ ∫ x in (-1 : ℝ)..1, v x ^ 2 * w x * w x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ by
      have : v x ^ 2 * w x * w x = (v x * w x) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
  linarith

/-- First directional variation of `energyNonlinearFunctional` at $v \in C^1$ along $w \in C^1$. -/
theorem deriv_energyNonlinearFunctional {f v w : ℝ → ℝ} (hv : ContDiff ℝ 1 v)
    (hw : ContDiff ℝ 1 w) (hf : ContinuousOn f (Set.Icc (-1) 1)) :
    deriv (fun r : ℝ ↦ energyNonlinearFunctional f (fun x ↦ v x + r * w x)) 0 =
      (∫ x in (-1 : ℝ)..1, deriv v x * deriv w x) +
        (∫ x in (-1 : ℝ)..1, v x ^ 3 * w x) -
        ∫ x in (-1 : ℝ)..1, f x * w x := by
  have hvc : Continuous v := hv.continuous
  have hwc : Continuous w := hw.continuous
  have hdvc : Continuous (deriv v) := hv.continuous_deriv le_rfl
  have hdwc : Continuous (deriv w) := hw.continuous_deriv le_rfl
  let c₁ := (∫ x in (-1 : ℝ)..1, deriv v x * deriv w x) +
    (∫ x in (-1 : ℝ)..1, v x ^ 3 * w x) - ∫ x in (-1 : ℝ)..1, f x * w x
  let c₂ := (1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, deriv w x ^ 2) +
    (3 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, v x ^ 2 * w x ^ 2
  let c₃ := ∫ x in (-1 : ℝ)..1, v x * w x ^ 3
  let c₄ := (1 / 4 : ℝ) * ∫ x in (-1 : ℝ)..1, w x ^ 4
  have hexpand : (fun r : ℝ ↦ energyNonlinearFunctional f (fun x ↦ v x + r * w x)) =
      fun r : ℝ ↦ energyNonlinearFunctional f v +
        r * c₁ + r ^ 2 * c₂ + r ^ 3 * c₃ + r ^ 4 * c₄ := by
    ext r
    have hdl : ∀ x, deriv (fun y ↦ v y + r * w y) x = deriv v x + r * deriv w x := fun x ↦
      (((hv.differentiable one_ne_zero x).hasDerivAt).add
        (((hw.differentiable one_ne_zero x).hasDerivAt).const_mul r)).deriv
    have heq_d : (fun x ↦ (deriv v x + r * deriv w x) ^ 2) = fun x ↦
        deriv v x ^ 2 + 2 * r * (deriv v x * deriv w x) + r ^ 2 * deriv w x ^ 2 + 0 + 0 := by
      ext x; ring
    have heq_q : (fun x ↦ (v x + r * w x) ^ 4) = fun x ↦
        v x ^ 4 + 4 * r * (v x ^ 3 * w x) + 6 * r ^ 2 * (v x ^ 2 * w x ^ 2) +
          4 * r ^ 3 * (v x * w x ^ 3) + r ^ 4 * w x ^ 4 := by ext x; ring
    have hf0 : IntervalIntegrable (fun x ↦ f x * v x) MeasureTheory.volume (-1) 1 :=
      (hf.mul hvc.continuousOn).intervalIntegrable_of_Icc (by norm_num)
    have hf1 : IntervalIntegrable (fun x ↦ r * (f x * w x)) MeasureTheory.volume (-1) 1 :=
      (continuousOn_const.mul (hf.mul hwc.continuousOn)).intervalIntegrable_of_Icc (by norm_num)
    simp only [energyNonlinearFunctional, hdl]
    rw [heq_d, heq_q,
      integral_sum5_cont (by fun_prop) (by fun_prop) (by fun_prop)
        continuous_const continuous_const,
      integral_sum5_cont (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop),
      show (fun x ↦ f x * (v x + r * w x)) = fun x ↦ f x * v x + r * (f x * w x) by ext x; ring,
      intervalIntegral.integral_add hf0 hf1]
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_zero,
      c₁, c₂, c₃, c₄]; ring
  rw [hexpand]
  exact deriv_quartic_zero _ c₁ c₂ c₃ c₄

/-- Second directional variation identity: for $v, w, z \in C^1$ and $f$ continuous on $[-1, 1]$,
$\left.\frac{d}{ds}\right|_{s=0} \left.\frac{d}{dr}\right|_{r=0}
\mathcal{E}_{\mathrm{nl}}(v + r w + s z) = D^2 \mathcal{E}_{\mathrm{nl}}(v)[w, z]$. -/
theorem second_variation_energyNonlinearFunctional {f v w z : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w) (hz : ContDiff ℝ 1 z)
    (hf : ContinuousOn f (Set.Icc (-1) 1)) :
    deriv (fun s : ℝ ↦
        deriv (fun r : ℝ ↦ energyNonlinearFunctional f (fun x ↦ v x + r * w x + s * z x)) 0) 0 =
      energyNonlinearMetric v w z := by
  have hvc : Continuous v := hv.continuous
  have hwc : Continuous w := hw.continuous
  have hzc : Continuous z := hz.continuous
  have hdvc : Continuous (deriv v) := hv.continuous_deriv le_rfl
  have hdwc : Continuous (deriv w) := hw.continuous_deriv le_rfl
  have hdzc : Continuous (deriv z) := hz.continuous_deriv le_rfl
  let d₀ := (∫ x in (-1 : ℝ)..1, deriv v x * deriv w x) +
    (∫ x in (-1 : ℝ)..1, v x ^ 3 * w x) - ∫ x in (-1 : ℝ)..1, f x * w x
  let d₁ := energyNonlinearMetric v w z
  let d₂ := 3 * ∫ x in (-1 : ℝ)..1, v x * w x * z x ^ 2
  let d₃ := ∫ x in (-1 : ℝ)..1, w x * z x ^ 3
  have Dinner : (fun s : ℝ ↦
        deriv (fun r : ℝ ↦ energyNonlinearFunctional f (fun x ↦ v x + r * w x + s * z x)) 0) =
      fun s : ℝ ↦ d₀ + s * d₁ + s ^ 2 * d₂ + s ^ 3 * d₃ + s ^ 4 * 0 := by
    ext s
    have hvs : ContDiff ℝ 1 (fun x ↦ v x + s * z x) := hv.add (contDiff_const.mul hz)
    have hswap : (fun r : ℝ ↦ energyNonlinearFunctional f (fun x ↦ v x + r * w x + s * z x)) =
        fun r : ℝ ↦ energyNonlinearFunctional f (fun x ↦ (v x + s * z x) + r * w x) := by
      ext r; congr 1; ext x; ring
    rw [hswap, deriv_energyNonlinearFunctional hvs hw hf]
    have hdl : ∀ x, deriv (fun y ↦ v y + s * z y) x = deriv v x + s * deriv z x := fun x ↦
      (((hv.differentiable one_ne_zero x).hasDerivAt).add
        (((hz.differentiable one_ne_zero x).hasDerivAt).const_mul s)).deriv
    simp only [hdl]
    have heq_a : (fun x ↦ (deriv v x + s * deriv z x) * deriv w x) =
        fun x ↦ deriv v x * deriv w x + s * (deriv w x * deriv z x) + 0 + 0 + 0 := by
      ext x; ring
    have heq_b : (fun x ↦ (v x + s * z x) ^ 3 * w x) = fun x ↦
        v x ^ 3 * w x + 3 * s * (v x ^ 2 * w x * z x) + 3 * s ^ 2 * (v x * w x * z x ^ 2) +
          s ^ 3 * (w x * z x ^ 3) + 0 := by ext x; ring
    rw [heq_a, heq_b,
      integral_sum5_cont (by fun_prop) (by fun_prop)
        continuous_const continuous_const continuous_const,
      integral_sum5_cont (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop) continuous_const]
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_zero,
      d₀, d₁, d₂, d₃, energyNonlinearMetric]; ring
  rw [Dinner]
  exact deriv_quartic_zero d₀ d₁ d₂ d₃ 0

/-! ### §5.2 Multiscale Diffusion, Jump Forcing, $H_0^1(0, 1)$ Green Kernel, and Line Source -/

/-- Oscillatory multiscale diffusion coefficient
$A_\varepsilon(x) = 1 / (2 + \cos(2 \pi x / \varepsilon))$. -/
def multiscaleDiffusionCoeff (ε x : ℝ) : ℝ :=
  1 / (2 + Real.cos (2 * Real.pi * x / ε))

lemma multiscaleDiffusionCoeff_def (ε x : ℝ) :
    multiscaleDiffusionCoeff ε x = 1 / (2 + Real.cos (2 * Real.pi * x / ε)) := by rfl

/-- Uniform lower ellipticity bound $1/3 \le A_\varepsilon(x)$ for all
$\varepsilon, x \in \mathbb{R}$. -/
theorem one_third_le_multiscaleDiffusionCoeff (ε x : ℝ) :
    (1 / 3 : ℝ) ≤ multiscaleDiffusionCoeff ε x := by
  unfold multiscaleDiffusionCoeff
  have h1 : -1 ≤ Real.cos (2 * Real.pi * x / ε) := Real.neg_one_le_cos _
  have h2 : Real.cos (2 * Real.pi * x / ε) ≤ 1 := Real.cos_le_one _
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- Uniform upper bound $A_\varepsilon(x) \le 1$ for all $\varepsilon, x \in \mathbb{R}$. -/
theorem multiscaleDiffusionCoeff_le_one (ε x : ℝ) :
    multiscaleDiffusionCoeff ε x ≤ 1 := by
  unfold multiscaleDiffusionCoeff
  have h1 : -1 ≤ Real.cos (2 * Real.pi * x / ε) := Real.neg_one_le_cos _
  rw [div_le_iff₀ (by linarith)]; linarith

/-- Strict positivity $0 < A_\varepsilon(x)$ of `multiscaleDiffusionCoeff`. -/
theorem multiscaleDiffusionCoeff_pos (ε x : ℝ) :
    0 < multiscaleDiffusionCoeff ε x :=
  lt_of_lt_of_le (by norm_num) (one_third_le_multiscaleDiffusionCoeff ε x)

/-- $\varepsilon$-periodicity $A_\varepsilon(x + \varepsilon) = A_\varepsilon(x)$ for
$\varepsilon \ne 0$. -/
theorem multiscaleDiffusionCoeff_periodic {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    multiscaleDiffusionCoeff ε (x + ε) = multiscaleDiffusionCoeff ε x := by
  unfold multiscaleDiffusionCoeff
  have harg : 2 * Real.pi * (x + ε) / ε = 2 * Real.pi * x / ε + 2 * Real.pi := by field_simp
  rw [harg, Real.cos_add_two_pi]

/-- One-dimensional $x$-profile of the jump-forcing manufactured solution:
$p(x) = x^2 / 2 - 3 x / 8$ for $x < 1/2$ and $p(x) = (x - 1) / 8$ for $x \ge 1/2$. -/
def jumpForcingProfile (x : ℝ) : ℝ :=
  if x < 1 / 2 then x ^ 2 / 2 - 3 * x / 8 else (x - 1) / 8

lemma jumpForcingProfile_def (x : ℝ) :
    jumpForcingProfile x = if x < 1 / 2 then x ^ 2 / 2 - 3 * x / 8 else (x - 1) / 8 := by rfl

@[simp, grind =]
lemma jumpForcingProfile_zero : jumpForcingProfile 0 = 0 := by unfold jumpForcingProfile; norm_num

@[simp, grind =]
lemma jumpForcingProfile_one : jumpForcingProfile 1 = 0 := by unfold jumpForcingProfile; norm_num

/-- Interface value $p(1/2) = -1/16$ of `jumpForcingProfile`. -/
@[grind =]
theorem jumpForcingProfile_one_half : jumpForcingProfile (1 / 2) = -1 / 16 := by
  unfold jumpForcingProfile; norm_num

private lemma hasDerivAt_jumpForcingProfile (x : ℝ) :
    HasDerivAt jumpForcingProfile (if x < 1 / 2 then x - 3 / 8 else 1 / 8) x := by
  rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
  · split_ifs
    · have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 - 3 * y / 8) (x - 3 / 8) x :=
        hasDerivAt_of_eq ((((hasDerivAt_id x).pow 2).div_const 2).sub
          (((hasDerivAt_id x).const_mul 3).div_const 8))
          (fun y ↦ by simp) (by simp only [id_eq]; ring)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hlt] with y hy
      rw [jumpForcingProfile_def]; split_ifs <;> linarith
    · linarith
  · split_ifs with h
    · linarith
    · have hleft_eq : ∀ y ∈ Set.Iic (1 / 2 : ℝ),
          jumpForcingProfile y = y ^ 2 / 2 - 3 * y / 8 := fun y hy ↦ by
        rw [jumpForcingProfile_def]; split_ifs with hlt
        · rfl
        · have : y = 1 / 2 := le_antisymm hy (not_lt.mp hlt)
          subst this; norm_num
      have hright_eq : ∀ y ∈ Set.Ici (1 / 2 : ℝ),
          jumpForcingProfile y = (y - 1) / 8 := fun y hy ↦ by
        rw [jumpForcingProfile_def]; split_ifs with hlt <;> linarith [Set.mem_Ici.mp hy]
      have hd_l : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 - 3 * y / 8) (1 / 8) (1 / 2) :=
        hasDerivAt_of_eq ((((hasDerivAt_id (1 / 2 : ℝ)).pow 2).div_const 2).sub
          (((hasDerivAt_id (1 / 2 : ℝ)).const_mul 3).div_const 8)) (fun y ↦ by simp) (by norm_num)
      have hd_r : HasDerivAt (fun y : ℝ ↦ (y - 1) / 8) (1 / 8) (1 / 2) :=
        hasDerivAt_of_eq (((hasDerivAt_id (1 / 2 : ℝ)).sub_const 1).div_const 8)
          (fun y ↦ by simp) (by norm_num)
      have hunion := (hd_l.hasDerivWithinAt.congr hleft_eq
        (hleft_eq (1 / 2) (le_rfl : (1 / 2 : ℝ) ≤ 1 / 2))).union
        (hd_r.hasDerivWithinAt.congr hright_eq
          (hright_eq (1 / 2) (le_rfl : (1 / 2 : ℝ) ≤ 1 / 2)))
      rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · split_ifs with h
    · linarith
    · have hd : HasDerivAt (fun y : ℝ ↦ (y - 1) / 8) (1 / 8) x :=
        hasDerivAt_of_eq (((hasDerivAt_id x).sub_const 1).div_const 8)
          (fun y ↦ by simp) (by norm_num)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hgt] with y hy
      rw [jumpForcingProfile_def]; split_ifs <;> linarith

/-- Exact first derivative of `jumpForcingProfile` on all of $\mathbb{R}$. -/
theorem deriv_jumpForcingProfile (x : ℝ) :
    deriv jumpForcingProfile x = if x < 1 / 2 then x - 3 / 8 else 1 / 8 :=
  (hasDerivAt_jumpForcingProfile x).deriv

/-- Interface slope $p'(1/2) = 1/8$ of `jumpForcingProfile` across $x = 1/2$. -/
@[grind =]
theorem deriv_jumpForcingProfile_one_half : deriv jumpForcingProfile (1 / 2) = 1 / 8 := by
  simp [deriv_jumpForcingProfile]

/-- Global $C^1(\mathbb{R})$ regularity of `jumpForcingProfile` across the interface $x = 1/2$. -/
theorem contDiff_jumpForcingProfile : ContDiff ℝ 1 jumpForcingProfile := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_jumpForcingProfile x).differentiableAt, ?_⟩
  have hmin : deriv jumpForcingProfile = fun x ↦ 1 / 8 + min (x - 1 / 2) 0 := by
    ext x; rw [deriv_jumpForcingProfile]; split_ifs with h
    · rw [min_eq_left (by linarith)]; ring
    · rw [min_eq_right (by linarith)]; ring
  rw [hmin]; fun_prop

/-- Second derivative $p''(x) = 1$ of `jumpForcingProfile` on the left half $x < 1/2$. -/
theorem deriv_deriv_jumpForcingProfile_of_lt {x : ℝ} (hx : x < 1 / 2) :
    deriv (deriv jumpForcingProfile) x = 1 := by
  have heq : deriv jumpForcingProfile =ᶠ[nhds x] fun y ↦ y - 3 / 8 := by
    filter_upwards [gt_mem_nhds hx] with y hy
    rw [deriv_jumpForcingProfile]; split_ifs <;> linarith
  rw [heq.deriv_eq]
  exact (hasDerivAt_of_eq ((hasDerivAt_id x).sub_const (3 / 8 : ℝ))
    (fun _ ↦ rfl) (by norm_num)).deriv

/-- Second derivative $p''(x) = 0$ of `jumpForcingProfile` on the right half $1/2 < x$. -/
theorem deriv_deriv_jumpForcingProfile_of_gt {x : ℝ} (hx : 1 / 2 < x) :
    deriv (deriv jumpForcingProfile) x = 0 := by
  have heq : deriv jumpForcingProfile =ᶠ[nhds x] fun _ ↦ (1 / 8 : ℝ) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [deriv_jumpForcingProfile]; split_ifs <;> linarith
  rw [heq.deriv_eq]
  exact deriv_const x (1 / 8 : ℝ)

/-- Non-differentiability of `deriv jumpForcingProfile` at the jump interface $x = 1/2$. -/
theorem not_differentiableAt_deriv_jumpForcingProfile_one_half :
    ¬ DifferentiableAt ℝ (deriv jumpForcingProfile) (1 / 2) := by
  intro hd
  have hleft_eq : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 2), deriv jumpForcingProfile y = y - 3 / 8 :=
    fun y hy ↦ by rw [deriv_jumpForcingProfile]; split_ifs <;> linarith [hy.2]
  have hright_eq : ∀ y ∈ Set.Icc (1 / 2 : ℝ) 1, deriv jumpForcingProfile y = 1 / 8 :=
    fun y hy ↦ by rw [deriv_jumpForcingProfile]; split_ifs <;> linarith [hy.1]
  have hdw_l1 : HasDerivWithinAt (deriv jumpForcingProfile) 1 (Set.Icc 0 (1 / 2)) (1 / 2) :=
    (((hasDerivAt_id (1 / 2 : ℝ)).sub_const (3 / 8 : ℝ)).hasDerivWithinAt).congr
      hleft_eq (hleft_eq (1 / 2) ⟨by norm_num, le_rfl⟩)
  have hdw_r0 : HasDerivWithinAt (deriv jumpForcingProfile) 0 (Set.Icc (1 / 2) 1) (1 / 2) :=
    ((hasDerivAt_const (1 / 2 : ℝ) (1 / 8 : ℝ)).hasDerivWithinAt).congr
      hright_eq (hright_eq (1 / 2) ⟨le_rfl, by norm_num⟩)
  have hud_l := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1 / 2) (1 / 2) ⟨by norm_num, le_rfl⟩
  have hud_r := uniqueDiffOn_Icc (by norm_num : (1 / 2 : ℝ) < 1) (1 / 2) ⟨le_rfl, by norm_num⟩
  have h1 := (hdw_l1.derivWithin hud_l).symm.trans
    (hd.hasDerivAt.hasDerivWithinAt.derivWithin hud_l)
  have h0 := (hdw_r0.derivWithin hud_r).symm.trans
    (hd.hasDerivAt.hasDerivWithinAt.derivWithin hud_r)
  linarith

/-- One-dimensional $H_0^1(0, 1)$ point-evaluation Green kernel $g_t(x) = \min(x, t) - x t$. -/
def dirichletUnitGreenKernel (t x : ℝ) : ℝ := min x t - x * t

lemma dirichletUnitGreenKernel_def (t x : ℝ) :
    dirichletUnitGreenKernel t x = min x t - x * t := by rfl

/-- Symmetry $g_t(x) = g_x(t)$ of `dirichletUnitGreenKernel`. -/
theorem dirichletUnitGreenKernel_comm (t x : ℝ) :
    dirichletUnitGreenKernel t x = dirichletUnitGreenKernel x t := by
  unfold dirichletUnitGreenKernel; rw [min_comm, mul_comm]

/-- Left-endpoint boundary vanishing $g_t(0) = 0$ for $0 \le t$. -/
@[simp, grind =]
theorem dirichletUnitGreenKernel_zero {t : ℝ} (ht : 0 ≤ t) :
    dirichletUnitGreenKernel t 0 = 0 := by simp [dirichletUnitGreenKernel, min_eq_left ht]

/-- Right-endpoint boundary vanishing $g_t(1) = 0$ for $t \le 1$. -/
@[simp, grind =]
theorem dirichletUnitGreenKernel_one {t : ℝ} (ht : t ≤ 1) :
    dirichletUnitGreenKernel t 1 = 0 := by simp [dirichletUnitGreenKernel, min_eq_right ht]

/-- Nonnegativity $0 \le g_t(x)$ of `dirichletUnitGreenKernel` on $[0, 1]^2$. -/
theorem dirichletUnitGreenKernel_nonneg {t x : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ dirichletUnitGreenKernel t x := by
  unfold dirichletUnitGreenKernel
  rcases le_total x t with hxt | htx
  · rw [min_eq_left hxt]; nlinarith [hx.1, ht.2]
  · rw [min_eq_right htx]; nlinarith [ht.1, hx.2]

/-- Derivative of `dirichletUnitGreenKernel t` on the left branch $x < t$. -/
theorem deriv_dirichletUnitGreenKernel_of_lt {t x : ℝ} (hxt : x < t) :
    deriv (dirichletUnitGreenKernel t) x = 1 - t := by
  have heq : dirichletUnitGreenKernel t =ᶠ[nhds x] fun y ↦ y * (1 - t) := by
    filter_upwards [gt_mem_nhds hxt] with y hyt
    simp only [dirichletUnitGreenKernel, min_eq_left hyt.le]; ring
  rw [heq.deriv_eq]
  exact (hasDerivAt_of_eq ((hasDerivAt_id x).mul_const (1 - t)) (fun _ ↦ rfl) (by simp)).deriv

/-- Derivative of `dirichletUnitGreenKernel t` on the right branch $t < x$. -/
theorem deriv_dirichletUnitGreenKernel_of_gt {t x : ℝ} (htx : t < x) :
    deriv (dirichletUnitGreenKernel t) x = -t := by
  have heq : dirichletUnitGreenKernel t =ᶠ[nhds x] fun y ↦ t - y * t := by
    filter_upwards [lt_mem_nhds htx] with y hty
    simp only [dirichletUnitGreenKernel, min_eq_right hty.le]
  rw [heq.deriv_eq]
  exact (hasDerivAt_of_eq ((hasDerivAt_const x t).sub ((hasDerivAt_id x).mul_const t))
    (fun y ↦ by simp) (by simp)).deriv

private lemma subinterval_const_deriv_ftc {a b c : ℝ} (h0a : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    {v K : ℝ → ℝ} (hv : ContDiffOn ℝ 1 v (Set.Icc 0 1))
    (hdK : ∀ x ∈ Set.Ioo a b, deriv K x = c) :
    IntervalIntegrable (fun x ↦ deriv v x * deriv K x) MeasureTheory.volume a b ∧
    (∫ x in a..b, deriv v x * deriv K x) = (v b - v a) * c := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp [IntervalIntegrable]
  · have hsub : Set.Icc a b ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc h0a hb1
    let g : ℝ → ℝ := fun x ↦ derivWithin v (Set.Icc 0 1) x * c
    have hg_int : IntervalIntegrable g MeasureTheory.volume a b :=
      (((hv.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) le_rfl).mono hsub).mul
        continuousOn_const).intervalIntegrable_of_Icc hlt.le
    have hIoo : ∀ x ∈ Set.Ioo a b, g x = deriv v x * deriv K x := fun x hx ↦ by
      simp [g, derivWithin_of_mem_nhds (Icc_mem_nhds (h0a.trans_lt hx.1) (hx.2.trans_le hb1)),
        hdK x hx]
    refine ⟨intervalIntegrable_congr_Ioo hlt.le hIoo hg_int, ?_⟩
    rw [← integral_congr_Ioo hlt.le hIoo]
    have hF_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun x ↦ v x * c) (g x) x := fun x hx ↦ by
      have hnhds := Icc_mem_nhds (h0a.trans_lt hx.1) (hx.2.trans_le hb1)
      exact hasDerivAt_of_eq
        (((hv.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt.mul_const c)
        (fun _ ↦ rfl) (by simp [g, derivWithin_of_mem_nhds hnhds])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun x ↦ v x * c)
      hlt.le ((hv.continuousOn.mono hsub).mul continuousOn_const) hF_deriv hg_int
    rw [hftc]; ring

/-- Split-subinterval $H_0^1(0, 1)$ reproducing identity at $t \in [0, 1]$ for $v \in C^1$
satisfying $v(0) = v(1) = 0$. -/
theorem integral_h01_dirichletUnitGreenKernel_split {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
    (∫ x in (0 : ℝ)..t, deriv v x * deriv (dirichletUnitGreenKernel t) x) +
      (∫ x in t..1, deriv v x * deriv (dirichletUnitGreenKernel t) x) = v t := by
  have hL := subinterval_const_deriv_ftc (c := 1 - t) le_rfl ht.1 ht.2 hv.contDiffOn
    (fun x hx ↦ deriv_dirichletUnitGreenKernel_of_lt hx.2)
  have hR := subinterval_const_deriv_ftc (c := -t) ht.1 ht.2 le_rfl hv.contDiffOn
    (fun x hx ↦ deriv_dirichletUnitGreenKernel_of_gt hx.1)
  rw [hL.2, hR.2, hv0, hv1]; ring

/-- Single-interval $H_0^1(0, 1)$ reproducing identity for $t \in [0, 1]$ and
$v \in C^1([0, 1])$ satisfying $v(0) = v(1) = 0$. -/
theorem integral_h01_dirichletUnitGreenKernel_of_contDiffOn {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {v : ℝ → ℝ} (hv : ContDiffOn ℝ 1 v (Set.Icc 0 1))
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
    (∫ x in (0 : ℝ)..1, deriv v x * deriv (dirichletUnitGreenKernel t) x) = v t := by
  have hL := subinterval_const_deriv_ftc (c := 1 - t) le_rfl ht.1 ht.2 hv
    (fun x hx ↦ deriv_dirichletUnitGreenKernel_of_lt hx.2)
  have hR := subinterval_const_deriv_ftc (c := -t) ht.1 ht.2 le_rfl hv
    (fun x hx ↦ deriv_dirichletUnitGreenKernel_of_gt hx.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals hL.1 hR.1, hL.2, hR.2, hv0, hv1]
  ring

/-- Exact $H_0^1(0, 1)$ Riesz reproducing identity: for every $t \in [0, 1]$ and $v \in C^1$ with
$v(0) = v(1) = 0$, $\int_0^1 v'(x) g_t'(x)\,dx = v(t)$. -/
theorem integral_h01_dirichletUnitGreenKernel {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
    (∫ x in (0 : ℝ)..1, deriv v x * deriv (dirichletUnitGreenKernel t) x) = v t :=
  integral_h01_dirichletUnitGreenKernel_of_contDiffOn ht hv.contDiffOn hv0 hv1

/-- Two-dimensional manufactured solution for the line-source Poisson benchmark on $(0, 1)^2$:
$u(x, y) = \min(x, 1 - x) y (1 - y) + \frac{1}{2} \sin(2 \pi x) \sin(2 \pi y)$. -/
def lineSourceSolution (x y : ℝ) : ℝ :=
  min x (1 - x) * y * (1 - y) +
    (1 / 2 : ℝ) * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y)

lemma lineSourceSolution_def (x y : ℝ) : lineSourceSolution x y = min x (1 - x) * y * (1 - y) +
    (1 / 2 : ℝ) * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) := by rfl

/-- Volumetric regular forcing term for the line-source Poisson benchmark on $(0, 1)^2$:
$f_{\mathrm{reg}}(x, y) = 2 \min(x, 1 - x) + 4 \pi^2 \sin(2 \pi x) \sin(2 \pi y)$. -/
def lineSourceRegForcing (x y : ℝ) : ℝ :=
  2 * min x (1 - x) + 4 * Real.pi ^ 2 * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y)

lemma lineSourceRegForcing_def (x y : ℝ) : lineSourceRegForcing x y = 2 * min x (1 - x) +
    4 * Real.pi ^ 2 * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) := by rfl

/-- One-dimensional singular line-source functional along $\{x = 1/2\} \times (0, 1)$:
$2 \int_0^1 y (1 - y) z(1/2, y)\,dy$. -/
def lineSourceFunctional (z : ℝ → ℝ → ℝ) : ℝ := 2 * ∫ y in (0 : ℝ)..1, y * (1 - y) * z (1 / 2) y

lemma lineSourceFunctional_def (z : ℝ → ℝ → ℝ) :
    lineSourceFunctional z = 2 * ∫ y in (0 : ℝ)..1, y * (1 - y) * z (1 / 2) y := by rfl

/-- Homogeneous Dirichlet vanishing $u(0, y) = 0$ on the left edge of $\partial([0, 1]^2)$. -/
@[simp, grind =]
theorem lineSourceSolution_zero_left (y : ℝ) : lineSourceSolution 0 y = 0 := by
  simp [lineSourceSolution]

/-- Homogeneous Dirichlet vanishing $u(1, y) = 0$ on the right edge of $\partial([0, 1]^2)$. -/
@[simp, grind =]
theorem lineSourceSolution_one_left (y : ℝ) : lineSourceSolution 1 y = 0 := by
  simp [lineSourceSolution]

/-- Homogeneous Dirichlet vanishing $u(x, 0) = 0$ on the bottom edge of $\partial([0, 1]^2)$. -/
@[simp, grind =]
theorem lineSourceSolution_zero_right (x : ℝ) : lineSourceSolution x 0 = 0 := by
  simp [lineSourceSolution]

/-- Homogeneous Dirichlet vanishing $u(x, 1) = 0$ on the top edge of $\partial([0, 1]^2)$. -/
@[simp, grind =]
theorem lineSourceSolution_one_right (x : ℝ) : lineSourceSolution x 1 = 0 := by
  simp [lineSourceSolution]

private lemma deriv_lineSourceSolution_y (x y : ℝ) :
    deriv (fun s ↦ lineSourceSolution x s) y =
      min x (1 - x) * (1 - 2 * y) +
        Real.pi * Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * y) :=
  (hasDerivAt_of_eq ((((hasDerivAt_id y).const_mul (min x (1 - x))).mul
      ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y))).add
    (((hasDerivAt_id y).const_mul (2 * Real.pi)).sin.const_mul
      ((1 / 2 : ℝ) * Real.sin (2 * Real.pi * x))))
    (fun s ↦ by simp [lineSourceSolution])
    (by simp only [Pi.sub_apply, id_eq]; ring)).deriv

private lemma lineSource_x_ibp {z : ℝ → ℝ → ℝ} (hz : ContDiff ℝ 1 (Function.uncurry z))
    (hzx0 : ∀ y, z 0 y = 0) (hzx1 : ∀ y, z 1 y = 0) (y : ℝ) :
    IntervalIntegrable
      (fun x ↦ deriv (fun s ↦ lineSourceSolution s y) x * deriv (fun s ↦ z s y) x)
      MeasureTheory.volume 0 1 ∧
    (∫ x in (0 : ℝ)..1,
        deriv (fun s ↦ lineSourceSolution s y) x * deriv (fun s ↦ z s y) x) =
      2 * y * (1 - y) * z (1 / 2) y +
        ∫ x in (0 : ℝ)..1,
          2 * Real.pi ^ 2 * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) * z x y := by
  have hzy_cd : ContDiff ℝ 1 (fun s ↦ z s y) := hz.comp (contDiff_id.prodMk contDiff_const)
  have hzy_diff : Differentiable ℝ (fun s ↦ z s y) := hzy_cd.differentiable one_ne_zero
  have hzy_cont : Continuous (fun s ↦ z s y) := hzy_cd.continuous
  have hdzy_cont : Continuous (deriv (fun s ↦ z s y)) := hzy_cd.continuous_deriv le_rfl
  let uxL : ℝ → ℝ := fun x ↦ y * (1 - y) +
    Real.pi * Real.cos (2 * Real.pi * x) * Real.sin (2 * Real.pi * y)
  let uxR : ℝ → ℝ := fun x ↦ -y * (1 - y) +
    Real.pi * Real.cos (2 * Real.pi * x) * Real.sin (2 * Real.pi * y)
  let uxx : ℝ → ℝ := fun x ↦
    -2 * Real.pi ^ 2 * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y)
  have huxL_deriv : ∀ x, HasDerivAt uxL (uxx x) x := fun x ↦
    hasDerivAt_of_eq ((hasDerivAt_const x (y * (1 - y))).add
      ((((hasDerivAt_id x).const_mul (2 * Real.pi)).cos.const_mul Real.pi).mul_const
        (Real.sin (2 * Real.pi * y))))
      (fun s ↦ by simp [uxL]) (by simp only [uxx, id_eq]; ring)
  have huxR_deriv : ∀ x, HasDerivAt uxR (uxx x) x := fun x ↦
    hasDerivAt_of_eq ((hasDerivAt_const x (-y * (1 - y))).add
      ((((hasDerivAt_id x).const_mul (2 * Real.pi)).cos.const_mul Real.pi).mul_const
        (Real.sin (2 * Real.pi * y))))
      (fun s ↦ by simp [uxR]) (by simp only [uxx, id_eq]; ring)
  have hL_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), uxL x * deriv (fun s ↦ z s y) x =
      deriv (fun s ↦ lineSourceSolution s y) x * deriv (fun s ↦ z s y) x := fun x hx ↦ by
    have heq : (fun s ↦ lineSourceSolution s y) =ᶠ[nhds x] fun s ↦ s * y * (1 - y) +
        (1 / 2 : ℝ) * Real.sin (2 * Real.pi * s) * Real.sin (2 * Real.pi * y) := by
      filter_upwards [gt_mem_nhds hx.2] with s hs
      rw [lineSourceSolution_def, min_eq_left (by linarith : s ≤ 1 - s)]
    have hd : deriv (fun s ↦ s * y * (1 - y) +
        (1 / 2 : ℝ) * Real.sin (2 * Real.pi * s) * Real.sin (2 * Real.pi * y)) x = uxL x :=
      (hasDerivAt_of_eq ((((hasDerivAt_id x).mul_const y).mul_const (1 - y)).add
        ((((hasDerivAt_id x).const_mul (2 * Real.pi)).sin.const_mul (1 / 2 : ℝ)).mul_const
          (Real.sin (2 * Real.pi * y))))
        (fun s ↦ by simp) (by simp only [id_eq]; ring)).deriv
    rw [heq.deriv_eq, hd]
  have hR_Ioo : ∀ x ∈ Set.Ioo (1 / 2 : ℝ) 1, uxR x * deriv (fun s ↦ z s y) x =
      deriv (fun s ↦ lineSourceSolution s y) x * deriv (fun s ↦ z s y) x := fun x hx ↦ by
    have heq : (fun s ↦ lineSourceSolution s y) =ᶠ[nhds x] fun s ↦ (1 - s) * y * (1 - y) +
        (1 / 2 : ℝ) * Real.sin (2 * Real.pi * s) * Real.sin (2 * Real.pi * y) := by
      filter_upwards [lt_mem_nhds hx.1] with s hs
      rw [lineSourceSolution_def, min_eq_right (by linarith : 1 - s ≤ s)]
    have hd : deriv (fun s ↦ (1 - s) * y * (1 - y) +
        (1 / 2 : ℝ) * Real.sin (2 * Real.pi * s) * Real.sin (2 * Real.pi * y)) x = uxR x :=
      (hasDerivAt_of_eq
        (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul_const y).mul_const (1 - y)).add
          ((((hasDerivAt_id x).const_mul (2 * Real.pi)).sin.const_mul (1 / 2 : ℝ)).mul_const
            (Real.sin (2 * Real.pi * y))))
        (fun s ↦ by simp) (by simp only [id_eq]; ring)).deriv
    rw [heq.deriv_eq, hd]
  have hL_cont : Continuous (fun x ↦ uxL x * deriv (fun s ↦ z s y) x) := by unfold uxL; fun_prop
  have hR_cont : Continuous (fun x ↦ uxR x * deriv (fun s ↦ z s y) x) := by unfold uxR; fun_prop
  have huxx_cont : Continuous (fun x ↦ uxx x * z x y) := by unfold uxx; fun_prop
  have hint_L := intervalIntegrable_congr_Ioo (by norm_num) hL_Ioo (hL_cont.intervalIntegrable _ _)
  have hint_R := intervalIntegrable_congr_Ioo (by norm_num) hR_Ioo (hR_cont.intervalIntegrable _ _)
  refine ⟨hint_L.trans hint_R, ?_⟩
  have hftc_L : (∫ x in (0 : ℝ)..(1 / 2), uxL x * deriv (fun s ↦ z s y) x) =
      uxL (1 / 2) * z (1 / 2) y - ∫ x in (0 : ℝ)..(1 / 2), uxx x * z x y := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ uxL s * z s y)
      (fun x _ ↦ hasDerivAt_of_eq ((huxL_deriv x).mul (hzy_diff x).hasDerivAt) (fun _ ↦ rfl) rfl)
      ((huxx_cont.intervalIntegrable (0 : ℝ) (1 / 2)).add (hL_cont.intervalIntegrable _ _))
    rw [intervalIntegral.integral_add (huxx_cont.intervalIntegrable _ _)
      (hL_cont.intervalIntegrable _ _)] at h1
    simp only [hzx0 y, mul_zero, sub_zero] at h1; linarith
  have hftc_R : (∫ x in (1 / 2 : ℝ)..1, uxR x * deriv (fun s ↦ z s y) x) =
      -uxR (1 / 2) * z (1 / 2) y - ∫ x in (1 / 2 : ℝ)..1, uxx x * z x y := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ uxR s * z s y)
      (fun x _ ↦ hasDerivAt_of_eq ((huxR_deriv x).mul (hzy_diff x).hasDerivAt) (fun _ ↦ rfl) rfl)
      ((huxx_cont.intervalIntegrable (1 / 2 : ℝ) 1).add (hR_cont.intervalIntegrable _ _))
    rw [intervalIntegral.integral_add (huxx_cont.intervalIntegrable _ _)
      (hR_cont.intervalIntegrable _ _)] at h1
    simp only [hzx1 y, mul_zero, zero_sub] at h1; linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_L hint_R,
    ← integral_congr_Ioo (by norm_num) hL_Ioo, ← integral_congr_Ioo (by norm_num) hR_Ioo,
    hftc_L, hftc_R]
  have huxx_adj : (∫ x in (0 : ℝ)..(1 / 2), uxx x * z x y) +
      (∫ x in (1 / 2 : ℝ)..1, uxx x * z x y) = ∫ x in (0 : ℝ)..1, uxx x * z x y :=
    intervalIntegral.integral_add_adjacent_intervals
      (huxx_cont.intervalIntegrable _ _) (huxx_cont.intervalIntegrable _ _)
  have hjump : uxL (1 / 2) * z (1 / 2) y + -uxR (1 / 2) * z (1 / 2) y =
      2 * y * (1 - y) * z (1 / 2) y := by simp only [uxL, uxR]; ring
  have hneg_uxx : (∫ x in (0 : ℝ)..1,
      2 * Real.pi ^ 2 * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) * z x y) =
        -∫ x in (0 : ℝ)..1, uxx x * z x y := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext x; simp only [uxx]; ring
  linarith

private lemma lineSource_y_ibp {z : ℝ → ℝ → ℝ} (hz : ContDiff ℝ 1 (Function.uncurry z))
    (hzy0 : ∀ x, z x 0 = 0) (hzy1 : ∀ x, z x 1 = 0) (x : ℝ) :
    (∫ y in (0 : ℝ)..1,
        deriv (fun s ↦ lineSourceSolution x s) y * deriv (fun s ↦ z x s) y) =
      ∫ y in (0 : ℝ)..1,
        (2 * min x (1 - x) +
          2 * Real.pi ^ 2 * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y)) * z x y := by
  have hzx_cd : ContDiff ℝ 1 (fun s ↦ z x s) := hz.comp (contDiff_const.prodMk contDiff_id)
  have hzx_diff : Differentiable ℝ (fun s ↦ z x s) := hzx_cd.differentiable one_ne_zero
  have hzx_cont : Continuous (fun s ↦ z x s) := hzx_cd.continuous
  have hdzx_cont : Continuous (deriv (fun s ↦ z x s)) := hzx_cd.continuous_deriv le_rfl
  let uy : ℝ → ℝ := fun y ↦ min x (1 - x) * (1 - 2 * y) +
    Real.pi * Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * y)
  let uyy : ℝ → ℝ := fun y ↦
    -(2 * min x (1 - x) +
      2 * Real.pi ^ 2 * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y))
  have huy_deriv : ∀ y, HasDerivAt uy (uyy y) y := fun y ↦
    hasDerivAt_of_eq ((((hasDerivAt_const y (1 : ℝ)).sub
        ((hasDerivAt_id y).const_mul 2)).const_mul (min x (1 - x))).add
      (((hasDerivAt_id y).const_mul (2 * Real.pi)).cos.const_mul
        (Real.pi * Real.sin (2 * Real.pi * x))))
      (fun s ↦ by simp [uy]) (by simp only [uyy, id_eq]; ring)
  have huy_cont : Continuous (fun y ↦ uy y * deriv (fun s ↦ z x s) y) := by unfold uy; fun_prop
  have huyy_cont : Continuous (fun y ↦ uyy y * z x y) := by unfold uyy; fun_prop
  simp_rw [deriv_lineSourceSolution_y]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ uy s * z x s)
    (fun y _ ↦ hasDerivAt_of_eq ((huy_deriv y).mul (hzx_diff y).hasDerivAt) (fun _ ↦ rfl) rfl)
    ((huyy_cont.intervalIntegrable (0 : ℝ) 1).add (huy_cont.intervalIntegrable _ _))
  rw [intervalIntegral.integral_add (huyy_cont.intervalIntegrable _ _)
    (huy_cont.intervalIntegrable _ _)] at hftc
  simp only [hzy0 x, hzy1 x, mul_zero, sub_zero] at hftc
  have hneg : (∫ y in (0 : ℝ)..1,
      (2 * min x (1 - x) +
        2 * Real.pi ^ 2 * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y)) * z x y) =
      -∫ y in (0 : ℝ)..1, uyy y * z x y := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext y; simp only [uyy]; ring
  change (∫ y in (0 : ℝ)..1, uy y * deriv (fun s ↦ z x s) y) = _
  linarith

private def lineSourceGy (z : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun s ↦ lineSourceSolution x s) y * deriv (fun s ↦ z x s) y

private def lineSourceF1 (z : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  2 * Real.pi ^ 2 * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) * z x y

private def lineSourceF2 (z : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (2 * min x (1 - x) +
    2 * Real.pi ^ 2 * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y)) * z x y

/-- Weak Green identity for `lineSourceSolution` on $(0, 1)^2$: for every $C^1$ test function $z$
vanishing on $\partial([0, 1]^2)$, the Dirichlet energy pairing equals the integral against
`lineSourceRegForcing` plus `lineSourceFunctional z`. -/
theorem lineSourceSolution_weak_green {z : ℝ → ℝ → ℝ}
    (hz : ContDiff ℝ 1 (Function.uncurry z))
    (hzx0 : ∀ y, z 0 y = 0) (hzx1 : ∀ y, z 1 y = 0)
    (hzy0 : ∀ x, z x 0 = 0) (hzy1 : ∀ x, z x 1 = 0) :
    (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
        (deriv (fun s ↦ lineSourceSolution s y) x * deriv (fun s ↦ z s y) x +
          deriv (fun s ↦ lineSourceSolution x s) y * deriv (fun s ↦ z x s) y)) =
      (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, lineSourceRegForcing x y * z x y) +
        lineSourceFunctional z := by
  have hz_cont : Continuous (Function.uncurry z) := hz.continuous
  have hdz_y_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ z p.1 s) p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ z p.1 s) p.2) =
        fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry z) p (0, 1) := by
      ext ⟨x, y⟩
      have hg : HasDerivAt (Prod.mk x) (0, 1) y :=
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id y)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      exact (((hz.differentiable one_ne_zero (x, y)).hasFDerivAt).comp_hasDerivAt y hg).deriv
    rw [heq]; exact (hz.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hGy_cont : Continuous (Function.uncurry (lineSourceGy z)) := by
    have heq : Function.uncurry (lineSourceGy z) = fun p : ℝ × ℝ ↦
        (min p.1 (1 - p.1) * (1 - 2 * p.2) +
          Real.pi * Real.sin (2 * Real.pi * p.1) * Real.cos (2 * Real.pi * p.2)) *
          deriv (fun s ↦ z p.1 s) p.2 := by
      ext ⟨x, y⟩; simp [lineSourceGy, deriv_lineSourceSolution_y]
    rw [heq]; exact (by fun_prop : Continuous _).mul hdz_y_cont
  have hF₁_cont : Continuous (Function.uncurry (lineSourceF1 z)) := by
    have heq : Function.uncurry (lineSourceF1 z) = fun p : ℝ × ℝ ↦
        2 * Real.pi ^ 2 * Real.sin (2 * Real.pi * p.1) * Real.sin (2 * Real.pi * p.2) *
          Function.uncurry z p := by ext ⟨x, y⟩; rfl
    rw [heq]; fun_prop
  have hF₂_cont : Continuous (Function.uncurry (lineSourceF2 z)) := by
    have heq : Function.uncurry (lineSourceF2 z) = fun p : ℝ × ℝ ↦
        (2 * min p.1 (1 - p.1) +
          2 * Real.pi ^ 2 * Real.sin (2 * Real.pi * p.1) * Real.sin (2 * Real.pi * p.2)) *
          Function.uncurry z p := by ext ⟨x, y⟩; rfl
    rw [heq]; fun_prop
  obtain ⟨hGy_slice, hGy_int_y, hGy_swap⟩ := continuous_uncurry_fubini hGy_cont
  obtain ⟨hF₁_slice, hF₁_int_y, _⟩ := continuous_uncurry_fubini hF₁_cont
  obtain ⟨hF₂_slice, hF₂_int_y, hF₂_swap⟩ := continuous_uncurry_fubini hF₂_cont
  have hsplit_inner : ∀ y,
      (∫ x in (0 : ℝ)..1,
        (deriv (fun s ↦ lineSourceSolution s y) x * deriv (fun s ↦ z s y) x +
          lineSourceGy z x y)) =
      (∫ x in (0 : ℝ)..1,
        deriv (fun s ↦ lineSourceSolution s y) x * deriv (fun s ↦ z s y) x) +
        ∫ x in (0 : ℝ)..1, lineSourceGy z x y := fun y ↦
    intervalIntegral.integral_add (lineSource_x_ibp hz hzx0 hzx1 y).1
      ((hGy_slice y).intervalIntegrable 0 1)
  simp_rw [show ∀ y x, deriv (fun s ↦ lineSourceSolution x s) y * deriv (fun s ↦ z x s) y =
      lineSourceGy z x y from fun _ _ ↦ rfl, hsplit_inner, (lineSource_x_ibp hz hzx0 hzx1 _).2,
    show ∀ y x, 2 * Real.pi ^ 2 * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) *
      z x y = lineSourceF1 z x y from fun _ _ ↦ rfl]
  have hls_int_y : IntervalIntegrable (fun y ↦ 2 * y * (1 - y) * z (1 / 2) y)
      MeasureTheory.volume 0 1 := by
    have heq : (fun y ↦ 2 * y * (1 - y) * z (1 / 2) y) =
        fun y ↦ 2 * y * (1 - y) * Function.uncurry z (1 / 2, y) := rfl
    rw [heq]
    exact (by fun_prop : Continuous _).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hls_int_y.add hF₁_int_y) hGy_int_y,
    intervalIntegral.integral_add hls_int_y hF₁_int_y, ← hGy_swap]
  simp_rw [show ∀ x, (∫ y in (0 : ℝ)..1, lineSourceGy z x y) =
      ∫ y in (0 : ℝ)..1, lineSourceF2 z x y from fun x ↦ lineSource_y_ibp hz hzy0 hzy1 x]
  rw [hF₂_swap]
  have hcombine : (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, lineSourceF1 z x y) +
      (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, lineSourceF2 z x y) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, lineSourceRegForcing x y * z x y := by
    rw [← intervalIntegral.integral_add hF₁_int_y hF₂_int_y]
    congr 1; ext y
    rw [← intervalIntegral.integral_add ((hF₁_slice y).intervalIntegrable 0 1)
      ((hF₂_slice y).intervalIntegrable 0 1)]
    congr 1; ext x; simp only [lineSourceF1, lineSourceF2, lineSourceRegForcing]; ring
  have hls_eq : (∫ y in (0 : ℝ)..1, 2 * y * (1 - y) * z (1 / 2) y) = lineSourceFunctional z := by
    rw [lineSourceFunctional_def, ← intervalIntegral.integral_const_mul]
    congr 1; ext y; ring
  linarith

/-! ### §5.2.4 Piecewise-Affine $C^1$ Compensator Vanishing Theorem -/

/-- Continuous piecewise-affine ($P_1$) function on a strictly increasing partition
$0 = x_0 < x_1 < \dots < x_m = 1$ of the unit interval $[0, 1]$. -/
def IsPiecewiseAffineOnUnitPartition {m : ℕ} (nodes : Fin (m + 1) → ℝ) (w : ℝ → ℝ) : Prop :=
  nodes 0 = 0 ∧ nodes (Fin.last m) = 1 ∧ StrictMono nodes ∧
    ∀ k : Fin m, ∃ α β : ℝ, ∀ x ∈ Set.Icc (nodes k.castSucc) (nodes k.succ), w x = α * x + β

@[simp, grind =]
lemma isPiecewiseAffineOnUnitPartition_iff {m : ℕ} (nodes : Fin (m + 1) → ℝ) (w : ℝ → ℝ) :
    IsPiecewiseAffineOnUnitPartition nodes w ↔
      nodes 0 = 0 ∧ nodes (Fin.last m) = 1 ∧ StrictMono nodes ∧
        ∀ k : Fin m, ∃ α β : ℝ, ∀ x ∈ Set.Icc (nodes k.castSucc) (nodes k.succ),
          w x = α * x + β := by rfl

/-- Every valid unit-interval partition has at least one cell ($1 \le m$). -/
theorem IsPiecewiseAffineOnUnitPartition.one_le {m : ℕ} {nodes : Fin (m + 1) → ℝ} {w : ℝ → ℝ}
    (hw : IsPiecewiseAffineOnUnitPartition nodes w) : 1 ≤ m := by
  rcases m with _ | m
  · have h0 := hw.1
    have h1 := hw.2.1
    simp only [Fin.last_zero] at h1
    linarith
  · omega

private lemma exists_cell_of_mem_Icc {m : ℕ} {nodes : Fin (m + 1) → ℝ}
    (h0 : nodes 0 = 0) (hm_end : nodes (Fin.last m) = 1) (hmono : StrictMono nodes)
    (hm : 1 ≤ m) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k : Fin m, x ∈ Set.Icc (nodes k.castSucc) (nodes k.succ) := by
  rcases hx.2.eq_or_lt with rfl | hlt
  · let km : Fin m := ⟨m - 1, by omega⟩
    refine ⟨km, hm_end ▸ hmono.monotone (Fin.le_last km.castSucc), ?_⟩
    have hsucc : km.succ = Fin.last m := by ext; simp [km]; omega
    simp [hsucc, hm_end]
  · classical
    let S : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ nodes i ≤ x
    have h0_mem : (0 : Fin (m + 1)) ∈ S := by simp [S, h0, hx.1]
    let imax : Fin (m + 1) := S.max' ⟨0, h0_mem⟩
    have himax_le : nodes imax ≤ x := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0_mem⟩)).2
    have himax_lt_m : imax.val < m := by
      by_contra hge
      have heq : imax = Fin.last m := by ext; simp; omega
      rw [heq, hm_end] at himax_le; linarith
    let k : Fin m := ⟨imax.val, himax_lt_m⟩
    have hk_cs : k.castSucc = imax := by ext; simp [k]
    have hk_succ_not_mem : k.succ ∉ S := fun hmem ↦ by
      have hle_max : imax.val + 1 ≤ imax.val := Finset.le_max' S k.succ hmem
      omega
    exact ⟨k, by rwa [hk_cs], (by simpa [S] using hk_succ_not_mem : x < nodes k.succ).le⟩

/-- Concrete non-vacuity witness: the hat function $x \mapsto \min(x, 1 - x)$ satisfies
`IsPiecewiseAffineOnUnitPartition` on the two-element midpoint mesh $\{0, 1/2, 1\}$. -/
theorem isPiecewiseAffineOnUnitPartition_min_two :
    IsPiecewiseAffineOnUnitPartition ![0, (1 / 2 : ℝ), 1] (fun x ↦ min x (1 - x)) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    norm_num
  · intro k
    fin_cases k
    · refine ⟨1, 0, fun x hx ↦ ?_⟩
      have hx2 : x ≤ 1 / 2 := hx.2
      dsimp only; rw [min_eq_left (by linarith)]; ring
    · refine ⟨-1, 1, fun x hx ↦ ?_⟩
      have hx1 : (1 / 2 : ℝ) ≤ x := hx.1
      dsimp only; rw [min_eq_right (by linarith)]; ring

/-- Every function in `IsPiecewiseAffineOnUnitPartition nodes w` that is differentiable at all
interior points of $(0, 1)$ is globally affine on $[0, 1]$. -/
theorem exists_affine_of_isPiecewiseAffineOnUnitPartition_of_differentiableOn {m : ℕ}
    {nodes : Fin (m + 1) → ℝ} {w : ℝ → ℝ} (hw : IsPiecewiseAffineOnUnitPartition nodes w)
    (hdiff : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ w x) :
    ∃ α β : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, w x = α * x + β := by
  have hm : 1 ≤ m := hw.one_le
  obtain ⟨h0, hm_end, hmono, hcells⟩ := hw
  choose α β hαβ using hcells
  let k₀ : Fin m := ⟨0, hm⟩
  have hconst : ∀ n (hn : n < m), α ⟨n, hn⟩ = α k₀ ∧ β ⟨n, hn⟩ = β k₀ := by
    intro n
    induction n with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro hn
      have hn' : n < m := Nat.lt_of_succ_lt hn
      obtain ⟨hα_prev, hβ_prev⟩ := ih hn'
      let k₁ : Fin m := ⟨n, hn'⟩
      let k₂ : Fin m := ⟨n + 1, hn⟩
      let c : ℝ := nodes k₁.succ
      have hc_eq : nodes k₂.castSucc = c := rfl
      have ha_lt_c : nodes k₁.castSucc < c := hmono Fin.castSucc_lt_succ
      have hc_lt_b : c < nodes k₂.succ := hc_eq ▸ hmono Fin.castSucc_lt_succ
      have hwc : DifferentiableAt ℝ w c := hdiff c
        ⟨h0 ▸ hmono (Fin.succ_pos k₁), hm_end ▸ hmono (by rw [Fin.lt_def]; simpa [k₁] using hn)⟩
      have hdw₁ : HasDerivWithinAt w (α k₁) (Set.Icc (nodes k₁.castSucc) c) c :=
        (hasDerivAt_of_eq (((hasDerivAt_id c).const_mul (α k₁)).add_const (β k₁))
          (fun y ↦ by simp) (by simp)).hasDerivWithinAt.congr
          (hαβ k₁) (hαβ k₁ c ⟨ha_lt_c.le, le_rfl⟩)
      have hcell₂ : ∀ x ∈ Set.Icc c (nodes k₂.succ), w x = α k₂ * x + β k₂ := hc_eq ▸ hαβ k₂
      have hdw₂ : HasDerivWithinAt w (α k₂) (Set.Icc c (nodes k₂.succ)) c :=
        (hasDerivAt_of_eq (((hasDerivAt_id c).const_mul (α k₂)).add_const (β k₂))
          (fun y ↦ by simp) (by simp)).hasDerivWithinAt.congr
          hcell₂ (hcell₂ c ⟨le_rfl, hc_lt_b.le⟩)
      have hud₁ := uniqueDiffOn_Icc ha_lt_c c ⟨ha_lt_c.le, le_rfl⟩
      have hud₂ := uniqueDiffOn_Icc hc_lt_b c ⟨le_rfl, hc_lt_b.le⟩
      have hα₁ : α k₁ = deriv w c :=
        (hdw₁.derivWithin hud₁).symm.trans (hwc.hasDerivAt.hasDerivWithinAt.derivWithin hud₁)
      have hα₂ : α k₂ = deriv w c :=
        (hdw₂.derivWithin hud₂).symm.trans (hwc.hasDerivAt.hasDerivWithinAt.derivWithin hud₂)
      have hα_eq : α k₂ = α k₁ := hα₂.trans hα₁.symm
      have hval₁ : w c = α k₁ * c + β k₁ := hαβ k₁ c ⟨ha_lt_c.le, le_rfl⟩
      have hval₂ : w c = α k₂ * c + β k₂ := hcell₂ c ⟨le_rfl, hc_lt_b.le⟩
      have hβ_eq : β k₂ = β k₁ := by linarith [congrArg (· * c) hα_eq]
      exact ⟨hα_eq.trans hα_prev, hβ_eq.trans hβ_prev⟩
  refine ⟨α k₀, β k₀, fun x hx ↦ ?_⟩
  obtain ⟨k, hxk⟩ := exists_cell_of_mem_Icc h0 hm_end hmono hm hx
  obtain ⟨hαk, hβk⟩ := hconst k.val k.isLt
  rw [hαβ k x hxk, hαk, hβk]

/-- Every $C^1([0, 1])$ piecewise-affine function on a partition of $[0, 1]$ is globally affine on
$[0, 1]$. -/
theorem exists_affine_of_isPiecewiseAffineOnUnitPartition_of_contDiffOn {m : ℕ}
    {nodes : Fin (m + 1) → ℝ} {w : ℝ → ℝ} (hw : IsPiecewiseAffineOnUnitPartition nodes w)
    (hc : ContDiffOn ℝ 1 w (Set.Icc 0 1)) :
    ∃ α β : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, w x = α * x + β :=
  exists_affine_of_isPiecewiseAffineOnUnitPartition_of_differentiableOn hw fun _ hx ↦
    (hc.contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt one_ne_zero

/-- Triviality $V_n \cap C^1([0, 1]) = \{0\}$: a $C^1([0, 1])$ piecewise-affine function on $[0, 1]$
satisfying homogeneous Dirichlet boundary conditions $w(0) = w(1) = 0$ vanishes identically on
$[0, 1]$. -/
theorem eq_zero_of_isPiecewiseAffineOnUnitPartition_of_contDiffOn {m : ℕ}
    {nodes : Fin (m + 1) → ℝ} {w : ℝ → ℝ} (hw : IsPiecewiseAffineOnUnitPartition nodes w)
    (hc : ContDiffOn ℝ 1 w (Set.Icc 0 1)) (hw0 : w 0 = 0) (hw1 : w 1 = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, w x = 0 := by
  obtain ⟨α, β, hαβ⟩ := exists_affine_of_isPiecewiseAffineOnUnitPartition_of_contDiffOn hw hc
  have h0 : w 0 = α * 0 + β := hαβ 0 ⟨le_rfl, zero_le_one⟩
  have h1 : w 1 = α * 1 + β := hαβ 1 ⟨zero_le_one, le_rfl⟩
  have hβ : β = 0 := by linarith
  have hα : α = 0 := by linarith
  intro x hx; simp [hαβ x hx, hα, hβ]

/-- Hybrid exact-recovery compensator vanishing theorem: if a $C^1([0, 1])$ solution $u$ is
recovered on $[0, 1]$ by the sum of a $C^1([0, 1])$ neural approximation $v_\theta$ and a
homogeneous-Dirichlet piecewise-affine finite element compensator $w_n$, then $w_n = 0$ and
$v_\theta = u$ identically on $[0, 1]$. -/
theorem compensator_eq_zero_of_exact_recovery {m : ℕ} {nodes : Fin (m + 1) → ℝ}
    {u v_θ w_n : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Set.Icc 0 1))
    (hv : ContDiffOn ℝ 1 v_θ (Set.Icc 0 1))
    (hw : IsPiecewiseAffineOnUnitPartition nodes w_n)
    (hw0 : w_n 0 = 0) (hw1 : w_n 1 = 0)
    (hrec : ∀ x ∈ Set.Icc (0 : ℝ) 1, v_θ x + w_n x = u x) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, w_n x = 0) ∧ (∀ x ∈ Set.Icc (0 : ℝ) 1, v_θ x = u x) := by
  have hwn_cd : ContDiffOn ℝ 1 w_n (Set.Icc 0 1) :=
    (hu.sub hv).congr fun x hx ↦ by linarith [hrec x hx]
  have hwn_zero : ∀ x ∈ Set.Icc (0 : ℝ) 1, w_n x = 0 :=
    eq_zero_of_isPiecewiseAffineOnUnitPartition_of_contDiffOn hw hwn_cd hw0 hw1
  exact ⟨hwn_zero, fun x hx ↦ by linarith [hrec x hx, hwn_zero x hx]⟩

end Papers.arxiv_2609_20641
