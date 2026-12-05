module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Linghu, Yangshuai Wang, "Liquid
   Random Feature Methods for Time-Dependent Partial Differential Equations", arXiv:2606.15571
   (v1), https://arxiv.org/abs/2606.15571v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_15571/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2606_15571.DerivativesAndPoU
public import Papers.arxiv_2606_15571.TemporalRank

import PaperLib.Analysis.PDE.KortewegDeVries.ConservationLaws
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases

/-!
# Closed-Form Analytical PDE Reference Solutions (`arXiv:2606.15571v1`)

This module formalizes every exact closed-form and prescribed analytical PDE reference solution used
for assembly verification, matched-capacity benchmark comparison, and multi-scale temporal testing
in Jiale Linghu and Yangshuai Wang, *Liquid Random Feature Methods for Time-Dependent Partial
Differential Equations* (`arXiv:2606.15571v1`), under standard Lean axioms:

- **1D and 2D Heat equation verification**: `heat1DExact`, `heat1DExact_pde`, `heat2DExact`,
  `heat2DExact_pde`, canonical Euclidean Laplacian form `heat2DExact_laplacian_pde`, and Dirichlet
  boundary vanishing `heat2DExact_boundary`.
- **1D Korteweg–de Vries (KdV) single-soliton reference**: `kdvSolitonExact`, `kdvSolitonExact_pde`
  ($\partial_t u + 6 u \partial_x u + \partial_{xxx} u = 0$ for $c \ge 0$), and the retained
  benchmark specialization `kdvSolitonExact_benchmark` at $c = 2, x_0 = -3$.
- **Focusing cubic Nonlinear Schrödinger (NLS) bright soliton**: `nlsSoliton`, `nlsSoliton_pde`
  ($\mathrm{i} \partial_t \psi + \tfrac{1}{2} \partial_{xx} \psi + |\psi|^2 \psi = 0$), and the
  retained benchmark specialization `nlsSoliton_benchmark` at $\eta = 1, v = 1/2, x_0 = -2$.
- **1D and 3D prescribed multi-scale forced heat solutions**: `mms1DExact`, `mms1DForcing`,
  `mms1DExact_pde`, `mms1DExact_periodic`, `mms3DSpatial`, `mms3DTemporal`, `mms3DExact`,
  `mms3DForcing`, `mms3DExact_pde`, canonical Euclidean Laplacian form `mms3DExact_laplacian_pde`,
  periodic face matching `mms3DExact_periodic`, and origin single-rate separation
  `mms3DExact_origin_singleRateError_pos`.

## Main declarations

- `Papers.arxiv_2606_15571.heat1DExact_pde`, `Papers.arxiv_2606_15571.heat2DExact_pde`,
  `Papers.arxiv_2606_15571.heat2DExact_laplacian_pde`
- `Papers.arxiv_2606_15571.kdvSolitonExact`, `Papers.arxiv_2606_15571.kdvSolitonExact_pde`,
  `Papers.arxiv_2606_15571.kdvSolitonExact_benchmark`
- `Papers.arxiv_2606_15571.nlsSoliton`, `Papers.arxiv_2606_15571.nlsSoliton_pde`,
  `Papers.arxiv_2606_15571.nlsSoliton_benchmark`
- `Papers.arxiv_2606_15571.mms1DExact_pde`, `Papers.arxiv_2606_15571.mms3DExact_pde`,
  `Papers.arxiv_2606_15571.mms3DExact_laplacian_pde`,
  `Papers.arxiv_2606_15571.mms3DExact_periodic`

## Source correspondence

- `sections/05_experiments.tex`, `sections/08_appendix.tex`: `heat1DExact_pde`, `heat2DExact_pde`,
  `heat2DExact_laplacian_pde`, `kdvSolitonExact_pde`, `kdvSolitonExact_benchmark`, `nlsSoliton_pde`,
  `nlsSoliton_benchmark`, `mms1DExact_pde`, `mms3DExact_pde`, `mms3DExact_laplacian_pde`,
  `mms3DExact_periodic`, `mms3DExact_origin_singleRateError_pos`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_15571

open Laplacian
open scoped BigOperators RealInnerProductSpace

private lemma hasDerivAt_of_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {d₁ d₂ : E} {s : ℝ} (h : HasDerivAt f d₁ s) (heq : d₁ = d₂) :
    HasDerivAt f d₂ s := heq ▸ h

private lemma hasDerivAt_exp_const_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t :=
  hasDerivAt_of_eq ((hasDerivAt_id' t).const_mul c).exp (by ring)

private lemma hasDerivAt_sin_const_mul (ω x : ℝ) :
    HasDerivAt (fun y ↦ Real.sin (ω * y)) (ω * Real.cos (ω * x)) x :=
  hasDerivAt_of_eq
    ((Real.hasDerivAt_sin (ω * x)).comp x ((hasDerivAt_id' x).const_mul ω)) (by ring)

private lemma iteratedDeriv_two_const_mul_sin (c ω x : ℝ) :
    iteratedDeriv 2 (fun y ↦ c * Real.sin (ω * y)) x = -c * ω ^ 2 * Real.sin (ω * x) := by
  have hd1 : ∀ y : ℝ, deriv (fun z ↦ c * Real.sin (ω * z)) y = c * (ω * Real.cos (ω * y)) :=
    fun y ↦ ((hasDerivAt_sin_const_mul ω y).const_mul c).deriv
  have hcos := (Real.hasDerivAt_cos (ω * x)).comp x ((hasDerivAt_id' x).const_mul ω)
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1]
  exact (((hcos.const_mul ω).const_mul c).deriv).trans (by ring)

private lemma contDiff_coord {d : ℕ} (i : Fin d) :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i) :=
  ((ContinuousLinearMap.proj (R := ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap).contDiff

private lemma partialXX_eq_iteratedDeriv_update {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    partialXX i g x =
      iteratedDeriv 2 (fun y ↦ g (WithLp.toLp 2 (Function.update x.ofLp i y))) (x.ofLp i) := by
  have hcs : coordSlice g x i =
      fun z ↦ g (WithLp.toLp 2 (Function.update x.ofLp i (z + x.ofLp i))) := by
    ext z; rw [coordSlice_apply]; congr 1; ext j
    by_cases hj : j = i <;> simp [hj, add_comm]
  simpa [partialXX_def, hcs] using congrFun
    (iteratedDeriv_comp_add_const 2 (fun y ↦ g (WithLp.toLp 2 (Function.update x.ofLp i y)))
      (x.ofLp i)) 0

/-! ### 1. Analytical 1D and 2D Heat Equation Verification Solutions -/

/-- Exact 1D heat verification solution $u_\star(x, t) = e^{-\pi^2 t} \sin(\pi x)$. -/
noncomputable def heat1DExact (x t : ℝ) : ℝ :=
  Real.exp (-Real.pi ^ 2 * t) * Real.sin (Real.pi * x)
lemma heat1DExact_def (x t : ℝ) :
    heat1DExact x t = Real.exp (-Real.pi ^ 2 * t) * Real.sin (Real.pi * x) := rfl
@[simp, grind =] theorem heat1DExact_neg_one (t : ℝ) : heat1DExact (-1) t = 0 := by
  simp [heat1DExact_def]
@[simp, grind =] theorem heat1DExact_one (t : ℝ) : heat1DExact 1 t = 0 := by
  simp [heat1DExact_def]
@[simp, grind =] theorem heat1DExact_init (x : ℝ) : heat1DExact x 0 = Real.sin (Real.pi * x) := by
  simp [heat1DExact_def]

/-- `heat1DExact` satisfies $\partial_t u_\star = \partial_{xx} u_\star$ on $\mathbb{R}^2$. -/
theorem heat1DExact_pde (x t : ℝ) :
    deriv (heat1DExact x) t = iteratedDeriv 2 (fun y ↦ heat1DExact y t) x := by
  have ht := ((hasDerivAt_exp_const_mul (-Real.pi ^ 2) t).mul_const
    (Real.sin (Real.pi * x))).deriv
  change deriv (fun s ↦ Real.exp (-Real.pi ^ 2 * s) * Real.sin (Real.pi * x)) t =
    iteratedDeriv 2 (fun y ↦ Real.exp (-Real.pi ^ 2 * t) * Real.sin (Real.pi * y)) x
  rw [ht, iteratedDeriv_two_const_mul_sin]; ring

/-- Exact 2D heat verification solution
$u_\star(x_1, x_2, t) = e^{-2 \pi^2 t} \sin(\pi x_1) \sin(\pi x_2)$. -/
noncomputable def heat2DExact (x₁ x₂ t : ℝ) : ℝ :=
  Real.exp (-2 * Real.pi ^ 2 * t) * Real.sin (Real.pi * x₁) * Real.sin (Real.pi * x₂)
lemma heat2DExact_def (x₁ x₂ t : ℝ) : heat2DExact x₁ x₂ t =
    Real.exp (-2 * Real.pi ^ 2 * t) * Real.sin (Real.pi * x₁) * Real.sin (Real.pi * x₂) := rfl
@[simp, grind =] theorem heat2DExact_zero_left (x₂ t : ℝ) : heat2DExact 0 x₂ t = 0 := by
  simp [heat2DExact_def]
@[simp, grind =] theorem heat2DExact_one_left (x₂ t : ℝ) : heat2DExact 1 x₂ t = 0 := by
  simp [heat2DExact_def]
@[simp, grind =] theorem heat2DExact_zero_right (x₁ t : ℝ) : heat2DExact x₁ 0 t = 0 := by
  simp [heat2DExact_def]
@[simp, grind =] theorem heat2DExact_one_right (x₁ t : ℝ) : heat2DExact x₁ 1 t = 0 := by
  simp [heat2DExact_def]
@[simp, grind =] theorem heat2DExact_init (x₁ x₂ : ℝ) :
    heat2DExact x₁ x₂ 0 = Real.sin (Real.pi * x₁) * Real.sin (Real.pi * x₂) := by
  simp [heat2DExact_def]

/-- `heat2DExact` satisfies
$\partial_t u_\star = \partial_{x_1 x_1} u_\star + \partial_{x_2 x_2} u_\star$ on
$\mathbb{R}^3$. -/
theorem heat2DExact_pde (x₁ x₂ t : ℝ) :
    deriv (heat2DExact x₁ x₂) t = iteratedDeriv 2 (fun y ↦ heat2DExact y x₂ t) x₁ +
      iteratedDeriv 2 (fun y ↦ heat2DExact x₁ y t) x₂ := by
  have ht := (((hasDerivAt_exp_const_mul (-2 * Real.pi ^ 2) t).mul_const
    (Real.sin (Real.pi * x₁))).mul_const (Real.sin (Real.pi * x₂))).deriv
  have hx₁ : (fun y ↦ heat2DExact y x₂ t) = fun y ↦
      (Real.exp (-2 * Real.pi ^ 2 * t) * Real.sin (Real.pi * x₂)) * Real.sin (Real.pi * y) := by
    ext y; simp only [heat2DExact_def]; ring
  change deriv (fun s ↦ Real.exp (-2 * Real.pi ^ 2 * s) * Real.sin (Real.pi * x₁) *
      Real.sin (Real.pi * x₂)) t = _
  rw [ht, hx₁, show (fun y ↦ heat2DExact x₁ y t) = fun y ↦
    (Real.exp (-2 * Real.pi ^ 2 * t) * Real.sin (Real.pi * x₁)) * Real.sin (Real.pi * y) from rfl,
    iteratedDeriv_two_const_mul_sin, iteratedDeriv_two_const_mul_sin]; ring

/-- Canonical Euclidean Laplacian form
$\partial_t u_\star(\mathbf{x}, t) = \Delta u_\star(\mathbf{x}, t)$ for `heat2DExact` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem heat2DExact_laplacian_pde (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv (heat2DExact (x.ofLp 0) (x.ofLp 1)) t =
      Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ heat2DExact (y.ofLp 0) (y.ofLp 1) t) x := by
  have hcd : ContDiff ℝ 2
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ heat2DExact (y.ofLp 0) (y.ofLp 1) t) :=
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_coord 0)))).mul
      (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_coord 1)))
  rw [laplacian_eq_sum_partialXX hcd.contDiffAt, Fin.sum_univ_two,
    partialXX_eq_iteratedDeriv_update, partialXX_eq_iteratedDeriv_update]
  simp only [Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  exact heat2DExact_pde (x.ofLp 0) (x.ofLp 1) t

/-- Homogeneous Dirichlet boundary condition for `heat2DExact` on $\partial ([0, 1]^2)$. -/
theorem heat2DExact_boundary {x₁ x₂ : ℝ} (t : ℝ)
    (hb : ((x₁ = 0 ∨ x₁ = 1) ∧ x₂ ∈ Set.Icc 0 1) ∨ (x₁ ∈ Set.Icc 0 1 ∧ (x₂ = 0 ∨ x₂ = 1))) :
    heat2DExact x₁ x₂ t = 0 := by rcases hb with ⟨rfl | rfl, _⟩ | ⟨_, rfl | rfl⟩ <;> simp

/-! ### 2. 1D Korteweg–de Vries (KdV) Single-Soliton Reference Solution -/

/-- Exact 1D Korteweg–de Vries (KdV) single-soliton reference solution
$u_\star(x, t) = \frac{c}{2}\,\mathrm{sech}^2\!\bigl(\frac{\sqrt{c}}{2}(x - c t - x_0)\bigr)$
solving $\partial_t u_\star + 6 u_\star \partial_x u_\star + \partial_{xxx} u_\star = 0$. -/
noncomputable def kdvSolitonExact (c x₀ x t : ℝ) : ℝ :=
  (c / 2) * (Real.cosh ((Real.sqrt c / 2) * (x - c * t - x₀)))⁻¹ ^ 2
lemma kdvSolitonExact_def (c x₀ x t : ℝ) :
    kdvSolitonExact c x₀ x t =
      (c / 2) * (Real.cosh ((Real.sqrt c / 2) * (x - c * t - x₀)))⁻¹ ^ 2 := rfl
@[simp, grind =] theorem kdvSolitonExact_init (c x₀ x : ℝ) :
    kdvSolitonExact c x₀ x 0 = (c / 2) * (Real.cosh ((Real.sqrt c / 2) * (x - x₀)))⁻¹ ^ 2 := by
  simp [kdvSolitonExact_def]

private lemma kdvSolitonExact_eq_tauCeti {c : ℝ} (hc : 0 ≤ c) (x₀ x t : ℝ) :
    kdvSolitonExact c x₀ x t = PaperLib.PDE.kdvSoliton 1 6 (Real.sqrt c / 2) x₀ t x := by
  rw [kdvSolitonExact_def, PaperLib.PDE.kdvSoliton_def]; dsimp only
  have hsq : (Real.sqrt c / 2) ^ 2 = c / 4 := by rw [div_pow, Real.sq_sqrt hc]; norm_num
  rw [hsq]; ring_nf

/-- For every speed $c \ge 0$, center $x_0 \in \mathbb{R}$, and $(x, t) \in \mathbb{R}^2$,
`kdvSolitonExact` satisfies the KdV equation
$\partial_t u_\star + 6 u_\star \partial_x u_\star + \partial_{xxx} u_\star = 0$. -/
theorem kdvSolitonExact_pde {c : ℝ} (hc : 0 ≤ c) (x₀ x t : ℝ) :
    deriv (kdvSolitonExact c x₀ x) t +
        6 * kdvSolitonExact c x₀ x t * deriv (fun y ↦ kdvSolitonExact c x₀ y t) x +
        iteratedDeriv 3 (fun y ↦ kdvSolitonExact c x₀ y t) x = 0 := by
  have hsol := PaperLib.PDE.isKdVSolution_kdvSoliton (β := 1) (α := 6) (κ := Real.sqrt c / 2)
    (x₀ := x₀) (by norm_num)
  rw [PaperLib.PDE.isKdVSolution_def, PaperLib.PDE.isKdVSolutionOn_def] at hsol
  have hpde := hsol.2.2 t (Set.mem_univ t) x
  have hft : kdvSolitonExact c x₀ x =
      fun s ↦ PaperLib.PDE.kdvSoliton 1 6 (Real.sqrt c / 2) x₀ s x :=
    funext fun s ↦ kdvSolitonExact_eq_tauCeti hc x₀ x s
  have hfx : (fun y ↦ kdvSolitonExact c x₀ y t) =
      PaperLib.PDE.kdvSoliton 1 6 (Real.sqrt c / 2) x₀ t :=
    funext fun y ↦ kdvSolitonExact_eq_tauCeti hc x₀ y t
  rw [hft, hfx]; linarith

/-- Retained 1D KdV benchmark specialization at $c = 2$, $x_0 = -3$. -/
theorem kdvSolitonExact_benchmark (x t : ℝ) :
    deriv (kdvSolitonExact 2 (-3) x) t +
        6 * kdvSolitonExact 2 (-3) x t * deriv (fun y ↦ kdvSolitonExact 2 (-3) y t) x +
        iteratedDeriv 3 (fun y ↦ kdvSolitonExact 2 (-3) y t) x = 0 ∧
      kdvSolitonExact 2 (-3) x 0 = (Real.cosh ((Real.sqrt 2 / 2) * (x + 3)))⁻¹ ^ 2 := by
  refine ⟨kdvSolitonExact_pde (by norm_num) (-3) x t, ?_⟩
  rw [kdvSolitonExact_init]; simp [sub_neg_eq_add]

/-! ### 3. Focusing Nonlinear Schrödinger Bright Soliton -/

/-- Exact focusing nonlinear Schrödinger bright soliton
$\psi_\star(x, t) = \eta\,\mathrm{sech}(\eta(x - x_0 - v t))
\exp(\mathrm{i}[v(x - x_0) + \frac{1}{2}(\eta^2 - v^2)t])$. -/
noncomputable def nlsSoliton (η v x₀ x t : ℝ) : ℂ :=
  ((η * (Real.cosh (η * (x - x₀ - v * t)))⁻¹ : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((v * (x - x₀) + 2⁻¹ * (η ^ 2 - v ^ 2) * t : ℝ) : ℂ))
lemma nlsSoliton_def (η v x₀ x t : ℝ) :
    nlsSoliton η v x₀ x t = ((η * (Real.cosh (η * (x - x₀ - v * t)))⁻¹ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((v * (x - x₀) + 2⁻¹ * (η ^ 2 - v ^ 2) * t : ℝ) : ℂ)) := rfl

private lemma hasDerivAt_ofReal_comp {g : ℝ → ℝ} {g' s : ℝ} (hg : HasDerivAt g g' s) :
    HasDerivAt (fun u ↦ ((g u : ℝ) : ℂ)) (g' : ℂ) s :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hg

private lemma hasDerivAt_cexp_affine (c d s : ℝ) :
    HasDerivAt (fun u ↦ Complex.exp (Complex.I * ((c * u + d : ℝ) : ℂ)))
      (Complex.I * (c : ℂ) * Complex.exp (Complex.I * ((c * s + d : ℝ) : ℂ))) s := by
  have hφ := (hasDerivAt_ofReal_comp (((hasDerivAt_id' s).const_mul c).add_const d)).const_mul
    Complex.I
  exact hasDerivAt_of_eq (HasDerivAt.scomp s (Complex.hasDerivAt_exp _) hφ)
    (by push_cast; rw [smul_eq_mul]; ring)

private lemma hasDerivAt_inv_cosh_affine (a b s : ℝ) :
    HasDerivAt (fun u ↦ (Real.cosh (a * u + b))⁻¹)
      (-a * Real.sinh (a * s + b) * (Real.cosh (a * s + b))⁻¹ ^ 2) s := by
  have hcosh := (Real.hasDerivAt_cosh (a * s + b)).comp s
    (((hasDerivAt_id' s).const_mul a).add_const b)
  refine hasDerivAt_of_eq (hcosh.inv (Real.cosh_pos (a * s + b)).ne') ?_
  dsimp only [Function.comp_apply]; field_simp [(Real.cosh_pos (a * s + b)).ne']

private lemma hasDerivAt_sech_cexp (η a b c d s : ℝ) :
    HasDerivAt (fun u ↦ ((η * (Real.cosh (a * u + b))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((c * u + d : ℝ) : ℂ)))
      (((-η * a * Real.sinh (a * s + b) * (Real.cosh (a * s + b))⁻¹ ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((c * s + d : ℝ) : ℂ)) +
        ((η * (Real.cosh (a * s + b))⁻¹ : ℝ) : ℂ) *
          (Complex.I * (c : ℂ) * Complex.exp (Complex.I * ((c * s + d : ℝ) : ℂ)))) s := by
  have hA := hasDerivAt_of_eq ((hasDerivAt_inv_cosh_affine a b s).const_mul η)
    (d₂ := -η * a * Real.sinh (a * s + b) * (Real.cosh (a * s + b))⁻¹ ^ 2) (by ring)
  exact (hasDerivAt_ofReal_comp hA).mul (hasDerivAt_cexp_affine c d s)

private lemma iteratedDeriv_two_sech_cexp (η a b c d s : ℝ) :
    iteratedDeriv 2 (fun u ↦ ((η * (Real.cosh (a * u + b))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((c * u + d : ℝ) : ℂ))) s =
      (((η * a ^ 2 * ((Real.cosh (a * s + b))⁻¹ - 2 * (Real.cosh (a * s + b))⁻¹ ^ 3) -
            η * c ^ 2 * (Real.cosh (a * s + b))⁻¹ : ℝ) : ℂ) - 2 * Complex.I *
          ((η * a * c * Real.sinh (a * s + b) * (Real.cosh (a * s + b))⁻¹ ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((c * s + d : ℝ) : ℂ)) := by
  have hsh := ((Real.hasDerivAt_sinh (a * s + b)).comp s
    (((hasDerivAt_id' s).const_mul a).add_const b)).const_mul (-η * a)
  have hsech := hasDerivAt_inv_cosh_affine a b s
  have hA2 : HasDerivAt (fun u ↦ -η * a * Real.sinh (a * u + b) * (Real.cosh (a * u + b))⁻¹ ^ 2)
      (η * a ^ 2 * ((Real.cosh (a * s + b))⁻¹ - 2 * (Real.cosh (a * s + b))⁻¹ ^ 3)) s := by
    refine hasDerivAt_of_eq (hsh.mul (hsech.pow 2)) ?_
    dsimp only [Function.comp_apply]; simp only [Nat.reduceSub, pow_one]
    have hs2 : Real.sinh (a * s + b) ^ 2 = Real.cosh (a * s + b) ^ 2 - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq (a * s + b)]
    field_simp [(Real.cosh_pos (a * s + b)).ne']; rw [hs2]; ring
  have hA1 := hasDerivAt_of_eq (hsech.const_mul η)
    (d₂ := -η * a * Real.sinh (a * s + b) * (Real.cosh (a * s + b))⁻¹ ^ 2) (by ring)
  have hE := hasDerivAt_cexp_affine c d s
  have hd2 := ((hasDerivAt_ofReal_comp hA2).mul hE).add
    ((hasDerivAt_ofReal_comp hA1).mul (hE.const_mul (Complex.I * (c : ℂ))))
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    funext fun u ↦ (hasDerivAt_sech_cexp η a b c d u).deriv]
  exact hd2.deriv.trans (by push_cast; ring_nf; rw [Complex.I_sq]; ring)

/-- `nlsSoliton` satisfies the focusing cubic nonlinear Schrödinger equation
$\mathrm{i} \partial_t \psi + \frac{1}{2} \partial_{xx} \psi + |\psi|^2 \psi = 0$ for all
parameters $\eta, v, x_0 \in \mathbb{R}$ and space-time points $(x, t) \in \mathbb{R}^2$. -/
theorem nlsSoliton_pde (η v x₀ x t : ℝ) :
    Complex.I * deriv (nlsSoliton η v x₀ x) t +
        (2⁻¹ : ℂ) * iteratedDeriv 2 (fun y ↦ nlsSoliton η v x₀ y t) x +
        ((‖nlsSoliton η v x₀ x t‖ ^ 2 : ℝ) : ℂ) * nlsSoliton η v x₀ x t = 0 := by
  let ξ : ℝ := η * (x - x₀ - v * t); let θ : ℝ := v * (x - x₀) + 2⁻¹ * (η ^ 2 - v ^ 2) * t
  have hfun_t : nlsSoliton η v x₀ x =
      fun s ↦ ((η * (Real.cosh ((-η * v) * s + η * (x - x₀)))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((2⁻¹ * (η ^ 2 - v ^ 2)) * s + v * (x - x₀) : ℝ) : ℂ)) := by
    ext s; simp only [nlsSoliton_def]
    rw [show η * (x - x₀ - v * s) = (-η * v) * s + η * (x - x₀) by ring,
      show v * (x - x₀) + 2⁻¹ * (η ^ 2 - v ^ 2) * s =
        (2⁻¹ * (η ^ 2 - v ^ 2)) * s + v * (x - x₀) by ring]
  have hfun_x : (fun y ↦ nlsSoliton η v x₀ y t) =
      fun y ↦ ((η * (Real.cosh (η * y + (-η * x₀ - η * v * t)))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((v * y + (-v * x₀ + 2⁻¹ * (η ^ 2 - v ^ 2) * t) : ℝ) : ℂ)) := by
    ext y; simp only [nlsSoliton_def]
    rw [show η * (y - x₀ - v * t) = η * y + (-η * x₀ - η * v * t) by ring,
      show v * (y - x₀) + 2⁻¹ * (η ^ 2 - v ^ 2) * t =
        v * y + (-v * x₀ + 2⁻¹ * (η ^ 2 - v ^ 2) * t) by ring]
  have hdt := hfun_t ▸ (hasDerivAt_sech_cexp η (-η * v) (η * (x - x₀))
    (2⁻¹ * (η ^ 2 - v ^ 2)) (v * (x - x₀)) t).deriv
  have hdx := hfun_x ▸ iteratedDeriv_two_sech_cexp η η (-η * x₀ - η * v * t)
    v (-v * x₀ + 2⁻¹ * (η ^ 2 - v ^ 2) * t) x
  have hnorm : ‖nlsSoliton η v x₀ x t‖ ^ 2 = η ^ 2 * (Real.cosh ξ)⁻¹ ^ 2 := by
    have hE : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by simp [mul_comm Complex.I]
    rw [show nlsSoliton η v x₀ x t =
      ((η * (Real.cosh ξ)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) from rfl,
      norm_mul, Complex.norm_real, hE, mul_one, Real.norm_eq_abs, sq_abs]; ring
  rw [hdt, hdx, hnorm, show (-η * v) * t + η * (x - x₀) = ξ by simp only [ξ]; ring,
    show η * x + (-η * x₀ - η * v * t) = ξ by simp only [ξ]; ring,
    show (2⁻¹ * (η ^ 2 - v ^ 2)) * t + v * (x - x₀) = θ by simp only [θ]; ring,
    show v * x + (-v * x₀ + 2⁻¹ * (η ^ 2 - v ^ 2) * t) = θ by simp only [θ]; ring,
    show nlsSoliton η v x₀ x t =
      ((η * (Real.cosh ξ)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) from rfl]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Initial profile of `nlsSoliton` at $t = 0$. -/
@[simp, grind =] theorem nlsSoliton_init (η v x₀ x : ℝ) :
    nlsSoliton η v x₀ x 0 = ((η * (Real.cosh (η * (x - x₀)))⁻¹ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((v * (x - x₀) : ℝ) : ℂ)) := by simp [nlsSoliton_def]

/-- Retained 1D NLS benchmark specialization at $\eta = 1$, $v = 1 / 2$, $x_0 = -2$. -/
theorem nlsSoliton_benchmark (x t : ℝ) :
    Complex.I * deriv (nlsSoliton 1 (1 / 2) (-2) x) t +
        (2⁻¹ : ℂ) * iteratedDeriv 2 (fun y ↦ nlsSoliton 1 (1 / 2) (-2) y t) x +
        ((‖nlsSoliton 1 (1 / 2) (-2) x t‖ ^ 2 : ℝ) : ℂ) * nlsSoliton 1 (1 / 2) (-2) x t = 0 ∧
      nlsSoliton 1 (1 / 2) (-2) x 0 = (((Real.cosh (x + 2))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((1 / 2) * (x + 2) : ℝ) : ℂ)) := by
  refine ⟨nlsSoliton_pde 1 (1 / 2) (-2) x t, ?_⟩; rw [nlsSoliton_init]; simp [sub_neg_eq_add]

/-! ### 4. Prescribed 1D and 3D Multi-Scale Forced Heat Verification Solutions -/

/-- Prescribed three-decade temporal response
$q(t) = \frac{1}{3}(e^{-t} + e^{-10^2 t} + e^{-10^4 t})$. -/
noncomputable def mms3DTemporal (t : ℝ) : ℝ :=
  (Real.exp (-t) + Real.exp (-10 ^ 2 * t) + Real.exp (-10 ^ 4 * t)) / 3
lemma mms3DTemporal_def (t : ℝ) :
    mms3DTemporal t = (Real.exp (-t) + Real.exp (-10 ^ 2 * t) + Real.exp (-10 ^ 4 * t)) / 3 := rfl
@[simp, grind =] theorem mms3DTemporal_zero : mms3DTemporal 0 = 1 := by
  rw [mms3DTemporal_def]; norm_num

/-- Agreement between `mms3DTemporal` and the three-mode sum over `mmsTau` and `mmsAlpha`. -/
theorem mms3DTemporal_eq_sum (t : ℝ) :
    mms3DTemporal t = ∑ j : Fin 3, mmsAlpha j * Real.exp (-t / mmsTau j) := by
  rw [mms3DTemporal_def, Fin.sum_univ_three]
  simp only [mmsAlpha_apply, mmsTau_zero, mmsTau_one, mmsTau_two]; ring_nf

private lemma hasDerivAt_mms3DTemporal (t : ℝ) :
    HasDerivAt mms3DTemporal
      (-(Real.exp (-t) + 10 ^ 2 * Real.exp (-10 ^ 2 * t) + 10 ^ 4 * Real.exp (-10 ^ 4 * t)) / 3)
      t := by
  have heq : mms3DTemporal = fun s ↦
      (Real.exp ((-1) * s) + Real.exp ((-10 ^ 2) * s) + Real.exp ((-10 ^ 4) * s)) / 3 := by
    ext s; simp only [mms3DTemporal_def, neg_mul, one_mul]
  rw [heq]
  exact hasDerivAt_of_eq ((((hasDerivAt_exp_const_mul (-1) t).add
    (hasDerivAt_exp_const_mul (-10 ^ 2) t)).add
    (hasDerivAt_exp_const_mul (-10 ^ 4) t)).div_const 3) (by ring_nf)

/-- Exact 1D prescribed multi-scale forced heat solution
$u_\star(x, t) = \sin(\pi x) \sum_{j=1}^3 \alpha_j e^{-t / \tau_j}$. -/
noncomputable def mms1DExact (x t : ℝ) : ℝ :=
  Real.sin (Real.pi * x) * ∑ j : Fin 3, mmsAlpha j * Real.exp (-t / mmsTau j)
lemma mms1DExact_def (x t : ℝ) : mms1DExact x t =
    Real.sin (Real.pi * x) * ∑ j : Fin 3, mmsAlpha j * Real.exp (-t / mmsTau j) := rfl
@[simp, grind =] theorem mms1DExact_init (x : ℝ) : mms1DExact x 0 = Real.sin (Real.pi * x) := by
  rw [mms1DExact_def, ← mms3DTemporal_eq_sum, mms3DTemporal_zero, mul_one]

/-- Closed-form forcing
$f(x, t) = \sin(\pi x) \sum_{j=1}^3 \alpha_j (\pi^2 - \tau_j^{-1}) e^{-t / \tau_j}$ for the 1D
multi-scale forced heat benchmark. -/
noncomputable def mms1DForcing (x t : ℝ) : ℝ :=
  Real.sin (Real.pi * x) *
    ∑ j : Fin 3, mmsAlpha j * (Real.pi ^ 2 - 1 / mmsTau j) * Real.exp (-t / mmsTau j)
lemma mms1DForcing_def (x t : ℝ) : mms1DForcing x t = Real.sin (Real.pi * x) *
    ∑ j : Fin 3, mmsAlpha j * (Real.pi ^ 2 - 1 / mmsTau j) * Real.exp (-t / mmsTau j) := rfl

/-- `mms1DExact` satisfies $\partial_t u_\star - \partial_{xx} u_\star = f(x, t)$ with source
`mms1DForcing`. -/
theorem mms1DExact_pde (x t : ℝ) :
    deriv (mms1DExact x) t - iteratedDeriv 2 (fun y ↦ mms1DExact y t) x = mms1DForcing x t := by
  have heq_t : mms1DExact x = fun s ↦ Real.sin (Real.pi * x) * mms3DTemporal s := by
    ext s; rw [mms1DExact_def, mms3DTemporal_eq_sum]
  have ht := heq_t ▸ ((hasDerivAt_mms3DTemporal t).const_mul (Real.sin (Real.pi * x))).deriv
  have heq_x : (fun y ↦ mms1DExact y t) = fun y ↦ mms3DTemporal t * Real.sin (Real.pi * y) := by
    ext y; rw [mms1DExact_def, mms3DTemporal_eq_sum]; ring
  rw [ht, heq_x, iteratedDeriv_two_const_mul_sin, mms3DTemporal_def, mms1DForcing_def,
    Fin.sum_univ_three]
  simp only [mmsAlpha_apply, mmsTau_zero, mmsTau_one, mmsTau_two]; ring_nf

/-- Periodic value and first-derivative matching of `mms1DExact` across $x = -1$ and $x = 1$. -/
theorem mms1DExact_periodic (t : ℝ) :
    mms1DExact (-1) t = mms1DExact 1 t ∧
      deriv (fun y ↦ mms1DExact y t) (-1) = deriv (fun y ↦ mms1DExact y t) 1 := by
  refine ⟨by simp [mms1DExact_def], ?_⟩
  let q := ∑ j : Fin 3, mmsAlpha j * Real.exp (-t / mmsTau j)
  have hd : ∀ y : ℝ, deriv (fun z ↦ mms1DExact z t) y =
      (Real.pi * Real.cos (Real.pi * y)) * q := fun y ↦
    ((hasDerivAt_sin_const_mul Real.pi y).mul_const q).deriv
  rw [hd (-1), hd 1]; simp

/-- Spatial profile $a(\mathbf{x}) = 1 + \frac{1}{3}(\sin(\pi x) + \sin(\pi y) + \sin(\pi z))$
on $\mathbb{R}^3$. -/
noncomputable def mms3DSpatial (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 + (∑ i : Fin 3, Real.sin (Real.pi * x.ofLp i)) / 3
lemma mms3DSpatial_def (x : EuclideanSpace ℝ (Fin 3)) :
    mms3DSpatial x = 1 + (∑ i : Fin 3, Real.sin (Real.pi * x.ofLp i)) / 3 := rfl

/-- Exact 3D prescribed multi-scale forced heat solution
$u_\star(\mathbf{x}, t) = a(\mathbf{x}) q(t)$. -/
noncomputable def mms3DExact (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  mms3DSpatial x * mms3DTemporal t
lemma mms3DExact_def (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    mms3DExact x t = mms3DSpatial x * mms3DTemporal t := rfl
@[simp, grind =] theorem mms3DExact_init (x : EuclideanSpace ℝ (Fin 3)) :
    mms3DExact x 0 = mms3DSpatial x := by simp [mms3DExact_def]

/-- Closed-form forcing $f(\mathbf{x}, t) = \partial_t u_\star - \Delta u_\star$ for the 3D
multi-scale forced heat benchmark. -/
noncomputable def mms3DForcing (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  -mms3DSpatial x *
      ((Real.exp (-t) + 10 ^ 2 * Real.exp (-10 ^ 2 * t) + 10 ^ 4 * Real.exp (-10 ^ 4 * t)) / 3) +
    Real.pi ^ 2 * ((∑ i : Fin 3, Real.sin (Real.pi * x.ofLp i)) / 3) * mms3DTemporal t
lemma mms3DForcing_def (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    mms3DForcing x t = -mms3DSpatial x * ((Real.exp (-t) + 10 ^ 2 * Real.exp (-10 ^ 2 * t) +
      10 ^ 4 * Real.exp (-10 ^ 4 * t)) / 3) +
      Real.pi ^ 2 * ((∑ i : Fin 3, Real.sin (Real.pi * x.ofLp i)) / 3) * mms3DTemporal t := rfl

private lemma mms3DExact_update_eq (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (t y : ℝ) :
    mms3DExact (WithLp.toLp 2 (Function.update x.ofLp i y)) t =
      (1 + (∑ j ∈ Finset.univ.erase i, Real.sin (Real.pi * x.ofLp j)) / 3) * mms3DTemporal t +
        (mms3DTemporal t / 3) * Real.sin (Real.pi * y) := by
  rw [mms3DExact_def, mms3DSpatial_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i,
      Real.sin (Real.pi * (Function.update x.ofLp i y) j) =
      ∑ j ∈ Finset.univ.erase i, Real.sin (Real.pi * x.ofLp j) :=
    Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  simp only [Function.update_self, hrest]; ring

/-- `mms3DExact` satisfies $\partial_t u_\star - \sum_{i=1}^3 \partial_{x_i}^2 u_\star =
f(\mathbf{x}, t)$ with source `mms3DForcing`. -/
theorem mms3DExact_pde (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    deriv (mms3DExact x) t - (∑ i : Fin 3, iteratedDeriv 2
        (fun y ↦ mms3DExact (WithLp.toLp 2 (Function.update x.ofLp i y)) t) (x.ofLp i)) =
      mms3DForcing x t := by
  have ht := ((hasDerivAt_mms3DTemporal t).const_mul (mms3DSpatial x)).deriv
  have hcoord : ∀ i : Fin 3,
      iteratedDeriv 2 (fun y ↦ mms3DExact (WithLp.toLp 2 (Function.update x.ofLp i y)) t)
        (x.ofLp i) =
      -(mms3DTemporal t / 3) * Real.pi ^ 2 * Real.sin (Real.pi * x.ofLp i) := fun i ↦ by
    let c₀ := (1 + (∑ j ∈ Finset.univ.erase i, Real.sin (Real.pi * x.ofLp j)) / 3) *
      mms3DTemporal t
    have hd1 : ∀ y : ℝ, deriv (fun z ↦ c₀ + (mms3DTemporal t / 3) * Real.sin (Real.pi * z)) y =
        deriv (fun z ↦ (mms3DTemporal t / 3) * Real.sin (Real.pi * z)) y := fun _ ↦
      deriv_const_add c₀
    rw [funext (mms3DExact_update_eq x i t), iteratedDeriv_succ', funext hd1,
      ← iteratedDeriv_succ', iteratedDeriv_two_const_mul_sin]
  change deriv (fun s ↦ mms3DSpatial x * mms3DTemporal s) t - _ = _
  rw [ht, Finset.sum_congr rfl fun i _ ↦ hcoord i, ← Finset.mul_sum, mms3DForcing_def]; ring

/-- Canonical Euclidean Laplacian form $\partial_t u_\star(\mathbf{x}, t) - \Delta
u_\star(\mathbf{x}, t) = f(\mathbf{x}, t)$ for `mms3DExact` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem mms3DExact_laplacian_pde (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    deriv (mms3DExact x) t - Δ (fun y ↦ mms3DExact y t) x = mms3DForcing x t := by
  have hcd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ mms3DExact y t) := by
    have hsum : ContDiff ℝ 2
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ ∑ i : Fin 3, Real.sin (Real.pi * y.ofLp i)) := by
      rw [funext fun y : EuclideanSpace ℝ (Fin 3) ↦ Fin.sum_univ_three
        (fun i ↦ Real.sin (Real.pi * y.ofLp i))]
      exact ((Real.contDiff_sin.comp (contDiff_const.mul (contDiff_coord 0))).add
        (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_coord 1)))).add
        (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_coord 2)))
    exact (contDiff_const.add (hsum.div_const 3)).mul contDiff_const
  rw [laplacian_eq_sum_partialXX hcd.contDiffAt]
  simpa only [partialXX_eq_iteratedDeriv_update] using mms3DExact_pde x t

/-- Periodic boundary value and normal-derivative matching of `mms3DExact` across opposite faces
$x_i = -1$ and $x_i = 1$ of $[-1, 1]^3$ in every coordinate direction $i \in \{0, 1, 2\}$. -/
theorem mms3DExact_periodic (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (t : ℝ) :
    mms3DExact (WithLp.toLp 2 (Function.update x.ofLp i (-1))) t =
        mms3DExact (WithLp.toLp 2 (Function.update x.ofLp i 1)) t ∧
      deriv (fun y ↦ mms3DExact (WithLp.toLp 2 (Function.update x.ofLp i y)) t) (-1) =
        deriv (fun y ↦ mms3DExact (WithLp.toLp 2 (Function.update x.ofLp i y)) t) 1 := by
  let c₀ := (1 + (∑ j ∈ Finset.univ.erase i, Real.sin (Real.pi * x.ofLp j)) / 3) *
    mms3DTemporal t
  refine ⟨by rw [mms3DExact_update_eq, mms3DExact_update_eq]; simp, ?_⟩
  have hd : ∀ y : ℝ, deriv (fun z ↦ c₀ + (mms3DTemporal t / 3) * Real.sin (Real.pi * z)) y =
      (mms3DTemporal t / 3) * (Real.pi * Real.cos (Real.pi * y)) := fun y ↦
    (((hasDerivAt_sin_const_mul Real.pi y).const_mul (mms3DTemporal t / 3)).const_add c₀).deriv
  rw [funext (mms3DExact_update_eq x i t), hd (-1), hd 1]; simp

/-- Evaluating `mms3DExact` at $\mathbf{0} \in [-1, 1]^3$ on any strictly monotone grid of
`4 ≤ N` times incurs strictly positive `singleRateError` for every single rate `lam0 : ℝ`. -/
theorem mms3DExact_origin_singleRateError_pos {N : ℕ} {t : Fin N → ℝ} (hN : 4 ≤ N)
    (ht_mono : StrictMono t) (lam0 : ℝ) :
    0 < singleRateError t lam0 (WithLp.toLp 2 fun n ↦ mms3DExact 0 (t n)) := by
  have horig : ∀ n : Fin N, mms3DExact 0 (t n) =
      ∑ j : Fin 3, mmsAlpha j * Real.exp (-(1 / mmsTau j) * t n) := fun n ↦ by
    rw [mms3DExact_def, mms3DSpatial_def, mms3DTemporal_eq_sum]
    simp only [WithLp.ofLp_zero, Pi.zero_apply, mul_zero, Real.sin_zero, Finset.sum_const_zero,
      zero_div, add_zero, one_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show -t n / mmsTau j = -(1 / mmsTau j) * t n by ring]
  rw [funext horig]
  exact singleRateError_pos_of_two_active_modes ht_mono mmsTau_pos_and_inj.2 hN
    ⟨0, 1, by decide, by norm_num, by norm_num⟩ lam0

end Papers.arxiv_2606_15571
