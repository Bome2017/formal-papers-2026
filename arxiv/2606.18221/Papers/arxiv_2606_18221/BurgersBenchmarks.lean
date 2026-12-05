module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wang, Chi-Wang Shu, Qi Tang,
   "LGNO: A Local-Global Neural Operator for Hyperbolic Conservation Laws",
   arXiv:2606.18221 (v2), https://arxiv.org/abs/2606.18221. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ConservationLaw
public import Papers.arxiv_2606_18221.ConservationLaw

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# One- and Two-Dimensional Inviscid Burgers Benchmarks and Scaling Symmetries

Mathematical formalization (under standard Lean axioms) of Sections 4.2 and 4.5, Remark 3.3, and
Appendices B.3.2 and B.3.5 of Hao Wang, Chi-Wang Shu, and Qi Tang, *LGNO: A Local--Global Neural
Operator for Hyperbolic Conservation Laws* (`arXiv:2606.18221v2`):

1. **1D, 2D, and $d$-dimensional inviscid Burgers systems**: isotropic flux `burgersFluxND`,
   `burgersFlux1D`, and `burgersFlux2D` bridged to `TauCeti.PDE.burgersFlux`, and classical PDE
   solution predicates `IsClassicalBurgers1D` and `IsClassicalBurgers2D` bridged to both
   `TauCeti.PDE.IsClassicalConservationSolution` and `IsClassicalConservationSolution`.
2. **Two-parameter Burgers space-time scaling symmetry**: homogeneous space-time scaling
   `rescaleBurgers`, classical scaling equivalences in 1D
   (`isClassicalBurgers1D_rescaleBurgers_iff`) and 2D (`isClassicalBurgers2D_rescaleBurgers_iff`),
   and distributional weak conservation scaling equivalence in arbitrary spatial dimension $d$
   (`isWeakBurgers_rescaleBurgers_iff`).
3. **2D Fourier and normalized-shifted initial data**: smooth biperiodic 2D Fourier profile
   `fourierPeriodic2D` (`contDiff_fourierPeriodic2D`, `fourierPeriodic2D_add_nat`,
   `fourierPeriodic2D_periodic_one_one`) and normalized-and-shifted transformation
   `shiftedNormalized` with $|w(x) / M| \le 1$ (`abs_div_le_one_of_abs_le`) and uniform amplitude
   bound $|u_0(x)| \le \frac{3}{2} A$ (`abs_shiftedNormalized_le`,
   `abs_shiftedNormalized_ciSup_le`).

## Main declarations

- `Papers.arxiv_2606_18221.burgersFluxND`, `Papers.arxiv_2606_18221.burgersFlux1D`,
  `Papers.arxiv_2606_18221.burgersFlux2D`, `Papers.arxiv_2606_18221.IsClassicalBurgers1D`,
  `Papers.arxiv_2606_18221.isClassicalBurgers1D_iff_tauCeti`,
  `Papers.arxiv_2606_18221.isClassicalConservationSolution_of_isClassicalBurgers1D`,
  `Papers.arxiv_2606_18221.IsClassicalBurgers2D`,
  `Papers.arxiv_2606_18221.isClassicalConservationSolution_of_isClassicalBurgers2D`.
- `Papers.arxiv_2606_18221.rescaleBurgers`,
  `Papers.arxiv_2606_18221.isClassicalBurgers1D_rescaleBurgers_iff`,
  `Papers.arxiv_2606_18221.isClassicalBurgers2D_rescaleBurgers_iff`,
  `Papers.arxiv_2606_18221.isWeakBurgers_rescaleBurgers_iff`.
- `Papers.arxiv_2606_18221.fourierPeriodic2D`,
  `Papers.arxiv_2606_18221.contDiff_fourierPeriodic2D`,
  `Papers.arxiv_2606_18221.fourierPeriodic2D_add_nat`,
  `Papers.arxiv_2606_18221.fourierPeriodic2D_periodic_one_one`,
  `Papers.arxiv_2606_18221.shiftedNormalized`,
  `Papers.arxiv_2606_18221.abs_div_le_one_of_abs_le`,
  `Papers.arxiv_2606_18221.abs_shiftedNormalized_le`,
  `Papers.arxiv_2606_18221.abs_shiftedNormalized_ciSup_le`.

## Source correspondence

- `secs/results.tex`: Section 4.2
  (`\label{subsec:results_burgers1d}`, `\eqref{eq:burgers1d_pde}`, lines 164–215) and Section 4.5
  (`\label{subsec:results_burgers2d}`, `\eqref{eq:burgers2d_pde}`, lines 355–410).
- `secs/methods.tex`: Remark 3.3 (lines 355–357).
- `secs/appendix.tex`: Appendices B.3.2 (lines 383–394) and B.3.5
  (lines 457–470).
-/

public section

namespace Papers.arxiv_2606_18221

open MeasureTheory Set Filter Topology
open NumericalAnalysis.FiniteVolume

section InviscidBurgers

/-- Isotropic $d$-dimensional inviscid Burgers flux bridged directly to `TauCeti.PDE.burgersFlux`.
-/
noncomputable def burgersFluxND (d : ℕ) (u : ℝ) : Fin d → ℝ :=
  fun _ ↦ TauCeti.PDE.burgersFlux u

theorem burgersFluxND_def (d : ℕ) (u : ℝ) :
    burgersFluxND d u = fun _ ↦ TauCeti.PDE.burgersFlux u := by rfl
@[simp, grind =] theorem burgersFluxND_apply (d : ℕ) (u : ℝ) (i : Fin d) :
    burgersFluxND d u i = TauCeti.PDE.burgersFlux u := by rfl

/-- One-dimensional inviscid Burgers flux $f(u) = \frac{1}{2} u^2$ on `Fin 1 → ℝ`. -/
noncomputable def burgersFlux1D (u : ℝ) : Fin 1 → ℝ := burgersFluxND 1 u

theorem burgersFlux1D_def (u : ℝ) : burgersFlux1D u = burgersFluxND 1 u := by rfl
@[simp, grind =] theorem burgersFlux1D_apply (u : ℝ) (i : Fin 1) :
    burgersFlux1D u i = TauCeti.PDE.burgersFlux u := by rfl

/-- Explicit quadratic form $f(u) = u^2 / 2$ of `burgersFlux1D`. -/
theorem burgersFlux1D_eq_half_sq (u : ℝ) (i : Fin 1) : burgersFlux1D u i = u ^ 2 / 2 := by
  rw [burgersFlux1D_apply, TauCeti.PDE.burgersFlux_apply]; ring

/-- Two-dimensional isotropic inviscid Burgers flux $\mathbf{F}(u) = (\frac{1}{2}u^2,
\frac{1}{2}u^2)$ on `Fin 2 → ℝ`. -/
noncomputable def burgersFlux2D (u : ℝ) : Fin 2 → ℝ := burgersFluxND 2 u

theorem burgersFlux2D_def (u : ℝ) : burgersFlux2D u = burgersFluxND 2 u := by rfl
@[simp, grind =] theorem burgersFlux2D_apply (u : ℝ) (i : Fin 2) :
    burgersFlux2D u i = TauCeti.PDE.burgersFlux u := by rfl

/-- Explicit quadratic form $F_i(u) = u^2 / 2$ of `burgersFlux2D`. -/
theorem burgersFlux2D_eq_half_sq (u : ℝ) (i : Fin 2) : burgersFlux2D u i = u ^ 2 / 2 := by
  rw [burgersFlux2D_apply, TauCeti.PDE.burgersFlux_apply]; ring

/-- Classical solution predicate for 1D inviscid Burgers $u_t + (\frac{1}{2}u^2)_x = 0$. -/
def IsClassicalBurgers1D (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x : ℝ,
    DifferentiableAt ℝ (fun s ↦ u s x) t ∧
    DifferentiableAt ℝ (fun y ↦ u t y) x ∧
    deriv (fun s ↦ u s x) t + deriv (fun y ↦ TauCeti.PDE.burgersFlux (u t y)) x = 0

theorem isClassicalBurgers1D_def (u : ℝ → ℝ → ℝ) :
    IsClassicalBurgers1D u =
      (∀ t x : ℝ,
        DifferentiableAt ℝ (fun s ↦ u s x) t ∧
        DifferentiableAt ℝ (fun y ↦ u t y) x ∧
        deriv (fun s ↦ u s x) t + deriv (fun y ↦ TauCeti.PDE.burgersFlux (u t y)) x = 0) := by rfl

@[simp, grind =] theorem isClassicalBurgers1D_iff {u : ℝ → ℝ → ℝ} :
    IsClassicalBurgers1D u ↔
      ∀ t x : ℝ,
        DifferentiableAt ℝ (fun s ↦ u s x) t ∧
        DifferentiableAt ℝ (fun y ↦ u t y) x ∧
        deriv (fun s ↦ u s x) t + deriv (fun y ↦ TauCeti.PDE.burgersFlux (u t y)) x = 0 := by rfl

/-- Exact bridge between `IsClassicalBurgers1D` and `TauCeti.PDE.IsClassicalConservationSolution`.
-/
theorem isClassicalBurgers1D_iff_tauCeti {u : ℝ → ℝ → ℝ}
    (hux : ∀ t x : ℝ, DifferentiableAt ℝ (fun y ↦ u t y) x) :
    IsClassicalBurgers1D u ↔
      TauCeti.PDE.IsClassicalConservationSolution TauCeti.PDE.burgersFlux univ univ
        (Function.uncurry u) := by
  rw [TauCeti.PDE.isClassicalConservationSolution_iff]
  refine ⟨fun h t _ x _ ↦ ?_, fun h t x ↦ ?_⟩
  · obtain ⟨ht, hx, hpde⟩ := h t x
    exact ⟨ht, (TauCeti.PDE.differentiable_burgersFlux (u t x)).comp x hx, hpde⟩
  · obtain ⟨ht, _, hpde⟩ := h t (mem_univ t) x (mem_univ x)
    exact ⟨ht, hux t x, hpde⟩

/-- Bridge from `IsClassicalBurgers1D` to `IsClassicalConservationSolution` (`m = 1`, `d = 1`) on
any spatial domain $\Omega$. -/
theorem isClassicalConservationSolution_of_isClassicalBurgers1D (Ω : Set (Fin 1 → ℝ))
    {u : ℝ → ℝ → ℝ} (hu : IsClassicalBurgers1D u) :
    IsClassicalConservationSolution
      (fun _ : Fin 1 ↦ fun v : Fin 1 → ℝ ↦ burgersFlux1D (v 0)) Ω
      (fun x : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ u 0 (x 0))
      (fun (x : Fin 1 → ℝ) (t : ℝ) (_ : Fin 1) ↦ u t (x 0)) := by
  rw [isClassicalConservationSolution_iff]
  let proj0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hflux : ∀ (x : Fin 1 → ℝ) (t : ℝ),
      HasFDerivAt (fun y : Fin 1 → ℝ ↦ TauCeti.PDE.burgersFlux (u t (y 0)))
        (deriv (fun z ↦ TauCeti.PDE.burgersFlux (u t z)) (x 0) • proj0) x := fun x t ↦ by
    have hd : DifferentiableAt ℝ (fun z ↦ TauCeti.PDE.burgersFlux (u t z)) (x 0) :=
      (TauCeti.PDE.differentiable_burgersFlux (u t (x 0))).comp (x 0) (hu t (x 0)).2.1
    have hcomp := hd.hasDerivAt.comp_hasFDerivAt x proj0.hasFDerivAt
    exact hcomp
  refine ⟨fun _ _ ↦ rfl, fun x _ t _ ↦ ⟨?_, fun _ ↦ ?_⟩, fun x _ t _ _ ↦ ?_⟩
  · exact differentiableAt_pi.mpr fun _ ↦ (hu t (x 0)).1
  · exact differentiableAt_pi.mpr fun _ ↦ (hflux x t).differentiableAt
  · simp only [Fin.sum_univ_one, burgersFlux1D_apply]
    rw [(hflux x t).fderiv]
    simpa [proj0, Pi.single_eq_same] using (hu t (x 0)).2.2

/-- Constant fields satisfy `IsClassicalBurgers1D`. -/
theorem isClassicalBurgers1D_const (c : ℝ) : IsClassicalBurgers1D (fun _ _ ↦ c) :=
  fun _ _ ↦ ⟨differentiableAt_const c, differentiableAt_const c, by simp⟩

/-- Non-vacuity witness: `(t, x) ↦ t` violates `IsClassicalBurgers1D`. -/
theorem not_isClassicalBurgers1D_time : ¬ IsClassicalBurgers1D (fun t _ ↦ t) := by
  intro h; have hpde := (h 0 0).2.2; simp at hpde

/-- Classical solution predicate for 2D inviscid Burgers
$u_t + (\frac{1}{2} u^2)_x + (\frac{1}{2} u^2)_y = 0$. -/
def IsClassicalBurgers2D (u : ℝ → (Fin 2 → ℝ) → ℝ) : Prop :=
  ∀ (t : ℝ) (x : Fin 2 → ℝ),
    DifferentiableAt ℝ (fun s ↦ u s x) t ∧
    DifferentiableAt ℝ (u t) x ∧
    deriv (fun s ↦ u s x) t +
      fderiv ℝ (fun y ↦ TauCeti.PDE.burgersFlux (u t y)) x (Pi.single 0 1) +
      fderiv ℝ (fun y ↦ TauCeti.PDE.burgersFlux (u t y)) x (Pi.single 1 1) = 0

theorem isClassicalBurgers2D_def (u : ℝ → (Fin 2 → ℝ) → ℝ) :
    IsClassicalBurgers2D u =
      (∀ (t : ℝ) (x : Fin 2 → ℝ),
        DifferentiableAt ℝ (fun s ↦ u s x) t ∧
        DifferentiableAt ℝ (u t) x ∧
        deriv (fun s ↦ u s x) t +
          fderiv ℝ (fun y ↦ TauCeti.PDE.burgersFlux (u t y)) x (Pi.single 0 1) +
          fderiv ℝ (fun y ↦ TauCeti.PDE.burgersFlux (u t y)) x (Pi.single 1 1) = 0) := by rfl

@[simp, grind =] theorem isClassicalBurgers2D_iff {u : ℝ → (Fin 2 → ℝ) → ℝ} :
    IsClassicalBurgers2D u ↔
      ∀ (t : ℝ) (x : Fin 2 → ℝ),
        DifferentiableAt ℝ (fun s ↦ u s x) t ∧
        DifferentiableAt ℝ (u t) x ∧
        deriv (fun s ↦ u s x) t +
          fderiv ℝ (fun y ↦ TauCeti.PDE.burgersFlux (u t y)) x (Pi.single 0 1) +
          fderiv ℝ (fun y ↦ TauCeti.PDE.burgersFlux (u t y)) x (Pi.single 1 1) = 0 := by rfl

/-- Bridge from `IsClassicalBurgers2D` to `IsClassicalConservationSolution` (`m = 1`, `d = 2`) on
any spatial domain $\Omega$. -/
theorem isClassicalConservationSolution_of_isClassicalBurgers2D (Ω : Set (Fin 2 → ℝ))
    {u : ℝ → (Fin 2 → ℝ) → ℝ} (hu : IsClassicalBurgers2D u) :
    IsClassicalConservationSolution
      (fun α : Fin 2 ↦ fun v : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ burgersFlux2D (v 0) α) Ω
      (fun x : Fin 2 → ℝ ↦ fun _ : Fin 1 ↦ u 0 x)
      (fun (x : Fin 2 → ℝ) (t : ℝ) (_ : Fin 1) ↦ u t x) := by
  rw [isClassicalConservationSolution_iff]
  refine ⟨fun _ _ ↦ rfl, fun x _ t _ ↦ ⟨?_, fun _ ↦ ?_⟩, fun x _ t _ c ↦ ?_⟩
  · exact differentiableAt_pi.mpr fun _ ↦ (hu t x).1
  · exact differentiableAt_pi.mpr fun _ ↦
      (TauCeti.PDE.differentiable_burgersFlux (u t x)).comp x (hu t x).2.1
  · fin_cases c
    simpa [Fin.sum_univ_two, burgersFlux2D_apply, add_assoc] using (hu t x).2.2

/-- Constant fields satisfy `IsClassicalBurgers2D`. -/
theorem isClassicalBurgers2D_const (c : ℝ) : IsClassicalBurgers2D (fun _ _ ↦ c) :=
  fun _ _ ↦ ⟨differentiableAt_const c, differentiableAt_const c, by simp⟩

/-- Non-vacuity witness: `(t, x) ↦ t` violates `IsClassicalBurgers2D`. -/
theorem not_isClassicalBurgers2D_time : ¬ IsClassicalBurgers2D (fun t _ ↦ t) := by
  intro h; have hpde := (h 0 0).2.2; simp at hpde

/-- Exact two-parameter homogeneous Burgers space-time scaling transformation:
$\tilde{u}(t, x) = (\alpha / \beta)\,u(t / \beta, \alpha^{-1} \cdot x)$. -/
noncomputable def rescaleBurgers {X : Type*} [SMul ℝ X]
    (α β : ℝ) (u : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  (α / β) * u (t / β) (α⁻¹ • x)

theorem rescaleBurgers_def {X : Type*} [SMul ℝ X]
    (α β : ℝ) (u : ℝ → X → ℝ) (t : ℝ) (x : X) :
    rescaleBurgers α β u t x = (α / β) * u (t / β) (α⁻¹ • x) := by rfl

@[simp, grind =] theorem rescaleBurgers_apply {X : Type*} [SMul ℝ X]
    (α β : ℝ) (u : ℝ → X → ℝ) (t : ℝ) (x : X) :
    rescaleBurgers α β u t x = (α / β) * u (t / β) (α⁻¹ • x) := by rfl

/-- Multiplicative group-action composition for `rescaleBurgers`. -/
theorem rescaleBurgers_comp {X : Type*} [MulAction ℝ X]
    (α₁ β₁ α₂ β₂ : ℝ) (u : ℝ → X → ℝ) :
    rescaleBurgers α₁ β₁ (rescaleBurgers α₂ β₂ u) =
      rescaleBurgers (α₁ * α₂) (β₁ * β₂) u := by
  ext t x
  simp only [rescaleBurgers_apply, div_div, mul_inv_rev]
  have hmul : α₁ * α₂ / (β₁ * β₂) = (α₁ / β₁) * (α₂ / β₂) :=
    (div_mul_div_comm α₁ β₁ α₂ β₂).symm
  rw [hmul, mul_assoc, mul_comm β₁ β₂, mul_smul]

/-- Inverse recovery for `rescaleBurgers` whenever `α ≠ 0` and `β ≠ 0`. -/
theorem rescaleBurgers_inv_comp {X : Type*} [MulAction ℝ X]
    {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (u : ℝ → X → ℝ) :
    rescaleBurgers α⁻¹ β⁻¹ (rescaleBurgers α β u) = u := by
  rw [rescaleBurgers_comp, inv_mul_cancel₀ hα, inv_mul_cancel₀ hβ]
  ext t x; simp [rescaleBurgers_apply]

private lemma hasDerivAt_const_mul_comp_div {f : ℝ → ℝ} {c β t : ℝ}
    (hf : DifferentiableAt ℝ f (t / β)) :
    HasDerivAt (fun s ↦ c * f (s / β)) (c * (β⁻¹ * deriv f (t / β))) t := by
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / β) β⁻¹ t :=
    ((hasDerivAt_id' t).div_const β).congr_deriv (one_div β)
  exact ((hf.hasDerivAt.scomp t hdiv).const_mul c).congr_deriv (by simp)

private lemma isClassicalBurgers1D_rescale {α β : ℝ} (hα : α ≠ 0) {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalBurgers1D u) :
    IsClassicalBurgers1D (rescaleBurgers α β u) := by
  intro t x
  obtain ⟨ht, hx, hpde⟩ := hu (t / β) (α⁻¹ * x)
  have ht_res : HasDerivAt (fun s ↦ rescaleBurgers α β u s x)
      ((α / β) * (β⁻¹ * deriv (fun τ ↦ u τ (α⁻¹ * x)) (t / β))) t := by
    simpa [rescaleBurgers_apply, smul_eq_mul] using
      hasDerivAt_const_mul_comp_div (f := fun τ ↦ u τ (α⁻¹ * x)) (c := α / β) ht
  have hx_in : HasDerivAt (fun y : ℝ ↦ α⁻¹ * y) α⁻¹ x := by
    simpa using (hasDerivAt_id' x).const_mul α⁻¹
  have hx_res : DifferentiableAt ℝ (fun y ↦ rescaleBurgers α β u t y) x := by
    simpa [rescaleBurgers_apply, smul_eq_mul] using
      (hx.comp x hx_in.differentiableAt).const_mul (α / β)
  have hflux_in : DifferentiableAt ℝ (fun z ↦ TauCeti.PDE.burgersFlux (u (t / β) z)) (α⁻¹ * x) :=
    (TauCeti.PDE.differentiable_burgersFlux _).comp (α⁻¹ * x) hx
  have hflux_eq : (fun y ↦ TauCeti.PDE.burgersFlux (rescaleBurgers α β u t y)) =
      fun y ↦ (α / β) ^ 2 * TauCeti.PDE.burgersFlux (u (t / β) (α⁻¹ * y)) := by
    ext y; simp [rescaleBurgers_apply, TauCeti.PDE.burgersFlux_apply, smul_eq_mul]; ring
  have hflux_deriv : deriv (fun y ↦ TauCeti.PDE.burgersFlux (rescaleBurgers α β u t y)) x =
      (α / β) ^ 2 * (deriv (fun z ↦ TauCeti.PDE.burgersFlux (u (t / β) z)) (α⁻¹ * x) * α⁻¹) := by
    rw [hflux_eq]
    exact ((hflux_in.hasDerivAt.comp x hx_in).const_mul ((α / β) ^ 2)).deriv
  refine ⟨ht_res.differentiableAt, hx_res, ?_⟩
  rw [ht_res.deriv, hflux_deriv]
  let df := deriv (fun z ↦ TauCeti.PDE.burgersFlux (u (t / β) z)) (α⁻¹ * x)
  have hcoeff : (α / β) ^ 2 * (df * α⁻¹) = (α / β) * β⁻¹ * df := by field_simp [hα]
  change (α / β) * (β⁻¹ * deriv (fun τ ↦ u τ (α⁻¹ * x)) (t / β)) + (α / β) ^ 2 * (df * α⁻¹) = 0
  rw [hcoeff]
  linear_combination (α / β) * β⁻¹ * hpde

/-- Exact two-parameter classical scaling invariance for 1D inviscid Burgers (`α ≠ 0`, `β ≠ 0`). -/
theorem isClassicalBurgers1D_rescaleBurgers_iff {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {u : ℝ → ℝ → ℝ} :
    IsClassicalBurgers1D (rescaleBurgers α β u) ↔ IsClassicalBurgers1D u := by
  refine ⟨fun hres ↦ ?_, isClassicalBurgers1D_rescale hα⟩
  have hback := isClassicalBurgers1D_rescale (inv_ne_zero hα) (β := β⁻¹) hres
  rwa [rescaleBurgers_inv_comp hα hβ u] at hback

private lemma isClassicalBurgers2D_rescale {α β : ℝ} (hα : α ≠ 0)
    {u : ℝ → (Fin 2 → ℝ) → ℝ} (hu : IsClassicalBurgers2D u) :
    IsClassicalBurgers2D (rescaleBurgers α β u) := by
  intro t x
  obtain ⟨ht, hx, hpde⟩ := hu (t / β) (α⁻¹ • x)
  have ht_res := hasDerivAt_const_mul_comp_div (f := fun τ ↦ u τ (α⁻¹ • x)) (c := α / β) ht
  let Lα : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := α⁻¹ • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)
  have hx_res : DifferentiableAt ℝ (rescaleBurgers α β u t) x :=
    (hx.comp x Lα.differentiableAt).const_mul (α / β)
  have hflux_in :
      DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ TauCeti.PDE.burgersFlux (u (t / β) z)) (α⁻¹ • x) :=
    (TauCeti.PDE.differentiable_burgersFlux _).comp (α⁻¹ • x) hx
  have hflux_eq : (fun y : Fin 2 → ℝ ↦ TauCeti.PDE.burgersFlux (rescaleBurgers α β u t y)) =
      fun y ↦ (α / β) ^ 2 * TauCeti.PDE.burgersFlux (u (t / β) (Lα y)) := by
    ext y; simp [Lα, rescaleBurgers_apply, TauCeti.PDE.burgersFlux_apply]; ring
  have hfderiv :
      fderiv ℝ (fun y : Fin 2 → ℝ ↦ TauCeti.PDE.burgersFlux (rescaleBurgers α β u t y)) x =
        ((α / β) ^ 2) •
          ((fderiv ℝ (fun z ↦ TauCeti.PDE.burgersFlux (u (t / β) z)) (α⁻¹ • x)).comp Lα) := by
    rw [hflux_eq]
    exact ((hflux_in.hasFDerivAt.comp x Lα.hasFDerivAt).const_mul ((α / β) ^ 2)).fderiv
  refine ⟨ht_res.differentiableAt, hx_res, ?_⟩
  change deriv (fun s ↦ (α / β) * u (s / β) (α⁻¹ • x)) t + _ + _ = 0
  rw [ht_res.deriv, hfderiv]
  simp only [Lα, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul]
  let D := fderiv ℝ (fun z ↦ TauCeti.PDE.burgersFlux (u (t / β) z)) (α⁻¹ • x)
  have hc0 : (α / β) ^ 2 * (α⁻¹ * D (Pi.single 0 1)) = (α / β) * β⁻¹ * D (Pi.single 0 1) := by
    field_simp [hα]
  have hc1 : (α / β) ^ 2 * (α⁻¹ * D (Pi.single 1 1)) = (α / β) * β⁻¹ * D (Pi.single 1 1) := by
    field_simp [hα]
  change (α / β) * (β⁻¹ * deriv (fun τ ↦ u τ (α⁻¹ • x)) (t / β)) +
    (α / β) ^ 2 * (α⁻¹ * D (Pi.single 0 1)) + (α / β) ^ 2 * (α⁻¹ * D (Pi.single 1 1)) = 0
  rw [hc0, hc1]
  linear_combination (α / β) * β⁻¹ * hpde

/-- Exact two-parameter classical scaling invariance for 2D inviscid Burgers (`α ≠ 0`, `β ≠ 0`). -/
theorem isClassicalBurgers2D_rescaleBurgers_iff {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {u : ℝ → (Fin 2 → ℝ) → ℝ} :
    IsClassicalBurgers2D (rescaleBurgers α β u) ↔ IsClassicalBurgers2D u := by
  refine ⟨fun hres ↦ ?_, isClassicalBurgers2D_rescale hα⟩
  have hback := isClassicalBurgers2D_rescale (inv_ne_zero hα) (β := β⁻¹) hres
  rwa [rescaleBurgers_inv_comp hα hβ u] at hback

private lemma integral_fin_smul_inv {d : ℕ} {α : ℝ} (hα : 0 < α) (g : (Fin d → ℝ) → ℝ) :
    (∫ x : Fin d → ℝ, g (α⁻¹ • x)) = α ^ d * ∫ y : Fin d → ℝ, g y := by
  have hhaar := MeasureTheory.Measure.integral_comp_smul_of_nonneg
    (μ := (volume : Measure (Fin d → ℝ))) g α⁻¹ (hR := inv_nonneg.mpr hα.le)
  have hfin : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
  rw [hfin, inv_pow, inv_inv, smul_eq_mul] at hhaar
  exact hhaar

private lemma isWeakBurgers_rescaleBurgers_of_pos {d : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {u₀ : (Fin d → ℝ) → ℝ} {u : ℝ → (Fin d → ℝ) → ℝ}
    (hu : IsWeakConservationSolution (burgersFluxND d) u₀ u) :
    IsWeakConservationSolution (burgersFluxND d)
      (fun x ↦ (α / β) * u₀ (α⁻¹ • x)) (rescaleBurgers α β u) := by
  rw [isWeakConservationSolution_iff] at hu ⊢
  intro φ hφ hsupp
  let ψ : ℝ → (Fin d → ℝ) → ℝ := fun s y ↦ φ (β * s) (α • y)
  let Lα : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := α • ContinuousLinearMap.id ℝ (Fin d → ℝ)
  let Lα_inv : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := α⁻¹ • ContinuousLinearMap.id ℝ (Fin d → ℝ)
  have hψ : ContDiff ℝ 1 (Function.uncurry ψ) :=
    hφ.comp ((contDiff_const.mul contDiff_fst).prodMk (Lα.contDiff.comp contDiff_snd))
  have hψ_supp : HasCompactSupport (Function.uncurry ψ) := by
    let scaleInv : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ) := fun q ↦ (β⁻¹ * q.1, Lα_inv q.2)
    have hcont : Continuous scaleInv :=
      (continuous_const.mul continuous_fst).prodMk (Lα_inv.continuous.comp continuous_snd)
    refine HasCompactSupport.of_support_subset_isCompact (hsupp.image hcont) fun p hp ↦ ?_
    refine ⟨(β * p.1, α • p.2), subset_tsupport (Function.uncurry φ) hp,
      Prod.ext (inv_mul_cancel_left₀ hβ.ne' p.1) ?_⟩
    change α⁻¹ • (α • p.2) = p.2
    exact inv_smul_smul₀ hα.ne' p.2
  have hweak := hu ψ hψ hψ_supp
  let I₀ : (Fin d → ℝ) → ℝ := fun y ↦ (α / β) * (u₀ y * ψ 0 y)
  have hinit : (∫ x : Fin d → ℝ, (α / β) * u₀ (α⁻¹ • x) * φ 0 x) =
      (α ^ d * (α / β)) * ∫ y : Fin d → ℝ, u₀ y * ψ 0 y := by
    have h0 : ∀ x : Fin d → ℝ, (α / β) * u₀ (α⁻¹ • x) * φ 0 x = I₀ (α⁻¹ • x) := fun x ↦ by
      have hx : α • (α⁻¹ • x) = x := smul_inv_smul₀ hα.ne' x
      simp [I₀, ψ, hx, mul_assoc]
    simp_rw [h0]
    rw [integral_fin_smul_inv hα I₀]
    dsimp only [I₀]
    rw [integral_const_mul, ← mul_assoc]
  have hderiv_ψ : ∀ (s : ℝ) (y : Fin d → ℝ),
      deriv (fun τ ↦ ψ τ y) s = β * deriv (fun r ↦ φ r (α • y)) (β * s) := by
    intro s y
    have hslice := testFun_timeSlice_contDiff hφ (α • y)
    have hmul : HasDerivAt (fun τ : ℝ ↦ β * τ) β s :=
      ((hasDerivAt_id' s).const_mul β).congr_deriv (mul_one β)
    exact (((hslice.differentiable one_ne_zero (β * s)).hasDerivAt.scomp s hmul).congr_deriv
      (smul_eq_mul β _)).deriv
  have hfderiv_ψ : ∀ (s : ℝ) (y : Fin d → ℝ) (i : Fin d),
      fderiv ℝ (ψ s) y (Pi.single i 1) =
        α * fderiv ℝ (φ (β * s)) (α • y) (Pi.single i 1) := by
    intro s y i
    have hslice := testFun_slice_contDiff hφ (β * s)
    have hcomp : HasFDerivAt (ψ s) ((fderiv ℝ (φ (β * s)) (α • y)).comp Lα) y :=
      (hslice.differentiable one_ne_zero (α • y)).hasFDerivAt.comp y Lα.hasFDerivAt
    rw [hcomp.fderiv]; simp [Lα, smul_eq_mul]
  let G : ℝ → ℝ := fun t ↦
    ∫ x : Fin d → ℝ,
      (rescaleBurgers α β u t x * deriv (fun r ↦ φ r x) t +
        ∑ i : Fin d, burgersFluxND d (rescaleBurgers α β u t x) i *
          fderiv ℝ (φ t) x (Pi.single i 1))
  have hcov : ∫ t in Ioi (0 : ℝ), G t = β * ∫ s in Ioi (0 : ℝ), G (β * s) := by
    simpa [mul_zero, smul_eq_mul] using (integral_comp_mul_left_Ioi' G 0 hβ).symm
  have hG_scale : ∀ s : ℝ,
      G (β * s) =
        (α ^ d * (α / β ^ 2)) * ∫ y : Fin d → ℝ,
          (u s y * deriv (fun τ ↦ ψ τ y) s +
            ∑ i : Fin d, burgersFluxND d (u s y) i * fderiv ℝ (ψ s) y (Pi.single i 1)) := by
    intro s
    let Js : (Fin d → ℝ) → ℝ := fun y ↦ (α / β ^ 2) *
      (u s y * deriv (fun τ ↦ ψ τ y) s +
        ∑ i : Fin d, burgersFluxND d (u s y) i * fderiv ℝ (ψ s) y (Pi.single i 1))
    have hpt : ∀ x : Fin d → ℝ,
        rescaleBurgers α β u (β * s) x * deriv (fun r ↦ φ r x) (β * s) +
          (∑ i : Fin d, burgersFluxND d (rescaleBurgers α β u (β * s) x) i *
            fderiv ℝ (φ (β * s)) x (Pi.single i 1)) = Js (α⁻¹ • x) := by
      intro x
      have hx_id : α • (α⁻¹ • x) = x := smul_inv_smul₀ hα.ne' x
      have hres : rescaleBurgers α β u (β * s) x = (α / β) * u s (α⁻¹ • x) := by
        simp [rescaleBurgers_apply, mul_div_cancel_left₀ s hβ.ne']
      rw [hres]
      dsimp only [Js]
      rw [hderiv_ψ s (α⁻¹ • x), hx_id, mul_add, Finset.mul_sum]
      have ht_term : (α / β ^ 2) * (u s (α⁻¹ • x) * (β * deriv (fun r ↦ φ r x) (β * s))) =
          (α / β) * u s (α⁻¹ • x) * deriv (fun r ↦ φ r x) (β * s) := by field_simp [hβ.ne']
      have hsum :
          (∑ i : Fin d, burgersFluxND d ((α / β) * u s (α⁻¹ • x)) i *
            fderiv ℝ (φ (β * s)) x (Pi.single i 1)) =
          ∑ i : Fin d, (α / β ^ 2) * (burgersFluxND d (u s (α⁻¹ • x)) i *
            fderiv ℝ (ψ s) (α⁻¹ • x) (Pi.single i 1)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hfderiv_ψ s (α⁻¹ • x) i, hx_id, burgersFluxND_apply, burgersFluxND_apply,
          TauCeti.PDE.burgersFlux_apply, TauCeti.PDE.burgersFlux_apply]
        field_simp [hβ.ne']
      rw [hsum, ht_term]
    dsimp only [G]
    simp_rw [hpt]
    rw [integral_fin_smul_inv hα Js]
    dsimp only [Js]
    rw [integral_const_mul, ← mul_assoc]
  change (∫ x : Fin d → ℝ, (α / β) * u₀ (α⁻¹ • x) * φ 0 x) + ∫ t in Ioi (0 : ℝ), G t = 0
  rw [hinit, hcov, setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ hG_scale s,
    integral_const_mul]
  have hfac : β * ((α ^ d * (α / β ^ 2)) * ∫ s in Ioi (0 : ℝ), ∫ y : Fin d → ℝ,
      (u s y * deriv (fun τ ↦ ψ τ y) s +
        ∑ i : Fin d, burgersFluxND d (u s y) i * fderiv ℝ (ψ s) y (Pi.single i 1))) =
      (α ^ d * (α / β)) * ∫ s in Ioi (0 : ℝ), ∫ y : Fin d → ℝ,
        (u s y * deriv (fun τ ↦ ψ τ y) s +
          ∑ i : Fin d, burgersFluxND d (u s y) i * fderiv ℝ (ψ s) y (Pi.single i 1)) := by
    have hid : β * (α ^ d * (α / β ^ 2)) = α ^ d * (α / β) := by field_simp [hβ.ne']
    rw [← mul_assoc, hid]
  rw [hfac]
  linear_combination (α ^ d * (α / β)) * hweak

/-- Exact distributional weak Burgers scaling symmetry in arbitrary spatial dimension $d$ for all
$\alpha > 0$ and $\beta > 0$. -/
theorem isWeakBurgers_rescaleBurgers_iff {d : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {u₀ : (Fin d → ℝ) → ℝ} {u : ℝ → (Fin d → ℝ) → ℝ} :
    IsWeakConservationSolution (burgersFluxND d)
        (fun x ↦ (α / β) * u₀ (α⁻¹ • x)) (rescaleBurgers α β u) ↔
      IsWeakConservationSolution (burgersFluxND d) u₀ u := by
  refine ⟨fun hres ↦ ?_, isWeakBurgers_rescaleBurgers_of_pos hα hβ⟩
  have hback := isWeakBurgers_rescaleBurgers_of_pos (inv_pos.mpr hα) (inv_pos.mpr hβ) hres
  have hinit : (fun x : Fin d → ℝ ↦ (α⁻¹ / β⁻¹) * ((α / β) * u₀ (α⁻¹ • α⁻¹⁻¹ • x))) = u₀ := by
    ext x
    rw [inv_inv, ← mul_smul, inv_mul_cancel₀ hα.ne', one_smul]
    field_simp [hα.ne', hβ.ne']
  rwa [hinit, rescaleBurgers_inv_comp hα.ne' hβ.ne' u] at hback

/-- Two-dimensional biperiodic Fourier initial profile
$\tilde{u}_0(x, y) = \sum_{k_x = 0}^{K_x} \sum_{k_y = 0}^{K_y} \widehat{u}_{k_x, k_y}
\cos(2\pi(k_x x + k_y y) + \phi_{k_x, k_y})$. -/
noncomputable def fourierPeriodic2D (Kx Ky : ℕ) (uHat phase : ℕ → ℕ → ℝ)
    (x : Fin 2 → ℝ) : ℝ :=
  ∑ kx ∈ Finset.range (Kx + 1), ∑ ky ∈ Finset.range (Ky + 1),
    uHat kx ky * Real.cos (2 * Real.pi * ((kx : ℝ) * x 0 + (ky : ℝ) * x 1) + phase kx ky)

theorem fourierPeriodic2D_def (Kx Ky : ℕ) (uHat phase : ℕ → ℕ → ℝ) (x : Fin 2 → ℝ) :
    fourierPeriodic2D Kx Ky uHat phase x =
      ∑ kx ∈ Finset.range (Kx + 1), ∑ ky ∈ Finset.range (Ky + 1),
        uHat kx ky *
          Real.cos (2 * Real.pi * ((kx : ℝ) * x 0 + (ky : ℝ) * x 1) + phase kx ky) := by rfl

@[simp, grind =] theorem fourierPeriodic2D_apply (Kx Ky : ℕ) (uHat phase : ℕ → ℕ → ℝ)
    (x : Fin 2 → ℝ) :
    fourierPeriodic2D Kx Ky uHat phase x =
      ∑ kx ∈ Finset.range (Kx + 1), ∑ ky ∈ Finset.range (Ky + 1),
        uHat kx ky *
          Real.cos (2 * Real.pi * ((kx : ℝ) * x 0 + (ky : ℝ) * x 1) + phase kx ky) := by rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `fourierPeriodic2D Kx Ky uHat phase`. -/
theorem contDiff_fourierPeriodic2D (Kx Ky : ℕ) (uHat phase : ℕ → ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fourierPeriodic2D Kx Ky uHat phase) := by
  rw [show fourierPeriodic2D Kx Ky uHat phase = _ from
    funext (fourierPeriodic2D_apply Kx Ky uHat phase)]
  exact ContDiff.sum fun kx _ ↦ ContDiff.sum fun ky _ ↦ by fun_prop

/-- Exact integer-lattice biperiodicity of `fourierPeriodic2D` (`m, n : ℕ`). -/
theorem fourierPeriodic2D_add_nat (Kx Ky : ℕ) (uHat phase : ℕ → ℕ → ℝ)
    (x : Fin 2 → ℝ) (m n : ℕ) :
    fourierPeriodic2D Kx Ky uHat phase (x + ![(m : ℝ), (n : ℝ)]) =
      fourierPeriodic2D Kx Ky uHat phase x := by
  simp only [fourierPeriodic2D_apply]
  refine Finset.sum_congr rfl fun kx _ ↦ Finset.sum_congr rfl fun ky _ ↦ ?_
  simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have harg : 2 * Real.pi * ((kx : ℝ) * (x 0 + (m : ℝ)) + (ky : ℝ) * (x 1 + (n : ℝ))) +
      phase kx ky =
      (2 * Real.pi * ((kx : ℝ) * x 0 + (ky : ℝ) * x 1) + phase kx ky) +
        ((kx * m + ky * n : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [harg, Real.cos_add_nat_mul_two_pi]

/-- Exact `(1, 1)`-periodicity of `fourierPeriodic2D`. -/
theorem fourierPeriodic2D_periodic_one_one (Kx Ky : ℕ) (uHat phase : ℕ → ℕ → ℝ) :
    Function.Periodic (fourierPeriodic2D Kx Ky uHat phase) ![1, 1] := fun x ↦ by
  simpa using fourierPeriodic2D_add_nat Kx Ky uHat phase x 1 1

/-- Normalized-and-shifted initial-datum transformation $u_0(x) = A \cdot (w(x) / M + c)$. -/
noncomputable def shiftedNormalized {X : Type*} (A M c : ℝ) (w : X → ℝ) (x : X) : ℝ :=
  A * (w x / M + c)

theorem shiftedNormalized_def {X : Type*} (A M c : ℝ) (w : X → ℝ) (x : X) :
    shiftedNormalized A M c w x = A * (w x / M + c) := by rfl

@[simp, grind =] theorem shiftedNormalized_apply {X : Type*} (A M c : ℝ) (w : X → ℝ) (x : X) :
    shiftedNormalized A M c w x = A * (w x / M + c) := by rfl

/-- Normalization bound $|w(x) / M| \le 1$ whenever $M > 0$ and $|w(x)| \le M$. -/
theorem abs_div_le_one_of_abs_le {w_val M : ℝ} (hM : 0 < M) (hw : |w_val| ≤ M) :
    |w_val / M| ≤ 1 := by
  rw [abs_div, abs_of_pos hM, div_le_one hM]; exact hw

/-- Uniform amplitude bound $|A \cdot (w(x) / M + c)| \le \frac{3}{2} A$ for $M > 0$,
$|w(x)| \le M$, $A \ge 0$, and $|c| \le 1 / 2$. -/
theorem abs_shiftedNormalized_le {X : Type*} {A M c : ℝ} {w : X → ℝ}
    (hM : 0 < M) (hw : ∀ x : X, |w x| ≤ M) (hA : 0 ≤ A) (hc : |c| ≤ 1 / 2) (x : X) :
    |shiftedNormalized A M c w x| ≤ (3 / 2) * A := by
  rw [shiftedNormalized_apply, abs_mul, abs_of_nonneg hA]
  have hnorm : |w x / M| ≤ 1 := abs_div_le_one_of_abs_le hM (hw x)
  have hsum : |w x / M + c| ≤ 3 / 2 := (abs_add_le (w x / M) c).trans (by linarith)
  linarith [mul_le_mul_of_nonneg_left hsum hA]

/-- Supremum-normalized specialization of `abs_shiftedNormalized_le` for $M = \sup_x |w(x)| > 0$. -/
theorem abs_shiftedNormalized_ciSup_le {X : Type*} {A c : ℝ} {w : X → ℝ}
    (hbdd : BddAbove (range fun x : X ↦ |w x|))
    (hM : 0 < ⨆ x : X, |w x|) (hA : 0 ≤ A) (hc : |c| ≤ 1 / 2) (x : X) :
    |shiftedNormalized A (⨆ y : X, |w y|) c w x| ≤ (3 / 2) * A :=
  abs_shiftedNormalized_le hM (fun y ↦ le_ciSup hbdd y) hA hc x

end InviscidBurgers

end Papers.arxiv_2606_18221
