module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Watkins, Gene Chen, "A Canonical
   Lagrangian Formulation of the Two-Dimensional Lotka-Volterra System", arXiv:2609.14747 (v1),
   https://arxiv.org/abs/2609.14747. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Hamiltonian Structure of the Two-Dimensional Lotka-Volterra System

Formalizes Sections 2 and 3 of Dima Watkins and Gene Chen, *"A Canonical Lagrangian Formulation
of the Two-Dimensional Lotka-Volterra System"* (`arXiv:2609.14747v1`): the two-dimensional
predator-prey Lotka-Volterra vector field, its positive equilibrium, the Lotka-Volterra constant
of motion $C(x, y)$, the failure of naive canonical equations in $(x, y)$, the exotic Poisson
bracket $\{f, g\}'(x, y) = -x y \{f, g\}(x, y)$, the logarithmic coordinate transformation
$(p, q) = (\ln x, \ln y)$, the canonical Hamiltonian $H_{\mathrm{LV}}(p, q)$, and the equivalence
between positive Lotka-Volterra trajectories and canonical Hamiltonian trajectories.

## Main declarations

- `Papers.«arxiv-2609.14747».lvVecField`: the two-dimensional Lotka-Volterra vector field.
- `Papers.«arxiv-2609.14747».IsLVSolution`: differential-equation predicate for a trajectory.
- `Papers.«arxiv-2609.14747».lvInvariant`: the dynamical invariant $C(x, y)$.
- `Papers.«arxiv-2609.14747».canonicalPoissonBracket` and
  `Papers.«arxiv-2609.14747».lvPoissonBracket`: canonical and density-weighted Poisson brackets.
- `Papers.«arxiv-2609.14747».logCoord` and `Papers.«arxiv-2609.14747».expCoord`: logarithmic
  canonical chart $(p, q) = (\ln x, \ln y)$ and its inverse $(x, y) = (e^p, e^q)$.
- `Papers.«arxiv-2609.14747».lvHamiltonian`: canonical Hamiltonian
  $H_{\mathrm{LV}}(p, q) = \delta e^p - \gamma p + \beta e^q - \alpha q$.
- `Papers.«arxiv-2609.14747».isLVSolution_iff_isLVHamiltonianSolution`: equivalence between
  positive Lotka-Volterra solutions and canonical Hamiltonian trajectories.

## Source correspondence

- `main.tex`, Section 2 (`\label{sec:lv-system-review}`), Eq. (1)
  (`\label{eq:lotka-volterra-equations}`).
- `main.tex`, Section 3 (`\label{sec:hamiltonian-structure}`),
  Eqs. (2)–(10) (`\label{eq:lv-system-const-of-motion}`, `\label{eq:modified_lk_possion_bracket}`,
  `\label{eq:lv-x-to-p-transformation}`, `\label{eq:lv-y-to-q-transformation}`,
  `\label{eq:hamiltonian-of-lv}`, `\label{eq:lv-hamiltonian-q-dot}`,
  `\label{eq:lv-hamiltonian-p-dot}`, `\label{eq:standard-poisson-brackets}`).
-/

public section

namespace Papers.arxiv_2609_14747

noncomputable section

/-- Two-dimensional predator-prey Lotka-Volterra vector field
`(\alpha x - \beta x y, -\gamma y + \delta x y)` for prey density `x` and predator density `y`. -/
@[expose] def lvVecField (α β γ δ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (α * z.1 - β * z.1 * z.2, -γ * z.2 + δ * z.1 * z.2)

@[simp]
theorem lvVecField_apply (α β γ δ x y : ℝ) :
    lvVecField α β γ δ (x, y) = (α * x - β * x * y, -γ * y + δ * x * y) :=
  rfl

/-- A pair of trajectories `(x, y)` solves the two-dimensional Lotka-Volterra system at time `t`. -/
@[expose] def IsLVSolution (α β γ δ : ℝ) (x y : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt x (α * x t - β * x t * y t) t ∧ HasDerivAt y (-γ * y t + δ * x t * y t) t

theorem isLVSolution_iff (α β γ δ : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    IsLVSolution α β γ δ x y t ↔
      HasDerivAt x (α * x t - β * x t * y t) t ∧
        HasDerivAt y (-γ * y t + δ * x t * y t) t :=
  Iff.rfl

/-- The interior equilibrium `(x^*, y^*) = (\gamma / \delta, \alpha / \beta)` is a zero of the
Lotka-Volterra vector field whenever `\beta \ne 0` and `\delta \ne 0`. -/
theorem lvVecField_equilibrium {α β γ δ : ℝ} (hβ : β ≠ 0) (hδ : δ ≠ 0) :
    lvVecField α β γ δ (γ / δ, α / β) = (0, 0) := by
  simp only [lvVecField_apply]
  ext <;> dsimp only
  · field_simp
    ring
  · field_simp
    ring

/-- On the positive quadrant `x > 0, y > 0` with positive parameters, `(x, y)` is an equilibrium
of the Lotka-Volterra vector field if and only if `(x, y) = (\gamma / \delta, \alpha / \beta)`. -/
theorem lvVecField_eq_zero_iff {α β γ δ x y : ℝ}
    (hβ : β ≠ 0) (hδ : δ ≠ 0) (hx : 0 < x) (hy : 0 < y) :
    lvVecField α β γ δ (x, y) = (0, 0) ↔ x = γ / δ ∧ y = α / β := by
  constructor
  · intro h
    simp only [lvVecField_apply, Prod.mk.injEq] at h
    have hy' : y = α / β := by
      have h1 : x * (α - β * y) = 0 := by linarith [h.1]
      rcases mul_eq_zero.mp h1 with hx0 | hsub
      · linarith
      · exact eq_div_of_mul_eq hβ (by linarith)
    have hx' : x = γ / δ := by
      have h2 : y * (-γ + δ * x) = 0 := by linarith [h.2]
      rcases mul_eq_zero.mp h2 with hy0 | hsub
      · linarith
      · exact eq_div_of_mul_eq hδ (by linarith)
    exact ⟨hx', hy'⟩
  · rintro ⟨rfl, rfl⟩
    exact lvVecField_equilibrium hβ hδ

/-- Lotka's conserved quantity `C(x, y) = \delta x - \gamma \ln x + \beta y - \alpha \ln y` in
population coordinates `(x, y)`. -/
@[expose] def lvInvariant (α β γ δ x y : ℝ) : ℝ :=
  δ * x - γ * Real.log x + β * y - α * Real.log y

theorem lvInvariant_def (α β γ δ x y : ℝ) :
    lvInvariant α β γ δ x y = δ * x - γ * Real.log x + β * y - α * Real.log y :=
  rfl

/-- Time derivative of `C(x(t), y(t))` along differentiable positive trajectories `(x, y)`. -/
theorem hasDerivAt_lvInvariant_comp {α β γ δ : ℝ} {x y : ℝ → ℝ} {x' y' t : ℝ}
    (hx_pos : 0 < x t) (hy_pos : 0 < y t)
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ lvInvariant α β γ δ (x s) (y s))
      ((δ - γ / x t) * x' + (β - α / y t) * y') t := by
  have hlogx : HasDerivAt (fun s ↦ Real.log (x s)) (x' / x t) t :=
    hx.log hx_pos.ne'
  have hlogy : HasDerivAt (fun s ↦ Real.log (y s)) (y' / y t) t :=
    hy.log hy_pos.ne'
  have hcomb : HasDerivAt
      (fun s ↦ δ * x s - γ * Real.log (x s) + β * y s - α * Real.log (y s))
      (δ * x' - γ * (x' / x t) + β * y' - α * (y' / y t)) t :=
    (((hx.const_mul δ).fun_sub (hlogx.const_mul γ)).fun_add (hy.const_mul β)).fun_sub
      (hlogy.const_mul α)
  change HasDerivAt (fun s ↦ δ * x s - γ * Real.log (x s) + β * y s - α * Real.log (y s)) _ t
  convert hcomb using 1
  ring

/-- `C(x(t), y(t))` has zero time derivative along any positive solution of the Lotka-Volterra
equations. -/
theorem lvInvariant_const_of_isLVSolution {α β γ δ : ℝ} {x y : ℝ → ℝ} {t : ℝ}
    (hx_pos : 0 < x t) (hy_pos : 0 < y t) (hsol : IsLVSolution α β γ δ x y t) :
    HasDerivAt (fun s ↦ lvInvariant α β γ δ (x s) (y s)) 0 t := by
  have hd := hasDerivAt_lvInvariant_comp (α := α) (β := β) (γ := γ) (δ := δ)
    hx_pos hy_pos hsol.1 hsol.2
  convert hd using 1
  have hx0 : x t ≠ 0 := hx_pos.ne'
  have hy0 : y t ≠ 0 := hy_pos.ne'
  field_simp
  ring

/-- Partial derivative `\partial C / \partial x = \delta - \gamma / x` for `x > 0`. -/
theorem partialFst_lvInvariant (α β γ δ : ℝ) {x y : ℝ} (hx : 0 < x) :
    partialFst (fun z : ℝ × ℝ ↦ lvInvariant α β γ δ z.1 z.2) (x, y) = δ - γ / x := by
  rw [partialFst_def]
  have hd : HasDerivAt (fun u : ℝ ↦ lvInvariant α β γ δ u y) (δ - γ / x) x := by
    have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
    have h1 : HasDerivAt
        (fun u : ℝ ↦ δ * u - γ * Real.log u + β * y - α * Real.log y)
        (δ * 1 - γ * x⁻¹ + 0 - 0) x :=
      ((((hasDerivAt_id x).const_mul δ).fun_sub (hlog.const_mul γ)).fun_add
        (hasDerivAt_const x (β * y))).fun_sub (hasDerivAt_const x (α * Real.log y))
    change HasDerivAt (fun u : ℝ ↦ δ * u - γ * Real.log u + β * y - α * Real.log y) _ x
    convert h1 using 1
    ring
  exact hd.deriv

/-- Partial derivative `\partial C / \partial y = \beta - \alpha / y` for `y > 0`. -/
theorem partialSnd_lvInvariant (α β γ δ : ℝ) {x y : ℝ} (hy : 0 < y) :
    partialSnd (fun z : ℝ × ℝ ↦ lvInvariant α β γ δ z.1 z.2) (x, y) = β - α / y := by
  rw [partialSnd_def]
  have hd : HasDerivAt (fun v : ℝ ↦ lvInvariant α β γ δ x v) (β - α / y) y := by
    have hlog : HasDerivAt Real.log y⁻¹ y := Real.hasDerivAt_log hy.ne'
    have h1 : HasDerivAt
        (fun v : ℝ ↦ δ * x - γ * Real.log x + β * v - α * Real.log v)
        (0 + β * 1 - α * y⁻¹) y :=
      (((hasDerivAt_const y (δ * x - γ * Real.log x)).fun_add
        ((hasDerivAt_id y).const_mul β)).fun_sub (hlog.const_mul α))
    change HasDerivAt (fun v : ℝ ↦ δ * x - γ * Real.log x + β * v - α * Real.log v) _ y
    convert h1 using 1
    ring
  exact hd.deriv

/-- Naive Hamilton's equations in `(x, y)` fail unless `x y = 1` or at equilibrium:
`\partial C / \partial x \ne -\gamma y + \delta x y` when `x y \ne 1` and `\delta x \ne \gamma`. -/
theorem partialFst_lvInvariant_ne_dy {α β γ δ x y : ℝ}
    (hx : 0 < x) (hxy : x * y ≠ 1) (heq : δ * x ≠ γ) :
    partialFst (fun z : ℝ × ℝ ↦ lvInvariant α β γ δ z.1 z.2) (x, y) ≠
      -γ * y + δ * x * y := by
  rw [partialFst_lvInvariant α β γ δ hx]
  intro h
  have hx0 : x ≠ 0 := hx.ne'
  have hmul : x * δ - γ = x * (-γ * y + δ * x * y) := by
    have h1 := congrArg (fun r ↦ x * r) h
    rw [mul_sub, mul_div_cancel₀ _ hx0] at h1
    exact h1
  have hfac : (δ * x - γ) * (1 - x * y) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact heq (sub_eq_zero.mp h1)
  · exact hxy (sub_eq_zero.mp h2).symm

/-- Canonical two-dimensional Poisson bracket
`\{f, g\}(p, q) = (\partial f / \partial p)(\partial g / \partial q) -
(\partial g / \partial p)(\partial f / \partial q)`. -/
@[expose] def canonicalPoissonBracket (f g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  partialFst f z * partialSnd g z - partialFst g z * partialSnd f z

theorem canonicalPoissonBracket_def (f g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    canonicalPoissonBracket f g z =
      partialFst f z * partialSnd g z - partialFst g z * partialSnd f z :=
  rfl

/-- Modified density-weighted Poisson bracket
`\{f, g\}'(x, y) = -x y \{f, g\}(x, y)` for the Lotka-Volterra system in `(x, y)`. -/
@[expose] def lvPoissonBracket (f g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  -z.1 * z.2 * canonicalPoissonBracket f g z

theorem lvPoissonBracket_def (f g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    lvPoissonBracket f g z = -z.1 * z.2 * canonicalPoissonBracket f g z :=
  rfl

/-- Under the exotic bracket `\{\cdot, \cdot\}'`, `\{x, C\}' = \alpha x - \beta x y`. -/
theorem lvPoissonBracket_fst_lvInvariant {α β γ δ x y : ℝ} (hy : 0 < y) :
    lvPoissonBracket Prod.fst (fun z : ℝ × ℝ ↦ lvInvariant α β γ δ z.1 z.2) (x, y) =
      α * x - β * x * y := by
  rw [lvPoissonBracket_def, canonicalPoissonBracket_def, partialFst_fst, partialSnd_fst,
    partialSnd_lvInvariant α β γ δ hy]
  have hy0 : y ≠ 0 := hy.ne'
  field_simp
  ring

/-- Under the exotic bracket `\{\cdot, \cdot\}'`, `\{y, C\}' = -\gamma y + \delta x y`. -/
theorem lvPoissonBracket_snd_lvInvariant {α β γ δ x y : ℝ} (hx : 0 < x) :
    lvPoissonBracket Prod.snd (fun z : ℝ × ℝ ↦ lvInvariant α β γ δ z.1 z.2) (x, y) =
      -γ * y + δ * x * y := by
  rw [lvPoissonBracket_def, canonicalPoissonBracket_def, partialFst_snd, partialSnd_snd,
    partialFst_lvInvariant α β γ δ hx]
  have hx0 : x ≠ 0 := hx.ne'
  field_simp
  ring

/-- Logarithmic canonical coordinate transformation `(p, q) = (\ln x, \ln y)`. -/
@[expose] def logCoord (x y : ℝ) : ℝ × ℝ :=
  (Real.log x, Real.log y)

@[simp]
theorem logCoord_apply (x y : ℝ) : logCoord x y = (Real.log x, Real.log y) :=
  rfl

/-- Inverse exponential coordinate map `(x, y) = (e^p, e^q)`. -/
@[expose] def expCoord (p q : ℝ) : ℝ × ℝ :=
  (Real.exp p, Real.exp q)

@[simp]
theorem expCoord_apply (p q : ℝ) : expCoord p q = (Real.exp p, Real.exp q) :=
  rfl

theorem logCoord_expCoord (p q : ℝ) : logCoord (Real.exp p) (Real.exp q) = (p, q) := by
  simp [Real.log_exp]

theorem expCoord_logCoord {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    expCoord (Real.log x) (Real.log y) = (x, y) := by
  simp [Real.exp_log hx, Real.exp_log hy]

/-- Canonical Lotka-Volterra Hamiltonian
`H_{\mathrm{LV}}(p, q) = \delta e^p - \gamma p + \beta e^q - \alpha q`. -/
@[expose] def lvHamiltonian (α β γ δ p q : ℝ) : ℝ :=
  δ * Real.exp p - γ * p + β * Real.exp q - α * q

theorem lvHamiltonian_def (α β γ δ p q : ℝ) :
    lvHamiltonian α β γ δ p q = δ * Real.exp p - γ * p + β * Real.exp q - α * q :=
  rfl

/-- Pulling back `H_{\mathrm{LV}}` along `(p, q) = (\ln x, \ln y)` recovers `C(x, y)`
for `x, y > 0`. -/
theorem lvHamiltonian_logCoord {α β γ δ x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    lvHamiltonian α β γ δ (Real.log x) (Real.log y) = lvInvariant α β γ δ x y := by
  rw [lvHamiltonian_def, lvInvariant_def, Real.exp_log hx, Real.exp_log hy]

/-- Pushing forward `C` along `(x, y) = (e^p, e^q)` yields `H_{\mathrm{LV}}(p, q)`. -/
theorem lvInvariant_expCoord (α β γ δ p q : ℝ) :
    lvInvariant α β γ δ (Real.exp p) (Real.exp q) = lvHamiltonian α β γ δ p q := by
  rw [lvInvariant_def, lvHamiltonian_def, Real.log_exp, Real.log_exp]

/-- Momentum partial derivative `\partial H_{\mathrm{LV}} / \partial p = \delta e^p - \gamma`. -/
theorem partialFst_lvHamiltonian (α β γ δ p q : ℝ) :
    partialFst (fun z : ℝ × ℝ ↦ lvHamiltonian α β γ δ z.1 z.2) (p, q) =
      δ * Real.exp p - γ := by
  rw [partialFst_def]
  have hd : HasDerivAt (fun u : ℝ ↦ lvHamiltonian α β γ δ u q) (δ * Real.exp p - γ) p := by
    have h1 : HasDerivAt
        (fun u : ℝ ↦ δ * Real.exp u - γ * u + β * Real.exp q - α * q)
        (δ * Real.exp p - γ * 1 + 0 - 0) p :=
      ((((Real.hasDerivAt_exp p).const_mul δ).fun_sub ((hasDerivAt_id p).const_mul γ)).fun_add
        (hasDerivAt_const p (β * Real.exp q))).fun_sub (hasDerivAt_const p (α * q))
    change HasDerivAt (fun u : ℝ ↦ δ * Real.exp u - γ * u + β * Real.exp q - α * q) _ p
    convert h1 using 1
    ring
  exact hd.deriv

/-- Position partial derivative `\partial H_{\mathrm{LV}} / \partial q = \beta e^q - \alpha`. -/
theorem partialSnd_lvHamiltonian (α β γ δ p q : ℝ) :
    partialSnd (fun z : ℝ × ℝ ↦ lvHamiltonian α β γ δ z.1 z.2) (p, q) =
      β * Real.exp q - α := by
  rw [partialSnd_def]
  have hd : HasDerivAt (fun v : ℝ ↦ lvHamiltonian α β γ δ p v) (β * Real.exp q - α) q := by
    have h1 : HasDerivAt
        (fun v : ℝ ↦ δ * Real.exp p - γ * p + β * Real.exp v - α * v)
        (0 + β * Real.exp q - α * 1) q :=
      (((hasDerivAt_const q (δ * Real.exp p - γ * p)).fun_add
        ((Real.hasDerivAt_exp q).const_mul β)).fun_sub ((hasDerivAt_id q).const_mul α))
    change HasDerivAt (fun v : ℝ ↦ δ * Real.exp p - γ * p + β * Real.exp v - α * v) _ q
    convert h1 using 1
    ring
  exact hd.deriv

/-- Canonical Poisson bracket `\{q, H_{\mathrm{LV}}\} = -(\delta e^p - \gamma)`. -/
theorem canonicalPoissonBracket_snd_lvHamiltonian (α β γ δ p q : ℝ) :
    canonicalPoissonBracket Prod.snd
        (fun z : ℝ × ℝ ↦ lvHamiltonian α β γ δ z.1 z.2) (p, q) =
      -(δ * Real.exp p - γ) := by
  rw [canonicalPoissonBracket_def, partialFst_snd, partialSnd_snd,
    partialFst_lvHamiltonian α β γ δ p q]
  ring

/-- Canonical Poisson bracket `\{p, H_{\mathrm{LV}}\} = \beta e^q - \alpha`. -/
theorem canonicalPoissonBracket_fst_lvHamiltonian (α β γ δ p q : ℝ) :
    canonicalPoissonBracket Prod.fst
        (fun z : ℝ × ℝ ↦ lvHamiltonian α β γ δ z.1 z.2) (p, q) =
      β * Real.exp q - α := by
  rw [canonicalPoissonBracket_def, partialFst_fst, partialSnd_fst,
    partialSnd_lvHamiltonian α β γ δ p q]
  ring

/-- Predicate that `(p, q)` satisfies canonical Hamilton's equations for `H_{\mathrm{LV}}` at `t`:
`\dot{q} = \delta e^p - \gamma` and `-\dot{p} = \beta e^q - \alpha`. -/
@[expose] def IsLVHamiltonianSolution (α β γ δ : ℝ) (p q : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt q (δ * Real.exp (p t) - γ) t ∧ HasDerivAt p (-(β * Real.exp (q t) - α)) t

theorem isLVHamiltonianSolution_iff (α β γ δ : ℝ) (p q : ℝ → ℝ) (t : ℝ) :
    IsLVHamiltonianSolution α β γ δ p q t ↔
      HasDerivAt q (δ * Real.exp (p t) - γ) t ∧
        HasDerivAt p (-(β * Real.exp (q t) - α)) t :=
  Iff.rfl

/-- Exponentiating any solution `(p, q)` of Hamilton's equations yields a positive solution
`(e^p, e^q)` of the two-dimensional Lotka-Volterra system. -/
theorem isLVSolution_exp_of_isLVHamiltonianSolution {α β γ δ : ℝ} {p q : ℝ → ℝ} {t : ℝ}
    (hsol : IsLVHamiltonianSolution α β γ δ p q t) :
    IsLVSolution α β γ δ (fun s ↦ Real.exp (p s)) (fun s ↦ Real.exp (q s)) t := by
  refine ⟨?_, ?_⟩
  · convert hsol.2.exp using 1
    ring
  · convert hsol.1.exp using 1
    ring

/-- Continuous positive trajectories `(x, y)` solve the Lotka-Volterra equations if and only if
`(p, q) = (\ln x, \ln y)` solve Hamilton's equations for `H_{\mathrm{LV}}`. -/
theorem isLVSolution_iff_isLVHamiltonianSolution {α β γ δ : ℝ} {x y : ℝ → ℝ} {t : ℝ}
    (hx : 0 < x t) (hy : 0 < y t) (hcx : ContinuousAt x t) (hcy : ContinuousAt y t) :
    IsLVSolution α β γ δ x y t ↔
      IsLVHamiltonianSolution α β γ δ (fun s ↦ Real.log (x s)) (fun s ↦ Real.log (y s)) t := by
  have hx0 : x t ≠ 0 := hx.ne'
  have hy0 : y t ≠ 0 := hy.ne'
  constructor
  · rintro ⟨hdx, hdy⟩
    refine ⟨?_, ?_⟩
    · have hlog := hdy.log hy0
      convert hlog using 1
      rw [Real.exp_log hx]
      field_simp
      ring
    · have hlog := hdx.log hx0
      convert hlog using 1
      rw [Real.exp_log hy]
      field_simp
      ring
  · intro hham
    have hexp := isLVSolution_exp_of_isLVHamiltonianSolution hham
    have hxeq : (fun s ↦ Real.exp (Real.log (x s))) =ᶠ[nhds t] x := by
      filter_upwards [hcx.eventually (Ioi_mem_nhds hx)] with s hs
      exact Real.exp_log hs
    have hyeq : (fun s ↦ Real.exp (Real.log (y s))) =ᶠ[nhds t] y := by
      filter_upwards [hcy.eventually (Ioi_mem_nhds hy)] with s hs
      exact Real.exp_log hs
    refine ⟨?_, ?_⟩
    · have h1 := hexp.1.congr_of_eventuallyEq hxeq.symm
      dsimp only at h1
      rw [Real.exp_log hx, Real.exp_log hy] at h1
      exact h1
    · have h2 := hexp.2.congr_of_eventuallyEq hyeq.symm
      dsimp only at h2
      rw [Real.exp_log hx, Real.exp_log hy] at h2
      exact h2

end

end Papers.arxiv_2609_14747
