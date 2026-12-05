module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Sambataro, Irina Tezaur, "On the
   role of relaxation and acceleration in the non-overlapping Schwarz alternating method for
   coupling", arXiv:2603.17143 (v1), https://arxiv.org/abs/2603.17143. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.MeanValue

/-!
# One-Dimensional Laplace Subproblems, DtN/NtD Maps, and Discrete Consistency

This module formalizes the one-dimensional Laplace boundary value problem on $[0, 1]$, its
two-subdomain non-overlapping Dirichlet–Neumann decomposition across an interior interface
$\bar{x} \in (0, 1)$, the explicit Dirichlet-to-Neumann (DtN) and Neumann-to-Dirichlet (NtD)
operators, the induced affine Schwarz fixed-point map and residual jump, global solution recovery
at the interface fixed point, and exact finite-difference grid consistency from Section 3.1 of
Giulia Sambataro and Irina Tezaur, *On the role of relaxation and acceleration in the
non-overlapping Schwarz alternating method for coupling* (`arXiv:2603.17143v1`), proved under
standard Lean axioms.

All differential operators and boundary conditions are modeled directly on real functions
$u : \mathbb{R} \to \mathbb{R}$ via Mathlib's differential calculus (`ContinuousOn`,
`DifferentiableOn`, `HasDerivWithinAt`, `derivWithin`, and `deriv`).

## Main declarations

- **Global 1D Laplace BVP (`\eqref{eq:laplace}`)**:
  `Papers.«arxiv-2603.17143».IsLaplace1DGlobalSol`, `Papers.«arxiv-2603.17143».laplace1DExactSol`,
  `Papers.«arxiv-2603.17143».isLaplace1DGlobalSol_laplace1DExactSol`,
  `Papers.«arxiv-2603.17143».IsLaplace1DGlobalSol.eq_on_Icc`,
  `Papers.«arxiv-2603.17143».isLaplace1DGlobalSol_iff_eq_on_Icc`.
- **Coupled Dirichlet and Neumann subdomain BVPs (`\eqref{eq:laplace_dd}`)**:
  `Papers.«arxiv-2603.17143».IsLaplace1DDirichletSubSol`,
  `Papers.«arxiv-2603.17143».laplace1DDirichletSol`,
  `Papers.«arxiv-2603.17143».IsLaplace1DDirichletSubSol.eq_on_Icc`,
  `Papers.«arxiv-2603.17143».IsLaplace1DDirichletSubSol.hasDerivWithinAt_xBar`,
  `Papers.«arxiv-2603.17143».IsLaplace1DDirichletSubSol.derivWithin_xBar`,
  `Papers.«arxiv-2603.17143».IsLaplace1DNeumannSubSol`,
  `Papers.«arxiv-2603.17143».laplace1DNeumannSol`,
  `Papers.«arxiv-2603.17143».IsLaplace1DNeumannSubSol.eq_on_Icc`.
- **Explicit 1D DtN/NtD maps, Schwarz interface operator, and fixed-point recovery
  (`\eqref{eq:u2_laplace}`)**:
  `Papers.«arxiv-2603.17143».laplace1DDtN`, `Papers.«arxiv-2603.17143».laplace1DNtD`,
  `Papers.«arxiv-2603.17143».laplace1DOp`,
  `Papers.«arxiv-2603.17143».laplace1DNtD_neg_laplace1DDtN`,
  `Papers.«arxiv-2603.17143».laplace1DOp_eq_affine`,
  `Papers.«arxiv-2603.17143».eq_laplace1DOp_of_subSol`,
  `Papers.«arxiv-2603.17143».laplace1DJump`,
  `Papers.«arxiv-2603.17143».laplace1DJump_eq_andersonResidual`,
  `Papers.«arxiv-2603.17143».laplace1DJump_eq_one_sub_div`,
  `Papers.«arxiv-2603.17143».laplace1DOp_eq_self_iff`,
  `Papers.«arxiv-2603.17143».exactSol_recovery_of_subSol_at_xBar`,
  `Papers.«arxiv-2603.17143».isLaplace1DGlobalSol_piecewise_of_subSol_at_xBar`.
- **Discrete finite-difference harmonicity and interface consistency**:
  `Papers.«arxiv-2603.17143».IsDiscreteHarmonic1D`,
  `Papers.«arxiv-2603.17143».IsDiscreteHarmonic1D.eq_affine`,
  `Papers.«arxiv-2603.17143».isDiscreteHarmonic1D_iff_eq_affine`,
  `Papers.«arxiv-2603.17143».discreteNeumannTrace_eq_laplace1DOp`,
  `Papers.«arxiv-2603.17143».discreteNeumannTrace_eq_laplace1DOp_twenty`.

## Source correspondence

- Section 3.1, Eq. `\eqref{eq:laplace}` (`elsarticle-template-num.tex`, lines 958–968):
  `Papers.«arxiv-2603.17143».IsLaplace1DGlobalSol`, `Papers.«arxiv-2603.17143».laplace1DExactSol`,
  `Papers.«arxiv-2603.17143».isLaplace1DGlobalSol_laplace1DExactSol`,
  `Papers.«arxiv-2603.17143».IsLaplace1DGlobalSol.eq_on_Icc`,
  `Papers.«arxiv-2603.17143».isLaplace1DGlobalSol_iff_eq_on_Icc`.
- Section 3.1, Eqs. `\eqref{eq:laplace_dd}` and `\eqref{eq:u2_laplace}` (lines 969–1005, 1121–1122):
  `Papers.«arxiv-2603.17143».IsLaplace1DDirichletSubSol`,
  `Papers.«arxiv-2603.17143».laplace1DDirichletSol`,
  `Papers.«arxiv-2603.17143».IsLaplace1DNeumannSubSol`,
  `Papers.«arxiv-2603.17143».laplace1DNeumannSol`, `Papers.«arxiv-2603.17143».laplace1DDtN`,
  `Papers.«arxiv-2603.17143».laplace1DNtD`, `Papers.«arxiv-2603.17143».laplace1DOp`,
  `Papers.«arxiv-2603.17143».laplace1DOp_eq_affine`,
  `Papers.«arxiv-2603.17143».eq_laplace1DOp_of_subSol`,
  `Papers.«arxiv-2603.17143».apply_xBar_eq_laplace1DOp_of_subSol`,
  `Papers.«arxiv-2603.17143».laplace1DJump`,
  `Papers.«arxiv-2603.17143».laplace1DJump_eq_one_sub_div`,
  `Papers.«arxiv-2603.17143».laplace1DOp_eq_self_iff`,
  `Papers.«arxiv-2603.17143».exactSol_recovery_of_subSol_at_xBar`,
  `Papers.«arxiv-2603.17143».isLaplace1DGlobalSol_piecewise_of_subSol_at_xBar`.
- Section 3.1, finite-difference discretization on uniform subdomain grids (line 987):
  `Papers.«arxiv-2603.17143».IsDiscreteHarmonic1D`,
  `Papers.«arxiv-2603.17143».IsDiscreteHarmonic1D.eq_affine`,
  `Papers.«arxiv-2603.17143».discreteNeumannTrace_eq_laplace1DOp`,
  `Papers.«arxiv-2603.17143».discreteNeumannTrace_eq_laplace1DOp_twenty`.
-/

public section

namespace Papers.arxiv_2603_17143

/-! ### Private calculus helpers for second-order 1D harmonic functions -/

private lemma hasDerivAt_affine (c d x : ℝ) : HasDerivAt (fun y : ℝ ↦ c * y + d) c x := by
  have hc : HasDerivAt (fun y : ℝ ↦ c * y) c x := by simpa using (hasDerivAt_id x).const_mul c
  exact hc.add_const d

private lemma exists_affine_of_neg_deriv_deriv_eq_zero {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hcont : ContinuousOn u (Set.Icc a b)) (hdu : DifferentiableOn ℝ u (Set.Ioo a b))
    (hd2u : DifferentiableOn ℝ (deriv u) (Set.Ioo a b))
    (hode : ∀ x ∈ Set.Ioo a b, -deriv (deriv u) x = 0) :
    ∃ c d : ℝ, ∀ x ∈ Set.Icc a b, u x = c * x + d := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ x ∈ Set.Ioo a b, deriv u x = c :=
    IsOpen.exists_is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo hd2u
      (fun x hx ↦ neg_eq_zero.mp (hode x hx))
  let w : ℝ → ℝ := u - fun x : ℝ ↦ c * x
  have hw_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt w 0 x := fun x hx ↦ by
    have hux : HasDerivAt u c x := by
      rw [← hc x hx]; exact ((hdu x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
    have hcx : HasDerivAt (fun y : ℝ ↦ c * y) c x := by simpa using (hasDerivAt_id x).const_mul c
    simpa [w, sub_self] using hux.sub hcx
  obtain ⟨d, hd⟩ : ∃ d : ℝ, ∀ x ∈ Set.Ioo a b, w x = d :=
    IsOpen.exists_is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
      (fun x hx ↦ (hw_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hw_deriv x hx).deriv)
  have heq_Ioo : Set.EqOn u (fun x ↦ c * x + d) (Set.Ioo a b) := fun x hx ↦ by
    have hdx : u x - c * x = d := hd x hx; linarith
  have hg_cont : ContinuousOn (fun x : ℝ ↦ c * x + d) (Set.Icc a b) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn
  have heq_Icc : Set.EqOn u (fun x ↦ c * x + d) (Set.Icc a b) :=
    heq_Ioo.of_subset_closure hcont hg_cont Set.Ioo_subset_Icc_self (closure_Ioo hab.ne).symm.subset
  exact ⟨c, d, fun x hx ↦ heq_Icc hx⟩

private lemma neg_deriv_deriv_eq_zero_of_eqOn_affine {a b c d : ℝ} {u : ℝ → ℝ}
    (heq : ∀ x ∈ Set.Icc a b, u x = c * x + d) :
    ContinuousOn u (Set.Icc a b) ∧ DifferentiableOn ℝ u (Set.Ioo a b) ∧
      DifferentiableOn ℝ (deriv u) (Set.Ioo a b) ∧ ∀ x ∈ Set.Ioo a b, -deriv (deriv u) x = 0 := by
  have hg_cont : ContinuousOn (fun x : ℝ ↦ c * x + d) (Set.Icc a b) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn
  have hu_hasDeriv : ∀ x ∈ Set.Ioo a b, HasDerivAt u c x := fun x hx ↦
    (hasDerivAt_affine c d x).congr_of_eventuallyEq <|
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦
        heq y (Set.Ioo_subset_Icc_self hy)
  have hd2u_hasDeriv : ∀ x ∈ Set.Ioo a b, HasDerivAt (deriv u) 0 x := fun x hx ↦
    (hasDerivAt_const x c).congr_of_eventuallyEq <|
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ (hu_hasDeriv y hy).deriv
  refine ⟨hg_cont.congr fun x hx ↦ heq x hx,
    fun x hx ↦ (hu_hasDeriv x hx).differentiableAt.differentiableWithinAt,
    fun x hx ↦ (hd2u_hasDeriv x hx).differentiableAt.differentiableWithinAt, fun x hx ↦ ?_⟩
  rw [(hd2u_hasDeriv x hx).deriv, neg_zero]

/-! ### 1. Global One-Dimensional Laplace Boundary Value Problem -/

section GlobalLaplaceBVP

/-- Boundary value predicate for the global one-dimensional Laplace equation on $[0, 1]$:
$u$ is continuous on $[0, 1]$, twice differentiable on $(0, 1)$, satisfies $-u''(x) = 0$ for all
$x \in (0, 1)$, and satisfies the Dirichlet boundary conditions $u(0) = 0$ and $u(1) = 1$. -/
def IsLaplace1DGlobalSol (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Set.Icc 0 1) ∧ DifferentiableOn ℝ u (Set.Ioo 0 1) ∧
    DifferentiableOn ℝ (deriv u) (Set.Ioo 0 1) ∧
    (∀ x ∈ Set.Ioo 0 1, -deriv (deriv u) x = 0) ∧ u 0 = 0 ∧ u 1 = 1

@[simp, grind =]
lemma isLaplace1DGlobalSol_iff {u : ℝ → ℝ} :
    IsLaplace1DGlobalSol u ↔
      ContinuousOn u (Set.Icc 0 1) ∧ DifferentiableOn ℝ u (Set.Ioo 0 1) ∧
        DifferentiableOn ℝ (deriv u) (Set.Ioo 0 1) ∧
        (∀ x ∈ Set.Ioo 0 1, -deriv (deriv u) x = 0) ∧ u 0 = 0 ∧ u 1 = 1 :=
  Iff.rfl

/-- Exact analytical solution $u(x) = x$ of the global one-dimensional Laplace problem on
$[0, 1]$. -/
def laplace1DExactSol (x : ℝ) : ℝ := x

lemma laplace1DExactSol_def : laplace1DExactSol = fun x : ℝ ↦ x := by rfl

@[simp, grind =]
lemma laplace1DExactSol_apply (x : ℝ) : laplace1DExactSol x = x := by rfl

/-- Existence for the global 1D Laplace BVP: `laplace1DExactSol` satisfies
`IsLaplace1DGlobalSol`. -/
theorem isLaplace1DGlobalSol_laplace1DExactSol : IsLaplace1DGlobalSol laplace1DExactSol := by
  obtain ⟨hcont, hdu, hd2u, hode⟩ :=
    neg_deriv_deriv_eq_zero_of_eqOn_affine (a := 0) (b := 1) (c := 1) (d := 0)
      (u := laplace1DExactSol) (fun x _ ↦ by simp)
  exact ⟨hcont, hdu, hd2u, hode, rfl, rfl⟩

/-- Negative sanity check: the identically zero function is not a solution of the global 1D
Laplace BVP because it violates the inhomogeneous right boundary condition $u(1) = 1$. -/
lemma not_isLaplace1DGlobalSol_zero : ¬ IsLaplace1DGlobalSol 0 :=
  fun h ↦ zero_ne_one h.2.2.2.2.2

/-- Uniqueness for the global 1D Laplace BVP on $[0, 1]$: every function $u : \mathbb{R} \to
\mathbb{R}$ satisfying `IsLaplace1DGlobalSol u` satisfies $u(x) = x$ for all $x \in [0, 1]$. -/
theorem IsLaplace1DGlobalSol.eq_on_Icc {u : ℝ → ℝ} (hu : IsLaplace1DGlobalSol u) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, u x = x := by
  rcases hu with ⟨hcont, hdu, hd2u, hode, hu0, hu1⟩
  obtain ⟨c, d, hcd⟩ := exists_affine_of_neg_deriv_deriv_eq_zero zero_lt_one hcont hdu hd2u hode
  have hd0 : d = 0 := by have h0 := hcd 0 (Set.left_mem_Icc.mpr zero_le_one); linarith
  have hc1 : c = 1 := by have h1 := hcd 1 (Set.right_mem_Icc.mpr zero_le_one); linarith
  intro x hx; rw [hcd x hx, hc1, hd0, one_mul, add_zero]

/-- Complete characterization of global 1D Laplace solutions: $u$ satisfies `IsLaplace1DGlobalSol`
if and only if $u(x) = x$ for all $x \in [0, 1]$. -/
theorem isLaplace1DGlobalSol_iff_eq_on_Icc (u : ℝ → ℝ) :
    IsLaplace1DGlobalSol u ↔ ∀ x ∈ Set.Icc (0 : ℝ) 1, u x = x := by
  refine ⟨IsLaplace1DGlobalSol.eq_on_Icc, fun heq ↦ ?_⟩
  obtain ⟨hcont, hdu, hd2u, hode⟩ :=
    neg_deriv_deriv_eq_zero_of_eqOn_affine (a := 0) (b := 1) (c := 1) (d := 0) (u := u)
      (fun x hx ↦ by rw [heq x hx]; ring)
  exact ⟨hcont, hdu, hd2u, hode, heq 0 (Set.left_mem_Icc.mpr zero_le_one),
    heq 1 (Set.right_mem_Icc.mpr zero_le_one)⟩

end GlobalLaplaceBVP

/-! ### 2. Coupled Dirichlet–Neumann Subproblems, DtN/NtD Maps, and Interface Operator -/

section SubdomainProblemsAndInterfaceMap

/-- Boundary value predicate for the Dirichlet subproblem on $\Omega_1 = (0, \bar{x})$ with
interface datum $g \in \mathbb{R}$: $u_1$ is continuous on $[0, \bar{x}]$, twice differentiable on
$(0, \bar{x})$, satisfies $-u_1''(x) = 0$ on $(0, \bar{x})$, and satisfies $u_1(0) = 0$ and
$u_1(\bar{x}) = g$. -/
def IsLaplace1DDirichletSubSol (xBar g : ℝ) (u₁ : ℝ → ℝ) : Prop :=
  ContinuousOn u₁ (Set.Icc 0 xBar) ∧ DifferentiableOn ℝ u₁ (Set.Ioo 0 xBar) ∧
    DifferentiableOn ℝ (deriv u₁) (Set.Ioo 0 xBar) ∧
    (∀ x ∈ Set.Ioo 0 xBar, -deriv (deriv u₁) x = 0) ∧ u₁ 0 = 0 ∧ u₁ xBar = g

@[simp, grind =]
lemma isLaplace1DDirichletSubSol_iff {xBar g : ℝ} {u₁ : ℝ → ℝ} :
    IsLaplace1DDirichletSubSol xBar g u₁ ↔
      ContinuousOn u₁ (Set.Icc 0 xBar) ∧ DifferentiableOn ℝ u₁ (Set.Ioo 0 xBar) ∧
        DifferentiableOn ℝ (deriv u₁) (Set.Ioo 0 xBar) ∧
        (∀ x ∈ Set.Ioo 0 xBar, -deriv (deriv u₁) x = 0) ∧ u₁ 0 = 0 ∧ u₁ xBar = g :=
  Iff.rfl

/-- Boundary value predicate for the Neumann subproblem on $\Omega_2 = (\bar{x}, 1)$ with
interface coordinate derivative datum $\mathrm{flux} \in \mathbb{R}$: $u_2$ is continuous on
$[\bar{x}, 1]$, twice differentiable on $(\bar{x}, 1)$, has within-interval derivative
$\mathrm{flux}$ at $\bar{x}$, satisfies $-u_2''(x) = 0$ on $(\bar{x}, 1)$, and satisfies
$u_2(1) = 1$. -/
def IsLaplace1DNeumannSubSol (xBar flux : ℝ) (u₂ : ℝ → ℝ) : Prop :=
  ContinuousOn u₂ (Set.Icc xBar 1) ∧ DifferentiableOn ℝ u₂ (Set.Ioo xBar 1) ∧
    DifferentiableOn ℝ (deriv u₂) (Set.Ioo xBar 1) ∧
    HasDerivWithinAt u₂ flux (Set.Icc xBar 1) xBar ∧
    (∀ x ∈ Set.Ioo xBar 1, -deriv (deriv u₂) x = 0) ∧ u₂ 1 = 1

@[simp, grind =]
lemma isLaplace1DNeumannSubSol_iff {xBar flux : ℝ} {u₂ : ℝ → ℝ} :
    IsLaplace1DNeumannSubSol xBar flux u₂ ↔
      ContinuousOn u₂ (Set.Icc xBar 1) ∧ DifferentiableOn ℝ u₂ (Set.Ioo xBar 1) ∧
        DifferentiableOn ℝ (deriv u₂) (Set.Ioo xBar 1) ∧
        HasDerivWithinAt u₂ flux (Set.Icc xBar 1) xBar ∧
        (∀ x ∈ Set.Ioo xBar 1, -deriv (deriv u₂) x = 0) ∧ u₂ 1 = 1 :=
  Iff.rfl

/-- Closed-form solution $u_1(x) = (g / \bar{x}) x$ of the 1D Laplace Dirichlet subproblem on
$[0, \bar{x}]$. -/
noncomputable def laplace1DDirichletSol (xBar g x : ℝ) : ℝ := (g / xBar) * x

lemma laplace1DDirichletSol_def (xBar g : ℝ) :
    laplace1DDirichletSol xBar g = fun x : ℝ ↦ (g / xBar) * x := by rfl

@[simp, grind =]
lemma laplace1DDirichletSol_apply (xBar g x : ℝ) :
    laplace1DDirichletSol xBar g x = (g / xBar) * x := by rfl

/-- Closed-form solution $u_2(x) = 1 + \mathrm{flux} \cdot (x - 1)$ of the 1D Laplace Neumann
subproblem on $[\bar{x}, 1]$. -/
def laplace1DNeumannSol (flux x : ℝ) : ℝ := 1 + flux * (x - 1)

lemma laplace1DNeumannSol_def (flux : ℝ) :
    laplace1DNeumannSol flux = fun x : ℝ ↦ 1 + flux * (x - 1) := by rfl

@[simp, grind =]
lemma laplace1DNeumannSol_apply (flux x : ℝ) : laplace1DNeumannSol flux x = 1 + flux * (x - 1) :=
  by rfl

/-- Existence for the Dirichlet subproblem on $[0, \bar{x}]$ when $\bar{x} > 0$:
`laplace1DDirichletSol xBar g` satisfies `IsLaplace1DDirichletSubSol xBar g`. -/
theorem isLaplace1DDirichletSubSol_laplace1DDirichletSol {xBar : ℝ} (hxBar : 0 < xBar) (g : ℝ) :
    IsLaplace1DDirichletSubSol xBar g (laplace1DDirichletSol xBar g) := by
  obtain ⟨hcont, hdu, hd2u, hode⟩ :=
    neg_deriv_deriv_eq_zero_of_eqOn_affine (a := 0) (b := xBar) (c := g / xBar) (d := 0)
      (u := laplace1DDirichletSol xBar g) (fun x _ ↦ by simp)
  exact ⟨hcont, hdu, hd2u, hode, by simp, by simp [div_mul_cancel₀ g hxBar.ne']⟩

/-- ODE uniqueness for the Dirichlet subproblem on $[0, \bar{x}]$ when $\bar{x} > 0$: every
solution $u_1$ of `IsLaplace1DDirichletSubSol xBar g u₁` equals `(g / xBar) * x` throughout
$[0, \bar{x}]$. -/
theorem IsLaplace1DDirichletSubSol.eq_on_Icc {xBar g : ℝ} (hxBar : 0 < xBar) {u₁ : ℝ → ℝ}
    (hu₁ : IsLaplace1DDirichletSubSol xBar g u₁) :
    ∀ x ∈ Set.Icc 0 xBar, u₁ x = laplace1DDirichletSol xBar g x := by
  rcases hu₁ with ⟨hcont, hdu, hd2u, hode, hu0, huxBar⟩
  obtain ⟨c, d, hcd⟩ := exists_affine_of_neg_deriv_deriv_eq_zero hxBar hcont hdu hd2u hode
  have hd0 : d = 0 := by have h0 := hcd 0 (Set.left_mem_Icc.mpr hxBar.le); linarith
  have hc : c = g / xBar := by
    have hxB := hcd xBar (Set.right_mem_Icc.mpr hxBar.le)
    rw [huxBar, hd0, add_zero] at hxB; exact eq_div_of_mul_eq hxBar.ne' hxB.symm
  intro x hx; rw [hcd x hx, hc, hd0, add_zero, laplace1DDirichletSol_apply]

/-- Complete characterization of Dirichlet subproblem solutions on $[0, \bar{x}]$ for
$\bar{x} > 0$. -/
theorem isLaplace1DDirichletSubSol_iff_eq_on_Icc {xBar : ℝ} (hxBar : 0 < xBar) (g : ℝ)
    (u₁ : ℝ → ℝ) :
    IsLaplace1DDirichletSubSol xBar g u₁ ↔
      ∀ x ∈ Set.Icc 0 xBar, u₁ x = laplace1DDirichletSol xBar g x := by
  refine ⟨IsLaplace1DDirichletSubSol.eq_on_Icc hxBar, fun heq ↦ ?_⟩
  obtain ⟨hcont, hdu, hd2u, hode⟩ :=
    neg_deriv_deriv_eq_zero_of_eqOn_affine (a := 0) (b := xBar) (c := g / xBar) (d := 0) (u := u₁)
      (fun x hx ↦ by rw [heq x hx, laplace1DDirichletSol_apply, add_zero])
  refine ⟨hcont, hdu, hd2u, hode, ?_, ?_⟩
  · rw [heq 0 (Set.left_mem_Icc.mpr hxBar.le), laplace1DDirichletSol_apply, mul_zero]
  · rw [heq xBar (Set.right_mem_Icc.mpr hxBar.le), laplace1DDirichletSol_apply,
      div_mul_cancel₀ g hxBar.ne']

/-- Any solution $u_1$ of the Dirichlet subproblem on $[0, \bar{x}]$ ($\bar{x} > 0$) has left-hand
within-interval derivative $g / \bar{x}$ at the interface point $\bar{x}$. -/
theorem IsLaplace1DDirichletSubSol.hasDerivWithinAt_xBar {xBar g : ℝ} (hxBar : 0 < xBar)
    {u₁ : ℝ → ℝ} (hu₁ : IsLaplace1DDirichletSubSol xBar g u₁) :
    HasDerivWithinAt u₁ (g / xBar) (Set.Icc 0 xBar) xBar := by
  have hd : HasDerivAt (fun x : ℝ ↦ (g / xBar) * x) (g / xBar) xBar := by
    simpa using (hasDerivAt_id xBar).const_mul (g / xBar)
  exact hd.hasDerivWithinAt.congr (fun x hx ↦ hu₁.eq_on_Icc hxBar x hx)
    (hu₁.eq_on_Icc hxBar xBar (Set.right_mem_Icc.mpr hxBar.le))

/-- For $\bar{x} > 0$, `derivWithin u₁ (Set.Icc 0 xBar) xBar = g / xBar` for every solution $u_1$
of `IsLaplace1DDirichletSubSol xBar g u₁`. -/
theorem IsLaplace1DDirichletSubSol.derivWithin_xBar {xBar g : ℝ} (hxBar : 0 < xBar) {u₁ : ℝ → ℝ}
    (hu₁ : IsLaplace1DDirichletSubSol xBar g u₁) :
    derivWithin u₁ (Set.Icc 0 xBar) xBar = g / xBar :=
  (hu₁.hasDerivWithinAt_xBar hxBar).derivWithin
    (uniqueDiffOn_Icc hxBar xBar (Set.right_mem_Icc.mpr hxBar.le))

/-- Uniqueness of the interface flux for any solution $u_1$ of the Dirichlet subproblem on
$[0, \bar{x}]$ ($\bar{x} > 0$): if $u_1$ has derivative $\mathrm{flux}$ within $[0, \bar{x}]$ at
$\bar{x}$, then $\mathrm{flux} = g / \bar{x}$. -/
theorem IsLaplace1DDirichletSubSol.eq_div_of_hasDerivWithinAt {xBar g flux : ℝ} (hxBar : 0 < xBar)
    {u₁ : ℝ → ℝ} (hu₁ : IsLaplace1DDirichletSubSol xBar g u₁)
    (hflux : HasDerivWithinAt u₁ flux (Set.Icc 0 xBar) xBar) :
    flux = g / xBar := by
  have h1 := hflux.derivWithin (uniqueDiffOn_Icc hxBar xBar (Set.right_mem_Icc.mpr hxBar.le))
  rw [hu₁.derivWithin_xBar hxBar] at h1; exact h1.symm

/-- Existence for the Neumann subproblem on $[\bar{x}, 1]$: `laplace1DNeumannSol flux` satisfies
`IsLaplace1DNeumannSubSol xBar flux`. -/
theorem isLaplace1DNeumannSubSol_laplace1DNeumannSol (xBar flux : ℝ) :
    IsLaplace1DNeumannSubSol xBar flux (laplace1DNeumannSol flux) := by
  obtain ⟨hcont, hdu, hd2u, hode⟩ :=
    neg_deriv_deriv_eq_zero_of_eqOn_affine (a := xBar) (b := 1) (c := flux) (d := 1 - flux)
      (u := laplace1DNeumannSol flux) (fun x _ ↦ by simp [laplace1DNeumannSol_apply]; ring)
  have heq : laplace1DNeumannSol flux = fun y : ℝ ↦ flux * y + (1 - flux) := by
    ext y; simp [laplace1DNeumannSol_apply]; ring
  have hderiv : HasDerivAt (laplace1DNeumannSol flux) flux xBar :=
    heq ▸ hasDerivAt_affine flux (1 - flux) xBar
  exact ⟨hcont, hdu, hd2u, hderiv.hasDerivWithinAt, hode, by simp⟩

/-- ODE uniqueness for the Neumann subproblem on $[\bar{x}, 1]$ when $\bar{x} < 1$: every solution
$u_2$ of `IsLaplace1DNeumannSubSol xBar flux u₂` equals $1 + \mathrm{flux} \cdot (x - 1)$
throughout $[\bar{x}, 1]$. -/
theorem IsLaplace1DNeumannSubSol.eq_on_Icc {xBar flux : ℝ} (hxBar : xBar < 1) {u₂ : ℝ → ℝ}
    (hu₂ : IsLaplace1DNeumannSubSol xBar flux u₂) :
    ∀ x ∈ Set.Icc xBar 1, u₂ x = laplace1DNeumannSol flux x := by
  rcases hu₂ with ⟨hcont, hdu, hd2u, hbc, hode, hu1⟩
  obtain ⟨c, d, hcd⟩ := exists_affine_of_neg_deriv_deriv_eq_zero hxBar hcont hdu hd2u hode
  have hu₂_c : HasDerivWithinAt u₂ c (Set.Icc xBar 1) xBar :=
    (hasDerivAt_affine c d xBar).hasDerivWithinAt.congr (fun x hx ↦ hcd x hx)
      (hcd xBar (Set.left_mem_Icc.mpr hxBar.le))
  have hudiff := uniqueDiffOn_Icc hxBar xBar (Set.left_mem_Icc.mpr hxBar.le)
  have hc : c = flux := (hu₂_c.derivWithin hudiff).symm.trans (hbc.derivWithin hudiff)
  have hd_val : d = 1 - flux := by
    have h1 := hcd 1 (Set.right_mem_Icc.mpr hxBar.le); rw [hu1, hc, mul_one] at h1; linarith
  intro x hx; rw [hcd x hx, hc, hd_val, laplace1DNeumannSol_apply]; ring

/-- Complete characterization of Neumann subproblem solutions on $[\bar{x}, 1]$ for
$\bar{x} < 1$. -/
theorem isLaplace1DNeumannSubSol_iff_eq_on_Icc {xBar : ℝ} (hxBar : xBar < 1) (flux : ℝ)
    (u₂ : ℝ → ℝ) :
    IsLaplace1DNeumannSubSol xBar flux u₂ ↔
      ∀ x ∈ Set.Icc xBar 1, u₂ x = laplace1DNeumannSol flux x := by
  refine ⟨IsLaplace1DNeumannSubSol.eq_on_Icc hxBar, fun heq ↦ ?_⟩
  obtain ⟨hcont, hdu, hd2u, hode⟩ :=
    neg_deriv_deriv_eq_zero_of_eqOn_affine (a := xBar) (b := 1) (c := flux) (d := 1 - flux)
      (u := u₂) (fun x hx ↦ by rw [heq x hx, laplace1DNeumannSol_apply]; ring)
  have hsol := isLaplace1DNeumannSubSol_laplace1DNeumannSol xBar flux
  refine ⟨hcont, hdu, hd2u,
    hsol.2.2.2.1.congr (fun x hx ↦ heq x hx) (heq xBar (Set.left_mem_Icc.mpr hxBar.le)),
    hode, ?_⟩
  rw [heq 1 (Set.right_mem_Icc.mpr hxBar.le), laplace1DNeumannSol_apply, sub_self, mul_zero,
    add_zero]

/-- For $\bar{x} < 1$, `derivWithin u₂ (Set.Icc xBar 1) xBar = flux` for every solution $u_2$ of
`IsLaplace1DNeumannSubSol xBar flux u₂`. -/
theorem IsLaplace1DNeumannSubSol.derivWithin_xBar {xBar flux : ℝ} (hxBar : xBar < 1) {u₂ : ℝ → ℝ}
    (hu₂ : IsLaplace1DNeumannSubSol xBar flux u₂) :
    derivWithin u₂ (Set.Icc xBar 1) xBar = flux :=
  hu₂.2.2.2.1.derivWithin (uniqueDiffOn_Icc hxBar xBar (Set.left_mem_Icc.mpr hxBar.le))

/-- Explicit 1D Dirichlet-to-Neumann (DtN) operator $\Lambda(g) = g / \bar{x}$ on
$\Omega_1 = (0, \bar{x})$, mapping interface Dirichlet datum $g = u_1(\bar{x})$ to the outward
normal derivative $\Psi_1(u_1) = +u_1'(\bar{x}) = g / \bar{x}$ (with outward unit normal $+1$ at
$\bar{x}$). -/
noncomputable def laplace1DDtN (xBar g : ℝ) : ℝ := g / xBar

lemma laplace1DDtN_def (xBar : ℝ) : laplace1DDtN xBar = fun g : ℝ ↦ g / xBar := by rfl

@[simp, grind =]
lemma laplace1DDtN_apply (xBar g : ℝ) : laplace1DDtN xBar g = g / xBar := by rfl

/-- Outward normal derivative on $\Omega_1 = (0, \bar{x})$ equals `laplace1DDtN xBar g`: for
$\bar{x} > 0$, any solution $u_1$ of `IsLaplace1DDirichletSubSol xBar g u₁` satisfies
`derivWithin u₁ (Set.Icc 0 xBar) xBar = laplace1DDtN xBar g`. -/
theorem IsLaplace1DDirichletSubSol.derivWithin_xBar_eq_laplace1DDtN {xBar g : ℝ} (hxBar : 0 < xBar)
    {u₁ : ℝ → ℝ} (hu₁ : IsLaplace1DDirichletSubSol xBar g u₁) :
    derivWithin u₁ (Set.Icc 0 xBar) xBar = laplace1DDtN xBar g := by
  rw [hu₁.derivWithin_xBar hxBar, laplace1DDtN_apply]

/-- Explicit 1D Neumann-to-Dirichlet (NtD) operator $\Upsilon(\psi) = 1 + \psi (1 - \bar{x})$ on
$\Omega_2 = (\bar{x}, 1)$, mapping outward normal flux $\psi = \Psi_2(u_2) = -u_2'(\bar{x})$ (with
outward unit normal $-1$ at $\bar{x}$, so $u_2'(\bar{x}) = -\psi$) to the interface Dirichlet trace
$u_2(\bar{x}) = 1 - \psi (\bar{x} - 1) = 1 + \psi (1 - \bar{x})$. -/
def laplace1DNtD (xBar ψ : ℝ) : ℝ := 1 + ψ * (1 - xBar)

lemma laplace1DNtD_def (xBar : ℝ) : laplace1DNtD xBar = fun ψ : ℝ ↦ 1 + ψ * (1 - xBar) := by rfl

@[simp, grind =]
lemma laplace1DNtD_apply (xBar ψ : ℝ) : laplace1DNtD xBar ψ = 1 + ψ * (1 - xBar) := by rfl

/-- Outward-normal NtD trace characterization on $\Omega_2 = (\bar{x}, 1)$: for $\bar{x} < 1$, any
solution $u_2$ with outward normal flux $\Psi_2(u_2) = -u_2'(\bar{x}) = \psi$ (coordinate
derivative $-\psi$ at $\bar{x}$) satisfies $u_2(\bar{x}) = \mathrm{laplace1DNtD}(\bar{x}, \psi)$. -/
theorem IsLaplace1DNeumannSubSol.apply_xBar_eq_laplace1DNtD {xBar ψ : ℝ} (hxBar : xBar < 1)
    {u₂ : ℝ → ℝ} (hu₂ : IsLaplace1DNeumannSubSol xBar (-ψ) u₂) :
    u₂ xBar = laplace1DNtD xBar ψ := by
  rw [hu₂.eq_on_Icc hxBar xBar (Set.left_mem_Icc.mpr hxBar.le), laplace1DNeumannSol_apply,
    laplace1DNtD_apply]; ring

/-- Coordinate-derivative NtD trace characterization on $\Omega_2 = (\bar{x}, 1)$: for
$\bar{x} < 1$, any solution $u_2$ with coordinate derivative $u_2'(\bar{x}) = \mathrm{flux}$ (so
outward normal flux $-\mathrm{flux}$) satisfies
$u_2(\bar{x}) = \mathrm{laplace1DNtD}(\bar{x}, -\mathrm{flux})$. -/
theorem IsLaplace1DNeumannSubSol.apply_xBar_eq_laplace1DNtD_neg {xBar flux : ℝ} (hxBar : xBar < 1)
    {u₂ : ℝ → ℝ} (hu₂ : IsLaplace1DNeumannSubSol xBar flux u₂) :
    u₂ xBar = laplace1DNtD xBar (-flux) := by
  rw [hu₂.eq_on_Icc hxBar xBar (Set.left_mem_Icc.mpr hxBar.le), laplace1DNeumannSol_apply,
    laplace1DNtD_apply]; ring

/-- Composed Dirichlet-to-Neumann and Neumann-to-Dirichlet interface fixed-point operator
$T(g) = 1 - (g / \bar{x})(1 - \bar{x})$ for the two-subdomain 1D Laplace Schwarz iteration. -/
noncomputable def laplace1DOp (xBar g : ℝ) : ℝ := 1 - (g / xBar) * (1 - xBar)

lemma laplace1DOp_def (xBar : ℝ) :
    laplace1DOp xBar = fun g : ℝ ↦ 1 - (g / xBar) * (1 - xBar) := by rfl

@[simp, grind =]
lemma laplace1DOp_apply (xBar g : ℝ) : laplace1DOp xBar g = 1 - (g / xBar) * (1 - xBar) := by rfl

/-- Under normal-flux transmission $\Psi_2(u_2) = -\Psi_1(u_1)$ across $\bar{x}$ (meaning
$-u_2'(\bar{x}) = -u_1'(\bar{x})$, i.e. $u_2'(\bar{x}) = u_1'(\bar{x})$), composing the 1D NtD map
with the negated 1D DtN map recovers `laplace1DOp`:
$\Upsilon(-\Lambda(g)) = \mathrm{laplace1DOp}(\bar{x}, g)$. -/
theorem laplace1DNtD_neg_laplace1DDtN (xBar g : ℝ) :
    laplace1DNtD xBar (-laplace1DDtN xBar g) = laplace1DOp xBar g := by
  simp only [laplace1DNtD_apply, laplace1DDtN_apply, laplace1DOp_apply]; ring

/-- Function-level DtN/NtD factorization of `laplace1DOp xBar`. -/
theorem laplace1DOp_eq_comp_dtN_ntD (xBar : ℝ) :
    laplace1DOp xBar = fun g : ℝ ↦ laplace1DNtD xBar (-laplace1DDtN xBar g) := by
  ext g; exact (laplace1DNtD_neg_laplace1DDtN xBar g).symm

/-- Evaluating the closed-form Neumann solution at $x = \bar{x}$ with flux $g / \bar{x}$ yields
`laplace1DOp xBar g`. -/
lemma laplace1DNeumannSol_div_xBar (xBar g : ℝ) :
    laplace1DNeumannSol (g / xBar) xBar = laplace1DOp xBar g := by
  simp only [laplace1DNeumannSol_apply, laplace1DOp_apply]; ring

/-- Affine slope-intercept form $T(g) = (1 - 1 / \bar{x}) g + 1$ of `laplace1DOp` whenever
$\bar{x} \ne 0$. -/
theorem laplace1DOp_eq_affine {xBar : ℝ} (hxBar : xBar ≠ 0) (g : ℝ) :
    laplace1DOp xBar g = (1 - 1 / xBar) * g + 1 := by
  rw [laplace1DOp_apply]; field_simp [hxBar]; ring

/-- Coupled ODE derivation of the Schwarz interface operator: for $\bar{x} \in (0, 1)$, if $u_1$
solves the Dirichlet subproblem on $(0, \bar{x})$ with datum $g$, has within-interval derivative
$\mathrm{flux}$ at $\bar{x}$, and $u_2$ solves the Neumann subproblem on $(\bar{x}, 1)$ with
interface derivative $\mathrm{flux}$, then the interface trace $u_2(\bar{x})$ equals
`laplace1DOp xBar g`. -/
theorem eq_laplace1DOp_of_subSol {xBar g flux : ℝ} (hxBar : xBar ∈ Set.Ioo 0 1) {u₁ u₂ : ℝ → ℝ}
    (hu₁ : IsLaplace1DDirichletSubSol xBar g u₁)
    (hflux : HasDerivWithinAt u₁ flux (Set.Icc 0 xBar) xBar)
    (hu₂ : IsLaplace1DNeumannSubSol xBar flux u₂) :
    u₂ xBar = laplace1DOp xBar g := by
  have hflux_eq : flux = g / xBar := hu₁.eq_div_of_hasDerivWithinAt hxBar.1 hflux
  rw [hu₂.eq_on_Icc hxBar.2 xBar (Set.left_mem_Icc.mpr hxBar.2.le), hflux_eq,
    laplace1DNeumannSol_div_xBar]

/-- Coupled ODE interface trace formula in terms of `derivWithin`: for $\bar{x} \in (0, 1)$, any
Dirichlet sub-solution $u_1$ and Neumann sub-solution $u_2$ coupled by
$u_2'(\bar{x}) = u_1'(\bar{x})$ satisfy $u_2(\bar{x}) = \mathrm{laplace1DOp}(\bar{x}, g)$. -/
theorem apply_xBar_eq_laplace1DOp_of_subSol {xBar g : ℝ} (hxBar : xBar ∈ Set.Ioo 0 1)
    {u₁ u₂ : ℝ → ℝ} (hu₁ : IsLaplace1DDirichletSubSol xBar g u₁)
    (hu₂ : IsLaplace1DNeumannSubSol xBar (derivWithin u₁ (Set.Icc 0 xBar) xBar) u₂) :
    u₂ xBar = laplace1DOp xBar g := by
  rw [hu₁.derivWithin_xBar hxBar.1] at hu₂
  exact eq_laplace1DOp_of_subSol hxBar hu₁ (hu₁.hasDerivWithinAt_xBar hxBar.1) hu₂

/-- Interface residual jump $\mathcal{E}(g) = T(g) - g$ of the 1D Laplace Schwarz iteration. -/
noncomputable def laplace1DJump (xBar g : ℝ) : ℝ := laplace1DOp xBar g - g

lemma laplace1DJump_def (xBar : ℝ) :
    laplace1DJump xBar = fun g : ℝ ↦ laplace1DOp xBar g - g := by rfl

@[simp, grind =]
lemma laplace1DJump_apply (xBar g : ℝ) : laplace1DJump xBar g = laplace1DOp xBar g - g := by rfl

/-- Compatibility of `laplace1DJump` with `andersonResidual` for the fixed-point operator
`laplace1DOp xBar`. -/
lemma laplace1DJump_eq_andersonResidual (xBar g : ℝ) :
    laplace1DJump xBar g = andersonResidual (laplace1DOp xBar) g := by
  rw [andersonResidual_apply, laplace1DJump_apply]

/-- Closed-form interface residual jump $\mathcal{E}(g) = 1 - g / \bar{x}$ whenever
$\bar{x} \ne 0$. -/
theorem laplace1DJump_eq_one_sub_div {xBar : ℝ} (hxBar : xBar ≠ 0) (g : ℝ) :
    laplace1DJump xBar g = 1 - g / xBar := by
  rw [laplace1DJump_apply, laplace1DOp_eq_affine hxBar]; ring

/-- Whenever $\bar{x} \ne 0$, the interface point $g^\star = \bar{x}$ is a fixed point of
`laplace1DOp xBar`. -/
theorem laplace1DOp_fixedPt {xBar : ℝ} (hxBar : xBar ≠ 0) : laplace1DOp xBar xBar = xBar := by
  rw [laplace1DOp_apply, div_self hxBar]; ring

/-- Unique fixed-point characterization: for $\bar{x} \ne 0$, `laplace1DOp xBar g = g` if and only
if $g = \bar{x}$. -/
theorem laplace1DOp_eq_self_iff {xBar : ℝ} (hxBar : xBar ≠ 0) {g : ℝ} :
    laplace1DOp xBar g = g ↔ g = xBar := by
  rw [← sub_eq_zero, ← laplace1DJump_apply, laplace1DJump_eq_one_sub_div hxBar, sub_eq_zero,
    eq_comm, div_eq_one_iff_eq hxBar]

/-- Vanishing of the interface jump: for $\bar{x} \ne 0$, `laplace1DJump xBar g = 0` if and only
if $g = \bar{x}$. -/
theorem laplace1DJump_eq_zero_iff {xBar : ℝ} (hxBar : xBar ≠ 0) {g : ℝ} :
    laplace1DJump xBar g = 0 ↔ g = xBar := by
  rw [laplace1DJump_apply, sub_eq_zero, laplace1DOp_eq_self_iff hxBar]

/-- Exact global solution recovery at the fixed point $g^\star = \bar{x} \in (0, 1)$: any coupled
subdomain solutions $(u_1, u_2)$ with interface datum $g = \bar{x}$ coincide with the exact global
solution $u(x) = x$ on $[0, \bar{x}]$ and $[\bar{x}, 1]$ respectively. -/
theorem exactSol_recovery_of_subSol_at_xBar {xBar : ℝ} (hxBar : xBar ∈ Set.Ioo 0 1)
    {u₁ u₂ : ℝ → ℝ} (hu₁ : IsLaplace1DDirichletSubSol xBar xBar u₁)
    (hu₂ : IsLaplace1DNeumannSubSol xBar (derivWithin u₁ (Set.Icc 0 xBar) xBar) u₂) :
    (∀ x ∈ Set.Icc 0 xBar, u₁ x = laplace1DExactSol x) ∧
      ∀ x ∈ Set.Icc xBar 1, u₂ x = laplace1DExactSol x := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hu₁.eq_on_Icc hxBar.1 x hx, laplace1DDirichletSol_apply, div_self hxBar.1.ne', one_mul,
      laplace1DExactSol_apply]
  · rw [hu₁.derivWithin_xBar hxBar.1, div_self hxBar.1.ne'] at hu₂
    rw [hu₂.eq_on_Icc hxBar.2 x hx, laplace1DNeumannSol_apply, one_mul, laplace1DExactSol_apply]
    ring

/-- Gluing any coupled subdomain solutions $(u_1, u_2)$ at the fixed point $g^\star = \bar{x} \in
(0, 1)$ produces a global solution of `IsLaplace1DGlobalSol` on $[0, 1]$. -/
theorem isLaplace1DGlobalSol_piecewise_of_subSol_at_xBar {xBar : ℝ} (hxBar : xBar ∈ Set.Ioo 0 1)
    {u₁ u₂ : ℝ → ℝ} (hu₁ : IsLaplace1DDirichletSubSol xBar xBar u₁)
    (hu₂ : IsLaplace1DNeumannSubSol xBar (derivWithin u₁ (Set.Icc 0 xBar) xBar) u₂) :
    IsLaplace1DGlobalSol (fun x ↦ if x ≤ xBar then u₁ x else u₂ x) := by
  obtain ⟨h1, h2⟩ := exactSol_recovery_of_subSol_at_xBar hxBar hu₁ hu₂
  rw [isLaplace1DGlobalSol_iff_eq_on_Icc]; intro x hx; split_ifs with hle
  · exact h1 x ⟨hx.1, hle⟩
  · exact h2 x ⟨le_of_not_ge hle, hx.2⟩

end SubdomainProblemsAndInterfaceMap

/-! ### 3. Discrete Finite-Difference Harmonicity and Exact Interface Consistency -/

section DiscreteConsistency

/-- Discrete 1D harmonicity on a uniform grid of $N$ subintervals: all interior second central
differences vanish, $-(U(j + 1) - 2 U(j) + U(j - 1)) = 0$ for $1 \le j < N$. -/
def IsDiscreteHarmonic1D (N : ℕ) (U : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j < N → -(U (j + 1) - 2 * U j + U (j - 1)) = 0

@[simp, grind =]
lemma isDiscreteHarmonic1D_iff {N : ℕ} {U : ℕ → ℝ} :
    IsDiscreteHarmonic1D N U ↔
      ∀ j : ℕ, 1 ≤ j → j < N → -(U (j + 1) - 2 * U j + U (j - 1)) = 0 :=
  Iff.rfl

/-- Every affine grid function $U(j) = c j + d$ satisfies `IsDiscreteHarmonic1D N` for all
$N \in \mathbb{N}$. -/
lemma isDiscreteHarmonic1D_affine (N : ℕ) (c d : ℝ) :
    IsDiscreteHarmonic1D N (fun j : ℕ ↦ c * (j : ℝ) + d) := by
  intro j hj _
  have hsub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj, Nat.cast_one]
  push_cast; rw [hsub]; ring

private lemma IsDiscreteHarmonic1D.sub_succ_eq {N : ℕ} {U : ℕ → ℝ} (hU : IsDiscreteHarmonic1D N U) :
    ∀ j : ℕ, j < N → U (j + 1) - U j = U 1 - U 0
  | 0, _ => rfl
  | j + 1, hj => by
    have hstep := hU (j + 1) (Nat.le_add_left 1 j) hj
    have hind := hU.sub_succ_eq j (Nat.lt_of_succ_lt hj)
    rw [Nat.add_sub_cancel j 1] at hstep; linarith

private lemma IsDiscreteHarmonic1D.apply_eq_add_mul {N : ℕ} {U : ℕ → ℝ}
    (hU : IsDiscreteHarmonic1D N U) :
    ∀ j : ℕ, j ≤ N → U j = U 0 + (j : ℝ) * (U 1 - U 0)
  | 0, _ => by simp
  | j + 1, hj => by
    have hdiff := hU.sub_succ_eq j (Nat.lt_of_succ_le hj)
    have hind := hU.apply_eq_add_mul j (Nat.le_of_succ_le hj)
    push_cast; linarith

/-- Every discrete harmonic grid function on $N \ge 1$ uniform subintervals is affine:
$U(j) = U(0) + (j / N) (U(N) - U(0))$ for all $0 \le j \le N$. -/
theorem IsDiscreteHarmonic1D.eq_affine {N : ℕ} (hN : 1 ≤ N) {U : ℕ → ℝ}
    (hU : IsDiscreteHarmonic1D N U) {j : ℕ} (hj : j ≤ N) :
    U j = U 0 + ((j : ℝ) / (N : ℝ)) * (U N - U 0) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
  have hj_lin := hU.apply_eq_add_mul j hj
  have hN_lin := hU.apply_eq_add_mul N le_rfl
  have hsl : U 1 - U 0 = (U N - U 0) / (N : ℝ) := eq_div_of_mul_eq hN_ne (by linarith)
  rw [hj_lin, hsl]; ring

/-- Complete characterization of discrete harmonic grid functions on $N \ge 1$ uniform
subintervals. -/
theorem isDiscreteHarmonic1D_iff_eq_affine {N : ℕ} (hN : 1 ≤ N) (U : ℕ → ℝ) :
    IsDiscreteHarmonic1D N U ↔
      ∀ j : ℕ, j ≤ N → U j = U 0 + ((j : ℝ) / (N : ℝ)) * (U N - U 0) := by
  refine ⟨fun hU j hj ↦ hU.eq_affine hN hj, fun haff j hj₁ hj₂ ↦ ?_⟩
  have hsub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj₁, Nat.cast_one]
  rw [haff (j - 1) ((Nat.sub_le j 1).trans hj₂.le), haff j hj₂.le, haff (j + 1) hj₂, hsub]
  push_cast; ring

/-- Exact discrete consistency of the finite-difference Dirichlet–Neumann Schwarz step: for any
subdomain grid sizes $N_1, N_2 \ge 1$, if $U_1$ is discrete harmonic on $[0, \bar{x}]$ with
$U_1(0) = 0$ and $U_1(N_1) = g$, and $U_2$ is discrete harmonic on $[\bar{x}, 1]$ with
$U_2(N_2) = 1$ and finite-difference flux matching
$(U_2(1) - U_2(0)) / ((1 - \bar{x}) / N_2) = (U_1(N_1) - U_1(N_1 - 1)) / (\bar{x} / N_1)$, then
the discrete interface trace $U_2(0)$ coincides identically with `laplace1DOp xBar g`. -/
theorem discreteNeumannTrace_eq_laplace1DOp {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    {xBar g : ℝ} (hxBar : xBar ∈ Set.Ioo 0 1) {U₁ U₂ : ℕ → ℝ}
    (hU₁ : IsDiscreteHarmonic1D N₁ U₁) (hU₁_zero : U₁ 0 = 0) (hU₁_end : U₁ N₁ = g)
    (hU₂ : IsDiscreteHarmonic1D N₂ U₂) (hU₂_end : U₂ N₂ = 1)
    (hflux : (U₂ 1 - U₂ 0) / ((1 - xBar) / (N₂ : ℝ)) =
      (U₁ N₁ - U₁ (N₁ - 1)) / (xBar / (N₁ : ℝ))) :
    U₂ 0 = laplace1DOp xBar g := by
  have hN₁_ne : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN₁)
  have hN₂_ne : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN₂)
  have hxBar_ne : xBar ≠ 0 := hxBar.1.ne'
  have hh₂_ne : (1 - xBar) / (N₂ : ℝ) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hxBar.2.ne') hN₂_ne
  have hU₁_prev : U₁ (N₁ - 1) = (((N₁ - 1 : ℕ) : ℝ) / (N₁ : ℝ)) * g := by
    rw [hU₁.eq_affine hN₁ (Nat.sub_le N₁ 1), hU₁_zero, hU₁_end, zero_add, sub_zero]
  have hcast_sub : ((N₁ - 1 : ℕ) : ℝ) = (N₁ : ℝ) - 1 := by rw [Nat.cast_sub hN₁, Nat.cast_one]
  have hdiff₁ : U₁ N₁ - U₁ (N₁ - 1) = g / (N₁ : ℝ) := by
    rw [hU₁_end, hU₁_prev, hcast_sub]; field_simp [hN₁_ne]; ring
  have hflux_val : (U₁ N₁ - U₁ (N₁ - 1)) / (xBar / (N₁ : ℝ)) = g / xBar := by
    rw [hdiff₁]; field_simp [hN₁_ne, hxBar_ne]
  have hU₂_one : U₂ 1 - U₂ 0 = (g / xBar) * ((1 - xBar) / (N₂ : ℝ)) := by
    rw [hflux_val] at hflux; exact (div_eq_iff hh₂_ne).mp hflux
  have hU₂_N₂ : U₂ N₂ = U₂ 0 + (N₂ : ℝ) * (U₂ 1 - U₂ 0) := hU₂.apply_eq_add_mul N₂ le_rfl
  rw [hU₂_end, hU₂_one] at hU₂_N₂
  have hcancel : (N₂ : ℝ) * (g / xBar * ((1 - xBar) / (N₂ : ℝ))) = (g / xBar) * (1 - xBar) := by
    field_simp [hN₂_ne]
  rw [hcancel] at hU₂_N₂; rw [laplace1DOp_apply]; linarith

/-- Specialization of `discreteNeumannTrace_eq_laplace1DOp` to uniform grids of size
$N_1 = N_2 = 20$ in each subdomain. -/
theorem discreteNeumannTrace_eq_laplace1DOp_twenty {xBar g : ℝ} (hxBar : xBar ∈ Set.Ioo 0 1)
    {U₁ U₂ : ℕ → ℝ} (hU₁ : IsDiscreteHarmonic1D 20 U₁) (hU₁_zero : U₁ 0 = 0)
    (hU₁_end : U₁ 20 = g) (hU₂ : IsDiscreteHarmonic1D 20 U₂) (hU₂_end : U₂ 20 = 1)
    (hflux : (U₂ 1 - U₂ 0) / ((1 - xBar) / (20 : ℝ)) =
      (U₁ 20 - U₁ 19) / (xBar / (20 : ℝ))) :
    U₂ 0 = laplace1DOp xBar g :=
  discreteNeumannTrace_eq_laplace1DOp (by omega) (by omega) hxBar hU₁ hU₁_zero hU₁_end hU₂
    hU₂_end hflux

/-- Joint satisfiability witness for the coupled discrete Dirichlet–Neumann finite-difference
subproblems on arbitrary uniform grids $N_1, N_2 \ge 1$ and interface $\bar{x} \in (0, 1)$. -/
theorem exists_discreteSubSol_eq_laplace1DOp {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    {xBar : ℝ} (hxBar : xBar ∈ Set.Ioo 0 1) (g : ℝ) :
    ∃ U₁ U₂ : ℕ → ℝ,
      IsDiscreteHarmonic1D N₁ U₁ ∧ U₁ 0 = 0 ∧ U₁ N₁ = g ∧
      IsDiscreteHarmonic1D N₂ U₂ ∧ U₂ N₂ = 1 ∧
      (U₂ 1 - U₂ 0) / ((1 - xBar) / (N₂ : ℝ)) =
        (U₁ N₁ - U₁ (N₁ - 1)) / (xBar / (N₁ : ℝ)) ∧
      U₂ 0 = laplace1DOp xBar g := by
  have hN₁_ne : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN₁)
  have hN₂_ne : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN₂)
  have hxBar_ne : xBar ≠ 0 := hxBar.1.ne'
  have h1mxBar_ne : 1 - xBar ≠ 0 := sub_ne_zero.mpr hxBar.2.ne'
  let U₁ : ℕ → ℝ := fun j ↦ (g / (N₁ : ℝ)) * (j : ℝ) + 0
  let U₂ : ℕ → ℝ :=
    fun j ↦ ((g / xBar) * ((1 - xBar) / (N₂ : ℝ))) * (j : ℝ) + laplace1DOp xBar g
  have hU₁ : IsDiscreteHarmonic1D N₁ U₁ := isDiscreteHarmonic1D_affine N₁ _ 0
  have hU₂ : IsDiscreteHarmonic1D N₂ U₂ := isDiscreteHarmonic1D_affine N₂ _ _
  have hU₁_zero : U₁ 0 = 0 := by simp [U₁]
  have hU₁_end : U₁ N₁ = g := by simp [U₁, div_mul_cancel₀ g hN₁_ne]
  have hU₂_end : U₂ N₂ = 1 := by simp only [U₂, laplace1DOp_apply]; field_simp [hN₂_ne]; ring
  have hcast_sub : ((N₁ - 1 : ℕ) : ℝ) = (N₁ : ℝ) - 1 := by rw [Nat.cast_sub hN₁, Nat.cast_one]
  have hflux : (U₂ 1 - U₂ 0) / ((1 - xBar) / (N₂ : ℝ)) =
      (U₁ N₁ - U₁ (N₁ - 1)) / (xBar / (N₁ : ℝ)) := by
    simp only [U₁, U₂, hcast_sub, Nat.cast_one, Nat.cast_zero, add_zero]
    field_simp [hN₁_ne, hN₂_ne, hxBar_ne, h1mxBar_ne]; ring
  exact ⟨U₁, U₂, hU₁, hU₁_zero, hU₁_end, hU₂, hU₂_end, hflux,
    discreteNeumannTrace_eq_laplace1DOp hN₁ hN₂ hxBar hU₁ hU₁_zero hU₁_end hU₂ hU₂_end hflux⟩

end DiscreteConsistency

end Papers.arxiv_2603_17143
