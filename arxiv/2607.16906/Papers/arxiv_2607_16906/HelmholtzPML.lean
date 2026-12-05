module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanfei Xiang, "Neural operator
   preconditioning from mixed dataset for the Helmholtz equations: Application to transcranial
   ultrasound", arXiv:2607.16906, https://arxiv.org/abs/2607.16906. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# 2D Helmholtz Equation, PML Truncation, and Fourier Spectral Discretization

Formalization of Section 2.1 (`eq:helmholtz`, `eq:pml`, `eq:discrePDEs`, `tikz/fig_pml.tex`,
and Table `tab:helm_model_parameters`) of Yanfei Xiang,
*Neural operator preconditioning from mixed dataset for the Helmholtz equations: Application to
transcranial ultrasound* (`arXiv:2607.16906`).

## Main declarations

* Domain and PML geometry: `rectDomain`, `innerDomain`, `pmlRegion`, subset/disjointness/union
  and reflection-symmetry lemmas, plus Table `tab:helm_model_parameters` dimensions.
* PML damping profile: `pmlDamping1D`, `pmlDamping2D`, `pmlDampingMax2D`, `pmlDampingRaw1D`,
  nonnegativity, evenness, inner-domain vanishing, upper bounds, continuity, and the counterexample
  `pmlDampingRaw1D_paper_params_exceeds_sigmaMax` documenting the missing absolute value in
  `eq:pml`.
* Continuous 2D Helmholtz problem: `wavenumber`, `wavenumberUnit`, `helmholtzOp`,
  `SatisfiesSommerfeld2D`, `IsHelmholtzSolution2D`, linearity, zero solution, and a smooth
  radiating non-zero witness.
* Fourier spectral discretization: `centeredFreq`, `spectralLaplacianSymbol`, `spectralLaplacian2D`,
  `spectralLaplacian2DFlat`, `discreteHelmholtzMatrix`, `discreteHelmholtzPMLMatrix`,
  `gridPoint2D`, `sampledPMLDamping`, BCCB structure, Hermiticity and negative semidefiniteness
  of the spectral Laplacian, zero-mode annihilation, complex symmetry of the discrete Helmholtz
  matrices, and `N = 2` non-vacuity witnesses.

## Source correspondence

`headct.tex`, Section 2.1 and
`tikz/fig_pml.tex`:
* `\label{eq:helmholtz}`: `wavenumber`, `wavenumberUnit`, `helmholtzOp`, `SatisfiesSommerfeld2D`,
  `IsHelmholtzSolution2D`.
* `tikz/fig_pml.tex`: `rectDomain`, `innerDomain`, `pmlRegion`.
* `\label{eq:pml}`: `pmlDamping1D`, `pmlDamping2D`, `pmlDampingMax2D`, `pmlDampingRaw1D`,
  `pmlDampingRaw1D_paper_params_exceeds_sigmaMax`.
* `\label{eq:discrePDEs}` & `\label{tab:helm_model_parameters}`: `centeredFreq`,
  `spectralLaplacianSymbol`, `spectralLaplacian2D`, `spectralLaplacian2DFlat`,
  `discreteHelmholtzMatrix`, `discreteHelmholtzPMLMatrix`, `paper_grid_dof_identities`.

## Formalization Notes

In `eq:pml`, the raw expression `σ_max * (x - L_inner)^2 / ℓ^2` omits coordinatewise absolute
values (`|x_i| - L_inner`). At `L = 20`, `ℓ = 4`, `σ_max = 2` (`tab:helm_model_parameters`),
evaluating at `t = -20` yields `162 > 2 = σ_max` (`pmlDampingRaw1D_paper_params_exceeds_sigmaMax`).
The repaired symmetric profiles `pmlDamping1D` and `pmlDamping2D` vanish on `innerDomain` and are
continuous and bounded by `σ_max` per coordinate on `rectDomain`.
-/

public section

open Filter Laplacian Matrix
open scoped BigOperators ComplexOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2607_16906

/-! ### 1. Truncated Domain and PML Geometry -/

section PMLGeometry

/-- The truncated computational square domain $[-L, L]^2 \subset \mathbb{R}^2$. -/
def rectDomain (L : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, |x i| ≤ L}

theorem rectDomain_def (L : ℝ) :
    rectDomain L = {x | ∀ i : Fin 2, |x i| ≤ L} := by rfl

@[simp, grind =] theorem mem_rectDomain_iff (L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ rectDomain L ↔ ∀ i : Fin 2, |x i| ≤ L := by rfl

/-- The inner physical square domain $[-(L - \ell), L - \ell]^2 \subset \mathbb{R}^2$. -/
def innerDomain (L ℓ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, |x i| ≤ L - ℓ}

theorem innerDomain_def (L ℓ : ℝ) :
    innerDomain L ℓ = {x | ∀ i : Fin 2, |x i| ≤ L - ℓ} := by rfl

@[simp, grind =] theorem mem_innerDomain_iff (L ℓ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ innerDomain L ℓ ↔ ∀ i : Fin 2, |x i| ≤ L - ℓ := by rfl

/-- The outer perfectly matched layer (PML) region $\Omega_{\mathrm{pml}} = \Omega \setminus
\Omega_{\mathrm{inner}}$. -/
def pmlRegion (L ℓ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  rectDomain L \ innerDomain L ℓ

theorem pmlRegion_def (L ℓ : ℝ) :
    pmlRegion L ℓ = rectDomain L \ innerDomain L ℓ := by rfl

@[simp, grind =] theorem mem_pmlRegion_iff (L ℓ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ pmlRegion L ℓ ↔ x ∈ rectDomain L ∧ x ∉ innerDomain L ℓ := by rfl

/-- For $\ell \ge 0$, the inner domain is contained in the full computational square. -/
theorem innerDomain_subset_rectDomain {L ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    innerDomain L ℓ ⊆ rectDomain L := fun _ hx i ↦ le_trans (hx i) (sub_le_self L hℓ)

/-- The inner physical domain and the PML absorbing layer are disjoint. -/
theorem disjoint_innerDomain_pmlRegion (L ℓ : ℝ) :
    Disjoint (innerDomain L ℓ) (pmlRegion L ℓ) :=
  disjoint_sdiff_self_right

/-- For $\ell \ge 0$, the inner domain and PML layer partition the computational square. -/
theorem innerDomain_union_pmlRegion {L ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    innerDomain L ℓ ∪ pmlRegion L ℓ = rectDomain L :=
  Set.union_sdiff_cancel (innerDomain_subset_rectDomain hℓ)

/-- Reflection invariance of `rectDomain`: if $x \in \Omega$ then $-x \in \Omega$. -/
theorem neg_mem_rectDomain {L : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ rectDomain L) :
    -x ∈ rectDomain L := fun i ↦ by simpa [abs_neg] using hx i

/-- Reflection invariance of `innerDomain`: if $x \in \Omega_{\mathrm{inner}}$ then
$-x \in \Omega_{\mathrm{inner}}$. -/
theorem neg_mem_innerDomain {L ℓ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ innerDomain L ℓ) : -x ∈ innerDomain L ℓ := fun i ↦ by
  simpa [abs_neg] using hx i

/-- Reflection invariance of `pmlRegion`: if $x \in \Omega_{\mathrm{pml}}$ then
$-x \in \Omega_{\mathrm{pml}}$. -/
theorem neg_mem_pmlRegion {L ℓ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ pmlRegion L ℓ) : -x ∈ pmlRegion L ℓ :=
  ⟨neg_mem_rectDomain hx.1, fun hneg ↦ hx.2 (by simpa using neg_mem_innerDomain hneg)⟩

/-- Non-emptiness of `rectDomain` when $0 \le L$. -/
theorem zero_mem_rectDomain {L : ℝ} (hL : 0 ≤ L) : (0 : EuclideanSpace ℝ (Fin 2)) ∈ rectDomain L :=
  fun _ ↦ by simp [hL]

/-- Non-emptiness of `innerDomain` when $\ell \le L$. -/
theorem zero_mem_innerDomain {L ℓ : ℝ} (hℓL : ℓ ≤ L) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ innerDomain L ℓ :=
  fun _ ↦ by simpa [sub_nonneg] using hℓL

/-- Boundary strip point lying in `pmlRegion` when $0 < \ell \le L$. -/
theorem boundary_mem_pmlRegion {L ℓ : ℝ} (hℓ : 0 < ℓ) (hℓL : ℓ ≤ L) :
    !₂[L, 0] ∈ pmlRegion L ℓ := by
  have hL : 0 ≤ L := le_trans hℓ.le hℓL
  refine ⟨fun i ↦ ?_, fun hinner ↦ ?_⟩
  · fin_cases i <;> simp [abs_of_nonneg hL, hL]
  · have h0 := hinner 0
    simp [abs_of_nonneg hL] at h0
    linarith

/-- Concrete non-emptiness and side-length checks for the default PML geometry
$(L, \ell) = (20, 4)$, so $L - \ell = 16$, total side length $2L = 40$, and inner side length
$2(L - \ell) = 32$. -/
theorem paper_pml_geometry_nonempty :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ innerDomain 20 4 ∧
      !₂[(20 : ℝ), 0] ∈ pmlRegion 20 4 ∧
      !₂[(-20 : ℝ), 0] ∈ pmlRegion 20 4 ∧
      (20 : ℝ) - 4 = 16 ∧
      (2 : ℝ) * 20 = 40 ∧
      (2 : ℝ) * (20 - 4) = 32 := by
  refine ⟨zero_mem_innerDomain (by norm_num), boundary_mem_pmlRegion (by norm_num) (by norm_num),
    ?_, by norm_num, by norm_num, by norm_num⟩
  simp

end PMLGeometry

/-! ### 2. PML Damping Function and Source Discrepancy -/

section PMLDamping

/-- Symmetric 1D quadratic PML damping profile with inner threshold $L - \ell$ and thickness
$\ell$: vanishes for $|t| \le L - \ell$ and equals $\sigma_{\max} ((|t| - (L - \ell)) / \ell)^2$
otherwise. -/
noncomputable def pmlDamping1D (L ℓ σ_max t : ℝ) : ℝ :=
  if |t| ≤ L - ℓ then 0 else σ_max * ((|t| - (L - ℓ)) / ℓ) ^ 2

theorem pmlDamping1D_def (L ℓ σ_max t : ℝ) :
    pmlDamping1D L ℓ σ_max t =
      if |t| ≤ L - ℓ then 0 else σ_max * ((|t| - (L - ℓ)) / ℓ) ^ 2 := by rfl

@[simp, grind =] theorem pmlDamping1D_neg (L ℓ σ_max t : ℝ) :
    pmlDamping1D L ℓ σ_max (-t) = pmlDamping1D L ℓ σ_max t := by
  simp only [pmlDamping1D, abs_neg]

/-- Inside `[- (L - ℓ), L - ℓ]`, the 1D symmetric PML damping profile vanishes. -/
theorem pmlDamping1D_eq_zero_of_abs_le {L ℓ σ_max t : ℝ} (ht : |t| ≤ L - ℓ) :
    pmlDamping1D L ℓ σ_max t = 0 := by
  simp [pmlDamping1D, ht]

/-- `pmlDamping1D` is nonnegative everywhere whenever `0 ≤ σ_max`. -/
theorem pmlDamping1D_nonneg {L ℓ σ_max t : ℝ} (hσ : 0 ≤ σ_max) :
    0 ≤ pmlDamping1D L ℓ σ_max t := by
  rw [pmlDamping1D]
  split_ifs
  · exact le_rfl
  · positivity

/-- On `[-L, L]`, `pmlDamping1D` is bounded above by `σ_max` whenever `0 < ℓ` and `0 ≤ σ_max`. -/
theorem pmlDamping1D_le {L ℓ σ_max t : ℝ} (hℓ : 0 < ℓ) (hσ : 0 ≤ σ_max) (ht : |t| ≤ L) :
    pmlDamping1D L ℓ σ_max t ≤ σ_max := by
  rw [pmlDamping1D]
  split_ifs with h
  · exact hσ
  · have hpos : 0 ≤ |t| - (L - ℓ) := by linarith
    have hle : |t| - (L - ℓ) ≤ ℓ := by linarith
    have hratio_nonneg : 0 ≤ (|t| - (L - ℓ)) / ℓ := div_nonneg hpos hℓ.le
    have hratio_le : (|t| - (L - ℓ)) / ℓ ≤ 1 := (div_le_one hℓ).mpr hle
    have hsq_le : ((|t| - (L - ℓ)) / ℓ) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg ((|t| - (L - ℓ)) / ℓ - 1)]
    calc
      σ_max * ((|t| - (L - ℓ)) / ℓ) ^ 2 ≤ σ_max * 1 :=
        mul_le_mul_of_nonneg_left hsq_le hσ
      _ = σ_max := mul_one σ_max

/-- Continuity of the 1D symmetric PML damping profile `pmlDamping1D` on $\mathbb{R}$. -/
theorem continuous_pmlDamping1D (L ℓ σ_max : ℝ) :
    Continuous (pmlDamping1D L ℓ σ_max) := by
  refine Continuous.if_le continuous_const ?_ continuous_abs continuous_const fun t ht ↦ ?_
  · exact continuous_const.mul (((continuous_abs.sub continuous_const).div_const ℓ).pow 2)
  · simp [ht]

/-- Additive 2D PML damping function $\sigma_{\mathrm{add}}(x) = \sigma_1(x_0) + \sigma_1(x_1)$. -/
noncomputable def pmlDamping2D (L ℓ σ_max : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  pmlDamping1D L ℓ σ_max (x 0) + pmlDamping1D L ℓ σ_max (x 1)

theorem pmlDamping2D_def (L ℓ σ_max : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pmlDamping2D L ℓ σ_max x =
      pmlDamping1D L ℓ σ_max (x 0) + pmlDamping1D L ℓ σ_max (x 1) := by rfl

/-- Max-coordinate 2D PML damping function
$\sigma_{\infty}(x) = \sigma_1(\max(|x_0|, |x_1|))$. -/
noncomputable def pmlDampingMax2D (L ℓ σ_max : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  pmlDamping1D L ℓ σ_max (max |x 0| |x 1|)

theorem pmlDampingMax2D_def (L ℓ σ_max : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pmlDampingMax2D L ℓ σ_max x = pmlDamping1D L ℓ σ_max (max |x 0| |x 1|) := by rfl

/-- `pmlDamping2D` vanishes identically on `innerDomain L ℓ`. -/
theorem pmlDamping2D_eq_zero_of_mem_innerDomain {L ℓ σ_max : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ innerDomain L ℓ) :
    pmlDamping2D L ℓ σ_max x = 0 := by
  rw [pmlDamping2D, pmlDamping1D_eq_zero_of_abs_le (hx 0),
    pmlDamping1D_eq_zero_of_abs_le (hx 1), add_zero]

/-- `pmlDampingMax2D` vanishes identically on `innerDomain L ℓ`. -/
theorem pmlDampingMax2D_eq_zero_of_mem_innerDomain {L ℓ σ_max : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ innerDomain L ℓ) :
    pmlDampingMax2D L ℓ σ_max x = 0 := by
  rw [pmlDampingMax2D]
  apply pmlDamping1D_eq_zero_of_abs_le
  rw [abs_of_nonneg (le_max_of_le_left (abs_nonneg _))]
  exact max_le (hx 0) (hx 1)

/-- Nonnegativity of `pmlDamping2D` when $\sigma_{\max} \ge 0$. -/
theorem pmlDamping2D_nonneg {L ℓ σ_max : ℝ} (hσ : 0 ≤ σ_max)
    (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ pmlDamping2D L ℓ σ_max x :=
  add_nonneg (pmlDamping1D_nonneg hσ) (pmlDamping1D_nonneg hσ)

/-- Evenness of `pmlDamping2D` under $x \mapsto -x$. -/
@[simp] theorem pmlDamping2D_neg (L ℓ σ_max : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pmlDamping2D L ℓ σ_max (-x) = pmlDamping2D L ℓ σ_max x := by
  simp [pmlDamping2D]

/-- Evenness of `pmlDampingMax2D` under $x \mapsto -x$. -/
@[simp] theorem pmlDampingMax2D_neg (L ℓ σ_max : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pmlDampingMax2D L ℓ σ_max (-x) = pmlDampingMax2D L ℓ σ_max x := by
  simp [pmlDampingMax2D, abs_neg]

/-- Additive 2D PML damping is bounded by $2 \sigma_{\max}$ on `rectDomain L`. -/
theorem pmlDamping2D_le_two_mul {L ℓ σ_max : ℝ} (hℓ : 0 < ℓ) (hσ : 0 ≤ σ_max)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ rectDomain L) :
    pmlDamping2D L ℓ σ_max x ≤ 2 * σ_max := by
  rw [pmlDamping2D]
  linarith [pmlDamping1D_le hℓ hσ (hx 0), pmlDamping1D_le hℓ hσ (hx 1)]

/-- Max-coordinate 2D PML damping is bounded by $\sigma_{\max}$ on `rectDomain L`. -/
theorem pmlDampingMax2D_le {L ℓ σ_max : ℝ} (hℓ : 0 < ℓ) (hσ : 0 ≤ σ_max)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ rectDomain L) :
    pmlDampingMax2D L ℓ σ_max x ≤ σ_max := by
  rw [pmlDampingMax2D]
  refine pmlDamping1D_le hℓ hσ ?_
  rw [abs_of_nonneg (le_max_of_le_left (abs_nonneg _))]
  exact max_le (hx 0) (hx 1)

/-- Continuity of `pmlDamping2D` on $\mathbb{R}^2$ (for any $\ell$, in particular $\ell \ne 0$). -/
theorem continuous_pmlDamping2D (L ℓ σ_max : ℝ) :
    Continuous (pmlDamping2D L ℓ σ_max) :=
  ((continuous_pmlDamping1D L ℓ σ_max).comp (PiLp.continuous_apply 2 _ 0)).add
    ((continuous_pmlDamping1D L ℓ σ_max).comp (PiLp.continuous_apply 2 _ 1))

/-- Continuity of `pmlDampingMax2D` on $\mathbb{R}^2$. -/
theorem continuous_pmlDampingMax2D (L ℓ σ_max : ℝ) :
    Continuous (pmlDampingMax2D L ℓ σ_max) := by
  refine (continuous_pmlDamping1D L ℓ σ_max).comp ?_
  exact ((PiLp.continuous_apply 2 _ 0).abs).max ((PiLp.continuous_apply 2 _ 1).abs)

/-- The literal un-absoluted expression appearing in the source PML formula:
$\sigma_{\max} (t - (L - \ell))^2 / \ell^2$ outside the inner region. -/
noncomputable def pmlDampingRaw1D (L ℓ σ_max t : ℝ) : ℝ :=
  if |t| ≤ L - ℓ then 0 else σ_max * ((t - (L - ℓ)) ^ 2 / ℓ ^ 2)

theorem pmlDampingRaw1D_def (L ℓ σ_max t : ℝ) :
    pmlDampingRaw1D L ℓ σ_max t =
      if |t| ≤ L - ℓ then 0 else σ_max * ((t - (L - ℓ)) ^ 2 / ℓ ^ 2) := by rfl

/-- Counterexample showing why the un-absoluted raw PML formula fails on the negative side of
the domain for the parameters $(L, \ell, \sigma_{\max}) = (20, 4, 2)$: at $t = -20$ (where
$(-20, 0) \in \Omega_{\mathrm{pml}}$), the raw formula gives $162 > 2 = \sigma_{\max}$, whereas
the symmetric profile `pmlDamping1D` gives $2$ at $t = -20$ and $0$ at the interface $t = -16$. -/
theorem pmlDampingRaw1D_paper_params_exceeds_sigmaMax :
    !₂[(-20 : ℝ), 0] ∈ pmlRegion 20 4 ∧
      pmlDampingRaw1D 20 4 2 (-20) = 162 ∧
      (2 : ℝ) < pmlDampingRaw1D 20 4 2 (-20) ∧
      pmlDamping1D 20 4 2 (-20) = 2 ∧
      pmlDamping1D 20 4 2 (-16) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp
  · norm_num [pmlDampingRaw1D]
  · norm_num [pmlDampingRaw1D]
  · norm_num [pmlDamping1D]
  · norm_num [pmlDamping1D]

end PMLDamping

/-! ### 3. Continuous 2D Helmholtz Equation and Sommerfeld Radiation -/

section ContinuousHelmholtz

/-- Spatial wavenumber field $k(x) = \omega / c(x)$ on $\mathbb{R}^2$. -/
noncomputable def wavenumber (ω : ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ω / c x

theorem wavenumber_def (ω : ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : wavenumber ω c x = ω / c x := by rfl

/-- Unit-frequency wavenumber field ($\omega = 1$): $k(x) = 1 / c(x)$. -/
noncomputable def wavenumberUnit (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  wavenumber 1 c x

theorem wavenumberUnit_def (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : wavenumberUnit c x = 1 / c x := by rfl

/-- The continuous 2D Helmholtz operator $(\Delta u)(x) + k(x)^2 u(x)$ on
$u : \mathbb{R}^2 \to \mathbb{C}$. -/
noncomputable def helmholtzOp (ω : ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Δ u x + (((wavenumber ω c x) ^ 2 : ℝ) : ℂ) * u x

theorem helmholtzOp_def (ω : ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzOp ω c u x = Δ u x + (((wavenumber ω c x) ^ 2 : ℝ) : ℂ) * u x := by rfl

@[simp] theorem helmholtzOp_zero (ω : ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    helmholtzOp ω c 0 = 0 := by
  ext x
  have h0 : (0 : EuclideanSpace ℝ (Fin 2) → ℂ) = fun _ ↦ 0 := rfl
  simp [helmholtzOp, h0]

/-- Additivity of `helmholtzOp` at points where both fields are $C^2$. -/
theorem helmholtzOp_add {ω : ℝ} {c : EuclideanSpace ℝ (Fin 2) → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (h₁ : ContDiffAt ℝ 2 u₁ x) (h₂ : ContDiffAt ℝ 2 u₂ x) :
    helmholtzOp ω c (u₁ + u₂) x = helmholtzOp ω c u₁ x + helmholtzOp ω c u₂ x := by
  simp only [helmholtzOp, h₁.laplacian_add h₂, Pi.add_apply]
  ring

/-- Complex homogeneity of `helmholtzOp` at points where `u` is $C^2$. -/
theorem helmholtzOp_smul {ω : ℝ} {c : EuclideanSpace ℝ (Fin 2) → ℝ} (a : ℂ)
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u x) :
    helmholtzOp ω c (a • u) x = a * helmholtzOp ω c u x := by
  simp only [helmholtzOp, InnerProductSpace.laplacian_smul a hu, Pi.smul_apply, smul_eq_mul]
  ring

/-- The 2D outgoing Sommerfeld radiation condition: $u$ is eventually differentiable along
`Filter.cocompact` and
$\lim_{\|x\| \to \infty} \|x\|^{1/2} \| \partial_r u(x) - i k(x) u(x) \| = 0$. -/
def SatisfiesSommerfeld2D (ω : ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  (∀ᶠ x in Filter.cocompact (EuclideanSpace ℝ (Fin 2)), DifferentiableAt ℝ u x) ∧
    Filter.Tendsto
      (fun x ↦ ‖x‖ ^ (1 / 2 : ℝ) *
        ‖fderiv ℝ u x (‖x‖⁻¹ • x) - Complex.I * ((wavenumber ω c x : ℝ) : ℂ) * u x‖)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (nhds 0)

theorem satisfiesSommerfeld2D_def (ω : ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℂ) :
    SatisfiesSommerfeld2D ω c u =
      ((∀ᶠ x in Filter.cocompact (EuclideanSpace ℝ (Fin 2)), DifferentiableAt ℝ u x) ∧
        Filter.Tendsto
          (fun x ↦ ‖x‖ ^ (1 / 2 : ℝ) *
            ‖fderiv ℝ u x (‖x‖⁻¹ • x) - Complex.I * ((wavenumber ω c x : ℝ) : ℂ) * u x‖)
          (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (nhds 0)) := by rfl

/-- The zero field satisfies the 2D outgoing Sommerfeld radiation condition. -/
theorem satisfiesSommerfeld2D_zero (ω : ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    SatisfiesSommerfeld2D ω c 0 := by
  refine ⟨Eventually.of_forall fun _ ↦ differentiableAt_const 0, ?_⟩
  simp

/-- Sums of Sommerfeld-radiating fields satisfy the 2D outgoing Sommerfeld radiation condition. -/
theorem satisfiesSommerfeld2D_add {ω : ℝ} {c : EuclideanSpace ℝ (Fin 2) → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (h₁ : SatisfiesSommerfeld2D ω c u₁) (h₂ : SatisfiesSommerfeld2D ω c u₂) :
    SatisfiesSommerfeld2D ω c (u₁ + u₂) := by
  refine ⟨h₁.1.and h₂.1 |>.mono fun x hx ↦ hx.1.add hx.2, ?_⟩
  have hbound :
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (1 / 2 : ℝ) *
        ‖fderiv ℝ (u₁ + u₂) x (‖x‖⁻¹ • x) -
          Complex.I * ((wavenumber ω c x : ℝ) : ℂ) * (u₁ + u₂) x‖)
      ≤ᶠ[Filter.cocompact (EuclideanSpace ℝ (Fin 2))]
      (fun x ↦
        ‖x‖ ^ (1 / 2 : ℝ) *
          ‖fderiv ℝ u₁ x (‖x‖⁻¹ • x) - Complex.I * ((wavenumber ω c x : ℝ) : ℂ) * u₁ x‖ +
        ‖x‖ ^ (1 / 2 : ℝ) *
          ‖fderiv ℝ u₂ x (‖x‖⁻¹ • x) - Complex.I * ((wavenumber ω c x : ℝ) : ℂ) * u₂ x‖) := by
    filter_upwards [h₁.1, h₂.1] with x hx₁ hx₂
    have hfderiv : fderiv ℝ (u₁ + u₂) x = fderiv ℝ u₁ x + fderiv ℝ u₂ x :=
      fderiv_add hx₁ hx₂
    rw [hfderiv, add_apply, Pi.add_apply]
    have hsplit :
        fderiv ℝ u₁ x (‖x‖⁻¹ • x) + fderiv ℝ u₂ x (‖x‖⁻¹ • x) -
          Complex.I * ((wavenumber ω c x : ℝ) : ℂ) * (u₁ x + u₂ x) =
        (fderiv ℝ u₁ x (‖x‖⁻¹ • x) - Complex.I * ((wavenumber ω c x : ℝ) : ℂ) * u₁ x) +
        (fderiv ℝ u₂ x (‖x‖⁻¹ • x) - Complex.I * ((wavenumber ω c x : ℝ) : ℂ) * u₂ x) := by
      ring
    rw [hsplit, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg (norm_nonneg x) _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_ ?_ hbound
  · simpa using h₁.2.add h₂.2
  · exact Eventually.of_forall fun x ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (norm_nonneg _)

/-- Complex scalar multiples of Sommerfeld-radiating fields satisfy the Sommerfeld condition. -/
theorem satisfiesSommerfeld2D_smul {ω : ℝ} {c : EuclideanSpace ℝ (Fin 2) → ℝ} (a : ℂ)
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : SatisfiesSommerfeld2D ω c u) :
    SatisfiesSommerfeld2D ω c (a • u) := by
  refine ⟨hu.1.mono fun x hx ↦ hx.const_smul a, ?_⟩
  have heq :
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (1 / 2 : ℝ) *
        ‖fderiv ℝ (a • u) x (‖x‖⁻¹ • x) -
          Complex.I * ((wavenumber ω c x : ℝ) : ℂ) * (a • u) x‖)
      =ᶠ[Filter.cocompact (EuclideanSpace ℝ (Fin 2))]
      (fun x ↦ ‖a‖ * (‖x‖ ^ (1 / 2 : ℝ) *
        ‖fderiv ℝ u x (‖x‖⁻¹ • x) - Complex.I * ((wavenumber ω c x : ℝ) : ℂ) * u x‖)) := by
    filter_upwards [hu.1] with x hx
    rw [fderiv_const_smul hx, smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [show a * fderiv ℝ u x (‖x‖⁻¹ • x) -
        Complex.I * ((wavenumber ω c x : ℝ) : ℂ) * (a * u x) =
        a * (fderiv ℝ u x (‖x‖⁻¹ • x) - Complex.I * ((wavenumber ω c x : ℝ) : ℂ) * u x) by ring]
    rw [norm_mul]
    ring
  have hlim : Filter.Tendsto
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖a‖ * (‖x‖ ^ (1 / 2 : ℝ) *
        ‖fderiv ℝ u x (‖x‖⁻¹ • x) - Complex.I * ((wavenumber ω c x : ℝ) : ℂ) * u x‖))
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (nhds 0) := by
    simpa using (tendsto_const_nhds (x := ‖a‖)).mul hu.2
  exact hlim.congr' heq.symm

/-- Classical $C^2$ solution of the 2D Helmholtz boundary-value problem
$\Delta u + k^2 u = f$ in $\mathbb{R}^2$ with the Sommerfeld radiation condition. -/
def IsHelmholtzSolution2D (ω : ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f u : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  ContDiff ℝ 2 u ∧ (∀ x, helmholtzOp ω c u x = f x) ∧ SatisfiesSommerfeld2D ω c u

theorem isHelmholtzSolution2D_def (ω : ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f u : EuclideanSpace ℝ (Fin 2) → ℂ) :
    IsHelmholtzSolution2D ω c f u =
      (ContDiff ℝ 2 u ∧ (∀ x, helmholtzOp ω c u x = f x) ∧ SatisfiesSommerfeld2D ω c u) := by rfl

/-- The zero field solves the homogeneous 2D Helmholtz equation. -/
theorem isHelmholtzSolution2D_zero (ω : ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsHelmholtzSolution2D ω c 0 0 :=
  ⟨contDiff_const, fun x ↦ by simp, satisfiesSommerfeld2D_zero ω c⟩

/-- Superposition (additivity) of radiating 2D Helmholtz solutions. -/
theorem isHelmholtzSolution2D_add {ω : ℝ} {c : EuclideanSpace ℝ (Fin 2) → ℝ}
    {f₁ f₂ u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (h₁ : IsHelmholtzSolution2D ω c f₁ u₁) (h₂ : IsHelmholtzSolution2D ω c f₂ u₂) :
    IsHelmholtzSolution2D ω c (f₁ + f₂) (u₁ + u₂) :=
  ⟨h₁.1.add h₂.1,
    fun x ↦ by
      rw [helmholtzOp_add (h₁.1.contDiffAt) (h₂.1.contDiffAt), h₁.2.1 x, h₂.2.1 x, Pi.add_apply],
    satisfiesSommerfeld2D_add h₁.2.2 h₂.2.2⟩

/-- Complex scaling of radiating 2D Helmholtz solutions. -/
theorem isHelmholtzSolution2D_smul {ω : ℝ} {c : EuclideanSpace ℝ (Fin 2) → ℝ} (a : ℂ)
    {f u : EuclideanSpace ℝ (Fin 2) → ℂ} (h : IsHelmholtzSolution2D ω c f u) :
    IsHelmholtzSolution2D ω c (a • f) (a • u) :=
  ⟨h.1.const_smul a,
    fun x ↦ by
      rw [helmholtzOp_smul a h.1.contDiffAt, h.2.1 x, Pi.smul_apply, smul_eq_mul],
    satisfiesSommerfeld2D_smul a h.2.2⟩

/-- Non-trivial smooth radiating witness for `IsHelmholtzSolution2D` at $\omega = 1$, $c \equiv 1$,
using $u(x) = (1 + \|x\|^2)^{-1}$. -/
theorem exists_nontrivial_isHelmholtzSolution2D :
    ∃ f u : EuclideanSpace ℝ (Fin 2) → ℂ,
      u ≠ 0 ∧ IsHelmholtzSolution2D 1 (fun _ ↦ 1) f u := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 + ‖x‖ ^ 2)⁻¹
  let u : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (g x : ℂ)
  refine ⟨helmholtzOp 1 (fun _ ↦ 1) u, u, ?_, ?_, fun _ ↦ rfl, ?_⟩
  · intro hu0
    have h0 := congrFun hu0 0
    simp [u, g] at h0
  · have hden : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖x‖ ^ 2) :=
      contDiff_const.add (contDiff_norm_sq ℝ)
    have hinv : ContDiff ℝ 2 g := hden.inv fun x ↦ by positivity
    exact Complex.ofRealCLM.contDiff.comp hinv
  · have hg_diff : ∀ x : EuclideanSpace ℝ (Fin 2), DifferentiableAt ℝ g x := fun x ↦ by
      have hden_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖y‖ ^ 2) x :=
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1 |>.differentiableAt
      exact hden_diff.inv (by positivity)
    refine ⟨Eventually.of_forall fun x ↦ Complex.ofRealCLM.differentiableAt.comp x (hg_diff x), ?_⟩
    have hnorm_atTop : Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖)
        (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) Filter.atTop :=
      tendsto_norm_cocompact_atTop
    have hnorm_ge1 : ∀ᶠ x in Filter.cocompact (EuclideanSpace ℝ (Fin 2)), (1 : ℝ) ≤ ‖x‖ :=
      hnorm_atTop.eventually_ge_atTop 1
    have hinv_tendsto : Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ (3 : ℝ) * ‖x‖⁻¹)
        (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (3 : ℝ))).mul hnorm_atTop.inv_tendsto_atTop
    have hbound :
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (1 / 2 : ℝ) *
          ‖fderiv ℝ u x (‖x‖⁻¹ • x) -
            Complex.I * ((wavenumber 1 (fun _ ↦ 1) x : ℝ) : ℂ) * u x‖)
        ≤ᶠ[Filter.cocompact (EuclideanSpace ℝ (Fin 2))]
        (fun x ↦ (3 : ℝ) * ‖x‖⁻¹) := by
      filter_upwards [hnorm_ge1] with x hx1
      have hden_has : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖y‖ ^ 2)
          (2 • innerSL ℝ x) x :=
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
      have hg_has : HasFDerivAt g
          ((ContinuousLinearMap.toSpanSingleton ℝ (-((1 + ‖x‖ ^ 2) ^ 2)⁻¹)).comp
            (2 • innerSL ℝ x)) x :=
        (hasFDerivAt_inv (by positivity : 1 + ‖x‖ ^ 2 ≠ 0)).comp x hden_has
      have hu_has : HasFDerivAt u
          (Complex.ofRealCLM.comp
            ((ContinuousLinearMap.toSpanSingleton ℝ (-((1 + ‖x‖ ^ 2) ^ 2)⁻¹)).comp
              (2 • innerSL ℝ x))) x :=
        Complex.ofRealCLM.hasFDerivAt.comp x hg_has
      rw [hu_has.fderiv]
      have hxpos : 0 < ‖x‖ := by linarith
      have hdir : (2 • innerSL ℝ x) (‖x‖⁻¹ • x) = 2 * ‖x‖ := by
        simp only [smul_apply, innerSL_apply_apply, real_inner_smul_right,
          real_inner_self_eq_norm_sq, nsmul_eq_mul, Nat.cast_ofNat]
        field_simp [hxpos.ne']
      have hfval : (Complex.ofRealCLM.comp
            ((ContinuousLinearMap.toSpanSingleton ℝ (-((1 + ‖x‖ ^ 2) ^ 2)⁻¹)).comp
              (2 • innerSL ℝ x))) (‖x‖⁻¹ • x) =
          (((-(2 * ‖x‖ / (1 + ‖x‖ ^ 2) ^ 2)) : ℝ) : ℂ) := by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
          smul_eq_mul, hdir, Complex.ofRealCLM_apply]
        push_cast
        ring
      rw [hfval]
      have hwk : ((wavenumber 1 (fun _ ↦ 1) x : ℝ) : ℂ) = 1 := by simp [wavenumber]
      rw [hwk, mul_one]
      have htri : ‖(((-(2 * ‖x‖ / (1 + ‖x‖ ^ 2) ^ 2)) : ℝ) : ℂ) - Complex.I * u x‖ ≤
          2 * ‖x‖ / (1 + ‖x‖ ^ 2) ^ 2 + g x := by
        calc
          ‖(((-(2 * ‖x‖ / (1 + ‖x‖ ^ 2) ^ 2)) : ℝ) : ℂ) - Complex.I * u x‖
              ≤ ‖(((-(2 * ‖x‖ / (1 + ‖x‖ ^ 2) ^ 2)) : ℝ) : ℂ)‖ + ‖Complex.I * u x‖ :=
            norm_sub_le _ _
          _ = 2 * ‖x‖ / (1 + ‖x‖ ^ 2) ^ 2 + g x := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_neg,
              abs_of_nonneg (by positivity), norm_mul, Complex.norm_I, one_mul,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hrpow_le : ‖x‖ ^ (1 / 2 : ℝ) ≤ ‖x‖ := by
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
      have hstep1 : ‖x‖ ^ (1 / 2 : ℝ) * (2 * ‖x‖ / (1 + ‖x‖ ^ 2) ^ 2 + g x) ≤
          ‖x‖ * (2 * ‖x‖ / (1 + ‖x‖ ^ 2) ^ 2 + g x) :=
        mul_le_mul_of_nonneg_right hrpow_le (by positivity)
      have hden_ge : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 2 := by linarith
      have hterm1 : ‖x‖ * (2 * ‖x‖ / (1 + ‖x‖ ^ 2) ^ 2) ≤ 2 * ‖x‖⁻¹ := by
        have hsq : ‖x‖ ^ 4 ≤ (1 + ‖x‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖x‖]
        rw [show ‖x‖ * (2 * ‖x‖ / (1 + ‖x‖ ^ 2) ^ 2) = 2 * ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ^ 2 by ring]
        calc
          2 * ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ^ 2 ≤ 2 * ‖x‖ ^ 2 / ‖x‖ ^ 4 := by
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
          _ = 2 * ‖x‖⁻¹ ^ 2 := by field_simp [hxpos.ne']
          _ ≤ 2 * ‖x‖⁻¹ := by
            have hinv_le : ‖x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
            nlinarith [inv_nonneg.mpr hxpos.le]
      have hterm2 : ‖x‖ * g x ≤ ‖x‖⁻¹ := by
        simp only [g]
        calc
          ‖x‖ * (1 + ‖x‖ ^ 2)⁻¹ ≤ ‖x‖ * (‖x‖ ^ 2)⁻¹ := by
            exact mul_le_mul_of_nonneg_left
              (inv_anti₀ (by positivity) hden_ge) hxpos.le
          _ = ‖x‖⁻¹ := by field_simp [hxpos.ne']
      calc
        ‖x‖ ^ (1 / 2 : ℝ) *
            ‖(((-(2 * ‖x‖ / (1 + ‖x‖ ^ 2) ^ 2)) : ℝ) : ℂ) - Complex.I * u x‖
            ≤ ‖x‖ ^ (1 / 2 : ℝ) * (2 * ‖x‖ / (1 + ‖x‖ ^ 2) ^ 2 + g x) :=
          mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg hxpos.le _)
        _ ≤ ‖x‖ * (2 * ‖x‖ / (1 + ‖x‖ ^ 2) ^ 2 + g x) := hstep1
        _ = ‖x‖ * (2 * ‖x‖ / (1 + ‖x‖ ^ 2) ^ 2) + ‖x‖ * g x := by ring
        _ ≤ 2 * ‖x‖⁻¹ + ‖x‖⁻¹ := add_le_add hterm1 hterm2
        _ = 3 * ‖x‖⁻¹ := by ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_tendsto
      (Eventually.of_forall fun x ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (norm_nonneg _))
      hbound

end ContinuousHelmholtz

/-! ### 4. Fourier Spectral Discretization and Discrete Helmholtz Systems -/

section DiscreteHelmholtz

/-- Standard centered FFT integer frequency index in $\{-\lfloor N/2 \rfloor, \dots,
\lceil N/2 \rceil - 1\}$ matching `numpy.fft.fftfreq * N`. -/
def centeredFreq (N : ℕ) (k : Fin N) : ℤ :=
  if 2 * k.1 < N then (k.1 : ℤ) else (k.1 : ℤ) - N

theorem centeredFreq_def (N : ℕ) (k : Fin N) :
    centeredFreq N k = if 2 * k.1 < N then (k.1 : ℤ) else (k.1 : ℤ) - N := by rfl

@[simp] theorem centeredFreq_zero (N : ℕ) [NeZero N] : centeredFreq N 0 = 0 := by
  have hN : 0 < N := NeZero.pos N
  simp [centeredFreq, hN]

/-- Squaring `centeredFreq` is invariant under modular negation $k \mapsto -k$ on `Fin N`. -/
theorem centeredFreq_neg_sq (N : ℕ) (k : Fin N) :
    (centeredFreq N (-k)) ^ 2 = (centeredFreq N k) ^ 2 := by
  have hk : k.1 < N := k.isLt
  have : NeZero N := ⟨fun h ↦ by subst h; exact Nat.not_lt_zero _ hk⟩
  by_cases hk0 : k.1 = 0
  · have hkzero : k = 0 := Fin.ext hk0
    subst hkzero
    rw [neg_zero]
  · have hneg : (-k).1 = N - k.1 := by
      rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)]
    rw [centeredFreq, centeredFreq, hneg]
    split_ifs with h1 h2
    · omega
    · have : ((N - k.1 : ℕ) : ℤ) = -((k.1 : ℤ) - (N : ℤ)) := by omega
      rw [this, neg_sq]
    · have : ((N - k.1 : ℕ) : ℤ) - (N : ℤ) = -(k.1 : ℤ) := by omega
      rw [this, neg_sq]
    · have : ((N - k.1 : ℕ) : ℤ) - (N : ℤ) = (k.1 : ℤ) - (N : ℤ) := by omega
      rw [this]

/-- Fourier symbol of the 2D periodic spectral Laplacian on $[-L, L]^2$:
$\lambda_{\Delta}(k_1, k_2) = -(\pi / L)^2 (m_1^2 + m_2^2)$. -/
noncomputable def spectralLaplacianSymbol (N : ℕ) (L : ℝ) (k : Fin N × Fin N) : ℂ :=
  (-((Real.pi / L) ^ 2 * ((centeredFreq N k.1 : ℝ) ^ 2 + (centeredFreq N k.2 : ℝ) ^ 2)) : ℝ)

theorem spectralLaplacianSymbol_def (N : ℕ) (L : ℝ) (k : Fin N × Fin N) :
    spectralLaplacianSymbol N L k =
      (-((Real.pi / L) ^ 2 *
        ((centeredFreq N k.1 : ℝ) ^ 2 + (centeredFreq N k.2 : ℝ) ^ 2)) : ℝ) := by rfl

@[simp] theorem spectralLaplacianSymbol_zero (N : ℕ) [NeZero N] (L : ℝ) :
    spectralLaplacianSymbol N L (0, 0) = 0 := by
  simp [spectralLaplacianSymbol]

/-- Invariance of the 2D spectral Laplacian symbol under index negation $(k_1, k_2) \mapsto (-k_1,
-k_2)$ on `Fin N × Fin N`. -/
theorem spectralLaplacianSymbol_neg_idx (N : ℕ) (L : ℝ) (k : Fin N × Fin N) :
    spectralLaplacianSymbol N L (-k.1, -k.2) = spectralLaplacianSymbol N L k := by
  simp only [spectralLaplacianSymbol]
  have h1 : ((centeredFreq N (-k.1) : ℤ) : ℝ) ^ 2 = ((centeredFreq N k.1 : ℤ) : ℝ) ^ 2 := by
    exact_mod_cast centeredFreq_neg_sq N k.1
  have h2 : ((centeredFreq N (-k.2) : ℤ) : ℝ) ^ 2 = ((centeredFreq N k.2 : ℤ) : ℝ) ^ 2 := by
    exact_mod_cast centeredFreq_neg_sq N k.2
  rw [h1, h2]

/-- Nonnegativity of `-spectralLaplacianSymbol N L k` across all Fourier modes. -/
theorem neg_spectralLaplacianSymbol_nonneg (N : ℕ) (L : ℝ) (k : Fin N × Fin N) :
    0 ≤ -spectralLaplacianSymbol N L k := by
  rw [spectralLaplacianSymbol, ← Complex.ofReal_neg, neg_neg, Complex.zero_le_real]
  positivity

/-- 2D Fourier spectral Laplacian matrix on `Fin N × Fin N`:
$\Delta_N = F_{N,N}^{\mathrm{H}}\,\mathrm{diag}(\lambda_{\Delta})\,F_{N,N}$. -/
noncomputable def spectralLaplacian2D (N : ℕ) (L : ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  (Matrix.unitaryDFT2D N N)ᴴ * Matrix.diagonal (spectralLaplacianSymbol N L) *
    Matrix.unitaryDFT2D N N

theorem spectralLaplacian2D_def (N : ℕ) (L : ℝ) :
    spectralLaplacian2D N L =
      (Matrix.unitaryDFT2D N N)ᴴ * Matrix.diagonal (spectralLaplacianSymbol N L) *
        Matrix.unitaryDFT2D N N := by rfl

/-- Flattened 2D Fourier spectral Laplacian matrix on `Fin (N * N)` via row-major indexing. -/
noncomputable def spectralLaplacian2DFlat (N : ℕ) (L : ℝ) :
    Matrix (Fin (N * N)) (Fin (N * N)) ℂ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (spectralLaplacian2D N L)

theorem spectralLaplacian2DFlat_def (N : ℕ) (L : ℝ) :
    spectralLaplacian2DFlat N L =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (spectralLaplacian2D N L) := by rfl

/-- Discrete 2D Helmholtz matrix $A(c) = \Delta_N + \mathrm{diag}((\omega / c_i)^2)$ on
`Fin (N * N)`. -/
noncomputable def discreteHelmholtzMatrix (N : ℕ) (L ω : ℝ) (c : Fin (N * N) → ℝ) :
    Matrix (Fin (N * N)) (Fin (N * N)) ℂ :=
  spectralLaplacian2DFlat N L + Matrix.diagonal (fun i ↦ (((ω / c i) ^ 2 : ℝ) : ℂ))

theorem discreteHelmholtzMatrix_def (N : ℕ) (L ω : ℝ) (c : Fin (N * N) → ℝ) :
    discreteHelmholtzMatrix N L ω c =
      spectralLaplacian2DFlat N L + Matrix.diagonal (fun i ↦ (((ω / c i) ^ 2 : ℝ) : ℂ)) := by rfl

/-- Discrete 2D Helmholtz matrix with complex PML damping $\sigma \in \mathbb{C}^{N^2}$:
$A_{\mathrm{pml}}(c, \sigma) = \Delta_N + \mathrm{diag}((\omega / c_i + i \sigma_i)^2)$. -/
noncomputable def discreteHelmholtzPMLMatrix (N : ℕ) (L ω : ℝ) (c : Fin (N * N) → ℝ)
    (σ : Fin (N * N) → ℂ) : Matrix (Fin (N * N)) (Fin (N * N)) ℂ :=
  spectralLaplacian2DFlat N L +
    Matrix.diagonal (fun i ↦ (((ω / c i : ℝ) : ℂ) + Complex.I * σ i) ^ 2)

theorem discreteHelmholtzPMLMatrix_def (N : ℕ) (L ω : ℝ) (c : Fin (N * N) → ℝ)
    (σ : Fin (N * N) → ℂ) :
    discreteHelmholtzPMLMatrix N L ω c σ =
      spectralLaplacian2DFlat N L +
        Matrix.diagonal (fun i ↦ (((ω / c i : ℝ) : ℂ) + Complex.I * σ i) ^ 2) := by rfl

/-- Setting $\sigma = 0$ reduces `discreteHelmholtzPMLMatrix` to `discreteHelmholtzMatrix`. -/
theorem discreteHelmholtzPMLMatrix_zero (N : ℕ) (L ω : ℝ) (c : Fin (N * N) → ℝ) :
    discreteHelmholtzPMLMatrix N L ω c 0 = discreteHelmholtzMatrix N L ω c := by
  simp [discreteHelmholtzPMLMatrix, discreteHelmholtzMatrix]

/-- Every 2D Fourier spectral Laplacian matrix is block-circulant with circulant blocks (BCCB). -/
theorem isBCCB2D_spectralLaplacian2D (N : ℕ) (L : ℝ) :
    Matrix.IsBCCB2D (spectralLaplacian2D N L) := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [Matrix.isBCCB2D_iff]; intro p₁; exact Fin.elim0 p₁.1
  · have : NeZero N := ⟨hN⟩
    exact Matrix.isBCCB2D_conjTranspose_mul_diagonal_mul_unitaryDFT2D
      (spectralLaplacianSymbol N L)

/-- The 2D Fourier spectral Laplacian matrix is Hermitian: $\Delta_N^{\mathrm{H}} = \Delta_N$. -/
@[simp] theorem spectralLaplacian2D_conjTranspose (N : ℕ) (L : ℝ) :
    (spectralLaplacian2D N L)ᴴ = spectralLaplacian2D N L := by
  rw [spectralLaplacian2D_def, Matrix.mul_assoc, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
  have hdiag : Matrix.diagonal (star (spectralLaplacianSymbol N L)) =
      Matrix.diagonal (spectralLaplacianSymbol N L) := by
    congr 1; ext k
    simp [spectralLaplacianSymbol]
  rw [hdiag, Matrix.mul_assoc]

/-- Hermiticity predicate for `spectralLaplacian2D N L`. -/
theorem spectralLaplacian2D_isHermitian (N : ℕ) (L : ℝ) :
    (spectralLaplacian2D N L).IsHermitian :=
  spectralLaplacian2D_conjTranspose N L

/-- $-\Delta_N$ is positive semidefinite (i.e., $\Delta_N$ is Hermitian negative semidefinite). -/
theorem neg_spectralLaplacian2D_posSemidef (N : ℕ) (L : ℝ) :
    (-spectralLaplacian2D N L).PosSemidef := by
  have hneg : -spectralLaplacian2D N L =
      (Matrix.unitaryDFT2D N N)ᴴ * Matrix.diagonal (fun k ↦ -spectralLaplacianSymbol N L k) *
        Matrix.unitaryDFT2D N N := by
    rw [spectralLaplacian2D_def, ← Matrix.diagonal_neg, Matrix.mul_neg, Matrix.neg_mul]
  rw [hneg]
  exact (Matrix.PosSemidef.diagonal fun k ↦
    neg_spectralLaplacianSymbol_nonneg N L k).conjTranspose_mul_mul_same _

private lemma unitaryDFT2D_neg_row (nr nc : ℕ) [NeZero nr] [NeZero nc]
    (k q : Fin nr × Fin nc) :
    star (Matrix.unitaryDFT2D nr nc k q) = Matrix.unitaryDFT2D nr nc (-k.1, -k.2) q := by
  let e : Fin nr × Fin nc → ℝ := fun p ↦ if p = q then 1 else 0
  have h := Matrix.star_unitaryDFT2D_mulVec_real nr nc e k
  have hL : (Matrix.unitaryDFT2D nr nc *ᵥ (fun p ↦ (e p : ℂ))) k =
      Matrix.unitaryDFT2D nr nc k q := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single q]
    · simp [e]
    · intro x _ hx; simp [e, hx]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  have hR : (Matrix.unitaryDFT2D nr nc *ᵥ (fun p ↦ (e p : ℂ))) (-k.1, -k.2) =
      Matrix.unitaryDFT2D nr nc (-k.1, -k.2) q := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single q]
    · simp [e]
    · intro x _ hx; simp [e, hx]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  simpa only [hL, hR] using h

/-- Symmetry of the 2D Fourier spectral Laplacian matrix: $\Delta_N^\top = \Delta_N$. -/
@[simp] theorem spectralLaplacian2D_transpose (N : ℕ) (L : ℝ) :
    (spectralLaplacian2D N L)ᵀ = spectralLaplacian2D N L := by
  rcases eq_or_ne N 0 with rfl | hN
  · ext ⟨i, _⟩; exact Fin.elim0 i
  · have : NeZero N := ⟨hN⟩
    ext p q
    simp only [Matrix.transpose_apply, spectralLaplacian2D_def, Matrix.mul_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.conjTranspose_apply]
    refine (Fintype.sum_equiv (Equiv.neg (Fin N × Fin N)) _ _ fun k ↦ ?_).symm
    have hneg_pair : (-k : Fin N × Fin N) = (-k.1, -k.2) := rfl
    rw [Equiv.neg_apply, hneg_pair, spectralLaplacianSymbol_neg_idx,
      ← unitaryDFT2D_neg_row N N k q, ← unitaryDFT2D_neg_row N N k p, star_star]
    ring

/-- Flattened 2D Fourier spectral Laplacian via `Matrix.unitaryDFT2DFlat`. -/
theorem spectralLaplacian2DFlat_eq_conjTranspose_mul_diagonal (N : ℕ) (L : ℝ) :
    spectralLaplacian2DFlat N L =
      (Matrix.unitaryDFT2DFlat N N)ᴴ *
        Matrix.diagonal (spectralLaplacianSymbol N L ∘ finProdFinEquiv.symm) *
        Matrix.unitaryDFT2DFlat N N := by
  rw [spectralLaplacian2DFlat_def, spectralLaplacian2D_def, Matrix.unitaryDFT2DFlat_def,
    Matrix.conjTranspose_reindex]
  have hdiag : Matrix.reindex finProdFinEquiv finProdFinEquiv
      (Matrix.diagonal (spectralLaplacianSymbol N L)) =
      Matrix.diagonal (spectralLaplacianSymbol N L ∘ finProdFinEquiv.symm) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · have hne : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j :=
        fun h ↦ hij (finProdFinEquiv.symm.injective h)
      rw [Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.diagonal_apply_ne _ hne, Matrix.diagonal_apply_ne _ hij]
  rw [← hdiag]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

@[simp] theorem spectralLaplacian2DFlat_conjTranspose (N : ℕ) (L : ℝ) :
    (spectralLaplacian2DFlat N L)ᴴ = spectralLaplacian2DFlat N L := by
  rw [spectralLaplacian2DFlat_def, Matrix.conjTranspose_reindex, spectralLaplacian2D_conjTranspose]

@[simp] theorem spectralLaplacian2DFlat_transpose (N : ℕ) (L : ℝ) :
    (spectralLaplacian2DFlat N L)ᵀ = spectralLaplacian2DFlat N L := by
  rw [spectralLaplacian2DFlat_def, Matrix.transpose_reindex, spectralLaplacian2D_transpose]

/-- Positive semidefiniteness of the negated flattened spectral Laplacian
`-spectralLaplacian2DFlat`. -/
theorem neg_spectralLaplacian2DFlat_posSemidef (N : ℕ) (L : ℝ) :
    (-spectralLaplacian2DFlat N L).PosSemidef := by
  rw [spectralLaplacian2DFlat_def, Matrix.reindex_apply]
  change ((-spectralLaplacian2D N L).submatrix finProdFinEquiv.symm
    finProdFinEquiv.symm).PosSemidef
  exact (neg_spectralLaplacian2D_posSemidef N L).submatrix _

/-- Constant vectors lie in the kernel of `spectralLaplacian2D` (zero-mode annihilation). -/
theorem spectralLaplacian2D_mulVec_zero_mode (N : ℕ) (L : ℝ) (a : ℂ) :
    spectralLaplacian2D N L *ᵥ (fun _ ↦ a) = 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · ext ⟨i, _⟩; exact Fin.elim0 i
  · have : NeZero N := ⟨hN⟩
    have hconst : (fun _ : Fin N × Fin N ↦ a) =
        ((Real.sqrt ((N * N : ℕ) : ℝ) : ℂ) * a) •
          ((Matrix.unitaryDFT2D N N)ᴴ *ᵥ Pi.single (0, 0) 1) := by
      ext p
      have hcol : ((Matrix.unitaryDFT2D N N)ᴴ *ᵥ Pi.single ((0 : Fin N), (0 : Fin N)) (1 : ℂ)) p =
          (Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹ := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.conjTranspose_apply]
      rw [Pi.smul_apply, smul_eq_mul, hcol]
      have hsqrt : (Real.sqrt ((N * N : ℕ) : ℝ) : ℂ) *
          ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) = 1 := by
        have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
        rw [Nat.cast_mul, Real.sqrt_mul hpos.le, Complex.ofReal_mul]
        have hne : (Real.sqrt N : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
        field_simp [hne]
      linear_combination -a * hsqrt
    have hdiag0 :
        Matrix.diagonal (spectralLaplacianSymbol N L) *ᵥ
          Pi.single ((0 : Fin N), (0 : Fin N)) (1 : ℂ) = 0 := by
      ext i
      rw [Matrix.mulVec_diagonal]
      by_cases hi : i = (0, 0)
      · subst hi; simp
      · simp [hi]
    rw [hconst, Matrix.mulVec_smul, spectralLaplacian2D_def, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.unitaryDFT2D_mulVec_conjTranspose_self, hdiag0, Matrix.mulVec_zero, smul_zero]

/-- For a spatially constant velocity field $c_i = c_0$, the flattened discrete Helmholtz matrix
is BCCB (under `finProdFinEquiv`). -/
theorem isBCCB2D_discreteHelmholtz_const (N : ℕ) (L ω c₀ : ℝ) :
    Matrix.IsBCCB2D
      (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
        (discreteHelmholtzMatrix N L ω (fun _ ↦ c₀))) := by
  have hdiag : Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
      (Matrix.diagonal (fun _ : Fin (N * N) ↦ (((ω / c₀) ^ 2 : ℝ) : ℂ))) =
      (((ω / c₀) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) := by
    ext p q
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply, Matrix.one_apply,
      finProdFinEquiv.injective.eq_iff]
  have hsub : Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
      (spectralLaplacian2DFlat N L) = spectralLaplacian2D N L := by
    ext p q; simp [spectralLaplacian2DFlat_def]
  rw [discreteHelmholtzMatrix_def, Matrix.reindex_apply, Matrix.submatrix_add]
  change Matrix.IsBCCB2D
    (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm (spectralLaplacian2DFlat N L) +
      Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
        (Matrix.diagonal (fun _ : Fin (N * N) ↦ (((ω / c₀) ^ 2 : ℝ) : ℂ))))
  rw [hsub, hdiag]
  exact (isBCCB2D_spectralLaplacian2D N L).add (Matrix.isBCCB2D_one.smul _)

/-- Complex symmetry of the discrete Helmholtz matrix: $A(c)^\top = A(c)$. -/
@[simp] theorem discreteHelmholtzMatrix_transpose (N : ℕ) (L ω : ℝ) (c : Fin (N * N) → ℝ) :
    (discreteHelmholtzMatrix N L ω c)ᵀ = discreteHelmholtzMatrix N L ω c := by
  rw [discreteHelmholtzMatrix_def, Matrix.transpose_add, spectralLaplacian2DFlat_transpose,
    Matrix.diagonal_transpose]

/-- Hermiticity of the un-damped discrete Helmholtz matrix: $A(c)^{\mathrm{H}} = A(c)$. -/
@[simp] theorem discreteHelmholtzMatrix_conjTranspose (N : ℕ) (L ω : ℝ) (c : Fin (N * N) → ℝ) :
    (discreteHelmholtzMatrix N L ω c)ᴴ = discreteHelmholtzMatrix N L ω c := by
  rw [discreteHelmholtzMatrix_def, Matrix.conjTranspose_add, spectralLaplacian2DFlat_conjTranspose,
    Matrix.diagonal_conjTranspose]
  congr 1; ext i j
  simp only [Matrix.diagonal_apply, Pi.star_apply, Complex.star_def]
  split_ifs <;> simp

/-- Complex symmetry of the PML-damped discrete Helmholtz matrix:
$A_{\mathrm{pml}}(c, \sigma)^\top = A_{\mathrm{pml}}(c, \sigma)$. -/
@[simp] theorem discreteHelmholtzPMLMatrix_transpose (N : ℕ) (L ω : ℝ) (c : Fin (N * N) → ℝ)
    (σ : Fin (N * N) → ℂ) :
    (discreteHelmholtzPMLMatrix N L ω c σ)ᵀ = discreteHelmholtzPMLMatrix N L ω c σ := by
  rw [discreteHelmholtzPMLMatrix_def, Matrix.transpose_add, spectralLaplacian2DFlat_transpose,
    Matrix.diagonal_transpose]

/-- Grid coordinates on $[-L, L]^2$ for an $N \times N$ uniform spatial grid. -/
noncomputable def gridPoint2D (N : ℕ) (L : ℝ) (p : Fin N × Fin N) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[-L + (2 * L / N) * (p.1 : ℝ), -L + (2 * L / N) * (p.2 : ℝ)]

/-- Flattened vector of PML damping values sampled from `pmlDamping2D` on `gridPoint2D`. -/
noncomputable def sampledPMLDamping (N : ℕ) (L ℓ σ_max : ℝ) : Fin (N * N) → ℂ :=
  fun i ↦ (pmlDamping2D L ℓ σ_max (gridPoint2D N L (finProdFinEquiv.symm i)) : ℂ)

/-- Consistency of the discrete grid dimensions for `tab:helm_model_parameters` ($64 \times 64$
training grid with $4096$ DOFs) and the $512 \times 512$ head-CT test grid ($262144$ DOFs,
$64\times$ larger), matching `discreteHelmholtzPMLMatrix` and `sampledPMLDamping`. -/
theorem paper_grid_dof_identities (c64 : Fin (64 * 64) → ℝ) (c512 : Fin (512 * 512) → ℝ) :
    Fintype.card (Fin (64 * 64)) = 4096 ∧
      Fintype.card (Fin (512 * 512)) = 262144 ∧
      Fintype.card (Fin (512 * 512)) = 64 * Fintype.card (Fin (64 * 64)) ∧
      (discreteHelmholtzPMLMatrix 64 20 1 c64 (sampledPMLDamping 64 20 4 2))ᵀ =
        discreteHelmholtzPMLMatrix 64 20 1 c64 (sampledPMLDamping 64 20 4 2) ∧
      (discreteHelmholtzPMLMatrix 512 20 1 c512 (sampledPMLDamping 512 20 4 2))ᵀ =
        discreteHelmholtzPMLMatrix 512 20 1 c512 (sampledPMLDamping 512 20 4 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num,
    discreteHelmholtzPMLMatrix_transpose _ _ _ _ _,
    discreteHelmholtzPMLMatrix_transpose _ _ _ _ _⟩

/-! #### Explicit `N = 2` Non-Vacuity Witnesses -/

private lemma centeredFreq_two (k : Fin 2) : centeredFreq 2 k = if k = 0 then 0 else -1 := by
  fin_cases k <;> decide

private lemma spectralLaplacianSymbol_two (L : ℝ) (k : Fin 2 × Fin 2) :
    spectralLaplacianSymbol 2 L k =
      if k = (0, 0) then 0
      else if k = (1, 1) then ((-2 * (Real.pi / L) ^ 2 : ℝ) : ℂ)
      else ((-(Real.pi / L) ^ 2 : ℝ) : ℂ) := by
  rcases k with ⟨k1, k2⟩
  fin_cases k1 <;> fin_cases k2
  · simp [spectralLaplacianSymbol]
  · simp [spectralLaplacianSymbol, centeredFreq_two]
  · simp [spectralLaplacianSymbol, centeredFreq_two]
  · simp [spectralLaplacianSymbol, centeredFreq_two]
    ring

private lemma unitaryDFT1D_two_apply (k j : Fin 2) :
    Matrix.unitaryDFT1D 2 k j =
      (Real.sqrt 2 : ℂ)⁻¹ * (if k = 1 ∧ j = 1 then -1 else 1) := by
  fin_cases k <;> fin_cases j
  · simp [Matrix.unitaryDFT1D_apply]
  · simp [Matrix.unitaryDFT1D_apply]
  · simp [Matrix.unitaryDFT1D_apply]
  · rw [Matrix.unitaryDFT1D_apply]
    simp only [Fin.isValue, Nat.cast_one, mul_one, Nat.cast_ofNat, and_self]
    congr 1
    rw [show -(2 * (Real.pi : ℂ) * Complex.I / 2) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

private lemma inv_sqrt_two_pow_four :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) =
      (1 / 4 : ℂ) := by
  have hsq : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [hsq]
  norm_num

/-- Explicit $2 \times 2$ spectral Laplacian entries: $\Delta_2 \ne 0$, it is non-scalar, and its
$(0,0)$ diagonal and $(0,0),(1,1)$ off-diagonal entries match the exact DFT symbol average. -/
theorem spectralLaplacian2D_two_ne_zero {L : ℝ} (hL : L ≠ 0) :
    spectralLaplacian2D 2 L ≠ 0 ∧
      (∀ α : ℂ, spectralLaplacian2D 2 L ≠ α • 1) ∧
      spectralLaplacian2D 2 L (0, 0) (0, 0) = (-((Real.pi / L) ^ 2) : ℝ) ∧
      spectralLaplacian2D 2 L (0, 0) (1, 1) = 0 := by
  have h00 : spectralLaplacian2D 2 L (0, 0) (0, 0) = (-((Real.pi / L) ^ 2) : ℝ) := by
    simp only [spectralLaplacian2D_def, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply,
      Matrix.unitaryDFT2D_apply, unitaryDFT1D_two_apply, Fin.sum_univ_two, Fintype.sum_prod_type]
    simp [spectralLaplacianSymbol_two]
    have h4 := inv_sqrt_two_pow_four
    linear_combination (-((Real.pi : ℂ) / L) ^ 2 * 4) * h4
  have h0111 : spectralLaplacian2D 2 L (0, 0) (1, 1) = 0 := by
    simp only [spectralLaplacian2D_def, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply,
      Matrix.unitaryDFT2D_apply, unitaryDFT1D_two_apply, Fin.sum_univ_two, Fintype.sum_prod_type]
    simp [spectralLaplacianSymbol_two]
    ring
  have hne0 : spectralLaplacian2D 2 L (0, 0) (0, 0) ≠ 0 := by
    rw [h00]
    simp [Real.pi_ne_zero, hL]
  refine ⟨fun h0 ↦ hne0 (by simp [h0]), fun α hα ↦ ?_, h00, h0111⟩
  have h0101 : spectralLaplacian2D 2 L (0, 0) (0, 1) = (((Real.pi / L) ^ 2 / 2 : ℝ) : ℂ) := by
    simp only [spectralLaplacian2D_def, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply,
      Matrix.unitaryDFT2D_apply, unitaryDFT1D_two_apply, Fin.sum_univ_two, Fintype.sum_prod_type]
    simp [spectralLaplacianSymbol_two]
    have h4 := inv_sqrt_two_pow_four
    linear_combination (((Real.pi : ℂ) / L) ^ 2 * 2) * h4
  have heq := congrFun (congrFun hα (0, 0)) (0, 1)
  have hne01 : ((0 : Fin 2), (0 : Fin 2)) ≠ ((0 : Fin 2), (1 : Fin 2)) := by decide
  simp [h0101, hne01, Real.pi_ne_zero, hL] at heq

/-- For the paper's domain $L = 20$, unit frequency $\omega = 1$, and constant velocity $c \equiv 1$
on a $2 \times 2$ grid, the discrete Helmholtz matrix is positive definite (hence invertible). -/
theorem discreteHelmholtzMatrix_two_posDef :
    (discreteHelmholtzMatrix 2 20 1 (fun _ ↦ 1)).PosDef := by
  have hpi : (Real.pi / 20) ^ 2 < (1 / 25 : ℝ) := by
    have hlt := Real.pi_lt_four
    have hpos : 0 < Real.pi / 20 := by positivity
    nlinarith
  have heig : ∀ k : Fin 2 × Fin 2,
      (0 : ℝ) < 1 + (-((Real.pi / 20) ^ 2 *
        ((centeredFreq 2 k.1 : ℝ) ^ 2 + (centeredFreq 2 k.2 : ℝ) ^ 2))) := by
    intro k
    rcases k with ⟨k1, k2⟩
    have hk1 : (centeredFreq 2 k1 : ℝ) ^ 2 ≤ 1 := by
      fin_cases k1 <;> norm_num [centeredFreq_two]
    have hk2 : (centeredFreq 2 k2 : ℝ) ^ 2 ≤ 1 := by
      fin_cases k2 <;> norm_num [centeredFreq_two]
    have hbd : (Real.pi / 20) ^ 2 * ((centeredFreq 2 k1 : ℝ) ^ 2 + (centeredFreq 2 k2 : ℝ) ^ 2) ≤
        2 * (Real.pi / 20) ^ 2 := by
      nlinarith [sq_nonneg (Real.pi / 20)]
    linarith
  have hposdef2d : ((Matrix.unitaryDFT2D 2 2)ᴴ *
      Matrix.diagonal (fun k ↦ (1 : ℂ) + spectralLaplacianSymbol 2 20 k) *
      Matrix.unitaryDFT2D 2 2).PosDef := by
    refine Matrix.PosDef.conjTranspose_mul_mul_same ?_ ?_
    · refine Matrix.PosDef.diagonal fun k ↦ ?_
      have hre : ((1 : ℂ) + spectralLaplacianSymbol 2 20 k) =
          (((1 + (-((Real.pi / 20) ^ 2 *
            ((centeredFreq 2 k.1 : ℝ) ^ 2 + (centeredFreq 2 k.2 : ℝ) ^ 2))) : ℝ) : ℂ)) := by
        simp [spectralLaplacianSymbol]
      rw [hre, Complex.zero_lt_real]
      exact heig k
    · exact Matrix.mulVec_injective_of_isUnit
        (Matrix.isUnit_iff_isUnit_det _ |>.mpr <| by
          have hmul : Matrix.unitaryDFT2D 2 2 * (Matrix.unitaryDFT2D 2 2)ᴴ = 1 :=
            Matrix.unitaryDFT2D_mul_conjTranspose 2 2
          have hdet := congrArg Matrix.det hmul
          rw [Matrix.det_mul, Matrix.det_one] at hdet
          exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩)
  have h2d : (Matrix.unitaryDFT2D 2 2)ᴴ *
      Matrix.diagonal (fun k ↦ (1 : ℂ) + spectralLaplacianSymbol 2 20 k) *
      Matrix.unitaryDFT2D 2 2 = spectralLaplacian2D 2 20 + 1 := by
    have hdiag : Matrix.diagonal (fun k ↦ (1 : ℂ) + spectralLaplacianSymbol 2 20 k) =
        1 + Matrix.diagonal (spectralLaplacianSymbol 2 20) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Matrix.conjTranspose_mul_unitaryDFT2D, ← spectralLaplacian2D_def, add_comm]
  have hflat : discreteHelmholtzMatrix 2 20 1 (fun _ ↦ 1) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((Matrix.unitaryDFT2D 2 2)ᴴ *
          Matrix.diagonal (fun k ↦ (1 : ℂ) + spectralLaplacianSymbol 2 20 k) *
          Matrix.unitaryDFT2D 2 2) := by
    rw [h2d, discreteHelmholtzMatrix_def, spectralLaplacian2DFlat_def, Matrix.reindex_apply]
    ext i j
    simp [Matrix.one_apply]
  rw [hflat, Matrix.reindex_apply]
  exact hposdef2d.submatrix finProdFinEquiv.symm.injective

/-- With nonzero PML damping $\sigma$ on a $2 \times 2$ grid, the PML discrete Helmholtz matrix
remains complex-symmetric (`discreteHelmholtzPMLMatrix_transpose`) while failing to be Hermitian. -/
theorem discreteHelmholtzPMLMatrix_two_not_isHermitian :
    ¬ (discreteHelmholtzPMLMatrix 2 20 1 (fun _ ↦ 1)
        (fun i ↦ if i = 0 then 2 else 0)).IsHermitian := by
  intro hH
  have h00 := hH.apply 0 0
  have hdiag : (discreteHelmholtzPMLMatrix 2 20 1 (fun _ ↦ 1)
      (fun i ↦ if i = 0 then 2 else 0)) 0 0 =
      spectralLaplacian2DFlat 2 20 0 0 + (1 + Complex.I * 2) ^ 2 := by
    simp [discreteHelmholtzPMLMatrix_def]
  have hlap_real : (spectralLaplacian2DFlat 2 20 0 0).im = 0 := by
    have hL : (spectralLaplacian2DFlat 2 20)ᴴ 0 0 = spectralLaplacian2DFlat 2 20 0 0 :=
      congrFun (congrFun (spectralLaplacian2DFlat_conjTranspose 2 20) 0) 0
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at hL
    have him := congrArg Complex.im hL
    simp only [Complex.conj_im] at him
    linarith
  rw [hdiag] at h00
  have him := congrArg Complex.im h00
  simp only [Complex.star_def, Complex.conj_im, Complex.add_im, hlap_real, zero_add] at him
  have hpow_im : ((1 + Complex.I * 2) ^ 2).im = 4 := by
    norm_num [sq, Complex.mul_im, Complex.mul_re]
  rw [hpow_im] at him
  linarith

end DiscreteHelmholtz

end Papers.arxiv_2607_16906
