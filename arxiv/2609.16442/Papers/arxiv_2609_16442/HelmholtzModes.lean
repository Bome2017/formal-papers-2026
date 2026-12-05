module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Valencia-Negrete, J. Flores, M. Perez,
   M. Romero de Terreros, M. Favela, "A Differential Algebraic Framework for Boundary Layer
   $α$-Models", arXiv:2609.16442, https://arxiv.org/abs/2609.16442v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: C. Valencia-Negrete, J. Flores, M. Perez,
M. Romero de Terreros, and M. Favela, "A Differential Algebraic Framework for Boundary Layer
alpha-Models", arXiv:2609.16442 (v1), https://arxiv.org/abs/2609.16442v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2609_16442/README.md.
-/

public import Papers.arxiv_2609_16442.WallCalculus

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Continuum Helmholtz Filter Operators and Oscillatory Channel Spectral Transfer

This module develops the isotropic planar and one-dimensional continuum Helmholtz differential
filter operators, exact oscillatory channel modes with homogeneous Dirichlet walls, and the
spectral transfer roll-off properties from Section 4 of C. Valencia-Negrete, J. Flores, M. Perez,
M. Romero de Terreros, and M. Favela, *A Differential Algebraic Framework for Boundary Layer
$\alpha$-Models* (`arXiv:2609.16442v1`), building on the planar wall calculus and wall-normal
Helmholtz filter in `Papers.arxiv_2609_16442.WallCalculus` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_16442.helmholtzPlanarOp`,
  `Papers.arxiv_2609_16442.contDiffOn_helmholtzPlanarOp`,
  `Papers.arxiv_2609_16442.helmholtzPlanarOp_eq_helmholtzWallFilter_of_fst_indep`,
  `Papers.arxiv_2609_16442.helmholtzOneDimOp`,
  `Papers.arxiv_2609_16442.helmholtzPlanarOp_comp_fst`:
  isotropic planar Helmholtz operator `ū - α² Δ ū` and one-dimensional operator `ū - α² ū''`,
  with linearity, smoothness preservation, and reduction to `helmholtzWallFilter` on
  `x`-independent profiles.
* `Papers.arxiv_2609_16442.transverseWavenumber`,
  `Papers.arxiv_2609_16442.spectralTransfer`,
  `Papers.arxiv_2609_16442.wideBoxTransfer`,
  `Papers.arxiv_2609_16442.oscillatoryChannelPulse`,
  `Papers.arxiv_2609_16442.filteredChannelPulse`,
  `Papers.arxiv_2609_16442.oscillatoryPulse1D`,
  `Papers.arxiv_2609_16442.filteredPulse1D`,
  `Papers.arxiv_2609_16442.filteredChannelPulse_pde_and_dirichlet`,
  `Papers.arxiv_2609_16442.helmholtzOneDimOp_filteredPulse1D`:
  exact oscillatory channel and one-dimensional modes, spectral transfer factors, derivative APIs,
  exact Helmholtz PDE inversion on `ℝ × ℝ` and `ℝ`, and exact Dirichlet vanishing at `y = ±R`.
* `Papers.arxiv_2609_16442.spectralTransfer_le_wideBoxTransfer`,
  `Papers.arxiv_2609_16442.spectralTransfer_pos_and_lt`,
  `Papers.arxiv_2609_16442.tendsto_spectralTransfer_wideBox`,
  `Papers.arxiv_2609_16442.strictMonoOn_wideBoxTransfer`,
  `Papers.arxiv_2609_16442.strictMonoOn_spectralTransfer`,
  `Papers.arxiv_2609_16442.wideBoxTransfer_eq_half_iff`,
  `Papers.arxiv_2609_16442.wideBoxTransfer_self_bounds`,
  `Papers.arxiv_2609_16442.tendsto_wideBoxTransfer_quadratic_rolloff`:
  positivity, wide-box limit `R → +∞`, strict monotonicity in `λ > 0`, half-transmission point
  `λ = 2π α` (`k = 1 / α`), `≈ 2.5%` suppression at `λ = α`, and quadratic short-wave roll-off.

## Source correspondence

Corresponds to the Helmholtz filter operator and spectral transfer analysis in Section 4
(`template.tex`, lines 519, 680–737):

* Isotropic planar and one-dimensional Helmholtz filter operators (`\label{subsec:piso}`, line
  519): `helmholtzPlanarOp`, `helmholtzOneDimOp`,
  `helmholtzPlanarOp_eq_helmholtzWallFilter_of_fst_indep`, `helmholtzPlanarOp_comp_fst`.
* Oscillatory Dirichlet channel mode and spectral transfer factor (`\label{subsec:escudo}`,
  `\label{eq:escudo-transfer}` Eq. (6) line 691, and `\label{eq:escudo-medio}` Eq. (7) line 700):
  `transverseWavenumber`, `spectralTransfer`, `wideBoxTransfer`, `oscillatoryChannelPulse`,
  `filteredChannelPulse`, `filteredChannelPulse_pde_and_dirichlet`, `wideBoxTransfer_eq_half_iff`,
  `wideBoxTransfer_self_bounds`, `tendsto_wideBoxTransfer_quadratic_rolloff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_16442

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Planar and One-Dimensional Continuum Helmholtz Filter Operators -/

section HelmholtzOperators

/-- Isotropic planar Helmholtz differential operator `ū - α² Δ ū` acting on
`uBar : ℝ × ℝ → ℝ` at `q : ℝ × ℝ`. -/
noncomputable def helmholtzPlanarOp (α : ℝ) (uBar : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  uBar q - α ^ 2 * (partialFst (partialFst uBar) q + partialSnd (partialSnd uBar) q)

/-- Definitional unfolding of `helmholtzPlanarOp`. -/
theorem helmholtzPlanarOp_def (α : ℝ) (uBar : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    helmholtzPlanarOp α uBar q =
      uBar q - α ^ 2 * (partialFst (partialFst uBar) q + partialSnd (partialSnd uBar) q) := rfl

@[simp, grind =]
theorem helmholtzPlanarOp_apply (α : ℝ) (uBar : ℝ × ℝ → ℝ) (x y : ℝ) :
    helmholtzPlanarOp α uBar (x, y) =
      uBar (x, y) -
        α ^ 2 * (partialFst (partialFst uBar) (x, y) + partialSnd (partialSnd uBar) (x, y)) := rfl

@[simp]
theorem helmholtzPlanarOp_zero (uBar : ℝ × ℝ → ℝ) :
    helmholtzPlanarOp 0 uBar = uBar := by
  ext ⟨x, y⟩
  simp

private lemma partialFst_two_const_mul (c : ℝ) (F : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partialFst (partialFst (fun p ↦ c * F p)) q = c * partialFst (partialFst F) q := by
  have h1 : partialFst (fun p ↦ c * F p) = fun p ↦ c * partialFst F p :=
    funext fun p ↦ by simpa [smul_eq_mul] using partialFst_const_smul c F p
  rw [h1]
  simpa [smul_eq_mul] using partialFst_const_smul c (partialFst F) q

private lemma partialSnd_two_const_mul (c : ℝ) (F : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partialSnd (partialSnd (fun p ↦ c * F p)) q = c * partialSnd (partialSnd F) q := by
  have h1 : partialSnd (fun p ↦ c * F p) = fun p ↦ c * partialSnd F p :=
    funext fun p ↦ by simpa [smul_eq_mul] using partialSnd_const_smul c F p
  rw [h1]
  simpa [smul_eq_mul] using partialSnd_const_smul c (partialSnd F) q

@[simp]
theorem helmholtzPlanarOp_const_mul (α c : ℝ) (uBar : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    helmholtzPlanarOp α (fun p ↦ c * uBar p) q = c * helmholtzPlanarOp α uBar q := by
  rw [helmholtzPlanarOp_def, helmholtzPlanarOp_def, partialFst_two_const_mul,
    partialSnd_two_const_mul]
  ring

/-- Additivity of `helmholtzPlanarOp` on an open planar domain `Ω` for `C²` fields. -/
theorem helmholtzPlanarOp_add {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {u₁ u₂ : ℝ × ℝ → ℝ}
    (hu₁ : ContDiffOn ℝ 2 u₁ Ω) (hu₂ : ContDiffOn ℝ 2 u₂ Ω) (α : ℝ) {q : ℝ × ℝ} (hq : q ∈ Ω) :
    helmholtzPlanarOp α (fun p ↦ u₁ p + u₂ p) q =
      helmholtzPlanarOp α u₁ q + helmholtzPlanarOp α u₂ q := by
  have h2eq : (2 : WithTop ℕ∞) = 1 + 1 := rfl
  have hx_eq : EqOn (partialFst (fun p ↦ u₁ p + u₂ p))
      (fun p ↦ partialFst u₁ p + partialFst u₂ p) Ω := fun p hp ↦
    (hu₁.of_le (by norm_num)).partialFst_add (hu₂.of_le (by norm_num)) hΩ hp
  have hy_eq : EqOn (partialSnd (fun p ↦ u₁ p + u₂ p))
      (fun p ↦ partialSnd u₁ p + partialSnd u₂ p) Ω := fun p hp ↦
    (hu₁.of_le (by norm_num)).partialSnd_add (hu₂.of_le (by norm_num)) hΩ hp
  have hx2 : partialFst (partialFst (fun p ↦ u₁ p + u₂ p)) q =
      partialFst (partialFst u₁) q + partialFst (partialFst u₂) q := by
    rw [partialFst_congrOn hΩ hq hx_eq]
    exact ((h2eq ▸ hu₁).partialFst hΩ).partialFst_add ((h2eq ▸ hu₂).partialFst hΩ) hΩ hq
  have hy2 : partialSnd (partialSnd (fun p ↦ u₁ p + u₂ p)) q =
      partialSnd (partialSnd u₁) q + partialSnd (partialSnd u₂) q := by
    rw [partialSnd_congrOn hΩ hq hy_eq]
    exact ((h2eq ▸ hu₁).partialSnd hΩ).partialSnd_add ((h2eq ▸ hu₂).partialSnd hΩ) hΩ hq
  rw [helmholtzPlanarOp_def, helmholtzPlanarOp_def, helmholtzPlanarOp_def, hx2, hy2]
  ring

/-- Subtraction rule for `helmholtzPlanarOp` on an open planar domain `Ω` for `C²` fields. -/
theorem helmholtzPlanarOp_sub {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {u₁ u₂ : ℝ × ℝ → ℝ}
    (hu₁ : ContDiffOn ℝ 2 u₁ Ω) (hu₂ : ContDiffOn ℝ 2 u₂ Ω) (α : ℝ) {q : ℝ × ℝ} (hq : q ∈ Ω) :
    helmholtzPlanarOp α (fun p ↦ u₁ p - u₂ p) q =
      helmholtzPlanarOp α u₁ q - helmholtzPlanarOp α u₂ q := by
  have hneg : (fun p ↦ u₁ p - u₂ p) = fun p ↦ u₁ p + (-1 : ℝ) * u₂ p := by
    ext p; ring
  rw [hneg, helmholtzPlanarOp_add hΩ hu₁ (contDiffOn_const.mul hu₂) α hq,
    helmholtzPlanarOp_const_mul]
  ring

/-- The isotropic planar Helmholtz operator preserves `C^∞` smoothness (`ContDiffOn ℝ ∞`) on open
planar domains. -/
theorem contDiffOn_helmholtzPlanarOp {Ω : Set (ℝ × ℝ)} {uBar : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ uBar Ω) (hΩ : IsOpen Ω) (α : ℝ) :
    ContDiffOn ℝ ∞ (helmholtzPlanarOp α uBar) Ω := by
  have hx1 : ContDiffOn ℝ ∞ (partialFst uBar) Ω :=
    (show ContDiffOn ℝ (∞ + 1) uBar Ω by simpa using hu).partialFst hΩ
  have hx2 : ContDiffOn ℝ ∞ (partialFst (partialFst uBar)) Ω :=
    (show ContDiffOn ℝ (∞ + 1) (partialFst uBar) Ω by simpa using hx1).partialFst hΩ
  have hy1 : ContDiffOn ℝ ∞ (partialSnd uBar) Ω :=
    (show ContDiffOn ℝ (∞ + 1) uBar Ω by simpa using hu).partialSnd hΩ
  have hy2 : ContDiffOn ℝ ∞ (partialSnd (partialSnd uBar)) Ω :=
    (show ContDiffOn ℝ (∞ + 1) (partialSnd uBar) Ω by simpa using hy1).partialSnd hΩ
  exact hu.sub (contDiffOn_const.mul (hx2.add hy2))

/-- When `uBar : ℝ × ℝ → ℝ` is independent of the streamwise coordinate `x`, the isotropic planar
Helmholtz operator `helmholtzPlanarOp α uBar` coincides with the wall-normal boundary-layer filter
`helmholtzWallFilter α uBar`. -/
theorem helmholtzPlanarOp_eq_helmholtzWallFilter_of_fst_indep (α : ℝ) {uBar : ℝ × ℝ → ℝ}
    (hindep : ∀ x₁ x₂ y, uBar (x₁, y) = uBar (x₂, y)) (q : ℝ × ℝ) :
    helmholtzPlanarOp α uBar q = helmholtzWallFilter α uBar q := by
  have hx1 : partialFst uBar = 0 := by
    ext ⟨x, y⟩
    have hconst : (fun ξ ↦ uBar (ξ, y)) = fun _ ↦ uBar (0, y) := funext fun ξ ↦ hindep ξ 0 y
    rw [partialFst_def, hconst, deriv_const]
    rfl
  have hx2 : partialFst (partialFst uBar) q = 0 := by
    rw [hx1]
    exact partialFst_const 0 q
  rw [helmholtzPlanarOp_def, helmholtzWallFilter_def, hx2, zero_add]

/-- One-dimensional Helmholtz differential operator `ū - α² ū''` acting on `uBar : ℝ → ℝ` at
`x : ℝ`. -/
noncomputable def helmholtzOneDimOp (α : ℝ) (uBar : ℝ → ℝ) (x : ℝ) : ℝ :=
  uBar x - α ^ 2 * deriv (deriv uBar) x

/-- Definitional unfolding of `helmholtzOneDimOp`. -/
theorem helmholtzOneDimOp_def (α : ℝ) (uBar : ℝ → ℝ) (x : ℝ) :
    helmholtzOneDimOp α uBar x = uBar x - α ^ 2 * deriv (deriv uBar) x := rfl

@[simp]
theorem helmholtzOneDimOp_zero (uBar : ℝ → ℝ) :
    helmholtzOneDimOp 0 uBar = uBar := by
  ext x
  simp [helmholtzOneDimOp_def]

@[simp]
theorem helmholtzOneDimOp_const_mul (α c : ℝ) (uBar : ℝ → ℝ) (x : ℝ) :
    helmholtzOneDimOp α (fun y ↦ c * uBar y) x = c * helmholtzOneDimOp α uBar x := by
  have hd1 : deriv (fun y ↦ c * uBar y) = fun y ↦ c * deriv uBar y :=
    funext fun _ ↦ deriv_const_mul_field c
  rw [helmholtzOneDimOp_def, helmholtzOneDimOp_def, hd1, deriv_const_mul_field]
  ring

@[simp]
theorem helmholtzOneDimOp_neg (α : ℝ) (uBar : ℝ → ℝ) (x : ℝ) :
    helmholtzOneDimOp α (fun y ↦ -uBar y) x = -helmholtzOneDimOp α uBar x := by
  simpa using helmholtzOneDimOp_const_mul α (-1) uBar x

/-- Additivity of `helmholtzOneDimOp` at `x` for functions `C²` at `x`. -/
theorem helmholtzOneDimOp_add {α : ℝ} {u₁ u₂ : ℝ → ℝ} {x : ℝ}
    (hu₁ : ContDiffAt ℝ 2 u₁ x) (hu₂ : ContDiffAt ℝ 2 u₂ x) :
    helmholtzOneDimOp α (fun y ↦ u₁ y + u₂ y) x =
      helmholtzOneDimOp α u₁ x + helmholtzOneDimOp α u₂ x := by
  have hd : deriv (deriv (fun y ↦ u₁ y + u₂ y)) x =
      deriv (deriv u₁) x + deriv (deriv u₂) x := by
    simpa [iteratedDeriv_succ] using iteratedDeriv_fun_add (n := 2) hu₁ hu₂
  rw [helmholtzOneDimOp_def, helmholtzOneDimOp_def, helmholtzOneDimOp_def, hd]
  ring

/-- Subtraction rule for `helmholtzOneDimOp` at `x` for functions `C²` at `x`. -/
theorem helmholtzOneDimOp_sub {α : ℝ} {u₁ u₂ : ℝ → ℝ} {x : ℝ}
    (hu₁ : ContDiffAt ℝ 2 u₁ x) (hu₂ : ContDiffAt ℝ 2 u₂ x) :
    helmholtzOneDimOp α (fun y ↦ u₁ y - u₂ y) x =
      helmholtzOneDimOp α u₁ x - helmholtzOneDimOp α u₂ x := by
  have hneg : (fun y ↦ u₁ y - u₂ y) = fun y ↦ u₁ y + (-1 : ℝ) * u₂ y := by
    ext y; ring
  rw [hneg, helmholtzOneDimOp_add hu₁ (contDiffAt_const.mul hu₂), helmholtzOneDimOp_const_mul]
  ring

/-- Evaluating `helmholtzPlanarOp α` on a purely streamwise profile `p ↦ f p.1` reduces to
`helmholtzOneDimOp α f`. -/
@[simp]
theorem helmholtzPlanarOp_comp_fst (α : ℝ) (f : ℝ → ℝ) (q : ℝ × ℝ) :
    helmholtzPlanarOp α (fun p : ℝ × ℝ ↦ f p.1) q = helmholtzOneDimOp α f q.1 := by
  have hx1 : partialFst (fun p : ℝ × ℝ ↦ f p.1) = fun p ↦ deriv f p.1 :=
    funext (partialFst_comp_fst f)
  have hx2 : partialFst (partialFst (fun p : ℝ × ℝ ↦ f p.1)) q = deriv (deriv f) q.1 := by
    rw [hx1, partialFst_comp_fst]
  have hy1 : partialSnd (fun p : ℝ × ℝ ↦ f p.1) = 0 :=
    funext (partialSnd_comp_fst f)
  have hy2 : partialSnd (partialSnd (fun p : ℝ × ℝ ↦ f p.1)) q = 0 := by
    rw [hy1]
    exact partialSnd_const 0 q
  rw [helmholtzPlanarOp_def, helmholtzOneDimOp_def, hx2, hy2, add_zero]

end HelmholtzOperators

/-! ### 2. Prescribed Oscillatory Channel Mode and Spectral Transfer Roll-Off -/

section SpectralTransfer

/-- Fundamental transverse Dirichlet wavenumber `k_y = π / (2 R)` of the channel `[-R, R]`. -/
noncomputable def transverseWavenumber (R : ℝ) : ℝ :=
  Real.pi / (2 * R)

/-- Definitional unfolding of `transverseWavenumber`. -/
theorem transverseWavenumber_def (R : ℝ) :
    transverseWavenumber R = Real.pi / (2 * R) := rfl

/-- Exact spectral transfer factor `1 / (1 + (2π α / λ)² + α² k_y²)` of an oscillatory pulse of
streamwise wavelength `lam` in a Dirichlet channel of half-width `R` under Helmholtz filter width
`α`. -/
noncomputable def spectralTransfer (α lam R : ℝ) : ℝ :=
  1 / (1 + (2 * Real.pi * α / lam) ^ 2 + α ^ 2 * transverseWavenumber R ^ 2)

/-- Definitional unfolding of `spectralTransfer`. -/
theorem spectralTransfer_def (α lam R : ℝ) :
    spectralTransfer α lam R =
      1 / (1 + (2 * Real.pi * α / lam) ^ 2 + α ^ 2 * transverseWavenumber R ^ 2) := rfl

@[simp, grind =]
theorem spectralTransfer_zero_left (lam R : ℝ) :
    spectralTransfer 0 lam R = 1 := by
  simp [spectralTransfer_def]

/-- Wide-box (`k_y → 0`) spectral transfer factor `1 / (1 + (2π α / λ)²)`. -/
noncomputable def wideBoxTransfer (α lam : ℝ) : ℝ :=
  1 / (1 + (2 * Real.pi * α / lam) ^ 2)

/-- Definitional unfolding of `wideBoxTransfer`. -/
theorem wideBoxTransfer_def (α lam : ℝ) :
    wideBoxTransfer α lam = 1 / (1 + (2 * Real.pi * α / lam) ^ 2) := rfl

@[simp, grind =]
theorem wideBoxTransfer_zero_left (lam : ℝ) :
    wideBoxTransfer 0 lam = 1 := by
  simp [wideBoxTransfer_def]

/-- Prescribed two-dimensional oscillatory channel pulse
`u(x, y) = A_raw sin(2π x / λ) cos(k_y y)` with amplitude `Araw`, streamwise wavelength `lam`, and
channel half-width `R`. -/
noncomputable def oscillatoryChannelPulse (Araw lam R : ℝ) (q : ℝ × ℝ) : ℝ :=
  Araw * Real.sin (2 * Real.pi * q.1 / lam) * Real.cos (transverseWavenumber R * q.2)

/-- Definitional unfolding of `oscillatoryChannelPulse`. -/
theorem oscillatoryChannelPulse_def (Araw lam R : ℝ) (q : ℝ × ℝ) :
    oscillatoryChannelPulse Araw lam R q =
      Araw * Real.sin (2 * Real.pi * q.1 / lam) * Real.cos (transverseWavenumber R * q.2) := rfl

@[simp, grind =]
theorem oscillatoryChannelPulse_apply (Araw lam R x y : ℝ) :
    oscillatoryChannelPulse Araw lam R (x, y) =
      Araw * Real.sin (2 * Real.pi * x / lam) * Real.cos (transverseWavenumber R * y) := rfl

/-- Helmholtz-filtered oscillatory channel response
`ū(x, y) = spectralTransfer α lam R * oscillatoryChannelPulse Araw lam R (x, y)`. -/
noncomputable def filteredChannelPulse (α Araw lam R : ℝ) (q : ℝ × ℝ) : ℝ :=
  spectralTransfer α lam R * oscillatoryChannelPulse Araw lam R q

/-- Definitional unfolding of `filteredChannelPulse`. -/
theorem filteredChannelPulse_def (α Araw lam R : ℝ) (q : ℝ × ℝ) :
    filteredChannelPulse α Araw lam R q =
      spectralTransfer α lam R * oscillatoryChannelPulse Araw lam R q := rfl

@[simp, grind =]
theorem filteredChannelPulse_apply (α Araw lam R x y : ℝ) :
    filteredChannelPulse α Araw lam R (x, y) =
      spectralTransfer α lam R * oscillatoryChannelPulse Araw lam R (x, y) := rfl

@[simp]
theorem filteredChannelPulse_zero_left (Araw lam R : ℝ) :
    filteredChannelPulse 0 Araw lam R = oscillatoryChannelPulse Araw lam R := by
  ext ⟨x, y⟩
  simp

/-- One-dimensional wide-box oscillatory pulse `u(x) = A_raw sin(2π x / λ)`. -/
noncomputable def oscillatoryPulse1D (Araw lam : ℝ) (x : ℝ) : ℝ :=
  Araw * Real.sin (2 * Real.pi * x / lam)

/-- Definitional unfolding of `oscillatoryPulse1D`. -/
theorem oscillatoryPulse1D_def (Araw lam x : ℝ) :
    oscillatoryPulse1D Araw lam x = Araw * Real.sin (2 * Real.pi * x / lam) := rfl

/-- One-dimensional Helmholtz-filtered pulse
`ū_∞(x) = wideBoxTransfer α lam * oscillatoryPulse1D Araw lam x`. -/
noncomputable def filteredPulse1D (α Araw lam : ℝ) (x : ℝ) : ℝ :=
  wideBoxTransfer α lam * oscillatoryPulse1D Araw lam x

/-- Definitional unfolding of `filteredPulse1D`. -/
theorem filteredPulse1D_def (α Araw lam x : ℝ) :
    filteredPulse1D α Araw lam x = wideBoxTransfer α lam * oscillatoryPulse1D Araw lam x := rfl

@[simp]
theorem filteredPulse1D_zero_left (Araw lam : ℝ) :
    filteredPulse1D 0 Araw lam = oscillatoryPulse1D Araw lam := by
  ext x
  simp [filteredPulse1D_def]

/-- First derivative of the one-dimensional oscillatory pulse `oscillatoryPulse1D Araw lam`. -/
theorem deriv_oscillatoryPulse1D (Araw lam x : ℝ) :
    deriv (oscillatoryPulse1D Araw lam) x =
      Araw * (2 * Real.pi / lam) * Real.cos (2 * Real.pi * x / lam) := by
  have lin : HasDerivAt (fun ξ : ℝ ↦ (2 * Real.pi / lam) * ξ) ((2 * Real.pi / lam) * 1) x :=
    (hasDerivAt_id x).const_mul (2 * Real.pi / lam)
  have hfn : oscillatoryPulse1D Araw lam = fun ξ ↦ Araw * Real.sin ((2 * Real.pi / lam) * ξ) := by
    ext ξ
    rw [oscillatoryPulse1D_def]
    ring_nf
  have hd : HasDerivAt (fun ξ ↦ Araw * Real.sin ((2 * Real.pi / lam) * ξ))
      (Araw * (Real.cos ((2 * Real.pi / lam) * x) * ((2 * Real.pi / lam) * 1))) x :=
    (lin.sin).const_mul Araw
  rw [hfn, hd.deriv]
  ring_nf

/-- Second derivative eigenfunction identity for `oscillatoryPulse1D Araw lam`. -/
theorem deriv_deriv_oscillatoryPulse1D (Araw lam x : ℝ) :
    deriv (deriv (oscillatoryPulse1D Araw lam)) x =
      -(2 * Real.pi / lam) ^ 2 * oscillatoryPulse1D Araw lam x := by
  have h1 : deriv (oscillatoryPulse1D Araw lam) =
      fun ξ ↦ (Araw * (2 * Real.pi / lam)) * Real.cos ((2 * Real.pi / lam) * ξ) := by
    ext ξ
    rw [deriv_oscillatoryPulse1D]
    ring_nf
  have lin : HasDerivAt (fun ξ : ℝ ↦ (2 * Real.pi / lam) * ξ) ((2 * Real.pi / lam) * 1) x :=
    (hasDerivAt_id x).const_mul (2 * Real.pi / lam)
  have hd : HasDerivAt
      (fun ξ ↦ (Araw * (2 * Real.pi / lam)) * Real.cos ((2 * Real.pi / lam) * ξ))
      ((Araw * (2 * Real.pi / lam)) *
        (-Real.sin ((2 * Real.pi / lam) * x) * ((2 * Real.pi / lam) * 1))) x :=
    (lin.cos).const_mul (Araw * (2 * Real.pi / lam))
  rw [h1, hd.deriv, oscillatoryPulse1D_def]
  ring_nf

/-- First streamwise partial derivative of `oscillatoryChannelPulse Araw lam R`. -/
theorem partialFst_oscillatoryChannelPulse (Araw lam R : ℝ) (q : ℝ × ℝ) :
    partialFst (oscillatoryChannelPulse Araw lam R) q =
      (2 * Real.pi / lam) * Araw * Real.cos (2 * Real.pi * q.1 / lam) *
        Real.cos (transverseWavenumber R * q.2) := by
  rcases q with ⟨x, y⟩
  have hfn : (fun ξ ↦ oscillatoryChannelPulse Araw lam R (ξ, y)) =
      fun ξ ↦ Real.cos (transverseWavenumber R * y) * oscillatoryPulse1D Araw lam ξ := by
    ext ξ
    rw [oscillatoryChannelPulse_apply, oscillatoryPulse1D_def]
    ring
  rw [partialFst_def, hfn, deriv_const_mul_field, deriv_oscillatoryPulse1D]
  ring

/-- Second streamwise partial derivative eigenfunction identity for
`oscillatoryChannelPulse Araw lam R`. -/
theorem partialFst_partialFst_oscillatoryChannelPulse (Araw lam R : ℝ) (q : ℝ × ℝ) :
    partialFst (partialFst (oscillatoryChannelPulse Araw lam R)) q =
      -(2 * Real.pi / lam) ^ 2 * oscillatoryChannelPulse Araw lam R q := by
  rcases q with ⟨x, y⟩
  have h1 : partialFst (oscillatoryChannelPulse Araw lam R) =
      fun p ↦ Real.cos (transverseWavenumber R * p.2) *
        deriv (oscillatoryPulse1D Araw lam) p.1 := by
    ext ⟨ξ, η⟩; rw [partialFst_oscillatoryChannelPulse, deriv_oscillatoryPulse1D]; ring
  rw [h1, partialFst_def]
  dsimp only
  rw [deriv_const_mul_field, deriv_deriv_oscillatoryPulse1D,
    oscillatoryChannelPulse_apply, oscillatoryPulse1D_def]
  ring

/-- First wall-normal partial derivative of `oscillatoryChannelPulse Araw lam R`. -/
theorem partialSnd_oscillatoryChannelPulse (Araw lam R : ℝ) (q : ℝ × ℝ) :
    partialSnd (oscillatoryChannelPulse Araw lam R) q =
      -transverseWavenumber R * Araw * Real.sin (2 * Real.pi * q.1 / lam) *
        Real.sin (transverseWavenumber R * q.2) := by
  rcases q with ⟨x, y⟩
  have lin : HasDerivAt (fun η : ℝ ↦ transverseWavenumber R * η)
      (transverseWavenumber R * 1) y :=
    (hasDerivAt_id y).const_mul (transverseWavenumber R)
  have hd : HasDerivAt (fun η ↦ oscillatoryChannelPulse Araw lam R (x, η))
      ((Araw * Real.sin (2 * Real.pi * x / lam)) *
        (-Real.sin (transverseWavenumber R * y) * (transverseWavenumber R * 1))) y :=
    (lin.cos).const_mul (Araw * Real.sin (2 * Real.pi * x / lam))
  rw [partialSnd_def, hd.deriv]
  ring

/-- Second wall-normal partial derivative eigenfunction identity for
`oscillatoryChannelPulse Araw lam R`. -/
theorem partialSnd_partialSnd_oscillatoryChannelPulse (Araw lam R : ℝ) (q : ℝ × ℝ) :
    partialSnd (partialSnd (oscillatoryChannelPulse Araw lam R)) q =
      -(transverseWavenumber R ^ 2) * oscillatoryChannelPulse Araw lam R q := by
  rcases q with ⟨x, y⟩
  have h1 : partialSnd (oscillatoryChannelPulse Araw lam R) =
      fun p ↦ (-transverseWavenumber R * Araw * Real.sin (2 * Real.pi * p.1 / lam)) *
        Real.sin (transverseWavenumber R * p.2) :=
    funext (partialSnd_oscillatoryChannelPulse Araw lam R)
  have lin : HasDerivAt (fun η : ℝ ↦ transverseWavenumber R * η)
      (transverseWavenumber R * 1) y :=
    (hasDerivAt_id y).const_mul (transverseWavenumber R)
  have hd : HasDerivAt
      (fun η ↦ (-transverseWavenumber R * Araw * Real.sin (2 * Real.pi * x / lam)) *
        Real.sin (transverseWavenumber R * η))
      ((-transverseWavenumber R * Araw * Real.sin (2 * Real.pi * x / lam)) *
        (Real.cos (transverseWavenumber R * y) * (transverseWavenumber R * 1))) y :=
    (lin.sin).const_mul (-transverseWavenumber R * Araw * Real.sin (2 * Real.pi * x / lam))
  rw [h1, partialSnd_def, hd.deriv, oscillatoryChannelPulse_apply]
  ring

/-- First derivative of the one-dimensional Helmholtz-filtered pulse
`filteredPulse1D α Araw lam`. -/
theorem deriv_filteredPulse1D (α Araw lam x : ℝ) :
    deriv (filteredPulse1D α Araw lam) x =
      wideBoxTransfer α lam * deriv (oscillatoryPulse1D Araw lam) x := by
  have hfn : filteredPulse1D α Araw lam =
      fun y ↦ wideBoxTransfer α lam * oscillatoryPulse1D Araw lam y :=
    funext (filteredPulse1D_def α Araw lam)
  rw [hfn, deriv_const_mul_field]

/-- Second derivative of the one-dimensional Helmholtz-filtered pulse
`filteredPulse1D α Araw lam`. -/
theorem deriv_deriv_filteredPulse1D (α Araw lam x : ℝ) :
    deriv (deriv (filteredPulse1D α Araw lam)) x =
      wideBoxTransfer α lam * deriv (deriv (oscillatoryPulse1D Araw lam)) x := by
  have h1 : deriv (filteredPulse1D α Araw lam) =
      fun y ↦ wideBoxTransfer α lam * deriv (oscillatoryPulse1D Araw lam) y :=
    funext (deriv_filteredPulse1D α Araw lam)
  rw [h1, deriv_const_mul_field]

/-- First streamwise partial derivative of the Helmholtz-filtered channel pulse
`filteredChannelPulse α Araw lam R`. -/
theorem partialFst_filteredChannelPulse (α Araw lam R : ℝ) (q : ℝ × ℝ) :
    partialFst (filteredChannelPulse α Araw lam R) q =
      spectralTransfer α lam R * partialFst (oscillatoryChannelPulse Araw lam R) q := by
  have hfn : filteredChannelPulse α Araw lam R =
      fun p ↦ spectralTransfer α lam R * oscillatoryChannelPulse Araw lam R p :=
    funext (filteredChannelPulse_def α Araw lam R)
  rw [hfn]
  simpa [smul_eq_mul] using
    partialFst_const_smul (spectralTransfer α lam R) (oscillatoryChannelPulse Araw lam R) q

/-- Second streamwise partial derivative of the Helmholtz-filtered channel pulse
`filteredChannelPulse α Araw lam R`. -/
theorem partialFst_partialFst_filteredChannelPulse (α Araw lam R : ℝ) (q : ℝ × ℝ) :
    partialFst (partialFst (filteredChannelPulse α Araw lam R)) q =
      spectralTransfer α lam R *
        partialFst (partialFst (oscillatoryChannelPulse Araw lam R)) q := by
  have hfn : filteredChannelPulse α Araw lam R =
      fun p ↦ spectralTransfer α lam R * oscillatoryChannelPulse Araw lam R p :=
    funext (filteredChannelPulse_def α Araw lam R)
  rw [hfn, partialFst_two_const_mul]

/-- Second wall-normal partial derivative of the Helmholtz-filtered channel pulse
`filteredChannelPulse α Araw lam R`. -/
theorem partialSnd_partialSnd_filteredChannelPulse (α Araw lam R : ℝ) (q : ℝ × ℝ) :
    partialSnd (partialSnd (filteredChannelPulse α Araw lam R)) q =
      spectralTransfer α lam R *
        partialSnd (partialSnd (oscillatoryChannelPulse Araw lam R)) q := by
  have hfn : filteredChannelPulse α Araw lam R =
      fun p ↦ spectralTransfer α lam R * oscillatoryChannelPulse Araw lam R p :=
    funext (filteredChannelPulse_def α Araw lam R)
  rw [hfn, partialSnd_two_const_mul]

/-- Exact PDE inversion and homogeneous Dirichlet wall vanishing of `filteredChannelPulse`: for
`0 < R`, `filteredChannelPulse α Araw lam R` is globally `C^∞`, satisfies
`helmholtzPlanarOp α ū = u` everywhere on `ℝ × ℝ`, and vanishes identically on both channel walls
`y = R` and `y = -R`. -/
theorem filteredChannelPulse_pde_and_dirichlet {R : ℝ} (hR : 0 < R) (α Araw lam : ℝ) :
    ContDiff ℝ ∞ (filteredChannelPulse α Araw lam R) ∧
      (∀ q : ℝ × ℝ,
        helmholtzPlanarOp α (filteredChannelPulse α Araw lam R) q =
          oscillatoryChannelPulse Araw lam R q) ∧
      (∀ x : ℝ,
        filteredChannelPulse α Araw lam R (x, R) = 0 ∧
          filteredChannelPulse α Araw lam R (x, -R) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have hsin : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ Real.sin (2 * Real.pi * q.1 / lam)) :=
      Real.contDiff_sin.comp ((contDiff_const.mul contDiff_fst).div_const lam)
    have hcos : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ Real.cos (transverseWavenumber R * q.2)) :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)
    exact contDiff_const.mul ((contDiff_const.mul hsin).mul hcos)
  · intro q
    have hden : 0 < 1 + (2 * Real.pi * α / lam) ^ 2 + α ^ 2 * transverseWavenumber R ^ 2 := by
      positivity
    have hmul : spectralTransfer α lam R *
        (1 + (2 * Real.pi * α / lam) ^ 2 + α ^ 2 * transverseWavenumber R ^ 2) = 1 := by
      rw [spectralTransfer_def, one_div_mul_cancel hden.ne']
    rw [funext (filteredChannelPulse_def α Araw lam R),
      helmholtzPlanarOp_const_mul, helmholtzPlanarOp_def,
      partialFst_partialFst_oscillatoryChannelPulse,
      partialSnd_partialSnd_oscillatoryChannelPulse]
    calc
      spectralTransfer α lam R *
          (oscillatoryChannelPulse Araw lam R q -
            α ^ 2 * (-(2 * Real.pi / lam) ^ 2 * oscillatoryChannelPulse Araw lam R q +
              -(transverseWavenumber R ^ 2) * oscillatoryChannelPulse Araw lam R q)) =
        (spectralTransfer α lam R *
          (1 + (2 * Real.pi * α / lam) ^ 2 + α ^ 2 * transverseWavenumber R ^ 2)) *
          oscillatoryChannelPulse Araw lam R q := by ring
      _ = oscillatoryChannelPulse Araw lam R q := by rw [hmul, one_mul]
  · intro x
    have hR0 : R ≠ 0 := hR.ne'
    have hpos : transverseWavenumber R * R = Real.pi / 2 := by
      rw [transverseWavenumber_def]
      field_simp [hR0]
    have hneg : transverseWavenumber R * (-R) = -(Real.pi / 2) := by
      rw [transverseWavenumber_def]
      field_simp [hR0]
    simp [filteredChannelPulse_apply, oscillatoryChannelPulse_apply, hpos, hneg]

/-- One-dimensional wide-box counterpart: `filteredPulse1D α Araw lam` is globally `C^∞` and
solves `helmholtzOneDimOp α (filteredPulse1D α Araw lam) x = oscillatoryPulse1D Araw lam x` for
all `x : ℝ`. -/
theorem helmholtzOneDimOp_filteredPulse1D (α Araw lam : ℝ) :
    ContDiff ℝ ∞ (filteredPulse1D α Araw lam) ∧
      ∀ x : ℝ, helmholtzOneDimOp α (filteredPulse1D α Araw lam) x =
        oscillatoryPulse1D Araw lam x := by
  refine ⟨?_, ?_⟩
  · have hsin : ContDiff ℝ ∞ (fun x : ℝ ↦ Real.sin (2 * Real.pi * x / lam)) :=
      Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const lam)
    exact contDiff_const.mul (contDiff_const.mul hsin)
  · intro x
    have hden : 0 < 1 + (2 * Real.pi * α / lam) ^ 2 := by positivity
    have hmul : wideBoxTransfer α lam * (1 + (2 * Real.pi * α / lam) ^ 2) = 1 := by
      rw [wideBoxTransfer_def, one_div_mul_cancel hden.ne']
    rw [funext (filteredPulse1D_def α Araw lam),
      helmholtzOneDimOp_const_mul, helmholtzOneDimOp_def, deriv_deriv_oscillatoryPulse1D]
    calc
      wideBoxTransfer α lam *
          (oscillatoryPulse1D Araw lam x -
            α ^ 2 * (-(2 * Real.pi / lam) ^ 2 * oscillatoryPulse1D Araw lam x)) =
        (wideBoxTransfer α lam * (1 + (2 * Real.pi * α / lam) ^ 2)) *
          oscillatoryPulse1D Araw lam x := by ring
      _ = oscillatoryPulse1D Araw lam x := by rw [hmul, one_mul]

/-- Nonnegative domination `0 < spectralTransfer α lam R ≤ wideBoxTransfer α lam ≤ 1` for all real
parameters `α, lam, R`. -/
theorem spectralTransfer_le_wideBoxTransfer (α lam R : ℝ) :
    0 < spectralTransfer α lam R ∧ spectralTransfer α lam R ≤ wideBoxTransfer α lam := by
  have hd1 : 0 < 1 + (2 * Real.pi * α / lam) ^ 2 := by positivity
  have hd2 : 1 + (2 * Real.pi * α / lam) ^ 2 ≤
      1 + (2 * Real.pi * α / lam) ^ 2 + α ^ 2 * transverseWavenumber R ^ 2 :=
    le_add_of_nonneg_right (by positivity)
  refine ⟨by rw [spectralTransfer_def]; positivity, ?_⟩
  rw [spectralTransfer_def, wideBoxTransfer_def]
  exact one_div_le_one_div_of_le hd1 hd2

/-- Strict chain `0 < spectralTransfer α lam R < wideBoxTransfer α lam < 1` for `0 < α`,
`0 < lam`, and `0 < R`. -/
theorem spectralTransfer_pos_and_lt {α lam R : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hR : 0 < R) :
    0 < spectralTransfer α lam R ∧
      spectralTransfer α lam R < wideBoxTransfer α lam ∧
      wideBoxTransfer α lam < 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hky : 0 < transverseWavenumber R := by rw [transverseWavenumber_def]; positivity
  have hkx : 0 < 2 * Real.pi * α / lam := by positivity
  have hd1 : 1 < 1 + (2 * Real.pi * α / lam) ^ 2 := by
    linarith [sq_pos_of_pos hkx]
  have hd2 : 1 + (2 * Real.pi * α / lam) ^ 2 <
      1 + (2 * Real.pi * α / lam) ^ 2 + α ^ 2 * transverseWavenumber R ^ 2 := by
    have hpos : 0 < α ^ 2 * transverseWavenumber R ^ 2 := by positivity
    linarith
  refine ⟨(spectralTransfer_le_wideBoxTransfer α lam R).1, ?_, ?_⟩
  · rw [spectralTransfer_def, wideBoxTransfer_def]
    exact one_div_lt_one_div_of_lt (by linarith) hd2
  · rw [wideBoxTransfer_def]
    exact (div_lt_one (by linarith)).mpr hd1

/-- Wide-box limit (`R → +∞`): as the channel half-width `R` grows without bound,
`spectralTransfer α lam R` converges to `wideBoxTransfer α lam`. -/
theorem tendsto_spectralTransfer_wideBox (α lam : ℝ) :
    Tendsto (fun R ↦ spectralTransfer α lam R) atTop (𝓝 (wideBoxTransfer α lam)) := by
  have h2R : Tendsto (fun R : ℝ ↦ 2 * R) atTop atTop :=
    tendsto_id.const_mul_atTop zero_lt_two
  have hky : Tendsto transverseWavenumber atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h2R
  have hsq : Tendsto (fun R ↦ α ^ 2 * transverseWavenumber R ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (hky.pow 2)
  have hden : Tendsto
      (fun R ↦ 1 + (2 * Real.pi * α / lam) ^ 2 + α ^ 2 * transverseWavenumber R ^ 2)
      atTop (𝓝 (1 + (2 * Real.pi * α / lam) ^ 2)) := by
    simpa using tendsto_const_nhds.add hsq
  have hne : 1 + (2 * Real.pi * α / lam) ^ 2 ≠ 0 := by positivity
  exact tendsto_const_nhds.div hden hne

/-- For `0 < α`, `wideBoxTransfer α` is strictly increasing in wavelength on `(0, ∞)`. -/
theorem strictMonoOn_wideBoxTransfer {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (wideBoxTransfer α) (Set.Ioi 0) := by
  intro lam₁ h₁ lam₂ h₂ hlt
  rw [Set.mem_Ioi] at h₁ h₂
  have hc : 0 < 2 * Real.pi * α := by positivity [Real.pi_pos]
  have hdiv : 2 * Real.pi * α / lam₂ < 2 * Real.pi * α / lam₁ :=
    div_lt_div_of_pos_left hc h₁ hlt
  have hsq : (2 * Real.pi * α / lam₂) ^ 2 < (2 * Real.pi * α / lam₁) ^ 2 :=
    pow_lt_pow_left₀ hdiv (by positivity) two_ne_zero
  rw [wideBoxTransfer_def, wideBoxTransfer_def]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- For `0 < α` and any `R : ℝ`, `lam ↦ spectralTransfer α lam R` is strictly increasing on
`(0, ∞)`. -/
theorem strictMonoOn_spectralTransfer {α : ℝ} (hα : 0 < α) (R : ℝ) :
    StrictMonoOn (fun lam ↦ spectralTransfer α lam R) (Set.Ioi 0) := by
  intro lam₁ h₁ lam₂ h₂ hlt
  rw [Set.mem_Ioi] at h₁ h₂
  have hc : 0 < 2 * Real.pi * α := by positivity [Real.pi_pos]
  have hdiv : 2 * Real.pi * α / lam₂ < 2 * Real.pi * α / lam₁ :=
    div_lt_div_of_pos_left hc h₁ hlt
  have hsq : (2 * Real.pi * α / lam₂) ^ 2 < (2 * Real.pi * α / lam₁) ^ 2 :=
    pow_lt_pow_left₀ hdiv (by positivity) two_ne_zero
  dsimp only
  rw [spectralTransfer_def, spectralTransfer_def]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- Half-transmission wavelength characterization: for `0 < α` and `0 < lam`,
`wideBoxTransfer α lam = 1 / 2` if and only if `lam = 2 * Real.pi * α` (equivalently wavenumber
`2 * Real.pi / lam = 1 / α`). -/
theorem wideBoxTransfer_eq_half_iff {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    (wideBoxTransfer α lam = 1 / 2 ↔ lam = 2 * Real.pi * α) ∧
      (2 * Real.pi / lam = 1 / α ↔ lam = 2 * Real.pi * α) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 1 + (2 * Real.pi * α / lam) ^ 2 ≠ 0 := by positivity
  have hlam0 : lam ≠ 0 := hlam.ne'
  have hα0 : α ≠ 0 := hα.ne'
  refine ⟨?_, ?_⟩
  · rw [wideBoxTransfer_def]
    constructor
    · intro h
      set κ := 2 * Real.pi * α / lam
      have hdenκ : 1 + κ ^ 2 ≠ 0 := by positivity
      have hsq : κ ^ 2 = 1 := by
        field_simp [hdenκ] at h
        linarith
      have hpos : 0 < κ := by dsimp [κ]; positivity
      have h1 : κ = 1 := (sq_eq_one_iff.mp hsq).resolve_right (by linarith)
      exact (div_eq_one_iff_eq hlam0).mp h1 |>.symm
    · rintro rfl
      have hcancel : 2 * Real.pi * α / (2 * Real.pi * α) = 1 :=
        div_self (by positivity)
      rw [hcancel]
      norm_num
  · constructor
    · intro h
      field_simp [hlam0, hα0] at h
      linarith
    · rintro rfl
      field_simp [hα0, hpi.ne']

/-- Exact value `1 / (1 + 4π²)` and tight decimal enclosure `(0.024, 0.025)` (`≈ 2.5%`
transmission, in particular `< 3 / 100`) of `wideBoxTransfer α α` at wavelength `lam = α`
(`0 < α`). -/
theorem wideBoxTransfer_self_bounds {α : ℝ} (hα : 0 < α) :
    wideBoxTransfer α α = 1 / (1 + 4 * Real.pi ^ 2) ∧
      (24 : ℝ) / 1000 < wideBoxTransfer α α ∧
      wideBoxTransfer α α < (25 : ℝ) / 1000 ∧
      wideBoxTransfer α α < (3 : ℝ) / 100 := by
  have heq : wideBoxTransfer α α = 1 / (1 + 4 * Real.pi ^ 2) := by
    rw [wideBoxTransfer_def, mul_div_cancel_right₀ _ hα.ne']
    ring_nf
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hden_lo : (40 : ℝ) < 1 + 4 * Real.pi ^ 2 := by nlinarith
  have hden_hi : 1 + 4 * Real.pi ^ 2 < (125 : ℝ) / 3 := by nlinarith
  have hlo : (24 : ℝ) / 1000 < 1 / (1 + 4 * Real.pi ^ 2) := by
    have h24 : (24 : ℝ) / 1000 = 1 / ((125 : ℝ) / 3) := by norm_num
    rw [h24]
    exact one_div_lt_one_div_of_lt (by positivity) hden_hi
  have hhi : 1 / (1 + 4 * Real.pi ^ 2) < (25 : ℝ) / 1000 := by
    have h25 : (25 : ℝ) / 1000 = 1 / (40 : ℝ) := by norm_num
    rw [h25]
    exact one_div_lt_one_div_of_lt (by norm_num) hden_lo
  refine ⟨heq, heq ▸ hlo, heq ▸ hhi, ?_⟩
  linarith [heq ▸ hhi]

/-- Quadratic short-wave roll-off (`lam → 0⁺`): for `0 < α`, `wideBoxTransfer α lam` is
asymptotic to `(lam / (2π α))²` as `lam → 0⁺`. -/
theorem tendsto_wideBoxTransfer_quadratic_rolloff {α : ℝ} (hα : 0 < α) :
    Tendsto (fun lam ↦ wideBoxTransfer α lam / (lam / (2 * Real.pi * α)) ^ 2)
      (𝓝[>] 0) (𝓝 1) := by
  have hc0 : 2 * Real.pi * α ≠ 0 := by positivity [Real.pi_pos]
  have hev : (fun lam : ℝ ↦ 1 / ((lam / (2 * Real.pi * α)) ^ 2 + 1)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun lam ↦ wideBoxTransfer α lam / (lam / (2 * Real.pi * α)) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    have hlam0 : lam ≠ 0 := hlam.ne'
    rw [wideBoxTransfer_def]
    field_simp [hlam0, hc0]
  have hcont : ContinuousAt (fun lam : ℝ ↦ 1 / ((lam / (2 * Real.pi * α)) ^ 2 + 1)) 0 := by
    refine ContinuousAt.div continuousAt_const ?_ (by norm_num)
    exact (((continuous_id.div_const (2 * Real.pi * α)).pow 2).add continuous_const).continuousAt
  have hlim : Tendsto (fun lam : ℝ ↦ 1 / ((lam / (2 * Real.pi * α)) ^ 2 + 1))
      (𝓝[>] 0) (𝓝 1) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact hlim.congr' hev

end SpectralTransfer

end Papers.arxiv_2609_16442
