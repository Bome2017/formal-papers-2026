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

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Wall-Normal Taylor Recurrence for Leray-$\alpha$ Boundary Layers

This module formalizes the Goldstein wall-normal Taylor coefficient algebra, viscous Helmholtz
expansion, convective Cauchy product, and fourth-order triangular coefficient recurrence for the
steady incompressible Leray-$\alpha$ boundary-layer momentum system from Section 3 of
C. Valencia-Negrete, J. Flores, M. Perez, M. Romero de Terreros, and M. Favela, *A Differential
Algebraic Framework for Boundary Layer $\alpha$-Models* (`arXiv:2609.16442v1`), building on the
planar wall calculus and Helmholtz filter in `Papers.arxiv_2609_16442.WallCalculus`.

All operators and PDE relations act directly on genuine real planar velocity fields
`U V : ℝ × ℝ → ℝ` and streamwise pressure `p : ℝ → ℝ` via `partialFst`, `partialSnd`, `deriv`,
`iteratedDeriv`, and `ContDiffOn ℝ ∞`, requiring the conservation PDEs solely on the fluid domain
`boundaryLayerRect L δ = (0, L) × (0, δ)` (`0 < L`, `0 < δ`) together with no-slip
`U(x, 0) = V(x, 0) = 0` along `(0, L) × {0}` and `C^∞` smoothness across an open neighborhood `Ω`
containing `(0, L) × {0}`.

## Main declarations

* `Papers.arxiv_2609_16442.wallTaylorCoeff_of_div_free`,
  `Papers.arxiv_2609_16442.wallTaylorCoeff_one_eq_zero_of_div_free`: incompressibility relation
  `b_k(x) = -(1/k) ∂_x a_{k-1}(x)` from `boundaryLayerRect L δ` and vanishing of `b₁(x)`.
* `Papers.arxiv_2609_16442.filteredSeq`,
  `Papers.arxiv_2609_16442.wallTaylorCoeff_helmholtzWallFilter`,
  `Papers.arxiv_2609_16442.wallTaylorCoeff_helmholtzWallFilter_of_contDiffOn`,
  `Papers.arxiv_2609_16442.wallTaylorCoeff_viscous_helmholtzWallFilter`,
  `Papers.arxiv_2609_16442.wallTaylorCoeff_viscous_helmholtzWallFilter_expand`: algebraic
  Helmholtz-filtered coefficient sequence and viscous Helmholtz Taylor expansions.
* `Papers.arxiv_2609_16442.convectiveSeq`,
  `Papers.arxiv_2609_16442.convectiveSeq_congr_of_le`,
  `Papers.arxiv_2609_16442.wallTaylorCoeff_convective`: nonlinear convective Cauchy product
  `C_m(x)`, sharp index locality up to `m + 1`, and exact PDE convective Taylor expansion.
* `Papers.arxiv_2609_16442.IsLerayAlphaBoundaryLayerOn`,
  `Papers.arxiv_2609_16442.not_isLerayAlphaBoundaryLayerOn_const_ne_zero`,
  `Papers.arxiv_2609_16442.lerayAlpha_momentum_balance`,
  `Papers.arxiv_2609_16442.lerayAlpha_wallTaylorCoeff_add_four`,
  `Papers.arxiv_2609_16442.lerayAlpha_wallTaylorCoeff_recurrence`,
  `Papers.arxiv_2609_16442.eqOn_wallTaylorCoeff_of_wall_data`,
  `Papers.arxiv_2609_16442.eqOn_wallTaylorCoeff_Ioo_of_wall_data`,
  `Papers.arxiv_2609_16442.abs_wallTaylorCoeff_le`: steady incompressible Leray-$\alpha$
  boundary-layer PDE system on `boundaryLayerRect L δ`, order-`m` momentum balance, explicit
  fourth-order recurrence for `a_k(x)` (`k ≥ 4`), recursive uniqueness of all Taylor coefficients
  of `(U, V)` from `(p', a₁, a₂, a₃)`, and the `1 / α²` recurrence step bound.

## Source correspondence

Corresponds to Section 3 (`template.tex`, lines 398–481), together
with the recursive determination remark in Section 1 (lines 184–188) and the `1 / α²` Taylor
coefficient bound in Section 4 (lines 489–492):

* Incompressibility coefficient relation `b_k(x) = -(1/k) ∂_x a_{k-1}(x)` (lines 401–404):
  `Papers.arxiv_2609_16442.wallTaylorCoeff_of_div_free`,
  `Papers.arxiv_2609_16442.wallTaylorCoeff_one_eq_zero_of_div_free`.
* Helmholtz-filtered sequence `w_j(x) = a_j(x) - α² (j + 2)(j + 1) a_{j+2}(x)` (lines 404–406):
  `Papers.arxiv_2609_16442.filteredSeq`,
  `Papers.arxiv_2609_16442.wallTaylorCoeff_helmholtzWallFilter`.
* `\label{eq:1}` (Eq. (1), line 409):
  `Papers.arxiv_2609_16442.wallTaylorCoeff_viscous_helmholtzWallFilter`.
* `\label{eq:3}` (Eq. (2), line 413):
  `Papers.arxiv_2609_16442.wallTaylorCoeff_viscous_helmholtzWallFilter_expand`.
* `\label{eq:3b}` (Eq. (3), lines 417–423) and convective Cauchy product `C_m(x)` (lines 449–453):
  `Papers.arxiv_2609_16442.IsLerayAlphaBoundaryLayerOn`,
  `Papers.arxiv_2609_16442.convectiveSeq`,
  `Papers.arxiv_2609_16442.wallTaylorCoeff_convective`,
  `Papers.arxiv_2609_16442.lerayAlpha_momentum_balance`.
* `\label{eq:2}` (Theorem 1 / Eq. (4), lines 417–430, and shifted `m + 4` form, lines 442, 478):
  `Papers.arxiv_2609_16442.lerayAlpha_wallTaylorCoeff_recurrence`,
  `Papers.arxiv_2609_16442.lerayAlpha_wallTaylorCoeff_add_four`,
  `Papers.arxiv_2609_16442.eqOn_wallTaylorCoeff_of_wall_data`,
  `Papers.arxiv_2609_16442.abs_wallTaylorCoeff_le`.

## Formalization Notes

* **Maximum coefficient index in `C_m(x)` (`template.tex`, line 456)**: The proof remarks that the
  maximum index appearing in `C_m(x)` is `a_{m+3}`. Because the first sum in `C_m(x)` starts at
  `i = 1` (`(m - i) + 2 ≤ m + 1`) and the second starts at `i = 2` (`(m - i + 1) + 2 ≤ m + 1`), the
  highest index actually occurring in `C_m(x)` is `a_{m+1}`
  (`Papers.arxiv_2609_16442.convectiveSeq_congr_of_le`), which remains strictly below `a_{m+4}`
  and leaves both the triangularity and the recurrence in Theorem 1 unchanged.
-/

@[expose] public section

namespace Papers.arxiv_2609_16442

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Incompressibility, Viscous Helmholtz Expansion, and Convective Cauchy Product -/

section ViscousAndConvective

/-- Incompressibility Taylor relation from the one-sided fluid rectangle `boundaryLayerRect L δ`:
if `0 < δ`, `(U, V)` are `C^∞` on an open set `Ω` containing `(x, 0)` with `x ∈ (0, L)`, and
`partialFst U + partialSnd V = 0` on `boundaryLayerRect L δ`, then for every `k ≥ 1`,
`wallTaylorCoeff k V x = -(1 / k) * deriv (wallTaylorCoeff (k - 1) U) x`. -/
theorem wallTaylorCoeff_of_div_free {L δ : ℝ} (hδ : 0 < δ) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {U V : ℝ × ℝ → ℝ} (hU : ContDiffOn ℝ ∞ U Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (hdiv : ∀ q ∈ boundaryLayerRect L δ, partialFst U q + partialSnd V q = 0)
    {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hxL : x ∈ Set.Ioo 0 L) (hxΩ : (x, 0) ∈ Ω) :
    wallTaylorCoeff k V x = -(1 / (k : ℝ)) * deriv (wallTaylorCoeff (k - 1) U) x := by
  have hUx : ContDiffOn ℝ ∞ (partialFst U) Ω :=
    (show ContDiffOn ℝ (∞ + 1) U Ω by simpa using hU).partialFst hΩ
  have hVy : ContDiffOn ℝ ∞ (partialSnd V) Ω :=
    (show ContDiffOn ℝ (∞ + 1) V Ω by simpa using hV).partialSnd hΩ
  have hrel := wallTaylorCoeff_eq_mul_kroneckerZero_of_eqOn_Ioo hδ hΩ (hUx.add hVy) hxΩ
    (c := 0) (fun y hy ↦ hdiv (x, y) ⟨hxL, hy⟩) (k - 1)
  have hadd := wallTaylorCoeff_add (F := partialFst U) (G := partialSnd V) (x := x)
    (contDiffAt_verticalSlice hΩ hUx hxΩ (k - 1))
    (contDiffAt_verticalSlice hΩ hVy hxΩ (k - 1))
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [zero_mul, hadd, wallTaylorCoeff_partialFst hΩ hU (k - 1) hxΩ,
    wallTaylorCoeff_partialSnd, hk1] at hrel
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk0]
  linarith

/-- Under streamwise no-slip `U(ξ, 0) = 0` on `(0, L)` and incompressibility on
`boundaryLayerRect L δ` (`0 < δ`), with `(U, V)` smooth on an open neighborhood `Ω` of
`(0, L) × {0}`, at every `x ∈ (0, L)` one has `wallTaylorCoeff 0 U x = 0`,
`deriv (wallTaylorCoeff 0 U) x = 0`, and `wallTaylorCoeff 1 V x = 0`. -/
theorem wallTaylorCoeff_one_eq_zero_of_div_free {L δ : ℝ} (hδ : 0 < δ)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hwallΩ : Set.Ioo 0 L ×ˢ ({0} : Set ℝ) ⊆ Ω)
    {U V : ℝ × ℝ → ℝ} (hU : ContDiffOn ℝ ∞ U Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (hU0 : ∀ ξ ∈ Set.Ioo 0 L, U (ξ, 0) = 0)
    (hdiv : ∀ q ∈ boundaryLayerRect L δ, partialFst U q + partialSnd V q = 0)
    {x : ℝ} (hxL : x ∈ Set.Ioo 0 L) :
    wallTaylorCoeff 0 U x = 0 ∧
      deriv (wallTaylorCoeff 0 U) x = 0 ∧
      wallTaylorCoeff 1 V x = 0 := by
  have ha0 : wallTaylorCoeff 0 U x = 0 := by
    rw [wallTaylorCoeff_zero]
    exact hU0 x hxL
  have hev : wallTaylorCoeff 0 U =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hxL] with ξ hξ
    simp [hU0 ξ hξ]
  have hda0 : deriv (wallTaylorCoeff 0 U) x = 0 := by
    rw [hev.deriv_eq]
    simp
  have hb1 : wallTaylorCoeff 1 V x = 0 := by
    rw [wallTaylorCoeff_of_div_free hδ hΩ hU hV hdiv le_rfl hxL (hwallΩ ⟨hxL, rfl⟩),
      Nat.sub_self, hda0, mul_zero]
  exact ⟨ha0, hda0, hb1⟩

/-- Algebraic Helmholtz-filtered coefficient sequence
`w_j(x) = a_j(x) - α² (j + 2)(j + 1) a_{j + 2}(x)` associated with a coefficient sequence
`a : ℕ → ℝ → ℝ`. -/
def filteredSeq (α : ℝ) (a : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  a j x - α ^ 2 * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * a (j + 2) x

/-- Definitional unfolding of `filteredSeq`. -/
theorem filteredSeq_def (α : ℝ) (a : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) :
    filteredSeq α a j x =
      a j x - α ^ 2 * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * a (j + 2) x := rfl

@[simp, grind =]
theorem filteredSeq_zero_left (a : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) :
    filteredSeq 0 a j x = a j x := by
  simp [filteredSeq_def]

@[simp]
theorem filteredSeq_zero_right (α : ℝ) (j : ℕ) (x : ℝ) :
    filteredSeq α 0 j x = 0 := by
  simp [filteredSeq_def]

private lemma contDiffAt_deriv_of_succ {f : ℝ → ℝ} {m : ℕ} {y : ℝ}
    (hf : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f y) :
    ContDiffAt ℝ m (deriv f) y :=
  (hf.fderiv_right (m := m) (by norm_cast)).clm_apply contDiffAt_const

/-- The `j`-th wall-normal Taylor coefficient of `helmholtzWallFilter α U` at `x` equals
`filteredSeq α (fun k ↦ wallTaylorCoeff k U) j x` whenever the vertical slice `y ↦ U (x, y)` is
`C^(j + 2)` at `0`. -/
theorem wallTaylorCoeff_helmholtzWallFilter {α : ℝ} {U : ℝ × ℝ → ℝ} {j : ℕ} {x : ℝ}
    (hU : ContDiffAt ℝ ((j + 2 : ℕ) : WithTop ℕ∞) (fun y ↦ U (x, y)) 0) :
    wallTaylorCoeff j (helmholtzWallFilter α U) x =
      filteredSeq α (fun k ↦ wallTaylorCoeff k U) j x := by
  have hj : ContDiffAt ℝ j (fun y ↦ U (x, y)) 0 :=
    hU.of_le (by norm_cast; omega)
  have hd1 : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) (deriv (fun y ↦ U (x, y))) 0 :=
    contDiffAt_deriv_of_succ (m := j + 1) hU
  have hd2 : ContDiffAt ℝ j (deriv (deriv (fun y ↦ U (x, y)))) 0 :=
    contDiffAt_deriv_of_succ (m := j) hd1
  have hslice2 : (fun y ↦ partialSnd (partialSnd U) (x, y)) =
      deriv (deriv (fun y ↦ U (x, y))) := by
    ext y
    simpa [Function.iterate_succ_apply', iteratedDeriv_succ] using
      iterate_partialSnd_apply 2 U x y
  have hUyy : ContDiffAt ℝ j (fun y ↦ α ^ 2 * partialSnd (partialSnd U) (x, y)) 0 := by
    rw [show (fun y ↦ α ^ 2 * partialSnd (partialSnd U) (x, y)) =
      fun y ↦ α ^ 2 * deriv (deriv (fun η ↦ U (x, η))) y
      from congrArg (fun g y ↦ α ^ 2 * g y) hslice2]
    exact contDiffAt_const.mul hd2
  have hsub : helmholtzWallFilter α U =
      fun q ↦ U q - α ^ 2 * partialSnd (partialSnd U) q := rfl
  rw [hsub, wallTaylorCoeff_sub hj hUyy, wallTaylorCoeff_const_mul,
    wallTaylorCoeff_partialSnd_partialSnd, filteredSeq_def]
  ring

/-- Open-domain `C^∞` specialization of `wallTaylorCoeff_helmholtzWallFilter` at `(x, 0) ∈ Ω`. -/
theorem wallTaylorCoeff_helmholtzWallFilter_of_contDiffOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {U : ℝ × ℝ → ℝ} (hU : ContDiffOn ℝ ∞ U Ω) (α : ℝ) (j : ℕ) {x : ℝ} (hx : (x, 0) ∈ Ω) :
    wallTaylorCoeff j (helmholtzWallFilter α U) x =
      filteredSeq α (fun k ↦ wallTaylorCoeff k U) j x :=
  wallTaylorCoeff_helmholtzWallFilter (contDiffAt_verticalSlice hΩ hU hx (j + 2))

/-- Order-`m` wall-normal Taylor coefficient of the viscous Helmholtz term
`ν ∂_{yy} W` in terms of the filtered coefficient `w_{m + 2}(x)`. -/
theorem wallTaylorCoeff_viscous_helmholtzWallFilter (α ν : ℝ) (U : ℝ × ℝ → ℝ) (m : ℕ) (x : ℝ) :
    wallTaylorCoeff m (fun q ↦ ν * partialSnd (partialSnd (helmholtzWallFilter α U)) q) x =
      ν * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
        wallTaylorCoeff (m + 2) (helmholtzWallFilter α U) x := by
  rw [wallTaylorCoeff_const_mul, wallTaylorCoeff_partialSnd_partialSnd]
  ring

private lemma factorial_add_four_div (m : ℕ) :
    (((m + 4).factorial : ℝ) / (m.factorial : ℝ)) =
      ((m + 4 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
  have hfact : (m + 4).factorial = (m + 4) * (m + 3) * (m + 2) * (m + 1) * m.factorial := by
    simp only [Nat.factorial_succ]
    ring
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [hfact]
  push_cast
  field_simp [hm0]

/-- Expanded order-`m` wall-normal Taylor coefficient of `ν ∂_{yy} (helmholtzWallFilter α U)` in
terms of `a_{m + 2}(x)` and `a_{m + 4}(x)`, with leading fourth-order coefficient
`-α² ν ((m + 4)! / m!)`. -/
theorem wallTaylorCoeff_viscous_helmholtzWallFilter_expand {α ν : ℝ} {U : ℝ × ℝ → ℝ}
    {m : ℕ} {x : ℝ}
    (hU : ContDiffAt ℝ ((m + 4 : ℕ) : WithTop ℕ∞) (fun y ↦ U (x, y)) 0) :
    wallTaylorCoeff m (fun q ↦ ν * partialSnd (partialSnd (helmholtzWallFilter α U)) q) x =
      ν * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * wallTaylorCoeff (m + 2) U x -
        α ^ 2 * ν * (((m + 4).factorial : ℝ) / (m.factorial : ℝ)) *
          wallTaylorCoeff (m + 4) U x := by
  rw [wallTaylorCoeff_viscous_helmholtzWallFilter,
    wallTaylorCoeff_helmholtzWallFilter (j := m + 2) hU,
    filteredSeq_def, factorial_add_four_div]
  ring

/-- Nonlinear convective Cauchy-product coefficient `C_m(x)` at wall-normal order `y^m` for a
streamwise Taylor sequence `a : ℕ → ℝ → ℝ` and filter width `α`. -/
noncomputable def convectiveSeq (α : ℝ) (a : ℕ → ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (∑ i ∈ Finset.Icc 1 m, a i x * deriv (filteredSeq α a (m - i)) x) -
    (∑ i ∈ Finset.Icc 2 m,
      (((m - i + 1 : ℕ) : ℝ) / (i : ℝ)) * deriv (a (i - 1)) x * filteredSeq α a (m - i + 1) x)

/-- Definitional unfolding of `convectiveSeq`. -/
theorem convectiveSeq_def (α : ℝ) (a : ℕ → ℝ → ℝ) (m : ℕ) (x : ℝ) :
    convectiveSeq α a m x =
      (∑ i ∈ Finset.Icc 1 m, a i x * deriv (filteredSeq α a (m - i)) x) -
        (∑ i ∈ Finset.Icc 2 m,
          (((m - i + 1 : ℕ) : ℝ) / (i : ℝ)) * deriv (a (i - 1)) x *
            filteredSeq α a (m - i + 1) x) := rfl

@[simp, grind =]
theorem convectiveSeq_zero (α : ℝ) (a : ℕ → ℝ → ℝ) (x : ℝ) :
    convectiveSeq α a 0 x = 0 := by
  simp [convectiveSeq_def]

/-- Explicit evaluation of `convectiveSeq α a 1 x` when `a 0 = 0`: only the `i = 1` term of the
first sum contributes, yielding `-2 * α ^ 2 * a 1 x * deriv (a 2) x`. -/
theorem convectiveSeq_one {α : ℝ} {a : ℕ → ℝ → ℝ} (ha0 : a 0 = 0) (x : ℝ) :
    convectiveSeq α a 1 x = -2 * α ^ 2 * a 1 x * deriv (a 2) x := by
  have hf0 : filteredSeq α a 0 = fun ξ ↦ (-2 * α ^ 2) * a 2 ξ := by
    ext ξ
    rw [filteredSeq_def, show a 0 ξ = 0 from congrFun ha0 ξ]
    push_cast
    ring
  have hIcc2 : (Finset.Icc 2 1 : Finset ℕ) = ∅ := Finset.Icc_eq_empty (by omega)
  rw [convectiveSeq_def, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, hIcc2,
    Finset.sum_empty, sub_zero, hf0, deriv_const_mul_field]
  ring

/-- Sharp index locality of `convectiveSeq`: on an open set `I` containing `x`, if `a₁ 0` and
`a₂ 0` vanish near `x` and `a₁ k` agrees with `a₂ k` on `I` for `1 ≤ k ≤ m + 1`, then
`convectiveSeq α a₁ m x = convectiveSeq α a₂ m x`. -/
theorem convectiveSeq_congr_of_le {I : Set ℝ} (hI : IsOpen I) {x : ℝ} (hx : x ∈ I)
    {α : ℝ} {a₁ a₂ : ℕ → ℝ → ℝ} {m : ℕ}
    (ha₁0 : a₁ 0 =ᶠ[𝓝 x] 0) (ha₂0 : a₂ 0 =ᶠ[𝓝 x] 0)
    (hEq : ∀ k, 1 ≤ k → k ≤ m + 1 → EqOn (a₁ k) (a₂ k) I) :
    convectiveSeq α a₁ m x = convectiveSeq α a₂ m x := by
  have hInhds : I ∈ 𝓝 x := hI.mem_nhds hx
  have ha_ev : ∀ j, j ≤ m + 1 → a₁ j =ᶠ[𝓝 x] a₂ j := fun j hj ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact ha₁0.trans ha₂0.symm
    · filter_upwards [hInhds] with ξ hξ
      exact hEq j hjpos hj hξ
  rw [convectiveSeq_def, convectiveSeq_def]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hai : a₁ i x = a₂ i x := hEq i hi.1 (by omega) hx
    have hf_ev : filteredSeq α a₁ (m - i) =ᶠ[𝓝 x] filteredSeq α a₂ (m - i) := by
      filter_upwards [ha_ev (m - i) (by omega), ha_ev (m - i + 2) (by omega)] with ξ h1 h2
      rw [filteredSeq_def, filteredSeq_def, h1, h2]
    rw [hai, hf_ev.deriv_eq]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hd : deriv (a₁ (i - 1)) x = deriv (a₂ (i - 1)) x :=
      (ha_ev (i - 1) (by omega)).deriv_eq
    have hf : filteredSeq α a₁ (m - i + 1) x = filteredSeq α a₂ (m - i + 1) x := by
      rw [filteredSeq_def, filteredSeq_def, hEq (m - i + 1) (by omega) (by omega) hx,
        hEq (m - i + 3) (by omega) (by omega) hx]
    rw [hd, hf]

private lemma sum_range_succ_eq_sum_Icc_one {m : ℕ} {f : ℕ → ℝ} (h0 : f 0 = 0) :
    ∑ i ∈ Finset.range (m + 1), f i = ∑ i ∈ Finset.Icc 1 m, f i := by
  have hsub : Finset.Icc 1 m ⊆ Finset.range (m + 1) := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi
    exact Finset.mem_range.mpr (by omega)
  exact (Finset.sum_subset hsub fun i hi hni ↦ by
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc] at hni
    have hi0 : i = 0 := by omega
    exact hi0 ▸ h0).symm

private lemma sum_range_succ_eq_sum_Icc_two {m : ℕ} {f : ℕ → ℝ} (h0 : f 0 = 0) (h1 : f 1 = 0) :
    ∑ i ∈ Finset.range (m + 1), f i = ∑ i ∈ Finset.Icc 2 m, f i := by
  have hsub : Finset.Icc 2 m ⊆ Finset.range (m + 1) := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi
    exact Finset.mem_range.mpr (by omega)
  exact (Finset.sum_subset hsub fun i hi hni ↦ by
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc] at hni
    have hi01 : i = 0 ∨ i = 1 := by omega
    rcases hi01 with rfl | rfl
    · exact h0
    · exact h1).symm

/-- Exact PDE convective Cauchy-product theorem on `boundaryLayerRect L δ` (`0 < δ`): for `C^∞`
velocity components `(U, V)` on an open neighborhood `Ω` of `(0, L) × {0}` satisfying no-slip
`U(ξ, 0) = V(ξ, 0) = 0` on `(0, L)` and incompressibility `partialFst U + partialSnd V = 0` on
`boundaryLayerRect L δ`, at every `x ∈ (0, L)` the `m`-th wall-normal Taylor coefficient of the
filtered convective transport `U ∂_x W + V ∂_y W` (`W = helmholtzWallFilter α U`) equals
`convectiveSeq α (fun k ↦ wallTaylorCoeff k U) m x`. -/
theorem wallTaylorCoeff_convective {L δ : ℝ} (hδ : 0 < δ) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hwallΩ : Set.Ioo 0 L ×ˢ ({0} : Set ℝ) ⊆ Ω)
    {U V : ℝ × ℝ → ℝ} (hU : ContDiffOn ℝ ∞ U Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (hwall : ∀ ξ ∈ Set.Ioo 0 L, U (ξ, 0) = 0 ∧ V (ξ, 0) = 0)
    (hdiv : ∀ q ∈ boundaryLayerRect L δ, partialFst U q + partialSnd V q = 0)
    (α : ℝ) (m : ℕ) {x : ℝ} (hxL : x ∈ Set.Ioo 0 L) :
    wallTaylorCoeff m
        (fun q ↦ U q * partialFst (helmholtzWallFilter α U) q +
          V q * partialSnd (helmholtzWallFilter α U) q) x =
      convectiveSeq α (fun k ↦ wallTaylorCoeff k U) m x := by
  have hxΩ : (x, 0) ∈ Ω := hwallΩ ⟨hxL, rfl⟩
  set W := helmholtzWallFilter α U
  have hW : ContDiffOn ℝ ∞ W Ω := contDiffOn_helmholtzWallFilter hU hΩ α
  have hWx : ContDiffOn ℝ ∞ (partialFst W) Ω :=
    (show ContDiffOn ℝ (∞ + 1) W Ω by simpa using hW).partialFst hΩ
  have hWy : ContDiffOn ℝ ∞ (partialSnd W) Ω :=
    (show ContDiffOn ℝ (∞ + 1) W Ω by simpa using hW).partialSnd hΩ
  have hsplit := wallTaylorCoeff_add
    (F := fun q ↦ U q * partialFst W q) (G := fun q ↦ V q * partialSnd W q) (x := x)
    (contDiffAt_verticalSlice hΩ (hU.mul hWx) hxΩ m)
    (contDiffAt_verticalSlice hΩ (hV.mul hWy) hxΩ m)
  rw [hsplit, wallTaylorCoeff_mul_of_contDiffOn hΩ hU hWx m hxΩ,
    wallTaylorCoeff_mul_of_contDiffOn hΩ hV hWy m hxΩ]
  have h0U : wallTaylorCoeff 0 U x * wallTaylorCoeff (m - 0) (partialFst W) x = 0 := by
    rw [wallTaylorCoeff_zero, (hwall x hxL).1, zero_mul]
  have h0V : wallTaylorCoeff 0 V x * wallTaylorCoeff (m - 0) (partialSnd W) x = 0 := by
    rw [wallTaylorCoeff_zero, (hwall x hxL).2, zero_mul]
  have hb1 := (wallTaylorCoeff_one_eq_zero_of_div_free hδ hΩ hwallΩ hU hV
    (fun ξ hξ ↦ (hwall ξ hξ).1) hdiv hxL).2.2
  have h1V : wallTaylorCoeff 1 V x * wallTaylorCoeff (m - 1) (partialSnd W) x = 0 := by
    rw [hb1, zero_mul]
  rw [sum_range_succ_eq_sum_Icc_one h0U, sum_range_succ_eq_sum_Icc_two h0V h1V]
  have hS1 :
      (∑ i ∈ Finset.Icc 1 m, wallTaylorCoeff i U x * wallTaylorCoeff (m - i) (partialFst W) x) =
      ∑ i ∈ Finset.Icc 1 m,
        wallTaylorCoeff i U x * deriv (filteredSeq α (fun k ↦ wallTaylorCoeff k U) (m - i)) x := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [wallTaylorCoeff_partialFst hΩ hW (m - i) hxΩ]
    have hev : wallTaylorCoeff (m - i) W =ᶠ[𝓝 x]
        filteredSeq α (fun k ↦ wallTaylorCoeff k U) (m - i) := by
      filter_upwards [isOpen_Ioo.mem_nhds hxL] with ξ hξ
      exact wallTaylorCoeff_helmholtzWallFilter_of_contDiffOn hΩ hU α (m - i) (hwallΩ ⟨hξ, rfl⟩)
    rw [hev.deriv_eq]
  have hS2 :
      (∑ i ∈ Finset.Icc 2 m, wallTaylorCoeff i V x * wallTaylorCoeff (m - i) (partialSnd W) x) =
      -∑ i ∈ Finset.Icc 2 m,
        (((m - i + 1 : ℕ) : ℝ) / (i : ℝ)) * deriv (wallTaylorCoeff (i - 1) U) x *
          filteredSeq α (fun k ↦ wallTaylorCoeff k U) (m - i + 1) x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [wallTaylorCoeff_of_div_free hδ hΩ hU hV hdiv (by omega) hxL hxΩ,
      wallTaylorCoeff_partialSnd,
      wallTaylorCoeff_helmholtzWallFilter_of_contDiffOn hΩ hU α (m - i + 1) hxΩ]
    ring
  rw [hS1, hS2, convectiveSeq_def]
  ring

end ViscousAndConvective

/-! ### 2. Leray-$\alpha$ Boundary-Layer System, Momentum Balance, and Recurrence -/

section LerayAlphaSystem

/-- Steady planar incompressible Leray-$\alpha$ boundary-layer system on the fluid rectangle
`boundaryLayerRect L δ = (0, L) × (0, δ)` (`0 < L`, `0 < δ`), with velocity components `(U, V)`
smooth (`ContDiffOn ℝ ∞`) across an open neighborhood `Ω` of the wall `(0, L) × {0}`, no-slip wall
condition `U(x, 0) = V(x, 0) = 0` for `x ∈ (0, L)`, and incompressibility `∂_x U + ∂_y V = 0` and
filtered streamwise momentum conservation `U ∂_x W + V ∂_y W = ν ∂_{yy} W - p'(x)`
(`W = helmholtzWallFilter α U`) holding on `boundaryLayerRect L δ`. -/
def IsLerayAlphaBoundaryLayerOn (α ν L δ : ℝ) (Ω : Set (ℝ × ℝ))
    (U V : ℝ × ℝ → ℝ) (p : ℝ → ℝ) : Prop :=
  0 < L ∧ 0 < δ ∧ IsOpen Ω ∧ Set.Ioo 0 L ×ˢ ({0} : Set ℝ) ⊆ Ω ∧
    ContDiffOn ℝ ∞ U Ω ∧ ContDiffOn ℝ ∞ V Ω ∧
    (∀ x ∈ Set.Ioo 0 L, U (x, 0) = 0 ∧ V (x, 0) = 0) ∧
    (∀ q ∈ boundaryLayerRect L δ, partialFst U q + partialSnd V q = 0) ∧
    (∀ q ∈ boundaryLayerRect L δ,
      U q * partialFst (helmholtzWallFilter α U) q +
        V q * partialSnd (helmholtzWallFilter α U) q =
        ν * partialSnd (partialSnd (helmholtzWallFilter α U)) q - deriv p q.1)

/-- Definitional unfolding of `IsLerayAlphaBoundaryLayerOn`. -/
theorem isLerayAlphaBoundaryLayerOn_def (α ν L δ : ℝ) (Ω : Set (ℝ × ℝ))
    (U V : ℝ × ℝ → ℝ) (p : ℝ → ℝ) :
    IsLerayAlphaBoundaryLayerOn α ν L δ Ω U V p =
      (0 < L ∧ 0 < δ ∧ IsOpen Ω ∧ Set.Ioo 0 L ×ˢ ({0} : Set ℝ) ⊆ Ω ∧
        ContDiffOn ℝ ∞ U Ω ∧ ContDiffOn ℝ ∞ V Ω ∧
        (∀ x ∈ Set.Ioo 0 L, U (x, 0) = 0 ∧ V (x, 0) = 0) ∧
        (∀ q ∈ boundaryLayerRect L δ, partialFst U q + partialSnd V q = 0) ∧
        (∀ q ∈ boundaryLayerRect L δ,
          U q * partialFst (helmholtzWallFilter α U) q +
            V q * partialSnd (helmholtzWallFilter α U) q =
            ν * partialSnd (partialSnd (helmholtzWallFilter α U)) q - deriv p q.1)) := rfl

@[simp, grind =]
theorem isLerayAlphaBoundaryLayerOn_iff (α ν L δ : ℝ) (Ω : Set (ℝ × ℝ))
    (U V : ℝ × ℝ → ℝ) (p : ℝ → ℝ) :
    IsLerayAlphaBoundaryLayerOn α ν L δ Ω U V p ↔
      0 < L ∧ 0 < δ ∧ IsOpen Ω ∧ Set.Ioo 0 L ×ˢ ({0} : Set ℝ) ⊆ Ω ∧
        ContDiffOn ℝ ∞ U Ω ∧ ContDiffOn ℝ ∞ V Ω ∧
        (∀ x ∈ Set.Ioo 0 L, U (x, 0) = 0 ∧ V (x, 0) = 0) ∧
        (∀ q ∈ boundaryLayerRect L δ, partialFst U q + partialSnd V q = 0) ∧
        (∀ q ∈ boundaryLayerRect L δ,
          U q * partialFst (helmholtzWallFilter α U) q +
            V q * partialSnd (helmholtzWallFilter α U) q =
            ν * partialSnd (partialSnd (helmholtzWallFilter α U)) q - deriv p q.1) :=
  Iff.rfl

/-- Non-vacuity of the wall no-slip condition: no nonzero constant streamwise velocity `fun _ ↦ c`
(`c ≠ 0`) can satisfy `IsLerayAlphaBoundaryLayerOn α ν L δ Ω`. -/
theorem not_isLerayAlphaBoundaryLayerOn_const_ne_zero {α ν L δ c : ℝ} (hc : c ≠ 0)
    (Ω : Set (ℝ × ℝ)) (V : ℝ × ℝ → ℝ) (p : ℝ → ℝ) :
    ¬ IsLerayAlphaBoundaryLayerOn α ν L δ Ω (fun _ ↦ c) V p := by
  rintro ⟨hL, _, _, _, _, _, hwall, _, _⟩
  exact hc (hwall (L / 2) ⟨by linarith, by linarith⟩).1

/-- Order-`m` algebraic momentum balance at `x ∈ (0, L)` for any solution of
`IsLerayAlphaBoundaryLayerOn α ν L δ Ω U V p`: the sum of the convective Cauchy product `C_m(x)`
and the wall pressure gradient `p'(x) δ_{m, 0}` equals the `m`-th viscous Helmholtz Taylor
coefficient. -/
theorem lerayAlpha_momentum_balance {α ν L δ : ℝ} {Ω : Set (ℝ × ℝ)} {U V : ℝ × ℝ → ℝ}
    {p : ℝ → ℝ} (hBL : IsLerayAlphaBoundaryLayerOn α ν L δ Ω U V p)
    (m : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 L) :
    convectiveSeq α (fun n ↦ wallTaylorCoeff n U) m x + deriv p x * kroneckerZero m =
      ν * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * wallTaylorCoeff (m + 2) U x -
        α ^ 2 * ν * (((m + 4).factorial : ℝ) / (m.factorial : ℝ)) *
          wallTaylorCoeff (m + 4) U x := by
  rcases hBL with ⟨_, hδ, hΩ, hwallΩ, hU, hV, hwall, hdiv, hmom⟩
  have hxΩ : (x, 0) ∈ Ω := hwallΩ ⟨hx, rfl⟩
  set W := helmholtzWallFilter α U
  have hW : ContDiffOn ℝ ∞ W Ω := contDiffOn_helmholtzWallFilter hU hΩ α
  have hWx : ContDiffOn ℝ ∞ (partialFst W) Ω :=
    (show ContDiffOn ℝ (∞ + 1) W Ω by simpa using hW).partialFst hΩ
  have hWy : ContDiffOn ℝ ∞ (partialSnd W) Ω :=
    (show ContDiffOn ℝ (∞ + 1) W Ω by simpa using hW).partialSnd hΩ
  have hWyy : ContDiffOn ℝ ∞ (partialSnd (partialSnd W)) Ω :=
    (show ContDiffOn ℝ (∞ + 1) (partialSnd W) Ω by simpa using hWy).partialSnd hΩ
  have hF_cd : ContDiffOn ℝ ∞
      (fun q ↦ (U q * partialFst W q + V q * partialSnd W q) -
        ν * partialSnd (partialSnd W) q) Ω :=
    ((hU.mul hWx).add (hV.mul hWy)).sub (contDiffOn_const.mul hWyy)
  have hcoef := wallTaylorCoeff_eq_mul_kroneckerZero_of_eqOn_Ioo hδ hΩ hF_cd hxΩ
    (c := -deriv p x) (fun y hy ↦ by linarith [hmom (x, y) ⟨hx, hy⟩]) m
  have hconv_cd : ContDiffAt ℝ m
      (fun y ↦ U (x, y) * partialFst W (x, y) + V (x, y) * partialSnd W (x, y)) 0 :=
    contDiffAt_verticalSlice hΩ ((hU.mul hWx).add (hV.mul hWy)) hxΩ m
  have hvisc_cd : ContDiffAt ℝ m (fun y ↦ ν * partialSnd (partialSnd W) (x, y)) 0 :=
    contDiffAt_verticalSlice hΩ (contDiffOn_const.mul hWyy) hxΩ m
  rw [wallTaylorCoeff_sub (F := fun q ↦ U q * partialFst W q + V q * partialSnd W q)
      (G := fun q ↦ ν * partialSnd (partialSnd W) q) (x := x) hconv_cd hvisc_cd,
    wallTaylorCoeff_convective hδ hΩ hwallΩ hU hV hwall hdiv α m hx,
    wallTaylorCoeff_viscous_helmholtzWallFilter_expand (contDiffAt_verticalSlice hΩ hU hxΩ (m + 4))]
    at hcoef
  linarith

/-- Shifted `m + 4` form of the Leray-$\alpha$ wall-normal Taylor recurrence: for `0 < α` and
`0 < ν`, the leader `a_{m + 4}(x)` at `x ∈ (0, L)` is resolved explicitly from `a_{m + 2}(x)`,
`C_m(x)`, and `p'(x) δ_{m, 0}` without division by any vanishing flow variable. -/
theorem lerayAlpha_wallTaylorCoeff_add_four {α ν L δ : ℝ} (hα : 0 < α) (hν : 0 < ν)
    {Ω : Set (ℝ × ℝ)} {U V : ℝ × ℝ → ℝ} {p : ℝ → ℝ}
    (hBL : IsLerayAlphaBoundaryLayerOn α ν L δ Ω U V p)
    (m : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 L) :
    wallTaylorCoeff (m + 4) U x =
      (1 / (α ^ 2 * ((m + 4 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ))) *
        (wallTaylorCoeff (m + 2) U x -
          (convectiveSeq α (fun n ↦ wallTaylorCoeff n U) m x + deriv p x * kroneckerZero m) /
            (ν * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))) := by
  have hbal := lerayAlpha_momentum_balance hBL m hx
  rw [factorial_add_four_div] at hbal
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα.ne'
  have hν0 : ν ≠ 0 := hν.ne'
  have hm4 : ((m + 4 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm3 : ((m + 3 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hα2, hν0, hm4, hm3, hm2, hm1]
  linarith

/-- Explicit fourth-order triangular recurrence for the wall-normal Taylor coefficients `a_k(x)`
(`k ≥ 4`) at `x ∈ (0, L)` of a smooth incompressible Leray-$\alpha$ boundary-layer velocity field
`(U, V)` on `boundaryLayerRect L δ` with `0 < α` and `0 < ν`. -/
theorem lerayAlpha_wallTaylorCoeff_recurrence {α ν L δ : ℝ} (hα : 0 < α) (hν : 0 < ν)
    {Ω : Set (ℝ × ℝ)} {U V : ℝ × ℝ → ℝ} {p : ℝ → ℝ}
    (hBL : IsLerayAlphaBoundaryLayerOn α ν L δ Ω U V p)
    {k : ℕ} (hk : 4 ≤ k) {x : ℝ} (hx : x ∈ Set.Ioo 0 L) :
    wallTaylorCoeff k U x =
      (1 / (α ^ 2 * (k : ℝ) * ((k - 1 : ℕ) : ℝ))) *
        (wallTaylorCoeff (k - 2) U x -
          (convectiveSeq α (fun n ↦ wallTaylorCoeff n U) (k - 4) x +
              deriv p x * kroneckerZero (k - 4)) /
            (ν * ((k - 2 : ℕ) : ℝ) * ((k - 3 : ℕ) : ℝ))) := by
  have h := lerayAlpha_wallTaylorCoeff_add_four hα hν hBL (k - 4) hx
  have hk4 : k - 4 + 4 = k := by omega
  have hk3 : k - 4 + 3 = k - 1 := by omega
  have hk2 : k - 4 + 2 = k - 2 := by omega
  have hk1 : k - 4 + 1 = k - 3 := by omega
  rwa [hk4, hk3, hk2, hk1] at h

/-- Recursive uniqueness of all wall-normal Taylor coefficients of `(U, V)` along any open wall
sub-set `I ⊆ (0, L)`: if two smooth Leray-$\alpha$ boundary-layer solutions `(U₁, V₁, p₁)` and
`(U₂, V₂, p₂)` on `boundaryLayerRect L δ` (`0 < α`, `0 < ν`) have identical pressure gradient `p'`
and low-order wall profiles `(a₁, a₂, a₃)` on `I`, then `wallTaylorCoeff k U₁` agrees with
`wallTaylorCoeff k U₂` and `wallTaylorCoeff k V₁` agrees with `wallTaylorCoeff k V₂` on `I` for
every `k : ℕ`. -/
theorem eqOn_wallTaylorCoeff_of_wall_data {α ν L δ : ℝ} (hα : 0 < α) (hν : 0 < ν)
    {Ω₁ Ω₂ : Set (ℝ × ℝ)}
    {U₁ V₁ U₂ V₂ : ℝ × ℝ → ℝ} {p₁ p₂ : ℝ → ℝ}
    (hBL₁ : IsLerayAlphaBoundaryLayerOn α ν L δ Ω₁ U₁ V₁ p₁)
    (hBL₂ : IsLerayAlphaBoundaryLayerOn α ν L δ Ω₂ U₂ V₂ p₂)
    {I : Set ℝ} (hI : IsOpen I) (hIL : I ⊆ Set.Ioo 0 L)
    (hp : EqOn (deriv p₁) (deriv p₂) I)
    (ha₁ : EqOn (wallTaylorCoeff 1 U₁) (wallTaylorCoeff 1 U₂) I)
    (ha₂ : EqOn (wallTaylorCoeff 2 U₁) (wallTaylorCoeff 2 U₂) I)
    (ha₃ : EqOn (wallTaylorCoeff 3 U₁) (wallTaylorCoeff 3 U₂) I) :
    ∀ k : ℕ,
      EqOn (wallTaylorCoeff k U₁) (wallTaylorCoeff k U₂) I ∧
        EqOn (wallTaylorCoeff k V₁) (wallTaylorCoeff k V₂) I := by
  rcases hBL₁ with ⟨hL, hδ, hΩ₁, hwallΩ₁, hU₁, hV₁, hwall₁, hdiv₁, hmom₁⟩
  rcases hBL₂ with ⟨_, _, hΩ₂, hwallΩ₂, hU₂, hV₂, hwall₂, hdiv₂, hmom₂⟩
  have hBL₁' : IsLerayAlphaBoundaryLayerOn α ν L δ Ω₁ U₁ V₁ p₁ :=
    ⟨hL, hδ, hΩ₁, hwallΩ₁, hU₁, hV₁, hwall₁, hdiv₁, hmom₁⟩
  have hBL₂' : IsLerayAlphaBoundaryLayerOn α ν L δ Ω₂ U₂ V₂ p₂ :=
    ⟨hL, hδ, hΩ₂, hwallΩ₂, hU₂, hV₂, hwall₂, hdiv₂, hmom₂⟩
  have hU_eq : ∀ k : ℕ, EqOn (wallTaylorCoeff k U₁) (wallTaylorCoeff k U₂) I := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | _ | _ | m
      · intro x hx
        rw [wallTaylorCoeff_zero, wallTaylorCoeff_zero,
          (hwall₁ x (hIL hx)).1, (hwall₂ x (hIL hx)).1]
      · exact ha₁
      · exact ha₂
      · exact ha₃
      · intro x hx
        have hxL : x ∈ Set.Ioo 0 L := hIL hx
        have ha₁0 : wallTaylorCoeff 0 U₁ =ᶠ[𝓝 x] 0 := by
          filter_upwards [hI.mem_nhds hx] with ξ hξ
          simp [(hwall₁ ξ (hIL hξ)).1]
        have ha₂0 : wallTaylorCoeff 0 U₂ =ᶠ[𝓝 x] 0 := by
          filter_upwards [hI.mem_nhds hx] with ξ hξ
          simp [(hwall₂ ξ (hIL hξ)).1]
        have hconv := convectiveSeq_congr_of_le hI hx (α := α) (m := m) ha₁0 ha₂0
          fun j _ hjm ↦ ih j (by omega)
        rw [lerayAlpha_wallTaylorCoeff_add_four hα hν hBL₁' m hxL,
          lerayAlpha_wallTaylorCoeff_add_four hα hν hBL₂' m hxL,
          ih (m + 2) (by omega) hx, hconv, hp hx]
  intro k
  refine ⟨hU_eq k, ?_⟩
  rcases k with _ | k
  · intro x hx
    rw [wallTaylorCoeff_zero, wallTaylorCoeff_zero,
      (hwall₁ x (hIL hx)).2, (hwall₂ x (hIL hx)).2]
  · intro x hx
    have hxL : x ∈ Set.Ioo 0 L := hIL hx
    have hev : wallTaylorCoeff k U₁ =ᶠ[𝓝 x] wallTaylorCoeff k U₂ := by
      filter_upwards [hI.mem_nhds hx] with ξ hξ
      exact hU_eq k hξ
    rw [wallTaylorCoeff_of_div_free hδ hΩ₁ hU₁ hV₁ hdiv₁ (by omega) hxL (hwallΩ₁ ⟨hxL, rfl⟩),
      wallTaylorCoeff_of_div_free hδ hΩ₂ hU₂ hV₂ hdiv₂ (by omega) hxL (hwallΩ₂ ⟨hxL, rfl⟩),
      Nat.add_sub_cancel, hev.deriv_eq]

/-- Full-wall `(0, L)` specialization of `eqOn_wallTaylorCoeff_of_wall_data`. -/
theorem eqOn_wallTaylorCoeff_Ioo_of_wall_data {α ν L δ : ℝ} (hα : 0 < α) (hν : 0 < ν)
    {Ω₁ Ω₂ : Set (ℝ × ℝ)}
    {U₁ V₁ U₂ V₂ : ℝ × ℝ → ℝ} {p₁ p₂ : ℝ → ℝ}
    (hBL₁ : IsLerayAlphaBoundaryLayerOn α ν L δ Ω₁ U₁ V₁ p₁)
    (hBL₂ : IsLerayAlphaBoundaryLayerOn α ν L δ Ω₂ U₂ V₂ p₂)
    (hp : EqOn (deriv p₁) (deriv p₂) (Set.Ioo 0 L))
    (ha₁ : EqOn (wallTaylorCoeff 1 U₁) (wallTaylorCoeff 1 U₂) (Set.Ioo 0 L))
    (ha₂ : EqOn (wallTaylorCoeff 2 U₁) (wallTaylorCoeff 2 U₂) (Set.Ioo 0 L))
    (ha₃ : EqOn (wallTaylorCoeff 3 U₁) (wallTaylorCoeff 3 U₂) (Set.Ioo 0 L)) :
    ∀ k : ℕ,
      EqOn (wallTaylorCoeff k U₁) (wallTaylorCoeff k U₂) (Set.Ioo 0 L) ∧
        EqOn (wallTaylorCoeff k V₁) (wallTaylorCoeff k V₂) (Set.Ioo 0 L) :=
  eqOn_wallTaylorCoeff_of_wall_data hα hν hBL₁ hBL₂ isOpen_Ioo Subset.rfl hp ha₁ ha₂ ha₃

/-- Pointwise `1 / (α² k(k - 1))` recurrence step bound on `|wallTaylorCoeff k U x|` at
`x ∈ (0, L)` for `k ≥ 4`, `0 < α`, and `0 < ν`. -/
theorem abs_wallTaylorCoeff_le {α ν L δ : ℝ} (hα : 0 < α) (hν : 0 < ν)
    {Ω : Set (ℝ × ℝ)} {U V : ℝ × ℝ → ℝ} {p : ℝ → ℝ}
    (hBL : IsLerayAlphaBoundaryLayerOn α ν L δ Ω U V p)
    {k : ℕ} (hk : 4 ≤ k) {x : ℝ} (hx : x ∈ Set.Ioo 0 L) :
    |wallTaylorCoeff k U x| ≤
      (1 / (α ^ 2 * (k : ℝ) * ((k - 1 : ℕ) : ℝ))) *
        (|wallTaylorCoeff (k - 2) U x| +
          (|convectiveSeq α (fun n ↦ wallTaylorCoeff n U) (k - 4) x| +
              |deriv p x| * kroneckerZero (k - 4)) /
            (ν * ((k - 2 : ℕ) : ℝ) * ((k - 3 : ℕ) : ℝ))) := by
  rw [lerayAlpha_wallTaylorCoeff_recurrence hα hν hBL hk hx, abs_mul]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2_pos : (0 : ℝ) < ((k - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk3_pos : (0 : ℝ) < ((k - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden1 : 0 < 1 / (α ^ 2 * (k : ℝ) * ((k - 1 : ℕ) : ℝ)) := by positivity
  have hden2 : 0 < ν * ((k - 2 : ℕ) : ℝ) * ((k - 3 : ℕ) : ℝ) := by positivity
  rw [abs_of_pos hden1]
  refine mul_le_mul_of_nonneg_left ?_ hden1.le
  refine (abs_sub _ _).trans ?_
  gcongr
  rw [abs_div, abs_of_pos hden2]
  gcongr
  exact (abs_add_le _ _).trans (by rw [abs_mul, abs_kroneckerZero])

end LerayAlphaSystem

end Papers.arxiv_2609_16442
