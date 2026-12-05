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

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.Calculus.Taylor

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Planar Wall Calculus, Helmholtz Wall Filter, and Wall-Normal Taylor Coefficients

This module develops the planar boundary-layer differential calculus, the wall-normal Helmholtz
differential filter $W = U - \alpha^2 \partial_{yy} U$, wall-normal Taylor coefficients
$a_k(x) = (k!)^{-1} \partial_y^k F(x, 0)$ along $y = 0$, and the one-sided wall-limit Taylor
transfer principle on the fluid rectangle `(0, L) × (0, δ)` from Section 3 of C. Valencia-Negrete,
J. Flores, M. Perez, M. Romero de Terreros, and M. Favela, *A Differential Algebraic Framework for
Boundary Layer $\alpha$-Models* (`arXiv:2609.16442v1`).

## Main declarations

* `Papers.arxiv_2609_16442.boundaryLayerRect`: open boundary-layer rectangle `(0, L) × (0, δ)`.
* `Papers.arxiv_2609_16442.helmholtzWallFilter`,
  `Papers.arxiv_2609_16442.contDiffOn_helmholtzWallFilter`: planar wall-normal Helmholtz filter
  `W = U - α² ∂_{yy} U` and smooth regularity preservation on open domains.
* `Papers.arxiv_2609_16442.wallTaylorCoeff`,
  `Papers.arxiv_2609_16442.taylor_wallTaylorCoeff_eq`,
  `Papers.arxiv_2609_16442.iterate_partialSnd_apply`,
  `Papers.arxiv_2609_16442.contDiffOn_iterate_partialSnd`,
  `Papers.arxiv_2609_16442.iterate_partialSnd_partialFst`,
  `Papers.arxiv_2609_16442.contDiffOn_wallTaylorCoeff`,
  `Papers.arxiv_2609_16442.wallTaylorCoeff_partialFst`,
  `Papers.arxiv_2609_16442.wallTaylorCoeff_partialSnd`,
  `Papers.arxiv_2609_16442.wallTaylorCoeff_partialSnd_partialSnd`,
  `Papers.arxiv_2609_16442.wallTaylorCoeff_mul`: wall-normal Taylor coefficients, iterated
  vertical-slice calculus, Schwarz mixed-partial commutation, and Leibniz Cauchy-product rule.
* `Papers.arxiv_2609_16442.kroneckerZero`,
  `Papers.arxiv_2609_16442.wallTaylorCoeff_eq_mul_kroneckerZero_of_eqOn_Ioo`: real Kronecker
  delta at `0` and one-sided `(0, δ)` wall-limit Taylor-transfer principle.

## Source correspondence

Corresponds to Section 3 (`template.tex`, lines 379–408):

* Open fluid domain `(0, L) × (0, δ)` (lines 379–390): `boundaryLayerRect`.
* Wall-normal Taylor expansion `U(x, y) = ∑ a_k(x) y^k` and Helmholtz filter
  `W = U - α² ∂_{yy} U` (lines 398–406): `wallTaylorCoeff`, `taylor_wallTaylorCoeff_eq`,
  `helmholtzWallFilter`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_16442

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Boundary-Layer Rectangle and Wall-Normal Helmholtz Filter -/

section RectangleAndFilter

/-- Open planar boundary-layer rectangle `(0, L) × (0, δ)` with streamwise length `L` and
wall-normal thickness `δ`. -/
def boundaryLayerRect (L δ : ℝ) : Set (ℝ × ℝ) :=
  Set.Ioo 0 L ×ˢ Set.Ioo 0 δ

/-- Definitional unfolding of `boundaryLayerRect`. -/
theorem boundaryLayerRect_def (L δ : ℝ) :
    boundaryLayerRect L δ = Set.Ioo 0 L ×ˢ Set.Ioo 0 δ := rfl

@[simp, grind =]
theorem mem_boundaryLayerRect {L δ : ℝ} {q : ℝ × ℝ} :
    q ∈ boundaryLayerRect L δ ↔ (0 < q.1 ∧ q.1 < L) ∧ (0 < q.2 ∧ q.2 < δ) :=
  Iff.rfl

/-- The planar boundary-layer rectangle `(0, L) × (0, δ)` is open in `ℝ × ℝ`. -/
theorem isOpen_boundaryLayerRect (L δ : ℝ) : IsOpen (boundaryLayerRect L δ) :=
  isOpen_Ioo.prod isOpen_Ioo

/-- For `0 < L` and `0 < δ`, the open boundary-layer rectangle `(0, L) × (0, δ)` is nonempty. -/
theorem boundaryLayerRect_nonempty {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    (boundaryLayerRect L δ).Nonempty :=
  ⟨(L / 2, δ / 2), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Planar wall-normal Helmholtz differential filter `W = (1 - α² ∂_{yy}) U` sending a scalar
velocity component `U : ℝ × ℝ → ℝ` to `q ↦ U q - α ^ 2 * partialSnd (partialSnd U) q`. -/
noncomputable def helmholtzWallFilter (α : ℝ) (U : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  U q - α ^ 2 * partialSnd (partialSnd U) q

/-- Definitional unfolding of `helmholtzWallFilter`. -/
theorem helmholtzWallFilter_def (α : ℝ) (U : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    helmholtzWallFilter α U q = U q - α ^ 2 * partialSnd (partialSnd U) q := rfl

@[simp, grind =]
theorem helmholtzWallFilter_apply (α : ℝ) (U : ℝ × ℝ → ℝ) (x y : ℝ) :
    helmholtzWallFilter α U (x, y) = U (x, y) - α ^ 2 * partialSnd (partialSnd U) (x, y) := rfl

@[simp]
theorem helmholtzWallFilter_zero (U : ℝ × ℝ → ℝ) :
    helmholtzWallFilter 0 U = U := by
  ext ⟨x, y⟩
  simp

@[simp]
theorem helmholtzWallFilter_const_mul (α c : ℝ) (U : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    helmholtzWallFilter α (fun p ↦ c * U p) q = c * helmholtzWallFilter α U q := by
  have h1 : partialSnd (fun p ↦ c * U p) = fun p ↦ c * partialSnd U p := by
    ext p
    simpa [smul_eq_mul] using partialSnd_const_smul c U p
  have h2 : partialSnd (partialSnd (fun p ↦ c * U p)) q = c * partialSnd (partialSnd U) q := by
    rw [h1]
    simpa [smul_eq_mul] using partialSnd_const_smul c (partialSnd U) q
  rw [helmholtzWallFilter_def, helmholtzWallFilter_def, h2]
  ring

/-- Additivity of `helmholtzWallFilter` on an open planar domain `Ω` for `C²` fields. -/
theorem helmholtzWallFilter_add {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {U₁ U₂ : ℝ × ℝ → ℝ}
    (hU₁ : ContDiffOn ℝ 2 U₁ Ω) (hU₂ : ContDiffOn ℝ 2 U₂ Ω) (α : ℝ) {q : ℝ × ℝ} (hq : q ∈ Ω) :
    helmholtzWallFilter α (fun p ↦ U₁ p + U₂ p) q =
      helmholtzWallFilter α U₁ q + helmholtzWallFilter α U₂ q := by
  have h1 : EqOn (partialSnd (fun p ↦ U₁ p + U₂ p))
      (fun p ↦ partialSnd U₁ p + partialSnd U₂ p) Ω := fun p hp ↦
    (hU₁.of_le (by norm_num)).partialSnd_add (hU₂.of_le (by norm_num)) hΩ hp
  have h2eq : (2 : WithTop ℕ∞) = 1 + 1 := rfl
  have hU₁' : ContDiffOn ℝ 1 (partialSnd U₁) Ω := (h2eq ▸ hU₁).partialSnd hΩ
  have hU₂' : ContDiffOn ℝ 1 (partialSnd U₂) Ω := (h2eq ▸ hU₂).partialSnd hΩ
  have h2 : partialSnd (partialSnd (fun p ↦ U₁ p + U₂ p)) q =
      partialSnd (partialSnd U₁) q + partialSnd (partialSnd U₂) q := by
    rw [partialSnd_congrOn hΩ hq h1]
    exact hU₁'.partialSnd_add hU₂' hΩ hq
  rw [helmholtzWallFilter_def, helmholtzWallFilter_def, helmholtzWallFilter_def, h2]
  ring

/-- Subtraction rule for `helmholtzWallFilter` on an open planar domain `Ω` for `C²` fields. -/
theorem helmholtzWallFilter_sub {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {U₁ U₂ : ℝ × ℝ → ℝ}
    (hU₁ : ContDiffOn ℝ 2 U₁ Ω) (hU₂ : ContDiffOn ℝ 2 U₂ Ω) (α : ℝ) {q : ℝ × ℝ} (hq : q ∈ Ω) :
    helmholtzWallFilter α (fun p ↦ U₁ p - U₂ p) q =
      helmholtzWallFilter α U₁ q - helmholtzWallFilter α U₂ q := by
  have hneg : (fun p ↦ U₁ p - U₂ p) = fun p ↦ U₁ p + (-1 : ℝ) * U₂ p := by
    ext p; ring
  rw [hneg, helmholtzWallFilter_add hΩ hU₁ (contDiffOn_const.mul hU₂) α hq,
    helmholtzWallFilter_const_mul]
  ring

/-- The wall-normal Helmholtz filter preserves `C^∞` smoothness (`ContDiffOn ℝ ∞`) on open planar
domains. -/
theorem contDiffOn_helmholtzWallFilter {Ω : Set (ℝ × ℝ)} {U : ℝ × ℝ → ℝ}
    (hU : ContDiffOn ℝ ∞ U Ω) (hΩ : IsOpen Ω) (α : ℝ) :
    ContDiffOn ℝ ∞ (helmholtzWallFilter α U) Ω := by
  have h1 : ContDiffOn ℝ ∞ (partialSnd U) Ω :=
    (show ContDiffOn ℝ (∞ + 1) U Ω by simpa using hU).partialSnd hΩ
  have h2 : ContDiffOn ℝ ∞ (partialSnd (partialSnd U)) Ω :=
    (show ContDiffOn ℝ (∞ + 1) (partialSnd U) Ω by simpa using h1).partialSnd hΩ
  exact hU.sub (contDiffOn_const.mul h2)

end RectangleAndFilter

/-! ### 2. Wall-Normal Taylor Coefficients and Slice Calculus -/

section WallTaylorCoefficients

/-- Order-`k` wall-normal Taylor coefficient `a_k(x) = (k!)⁻¹ ∂_y^k F(x, 0)` of a planar field
`F : ℝ × ℝ → ℝ` along the wall `y = 0`. -/
noncomputable def wallTaylorCoeff (k : ℕ) (F : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  (k.factorial : ℝ)⁻¹ * iteratedDeriv k (fun y ↦ F (x, y)) 0

/-- Definitional unfolding of `wallTaylorCoeff`. -/
theorem wallTaylorCoeff_def (k : ℕ) (F : ℝ × ℝ → ℝ) (x : ℝ) :
    wallTaylorCoeff k F x = (k.factorial : ℝ)⁻¹ * iteratedDeriv k (fun y ↦ F (x, y)) 0 := rfl

@[simp, grind =]
theorem wallTaylorCoeff_zero (F : ℝ × ℝ → ℝ) (x : ℝ) :
    wallTaylorCoeff 0 F x = F (x, 0) := by
  simp [wallTaylorCoeff_def]

/-- The first wall-normal Taylor coefficient `a₁(x)` equals the wall shear derivative
`partialSnd F (x, 0)`. -/
theorem wallTaylorCoeff_one (F : ℝ × ℝ → ℝ) (x : ℝ) :
    wallTaylorCoeff 1 F x = partialSnd F (x, 0) := by
  simp [wallTaylorCoeff_def, partialSnd_def]

/-- Iterating `partialSnd` `k` times on any planar function `F : ℝ × ℝ → ℝ` evaluates at `(x, y)` to
the `k`-th ordinary derivative of the vertical slice `η ↦ F (x, η)` at `y`. -/
theorem iterate_partialSnd_apply (k : ℕ) (F : ℝ × ℝ → ℝ) (x y : ℝ) :
    (partialSnd^[k] F) (x, y) = iteratedDeriv k (fun η ↦ F (x, η)) y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', partialSnd_def, iteratedDeriv_succ]
    congr 1
    ext η
    exact ih η

/-- Expresses `wallTaylorCoeff k F x` in terms of the `k`-fold iterate `partialSnd^[k] F` at
`(x, 0)`. -/
theorem wallTaylorCoeff_eq_iterate_partialSnd (k : ℕ) (F : ℝ × ℝ → ℝ) (x : ℝ) :
    wallTaylorCoeff k F x = (k.factorial : ℝ)⁻¹ * (partialSnd^[k] F) (x, 0) := by
  rw [wallTaylorCoeff_def, iterate_partialSnd_apply]

/-- The second wall-normal Taylor coefficient `a₂(x)` equals
`2⁻¹ * partialSnd (partialSnd F) (x, 0)`. -/
theorem wallTaylorCoeff_two (F : ℝ × ℝ → ℝ) (x : ℝ) :
    wallTaylorCoeff 2 F x = 2⁻¹ * partialSnd (partialSnd F) (x, 0) := by
  rw [wallTaylorCoeff_eq_iterate_partialSnd]
  norm_num [Function.iterate_succ_apply']

/-- Local vertical-slice congruence for `wallTaylorCoeff`: if two planar functions agree near
`y = 0` along the vertical slice at `x`, their `k`-th wall-normal Taylor coefficients at `x`
coincide. -/
theorem wallTaylorCoeff_congr_of_eventuallyEq {F G : ℝ × ℝ → ℝ} {x : ℝ} (k : ℕ)
    (h : (fun y ↦ F (x, y)) =ᶠ[𝓝 0] fun y ↦ G (x, y)) :
    wallTaylorCoeff k F x = wallTaylorCoeff k G x := by
  rw [wallTaylorCoeff_def, wallTaylorCoeff_def, h.iteratedDeriv_eq k]

@[simp]
theorem wallTaylorCoeff_const_mul (c : ℝ) (k : ℕ) (F : ℝ × ℝ → ℝ) (x : ℝ) :
    wallTaylorCoeff k (fun q ↦ c * F q) x = c * wallTaylorCoeff k F x := by
  rw [wallTaylorCoeff_def, wallTaylorCoeff_def, iteratedDeriv_const_mul_field]
  ring

@[simp]
theorem wallTaylorCoeff_neg (k : ℕ) (F : ℝ × ℝ → ℝ) (x : ℝ) :
    wallTaylorCoeff k (fun q ↦ -F q) x = -wallTaylorCoeff k F x := by
  simpa using wallTaylorCoeff_const_mul (-1) k F x

/-- Additivity of `wallTaylorCoeff k` at `x` for functions `C^k` along the vertical slice at `0`. -/
theorem wallTaylorCoeff_add {k : ℕ} {F G : ℝ × ℝ → ℝ} {x : ℝ}
    (hF : ContDiffAt ℝ k (fun y ↦ F (x, y)) 0)
    (hG : ContDiffAt ℝ k (fun y ↦ G (x, y)) 0) :
    wallTaylorCoeff k (fun q ↦ F q + G q) x =
      wallTaylorCoeff k F x + wallTaylorCoeff k G x := by
  rw [wallTaylorCoeff_def, wallTaylorCoeff_def, wallTaylorCoeff_def,
    iteratedDeriv_fun_add hF hG, mul_add]

/-- Subtraction rule for `wallTaylorCoeff k` at `x` for functions `C^k` along the vertical slice at
`0`. -/
theorem wallTaylorCoeff_sub {k : ℕ} {F G : ℝ × ℝ → ℝ} {x : ℝ}
    (hF : ContDiffAt ℝ k (fun y ↦ F (x, y)) 0)
    (hG : ContDiffAt ℝ k (fun y ↦ G (x, y)) 0) :
    wallTaylorCoeff k (fun q ↦ F q - G q) x =
      wallTaylorCoeff k F x - wallTaylorCoeff k G x := by
  have hsub : (fun y ↦ F (x, y) - G (x, y)) = (fun y ↦ F (x, y)) - fun y ↦ G (x, y) := rfl
  rw [wallTaylorCoeff_def, wallTaylorCoeff_def, wallTaylorCoeff_def, hsub,
    iteratedDeriv_sub hF hG, mul_sub]

/-- The degree-`n` Maclaurin polynomial `taylorWithinEval (fun y ↦ F (x, y)) n Set.univ 0 y` of the
vertical slice at `x` coincides with `∑ k ∈ range (n + 1), wallTaylorCoeff k F x * y ^ k`. -/
theorem taylor_wallTaylorCoeff_eq (F : ℝ × ℝ → ℝ) (n : ℕ) (x y : ℝ) :
    taylorWithinEval (fun η ↦ F (x, η)) n Set.univ 0 y =
      ∑ k ∈ Finset.range (n + 1), wallTaylorCoeff k F x * y ^ k := by
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDerivWithin_univ, sub_zero, smul_eq_mul, wallTaylorCoeff_def]
  ring

/-- Wall-normal differentiation shifts `wallTaylorCoeff` with factor `k + 1`. -/
theorem wallTaylorCoeff_partialSnd (k : ℕ) (F : ℝ × ℝ → ℝ) (x : ℝ) :
    wallTaylorCoeff k (partialSnd F) x = ((k + 1 : ℕ) : ℝ) * wallTaylorCoeff (k + 1) F x := by
  rw [wallTaylorCoeff_eq_iterate_partialSnd, wallTaylorCoeff_eq_iterate_partialSnd,
    ← Function.iterate_succ_apply, Nat.factorial_succ, Nat.cast_mul, mul_inv]
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  field_simp [hk]

/-- Second wall-normal differentiation shifts `wallTaylorCoeff` by two indices with factor
`(m + 2)(m + 1)`. -/
theorem wallTaylorCoeff_partialSnd_partialSnd (m : ℕ) (F : ℝ × ℝ → ℝ) (x : ℝ) :
    wallTaylorCoeff m (partialSnd (partialSnd F)) x =
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * wallTaylorCoeff (m + 2) F x := by
  rw [wallTaylorCoeff_partialSnd, wallTaylorCoeff_partialSnd]
  ring

/-- On an open domain `Ω`, `C^∞` smoothness is preserved under `k`-fold wall-normal differentiation
`partialSnd^[k]`. -/
theorem contDiffOn_iterate_partialSnd {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F Ω) (k : ℕ) :
    ContDiffOn ℝ ∞ (partialSnd^[k] F) Ω := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (show ContDiffOn ℝ (∞ + 1) (partialSnd^[k] F) Ω by simpa using ih).partialSnd hΩ

/-- Iterated Schwarz commutation on an open domain `Ω`: for a `C^∞` planar field `F`, `k`-fold
wall-normal differentiation commutes with streamwise differentiation `partialFst`. -/
theorem iterate_partialSnd_partialFst {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F Ω) (k : ℕ) {q : ℝ × ℝ} (hq : q ∈ Ω) :
    (partialSnd^[k] (partialFst F)) q = partialFst (partialSnd^[k] F) q := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    have hEq : EqOn (partialSnd^[k] (partialFst F)) (partialFst (partialSnd^[k] F)) Ω :=
      fun p hp ↦ ih hp
    have hk2 : ContDiffOn ℝ 2 (partialSnd^[k] F) Ω :=
      (contDiffOn_iterate_partialSnd hΩ hF k).of_le (by simp)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      partialSnd_congrOn hΩ hq hEq,
      ← partialFst_partialSnd_eq_partialSnd_partialFst hΩ hk2 hq]

/-- For a `C^∞` field `F` on an open domain `Ω`, each wall-normal Taylor coefficient
`wallTaylorCoeff k F` is `C^∞` on the wall slice `{x : ℝ | (x, 0) ∈ Ω}`. -/
theorem contDiffOn_wallTaylorCoeff {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F Ω) (k : ℕ) :
    ContDiffOn ℝ ∞ (wallTaylorCoeff k F) {x : ℝ | (x, 0) ∈ Ω} := by
  have heq : wallTaylorCoeff k F = fun x ↦ (k.factorial : ℝ)⁻¹ * (partialSnd^[k] F) (x, 0) :=
    funext (wallTaylorCoeff_eq_iterate_partialSnd k F)
  rw [heq]
  exact contDiffOn_const.mul ((contDiffOn_iterate_partialSnd hΩ hF k).comp
    (contDiffOn_id.prodMk contDiffOn_const) fun _ hx ↦ hx)

/-- Streamwise differentiation of Taylor coefficients: for a `C^∞` field `F` on an open set `Ω`
containing `(x, 0)`, the `k`-th wall-normal Taylor coefficient of `partialFst F` equals
`deriv (wallTaylorCoeff k F) x`. -/
theorem wallTaylorCoeff_partialFst {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F Ω) (k : ℕ) {x : ℝ} (hx : (x, 0) ∈ Ω) :
    wallTaylorCoeff k (partialFst F) x = deriv (wallTaylorCoeff k F) x := by
  have heq : wallTaylorCoeff k F = fun ξ ↦ (k.factorial : ℝ)⁻¹ * (partialSnd^[k] F) (ξ, 0) :=
    funext (wallTaylorCoeff_eq_iterate_partialSnd k F)
  rw [wallTaylorCoeff_eq_iterate_partialSnd, iterate_partialSnd_partialFst hΩ hF k hx,
    partialFst_def, heq, deriv_const_mul_field]

/-- Vertical-slice `C^m` regularity at `(x, y) ∈ Ω` for a `C^∞` planar function on an open
domain `Ω`. -/
theorem contDiffAt_verticalSlice {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F Ω) {x y : ℝ} (hxy : (x, y) ∈ Ω) (m : ℕ) :
    ContDiffAt ℝ m (fun η ↦ F (x, η)) y :=
  ((hF.contDiffAt (hΩ.mem_nhds hxy)).comp y
    (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)

/-- Leibniz Cauchy-product formula for wall-normal Taylor coefficients of a pointwise product
`q ↦ F q * G q`, assuming `C^m` regularity along the vertical slice at `y = 0`. -/
theorem wallTaylorCoeff_mul {m : ℕ} {F G : ℝ × ℝ → ℝ} {x : ℝ}
    (hF : ContDiffAt ℝ m (fun y ↦ F (x, y)) 0)
    (hG : ContDiffAt ℝ m (fun y ↦ G (x, y)) 0) :
    wallTaylorCoeff m (fun q ↦ F q * G q) x =
      ∑ i ∈ Finset.range (m + 1), wallTaylorCoeff i F x * wallTaylorCoeff (m - i) G x := by
  rw [wallTaylorCoeff_def, iteratedDeriv_fun_mul hF hG, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hfact : (m.choose i : ℝ) * (i.factorial : ℝ) * ((m - i).factorial : ℝ) =
      (m.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial him
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hi0 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hmi0 : ((m - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - i))
  rw [wallTaylorCoeff_def, wallTaylorCoeff_def]
  field_simp [hm0, hi0, hmi0]
  linear_combination iteratedDeriv i (fun y ↦ F (x, y)) 0 *
    iteratedDeriv (m - i) (fun y ↦ G (x, y)) 0 * hfact

/-- Open-domain `C^∞` specialization of the Leibniz Cauchy-product identity `wallTaylorCoeff_mul`
at a wall point `(x, 0) ∈ Ω`. -/
theorem wallTaylorCoeff_mul_of_contDiffOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F G : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F Ω) (hG : ContDiffOn ℝ ∞ G Ω) (m : ℕ) {x : ℝ} (hx : (x, 0) ∈ Ω) :
    wallTaylorCoeff m (fun q ↦ F q * G q) x =
      ∑ i ∈ Finset.range (m + 1), wallTaylorCoeff i F x * wallTaylorCoeff (m - i) G x :=
  wallTaylorCoeff_mul (contDiffAt_verticalSlice hΩ hF hx m)
    (contDiffAt_verticalSlice hΩ hG hx m)

end WallTaylorCoefficients

/-! ### 3. Kronecker Delta and One-Sided Wall-Limit Taylor Transfer -/

section KroneckerAndWallTransfer

/-- Real-valued Kronecker delta `δ_{n, 0}` at index `0`. -/
def kroneckerZero (n : ℕ) : ℝ :=
  if n = 0 then 1 else 0

/-- Definitional unfolding of `kroneckerZero`. -/
theorem kroneckerZero_def (n : ℕ) :
    kroneckerZero n = if n = 0 then 1 else 0 := rfl

@[simp, grind =]
theorem kroneckerZero_zero : kroneckerZero 0 = 1 := rfl

@[simp, grind =]
theorem kroneckerZero_succ (n : ℕ) : kroneckerZero (n + 1) = 0 := rfl

/-- For `n ≠ 0`, `kroneckerZero n = 0`. -/
theorem kroneckerZero_of_ne_zero {n : ℕ} (hn : n ≠ 0) : kroneckerZero n = 0 := by
  simp [kroneckerZero_def, hn]

/-- `kroneckerZero n` is nonnegative for all `n : ℕ`. -/
theorem kroneckerZero_nonneg (n : ℕ) : 0 ≤ kroneckerZero n := by
  rcases n with _ | n <;> simp

@[simp]
theorem abs_kroneckerZero (n : ℕ) : |kroneckerZero n| = kroneckerZero n :=
  abs_of_nonneg (kroneckerZero_nonneg n)

/-- One-sided wall limit and Taylor-transfer principle: if `F` is `C^∞` on an open set `Ω`
containing `(x, 0)` and equals a constant `c` along the upper vertical segment `y ∈ (0, δ)`
(`0 < δ`), then `wallTaylorCoeff m F x = c * kroneckerZero m` for every `m : ℕ` without assuming
any behavior of `F` for `y < 0`. -/
theorem wallTaylorCoeff_eq_mul_kroneckerZero_of_eqOn_Ioo {δ : ℝ} (hδ : 0 < δ)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F Ω)
    {x c : ℝ} (hx : (x, 0) ∈ Ω) (hEq : ∀ y ∈ Set.Ioo 0 δ, F (x, y) = c) (m : ℕ) :
    wallTaylorCoeff m F x = c * kroneckerZero m := by
  have hcont : ContinuousAt (fun y ↦ iteratedDeriv m (fun η ↦ F (x, η)) y) 0 := by
    have hcd : ContDiffOn ℝ ∞ (partialSnd^[m] F) Ω := contDiffOn_iterate_partialSnd hΩ hF m
    have hca : ContinuousAt (fun y ↦ (partialSnd^[m] F) (x, y)) 0 :=
      (hcd.continuousOn.continuousAt (hΩ.mem_nhds hx)).comp
        (continuous_const.prodMk continuous_id).continuousAt
    simpa [iterate_partialSnd_apply] using hca
  have hlim1 : Tendsto (fun y ↦ iteratedDeriv m (fun η ↦ F (x, η)) y) (𝓝[>] 0)
      (𝓝 (iteratedDeriv m (fun η ↦ F (x, η)) 0)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : (fun y ↦ iteratedDeriv m (fun η ↦ F (x, η)) y) =ᶠ[𝓝[>] (0 : ℝ)]
      fun _ ↦ c * kroneckerZero m := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with y hy
    have hnhds : (fun η ↦ F (x, η)) =ᶠ[𝓝 y] fun _ ↦ c := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with η hη
      exact hEq η hη
    rw [hnhds.iteratedDeriv_eq m]
    rcases m with _ | k
    · simp
    · rw [kroneckerZero_succ, mul_zero, iteratedDeriv_succ']
      simp
  have hlim2 : Tendsto (fun y ↦ iteratedDeriv m (fun η ↦ F (x, η)) y) (𝓝[>] 0)
      (𝓝 (c * kroneckerZero m)) :=
    tendsto_const_nhds.congr' hev.symm
  have hval : iteratedDeriv m (fun η ↦ F (x, η)) 0 = c * kroneckerZero m :=
    tendsto_nhds_unique hlim1 hlim2
  rw [wallTaylorCoeff_def, hval]
  rcases m with _ | k <;> simp

end KroneckerAndWallTransfer

end Papers.arxiv_2609_16442
