module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingcheng Hu, Zhaoxiang Li,
   "CARE-SAV: A Conditioning-Aware Random-Feature Framework for Energy-Stable Simulation of
   Gradient Flows", arXiv:2608.25300 (v1), https://arxiv.org/abs/2608.25300v1. Original paper
   Copyright © 2026 Bingcheng Hu, Zhaoxiang Li, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2608_25300.PeriodicCalculus

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Canonical Periodic Phase-Field Benchmark PDEs (Allen--Cahn, Cahn--Hilliard, Phase-Field Crystal)

Formalization of the first three periodic gradient-flow benchmark PDEs of Section 6:
one-dimensional Allen--Cahn, two-dimensional Cahn--Hilliard, and the sixth-order two-dimensional
Phase-Field Crystal (PFC) model with SAV operator splitting, establishing exact mass conservation,
SAV nonlinear-energy shift positivity, and exact free-energy dissipation laws.

## Main declarations

- **Allen--Cahn equation (Section 6.1)**: `allenCahnBulkPotential`, `allenCahnInitial`,
  `allenCahnInitial_neg_one_eq_one`, `allenCahnBulkIntegral_add_pos`, `allenCahnEnergy`,
  `hasDerivAt_allenCahnEnergy`, `deriv_allenCahnEnergy_nonpos`.
- **Cahn--Hilliard equation (Section 6.2)**: `cahnHilliardMu`, `cahnHilliardEnergy`,
  `hasDerivAt_cahnHilliardMass`, `hasDerivAt_cahnHilliardEnergy`,
  `deriv_cahnHilliardEnergy_nonpos`.
- **Phase-Field Crystal model (Section 6.3)**: `swiftHohenbergOp`,
  `periodic2D_integral_mul_swiftHohenbergOp`, `pfcInitial`, `isPeriodic2D_pfcInitial`, `pfcMu`,
  `pfcEnergy`, `pfcLinearEnergy`, `pfcNonlinearDensity`, `pfcNonlinearEnergy`,
  `pfcEnergy_eq_linear_add_nonlinear`, `pfcNonlinearEnergy_add_pos`, `hasDerivAt_pfcMass`,
  `hasDerivAt_pfcEnergy`, `deriv_pfcEnergy_nonpos`.

## Source correspondence

- `CARE-SAV0824.tex` (`arXiv:2608.25300v1`):
  - Section 6.1, Allen--Cahn Equation (lines 895--903, Eq. (6.2)): `allenCahnBulkPotential`,
    `allenCahnInitial`, `allenCahnInitial_neg_one_eq_one`, `allenCahnBulkIntegral_add_pos`,
    `allenCahnEnergy`, `hasDerivAt_allenCahnEnergy`, `deriv_allenCahnEnergy_nonpos`.
  - Section 6.2, Cahn--Hilliard Equation (lines 957--975, Eqs. (6.3)--(6.5)): `cahnHilliardMu`,
    `cahnHilliardEnergy`, `hasDerivAt_cahnHilliardMass`, `hasDerivAt_cahnHilliardEnergy`,
    `deriv_cahnHilliardEnergy_nonpos`.
  - Section 6.3, Phase-Field Crystal Model (lines 1029--1049, Eqs. (6.6)--(6.8)):
    `swiftHohenbergOp`, `periodic2D_integral_mul_swiftHohenbergOp`, `pfcInitial`,
    `isPeriodic2D_pfcInitial`, `pfcMu`, `pfcEnergy`, `pfcLinearEnergy`, `pfcNonlinearDensity`,
    `pfcNonlinearEnergy`, `pfcEnergy_eq_linear_add_nonlinear`, `pfcNonlinearEnergy_add_pos`,
    `hasDerivAt_pfcMass`, `hasDerivAt_pfcEnergy`, `deriv_pfcEnergy_nonpos`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2608_25300

/-! ### 3. Benchmark Gradient-Flow PDE Models -/

/-! #### 3.1 One-Dimensional Allen--Cahn Equation -/

section AllenCahn

/-- Quartic double-well bulk potential `(5 / 4) * (s ^ 2 - 1) ^ 2` for the Allen--Cahn equation. -/
noncomputable def allenCahnBulkPotential (s : ℝ) : ℝ :=
  (5 / 4 : ℝ) * (s ^ 2 - 1) ^ 2

theorem allenCahnBulkPotential_def (s : ℝ) :
    allenCahnBulkPotential s = (5 / 4 : ℝ) * (s ^ 2 - 1) ^ 2 := rfl

theorem allenCahnBulkPotential_nonneg (s : ℝ) : 0 ≤ allenCahnBulkPotential s := by
  rw [allenCahnBulkPotential_def]; positivity

/-- Exact derivative `5 * s ^ 3 - 5 * s` of `allenCahnBulkPotential`. -/
theorem hasDerivAt_allenCahnBulkPotential (s : ℝ) :
    HasDerivAt allenCahnBulkPotential (5 * s ^ 3 - 5 * s) s := by
  unfold allenCahnBulkPotential
  convert (((hasDerivAt_pow 2 s).sub_const 1).pow 2).const_mul (5 / 4 : ℝ) using 1
  ring

/-- Because `allenCahnBulkPotential ≥ 0` everywhere, the nonlinear bulk energy plus any `C₀ > 0`
is strictly positive on `[-1, 1]`. -/
theorem allenCahnBulkIntegral_add_pos {u : ℝ → ℝ} {C₀ : ℝ} (hC₀ : 0 < C₀) :
    0 < (∫ x in (-1 : ℝ)..1, allenCahnBulkPotential (u x)) + C₀ := by
  linarith [intervalIntegral.integral_nonneg (μ := volume) (a := -1) (b := 1) (by norm_num)
    fun x _ ↦ allenCahnBulkPotential_nonneg (u x)]

/-- Allen--Cahn benchmark initial profile `x ^ 2 * cos (π * x)` on `[-1, 1]`. -/
noncomputable def allenCahnInitial (x : ℝ) : ℝ :=
  x ^ 2 * Real.cos (Real.pi * x)

theorem allenCahnInitial_def (x : ℝ) :
    allenCahnInitial x = x ^ 2 * Real.cos (Real.pi * x) := rfl

/-- Boundary compatibility `allenCahnInitial (-1) = allenCahnInitial 1` on `[-1, 1]`. -/
theorem allenCahnInitial_neg_one_eq_one : allenCahnInitial (-1) = allenCahnInitial 1 := by
  simp [allenCahnInitial_def, mul_neg, Real.cos_neg]

/-- Free-energy functional `∫_{-1}^1 ((ε^2 / 2) |u_x|^2 + (5 / 4)(u^2 - 1)^2) dx` of the
one-dimensional Allen--Cahn equation. -/
noncomputable def allenCahnEnergy (ε : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, ((ε ^ 2 / 2) * (deriv u x) ^ 2 + allenCahnBulkPotential (u x))

theorem allenCahnEnergy_def (ε : ℝ) (u : ℝ → ℝ) :
    allenCahnEnergy ε u =
      ∫ x in (-1 : ℝ)..1, ((ε ^ 2 / 2) * (deriv u x) ^ 2 + allenCahnBulkPotential (u x)) := rfl

/-- Exact energy dissipation law `(d/dt) E(u(t)) = - ∫_{-1}^1 (∂_t u)^2 dx` for smooth `2`-periodic
solutions of the Allen--Cahn equation `u_t - ε^2 u_{xx} + 5 u^3 - 5 u = 0`. -/
theorem hasDerivAt_allenCahnEnergy {ε : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u))
    (hper : ∀ t, Function.Periodic (u t) 2)
    (hpde : ∀ t x, deriv (fun τ ↦ u τ x) t - ε ^ 2 * deriv (deriv (u t)) x +
      5 * u t x ^ 3 - 5 * u t x = 0) (t : ℝ) :
    HasDerivAt (fun τ ↦ allenCahnEnergy ε (u τ))
      (-(∫ x in (-1 : ℝ)..1, (deriv (fun τ ↦ u τ x) t) ^ 2)) t := by
  set F := Function.uncurry u
  have hux_cd : ContDiff ℝ 2 (Function.uncurry fun τ x ↦ deriv (u τ) x) := by
    have heq : (Function.uncurry fun τ x ↦ deriv (u τ) x) =
        fun q ↦ (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) (fderiv ℝ F q) :=
      funext fun q ↦ deriv_snd_eq_fderiv (hu.differentiable (by norm_num) q)
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (hu.fderiv_right (by norm_num))
  have hInt_cd : ContDiff ℝ 1 (Function.uncurry fun τ x ↦
      (ε ^ 2 / 2) * (deriv (u τ) x) ^ 2 + allenCahnBulkPotential (u τ x)) := by
    have hb : ContDiff ℝ 2 (Function.uncurry fun τ x ↦ allenCahnBulkPotential (u τ x)) := by
      have hfun : (Function.uncurry fun τ x ↦ allenCahnBulkPotential (u τ x)) =
          fun q ↦ (5 / 4 : ℝ) * (F q ^ 2 - 1) ^ 2 :=
        funext fun ⟨τ, x⟩ ↦ by simp [F, allenCahnBulkPotential_def]
      rw [hfun]
      exact contDiff_const.mul (((hu.of_le (by norm_num)).pow 2).sub contDiff_const |>.pow 2)
    exact ((contDiff_const.mul (hux_cd.pow 2)).add hb).of_le one_le_two
  have hleib := hasDerivAt_intervalIntegral_of_contDiff (-1) 1 t (contDiff_of_uncurry hInt_cd)
  have hpt : ∀ x : ℝ, deriv (fun τ ↦ (ε ^ 2 / 2) * (deriv (u τ) x) ^ 2 +
        allenCahnBulkPotential (u τ x)) t =
      ε ^ 2 * deriv (u t) x * deriv (fun ξ ↦ deriv (fun τ ↦ u τ ξ) t) x +
        (5 * u t x ^ 3 - 5 * u t x) * deriv (fun τ ↦ u τ x) t := fun x ↦ by
    have h1 := hasDerivAt_fst_of_contDiff (contDiff_of_uncurry (hu.of_le (by norm_num))) t x
    have h2 : HasDerivAt (fun τ ↦ deriv (u τ) x)
        (deriv (fun ξ ↦ deriv (fun τ ↦ u τ ξ) t) x) t := by
      rw [← deriv_time_space_comm_1D (hu.of_le (by norm_num)) t x]
      exact hasDerivAt_fst_of_contDiff (contDiff_of_uncurry (hux_cd.of_le one_le_two)) t x
    have hbulk_d : HasDerivAt (fun τ ↦ allenCahnBulkPotential (u τ x))
        ((5 * u t x ^ 3 - 5 * u t x) * deriv (fun τ ↦ u τ x) t) t :=
      HasDerivAt.comp (h₂ := allenCahnBulkPotential) (h := fun τ ↦ u τ x) t
        (hasDerivAt_allenCahnBulkPotential (u t x)) h1
    have hsum : HasDerivAt
        (fun τ ↦ (ε ^ 2 / 2) * (deriv (u τ) x) ^ 2 + allenCahnBulkPotential (u τ x)) _ t :=
      ((h2.pow 2).const_mul (ε ^ 2 / 2)).add hbulk_d
    rw [hsum.deriv]; ring
  simp_rw [hpt] at hleib
  have hut_cd : ContDiff ℝ 1 (fun x ↦ deriv (fun τ ↦ u τ x) t) := by
    have heq : (fun x ↦ deriv (fun τ ↦ u τ x) t) =
        fun x ↦ (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) (fderiv ℝ F (t, x)) :=
      funext fun x ↦ deriv_fst_eq_fderiv (hu.differentiable (by norm_num) (t, x))
    rw [heq]
    exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
      (hu.fderiv_right (by norm_num)) |>.comp (contDiff_const.prodMk contDiff_id)).of_le one_le_two
  have hut_per : Function.Periodic (fun x ↦ deriv (fun τ ↦ u τ x) t) 2 := fun x ↦ by
    simp only [funext (fun τ ↦ hper τ x)]
  have hut_t2 : ContDiff ℝ 2 (u t) := (contDiff_slice hu t).of_le (by norm_num)
  have hut_c := hut_cd.continuous
  have hux_c := (contDiff_slice hux_cd t).continuous
  have hutx_c := hut_cd.continuous_deriv le_rfl
  have hu_c := hut_t2.continuous
  have huxx_c : Continuous (deriv (deriv (u t))) := (hut_t2.iterate_deriv' 0 2).continuous
  have hibp := periodic_integral_mul_deriv_deriv (a := -1) (L := 2) hut_cd hut_t2 hut_per (hper t)
  rw [show (-1 : ℝ) + 2 = 1 by norm_num] at hibp
  refine hleib.congr_deriv ?_
  have hfirst : (∫ x in (-1 : ℝ)..1,
        ε ^ 2 * deriv (u t) x * deriv (fun ξ ↦ deriv (fun τ ↦ u τ ξ) t) x) =
      ∫ x in (-1 : ℝ)..1, -(ε ^ 2 * (deriv (fun τ ↦ u τ x) t * deriv (deriv (u t)) x)) := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      show (∫ x in (-1 : ℝ)..1,
          ε ^ 2 * deriv (u t) x * deriv (fun ξ ↦ deriv (fun τ ↦ u τ ξ) t) x) =
        ε ^ 2 * ∫ x in (-1 : ℝ)..1,
          deriv (fun ξ ↦ deriv (fun τ ↦ u τ ξ) t) x * deriv (u t) x by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring,
      hibp]
    ring
  rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x ↦ _).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x ↦ _).intervalIntegrable _ _),
    hfirst, ← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x ↦ _).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x ↦ _).intervalIntegrable _ _),
    ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun x _ ↦ by
    have hpt_eq := hpde t x
    linear_combination deriv (fun τ ↦ u τ x) t * hpt_eq

/-- Nonpositivity `(d/dt) E(u(t)) ≤ 0` of the Allen--Cahn free-energy derivative. -/
theorem deriv_allenCahnEnergy_nonpos {ε : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u))
    (hper : ∀ t, Function.Periodic (u t) 2)
    (hpde : ∀ t x, deriv (fun τ ↦ u τ x) t - ε ^ 2 * deriv (deriv (u t)) x +
      5 * u t x ^ 3 - 5 * u t x = 0) (t : ℝ) :
    deriv (fun τ ↦ allenCahnEnergy ε (u τ)) t ≤ 0 := by
  rw [(hasDerivAt_allenCahnEnergy hu hper hpde t).deriv]
  exact neg_nonpos.mpr (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)

end AllenCahn

/-! #### 3.2 Two-Dimensional Cahn--Hilliard Equation -/

section CahnHilliard

/-- Chemical potential `μ = -ε^2 Δu + u^3 - u` of the 2D Cahn--Hilliard equation. -/
noncomputable def cahnHilliardMu (ε : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -ε ^ 2 * laplacian2D u p + u p ^ 3 - u p

theorem cahnHilliardMu_def (ε : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    cahnHilliardMu ε u p = -ε ^ 2 * laplacian2D u p + u p ^ 3 - u p := rfl

/-- Free energy `∬_{[-1,1]^2} ((ε^2 / 2)|∇u|^2 + (1 / 4)(u^2 - 1)^2) dx dy` of the 2D
Cahn--Hilliard equation. -/
noncomputable def cahnHilliardEnergy (ε : ℝ) (u : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
    ((ε ^ 2 / 2) * (partialX u (x, y) ^ 2 + partialY u (x, y) ^ 2) +
      (1 / 4 : ℝ) * (u (x, y) ^ 2 - 1) ^ 2)

theorem cahnHilliardEnergy_def (ε : ℝ) (u : ℝ × ℝ → ℝ) :
    cahnHilliardEnergy ε u =
      ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
        ((ε ^ 2 / 2) * (partialX u (x, y) ^ 2 + partialY u (x, y) ^ 2) +
          (1 / 4 : ℝ) * (u (x, y) ^ 2 - 1) ^ 2) := rfl

/-- Exact mass conservation `(d/dt) ∬_{[-1,1]^2} u(t, x, y) dy dx = 0` for smooth `2`-periodic
solutions of the Cahn--Hilliard equation `u_t = Δμ`. -/
theorem hasDerivAt_cahnHilliardMass {ε : ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 5 (Function.uncurry u))
    (hper : ∀ t, IsPeriodic2D 2 (u t))
    (hpde : ∀ t p, deriv (fun τ ↦ u τ p) t = laplacian2D (cahnHilliardMu ε (u t)) p) (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, u τ (x, y)) 0 t := by
  have hleib := hasDerivAt_double_intervalIntegral_of_contDiff
    (g := fun τ x y ↦ u τ (x, y)) (-1) 1 (-1) 1 t
    ((hu.of_le (by norm_num)).comp contDiff_reassoc)
  simp_rw [hpde t] at hleib
  have hut4 : ContDiff ℝ (2 + 2) (u t) := (contDiff_slice hu t).of_le (by norm_num)
  have hut2 : ContDiff ℝ 2 (u t) := hut4.of_le (by norm_num)
  have hmu_cd : ContDiff ℝ 2 (cahnHilliardMu ε (u t)) :=
    ((contDiff_const.neg.mul (contDiff_laplacian2D hut4)).add (hut2.pow 3)).sub hut2
  have hmu_per : IsPeriodic2D 2 (cahnHilliardMu ε (u t)) :=
    ⟨fun x y ↦ by simp [cahnHilliardMu_def, (hper t).laplacian2D.1 x y, (hper t).1 x y],
      fun x y ↦ by simp [cahnHilliardMu_def, (hper t).laplacian2D.2 x y, (hper t).2 x y]⟩
  have hzero := periodic2D_integral_laplacian_eq_zero (a := -1) (b := -1) (L := 2) hmu_cd hmu_per
  rw [show (-1 : ℝ) + 2 = 1 by norm_num] at hzero
  rwa [hzero] at hleib

/-- Exact free-energy dissipation `(d/dt) E(u(t)) = - ∬_{[-1,1]^2} |∇μ|^2 dy dx` for smooth
`2`-periodic solutions of the 2D Cahn--Hilliard equation. -/
theorem hasDerivAt_cahnHilliardEnergy {ε : ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 5 (Function.uncurry u))
    (hper : ∀ t, IsPeriodic2D 2 (u t))
    (hpde : ∀ t p, deriv (fun τ ↦ u τ p) t = laplacian2D (cahnHilliardMu ε (u t)) p) (t : ℝ) :
    HasDerivAt (fun τ ↦ cahnHilliardEnergy ε (u τ))
      (-(∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
          (partialX (cahnHilliardMu ε (u t)) (x, y) ^ 2 +
            partialY (cahnHilliardMu ε (u t)) (x, y) ^ 2))) t := by
  have hrew : (-1 : ℝ) + 2 = 1 := by norm_num
  have hdir : HasDerivAt
      (fun τ ↦ ε ^ 2 * ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
        (1 / 2 : ℝ) * (partialX (u τ) (x, y) ^ 2 + partialY (u τ) (x, y) ^ 2))
      (ε ^ 2 * -(∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
        deriv (fun τ ↦ u τ (x, y)) t * laplacian2D (u t) (x, y))) t := by
    simpa only [hrew] using (hasDerivAt_dirichletEnergy2D (a := -1) (b := -1) (L := 2)
      (hu.of_le (by norm_num)) hper t).const_mul (ε ^ 2)
  have hbulk_cd : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦
      (1 / 4 : ℝ) * (u q.1.1 (q.1.2, q.2) ^ 2 - 1) ^ 2) :=
    contDiff_const.mul ((((hu.of_le (by norm_num)).comp contDiff_reassoc).pow 2).sub
      contDiff_const |>.pow 2)
  have hbulk := hasDerivAt_double_intervalIntegral_of_contDiff
    (g := fun τ x y ↦ (1 / 4 : ℝ) * (u τ (x, y) ^ 2 - 1) ^ 2) (-1) 1 (-1) 1 t hbulk_cd
  set ut : ℝ × ℝ → ℝ := fun p ↦ deriv (fun τ ↦ u τ p) t
  have hpt : ∀ x y : ℝ, deriv (fun τ ↦ (1 / 4 : ℝ) * (u τ (x, y) ^ 2 - 1) ^ 2) t =
      (u t (x, y) ^ 3 - u t (x, y)) * ut (x, y) := fun x y ↦ by
    have h1 := hasDerivAt_fst_of_contDiff (contDiff_of_uncurry (hu.of_le (by norm_num))) t (x, y)
    have hcomb : HasDerivAt (fun τ ↦ (1 / 4 : ℝ) * (u τ (x, y) ^ 2 - 1) ^ 2) _ t :=
      (((h1.pow 2).sub_const 1).pow 2).const_mul (1 / 4 : ℝ)
    rw [hcomb.deriv]; simp only [Pi.pow_apply]; ring
  simp_rw [hpt] at hbulk
  have hfun : (fun τ ↦ cahnHilliardEnergy ε (u τ)) =
      fun τ ↦ ε ^ 2 * (∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
          (1 / 2 : ℝ) * (partialX (u τ) (x, y) ^ 2 + partialY (u τ) (x, y) ^ 2)) +
        ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, (1 / 4 : ℝ) * (u τ (x, y) ^ 2 - 1) ^ 2 := by
    ext τ
    have huτ : ContDiff ℝ (0 + 1) (u τ) := (contDiff_slice hu τ).of_le (by norm_num)
    have hux_c := (contDiff_partialX huτ).continuous
    have huy_c := (contDiff_partialY huτ).continuous
    have hu_c := huτ.continuous
    rw [cahnHilliardEnergy_def, double_integral_add (by fun_prop) (by fun_prop),
      ← double_integral_const_mul]
    congr 1
    exact intervalIntegral.integral_congr fun _ _ ↦ intervalIntegral.integral_congr fun _ _ ↦ by
      ring
  rw [hfun]
  refine (hdir.add hbulk).congr_deriv ?_
  have hut4 : ContDiff ℝ (2 + 2) (u t) := (contDiff_slice hu t).of_le (by norm_num)
  have hut2 : ContDiff ℝ 2 (u t) := hut4.of_le (by norm_num)
  have hmu_cd : ContDiff ℝ 2 (cahnHilliardMu ε (u t)) :=
    ((contDiff_const.neg.mul (contDiff_laplacian2D hut4)).add (hut2.pow 3)).sub hut2
  have hmu_per : IsPeriodic2D 2 (cahnHilliardMu ε (u t)) :=
    ⟨fun x y ↦ by simp [cahnHilliardMu_def, (hper t).laplacian2D.1 x y, (hper t).1 x y],
      fun x y ↦ by simp [cahnHilliardMu_def, (hper t).laplacian2D.2 x y, (hper t).2 x y]⟩
  have hut_c := (contDiff_time_deriv_2D
    (hu.of_le (show (1 : WithTop ℕ∞) + 1 ≤ 5 by norm_num)) t).continuous
  have hlap_c := (contDiff_laplacian2D (hut2.of_le (by norm_num) : ContDiff ℝ (0 + 2) (u t))
    ).continuous
  have hu_c := hut2.continuous
  have hgreen := periodic2D_integral_mul_laplacian (a := -1) (b := -1) (L := 2)
    (hmu_cd.of_le one_le_two) hmu_cd hmu_per hmu_per
  rw [hrew] at hgreen
  have hcomb_int :
      ε ^ 2 * -(∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, ut (x, y) * laplacian2D (u t) (x, y)) +
          (∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, (u t (x, y) ^ 3 - u t (x, y)) * ut (x, y)) =
        ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
          cahnHilliardMu ε (u t) (x, y) * laplacian2D (cahnHilliardMu ε (u t)) (x, y) := by
    rw [show ε ^ 2 * -(∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
            ut (x, y) * laplacian2D (u t) (x, y)) =
          ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
            -ε ^ 2 * (ut (x, y) * laplacian2D (u t) (x, y)) by
        rw [double_integral_const_mul]; ring,
      ← double_integral_add (by fun_prop) (by fun_prop)]
    refine intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [cahnHilliardMu_def, ut, hpde t (x, y)]; ring
  rw [hcomb_int, hgreen]
  congr 1
  exact intervalIntegral.integral_congr fun _ _ ↦ intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Nonpositivity `(d/dt) E(u(t)) ≤ 0` of the Cahn--Hilliard free-energy derivative. -/
theorem deriv_cahnHilliardEnergy_nonpos {ε : ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 5 (Function.uncurry u))
    (hper : ∀ t, IsPeriodic2D 2 (u t))
    (hpde : ∀ t p, deriv (fun τ ↦ u τ p) t = laplacian2D (cahnHilliardMu ε (u t)) p) (t : ℝ) :
    deriv (fun τ ↦ cahnHilliardEnergy ε (u τ)) t ≤ 0 := by
  rw [(hasDerivAt_cahnHilliardEnergy hu hper hpde t).deriv]
  exact neg_nonpos.mpr
    (double_integral_nonneg
      (fun x y ↦ partialX (cahnHilliardMu ε (u t)) (x, y) ^ 2 +
        partialY (cahnHilliardMu ε (u t)) (x, y) ^ 2)
      (by norm_num) (by norm_num) fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))

end CahnHilliard

/-! #### 3.3 Two-Dimensional Phase-Field Crystal (PFC) Model -/

section PhaseFieldCrystal

/-- Fourth-order Swift--Hohenberg linear differential operator
`(Δ + 1)^2 u = Δ(Δu) + 2 Δu + u` on `ℝ × ℝ`. -/
noncomputable def swiftHohenbergOp (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  laplacian2D (laplacian2D u) p + 2 * laplacian2D u p + u p

theorem swiftHohenbergOp_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    swiftHohenbergOp u p = laplacian2D (laplacian2D u) p + 2 * laplacian2D u p + u p := rfl

theorem IsPeriodic2D.swiftHohenbergOp {L : ℝ} {u : ℝ × ℝ → ℝ} (hu : IsPeriodic2D L u) :
    IsPeriodic2D L (Papers.arxiv_2608_25300.swiftHohenbergOp u) :=
  ⟨fun x y ↦ by
    simp [swiftHohenbergOp_def, hu.laplacian2D.laplacian2D.1 x y, hu.laplacian2D.1 x y, hu.1 x y],
    fun x y ↦ by
    simp [swiftHohenbergOp_def, hu.laplacian2D.laplacian2D.2 x y, hu.laplacian2D.2 x y, hu.2 x y]⟩

private lemma contDiff_swiftHohenbergOp {n : WithTop ℕ∞} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ (n + 4) u) : ContDiff ℝ n (swiftHohenbergOp u) := by
  have hu22 : ContDiff ℝ ((n + 2) + 2) u := by
    rwa [add_assoc, show (2 : WithTop ℕ∞) + 2 = 4 by norm_num]
  have hlap : ContDiff ℝ (n + 2) (laplacian2D u) := contDiff_laplacian2D hu22
  exact ((contDiff_laplacian2D hlap).add
    (contDiff_const.mul (hlap.of_le le_self_add))).add (hu.of_le le_self_add)

/-- Periodic bilinear factorization of `swiftHohenbergOp` on `[a, a + L] × [b, b + L]`:
for `L`-periodic `C^4` fields `v` and `w`,
`∬ v ((Δ + 1)^2 w) = ∬ (Δv + v)(Δw + w)`. -/
theorem periodic2D_integral_mul_swiftHohenbergOp {v w : ℝ × ℝ → ℝ} {a b L : ℝ}
    (hv : ContDiff ℝ 4 v) (hw : ContDiff ℝ 4 w)
    (hv_per : IsPeriodic2D L v) (hw_per : IsPeriodic2D L w) :
    (∫ x in a..(a + L), ∫ y in b..(b + L), v (x, y) * swiftHohenbergOp w (x, y)) =
      ∫ x in a..(a + L), ∫ y in b..(b + L),
        (laplacian2D v (x, y) + v (x, y)) * (laplacian2D w (x, y) + w (x, y)) := by
  have hv22 : ContDiff ℝ (2 + 2) v := by simpa [show (2 : WithTop ℕ∞) + 2 = 4 by norm_num] using hv
  have hw22 : ContDiff ℝ (2 + 2) w := by simpa [show (2 : WithTop ℕ∞) + 2 = 4 by norm_num] using hw
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by norm_num)
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hlap_v := contDiff_laplacian2D hv22
  have hlap_w := contDiff_laplacian2D hw22
  have hv_c := hv2.continuous
  have hw_c := hw2.continuous
  have hlv_c := hlap_v.continuous
  have hlw_c := hlap_w.continuous
  have hblw_c := (contDiff_laplacian2D (by simpa using hlap_w : ContDiff ℝ (0 + 2) _)).continuous
  have hsym1 := periodic2D_integral_mul_laplacian_symm (a := a) (b := b) hv2 hlap_w
    hv_per hw_per.laplacian2D
  have hsym2 := periodic2D_integral_mul_laplacian_symm (a := a) (b := b) hv2 hw2 hv_per hw_per
  have hexp1 : (∫ x in a..(a + L), ∫ y in b..(b + L), v (x, y) * swiftHohenbergOp w (x, y)) =
      (∫ x in a..(a + L), ∫ y in b..(b + L), v (x, y) * laplacian2D (laplacian2D w) (x, y)) +
        (∫ x in a..(a + L), ∫ y in b..(b + L), v (x, y) * laplacian2D w (x, y)) +
        (∫ x in a..(a + L), ∫ y in b..(b + L), v (x, y) * laplacian2D w (x, y)) +
        (∫ x in a..(a + L), ∫ y in b..(b + L), v (x, y) * w (x, y)) := by
    rw [show (∫ x in a..(a + L), ∫ y in b..(b + L), v (x, y) * swiftHohenbergOp w (x, y)) =
        ∫ x in a..(a + L), ∫ y in b..(b + L),
          (v (x, y) * laplacian2D (laplacian2D w) (x, y) + v (x, y) * laplacian2D w (x, y) +
            v (x, y) * laplacian2D w (x, y) + v (x, y) * w (x, y)) from
      intervalIntegral.integral_congr fun _ _ ↦ intervalIntegral.integral_congr fun _ _ ↦ by
        rw [swiftHohenbergOp_def]; ring,
      double_integral_add (by fun_prop) (by fun_prop),
      double_integral_add (by fun_prop) (by fun_prop),
      double_integral_add (by fun_prop) (by fun_prop)]
  have hexp2 : (∫ x in a..(a + L), ∫ y in b..(b + L),
        (laplacian2D v (x, y) + v (x, y)) * (laplacian2D w (x, y) + w (x, y))) =
      (∫ x in a..(a + L), ∫ y in b..(b + L), laplacian2D v (x, y) * laplacian2D w (x, y)) +
        (∫ x in a..(a + L), ∫ y in b..(b + L), laplacian2D v (x, y) * w (x, y)) +
        (∫ x in a..(a + L), ∫ y in b..(b + L), v (x, y) * laplacian2D w (x, y)) +
        (∫ x in a..(a + L), ∫ y in b..(b + L), v (x, y) * w (x, y)) := by
    rw [show (∫ x in a..(a + L), ∫ y in b..(b + L),
          (laplacian2D v (x, y) + v (x, y)) * (laplacian2D w (x, y) + w (x, y))) =
        ∫ x in a..(a + L), ∫ y in b..(b + L),
          (laplacian2D v (x, y) * laplacian2D w (x, y) + laplacian2D v (x, y) * w (x, y) +
            v (x, y) * laplacian2D w (x, y) + v (x, y) * w (x, y)) from
      intervalIntegral.integral_congr fun _ _ ↦ intervalIntegral.integral_congr fun _ _ ↦ by ring,
      double_integral_add (by fun_prop) (by fun_prop),
      double_integral_add (by fun_prop) (by fun_prop),
      double_integral_add (by fun_prop) (by fun_prop)]
  linarith

/-- Benchmark initial profile `0.5 * sin(2π x / 32) * sin(2π y / 32)` for the 2D Phase-Field
Crystal model on `[0, 32]^2`. -/
noncomputable def pfcInitial (p : ℝ × ℝ) : ℝ :=
  0.5 * Real.sin (2 * Real.pi * p.1 / 32) * Real.sin (2 * Real.pi * p.2 / 32)

theorem pfcInitial_def (p : ℝ × ℝ) :
    pfcInitial p = 0.5 * Real.sin (2 * Real.pi * p.1 / 32) * Real.sin (2 * Real.pi * p.2 / 32) :=
  rfl

/-- Bi-periodicity of `pfcInitial` with period `32` on `ℝ × ℝ`. -/
theorem isPeriodic2D_pfcInitial : IsPeriodic2D 32 pfcInitial :=
  ⟨fun x y ↦ by simp only [pfcInitial_def, show 2 * Real.pi * (x + 32) / 32 =
      2 * Real.pi * x / 32 + 2 * Real.pi by ring, Real.sin_add_two_pi],
    fun x y ↦ by simp only [pfcInitial_def, show 2 * Real.pi * (y + 32) / 32 =
      2 * Real.pi * y / 32 + 2 * Real.pi by ring, Real.sin_add_two_pi]⟩

/-- Chemical potential `μ = [r + (Δ + 1)^2] u + u^3` of the 2D Phase-Field Crystal model. -/
noncomputable def pfcMu (r : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  r * u p + swiftHohenbergOp u p + u p ^ 3

theorem pfcMu_def (r : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    pfcMu r u p = r * u p + swiftHohenbergOp u p + u p ^ 3 := rfl

/-- Free-energy functional `∬_{[0,32]^2} ((1/2) u (r u + (Δ + 1)^2 u) + (1/4) u^4) dy dx` of the
2D Phase-Field Crystal model. -/
noncomputable def pfcEnergy (r : ℝ) (u : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..32, ∫ y in (0 : ℝ)..32,
    ((1 / 2 : ℝ) * u (x, y) * (r * u (x, y) + swiftHohenbergOp u (x, y)) +
      (1 / 4 : ℝ) * u (x, y) ^ 4)

theorem pfcEnergy_def (r : ℝ) (u : ℝ × ℝ → ℝ) :
    pfcEnergy r u =
      ∫ x in (0 : ℝ)..32, ∫ y in (0 : ℝ)..32,
        ((1 / 2 : ℝ) * u (x, y) * (r * u (x, y) + swiftHohenbergOp u (x, y)) +
          (1 / 4 : ℝ) * u (x, y) ^ 4) := rfl

/-- Nonnegative linear Swift--Hohenberg energy `(1/2) ∬_{[0,32]^2} (Δu + u)^2 dy dx` used in the
SAV operator splitting of `pfcEnergy` for arbitrary `r ∈ ℝ` (including `r < 0`). -/
noncomputable def pfcLinearEnergy (u : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..32, ∫ y in (0 : ℝ)..32,
    (1 / 2 : ℝ) * (laplacian2D u (x, y) + u (x, y)) ^ 2

theorem pfcLinearEnergy_def (u : ℝ × ℝ → ℝ) :
    pfcLinearEnergy u =
      ∫ x in (0 : ℝ)..32, ∫ y in (0 : ℝ)..32,
        (1 / 2 : ℝ) * (laplacian2D u (x, y) + u (x, y)) ^ 2 := rfl

theorem pfcLinearEnergy_nonneg (u : ℝ × ℝ → ℝ) : 0 ≤ pfcLinearEnergy u :=
  double_integral_nonneg (fun x y ↦ (1 / 2 : ℝ) * (laplacian2D u (x, y) + u (x, y)) ^ 2)
    (by norm_num) (by norm_num) fun _ _ ↦ by positivity

/-- Bulk nonlinear density `(r / 2) * s ^ 2 + (1 / 4) * s ^ 4` in the SAV splitting of the PFC
free energy, absorbing `r * u^2 / 2` so that the linear part remains nonnegative even when `r < 0`.
-/
noncomputable def pfcNonlinearDensity (r s : ℝ) : ℝ :=
  (r / 2) * s ^ 2 + (1 / 4 : ℝ) * s ^ 4

theorem pfcNonlinearDensity_def (r s : ℝ) :
    pfcNonlinearDensity r s = (r / 2) * s ^ 2 + (1 / 4 : ℝ) * s ^ 4 := rfl

/-- Uniform lower bound `-(r ^ 2 / 4) ≤ pfcNonlinearDensity r s` for all `r, s : ℝ`. -/
theorem pfcNonlinearDensity_lower_bound (r s : ℝ) :
    -(r ^ 2 / 4) ≤ pfcNonlinearDensity r s := by
  rw [pfcNonlinearDensity_def]; nlinarith [sq_nonneg (s ^ 2 + r)]

/-- Bulk nonlinear free-energy integral `∬_{[0,32]^2} pfcNonlinearDensity r (u(x,y)) dy dx`. -/
noncomputable def pfcNonlinearEnergy (r : ℝ) (u : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..32, ∫ y in (0 : ℝ)..32, pfcNonlinearDensity r (u (x, y))

theorem pfcNonlinearEnergy_def (r : ℝ) (u : ℝ × ℝ → ℝ) :
    pfcNonlinearEnergy r u =
      ∫ x in (0 : ℝ)..32, ∫ y in (0 : ℝ)..32, pfcNonlinearDensity r (u (x, y)) := rfl

/-- Exact SAV operator-splitting decomposition `pfcEnergy r u = pfcLinearEnergy u +
pfcNonlinearEnergy r u` for every `32`-periodic `C^4` field `u` on `[0, 32]^2` and every `r ∈ ℝ`.
-/
theorem pfcEnergy_eq_linear_add_nonlinear (r : ℝ) {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (hper : IsPeriodic2D 32 u) :
    pfcEnergy r u = pfcLinearEnergy u + pfcNonlinearEnergy r u := by
  have hu_c := hu.continuous
  have hsh_c := (contDiff_swiftHohenbergOp (by simpa using hu : ContDiff ℝ (0 + 4) u)).continuous
  have hd_c : Continuous (pfcNonlinearDensity r) := by unfold pfcNonlinearDensity; fun_prop
  have hrew : pfcEnergy r u =
      ∫ x in (0 : ℝ)..32, ∫ y in (0 : ℝ)..32,
        ((1 / 2 : ℝ) * (u (x, y) * swiftHohenbergOp u (x, y)) +
          pfcNonlinearDensity r (u (x, y))) :=
    intervalIntegral.integral_congr fun _ _ ↦ intervalIntegral.integral_congr fun _ _ ↦ by
      rw [pfcNonlinearDensity_def]; ring
  rw [hrew, double_integral_add (by fun_prop) (by fun_prop), double_integral_const_mul,
    ← pfcNonlinearEnergy_def]
  have hlin := periodic2D_integral_mul_swiftHohenbergOp (a := 0) (b := 0) (L := 32) hu hu hper hper
  simp only [zero_add] at hlin
  rw [hlin, pfcLinearEnergy_def, double_integral_const_mul]
  congr 2
  exact intervalIntegral.integral_congr fun _ _ ↦ intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Strict positivity `0 < pfcNonlinearEnergy r u + C₀` of the SAV-shifted nonlinear PFC energy on
`[0, 32]^2` whenever `256 * r ^ 2 < C₀`, valid for all `r ∈ ℝ` (including `r < 0`). -/
theorem pfcNonlinearEnergy_add_pos {r : ℝ} (u : ℝ × ℝ → ℝ) {C₀ : ℝ}
    (hC₀ : 256 * r ^ 2 < C₀) : 0 < pfcNonlinearEnergy r u + C₀ := by
  have hinner : ∀ x : ℝ, -8 * r ^ 2 ≤ ∫ y in (0 : ℝ)..32, pfcNonlinearDensity r (u (x, y)) :=
    fun x ↦ by
      linarith [intervalIntegral_const_le_of_nonpos (a := 0) (b := 32) (by norm_num)
        (by nlinarith [sq_nonneg r]) fun y ↦ pfcNonlinearDensity_lower_bound r (u (x, y))]
  linarith [pfcNonlinearEnergy_def r u, intervalIntegral_const_le_of_nonpos (a := 0) (b := 32)
    (c := -8 * r ^ 2) (by norm_num) (by nlinarith [sq_nonneg r]) hinner]

/-- Exact mass conservation `(d/dt) ∬_{[0,32]^2} u(t, x, y) dy dx = 0` for smooth `32`-periodic
solutions of the 2D Phase-Field Crystal equation `u_t = Δ(pfcMu r u)`. -/
theorem hasDerivAt_pfcMass {r : ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 7 (Function.uncurry u))
    (hper : ∀ t, IsPeriodic2D 32 (u t))
    (hpde : ∀ t p, deriv (fun τ ↦ u τ p) t = laplacian2D (pfcMu r (u t)) p) (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ x in (0 : ℝ)..32, ∫ y in (0 : ℝ)..32, u τ (x, y)) 0 t := by
  have hleib := hasDerivAt_double_intervalIntegral_of_contDiff
    (g := fun τ x y ↦ u τ (x, y)) 0 32 0 32 t
    ((hu.of_le (by norm_num)).comp contDiff_reassoc)
  simp_rw [hpde t] at hleib
  have hut6 : ContDiff ℝ (2 + 4) (u t) := (contDiff_slice hu t).of_le (by norm_num)
  have hut2 : ContDiff ℝ 2 (u t) := hut6.of_le (by norm_num)
  have hmu_cd : ContDiff ℝ 2 (pfcMu r (u t)) :=
    ((contDiff_const.mul hut2).add (contDiff_swiftHohenbergOp hut6)).add (hut2.pow 3)
  have hmu_per : IsPeriodic2D 32 (pfcMu r (u t)) :=
    ⟨fun x y ↦ by simp [pfcMu_def, (hper t).swiftHohenbergOp.1 x y, (hper t).1 x y],
      fun x y ↦ by simp [pfcMu_def, (hper t).swiftHohenbergOp.2 x y, (hper t).2 x y]⟩
  have hzero := periodic2D_integral_laplacian_eq_zero (a := 0) (b := 0) (L := 32) hmu_cd hmu_per
  simp only [zero_add] at hzero
  rwa [hzero] at hleib

/-- Exact free-energy dissipation `(d/dt) E(u(t)) = - ∬_{[0,32]^2} |∇μ|^2 dy dx` for smooth
`32`-periodic solutions of the 2D Phase-Field Crystal equation `u_t = Δ(pfcMu r u)` for all
`r ∈ ℝ` (including `r < 0`). -/
theorem hasDerivAt_pfcEnergy {r : ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 7 (Function.uncurry u))
    (hper : ∀ t, IsPeriodic2D 32 (u t))
    (hpde : ∀ t p, deriv (fun τ ↦ u τ p) t = laplacian2D (pfcMu r (u t)) p) (t : ℝ) :
    HasDerivAt (fun τ ↦ pfcEnergy r (u τ))
      (-(∫ x in (0 : ℝ)..32, ∫ y in (0 : ℝ)..32,
          (partialX (pfcMu r (u t)) (x, y) ^ 2 +
            partialY (pfcMu r (u t)) (x, y) ^ 2))) t := by
  have heq_en : (fun τ ↦ pfcEnergy r (u τ)) =
      fun τ ↦ pfcLinearEnergy (u τ) + pfcNonlinearEnergy r (u τ) := funext fun τ ↦
    pfcEnergy_eq_linear_add_nonlinear r ((contDiff_slice hu τ).of_le (by norm_num)) (hper τ)
  rw [heq_en]
  have hlap_cd := contDiff_time_laplacian2D
    (hu.of_le (show (2 : WithTop ℕ∞) + 2 ≤ 7 by norm_num))
  have hu2_re : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ ↦ u q.1.1 (q.1.2, q.2)) :=
    (hu.of_le (by norm_num)).comp contDiff_reassoc
  have hlin_cd : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦
      (1 / 2 : ℝ) * (laplacian2D (u q.1.1) (q.1.2, q.2) + u q.1.1 (q.1.2, q.2)) ^ 2) :=
    (contDiff_const.mul (((hlap_cd.comp contDiff_reassoc).add hu2_re).pow 2)).of_le one_le_two
  have hnonlin_cd : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦
      pfcNonlinearDensity r (u q.1.1 (q.1.2, q.2))) :=
    ((contDiff_const.mul (hu2_re.pow 2)).add (contDiff_const.mul (hu2_re.pow 4))).of_le one_le_two
  have hlin_leib := hasDerivAt_double_intervalIntegral_of_contDiff
    (g := fun τ x y ↦ (1 / 2 : ℝ) * (laplacian2D (u τ) (x, y) + u τ (x, y)) ^ 2)
    0 32 0 32 t hlin_cd
  have hnonlin_leib := hasDerivAt_double_intervalIntegral_of_contDiff
    (g := fun τ x y ↦ pfcNonlinearDensity r (u τ (x, y))) 0 32 0 32 t hnonlin_cd
  set ut : ℝ × ℝ → ℝ := fun p ↦ deriv (fun τ ↦ u τ p) t
  have hpt_lin : ∀ x y : ℝ,
      deriv (fun τ ↦ (1 / 2 : ℝ) * (laplacian2D (u τ) (x, y) + u τ (x, y)) ^ 2) t =
        (laplacian2D ut (x, y) + ut (x, y)) * (laplacian2D (u t) (x, y) + u t (x, y)) :=
    fun x y ↦ by
      have h1 := hasDerivAt_fst_of_contDiff (contDiff_of_uncurry (hu.of_le (by norm_num))) t (x, y)
      have h2 : HasDerivAt (fun τ ↦ laplacian2D (u τ) (x, y)) (laplacian2D ut (x, y)) t := by
        rw [← deriv_time_laplacian2D_comm (hu.of_le (by norm_num)) t (x, y)]
        exact hasDerivAt_fst_of_contDiff (contDiff_of_uncurry (hlap_cd.of_le one_le_two)) t (x, y)
      have hcomb : HasDerivAt
          (fun τ ↦ (1 / 2 : ℝ) * (laplacian2D (u τ) (x, y) + u τ (x, y)) ^ 2) _ t :=
        ((h2.add h1).pow 2).const_mul (1 / 2 : ℝ)
      rw [hcomb.deriv]; simp only [Pi.add_apply]; ring
  have hpt_nonlin : ∀ x y : ℝ, deriv (fun τ ↦ pfcNonlinearDensity r (u τ (x, y))) t =
      (r * u t (x, y) + u t (x, y) ^ 3) * ut (x, y) := fun x y ↦ by
    have h1 := hasDerivAt_fst_of_contDiff (contDiff_of_uncurry (hu.of_le (by norm_num))) t (x, y)
    have hcomb : HasDerivAt (fun τ ↦ pfcNonlinearDensity r (u τ (x, y))) _ t :=
      ((h1.pow 2).const_mul (r / 2)).add ((h1.pow 4).const_mul (1 / 4 : ℝ))
    rw [hcomb.deriv]; ring
  simp_rw [hpt_lin] at hlin_leib
  simp_rw [hpt_nonlin] at hnonlin_leib
  refine (hlin_leib.add hnonlin_leib :
      HasDerivAt (fun τ ↦ pfcLinearEnergy (u τ) + pfcNonlinearEnergy r (u τ)) _ t).congr_deriv ?_
  have hut6 : ContDiff ℝ (2 + 4) (u t) := (contDiff_slice hu t).of_le (by norm_num)
  have hut4 : ContDiff ℝ 4 (u t) := hut6.of_le (by norm_num)
  have hut2 : ContDiff ℝ 2 (u t) := hut6.of_le (by norm_num)
  have hut_cd4 : ContDiff ℝ 4 ut :=
    contDiff_time_deriv_2D (hu.of_le (show (4 : WithTop ℕ∞) + 1 ≤ 7 by norm_num)) t
  have hut_per : IsPeriodic2D 32 ut :=
    ⟨fun x y ↦ by dsimp [ut]; simp only [funext (fun τ ↦ (hper τ).1 x y)],
      fun x y ↦ by dsimp [ut]; simp only [funext (fun τ ↦ (hper τ).2 x y)]⟩
  have hsh := periodic2D_integral_mul_swiftHohenbergOp (a := 0) (b := 0) (L := 32)
    hut_cd4 hut4 hut_per (hper t)
  simp only [zero_add] at hsh
  have hut_c := hut_cd4.continuous
  have hsh_c := (contDiff_swiftHohenbergOp hut6).continuous
  have hu_c := hut2.continuous
  rw [← hsh, ← double_integral_add (by fun_prop) (by fun_prop)]
  have hmu_cd : ContDiff ℝ 2 (pfcMu r (u t)) :=
    ((contDiff_const.mul hut2).add (contDiff_swiftHohenbergOp hut6)).add (hut2.pow 3)
  have hmu_per : IsPeriodic2D 32 (pfcMu r (u t)) :=
    ⟨fun x y ↦ by simp [pfcMu_def, (hper t).swiftHohenbergOp.1 x y, (hper t).1 x y],
      fun x y ↦ by simp [pfcMu_def, (hper t).swiftHohenbergOp.2 x y, (hper t).2 x y]⟩
  have hgreen := periodic2D_integral_mul_laplacian (a := 0) (b := 0) (L := 32)
    (hmu_cd.of_le one_le_two) hmu_cd hmu_per hmu_per
  simp only [zero_add] at hgreen
  rw [show (∫ x in (0 : ℝ)..32, ∫ y in (0 : ℝ)..32,
        (ut (x, y) * swiftHohenbergOp (u t) (x, y) +
          (r * u t (x, y) + u t (x, y) ^ 3) * ut (x, y))) =
      ∫ x in (0 : ℝ)..32, ∫ y in (0 : ℝ)..32,
        pfcMu r (u t) (x, y) * laplacian2D (pfcMu r (u t)) (x, y) from
    intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun y _ ↦ by
      simp only [pfcMu_def, ut, hpde t (x, y)]; ring,
    hgreen]
  congr 1
  exact intervalIntegral.integral_congr fun _ _ ↦ intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Nonpositivity `(d/dt) E(u(t)) ≤ 0` of the Phase-Field Crystal free-energy derivative for all
`r ∈ ℝ`. -/
theorem deriv_pfcEnergy_nonpos {r : ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 7 (Function.uncurry u))
    (hper : ∀ t, IsPeriodic2D 32 (u t))
    (hpde : ∀ t p, deriv (fun τ ↦ u τ p) t = laplacian2D (pfcMu r (u t)) p) (t : ℝ) :
    deriv (fun τ ↦ pfcEnergy r (u τ)) t ≤ 0 := by
  rw [(hasDerivAt_pfcEnergy hu hper hpde t).deriv]
  exact neg_nonpos.mpr
    (double_integral_nonneg
      (fun x y ↦ partialX (pfcMu r (u t)) (x, y) ^ 2 + partialY (pfcMu r (u t)) (x, y) ^ 2)
      (by norm_num) (by norm_num) fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))

end PhaseFieldCrystal

end Papers.arxiv_2608_25300

