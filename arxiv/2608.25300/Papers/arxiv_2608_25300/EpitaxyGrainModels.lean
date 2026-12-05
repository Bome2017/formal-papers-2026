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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Molecular Beam Epitaxy with Slope Selection and Multi-Order-Parameter Grain Growth PDEs

Formalization of the remaining two two-dimensional periodic phase-field benchmark PDEs on
$\Omega = [0, 2\pi)^2$:
1. The fourth-order Molecular Beam Epitaxy (MBE) model with slope selection, establishing SAV
   nonlinear-energy shift positivity, unforced gradient-flow energy dissipation, forced energy
   balance, exact PDE satisfaction by the manufactured solution and source term, closed-form
   evaluation of the MBE free energy on separable Fourier modes, and strict non-monotonicity of
   the physical energy under external forcing at the benchmark parameters.
2. The multi-order-parameter Fan--Chen grain growth $L^2$ gradient-flow system for $m$
   nonconserved order parameters, establishing the symmetric off-diagonal bulk-energy
   rewriting, pointwise variational chain rule, SAV nonlinear bulk-energy shift positivity,
   exact multi-field energy dissipation law, and periodicity and order bounds of the maximum
   order-parameter diagnostic.

## Main declarations

- **Molecular Beam Epitaxy model (Section 6.4 & Remark 1)**: `gradSq2D`, `mbeSlopeDiv`,
  `mbeEnergy`, `mbeNonlinearEnergy`, `mbeNonlinearEnergy_add_pos`,
  `hasDerivAt_mbeEnergy_variation`, `hasDerivAt_mbeEnergy`, `deriv_mbeEnergy_nonpos`,
  `hasDerivAt_mbeEnergy_forced`, `mbeInitial`, `mbeExactSol`, `mbeForcing`,
  `mbeExactSol_zero`, `isPeriodic2D_mbeExactSol`, `contDiff_mbeExactSol`,
  `continuous_mbeForcing`, `mbeExactSol_satisfies_forced_mbe`, `mbeEnergy_mul_sin_sin`,
  `mbeEnergy_mbeExactSol`, `mbeEnergy_mbeExactSol_zero_lt_one`,
  `mbeEnergy_mbeExactSol_zero_lt_pi_div_two`, `not_antitoneOn_mbeEnergy_mbeExactSol`.
- **Fan--Chen grain growth model (Section 6.5)**: `grainGrowthBulkDensity`,
  `grainGrowth_offDiag_sum_eq`, `grainGrowthBulkDensity_eq_erase`, `grainGrowthBulkGrad`,
  `hasDerivAt_grainGrowthBulkDensity`, `grainGrowthEnergy`,
  `grainGrowthBulkDensity_lower_bound`, `grainGrowthBulkEnergy_add_pos`,
  `grainGrowthVarDeriv`, `hasDerivAt_grainGrowthEnergy`, `deriv_grainGrowthEnergy_nonpos`,
  `grainGrowthMaxOrder`, `le_grainGrowthMaxOrder`, `grainGrowthMaxOrder_le_iff`,
  `exists_eq_grainGrowthMaxOrder`, `isPeriodic2D_grainGrowthMaxOrder`.

## Source correspondence

- `CARE-SAV0824.tex` (`arXiv:2608.25300v1`):
  - Section 6.4, Molecular Beam Epitaxy Model (lines 1103--1163, Eqs. (6.9)--(6.11)):
    `gradSq2D`, `mbeSlopeDiv`, `mbeEnergy`, `mbeNonlinearEnergy`, `mbeNonlinearEnergy_add_pos`,
    `hasDerivAt_mbeEnergy`, `deriv_mbeEnergy_nonpos`, `mbeInitial`, `mbeExactSol`,
    `mbeForcing`, `mbeExactSol_zero`, `isPeriodic2D_mbeExactSol`,
    `mbeExactSol_satisfies_forced_mbe`.
  - Section 6.4, Remark 1 (lines 1164--1166): `hasDerivAt_mbeEnergy_forced`,
    `mbeEnergy_mul_sin_sin`, `mbeEnergy_mbeExactSol`, `mbeEnergy_mbeExactSol_zero_lt_one`,
    `mbeEnergy_mbeExactSol_zero_lt_pi_div_two`, `not_antitoneOn_mbeEnergy_mbeExactSol`.
  - Section 6.5, Grain Growth Model (lines 1168--1204, Eqs. (6.12)--(6.15)):
    `grainGrowthBulkDensity`, `grainGrowth_offDiag_sum_eq`, `grainGrowthBulkGrad`,
    `hasDerivAt_grainGrowthBulkDensity`, `grainGrowthEnergy`, `grainGrowthBulkEnergy_add_pos`,
    `grainGrowthVarDeriv`, `hasDerivAt_grainGrowthEnergy`, `deriv_grainGrowthEnergy_nonpos`,
    `grainGrowthMaxOrder`, `le_grainGrowthMaxOrder`, `isPeriodic2D_grainGrowthMaxOrder`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2608_25300

/-! ### 1. Two-Dimensional Molecular Beam Epitaxy Model with Slope Selection -/

section MolecularBeamEpitaxy

/-- Squared Euclidean spatial gradient magnitude `|∇u|^2 = (∂_x u)^2 + (∂_y u)^2` on `ℝ × ℝ`. -/
noncomputable def gradSq2D (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialX u p ^ 2 + partialY u p ^ 2

/-- Definitional unfolding of `gradSq2D`. -/
theorem gradSq2D_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    gradSq2D u p = partialX u p ^ 2 + partialY u p ^ 2 := rfl

/-- Pointwise nonnegativity of `gradSq2D`. -/
theorem gradSq2D_nonneg (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : 0 ≤ gradSq2D u p :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Bi-periodicity of `gradSq2D u` inherited from bi-periodicity of `u`. -/
theorem IsPeriodic2D.gradSq2D {L : ℝ} {u : ℝ × ℝ → ℝ} (hu : IsPeriodic2D L u) :
    IsPeriodic2D L (Papers.arxiv_2608_25300.gradSq2D u) :=
  ⟨fun x y ↦ by simp [gradSq2D_def, hu.partialX.1 x y, hu.partialY.1 x y],
    fun x y ↦ by simp [gradSq2D_def, hu.partialX.2 x y, hu.partialY.2 x y]⟩

/-- Nonlinear slope-selection flux divergence `∇ · (|∇u|^2 ∇u)` on `ℝ × ℝ`. -/
noncomputable def mbeSlopeDiv (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialX (fun q ↦ gradSq2D u q * partialX u q) p +
    partialY (fun q ↦ gradSq2D u q * partialY u q) p

/-- Definitional unfolding of `mbeSlopeDiv`. -/
theorem mbeSlopeDiv_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    mbeSlopeDiv u p =
      partialX (fun q ↦ gradSq2D u q * partialX u q) p +
        partialY (fun q ↦ gradSq2D u q * partialY u q) p := rfl

/-- Bi-periodicity of `mbeSlopeDiv u` inherited from bi-periodicity of `u`. -/
theorem IsPeriodic2D.mbeSlopeDiv {L : ℝ} {u : ℝ × ℝ → ℝ} (hu : IsPeriodic2D L u) :
    IsPeriodic2D L (Papers.arxiv_2608_25300.mbeSlopeDiv u) := by
  have hFx : IsPeriodic2D L
      (fun q ↦ Papers.arxiv_2608_25300.gradSq2D u q *
        Papers.arxiv_2608_25300.partialX u q) :=
    ⟨fun x y ↦ by dsimp; rw [hu.gradSq2D.1 x y, hu.partialX.1 x y],
      fun x y ↦ by dsimp; rw [hu.gradSq2D.2 x y, hu.partialX.2 x y]⟩
  have hFy : IsPeriodic2D L
      (fun q ↦ Papers.arxiv_2608_25300.gradSq2D u q *
        Papers.arxiv_2608_25300.partialY u q) :=
    ⟨fun x y ↦ by dsimp; rw [hu.gradSq2D.1 x y, hu.partialY.1 x y],
      fun x y ↦ by dsimp; rw [hu.gradSq2D.2 x y, hu.partialY.2 x y]⟩
  exact ⟨fun x y ↦ by simp [mbeSlopeDiv_def, hFx.partialX.1 x y, hFy.partialY.1 x y],
    fun x y ↦ by simp [mbeSlopeDiv_def, hFx.partialX.2 x y, hFy.partialY.2 x y]⟩

/-- Free-energy functional `∬_{[0,2π]^2} ((ε^2 / 2)(Δu)^2 + (1 / 4)(|∇u|^2 - 1)^2) dy dx` of the
two-dimensional Molecular Beam Epitaxy model with slope selection. -/
noncomputable def mbeEnergy (ε : ℝ) (u : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
    ((ε ^ 2 / 2) * laplacian2D u (x, y) ^ 2 + (1 / 4 : ℝ) * (gradSq2D u (x, y) - 1) ^ 2)

/-- Definitional unfolding of `mbeEnergy`. -/
theorem mbeEnergy_def (ε : ℝ) (u : ℝ × ℝ → ℝ) :
    mbeEnergy ε u =
      ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        ((ε ^ 2 / 2) * laplacian2D u (x, y) ^ 2 +
          (1 / 4 : ℝ) * (gradSq2D u (x, y) - 1) ^ 2) := rfl

/-- Nonnegativity of the MBE free energy `mbeEnergy ε u`. -/
theorem mbeEnergy_nonneg (ε : ℝ) (u : ℝ × ℝ → ℝ) : 0 ≤ mbeEnergy ε u :=
  double_integral_nonneg
    (fun x y ↦ (ε ^ 2 / 2) * laplacian2D u (x, y) ^ 2 +
      (1 / 4 : ℝ) * (gradSq2D u (x, y) - 1) ^ 2)
    Real.two_pi_pos.le Real.two_pi_pos.le fun _ _ ↦ by positivity

/-- Slope-selection nonlinear energy `∬_{[0,2π]^2} (1 / 4)(|∇u|^2 - 1)^2 dy dx` entering the SAV
reformulation of the MBE model. -/
noncomputable def mbeNonlinearEnergy (u : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
    (1 / 4 : ℝ) * (gradSq2D u (x, y) - 1) ^ 2

/-- Definitional unfolding of `mbeNonlinearEnergy`. -/
theorem mbeNonlinearEnergy_def (u : ℝ × ℝ → ℝ) :
    mbeNonlinearEnergy u =
      ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        (1 / 4 : ℝ) * (gradSq2D u (x, y) - 1) ^ 2 := rfl

/-- Nonnegativity of `mbeNonlinearEnergy u`. -/
theorem mbeNonlinearEnergy_nonneg (u : ℝ × ℝ → ℝ) : 0 ≤ mbeNonlinearEnergy u :=
  double_integral_nonneg (fun x y ↦ (1 / 4 : ℝ) * (gradSq2D u (x, y) - 1) ^ 2)
    Real.two_pi_pos.le Real.two_pi_pos.le fun _ _ ↦ by positivity

/-- Strict positivity `0 < mbeNonlinearEnergy u + C₀` of the SAV-shifted nonlinear MBE energy
on `[0, 2π]^2` for every `C₀ > 0`. -/
theorem mbeNonlinearEnergy_add_pos (u : ℝ × ℝ → ℝ) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    0 < mbeNonlinearEnergy u + C₀ := by
  linarith [mbeNonlinearEnergy_nonneg u]

private lemma double_integral_neg (f : ℝ → ℝ → ℝ) {a b c d : ℝ} :
    (∫ x in a..b, ∫ y in c..d, -f x y) = -(∫ x in a..b, ∫ y in c..d, f x y) := by
  simp_rw [intervalIntegral.integral_neg]

private lemma periodic_integral_mul_deriv {u v : ℝ → ℝ} {a L : ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hu_per : Function.Periodic u L) (hv_per : Function.Periodic v L) :
    (∫ x in a..(a + L), deriv u x * v x) = -(∫ x in a..(a + L), u x * deriv v x) := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ (hu.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ ↦ (hv.differentiable one_ne_zero x).hasDerivAt)
    ((hu.continuous_deriv le_rfl).intervalIntegrable a (a + L))
    ((hv.continuous_deriv le_rfl).intervalIntegrable a (a + L))
  rw [hu_per a, hv_per a, sub_self, zero_sub] at hibp
  linarith

private lemma periodic2D_integral_grad_mul_vec {v F₁ F₂ : ℝ × ℝ → ℝ} {a b L : ℝ}
    (hv : ContDiff ℝ 1 v) (hF₁ : ContDiff ℝ 1 F₁) (hF₂ : ContDiff ℝ 1 F₂)
    (hv_per : IsPeriodic2D L v) (hF₁_per : IsPeriodic2D L F₁) (hF₂_per : IsPeriodic2D L F₂) :
    (∫ x in a..(a + L), ∫ y in b..(b + L),
        (partialX v (x, y) * F₁ (x, y) + partialY v (x, y) * F₂ (x, y))) =
      -(∫ x in a..(a + L), ∫ y in b..(b + L),
          v (x, y) * (partialX F₁ (x, y) + partialY F₂ (x, y))) := by
  have hv0 : ContDiff ℝ (0 + 1) v := by simpa using hv
  have hF₁0 : ContDiff ℝ (0 + 1) F₁ := by simpa using hF₁
  have hF₂0 : ContDiff ℝ (0 + 1) F₂ := by simpa using hF₂
  have hv_c := hv.continuous
  have hF₁_c := hF₁.continuous
  have hF₂_c := hF₂.continuous
  have hvx_c := (contDiff_partialX hv0).continuous
  have hvy_c := (contDiff_partialY hv0).continuous
  have hF₁x_c := (contDiff_partialX hF₁0).continuous
  have hF₂y_c := (contDiff_partialY hF₂0).continuous
  have hx : (∫ x in a..(a + L), ∫ y in b..(b + L), partialX v (x, y) * F₁ (x, y)) =
      -(∫ x in a..(a + L), ∫ y in b..(b + L), v (x, y) * partialX F₁ (x, y)) := by
    rw [double_integral_swap (f := fun x y ↦ partialX v (x, y) * F₁ (x, y)) (by fun_prop),
      double_integral_swap (f := fun x y ↦ v (x, y) * partialX F₁ (x, y)) (by fun_prop),
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ ↦
      periodic_integral_mul_deriv (a := a) (u := fun x ↦ v (x, y)) (v := fun x ↦ F₁ (x, y))
        (hv.comp (contDiff_id.prodMk contDiff_const))
        (hF₁.comp (contDiff_id.prodMk contDiff_const))
        (fun x ↦ hv_per.1 x y) (fun x ↦ hF₁_per.1 x y)
  have hy : (∫ x in a..(a + L), ∫ y in b..(b + L), partialY v (x, y) * F₂ (x, y)) =
      -(∫ x in a..(a + L), ∫ y in b..(b + L), v (x, y) * partialY F₂ (x, y)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦
      periodic_integral_mul_deriv (a := b) (u := fun y ↦ v (x, y)) (v := fun y ↦ F₂ (x, y))
        (hv.comp (contDiff_const.prodMk contDiff_id))
        (hF₂.comp (contDiff_const.prodMk contDiff_id))
        (fun y ↦ hv_per.2 x y) (fun y ↦ hF₂_per.2 x y)
  rw [double_integral_add (by fun_prop) (by fun_prop), hx, hy,
    show (∫ x in a..(a + L), ∫ y in b..(b + L),
        v (x, y) * (partialX F₁ (x, y) + partialY F₂ (x, y))) =
      (∫ x in a..(a + L), ∫ y in b..(b + L), v (x, y) * partialX F₁ (x, y)) +
        ∫ x in a..(a + L), ∫ y in b..(b + L), v (x, y) * partialY F₂ (x, y) by
      simp_rw [mul_add]; exact double_integral_add (by fun_prop) (by fun_prop)]
  ring

private lemma contDiff_gradSq2D {n : WithTop ℕ∞} {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ (n + 1) u) :
    ContDiff ℝ n (gradSq2D u) :=
  ((contDiff_partialX hu).pow 2).add ((contDiff_partialY hu).pow 2)

private lemma contDiff_mbeSlopeDiv {n : WithTop ℕ∞} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ (n + 2) u) : ContDiff ℝ n (mbeSlopeDiv u) := by
  have hu11 : ContDiff ℝ ((n + 1) + 1) u := by rwa [add_assoc, one_add_one_eq_two]
  have hgsq : ContDiff ℝ (n + 1) (gradSq2D u) := contDiff_gradSq2D hu11
  exact (contDiff_partialX (hgsq.mul (contDiff_partialX hu11))).add
    (contDiff_partialY (hgsq.mul (contDiff_partialY hu11)))

/-- First variation of `mbeEnergy` along any jointly `C^6` `2π`-bi-periodic trajectory `u`:
`(d/dt) mbeEnergy ε (u t) = ∬_{[0,2π]^2} (∂_t u) (ε^2 Δ^2 u + Δu - ∇ · (|∇u|^2 ∇u)) dy dx`. -/
theorem hasDerivAt_mbeEnergy_variation {ε : ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 6 (Function.uncurry u))
    (hper : ∀ t, IsPeriodic2D (2 * Real.pi) (u t)) (t : ℝ) :
    HasDerivAt (fun τ ↦ mbeEnergy ε (u τ))
      (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        deriv (fun τ ↦ u τ (x, y)) t *
          (ε ^ 2 * biharmonic2D (u t) (x, y) + laplacian2D (u t) (x, y) -
            mbeSlopeDiv (u t) (x, y))) t := by
  have hlap_cd := contDiff_time_laplacian2D
    (hu.of_le (show (2 : WithTop ℕ∞) + 2 ≤ 6 by norm_num))
  have hu21 : ContDiff ℝ (2 + 1) (Function.uncurry u) := hu.of_le (by norm_num)
  have hux_cd := contDiff_time_partialX hu21
  have huy_cd := contDiff_time_partialY hu21
  have hgsq_re : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ ↦ gradSq2D (u q.1.1) (q.1.2, q.2)) :=
    ((hux_cd.comp contDiff_reassoc).pow 2).add ((huy_cd.comp contDiff_reassoc).pow 2)
  have hInt_cd : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦
      (ε ^ 2 / 2) * laplacian2D (u q.1.1) (q.1.2, q.2) ^ 2 +
        (1 / 4 : ℝ) * (gradSq2D (u q.1.1) (q.1.2, q.2) - 1) ^ 2) :=
    ((contDiff_const.mul
        ((contDiff_of_uncurry hlap_cd |>.comp contDiff_reassoc).pow 2)).add
      (contDiff_const.mul ((hgsq_re.sub contDiff_const).pow 2))).of_le one_le_two
  have hleib := hasDerivAt_double_intervalIntegral_of_contDiff
    (g := fun τ x y ↦ (ε ^ 2 / 2) * laplacian2D (u τ) (x, y) ^ 2 +
      (1 / 4 : ℝ) * (gradSq2D (u τ) (x, y) - 1) ^ 2)
    0 (2 * Real.pi) 0 (2 * Real.pi) t hInt_cd
  set ut : ℝ × ℝ → ℝ := fun p ↦ deriv (fun τ ↦ u τ p) t
  have hpt : ∀ x y : ℝ,
      deriv (fun τ ↦ (ε ^ 2 / 2) * laplacian2D (u τ) (x, y) ^ 2 +
          (1 / 4 : ℝ) * (gradSq2D (u τ) (x, y) - 1) ^ 2) t =
        (ε ^ 2 * (laplacian2D ut (x, y) * laplacian2D (u t) (x, y)) -
            (partialX ut (x, y) * partialX (u t) (x, y) +
              partialY ut (x, y) * partialY (u t) (x, y))) +
          (partialX ut (x, y) * (gradSq2D (u t) (x, y) * partialX (u t) (x, y)) +
            partialY ut (x, y) * (gradSq2D (u t) (x, y) * partialY (u t) (x, y))) :=
    fun x y ↦ by
      have hlap_d : HasDerivAt (fun τ ↦ laplacian2D (u τ) (x, y))
          (laplacian2D ut (x, y)) t := by
        rw [← deriv_time_laplacian2D_comm (hu.of_le (by norm_num)) t (x, y)]
        exact hasDerivAt_fst_of_contDiff (contDiff_of_uncurry (hlap_cd.of_le one_le_two))
          t (x, y)
      have hx_d : HasDerivAt (fun τ ↦ partialX (u τ) (x, y)) (partialX ut (x, y)) t := by
        rw [← deriv_time_partialX_comm (hu.of_le (by norm_num)) t (x, y)]
        exact hasDerivAt_fst_of_contDiff (hux_cd.of_le one_le_two) t (x, y)
      have hy_d : HasDerivAt (fun τ ↦ partialY (u τ) (x, y)) (partialY ut (x, y)) t := by
        rw [← deriv_time_partialY_comm (hu.of_le (by norm_num)) t (x, y)]
        exact hasDerivAt_fst_of_contDiff (huy_cd.of_le one_le_two) t (x, y)
      have hgsq_d : HasDerivAt (fun τ ↦ gradSq2D (u τ) (x, y))
          (2 * partialX (u t) (x, y) * partialX ut (x, y) +
            2 * partialY (u t) (x, y) * partialY ut (x, y)) t :=
        (show HasDerivAt (fun τ ↦ gradSq2D (u τ) (x, y)) _ t from
          (hx_d.pow 2).add (hy_d.pow 2)).congr_deriv (by dsimp; ring)
      have hcomb : HasDerivAt (fun τ ↦ (ε ^ 2 / 2) * laplacian2D (u τ) (x, y) ^ 2 +
          (1 / 4 : ℝ) * (gradSq2D (u τ) (x, y) - 1) ^ 2) _ t :=
        ((hlap_d.pow 2).const_mul (ε ^ 2 / 2)).add
          (((hgsq_d.sub_const 1).pow 2).const_mul (1 / 4 : ℝ))
      rw [hcomb.deriv]; dsimp; ring
  simp_rw [hpt] at hleib
  refine hleib.congr_deriv ?_
  have hut_cd2 : ContDiff ℝ 2 ut :=
    contDiff_time_deriv_2D (hu.of_le (show (2 : WithTop ℕ∞) + 1 ≤ 6 by norm_num)) t
  have hut_per : IsPeriodic2D (2 * Real.pi) ut :=
    ⟨fun x y ↦ by dsimp [ut]; simp only [funext (fun τ ↦ (hper τ).1 x y)],
      fun x y ↦ by dsimp [ut]; simp only [funext (fun τ ↦ (hper τ).2 x y)]⟩
  have hut6 : ContDiff ℝ 6 (u t) := contDiff_slice hu t
  have hut4 : ContDiff ℝ (2 + 2) (u t) := hut6.of_le (by norm_num)
  have hlap_u_cd2 : ContDiff ℝ 2 (laplacian2D (u t)) := contDiff_laplacian2D hut4
  have hbih_c : Continuous (biharmonic2D (u t)) :=
    (contDiff_laplacian2D (by simpa using hlap_u_cd2 : ContDiff ℝ (0 + 2) _)).continuous
  have hslope_c : Continuous (mbeSlopeDiv (u t)) :=
    (contDiff_mbeSlopeDiv (hut6.of_le (by norm_num) : ContDiff ℝ (0 + 2) _)).continuous
  have hut_x_c :=
    (contDiff_partialX (hut_cd2.of_le (by norm_num) : ContDiff ℝ (0 + 1) _)).continuous
  have hut_y_c :=
    (contDiff_partialY (hut_cd2.of_le (by norm_num) : ContDiff ℝ (0 + 1) _)).continuous
  have hut_lap_c :=
    (contDiff_laplacian2D (by simpa using hut_cd2 : ContDiff ℝ (0 + 2) _)).continuous
  have hu21_slice : ContDiff ℝ (1 + 1) (u t) := hut6.of_le (by norm_num)
  have hux_cd1 : ContDiff ℝ 1 (partialX (u t)) := contDiff_partialX hu21_slice
  have huy_cd1 : ContDiff ℝ 1 (partialY (u t)) := contDiff_partialY hu21_slice
  have hgsq_cd1 : ContDiff ℝ 1 (gradSq2D (u t)) := contDiff_gradSq2D hu21_slice
  have hux_c := hux_cd1.continuous
  have huy_c := huy_cd1.continuous
  have hgsq_c := hgsq_cd1.continuous
  have hlap_c := hlap_u_cd2.continuous
  have hut_c := hut_cd2.continuous
  have hsym := periodic2D_integral_mul_laplacian_symm (a := 0) (b := 0) (L := 2 * Real.pi)
    hut_cd2 hlap_u_cd2 hut_per (hper t).laplacian2D
  have hgreen := periodic2D_integral_mul_laplacian (a := 0) (b := 0) (L := 2 * Real.pi)
    (hut_cd2.of_le one_le_two) (hut6.of_le (by norm_num)) hut_per (hper t)
  have hdiv := periodic2D_integral_grad_mul_vec (a := 0) (b := 0) (L := 2 * Real.pi)
    (hut_cd2.of_le one_le_two) (hgsq_cd1.mul hux_cd1) (hgsq_cd1.mul huy_cd1) hut_per
    ⟨fun x y ↦ by dsimp; rw [(hper t).gradSq2D.1 x y, (hper t).partialX.1 x y],
      fun x y ↦ by dsimp; rw [(hper t).gradSq2D.2 x y, (hper t).partialX.2 x y]⟩
    ⟨fun x y ↦ by dsimp; rw [(hper t).gradSq2D.1 x y, (hper t).partialY.1 x y],
      fun x y ↦ by dsimp; rw [(hper t).gradSq2D.2 x y, (hper t).partialY.2 x y]⟩
  simp only [zero_add, ← biharmonic2D_def, ← mbeSlopeDiv_def] at hsym hgreen hdiv
  rw [double_integral_add (by fun_prop) (by fun_prop),
    show (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        (ε ^ 2 * (laplacian2D ut (x, y) * laplacian2D (u t) (x, y)) -
          (partialX ut (x, y) * partialX (u t) (x, y) +
            partialY ut (x, y) * partialY (u t) (x, y)))) =
      ε ^ 2 * (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
          laplacian2D ut (x, y) * laplacian2D (u t) (x, y)) +
        -(∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
            (partialX ut (x, y) * partialX (u t) (x, y) +
              partialY ut (x, y) * partialY (u t) (x, y))) by
      simp_rw [sub_eq_add_neg]
      rw [double_integral_add (by fun_prop) (by fun_prop), double_integral_const_mul,
        double_integral_neg],
    ← hsym, ← hgreen, hdiv]
  rw [← double_integral_const_mul (ε ^ 2), ← double_integral_neg,
    ← double_integral_add (by fun_prop) (by fun_prop),
    ← double_integral_add (by fun_prop) (by fun_prop)]
  exact intervalIntegral.integral_congr fun _ _ ↦
    intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Exact energy dissipation law `(d/dt) mbeEnergy ε (u t) = - ∬_{[0,2π]^2} (∂_t u)^2 dy dx`
for smooth `2π`-bi-periodic solutions of the unforced MBE equation
`∂_t u = -ε^2 Δ^2 u - Δu + ∇ · (|∇u|^2 ∇u)`. -/
theorem hasDerivAt_mbeEnergy {ε : ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 6 (Function.uncurry u))
    (hper : ∀ t, IsPeriodic2D (2 * Real.pi) (u t))
    (hpde : ∀ t p, deriv (fun τ ↦ u τ p) t =
      -ε ^ 2 * biharmonic2D (u t) p - laplacian2D (u t) p + mbeSlopeDiv (u t) p) (t : ℝ) :
    HasDerivAt (fun τ ↦ mbeEnergy ε (u τ))
      (-(∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
          (deriv (fun τ ↦ u τ (x, y)) t) ^ 2)) t := by
  refine (hasDerivAt_mbeEnergy_variation hu hper t).congr_deriv ?_
  rw [← double_integral_neg]
  refine intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun y _ ↦ ?_
  have hp := hpde t (x, y)
  linear_combination deriv (fun τ ↦ u τ (x, y)) t * hp

/-- Nonpositivity `(d/dt) mbeEnergy ε (u t) ≤ 0` of the unforced MBE free-energy derivative. -/
theorem deriv_mbeEnergy_nonpos {ε : ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 6 (Function.uncurry u))
    (hper : ∀ t, IsPeriodic2D (2 * Real.pi) (u t))
    (hpde : ∀ t p, deriv (fun τ ↦ u τ p) t =
      -ε ^ 2 * biharmonic2D (u t) p - laplacian2D (u t) p + mbeSlopeDiv (u t) p) (t : ℝ) :
    deriv (fun τ ↦ mbeEnergy ε (u τ)) t ≤ 0 := by
  rw [(hasDerivAt_mbeEnergy hu hper hpde t).deriv]
  exact neg_nonpos.mpr
    (double_integral_nonneg (fun x y ↦ (deriv (fun τ ↦ u τ (x, y)) t) ^ 2)
      Real.two_pi_pos.le Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _)

/-- Forced MBE energy balance `(d/dt) mbeEnergy ε (u t) = - ∬ (∂_t u)^2 + ∬ (∂_t u) f` for
smooth `2π`-bi-periodic solutions of `∂_t u = -ε^2 Δ^2 u - Δu + ∇ · (|∇u|^2 ∇u) + f`, showing
how external forcing introduces a sign-indefinite work integral. -/
theorem hasDerivAt_mbeEnergy_forced {ε : ℝ} {u f : ℝ → ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 6 (Function.uncurry u))
    (hper : ∀ t, IsPeriodic2D (2 * Real.pi) (u t))
    (hpde : ∀ t p, deriv (fun τ ↦ u τ p) t =
      -ε ^ 2 * biharmonic2D (u t) p - laplacian2D (u t) p + mbeSlopeDiv (u t) p + f t p)
    (t : ℝ) (hf : Continuous (f t)) :
    HasDerivAt (fun τ ↦ mbeEnergy ε (u τ))
      (-(∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
          (deriv (fun τ ↦ u τ (x, y)) t) ^ 2) +
        ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
          deriv (fun τ ↦ u τ (x, y)) t * f t (x, y)) t := by
  refine (hasDerivAt_mbeEnergy_variation hu hper t).congr_deriv ?_
  have hut_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ u τ p) t) :=
    (contDiff_time_deriv_2D (hu.of_le (show (0 : WithTop ℕ∞) + 1 ≤ 6 by norm_num)) t).continuous
  rw [← double_integral_neg, ← double_integral_add (by fun_prop) (by fun_prop)]
  refine intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun y _ ↦ ?_
  have hp := hpde t (x, y)
  linear_combination deriv (fun τ ↦ u τ (x, y)) t * hp

/-- Initial condition `u(x, y, 0) = A * sin x * sin y` for the forced MBE benchmark on
`[0, 2π)^2`. -/
noncomputable def mbeInitial (A : ℝ) (p : ℝ × ℝ) : ℝ :=
  A * Real.sin p.1 * Real.sin p.2

/-- Definitional unfolding of `mbeInitial`. -/
theorem mbeInitial_def (A : ℝ) (p : ℝ × ℝ) :
    mbeInitial A p = A * Real.sin p.1 * Real.sin p.2 := rfl

/-- Bi-periodicity of `mbeInitial A` with period `2π`. -/
theorem isPeriodic2D_mbeInitial (A : ℝ) : IsPeriodic2D (2 * Real.pi) (mbeInitial A) :=
  ⟨fun x y ↦ by simp [mbeInitial_def, Real.sin_add_two_pi],
    fun x y ↦ by simp [mbeInitial_def, Real.sin_add_two_pi]⟩

/-- Manufactured exact solution `u(x, y, t) = A * cos t * sin x * sin y` of the forced MBE
benchmark on `[0, 2π)^2`. -/
noncomputable def mbeExactSol (A : ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  A * Real.cos t * Real.sin p.1 * Real.sin p.2

/-- Definitional unfolding of `mbeExactSol`. -/
theorem mbeExactSol_def (A : ℝ) (t : ℝ) (p : ℝ × ℝ) :
    mbeExactSol A t p = A * Real.cos t * Real.sin p.1 * Real.sin p.2 := rfl

/-- Exact compatibility of `mbeExactSol` with `mbeInitial` at `t = 0`. -/
@[simp, grind =]
theorem mbeExactSol_zero (A : ℝ) : mbeExactSol A 0 = mbeInitial A := by
  ext p; simp [mbeExactSol_def, mbeInitial_def]

/-- Bi-periodicity of `mbeExactSol A t` with period `2π` at every time `t`. -/
theorem isPeriodic2D_mbeExactSol (A t : ℝ) : IsPeriodic2D (2 * Real.pi) (mbeExactSol A t) :=
  ⟨fun x y ↦ by simp [mbeExactSol_def, Real.sin_add_two_pi],
    fun x y ↦ by simp [mbeExactSol_def, Real.sin_add_two_pi]⟩

/-- Manufactured forcing term `f(x, y, t)` for the two-dimensional MBE accuracy benchmark. -/
noncomputable def mbeForcing (A ε : ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  -A * (Real.sin t + (2 - 4 * ε ^ 2) * Real.cos t) * Real.sin p.1 * Real.sin p.2 +
    (A ^ 3 * Real.cos t ^ 3 / 4) *
      (5 * Real.sin p.1 * Real.sin p.2 + Real.sin p.1 * Real.sin (3 * p.2) +
        Real.sin (3 * p.1) * Real.sin p.2 - 3 * Real.sin (3 * p.1) * Real.sin (3 * p.2))

/-- Definitional unfolding of `mbeForcing`. -/
theorem mbeForcing_def (A ε : ℝ) (t : ℝ) (p : ℝ × ℝ) :
    mbeForcing A ε t p =
      -A * (Real.sin t + (2 - 4 * ε ^ 2) * Real.cos t) * Real.sin p.1 * Real.sin p.2 +
        (A ^ 3 * Real.cos t ^ 3 / 4) *
          (5 * Real.sin p.1 * Real.sin p.2 + Real.sin p.1 * Real.sin (3 * p.2) +
            Real.sin (3 * p.1) * Real.sin p.2 -
              3 * Real.sin (3 * p.1) * Real.sin (3 * p.2)) := rfl

/-- Bi-periodicity of `mbeForcing A ε t` with period `2π` at every time `t`. -/
theorem isPeriodic2D_mbeForcing (A ε t : ℝ) :
    IsPeriodic2D (2 * Real.pi) (mbeForcing A ε t) := by
  have hsin3 : ∀ θ : ℝ, Real.sin (3 * (θ + 2 * Real.pi)) = Real.sin (3 * θ) := fun θ ↦ by
    rw [show 3 * (θ + 2 * Real.pi) = 3 * θ + 3 * (2 * Real.pi) by ring]
    simpa using Real.sin_periodic.nat_mul 3 (3 * θ)
  exact ⟨fun x y ↦ by simp [mbeForcing_def, Real.sin_add_two_pi, hsin3],
    fun x y ↦ by simp [mbeForcing_def, Real.sin_add_two_pi, hsin3]⟩

/-- Joint `C^n` smoothness of the manufactured solution `mbeExactSol A` on `ℝ × (ℝ × ℝ)`. -/
theorem contDiff_mbeExactSol (A : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry (mbeExactSol A)) := by
  have heq : Function.uncurry (mbeExactSol A) =
      fun q : ℝ × (ℝ × ℝ) ↦ A * Real.cos q.1 * Real.sin q.2.1 * Real.sin q.2.2 :=
    funext fun ⟨_, _, _⟩ ↦ rfl
  rw [heq]; fun_prop

/-- Spatial continuity of the manufactured forcing field `mbeForcing A ε t` at every time `t`. -/
theorem continuous_mbeForcing (A ε t : ℝ) : Continuous (mbeForcing A ε t) := by
  unfold mbeForcing; fun_prop

private lemma real_sin_three_mul (x : ℝ) :
    Real.sin (3 * x) = 3 * Real.sin x - 4 * Real.sin x ^ 3 := by
  rw [show 3 * x = (x + x) + x by ring, Real.sin_add, Real.sin_add, Real.cos_add]
  linear_combination (3 * Real.sin x) * Real.sin_sq_add_cos_sq x

private lemma partialX_mul_sin_sin (c : ℝ) :
    partialX (fun p : ℝ × ℝ ↦ c * Real.sin p.1 * Real.sin p.2) =
      fun p ↦ c * Real.cos p.1 * Real.sin p.2 := by
  ext ⟨x, y⟩
  have hd : HasDerivAt (fun ξ ↦ c * Real.sin ξ * Real.sin y)
      (c * Real.cos x * Real.sin y) x := by
    convert ((Real.hasDerivAt_sin x).const_mul c).mul_const (Real.sin y) using 1
  exact hd.deriv

private lemma partialY_mul_sin_sin (c : ℝ) :
    partialY (fun p : ℝ × ℝ ↦ c * Real.sin p.1 * Real.sin p.2) =
      fun p ↦ c * Real.sin p.1 * Real.cos p.2 := by
  ext ⟨x, y⟩
  have hd : HasDerivAt (fun η ↦ c * Real.sin x * Real.sin η)
      (c * Real.sin x * Real.cos y) y :=
    (Real.hasDerivAt_sin y).const_mul (c * Real.sin x)
  exact hd.deriv

private lemma laplacian2D_mul_sin_sin (c : ℝ) :
    laplacian2D (fun p : ℝ × ℝ ↦ c * Real.sin p.1 * Real.sin p.2) =
      fun p ↦ -2 * c * Real.sin p.1 * Real.sin p.2 := by
  ext ⟨x, y⟩
  rw [laplacian2D_def, partialX_mul_sin_sin, partialY_mul_sin_sin]
  have hxx : partialX (fun p : ℝ × ℝ ↦ c * Real.cos p.1 * Real.sin p.2) (x, y) =
      -(c * Real.sin x * Real.sin y) := by
    have hd : HasDerivAt (fun ξ ↦ c * Real.cos ξ * Real.sin y)
        (-(c * Real.sin x * Real.sin y)) x := by
      convert ((Real.hasDerivAt_cos x).const_mul c).mul_const (Real.sin y) using 1; ring
    exact hd.deriv
  have hyy : partialY (fun p : ℝ × ℝ ↦ c * Real.sin p.1 * Real.cos p.2) (x, y) =
      -(c * Real.sin x * Real.sin y) := by
    have hd : HasDerivAt (fun η ↦ c * Real.sin x * Real.cos η)
        (-(c * Real.sin x * Real.sin y)) y := by
      convert (Real.hasDerivAt_cos y).const_mul (c * Real.sin x) using 1; ring
    exact hd.deriv
  rw [hxx, hyy]; ring

private lemma biharmonic2D_mul_sin_sin (c : ℝ) :
    biharmonic2D (fun p : ℝ × ℝ ↦ c * Real.sin p.1 * Real.sin p.2) =
      fun p ↦ 4 * c * Real.sin p.1 * Real.sin p.2 := by
  ext ⟨x, y⟩
  rw [biharmonic2D_def, laplacian2D_mul_sin_sin, laplacian2D_mul_sin_sin]; ring

private lemma gradSq2D_mul_sin_sin (c : ℝ) (p : ℝ × ℝ) :
    gradSq2D (fun q : ℝ × ℝ ↦ c * Real.sin q.1 * Real.sin q.2) p =
      c ^ 2 * (Real.cos p.1 ^ 2 * Real.sin p.2 ^ 2 + Real.sin p.1 ^ 2 * Real.cos p.2 ^ 2) := by
  rw [gradSq2D_def, partialX_mul_sin_sin, partialY_mul_sin_sin]; ring

private lemma mbeSlopeDiv_mul_sin_sin (c : ℝ) (p : ℝ × ℝ) :
    mbeSlopeDiv (fun q : ℝ × ℝ ↦ c * Real.sin q.1 * Real.sin q.2) p =
      c ^ 3 * (4 * Real.sin p.1 * Real.sin p.2 - 8 * Real.sin p.1 * Real.sin p.2 ^ 3 -
        8 * Real.sin p.1 ^ 3 * Real.sin p.2 + 12 * Real.sin p.1 ^ 3 * Real.sin p.2 ^ 3) := by
  rcases p with ⟨x, y⟩
  rw [mbeSlopeDiv_def]
  have hFx : (fun q : ℝ × ℝ ↦ gradSq2D (fun r ↦ c * Real.sin r.1 * Real.sin r.2) q *
        partialX (fun r ↦ c * Real.sin r.1 * Real.sin r.2) q) =
      fun q ↦ c ^ 3 * (Real.cos q.1 ^ 3 * Real.sin q.2 ^ 3 +
        Real.sin q.1 ^ 2 * Real.cos q.1 * Real.sin q.2 * Real.cos q.2 ^ 2) := by
    ext q; rw [gradSq2D_mul_sin_sin, partialX_mul_sin_sin]; ring
  have hFy : (fun q : ℝ × ℝ ↦ gradSq2D (fun r ↦ c * Real.sin r.1 * Real.sin r.2) q *
        partialY (fun r ↦ c * Real.sin r.1 * Real.sin r.2) q) =
      fun q ↦ c ^ 3 * (Real.cos q.1 ^ 2 * Real.sin q.1 * Real.sin q.2 ^ 2 * Real.cos q.2 +
        Real.sin q.1 ^ 3 * Real.cos q.2 ^ 3) := by
    ext q; rw [gradSq2D_mul_sin_sin, partialY_mul_sin_sin]; ring
  rw [hFx, hFy]
  have hdx : partialX (fun q : ℝ × ℝ ↦ c ^ 3 * (Real.cos q.1 ^ 3 * Real.sin q.2 ^ 3 +
        Real.sin q.1 ^ 2 * Real.cos q.1 * Real.sin q.2 * Real.cos q.2 ^ 2)) (x, y) =
      c ^ 3 * (-3 * Real.cos x ^ 2 * Real.sin x * Real.sin y ^ 3 +
        (2 * Real.sin x * Real.cos x ^ 2 - Real.sin x ^ 3) * Real.sin y * Real.cos y ^ 2) := by
    have hd1 : HasDerivAt (fun ξ ↦ Real.cos ξ ^ 3 * Real.sin y ^ 3)
        (-3 * Real.cos x ^ 2 * Real.sin x * Real.sin y ^ 3) x :=
      (show HasDerivAt (fun ξ ↦ Real.cos ξ ^ 3 * Real.sin y ^ 3) _ x from
        ((Real.hasDerivAt_cos x).pow 3).mul_const (Real.sin y ^ 3)).congr_deriv (by dsimp; ring)
    have hd2 : HasDerivAt (fun ξ ↦ Real.sin ξ ^ 2 * Real.cos ξ * Real.sin y * Real.cos y ^ 2)
        ((2 * Real.sin x * Real.cos x ^ 2 - Real.sin x ^ 3) * Real.sin y * Real.cos y ^ 2) x :=
      (show HasDerivAt (fun ξ ↦ Real.sin ξ ^ 2 * Real.cos ξ * Real.sin y * Real.cos y ^ 2) _ x
        from ((((Real.hasDerivAt_sin x).pow 2).mul (Real.hasDerivAt_cos x)).mul_const
          (Real.sin y)).mul_const (Real.cos y ^ 2)).congr_deriv (by dsimp; ring)
    exact ((hd1.add hd2).const_mul (c ^ 3)).deriv
  have hdy : partialY (fun q : ℝ × ℝ ↦
        c ^ 3 * (Real.cos q.1 ^ 2 * Real.sin q.1 * Real.sin q.2 ^ 2 * Real.cos q.2 +
          Real.sin q.1 ^ 3 * Real.cos q.2 ^ 3)) (x, y) =
      c ^ 3 * (Real.cos x ^ 2 * Real.sin x *
          (2 * Real.sin y * Real.cos y ^ 2 - Real.sin y ^ 3) -
        3 * Real.sin x ^ 3 * Real.cos y ^ 2 * Real.sin y) := by
    have hd1 : HasDerivAt
        (fun η ↦ Real.cos x ^ 2 * Real.sin x * (Real.sin η ^ 2 * Real.cos η))
        (Real.cos x ^ 2 * Real.sin x *
          (2 * Real.sin y * Real.cos y ^ 2 - Real.sin y ^ 3)) y :=
      (show HasDerivAt (fun η ↦ Real.cos x ^ 2 * Real.sin x * (Real.sin η ^ 2 * Real.cos η)) _ y
        from (((Real.hasDerivAt_sin y).pow 2).mul (Real.hasDerivAt_cos y)).const_mul
          (Real.cos x ^ 2 * Real.sin x)).congr_deriv (by dsimp; ring)
    have hd1' : HasDerivAt
        (fun η ↦ Real.cos x ^ 2 * Real.sin x * Real.sin η ^ 2 * Real.cos η)
        (Real.cos x ^ 2 * Real.sin x *
          (2 * Real.sin y * Real.cos y ^ 2 - Real.sin y ^ 3)) y := by
      simpa only [mul_assoc] using hd1
    have hd2 : HasDerivAt (fun η ↦ Real.sin x ^ 3 * Real.cos η ^ 3)
        (-3 * Real.sin x ^ 3 * Real.cos y ^ 2 * Real.sin y) y :=
      (show HasDerivAt (fun η ↦ Real.sin x ^ 3 * Real.cos η ^ 3) _ y from
        ((Real.hasDerivAt_cos y).pow 3).const_mul (Real.sin x ^ 3)).congr_deriv (by dsimp; ring)
    have hcomb : HasDerivAt
        (fun η ↦ c ^ 3 * (Real.cos x ^ 2 * Real.sin x * Real.sin η ^ 2 * Real.cos η +
          Real.sin x ^ 3 * Real.cos η ^ 3)) _ y :=
      (hd1'.add hd2).const_mul (c ^ 3)
    rw [partialY_def, hcomb.deriv]; ring
  have hcx : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  have hcy : Real.cos y ^ 2 = 1 - Real.sin y ^ 2 := by linarith [Real.sin_sq_add_cos_sq y]
  rw [hdx, hdy, hcx, hcy]; ring

/-- Exact satisfaction of the forced 2D MBE PDE by the manufactured solution `mbeExactSol` and
forcing term `mbeForcing` for all parameters `A, ε : ℝ`, times `t : ℝ`, and points `p : ℝ × ℝ`. -/
theorem mbeExactSol_satisfies_forced_mbe (A ε t : ℝ) (p : ℝ × ℝ) :
    deriv (fun τ ↦ mbeExactSol A τ p) t =
      -ε ^ 2 * biharmonic2D (mbeExactSol A t) p - laplacian2D (mbeExactSol A t) p +
        mbeSlopeDiv (mbeExactSol A t) p + mbeForcing A ε t p := by
  have hdt : deriv (fun τ ↦ mbeExactSol A τ p) t =
      -A * Real.sin t * Real.sin p.1 * Real.sin p.2 := by
    have hd : HasDerivAt (fun τ ↦ A * Real.cos τ * Real.sin p.1 * Real.sin p.2)
        (-A * Real.sin t * Real.sin p.1 * Real.sin p.2) t := by
      convert (((Real.hasDerivAt_cos t).const_mul A).mul_const (Real.sin p.1)).mul_const
        (Real.sin p.2) using 1; ring
    exact hd.deriv
  have hmode : mbeExactSol A t = fun q ↦ (A * Real.cos t) * Real.sin q.1 * Real.sin q.2 := rfl
  rw [hdt, hmode, biharmonic2D_mul_sin_sin, laplacian2D_mul_sin_sin, mbeSlopeDiv_mul_sin_sin,
    mbeForcing_def, real_sin_three_mul p.1, real_sin_three_mul p.2]
  ring

private lemma integral_trig_poly_two_pi (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        (a₀ + a₁ * Real.sin x ^ 2 + a₂ * Real.cos x ^ 2 + a₃ * Real.sin x ^ 4 +
          a₄ * Real.cos x ^ 4 + a₅ * (Real.sin x ^ 2 * Real.cos x ^ 2))) =
      Real.pi * (2 * a₀ + a₁ + a₂ + (3 / 4 : ℝ) * a₃ + (3 / 4 : ℝ) * a₄ +
        (1 / 4 : ℝ) * a₅) := by
  let G : ℝ → ℝ := fun x ↦
    (a₀ + a₁ / 2 + a₂ / 2 + 3 * a₃ / 8 + 3 * a₄ / 8 + a₅ / 8) * x +
      (-a₁ / 4 + a₂ / 4 - a₃ / 4 + a₄ / 4) * Real.sin (2 * x) +
      (a₃ / 32 + a₄ / 32 - a₅ / 32) * Real.sin (4 * x)
  have hderiv : ∀ x : ℝ,
      HasDerivAt G (a₀ + a₁ * Real.sin x ^ 2 + a₂ * Real.cos x ^ 2 + a₃ * Real.sin x ^ 4 +
        a₄ * Real.cos x ^ 4 + a₅ * (Real.sin x ^ 2 * Real.cos x ^ 2)) x := fun x ↦ by
    have hd1 := (hasDerivAt_id x).const_mul
      (a₀ + a₁ / 2 + a₂ / 2 + 3 * a₃ / 8 + 3 * a₄ / 8 + a₅ / 8)
    have hd2 : HasDerivAt (fun ξ ↦ (-a₁ / 4 + a₂ / 4 - a₃ / 4 + a₄ / 4) * Real.sin (2 * ξ))
        ((-a₁ / 4 + a₂ / 4 - a₃ / 4 + a₄ / 4) * (2 * Real.cos (2 * x))) x :=
      (show HasDerivAt (fun ξ ↦ (-a₁ / 4 + a₂ / 4 - a₃ / 4 + a₄ / 4) * Real.sin (2 * ξ)) _ x from
        ((Real.hasDerivAt_sin (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).const_mul
          (-a₁ / 4 + a₂ / 4 - a₃ / 4 + a₄ / 4)).congr_deriv (by ring)
    have hd3 : HasDerivAt (fun ξ ↦ (a₃ / 32 + a₄ / 32 - a₅ / 32) * Real.sin (4 * ξ))
        ((a₃ / 32 + a₄ / 32 - a₅ / 32) * (4 * Real.cos (4 * x))) x :=
      (show HasDerivAt (fun ξ ↦ (a₃ / 32 + a₄ / 32 - a₅ / 32) * Real.sin (4 * ξ)) _ x from
        ((Real.hasDerivAt_sin (4 * x)).comp x ((hasDerivAt_id x).const_mul 4)).const_mul
          (a₃ / 32 + a₄ / 32 - a₅ / 32)).congr_deriv (by ring)
    refine ((hd1.add hd2).add hd3).congr_deriv ?_
    have hc2 : Real.cos (2 * x) = Real.cos x ^ 2 - Real.sin x ^ 2 := by
      rw [show 2 * x = x + x by ring, Real.cos_add]; ring
    have hc4 : Real.cos (4 * x) =
        (Real.cos x ^ 2 - Real.sin x ^ 2) ^ 2 - 4 * Real.sin x ^ 2 * Real.cos x ^ 2 := by
      rw [show 4 * x = 2 * x + 2 * x by ring, Real.cos_add, hc2,
        show Real.sin (2 * x) = 2 * Real.sin x * Real.cos x by
          rw [show 2 * x = x + x by ring, Real.sin_add]; ring]
      ring
    have hcx : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
    rw [hc2, hc4, show Real.cos x ^ 4 = (Real.cos x ^ 2) ^ 2 by ring, hcx]
    ring
  have hint : IntervalIntegrable
      (fun x ↦ a₀ + a₁ * Real.sin x ^ 2 + a₂ * Real.cos x ^ 2 + a₃ * Real.sin x ^ 4 +
        a₄ * Real.cos x ^ 4 + a₅ * (Real.sin x ^ 2 * Real.cos x ^ 2))
      volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x) hint]
  have hs2 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    simpa using Real.sin_periodic.nat_mul 2 0
  have hs4 : Real.sin (4 * (2 * Real.pi)) = 0 := by
    simpa using Real.sin_periodic.nat_mul 4 0
  simp only [G, mul_zero, Real.sin_zero, hs2, hs4]; ring

/-- Closed-form MBE free energy on any separable fundamental Fourier mode
`p ↦ c * sin p.1 * sin p.2`:
`mbeEnergy ε (c sin x sin y) = π^2 + (2 ε^2 - 1) π^2 c^2 + (5 / 16) π^2 c^4`. -/
theorem mbeEnergy_mul_sin_sin (ε c : ℝ) :
    mbeEnergy ε (fun p ↦ c * Real.sin p.1 * Real.sin p.2) =
      Real.pi ^ 2 + (2 * ε ^ 2 - 1) * Real.pi ^ 2 * c ^ 2 +
        (5 / 16 : ℝ) * Real.pi ^ 2 * c ^ 4 := by
  rw [mbeEnergy_def]
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..(2 * Real.pi),
          ((ε ^ 2 / 2) * laplacian2D (fun p ↦ c * Real.sin p.1 * Real.sin p.2) (x, y) ^ 2 +
            (1 / 4 : ℝ) *
              (gradSq2D (fun p ↦ c * Real.sin p.1 * Real.sin p.2) (x, y) - 1) ^ 2)) =
        (Real.pi / 2) + (Real.pi * (2 * ε ^ 2 * c ^ 2 - c ^ 2 / 2)) * Real.sin x ^ 2 +
          (-Real.pi * c ^ 2 / 2) * Real.cos x ^ 2 +
          (3 * Real.pi * c ^ 4 / 16) * Real.sin x ^ 4 +
          (3 * Real.pi * c ^ 4 / 16) * Real.cos x ^ 4 +
          (Real.pi * c ^ 4 / 8) * (Real.sin x ^ 2 * Real.cos x ^ 2) := fun x ↦ by
    have heq : (∫ y in (0 : ℝ)..(2 * Real.pi),
          ((ε ^ 2 / 2) * laplacian2D (fun p ↦ c * Real.sin p.1 * Real.sin p.2) (x, y) ^ 2 +
            (1 / 4 : ℝ) *
              (gradSq2D (fun p ↦ c * Real.sin p.1 * Real.sin p.2) (x, y) - 1) ^ 2)) =
        ∫ y in (0 : ℝ)..(2 * Real.pi),
          ((1 / 4 : ℝ) +
            (2 * ε ^ 2 * c ^ 2 * Real.sin x ^ 2 - (c ^ 2 / 2) * Real.cos x ^ 2) *
              Real.sin y ^ 2 +
            (-(c ^ 2 / 2) * Real.sin x ^ 2) * Real.cos y ^ 2 +
            ((c ^ 4 / 4) * Real.cos x ^ 4) * Real.sin y ^ 4 +
            ((c ^ 4 / 4) * Real.sin x ^ 4) * Real.cos y ^ 4 +
            ((c ^ 4 / 2) * Real.sin x ^ 2 * Real.cos x ^ 2) *
              (Real.sin y ^ 2 * Real.cos y ^ 2)) :=
      intervalIntegral.integral_congr fun y _ ↦ by
        rw [laplacian2D_mul_sin_sin, gradSq2D_mul_sin_sin]; ring
    rw [heq, integral_trig_poly_two_pi]; ring
  simp_rw [hinner]
  rw [integral_trig_poly_two_pi]; ring

/-- Closed-form evolution of `mbeEnergy` along the manufactured solution `mbeExactSol A t`. -/
theorem mbeEnergy_mbeExactSol (ε A t : ℝ) :
    mbeEnergy ε (mbeExactSol A t) =
      Real.pi ^ 2 + (2 * ε ^ 2 - 1) * Real.pi ^ 2 * (A * Real.cos t) ^ 2 +
        (5 / 16 : ℝ) * Real.pi ^ 2 * (A * Real.cos t) ^ 4 :=
  mbeEnergy_mul_sin_sin ε (A * Real.cos t)

/-- Strict increase of the physical MBE energy between `t = 0` and `t = 1` along `mbeExactSol`
at the benchmark parameters `A = 1 / 10`, `ε = √(1 / 10)` (`ε^2 = 1 / 10`). -/
theorem mbeEnergy_mbeExactSol_zero_lt_one :
    mbeEnergy (Real.sqrt (1 / 10)) (mbeExactSol (1 / 10) 0) <
      mbeEnergy (Real.sqrt (1 / 10)) (mbeExactSol (1 / 10) 1) := by
  rw [mbeEnergy_mbeExactSol, mbeEnergy_mbeExactSol, Real.sq_sqrt (by norm_num), Real.cos_zero]
  have hsin1 : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  have hcos1_lt : Real.cos 1 ^ 2 < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq 1, sq_pos_of_pos hsin1]
  have hcos1_nn : 0 ≤ Real.cos 1 ^ 2 := sq_nonneg _
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hdiff :
      (Real.pi ^ 2 + (2 * (1 / 10 : ℝ) - 1) * Real.pi ^ 2 * ((1 / 10 : ℝ) * Real.cos 1) ^ 2 +
          (5 / 16 : ℝ) * Real.pi ^ 2 * ((1 / 10 : ℝ) * Real.cos 1) ^ 4) -
        (Real.pi ^ 2 + (2 * (1 / 10 : ℝ) - 1) * Real.pi ^ 2 * ((1 / 10 : ℝ) * 1) ^ 2 +
          (5 / 16 : ℝ) * Real.pi ^ 2 * ((1 / 10 : ℝ) * 1) ^ 4) =
      Real.pi ^ 2 * (1 - Real.cos 1 ^ 2) *
        (4 / 500 - (5 / 160000 : ℝ) * (1 + Real.cos 1 ^ 2)) := by ring
  have hpos : 0 < Real.pi ^ 2 * (1 - Real.cos 1 ^ 2) *
      (4 / 500 - (5 / 160000 : ℝ) * (1 + Real.cos 1 ^ 2)) :=
    mul_pos (mul_pos hpi2 (by linarith)) (by linarith)
  linarith

/-- Strict increase of the physical MBE energy between `t = 0` and `t = π / 2` along
`mbeExactSol` at the benchmark parameters `A = 1 / 10`, `ε = √(1 / 10)`. -/
theorem mbeEnergy_mbeExactSol_zero_lt_pi_div_two :
    mbeEnergy (Real.sqrt (1 / 10)) (mbeExactSol (1 / 10) 0) <
      mbeEnergy (Real.sqrt (1 / 10)) (mbeExactSol (1 / 10) (Real.pi / 2)) := by
  rw [mbeEnergy_mbeExactSol, mbeEnergy_mbeExactSol, Real.sq_sqrt (by norm_num), Real.cos_zero,
    Real.cos_pi_div_two]
  nlinarith [sq_pos_of_pos Real.pi_pos]

/-- Under external forcing at the benchmark parameters `A = 1 / 10`, `ε = √(1 / 10)`, the
physical MBE free energy `t ↦ mbeEnergy ε (mbeExactSol A t)` is not monotone nonincreasing on
`[0, 1]`. -/
theorem not_antitoneOn_mbeEnergy_mbeExactSol :
    ¬ AntitoneOn (fun t ↦ mbeEnergy (Real.sqrt (1 / 10)) (mbeExactSol (1 / 10) t))
        (Set.Icc 0 1) := fun hanti ↦
  not_le_of_gt mbeEnergy_mbeExactSol_zero_lt_one
    (hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one)

end MolecularBeamEpitaxy

/-! ### 2. Multi-Order-Parameter Fan--Chen Grain Growth Model -/

section GrainGrowth

/-- Fan--Chen multi-order-parameter bulk free-energy density
`-(a / 2) ∑_i η_i^2 + (b / 4) ∑_i η_i^4 + γ ∑_{i < j} η_i^2 η_j^2` for `m` order parameters. -/
noncomputable def grainGrowthBulkDensity (a b γ : ℝ) {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  -(a / 2) * (∑ i : Fin m, v i ^ 2) + (b / 4) * (∑ i : Fin m, v i ^ 4) +
    γ * ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), v i ^ 2 * v j ^ 2

/-- Definitional unfolding of `grainGrowthBulkDensity`. -/
theorem grainGrowthBulkDensity_def (a b γ : ℝ) {m : ℕ} (v : Fin m → ℝ) :
    grainGrowthBulkDensity a b γ v =
      -(a / 2) * (∑ i : Fin m, v i ^ 2) + (b / 4) * (∑ i : Fin m, v i ^ 4) +
        γ * ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), v i ^ 2 * v j ^ 2 := rfl

/-- Pairwise symmetry identity relating the strict upper-triangular cross-interaction sum
`∑_i ∑_{j > i} v_i^2 v_j^2` to half the full off-diagonal sum `∑_i ∑_{j ≠ i} v_i^2 v_j^2`. -/
theorem grainGrowth_offDiag_sum_eq {m : ℕ} (v : Fin m → ℝ) :
    (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), v i ^ 2 * v j ^ 2) =
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, v i ^ 2 * v j ^ 2 := by
  have herase : ∀ i : Fin m, Finset.univ.erase i = Finset.univ.filter (· ≠ i) := fun i ↦ by
    ext j; simp
  simp_rw [herase, Finset.sum_filter]
  have hsplit : ∀ i j : Fin m,
      (if j ≠ i then v i ^ 2 * v j ^ 2 else 0) =
        (if i < j then v i ^ 2 * v j ^ 2 else 0) +
          (if j < i then v i ^ 2 * v j ^ 2 else 0) := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, ne_of_gt hij, not_lt_of_gt hij]
    · simp
    · simp [hji, ne_of_lt hji, not_lt_of_gt hji]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin m, ∑ j : Fin m, if j < i then v i ^ 2 * v j ^ 2 else 0) =
      ∑ i : Fin m, ∑ j : Fin m, if i < j then v i ^ 2 * v j ^ 2 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hswap]; ring

/-- Symmetric off-diagonal representation of `grainGrowthBulkDensity`. -/
theorem grainGrowthBulkDensity_eq_erase (a b γ : ℝ) {m : ℕ} (v : Fin m → ℝ) :
    grainGrowthBulkDensity a b γ v =
      -(a / 2) * (∑ i : Fin m, v i ^ 2) + (b / 4) * (∑ i : Fin m, v i ^ 4) +
        (γ / 2) * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, v i ^ 2 * v j ^ 2 := by
  rw [grainGrowthBulkDensity_def, grainGrowth_offDiag_sum_eq]; ring

/-- Pointwise partial derivative `∂f_bulk / ∂η_i = -a η_i + b η_i^3 + 2 γ η_i ∑_{j ≠ i} η_j^2`
of the Fan--Chen bulk free-energy density with respect to the `i`-th order parameter. -/
noncomputable def grainGrowthBulkGrad (a b γ : ℝ) {m : ℕ} (v : Fin m → ℝ) (i : Fin m) : ℝ :=
  -a * v i + b * v i ^ 3 + 2 * γ * v i * ∑ j ∈ Finset.univ.erase i, v j ^ 2

/-- Definitional unfolding of `grainGrowthBulkGrad`. -/
theorem grainGrowthBulkGrad_def (a b γ : ℝ) {m : ℕ} (v : Fin m → ℝ) (i : Fin m) :
    grainGrowthBulkGrad a b γ v i =
      -a * v i + b * v i ^ 3 + 2 * γ * v i * ∑ j ∈ Finset.univ.erase i, v j ^ 2 := rfl

/-- Chain rule for the time derivative of `grainGrowthBulkDensity` along any pointwise
differentiable multi-order-parameter field `η : ℝ → Fin m → ℝ × ℝ → ℝ`. -/
theorem hasDerivAt_grainGrowthBulkDensity (a b γ : ℝ) {m : ℕ}
    {η : ℝ → Fin m → ℝ × ℝ → ℝ} {t : ℝ} {p : ℝ × ℝ}
    (hη : ∀ i : Fin m, DifferentiableAt ℝ (fun τ ↦ η τ i p) t) :
    HasDerivAt (fun τ ↦ grainGrowthBulkDensity a b γ (fun i ↦ η τ i p))
      (∑ i : Fin m,
        grainGrowthBulkGrad a b γ (fun j ↦ η t j p) i * deriv (fun τ ↦ η τ i p) t) t := by
  have hfun : (fun τ ↦ grainGrowthBulkDensity a b γ (fun i ↦ η τ i p)) =
      fun τ ↦ -(a / 2) * (∑ i : Fin m, η τ i p ^ 2) + (b / 4) * (∑ i : Fin m, η τ i p ^ 4) +
        (γ / 2) * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, η τ i p ^ 2 * η τ j p ^ 2 :=
    funext fun τ ↦ grainGrowthBulkDensity_eq_erase a b γ (fun i ↦ η τ i p)
  rw [hfun]
  set dη : Fin m → ℝ := fun i ↦ deriv (fun τ ↦ η τ i p) t
  have hd : ∀ i : Fin m, HasDerivAt (fun τ ↦ η τ i p) (dη i) t := fun i ↦ (hη i).hasDerivAt
  have hd2 : ∀ i : Fin m, HasDerivAt (fun τ ↦ η τ i p ^ 2) (2 * η t i p * dη i) t := fun i ↦
    (show HasDerivAt (fun τ ↦ η τ i p ^ 2) _ t from (hd i).pow 2).congr_deriv (by dsimp; ring)
  have hd4 : ∀ i : Fin m, HasDerivAt (fun τ ↦ η τ i p ^ 4) (4 * η t i p ^ 3 * dη i) t :=
    fun i ↦ (hd i).pow 4
  have hsum2 : HasDerivAt (fun τ ↦ ∑ i : Fin m, η τ i p ^ 2)
      (∑ i : Fin m, 2 * η t i p * dη i) t := HasDerivAt.fun_sum fun i _ ↦ hd2 i
  have hsum4 : HasDerivAt (fun τ ↦ ∑ i : Fin m, η τ i p ^ 4)
      (∑ i : Fin m, 4 * η t i p ^ 3 * dη i) t := HasDerivAt.fun_sum fun i _ ↦ hd4 i
  have hcross : HasDerivAt
      (fun τ ↦ ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, η τ i p ^ 2 * η τ j p ^ 2)
      (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
        (2 * η t i p * dη i * η t j p ^ 2 + η t i p ^ 2 * (2 * η t j p * dη j))) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (hd2 i).mul (hd2 j)
  refine (((hsum2.const_mul (-(a / 2))).add (hsum4.const_mul (b / 4))).add
    (hcross.const_mul (γ / 2))).congr_deriv ?_
  have herase : ∀ i : Fin m, Finset.univ.erase i = Finset.univ.filter (· ≠ i) := fun i ↦ by
    ext j; simp
  have hcross_eq :
      (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          (2 * η t i p * dη i * η t j p ^ 2 + η t i p ^ 2 * (2 * η t j p * dη j))) =
        ∑ i : Fin m, (4 * η t i p * ∑ j ∈ Finset.univ.erase i, η t j p ^ 2) * dη i := by
    simp_rw [Finset.sum_add_distrib]
    have hswap :
        (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, η t i p ^ 2 * (2 * η t j p * dη j)) =
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, 2 * η t i p * dη i * η t j p ^ 2 := by
      simp_rw [herase, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]; ring
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcross_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [grainGrowthBulkGrad_def]; ring

/-- Total free-energy functional
`∬_{[0,2π]^2} ((κ / 2) ∑_i |∇η_i|^2 + f_bulk(η)) dy dx` of the Fan--Chen grain growth model. -/
noncomputable def grainGrowthEnergy (κ a b γ : ℝ) {m : ℕ}
    (η : Fin m → ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
    ((κ / 2) * (∑ i : Fin m, (partialX (η i) (x, y) ^ 2 + partialY (η i) (x, y) ^ 2)) +
      grainGrowthBulkDensity a b γ (fun i ↦ η i (x, y)))

/-- Definitional unfolding of `grainGrowthEnergy`. -/
theorem grainGrowthEnergy_def (κ a b γ : ℝ) {m : ℕ} (η : Fin m → ℝ × ℝ → ℝ) :
    grainGrowthEnergy κ a b γ η =
      ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        ((κ / 2) * (∑ i : Fin m, (partialX (η i) (x, y) ^ 2 + partialY (η i) (x, y) ^ 2)) +
          grainGrowthBulkDensity a b γ (fun i ↦ η i (x, y))) := rfl

/-- Uniform pointwise lower bound `-((m : ℝ) * a^2 / (4 * b)) ≤ grainGrowthBulkDensity a b γ v`
whenever `0 < b` and `0 ≤ γ`. -/
theorem grainGrowthBulkDensity_lower_bound {a b γ : ℝ} (hb : 0 < b) (hγ : 0 ≤ γ) {m : ℕ}
    (v : Fin m → ℝ) :
    -((m : ℝ) * a ^ 2 / (4 * b)) ≤ grainGrowthBulkDensity a b γ v := by
  have hsingle : ∀ i : Fin m, -(a ^ 2 / (4 * b)) ≤ -(a / 2) * v i ^ 2 + (b / 4) * v i ^ 4 :=
    fun i ↦ by
      have hsq : 0 ≤ (b / 4) * (v i ^ 2 - a / b) ^ 2 := by positivity
      have hid : -(a / 2) * v i ^ 2 + (b / 4) * v i ^ 4 - (-(a ^ 2 / (4 * b))) =
          (b / 4) * (v i ^ 2 - a / b) ^ 2 := by
        have hb0 : b ≠ 0 := hb.ne'
        field_simp; ring
      linarith
  have hsum : -((m : ℝ) * a ^ 2 / (4 * b)) ≤
      -(a / 2) * (∑ i : Fin m, v i ^ 2) + (b / 4) * (∑ i : Fin m, v i ^ 4) := by
    have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hsingle i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hle
    linarith [show (m : ℝ) * -(a ^ 2 / (4 * b)) = -((m : ℝ) * a ^ 2 / (4 * b)) by ring]
  have hcross : 0 ≤ γ * ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), v i ^ 2 * v j ^ 2 :=
    mul_nonneg hγ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
  rw [grainGrowthBulkDensity_def]; linarith

/-- Strict positivity `0 < ∬_{[0,2π]^2} f_bulk(η) dy dx + C₀` of the SAV-shifted nonlinear grain
growth bulk energy whenever `0 < b`, `0 ≤ γ`, and `π^2 m a^2 / b < C₀`. -/
theorem grainGrowthBulkEnergy_add_pos {a b γ : ℝ} (hb : 0 < b) (hγ : 0 ≤ γ) {m : ℕ}
    (η : Fin m → ℝ × ℝ → ℝ) {C₀ : ℝ} (hC₀ : Real.pi ^ 2 * (m : ℝ) * a ^ 2 / b < C₀) :
    0 < (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
          grainGrowthBulkDensity a b γ (fun i ↦ η i (x, y))) + C₀ := by
  set c : ℝ := -((m : ℝ) * a ^ 2 / (4 * b))
  have hc_np : c ≤ 0 := neg_nonpos.mpr (by positivity)
  have hinner : ∀ x : ℝ, (2 * Real.pi) * c ≤
      ∫ y in (0 : ℝ)..(2 * Real.pi), grainGrowthBulkDensity a b γ (fun i ↦ η i (x, y)) :=
    fun x ↦ by
      simpa only [sub_zero] using intervalIntegral_const_le_of_nonpos Real.two_pi_pos.le hc_np
        fun y ↦ grainGrowthBulkDensity_lower_bound hb hγ (fun i ↦ η i (x, y))
  have hc2_np : (2 * Real.pi) * c ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le hc_np
  have houter : (2 * Real.pi) * ((2 * Real.pi) * c) ≤
      ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        grainGrowthBulkDensity a b γ (fun i ↦ η i (x, y)) := by
    simpa only [sub_zero] using
      intervalIntegral_const_le_of_nonpos Real.two_pi_pos.le hc2_np hinner
  have hid : (2 * Real.pi) * ((2 * Real.pi) * c) = -(Real.pi ^ 2 * (m : ℝ) * a ^ 2 / b) := by
    dsimp [c]; ring
  linarith

/-- Variational derivative `δE / δη_i = -κ Δη_i + ∂f_bulk / ∂η_i` of the Fan--Chen free energy
with respect to the `i`-th order parameter. -/
noncomputable def grainGrowthVarDeriv (κ a b γ : ℝ) {m : ℕ}
    (η : Fin m → ℝ × ℝ → ℝ) (i : Fin m) (p : ℝ × ℝ) : ℝ :=
  -κ * laplacian2D (η i) p + grainGrowthBulkGrad a b γ (fun j ↦ η j p) i

/-- Definitional unfolding of `grainGrowthVarDeriv`. -/
theorem grainGrowthVarDeriv_def (κ a b γ : ℝ) {m : ℕ}
    (η : Fin m → ℝ × ℝ → ℝ) (i : Fin m) (p : ℝ × ℝ) :
    grainGrowthVarDeriv κ a b γ η i p =
      -κ * laplacian2D (η i) p + grainGrowthBulkGrad a b γ (fun j ↦ η j p) i := rfl

/-- Bi-periodicity of `grainGrowthVarDeriv κ a b γ η i` when all fields `η j` are bi-periodic. -/
theorem isPeriodic2D_grainGrowthVarDeriv (κ a b γ : ℝ) {L : ℝ} {m : ℕ}
    {η : Fin m → ℝ × ℝ → ℝ} (hper : ∀ j : Fin m, IsPeriodic2D L (η j)) (i : Fin m) :
    IsPeriodic2D L (grainGrowthVarDeriv κ a b γ η i) :=
  ⟨fun x y ↦ by
    simp [grainGrowthVarDeriv_def, grainGrowthBulkGrad_def, (hper i).laplacian2D.1 x y,
      fun j ↦ (hper j).1 x y],
    fun x y ↦ by
    simp [grainGrowthVarDeriv_def, grainGrowthBulkGrad_def, (hper i).laplacian2D.2 x y,
      fun j ↦ (hper j).2 x y]⟩

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {g : ι → X → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous fun x : X ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact (hg j (Finset.mem_insert_self j s)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma double_integral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous fun p : ℝ × ℝ ↦ f i p.1 p.2) {a b c d : ℝ} :
    (∫ x in a..b, ∫ y in c..d, ∑ i ∈ s, f i x y) =
      ∑ i ∈ s, ∫ x in a..b, ∫ y in c..d, f i x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      have hfj : Continuous fun p : ℝ × ℝ ↦ f j p.1 p.2 := hf j (Finset.mem_insert_self j s)
      have hfs : Continuous fun p : ℝ × ℝ ↦ ∑ i ∈ s, f i p.1 p.2 :=
        continuous_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert hj]
      rw [double_integral_add hfj hfs, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Exact multi-order-parameter energy dissipation law
`(d/dt) E(η(t)) = -(1 / L_mob) ∑_{i=1}^m ∬_{[0,2π]^2} (∂_t η_i)^2 dy dx` for jointly `C^3`
`2π`-bi-periodic solutions of `∂_t η_i = -L_mob (δE / δη_i)` with `0 < L_mob`. -/
theorem hasDerivAt_grainGrowthEnergy {κ a b γ L_mob : ℝ} (hL : 0 < L_mob) {m : ℕ}
    {η : ℝ → Fin m → ℝ × ℝ → ℝ}
    (hη : ∀ i : Fin m, ContDiff ℝ 3 (Function.uncurry fun t p ↦ η t i p))
    (hper : ∀ t (i : Fin m), IsPeriodic2D (2 * Real.pi) (η t i))
    (hpde : ∀ t (i : Fin m) p,
      deriv (fun τ ↦ η τ i p) t = -L_mob * grainGrowthVarDeriv κ a b γ (η t) i p)
    (t : ℝ) :
    HasDerivAt (fun τ ↦ grainGrowthEnergy κ a b γ (η τ))
      (-(1 / L_mob) * ∑ i : Fin m,
        ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
          (deriv (fun τ ↦ η τ i (x, y)) t) ^ 2) t := by
  have hsplit : (fun τ ↦ grainGrowthEnergy κ a b γ (η τ)) =
      fun τ ↦ (∑ i : Fin m, κ * ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
          (1 / 2 : ℝ) * (partialX (η τ i) (x, y) ^ 2 + partialY (η τ i) (x, y) ^ 2)) +
        ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
          grainGrowthBulkDensity a b γ (fun i ↦ η τ i (x, y)) := by
    ext τ
    have hητ : ∀ i : Fin m, ContDiff ℝ (0 + 1) (η τ i) :=
      fun i ↦ (contDiff_slice (hη i) τ).of_le (by norm_num)
    have hgrad_c : ∀ i : Fin m, Continuous fun p : ℝ × ℝ ↦
        partialX (η τ i) p ^ 2 + partialY (η τ i) p ^ 2 := fun i ↦ by
      have hx := (contDiff_partialX (hητ i)).continuous
      have hy := (contDiff_partialY (hητ i)).continuous
      fun_prop
    have hsum_c : Continuous fun p : ℝ × ℝ ↦
        (κ / 2) * ∑ i : Fin m, (partialX (η τ i) p ^ 2 + partialY (η τ i) p ^ 2) :=
      continuous_const.mul (continuous_sum_finset _ fun i _ ↦ hgrad_c i)
    have hbulk_c : Continuous fun p : ℝ × ℝ ↦
        grainGrowthBulkDensity a b γ (fun i ↦ η τ i p) := by
      have hc : ∀ i : Fin m, Continuous (η τ i) := fun i ↦ (hητ i).continuous
      unfold grainGrowthBulkDensity; fun_prop
    rw [grainGrowthEnergy_def, double_integral_add hsum_c hbulk_c, double_integral_const_mul,
      double_integral_finset_sum Finset.univ (fun i _ ↦ hgrad_c i), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← double_integral_const_mul, ← double_integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ intervalIntegral.integral_congr fun _ _ ↦ by
      ring
  rw [hsplit]
  have hdir : HasDerivAt
      (fun τ ↦ ∑ i : Fin m, κ * ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        (1 / 2 : ℝ) * (partialX (η τ i) (x, y) ^ 2 + partialY (η τ i) (x, y) ^ 2))
      (∑ i : Fin m, κ * -(∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        deriv (fun τ ↦ η τ i (x, y)) t * laplacian2D (η t i) (x, y))) t :=
    HasDerivAt.fun_sum fun i _ ↦ by
      simpa only [zero_add] using
        (hasDerivAt_dirichletEnergy2D (a := 0) (b := 0) (L := 2 * Real.pi)
          (hη i) (fun τ ↦ hper τ i) t).const_mul κ
  have hre : ∀ i : Fin m, ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ η q.1.1 i (q.1.2, q.2)) :=
    fun i ↦ ((hη i).of_le (by norm_num)).comp contDiff_reassoc
  have hbulk_cd : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦
      grainGrowthBulkDensity a b γ (fun i ↦ η q.1.1 i (q.1.2, q.2))) := by
    unfold grainGrowthBulkDensity
    exact ((contDiff_const.mul (ContDiff.sum fun i _ ↦ (hre i).pow 2)).add
      (contDiff_const.mul (ContDiff.sum fun i _ ↦ (hre i).pow 4))).add
      (contDiff_const.mul (ContDiff.sum fun i _ ↦
        ContDiff.sum fun j _ ↦ ((hre i).pow 2).mul ((hre j).pow 2)))
  have hbulk := hasDerivAt_double_intervalIntegral_of_contDiff
    (g := fun τ x y ↦ grainGrowthBulkDensity a b γ (fun i ↦ η τ i (x, y)))
    0 (2 * Real.pi) 0 (2 * Real.pi) t hbulk_cd
  have hpt_bulk : ∀ x y : ℝ,
      deriv (fun τ ↦ grainGrowthBulkDensity a b γ (fun i ↦ η τ i (x, y))) t =
        ∑ i : Fin m, grainGrowthBulkGrad a b γ (fun j ↦ η t j (x, y)) i *
          deriv (fun τ ↦ η τ i (x, y)) t := fun x y ↦
    (hasDerivAt_grainGrowthBulkDensity a b γ fun i ↦
      (hasDerivAt_fst_of_contDiff
        (contDiff_of_uncurry ((hη i).of_le (by norm_num))) t (x, y)).differentiableAt).deriv
  simp_rw [hpt_bulk] at hbulk
  refine (hdir.add hbulk).congr_deriv ?_
  have hdη_c : ∀ i : Fin m, Continuous fun p : ℝ × ℝ ↦ deriv (fun τ ↦ η τ i p) t := fun i ↦
    (contDiff_time_deriv_2D
      ((hη i).of_le (show (0 : WithTop ℕ∞) + 1 ≤ 3 by norm_num)) t).continuous
  have hη_c : ∀ i : Fin m, Continuous (η t i) := fun i ↦ (contDiff_slice (hη i) t).continuous
  have hlap_c : ∀ i : Fin m, Continuous (laplacian2D (η t i)) := fun i ↦
    (contDiff_laplacian2D ((contDiff_slice (hη i) t).of_le (by norm_num) :
      ContDiff ℝ (0 + 2) _)).continuous
  have hgrad_bulk_c : ∀ i : Fin m, Continuous fun p : ℝ × ℝ ↦
      grainGrowthBulkGrad a b γ (fun j ↦ η t j p) i * deriv (fun τ ↦ η τ i p) t := fun i ↦ by
    have hdi := hdη_c i
    unfold grainGrowthBulkGrad; fun_prop
  rw [double_integral_finset_sum Finset.univ (fun i _ ↦ hgrad_bulk_c i),
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd_i := hdη_c i
  have hl_i := hlap_c i
  have hgb_i := hgrad_bulk_c i
  rw [show κ * -(∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
          deriv (fun τ ↦ η τ i (x, y)) t * laplacian2D (η t i) (x, y)) =
        ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
          -κ * (deriv (fun τ ↦ η τ i (x, y)) t * laplacian2D (η t i) (x, y)) by
      rw [double_integral_const_mul]; ring,
    ← double_integral_add (by fun_prop) hgb_i, ← double_integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun y _ ↦ ?_
  have hp := hpde t i (x, y)
  have hL0 : L_mob ≠ 0 := hL.ne'
  rw [grainGrowthVarDeriv_def] at hp
  field_simp [hL0]
  linear_combination deriv (fun τ ↦ η τ i (x, y)) t * hp

/-- Nonpositivity `(d/dt) E(η(t)) ≤ 0` of the Fan--Chen grain growth free-energy derivative
when `0 < L_mob`. -/
theorem deriv_grainGrowthEnergy_nonpos {κ a b γ L_mob : ℝ} (hL : 0 < L_mob) {m : ℕ}
    {η : ℝ → Fin m → ℝ × ℝ → ℝ}
    (hη : ∀ i : Fin m, ContDiff ℝ 3 (Function.uncurry fun t p ↦ η t i p))
    (hper : ∀ t (i : Fin m), IsPeriodic2D (2 * Real.pi) (η t i))
    (hpde : ∀ t (i : Fin m) p,
      deriv (fun τ ↦ η τ i p) t = -L_mob * grainGrowthVarDeriv κ a b γ (η t) i p)
    (t : ℝ) :
    deriv (fun τ ↦ grainGrowthEnergy κ a b γ (η τ)) t ≤ 0 := by
  rw [(hasDerivAt_grainGrowthEnergy hL hη hper hpde t).deriv]
  have hsum : 0 ≤ ∑ i : Fin m, ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      (deriv (fun τ ↦ η τ i (x, y)) t) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦
      double_integral_nonneg (fun x y ↦ (deriv (fun τ ↦ η τ i (x, y)) t) ^ 2)
        Real.two_pi_pos.le Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  have hcoef : -(1 / L_mob) ≤ 0 := neg_nonpos.mpr (by positivity)
  exact mul_nonpos_of_nonpos_of_nonneg hcoef hsum

/-- Pointwise maximum order parameter `η_max(p) = max_{1 ≤ i ≤ m} η_i(p)` identifying grain
interiors and grain boundaries for a nonempty family of `m` order parameters. -/
noncomputable def grainGrowthMaxOrder {m : ℕ} [Nonempty (Fin m)]
    (η : Fin m → ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ η i p)

/-- Definitional unfolding of `grainGrowthMaxOrder`. -/
theorem grainGrowthMaxOrder_def {m : ℕ} [Nonempty (Fin m)]
    (η : Fin m → ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    grainGrowthMaxOrder η p = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ η i p) := rfl

/-- Each individual order parameter `η i p` is bounded above by `grainGrowthMaxOrder η p`. -/
theorem le_grainGrowthMaxOrder {m : ℕ} [Nonempty (Fin m)]
    (η : Fin m → ℝ × ℝ → ℝ) (i : Fin m) (p : ℝ × ℝ) :
    η i p ≤ grainGrowthMaxOrder η p :=
  Finset.le_sup' (fun j ↦ η j p) (Finset.mem_univ i)

/-- Universal upper-bound characterization of `grainGrowthMaxOrder`. -/
@[simp]
theorem grainGrowthMaxOrder_le_iff {m : ℕ} [Nonempty (Fin m)]
    (η : Fin m → ℝ × ℝ → ℝ) (p : ℝ × ℝ) (c : ℝ) :
    grainGrowthMaxOrder η p ≤ c ↔ ∀ i : Fin m, η i p ≤ c := by
  simp [grainGrowthMaxOrder_def]

/-- At every spatial point `p`, at least one order parameter attains `grainGrowthMaxOrder η p`. -/
theorem exists_eq_grainGrowthMaxOrder {m : ℕ} [Nonempty (Fin m)]
    (η : Fin m → ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    ∃ i : Fin m, η i p = grainGrowthMaxOrder η p := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin m ↦ η i p)
  exact ⟨i, hi.symm⟩

/-- Bi-periodicity of `grainGrowthMaxOrder η` inherited from bi-periodicity of every component
`η i`. -/
theorem isPeriodic2D_grainGrowthMaxOrder {L : ℝ} {m : ℕ} [Nonempty (Fin m)]
    {η : Fin m → ℝ × ℝ → ℝ} (hper : ∀ i : Fin m, IsPeriodic2D L (η i)) :
    IsPeriodic2D L (grainGrowthMaxOrder η) :=
  ⟨fun x y ↦ by simp only [grainGrowthMaxOrder_def, fun i ↦ (hper i).1 x y],
    fun x y ↦ by simp only [grainGrowthMaxOrder_def, fun i ↦ (hper i).2 x y]⟩

end GrainGrowth

end Papers.arxiv_2608_25300
