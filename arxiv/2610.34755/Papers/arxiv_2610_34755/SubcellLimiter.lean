module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jielin Yang, "A High-Order
   Geometric-Compatible DGSEM with Subcell Limiting for the GPR System", arXiv:2610.34755,
   https://arxiv.org/abs/2610.34755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34755.DGSubcell
public import Papers.arxiv_2610_34755.Indicators
public import Papers.arxiv_2610_34755.FaceJumpIndicators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Geometric-Compatible Global and Local Subcell Limiters

This module formalizes Sections 5.0, 5.1, and 5.3 of Yang (`arXiv:2610.34755`) in Lean under
standard Lean axioms:
* LGL cell averaging `lglCellAverage` and the nonlinear determinant obstruction
  `generic_limiter_obstruction_counterexample` (`\eqref{eq:SC-generic-limiter-obstruction}`);
* elementwise high–low subcell blending (`blendedSubcellSpatialOp`, `blendedSubcellRHS`,
  `blendedYFluxX`..`blendedDensityResidual`), boundary invariance `blended_boundary_flux_eq`,
  single-element and global conservative `Y` balances (`blendedSubcellRHS_element_Y_balance`,
  `dgBoundaryYFlux`, `sum_elementOutwardYFlux_eq_dgBoundaryYFlux`,
  `blendedSubcellRHS_global_Y_balance`), the complete companion law `thm_SC_companion_blending`,
  and end-to-end mesh indicator integration
  `blended_degreeDependentIndicator_const_recovery`;
* interfacewise local subcell blending (`extendSubcellWeight`, `localBlendedFluctAMinusX`..
  `localBlendedDensityResidual`), conservative `Y` balances
  (`localBlendedSubcellRHS_element_Y_balance`, `localBlendedSubcellRHS_global_Y_balance`), and
  `local_subcell_blend_companion`.

## Main declarations

* `Papers.arxiv_2610_34755.lglCellAverage`,
  `Papers.arxiv_2610_34755.generic_limiter_obstruction_counterexample`.
* `Papers.arxiv_2610_34755.blendedSubcellSpatialOp`,
  `Papers.arxiv_2610_34755.blendedSubcellRHS`,
  `Papers.arxiv_2610_34755.blendedDensityResidual`,
  `Papers.arxiv_2610_34755.dgBoundaryYFlux`,
  `Papers.arxiv_2610_34755.sum_elementOutwardYFlux_eq_dgBoundaryYFlux`,
  `Papers.arxiv_2610_34755.blendedSubcellRHS_global_Y_balance`,
  `Papers.arxiv_2610_34755.thm_SC_companion_blending`,
  `Papers.arxiv_2610_34755.blended_degreeDependentIndicator_const_recovery`.
* `Papers.arxiv_2610_34755.localBlendedSubcellRHS`,
  `Papers.arxiv_2610_34755.localBlendedSubcellRHS_global_Y_balance`,
  `Papers.arxiv_2610_34755.local_subcell_blend_companion`.

## Source correspondence

* Sections 5.0, 5.1, and 5.3 (`\eqref{eq:SC-generic-limiter-obstruction}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_34755

open Matrix NumericalAnalysis.DiscontinuousGalerkin NumericalAnalysis.SummationByParts

local notation "NodalField" => fun N ↦ Fin (N + 1) → Fin (N + 1) → ReducedGPRState
local notation "SubLFX" => fun N ↦ Fin N → Fin (N + 1) → ℝ
local notation "SubLFY" => fun N ↦ Fin (N + 1) → Fin N → ℝ
local notation "Mat3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Vec3" => Fin 3 → ℝ

/-! ### 1. Generic Cell-Average Limiter Obstruction (§5.0) -/

section GenericLimiterObstruction

/-- Two-dimensional LGL cell-average operator
`\overline{Z}_K = \frac{1}{4}\sum_{i,j}\omega_i\omega_j Z_{ij}`
(`\eqref{eq:SC-generic-limiter-obstruction}`). -/
noncomputable def lglCellAverage {E : Type*} [AddCommGroup E] [Module ℝ E] (N : ℕ)
    (Z : Fin (N + 1) → Fin (N + 1) → E) : E :=
  (1 / 4 : ℝ) • ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
    (gllRefWeights N i * gllRefWeights N j) • Z i j
theorem lglCellAverage_def {E : Type*} [AddCommGroup E] [Module ℝ E] (N : ℕ)
    (Z : Fin (N + 1) → Fin (N + 1) → E) : lglCellAverage N Z =
      (1 / 4 : ℝ) • ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (gllRefWeights N i * gllRefWeights N j) • Z i j := rfl

/-- Exact constant-preservation `lglCellAverage N (fun _ _ ↦ z₀) = z₀` for `1 ≤ N`. -/
@[simp] theorem lglCellAverage_const {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (hN : 1 ≤ N) (z₀ : E) : lglCellAverage N (fun _ _ ↦ z₀) = z₀ := by
  rw [lglCellAverage_def]
  simp_rw [← Finset.sum_smul, ← Finset.mul_sum, sum_gllRefWeights hN, ← Finset.sum_mul,
    sum_gllRefWeights hN]
  rw [smul_smul]; norm_num

/-- Area-scaled `lglCellAverage` equals the element subcell-mass quadrature sum. -/
theorem lglCellAverage_smul_area {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : CartesianElement2D) (N : ℕ) (Z : Fin (N + 1) → Fin (N + 1) → E) :
    (K.hx * K.hy) • lglCellAverage N Z =
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), K.subcellMass N i j • Z i j := by
  rw [lglCellAverage_def, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, CartesianElement2D.subcellMass_def, CartesianElement2D.jac_def]; congr 1; ring

/-- **Generic cell-average limiter obstruction** (`\eqref{eq:SC-generic-limiter-obstruction}`). -/
theorem generic_limiter_obstruction_counterexample {N : ℕ} (hN : 1 ≤ N) {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) :
    ∃ A_h A_lim : Fin (N + 1) → Fin (N + 1) → Mat3,
      (∀ i j : Fin (N + 1), 0 < (A_h i j).det ∧ 0 < (A_lim i j).det) ∧
      lglCellAverage N A_lim = lglCellAverage N A_h ∧
      lglCellAverage N (fun i j ↦ (A_lim i j).det) ≠
        lglCellAverage N (fun i j ↦ (A_h i j).det) ∧
      lglCellAverage N (fun i j ↦ ρ₀ * (A_lim i j).det) ≠
        lglCellAverage N (fun i j ↦ ρ₀ * (A_h i j).det) := by
  have h0N : (0 : Fin (N + 1)) ≠ Fin.last N := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; omega
  let ω₀ := gllRefWeights N 0; let ωN := gllRefWeights N (Fin.last N)
  have hω₀ : 0 < ω₀ := gllRefWeights_pos hN 0
  have hωN : 0 < ωN := gllRefWeights_pos hN (Fin.last N)
  have hsum_le : ω₀ + ωN ≤ 2 := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({0, Fin.last N} : Finset (Fin (N + 1))))
      (fun i _ _ ↦ (gllRefWeights_pos hN i).le)
    rwa [Finset.sum_pair h0N, sum_gllRefWeights hN] at hle
  let δ : Fin (N + 1) → ℝ := fun i ↦
    (if i = 0 then ωN / 4 else 0) + (if i = Fin.last N then -ω₀ / 4 else 0)
  have h1δ_pos : ∀ i : Fin (N + 1), 0 < 1 + δ i := fun i ↦ by
    by_cases hi0 : i = 0
    · subst hi0; simp only [δ, ↓reduceIte, h0N]; linarith
    · by_cases hiN : i = Fin.last N
      · subst hiN; simp only [δ, hi0, ↓reduceIte]; linarith
      · simp only [δ, hi0, hiN, ↓reduceIte]; norm_num
  have hδ_sum : (∑ i : Fin (N + 1), gllRefWeights N i * δ i) = 0 := by
    simp_rw [δ, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, ω₀, ωN]; ring
  let A_lim : Fin (N + 1) → Fin (N + 1) → Mat3 := fun _ _ ↦ 1
  let A_h : Fin (N + 1) → Fin (N + 1) → Mat3 := fun i _ ↦ (1 + δ i) • (1 : Mat3)
  have hdet_h : ∀ i j : Fin (N + 1), (A_h i j).det = (1 + δ i) ^ 3 := fun i _ ↦ by
    dsimp only [A_h]; rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hdet_ne : lglCellAverage N (fun i j ↦ (A_lim i j).det) ≠
      lglCellAverage N (fun i j ↦ (A_h i j).det) := by
    have hlim_avg : lglCellAverage N (fun i j ↦ (A_lim i j).det) = 1 := by
      simp_rw [A_lim, Matrix.det_one]; exact lglCellAverage_const hN (1 : ℝ)
    let rem : Fin (N + 1) → ℝ := fun i ↦ δ i ^ 2 * (3 + δ i)
    have hrem_nn : ∀ i : Fin (N + 1), 0 ≤ rem i := fun i ↦
      mul_nonneg (sq_nonneg _) (by linarith [h1δ_pos i])
    have hrem_0 : 0 < rem 0 := by
      have hδ0 : δ 0 = ωN / 4 := by simp [δ, h0N]
      dsimp only [rem]; rw [hδ0]; positivity
    have hh_avg : lglCellAverage N (fun i j ↦ (A_h i j).det) =
        1 + (1 / 4 : ℝ) * (∑ i : Fin (N + 1), gllRefWeights N i * rem i) * 2 := by
      have hcube : ∀ i : Fin (N + 1), (1 + δ i) ^ 3 = 1 + 3 * δ i + rem i := fun i ↦ by
        dsimp only [rem]; ring
      rw [lglCellAverage_def]
      simp_rw [hdet_h, hcube, smul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum,
        sum_gllRefWeights hN]
      have hexp : (∑ i : Fin (N + 1), (gllRefWeights N i * 2) * (1 + 3 * δ i + rem i)) =
          2 * (∑ i : Fin (N + 1), gllRefWeights N i) +
            6 * (∑ i : Fin (N + 1), gllRefWeights N i * δ i) +
            (∑ i : Fin (N + 1), gllRefWeights N i * rem i) * 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hexp, sum_gllRefWeights hN, hδ_sum]; ring
    have hsum_pos : 0 < ∑ i : Fin (N + 1), gllRefWeights N i * rem i :=
      Finset.sum_pos' (fun i _ ↦ mul_nonneg (gllRefWeights_pos hN i).le (hrem_nn i))
        ⟨0, Finset.mem_univ 0, mul_pos hω₀ hrem_0⟩
    rw [hlim_avg, hh_avg]; linarith
  have hscale : ∀ f : Fin (N + 1) → Fin (N + 1) → ℝ,
      lglCellAverage N (fun i j ↦ ρ₀ * f i j) = ρ₀ * lglCellAverage N f := fun f ↦ by
    simp_rw [lglCellAverage_def, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨A_h, A_lim, fun i j ↦ ⟨by rw [hdet_h i j]; exact pow_pos (h1δ_pos i) 3,
    by dsimp only [A_lim]; rw [Matrix.det_one]; exact one_pos⟩, ?_, hdet_ne, fun heq ↦ ?_⟩
  · rw [lglCellAverage_const hN (1 : Mat3), lglCellAverage_def]
    simp_rw [A_h, smul_smul, ← Finset.sum_smul]
    have hsum2 : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        gllRefWeights N i * gllRefWeights N j * (1 + δ i)) = 4 := by
      have hj : ∀ i : Fin (N + 1), (∑ j : Fin (N + 1),
          gllRefWeights N i * gllRefWeights N j * (1 + δ i)) =
          2 * gllRefWeights N i + 2 * (gllRefWeights N i * δ i) := fun i ↦ by
        have hpull : (∑ j : Fin (N + 1), gllRefWeights N i * gllRefWeights N j * (1 + δ i)) =
            (gllRefWeights N i * (1 + δ i)) * ∑ j : Fin (N + 1), gllRefWeights N j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hpull, sum_gllRefWeights hN]; ring
      simp_rw [hj, Finset.sum_add_distrib, ← Finset.mul_sum, sum_gllRefWeights hN, hδ_sum]
      norm_num
    rw [hsum2, smul_smul]; norm_num
  · rw [hscale, hscale] at heq; exact hdet_ne (mul_left_cancel₀ hρ₀ heq)

end GenericLimiterObstruction

/-! ### 2. Elementwise High–Low Subcell Blending & Companion Law (§5.1) -/

section GlobalSubcellBlending

/-- Elementwise convex-blended spatial operator (`\eqref{eq:SC-blended-operator}`). -/
noncomputable def blendedSubcellSpatialOp (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (lfSubX : SubLFX N) (lfSubY : SubLFY N) (αK : ℝ)
    (U : NodalField N) (i j : Fin (N + 1)) : ReducedGPRState :=
  (1 - αK) • gcdgSubcellSpatialOp C K N tr U i j +
    αK • gcfvLowSubcellSpatialOp C K N tr lfSubX lfSubY U i j
theorem blendedSubcellSpatialOp_def (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (lfSubX : SubLFX N) (lfSubY : SubLFY N) (αK : ℝ)
    (U : NodalField N) (i j : Fin (N + 1)) :
    blendedSubcellSpatialOp C K N tr lfSubX lfSubY αK U i j =
      (1 - αK) • gcdgSubcellSpatialOp C K N tr U i j +
        αK • gcfvLowSubcellSpatialOp C K N tr lfSubX lfSubY U i j := rfl

/-- Complete elementwise blended semidiscrete right-hand side (`\eqref{eq:SC-blended-operator}`). -/
noncomputable def blendedSubcellRHS (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (lfSubX : SubLFX N) (lfSubY : SubLFY N) (αK : ℝ)
    (U : NodalField N) (i j : Fin (N + 1)) : ReducedGPRState :=
  blendedSubcellSpatialOp C K N tr lfSubX lfSubY αK U i j + C.sourceU (U i j)
theorem blendedSubcellRHS_def (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (lfSubX : SubLFX N) (lfSubY : SubLFY N) (αK : ℝ)
    (U : NodalField N) (i j : Fin (N + 1)) :
    blendedSubcellRHS C K N tr lfSubX lfSubY αK U i j =
      blendedSubcellSpatialOp C K N tr lfSubX lfSubY αK U i j + C.sourceU (U i j) := rfl

/-- Convex-combination rewrite of `blendedSubcellRHS` in terms of high/low subcell RHSs. -/
theorem blendedSubcellRHS_eq_convex_comb (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (lfSubX : SubLFX N) (lfSubY : SubLFY N) (αK : ℝ)
    (U : NodalField N) (i j : Fin (N + 1)) :
    blendedSubcellRHS C K N tr lfSubX lfSubY αK U i j =
      (1 - αK) • gcdgSubcellRHS C K N tr U i j +
        αK • gcfvLowSubcellRHS C K N tr lfSubX lfSubY U i j := by
  rw [blendedSubcellRHS_def, blendedSubcellSpatialOp_def, gcdgSubcellRHS_def,
    gcfvLowSubcellRHS_def]
  ext <;> simp <;> ring

/-- Globally blended `x`-direction conservative `Y` subcell flux `\overline F_Y^{B,x}`. -/
noncomputable def blendedYFluxX (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX : SubLFX N) (αK : ℝ) (U : NodalField N) (r : Fin (N + 2)) (j : Fin (N + 1)) :
    ConsBlock :=
  (1 - αK) • consSubcellFluxYX C N tr U r j + αK • lowSubcellFluxYX C N tr lfSubX U r j
theorem blendedYFluxX_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX : SubLFX N) (αK : ℝ) (U : NodalField N) (r : Fin (N + 2)) (j : Fin (N + 1)) :
    blendedYFluxX C N tr lfSubX αK U r j =
      (1 - αK) • consSubcellFluxYX C N tr U r j + αK • lowSubcellFluxYX C N tr lfSubX U r j := rfl

/-- Globally blended `y`-direction conservative `Y` subcell flux `\overline F_Y^{B,y}`. -/
noncomputable def blendedYFluxY (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY : SubLFY N) (αK : ℝ) (U : NodalField N) (i : Fin (N + 1)) (r : Fin (N + 2)) :
    ConsBlock :=
  (1 - αK) • consSubcellFluxYY C N tr U i r + αK • lowSubcellFluxYY C N tr lfSubY U i r
theorem blendedYFluxY_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY : SubLFY N) (αK : ℝ) (U : NodalField N) (i : Fin (N + 1)) (r : Fin (N + 2)) :
    blendedYFluxY C N tr lfSubY αK U i r =
      (1 - αK) • consSubcellFluxYY C N tr U i r + αK • lowSubcellFluxYY C N tr lfSubY U i r := rfl

/-- Globally blended `x`-direction subcell density flux (`\eqref{eq:SC-blended-density-flux}`). -/
noncomputable def blendedDensityFluxX (ρ₀ : ℝ) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX : SubLFX N) (αK : ℝ) (U : NodalField N) (r : Fin (N + 2)) (j : Fin (N + 1)) : ℝ :=
  (1 - αK) * consSubcellFluxRhoX ρ₀ N tr U r j + αK * lowSubcellFluxRhoX ρ₀ N tr lfSubX U r j
theorem blendedDensityFluxX_def (ρ₀ : ℝ) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX : SubLFX N) (αK : ℝ) (U : NodalField N) (r : Fin (N + 2)) (j : Fin (N + 1)) :
    blendedDensityFluxX ρ₀ N tr lfSubX αK U r j =
      (1 - αK) * consSubcellFluxRhoX ρ₀ N tr U r j +
        αK * lowSubcellFluxRhoX ρ₀ N tr lfSubX U r j := rfl

/-- Globally blended `y`-direction subcell density flux (`\eqref{eq:SC-blended-density-flux}`). -/
noncomputable def blendedDensityFluxY (ρ₀ : ℝ) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY : SubLFY N) (αK : ℝ) (U : NodalField N) (i : Fin (N + 1)) (r : Fin (N + 2)) : ℝ :=
  (1 - αK) * consSubcellFluxRhoY ρ₀ N tr U i r + αK * lowSubcellFluxRhoY ρ₀ N tr lfSubY U i r
theorem blendedDensityFluxY_def (ρ₀ : ℝ) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY : SubLFY N) (αK : ℝ) (U : NodalField N) (i : Fin (N + 1)) (r : Fin (N + 2)) :
    blendedDensityFluxY ρ₀ N tr lfSubY αK U i r =
      (1 - αK) * consSubcellFluxRhoY ρ₀ N tr U i r +
        αK * lowSubcellFluxRhoY ρ₀ N tr lfSubY U i r := rfl

/-- Globally blended nodal density residual (`\eqref{eq:SC-blended-nodal-density}`). -/
noncomputable def blendedDensityResidual (ρ₀ : ℝ) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (lfSubX : SubLFX N) (lfSubY : SubLFY N) (αK : ℝ)
    (U : NodalField N) (i j : Fin (N + 1)) : ℝ :=
  (1 - αK) * gcdgHighDensityResidual ρ₀ K N tr U i j +
    αK * gcfvLowDensityResidual ρ₀ K N tr lfSubX lfSubY U i j
theorem blendedDensityResidual_def (ρ₀ : ℝ) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (lfSubX : SubLFX N) (lfSubY : SubLFY N) (αK : ℝ)
    (U : NodalField N) (i j : Fin (N + 1)) :
    blendedDensityResidual ρ₀ K N tr lfSubX lfSubY αK U i j =
      (1 - αK) * gcdgHighDensityResidual ρ₀ K N tr U i j +
        αK * gcfvLowDensityResidual ρ₀ K N tr lfSubX lfSubY U i j := rfl

/-- **Boundary flux invariance under global blending** at all four element faces (`0`, `last`). -/
theorem blended_boundary_flux_eq (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX : SubLFX N) (lfSubY : SubLFY N) (αK : ℝ) (U : NodalField N) (i j : Fin (N + 1)) :
    let e1 := cartesianBasisVec1; let e2 := cartesianBasisVec2
    blendedYFluxX C N tr lfSubX αK U 0 j = gcfvYFlux C (tr.lfLeft j) (tr.uLeft j) (U 0 j) e1 ∧
    blendedYFluxX C N tr lfSubX αK U (Fin.last (N + 1)) j =
      gcfvYFlux C (tr.lfRight j) (U (Fin.last N) j) (tr.uRight j) e1 ∧
    blendedYFluxY C N tr lfSubY αK U i 0 = gcfvYFlux C (tr.lfBottom i) (tr.uBottom i) (U i 0) e2 ∧
    blendedYFluxY C N tr lfSubY αK U i (Fin.last (N + 1)) =
      gcfvYFlux C (tr.lfTop i) (U i (Fin.last N)) (tr.uTop i) e2 ∧
    blendedDensityFluxX C.ρ₀ N tr lfSubX αK U 0 j =
      gcfvDensityFlux C.ρ₀ (tr.lfLeft j) (tr.uLeft j) (U 0 j) e1 ∧
    blendedDensityFluxX C.ρ₀ N tr lfSubX αK U (Fin.last (N + 1)) j =
      gcfvDensityFlux C.ρ₀ (tr.lfRight j) (U (Fin.last N) j) (tr.uRight j) e1 ∧
    blendedDensityFluxY C.ρ₀ N tr lfSubY αK U i 0 =
      gcfvDensityFlux C.ρ₀ (tr.lfBottom i) (tr.uBottom i) (U i 0) e2 ∧
    blendedDensityFluxY C.ρ₀ N tr lfSubY αK U i (Fin.last (N + 1)) =
      gcfvDensityFlux C.ρ₀ (tr.lfTop i) (U i (Fin.last N)) (tr.uTop i) e2 := by
  rcases low_high_boundary_flux_eq C N tr lfSubX lfSubY U i j with
    ⟨⟨hXL0, hXH0⟩, ⟨hXLN, hXHN⟩, ⟨hYL0, hYH0⟩, ⟨hYLN, hYHN⟩,
      ⟨hrXL0, hrXH0⟩, ⟨hrXLN, hrXHN⟩, ⟨hrYL0, hrYH0⟩, ⟨hrYLN, hrYHN⟩⟩
  have hcb : ∀ V : ConsBlock, (1 - αK) • V + αK • V = V := fun V ↦ by
    rw [← add_smul, sub_add_cancel, one_smul]
  exact ⟨by rw [blendedYFluxX_def, hXH0, hXL0, hcb], by rw [blendedYFluxX_def, hXHN, hXLN, hcb],
    by rw [blendedYFluxY_def, hYH0, hYL0, hcb], by rw [blendedYFluxY_def, hYHN, hYLN, hcb],
    by rw [blendedDensityFluxX_def, hrXH0, hrXL0]; ring,
    by rw [blendedDensityFluxX_def, hrXHN, hrXLN]; ring,
    by rw [blendedDensityFluxY_def, hrYH0, hrYL0]; ring,
    by rw [blendedDensityFluxY_def, hrYHN, hrYLN]; ring⟩

/-- Conservative subcell flux-difference representation of `(blendedSubcellSpatialOp ...).Y`. -/
theorem blendedSubcellSpatialOp_Y_eq (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (lfSubX : SubLFX N) (lfSubY : SubLFY N) (αK : ℝ)
    (U : NodalField N) (i j : Fin (N + 1)) :
    (blendedSubcellSpatialOp C K N tr lfSubX lfSubY αK U i j).Y =
      -(K.lambdaX / gllRefWeights N i) •
          (blendedYFluxX C N tr lfSubX αK U (Fin.succ i) j -
            blendedYFluxX C N tr lfSubX αK U (Fin.castSucc i) j) -
        (K.lambdaY / gllRefWeights N j) •
          (blendedYFluxY C N tr lfSubY αK U i (Fin.succ j) -
            blendedYFluxY C N tr lfSubY αK U i (Fin.castSucc j)) ∧
    (blendedSubcellRHS C K N tr lfSubX lfSubY αK U i j).Y =
      (blendedSubcellSpatialOp C K N tr lfSubX lfSubY αK U i j).Y := by
  refine ⟨?_, by rw [blendedSubcellRHS_def, ReducedGPRState.add_Y, GPRClosure.sourceU_Y, add_zero]⟩
  rw [blendedSubcellSpatialOp_def, gcdgSubcellSpatialOp_def, gcfvLowSubcellSpatialOp_def,
    blendedYFluxX_def, blendedYFluxX_def, blendedYFluxY_def, blendedYFluxY_def]
  ext <;> simp <;> ring

/-- Subcell flux-difference representation of `blendedDensityResidual`
(`\eqref{eq:SC-blended-nodal-density}`). -/
theorem blendedDensityResidual_eq_flux_diff (ρ₀ : ℝ) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (lfSubX : SubLFX N) (lfSubY : SubLFY N) (αK : ℝ)
    (U : NodalField N) (i j : Fin (N + 1)) :
    blendedDensityResidual ρ₀ K N tr lfSubX lfSubY αK U i j =
      -(K.lambdaX / gllRefWeights N i) *
          (blendedDensityFluxX ρ₀ N tr lfSubX αK U (Fin.succ i) j -
            blendedDensityFluxX ρ₀ N tr lfSubX αK U (Fin.castSucc i) j) -
        (K.lambdaY / gllRefWeights N j) *
          (blendedDensityFluxY ρ₀ N tr lfSubY αK U i (Fin.succ j) -
            blendedDensityFluxY ρ₀ N tr lfSubY αK U i (Fin.castSucc j)) := by
  rw [blendedDensityResidual_def, gcdgHighDensityResidual_def, gcfvLowDensityResidual_def,
    blendedDensityFluxX_def, blendedDensityFluxX_def, blendedDensityFluxY_def,
    blendedDensityFluxY_def]; ring

/-- Total outward boundary conservative `Y`-flux of Cartesian element `K`. -/
noncomputable def elementOutwardYFlux (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (U : NodalField N) : ConsBlock :=
  ∑ s : RectFace2D, K.faceJac s • ∑ q : Fin (N + 1), gllRefWeights N q •
    gcfvYFlux C (tr.faceLF s q) (nodalFaceTrace U s q) (tr.extState s q) s.outwardNormal
theorem elementOutwardYFlux_def (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (U : NodalField N) : elementOutwardYFlux C K N tr U =
      ∑ s : RectFace2D, K.faceJac s • ∑ q : Fin (N + 1), gllRefWeights N q •
        gcfvYFlux C (tr.faceLF s q) (nodalFaceTrace U s q) (tr.extState s q) s.outwardNormal := rfl

private theorem fin_sum_succ_sub_castSucc_module {E : Type*} [AddCommGroup E] (n : ℕ)
    (g : Fin (n + 1) → E) :
    (∑ i : Fin n, (g (Fin.succ i) - g (Fin.castSucc i))) = g (Fin.last n) - g 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun i : Fin (m + 1) ↦ g (Fin.castSucc i))
    simp_rw [show ∀ i : Fin m, Fin.castSucc (Fin.succ i) = Fin.succ (Fin.castSucc i) from
      fun _ ↦ by ext; simp] at hprev
    rw [Fin.castSucc_zero] at hprev
    rw [hprev, show Fin.succ (Fin.last m) = Fin.last (m + 1) by ext; simp]; abel

private theorem subcellConsFlux_element_Y_balance {C : GPRClosure} {K : CartesianElement2D}
    (hhx : K.hx ≠ 0) (hhy : K.hy ≠ 0) {N : ℕ} (hN : 1 ≤ N) (tr : ElementFaceTraces N)
    (U : NodalField N) (Fx : Fin (N + 2) → Fin (N + 1) → ConsBlock)
    (Fy : Fin (N + 1) → Fin (N + 2) → ConsBlock)
    (hFx0 : ∀ j, Fx 0 j = gcfvYFlux C (tr.lfLeft j) (tr.uLeft j) (U 0 j) cartesianBasisVec1)
    (hFxN : ∀ j, Fx (Fin.last (N + 1)) j =
      gcfvYFlux C (tr.lfRight j) (U (Fin.last N) j) (tr.uRight j) cartesianBasisVec1)
    (hFy0 : ∀ i, Fy i 0 = gcfvYFlux C (tr.lfBottom i) (tr.uBottom i) (U i 0) cartesianBasisVec2)
    (hFyN : ∀ i, Fy i (Fin.last (N + 1)) =
      gcfvYFlux C (tr.lfTop i) (U i (Fin.last N)) (tr.uTop i) cartesianBasisVec2) :
    (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), K.subcellMass N i j •
        (-(K.lambdaX / gllRefWeights N i) • (Fx (Fin.succ i) j - Fx (Fin.castSucc i) j) -
          (K.lambdaY / gllRefWeights N j) • (Fy i (Fin.succ j) - Fy i (Fin.castSucc j)))) =
      -elementOutwardYFlux C K N tr U := by
  have h1d : ∀ (lam fJ : ℝ) (F : Fin (N + 2) → Fin (N + 1) → ConsBlock), K.jac * lam = fJ →
      (∑ p : Fin (N + 1), ∑ q : Fin (N + 1), (K.jac * gllRefWeights N p * gllRefWeights N q) •
        ((lam / gllRefWeights N p) • (F (Fin.succ p) q - F (Fin.castSucc p) q))) =
      fJ • ∑ q : Fin (N + 1), gllRefWeights N q • (F (Fin.last (N + 1)) q - F 0 q) := by
    intro lam fJ F hJ
    have hpt : ∀ p q : Fin (N + 1), (K.jac * gllRefWeights N p * gllRefWeights N q) •
        ((lam / gllRefWeights N p) • (F (Fin.succ p) q - F (Fin.castSucc p) q)) =
        (fJ * gllRefWeights N q) • (F (Fin.succ p) q - F (Fin.castSucc p) q) := fun p q ↦ by
      rw [smul_smul, ← hJ]; have hω := (gllRefWeights_pos hN p).ne'; congr 1; field_simp [hω]
    simp_rw [hpt]; rw [Finset.sum_comm, Finset.smul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp_rw [← mul_smul, ← Finset.smul_sum, fin_sum_succ_sub_castSucc_module (N + 1) (F · q)]
  have hx := h1d K.lambdaX K.faceJacX Fx (K.jac_mul_lambdaX hhx)
  have hy := h1d K.lambdaY K.faceJacY (fun r i ↦ Fy i r) (K.jac_mul_lambdaY hhy)
  have hsplit : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), K.subcellMass N i j •
        (-(K.lambdaX / gllRefWeights N i) • (Fx (Fin.succ i) j - Fx (Fin.castSucc i) j) -
          (K.lambdaY / gllRefWeights N j) • (Fy i (Fin.succ j) - Fy i (Fin.castSucc j)))) =
      -((∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (K.jac * gllRefWeights N i * gllRefWeights N j) •
          ((K.lambdaX / gllRefWeights N i) • (Fx (Fin.succ i) j - Fx (Fin.castSucc i) j))) +
        (∑ j : Fin (N + 1), ∑ i : Fin (N + 1), (K.jac * gllRefWeights N j * gllRefWeights N i) •
          ((K.lambdaY / gllRefWeights N j) • (Fy i (Fin.succ j) - Fy i (Fin.castSucc j))))) := by
    rw [Finset.sum_comm (f := fun j i ↦ (K.jac * gllRefWeights N j * gllRefWeights N i) •
      ((K.lambdaY / gllRefWeights N j) • (Fy i (Fin.succ j) - Fy i (Fin.castSucc j))))]
    simp_rw [CartesianElement2D.subcellMass_def, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ext <;> simp <;> ring
  rw [hsplit, hx, hy, elementOutwardYFlux_def,
    show (Finset.univ : Finset RectFace2D) = {.left, .right, .bottom, .top} from rfl]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton, CartesianElement2D.faceJac_def,
    RectFace2D.outwardNormal_def, nodalFaceTrace_def, ElementFaceTraces.extState_def,
    ElementFaceTraces.faceLF_def, hFx0, hFxN, hFy0, hFyN, gcfvYFlux_neg_normal_eq, smul_neg,
    Finset.sum_neg_distrib, smul_sub, Finset.sum_sub_distrib]
  abel

/-- **Single-element conservative `Y`-balance under global subcell blending**. -/
theorem blendedSubcellRHS_element_Y_balance (C : GPRClosure) {K : CartesianElement2D}
    (hhx : K.hx ≠ 0) (hhy : K.hy ≠ 0) {N : ℕ} (hN : 1 ≤ N) (tr : ElementFaceTraces N)
    (lfSubX : SubLFX N) (lfSubY : SubLFY N) (αK : ℝ) (U : NodalField N) :
    (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        K.subcellMass N i j • (blendedSubcellRHS C K N tr lfSubX lfSubY αK U i j).Y) =
      -elementOutwardYFlux C K N tr U := by
  simp_rw [fun i j ↦ (blendedSubcellSpatialOp_Y_eq C K N tr lfSubX lfSubY αK U i j).2,
    fun i j ↦ (blendedSubcellSpatialOp_Y_eq C K N tr lfSubX lfSubY αK U i j).1]
  exact subcellConsFlux_element_Y_balance hhx hhy hN tr U
    (blendedYFluxX C N tr lfSubX αK U) (blendedYFluxY C N tr lfSubY αK U)
    (fun q ↦ (blended_boundary_flux_eq C N tr lfSubX lfSubY αK U 0 q).1)
    (fun q ↦ (blended_boundary_flux_eq C N tr lfSubX lfSubY αK U 0 q).2.1)
    (fun p ↦ (blended_boundary_flux_eq C N tr lfSubX lfSubY αK U p 0).2.2.1)
    (fun p ↦ (blended_boundary_flux_eq C N tr lfSubX lfSubY αK U p 0).2.2.2.1)

/-- Global outward `DG` boundary conservative `Y`-flux
`\mathcal{F}_{\partial\Omega,Y}^{\mathrm{DG}}`. -/
noncomputable def dgBoundaryYFlux {κ : Type*} [DecidableEq κ] (C : GPRClosure)
    (M : CartesianDGMesh κ) (N : ℕ) (tr : κ → ElementFaceTraces N) (U : κ → NodalField N) :
    ConsBlock :=
  ∑ f ∈ M.bdryFaces, ∑ q : Fin (N + 1), ((M.elem f.1).faceJac f.2 * gllRefWeights N q) •
    gcfvYFlux C ((tr f.1).faceLF f.2 q) (nodalFaceTrace (U f.1) f.2 q)
      ((tr f.1).extState f.2 q) f.2.outwardNormal

/-- Definitional equation for `dgBoundaryYFlux`. -/
theorem dgBoundaryYFlux_def {κ : Type*} [DecidableEq κ] (C : GPRClosure)
    (M : CartesianDGMesh κ) (N : ℕ) (tr : κ → ElementFaceTraces N) (U : κ → NodalField N) :
    dgBoundaryYFlux C M N tr U =
      ∑ f ∈ M.bdryFaces, ∑ q : Fin (N + 1), ((M.elem f.1).faceJac f.2 * gllRefWeights N q) •
        gcfvYFlux C ((tr f.1).faceLF f.2 q) (nodalFaceTrace (U f.1) f.2 q)
          ((tr f.1).extState f.2 q) f.2.outwardNormal := rfl

private theorem sum_involution_neg_eq_zero_real_module {α E : Type*} [AddCommGroup E]
    [Module ℝ E] (s : Finset α) (flip : α → α) (g : α → E) (hmem : ∀ x ∈ s, flip x ∈ s)
    (hinv : ∀ x ∈ s, flip (flip x) = x) (hodd : ∀ x ∈ s, g (flip x) = -g x) :
    (∑ x ∈ s, g x) = 0 := by
  have hbij : (∑ x ∈ s, g (flip x)) = ∑ x ∈ s, g x := Finset.sum_nbij flip hmem
    (fun x hx y hy hxy ↦ by have hx' := congrArg flip hxy; rwa [hinv x hx, hinv y hy] at hx')
    (fun y hy ↦ ⟨flip y, hmem y hy, hinv y hy⟩) (fun _ _ ↦ rfl)
  have hneg : (∑ x ∈ s, g (flip x)) = -∑ x ∈ s, g x := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl hodd
  have h2 : (2 : ℝ) • (∑ x ∈ s, g x) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (hbij.symm.trans hneg)
  simpa using congrArg (fun x : E ↦ (1 / 2 : ℝ) • x) h2

/-- Summing `elementOutwardYFlux` over a `CartesianDGMesh` cancels conforming interior faces. -/
theorem sum_elementOutwardYFlux_eq_dgBoundaryYFlux {κ : Type*} [DecidableEq κ] (C : GPRClosure)
    (M : CartesianDGMesh κ) (N : ℕ) (tr : κ → ElementFaceTraces N) (U : κ → NodalField N)
    (hconf : IsConformingDGTrace M N tr U) :
    (∑ K ∈ M.elems, elementOutwardYFlux C (M.elem K) N (tr K) (U K)) =
      dgBoundaryYFlux C M N tr U := by
  let g : κ × RectFace2D → ConsBlock := fun f ↦
    ∑ q : Fin (N + 1), ((M.elem f.1).faceJac f.2 * gllRefWeights N q) •
      gcfvYFlux C ((tr f.1).faceLF f.2 q) (nodalFaceTrace (U f.1) f.2 q)
        ((tr f.1).extState f.2 q) f.2.outwardNormal
  have helem : (∑ K ∈ M.elems, elementOutwardYFlux C (M.elem K) N (tr K) (U K)) =
      ∑ f ∈ M.elems ×ˢ (Finset.univ : Finset RectFace2D), g f := by
    rw [Finset.sum_product]; refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [elementOutwardYFlux_def]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp [g]; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by rw [smul_smul]
  have hint_zero : (∑ f ∈ M.intFaces, g f) = 0 := by
    refine sum_involution_neg_eq_zero_real_module M.intFaces M.flip g M.flip_mem
      M.flip_involutive ?_
    intro f hf; dsimp [g]; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hc1 := hconf f hf q; have hc2 := hconf (M.flip f) (M.flip_mem f hf) q
    rw [M.flip_involutive f hf] at hc2
    rw [M.flip_faceJac f hf, M.flip_normal f hf, hc1.2, hc2.1, hc1.1,
      gcfvYFlux_neg_normal_eq, smul_neg]
  rw [helem, M.faces_partition, Finset.sum_union M.disjoint_int_bdry, hint_zero, zero_add,
    dgBoundaryYFlux_def]

/-- **Global conservative `Y`-balance under global subcell blending**: summing `(blendedSubcellRHS
...).Y` weighted by nodal subcell masses over any conforming `CartesianDGMesh` telescopes across
interior twin faces to `-dgBoundaryYFlux` (and vanishes identically on periodic meshes with
`bdryFaces = ∅`). -/
theorem blendedSubcellRHS_global_Y_balance {κ : Type*} [DecidableEq κ] (C : GPRClosure)
    (M : CartesianDGMesh κ) {N : ℕ} (hN : 1 ≤ N) (tr : κ → ElementFaceTraces N)
    (lfSubX : κ → SubLFX N) (lfSubY : κ → SubLFY N) (αK : κ → ℝ) (U : κ → NodalField N)
    (hconf : IsConformingDGTrace M N tr U) :
    (∑ K ∈ M.elems, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (M.elem K).subcellMass N i j •
          (blendedSubcellRHS C (M.elem K) N (tr K) (lfSubX K) (lfSubY K) (αK K)
            (U K) i j).Y) = -dgBoundaryYFlux C M N tr U ∧
    (M.bdryFaces = ∅ →
      (∑ K ∈ M.elems, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (M.elem K).subcellMass N i j •
          (blendedSubcellRHS C (M.elem K) N (tr K) (lfSubX K) (lfSubY K) (αK K)
            (U K) i j).Y) = 0) := by
  have hsum : (∑ K ∈ M.elems, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (M.elem K).subcellMass N i j •
          (blendedSubcellRHS C (M.elem K) N (tr K) (lfSubX K) (lfSubY K) (αK K) (U K) i j).Y) =
      -dgBoundaryYFlux C M N tr U := by
    rw [Finset.sum_congr rfl fun K hK ↦ blendedSubcellRHS_element_Y_balance C
        (M.hx_ne_zero K hK) (M.hy_ne_zero K hK) hN (tr K) (lfSubX K) (lfSubY K) (αK K) (U K),
      Finset.sum_neg_distrib, sum_elementOutwardYFlux_eq_dgBoundaryYFlux C M N tr U hconf]
  exact ⟨hsum, fun hper ↦ by rw [hsum, dgBoundaryYFlux_def, hper, Finset.sum_empty, neg_zero]⟩

/-- Blended cofactor contraction (`\eqref{eq:SC-endpoint-companion-identities}`). -/
theorem blendedSubcellSpatialOp_A_contraction {C : GPRClosure} (hρ₀ : C.ρ₀ ≠ 0)
    (K : CartesianElement2D) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX : SubLFX N) (lfSubY : SubLFY N) (αK : ℝ) (U : NodalField N)
    (i j : Fin (N + 1)) (hdet : (U i j).A.det ≠ 0) :
    C.ρ₀ * frobeniusInner (U i j).A.cofactor
        (blendedSubcellSpatialOp C K N tr lfSubX lfSubY αK U i j).A =
      blendedDensityResidual C.ρ₀ K N tr lfSubX lfSubY αK U i j := by
  have hH := gcdgSubcellSpatialOp_A_contraction hρ₀ K N tr U i j hdet
  have hL := gcfvLowSubcellSpatialOp_A_contraction C K tr lfSubX lfSubY U i j hdet
  rw [blendedSubcellSpatialOp_def, ReducedGPRState.add_A, ReducedGPRState.smul_A,
    ReducedGPRState.smul_A, frobeniusInner_add_right, frobeniusInner_smul_right,
    frobeniusInner_smul_right, blendedDensityResidual_def]
  linear_combination (1 - αK) * hH + αK * hL

/-- **Geometric-compatible companion law under global subcell blending**: establishes endpoint
recovery (`\alpha_K = 0` recovers
unlimited `GC-DG` and `\alpha_K = 1` recovers low-order subcell `GC-FV`), cofactor contractions,
nodal density companion dynamics, global `CartesianDGMesh` mass and conservative `Y` balances
(including periodic zero-drift / zero-residual laws), single-element conservative `Y` balance,
and source-free constant-state preservation. -/
theorem thm_SC_companion_blending {C : GPRClosure} (K : CartesianElement2D) {N : ℕ}
    (hN : 1 ≤ N) (hρ₀ : C.ρ₀ ≠ 0) (hiso : IsIsochoricSource C.sourceA) :
    (∀ (tr : ElementFaceTraces N) (lfSubX : SubLFX N) (lfSubY : SubLFY N)
        (U : NodalField N) (i j : Fin (N + 1)),
      blendedSubcellSpatialOp C K N tr lfSubX lfSubY 0 U i j = gcdgSubcellSpatialOp C K N tr U i j ∧
      blendedSubcellRHS C K N tr lfSubX lfSubY 0 U i j = gcdgSubcellRHS C K N tr U i j ∧
      ((U i j).A.det ≠ 0 →
        blendedSubcellRHS C K N tr lfSubX lfSubY 0 U i j = gcdgRHS C K N tr U i j) ∧
      blendedSubcellSpatialOp C K N tr lfSubX lfSubY 1 U i j =
        gcfvLowSubcellSpatialOp C K N tr lfSubX lfSubY U i j ∧
      blendedSubcellRHS C K N tr lfSubX lfSubY 1 U i j =
        gcfvLowSubcellRHS C K N tr lfSubX lfSubY U i j) ∧
    (∀ (tr : ElementFaceTraces N) (lfSubX : SubLFX N) (lfSubY : SubLFY N) (αK : ℝ)
        (U : NodalField N) (i j : Fin (N + 1)), (U i j).A.det ≠ 0 →
      C.ρ₀ * frobeniusInner (U i j).A.cofactor (gcdgSubcellSpatialOp C K N tr U i j).A =
        gcdgHighDensityResidual C.ρ₀ K N tr U i j ∧
      C.ρ₀ * frobeniusInner (U i j).A.cofactor
          (gcfvLowSubcellSpatialOp C K N tr lfSubX lfSubY U i j).A =
        gcfvLowDensityResidual C.ρ₀ K N tr lfSubX lfSubY U i j ∧
      C.ρ₀ * frobeniusInner (U i j).A.cofactor
          (blendedSubcellSpatialOp C K N tr lfSubX lfSubY αK U i j).A =
        blendedDensityResidual C.ρ₀ K N tr lfSubX lfSubY αK U i j) ∧
    (∀ (tr : ℝ → ElementFaceTraces N) (lfSubX : ℝ → SubLFX N) (lfSubY : ℝ → SubLFY N)
        (αK : ℝ → ℝ) (U : ℝ → NodalField N) {t : ℝ} (i j : Fin (N + 1)),
      (U t i j).A.det ≠ 0 →
      (∀ r s : Fin 3, HasDerivAt (fun τ ↦ (U τ i j).A r s)
        ((blendedSubcellRHS C K N (tr t) (lfSubX t) (lfSubY t) (αK t) (U t) i j).A r s) t) →
      HasDerivAt (fun τ ↦ recoveredDensity C.ρ₀ (U τ i j))
        ((1 - αK t) * gcdgHighDensityResidual C.ρ₀ K N (tr t) (U t) i j +
          αK t * gcfvLowDensityResidual C.ρ₀ K N (tr t) (lfSubX t) (lfSubY t) (U t) i j) t ∧
      (1 - αK t) * gcdgHighDensityResidual C.ρ₀ K N (tr t) (U t) i j +
          αK t * gcfvLowDensityResidual C.ρ₀ K N (tr t) (lfSubX t) (lfSubY t) (U t) i j =
        -(K.lambdaX / gllRefWeights N i) *
            (blendedDensityFluxX C.ρ₀ N (tr t) (lfSubX t) (αK t) (U t) (Fin.succ i) j -
              blendedDensityFluxX C.ρ₀ N (tr t) (lfSubX t) (αK t) (U t) (Fin.castSucc i) j) -
          (K.lambdaY / gllRefWeights N j) *
            (blendedDensityFluxY C.ρ₀ N (tr t) (lfSubY t) (αK t) (U t) i (Fin.succ j) -
              blendedDensityFluxY C.ρ₀ N (tr t) (lfSubY t) (αK t) (U t) i (Fin.castSucc j))) ∧
    (∀ {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ) (tr : ℝ → κ → ElementFaceTraces N)
        (lfSubX : ℝ → κ → SubLFX N) (lfSubY : ℝ → κ → SubLFY N) (αK : ℝ → κ → ℝ)
        (U : ℝ → κ → NodalField N) {t : ℝ},
      IsConformingDGTrace M N (tr t) (U t) →
      (∀ K' ∈ M.elems, ∀ i j : Fin (N + 1), (U t K' i j).A.det ≠ 0) →
      (∀ K' ∈ M.elems, ∀ i j : Fin (N + 1), ∀ r s : Fin 3, HasDerivAt (fun τ ↦ (U τ K' i j).A r s)
        ((blendedSubcellRHS C (M.elem K') N (tr t K') (lfSubX t K') (lfSubY t K') (αK t K')
          (U t K') i j).A r s) t) →
      deriv (fun τ ↦ dgGlobalMass C.ρ₀ M N (U τ)) t + dgBoundaryMassFlux C.ρ₀ M N (tr t) (U t) =
        0 ∧
      (M.bdryFaces = ∅ → deriv (fun τ ↦ dgGlobalMass C.ρ₀ M N (U τ)) t = 0) ∧
      (∑ K' ∈ M.elems, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
          (M.elem K').subcellMass N i j •
            (blendedSubcellRHS C (M.elem K') N (tr t K') (lfSubX t K') (lfSubY t K') (αK t K')
              (U t K') i j).Y) = -dgBoundaryYFlux C M N (tr t) (U t) ∧
      (M.bdryFaces = ∅ →
        (∑ K' ∈ M.elems, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
          (M.elem K').subcellMass N i j •
            (blendedSubcellRHS C (M.elem K') N (tr t K') (lfSubX t K') (lfSubY t K') (αK t K')
              (U t K') i j).Y) = 0)) ∧
    (K.hx ≠ 0 → K.hy ≠ 0 → ∀ (tr : ElementFaceTraces N) (lfSubX : SubLFX N) (lfSubY : SubLFY N)
        (αK : ℝ) (U : NodalField N),
      (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
          K.subcellMass N i j • (blendedSubcellRHS C K N tr lfSubX lfSubY αK U i j).Y) =
        -elementOutwardYFlux C K N tr U) ∧
    (∀ (tr : ElementFaceTraces N) (lfSubX : SubLFX N) (lfSubY : SubLFY N) (αK : ℝ)
        (U : NodalField N) (U₀ : ReducedGPRState),
      U₀.A.det ≠ 0 → (∀ p q, U p q = U₀) → (∀ q, tr.uLeft q = U₀) → (∀ q, tr.uRight q = U₀) →
      (∀ p, tr.uBottom p = U₀) → (∀ p, tr.uTop p = U₀) → C.sourceU U₀ = 0 →
      ∀ i j : Fin (N + 1), blendedSubcellRHS C K N tr lfSubX lfSubY αK U i j = 0) := by
  have hnodal : ∀ (K' : CartesianElement2D) (tr : ℝ → ElementFaceTraces N)
      (lfSubX : ℝ → SubLFX N) (lfSubY : ℝ → SubLFY N) (αK : ℝ → ℝ) (U : ℝ → NodalField N)
      {t : ℝ} (i j : Fin (N + 1)), (U t i j).A.det ≠ 0 →
      (∀ r s : Fin 3, HasDerivAt (fun τ ↦ (U τ i j).A r s)
        ((blendedSubcellRHS C K' N (tr t) (lfSubX t) (lfSubY t) (αK t) (U t) i j).A r s) t) →
      HasDerivAt (fun τ ↦ recoveredDensity C.ρ₀ (U τ i j))
        (blendedDensityResidual C.ρ₀ K' N (tr t) (lfSubX t) (lfSubY t) (αK t) (U t) i j) t := by
    intro K' tr lfSubX lfSubY αK U t i j hdet hA
    have hrhs : C.ρ₀ * frobeniusInner (U t i j).A.cofactor
        (blendedSubcellRHS C K' N (tr t) (lfSubX t) (lfSubY t) (αK t) (U t) i j).A =
        blendedDensityResidual C.ρ₀ K' N (tr t) (lfSubX t) (lfSubY t) (αK t) (U t) i j := by
      rw [blendedSubcellRHS_def, ReducedGPRState.add_A, GPRClosure.sourceU_A,
        frobeniusInner_add_right, hiso (U t i j), add_zero]
      exact blendedSubcellSpatialOp_A_contraction hρ₀ K' N (tr t) (lfSubX t) (lfSubY t) (αK t)
        (U t) i j hdet
    have hmul := (hasDerivAt_det hA).const_mul C.ρ₀; rwa [hrhs] at hmul
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro tr lfSubX lfSubY U i j
    have h0sp : blendedSubcellSpatialOp C K N tr lfSubX lfSubY 0 U i j =
        gcdgSubcellSpatialOp C K N tr U i j := by simp [blendedSubcellSpatialOp_def]
    have h0rhs : blendedSubcellRHS C K N tr lfSubX lfSubY 0 U i j =
        gcdgSubcellRHS C K N tr U i j := by rw [blendedSubcellRHS_def, h0sp, gcdgSubcellRHS_def]
    have h1sp : blendedSubcellSpatialOp C K N tr lfSubX lfSubY 1 U i j =
        gcfvLowSubcellSpatialOp C K N tr lfSubX lfSubY U i j := by
      simp [blendedSubcellSpatialOp_def]
    exact ⟨h0sp, h0rhs, fun hdet ↦ by
        rw [h0rhs, ((thm_GC_DG_subcell_equivalence K hN hρ₀).1 tr U i j hdet).2],
      h1sp, by rw [blendedSubcellRHS_def, h1sp, gcfvLowSubcellRHS_def]⟩
  · intro tr lfSubX lfSubY αK U i j hdet
    exact ⟨gcdgSubcellSpatialOp_A_contraction hρ₀ K N tr U i j hdet,
      gcfvLowSubcellSpatialOp_A_contraction C K tr lfSubX lfSubY U i j hdet,
      blendedSubcellSpatialOp_A_contraction hρ₀ K N tr lfSubX lfSubY αK U i j hdet⟩
  · intro tr lfSubX lfSubY αK U t i j hdet hA
    have hd := hnodal K tr lfSubX lfSubY αK U i j hdet hA
    rw [blendedDensityResidual_def] at hd
    exact ⟨hd, (blendedDensityResidual_def C.ρ₀ K N (tr t) (lfSubX t) (lfSubY t) (αK t)
      (U t) i j).symm.trans (blendedDensityResidual_eq_flux_diff C.ρ₀ K N (tr t) (lfSubX t)
        (lfSubY t) (αK t) (U t) i j)⟩
  · intro κ _ M tr lfSubX lfSubY αK U t hconf hdet hA
    have hres := dgGlobalMass_hasDerivAt_of_element_balance C.ρ₀ M N tr U
      (fun K' i j ↦ blendedDensityResidual C.ρ₀ (M.elem K') N (tr t K') (lfSubX t K')
        (lfSubY t K') (αK t K') (U t K') i j) hconf
      (fun K' hK' i j ↦ hnodal (M.elem K') (fun τ ↦ tr τ K') (fun τ ↦ lfSubX τ K')
        (fun τ ↦ lfSubY τ K') (fun τ ↦ αK τ K') (fun τ ↦ U τ K') i j
        (hdet K' hK' i j) (hA K' hK' i j))
      (fun K' hK' ↦ by
        simp_rw [blendedDensityResidual_eq_flux_diff]
        exact subcellDensityResidual_element_mass_balance C.ρ₀ (M.hx_ne_zero K' hK')
          (M.hy_ne_zero K' hK') hN (tr t K') (U t K')
          (blendedDensityFluxX C.ρ₀ N (tr t K') (lfSubX t K') (αK t K') (U t K'))
          (blendedDensityFluxY C.ρ₀ N (tr t K') (lfSubY t K') (αK t K') (U t K'))
          (fun q ↦ (blended_boundary_flux_eq C N (tr t K') (lfSubX t K') (lfSubY t K')
            (αK t K') (U t K') 0 q).2.2.2.2.1)
          (fun q ↦ (blended_boundary_flux_eq C N (tr t K') (lfSubX t K') (lfSubY t K')
            (αK t K') (U t K') 0 q).2.2.2.2.2.1)
          (fun p ↦ (blended_boundary_flux_eq C N (tr t K') (lfSubX t K') (lfSubY t K')
            (αK t K') (U t K') p 0).2.2.2.2.2.2.1)
          (fun p ↦ (blended_boundary_flux_eq C N (tr t K') (lfSubX t K') (lfSubY t K')
            (αK t K') (U t K') p 0).2.2.2.2.2.2.2))
    have hY := blendedSubcellRHS_global_Y_balance C M hN (tr t) (lfSubX t) (lfSubY t) (αK t)
      (U t) hconf
    exact ⟨hres.2.1, hres.2.2, hY.1, hY.2⟩
  · intro hhx hhy tr lfSubX lfSubY αK U
    exact blendedSubcellRHS_element_Y_balance C hhx hhy hN tr lfSubX lfSubY αK U
  · intro tr lfSubX lfSubY αK U U₀ hdet hU hL hR hB hT hsrc i j
    rw [blendedSubcellRHS_eq_convex_comb,
      gcdgSubcellRHS_const K hN hρ₀ tr U U₀ hdet hU hL hR hB hT hsrc i j,
      gcfvLowSubcellRHS_const C K tr lfSubX lfSubY U U₀ hU hL hR hB hT hsrc i j,
      smul_zero, smul_zero, add_zero]

/-- **Indicator–blending integration theorem**: on any `CartesianDGMesh`, the polynomial-degree-
dependent subcell indicator `meshElementIndicator` takes values in `[0, 1]` and vanishes on
constant patches (`patchDirX M K`, `patchDirY M K`), making `blendedSubcellRHS` recover the
strong-form `gcdgRHS` operator automatically. -/
theorem blended_degreeDependentIndicator_const_recovery {κ : Type*} [DecidableEq κ] {C : GPRClosure}
    (M : CartesianDGMesh κ) (K : κ) {N : ℕ} (hN : 1 ≤ N) (hρ₀ : C.ρ₀ ≠ 0) (activeJ : Bool)
    {epsMach sZ cOE : ℝ} (heps : 0 < epsMach) (hs : 0 < sZ) (hcOE : 0 < cOE)
    (tr : ElementFaceTraces N) (lfSubX : SubLFX N) (lfSubY : SubLFY N)
    (U : κ → NodalField N) (U₀ : ReducedGPRState) (hdet : U₀.A.det ≠ 0)
    (hX : ∀ K' ∈ patchDirX M K, ∀ p q, U K' p q = U₀)
    (hY : ∀ K' ∈ patchDirY M K, ∀ p q, U K' p q = U₀) :
    (∀ V : κ → NodalField N, meshElementIndicator C M K N activeJ epsMach sZ cOE V ∈
      Set.Icc (0 : ℝ) 1) ∧
    let αK := meshElementIndicator C M K N activeJ epsMach sZ cOE U
    αK = 0 ∧ ∀ i j : Fin (N + 1),
      blendedSubcellRHS C (M.elem K) N tr lfSubX lfSubY αK (U K) i j =
        gcdgRHS C (M.elem K) N tr (U K) i j := by
  refine ⟨fun V ↦ meshElementIndicator_mem_Icc C M K hN activeJ epsMach sZ cOE V, ?_⟩
  have hvan := (constant_state_indicator_eq_zero C M K hN activeJ heps hs hcOE U U₀ hX hY).2.2.2.2
  refine ⟨hvan, fun i j ↦ ?_⟩
  rw [hvan, blendedSubcellRHS_def, blendedSubcellSpatialOp_def]
  simp only [sub_zero, one_smul, zero_smul, add_zero]
  rw [← gcdgSubcellRHS_def]
  have hUK : (U K i j).A.det ≠ 0 := by rw [hX K (mem_patchDirX_self M K) i j]; exact hdet
  exact ((thm_GC_DG_subcell_equivalence (M.elem K) hN hρ₀).1 tr (U K) i j hUK).2

end GlobalSubcellBlending

/-! ### 3. Local Interfacewise Subcell Blending (§5.3) -/

section LocalSubcellBlending

/-- Extension of internal interface weights `αInt : Fin N → ℝ` to `Fin (N + 2)` (`0` on `∂K`). -/
def extendSubcellWeight (N : ℕ) (αInt : Fin N → ℝ) (r : Fin (N + 2)) : ℝ :=
  if h0 : r = 0 then 0
  else if hlast : r = Fin.last (N + 1) then 0
  else αInt ⟨r.1 - 1, by
    have hr0 : r.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
    have hrN : r.1 ≠ N + 1 := fun h ↦ hlast (Fin.ext h)
    omega⟩
theorem extendSubcellWeight_def (N : ℕ) (αInt : Fin N → ℝ) (r : Fin (N + 2)) :
    extendSubcellWeight N αInt r =
      if h0 : r = 0 then 0
      else if hlast : r = Fin.last (N + 1) then 0
      else αInt ⟨r.1 - 1, by
        have hr0 : r.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
        have hrN : r.1 ≠ N + 1 := fun h ↦ hlast (Fin.ext h)
        omega⟩ := rfl
@[simp] theorem extendSubcellWeight_zero (N : ℕ) (αInt : Fin N → ℝ) :
    extendSubcellWeight N αInt 0 = 0 := by simp [extendSubcellWeight_def]
@[simp] theorem extendSubcellWeight_last (N : ℕ) (αInt : Fin N → ℝ) :
    extendSubcellWeight N αInt (Fin.last (N + 1)) = 0 := by
  have hne : (Fin.last (N + 1) : Fin (N + 2)) ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  simp [extendSubcellWeight_def, hne]
@[simp] theorem extendSubcellWeight_succ_castSucc {N : ℕ} (αInt : Fin N → ℝ) (m : Fin N) :
    extendSubcellWeight N αInt (Fin.succ (Fin.castSucc m)) = αInt m := by
  have hne0 : (Fin.succ (Fin.castSucc m) : Fin (N + 2)) ≠ 0 := Fin.succ_ne_zero _
  have hneN : (Fin.succ (Fin.castSucc m) : Fin (N + 2)) ≠ Fin.last (N + 1) := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  simp [extendSubcellWeight_def, hne0, hneN]
theorem extendSubcellWeight_castSucc_succ {N : ℕ} (αInt : Fin N → ℝ) (m : Fin N) :
    extendSubcellWeight N αInt (Fin.castSucc (Fin.succ m)) = αInt m := by
  rw [Fin.castSucc_succ, extendSubcellWeight_succ_castSucc]

/-- Locally blended `x`-direction right-interface (`i + 1/2`) distortion fluctuation
(`\eqref{eq:SC-local-A-blend}`). -/
noncomputable def localBlendedFluctAMinusX (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX αIntX : SubLFX N) (U : NodalField N) (i j : Fin (N + 1)) : Mat3 :=
  let α := extendSubcellWeight N (αIntX · j) (Fin.succ i)
  (1 - α) • projSubcellFluctAMinusX C N tr U i j + α • lowSubcellFluctAMinusX C N tr lfSubX U i j
theorem localBlendedFluctAMinusX_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX αIntX : SubLFX N) (U : NodalField N) (i j : Fin (N + 1)) :
    localBlendedFluctAMinusX C N tr lfSubX αIntX U i j =
      (1 - extendSubcellWeight N (αIntX · j) (Fin.succ i)) • projSubcellFluctAMinusX C N tr U i j +
        extendSubcellWeight N (αIntX · j) (Fin.succ i) •
          lowSubcellFluctAMinusX C N tr lfSubX U i j := rfl

/-- Locally blended `x`-direction left-interface (`i - 1/2`) distortion fluctuation. -/
noncomputable def localBlendedFluctAPlusX (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX αIntX : SubLFX N) (U : NodalField N) (i j : Fin (N + 1)) : Mat3 :=
  let α := extendSubcellWeight N (αIntX · j) (Fin.castSucc i)
  (1 - α) • projSubcellFluctAPlusX C N tr U i j + α • lowSubcellFluctAPlusX C N tr lfSubX U i j
theorem localBlendedFluctAPlusX_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX αIntX : SubLFX N) (U : NodalField N) (i j : Fin (N + 1)) :
    localBlendedFluctAPlusX C N tr lfSubX αIntX U i j =
      (1 - extendSubcellWeight N (αIntX · j) (Fin.castSucc i)) •
          projSubcellFluctAPlusX C N tr U i j +
        extendSubcellWeight N (αIntX · j) (Fin.castSucc i) •
          lowSubcellFluctAPlusX C N tr lfSubX U i j := rfl

/-- Locally blended `y`-direction top-interface (`j + 1/2`) distortion fluctuation. -/
noncomputable def localBlendedFluctAMinusY (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY αIntY : SubLFY N) (U : NodalField N) (i j : Fin (N + 1)) : Mat3 :=
  let α := extendSubcellWeight N (αIntY i) (Fin.succ j)
  (1 - α) • projSubcellFluctAMinusY C N tr U i j + α • lowSubcellFluctAMinusY C N tr lfSubY U i j
theorem localBlendedFluctAMinusY_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY αIntY : SubLFY N) (U : NodalField N) (i j : Fin (N + 1)) :
    localBlendedFluctAMinusY C N tr lfSubY αIntY U i j =
      (1 - extendSubcellWeight N (αIntY i) (Fin.succ j)) • projSubcellFluctAMinusY C N tr U i j +
        extendSubcellWeight N (αIntY i) (Fin.succ j) •
          lowSubcellFluctAMinusY C N tr lfSubY U i j := rfl

/-- Locally blended `y`-direction bottom-interface (`j - 1/2`) distortion fluctuation. -/
noncomputable def localBlendedFluctAPlusY (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY αIntY : SubLFY N) (U : NodalField N) (i j : Fin (N + 1)) : Mat3 :=
  let α := extendSubcellWeight N (αIntY i) (Fin.castSucc j)
  (1 - α) • projSubcellFluctAPlusY C N tr U i j + α • lowSubcellFluctAPlusY C N tr lfSubY U i j
theorem localBlendedFluctAPlusY_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY αIntY : SubLFY N) (U : NodalField N) (i j : Fin (N + 1)) :
    localBlendedFluctAPlusY C N tr lfSubY αIntY U i j =
      (1 - extendSubcellWeight N (αIntY i) (Fin.castSucc j)) •
          projSubcellFluctAPlusY C N tr U i j +
        extendSubcellWeight N (αIntY i) (Fin.castSucc j) •
          lowSubcellFluctAPlusY C N tr lfSubY U i j := rfl

/-- Locally blended `x`-direction right-interface (`i + 1/2`) thermal-impulse fluctuation. -/
noncomputable def localBlendedFluctJMinusX (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX αIntX : SubLFX N) (U : NodalField N) (i j : Fin (N + 1)) : Vec3 :=
  let α := extendSubcellWeight N (αIntX · j) (Fin.succ i)
  (1 - α) • subcellFluctJMinusX C N tr U i j + α • lowSubcellFluctJMinusX C N tr lfSubX U i j
theorem localBlendedFluctJMinusX_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX αIntX : SubLFX N) (U : NodalField N) (i j : Fin (N + 1)) :
    localBlendedFluctJMinusX C N tr lfSubX αIntX U i j =
      (1 - extendSubcellWeight N (αIntX · j) (Fin.succ i)) • subcellFluctJMinusX C N tr U i j +
        extendSubcellWeight N (αIntX · j) (Fin.succ i) •
          lowSubcellFluctJMinusX C N tr lfSubX U i j := rfl

/-- Locally blended `x`-direction left-interface (`i - 1/2`) thermal-impulse fluctuation. -/
noncomputable def localBlendedFluctJPlusX (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX αIntX : SubLFX N) (U : NodalField N) (i j : Fin (N + 1)) : Vec3 :=
  let α := extendSubcellWeight N (αIntX · j) (Fin.castSucc i)
  (1 - α) • subcellFluctJPlusX C N tr U i j + α • lowSubcellFluctJPlusX C N tr lfSubX U i j
theorem localBlendedFluctJPlusX_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX αIntX : SubLFX N) (U : NodalField N) (i j : Fin (N + 1)) :
    localBlendedFluctJPlusX C N tr lfSubX αIntX U i j =
      (1 - extendSubcellWeight N (αIntX · j) (Fin.castSucc i)) • subcellFluctJPlusX C N tr U i j +
        extendSubcellWeight N (αIntX · j) (Fin.castSucc i) •
          lowSubcellFluctJPlusX C N tr lfSubX U i j := rfl

/-- Locally blended `y`-direction top-interface (`j + 1/2`) thermal-impulse fluctuation. -/
noncomputable def localBlendedFluctJMinusY (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY αIntY : SubLFY N) (U : NodalField N) (i j : Fin (N + 1)) : Vec3 :=
  let α := extendSubcellWeight N (αIntY i) (Fin.succ j)
  (1 - α) • subcellFluctJMinusY C N tr U i j + α • lowSubcellFluctJMinusY C N tr lfSubY U i j
theorem localBlendedFluctJMinusY_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY αIntY : SubLFY N) (U : NodalField N) (i j : Fin (N + 1)) :
    localBlendedFluctJMinusY C N tr lfSubY αIntY U i j =
      (1 - extendSubcellWeight N (αIntY i) (Fin.succ j)) • subcellFluctJMinusY C N tr U i j +
        extendSubcellWeight N (αIntY i) (Fin.succ j) •
          lowSubcellFluctJMinusY C N tr lfSubY U i j := rfl

/-- Locally blended `y`-direction bottom-interface (`j - 1/2`) thermal-impulse fluctuation. -/
noncomputable def localBlendedFluctJPlusY (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY αIntY : SubLFY N) (U : NodalField N) (i j : Fin (N + 1)) : Vec3 :=
  let α := extendSubcellWeight N (αIntY i) (Fin.castSucc j)
  (1 - α) • subcellFluctJPlusY C N tr U i j + α • lowSubcellFluctJPlusY C N tr lfSubY U i j
theorem localBlendedFluctJPlusY_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY αIntY : SubLFY N) (U : NodalField N) (i j : Fin (N + 1)) :
    localBlendedFluctJPlusY C N tr lfSubY αIntY U i j =
      (1 - extendSubcellWeight N (αIntY i) (Fin.castSucc j)) • subcellFluctJPlusY C N tr U i j +
        extendSubcellWeight N (αIntY i) (Fin.castSucc j) •
          lowSubcellFluctJPlusY C N tr lfSubY U i j := rfl

/-- Locally blended `x`-direction conservative `Y` subcell flux. -/
noncomputable def localBlendedFluxYX (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX αIntX : SubLFX N) (U : NodalField N) (r : Fin (N + 2)) (j : Fin (N + 1)) :
    ConsBlock :=
  let α := extendSubcellWeight N (αIntX · j) r
  (1 - α) • consSubcellFluxYX C N tr U r j + α • lowSubcellFluxYX C N tr lfSubX U r j
theorem localBlendedFluxYX_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX αIntX : SubLFX N) (U : NodalField N) (r : Fin (N + 2)) (j : Fin (N + 1)) :
    localBlendedFluxYX C N tr lfSubX αIntX U r j =
      (1 - extendSubcellWeight N (αIntX · j) r) • consSubcellFluxYX C N tr U r j +
        extendSubcellWeight N (αIntX · j) r • lowSubcellFluxYX C N tr lfSubX U r j := rfl

/-- Locally blended `y`-direction conservative `Y` subcell flux. -/
noncomputable def localBlendedFluxYY (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY αIntY : SubLFY N) (U : NodalField N) (i : Fin (N + 1)) (r : Fin (N + 2)) :
    ConsBlock :=
  let α := extendSubcellWeight N (αIntY i) r
  (1 - α) • consSubcellFluxYY C N tr U i r + α • lowSubcellFluxYY C N tr lfSubY U i r
theorem localBlendedFluxYY_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY αIntY : SubLFY N) (U : NodalField N) (i : Fin (N + 1)) (r : Fin (N + 2)) :
    localBlendedFluxYY C N tr lfSubY αIntY U i r =
      (1 - extendSubcellWeight N (αIntY i) r) • consSubcellFluxYY C N tr U i r +
        extendSubcellWeight N (αIntY i) r • lowSubcellFluxYY C N tr lfSubY U i r := rfl

/-- Locally blended `x`-direction subcell density flux (`\eqref{eq:SC-local-density-blend}`). -/
noncomputable def localBlendedDensityFluxX (ρ₀ : ℝ) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX αIntX : SubLFX N) (U : NodalField N) (r : Fin (N + 2)) (j : Fin (N + 1)) : ℝ :=
  let α := extendSubcellWeight N (αIntX · j) r
  (1 - α) * consSubcellFluxRhoX ρ₀ N tr U r j + α * lowSubcellFluxRhoX ρ₀ N tr lfSubX U r j
theorem localBlendedDensityFluxX_def (ρ₀ : ℝ) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX αIntX : SubLFX N) (U : NodalField N) (r : Fin (N + 2)) (j : Fin (N + 1)) :
    localBlendedDensityFluxX ρ₀ N tr lfSubX αIntX U r j =
      (1 - extendSubcellWeight N (αIntX · j) r) * consSubcellFluxRhoX ρ₀ N tr U r j +
        extendSubcellWeight N (αIntX · j) r * lowSubcellFluxRhoX ρ₀ N tr lfSubX U r j := rfl

/-- Locally blended `y`-direction subcell density flux (`\eqref{eq:SC-local-density-blend}`). -/
noncomputable def localBlendedDensityFluxY (ρ₀ : ℝ) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY αIntY : SubLFY N) (U : NodalField N) (i : Fin (N + 1)) (r : Fin (N + 2)) : ℝ :=
  let α := extendSubcellWeight N (αIntY i) r
  (1 - α) * consSubcellFluxRhoY ρ₀ N tr U i r + α * lowSubcellFluxRhoY ρ₀ N tr lfSubY U i r
theorem localBlendedDensityFluxY_def (ρ₀ : ℝ) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubY αIntY : SubLFY N) (U : NodalField N) (i : Fin (N + 1)) (r : Fin (N + 2)) :
    localBlendedDensityFluxY ρ₀ N tr lfSubY αIntY U i r =
      (1 - extendSubcellWeight N (αIntY i) r) * consSubcellFluxRhoY ρ₀ N tr U i r +
        extendSubcellWeight N (αIntY i) r * lowSubcellFluxRhoY ρ₀ N tr lfSubY U i r := rfl

/-- Local interfacewise blended subcell spatial operator on Cartesian element `K`. -/
noncomputable def localBlendedSubcellSpatialOp (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (lfSubX αIntX : SubLFX N) (lfSubY αIntY : SubLFY N)
    (U : NodalField N) (i j : Fin (N + 1)) : ReducedGPRState :=
  { Y := -(K.lambdaX / gllRefWeights N i) •
        (localBlendedFluxYX C N tr lfSubX αIntX U (Fin.succ i) j -
          localBlendedFluxYX C N tr lfSubX αIntX U (Fin.castSucc i) j) -
      (K.lambdaY / gllRefWeights N j) •
        (localBlendedFluxYY C N tr lfSubY αIntY U i (Fin.succ j) -
          localBlendedFluxYY C N tr lfSubY αIntY U i (Fin.castSucc j))
    A := -(K.lambdaX / gllRefWeights N i) •
        (localBlendedFluctAPlusX C N tr lfSubX αIntX U i j +
          localBlendedFluctAMinusX C N tr lfSubX αIntX U i j) -
      (K.lambdaY / gllRefWeights N j) •
        (localBlendedFluctAPlusY C N tr lfSubY αIntY U i j +
          localBlendedFluctAMinusY C N tr lfSubY αIntY U i j)
    J := -(K.lambdaX / gllRefWeights N i) •
        (localBlendedFluctJPlusX C N tr lfSubX αIntX U i j +
          localBlendedFluctJMinusX C N tr lfSubX αIntX U i j) -
      (K.lambdaY / gllRefWeights N j) •
        (localBlendedFluctJPlusY C N tr lfSubY αIntY U i j +
          localBlendedFluctJMinusY C N tr lfSubY αIntY U i j) }
theorem localBlendedSubcellSpatialOp_def (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (lfSubX αIntX : SubLFX N) (lfSubY αIntY : SubLFY N)
    (U : NodalField N) (i j : Fin (N + 1)) :
    localBlendedSubcellSpatialOp C K N tr lfSubX αIntX lfSubY αIntY U i j =
      { Y := -(K.lambdaX / gllRefWeights N i) •
            (localBlendedFluxYX C N tr lfSubX αIntX U (Fin.succ i) j -
              localBlendedFluxYX C N tr lfSubX αIntX U (Fin.castSucc i) j) -
          (K.lambdaY / gllRefWeights N j) •
            (localBlendedFluxYY C N tr lfSubY αIntY U i (Fin.succ j) -
              localBlendedFluxYY C N tr lfSubY αIntY U i (Fin.castSucc j))
        A := -(K.lambdaX / gllRefWeights N i) •
            (localBlendedFluctAPlusX C N tr lfSubX αIntX U i j +
              localBlendedFluctAMinusX C N tr lfSubX αIntX U i j) -
          (K.lambdaY / gllRefWeights N j) •
            (localBlendedFluctAPlusY C N tr lfSubY αIntY U i j +
              localBlendedFluctAMinusY C N tr lfSubY αIntY U i j)
        J := -(K.lambdaX / gllRefWeights N i) •
            (localBlendedFluctJPlusX C N tr lfSubX αIntX U i j +
              localBlendedFluctJMinusX C N tr lfSubX αIntX U i j) -
          (K.lambdaY / gllRefWeights N j) •
            (localBlendedFluctJPlusY C N tr lfSubY αIntY U i j +
              localBlendedFluctJMinusY C N tr lfSubY αIntY U i j) } := rfl

/-- Complete local subcell-blended semidiscrete right-hand side including `C.sourceU`. -/
noncomputable def localBlendedSubcellRHS (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (lfSubX αIntX : SubLFX N) (lfSubY αIntY : SubLFY N)
    (U : NodalField N) (i j : Fin (N + 1)) : ReducedGPRState :=
  localBlendedSubcellSpatialOp C K N tr lfSubX αIntX lfSubY αIntY U i j + C.sourceU (U i j)
theorem localBlendedSubcellRHS_def (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (lfSubX αIntX : SubLFX N) (lfSubY αIntY : SubLFY N)
    (U : NodalField N) (i j : Fin (N + 1)) :
    localBlendedSubcellRHS C K N tr lfSubX αIntX lfSubY αIntY U i j =
      localBlendedSubcellSpatialOp C K N tr lfSubX αIntX lfSubY αIntY U i j +
        C.sourceU (U i j) := rfl

/-- Nodal density residual induced by local interfacewise subcell blending. -/
noncomputable def localBlendedDensityResidual (ρ₀ : ℝ) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (lfSubX αIntX : SubLFX N) (lfSubY αIntY : SubLFY N)
    (U : NodalField N) (i j : Fin (N + 1)) : ℝ :=
  -(K.lambdaX / gllRefWeights N i) *
      (localBlendedDensityFluxX ρ₀ N tr lfSubX αIntX U (Fin.succ i) j -
        localBlendedDensityFluxX ρ₀ N tr lfSubX αIntX U (Fin.castSucc i) j) -
    (K.lambdaY / gllRefWeights N j) *
      (localBlendedDensityFluxY ρ₀ N tr lfSubY αIntY U i (Fin.succ j) -
        localBlendedDensityFluxY ρ₀ N tr lfSubY αIntY U i (Fin.castSucc j))
theorem localBlendedDensityResidual_def (ρ₀ : ℝ) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (lfSubX αIntX : SubLFX N) (lfSubY αIntY : SubLFY N)
    (U : NodalField N) (i j : Fin (N + 1)) :
    localBlendedDensityResidual ρ₀ K N tr lfSubX αIntX lfSubY αIntY U i j =
      -(K.lambdaX / gllRefWeights N i) *
          (localBlendedDensityFluxX ρ₀ N tr lfSubX αIntX U (Fin.succ i) j -
            localBlendedDensityFluxX ρ₀ N tr lfSubX αIntX U (Fin.castSucc i) j) -
        (K.lambdaY / gllRefWeights N j) *
          (localBlendedDensityFluxY ρ₀ N tr lfSubY αIntY U i (Fin.succ j) -
            localBlendedDensityFluxY ρ₀ N tr lfSubY αIntY U i (Fin.castSucc j)) := rfl

/-- **Boundary flux invariance under local subcell blending** at all four element faces (`0`,
`Fin.last (N + 1)`), since `extendSubcellWeight` vanishes on `∂K`. -/
theorem localBlended_boundary_flux_eq (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (lfSubX αIntX : SubLFX N) (lfSubY αIntY : SubLFY N) (U : NodalField N) (i j : Fin (N + 1)) :
    let e1 := cartesianBasisVec1; let e2 := cartesianBasisVec2
    localBlendedFluxYX C N tr lfSubX αIntX U 0 j =
      gcfvYFlux C (tr.lfLeft j) (tr.uLeft j) (U 0 j) e1 ∧
    localBlendedFluxYX C N tr lfSubX αIntX U (Fin.last (N + 1)) j =
      gcfvYFlux C (tr.lfRight j) (U (Fin.last N) j) (tr.uRight j) e1 ∧
    localBlendedFluxYY C N tr lfSubY αIntY U i 0 =
      gcfvYFlux C (tr.lfBottom i) (tr.uBottom i) (U i 0) e2 ∧
    localBlendedFluxYY C N tr lfSubY αIntY U i (Fin.last (N + 1)) =
      gcfvYFlux C (tr.lfTop i) (U i (Fin.last N)) (tr.uTop i) e2 ∧
    localBlendedDensityFluxX C.ρ₀ N tr lfSubX αIntX U 0 j =
      gcfvDensityFlux C.ρ₀ (tr.lfLeft j) (tr.uLeft j) (U 0 j) e1 ∧
    localBlendedDensityFluxX C.ρ₀ N tr lfSubX αIntX U (Fin.last (N + 1)) j =
      gcfvDensityFlux C.ρ₀ (tr.lfRight j) (U (Fin.last N) j) (tr.uRight j) e1 ∧
    localBlendedDensityFluxY C.ρ₀ N tr lfSubY αIntY U i 0 =
      gcfvDensityFlux C.ρ₀ (tr.lfBottom i) (tr.uBottom i) (U i 0) e2 ∧
    localBlendedDensityFluxY C.ρ₀ N tr lfSubY αIntY U i (Fin.last (N + 1)) =
      gcfvDensityFlux C.ρ₀ (tr.lfTop i) (U i (Fin.last N)) (tr.uTop i) e2 := by
  rcases low_high_boundary_flux_eq C N tr lfSubX lfSubY U i j with
    ⟨⟨_, hXH0⟩, ⟨_, hXHN⟩, ⟨_, hYH0⟩, ⟨_, hYHN⟩,
      ⟨_, hrXH0⟩, ⟨_, hrXHN⟩, ⟨_, hrYH0⟩, ⟨_, hrYHN⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [localBlendedFluxYX_def, extendSubcellWeight_zero, sub_zero, one_smul, zero_smul, add_zero,
      hXH0]
  · rw [localBlendedFluxYX_def, extendSubcellWeight_last, sub_zero, one_smul, zero_smul, add_zero,
      hXHN]
  · rw [localBlendedFluxYY_def, extendSubcellWeight_zero, sub_zero, one_smul, zero_smul, add_zero,
      hYH0]
  · rw [localBlendedFluxYY_def, extendSubcellWeight_last, sub_zero, one_smul, zero_smul, add_zero,
      hYHN]
  · rw [localBlendedDensityFluxX_def, extendSubcellWeight_zero, sub_zero, one_mul, zero_mul,
      add_zero, hrXH0]
  · rw [localBlendedDensityFluxX_def, extendSubcellWeight_last, sub_zero, one_mul, zero_mul,
      add_zero, hrXHN]
  · rw [localBlendedDensityFluxY_def, extendSubcellWeight_zero, sub_zero, one_mul, zero_mul,
      add_zero, hrYH0]
  · rw [localBlendedDensityFluxY_def, extendSubcellWeight_last, sub_zero, one_mul, zero_mul,
      add_zero, hrYHN]

/-- Conservative subcell flux-difference representation of `(localBlendedSubcellSpatialOp ...).Y`
and source-free equality `(localBlendedSubcellRHS ...).Y = (localBlendedSubcellSpatialOp ...).Y`. -/
theorem localBlendedSubcellSpatialOp_Y_eq (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (lfSubX αIntX : SubLFX N) (lfSubY αIntY : SubLFY N)
    (U : NodalField N) (i j : Fin (N + 1)) :
    (localBlendedSubcellSpatialOp C K N tr lfSubX αIntX lfSubY αIntY U i j).Y =
      -(K.lambdaX / gllRefWeights N i) •
          (localBlendedFluxYX C N tr lfSubX αIntX U (Fin.succ i) j -
            localBlendedFluxYX C N tr lfSubX αIntX U (Fin.castSucc i) j) -
        (K.lambdaY / gllRefWeights N j) •
          (localBlendedFluxYY C N tr lfSubY αIntY U i (Fin.succ j) -
            localBlendedFluxYY C N tr lfSubY αIntY U i (Fin.castSucc j)) ∧
    (localBlendedSubcellRHS C K N tr lfSubX αIntX lfSubY αIntY U i j).Y =
      (localBlendedSubcellSpatialOp C K N tr lfSubX αIntX lfSubY αIntY U i j).Y :=
  ⟨rfl, by
    rw [localBlendedSubcellRHS_def, ReducedGPRState.add_Y, GPRClosure.sourceU_Y, add_zero]⟩

/-- **Single-element conservative `Y`-balance under local interfacewise subcell blending**. -/
theorem localBlendedSubcellRHS_element_Y_balance (C : GPRClosure) {K : CartesianElement2D}
    (hhx : K.hx ≠ 0) (hhy : K.hy ≠ 0) {N : ℕ} (hN : 1 ≤ N) (tr : ElementFaceTraces N)
    (lfSubX αIntX : SubLFX N) (lfSubY αIntY : SubLFY N) (U : NodalField N) :
    (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        K.subcellMass N i j •
          (localBlendedSubcellRHS C K N tr lfSubX αIntX lfSubY αIntY U i j).Y) =
      -elementOutwardYFlux C K N tr U := by
  simp_rw [fun i j ↦ (localBlendedSubcellSpatialOp_Y_eq C K N tr lfSubX αIntX lfSubY αIntY U i j).2,
    fun i j ↦ (localBlendedSubcellSpatialOp_Y_eq C K N tr lfSubX αIntX lfSubY αIntY U i j).1]
  exact subcellConsFlux_element_Y_balance hhx hhy hN tr U
    (localBlendedFluxYX C N tr lfSubX αIntX U) (localBlendedFluxYY C N tr lfSubY αIntY U)
    (fun q ↦ (localBlended_boundary_flux_eq C N tr lfSubX αIntX lfSubY αIntY U 0 q).1)
    (fun q ↦ (localBlended_boundary_flux_eq C N tr lfSubX αIntX lfSubY αIntY U 0 q).2.1)
    (fun p ↦ (localBlended_boundary_flux_eq C N tr lfSubX αIntX lfSubY αIntY U p 0).2.2.1)
    (fun p ↦ (localBlended_boundary_flux_eq C N tr lfSubX αIntX lfSubY αIntY U p 0).2.2.2.1)

/-- **Global conservative `Y`-balance under local interfacewise subcell blending**: summing
`(localBlendedSubcellRHS ...).Y` weighted by nodal subcell masses over any conforming
`CartesianDGMesh` telescopes across interior twin faces to `-dgBoundaryYFlux` (and vanishes
identically on periodic meshes with `bdryFaces = ∅`). -/
theorem localBlendedSubcellRHS_global_Y_balance {κ : Type*} [DecidableEq κ] (C : GPRClosure)
    (M : CartesianDGMesh κ) {N : ℕ} (hN : 1 ≤ N) (tr : κ → ElementFaceTraces N)
    (lfSubX αIntX : κ → SubLFX N) (lfSubY αIntY : κ → SubLFY N) (U : κ → NodalField N)
    (hconf : IsConformingDGTrace M N tr U) :
    (∑ K ∈ M.elems, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (M.elem K).subcellMass N i j •
          (localBlendedSubcellRHS C (M.elem K) N (tr K) (lfSubX K) (αIntX K) (lfSubY K)
            (αIntY K) (U K) i j).Y) = -dgBoundaryYFlux C M N tr U ∧
    (M.bdryFaces = ∅ →
      (∑ K ∈ M.elems, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (M.elem K).subcellMass N i j •
          (localBlendedSubcellRHS C (M.elem K) N (tr K) (lfSubX K) (αIntX K) (lfSubY K)
            (αIntY K) (U K) i j).Y) = 0) := by
  have hsum : (∑ K ∈ M.elems, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (M.elem K).subcellMass N i j •
          (localBlendedSubcellRHS C (M.elem K) N (tr K) (lfSubX K) (αIntX K) (lfSubY K)
            (αIntY K) (U K) i j).Y) = -dgBoundaryYFlux C M N tr U := by
    rw [Finset.sum_congr rfl fun K hK ↦ localBlendedSubcellRHS_element_Y_balance C
        (M.hx_ne_zero K hK) (M.hy_ne_zero K hK) hN (tr K) (lfSubX K) (αIntX K) (lfSubY K)
        (αIntY K) (U K),
      Finset.sum_neg_distrib, sum_elementOutwardYFlux_eq_dgBoundaryYFlux C M N tr U hconf]
  exact ⟨hsum, fun hper ↦ by rw [hsum, dgBoundaryYFlux_def, hper, Finset.sum_empty, neg_zero]⟩

/-- **Companion law and global mass conservation for local subcell blending**
(`\label{sec:SC-local-extension}`, `\eqref{eq:SC-local-A-blend}`–
`\eqref{eq:SC-local-density-blend}`). -/
theorem local_subcell_blend_companion {C : GPRClosure} {N : ℕ} (hN : 1 ≤ N) (hρ₀ : C.ρ₀ ≠ 0)
    (hiso : IsIsochoricSource C.sourceA) :
    (∀ (tr : ElementFaceTraces N) (lfSubX αIntX : SubLFX N) (lfSubY αIntY : SubLFY N)
        (U : NodalField N) (i j : Fin (N + 1)), (U i j).A.det ≠ 0 →
      C.ρ₀ * frobeniusInner (U i j).A.cofactor
          (localBlendedFluctAMinusX C N tr lfSubX αIntX U i j) =
        localBlendedDensityFluxX C.ρ₀ N tr lfSubX αIntX U (Fin.succ i) j -
          physMassFlux C.ρ₀ (U i j) cartesianBasisVec1 ∧
      C.ρ₀ * frobeniusInner (U i j).A.cofactor
          (localBlendedFluctAPlusX C N tr lfSubX αIntX U i j) =
        physMassFlux C.ρ₀ (U i j) cartesianBasisVec1 -
          localBlendedDensityFluxX C.ρ₀ N tr lfSubX αIntX U (Fin.castSucc i) j ∧
      C.ρ₀ * frobeniusInner (U i j).A.cofactor
          (localBlendedFluctAMinusY C N tr lfSubY αIntY U i j) =
        localBlendedDensityFluxY C.ρ₀ N tr lfSubY αIntY U i (Fin.succ j) -
          physMassFlux C.ρ₀ (U i j) cartesianBasisVec2 ∧
      C.ρ₀ * frobeniusInner (U i j).A.cofactor
          (localBlendedFluctAPlusY C N tr lfSubY αIntY U i j) =
        physMassFlux C.ρ₀ (U i j) cartesianBasisVec2 -
          localBlendedDensityFluxY C.ρ₀ N tr lfSubY αIntY U i (Fin.castSucc j)) ∧
    (∀ (K : CartesianElement2D) (tr : ℝ → ElementFaceTraces N) (lfSubX αIntX : ℝ → SubLFX N)
        (lfSubY αIntY : ℝ → SubLFY N) (U : ℝ → NodalField N) {t : ℝ} (i j : Fin (N + 1)),
      (U t i j).A.det ≠ 0 →
      (∀ r s : Fin 3, HasDerivAt (fun τ ↦ (U τ i j).A r s)
        ((localBlendedSubcellRHS C K N (tr t) (lfSubX t) (αIntX t) (lfSubY t) (αIntY t)
          (U t) i j).A r s) t) →
      HasDerivAt (fun τ ↦ recoveredDensity C.ρ₀ (U τ i j))
        (localBlendedDensityResidual C.ρ₀ K N (tr t) (lfSubX t) (αIntX t) (lfSubY t) (αIntY t)
          (U t) i j) t) ∧
    (∀ {K : CartesianElement2D}, K.hx ≠ 0 → K.hy ≠ 0 →
      ∀ (tr : ElementFaceTraces N) (lfSubX αIntX : SubLFX N) (lfSubY αIntY : SubLFY N)
          (U : NodalField N),
        (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), K.subcellMass N i j *
            localBlendedDensityResidual C.ρ₀ K N tr lfSubX αIntX lfSubY αIntY U i j) =
          -elementOutwardMassFlux C.ρ₀ K N tr U) ∧
    (∀ {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ) (tr : ℝ → κ → ElementFaceTraces N)
        (lfSubX αIntX : ℝ → κ → SubLFX N) (lfSubY αIntY : ℝ → κ → SubLFY N)
        (U : ℝ → κ → NodalField N) {t : ℝ},
      IsConformingDGTrace M N (tr t) (U t) →
      (∀ K' ∈ M.elems, ∀ i j : Fin (N + 1), (U t K' i j).A.det ≠ 0) →
      (∀ K' ∈ M.elems, ∀ i j : Fin (N + 1), ∀ r s : Fin 3, HasDerivAt (fun τ ↦ (U τ K' i j).A r s)
        ((localBlendedSubcellRHS C (M.elem K') N (tr t K') (lfSubX t K') (αIntX t K')
          (lfSubY t K') (αIntY t K') (U t K') i j).A r s) t) →
      deriv (fun τ ↦ dgGlobalMass C.ρ₀ M N (U τ)) t + dgBoundaryMassFlux C.ρ₀ M N (tr t) (U t) =
        0 ∧ (M.bdryFaces = ∅ → deriv (fun τ ↦ dgGlobalMass C.ρ₀ M N (U τ)) t = 0)) := by
  have hcontr : ∀ (tr : ElementFaceTraces N) (lfSubX αIntX : SubLFX N) (lfSubY αIntY : SubLFY N)
      (U : NodalField N) (i j : Fin (N + 1)), (U i j).A.det ≠ 0 →
      C.ρ₀ * frobeniusInner (U i j).A.cofactor
          (localBlendedFluctAMinusX C N tr lfSubX αIntX U i j) =
        localBlendedDensityFluxX C.ρ₀ N tr lfSubX αIntX U (Fin.succ i) j -
          physMassFlux C.ρ₀ (U i j) cartesianBasisVec1 ∧
      C.ρ₀ * frobeniusInner (U i j).A.cofactor
          (localBlendedFluctAPlusX C N tr lfSubX αIntX U i j) =
        physMassFlux C.ρ₀ (U i j) cartesianBasisVec1 -
          localBlendedDensityFluxX C.ρ₀ N tr lfSubX αIntX U (Fin.castSucc i) j ∧
      C.ρ₀ * frobeniusInner (U i j).A.cofactor
          (localBlendedFluctAMinusY C N tr lfSubY αIntY U i j) =
        localBlendedDensityFluxY C.ρ₀ N tr lfSubY αIntY U i (Fin.succ j) -
          physMassFlux C.ρ₀ (U i j) cartesianBasisVec2 ∧
      C.ρ₀ * frobeniusInner (U i j).A.cofactor
          (localBlendedFluctAPlusY C N tr lfSubY αIntY U i j) =
        physMassFlux C.ρ₀ (U i j) cartesianBasisVec2 -
          localBlendedDensityFluxY C.ρ₀ N tr lfSubY αIntY U i (Fin.castSucc j) := by
    intro tr lfSubX αIntX lfSubY αIntY U i j hdet
    rcases projSubcellFluctA_contractions hρ₀ N tr U i j hdet with ⟨hHMx, hHPx, hHMy, hHPy⟩
    rcases lowSubcellFluctA_contractions C tr lfSubX lfSubY U i j hdet with
      ⟨hLMx, hLPx, hLMy, hLPy⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [localBlendedFluctAMinusX_def, frobeniusInner_add_right, frobeniusInner_smul_right,
        frobeniusInner_smul_right, localBlendedDensityFluxX_def]
      linear_combination (1 - extendSubcellWeight N (αIntX · j) (Fin.succ i)) * hHMx +
        extendSubcellWeight N (αIntX · j) (Fin.succ i) * hLMx
    · rw [localBlendedFluctAPlusX_def, frobeniusInner_add_right, frobeniusInner_smul_right,
        frobeniusInner_smul_right, localBlendedDensityFluxX_def]
      linear_combination (1 - extendSubcellWeight N (αIntX · j) (Fin.castSucc i)) * hHPx +
        extendSubcellWeight N (αIntX · j) (Fin.castSucc i) * hLPx
    · rw [localBlendedFluctAMinusY_def, frobeniusInner_add_right, frobeniusInner_smul_right,
        frobeniusInner_smul_right, localBlendedDensityFluxY_def]
      linear_combination (1 - extendSubcellWeight N (αIntY i) (Fin.succ j)) * hHMy +
        extendSubcellWeight N (αIntY i) (Fin.succ j) * hLMy
    · rw [localBlendedFluctAPlusY_def, frobeniusInner_add_right, frobeniusInner_smul_right,
        frobeniusInner_smul_right, localBlendedDensityFluxY_def]
      linear_combination (1 - extendSubcellWeight N (αIntY i) (Fin.castSucc j)) * hHPy +
        extendSubcellWeight N (αIntY i) (Fin.castSucc j) * hLPy
  have hnodal : ∀ (K : CartesianElement2D) (tr : ℝ → ElementFaceTraces N)
      (lfSubX αIntX : ℝ → SubLFX N) (lfSubY αIntY : ℝ → SubLFY N) (U : ℝ → NodalField N)
      {t : ℝ} (i j : Fin (N + 1)), (U t i j).A.det ≠ 0 →
      (∀ r s : Fin 3, HasDerivAt (fun τ ↦ (U τ i j).A r s)
        ((localBlendedSubcellRHS C K N (tr t) (lfSubX t) (αIntX t) (lfSubY t) (αIntY t)
          (U t) i j).A r s) t) →
      HasDerivAt (fun τ ↦ recoveredDensity C.ρ₀ (U τ i j))
        (localBlendedDensityResidual C.ρ₀ K N (tr t) (lfSubX t) (αIntX t) (lfSubY t) (αIntY t)
          (U t) i j) t := by
    intro K tr lfSubX αIntX lfSubY αIntY U t i j hdet hA
    rcases hcontr (tr t) (lfSubX t) (αIntX t) (lfSubY t) (αIntY t) (U t) i j hdet with
      ⟨hMx, hPx, hMy, hPy⟩
    have hrhs : C.ρ₀ * frobeniusInner (U t i j).A.cofactor
        (localBlendedSubcellRHS C K N (tr t) (lfSubX t) (αIntX t) (lfSubY t) (αIntY t)
          (U t) i j).A =
        localBlendedDensityResidual C.ρ₀ K N (tr t) (lfSubX t) (αIntX t) (lfSubY t) (αIntY t)
          (U t) i j := by
      rw [localBlendedSubcellRHS_def, ReducedGPRState.add_A, GPRClosure.sourceU_A,
        frobeniusInner_add_right, hiso (U t i j), add_zero, localBlendedSubcellSpatialOp_def,
        localBlendedDensityResidual_def]; dsimp only
      rw [frobeniusInner_sub_right, frobeniusInner_smul_right, frobeniusInner_smul_right,
        frobeniusInner_add_right, frobeniusInner_add_right]
      linear_combination -(K.lambdaX / gllRefWeights N i) * (hPx + hMx) -
        (K.lambdaY / gllRefWeights N j) * (hPy + hMy)
    have hmul := (hasDerivAt_det hA).const_mul C.ρ₀; rwa [hrhs] at hmul
  have helem : ∀ {K : CartesianElement2D}, K.hx ≠ 0 → K.hy ≠ 0 →
      ∀ (tr : ElementFaceTraces N) (lfSubX αIntX : SubLFX N) (lfSubY αIntY : SubLFY N)
          (U : NodalField N),
        (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), K.subcellMass N i j *
            localBlendedDensityResidual C.ρ₀ K N tr lfSubX αIntX lfSubY αIntY U i j) =
          -elementOutwardMassFlux C.ρ₀ K N tr U := by
    intro K hhx hhy tr lfSubX αIntX lfSubY αIntY U
    simp_rw [localBlendedDensityResidual_def]
    exact subcellDensityResidual_element_mass_balance C.ρ₀ hhx hhy hN tr U
      (localBlendedDensityFluxX C.ρ₀ N tr lfSubX αIntX U)
      (localBlendedDensityFluxY C.ρ₀ N tr lfSubY αIntY U)
      (fun q ↦ (localBlended_boundary_flux_eq C N tr lfSubX αIntX lfSubY αIntY U 0 q).2.2.2.2.1)
      (fun q ↦ (localBlended_boundary_flux_eq C N tr lfSubX αIntX lfSubY αIntY U 0 q).2.2.2.2.2.1)
      (fun p ↦
        (localBlended_boundary_flux_eq C N tr lfSubX αIntX lfSubY αIntY U p 0).2.2.2.2.2.2.1)
      (fun p ↦
        (localBlended_boundary_flux_eq C N tr lfSubX αIntX lfSubY αIntY U p 0).2.2.2.2.2.2.2)
  refine ⟨hcontr, hnodal, helem, fun M tr lfSubX αIntX lfSubY αIntY U t hconf hdet hA ↦ ?_⟩
  have hres := dgGlobalMass_hasDerivAt_of_element_balance C.ρ₀ M N tr U
    (fun K' i j ↦ localBlendedDensityResidual C.ρ₀ (M.elem K') N (tr t K') (lfSubX t K')
      (αIntX t K') (lfSubY t K') (αIntY t K') (U t K') i j) hconf
    (fun K' hK' i j ↦ hnodal (M.elem K') (fun τ ↦ tr τ K') (fun τ ↦ lfSubX τ K')
      (fun τ ↦ αIntX τ K') (fun τ ↦ lfSubY τ K') (fun τ ↦ αIntY τ K') (fun τ ↦ U τ K') i j
      (hdet K' hK' i j) (hA K' hK' i j))
    (fun K' hK' ↦ helem (M.hx_ne_zero K' hK') (M.hy_ne_zero K' hK') (tr t K') (lfSubX t K')
      (αIntX t K') (lfSubY t K') (αIntY t K') (U t K'))
  exact ⟨hres.2.1, hres.2.2⟩

end LocalSubcellBlending

end Papers.arxiv_2610_34755
