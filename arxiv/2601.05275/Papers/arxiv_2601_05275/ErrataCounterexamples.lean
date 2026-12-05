module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier A. Almonacid, Nilima Nigam, James M.
   Wakeling, "On the dynamical stability of skeletal muscle", arXiv:2601.05275 (v1),
   https://arxiv.org/abs/2601.05275. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05275.ContinuumLimit
public import Papers.arxiv_2601_05275.LinearizedStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Statement and Formula Discrepancies (`arXiv:2601.05275v1`)

Provides compiling discrepancy counterexamples on genuine `HillMuscleParams` instances under
standard Lean axioms verifying all four typographical and formula discrepancies in Almonacid,
Nigam, and Wakeling (`arXiv:2601.05275v1`, `stability-paper.tex`), together with the repaired
nondimensional stabilized PDE (`nondim_stabilized_pde_iff`):

## Formalization notes

1. **Appendix A eigenvalue formulas (`stability-paper.tex:615, 620`)**: equations `(A.10)` and
   `(A.11)` (referenced in `unrootedEq36Candidate` / `unrootedEq37Candidate` for backwards
   compatibility) omit the square root around `((N - 1) / (l_s^{opt} m)) |∂_λ F(λ_M, 0)|`. On
   `counterexampleStableParams` (`∂_λ F(1, 0) = 4`) and `counterexampleUnstableParams`
   (`∂_λ F(1, 0) = -4`), `unrooted_eq36_not_eigenvalue` and `unrooted_eq37_not_eigenvalue` verify
   the Fréchet derivative of `quasiStaticRhs` at `(0, 0)` and prove that the un-rooted expressions
   give `det(ω I₂ - J(0, 0)) = ∓24 ≠ 0` whereas `stableJacobianEig` and `unstableJacobianEig`
   satisfy `det(ω I₂ - J(0, 0)) = 0`.
2. **Duplicate `κ / σ₀` factor in the nondimensional stabilized PDE (`stability-paper.tex:359`,
   `(3.4)`, )**:
   `duplicate_kappa_over_sigma_ne_nondim_stabilizedForce` proves on `benchmarkHillMuscleParams`
   that `F / F₀ = (1 - χ_{BM}) F̂_{Hill} + χ_{BM} F̂_{NH}` differs from the printed expression
   `(1 - χ_{BM}) F̂_{Hill} + χ_{BM} (κ / σ₀) F̂_{NH}` because `F̂_{NH} = F_{NH} / F₀` already
   contains `κ / σ₀` from  (`(3.1)`). Theorem
   `nondim_stabilized_pde_iff` formalizes the repaired nondimensional stabilized PDE without the
   duplicate `κ / σ₀` factor, and `witness_nondim_stabilized_pde` instantiates it on physiological
   parameters tying `stabilizedForce` directly to the repaired PDE.
3. **Typographical `F₀` in place of `σ₀` in `Re_{MSK}` (`stability-paper.tex:328`, `(2.21)`)**:
   `reynolds_printed_lhs_ne_rhs` proves on physiological muscle parameters that
   `ρ₀ L² ε̇₀² / F₀ ≠ ρ₀ L² ε̇₀ / (σ₀ / ε̇₀)`, whereas `((ρ₀ · CSA) L² ε̇₀²) / F₀ = Re_{MSK}`.
4. **Off-equilibrium spatial force Jacobian (`stability-paper.tex:570–578`, `(A.6)`)**:
   `printedSpatialForceJacobian` encodes the printed formula for `∂F/∂u`, which omits the
   subdiagonal `j = i - 1` and prints `λ_i` instead of `λ_{i+1}` on the superdiagonal `j = i + 1`.
   On the 3-segment quadratic witness `counterexampleThreeSegParams`,
   `printed_offEquilibrium_jacobian_ne_true_fderiv` verifies the exact Fréchet derivative of
   `quasiStaticRhs` both at equilibrium `x = 0` (subdiagonal mismatch `0 ≠ 2`) and at the
   inhomogeneous displacement `u = ![0, 1]` (superdiagonal mismatch `2 ≠ 4`).

## Main declarations

- `Papers.arxiv_2601_05275.counterexampleStableParams`,
  `Papers.arxiv_2601_05275.counterexampleUnstableParams`,
  `Papers.arxiv_2601_05275.unrootedEq36Candidate`,
  `Papers.arxiv_2601_05275.unrootedEq37Candidate`,
  `Papers.arxiv_2601_05275.hasFDerivAt_quasiStaticRhs_counterexampleStableParams`,
  `Papers.arxiv_2601_05275.hasFDerivAt_quasiStaticRhs_counterexampleUnstableParams`,
  `Papers.arxiv_2601_05275.unrooted_eq36_not_eigenvalue`,
  `Papers.arxiv_2601_05275.unrooted_eq37_not_eigenvalue`: Appendix A eigenvalue counterexamples.
- `Papers.arxiv_2601_05275.duplicate_kappa_over_sigma_ne_nondim_stabilizedForce`,
  `Papers.arxiv_2601_05275.nondim_stabilized_pde_iff`,
  `Papers.arxiv_2601_05275.witness_nondim_stabilized_pde`: duplicate `κ / σ₀` counterexample,
  repaired nondimensional stabilized PDE, and physiological witness.
- `Papers.arxiv_2601_05275.reynolds_printed_lhs_ne_rhs`: musculoskeletal Reynolds number
  counterexample.
- `Papers.arxiv_2601_05275.printedSpatialForceJacobian`,
  `Papers.arxiv_2601_05275.counterexampleThreeSegParams`,
  `Papers.arxiv_2601_05275.printed_offEquilibrium_jacobian_ne_true_fderiv`: off-equilibrium
  Jacobian counterexample.
-/

public section

namespace Papers.arxiv_2601_05275

/-! ### 1. Missing Square Root in Appendix A Eigenvalue Formulas -/

/-- Genuine `HillMuscleParams` witness (`N = 2`, `m = 1`, `L_M^{opt} = 2`, `l_s^{opt} = 1`,
`F₀ = 4`, `λ_M = 1`) with ascending-limb stiffness `∂_λ F(1, 0) = 4 > 0`. -/
def counterexampleStableParams : HillMuscleParams :=
  ⟨2, 1, 2, 4, 1, 1, fun stretch ↦ stretch, fun _ ↦ 0, fun _ ↦ 1, le_rfl,
    zero_lt_one, zero_lt_two, by norm_num, zero_lt_one, zero_lt_one⟩

theorem counterexampleStableParams_def :
    counterexampleStableParams =
      ⟨2, 1, 2, 4, 1, 1, fun stretch ↦ stretch, fun _ ↦ 0, fun _ ↦ 1, le_rfl,
        zero_lt_one, zero_lt_two, by norm_num, zero_lt_one, zero_lt_one⟩ := by rfl

/-- Genuine `HillMuscleParams` witness (`N = 2`, `m = 1`, `L_M^{opt} = 2`, `l_s^{opt} = 1`,
`F₀ = 4`, `λ_M = 1`) with dip-region stiffness `∂_λ F(1, 0) = -4 < 0`. -/
def counterexampleUnstableParams : HillMuscleParams :=
  ⟨2, 1, 2, 4, 1, 1, fun stretch ↦ 2 - stretch, fun _ ↦ 0, fun _ ↦ 1, le_rfl,
    zero_lt_one, zero_lt_two, by norm_num, zero_lt_one, zero_lt_one⟩

theorem counterexampleUnstableParams_def :
    counterexampleUnstableParams =
      ⟨2, 1, 2, 4, 1, 1, fun stretch ↦ 2 - stretch, fun _ ↦ 0, fun _ ↦ 1, le_rfl,
        zero_lt_one, zero_lt_two, by norm_num, zero_lt_one, zero_lt_one⟩ := by rfl

/-- Un-rooted expression printed in equation `(A.10)` (`stability-paper.tex:615`). -/
noncomputable def unrootedEq36Candidate (p : HillMuscleParams) (stiffness : ℝ)
    (j : Fin (p.numSegments - 1)) : ℂ :=
  (2 * (((p.numSegments - 1 : ℕ) : ℝ) / (p.optSegmentLength * p.totalMass) * stiffness) *
    Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (p.numSegments : ℝ)))) * Complex.I

theorem unrootedEq36Candidate_def (p : HillMuscleParams) (stiffness : ℝ)
    (j : Fin (p.numSegments - 1)) :
    unrootedEq36Candidate p stiffness j =
      (2 * (((p.numSegments - 1 : ℕ) : ℝ) / (p.optSegmentLength * p.totalMass) * stiffness) *
        Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (p.numSegments : ℝ)))) *
        Complex.I := by rfl

/-- Un-rooted expression printed in equation `(A.11)` (`stability-paper.tex:620`). -/
noncomputable def unrootedEq37Candidate (p : HillMuscleParams) (stiffness : ℝ)
    (j : Fin (p.numSegments - 1)) : ℝ :=
  2 * (((p.numSegments - 1 : ℕ) : ℝ) / (p.optSegmentLength * p.totalMass) * stiffness) *
    Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (p.numSegments : ℝ)))

theorem unrootedEq37Candidate_def (p : HillMuscleParams) (stiffness : ℝ)
    (j : Fin (p.numSegments - 1)) :
    unrootedEq37Candidate p stiffness j =
      2 * (((p.numSegments - 1 : ℕ) : ℝ) / (p.optSegmentLength * p.totalMass) * stiffness) *
        Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * (p.numSegments : ℝ))) := by rfl

/-- Standing differentiability and `F_V(0) = 1` verification for
`counterexampleStableParams` at equilibrium `(0, 0)`. -/
theorem hasFDerivAt_quasiStaticRhs_counterexampleStableParams :
    HasFDerivAt (quasiStaticRhs counterexampleStableParams)
      (Matrix.toLin' (equilibriumJacobian counterexampleStableParams
        (equilibriumStiffness counterexampleStableParams 1 0))).toContinuousLinearMap 0 := by
  refine hasFDerivAt_quasiStaticRhs_zero counterexampleStableParams ?_ ?_ ?_
  · rw [counterexampleStableParams_def]; exact hasDerivAt_id' _
  · rw [counterexampleStableParams_def]; exact hasDerivAt_const _ (0 : ℝ)
  · rw [counterexampleStableParams_def]

/-- Standing differentiability and `F_V(0) = 1` verification for
`counterexampleUnstableParams` at equilibrium `(0, 0)`. -/
theorem hasFDerivAt_quasiStaticRhs_counterexampleUnstableParams :
    HasFDerivAt (quasiStaticRhs counterexampleUnstableParams)
      (Matrix.toLin' (equilibriumJacobian counterexampleUnstableParams
        (equilibriumStiffness counterexampleUnstableParams (-1) 0))).toContinuousLinearMap 0 := by
  refine hasFDerivAt_quasiStaticRhs_zero counterexampleUnstableParams ?_ ?_ ?_
  · rw [counterexampleUnstableParams_def]
    have hd := (hasDerivAt_const counterexampleUnstableParams.overallStretch (2 : ℝ)).sub
      (hasDerivAt_id' counterexampleUnstableParams.overallStretch)
    rwa [show (0 : ℝ) - 1 = -1 by norm_num] at hd
  · rw [counterexampleUnstableParams_def]; exact hasDerivAt_const _ (0 : ℝ)
  · rw [counterexampleUnstableParams_def]

private lemma sin_pi_div_four_sq : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
  rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma sin_pi_mul_quarter_sq : Real.sin (Real.pi * (1 / 4)) ^ 2 = 1 / 2 := by
  rw [show Real.pi * (1 / 4) = Real.pi / 4 by ring, sin_pi_div_four_sq]

private lemma sin_pi_div_four_sq_complex :
    Complex.sin ((Real.pi : ℂ) * (1 / 4)) ^ 2 = 1 / 2 := by
  have h : Complex.sin ((Real.pi : ℂ) * (1 / 4)) ^ 2 =
      ((Real.sin (Real.pi / 4) ^ 2 : ℝ) : ℂ) := by
    push_cast; ring_nf
  rw [h, sin_pi_div_four_sq]; norm_num

private lemma det_sub_counterexample_eq (p : HillMuscleParams) (stiffness : ℝ)
    (hN : p.numSegments = 2) (hl : p.optSegmentLength = 1) (hm : p.totalMass = 1) (ω : ℂ) :
    ((ω • (1 : Matrix (Fin (p.numSegments - 1) ⊕ Fin (p.numSegments - 1))
        (Fin (p.numSegments - 1) ⊕ Fin (p.numSegments - 1)) ℂ)) -
      (equilibriumJacobian p stiffness).map (algebraMap ℝ ℂ)).det =
      ω ^ 2 + (2 * stiffness : ℂ) := by
  rw [det_sub_equilibriumJacobian_eq]
  have hdet1 : ∀ M : Matrix (Fin (p.numSegments - 1)) (Fin (p.numSegments - 1)) ℂ,
      M.det = M ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    intro M
    have hsub : Subsingleton (Fin (p.numSegments - 1)) := ⟨fun a b ↦ by ext; omega⟩
    have huniv : (Finset.univ : Finset (Fin (p.numSegments - 1))) = {⟨0, by omega⟩} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]; omega
    have hperm : (Finset.univ : Finset (Equiv.Perm (Fin (p.numSegments - 1)))) = {1} := by
      ext σ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Equiv.ext fun x ↦ Subsingleton.elim _ _
    rw [Matrix.det_apply, hperm, Finset.sum_singleton, huniv, Finset.prod_singleton]
    simp
  rw [hdet1]
  have hD00 : secondDiffMatrix (p.numSegments - 1) ℝ ⟨0, by omega⟩ ⟨0, by omega⟩ = -2 := by
    rw [secondDiffMatrix_def, Matrix.tridiagToeplitz_apply_self]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, hD00, hN, hl, hm]
  norm_num; ring

/-- **Counterexample to equation `(A.10)` (`stability-paper.tex:615`)**: on
`counterexampleStableParams` (`∂_λ F(1, 0) = 4`), `quasiStaticRhs` is Fréchet differentiable at
`(0, 0)` with Jacobian `equilibriumJacobian p stiffness`, and the un-rooted value `4 √2 i` gives
`det(ω I₂ - J(0, 0)) = -24 ≠ 0`, whereas the square-root-corrected eigenvalue
`stableJacobianEig` (`2 √2 i`) satisfies `det(ω I₂ - J(0, 0)) = 0`. -/
theorem unrooted_eq36_not_eigenvalue :
    let p := counterexampleStableParams
    let stiffness := equilibriumStiffness p 1 0
    let j0 : Fin (p.numSegments - 1) := ⟨0, by have := p.two_le_numSegments; omega⟩
    let ωPaper := unrootedEq36Candidate p stiffness j0
    let ωTrue := stableJacobianEig p stiffness true j0
    HasFDerivAt (quasiStaticRhs p)
      (Matrix.toLin' (equilibriumJacobian p stiffness)).toContinuousLinearMap 0 ∧
    ((ωPaper • (1 : Matrix (Fin (p.numSegments - 1) ⊕ Fin (p.numSegments - 1))
        (Fin (p.numSegments - 1) ⊕ Fin (p.numSegments - 1)) ℂ)) -
      (equilibriumJacobian p stiffness).map (algebraMap ℝ ℂ)).det = -24 ∧
    ((ωTrue • (1 : Matrix (Fin (p.numSegments - 1) ⊕ Fin (p.numSegments - 1))
        (Fin (p.numSegments - 1) ⊕ Fin (p.numSegments - 1)) ℂ)) -
      (equilibriumJacobian p stiffness).map (algebraMap ℝ ℂ)).det = 0 := by
  dsimp only
  have hN : counterexampleStableParams.numSegments = 2 := by rw [counterexampleStableParams_def]
  have hm : counterexampleStableParams.totalMass = 1 := by rw [counterexampleStableParams_def]
  have hl : counterexampleStableParams.optSegmentLength = 1 := by
    rw [HillMuscleParams.optSegmentLength_def, counterexampleStableParams_def]; norm_num
  have hst : equilibriumStiffness counterexampleStableParams 1 0 = 4 := by
    rw [equilibriumStiffness_def, counterexampleStableParams_def]; norm_num
  refine ⟨hasFDerivAt_quasiStaticRhs_counterexampleStableParams, ?_, ?_⟩
  · have hωPaper : unrootedEq36Candidate counterexampleStableParams 4
        ⟨0, by have := counterexampleStableParams.two_le_numSegments; omega⟩ =
        ((8 * Real.sin (Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
      rw [unrootedEq36Candidate_def]; congr 1
      have hj0 : (⟨0, by have := counterexampleStableParams.two_le_numSegments; omega⟩ :
          Fin (counterexampleStableParams.numSegments - 1)).1 = 0 := rfl
      rw [hj0, hN, hl, hm]; push_cast; ring_nf
    rw [det_sub_counterexample_eq counterexampleStableParams _ hN hl hm, hst, hωPaper]
    push_cast; ring_nf; rw [Complex.I_sq]; norm_num [sin_pi_div_four_sq_complex]
  · have hωTrue : stableJacobianEig counterexampleStableParams 4 true
        ⟨0, by have := counterexampleStableParams.two_le_numSegments; omega⟩ =
        ((4 * Real.sin (Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
      rw [stableJacobianEig_def]; congr 1; congr 1
      have hj0 : (⟨0, by have := counterexampleStableParams.two_le_numSegments; omega⟩ :
          Fin (counterexampleStableParams.numSegments - 1)).1 = 0 := rfl
      rw [hj0, hN, hl, hm]
      rw [show Real.sqrt (((2 - 1 : ℕ) : ℝ) / (1 * 1) * 4) = 2 from by
        rw [show (((2 - 1 : ℕ) : ℝ) / (1 * 1) * 4) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
      simp only [↓reduceIte]; push_cast; ring_nf
    rw [det_sub_counterexample_eq counterexampleStableParams _ hN hl hm, hst, hωTrue]
    push_cast; ring_nf; rw [Complex.I_sq]; norm_num [sin_pi_div_four_sq_complex]

/-- **Counterexample to equation `(A.11)` (`stability-paper.tex:620`)**: on
`counterexampleUnstableParams` (`∂_λ F(1, 0) = -4`), `quasiStaticRhs` is Fréchet differentiable
at `(0, 0)` with Jacobian `equilibriumJacobian p stiffness`, and the un-rooted value `-4 √2` gives
`det(ω I₂ - J(0, 0)) = 24 ≠ 0`, whereas the square-root-corrected eigenvalue
`unstableJacobianEig` (`2 √2`) satisfies `det(ω I₂ - J(0, 0)) = 0`. -/
theorem unrooted_eq37_not_eigenvalue :
    let p := counterexampleUnstableParams
    let stiffness := equilibriumStiffness p (-1) 0
    let j0 : Fin (p.numSegments - 1) := ⟨0, by have := p.two_le_numSegments; omega⟩
    let ωPaper : ℂ := (unrootedEq37Candidate p stiffness j0 : ℂ)
    let ωTrue : ℂ := (unstableJacobianEig p stiffness true j0 : ℂ)
    HasFDerivAt (quasiStaticRhs p)
      (Matrix.toLin' (equilibriumJacobian p stiffness)).toContinuousLinearMap 0 ∧
    ((ωPaper • (1 : Matrix (Fin (p.numSegments - 1) ⊕ Fin (p.numSegments - 1))
        (Fin (p.numSegments - 1) ⊕ Fin (p.numSegments - 1)) ℂ)) -
      (equilibriumJacobian p stiffness).map (algebraMap ℝ ℂ)).det = 24 ∧
    ((ωTrue • (1 : Matrix (Fin (p.numSegments - 1) ⊕ Fin (p.numSegments - 1))
        (Fin (p.numSegments - 1) ⊕ Fin (p.numSegments - 1)) ℂ)) -
      (equilibriumJacobian p stiffness).map (algebraMap ℝ ℂ)).det = 0 := by
  dsimp only
  have hN : counterexampleUnstableParams.numSegments = 2 := by rw [counterexampleUnstableParams_def]
  have hm : counterexampleUnstableParams.totalMass = 1 := by rw [counterexampleUnstableParams_def]
  have hl : counterexampleUnstableParams.optSegmentLength = 1 := by
    rw [HillMuscleParams.optSegmentLength_def, counterexampleUnstableParams_def]; norm_num
  have hst : equilibriumStiffness counterexampleUnstableParams (-1) 0 = -4 := by
    rw [equilibriumStiffness_def, counterexampleUnstableParams_def]; norm_num
  refine ⟨hasFDerivAt_quasiStaticRhs_counterexampleUnstableParams, ?_, ?_⟩
  · have hωPaper : unrootedEq37Candidate counterexampleUnstableParams (-4)
        ⟨0, by have := counterexampleUnstableParams.two_le_numSegments; omega⟩ =
        -8 * Real.sin (Real.pi / 4) := by
      rw [unrootedEq37Candidate_def]
      have hj0 : (⟨0, by have := counterexampleUnstableParams.two_le_numSegments; omega⟩ :
          Fin (counterexampleUnstableParams.numSegments - 1)).1 = 0 := rfl
      rw [hj0, hN, hl, hm]; push_cast; ring_nf
    rw [det_sub_counterexample_eq counterexampleUnstableParams _ hN hl hm, hst, hωPaper]
    norm_cast; ring_nf; norm_num [sin_pi_mul_quarter_sq]
  · have hωTrue : unstableJacobianEig counterexampleUnstableParams (-4) true
        ⟨0, by have := counterexampleUnstableParams.two_le_numSegments; omega⟩ =
        4 * Real.sin (Real.pi / 4) := by
      rw [unstableJacobianEig_def]
      have hj0 : (⟨0, by have := counterexampleUnstableParams.two_le_numSegments; omega⟩ :
          Fin (counterexampleUnstableParams.numSegments - 1)).1 = 0 := rfl
      rw [hj0, hN, hl, hm]
      rw [show Real.sqrt (-(((2 - 1 : ℕ) : ℝ) / (1 * 1) * (-4))) = 2 from by
        rw [show -(((2 - 1 : ℕ) : ℝ) / (1 * 1) * (-4 : ℝ)) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
      simp only [↓reduceIte]; push_cast; ring_nf
    rw [det_sub_counterexample_eq counterexampleUnstableParams _ hN hl hm, hst, hωTrue]
    norm_cast; ring_nf; norm_num [sin_pi_mul_quarter_sq]

/-! ### 2. Duplicate `κ / σ₀` Factor in the Nondimensional Stabilized PDE -/

/-- **Counterexample to equation `(3.4)` (,
`stability-paper.tex:359`)**: on `benchmarkHillMuscleParams` with physiological parameters
`κ = 10⁶` Pa, `σ₀ = 200` kPa, `ν = 0.499`, `χ_{BM} = 0.0015` at `λ = 1.15`, `ε̇ = 0`, the
nondimensionalized force `F / F₀` equals `(1 - χ_{BM}) F̂_{Hill} + χ_{BM} F̂_{NH}` and is
strictly smaller than (hence unequal to) the printed formula
`(1 - χ_{BM}) F̂_{Hill} + χ_{BM} (κ / σ₀) F̂_{NH}` containing a duplicate `κ / σ₀` factor. -/
theorem duplicate_kappa_over_sigma_ne_nondim_stabilizedForce :
    let p := benchmarkHillMuscleParams
    let fHatHill := hillForce p 1.15 0 / p.maxIsometricForce
    let fHatNH :=
      neoHookeanForce p.maxIsometricForce 1000000 200000 0.499 1.15 / p.maxIsometricForce
    stabilizedForce p 1000000 200000 0.499 0.0015 1.15 0 / p.maxIsometricForce =
      (1 - 0.0015) * fHatHill + 0.0015 * fHatNH ∧
    stabilizedForce p 1000000 200000 0.499 0.0015 1.15 0 / p.maxIsometricForce ≠
      (1 - 0.0015) * fHatHill + 0.0015 * (1000000 / 200000) * fHatNH := by
  dsimp only
  set p := benchmarkHillMuscleParams
  set fHatHill := hillForce p 1.15 0 / p.maxIsometricForce
  set fHatNH :=
    neoHookeanForce p.maxIsometricForce 1000000 200000 0.499 1.15 / p.maxIsometricForce
  have heq :
      stabilizedForce p 1000000 200000 0.499 0.0015 1.15 0 / p.maxIsometricForce =
        (1 - 0.0015) * fHatHill + 0.0015 * fHatNH := by
    dsimp [fHatHill, fHatNH]; rw [stabilizedForce_def]; ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hfNH_pos : 0 < fHatNH := by
    have hF : p.maxIsometricForce = 525 := rfl
    dsimp [fHatNH]
    rw [hF, neoHookeanForce_of_one_le _ _ _ _ (by norm_num : (1 : ℝ) ≤ 1.15)]
    have hlog : 0 < Real.log (1.15 : ℝ) := Real.log_pos (by norm_num)
    have hlam : 0 < nondimLameLambda 0.499 := nondimLameLambda_pos (by norm_num) (by norm_num)
    have hmu : 0 < nondimLameMu 0.499 := nondimLameMu_pos (by norm_num)
    rw [show (525 * (1000000 / 200000) * (nondimLameMu 0.499 * 1.15 +
        (nondimLameLambda 0.499 * Real.log 1.15 - nondimLameMu 0.499) / 1.15)) / 525 =
      (5 * (nondimLameMu 0.499 * (1.15 ^ 2 - 1) + nondimLameLambda 0.499 * Real.log 1.15)) /
        1.15 from by field_simp; ring]
    have hsq : (0 : ℝ) < 1.15 ^ 2 - 1 := by norm_num
    positivity
  exact ne_of_lt (by linarith)

/-- **Repaired nondimensional stabilized PDE (,
`stability-paper.tex:359` without duplicate `κ / σ₀`)**: for the convex combination
`F(x, t) = (1 - χ_{BM}) F_{Hill}(x, t) + χ_{BM} F_{NH}(x, t)`, the spatial derivative of the
nondimensional force `F̂ = F / (σ₀ · CSA)` equals
`(1 - χ_{BM}) (L_M^{opt} / (σ₀ · CSA)) ∂_x F_{Hill} + χ_{BM} (L_M^{opt} / (σ₀ · CSA)) ∂_x F_{NH}`,
and the dimensional balance `(ρ₀ · CSA) ∂_t² u = (1 - χ_{BM}) ∂_x F_{Hill} + χ_{BM} ∂_x F_{NH}`
is equivalent to `Re_{MSK} ∂_{t̂}² û = (1 - χ_{BM}) ∂_{x̂} F̂_{Hill} + χ_{BM} ∂_{x̂} F̂_{NH}`. -/
theorem nondim_stabilized_pde_iff
    {volDensity optLength maxStrainRate maxStress csa baseFraction xHat tHat utt FxHill FxNH : ℝ}
    (hL : optLength ≠ 0) (hε : maxStrainRate ≠ 0) (hσ : maxStress ≠ 0) (hcsa : csa ≠ 0)
    {u ut fHill fNH : ℝ → ℝ → ℝ}
    (hu : ∀ t, HasDerivAt (fun s ↦ u (optLength * xHat) s) (ut (optLength * xHat) t) t)
    (hut : HasDerivAt (fun t ↦ ut (optLength * xHat) t) utt (tHat / maxStrainRate))
    (hFHill : HasDerivAt (fun x ↦ fHill x (tHat / maxStrainRate)) FxHill (optLength * xHat))
    (hFNH : HasDerivAt (fun x ↦ fNH x (tHat / maxStrainRate)) FxNH (optLength * xHat)) :
    let fStab : ℝ → ℝ → ℝ := fun x t ↦ (1 - baseFraction) * fHill x t + baseFraction * fNH x t
    HasDerivAt (fun ξ ↦ nondimForce optLength maxStrainRate (maxStress * csa) fStab ξ tHat)
      ((1 - baseFraction) * ((optLength / (maxStress * csa)) * FxHill) +
        baseFraction * ((optLength / (maxStress * csa)) * FxNH)) xHat ∧
    ((volDensity * csa) * utt = (1 - baseFraction) * FxHill + baseFraction * FxNH ↔
      musculoskeletalReynolds volDensity optLength maxStrainRate maxStress *
        deriv (fun τ ↦ deriv (fun s ↦ nondimDisp optLength maxStrainRate u xHat s) τ) tHat =
        (1 - baseFraction) *
          deriv (fun ξ ↦ nondimForce optLength maxStrainRate (maxStress * csa) fHill ξ tHat) xHat +
        baseFraction *
          deriv (fun ξ ↦ nondimForce optLength maxStrainRate (maxStress * csa) fNH ξ tHat)
            xHat) := by
  dsimp only
  set fStab : ℝ → ℝ → ℝ := fun x t ↦ (1 - baseFraction) * fHill x t + baseFraction * fNH x t
  have hFStab : HasDerivAt (fun x ↦ fStab x (tHat / maxStrainRate))
      ((1 - baseFraction) * FxHill + baseFraction * FxNH) (optLength * xHat) :=
    (hFHill.const_mul (1 - baseFraction)).add (hFNH.const_mul baseFraction)
  have hfStabX_raw :
      HasDerivAt (fun ξ ↦ nondimForce optLength maxStrainRate (maxStress * csa) fStab ξ tHat)
        ((optLength / (maxStress * csa)) *
          ((1 - baseFraction) * FxHill + baseFraction * FxNH)) xHat :=
    hasDerivAt_nondimForce_space hFStab
  have hderiv_eq : (optLength / (maxStress * csa)) *
      ((1 - baseFraction) * FxHill + baseFraction * FxNH) =
      (1 - baseFraction) * ((optLength / (maxStress * csa)) * FxHill) +
        baseFraction * ((optLength / (maxStress * csa)) * FxNH) := by
    ring
  have hfStabX :
      HasDerivAt (fun ξ ↦ nondimForce optLength maxStrainRate (maxStress * csa) fStab ξ tHat)
        ((1 - baseFraction) * ((optLength / (maxStress * csa)) * FxHill) +
          baseFraction * ((optLength / (maxStress * csa)) * FxNH)) xHat := by
    rwa [hderiv_eq] at hfStabX_raw
  have hHillX :
      HasDerivAt (fun ξ ↦ nondimForce optLength maxStrainRate (maxStress * csa) fHill ξ tHat)
        ((optLength / (maxStress * csa)) * FxHill) xHat :=
    hasDerivAt_nondimForce_space hFHill
  have hNHX :
      HasDerivAt (fun ξ ↦ nondimForce optLength maxStrainRate (maxStress * csa) fNH ξ tHat)
        ((optLength / (maxStress * csa)) * FxNH) xHat :=
    hasDerivAt_nondimForce_space hFNH
  have hpde := nondim_pde_iff (volDensity := volDensity) hL hε hσ hcsa hu hut hFStab
  dsimp only at hpde
  refine ⟨hfStabX, ?_⟩
  rw [hpde.2.2, hfStabX.deriv, hHillX.deriv, hNHX.deriv]

/-- Unconditional non-degenerate physiological witness instantiating `nondim_stabilized_pde_iff`
on `benchmarkHillMuscleParams` (`κ = 10⁶` Pa, `σ₀ = 200` kPa, `ν = 0.499`, `χ_{BM} = 0.0015`) with
stretch field `λ(x) = 1 + 0.15 (x / L_M^{opt})` (evaluating to `λ = 1.15` at `x̂ = 1`) and
isometric strain rate `ε̇ = 0`, tying `stabilizedForce` directly to the repaired nondimensional
stabilized PDE. -/
theorem witness_nondim_stabilized_pde :
    let p := benchmarkHillMuscleParams
    let volDensity : ℝ := 1060
    let maxStress : ℝ := 200000
    let csa : ℝ := 525 / 200000
    let bulkModulus : ℝ := 1000000
    let nu : ℝ := 0.499
    let baseFraction : ℝ := 0.0015
    let lam : ℝ → ℝ := fun x ↦ 1 + 0.15 * (x / p.optLength)
    let fHill : ℝ → ℝ → ℝ := fun x _ ↦ hillForce p (lam x) 0
    let fNH : ℝ → ℝ → ℝ :=
      fun x _ ↦ neoHookeanForce p.maxIsometricForce bulkModulus maxStress nu (lam x)
    let fStab : ℝ → ℝ → ℝ :=
      fun x _ ↦ stabilizedForce p bulkModulus maxStress nu baseFraction (lam x) 0
    ∃ u : ℝ → ℝ → ℝ,
      (∀ t, u 0 t = 0) ∧
      0 < musculoskeletalReynolds volDensity p.optLength p.maxStrainRate maxStress ∧
      0 < deriv
        (fun ξ ↦ nondimForce p.optLength p.maxStrainRate (maxStress * csa) fStab ξ 1) 1 ∧
      deriv (fun τ ↦ deriv (fun s ↦ nondimDisp p.optLength p.maxStrainRate u 1 s) τ) 1 ≠ 0 ∧
      musculoskeletalReynolds volDensity p.optLength p.maxStrainRate maxStress *
        deriv (fun τ ↦ deriv (fun s ↦ nondimDisp p.optLength p.maxStrainRate u 1 s) τ) 1 =
        (1 - baseFraction) *
          deriv (fun ξ ↦ nondimForce p.optLength p.maxStrainRate (maxStress * csa) fHill ξ 1) 1 +
        baseFraction *
          deriv (fun ξ ↦ nondimForce p.optLength p.maxStrainRate (maxStress * csa) fNH ξ 1) 1 ∧
      musculoskeletalReynolds volDensity p.optLength p.maxStrainRate maxStress *
        deriv (fun τ ↦ deriv (fun s ↦ nondimDisp p.optLength p.maxStrainRate u 1 s) τ) 1 =
        deriv (fun ξ ↦ nondimForce p.optLength p.maxStrainRate (maxStress * csa) fStab ξ 1) 1 := by
  dsimp only
  set p := benchmarkHillMuscleParams
  let volDensity : ℝ := 1060
  let maxStress : ℝ := 200000
  let csa : ℝ := 525 / 200000
  let bulkModulus : ℝ := 1000000
  let nu : ℝ := 0.499
  let baseFraction : ℝ := 0.0015
  let lam : ℝ → ℝ := fun x ↦ 1 + 0.15 * (x / p.optLength)
  let fHill : ℝ → ℝ → ℝ := fun x _ ↦ hillForce p (lam x) 0
  let fNH : ℝ → ℝ → ℝ :=
    fun x _ ↦ neoHookeanForce p.maxIsometricForce bulkModulus maxStress nu (lam x)
  let fStab : ℝ → ℝ → ℝ :=
    fun x _ ↦ stabilizedForce p bulkModulus maxStress nu baseFraction (lam x) 0
  have hL : p.optLength ≠ 0 := ne_of_gt p.optLength_pos
  have hε : p.maxStrainRate ≠ 0 := ne_of_gt p.maxStrainRate_pos
  have hσ : maxStress ≠ 0 := by norm_num [maxStress]
  have hcsa : csa ≠ 0 := by norm_num [csa]
  have hlam_val : lam (p.optLength * 1) = 1.15 := by
    dsimp [lam]
    rw [mul_one, div_self hL]
    norm_num
  have hlam_deriv : HasDerivAt lam (0.15 / p.optLength) (p.optLength * 1) := by
    have hd := ((hasDerivAt_id (p.optLength * 1)).div_const p.optLength).const_mul (0.15 : ℝ)
    have hd1 := (hasDerivAt_const (p.optLength * 1) (1 : ℝ)).add hd
    have hval : (0 : ℝ) + 0.15 * (1 / p.optLength) = 0.15 / p.optLength := by ring
    rwa [hval] at hd1
  let hillStiff : ℝ := p.maxIsometricForce *
    (-2 * (((1.15 : ℝ) - 1) / 0.35 ^ 2) * Real.exp (-(((1.15 : ℝ) - 1) / 0.35) ^ 2) +
      0.08 * Real.exp (4 * ((1.15 : ℝ) - 1)))
  have hHill_lam : HasDerivAt (fun s ↦ hillForce p s 0) hillStiff (lam (p.optLength * 1)) := by
    rw [hlam_val]
    exact benchmarkHillMuscleParams_dip_stiffness_neg.1
  have hFHill : HasDerivAt (fun x ↦ fHill x (1 / p.maxStrainRate))
      (hillStiff * (0.15 / p.optLength)) (p.optLength * 1) :=
    hHill_lam.comp (p.optLength * 1) hlam_deriv
  let nhStiff : ℝ := neoHookeanForceDeriv p.maxIsometricForce bulkModulus maxStress nu 1.15
  have hNH_lam : HasDerivAt (neoHookeanForce p.maxIsometricForce bulkModulus maxStress nu)
      nhStiff (lam (p.optLength * 1)) := by
    rw [hlam_val]
    exact hasDerivAt_neoHookeanForce_of_one_lt p.maxIsometricForce bulkModulus maxStress nu
      (by norm_num)
  have hFNH : HasDerivAt (fun x ↦ fNH x (1 / p.maxStrainRate))
      (nhStiff * (0.15 / p.optLength)) (p.optLength * 1) :=
    hNH_lam.comp (p.optLength * 1) hlam_deriv
  let FxHill : ℝ := hillStiff * (0.15 / p.optLength)
  let FxNH : ℝ := nhStiff * (0.15 / p.optLength)
  let FxStab : ℝ := (1 - baseFraction) * FxHill + baseFraction * FxNH
  have hFxStab_eq : FxStab =
      stabilizedIsometricStiffness p bulkModulus maxStress nu baseFraction hillStiff 1.15 *
        (0.15 / p.optLength) := by
    dsimp [FxStab, FxHill, FxNH, nhStiff]
    rw [stabilizedIsometricStiffness_def]
    ring
  have hFxStab_pos : 0 < FxStab := by
    rw [hFxStab_eq]
    exact mul_pos benchmarkHillMuscleParams_stabilized_stiffness_pos.2
      (div_pos (by norm_num) p.optLength_pos)
  let utt : ℝ := FxStab / (volDensity * csa)
  let u : ℝ → ℝ → ℝ := fun x t ↦ (utt / (2 * p.optLength)) * x * t ^ 2
  let ut : ℝ → ℝ → ℝ := fun x t ↦ (utt / p.optLength) * x * t
  have hu0 : ∀ t, u 0 t = 0 := fun t ↦ by dsimp [u]; ring
  have hu : ∀ t, HasDerivAt (fun s ↦ u (p.optLength * 1) s) (ut (p.optLength * 1) t) t := by
    intro t
    have hpow := (hasDerivAt_pow 2 t).const_mul ((utt / (2 * p.optLength)) * (p.optLength * 1))
    have hfn : (fun s : ℝ ↦ (utt / (2 * p.optLength)) * (p.optLength * 1) * s ^ 2) =
        fun s ↦ u (p.optLength * 1) s := rfl
    have hval : (utt / (2 * p.optLength)) * (p.optLength * 1) * ((2 : ℕ) * t ^ (2 - 1)) =
        ut (p.optLength * 1) t := by
      dsimp [ut]; norm_num; field_simp
    rw [hfn, hval] at hpow
    exact hpow
  have hut : HasDerivAt (fun t ↦ ut (p.optLength * 1) t) utt (1 / p.maxStrainRate) := by
    have hid := (hasDerivAt_id (1 / p.maxStrainRate)).const_mul
      ((utt / p.optLength) * (p.optLength * 1))
    have hfn : (fun t : ℝ ↦ (utt / p.optLength) * (p.optLength * 1) * id t) =
        fun t ↦ ut (p.optLength * 1) t := rfl
    have hval : (utt / p.optLength) * (p.optLength * 1) * 1 = utt := by
      field_simp
    rw [hfn, hval] at hid
    exact hid
  have hpde := nondim_stabilized_pde_iff (volDensity := volDensity)
    (baseFraction := baseFraction) (xHat := 1) (tHat := 1) hL hε hσ hcsa hu hut hFHill hFNH
  dsimp only at hpde
  have hfStab_eq :
      (fun x t ↦ (1 - baseFraction) * fHill x t + baseFraction * fNH x t) = fStab := by
    ext x t
    dsimp [fStab, fHill, fNH]
    rw [stabilizedForce_def]
  have hfStabX :
      HasDerivAt (fun ξ ↦ nondimForce p.optLength p.maxStrainRate (maxStress * csa) fStab ξ 1)
        ((p.optLength / (maxStress * csa)) * FxStab) 1 := by
    have h1 := hpde.1
    rw [hfStab_eq] at h1
    have hval : (1 - baseFraction) * ((p.optLength / (maxStress * csa)) * FxHill) +
        baseFraction * ((p.optLength / (maxStress * csa)) * FxNH) =
        (p.optLength / (maxStress * csa)) * FxStab := by
      dsimp [FxStab]; ring
    rwa [hval] at h1
  have hderiv_u : (fun τ ↦ deriv (fun s ↦ nondimDisp p.optLength p.maxStrainRate u 1 s) τ) =
      fun τ ↦ ut (p.optLength * 1) (τ / p.maxStrainRate) / (p.optLength * p.maxStrainRate) := by
    funext τ
    exact (hasDerivAt_nondimDisp_time (hu (τ / p.maxStrainRate))).deriv
  have huTT : HasDerivAt
      (fun τ ↦ deriv (fun s ↦ nondimDisp p.optLength p.maxStrainRate u 1 s) τ)
      (utt / (p.optLength * p.maxStrainRate ^ 2)) 1 := by
    rw [hderiv_u]
    exact hasDerivAt_nondimDisp_time_second hut
  have hdim : (volDensity * csa) * utt = (1 - baseFraction) * FxHill + baseFraction * FxNH :=
    mul_div_cancel₀ FxStab (by norm_num [volDensity, csa])
  have hpde_eq := hpde.2.mp hdim
  refine ⟨u, hu0, ?_, ?_, ?_, hpde_eq, ?_⟩
  · rw [musculoskeletalReynolds_def]
    norm_num [volDensity, p, maxStress]
  · rw [hfStabX.deriv]
    have hcoeff_pos : 0 < p.optLength / (maxStress * csa) :=
      div_pos p.optLength_pos (mul_pos (by norm_num [maxStress]) (by norm_num [csa]))
    exact mul_pos hcoeff_pos hFxStab_pos
  · rw [huTT.deriv]
    have hvc_pos : 0 < volDensity * csa := by norm_num [volDensity, csa]
    have hutt_pos : 0 < utt := div_pos hFxStab_pos hvc_pos
    have hden_pos : 0 < p.optLength * p.maxStrainRate ^ 2 :=
      mul_pos p.optLength_pos (sq_pos_of_pos p.maxStrainRate_pos)
    exact ne_of_gt (div_pos hutt_pos hden_pos)
  · rw [hpde_eq, hfStabX.deriv]
    have hHillX := hasDerivAt_nondimForce_space (f0 := maxStress * csa) hFHill
    have hNHX := hasDerivAt_nondimForce_space (f0 := maxStress * csa) hFNH
    rw [hHillX.deriv, hNHX.deriv]
    dsimp [FxStab]
    ring

/-! ### 3. Typographical `F₀` in Place of `σ₀` in the `Re_{MSK}` Identity -/

/-- **Counterexample to equation `(2.21)` (`stability-paper.tex:328`)**: with physiological
parameters `ρ₀ = 1060` kg m⁻³, `L = 0.3` m, `ε̇₀ = 5` s⁻¹, `σ₀ = 200000` Pa,
`CSA = 525 / 200000` m², and `F₀ = σ₀ · CSA = 525` N, the printed left-hand side
`ρ₀ L² ε̇₀² / F₀` is unequal to `ρ₀ L² ε̇₀ / (σ₀ / ε̇₀)`, whereas replacing `ρ₀` by
`ρ₀,L = ρ₀ · CSA` gives the dimensionally consistent identity
`((ρ₀ · CSA) L² ε̇₀²) / F₀ = Re_{MSK}`. -/
theorem reynolds_printed_lhs_ne_rhs :
    let ρ₀ : ℝ := 1060
    let L : ℝ := 0.3
    let epsDot0 : ℝ := 5
    let σ₀ : ℝ := 200000
    let csa : ℝ := 525 / 200000
    let F₀ : ℝ := σ₀ * csa
    ρ₀ * L ^ 2 * epsDot0 ^ 2 / F₀ ≠ ρ₀ * L ^ 2 * epsDot0 / (σ₀ / epsDot0) ∧
    ((ρ₀ * csa) * L ^ 2 * epsDot0 ^ 2) / F₀ = musculoskeletalReynolds ρ₀ L epsDot0 σ₀ := by
  dsimp only
  refine ⟨by norm_num, ?_⟩
  exact nondimInertialCoeff_eq_musculoskeletalReynolds 1060 0.3 5 200000 (525 / 200000)
    (by norm_num)

/-! ### 4. Off-Equilibrium Spatial Force Jacobian Discrepancies -/

/-- Printed off-equilibrium spatial force Jacobian `(∂F/∂u)_{i,j}` in equation `(A.6)`
(`stability-paper.tex:570–578`), which omits the subdiagonal `j = i - 1` and prints `λ_i`
instead of `λ_{i+1}` on the superdiagonal `j = i + 1`. -/
noncomputable def printedSpatialForceJacobian (p : HillMuscleParams)
    (segStiff : Fin p.numSegments → ℝ) :
    Matrix (Fin (p.numSegments - 1)) (Fin (p.numSegments - 1)) ℝ :=
  Matrix.of fun i j ↦
    if j = i then
      -(segStiff ⟨i.1 + 1, by omega⟩ + segStiff ⟨i.1, by omega⟩) / p.optSegmentLength
    else if j.1 = i.1 + 1 then segStiff ⟨i.1, by omega⟩ / p.optSegmentLength
    else 0

theorem printedSpatialForceJacobian_def (p : HillMuscleParams)
    (segStiff : Fin p.numSegments → ℝ) :
    printedSpatialForceJacobian p segStiff =
      Matrix.of fun i j ↦
        if j = i then
          -(segStiff ⟨i.1 + 1, by omega⟩ + segStiff ⟨i.1, by omega⟩) / p.optSegmentLength
        else if j.1 = i.1 + 1 then segStiff ⟨i.1, by omega⟩ / p.optSegmentLength
        else 0 := by rfl

@[simp]
theorem printedSpatialForceJacobian_apply (p : HillMuscleParams)
    (segStiff : Fin p.numSegments → ℝ) (i j : Fin (p.numSegments - 1)) :
    printedSpatialForceJacobian p segStiff i j =
      if j = i then
        -(segStiff ⟨i.1 + 1, by omega⟩ + segStiff ⟨i.1, by omega⟩) / p.optSegmentLength
      else if j.1 = i.1 + 1 then segStiff ⟨i.1, by omega⟩ / p.optSegmentLength
      else 0 := by rfl

/-- Genuine 3-segment `HillMuscleParams` witness (`N = 3`, `m = 2`, `L_M^{opt} = 3`,
`l_s^{opt} = 1`, `F₀ = 1`, `λ_M = 1`) with quadratic active curve `F_A(λ) = λ²`, so
`∂_λ F(λ, 0) = 2 λ` depends non-trivially on the local segment stretch `λ`. -/
def counterexampleThreeSegParams : HillMuscleParams :=
  ⟨3, 2, 3, 1, 1, 1, fun stretch ↦ stretch ^ 2, fun _ ↦ 0, fun _ ↦ 1, by norm_num,
    zero_lt_two, by norm_num, zero_lt_one, zero_lt_one, zero_lt_one⟩

theorem counterexampleThreeSegParams_def :
    counterexampleThreeSegParams =
      ⟨3, 2, 3, 1, 1, 1, fun stretch ↦ stretch ^ 2, fun _ ↦ 0, fun _ ↦ 1, by norm_num,
        zero_lt_two, by norm_num, zero_lt_one, zero_lt_one, zero_lt_one⟩ := by rfl

@[simp]
theorem counterexampleThreeSegParams_numSegments :
    counterexampleThreeSegParams.numSegments = 3 := by rfl

/-- **Counterexample to equation `(A.6)` (`stability-paper.tex:570–578`)**: on the 3-segment
quadratic witness `counterexampleThreeSegParams` (`l_s^{opt} = 1`, `∂_λ F(λ, 0) = 2 λ`):
1. At equilibrium `x = 0` (`segStiff = fun _ ↦ 2`), `quasiStaticRhs` is Fréchet differentiable
   with Jacobian `quasiStaticJacobian p (fun _ ↦ 2)`, and at subdiagonal entry `(⟨1, _⟩, ⟨0, _⟩)`
   the true Jacobian `spatialForceJacobian` has entry `2` whereas `printedSpatialForceJacobian`
   has entry `0` (hence `printedSpatialForceJacobian ≠ spatialForceJacobian` and
   `printedSpatialForceJacobian ≠ (2 / l_s^{opt}) • D₀`).
2. At inhomogeneous displacement `u = ![0, 1]` (`λ_1 = 1, λ_2 = 2, λ_3 = 0`), `quasiStaticRhs` is
   Fréchet differentiable at `xInhom = Sum.elim u 0` with `segStiff k = 2 λ_{k+1}`, and at
   superdiagonal entry `(⟨0, _⟩, ⟨1, _⟩)` the true Jacobian `spatialForceJacobian` has entry `4`
   whereas `printedSpatialForceJacobian` has entry `2`. -/
theorem printed_offEquilibrium_jacobian_ne_true_fderiv :
    let p := counterexampleThreeSegParams
    let i0 : Fin (p.numSegments - 1) := ⟨0, by have := p.two_le_numSegments; omega⟩
    let i1 : Fin (p.numSegments - 1) :=
      ⟨1, by rw [counterexampleThreeSegParams_numSegments]; decide⟩
    let segStiffEq : Fin p.numSegments → ℝ := fun _ ↦ 2
    let u : Fin (p.numSegments - 1) → ℝ :=
      ![0, 1] ∘ Fin.cast (by rw [counterexampleThreeSegParams_numSegments])
    let xInhom : MuscleState p.numSegments := Sum.elim u 0
    let segStiffInhom : Fin p.numSegments → ℝ := fun k ↦ 2 * segmentStretch p u k
    (HasFDerivAt (quasiStaticRhs p)
        (Matrix.toLin' (quasiStaticJacobian p segStiffEq)).toContinuousLinearMap 0 ∧
      spatialForceJacobian p segStiffEq i1 i0 = 2 ∧
      printedSpatialForceJacobian p segStiffEq i1 i0 = 0 ∧
      printedSpatialForceJacobian p segStiffEq ≠ spatialForceJacobian p segStiffEq ∧
      printedSpatialForceJacobian p segStiffEq ≠
        (2 / p.optSegmentLength) • secondDiffMatrix (p.numSegments - 1) ℝ) ∧
    (segmentStretch p u ⟨0, by have := p.two_le_numSegments; omega⟩ = 1 ∧
      segmentStretch p u ⟨1, by rw [counterexampleThreeSegParams_numSegments]; decide⟩ = 2 ∧
      segmentStretch p u ⟨2, by rw [counterexampleThreeSegParams_numSegments]; decide⟩ = 0 ∧
      HasFDerivAt (quasiStaticRhs p)
        (Matrix.toLin' (quasiStaticJacobian p segStiffInhom)).toContinuousLinearMap xInhom ∧
      spatialForceJacobian p segStiffInhom i0 i1 = 4 ∧
      printedSpatialForceJacobian p segStiffInhom i0 i1 = 2 ∧
      printedSpatialForceJacobian p segStiffInhom ≠ spatialForceJacobian p segStiffInhom) := by
  dsimp only
  set p := counterexampleThreeSegParams
  have hp : p = counterexampleThreeSegParams := rfl
  have hl : p.optSegmentLength = 1 := by
    rw [HillMuscleParams.optSegmentLength_def, hp, counterexampleThreeSegParams_def]; norm_num
  have hstretch : p.overallStretch = 1 := by rw [hp, counterexampleThreeSegParams_def]
  have hFV0 : p.forceVelocity 0 = 1 := by rw [hp, counterexampleThreeSegParams_def]
  have hF : p.maxIsometricForce = 1 := by rw [hp, counterexampleThreeSegParams_def]
  have hFA : ∀ stretch : ℝ, HasDerivAt p.forceActive (2 * stretch) stretch := by
    intro stretch
    have hpow := hasDerivAt_pow 2 stretch
    rw [show ((2 : ℕ) : ℝ) * stretch ^ (2 - 1) = 2 * stretch by norm_num] at hpow
    rwa [hp, counterexampleThreeSegParams_def]
  have hFP : ∀ stretch : ℝ, HasDerivAt p.forcePassive 0 stretch := by
    intro stretch; rw [hp, counterexampleThreeSegParams_def]; exact hasDerivAt_const stretch (0 : ℝ)
  let i0 : Fin (p.numSegments - 1) := ⟨0, by have := p.two_le_numSegments; omega⟩
  let i1 : Fin (p.numSegments - 1) :=
    ⟨1, by rw [counterexampleThreeSegParams_numSegments]; decide⟩
  let segStiffEq : Fin p.numSegments → ℝ := fun _ ↦ 2
  let u : Fin (p.numSegments - 1) → ℝ :=
    ![0, 1] ∘ Fin.cast (by rw [counterexampleThreeSegParams_numSegments])
  let xInhom : MuscleState p.numSegments := Sum.elim u 0
  let segStiffInhom : Fin p.numSegments → ℝ := fun k ↦ 2 * segmentStretch p u k
  have hne01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  have hne10 : i1 ≠ i0 := hne01.symm
  have heq01 : i1.1 = i0.1 + 1 := by simp [i0, i1]
  have hfderiv0 : HasFDerivAt (quasiStaticRhs p)
      (Matrix.toLin' (quasiStaticJacobian p segStiffEq)).toContinuousLinearMap 0 := by
    have h0 := hasFDerivAt_quasiStaticRhs_zero p (hFA p.overallStretch)
      (hFP p.overallStretch) hFV0
    have hst : equilibriumStiffness p (2 * p.overallStretch) 0 = 2 := by
      rw [equilibriumStiffness_def, hstretch, hF]; norm_num
    rwa [hst, ← quasiStaticJacobian_const_eq_equilibriumJacobian] at h0
  have htrue21 : spatialForceJacobian p segStiffEq i1 i0 = 2 := by
    rw [spatialForceJacobian_apply]; simp [hne01, heq01, segStiffEq, hl]
  have hprint21 : printedSpatialForceJacobian p segStiffEq i1 i0 = 0 := by
    rw [printedSpatialForceJacobian_apply]
    simp [hne01, show ¬ (i0.1 = i1.1 + 1) by simp [i0, i1]]
  have hmat_ne_eq :
      printedSpatialForceJacobian p segStiffEq ≠ spatialForceJacobian p segStiffEq := by
    intro h; have h21 := congrArg (fun M ↦ M i1 i0) h
    rw [hprint21, htrue21] at h21; norm_num at h21
  have hmat_ne_D0 : printedSpatialForceJacobian p segStiffEq ≠
      (2 / p.optSegmentLength) • secondDiffMatrix (p.numSegments - 1) ℝ := by
    rwa [← spatialForceJacobian_const p 2]
  have hu0 : u ⟨0, by have := p.two_le_numSegments; omega⟩ = 0 := rfl
  have hu1 : u ⟨1, by rw [counterexampleThreeSegParams_numSegments]; decide⟩ = 1 := rfl
  have hlam0 : segmentStretch p u ⟨0, by have := p.two_le_numSegments; omega⟩ = 1 := by
    rw [segmentStretch_zero, hu0, hl, hstretch]; norm_num
  have hlam1 :
      segmentStretch p u ⟨1, by rw [counterexampleThreeSegParams_numSegments]; decide⟩ = 2 := by
    have hlt1 : (1 : ℕ) < p.numSegments - 1 := by
      rw [hp, counterexampleThreeSegParams_numSegments]; omega
    change segmentStretch p u ⟨1, by omega⟩ = 2
    rw [segmentStretch_interior p u 1 le_rfl hlt1]
    have ha : (⟨1, hlt1⟩ : Fin (p.numSegments - 1)) = i1 := rfl
    have hb : (⟨1 - 1, by omega⟩ : Fin (p.numSegments - 1)) = i0 := rfl
    rw [ha, hb, hu1, hu0, hl, hstretch]; norm_num
  have hlam2 :
      segmentStretch p u ⟨2, by rw [counterexampleThreeSegParams_numSegments]; decide⟩ = 0 := by
    have hidx : (⟨2, by rw [counterexampleThreeSegParams_numSegments]; decide⟩ :
        Fin p.numSegments) =
        ⟨p.numSegments - 1, by have := p.two_le_numSegments; omega⟩ := by ext; simp [p]
    have hb : (⟨p.numSegments - 2, by have := p.two_le_numSegments; omega⟩ :
        Fin (p.numSegments - 1)) = i1 := by ext; simp [p, i1]
    rw [hidx, segmentStretch_last p u, hb, hu1, hl, hstretch]; norm_num
  have hfderivInhom : HasFDerivAt (quasiStaticRhs p)
      (Matrix.toLin' (quasiStaticJacobian p segStiffInhom)).toContinuousLinearMap xInhom := by
    have hx_u : (fun j : Fin (p.numSegments - 1) ↦ xInhom (Sum.inl j)) = u := rfl
    have hInhom := hasFDerivAt_quasiStaticRhs p xInhom
      (fun k ↦ hFA (segmentStretch p (fun j ↦ xInhom (Sum.inl j)) k))
      (fun k ↦ hFP (segmentStretch p (fun j ↦ xInhom (Sum.inl j)) k)) hFV0
    have hst_eq :
        (fun k ↦ equilibriumStiffness p
          (2 * segmentStretch p (fun j ↦ xInhom (Sum.inl j)) k) 0) = segStiffInhom := by
      funext k; rw [hx_u, equilibriumStiffness_def, hF]; dsimp [segStiffInhom]; ring
    rwa [hst_eq] at hInhom
  have htrue12 : spatialForceJacobian p segStiffInhom i0 i1 = 4 := by
    rw [spatialForceJacobian_apply]; simp only [hne10, ↓reduceIte, heq01]
    have hidx : (⟨i0.1 + 1, by omega⟩ : Fin p.numSegments) =
        ⟨1, by rw [counterexampleThreeSegParams_numSegments]; decide⟩ := by ext; simp [i0]
    dsimp [segStiffInhom]; rw [hidx, hlam1, hl]; norm_num
  have hprint12 : printedSpatialForceJacobian p segStiffInhom i0 i1 = 2 := by
    rw [printedSpatialForceJacobian_apply]; simp only [hne10, ↓reduceIte, heq01]
    have hidx : (⟨i0.1, by omega⟩ : Fin p.numSegments) =
        ⟨0, by have := p.two_le_numSegments; omega⟩ := by ext; simp [i0]
    dsimp [segStiffInhom]; rw [hidx, hlam0, hl]; norm_num
  have hmat_ne_inhom :
      printedSpatialForceJacobian p segStiffInhom ≠ spatialForceJacobian p segStiffInhom := by
    intro h; have h12 := congrArg (fun M ↦ M i0 i1) h
    rw [hprint12, htrue12] at h12; norm_num at h12
  exact ⟨⟨hfderiv0, htrue21, hprint21, hmat_ne_eq, hmat_ne_D0⟩,
    ⟨hlam0, hlam1, hlam2, hfderivInhom, htrue12, hprint12, hmat_ne_inhom⟩⟩

end Papers.arxiv_2601_05275
