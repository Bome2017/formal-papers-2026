module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyu Zhu, Xiaochen Zhang, Qingchun Hou,
   "Convex-SKM-Net: Low-Latency Block Halfspace Corrections for Neural Convex Constraint
   Satisfaction", arXiv:2610.38197 (v1), https://arxiv.org/abs/2610.38197. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38197.ExactProjection
public import Papers.arxiv_2610_38197.OuterConvergence

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Concrete Intended-Domain Instantiations and Joint-Hypothesis Verification

Verifies on concrete non-degenerate convex constraint systems in multi-dimensional Euclidean space
(`q = 2`, `m = 3`, `b = 2`, and affine-equality lifted `n = 3, p = 1, q = 2`) that all hypotheses
of the paper's headline theorems (`progress_at_finite_dual_depth`,
`main_convergence_and_slater_linear_rate`, `fixedPoints_outerStep_eq_feasibleSet`,
`local_quadratic_infeasibility_decrease`, and `convexSKMRepair_eq_feasible_and_status`) are jointly
satisfied simultaneously without vacuity.

## Main declarations

- **Concrete nonlinear convex constraint system on `ℝ^2` (`m = 3`, `b = 2`)**:
  `witnessConstraint`, `witnessSubgrad`, `witness_convexOn`, `witness_mem_hilbertSubdiff`,
  `witness_slater`, `witness_infeasible_start`, `witness_finite_depth_progress_instantiation`,
  `witness_main_convergence_instantiation`, `witness_fixedPoints_instantiation`.
- **Concrete `C^2` local quadratic convergence witness on `ℝ^2` (`m = 3`, `b = 2`)**:
  `witness_local_quadratic_instantiation`.
- **Concrete mobility-equipped Algorithm 1 instantiation (`n = 3, p = 1, q = 2`)**:
  `witness_algorithm1_mobility_instantiation`.

## Source correspondence

Instantiates the theoretical guarantees of `arXiv:2610.38197v1` (`\label{thm:inexact-main}`, and
`\label{prop:local-quadratic}`) on concrete
multi-dimensional affine and quadratic convex constraint systems.

## Formalization Notes

None.
-/

public section

open Set BigOperators Matrix Filter
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2610_38197

section ConcreteSlaterConvergenceWitness

/-- Three convex constraints on `ℝ^2`:
`h_0(z) = z_0 - 1`, `h_1(z) = z_1 - 1`, and `h_2(z) = ‖z‖^2 - 2`, defining the nonempty
intersection of two halfspaces and a Euclidean disk of radius `√2`. -/
noncomputable def witnessConstraint : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0 => affineResidual (WithLp.toLp 2 ![1, 0]) (-1)
  | 1 => affineResidual (WithLp.toLp 2 ![0, 1]) (-1)
  | 2 => sqNormResidual (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 2

/-- Analytic subgradient oracle for `witnessConstraint`: `(1, 0)`, `(0, 1)`, and `2 z`. -/
noncomputable def witnessSubgrad : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0 => fun _ ↦ WithLp.toLp 2 ![1, 0]
  | 1 => fun _ ↦ WithLp.toLp 2 ![0, 1]
  | 2 => sqNormSubgradient (1 : Matrix (Fin 2) (Fin 2) ℝ) 0

/-- Every component of `witnessConstraint` is convex on `ℝ^2`. -/
theorem witness_convexOn (i : Fin 3) : ConvexOn ℝ Set.univ (witnessConstraint i) := by
  fin_cases i
  · exact convexOn_affineResidual _ _
  · exact convexOn_affineResidual _ _
  · exact convexOn_sqNormResidual 1 0 2

/-- `witnessSubgrad` is a valid Hilbert subgradient of `witnessConstraint` everywhere on `ℝ^2`. -/
theorem witness_mem_hilbertSubdiff (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    witnessSubgrad i z ∈ Optimization.hilbertSubdiff (witnessConstraint i) z := by
  fin_cases i
  · exact mem_hilbertSubdiff_affineResidual _ _ z
  · exact mem_hilbertSubdiff_affineResidual _ _ z
  · exact mem_hilbertSubdiff_sqNormResidual 1 0 2 z

/-- Strict Slater point `z̄ = (0, 0)` satisfies `witnessConstraint i 0 ≤ -1` for all `i : Fin 3`. -/
theorem witness_slater : ∀ i : Fin 3, witnessConstraint i 0 ≤ -1 := by
  intro i
  fin_cases i
  · change affineResidual (WithLp.toLp 2 ![1, 0]) (-1) 0 ≤ -1
    simp [affineResidual_apply]
  · change affineResidual (WithLp.toLp 2 ![0, 1]) (-1) 0 ≤ -1
    simp [affineResidual_apply]
  · change sqNormResidual (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 2 0 ≤ -1
    rw [sqNormResidual_def]
    simp

/-- Infeasible initial point `z^0 = (2, 2)` violates the constraints. -/
theorem witness_infeasible_start :
    WithLp.toLp 2 ![2, 2] ∉ feasibleSet witnessConstraint := by
  rw [mem_feasibleSet_iff]
  intro hall
  have h0 := hall 0
  change affineResidual (WithLp.toLp 2 ![1, 0]) (-1) (WithLp.toLp 2 ![2, 2]) ≤ 0 at h0
  rw [affineResidual_apply] at h0
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0
  linarith

/-- **Non-vacuous instantiation of Theorem `thm:inexact-main` (`progress_at_finite_dual_depth`)**
on `witnessConstraint` at `z = (2, 2)` with block `idx = ![0, 2]`, `T = 3`, `L_B = 2`: `E_B > 0`
and one finite-depth Dual PGD step strictly decreases squared distance to every feasible point. -/
theorem witness_finite_depth_progress_instantiation :
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
    let a : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ witnessSubgrad i z
    let idx : Fin 2 → Fin 3 := ![0, 2]
    let U := blockMatrix (fullRowMatrix 0 a) idx
    let s := blockVec (fullResidual 0 witnessConstraint a z) idx
    let lamT := dualPGD U s (1 / (2 : ℝ)) 3
    let cBT := dualProgress U s lamT
    0 < blockEnergy s ∧
    blockEnergy s * max ((2 : ℝ)⁻¹) ((blockRayleigh U s + (2 : ℝ) / 3)⁻¹) ≤ cBT ∧
    ∀ zStar ∈ feasibleSet witnessConstraint,
      ‖(z + primalDisp U lamT) - zStar‖ ^ 2 ≤ ‖z - zStar‖ ^ 2 - cBT := by
  dsimp only
  set z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
  set a : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ witnessSubgrad i z
  set idx : Fin 2 → Fin 3 := ![0, 2]
  set U := blockMatrix (fullRowMatrix 0 a) idx
  set s := blockVec (fullResidual 0 witnessConstraint a z) idx
  have ha0 : a 0 ≠ 0 := by
    intro h0
    have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [a, witnessSubgrad] at hk
  have hs0 : 0 < s 0 := by
    rw [show s 0 = fullResidual 0 witnessConstraint a z 0 by simp [s, idx, blockVec_apply],
      fullResidual_apply, normalizedResidual_of_pos _ (normDenom_pos_of_ne_zero 0 ha0)]
    have hz0 : 0 < witnessConstraint 0 z := by
      change 0 < affineResidual (WithLp.toLp 2 ![1, 0]) (-1) z
      rw [affineResidual_apply]
      simp [z, PiLp.inner_apply, Fin.sum_univ_two]
    exact div_pos hz0 (normDenom_pos_of_ne_zero 0 ha0)
  have hE : 0 < blockEnergy s := (blockEnergy_pos_iff s).mpr ⟨0, hs0⟩
  have hL : gramMaxEig U ≤ (2 : ℝ) :=
    (gramMaxEig_le_gramInfNorm U).trans (gramInfNorm_blockMatrix_fullRowMatrix_le 0 a idx)
  have hz0_feas : (0 : EuclideanSpace ℝ (Fin 2)) ∈ feasibleSet witnessConstraint :=
    mem_feasibleSet_iff.mpr fun i ↦ (witness_slater i).trans (by norm_num)
  have hmain0 := progress_at_finite_dual_depth 0 idx (L_B := 2) (T := 3)
    (witness_mem_hilbertSubdiff z) hz0_feas hE (by decide) hL
  refine ⟨hE, by simpa using hmain0.2, fun zStar hzStar ↦ ?_⟩
  exact (progress_at_finite_dual_depth 0 idx (L_B := 2) (T := 3)
    (witness_mem_hilbertSubdiff z) hzStar hE (by decide) hL).1

/-- **Non-vacuous instantiation of `main_convergence_and_slater_linear_rate`** on the nonlinear
3-constraint system `witnessConstraint` in `ℝ^2` with
block size `b = 2 < m = 3`, inner corrections `S = 2`, dual depth `T = 3`, and step-size bound
`L_B = L̄ = b = 2`: all hypotheses hold simultaneously, the outer iterates converge to a feasible
point in `Ω`, and the Slater linear rate `0 < γ ≤ 1` holds unconditionally along the trajectory
from `z^0 = (2, 2)`. -/
theorem witness_main_convergence_instantiation :
    let z0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
    let z := outerIter 0 witnessConstraint witnessSubgrad
      (fun _ _ δ ↦ topBSelection δ (by decide : 2 ≤ 3))
      (fun _ _ _ ↦ 1 / (2 : ℝ)) (fun _ _ ↦ 3) (fun _ ↦ 2) z0
    let M : ℝ := 4 * Real.sqrt 2
    let κ2 : ℝ := M * ‖z0 - 0‖ / 1
    let γ : ℝ := (2 : ℝ) / ((3 : ℝ) * 2 * κ2 ^ 2)
    (∃ zStar ∈ feasibleSet witnessConstraint, Tendsto z atTop (𝓝 zStar)) ∧
    0 < γ ∧ γ ≤ 1 ∧
    ∀ K : ℕ, (Metric.infDist (z K) (feasibleSet witnessConstraint)) ^ 2 ≤
      (1 - γ) ^ K * (Metric.infDist z0 (feasibleSet witnessConstraint)) ^ 2 := by
  dsimp only
  set z0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
  set z := outerIter 0 witnessConstraint witnessSubgrad
    (fun _ _ δ ↦ topBSelection δ (by decide : 2 ≤ 3))
    (fun _ _ _ ↦ 1 / (2 : ℝ)) (fun _ _ ↦ 3) (fun _ ↦ 2) z0
  have h0mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ feasibleSet witnessConstraint :=
    mem_feasibleSet_iff.mpr fun i ↦ (witness_slater i).trans (by norm_num)
  have hne : (feasibleSet witnessConstraint).Nonempty := ⟨0, h0mem⟩
  have hL : ∀ (k t : ℕ) (idx : Fin 2 → Fin 3),
      let U := blockMatrix (fullRowMatrix 0 (fun i ↦ witnessSubgrad i (z k))) idx
      0 < (2 : ℝ) ∧ gramMaxEig U ≤ (2 : ℝ) ∧ (2 : ℝ) ≤ (2 : ℝ) := fun k _ idx ↦
    ⟨by norm_num, (gramMaxEig_le_gramInfNorm _).trans
      (gramInfNorm_blockMatrix_fullRowMatrix_le 0 (fun i ↦ witnessSubgrad i (z k)) idx), le_rfl⟩
  have hfejer : Metric.IsFejerMonotone (feasibleSet witnessConstraint) z := by
    refine isFejerMonotone_outerIter (fun k i ↦ witness_mem_hilbertSubdiff (z k) i) ?_
    intro k t _
    dsimp only
    set idx := innerStepIdx (fullRowMatrix 0 (fun i ↦ witnessSubgrad i (z k)))
      (fullResidual 0 witnessConstraint (fun i ↦ witnessSubgrad i (z k)) (z k)) (z k)
      (fun _ δ ↦ topBSelection δ (by decide : 2 ≤ 3)) (fun _ _ ↦ 1 / (2 : ℝ)) (fun _ ↦ 3)
      (fun _ ↦ 1) t
    rw [innerStepMatrix_def]
    intro hG
    have hρ_pos : 0 < gramMaxEig (blockMatrix (fullRowMatrix 0 (fun i ↦ witnessSubgrad i (z k)))
        idx) := gramMaxEig_pos_of_ne_zero hG
    have hρ_le : gramMaxEig (blockMatrix (fullRowMatrix 0 (fun i ↦ witnessSubgrad i (z k))) idx) ≤
        (2 : ℝ) := (hL k t idx).2.1
    refine ⟨by norm_num, ?_⟩
    rw [lt_div_iff₀ hρ_pos]
    linarith
  have hz0_norm : ‖z0 - (0 : EuclideanSpace ℝ (Fin 2))‖ = 2 * Real.sqrt 2 := by
    rw [sub_zero, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, z0, Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have h8 : |(2 : ℝ)| ^ 2 + |(2 : ℝ)| ^ 2 = (2 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [h8, Real.sqrt_sq (by positivity)]
  have hzk_norm : ∀ k, ‖z k‖ ≤ 2 * Real.sqrt 2 := fun k ↦ by
    have hdist := hfejer.dist_le_of_le h0mem (Nat.zero_le k)
    rw [dist_eq_norm, sub_zero, dist_eq_norm, show z 0 = z0 from outerIter_zero ..,
      hz0_norm] at hdist
    exact hdist
  have hMbound : ∀ k i, 0 < witnessConstraint i (z k) →
      ‖witnessSubgrad i (z k)‖ ≤ 4 * Real.sqrt 2 := by
    intro k i _
    have hsqrt2 : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    fin_cases i
    · change ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ≤ 4 * Real.sqrt 2
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have h1 : |(1 : ℝ)| ^ 2 + |(0 : ℝ)| ^ 2 = 1 := by norm_num
      rw [h1, Real.sqrt_one]
      linarith
    · change ‖(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))‖ ≤ 4 * Real.sqrt 2
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have h1 : |(0 : ℝ)| ^ 2 + |(1 : ℝ)| ^ 2 = 1 := by norm_num
      rw [h1, Real.sqrt_one]
      linarith
    · change ‖sqNormSubgradient (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (z k)‖ ≤ 4 * Real.sqrt 2
      have hsg : sqNormSubgradient (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (z k) = (2 : ℝ) • z k := by
        rw [sqNormSubgradient_def]
        simp
      rw [hsg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith [hzk_norm k]
  have hmain := main_convergence_and_slater_linear_rate
    (h := witnessConstraint) (a := witnessSubgrad)
    (select := fun _ _ δ ↦ topBSelection δ (by decide : 2 ≤ 3))
    (L := fun _ _ _ ↦ (2 : ℝ)) (S := 2) (T := 3) (Lbar := 2) (M := 4 * Real.sqrt 2) (z0 := z0)
    (by decide) (by decide) (by norm_num) witness_convexOn hne
    (fun k i ↦ witness_mem_hilbertSubdiff (z k) i) (by positivity) hMbound
    (fun _ δ ↦ isTopBSelection_topBSelection δ (by decide)) hL
  exact ⟨hmain.1, hmain.2.1 witness_infeasible_start 0 (by norm_num) witness_slater⟩

/-- **Non-vacuous instantiation of `fixedPoints_outerStep_eq_feasibleSet`** on `witnessConstraint`
with constant normalized step size `1 / 2`. -/
theorem witness_fixedPoints_instantiation :
    Function.fixedPoints (outerStep 0 witnessConstraint witnessSubgrad
      (fun _ δ ↦ topBSelection δ (by decide : 2 ≤ 3))
      (fun _ _ ↦ (1 / 2 : ℝ)) (fun _ ↦ 3) 2) = feasibleSet witnessConstraint := by
  have hne : (feasibleSet witnessConstraint).Nonempty :=
    ⟨0, mem_feasibleSet_iff.mpr fun i ↦ (witness_slater i).trans (by norm_num)⟩
  refine fixedPoints_outerStep_eq_feasibleSet hne witness_mem_hilbertSubdiff
    (fun δ ↦ isTopBSelection_topBSelection δ (by decide)) (fun z t ↦ ?_) (by decide) (by decide)
  dsimp only
  refine ⟨by norm_num, fun hG ↦ ⟨by norm_num, ?_⟩⟩
  have hρ_pos : 0 < gramMaxEig _ := gramMaxEig_pos_of_ne_zero hG
  have hρ_le : gramMaxEig (innerStepMatrix (fullRowMatrix 0 (fun i ↦ witnessSubgrad i z))
      (fullResidual 0 witnessConstraint (fun i ↦ witnessSubgrad i z) z) z
      (fun _ δ ↦ topBSelection δ (by decide : 2 ≤ 3)) (fun _ _ ↦ (1 / 2 : ℝ)) (fun _ ↦ 3)
      (fun _ ↦ 1) t) ≤ 2 := by
    rw [innerStepMatrix_def]
    exact (gramMaxEig_le_gramInfNorm _).trans (gramInfNorm_blockMatrix_fullRowMatrix_le 0 _ _)
  rw [lt_div_iff₀ hρ_pos]
  linarith

end ConcreteSlaterConvergenceWitness

section ConcreteAlgorithm1AndLocalQuadratic

/-- **Non-vacuous instantiation of `local_quadratic_infeasibility_decrease`** on a 3-constraint
2D convex system (`h_0(z) = z_0`,
`h_1(z) = z_1`, `h_2(z) = z_0 + z_1 - 2`) at the boundary corner `z^⋆ = (0, 0)` where `I^⋆ = {0, 1}`
has two active constraints and `h_2` has strict slack `-2 < 0`. -/
theorem witness_local_quadratic_instantiation :
    let h : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ
      | 0 => affineResidual (WithLp.toLp 2 ![1, 0]) 0
      | 1 => affineResidual (WithLp.toLp 2 ![0, 1]) 0
      | 2 => affineResidual (WithLp.toLp 2 ![1, 1]) (-2)
    let zStar : EuclideanSpace ℝ (Fin 2) := 0
    activeSet h zStar = {0, 1} ∧
    ∃ δ > 0, δ ≤ 1 ∧
      ∀ (z : EuclideanSpace ℝ (Fin 2)) (a : Fin 3 → EuclideanSpace ℝ (Fin 2))
        (idx : Fin 2 → Fin 3),
        z ∈ Metric.ball zStar δ →
        (∀ i, a i ∈ Optimization.hilbertSubdiff (h i) z) →
        (∀ i ∈ activeSet h zStar, i ∈ Set.range idx) →
        let U := blockMatrix (fullRowMatrix 0 a) idx
        let s := blockVec (fullResidual 0 h a z) idx
        let zNext := z + exactBlockProj U s
        zNext ∈ Metric.ball zStar δ ∧
          Metric.infDist zNext (feasibleSet h) ≤
            (Real.sqrt 2 * 1 / 2) * (Metric.infDist z (feasibleSet h)) ^ 2 := by
  dsimp only
  let h : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ
    | 0 => affineResidual (WithLp.toLp 2 ![1, 0]) 0
    | 1 => affineResidual (WithLp.toLp 2 ![0, 1]) 0
    | 2 => affineResidual (WithLp.toLp 2 ![1, 1]) (-2)
  let zStar : EuclideanSpace ℝ (Fin 2) := 0
  have hconv : ∀ i, ConvexOn ℝ Set.univ (h i) := fun i ↦ by
    fin_cases i <;> exact convexOn_affineResidual _ _
  have hzStar : zStar ∈ feasibleSet h := by
    rw [mem_feasibleSet_iff]
    intro i
    fin_cases i <;> simp [h, zStar, affineResidual_apply]
  have hact : activeSet h zStar = {0, 1} := by
    ext i
    rw [mem_activeSet_iff]
    fin_cases i <;> simp [h, zStar, affineResidual_apply]
  refine ⟨hact, ?_⟩
  have hAffineSmooth : ∀ (v : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      ContDiff ℝ 2 (affineResidual v c) ∧
      ∀ z, iteratedFDeriv ℝ 2 (affineResidual v c) z = 0 := by
    intro v c
    have heq : affineResidual v c = fun z : EuclideanSpace ℝ (Fin 2) ↦
        (innerSL ℝ v) z + c := by
      ext z; rw [affineResidual_apply]; rfl
    rw [heq]
    refine ⟨((innerSL ℝ v).contDiff).add contDiff_const, fun z ↦ ?_⟩
    have hf1 : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ (innerSL ℝ v) w + c) =
        fun _ ↦ innerSL ℝ v := by
      ext w u
      have hd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (innerSL ℝ v) x + c)
          (innerSL ℝ v + 0) w :=
        ((innerSL ℝ v).hasFDerivAt (x := w)).add (hasFDerivAt_const c w)
      rw [add_zero] at hd
      rw [hd.fderiv]
    ext m
    rw [iteratedFDeriv_two_apply, hf1, (hasFDerivAt_const (innerSL ℝ v) z).fderiv]
    rfl
  have hC2 : ∀ i ∈ activeSet h zStar, ContDiffOn ℝ 2 (h i) (Metric.ball zStar 1) := by
    intro i _
    fin_cases i <;> exact (hAffineSmooth _ _).1.contDiffOn
  have hHess : ∀ i ∈ activeSet h zStar, ∀ z ∈ Metric.ball zStar 1,
      ‖iteratedFDeriv ℝ 2 (h i) z‖ ≤ 1 := by
    intro i _ z _
    fin_cases i
    · change ‖iteratedFDeriv ℝ 2 (affineResidual (WithLp.toLp 2 ![1, 0]) 0) z‖ ≤ 1
      rw [(hAffineSmooth _ _).2 z, norm_zero]
      exact zero_le_one
    · change ‖iteratedFDeriv ℝ 2 (affineResidual (WithLp.toLp 2 ![0, 1]) 0) z‖ ≤ 1
      rw [(hAffineSmooth _ _).2 z, norm_zero]
      exact zero_le_one
    · change ‖iteratedFDeriv ℝ 2 (affineResidual (WithLp.toLp 2 ![1, 1]) (-2)) z‖ ≤ 1
      rw [(hAffineSmooth _ _).2 z, norm_zero]
      exact zero_le_one
  have hEB : ∀ z ∈ Metric.ball zStar 1,
      Metric.infDist z (feasibleSet h) ≤ Real.sqrt 2 * maxViolation h z := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm, sub_zero] at hz
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![min (z 0) 0, min (z 1) 0]
    have hy_mem : y ∈ feasibleSet h := by
      rw [mem_feasibleSet_iff]
      intro i
      have hy0 : y 0 ≤ 0 := min_le_right _ _
      have hy1 : y 1 ≤ 0 := min_le_right _ _
      fin_cases i
      · rw [show h 0 y = affineResidual (WithLp.toLp 2 ![1, 0]) 0 y from rfl,
          affineResidual_apply]
        simpa [PiLp.inner_apply, Fin.sum_univ_two] using hy0
      · rw [show h 1 y = affineResidual (WithLp.toLp 2 ![0, 1]) 0 y from rfl,
          affineResidual_apply]
        simpa [PiLp.inner_apply, Fin.sum_univ_two] using hy1
      · rw [show h 2 y = affineResidual (WithLp.toLp 2 ![1, 1]) (-2) y from rfl,
          affineResidual_apply]
        simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith
    have hdiff0 : |z 0 - y 0| = max 0 (h 0 z) := by
      have hh0 : h 0 z = z 0 := by
        rw [show h 0 z = affineResidual (WithLp.toLp 2 ![1, 0]) 0 z from rfl,
          affineResidual_apply]
        simp [PiLp.inner_apply, Fin.sum_univ_two]
      rw [hh0]
      change |z 0 - min (z 0) 0| = max 0 (z 0)
      by_cases h0 : z 0 ≤ 0
      · rw [min_eq_left h0, sub_self, abs_zero, max_eq_left h0]
      · push Not at h0
        rw [min_eq_right h0.le, sub_zero, abs_of_pos h0, max_eq_right h0.le]
    have hdiff1 : |z 1 - y 1| = max 0 (h 1 z) := by
      have hh1 : h 1 z = z 1 := by
        rw [show h 1 z = affineResidual (WithLp.toLp 2 ![0, 1]) 0 z from rfl,
          affineResidual_apply]
        simp [PiLp.inner_apply, Fin.sum_univ_two]
      rw [hh1]
      change |z 1 - min (z 1) 0| = max 0 (z 1)
      by_cases h1 : z 1 ≤ 0
      · rw [min_eq_left h1, sub_self, abs_zero, max_eq_left h1]
      · push Not at h1
        rw [min_eq_right h1.le, sub_zero, abs_of_pos h1, max_eq_right h1.le]
    have hv0 : max 0 (h 0 z) ≤ maxViolation h z := max_zero_le_maxViolation h z 0
    have hv1 : max 0 (h 1 z) ≤ maxViolation h z := max_zero_le_maxViolation h z 1
    have hnorm_sq : ‖z - y‖ ^ 2 ≤ 2 * (maxViolation h z) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, hdiff0, hdiff1]
      have hsq0 : (max 0 (h 0 z)) ^ 2 ≤ (maxViolation h z) ^ 2 :=
        pow_le_pow_left₀ (le_max_left 0 _) hv0 2
      have hsq1 : (max 0 (h 1 z)) ^ 2 ≤ (maxViolation h z) ^ 2 :=
        pow_le_pow_left₀ (le_max_left 0 _) hv1 2
      linarith
    calc
      Metric.infDist z (feasibleSet h) ≤ dist z y := Metric.infDist_le_dist_of_mem hy_mem
      _ = ‖z - y‖ := dist_eq_norm z y
      _ = Real.sqrt (‖z - y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (2 * (maxViolation h z) ^ 2) := Real.sqrt_le_sqrt hnorm_sq
      _ = Real.sqrt 2 * maxViolation h z := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (maxViolation_nonneg h z)]
  exact local_quadratic_infeasibility_decrease hconv hzStar zero_lt_one zero_le_one
    (Real.sqrt_nonneg 2) hC2 hHess hEB

/-- Concrete instantiation of Algorithm 1 (`convexSKMRepair`) on an affine-equality constrained
3D space (`n = 3, p = 1, q = 2`) with `y_2 = 1`, orthonormal nullspace basis `N`, and learned
diagonal mobility `mobilityParam (1/2) ![1, -1, 0]`. -/
theorem witness_algorithm1_mobility_instantiation :
    let C : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ if j = 2 then 1 else 0
    let d : Fin 1 → ℝ := fun _ ↦ 1
    let yEq : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    let N : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let mob : Fin 3 → ℝ := mobilityParam (1 / 2) ![1, -1, 0]
    let g : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun i y ↦ if i = 0 then y 0 - 1 else y 1 - 1
    let aOrig : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun i _ ↦ if i = 0 then WithLp.toLp 2 ![1, 0, 0] else WithLp.toLp 2 ![0, 1, 0]
    (reducedMobility N mob).PosDef ∧
    let out := convexSKMRepair C d yEq N mob g aOrig 0 (by decide : 1 ≤ 2)
      (fun _ ↦ (1 : ℝ)) 5 2 3 (1 / 1000)
    C *ᵥ out.1.ofLp = d ∧ out.2.1 = nativeViolation C d g out.1 ∧
      (out.2.2 ↔ out.2.1 ≤ 1 / 1000) := by
  dsimp only
  set C : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ if j = 2 then 1 else 0
  set d : Fin 1 → ℝ := fun _ ↦ 1
  set yEq : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  set N : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  have hN : Nᵀ * N = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N, Matrix.mul_apply, Fin.sum_univ_three]
  have hyEq : C *ᵥ yEq.ofLp = d := by
    ext i
    fin_cases i
    simp [C, d, yEq, Matrix.mulVec, dotProduct]
  have hCN : C * N = 0 := by
    ext i j
    fin_cases i
    fin_cases j <;> simp [C, N, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨reducedMobility_posDef hN (mobilityParam_pos (1 / 2) ![1, -1, 0]), ?_⟩
  exact convexSKMRepair_eq_feasible_and_status _ hyEq hCN _ _ 0 (by decide) _ 5 2 3 (1 / 1000)

end ConcreteAlgorithm1AndLocalQuadratic

end Papers.arxiv_2610_38197
