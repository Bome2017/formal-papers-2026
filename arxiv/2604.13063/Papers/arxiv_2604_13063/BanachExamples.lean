module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hang Xu, "From Weak Nonlinear Perturbation
   to the Homotopy Analysis Method: A Rigorous Derivation and Theoretical Unification",
   arXiv:2604.13063 (v1), https://arxiv.org/abs/2604.13063. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2604_13063.AnalyticContinuation
public import Papers.arxiv_2604_13063.HomotopyUnification

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Infinite-Dimensional Banach Function-Space Realizations and Counterexamples

This module constructs concrete infinite-dimensional function-space realizations over the
two-dimensional open unit disk `unitDisk2D ⊂ EuclideanSpace ℝ (Fin 2)` in Lean with standard
axioms. Working on the Banach algebra `Disk2DBanach := ↥unitDisk2D →ᵇ ℝ` of bounded continuous
real-valued functions on the 2D unit disk, we establish:

1. **Infinite-dimensionality (`not_finiteDimensional_disk2DBanach`)**: the coordinate monomial
   family on `unitDisk2D` is `ℝ`-linearly independent, so `Disk2DBanach` is infinite-dimensional.
2. **Simultaneous joint realization of all main results (`diskCubic_joint_verification`)**: an
   explicit spatially varying cubic nonlinear operator equation `diskCubicOp u = u + u ^ 3 - s` on
   `Disk2DBanach` with non-constant real-analytic exact solution `diskExactSol`, source
   `diskSource`, and auxiliary multiplier `diskAuxH` simultaneously satisfies the scaling
   equivalences, algebraic invariance identities, validity estimates, global real-analytic
   homotopy continuation on `[0, 1]`, `ε`-`δ` path continuity, boundary compatibility at `ε = 1`,
   and HPM specialization and higher-order Taylor series equivalence, while separating interior
   HAM and HPM deformation trajectories.
3. **Infinite-dimensional counterexamples on `Disk2DBanach`**: concrete operators on `Disk2DBanach`
   satisfying the standing domain assumptions that witness every statement discrepancy documented
   in the source discrepancies.

## Main declarations

* `Papers.arxiv_2604_13063.unitDisk2D`, `Papers.arxiv_2604_13063.Disk2DBanach`,
  `Papers.arxiv_2604_13063.not_finiteDimensional_disk2DBanach`: 2D open unit disk domain and
  infinite-dimensional Banach carrier `↥unitDisk2D →ᵇ ℝ`.
* `Papers.arxiv_2604_13063.diskExactFn`, `Papers.arxiv_2604_13063.diskExactSol`,
  `Papers.arxiv_2604_13063.diskSourceFn`, `Papers.arxiv_2604_13063.diskSource`,
  `Papers.arxiv_2604_13063.diskAuxFn`, `Papers.arxiv_2604_13063.diskAuxH`: spatially varying
  real-analytic exact solution, source term, and unit auxiliary multiplier on `unitDisk2D`.
* `Papers.arxiv_2604_13063.diskLinear`, `Papers.arxiv_2604_13063.diskCubicNonlin`,
  `Papers.arxiv_2604_13063.diskCubicOp`,
  `Papers.arxiv_2604_13063.diskCubicOp_eq_zero_iff`,
  `Papers.arxiv_2604_13063.isInvertible_fderiv_diskCubicOp`,
  `Papers.arxiv_2604_13063.lipschitzOnWith_diskCubic_hamAuxResidual`,
  `Papers.arxiv_2604_13063.norm_diskCubic_hamAuxResidual_zero_lt`,
  `Papers.arxiv_2604_13063.diskCubic_joint_verification`: cubic nonlinear system on
  `Disk2DBanach`, contraction bounds, and simultaneous realization of all main theorems.
* `Papers.arxiv_2604_13063.diskCubic_not_unsubtracted_taylor_isBigO`,
  `Papers.arxiv_2604_13063.exists_disk2D_contDiff_one_not_contDiff_top`,
  `Papers.arxiv_2604_13063.exists_disk2D_injective_clm_not_isInvertible`,
  `Papers.arxiv_2604_13063.diskFoldCubicOp`,
  `Papers.arxiv_2604_13063.diskFoldCubic_no_continuous_homotopy_curve`,
  `Papers.arxiv_2604_13063.diskCubic_hpm_midpoint_singular`,
  `Papers.arxiv_2604_13063.diskDegenerateOp`,
  `Papers.arxiv_2604_13063.diskDegenerateRoot_not_isInvertible_at_one`: infinite-dimensional
  counterexamples on `Disk2DBanach`.

## Source correspondence

* Sections 2–5 joint intended-domain realization (`arXiv:2604.13063v1`): `unitDisk2D`,
  `Disk2DBanach`, `not_finiteDimensional_disk2DBanach`, `diskCubicOp`,
  `lipschitzOnWith_diskCubic_hamAuxResidual`, `diskCubic_joint_verification`.

## Formalization Notes

* **Section 2.2, Condition 2.3 (`arXiv:2604.13063v1`)**: `diskCubic_not_unsubtracted_taylor_isBigO`
  shows on `Disk2DBanach` that omitting `- F u₀` fails whenever `F u₀ ≠ 0`.
* **Section 3.2, Definition 3.2 (`arXiv:2604.13063v1`)**:
  `exists_disk2D_contDiff_one_not_contDiff_top` constructs a `C^1` operator on `Disk2DBanach` with
  continuous Fréchet derivative that is not `C^2` or `C^∞`.
* **Section 3.2, IFT item (4) (`arXiv:2604.13063v1`)**:
  `exists_disk2D_injective_clm_not_isInvertible` exhibits a continuous linear multiplier on
  `Disk2DBanach` with unique homogeneous solution `u₀ = 0` that is not invertible.
* **Section 3.2 & Section 4, Lemma 4.1 (`arXiv:2604.13063v1`)**:
  `diskFoldCubic_no_continuous_homotopy_curve` shows that `diskFoldCubicOp` on `Disk2DBanach`
  satisfies all standing local regularity, endpoint uniqueness, and endpoint invertibility
  hypotheses yet admits no continuous homotopy zero curve on `[0, 1]`.
* **Section 4, Proposition 4.1(2)–(3) (`arXiv:2604.13063v1`)**: `diskCubic_hpm_midpoint_singular`
  shows failure of convex-combination invertibility at `ε = 1 / 2` on `Disk2DBanach`, and
  `diskDegenerateRoot_not_isInvertible_at_one` exhibits a globally unique root on `Disk2DBanach`
  connected to `0` by a continuous homotopy curve on `[0, 1]` whose endpoint spatial Fréchet
  derivative is not invertible.
-/

public section

open Filter Asymptotics
open scoped Topology BoundedContinuousFunction ContDiff NNReal

namespace Papers.arxiv_2604_13063

/-! ### Part 1: Infinite-Dimensional 2D Spatial Domain and Banach Carrier -/

section SpatialDomain

/-- The two-dimensional open unit disk `Metric.ball 0 1` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball 0 1

/-- Unfolding characterization of `unitDisk2D`. -/
theorem unitDisk2D_def : unitDisk2D = Metric.ball 0 1 := by rfl

/-- `unitDisk2D` is an open subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_unitDisk2D : IsOpen unitDisk2D :=
  Metric.isOpen_ball

/-- `unitDisk2D` is preconnected. -/
theorem isPreconnected_unitDisk2D : IsPreconnected unitDisk2D :=
  (convex_ball 0 1).isPreconnected

/-- `unitDisk2D` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_unitDisk2D : Bornology.IsBounded unitDisk2D :=
  Metric.isBounded_ball

/-- The origin belongs to `unitDisk2D`. -/
theorem zero_mem_unitDisk2D : (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitDisk2D :=
  Metric.mem_ball_self zero_lt_one

/-- Real Banach algebra of bounded continuous real-valued functions on the 2D open unit disk. -/
abbrev Disk2DBanach : Type :=
  ↥unitDisk2D →ᵇ ℝ

private lemma norm_sq_eq_add_sq (r : EuclideanSpace ℝ (Fin 2)) :
    ‖r‖ ^ 2 = r 0 ^ 2 + r 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma add_sq_le_one_of_mem_closure {r : EuclideanSpace ℝ (Fin 2)}
    (hr : r ∈ closure unitDisk2D) : r 0 ^ 2 + r 1 ^ 2 ≤ 1 := by
  have hcb : r ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Metric.closure_ball_subset_closedBall hr
  have hnorm : ‖r‖ ≤ 1 := by simpa using Metric.mem_closedBall.mp hcb
  rw [← norm_sq_eq_add_sq]
  nlinarith [norm_nonneg r]

private lemma coord0_bounds_of_mem_closure {r : EuclideanSpace ℝ (Fin 2)}
    (hr : r ∈ closure unitDisk2D) : -1 ≤ r 0 ∧ r 0 ≤ 1 := by
  have hsq : r 0 ^ 2 ≤ 1 := by
    linarith [add_sq_le_one_of_mem_closure hr, sq_nonneg (r 1)]
  exact ⟨by nlinarith [sq_nonneg (r 0 + 1)], by nlinarith [sq_nonneg (r 0 - 1)]⟩

private lemma axisPoint_mem_unitDisk2D {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    (!₂[t, 0] : EuclideanSpace ℝ (Fin 2)) ∈ unitDisk2D := by
  rw [unitDisk2D_def, Metric.mem_ball, dist_zero_right]
  have hsq : ‖(!₂[t, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 < 1 := by
    rw [norm_sq_eq_add_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [ht.1, ht.2]
  nlinarith [norm_nonneg (!₂[t, 0] : EuclideanSpace ℝ (Fin 2))]

/-- The interior point `!₂[1 / 2, 0]` belongs to `unitDisk2D`. -/
theorem halfAxis_mem_unitDisk2D :
    (!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ unitDisk2D :=
  axisPoint_mem_unitDisk2D ⟨by norm_num, by norm_num⟩

private lemma analyticAt_coord (i : Fin 2) (r : EuclideanSpace ℝ (Fin 2)) :
    AnalyticAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) r :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).analyticAt r

private noncomputable def diskMonomial (k : ℕ) : Disk2DBanach :=
  bcfOfAnalyticOnClosure isBounded_unitDisk2D fun r _ ↦ (analyticAt_coord 0 r).pow k

private lemma diskMonomial_apply (k : ℕ) (r : ↥unitDisk2D) :
    diskMonomial k r = (r.1 0) ^ k :=
  bcfOfAnalyticOnClosure_apply _ _ r

private lemma linearIndependent_diskMonomial : LinearIndependent ℝ diskMonomial := by
  rw [linearIndependent_iff']
  intro s g hsum k hk
  let p : Polynomial ℝ := ∑ i ∈ s, Polynomial.C (g i) * Polynomial.X ^ i
  have hroot : Set.Ioo (-1 : ℝ) 1 ⊆ {t : ℝ | Polynomial.IsRoot p t} := by
    intro t ht
    let rt : ↥unitDisk2D := ⟨!₂[t, 0], axisPoint_mem_unitDisk2D ht⟩
    let ev : Disk2DBanach →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ u rt
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have heval : ev (∑ i ∈ s, g i • diskMonomial i) = 0 := by rw [hsum, map_zero]
    rw [map_sum] at heval
    have heval' : ∑ i ∈ s, g i * t ^ i = 0 := by
      simpa [ev, diskMonomial_apply, rt] using heval
    change Polynomial.evalRingHom t p = 0
    simpa [p, map_sum] using heval'
  have hp_zero : p = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot p
      ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono hroot)
  have hcoeff : Polynomial.lcoeff ℝ k p = 0 := by rw [hp_zero, map_zero]
  simpa [p, map_sum, hk] using hcoeff

/-- The Banach space `Disk2DBanach = (↥unitDisk2D →ᵇ ℝ)` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_disk2DBanach : ¬ FiniteDimensional ℝ Disk2DBanach := by
  intro hfd
  have hlt := linearIndependent_diskMonomial.lt_aleph0_of_finiteDimensional
  rw [Cardinal.mk_nat] at hlt
  exact lt_irrefl _ hlt

end SpatialDomain

/-! ### Part 2: Concrete Nonlinear Cubic System and Joint Realization of Main Theorems -/

section CubicSystem

/-- Non-constant real-analytic exact profile `r ↦ (1 / 10) * (1 + (1 / 2) * r 0)` on `ℝ²`. -/
noncomputable def diskExactFn (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 10 : ℝ) * (1 + (1 / 2 : ℝ) * r 0)

/-- Functional characterization of `diskExactFn`. -/
theorem diskExactFn_def :
    diskExactFn = fun r : EuclideanSpace ℝ (Fin 2) ↦ (1 / 10 : ℝ) * (1 + (1 / 2 : ℝ) * r 0) := by
  rfl

/-- `diskExactFn` is everywhere real-analytic on `EuclideanSpace ℝ (Fin 2)`. -/
theorem analyticOnNhd_diskExactFn : AnalyticOnNhd ℝ diskExactFn Set.univ := fun r _ ↦
  analyticAt_const.mul (analyticAt_const.add (analyticAt_const.mul (analyticAt_coord 0 r)))

private lemma diskExactFn_bounds_of_mem_closure {r : EuclideanSpace ℝ (Fin 2)}
    (hr : r ∈ closure unitDisk2D) :
    1 / 20 ≤ diskExactFn r ∧ diskExactFn r ≤ 3 / 20 := by
  obtain ⟨hlo, hhi⟩ := coord0_bounds_of_mem_closure hr
  dsimp only [diskExactFn]
  exact ⟨by linarith, by linarith⟩

/-- Restriction of `diskExactFn` to the 2D unit disk Banach algebra `Disk2DBanach`. -/
noncomputable def diskExactSol : Disk2DBanach :=
  bcfOfAnalyticOnClosure isBounded_unitDisk2D
    (analyticOnNhd_diskExactFn.mono (Set.subset_univ _))

/-- Explicit `bcfOfAnalyticOnClosure` characterization of `diskExactSol`. -/
theorem diskExactSol_def :
    diskExactSol =
      bcfOfAnalyticOnClosure isBounded_unitDisk2D
        (analyticOnNhd_diskExactFn.mono (Set.subset_univ _)) := by rfl

@[simp, grind =]
theorem diskExactSol_apply (r : ↥unitDisk2D) : diskExactSol r = diskExactFn r.1 :=
  bcfOfAnalyticOnClosure_apply _ _ r

/-- `diskExactSol` is nonzero (and genuinely non-constant) on `unitDisk2D`. -/
theorem diskExactSol_ne_zero : diskExactSol ≠ 0 := by
  intro h
  have hev := DFunLike.congr_fun h ⟨0, zero_mem_unitDisk2D⟩
  simp [diskExactFn] at hev

/-- `diskExactSol` is non-constant across `unitDisk2D`. -/
theorem diskExactSol_nonconstant :
    diskExactSol ⟨0, zero_mem_unitDisk2D⟩ ≠
      diskExactSol ⟨!₂[(1 / 2 : ℝ), 0], halfAxis_mem_unitDisk2D⟩ := by
  simp [diskExactFn]

/-- `diskExactSol` is a unit in `Disk2DBanach` because `diskExactFn ≥ 1 / 20 > 0` on
`closure unitDisk2D`. -/
theorem isUnit_diskExactSol : IsUnit diskExactSol := by
  rw [diskExactSol_def]
  refine isUnit_bcfOfAnalyticOnClosure_of_forall_ne_zero isBounded_unitDisk2D _ fun r hr ↦ ?_
  linarith [(diskExactFn_bounds_of_mem_closure hr).1]

/-- The supremum norm of `diskExactSol` is at most `3 / 20`. -/
theorem norm_diskExactSol_le : ‖diskExactSol‖ ≤ 3 / 20 := by
  refine BoundedContinuousFunction.norm_le (by norm_num) |>.mpr fun r ↦ ?_
  obtain ⟨hlo, hhi⟩ := diskExactFn_bounds_of_mem_closure (subset_closure r.2)
  rw [diskExactSol_apply, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  exact hhi

/-- Manufactured real-analytic source function `r ↦ diskExactFn r + (diskExactFn r) ^ 3` on `ℝ²`. -/
noncomputable def diskSourceFn (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  diskExactFn r + (diskExactFn r) ^ 3

/-- Functional characterization of `diskSourceFn`. -/
theorem diskSourceFn_def :
    diskSourceFn = fun r ↦ diskExactFn r + (diskExactFn r) ^ 3 := by rfl

/-- `diskSourceFn` is everywhere real-analytic on `EuclideanSpace ℝ (Fin 2)`. -/
theorem analyticOnNhd_diskSourceFn : AnalyticOnNhd ℝ diskSourceFn Set.univ := fun r hr ↦
  (analyticOnNhd_diskExactFn r hr).add ((analyticOnNhd_diskExactFn r hr).pow 3)

/-- Restriction of `diskSourceFn` to `Disk2DBanach`. -/
noncomputable def diskSource : Disk2DBanach :=
  bcfOfAnalyticOnClosure isBounded_unitDisk2D
    (analyticOnNhd_diskSourceFn.mono (Set.subset_univ _))

/-- Explicit `bcfOfAnalyticOnClosure` characterization of `diskSource`. -/
theorem diskSource_def :
    diskSource =
      bcfOfAnalyticOnClosure isBounded_unitDisk2D
        (analyticOnNhd_diskSourceFn.mono (Set.subset_univ _)) := by rfl

@[simp, grind =]
theorem diskSource_apply (r : ↥unitDisk2D) : diskSource r = diskSourceFn r.1 :=
  bcfOfAnalyticOnClosure_apply _ _ r

/-- Algebraic decomposition `diskSource = diskExactSol + diskExactSol ^ 3` in `Disk2DBanach`. -/
theorem diskSource_eq : diskSource = diskExactSol + diskExactSol ^ 3 := by
  ext r
  simp [diskSourceFn]

/-- `diskSource` is nonzero on `unitDisk2D`. -/
theorem diskSource_ne_zero : diskSource ≠ 0 := by
  intro h
  have hev := DFunLike.congr_fun h ⟨0, zero_mem_unitDisk2D⟩
  simp [diskSourceFn, diskExactFn] at hev
  norm_num at hev

/-- `diskSource` is non-constant across `unitDisk2D`. -/
theorem diskSource_nonconstant :
    diskSource ⟨0, zero_mem_unitDisk2D⟩ ≠
      diskSource ⟨!₂[(1 / 2 : ℝ), 0], halfAxis_mem_unitDisk2D⟩ := by
  simp [diskSourceFn, diskExactFn]
  norm_num

/-- Sharp supremum norm bound `‖diskSource‖ ≤ 1227 / 8000` (in particular `< 4 / 25`). -/
theorem norm_diskSource_le : ‖diskSource‖ ≤ 1227 / 8000 := by
  refine BoundedContinuousFunction.norm_le (by norm_num) |>.mpr fun r ↦ ?_
  obtain ⟨hlo, hhi⟩ := diskExactFn_bounds_of_mem_closure (subset_closure r.2)
  have hpos : 0 ≤ diskExactFn r.1 := by linarith
  have hcube : (diskExactFn r.1) ^ 3 ≤ (3 / 20 : ℝ) ^ 3 :=
    pow_le_pow_left₀ hpos hhi 3
  rw [diskSource_apply, diskSourceFn, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  linarith

/-- Spatially varying real-analytic auxiliary multiplier `r ↦ 1 + (1 / 8) * (r 0 ^ 2 + r 1 ^ 2)`. -/
noncomputable def diskAuxFn (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + (1 / 8 : ℝ) * (r 0 ^ 2 + r 1 ^ 2)

/-- Functional characterization of `diskAuxFn`. -/
theorem diskAuxFn_def :
    diskAuxFn = fun r : EuclideanSpace ℝ (Fin 2) ↦ 1 + (1 / 8 : ℝ) * (r 0 ^ 2 + r 1 ^ 2) := by
  rfl

/-- `diskAuxFn` is everywhere real-analytic on `EuclideanSpace ℝ (Fin 2)`. -/
theorem analyticOnNhd_diskAuxFn : AnalyticOnNhd ℝ diskAuxFn Set.univ := fun r _ ↦
  analyticAt_const.add (analyticAt_const.mul
    (((analyticAt_coord 0 r).pow 2).add ((analyticAt_coord 1 r).pow 2)))

private lemma diskAuxFn_bounds_of_mem_closure {r : EuclideanSpace ℝ (Fin 2)}
    (hr : r ∈ closure unitDisk2D) : 1 ≤ diskAuxFn r ∧ diskAuxFn r ≤ 9 / 8 := by
  have hsq := add_sq_le_one_of_mem_closure hr
  have hnn : 0 ≤ r 0 ^ 2 + r 1 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  dsimp only [diskAuxFn]
  exact ⟨by linarith, by linarith⟩

/-- Restriction of `diskAuxFn` to `Disk2DBanach`. -/
noncomputable def diskAuxH : Disk2DBanach :=
  bcfOfAnalyticOnClosure isBounded_unitDisk2D
    (analyticOnNhd_diskAuxFn.mono (Set.subset_univ _))

/-- Explicit `bcfOfAnalyticOnClosure` characterization of `diskAuxH`. -/
theorem diskAuxH_def :
    diskAuxH =
      bcfOfAnalyticOnClosure isBounded_unitDisk2D
        (analyticOnNhd_diskAuxFn.mono (Set.subset_univ _)) := by rfl

@[simp, grind =]
theorem diskAuxH_apply (r : ↥unitDisk2D) : diskAuxH r = diskAuxFn r.1 :=
  bcfOfAnalyticOnClosure_apply _ _ r

/-- `diskAuxH` is non-constant across `unitDisk2D`. -/
theorem diskAuxH_nonconstant :
    diskAuxH ⟨0, zero_mem_unitDisk2D⟩ ≠
      diskAuxH ⟨!₂[(1 / 2 : ℝ), 0], halfAxis_mem_unitDisk2D⟩ := by
  simp [diskAuxFn]

/-- `diskAuxH` is a unit in `Disk2DBanach` because `diskAuxFn ≥ 1` on `closure unitDisk2D`. -/
theorem isUnit_diskAuxH : IsUnit diskAuxH := by
  rw [diskAuxH_def]
  refine isUnit_bcfOfAnalyticOnClosure_of_forall_ne_zero isBounded_unitDisk2D _ fun r hr ↦ ?_
  linarith [(diskAuxFn_bounds_of_mem_closure hr).1]

/-- The supremum norm of `diskAuxH` is at most `9 / 8`. -/
theorem norm_diskAuxH_le : ‖diskAuxH‖ ≤ 9 / 8 := by
  refine BoundedContinuousFunction.norm_le (by norm_num) |>.mpr fun r ↦ ?_
  obtain ⟨hlo, hhi⟩ := diskAuxFn_bounds_of_mem_closure (subset_closure r.2)
  rw [diskAuxH_apply, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  exact hhi

/-- Linear part `u ↦ u` of the cubic nonlinear benchmark operator on `Disk2DBanach`. -/
noncomputable def diskLinear : Disk2DBanach →L[ℝ] Disk2DBanach :=
  ContinuousLinearMap.id ℝ Disk2DBanach

/-- Characterization of `diskLinear`. -/
theorem diskLinear_def : diskLinear = ContinuousLinearMap.id ℝ Disk2DBanach := by rfl

@[simp, grind =]
theorem diskLinear_apply (u : Disk2DBanach) : diskLinear u = u := by rfl

/-- Cubic nonlinear operator `u ↦ u ^ 3` on the Banach algebra `Disk2DBanach`. -/
def diskCubicNonlin (u : Disk2DBanach) : Disk2DBanach :=
  u ^ 3

/-- Functional characterization of `diskCubicNonlin`. -/
theorem diskCubicNonlin_def : diskCubicNonlin = fun u : Disk2DBanach ↦ u ^ 3 := by rfl

@[simp, grind =]
theorem diskCubicNonlin_apply (u : Disk2DBanach) : diskCubicNonlin u = u ^ 3 := by rfl

/-- `diskCubicNonlin` is everywhere real-analytic on `Disk2DBanach`. -/
theorem analyticOnNhd_diskCubicNonlin : AnalyticOnNhd ℝ diskCubicNonlin Set.univ :=
  fun _ _ ↦ analyticAt_id.pow 3

/-- `diskCubicNonlin` is `C^∞`-smooth on `Disk2DBanach`. -/
theorem contDiff_diskCubicNonlin : ContDiff ℝ ∞ diskCubicNonlin :=
  contDiff_id.pow 3

/-- Fréchet derivative of `diskCubicNonlin` at `u : Disk2DBanach`. -/
theorem hasFDerivAt_diskCubicNonlin (u : Disk2DBanach) :
    HasFDerivAt diskCubicNonlin (auxMulCLM (3 • u ^ 2)) u := by
  refine (hasFDerivAt_pow 3 (𝕜 := ℝ) (x := u)).congr_fderiv ?_
  ext v
  simp

/-- Genuine nonlinearity of `diskCubicNonlin`: `diskCubicNonlin (2 • 1) ≠ 2 • diskCubicNonlin 1`. -/
theorem diskCubicNonlin_not_linear :
    diskCubicNonlin ((2 : ℝ) • (1 : Disk2DBanach)) ≠ (2 : ℝ) • diskCubicNonlin 1 := by
  intro h
  have hev := DFunLike.congr_fun h ⟨0, zero_mem_unitDisk2D⟩
  simp at hev
  norm_num at hev

/-- Complete cubic nonlinear operator `u ↦ u + u ^ 3 - diskSource` on `Disk2DBanach`. -/
noncomputable def diskCubicOp : Disk2DBanach → Disk2DBanach :=
  nonlinearOp diskLinear diskCubicNonlin diskSource

/-- Explicit `nonlinearOp` decomposition of `diskCubicOp`. -/
theorem diskCubicOp_def :
    diskCubicOp = nonlinearOp diskLinear diskCubicNonlin diskSource := by rfl

@[simp, grind =]
theorem diskCubicOp_apply (u : Disk2DBanach) :
    diskCubicOp u = u + u ^ 3 - diskSource := by
  rw [diskCubicOp_def, nonlinearOp_apply, diskLinear_apply, diskCubicNonlin_apply]

/-- `diskCubicOp` is everywhere real-analytic on `Disk2DBanach`. -/
theorem analyticOnNhd_diskCubicOp : AnalyticOnNhd ℝ diskCubicOp Set.univ := fun u _ ↦ by
  rw [show diskCubicOp = fun v : Disk2DBanach ↦ v + v ^ 3 - diskSource from
    funext diskCubicOp_apply]
  exact (analyticAt_id.add (analyticAt_id.pow 3)).sub analyticAt_const

/-- `diskCubicOp` is `C^∞`-smooth on `Disk2DBanach`. -/
theorem contDiff_diskCubicOp : ContDiff ℝ ∞ diskCubicOp := by
  rw [show diskCubicOp = fun v : Disk2DBanach ↦ v + v ^ 3 - diskSource from
    funext diskCubicOp_apply]
  exact (contDiff_id.add (contDiff_id.pow 3)).sub contDiff_const

/-- Fréchet derivative of `diskCubicOp` at `u : Disk2DBanach`. -/
theorem hasFDerivAt_diskCubicOp (u : Disk2DBanach) :
    HasFDerivAt diskCubicOp (diskLinear + auxMulCLM (3 • u ^ 2)) u := by
  rw [show diskCubicOp = fun v : Disk2DBanach ↦ diskLinear v + diskCubicNonlin v - diskSource from
    funext fun v ↦ by rw [diskCubicOp_def, nonlinearOp_apply]]
  exact (diskLinear.hasFDerivAt.add (hasFDerivAt_diskCubicNonlin u)).sub_const diskSource

/-- Explicit Fréchet derivative formula
`fderiv ℝ diskCubicOp u = diskLinear + auxMulCLM (3 • u ^ 2)`. -/
theorem fderiv_diskCubicOp (u : Disk2DBanach) :
    fderiv ℝ diskCubicOp u = diskLinear + auxMulCLM (3 • u ^ 2) :=
  (hasFDerivAt_diskCubicOp u).fderiv

/-- At the homogeneous reference solution `u₀ = 0`, `fderiv ℝ diskCubicOp 0 = diskLinear`. -/
theorem fderiv_diskCubicOp_zero : fderiv ℝ diskCubicOp 0 = diskLinear := by
  rw [fderiv_diskCubicOp]
  simp

/-- Global uniqueness of the exact solution on `Disk2DBanach`: `diskCubicOp u = 0` holds if and
only if `u = diskExactSol`. -/
theorem diskCubicOp_eq_zero_iff (u : Disk2DBanach) :
    diskCubicOp u = 0 ↔ u = diskExactSol := by
  rw [diskCubicOp_apply, sub_eq_zero, diskSource_eq]
  constructor
  · intro heq
    ext r
    have hr := DFunLike.congr_fun heq r
    have hr' : u r + (u r) ^ 3 = diskExactSol r + (diskExactSol r) ^ 3 := hr
    set a := u r
    set b := diskExactSol r
    have hfac : (a - b) * (1 + (a + b / 2) ^ 2 + (3 / 4 : ℝ) * b ^ 2) = 0 := by
      linarith [show (a - b) * (1 + (a + b / 2) ^ 2 + (3 / 4 : ℝ) * b ^ 2) =
        (a + a ^ 3) - (b + b ^ 3) by ring]
    have hpos : 0 < 1 + (a + b / 2) ^ 2 + (3 / 4 : ℝ) * b ^ 2 := by
      nlinarith [sq_nonneg (a + b / 2), sq_nonneg b]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos.ne')
  · rintro rfl
    rfl

private lemma isUnit_one_add_three_sq (u : Disk2DBanach) :
    IsUnit ((1 : Disk2DBanach) + 3 • u ^ 2) := by
  let g : Disk2DBanach := 1 + 3 • u ^ 2
  have hg_ge : ∀ r : ↥unitDisk2D, 1 ≤ g r := fun r ↦ by
    have hgr : g r = 1 + 3 * (u r) ^ 2 := by simp [g]
    rw [hgr]
    nlinarith [sq_nonneg (u r)]
  have hg_ne : ∀ r : ↥unitDisk2D, g r ≠ 0 := fun r ↦ by linarith [hg_ge r]
  let K : Disk2DBanach :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun r : ↥unitDisk2D ↦ (g r)⁻¹)
      (g.continuous.inv₀ hg_ne)
      1
      (fun r ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith [hg_ge r]))]
        exact inv_le_one_of_one_le₀ (hg_ge r))
  refine isUnit_iff_exists_inv.mpr ⟨K, ?_⟩
  ext r
  exact mul_inv_cancel₀ (hg_ne r)

/-- For every state `u : Disk2DBanach`, the Fréchet derivative `fderiv ℝ diskCubicOp u` is an
invertible continuous linear operator on `Disk2DBanach`. -/
theorem isInvertible_fderiv_diskCubicOp (u : Disk2DBanach) :
    (fderiv ℝ diskCubicOp u).IsInvertible := by
  have heq : fderiv ℝ diskCubicOp u = auxMulCLM ((1 : Disk2DBanach) + 3 • u ^ 2) := by
    rw [fderiv_diskCubicOp]
    ext v r
    simp [smul_eq_mul]
    ring
  rw [heq]
  exact isInvertible_auxMulCLM_of_isUnit (isUnit_one_add_three_sq u)

/-! #### Contraction Verification for HAM and HPM Parameters -/

private lemma hasFDerivAt_diskCubic_hamAuxResidual (h : ℝ) (H : Disk2DBanach) (u : Disk2DBanach) :
    HasFDerivAt
      (hamAuxResidual (ContinuousLinearEquiv.refl ℝ Disk2DBanach) h H diskCubicOp 0)
      (auxMulCLM ((1 : Disk2DBanach) - h • (H * (1 + 3 • u ^ 2)))) u := by
  have hfun : hamAuxResidual (ContinuousLinearEquiv.refl ℝ Disk2DBanach) h H diskCubicOp 0 =
      fun v ↦ v - h • auxMulCLM H (diskCubicOp v) := by
    ext v
    simp [hamAuxResidual_apply]
  rw [hfun]
  refine ((hasFDerivAt_id u).sub
    (((auxMulCLM H).hasFDerivAt.comp u (hasFDerivAt_diskCubicOp u)).const_smul h)).congr_fderiv ?_
  ext v r
  simp [smul_eq_mul]
  ring

/-- Contraction Lipschitz bound (`q = 3 / 5`) on `Metric.closedBall 0 (1 / 2)` for the HAM
residual fixed-point operator of `diskCubicOp` with `h = 4 / 5` and `H = diskAuxH`. -/
theorem lipschitzOnWith_diskCubic_hamAuxResidual :
    LipschitzOnWith (3 / 5 : ℝ≥0)
      (hamAuxResidual (ContinuousLinearEquiv.refl ℝ Disk2DBanach) (4 / 5) diskAuxH diskCubicOp 0)
      (Metric.closedBall 0 (1 / 2)) := by
  refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun u _ ↦ (hasFDerivAt_diskCubic_hamAuxResidual (4 / 5) diskAuxH u).differentiableAt)
    (fun u hu ↦ ?_) (convex_closedBall 0 (1 / 2))
  rw [← NNReal.coe_le_coe, coe_nnNorm,
    (hasFDerivAt_diskCubic_hamAuxResidual (4 / 5) diskAuxH u).fderiv]
  refine (norm_auxMulCLM_le _).trans ?_
  refine BoundedContinuousFunction.norm_le (by norm_num : (0 : ℝ) ≤ 3 / 5) |>.mpr fun r ↦ ?_
  have hu_norm : ‖u‖ ≤ 1 / 2 := by simpa using Metric.mem_closedBall.mp hu
  have hur : |u r| ≤ 1 / 2 := (u.norm_coe_le_norm r).trans hu_norm
  have hur_sq : (u r) ^ 2 ≤ 1 / 4 := by
    obtain ⟨h1, h2⟩ := abs_le.mp hur
    nlinarith
  obtain ⟨hH_lo, hH_hi⟩ := diskAuxFn_bounds_of_mem_closure (subset_closure r.2)
  have hprod_lo : 1 ≤ diskAuxFn r.1 * (1 + 3 * (u r) ^ 2) := by
    nlinarith [sq_nonneg (u r)]
  have hprod_hi : diskAuxFn r.1 * (1 + 3 * (u r) ^ 2) ≤ 63 / 32 := by
    nlinarith [sq_nonneg (u r)]
  have hval :
      (((1 : Disk2DBanach) - (4 / 5 : ℝ) • (diskAuxH * (1 + 3 • u ^ 2))) : Disk2DBanach) r =
        1 - (4 / 5 : ℝ) * (diskAuxFn r.1 * (1 + 3 * (u r) ^ 2)) := by
    simp
  rw [hval, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Center displacement bound `‖hamAuxResidual ... 0 0‖ < (1 - 3 / 5) * (1 / 2)` for `diskCubicOp`
with `h = 4 / 5`, `H = diskAuxH`, and ball radius `R = 1 / 2`. -/
theorem norm_diskCubic_hamAuxResidual_zero_lt :
    ‖hamAuxResidual (ContinuousLinearEquiv.refl ℝ Disk2DBanach) (4 / 5) diskAuxH
        diskCubicOp 0 0‖ <
      (1 - ((3 / 5 : ℝ≥0) : ℝ)) * (1 / 2) := by
  have h0 : hamAuxResidual (ContinuousLinearEquiv.refl ℝ Disk2DBanach) (4 / 5) diskAuxH
      diskCubicOp 0 0 = (4 / 5 : ℝ) • (diskAuxH • diskSource) := by
    rw [hamAuxResidual_apply]
    simp
  rw [h0, norm_smul, Real.norm_eq_abs]
  have h1 : ‖diskAuxH • diskSource‖ ≤ (9 / 8 : ℝ) * (1227 / 8000) := calc
    ‖diskAuxH • diskSource‖ ≤ ‖diskAuxH‖ * ‖diskSource‖ := norm_smul_le _ _
    _ ≤ (9 / 8 : ℝ) * (1227 / 8000) :=
      mul_le_mul norm_diskAuxH_le norm_diskSource_le (norm_nonneg _) (by norm_num)
  have h2 : |(4 / 5 : ℝ)| * ‖diskAuxH • diskSource‖ ≤
      (4 / 5 : ℝ) * ((9 / 8 : ℝ) * (1227 / 8000)) := by
    rw [abs_of_pos (by norm_num)]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  exact h2.trans_lt (by norm_num)

/-- Contraction Lipschitz bound (`q = 1 / 2`) on `Metric.closedBall 0 (2 / 5)` for the HPM
residual fixed-point operator (`h = 1`, `H = 1`) of `diskCubicOp`. -/
theorem lipschitzOnWith_diskCubic_hpmAuxResidual :
    LipschitzOnWith (1 / 2 : ℝ≥0)
      (hamAuxResidual (ContinuousLinearEquiv.refl ℝ Disk2DBanach) 1 (1 : Disk2DBanach)
        diskCubicOp 0)
      (Metric.closedBall 0 (2 / 5)) := by
  refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun u _ ↦
      (hasFDerivAt_diskCubic_hamAuxResidual 1 (1 : Disk2DBanach) u).differentiableAt)
    (fun u hu ↦ ?_) (convex_closedBall 0 (2 / 5))
  rw [← NNReal.coe_le_coe, coe_nnNorm,
    (hasFDerivAt_diskCubic_hamAuxResidual 1 (1 : Disk2DBanach) u).fderiv]
  refine (norm_auxMulCLM_le _).trans ?_
  refine BoundedContinuousFunction.norm_le (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mpr fun r ↦ ?_
  have hu_norm : ‖u‖ ≤ 2 / 5 := by simpa using Metric.mem_closedBall.mp hu
  have hur : |u r| ≤ 2 / 5 := (u.norm_coe_le_norm r).trans hu_norm
  have hur_sq : (u r) ^ 2 ≤ 4 / 25 := by
    obtain ⟨h1, h2⟩ := abs_le.mp hur
    nlinarith
  have hval :
      (((1 : Disk2DBanach) - (1 : ℝ) • ((1 : Disk2DBanach) * (1 + 3 • u ^ 2))) : Disk2DBanach) r =
        1 - (1 + 3 * (u r) ^ 2) := by
    simp
  rw [hval, Real.norm_eq_abs, abs_le]
  exact ⟨by nlinarith [sq_nonneg (u r)], by nlinarith [sq_nonneg (u r)]⟩

/-- Center displacement bound `‖hamAuxResidual ... 1 1 diskCubicOp 0 0‖ < (1 - 1 / 2) * (2 / 5)`
for the HPM parameters `h = 1`, `H = 1`, and ball radius `R = 2 / 5`. -/
theorem norm_diskCubic_hpmAuxResidual_zero_lt :
    ‖hamAuxResidual (ContinuousLinearEquiv.refl ℝ Disk2DBanach) 1 (1 : Disk2DBanach)
        diskCubicOp 0 0‖ <
      (1 - ((1 / 2 : ℝ≥0) : ℝ)) * (2 / 5) := by
  have h0 : hamAuxResidual (ContinuousLinearEquiv.refl ℝ Disk2DBanach) 1 (1 : Disk2DBanach)
      diskCubicOp 0 0 = diskSource := by
    rw [hamAuxResidual_apply]
    simp
  rw [h0]
  exact norm_diskSource_le.trans_lt (by norm_num)

private lemma norm_diskCubicOp_le_one_on_half_ball :
    ∀ u ∈ Metric.ball (0 : Disk2DBanach) (1 / 2), ‖diskCubicOp u‖ ≤ 1 := by
  intro u hu
  have hu_lt : ‖u‖ < 1 / 2 := by simpa using Metric.mem_ball.mp hu
  have hu_le : ‖u‖ ≤ 1 / 2 := hu_lt.le
  have hcube : ‖u ^ 3‖ ≤ (1 / 2 : ℝ) ^ 3 :=
    (norm_pow_le' u (by omega : 0 < 3)).trans (pow_le_pow_left₀ (norm_nonneg u) hu_le 3)
  rw [diskCubicOp_apply]
  have hsub := norm_sub_le (u + u ^ 3) diskSource
  have hadd := norm_add_le u (u ^ 3)
  have hsrc := norm_diskSource_le
  linarith

/-- **Master Joint Realization Theorem on `Disk2DBanach`.**
On the infinite-dimensional 2D disk Banach algebra `Disk2DBanach`
(`¬ FiniteDimensional ℝ Disk2DBanach`), the cubic nonlinear operator `diskCubicOp` simultaneously
realizes:
1. Scaling equivalence, global `ε`-wise algebraic invariance of the perturbation rearrangements,
   strict small-parameter perturbation bound at `diskExactSol` for all `ε ∈ [0, 1)`, bounded
   perturbation core on `Metric.ball 0 (1 / 2)`, and quadratic Fréchet Taylor remainder around
   `u₀ = 0` with `fderiv ℝ diskCubicOp 0 = diskLinear`;
2. Existence and uniqueness of a global real-analytic HAM deformation curve `u : ℝ → Disk2DBanach`
   on an open neighborhood `W ⊇ [0, 1]` (`h = 4 / 5`, `H = diskAuxH`) connecting `u 0 = 0` to
   `u 1 = diskExactSol`, with invertible `spatialFDeriv` across `W`, `ε`-`δ` path continuity on
   `[0, 1]`, and boundary compatibility as `ε → 1⁻`;
3. Existence of a global real-analytic HPM deformation curve `φ : ℝ → Disk2DBanach` on an open
   neighborhood `W_hpm ⊇ [0, 1]` (`hbar = -1`, `H = 1`) solving both `hamZerothOrder` and
   `hpmHomotopy` from `φ 0 = 0` to `φ 1 = diskExactSol`, satisfying `u (1 / 2) ≠ φ (1 / 2)`
   (distinct interior trajectories), and satisfying both the `k`-th order HAM deformation equation
   and `k`-th order HPM recursive equation with identical Taylor partial sums for all `k ≥ 1`. -/
theorem diskCubic_joint_verification :
    ¬ FiniteDimensional ℝ Disk2DBanach ∧
    (∀ u : Disk2DBanach,
      (4 / 5 : ℝ) • (diskAuxH • diskCubicOp u) = 0 ↔ diskCubicOp u = 0) ∧
    IsAlgebraicallyInvariant
      (fun ε u ↦ weakPerturbOp diskLinear (4 / 5) diskAuxH diskCubicOp ε u = 0)
      (fun ε u ↦ (1 - ε) • diskLinear (u - 0) = -(ε * (4 / 5)) • (diskAuxH • diskCubicOp u)) ∧
    (∀ ε ∈ Set.Ico (0 : ℝ) 1,
      ‖ε • ((4 / 5 : ℝ) • (diskAuxH • diskCubicOp diskExactSol) - diskLinear diskExactSol)‖ <
        ‖diskLinear diskExactSol‖) ∧
    (∀ u ∈ Metric.ball (0 : Disk2DBanach) (1 / 2),
      ‖(4 / 5 : ℝ) • (diskAuxH • diskCubicOp u) - diskLinear u‖ ≤
        |(4 / 5 : ℝ)| * ‖diskAuxH‖ * 1 + ‖diskLinear‖ * (‖(0 : Disk2DBanach)‖ + 1 / 2)) ∧
    ((fun u ↦ diskCubicOp u - diskCubicOp 0 - fderiv ℝ diskCubicOp 0 (u - 0)) =O[𝓝 0]
      (fun u ↦ ‖u - 0‖ ^ 2)) ∧
    (∃ W : Set ℝ, ∃ u : ℝ → Disk2DBanach,
      IsOpen W ∧ Set.Icc (0 : ℝ) 1 ⊆ W ∧ AnalyticOnNhd ℝ u W ∧
      u 0 = 0 ∧ u 1 = diskExactSol ∧
      (∀ ε ∈ W, u ε ∈ Metric.ball 0 (1 / 2) ∧
        homotopyOp diskLinear (4 / 5) diskAuxH diskCubicOp 0 (ε, u ε) = 0 ∧
        (spatialFDeriv (𝕜 := ℝ)
          (homotopyOp diskLinear (4 / 5) diskAuxH diskCubicOp 0) (u ε) ε).IsInvertible) ∧
      (∀ v : ℝ → Disk2DBanach, ContinuousOn v (Set.Icc (0 : ℝ) 1) → v 0 = 0 →
        (∀ ε ∈ Set.Icc (0 : ℝ) 1, v ε ∈ Metric.ball 0 (1 / 2) ∧
          homotopyOp diskLinear (4 / 5) diskAuxH diskCubicOp 0 (ε, v ε) = 0) →
        Set.EqOn v u (Set.Icc (0 : ℝ) 1)) ∧
      (∀ ε₀ ∈ Set.Icc (0 : ℝ) 1, ∀ δ > 0, ∃ η > 0,
        ∀ ε ∈ Set.Icc (0 : ℝ) 1, |ε - ε₀| < η → ‖u ε - u ε₀‖ < δ) ∧
      Tendsto u (𝓝[<] 1) (𝓝 diskExactSol) ∧
      ∃ W_hpm : Set ℝ, ∃ φ : ℝ → Disk2DBanach,
        IsOpen W_hpm ∧ Set.Icc (0 : ℝ) 1 ⊆ W_hpm ∧ AnalyticOnNhd ℝ φ W_hpm ∧
        φ 0 = 0 ∧ φ 1 = diskExactSol ∧ u (1 / 2) ≠ φ (1 / 2) ∧
        (∀ p ∈ W_hpm,
          hamZerothOrder diskLinear (-1) (1 : Disk2DBanach) diskCubicOp 0 p (φ p) = 0 ∧
          hpmHomotopy diskLinear diskCubicNonlin diskSource 0 p (φ p) = 0) ∧
        (∀ k : ℕ, 1 ≤ k →
          diskLinear (taylorCoeff φ k - hamChi k • taylorCoeff φ (k - 1)) =
            (-1 : ℝ) • ((1 : Disk2DBanach) • hamDeformationResidual diskCubicOp φ k) ∧
          hpmRecursiveResidual diskLinear diskCubicNonlin diskSource 0 φ k = 0 ∧
          ∀ ψ : ℝ → Disk2DBanach, ContDiffAt ℝ ∞ ψ 0 →
            (∀ᶠ p in 𝓝 (0 : ℝ),
              hpmHomotopy diskLinear diskCubicNonlin diskSource 0 p (ψ p) = 0) →
            ∀ p : ℝ, taylorPartialSum φ k p = taylorPartialSum ψ k p)) := by
  have hh_ne : (4 / 5 : ℝ) ≠ 0 := by norm_num
  have hscale : ∀ u : Disk2DBanach,
      (4 / 5 : ℝ) • (diskAuxH • diskCubicOp u) = 0 ↔ diskCubicOp u = 0 := fun u ↦ by
    rw [diskCubicOp_def]
    exact scaled_nonlinearOp_eq_zero_iff hh_ne isUnit_diskAuxH
      diskLinear diskCubicNonlin diskSource u
  have hinv : IsAlgebraicallyInvariant
      (fun ε u ↦ weakPerturbOp diskLinear (4 / 5) diskAuxH diskCubicOp ε u = 0)
      (fun ε u ↦ (1 - ε) • diskLinear (u - 0) = -(ε * (4 / 5)) • (diskAuxH • diskCubicOp u)) :=
    isAlgebraicallyInvariant_weakPerturbOp_eq_neg diskLinear (4 / 5) diskAuxH diskCubicOp
      (map_zero diskLinear)
  have hsmall : ∀ ε ∈ Set.Ico (0 : ℝ) 1,
      ‖ε • ((4 / 5 : ℝ) • (diskAuxH • diskCubicOp diskExactSol) - diskLinear diskExactSol)‖ <
        ‖diskLinear diskExactSol‖ := fun ε hε ↦
    norm_perturbation_lt_norm_linear diskLinear (4 / 5) diskAuxH
      ((diskCubicOp_eq_zero_iff diskExactSol).mpr rfl) hε.1 hε.2
      (by simpa using diskExactSol_ne_zero)
  have hball : ∀ u ∈ Metric.ball (0 : Disk2DBanach) (1 / 2),
      ‖(4 / 5 : ℝ) • (diskAuxH • diskCubicOp u) - diskLinear u‖ ≤
        |(4 / 5 : ℝ)| * ‖diskAuxH‖ * 1 + ‖diskLinear‖ * (‖(0 : Disk2DBanach)‖ + 1 / 2) :=
    norm_perturbation_core_le_on_ball diskLinear (4 / 5) diskAuxH (by norm_num)
      norm_diskCubicOp_le_one_on_half_ball
  have htay : (fun u ↦ diskCubicOp u - diskCubicOp 0 - fderiv ℝ diskCubicOp 0 (u - 0)) =O[𝓝 0]
      (fun u ↦ ‖u - 0‖ ^ 2) :=
    taylor_residual_isBigO_sq (contDiff_diskCubicOp.contDiffAt.of_le (by norm_num))
  -- Global real-analytic HAM continuation (h = 4/5, H = diskAuxH, R = 1/2, q = 3/5)
  obtain ⟨W₁, u₁, hW₁_open, -, hIcc_W₁, hu₁0, hu₁_sol, hu₁_ana, -, -, -⟩ :=
    exists_analytic_homotopy_curve_of_contraction
      (ContinuousLinearEquiv.refl ℝ Disk2DBanach) (4 / 5) diskAuxH (F := diskCubicOp) 0
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (3 / 5 : ℝ≥0) < 1)
      lipschitzOnWith_diskCubic_hamAuxResidual norm_diskCubic_hamAuxResidual_zero_lt
      (analyticOnNhd_diskCubicOp.mono (Set.subset_univ _))
  -- Global uniqueness on [0, 1] inside Metric.ball 0 (1 / 2)
  have hreg_all : ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Metric.ball (0 : Disk2DBanach) (1 / 2),
      homotopyOp diskLinear (4 / 5) diskAuxH diskCubicOp 0 (ε, v) = 0 →
      (spatialFDeriv (𝕜 := ℝ)
        (homotopyOp diskLinear (4 / 5) diskAuxH diskCubicOp 0) v ε).IsInvertible := by
    intro ε hε v hv hv0
    have hv_eq : v = u₁ ε := by
      have hfp := (homotopyOp_eq_zero_iff_fixedPoint
        (ContinuousLinearEquiv.refl ℝ Disk2DBanach) (4 / 5) diskAuxH diskCubicOp 0 ε v).mp hv0
      have hu₁_fp := (homotopyOp_eq_zero_iff_fixedPoint
        (ContinuousLinearEquiv.refl ℝ Disk2DBanach) (4 / 5) diskAuxH diskCubicOp 0 ε (u₁ ε)).mp
        (hu₁_sol ε (hIcc_W₁ hε)).2.1
      have hlip_sub := lipschitzOnWith_diskCubic_hamAuxResidual.norm_sub_le
        (Metric.ball_subset_closedBall hv)
        (Metric.ball_subset_closedBall (hu₁_sol ε (hIcc_W₁ hε)).1)
      have hdiff : v - u₁ ε =
          ε • (hamAuxResidual (ContinuousLinearEquiv.refl ℝ Disk2DBanach) (4 / 5)
              diskAuxH diskCubicOp 0 v -
            hamAuxResidual (ContinuousLinearEquiv.refl ℝ Disk2DBanach) (4 / 5)
              diskAuxH diskCubicOp 0 (u₁ ε)) := by
        calc
          v - u₁ ε = (0 + ε • hamAuxResidual (ContinuousLinearEquiv.refl ℝ Disk2DBanach) (4 / 5)
              diskAuxH diskCubicOp 0 v) -
            (0 + ε • hamAuxResidual (ContinuousLinearEquiv.refl ℝ Disk2DBanach) (4 / 5)
              diskAuxH diskCubicOp 0 (u₁ ε)) := by rw [hfp, hu₁_fp]
          _ = _ := by rw [zero_add, zero_add, ← smul_sub]
      have hnorm_le : ‖v - u₁ ε‖ ≤ (3 / 5 : ℝ) * ‖v - u₁ ε‖ := by
        calc
          ‖v - u₁ ε‖ = |ε| * ‖hamAuxResidual (ContinuousLinearEquiv.refl ℝ Disk2DBanach) (4 / 5)
              diskAuxH diskCubicOp 0 v -
            hamAuxResidual (ContinuousLinearEquiv.refl ℝ Disk2DBanach) (4 / 5)
              diskAuxH diskCubicOp 0 (u₁ ε)‖ := by
            rw [hdiff, norm_smul, Real.norm_eq_abs]
          _ ≤ 1 * ((3 / 5 : ℝ) * ‖v - u₁ ε‖) := by
            refine mul_le_mul ?_ (by simpa using hlip_sub) (norm_nonneg _) zero_le_one
            rw [abs_of_nonneg hε.1]
            exact hε.2
          _ = (3 / 5 : ℝ) * ‖v - u₁ ε‖ := one_mul _
      have hzero : ‖v - u₁ ε‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
    rw [hv_eq]
    exact (hu₁_sol ε (hIcc_W₁ hε)).2.2
  have h_cont_unique : ∀ v : ℝ → Disk2DBanach, ContinuousOn v (Set.Icc (0 : ℝ) 1) → v 0 = 0 →
      (∀ ε ∈ Set.Icc (0 : ℝ) 1, v ε ∈ Metric.ball 0 (1 / 2) ∧
        homotopyOp diskLinear (4 / 5) diskAuxH diskCubicOp 0 (ε, v ε) = 0) →
      Set.EqOn v u₁ (Set.Icc (0 : ℝ) 1) := fun v hv_cont hv0 hv_zero ↦
    eqOn_of_continuousOn_zero_locus isOpen_univ Metric.isOpen_ball
      (analyticOnNhd_homotopyOp_on diskLinear (4 / 5) diskAuxH
        (analyticOnNhd_diskCubicOp.mono (Set.subset_univ _)) 0)
      zero_le_one (Set.subset_univ _) hreg_all hv_cont
      (continuousOn_extended_curve hu₁_ana hIcc_W₁) (hv0.trans hu₁0.symm) hv_zero
      (fun ε hε ↦ ⟨(hu₁_sol ε (hIcc_W₁ hε)).1, (hu₁_sol ε (hIcc_W₁ hε)).2.1⟩)
  obtain ⟨hu₁1, htend_u₁, -⟩ := boundary_compatibility_tendsto diskLinear hh_ne isUnit_diskAuxH
    (contDiff_diskCubicOp.of_le (by simp)) 0 ((diskCubicOp_eq_zero_iff diskExactSol).mpr rfl)
    (fun w hw ↦ (diskCubicOp_eq_zero_iff w).mp hw)
    (continuousOn_extended_curve hu₁_ana hIcc_W₁)
    (fun ε hε ↦ (hu₁_sol ε (hIcc_W₁ hε)).2.1)
  -- Global real-analytic HPM continuation (h = 1, H = 1, R = 2/5, q = 1/2)
  obtain ⟨W_hpm, φ, hW_hpm_open, -, hIcc_Whpm, hφ0, hφ_sol, hφ_ana, -, -, -⟩ :=
    exists_analytic_homotopy_curve_of_contraction
      (ContinuousLinearEquiv.refl ℝ Disk2DBanach) 1 (1 : Disk2DBanach) (F := diskCubicOp) 0
      (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (1 / 2 : ℝ≥0) < 1)
      lipschitzOnWith_diskCubic_hpmAuxResidual norm_diskCubic_hpmAuxResidual_zero_lt
      (analyticOnNhd_diskCubicOp.mono (Set.subset_univ _))
  obtain ⟨hφ1, -, -⟩ := boundary_compatibility_tendsto diskLinear one_ne_zero isUnit_one
    (contDiff_diskCubicOp.of_le (by simp)) 0 ((diskCubicOp_eq_zero_iff diskExactSol).mpr rfl)
    (fun w hw ↦ (diskCubicOp_eq_zero_iff w).mp hw)
    (continuousOn_extended_curve hφ_ana hIcc_Whpm)
    (fun p hp ↦ (hφ_sol p (hIcc_Whpm hp)).2.1)
  have hφ_both : ∀ p ∈ W_hpm,
      hamZerothOrder diskLinear (-1) (1 : Disk2DBanach) diskCubicOp 0 p (φ p) = 0 ∧
      hpmHomotopy diskLinear diskCubicNonlin diskSource 0 p (φ p) = 0 := by
    intro p hp
    have hhom : homotopyOp diskLinear 1 (1 : Disk2DBanach) diskCubicOp 0 (p, φ p) = 0 :=
      (hφ_sol p hp).2.1
    have hham : hamZerothOrder diskLinear (-1) (1 : Disk2DBanach) diskCubicOp 0 p (φ p) = 0 := by
      rw [hamZerothOrder_eq_homotopyOp, neg_neg]
      exact hhom
    have hhpm : hpmHomotopy diskLinear diskCubicNonlin diskSource 0 p (φ p) = 0 := by
      rw [← hamZerothOrder_specializes_to_hpm (Ω := unitDisk2D)
        diskLinear diskCubicNonlin diskSource 0 p (φ p), ← diskCubicOp_def]
      exact hham
    exact ⟨hham, hhpm⟩
  have hmid_ne : u₁ (1 / 2) ≠ φ (1 / 2) := by
    intro hmid_eq
    have hhalf_mem1 : (1 / 2 : ℝ) ∈ W₁ := hIcc_W₁ ⟨by norm_num, by norm_num⟩
    have hhalf_mem2 : (1 / 2 : ℝ) ∈ W_hpm := hIcc_Whpm ⟨by norm_num, by norm_num⟩
    have eq1 : homotopyOp diskLinear (4 / 5) diskAuxH diskCubicOp 0 (1 / 2, u₁ (1 / 2)) = 0 :=
      (hu₁_sol (1 / 2) hhalf_mem1).2.1
    have eq2 :
        homotopyOp diskLinear 1 (1 : Disk2DBanach) diskCubicOp 0 (1 / 2, u₁ (1 / 2)) = 0 := by
      rw [hmid_eq]
      exact (hφ_sol (1 / 2) hhalf_mem2).2.1
    let r₀ : ↥unitDisk2D := ⟨0, zero_mem_unitDisk2D⟩
    have hr1 : (1 - (1 / 2 : ℝ)) * u₁ (1 / 2) r₀ +
        ((1 / 2 : ℝ) * (4 / 5)) * (diskAuxFn r₀.1 * diskCubicOp (u₁ (1 / 2)) r₀) = 0 := by
      simpa [homotopyOp_apply, smul_eq_mul] using DFunLike.congr_fun eq1 r₀
    have hr2 : (1 - (1 / 2 : ℝ)) * u₁ (1 / 2) r₀ +
        ((1 / 2 : ℝ) * 1) * diskCubicOp (u₁ (1 / 2)) r₀ = 0 := by
      simpa [homotopyOp_apply, smul_eq_mul] using DFunLike.congr_fun eq2 r₀
    have haux0 : diskAuxFn r₀.1 = 1 := by simp [r₀, diskAuxFn]
    rw [haux0] at hr1
    have hFc0 : diskCubicOp (u₁ (1 / 2)) r₀ = 0 := by linarith
    have hu_half0 : u₁ (1 / 2) r₀ = 0 := by linarith
    have hexp : u₁ (1 / 2) r₀ + (u₁ (1 / 2) r₀) ^ 3 - diskSourceFn r₀.1 = 0 := by
      simpa [diskCubicOp_apply] using hFc0
    rw [hu_half0] at hexp
    simp [r₀, diskSourceFn, diskExactFn] at hexp
    norm_num at hexp
  have hφ_cd0 : ContDiffAt ℝ ∞ φ 0 :=
    (hφ_ana 0 (hIcc_Whpm ⟨le_rfl, zero_le_one⟩)).contDiffAt
  have hev_ham : ∀ᶠ p in 𝓝 (0 : ℝ),
      hamZerothOrder diskLinear (-1) (1 : Disk2DBanach) diskCubicOp 0 p (φ p) = 0 :=
    Filter.eventually_of_mem (hW_hpm_open.mem_nhds (hIcc_Whpm ⟨le_rfl, zero_le_one⟩))
      fun p hp ↦ (hφ_both p hp).1
  have hev_hpm : ∀ᶠ p in 𝓝 (0 : ℝ),
      hpmHomotopy diskLinear diskCubicNonlin diskSource 0 p (φ p) = 0 :=
    Filter.eventually_of_mem (hW_hpm_open.mem_nhds (hIcc_Whpm ⟨le_rfl, zero_le_one⟩))
      fun p hp ↦ (hφ_both p hp).2
  refine ⟨not_finiteDimensional_disk2DBanach, hscale, hinv, hsmall, hball, htay,
    W₁, u₁, hW₁_open, hIcc_W₁, hu₁_ana, hu₁0, hu₁1, hu₁_sol, h_cont_unique,
    extended_curve_eps_delta hu₁_ana hIcc_W₁, htend_u₁,
    W_hpm, φ, hW_hpm_open, hIcc_Whpm, hφ_ana, hφ0, hφ1, hmid_ne, hφ_both, ?_⟩
  intro k hk
  have hdef_k : diskLinear (taylorCoeff φ k - hamChi k • taylorCoeff φ (k - 1)) =
      (-1 : ℝ) • ((1 : Disk2DBanach) • hamDeformationResidual diskCubicOp φ k) :=
    ham_higher_order_deformation diskLinear (-1) (1 : Disk2DBanach) diskCubicOp 0
      hφ_cd0 contDiff_diskCubicOp.contDiffAt hφ0 hk hev_ham
  have hrec_k : hpmRecursiveResidual diskLinear diskCubicNonlin diskSource 0 φ k = 0 :=
    hpm_higher_order_recursion diskLinear diskCubicNonlin diskSource 0
      hφ_cd0 contDiff_diskCubicNonlin.contDiffAt hφ0 hk hev_hpm
  refine ⟨hdef_k, hrec_k, fun ψ hψ_cd hψ_sol p ↦ ?_⟩
  have hev_ham' : ∀ᶠ q in 𝓝 (0 : ℝ),
      hamZerothOrder diskLinear (-1) (1 : Disk2DBanach)
        (nonlinearOp diskLinear diskCubicNonlin diskSource) 0 q (φ q) = 0 := by
    rw [← diskCubicOp_def]
    exact hev_ham
  exact taylorPartialSum_eq_of_ham_hpm Function.injective_id diskCubicNonlin diskSource 0
    hφ_cd0 hψ_cd contDiff_diskCubicNonlin.contDiffAt hev_ham' hψ_sol k hk p

end CubicSystem

/-! ### Part 3: Standing-Assumption-Compliant Infinite-Dimensional Counterexamples -/

section Counterexamples

/-! #### Counterexample 1: Unsubtracted Taylor Remainder on `Disk2DBanach` -/

/-- On the infinite-dimensional Banach space `Disk2DBanach`, the real-analytic cubic operator
`diskCubicOp` satisfies `fderiv ℝ diskCubicOp 0 = diskLinear` with homogeneous reference solution
`u₀ = 0`, yet the unsubtracted difference `diskCubicOp u - fderiv ℝ diskCubicOp 0 (u - 0)` fails
to be `O(‖u - 0‖ ^ 2)` near `0` because `diskCubicOp 0 = -diskSource ≠ 0`. -/
theorem diskCubic_not_unsubtracted_taylor_isBigO :
    ¬ ((fun u ↦ diskCubicOp u - fderiv ℝ diskCubicOp 0 (u - 0)) =O[𝓝 (0 : Disk2DBanach)]
        (fun u ↦ ‖u - 0‖ ^ 2)) := by
  rw [unsubtracted_residual_isBigO_sq_iff (contDiff_diskCubicOp.contDiffAt.of_le (by norm_num))]
  rw [diskCubicOp_apply]
  simp [diskSource_ne_zero]

/-! #### Counterexample 2: `C^1` vs `C^∞` Regularity on `Disk2DBanach` -/

private noncomputable def evalOriginCLM : Disk2DBanach →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u ⟨0, zero_mem_unitDisk2D⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun u ↦ by simpa using u.norm_coe_le_norm ⟨0, zero_mem_unitDisk2D⟩)

private noncomputable def constDiskCLM : ℝ →L[ℝ] Disk2DBanach :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (1 : Disk2DBanach)

private lemma contDiff_one_not_two_scalar_absSq :
    ContDiff ℝ 1 (fun t : ℝ ↦ t * |t|) ∧ ¬ ContDiff ℝ 2 (fun t : ℝ ↦ t * |t|) := by
  let f : ℝ → ℝ := fun x ↦ x * |x|
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (2 * |x|) x := fun x ↦ by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hd : HasDerivAt (fun t : ℝ ↦ -(t * t)) (-(x + x)) x := by
        convert ((hasDerivAt_id x).mul (hasDerivAt_id x)).neg using 1
        · ext t; simp
        · simp
      refine (hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Iio_mem_nhds hx)
        fun t ht ↦ by simp [f, abs_of_neg ht])).congr_deriv ?_
      simp [abs_of_neg hx]; ring
    · rw [hasDerivAt_iff_isLittleO_nhds_zero]
      simp only [f, zero_add, abs_zero, mul_zero, sub_zero, zero_mul]
      refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
      have habs : |h| < c := by simpa [Real.dist_eq] using hh
      simp only [smul_zero, sub_zero, Real.norm_eq_abs, abs_mul, abs_abs]
      nlinarith [abs_nonneg h]
    · have hd : HasDerivAt (fun t : ℝ ↦ t * t) (x + x) x := by
        convert (hasDerivAt_id x).mul (hasDerivAt_id x) using 1
        · ext t; simp
        · simp
      refine (hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx)
        fun t ht ↦ by simp [f, abs_of_pos ht])).congr_deriv ?_
      simp [abs_of_pos hx]; ring
  have hderiv_eq : deriv f = fun x : ℝ ↦ 2 * |x| := funext fun x ↦ (hf_deriv x).deriv
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hf_deriv x).differentiableAt, by
    rw [hderiv_eq]; exact continuous_const.mul continuous_abs⟩, fun hc2 ↦ ?_⟩
  have hdiff : DifferentiableAt ℝ (deriv f) 0 :=
    ((contDiff_succ_iff_deriv.mp hc2).2.2.differentiable one_ne_zero).differentiableAt
  rw [hderiv_eq] at hdiff
  set c := deriv (fun x : ℝ ↦ 2 * |x|) 0
  have hc := hdiff.hasDerivAt
  have h1 : Tendsto (fun t : ℝ ↦ t⁻¹ • (2 * |0 + t| - 2 * |0|)) (𝓝[>] 0) (𝓝 2) :=
    Tendsto.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦ by
      simp only [zero_add, abs_zero, mul_zero, sub_zero, smul_eq_mul]
      rw [abs_of_pos ht]; field_simp [ne_of_gt ht]) tendsto_const_nhds
  have h2 : Tendsto (fun t : ℝ ↦ t⁻¹ • (2 * |0 + t| - 2 * |0|)) (𝓝[<] 0) (𝓝 (-2)) :=
    Tendsto.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦ by
      simp only [zero_add, abs_zero, mul_zero, sub_zero, smul_eq_mul]
      rw [abs_of_neg ht]; field_simp [ne_of_lt ht]) tendsto_const_nhds
  have hpos : c = 2 := tendsto_nhds_unique
    (hc.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)) h1
  have hneg : c = -2 := tendsto_nhds_unique
    (hc.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_lt hx)) h2
  linarith

/-- On the infinite-dimensional Banach space `Disk2DBanach`, there exists a nonlinear operator `F`
that is everywhere Fréchet differentiable with continuous Fréchet derivative (`ContDiff ℝ 1 F`),
yet is neither `C^2` nor `C^∞`-smooth (`¬ ContDiff ℝ ∞ F`). -/
theorem exists_disk2D_contDiff_one_not_contDiff_top :
    ∃ F : Disk2DBanach → Disk2DBanach,
      ContDiff ℝ 1 F ∧ Differentiable ℝ F ∧ Continuous (fderiv ℝ F) ∧
        ¬ ContDiff ℝ 2 F ∧ ¬ ContDiff ℝ ∞ F := by
  obtain ⟨hf1, hf_not2⟩ := contDiff_one_not_two_scalar_absSq
  let F : Disk2DBanach → Disk2DBanach :=
    fun u ↦ (u ⟨0, zero_mem_unitDisk2D⟩ * |u ⟨0, zero_mem_unitDisk2D⟩|) • (1 : Disk2DBanach)
  have hF_comp : F = constDiskCLM ∘ (fun t : ℝ ↦ t * |t|) ∘ evalOriginCLM := by
    ext u r
    simp [F, constDiskCLM, evalOriginCLM]
  have hF1 : ContDiff ℝ 1 F := by
    rw [hF_comp]
    exact constDiskCLM.contDiff.comp (hf1.comp evalOriginCLM.contDiff)
  have hF_not2 : ¬ ContDiff ℝ 2 F := by
    intro hF2
    have hretract : (fun t : ℝ ↦ t * |t|) = evalOriginCLM ∘ F ∘ constDiskCLM := by
      ext t
      simp [F, constDiskCLM, evalOriginCLM]
    have hf2 : ContDiff ℝ 2 (fun t : ℝ ↦ t * |t|) := by
      rw [hretract]
      exact evalOriginCLM.contDiff.comp (hF2.comp constDiskCLM.contDiff)
    exact hf_not2 hf2
  exact ⟨F, hF1, hF1.differentiable one_ne_zero, hF1.continuous_fderiv one_ne_zero,
    hF_not2, fun hF_top ↦ hF_not2 (hF_top.of_le (by simp))⟩

/-! #### Counterexample 3: Injective Linear Operator on `Disk2DBanach` Not Invertible -/

/-- Squared Euclidean radius `r ↦ r 0 ^ 2 + r 1 ^ 2` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def diskRadSqFn (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  r 0 ^ 2 + r 1 ^ 2

/-- `diskRadSqFn` is everywhere real-analytic on `EuclideanSpace ℝ (Fin 2)`. -/
theorem analyticOnNhd_diskRadSqFn : AnalyticOnNhd ℝ diskRadSqFn Set.univ := fun r _ ↦
  ((analyticAt_coord 0 r).pow 2).add ((analyticAt_coord 1 r).pow 2)

/-- Radial-square real-analytic multiplier `r ↦ r 0 ^ 2 + r 1 ^ 2` restricted to `Disk2DBanach`. -/
noncomputable def diskRadSq : Disk2DBanach :=
  bcfOfAnalyticOnClosure isBounded_unitDisk2D
    (analyticOnNhd_diskRadSqFn.mono (Set.subset_univ _))

/-- Characterization of `diskRadSq`. -/
theorem diskRadSq_def :
    diskRadSq =
      bcfOfAnalyticOnClosure isBounded_unitDisk2D
        (analyticOnNhd_diskRadSqFn.mono (Set.subset_univ _)) := by rfl

@[simp, grind =]
theorem diskRadSq_apply (r : ↥unitDisk2D) : diskRadSq r = diskRadSqFn r.1 :=
  bcfOfAnalyticOnClosure_apply _ _ r

/-- On the infinite-dimensional Banach space `Disk2DBanach`, multiplication by `r 0 ^ 2 + r 1 ^ 2`
defines an injective continuous linear operator `T` (so `T u = 0 ↔ u = 0`, giving a unique
homogeneous reference solution `u₀ = 0`) that is not surjective (`1 ∉ Set.range T`) and hence not
invertible (`¬ T.IsInvertible`). -/
theorem exists_disk2D_injective_clm_not_isInvertible :
    ∃ T : Disk2DBanach →L[ℝ] Disk2DBanach,
      Function.Injective T ∧ (∀ u : Disk2DBanach, T u = 0 ↔ u = 0) ∧
        (1 : Disk2DBanach) ∉ Set.range T ∧ ¬ T.IsInvertible := by
  let T : Disk2DBanach →L[ℝ] Disk2DBanach := auxMulCLM (Y := Disk2DBanach) diskRadSq
  have hne : ∃ r ∈ unitDisk2D, diskRadSqFn r ≠ 0 :=
    ⟨!₂[(1 / 2 : ℝ), 0], halfAxis_mem_unitDisk2D, by simp [diskRadSqFn]⟩
  have hzero_iff : ∀ u : Disk2DBanach, T u = 0 ↔ u = 0 := by
    intro u
    have hpt : T u = 0 ↔ ∀ r : ↥unitDisk2D, (1 : ℝ) * diskRadSqFn r.1 * u r = 0 := by
      rw [BoundedContinuousFunction.ext_iff]
      refine forall_congr' fun r ↦ ?_
      simp [T, smul_eq_mul]
    exact hpt.trans
      (bcf_scaled_eq_zero_iff_of_analyticOnNhd isOpen_unitDisk2D isPreconnected_unitDisk2D
        one_ne_zero (analyticOnNhd_diskRadSqFn.mono (Set.subset_univ _)) hne u)
  have hinj : Function.Injective T := by
    intro u v huv
    exact sub_eq_zero.mp ((hzero_iff (u - v)).mp (by rw [map_sub, huv, sub_self]))
  have hnot_mem : (1 : Disk2DBanach) ∉ Set.range T := by
    rintro ⟨u, hu⟩
    have hev := DFunLike.congr_fun hu ⟨0, zero_mem_unitDisk2D⟩
    simp only [T, auxMulCLM_apply, smul_eq_mul] at hev
    have hev' : diskRadSq ⟨0, zero_mem_unitDisk2D⟩ * u ⟨0, zero_mem_unitDisk2D⟩ = 1 := hev
    rw [diskRadSq_apply] at hev'
    simp [diskRadSqFn] at hev'
  exact ⟨T, hinj, hzero_iff, hnot_mem, fun ⟨e, he⟩ ↦ hnot_mem ⟨e.symm 1, by simp [← he]⟩⟩

/-! #### Counterexample 4: Fold Cubic Operator on `Disk2DBanach` Without Global Homotopy Path -/

/-- Fold-cubic nonlinear operator `u ↦ (-3) • u + u ^ 3 - (-3) • 1` on `Disk2DBanach`. -/
noncomputable def diskFoldCubicOp : Disk2DBanach → Disk2DBanach :=
  nonlinearOp ((-3 : ℝ) • ContinuousLinearMap.id ℝ Disk2DBanach) diskCubicNonlin
    ((-3 : ℝ) • (1 : Disk2DBanach))

/-- Explicit `nonlinearOp` decomposition of `diskFoldCubicOp`. -/
theorem diskFoldCubicOp_def :
    diskFoldCubicOp =
      nonlinearOp ((-3 : ℝ) • ContinuousLinearMap.id ℝ Disk2DBanach) diskCubicNonlin
        ((-3 : ℝ) • (1 : Disk2DBanach)) := by rfl

@[simp, grind =]
theorem diskFoldCubicOp_apply (u : Disk2DBanach) :
    diskFoldCubicOp u = (-3 : ℝ) • u + u ^ 3 - (-3 : ℝ) • (1 : Disk2DBanach) := by
  rw [diskFoldCubicOp_def, nonlinearOp_apply, diskCubicNonlin_apply]
  rfl

private lemma hasFDerivAt_diskFoldCubicOp (u : Disk2DBanach) :
    HasFDerivAt diskFoldCubicOp
      ((-3 : ℝ) • ContinuousLinearMap.id ℝ Disk2DBanach + auxMulCLM (3 • u ^ 2)) u := by
  rw [show diskFoldCubicOp =
      fun v : Disk2DBanach ↦ (-3 : ℝ) • v + diskCubicNonlin v - (-3 : ℝ) • (1 : Disk2DBanach) from
    funext fun v ↦ by rw [diskFoldCubicOp_apply, diskCubicNonlin_apply]]
  exact (((hasFDerivAt_id u).const_smul (-3 : ℝ)).add
    (hasFDerivAt_diskCubicNonlin u)).sub_const _

/-- On the infinite-dimensional Banach space `Disk2DBanach`, `diskFoldCubicOp` is everywhere
real-analytic and `C^∞`-smooth, its linearization at `u₀ = 0` is
`L_opt = fderiv ℝ diskFoldCubicOp 0 = (-3) • id` (invertible, with unique homogeneous solution
`0`), and `diskFoldCubicOp` possesses a globally unique exact solution `u_star : Disk2DBanach` at
which `fderiv ℝ diskFoldCubicOp u_star` is also invertible; nevertheless, for `h = 1` and `H = 1`,
no continuous curve `u : ℝ → Disk2DBanach` on `[0, 1]` solves
`homotopyOp (fderiv ℝ diskFoldCubicOp 0) 1 1 diskFoldCubicOp 0 (ε, u ε) = 0`. -/
theorem diskFoldCubic_no_continuous_homotopy_curve :
    AnalyticOnNhd ℝ diskFoldCubicOp Set.univ ∧
    ContDiff ℝ ∞ diskFoldCubicOp ∧
    fderiv ℝ diskFoldCubicOp 0 = (-3 : ℝ) • ContinuousLinearMap.id ℝ Disk2DBanach ∧
    (fderiv ℝ diskFoldCubicOp 0).IsInvertible ∧
    (∃ u_star : Disk2DBanach,
      (∀ u : Disk2DBanach, diskFoldCubicOp u = 0 ↔ u = u_star) ∧
      (fderiv ℝ diskFoldCubicOp u_star).IsInvertible) ∧
    ¬ ∃ u : ℝ → Disk2DBanach, ContinuousOn u (Set.Icc (0 : ℝ) 1) ∧
      ∀ ε ∈ Set.Icc (0 : ℝ) 1,
        homotopyOp (fderiv ℝ diskFoldCubicOp 0) 1 (1 : Disk2DBanach) diskFoldCubicOp 0
          (ε, u ε) = 0 := by
  let L_neg3 : Disk2DBanach →L[ℝ] Disk2DBanach :=
    (-3 : ℝ) • ContinuousLinearMap.id ℝ Disk2DBanach
  have hana : AnalyticOnNhd ℝ diskFoldCubicOp Set.univ := fun u _ ↦ by
    rw [show diskFoldCubicOp = fun v : Disk2DBanach ↦
        L_neg3 v + v ^ 3 - (-3 : ℝ) • (1 : Disk2DBanach) from funext diskFoldCubicOp_apply]
    exact ((L_neg3.analyticAt u).add (analyticAt_id.pow 3)).sub analyticAt_const
  have hcd : ContDiff ℝ ∞ diskFoldCubicOp := by
    rw [show diskFoldCubicOp = fun v : Disk2DBanach ↦
        L_neg3 v + v ^ 3 - (-3 : ℝ) • (1 : Disk2DBanach) from funext diskFoldCubicOp_apply]
    exact (L_neg3.contDiff.add (contDiff_id.pow 3)).sub contDiff_const
  have hfderiv0 : fderiv ℝ diskFoldCubicOp 0 =
      (-3 : ℝ) • ContinuousLinearMap.id ℝ Disk2DBanach := by
    rw [(hasFDerivAt_diskFoldCubicOp 0).fderiv]
    simp
  have hinv0 : (fderiv ℝ diskFoldCubicOp 0).IsInvertible := by
    rw [hfderiv0]
    exact ⟨Units.mk0 (-3 : ℝ) (by norm_num) • ContinuousLinearEquiv.refl ℝ Disk2DBanach,
      by ext v; simp⟩
  -- Construct unique scalar root c ∈ (-3, -2) of t^3 - 3*t + 3 = 0 by IVT
  let q : ℝ → ℝ := fun t ↦ t ^ 3 - 3 * t + 3
  have hq_cont : ContinuousOn q (Set.Icc (-3 : ℝ) (-2)) :=
    (((continuous_pow 3).sub (continuous_const.mul continuous_id)).add
      continuous_const).continuousOn
  obtain ⟨c, hc_Icc, hqc⟩ := intermediate_value_Icc (by norm_num : (-3 : ℝ) ≤ -2) hq_cont
    (show (0 : ℝ) ∈ Set.Icc (q (-3)) (q (-2)) by dsimp [q]; norm_num)
  have hc_lt : c < -2 := lt_of_le_of_ne hc_Icc.2 fun hc_eq ↦ by
    rw [hc_eq] at hqc; dsimp [q] at hqc; norm_num at hqc
  have hc_sq : 4 < c ^ 2 := by nlinarith
  have hq_uniq : ∀ t : ℝ, q t = 0 ↔ t = c := by
    intro t
    refine ⟨fun ht ↦ ?_, by rintro rfl; exact hqc⟩
    have hfac : (t - c) * ((t + c / 2) ^ 2 + (3 / 4 : ℝ) * c ^ 2 - 3) = 0 := by
      linarith [show (t - c) * ((t + c / 2) ^ 2 + (3 / 4 : ℝ) * c ^ 2 - 3) = q t - q c by
        dsimp [q]; ring]
    have hpos : 0 < (t + c / 2) ^ 2 + (3 / 4 : ℝ) * c ^ 2 - 3 := by
      nlinarith [sq_nonneg (t + c / 2)]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos.ne')
  let u_star : Disk2DBanach := c • (1 : Disk2DBanach)
  have hu_star_iff : ∀ u : Disk2DBanach, diskFoldCubicOp u = 0 ↔ u = u_star := by
    intro u
    rw [BoundedContinuousFunction.ext_iff, BoundedContinuousFunction.ext_iff]
    refine forall_congr' fun r ↦ ?_
    have heval : diskFoldCubicOp u r = q (u r) := by
      rw [diskFoldCubicOp_apply]
      simp [q]
      ring
    rw [heval]
    simpa [u_star] using hq_uniq (u r)
  have hu_star_inv : (fderiv ℝ diskFoldCubicOp u_star).IsInvertible := by
    have hdf : fderiv ℝ diskFoldCubicOp u_star =
        (3 * c ^ 2 - 3) • ContinuousLinearMap.id ℝ Disk2DBanach := by
      rw [(hasFDerivAt_diskFoldCubicOp u_star).fderiv]
      ext v r
      simp [u_star, smul_eq_mul]
      ring
    rw [hdf]
    exact ⟨Units.mk0 (3 * c ^ 2 - 3) (by nlinarith) • ContinuousLinearEquiv.refl ℝ Disk2DBanach,
      by ext v; simp⟩
  refine ⟨hana, hcd, hfderiv0, hinv0, ⟨u_star, hu_star_iff, hu_star_inv⟩, ?_⟩
  rintro ⟨u, hu_cont, hu_zero⟩
  have hL_inj : Function.Injective (fderiv ℝ diskFoldCubicOp 0) := by
    rw [hfderiv0]
    intro x y hxy
    have hxy' : (-3 : ℝ) • x = (-3 : ℝ) • y := by simpa using hxy
    exact smul_right_injective Disk2DBanach (by norm_num : (-3 : ℝ) ≠ 0) hxy'
  have hu0 : u 0 = 0 :=
    (homotopyOp_zero_eq_zero_iff hL_inj 1 (1 : Disk2DBanach) diskFoldCubicOp 0 (u 0)).mp
      (hu_zero 0 ⟨le_rfl, zero_le_one⟩)
  have hu1 : u 1 = u_star := by
    have h1 := hu_zero 1 ⟨zero_le_one, le_rfl⟩
    rw [homotopyOp_one_eq_zero_iff _ one_ne_zero isUnit_one] at h1
    exact (hu_star_iff (u 1)).mp h1
  let γ : ℝ → ℝ := fun ε ↦ evalOriginCLM (u ε)
  have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) :=
    evalOriginCLM.continuous.comp_continuousOn hu_cont
  have hγ0 : γ 0 = 0 := by simp [γ, hu0]
  have hγ1 : γ 1 = c := by simp [γ, hu1, u_star, evalOriginCLM]
  obtain ⟨ε₁, hε₁_Icc, hγε₁⟩ := intermediate_value_Icc' zero_le_one hγ_cont
    (show (-2 : ℝ) ∈ Set.Icc (γ 1) (γ 0) by rw [hγ0, hγ1]; exact ⟨hc_lt.le, by norm_num⟩)
  have hpt := DFunLike.congr_fun (hu_zero ε₁ hε₁_Icc) ⟨0, zero_mem_unitDisk2D⟩
  rw [homotopyOp_apply, hfderiv0] at hpt
  have hγ_def : u ε₁ ⟨0, zero_mem_unitDisk2D⟩ = -2 := hγε₁
  simp [smul_eq_mul, hγ_def] at hpt
  linarith [hε₁_Icc.2]

/-! #### Counterexample 5: Midpoint Singularity and Degenerate Endpoint Root on `Disk2DBanach` -/

/-- Failure of convex-combination invertibility at `ε = 1 / 2` on `Disk2DBanach`:
1. For `diskCubicOp` with `L_opt = diskLinear = fderiv ℝ diskCubicOp 0`, `h = -1`, `H = 1`, both
   endpoint operators `diskLinear` and `(-1 : ℝ) • ((auxMulCLM 1).comp (fderiv ℝ diskCubicOp 0))`
   are invertible on `Disk2DBanach`, yet at `ε = 1 / 2` the spatial Fréchet derivative of
   `homotopyOp` at `u = 0` vanishes identically and is not invertible;
2. For the linear inhomogeneous system `F_lin := nonlinearOp diskLinear 0 diskSource` on
   `Disk2DBanach` with unique exact root `diskSource` and everywhere invertible derivative
   `diskLinear`, at `ε = 1 / 2` the homotopy equation `homotopyOp diskLinear (-1) 1 F_lin 0` has
   no solution in `Disk2DBanach` and non-invertible `spatialFDeriv` everywhere. -/
theorem diskCubic_hpm_midpoint_singular :
    diskLinear.IsInvertible ∧
    ((-1 : ℝ) • ((auxMulCLM (1 : Disk2DBanach)).comp (fderiv ℝ diskCubicOp 0))).IsInvertible ∧
    spatialFDeriv (𝕜 := ℝ)
      (homotopyOp diskLinear (-1) (1 : Disk2DBanach) diskCubicOp 0) 0 (1 / 2) = 0 ∧
    ¬ (spatialFDeriv (𝕜 := ℝ)
        (homotopyOp diskLinear (-1) (1 : Disk2DBanach) diskCubicOp 0) 0 (1 / 2)).IsInvertible ∧
    ∀ u : Disk2DBanach,
      homotopyOp diskLinear (-1) (1 : Disk2DBanach)
        (nonlinearOp diskLinear 0 diskSource) 0 (1 / 2, u) ≠ 0 ∧
      ¬ (spatialFDeriv (𝕜 := ℝ)
          (homotopyOp diskLinear (-1) (1 : Disk2DBanach) (nonlinearOp diskLinear 0 diskSource) 0)
          u (1 / 2)).IsInvertible := by
  have hinv_id : diskLinear.IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ Disk2DBanach, rfl⟩
  have hinv_end :
      ((-1 : ℝ) • ((auxMulCLM (1 : Disk2DBanach)).comp (fderiv ℝ diskCubicOp 0))).IsInvertible := by
    rw [fderiv_diskCubicOp_zero, auxMulCLM_one, ContinuousLinearMap.id_comp]
    exact ⟨Units.mk0 (-1 : ℝ) (by norm_num) • ContinuousLinearEquiv.refl ℝ Disk2DBanach,
      by ext v; simp⟩
  have hsf0 :
      spatialFDeriv (𝕜 := ℝ)
        (homotopyOp diskLinear (-1) (1 : Disk2DBanach) diskCubicOp 0) 0 (1 / 2) = 0 := by
    rw [spatialFDeriv_homotopyOp diskLinear (-1) (1 : Disk2DBanach) 0 (1 / 2)
      (hasFDerivAt_diskCubicOp 0).differentiableAt, fderiv_diskCubicOp_zero, auxMulCLM_one]
    ext v
    simp
    norm_num
  have hnot_inv0 :
      ¬ (spatialFDeriv (𝕜 := ℝ)
          (homotopyOp diskLinear (-1) (1 : Disk2DBanach) diskCubicOp 0)
          0 (1 / 2)).IsInvertible := by
    rw [hsf0]
    rintro ⟨e, he⟩
    have h1 : (1 : Disk2DBanach) = 0 := by simpa using DFunLike.congr_fun he (e.symm 1)
    have h0 := DFunLike.congr_fun h1 ⟨0, zero_mem_unitDisk2D⟩
    simp at h0
  refine ⟨hinv_id, hinv_end, hsf0, hnot_inv0, fun u ↦ ⟨?_, ?_⟩⟩
  · intro heq
    have hval : homotopyOp diskLinear (-1) (1 : Disk2DBanach)
        (nonlinearOp diskLinear 0 diskSource) 0 (1 / 2, u) =
        (1 / 2 : ℝ) • diskSource := by
      rw [homotopyOp_apply, nonlinearOp_apply]
      ext r
      simp [smul_eq_mul]
      ring
    rw [hval] at heq
    exact diskSource_ne_zero ((smul_eq_zero.mp heq).resolve_left (by norm_num))
  · have hdiff_lin : HasFDerivAt (nonlinearOp diskLinear 0 diskSource) diskLinear u := by
      rw [show nonlinearOp diskLinear 0 diskSource =
          fun v : Disk2DBanach ↦ diskLinear v - diskSource from
        funext fun v ↦ by rw [nonlinearOp_apply, Pi.zero_apply, add_zero]]
      exact diskLinear.hasFDerivAt.sub_const diskSource
    have hsf_lin : spatialFDeriv (𝕜 := ℝ)
        (homotopyOp diskLinear (-1) (1 : Disk2DBanach) (nonlinearOp diskLinear 0 diskSource) 0)
        u (1 / 2) = 0 := by
      rw [spatialFDeriv_homotopyOp diskLinear (-1) (1 : Disk2DBanach) 0 (1 / 2)
        hdiff_lin.differentiableAt, hdiff_lin.fderiv, auxMulCLM_one]
      ext v
      simp
      norm_num
    rw [hsf_lin]
    rintro ⟨e, he⟩
    have h1 : (1 : Disk2DBanach) = 0 := by simpa using DFunLike.congr_fun he (e.symm 1)
    have h0 := DFunLike.congr_fun h1 ⟨0, zero_mem_unitDisk2D⟩
    simp at h0

/-- Degenerate-root cubic operator `u ↦ (u - diskExactSol) ^ 3` on `Disk2DBanach`. -/
noncomputable def diskDegenerateOp (u : Disk2DBanach) : Disk2DBanach :=
  (u - diskExactSol) ^ 3

/-- Functional characterization of `diskDegenerateOp`. -/
theorem diskDegenerateOp_def :
    diskDegenerateOp = fun u : Disk2DBanach ↦ (u - diskExactSol) ^ 3 := by rfl

@[simp, grind =]
theorem diskDegenerateOp_apply (u : Disk2DBanach) :
    diskDegenerateOp u = (u - diskExactSol) ^ 3 := by rfl

/-- Additive `nonlinearOp` decomposition of `diskDegenerateOp`. -/
theorem diskDegenerateOp_eq_nonlinearOp :
    diskDegenerateOp =
      nonlinearOp (auxMulCLM (3 • diskExactSol ^ 2))
        (fun u ↦ u ^ 3 - (3 • diskExactSol) * u ^ 2) (diskExactSol ^ 3) := by
  ext u r
  rw [diskDegenerateOp_apply, nonlinearOp_apply, auxMulCLM_apply]
  simp [smul_eq_mul]
  ring

private lemma hasFDerivAt_diskDegenerateOp (u : Disk2DBanach) :
    HasFDerivAt diskDegenerateOp (auxMulCLM (3 • (u - diskExactSol) ^ 2)) u := by
  refine (((hasFDerivAt_id u).sub_const diskExactSol).pow 3).congr_fderiv ?_
  ext v
  simp

private lemma strictMono_degScalarPoly {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    StrictMono (fun t : ℝ ↦ 3 * (1 - ε) * t + ε * (t - 1) ^ 3) := by
  intro a b hab
  have hcube : (a - 1) ^ 3 < (b - 1) ^ 3 := by
    set x := a - 1
    set y := b - 1
    have hxy : x < y := sub_lt_sub_right hab 1
    have hquad : 0 < x ^ 2 + x * y + y ^ 2 := by
      rcases eq_or_ne y 0 with hy0 | hy
      · nlinarith
      · have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
        nlinarith [sq_nonneg (x + y / 2)]
    have hdiff : y ^ 3 - x ^ 3 = (y - x) * (x ^ 2 + x * y + y ^ 2) := by ring
    have hpos : 0 < y ^ 3 - x ^ 3 := by
      rw [hdiff]
      exact mul_pos (sub_pos.mpr hxy) hquad
    linarith
  rcases eq_or_lt_of_le hε.1 with rfl | hε_pos
  · simp only [sub_zero, mul_one, zero_mul, add_zero]
    linarith
  · have hlin : 3 * (1 - ε) * a ≤ 3 * (1 - ε) * b :=
      mul_le_mul_of_nonneg_left hab.le (by linarith [hε.2])
    have hcub : ε * (a - 1) ^ 3 < ε * (b - 1) ^ 3 :=
      mul_lt_mul_of_pos_left hcube hε_pos
    linarith

/-- On the infinite-dimensional Banach space `Disk2DBanach`, `diskDegenerateOp` is everywhere
real-analytic and `C^∞`-smooth, its linearization `L_opt = fderiv ℝ diskDegenerateOp 0` is
invertible with unique homogeneous root `u₀ = 0`, `diskExactSol` is the globally unique exact
solution of `diskDegenerateOp u = 0`, and there exists a continuous homotopy curve
`u : ℝ → Disk2DBanach` on `[0, 1]` with `u 0 = 0`, `u 1 = diskExactSol`, and
`homotopyOp (fderiv ℝ diskDegenerateOp 0) 1 1 diskDegenerateOp 0 (ε, u ε) = 0` for all
`ε ∈ [0, 1]`; yet `fderiv ℝ diskDegenerateOp diskExactSol = 0`, so `spatialFDeriv` at
`(1, diskExactSol)` is not invertible. -/
theorem diskDegenerateRoot_not_isInvertible_at_one :
    AnalyticOnNhd ℝ diskDegenerateOp Set.univ ∧
    ContDiff ℝ ∞ diskDegenerateOp ∧
    fderiv ℝ diskDegenerateOp 0 = auxMulCLM (3 • diskExactSol ^ 2) ∧
    (fderiv ℝ diskDegenerateOp 0).IsInvertible ∧
    (∀ u : Disk2DBanach, diskDegenerateOp u = 0 ↔ u = diskExactSol) ∧
    (∃ u : ℝ → Disk2DBanach,
      ContinuousOn u (Set.Icc (0 : ℝ) 1) ∧ u 0 = 0 ∧ u 1 = diskExactSol ∧
      ∀ ε ∈ Set.Icc (0 : ℝ) 1,
        homotopyOp (fderiv ℝ diskDegenerateOp 0) 1 (1 : Disk2DBanach) diskDegenerateOp 0
          (ε, u ε) = 0) ∧
    fderiv ℝ diskDegenerateOp diskExactSol = 0 ∧
    ¬ (spatialFDeriv (𝕜 := ℝ)
        (homotopyOp (fderiv ℝ diskDegenerateOp 0) 1 (1 : Disk2DBanach) diskDegenerateOp 0)
        diskExactSol 1).IsInvertible := by
  have hana : AnalyticOnNhd ℝ diskDegenerateOp Set.univ := fun _ _ ↦
    (analyticAt_id.sub analyticAt_const).pow 3
  have hcd : ContDiff ℝ ∞ diskDegenerateOp :=
    (contDiff_id.sub contDiff_const).pow 3
  have hfderiv0 : fderiv ℝ diskDegenerateOp 0 = auxMulCLM (3 • diskExactSol ^ 2) := by
    rw [(hasFDerivAt_diskDegenerateOp 0).fderiv]
    simp
  have hunit3 : IsUnit ((3 : ℕ) • diskExactSol ^ 2) := by
    have h3 : IsUnit ((3 : ℝ) • (1 : Disk2DBanach)) :=
      isUnit_iff_exists_inv.mpr ⟨(1 / 3 : ℝ) • (1 : Disk2DBanach), by ext r; simp⟩
    have heq : ((3 : ℕ) • diskExactSol ^ 2) =
        ((3 : ℝ) • (1 : Disk2DBanach)) * diskExactSol ^ 2 := by
      ext r
      simp [smul_eq_mul]
    rw [heq]
    exact h3.mul (isUnit_diskExactSol.pow 2)
  have hinv0 : (fderiv ℝ diskDegenerateOp 0).IsInvertible := by
    rw [hfderiv0]
    exact isInvertible_auxMulCLM_of_isUnit hunit3
  have huniq : ∀ u : Disk2DBanach, diskDegenerateOp u = 0 ↔ u = diskExactSol := by
    intro u
    rw [BoundedContinuousFunction.ext_iff, BoundedContinuousFunction.ext_iff]
    refine forall_congr' fun r ↦ ?_
    change (u r - diskExactSol r) ^ 3 = 0 ↔ u r = diskExactSol r
    rw [pow_eq_zero_iff (by omega : 3 ≠ 0), sub_eq_zero]
  -- Construct continuous scalar root curve τ : [0, 1] → [0, 1] via compact closed-graph lemma
  let P : ℝ × ℝ → ℝ := fun p ↦ 3 * (1 - p.1) * p.2 + p.1 * (p.2 - 1) ^ 3
  have hP_cont : Continuous P :=
    ((continuous_const.mul (continuous_const.sub continuous_fst)).mul continuous_snd).add
      (continuous_fst.mul ((continuous_snd.sub continuous_const).pow 3))
  have hex : ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, P (ε, t) = 0 := by
    intro ε hε
    have ht_cont : ContinuousOn (fun t : ℝ ↦ P (ε, t)) (Set.Icc (0 : ℝ) 1) :=
      (hP_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    exact intermediate_value_Icc zero_le_one ht_cont
      ⟨by dsimp [P]; linarith [hε.1], by dsimp [P]; linarith [hε.2]⟩
  classical
  let τ : ℝ → ℝ := fun ε ↦ if hε : ε ∈ Set.Icc (0 : ℝ) 1 then (hex ε hε).choose else 0
  have hτ_mem : ∀ ε ∈ Set.Icc (0 : ℝ) 1, τ ε ∈ Set.Icc (0 : ℝ) 1 := fun ε hε ↦ by
    dsimp only [τ]; split_ifs; exact (hex ε hε).choose_spec.1
  have hτ_zero : ∀ ε ∈ Set.Icc (0 : ℝ) 1, P (ε, τ ε) = 0 := fun ε hε ↦ by
    dsimp only [τ]; split_ifs; exact (hex ε hε).choose_spec.2
  have hP_iff : ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, P (ε, t) = 0 ↔ t = τ ε := by
    intro ε hε t
    refine ⟨fun ht ↦ ?_, by rintro rfl; exact hτ_zero ε hε⟩
    exact (strictMono_degScalarPoly hε).injective (ht.trans (hτ_zero ε hε).symm)
  have hτ0 : τ 0 = 0 :=
    ((hP_iff 0 ⟨le_rfl, zero_le_one⟩ 0).mp (by simp [P])).symm
  have hτ1 : τ 1 = 1 :=
    ((hP_iff 1 ⟨zero_le_one, le_rfl⟩ 1).mp (by simp [P])).symm
  have hgraph_eq : {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = τ p.1} =
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ P p = 0} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun hp1 ↦ (hP_iff p.1 hp1 p.2).symm
  have hτ_cont : ContinuousOn τ (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_of_isClosed_graph_of_isCompact isCompact_Icc hτ_mem ?_
    rw [hgraph_eq]
    exact isClosed_homotopy_zero_locus hP_cont
  let u : ℝ → Disk2DBanach := fun ε ↦ τ ε • diskExactSol
  have hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) 1) := hτ_cont.smul continuousOn_const
  have hu0 : u 0 = 0 := by simp [u, hτ0]
  have hu1 : u 1 = diskExactSol := by simp [u, hτ1]
  have hu_hom : ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      homotopyOp (fderiv ℝ diskDegenerateOp 0) 1 (1 : Disk2DBanach) diskDegenerateOp 0
        (ε, u ε) = 0 := by
    intro ε hε
    rw [homotopyOp_apply, hfderiv0]
    ext r
    have hP0 : 3 * (1 - ε) * τ ε + ε * (τ ε - 1) ^ 3 = 0 := hτ_zero ε hε
    have hlhs : ((1 - ε) • auxMulCLM (3 • diskExactSol ^ 2) (u ε - 0) +
        (ε * 1) • ((1 : Disk2DBanach) • diskDegenerateOp (u ε))) r =
        (1 - ε) * (3 * diskExactFn r.1 ^ 2 * (τ ε * diskExactFn r.1)) +
          ε * (τ ε * diskExactFn r.1 - diskExactFn r.1) ^ 3 := by
      simp only [nsmul_eq_mul, Nat.cast_ofNat, sub_zero, auxMulCLM_apply, smul_eq_mul, mul_one,
        diskDegenerateOp_apply, one_mul, add_apply, smul_apply, mul_apply,
        BoundedContinuousFunction.coe_ofNat, Pi.ofNat_apply, pow_apply, diskExactSol_apply,
        sub_apply, u]
    rw [hlhs]
    calc
      (1 - ε) * (3 * diskExactFn r.1 ^ 2 * (τ ε * diskExactFn r.1)) +
          ε * (τ ε * diskExactFn r.1 - diskExactFn r.1) ^ 3
        = (3 * (1 - ε) * τ ε + ε * (τ ε - 1) ^ 3) * diskExactFn r.1 ^ 3 := by ring
      _ = 0 := by rw [hP0, zero_mul]
  have hfderiv_sol : fderiv ℝ diskDegenerateOp diskExactSol = 0 := by
    rw [(hasFDerivAt_diskDegenerateOp diskExactSol).fderiv]
    simp
  have hnot_inv1 :
      ¬ (spatialFDeriv (𝕜 := ℝ)
          (homotopyOp (fderiv ℝ diskDegenerateOp 0) 1 (1 : Disk2DBanach) diskDegenerateOp 0)
          diskExactSol 1).IsInvertible := by
    rw [isInvertible_spatialFDeriv_homotopyOp_one_iff _ one_ne_zero isUnit_one 0 diskExactSol
      (hasFDerivAt_diskDegenerateOp diskExactSol).differentiableAt, hfderiv_sol]
    rintro ⟨e, he⟩
    have h1 : (1 : Disk2DBanach) = 0 := by simpa using DFunLike.congr_fun he (e.symm 1)
    have h0 := DFunLike.congr_fun h1 ⟨0, zero_mem_unitDisk2D⟩
    simp at h0
  exact ⟨hana, hcd, hfderiv0, hinv0, huniq, ⟨u, hu_cont, hu0, hu1, hu_hom⟩, hfderiv_sol,
    hnot_inv1⟩

end Counterexamples

end Papers.arxiv_2604_13063
