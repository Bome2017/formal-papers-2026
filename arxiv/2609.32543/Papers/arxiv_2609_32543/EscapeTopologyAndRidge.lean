module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Massey, "Near-cancellation of
   enstrophy and strain requires shear or a balanced vortex", arXiv:2609.32543 (v1),
   https://arxiv.org/abs/2609.32543. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32543.WallAndSheetEscape
public import Papers.arxiv_2609_32543.WedgeBounds

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2609_32543.ShearAndBalancedVortex

/-!
# Dressed-Sheet Escape Sign, Depressed Cubic Discriminant, Silent Ridge, and Rolling-Up Sheet

This module formalizes under standard Lean axioms the sign-selected local escape topology of a
dressed rank-one shear sheet, the three-way spectral discriminant classification of trace-free
velocity gradients, the silent balanced-vortex ridge and asymmetric swirl/strain thresholds, the
alternating cores and braids of a rolling-up sheet, and a three-dimensional viscous Navier–Stokes
synthesis witness from `arXiv:2609.32543v1`.

Specifically, we establish:
1. In-plane `(t, n)` rotation and shear strain (`inPlaneRotation`, `inPlaneStrain`) on a dressed
   sheet `g t \otimes n + \epsilon b`, proving `(1/2)(g - \epsilon c)` and `(1/2)(g + \epsilon c)`
   when `t_i b_{ij} n_j` is absorbed into `g`, the strict sign-selection inequalities between
   in-plane rotation and strain, and the exact trace-free absorption decomposition.
2. Universal swirl (`exists_complex_pair_of_secondInvariant_pos`) for every trace-free tensor with
   `Q_a > 0`, together with the depressed cubic discriminant `cubicDiscriminant A = -4 Q_a^3 -
   27 R_a^2` and its three-way spectral characterization (`cubicDiscriminant_nonneg_iff_all_real`,
   `cubicDiscriminant_neg_iff_exists_complex`, `cubicDiscriminant_pos_iff_three_distinct_real`).
3. Leaving the sheet without leaving silence: the Cauchy–Schwarz trace-square inequality
   `|(M ^ 2).trace| ≤ ‖M‖ ^ 2`, the silent-ridge gate bound `|n_i b_{ij} t_j| ≤ \epsilon / (2 g)`,
   a non-nilpotent dressed-sheet witness growing an equilateral spectrum along the silent ridge,
   unconditional swirl immediately below the ridge (`c < -\epsilon / (2 g)`), negative pressure
   source immediately above the ridge (`c > \epsilon / (2 g)`), real hyperbolic strain above the
   cube-root threshold (`c ≥ 4 (\epsilon / g)^{1/3}`), and a concrete strain-dominated focus
   between the two positive-coupling thresholds.
4. Smooth incompressible kinematics of a rolling-up shear sheet `u = (g x_2, \epsilon \sin(k x_1),
   0)`, showing alternating swirling cores (`\pm i \sqrt{g \epsilon k}` at `x_1 = \pi / k`) and
   straining braids (`\pm \sqrt{g \epsilon k}` at `x_1 = 0`).
5. A joint three-dimensional smooth viscous Navier–Stokes continuum synthesis witness verifying
   incompressibility, Bradshaw's Poisson source identity, the sharp two-sided wedge
   `m ≤ 1 - f < wedgeUpperConstant * m < 3 m`, and the strict real Schur pure-shear distance bound.

## Main declarations

- `Papers.arxiv_2609_32543.inPlaneRotation`, `Papers.arxiv_2609_32543.inPlaneStrain`,
  `Papers.arxiv_2609_32543.inPlaneRotation_dressedSheet`,
  `Papers.arxiv_2609_32543.inPlaneStrain_dressedSheet`,
  `Papers.arxiv_2609_32543.inPlaneStrain_lt_inPlaneRotation_dressedSheet`,
  `Papers.arxiv_2609_32543.inPlaneRotation_lt_inPlaneStrain_dressedSheet`,
  `Papers.arxiv_2609_32543.dressedSheet_absorption_decomposition`.
- `Papers.arxiv_2609_32543.exists_complex_pair_of_secondInvariant_pos`,
  `Papers.arxiv_2609_32543.cubicDiscriminant`,
  `Papers.arxiv_2609_32543.cubicDiscriminant_nonneg_iff_all_real`,
  `Papers.arxiv_2609_32543.cubicDiscriminant_neg_iff_exists_complex`,
  `Papers.arxiv_2609_32543.cubicDiscriminant_pos_iff_three_distinct_real`.
- `Papers.arxiv_2609_32543.abs_trace_sq_le_norm_sq`,
  `Papers.arxiv_2609_32543.abs_sheetGate_le_of_isSilent_dressedSheet`,
  `Papers.arxiv_2609_32543.exists_silent_ridge_dressedSheet_nonNilpotent`,
  `Papers.arxiv_2609_32543.swirl_of_sheetGate_lt_neg_ridge`,
  `Papers.arxiv_2609_32543.neg_source_of_sheetGate_gt_ridge`,
  `Papers.arxiv_2609_32543.real_strain_of_sheetGate_ge_cbrt`,
  `Papers.arxiv_2609_32543.exists_real_strain_cbrt_witness`,
  `Papers.arxiv_2609_32543.exists_strainDominatedFocus_dressedSheet`.
- `Papers.arxiv_2609_32543.rollingUpSheet`,
  `Papers.arxiv_2609_32543.contDiff_rollingUpSheet`,
  `Papers.arxiv_2609_32543.isIncompressible_rollingUpSheet`,
  `Papers.arxiv_2609_32543.velocityGradient_rollingUpSheet`,
  `Papers.arxiv_2609_32543.secondInvariant_rollingUpSheet`,
  `Papers.arxiv_2609_32543.rollingUpSheet_core_swirl`,
  `Papers.arxiv_2609_32543.rollingUpSheet_braid_strain`.
- `Papers.arxiv_2609_32543.exists_threeDim_incompressible_flow_joint_synthesis`.

## Source correspondence

- `arXiv:2609.32543v1`, , , : in-plane
  rotation `\frac{1}{2}(g - \epsilon c)` and shear strain `\frac{1}{2}(g + \epsilon c)`, residual
  `t_i b_{ij} n_j` absorption into `g`, universal complex pair for `Q_a > 0`, strain-dominated
  focus below the cube-root threshold, and alternating cores and braids of the rolling-up sheet
  `u_1 = g x_2`, `u_2 = \epsilon \sin(k x_1)`.
- `arXiv:2609.32543v1`, , : silent balanced-vortex ridge at
  `|n_i b_{ij} t_j| ≤ \epsilon / (2 g)`, cubic discriminant separation between real and complex
  eigenvalue pairs, unconditional negative-coupling swirl, and positive-coupling cube-root strain
  threshold.
- `arXiv:2609.32543v1`, : pointwise synthesis of Bradshaw's Poisson source,
  the two-sided wedge, and proximity to pure shear on three-dimensional incompressible flows.

## Formalization Notes

None.
-/

public section

noncomputable section

open Polynomial
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace ContDiff

namespace Papers.arxiv_2609_32543

/-! ### In-Plane Rotation, In-Plane Shear Strain, and Residual Absorption -/

/-- In-plane `(t, n)` rotation component `t_i \Omega_{ij} n_j` of a velocity-gradient tensor `A`. -/
def inPlaneRotation (t n : EuclideanSpace ℝ (Fin 3)) (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ⟪t, Matrix.toEuclideanLin (rotationTensor A) n⟫_ℝ

/-- Definitional expansion of `inPlaneRotation`. -/
theorem inPlaneRotation_def (t n : EuclideanSpace ℝ (Fin 3)) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    inPlaneRotation t n A = ⟪t, Matrix.toEuclideanLin (rotationTensor A) n⟫_ℝ := by rfl

/-- In-plane `(t, n)` shear-strain component `t_i s_{ij} n_j` of a velocity-gradient tensor `A`. -/
def inPlaneStrain (t n : EuclideanSpace ℝ (Fin 3)) (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ⟪t, Matrix.toEuclideanLin (strainTensor A) n⟫_ℝ

/-- Definitional expansion of `inPlaneStrain`. -/
theorem inPlaneStrain_def (t n : EuclideanSpace ℝ (Fin 3)) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    inPlaneStrain t n A = ⟪t, Matrix.toEuclideanLin (strainTensor A) n⟫_ℝ := by rfl

private lemma etr_inner_toEuclideanLin (u v : EuclideanSpace ℝ (Fin 3))
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪u, Matrix.toEuclideanLin M v⟫_ℝ = ∑ i : Fin 3, ∑ j : Fin 3, u.ofLp i * M i j * v.ofLp j := by
  rw [ ← sheetGate_eq_inner v u M, sheetGate_def]

private lemma etr_sum_sq_of_norm_eq_one {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    ∑ i : Fin 3, (u.ofLp i) ^ 2 = 1 := by
  have h := congrArg (· ^ 2) hu
  rw [one_pow, EuclideanSpace.norm_sq_eq] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

private lemma etr_sum_mul_of_ortho {u v : EuclideanSpace ℝ (Fin 3)} (huv : ⟪u, v⟫_ℝ = 0) :
    ∑ i : Fin 3, u.ofLp i * v.ofLp i = 0 := by
  rw [PiLp.inner_apply] at huv
  simpa [RCLike.inner_apply, mul_comm] using huv

/-- General decomposition `inPlaneRotation t n A = \frac{1}{2}(t_i A_{ij} n_j - n_i A_{ij} t_j)`. -/
theorem inPlaneRotation_eq_half_sub (t n : EuclideanSpace ℝ (Fin 3))
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    inPlaneRotation t n A =
      (1 / 2 : ℝ) * (⟪t, Matrix.toEuclideanLin A n⟫_ℝ - sheetGate t n A) := by
  rw [inPlaneRotation_def, etr_inner_toEuclideanLin, etr_inner_toEuclideanLin, sheetGate_def]
  have hswap : (∑ i : Fin 3, ∑ j : Fin 3, n.ofLp i * A i j * t.ofLp j) =
      ∑ i : Fin 3, ∑ j : Fin 3, t.ofLp i * A j i * n.ofLp j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hswap, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [rotationTensor_apply]; ring

/-- General decomposition `inPlaneStrain t n A = \frac{1}{2}(t_i A_{ij} n_j + n_i A_{ij} t_j)`. -/
theorem inPlaneStrain_eq_half_add (t n : EuclideanSpace ℝ (Fin 3))
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    inPlaneStrain t n A =
      (1 / 2 : ℝ) * (⟪t, Matrix.toEuclideanLin A n⟫_ℝ + sheetGate t n A) := by
  rw [inPlaneStrain_def, etr_inner_toEuclideanLin, etr_inner_toEuclideanLin, sheetGate_def]
  have hswap : (∑ i : Fin 3, ∑ j : Fin 3, n.ofLp i * A i j * t.ofLp j) =
      ∑ i : Fin 3, ∑ j : Fin 3, t.ofLp i * A j i * n.ofLp j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hswap, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [strainTensor_apply]; ring

private lemma etr_inner_planeShearLayer_self {t n : EuclideanSpace ℝ (Fin 3)} (g : ℝ)
    (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) :
    ⟪t, Matrix.toEuclideanLin (planeShearLayer g t n) n⟫_ℝ = g := by
  rw [etr_inner_toEuclideanLin]
  have hfact : (∑ i : Fin 3, ∑ j : Fin 3, t.ofLp i * planeShearLayer g t n i j * n.ofLp j) =
      g * (∑ i : Fin 3, (t.ofLp i) ^ 2) * ∑ j : Fin 3, (n.ofLp j) ^ 2 := by
    simp only [Fin.sum_univ_three, planeShearLayer_apply]; ring
  rw [hfact, etr_sum_sq_of_norm_eq_one ht, etr_sum_sq_of_norm_eq_one hn, mul_one, mul_one]

private lemma etr_sheetGate_planeShearLayer_of_ortho {t n : EuclideanSpace ℝ (Fin 3)} (g : ℝ)
    (htn : ⟪t, n⟫_ℝ = 0) : sheetGate t n (planeShearLayer g t n) = 0 := by
  rw [sheetGate_def]
  have hfact : (∑ i : Fin 3, ∑ j : Fin 3, n.ofLp i * planeShearLayer g t n i j * t.ofLp j) =
      g * (∑ i : Fin 3, t.ofLp i * n.ofLp i) * ∑ j : Fin 3, t.ofLp j * n.ofLp j := by
    simp only [Fin.sum_univ_three, planeShearLayer_apply]; ring
  rw [hfact, etr_sum_mul_of_ortho htn, mul_zero]

private lemma etr_sheetGate_dressedSheet {g ε : ℝ} {t n : EuclideanSpace ℝ (Fin 3)}
    {b : Matrix (Fin 3) (Fin 3) ℝ} (htn : ⟪t, n⟫_ℝ = 0) :
    sheetGate t n (dressedSheet g t n ε b) = ε * sheetGate t n b := by
  have hlin : sheetGate t n (dressedSheet g t n ε b) =
      sheetGate t n (planeShearLayer g t n) + ε * sheetGate t n b := by
    rw [sheetGate_def, sheetGate_def, sheetGate_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [dressedSheet_apply, planeShearLayer_apply]; ring
  rw [hlin, etr_sheetGate_planeShearLayer_of_ortho g htn, zero_add]

private lemma etr_inner_dressedSheet {g ε : ℝ} {t n : EuclideanSpace ℝ (Fin 3)}
    {b : Matrix (Fin 3) (Fin 3) ℝ} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1)
    (hb_tn : ⟪t, Matrix.toEuclideanLin b n⟫_ℝ = 0) :
    ⟪t, Matrix.toEuclideanLin (dressedSheet g t n ε b) n⟫_ℝ = g := by
  have hlin : ⟪t, Matrix.toEuclideanLin (dressedSheet g t n ε b) n⟫_ℝ =
      ⟪t, Matrix.toEuclideanLin (planeShearLayer g t n) n⟫_ℝ +
        ε * ⟪t, Matrix.toEuclideanLin b n⟫_ℝ := by
    rw [dressedSheet_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, inner_smul_right]
  rw [hlin, etr_inner_planeShearLayer_self g ht hn, hb_tn, mul_zero, add_zero]

/-- On a dressed rank-one sheet `g t \otimes n + \epsilon b` with unit orthogonal `t, n` and
`t_i b_{ij} n_j = 0`, the in-plane rotation equals `\frac{1}{2}(g - \epsilon c)` where
`c = sheetGate t n b`. -/
theorem inPlaneRotation_dressedSheet {g ε : ℝ} {t n : EuclideanSpace ℝ (Fin 3)}
    {b : Matrix (Fin 3) (Fin 3) ℝ} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : ⟪t, n⟫_ℝ = 0)
    (hb_tn : ⟪t, Matrix.toEuclideanLin b n⟫_ℝ = 0) :
    inPlaneRotation t n (dressedSheet g t n ε b) = (1 / 2 : ℝ) * (g - ε * sheetGate t n b) := by
  rw [inPlaneRotation_eq_half_sub, etr_inner_dressedSheet ht hn hb_tn,
    etr_sheetGate_dressedSheet htn]

/-- On a dressed rank-one sheet `g t \otimes n + \epsilon b` with unit orthogonal `t, n` and
`t_i b_{ij} n_j = 0`, the in-plane shear strain equals `\frac{1}{2}(g + \epsilon c)` where
`c = sheetGate t n b`. -/
theorem inPlaneStrain_dressedSheet {g ε : ℝ} {t n : EuclideanSpace ℝ (Fin 3)}
    {b : Matrix (Fin 3) (Fin 3) ℝ} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : ⟪t, n⟫_ℝ = 0)
    (hb_tn : ⟪t, Matrix.toEuclideanLin b n⟫_ℝ = 0) :
    inPlaneStrain t n (dressedSheet g t n ε b) = (1 / 2 : ℝ) * (g + ε * sheetGate t n b) := by
  rw [inPlaneStrain_eq_half_add, etr_inner_dressedSheet ht hn hb_tn,
    etr_sheetGate_dressedSheet htn]

/-- For `0 < g` and `0 < ε`, negative coupling (`sheetGate t n b < 0`) strictly raises in-plane
rotation above in-plane shear strain, both algebraically and in magnitude. -/
theorem inPlaneStrain_lt_inPlaneRotation_dressedSheet {g ε : ℝ} {t n : EuclideanSpace ℝ (Fin 3)}
    {b : Matrix (Fin 3) (Fin 3) ℝ} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : ⟪t, n⟫_ℝ = 0)
    (hb_tn : ⟪t, Matrix.toEuclideanLin b n⟫_ℝ = 0) (hg : 0 < g) (hε : 0 < ε)
    (hc : sheetGate t n b < 0) :
    inPlaneStrain t n (dressedSheet g t n ε b) < inPlaneRotation t n (dressedSheet g t n ε b) ∧
      |inPlaneStrain t n (dressedSheet g t n ε b)| <
        inPlaneRotation t n (dressedSheet g t n ε b) := by
  rw [inPlaneRotation_dressedSheet ht hn htn hb_tn, inPlaneStrain_dressedSheet ht hn htn hb_tn]
  have hprod : ε * sheetGate t n b < 0 := mul_neg_of_pos_of_neg hε hc
  exact ⟨by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- For `0 < g` and `0 < ε`, positive coupling (`0 < sheetGate t n b`) strictly raises in-plane
shear strain above in-plane rotation, both algebraically and in magnitude. -/
theorem inPlaneRotation_lt_inPlaneStrain_dressedSheet {g ε : ℝ} {t n : EuclideanSpace ℝ (Fin 3)}
    {b : Matrix (Fin 3) (Fin 3) ℝ} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : ⟪t, n⟫_ℝ = 0)
    (hb_tn : ⟪t, Matrix.toEuclideanLin b n⟫_ℝ = 0) (hg : 0 < g) (hε : 0 < ε)
    (hc : 0 < sheetGate t n b) :
    inPlaneRotation t n (dressedSheet g t n ε b) < inPlaneStrain t n (dressedSheet g t n ε b) ∧
      |inPlaneRotation t n (dressedSheet g t n ε b)| <
        inPlaneStrain t n (dressedSheet g t n ε b) := by
  rw [inPlaneRotation_dressedSheet ht hn htn hb_tn, inPlaneStrain_dressedSheet ht hn htn hb_tn]
  have hprod : 0 < ε * sheetGate t n b := mul_pos hε hc
  exact ⟨by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Residual `t_i b_{ij} n_j` absorption decomposition: absorbing `t_i b_{ij} n_j` into the sheet
strength `g' = g + \epsilon (t_i b_{ij} n_j)` and subtracting `(t_i b_{ij} n_j) t \otimes n` from
`b` preserves `dressedSheet`, trace-freeness, and `sheetGate` while enforcing `t_i b'_{ij} n_j = 0`.
-/
theorem dressedSheet_absorption_decomposition {g ε : ℝ} {t n : EuclideanSpace ℝ (Fin 3)}
    {b : Matrix (Fin 3) (Fin 3) ℝ} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : ⟪t, n⟫_ℝ = 0)
    (hb : b.trace = 0) :
    let α := ⟪t, Matrix.toEuclideanLin b n⟫_ℝ
    let g' := g + ε * α
    let b' := b - planeShearLayer α t n
    dressedSheet g t n ε b = dressedSheet g' t n ε b' ∧
      b'.trace = 0 ∧
      ⟪t, Matrix.toEuclideanLin b' n⟫_ℝ = 0 ∧
      sheetGate t n b' = sheetGate t n b := by
  dsimp only
  let α := ⟪t, Matrix.toEuclideanLin b n⟫_ℝ
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [dressedSheet_apply, Matrix.sub_apply, planeShearLayer_apply]
    ring
  · rw [Matrix.trace_sub, hb, planeShearLayer_trace_of_ortho _ htn, sub_zero]
  · rw [map_sub, LinearMap.sub_apply, inner_sub_right,
      etr_inner_planeShearLayer_self α ht hn, sub_self]
  · have hsub : sheetGate t n (b - planeShearLayer α t n) =
        sheetGate t n b - sheetGate t n (planeShearLayer α t n) := by
      rw [sheetGate_def, sheetGate_def, sheetGate_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.sub_apply]; ring
    rw [hsub, etr_sheetGate_planeShearLayer_of_ortho α htn, sub_zero]

/-! ### Universal Swirl for `Q_a > 0` and Depressed Cubic Discriminant Classification -/

/-- Discriminant `\Delta_a = -4 Q_a^3 - 27 R_a^2` of the depressed characteristic cubic
`X^3 + Q_a X + R_a` of a trace-free `3 × 3` velocity-gradient tensor `A`. -/
def cubicDiscriminant (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  -4 * (secondInvariant A) ^ 3 - 27 * (thirdInvariant A) ^ 2

/-- Definitional expansion of `cubicDiscriminant`. -/
theorem cubicDiscriminant_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    cubicDiscriminant A = -4 * (secondInvariant A) ^ 3 - 27 * (thirdInvariant A) ^ 2 := by rfl

private lemma etr_exists_real_cubic_root (Q R : ℝ) : ∃ r₀ : ℝ, r₀ ^ 3 + Q * r₀ + R = 0 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 + Q * x + R
  let M : ℝ := 1 + |Q| + |R|
  have hM_ge : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg Q, abs_nonneg R]
  have hM_sq : |Q| + |R| ≤ M ^ 2 := by dsimp [M]; nlinarith [abs_nonneg Q, abs_nonneg R]
  have hf_neg : f (-M) ≤ 0 := by
    dsimp [f]
    have h1 : -Q * M ≤ |Q| * M := by
      have := neg_le_abs (Q * M)
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ M)] at this
      linarith
    have h3 : |R| ≤ |R| * M := le_mul_of_one_le_right (abs_nonneg R) hM_ge
    nlinarith [le_abs_self R]
  have hf_pos : 0 ≤ f M := by
    dsimp [f]
    have h1 : -(|Q| * M) ≤ Q * M := by
      have := neg_abs_le (Q * M)
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ M)] at this
      exact this
    have h3 : |R| ≤ |R| * M := le_mul_of_one_le_right (abs_nonneg R) hM_ge
    nlinarith [neg_abs_le R]
  have hcont : Continuous f :=
    ((continuous_pow 3).add (continuous_const.mul continuous_id)).add continuous_const
  obtain ⟨r₀, _, hr₀⟩ :=
    intermediate_value_Icc (by linarith : -M ≤ M) hcont.continuousOn ⟨hf_neg, hf_pos⟩
  exact ⟨r₀, hr₀⟩

private lemma etr_sort_three (a b c : ℝ) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ ≤ r₂ ∧ r₂ ≤ r₃ ∧
      ({(r₁ : ℂ), (r₂ : ℂ), (r₃ : ℂ)} : Multiset ℂ) = {(a : ℂ), (b : ℂ), (c : ℂ)} := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact ⟨a, b, c, hab, hbc, rfl⟩
    · rcases le_total a c with hac | hca
      · exact ⟨a, c, b, hac, hcb, congrArg ((a : ℂ) ::ₘ ·) (Multiset.pair_comm (c : ℂ) (b : ℂ))⟩
      · exact ⟨c, a, b, hca, hab, (Multiset.cons_swap (c : ℂ) (a : ℂ) {(b : ℂ)}).trans
          (congrArg ((a : ℂ) ::ₘ ·) (Multiset.pair_comm (c : ℂ) (b : ℂ)))⟩
  · rcases le_total a c with hac | hca
    · exact ⟨b, a, c, hba, hac, Multiset.cons_swap (b : ℂ) (a : ℂ) {(c : ℂ)}⟩
    · rcases le_total b c with hbc | hcb
      · exact ⟨b, c, a, hbc, hca,
          (congrArg ((b : ℂ) ::ₘ ·) (Multiset.pair_comm (c : ℂ) (a : ℂ))).trans
            (Multiset.cons_swap (b : ℂ) (a : ℂ) {(c : ℂ)})⟩
      · exact ⟨c, b, a, hcb, hba, (Multiset.cons_swap (c : ℂ) (b : ℂ) {(a : ℂ)}).trans
          ((congrArg ((b : ℂ) ::ₘ ·) (Multiset.pair_comm (c : ℂ) (a : ℂ))).trans
            (Multiset.cons_swap (b : ℂ) (a : ℂ) {(c : ℂ)}))⟩

private lemma etr_traceFree_spectrum_cases {A : Matrix (Fin 3) (Fin 3) ℝ} (htr : A.trace = 0) :
    (∃ r₁ r₂ r₃ : ℝ, r₁ ≤ r₂ ∧ r₂ ≤ r₃ ∧ r₁ + r₂ + r₃ = 0 ∧
      eigenvalueMultiset A = {(r₁ : ℂ), (r₂ : ℂ), (r₃ : ℂ)}) ∨
    (∃ μ β : ℝ, 0 < β ∧
      eigenvalueMultiset A =
        {(-2 * μ : ℂ), (μ : ℂ) + (β : ℂ) * Complex.I, (μ : ℂ) - (β : ℂ) * Complex.I}) := by
  obtain ⟨r₀, hr₀⟩ := etr_exists_real_cubic_root (secondInvariant A) (thirdInvariant A)
  have hroot : (complexify A).charpoly.IsRoot (r₀ : ℂ) := by
    rw [charpoly_complexify_eq_cubic_of_trace_eq_zero htr]
    simp only [Polynomial.IsRoot, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    exact_mod_cast hr₀
  have hp_ne : (complexify A).charpoly ≠ 0 := by
    rw [charpoly_complexify_eq_cubic_of_trace_eq_zero htr]
    intro h0
    have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff 3) h0
    simp at hcoeff
  have hr₀_mem : (r₀ : ℂ) ∈ eigenvalueMultiset A := by
    rw [eigenvalueMultiset_def, Polynomial.mem_roots hp_ne]
    exact hroot
  let T : Multiset ℂ := (eigenvalueMultiset A).erase (r₀ : ℂ)
  have hS_eq : eigenvalueMultiset A = (r₀ : ℂ) ::ₘ T := (Multiset.cons_erase hr₀_mem).symm
  have hT_card : T.card = 2 := by
    have hc := card_eigenvalueMultiset A
    rw [hS_eq, Multiset.card_cons] at hc
    omega
  obtain ⟨z₁, z₂, hT_eq⟩ := Multiset.card_eq_two.mp hT_card
  have hconj := conj_eigenvalueMultiset A
  rw [hS_eq, Multiset.map_cons, Complex.star_def, Complex.conj_ofReal] at hconj
  have hT_conj : T.map star = T := by
    have herase := congrArg (fun m : Multiset ℂ ↦ m.erase (r₀ : ℂ)) hconj
    simpa [Multiset.erase_cons_head] using herase
  rw [hT_eq] at hT_conj
  have hz₁_mem : z₁ ∈ (({z₁, z₂} : Multiset ℂ).map star) := by rw [hT_conj]; simp
  obtain ⟨w, hw, hw_star⟩ := Multiset.mem_map.mp hz₁_mem
  have hdisj : z₁ = star z₁ ∨ z₁ = star z₂ := by
    rcases by simpa using hw with rfl | rfl
    · exact Or.inl hw_star.symm
    · exact Or.inr hw_star.symm
  have hall_real_finish : z₁.im = 0 → z₂.im = 0 →
      ∃ r₁ r₂ r₃ : ℝ, r₁ ≤ r₂ ∧ r₂ ≤ r₃ ∧ r₁ + r₂ + r₃ = 0 ∧
        eigenvalueMultiset A = {(r₁ : ℂ), (r₂ : ℂ), (r₃ : ℂ)} := by
    intro him1 him2
    have hz1 : z₁ = (z₁.re : ℂ) := Complex.ext rfl him1
    have hz2 : z₂ = (z₂.re : ℂ) := Complex.ext rfl him2
    obtain ⟨r₁, r₂, r₃, h12, h23, hsort⟩ := etr_sort_three r₀ z₁.re z₂.re
    have heig : eigenvalueMultiset A = {(r₁ : ℂ), (r₂ : ℂ), (r₃ : ℂ)} := by
      rw [hS_eq, hT_eq, hz1, hz2]; exact hsort.symm
    have hsum := sum_eigenvalueMultiset_eq_trace A
    rw [htr, Complex.ofReal_zero, heig] at hsum
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
    have hre := congrArg Complex.re hsum
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    exact ⟨r₁, r₂, r₃, h12, h23, by linarith, heig⟩
  rcases hdisj with h1 | h12
  · left
    have h2 : z₂ = star z₂ := by
      have hsub : ({star z₁, star z₂} : Multiset ℂ).erase z₁ =
          ({z₁, z₂} : Multiset ℂ).erase z₁ :=
        congrArg (fun m : Multiset ℂ ↦ m.erase z₁) (by simpa using hT_conj)
      rw [← h1] at hsub
      simpa using hsub.symm
    have him1 : z₁.im = 0 := by have := congrArg Complex.im h1; simp at this; linarith
    have him2 : z₂.im = 0 := by have := congrArg Complex.im h2; simp at this; linarith
    exact hall_real_finish him1 him2
  · have hz₂_eq : z₂ = star z₁ := by rw [h12, star_star]
    by_cases hβ : z₁.im = 0
    · left
      have him2 : z₂.im = 0 := by rw [hz₂_eq, Complex.star_def, Complex.conj_im, hβ, neg_zero]
      exact hall_real_finish hβ him2
    · right
      have hsum := sum_eigenvalueMultiset_eq_trace A
      rw [htr, Complex.ofReal_zero, hS_eq, hT_eq, Multiset.sum_cons,
        Multiset.sum_pair, hz₂_eq] at hsum
      have hr₀_eq : r₀ = -2 * z₁.re := by
        have hre := congrArg Complex.re hsum
        simp only [Complex.add_re, Complex.ofReal_re, Complex.star_def, Complex.conj_re,
          Complex.zero_re] at hre
        linarith
      have hz₁_form : z₁ = (z₁.re : ℂ) + (z₁.im : ℂ) * Complex.I := (Complex.re_add_im z₁).symm
      have hz₂_form : z₂ = (z₁.re : ℂ) - (z₁.im : ℂ) * Complex.I := by
        rw [hz₂_eq, Complex.star_def]; apply Complex.ext <;> simp
      have heig_raw : eigenvalueMultiset A =
          {(-2 * z₁.re : ℂ), (z₁.re : ℂ) + (z₁.im : ℂ) * Complex.I,
            (z₁.re : ℂ) - (z₁.im : ℂ) * Complex.I} := by
        rw [hS_eq, hT_eq, hr₀_eq, ← hz₁_form, ← hz₂_form]; push_cast; rfl
      rcases lt_or_gt_of_ne hβ with hlt | hgt
      · refine ⟨z₁.re, -z₁.im, neg_pos.mpr hlt, ?_⟩
        rw [heig_raw]; push_cast
        simp only [neg_mul, sub_neg_eq_add, ← sub_eq_add_neg]
        exact congrArg ((-(2 * (z₁.re : ℂ))) ::ₘ ·) (Multiset.pair_comm _ _)
      · exact ⟨z₁.re, z₁.im, hgt, heig_raw⟩

private lemma etr_invariants_of_real_roots {A : Matrix (Fin 3) (Fin 3) ℝ} {r₁ r₂ r₃ : ℝ}
    (hsum : r₁ + r₂ + r₃ = 0)
    (heig : eigenvalueMultiset A = {(r₁ : ℂ), (r₂ : ℂ), (r₃ : ℂ)}) :
    secondInvariant A = -(1 / 2 : ℝ) * (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2) ∧
      thirdInvariant A = -(r₁ * r₂ * r₃) ∧
      cubicDiscriminant A = (r₁ - r₂) ^ 2 * (r₂ - r₃) ^ 2 * (r₃ - r₁) ^ 2 := by
  have hQ_src := half_enstrophy_sub_strainSq_eq_neg_sum_eigenvalue_re A
  rw [heig] at hQ_src
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, ← Complex.ofReal_pow, Complex.ofReal_re] at hQ_src
  have hQ : secondInvariant A = -(1 / 2 : ℝ) * (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2) := by
    linarith [secondInvariant_eq_half_source A]
  have hdet := prod_eigenvalueMultiset_eq_det A
  rw [heig] at hdet
  simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton] at hdet
  have hdet_r : A.det = r₁ * r₂ * r₃ :=
    Complex.ofReal_injective (by push_cast; linear_combination -hdet)
  have hR : thirdInvariant A = -(r₁ * r₂ * r₃) := by rw [thirdInvariant_def, hdet_r]
  have hr₃ : r₃ = -(r₁ + r₂) := by linarith
  refine ⟨hQ, hR, ?_⟩
  rw [cubicDiscriminant_def, hQ, hR, hr₃]
  ring

private lemma etr_invariants_of_complex_roots {A : Matrix (Fin 3) (Fin 3) ℝ} {μ β : ℝ}
    (heig : eigenvalueMultiset A =
      {(-2 * μ : ℂ), (μ : ℂ) + (β : ℂ) * Complex.I, (μ : ℂ) - (β : ℂ) * Complex.I}) :
    secondInvariant A = β ^ 2 - 3 * μ ^ 2 ∧
      thirdInvariant A = 2 * μ * (μ ^ 2 + β ^ 2) ∧
      cubicDiscriminant A = -4 * β ^ 2 * (9 * μ ^ 2 + β ^ 2) ^ 2 := by
  have hQ_src := half_enstrophy_sub_strainSq_eq_neg_sum_eigenvalue_re A
  rw [heig] at hQ_src
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton] at hQ_src
  have h1 : ((-2 * (μ : ℂ)) ^ 2).re = 4 * μ ^ 2 := by norm_cast; simp [sq]; ring
  have h2 : (((μ : ℂ) + (β : ℂ) * Complex.I) ^ 2).re = μ ^ 2 - β ^ 2 := by
    simp [sq, Complex.mul_re]
  have h3 : (((μ : ℂ) - (β : ℂ) * Complex.I) ^ 2).re = μ ^ 2 - β ^ 2 := by
    simp [sq, Complex.mul_re]
  rw [h1, h2, h3] at hQ_src
  have hQ : secondInvariant A = β ^ 2 - 3 * μ ^ 2 := by
    linarith [secondInvariant_eq_half_source A]
  have hdet := prod_eigenvalueMultiset_eq_det A
  rw [heig, Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_pair] at hdet
  have hprod_c : (-2 * (μ : ℂ)) *
      (((μ : ℂ) + (β : ℂ) * Complex.I) * ((μ : ℂ) - (β : ℂ) * Complex.I)) =
      ((-2 * μ * (μ ^ 2 + β ^ 2) : ℝ) : ℂ) := by
    calc (-2 * (μ : ℂ)) * (((μ : ℂ) + (β : ℂ) * Complex.I) * ((μ : ℂ) - (β : ℂ) * Complex.I))
        = (-2 * (μ : ℂ)) * ((μ : ℂ) ^ 2 - (β : ℂ) ^ 2 * Complex.I ^ 2) := by ring
      _ = ((-2 * μ * (μ ^ 2 + β ^ 2) : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
  rw [hprod_c] at hdet
  have hR : thirdInvariant A = 2 * μ * (μ ^ 2 + β ^ 2) := by
    rw [thirdInvariant_def, Complex.ofReal_injective hdet.symm]; ring
  refine ⟨hQ, hR, ?_⟩
  rw [cubicDiscriminant_def, hQ, hR]
  ring

/-- Universal swirl for `Q_a > 0`: every trace-free `3 × 3` real velocity-gradient tensor `A` with
`0 < secondInvariant A` has a strictly non-real complex-conjugate eigenvalue pair
`\mu \pm i \beta` (`0 < \beta`). -/
theorem exists_complex_pair_of_secondInvariant_pos {A : Matrix (Fin 3) (Fin 3) ℝ}
    (htr : A.trace = 0) (hQ : 0 < secondInvariant A) :
    (∃ z ∈ eigenvalueMultiset A, z.im ≠ 0) ∧
      ∃ μ β : ℝ, 0 < β ∧
        eigenvalueMultiset A =
          {(-2 * μ : ℂ), (μ : ℂ) + (β : ℂ) * Complex.I, (μ : ℂ) - (β : ℂ) * Complex.I} := by
  rcases etr_traceFree_spectrum_cases htr with ⟨r₁, r₂, r₃, -, -, hsum, heig⟩ | ⟨μ, β, hβ, heig⟩
  · exfalso
    have hQ_eq := (etr_invariants_of_real_roots hsum heig).1
    nlinarith [sq_nonneg r₁, sq_nonneg r₂, sq_nonneg r₃]
  · refine ⟨⟨(μ : ℂ) + (β : ℂ) * Complex.I, by rw [heig]; simp, by simp [hβ.ne']⟩,
      μ, β, hβ, heig⟩

/-- For a trace-free `3 × 3` real tensor `A`, `0 ≤ cubicDiscriminant A` holds if and only if all
eigenvalues of `A` are real. -/
theorem cubicDiscriminant_nonneg_iff_all_real {A : Matrix (Fin 3) (Fin 3) ℝ} (htr : A.trace = 0) :
    0 ≤ cubicDiscriminant A ↔ ∀ z ∈ eigenvalueMultiset A, z.im = 0 := by
  rcases etr_traceFree_spectrum_cases htr with ⟨r₁, r₂, r₃, -, -, hsum, heig⟩ | ⟨μ, β, hβ, heig⟩
  · have hdisc := (etr_invariants_of_real_roots hsum heig).2.2
    refine ⟨fun _ z hz ↦ ?_, fun _ ↦ by rw [hdisc]; positivity⟩
    rw [heig] at hz
    rcases by simpa using hz with rfl | rfl | rfl <;> simp
  · have hdisc := (etr_invariants_of_complex_roots heig).2.2
    have hneg : cubicDiscriminant A < 0 := by
      rw [hdisc]
      have h1 : 0 < β ^ 2 := sq_pos_of_pos hβ
      have h2 : 0 < (9 * μ ^ 2 + β ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith [sq_nonneg μ])
      nlinarith
    refine ⟨fun hnn ↦ absurd hnn (not_le_of_gt hneg), fun hall ↦ ?_⟩
    have him := hall ((μ : ℂ) + (β : ℂ) * Complex.I) (by rw [heig]; simp)
    simp [hβ.ne'] at him

/-- For a trace-free `3 × 3` real tensor `A`, `cubicDiscriminant A < 0` holds if and only if `A`
has a non-real complex-conjugate eigenvalue pair. -/
theorem cubicDiscriminant_neg_iff_exists_complex {A : Matrix (Fin 3) (Fin 3) ℝ}
    (htr : A.trace = 0) :
    cubicDiscriminant A < 0 ↔ ∃ z ∈ eigenvalueMultiset A, z.im ≠ 0 := by
  rw [← not_le, cubicDiscriminant_nonneg_iff_all_real htr]
  push Not
  rfl

/-- For a trace-free `3 × 3` real tensor `A`, `0 < cubicDiscriminant A` holds if and only if `A`
has three strictly distinct real eigenvalues `r₁ < r₂ < r₃`. -/
theorem cubicDiscriminant_pos_iff_three_distinct_real {A : Matrix (Fin 3) (Fin 3) ℝ}
    (htr : A.trace = 0) :
    0 < cubicDiscriminant A ↔
      ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
        eigenvalueMultiset A = {(r₁ : ℂ), (r₂ : ℂ), (r₃ : ℂ)} := by
  constructor
  · intro hpos
    rcases etr_traceFree_spectrum_cases htr with
        ⟨r₁, r₂, r₃, h12, h23, hsum, heig⟩ | ⟨μ, β, hβ, heig⟩
    · have hdisc := (etr_invariants_of_real_roots hsum heig).2.2
      rw [hdisc] at hpos
      have hne12 : r₁ ≠ r₂ := fun h ↦ by rw [h] at hpos; simp at hpos
      have hne23 : r₂ ≠ r₃ := fun h ↦ by rw [h] at hpos; simp at hpos
      exact ⟨r₁, r₂, r₃, lt_of_le_of_ne h12 hne12, lt_of_le_of_ne h23 hne23, heig⟩
    · exfalso
      have hneg : cubicDiscriminant A < 0 :=
        (cubicDiscriminant_neg_iff_exists_complex htr).mpr
          ⟨(μ : ℂ) + (β : ℂ) * Complex.I, by rw [heig]; simp, by simp [hβ.ne']⟩
      linarith
  · rintro ⟨r₁, r₂, r₃, h12, h23, heig⟩
    have hsum_c := sum_eigenvalueMultiset_eq_trace A
    rw [htr, Complex.ofReal_zero, heig] at hsum_c
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum_c
    have hre := congrArg Complex.re hsum_c
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    have hdisc := (etr_invariants_of_real_roots (by linarith) heig).2.2
    rw [hdisc]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h12.ne))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr h23.ne)))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr (lt_trans h12 h23).ne'))

/-! ### Leaving the Sheet Without Leaving Silence: The Silent Ridge and Two Thresholds -/

private lemma etr_frobenius_norm_transpose (M : Matrix (Fin 3) (Fin 3) ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ rfl

private lemma etr_abs_trace_mul_le_norm_mul (M N : Matrix (Fin 3) (Fin 3) ℝ) :
    |(M * N).trace| ≤ ‖M‖ * ‖N‖ := by
  have hinner : (M * N).trace = ⟪M, Nᵀ⟫_ℝ := by
    rw [Matrix.trace, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mul_apply]
  rw [hinner, ← etr_frobenius_norm_transpose N]
  exact abs_real_inner_le_norm M Nᵀ

/-- Cauchy–Schwarz bound `|\mathrm{tr}(M^2)| ≤ ‖M‖_{\mathrm{F}}^2` for `3 × 3` real matrices. -/
theorem abs_trace_sq_le_norm_sq (M : Matrix (Fin 3) (Fin 3) ℝ) : |(M ^ 2).trace| ≤ ‖M‖ ^ 2 := by
  rw [sq M, sq ‖M‖]
  exact etr_abs_trace_mul_le_norm_mul M M

/-- Silent-ridge gate bound: whenever a dressed sheet `g t \otimes n + \epsilon b` with `0 < g`,
`0 < \epsilon`, `t ⟂ n`, and `‖b‖ ≤ 1` remains silent (`Q_a = 0`), its scalar coupling gate lies in
the ridge `|n_i b_{ij} t_j| ≤ \epsilon / (2 g)`. -/
theorem abs_sheetGate_le_of_isSilent_dressedSheet {g ε : ℝ} {t n : EuclideanSpace ℝ (Fin 3)}
    {b : Matrix (Fin 3) (Fin 3) ℝ} (hg : 0 < g) (hε : 0 < ε) (htn : ⟪t, n⟫_ℝ = 0)
    (hb : ‖b‖ ≤ 1) (hsil : IsSilent (dressedSheet g t n ε b)) :
    |sheetGate t n b| ≤ ε / (2 * g) := by
  have htr0 : ((dressedSheet g t n ε b) ^ 2).trace = 0 := isSilent_iff_trace_sq_eq_zero.mp hsil
  rw [trace_dressedSheet_sq htn] at htr0
  have heq : 2 * g * sheetGate t n b = -ε * (b ^ 2).trace := by
    have hmul : ε * (2 * g * sheetGate t n b) = ε * (-ε * (b ^ 2).trace) := by linarith
    exact mul_left_cancel₀ hε.ne' hmul
  have hb_sq : ‖b‖ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg b) hb 2
  have htr_le : |(b ^ 2).trace| ≤ 1 := (abs_trace_sq_le_norm_sq b).trans hb_sq
  have habs : 2 * g * |sheetGate t n b| ≤ ε := by
    have h1 := congrArg abs heq
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * g), abs_mul, abs_neg, abs_of_pos hε] at h1
    nlinarith
  rwa [le_div_iff₀ (by positivity : 0 < 2 * g), mul_comm]

/-- Non-nilpotent silent-ridge witness: for any `0 < g` and `0 < ε`, a rank-one shear sheet can be
dressed by a unit-norm trace-free residual `b` so that `dressedSheet g t n ε b` stays silent along
`|sheetGate t n b| ≤ ε / (2 * g)` while acquiring a nonzero equilateral balanced-vortex spectrum
(`¬ IsPureShear`). -/
theorem exists_silent_ridge_dressedSheet_nonNilpotent {g ε : ℝ} (hg : 0 < g) (hε : 0 < ε) :
    ∃ (t n : EuclideanSpace ℝ (Fin 3)) (b : Matrix (Fin 3) (Fin 3) ℝ),
      ‖t‖ = 1 ∧ ‖n‖ = 1 ∧ ⟪t, n⟫_ℝ = 0 ∧
      b.trace = 0 ∧ ‖b‖ = 1 ∧
      IsSilent (dressedSheet g t n ε b) ∧
      |sheetGate t n b| ≤ ε / (2 * g) ∧
      ¬ IsPureShear (dressedSheet g t n ε b) := by
  let s : ℝ := 1 / √2
  let b : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 0], ![0, 0, s], ![s, 0, 0]]
  have hs_sq : s ^ 2 = 1 / 2 := by
    dsimp [s]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
  have htn : ⟪basisVec 0, basisVec 1⟫_ℝ = 0 := by simp [inner_basisVec]
  have hb_tr : b.trace = 0 := by simp [b, Matrix.trace, Fin.sum_univ_three]
  have hb_norm : ‖b‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg b) zero_le_one).mp ?_
    rw [one_pow, ← gradMagSq_def, gradMagSq_eq_sum_sq]
    simp only [b, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    linarith [hs_sq]
  have hb2_tr : (b ^ 2).trace = 0 := by
    rw [sq, Matrix.trace]
    simp [b, Fin.sum_univ_three]
  have hgate0 : sheetGate (basisVec 0) (basisVec 1) b = 0 := by
    rw [sheetGate_basisVec_zero_one]; rfl
  have hsil : IsSilent (dressedSheet g (basisVec 0) (basisVec 1) ε b) := by
    rw [isSilent_iff_trace_sq_eq_zero, trace_dressedSheet_sq htn, hgate0, hb2_tr]; ring
  have hdet_pos : 0 < (dressedSheet g (basisVec 0) (basisVec 1) ε b).det := by
    have hdet_eq : (dressedSheet g (basisVec 0) (basisVec 1) ε b).det =
        g * ε ^ 2 * s ^ 2 := by
      rw [Matrix.det_fin_three]
      simp [dressedSheet_apply, basisVec_ofLp, b]
      ring
    rw [hdet_eq, hs_sq]
    positivity
  have hnot_ps : ¬ IsPureShear (dressedSheet g (basisVec 0) (basisVec 1) ε b) :=
    fun hps ↦ hdet_pos.ne' hps.det_eq_zero
  exact ⟨basisVec 0, basisVec 1, b, norm_basisVec 0, norm_basisVec 1, htn, hb_tr, hb_norm, hsil,
    abs_sheetGate_le_of_isSilent_dressedSheet hg hε htn hb_norm.le hsil, hnot_ps⟩

/-- Unconditional swirl for negative coupling below the ridge: whenever
`sheetGate t n b < -ε / (2 * g)` with `0 < g`, `0 < ε`, `t ⟂ n`, `‖b‖ ≤ 1`, and `b.trace = 0`,
the dressed sheet has `0 < secondInvariant`, `0 < -(A ^ 2).trace`, and a strictly non-real
complex-conjugate swirling eigenvalue pair at every amplitude leaving the ridge. -/
theorem swirl_of_sheetGate_lt_neg_ridge {g ε : ℝ} {t n : EuclideanSpace ℝ (Fin 3)}
    {b : Matrix (Fin 3) (Fin 3) ℝ} (hg : 0 < g) (hε : 0 < ε) (htn : ⟪t, n⟫_ℝ = 0)
    (hb_norm : ‖b‖ ≤ 1) (hb_tr : b.trace = 0) (hc : sheetGate t n b < -ε / (2 * g)) :
    0 < secondInvariant (dressedSheet g t n ε b) ∧
      0 < -((dressedSheet g t n ε b) ^ 2).trace ∧
      ∃ z ∈ eigenvalueMultiset (dressedSheet g t n ε b), z.im ≠ 0 := by
  have hmul1 : 2 * g * sheetGate t n b < -ε := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * g)).mp hc
    linarith
  have hmul2 : 2 * g * ε * sheetGate t n b < -ε ^ 2 := by
    have h := mul_lt_mul_of_pos_right hmul1 hε
    linarith [show 2 * g * sheetGate t n b * ε = 2 * g * ε * sheetGate t n b by ring,
      show -ε * ε = -ε ^ 2 by ring]
  have hb_sq : ‖b‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg b) hb_norm 2
  have htr_b : (b ^ 2).trace ≤ 1 :=
    (le_abs_self _).trans ((abs_trace_sq_le_norm_sq b).trans hb_sq)
  have hsrc_pos : 0 < -((dressedSheet g t n ε b) ^ 2).trace := by
    rw [trace_dressedSheet_sq htn]
    nlinarith [mul_le_mul_of_nonneg_left htr_b (sq_nonneg ε)]
  have hQ_pos : 0 < secondInvariant (dressedSheet g t n ε b) := by
    linarith [neg_trace_sq_eq_two_mul_secondInvariant (dressedSheet g t n ε b)]
  exact ⟨hQ_pos, hsrc_pos,
    (exists_complex_pair_of_secondInvariant_pos (trace_dressedSheet htn hb_tr) hQ_pos).1⟩

/-- Negative pressure source immediately above the ridge: whenever `ε / (2 * g) < sheetGate t n b`
with `0 < g`, `0 < ε`, `t ⟂ n`, and `‖b‖ ≤ 1`, the dressed sheet satisfies `Q_a < 0` and
`-\mathrm{tr}(A^2) < 0`. -/
theorem neg_source_of_sheetGate_gt_ridge {g ε : ℝ} {t n : EuclideanSpace ℝ (Fin 3)}
    {b : Matrix (Fin 3) (Fin 3) ℝ} (hg : 0 < g) (hε : 0 < ε) (htn : ⟪t, n⟫_ℝ = 0)
    (hb_norm : ‖b‖ ≤ 1) (hc : ε / (2 * g) < sheetGate t n b) :
    secondInvariant (dressedSheet g t n ε b) < 0 ∧
      -((dressedSheet g t n ε b) ^ 2).trace < 0 := by
  have hmul1 : ε < 2 * g * sheetGate t n b := by
    have h := (div_lt_iff₀ (by positivity : 0 < 2 * g)).mp hc
    linarith
  have hmul2 : ε ^ 2 < 2 * g * ε * sheetGate t n b := by
    have h := mul_lt_mul_of_pos_right hmul1 hε
    linarith [show 2 * g * sheetGate t n b * ε = 2 * g * ε * sheetGate t n b by ring,
      show ε * ε = ε ^ 2 by ring]
  have hb_sq : ‖b‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg b) hb_norm 2
  have htr_b : -1 ≤ (b ^ 2).trace := by
    have habs : |(b ^ 2).trace| ≤ 1 := (abs_trace_sq_le_norm_sq b).trans hb_sq
    linarith [(abs_le.mp habs).1]
  have hsrc_neg : -((dressedSheet g t n ε b) ^ 2).trace < 0 := by
    rw [trace_dressedSheet_sq htn]
    nlinarith [mul_le_mul_of_nonneg_left htr_b (sq_nonneg ε)]
  have hQ_neg : secondInvariant (dressedSheet g t n ε b) < 0 := by
    linarith [neg_trace_sq_eq_two_mul_secondInvariant (dressedSheet g t n ε b)]
  exact ⟨hQ_neg, hsrc_neg⟩

private lemma etr_norm_adjugate_sq_le (b : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖b.adjugate‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖b‖ ^ 4 := by
  have hb4 : ‖b‖ ^ 4 = (gradMagSq b) ^ 2 := by rw [gradMagSq_def]; ring
  rw [← gradMagSq_def, gradMagSq_eq_sum_sq, hb4, gradMagSq_eq_sum_sq, Matrix.adjugate_fin_three]
  simp only [Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  let r0 : ℝ := (b 0 0) ^ 2 + (b 0 1) ^ 2 + (b 0 2) ^ 2
  let r1 : ℝ := (b 1 0) ^ 2 + (b 1 1) ^ 2 + (b 1 2) ^ 2
  let r2 : ℝ := (b 2 0) ^ 2 + (b 2 1) ^ 2 + (b 2 2) ^ 2
  have hlag01 : (b 0 1 * b 1 2 - b 0 2 * b 1 1) ^ 2 + (b 0 2 * b 1 0 - b 0 0 * b 1 2) ^ 2 +
      (b 0 0 * b 1 1 - b 0 1 * b 1 0) ^ 2 ≤ r0 * r1 := by
    have hid : r0 * r1 - ((b 0 1 * b 1 2 - b 0 2 * b 1 1) ^ 2 +
        (b 0 2 * b 1 0 - b 0 0 * b 1 2) ^ 2 + (b 0 0 * b 1 1 - b 0 1 * b 1 0) ^ 2) =
        (b 0 0 * b 1 0 + b 0 1 * b 1 1 + b 0 2 * b 1 2) ^ 2 := by dsimp [r0, r1]; ring
    linarith [sq_nonneg (b 0 0 * b 1 0 + b 0 1 * b 1 1 + b 0 2 * b 1 2)]
  have hlag12 : (b 1 1 * b 2 2 - b 1 2 * b 2 1) ^ 2 + (b 1 2 * b 2 0 - b 1 0 * b 2 2) ^ 2 +
      (b 1 0 * b 2 1 - b 1 1 * b 2 0) ^ 2 ≤ r1 * r2 := by
    have hid : r1 * r2 - ((b 1 1 * b 2 2 - b 1 2 * b 2 1) ^ 2 +
        (b 1 2 * b 2 0 - b 1 0 * b 2 2) ^ 2 + (b 1 0 * b 2 1 - b 1 1 * b 2 0) ^ 2) =
        (b 1 0 * b 2 0 + b 1 1 * b 2 1 + b 1 2 * b 2 2) ^ 2 := by dsimp [r1, r2]; ring
    linarith [sq_nonneg (b 1 0 * b 2 0 + b 1 1 * b 2 1 + b 1 2 * b 2 2)]
  have hlag02 : (b 0 1 * b 2 2 - b 0 2 * b 2 1) ^ 2 + (b 0 2 * b 2 0 - b 0 0 * b 2 2) ^ 2 +
      (b 0 0 * b 2 1 - b 0 1 * b 2 0) ^ 2 ≤ r0 * r2 := by
    have hid : r0 * r2 - ((b 0 1 * b 2 2 - b 0 2 * b 2 1) ^ 2 +
        (b 0 2 * b 2 0 - b 0 0 * b 2 2) ^ 2 + (b 0 0 * b 2 1 - b 0 1 * b 2 0) ^ 2) =
        (b 0 0 * b 2 0 + b 0 1 * b 2 1 + b 0 2 * b 2 2) ^ 2 := by dsimp [r0, r2]; ring
    linarith [sq_nonneg (b 0 0 * b 2 0 + b 0 1 * b 2 1 + b 0 2 * b 2 2)]
  have hsym : r0 * r1 + r1 * r2 + r0 * r2 ≤ (1 / 2 : ℝ) * (r0 + r1 + r2) ^ 2 := by
    nlinarith [sq_nonneg r0, sq_nonneg r1, sq_nonneg r2]
  change _ ≤ (1 / 2 : ℝ) * (r0 + r1 + r2) ^ 2
  linarith

private lemma etr_abs_det_le_one_of_norm_le_one {b : Matrix (Fin 3) (Fin 3) ℝ} (hb : ‖b‖ ≤ 1) :
    |b.det| ≤ 1 := by
  by_cases hb0 : b = 0
  · subst hb0; simp
  · have hbound := abs_normThirdInvariant_le_three_rpow_neg_three_halves b
    have hmag_pos : 0 < gradMag b := gradMag_pos_iff.mpr hb0
    have hmag_le : gradMag b ≤ 1 := by rwa [gradMag_def]
    rw [normThirdInvariant_def, thirdInvariant_def, abs_div, abs_neg,
      abs_of_pos (pow_pos hmag_pos 3), div_le_iff₀ (pow_pos hmag_pos 3)] at hbound
    have h3_le : (3 : ℝ) ^ (-(3 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have hpow_le : (gradMag b) ^ 3 ≤ 1 := by
      simpa using pow_le_pow_left₀ (gradMag_nonneg b) hmag_le 3
    nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 3) (-(3 : ℝ) / 2)]

/-- Real hyperbolic strain above the cube-root threshold: whenever
`4 * (ε / g) ^ (1 / 3) ≤ sheetGate t n b` with unit orthogonal `t, n`, `‖b‖ ≤ 1`, `b.trace = 0`,
`0 < g`, and `0 < ε`, the second invariant dominates the depressed cubic (`0 < cubicDiscriminant`),
yielding three strictly distinct real eigenvalues alongside negative pressure source. -/
theorem real_strain_of_sheetGate_ge_cbrt {g ε : ℝ} {t n : EuclideanSpace ℝ (Fin 3)}
    {b : Matrix (Fin 3) (Fin 3) ℝ} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : ⟪t, n⟫_ℝ = 0)
    (hb_norm : ‖b‖ ≤ 1) (hb_tr : b.trace = 0) (hg : 0 < g) (hε : 0 < ε)
    (hc : 4 * (ε / g) ^ ((1 : ℝ) / 3) ≤ sheetGate t n b) :
    0 < cubicDiscriminant (dressedSheet g t n ε b) ∧
      (∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
        eigenvalueMultiset (dressedSheet g t n ε b) = {(r₁ : ℂ), (r₂ : ℂ), (r₃ : ℂ)}) ∧
      secondInvariant (dressedSheet g t n ε b) < 0 ∧
      -((dressedSheet g t n ε b) ^ 2).trace < 0 := by
  let s : ℝ := (ε / g) ^ ((1 : ℝ) / 3)
  have hc_s : 4 * s ≤ sheetGate t n b := hc
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (div_pos hε hg) _
  have hs3 : s ^ 3 = ε / g := by
    dsimp [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hε hg).le]
    norm_num
  have hε_eq : ε = g * s ^ 3 := by rw [hs3]; field_simp [hg.ne']
  have hc_le_one : sheetGate t n b ≤ 1 :=
    (le_abs_self _).trans ((abs_sheetGate_le b ht hn).trans hb_norm)
  have hs_le : s ≤ 1 / 4 := by linarith
  have hs2_le : s ^ 2 ≤ 1 / 16 := by
    have h := pow_le_pow_left₀ hs_pos.le hs_le 2; norm_num at h; exact h
  have hb_sq : ‖b‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg b) hb_norm 2
  have htr_b_abs : |(b ^ 2).trace| ≤ 1 := (abs_trace_sq_le_norm_sq b).trans hb_sq
  let A := dressedSheet g t n ε b
  have hnegQ_gt : 3 * g ^ 2 * s ^ 4 < -secondInvariant A := by
    have hQ := secondInvariant_dressedSheet (g := g) (ε := ε) (b := b) htn
    have hmain : 4 * g ^ 2 * s ^ 4 ≤ g * ε * sheetGate t n b := by
      calc 4 * g ^ 2 * s ^ 4 = g * ε * (4 * s) := by rw [hε_eq]; ring
        _ ≤ g * ε * sheetGate t n b := mul_le_mul_of_nonneg_left hc_s (mul_pos hg hε).le
    have hrem : (1 / 2 : ℝ) * ε ^ 2 * |(b ^ 2).trace| ≤ (1 / 2 : ℝ) * g ^ 2 * s ^ 6 := by
      calc (1 / 2 : ℝ) * ε ^ 2 * |(b ^ 2).trace|
          ≤ (1 / 2 : ℝ) * ε ^ 2 * 1 := mul_le_mul_of_nonneg_left htr_b_abs (by positivity)
        _ = (1 / 2 : ℝ) * g ^ 2 * s ^ 6 := by rw [hε_eq]; ring
    have hs6_lt : (1 / 2 : ℝ) * g ^ 2 * s ^ 6 < g ^ 2 * s ^ 4 := by
      have hg2s4 : 0 < g ^ 2 * s ^ 4 := by positivity
      have hle := mul_le_mul_of_nonneg_left hs2_le (by positivity : 0 ≤ (1 / 2 : ℝ) * g ^ 2 * s ^ 4)
      linarith
    have htr_low : -|(b ^ 2).trace| ≤ (b ^ 2).trace := neg_abs_le _
    have hrem_low : -(1 / 2 : ℝ) * ε ^ 2 * |(b ^ 2).trace| ≤
        (1 / 2 : ℝ) * ε ^ 2 * (b ^ 2).trace := by
      nlinarith [mul_le_mul_of_nonneg_left htr_low (by positivity : 0 ≤ (1 / 2 : ℝ) * ε ^ 2)]
    dsimp [A]; linarith
  have hadj_norm : ‖b.adjugate‖ ≤ 1 := by
    refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    have hb4 : ‖b‖ ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg b) hb_norm 4
    linarith [etr_norm_adjugate_sq_le b]
  have hpsl_norm : ‖planeShearLayer 1 t n‖ = 1 := by
    rw [← gradMag_def, gradMag_planeShearLayer 1 ht hn, abs_one]
  have hadj_tr : |(b.adjugate * planeShearLayer 1 t n).trace| ≤ 1 := by
    calc |(b.adjugate * planeShearLayer 1 t n).trace|
        ≤ ‖b.adjugate‖ * ‖planeShearLayer 1 t n‖ :=
          etr_abs_trace_mul_le_norm_mul b.adjugate (planeShearLayer 1 t n)
      _ ≤ 1 * 1 := by rw [hpsl_norm]; linarith
      _ = 1 := one_mul 1
  have habsR_le : |thirdInvariant A| ≤ 2 * g ^ 3 * s ^ 6 := by
    have hR : thirdInvariant A =
        (-((g * ε ^ 2) * (b.adjugate * planeShearLayer 1 t n).trace)) + (-(ε ^ 3 * b.det)) := by
      dsimp [A]; rw [thirdInvariant_dressedSheet]; ring
    have htri := abs_add_le (-((g * ε ^ 2) * (b.adjugate * planeShearLayer 1 t n).trace))
      (-(ε ^ 3 * b.det))
    have ht1 : |-((g * ε ^ 2) * (b.adjugate * planeShearLayer 1 t n).trace)| ≤ g * ε ^ 2 := by
      rw [abs_neg, abs_mul, abs_of_pos (mul_pos hg (sq_pos_of_pos hε))]
      nlinarith [mul_le_mul_of_nonneg_left hadj_tr (mul_nonneg hg.le (sq_nonneg ε))]
    have ht2 : |-(ε ^ 3 * b.det)| ≤ ε ^ 3 := by
      rw [abs_neg, abs_mul, abs_of_pos (pow_pos hε 3)]
      nlinarith [mul_le_mul_of_nonneg_left (etr_abs_det_le_one_of_norm_le_one hb_norm)
        (pow_nonneg hε.le 3)]
    have hε_le_g : ε ≤ g := by
      have hs3_le : s ^ 3 ≤ 1 / 64 := by
        have h := pow_le_pow_left₀ hs_pos.le hs_le 3; norm_num at h; exact h
      rw [hε_eq]; nlinarith
    have he3 : ε ^ 3 ≤ g * ε ^ 2 := by nlinarith [sq_nonneg ε]
    have hsum_le : |thirdInvariant A| ≤ 2 * g * ε ^ 2 := by rw [hR]; linarith
    rw [hε_eq] at hsum_le
    linarith [show 2 * g * (g * s ^ 3) ^ 2 = 2 * g ^ 3 * s ^ 6 by ring]
  have hdisc_pos : 0 < cubicDiscriminant A := by
    have hcube : (3 * g ^ 2 * s ^ 4) ^ 3 < (-secondInvariant A) ^ 3 :=
      pow_lt_pow_left₀ hnegQ_gt (by positivity) (by decide : 3 ≠ 0)
    have hsq_R : (thirdInvariant A) ^ 2 ≤ (2 * g ^ 3 * s ^ 6) ^ 2 := by
      rw [← sq_abs (thirdInvariant A)]
      exact pow_le_pow_left₀ (abs_nonneg _) habsR_le 2
    rw [cubicDiscriminant_def]
    have hid1 : 4 * (3 * g ^ 2 * s ^ 4) ^ 3 = 108 * g ^ 6 * s ^ 12 := by ring
    have hid2 : 27 * (2 * g ^ 3 * s ^ 6) ^ 2 = 108 * g ^ 6 * s ^ 12 := by ring
    have hid3 : -4 * (secondInvariant A) ^ 3 = 4 * (-secondInvariant A) ^ 3 := by ring
    linarith
  have hQ_neg : secondInvariant A < 0 := by
    have : 0 < 3 * g ^ 2 * s ^ 4 := by positivity
    linarith
  have hsrc_neg : -(A ^ 2).trace < 0 := by
    linarith [neg_trace_sq_eq_two_mul_secondInvariant A]
  exact ⟨hdisc_pos,
    (cubicDiscriminant_pos_iff_three_distinct_real (trace_dressedSheet htn hb_tr)).mp hdisc_pos,
    hQ_neg, hsrc_neg⟩

/-- Concrete non-vacuity witness at `g = 1000`, `ε = 1` satisfying all hypotheses of
`real_strain_of_sheetGate_ge_cbrt` with a unit-norm trace-free residual `b`. -/
theorem exists_real_strain_cbrt_witness :
    ∃ (t n : EuclideanSpace ℝ (Fin 3)) (b : Matrix (Fin 3) (Fin 3) ℝ),
      ‖t‖ = 1 ∧ ‖n‖ = 1 ∧ ⟪t, n⟫_ℝ = 0 ∧
      ‖b‖ = 1 ∧ b.trace = 0 ∧
      4 * ((1 : ℝ) / 1000) ^ ((1 : ℝ) / 3) ≤ sheetGate t n b ∧
      0 < cubicDiscriminant (dressedSheet 1000 t n 1 b) ∧
      ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
        eigenvalueMultiset (dressedSheet 1000 t n 1 b) = {(r₁ : ℂ), (r₂ : ℂ), (r₃ : ℂ)} := by
  let b : Matrix (Fin 3) (Fin 3) ℝ := planeShearLayer 1 (basisVec 1) (basisVec 0)
  have htn : ⟪basisVec 0, basisVec 1⟫_ℝ = 0 := by simp [inner_basisVec]
  have hnt : ⟪basisVec 1, basisVec 0⟫_ℝ = 0 := by simp [inner_basisVec]
  have hb_norm : ‖b‖ = 1 := by
    rw [← gradMag_def, gradMag_planeShearLayer 1 (norm_basisVec 1) (norm_basisVec 0), abs_one]
  have hb_tr : b.trace = 0 := planeShearLayer_trace_of_ortho 1 hnt
  have hgate : sheetGate (basisVec 0) (basisVec 1) b = 1 := by
    rw [sheetGate_basisVec_zero_one]; dsimp [b]; rw [planeShearLayer_apply]; simp [basisVec_ofLp]
  have hcbrt : ((1 : ℝ) / 1000) ^ ((1 : ℝ) / 3) = 1 / 10 := by
    rw [show ((1 : ℝ) / 1000) = ((1 : ℝ) / 10) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hc : 4 * ((1 : ℝ) / 1000) ^ ((1 : ℝ) / 3) ≤ sheetGate (basisVec 0) (basisVec 1) b := by
    rw [hcbrt, hgate]; norm_num
  obtain ⟨hdisc, heig, -, -⟩ := real_strain_of_sheetGate_ge_cbrt
    (norm_basisVec 0) (norm_basisVec 1) htn hb_norm.le hb_tr (by norm_num) (by norm_num) hc
  exact ⟨basisVec 0, basisVec 1, b, norm_basisVec 0, norm_basisVec 1, htn, hb_norm, hb_tr, hc,
    hdisc, heig⟩

/-- Strain-dominated focus between the two positive-coupling thresholds: an explicit dressed sheet
with `0 < ε < g`, unit orthogonal `t, n`, `‖b‖ = 1`, `b.trace = 0`, and
`ε / (2 * g) < sheetGate t n b < 4 * (ε / g) ^ (1 / 3)` whose pressure source is already
strain-dominated (`-(A ^ 2).trace < 0`, `Q_a < 0`) yet whose cubic discriminant is strictly
negative, so its spectrum still carries a strictly non-real complex-conjugate pair. -/
theorem exists_strainDominatedFocus_dressedSheet :
    ∃ (g ε : ℝ) (t n : EuclideanSpace ℝ (Fin 3)) (b : Matrix (Fin 3) (Fin 3) ℝ),
      0 < g ∧ 0 < ε ∧ ε < g ∧
      ‖t‖ = 1 ∧ ‖n‖ = 1 ∧ ⟪t, n⟫_ℝ = 0 ∧
      ‖b‖ = 1 ∧ b.trace = 0 ∧
      ε / (2 * g) < sheetGate t n b ∧
      sheetGate t n b < 4 * (ε / g) ^ ((1 : ℝ) / 3) ∧
      -((dressedSheet g t n ε b) ^ 2).trace < 0 ∧
      secondInvariant (dressedSheet g t n ε b) < 0 ∧
      cubicDiscriminant (dressedSheet g t n ε b) < 0 ∧
      ∃ z ∈ eigenvalueMultiset (dressedSheet g t n ε b), z.im ≠ 0 := by
  let b : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, 0, 0], ![1 / 17, 0, 12 / 17], ![12 / 17, 0, 0]]
  have htn : ⟪basisVec 0, basisVec 1⟫_ℝ = 0 := by simp [inner_basisVec]
  have hb_tr : b.trace = 0 := by simp [b, Matrix.trace, Fin.sum_univ_three]
  have hb_norm : ‖b‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg b) zero_le_one).mp ?_
    rw [one_pow, ← gradMagSq_def, gradMagSq_eq_sum_sq]
    simp only [b, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    norm_num
  have hgate : sheetGate (basisVec 0) (basisVec 1) b = 1 / 17 := by
    rw [sheetGate_basisVec_zero_one]; rfl
  have hcbrt : ((1 : ℝ) / 27) ^ ((1 : ℝ) / 3) = 1 / 3 := by
    rw [show ((1 : ℝ) / 27) = ((1 : ℝ) / 3) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  let A := dressedSheet 27 (basisVec 0) (basisVec 1) 1 b
  have hb2_tr : (b ^ 2).trace = 0 := by
    rw [sq, Matrix.trace]; simp [b, Fin.sum_univ_three]
  have hQ : secondInvariant A = -27 / 17 := by
    dsimp [A]; rw [secondInvariant_dressedSheet htn, hgate, hb2_tr]; norm_num
  have hsrc : -(A ^ 2).trace = -54 / 17 := by
    rw [neg_trace_sq_eq_two_mul_secondInvariant, hQ]; norm_num
  have hR : thirdInvariant A = -3888 / 289 := by
    dsimp [A]
    rw [thirdInvariant_def, Matrix.det_fin_three]
    simp only [dressedSheet_apply, basisVec_ofLp, b, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    norm_num
  have hdisc : cubicDiscriminant A < 0 := by
    rw [cubicDiscriminant_def, hQ, hR]; norm_num
  have hcplx : ∃ z ∈ eigenvalueMultiset A, z.im ≠ 0 :=
    (cubicDiscriminant_neg_iff_exists_complex (trace_dressedSheet htn hb_tr)).mp hdisc
  refine ⟨27, 1, basisVec 0, basisVec 1, b, by norm_num, by norm_num, by norm_num,
    norm_basisVec 0, norm_basisVec 1, htn, hb_norm, hb_tr,
    by rw [hgate]; norm_num, by rw [hgate, hcbrt]; norm_num,
    by rw [hsrc]; norm_num, by rw [hQ]; norm_num, hdisc, hcplx⟩

/-! ### Alternating Cores and Braids of a Rolling-Up Shear Sheet -/

/-- Velocity field `u(x) = (g x_2, \epsilon \sin(k x_1), 0)` of a plane shear sheet dressed with a
sinusoidal cross-sheet perturbation of wavenumber `k`. -/
def rollingUpSheet (g ε k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![g * x.ofLp 1, ε * Real.sin (k * x.ofLp 0), 0]

/-- Definitional expansion of `rollingUpSheet`. -/
theorem rollingUpSheet_def (g ε k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    rollingUpSheet g ε k x = WithLp.toLp 2 ![g * x.ofLp 1, ε * Real.sin (k * x.ofLp 0), 0] := by
  rfl

/-- Streamwise component `u_1(x) = g x_2` of `rollingUpSheet`. -/
@[simp, grind =]
theorem rollingUpSheet_zero (g ε k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (rollingUpSheet g ε k x).ofLp 0 = g * x.ofLp 1 := by rfl

/-- Cross-sheet component `u_2(x) = \epsilon \sin(k x_1)` of `rollingUpSheet`. -/
@[simp, grind =]
theorem rollingUpSheet_one (g ε k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (rollingUpSheet g ε k x).ofLp 1 = ε * Real.sin (k * x.ofLp 0) := by rfl

/-- Spanwise component `u_3(x) = 0` of `rollingUpSheet`. -/
@[simp, grind =]
theorem rollingUpSheet_two (g ε k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (rollingUpSheet g ε k x).ofLp 2 = 0 := by rfl

private def etrProj (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i

/-- The rolling-up sheet velocity field `rollingUpSheet g ε k` is `C^\infty` smooth. -/
theorem contDiff_rollingUpSheet (g ε k : ℝ) : ContDiff ℝ ⊤ (rollingUpSheet g ε k) := by
  let E := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.toContinuousLinearMap
  have heq : rollingUpSheet g ε k = fun x ↦
      E ![g * etrProj 1 x, ε * Real.sin (k * etrProj 0 x), 0] := by
    ext x i; fin_cases i <;> rfl
  rw [heq]
  refine E.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact contDiff_const.mul (etrProj 1).contDiff
  · exact contDiff_const.mul ((contDiff_const.mul (etrProj 0).contDiff).sin)
  · exact contDiff_const

/-- Pointwise velocity-gradient decomposition of `rollingUpSheet` as a dressed rank-one sheet
`g e_1 \otimes e_2 + (\epsilon k) (\cos(k x_1) e_2 \otimes e_1)`. -/
theorem velocityGradient_rollingUpSheet (g ε k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    velocityGradient (rollingUpSheet g ε k) x =
      dressedSheet g (basisVec 0) (basisVec 1) (ε * k)
        (Real.cos (k * x.ofLp 0) • planeShearLayer 1 (basisVec 1) (basisVec 0)) := by
  let E := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.toContinuousLinearMap
  have hd0 : HasFDerivAt (fun y ↦ g * etrProj 1 y) (g • etrProj 1) x := by
    simpa using ((etrProj 1).hasFDerivAt (x := x)).const_mul g
  have hd1 : HasFDerivAt (fun y ↦ ε * Real.sin (k * etrProj 0 y))
      ((ε * Real.cos (k * x.ofLp 0) * k) • etrProj 0) x := by
    have hlin : HasFDerivAt (fun y ↦ k * etrProj 0 y) (k • etrProj 0) x := by
      simpa using ((etrProj 0).hasFDerivAt (x := x)).const_mul k
    have hsin := (hlin.sin).const_mul ε
    refine hsin.congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    change ε * (Real.cos (k * x.ofLp 0) * (k * v.ofLp 0)) =
      (ε * Real.cos (k * x.ofLp 0) * k) * v.ofLp 0
    ring
  have hd2 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ))
      (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x := hasFDerivAt_const (0 : ℝ) x
  let F : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ :=
    fun y i ↦ ![g * etrProj 1 y, ε * Real.sin (k * etrProj 0 y), 0] i
  let L_pi : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi ![g • etrProj 1, (ε * Real.cos (k * x.ofLp 0) * k) • etrProj 0, 0]
  have hdF : HasFDerivAt F L_pi x := hasFDerivAt_pi.mpr fun i ↦ by
    fin_cases i
    · exact hd0
    · exact hd1
    · exact hd2
  have hd_u : HasFDerivAt (rollingUpSheet g ε k) (E.comp L_pi) x := by
    have heq : rollingUpSheet g ε k = fun y ↦ E (F y) := by ext y i; fin_cases i <;> rfl
    rw [heq]; exact E.hasFDerivAt.comp x hdF
  ext i j
  rw [velocityGradient_apply, hd_u.fderiv]
  fin_cases i <;> fin_cases j <;>
    simp [E, L_pi, etrProj, dressedSheet_apply, planeShearLayer_apply, basisVec_ofLp]; ring

/-- The rolling-up sheet velocity field `rollingUpSheet g ε k` is everywhere incompressible. -/
theorem isIncompressible_rollingUpSheet (g ε k : ℝ) :
    IsIncompressible (rollingUpSheet g ε k) := by
  rw [isIncompressible_def]
  refine ⟨(contDiff_rollingUpSheet g ε k).differentiable (by simp), fun x ↦ ?_⟩
  rw [divergence_def, velocityGradient_rollingUpSheet]
  exact trace_dressedSheet (by simp [inner_basisVec])
    (by rw [Matrix.trace_smul, planeShearLayer_trace_of_ortho 1 (by simp [inner_basisVec]),
      smul_zero])

/-- Exact second invariant `Q_a(x) = -g \epsilon k \cos(k x_1)` of `rollingUpSheet` along the
sheet. -/
theorem secondInvariant_rollingUpSheet (g ε k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    secondInvariant (velocityGradient (rollingUpSheet g ε k) x) =
      -g * ε * k * Real.cos (k * x.ofLp 0) := by
  let b := Real.cos (k * x.ofLp 0) • planeShearLayer 1 (basisVec 1) (basisVec 0)
  have htn : ⟪basisVec 0, basisVec 1⟫_ℝ = 0 := by simp [inner_basisVec]
  have hnt : ⟪basisVec 1, basisVec 0⟫_ℝ = 0 := by simp [inner_basisVec]
  have hb2 : b ^ 2 = 0 := by
    dsimp [b]
    rw [sq, Matrix.smul_mul, Matrix.mul_smul, ← sq, planeShearLayer_sq_of_ortho 1 hnt,
      smul_zero, smul_zero]
  have hgate : sheetGate (basisVec 0) (basisVec 1) b = Real.cos (k * x.ofLp 0) := by
    rw [sheetGate_basisVec_zero_one]; simp [b, planeShearLayer_apply, basisVec_ofLp]
  rw [velocityGradient_rollingUpSheet, secondInvariant_dressedSheet htn, hgate, hb2,
    Matrix.trace_zero]
  ring

private lemma etr_thirdInvariant_rollingUpSheet (g ε k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    thirdInvariant (velocityGradient (rollingUpSheet g ε k) x) = 0 := by
  rw [thirdInvariant_def, velocityGradient_rollingUpSheet, Matrix.det_fin_three]
  simp [dressedSheet_apply, planeShearLayer_apply, basisVec_ofLp]

private lemma etr_eigenvalueMultiset_of_vieta {A : Matrix (Fin 3) (Fin 3) ℝ} (htr : A.trace = 0)
    {z1 z2 z3 : ℂ} (hsum : z1 + z2 + z3 = 0)
    (hquad : z1 * z2 + z1 * z3 + z2 * z3 = (secondInvariant A : ℂ))
    (hprod : -(z1 * z2 * z3) = (thirdInvariant A : ℂ)) :
    eigenvalueMultiset A = {z1, z2, z3} := by
  have hfact : (X ^ 3 + C (secondInvariant A : ℂ) * X + C (thirdInvariant A : ℂ) : ℂ[X]) =
      (X - C z1) * (X - C z2) * (X - C z3) := by
    calc (X ^ 3 + C (secondInvariant A : ℂ) * X + C (thirdInvariant A : ℂ) : ℂ[X])
        = X ^ 3 - C (z1 + z2 + z3) * X ^ 2 + C (z1 * z2 + z1 * z3 + z2 * z3) * X +
            C (-(z1 * z2 * z3)) := by rw [hsum, hquad, hprod, map_zero, zero_mul, sub_zero]
      _ = (X - C z1) * (X - C z2) * (X - C z3) := by
          simp only [map_add, map_mul, map_neg]; ring
  have hne12 : (X - C z1 : ℂ[X]) * (X - C z2) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero z1) (X_sub_C_ne_zero z2)
  have hne123 : (X - C z1 : ℂ[X]) * (X - C z2) * (X - C z3) ≠ 0 :=
    mul_ne_zero hne12 (X_sub_C_ne_zero z3)
  rw [eigenvalueMultiset_def, charpoly_complexify_eq_cubic_of_trace_eq_zero htr, hfact,
    Polynomial.roots_mul hne123, Polynomial.roots_mul hne12, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

/-- Swirling core of `rollingUpSheet`: for `0 < g`, `0 < ε`, `0 < k`, at `x_1 = \pi / k`,
`0 < secondInvariant` and the velocity gradient has the purely imaginary swirling eigenvalue pair
`\pm i \sqrt{g \epsilon k}` together with `0`. -/
theorem rollingUpSheet_core_swirl {g ε k : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hg : 0 < g) (hε : 0 < ε) (hk : 0 < k) (hx : x.ofLp 0 = Real.pi / k) :
    0 < secondInvariant (velocityGradient (rollingUpSheet g ε k) x) ∧
      secondInvariant (velocityGradient (rollingUpSheet g ε k) x) = g * ε * k ∧
      eigenvalueMultiset (velocityGradient (rollingUpSheet g ε k) x) =
        {(0 : ℂ), ((√(g * ε * k) : ℝ) : ℂ) * Complex.I,
          -(((√(g * ε * k) : ℝ) : ℂ) * Complex.I)} := by
  have hQ : secondInvariant (velocityGradient (rollingUpSheet g ε k) x) = g * ε * k := by
    rw [secondInvariant_rollingUpSheet, hx, mul_div_cancel₀ _ hk.ne', Real.cos_pi]; ring
  have hpos : 0 < g * ε * k := mul_pos (mul_pos hg hε) hk
  have htr : (velocityGradient (rollingUpSheet g ε k) x).trace = 0 :=
    isTraceFree_iff.mp ((isIncompressible_rollingUpSheet g ε k).isTraceFree_velocityGradient x)
  refine ⟨hQ ▸ hpos, hQ, etr_eigenvalueMultiset_of_vieta htr (by ring) ?_ ?_⟩
  · rw [hQ]
    have hsq : (((√(g * ε * k) : ℝ) : ℂ)) ^ 2 = ((g * ε * k : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt hpos.le
    calc (0 : ℂ) * (((√(g * ε * k) : ℝ) : ℂ) * Complex.I) +
          (0 : ℂ) * (-(((√(g * ε * k) : ℝ) : ℂ) * Complex.I)) +
          (((√(g * ε * k) : ℝ) : ℂ) * Complex.I) * (-(((√(g * ε * k) : ℝ) : ℂ) * Complex.I))
        = -((((√(g * ε * k) : ℝ) : ℂ)) ^ 2 * Complex.I ^ 2) := by ring
      _ = ((g * ε * k : ℝ) : ℂ) := by rw [Complex.I_sq, hsq]; ring
  · rw [etr_thirdInvariant_rollingUpSheet]; simp

/-- Straining braid of `rollingUpSheet`: for `0 < g`, `0 < ε`, `0 < k`, at `x_1 = 0`,
`secondInvariant < 0` and the velocity gradient has the strictly nonzero real hyperbolic-strain
eigenvalue pair `\pm \sqrt{g \epsilon k}` together with `0`. -/
theorem rollingUpSheet_braid_strain {g ε k : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hg : 0 < g) (hε : 0 < ε) (hk : 0 < k) (hx : x.ofLp 0 = 0) :
    secondInvariant (velocityGradient (rollingUpSheet g ε k) x) < 0 ∧
      secondInvariant (velocityGradient (rollingUpSheet g ε k) x) = -(g * ε * k) ∧
      0 < √(g * ε * k) ∧
      eigenvalueMultiset (velocityGradient (rollingUpSheet g ε k) x) =
        {(0 : ℂ), ((√(g * ε * k) : ℝ) : ℂ), -((√(g * ε * k) : ℝ) : ℂ)} := by
  have hQ : secondInvariant (velocityGradient (rollingUpSheet g ε k) x) = -(g * ε * k) := by
    rw [secondInvariant_rollingUpSheet, hx, mul_zero, Real.cos_zero]; ring
  have hpos : 0 < g * ε * k := mul_pos (mul_pos hg hε) hk
  have htr : (velocityGradient (rollingUpSheet g ε k) x).trace = 0 :=
    isTraceFree_iff.mp ((isIncompressible_rollingUpSheet g ε k).isTraceFree_velocityGradient x)
  refine ⟨by linarith, hQ, Real.sqrt_pos.mpr hpos,
    etr_eigenvalueMultiset_of_vieta htr (by ring) ?_ ?_⟩
  · rw [hQ]
    have hsq : (√(g * ε * k)) ^ 2 = g * ε * k := Real.sq_sqrt hpos.le
    have hreal : (0 : ℝ) * √(g * ε * k) + 0 * (-√(g * ε * k)) +
        √(g * ε * k) * (-√(g * ε * k)) = -(g * ε * k) := by linear_combination -hsq
    simpa using congrArg Complex.ofReal hreal
  · rw [etr_thirdInvariant_rollingUpSheet]; simp

/-! ### Cross-Section 3D Incompressible Viscous Navier–Stokes Synthesis Witness -/

/-- Joint three-dimensional smooth incompressible viscous Navier–Stokes synthesis witness:
a nonlinear `C^3` velocity field `u` and `C^2` pressure field `p` solving the steady viscous
incompressible Navier–Stokes momentum equation `(u \cdot \nabla) u + \nabla p = \Delta u` on
`EuclideanSpace ℝ (Fin 3)` (`\nu = 1`) and simultaneously realizing at `x₀ = e_1` strictly
positive invariant metric `0 < m`, mixed shear `0 < f < 1`, the sharp two-sided wedge
`m ≤ 1 - f < wedgeUpperConstant * m < 3 * m`, Bradshaw's pressure Poisson source identity, and
the strict real Schur pure-shear distance bound. -/
theorem exists_threeDim_incompressible_flow_joint_synthesis :
    ∃ (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (p : EuclideanSpace ℝ (Fin 3) → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ 3 u ∧ ContDiff ℝ 2 p ∧ IsIncompressible u ∧
      (∀ y, convectiveAccel u u y + pressureGrad p y = (1 : ℝ) • vectorLaplacian u y) ∧
      0 < invariantMetric (velocityGradient u x₀) ∧
      0 < shearFraction (velocityGradient u x₀) ∧
      shearFraction (velocityGradient u x₀) < 1 ∧
      invariantMetric (velocityGradient u x₀) ≤ 1 - shearFraction (velocityGradient u x₀) ∧
      1 - shearFraction (velocityGradient u x₀) <
        wedgeUpperConstant * invariantMetric (velocityGradient u x₀) ∧
      wedgeUpperConstant * invariantMetric (velocityGradient u x₀) <
        3 * invariantMetric (velocityGradient u x₀) ∧
      scalarLaplacian p x₀ =
        (1 / 2 : ℝ) * enstrophy (velocityGradient u x₀) - strainSq (velocityGradient u x₀) ∧
      0 < scalarLaplacian p x₀ ∧
      ∃ B : Matrix (Fin 3) (Fin 3) ℝ, B.trace = 0 ∧ IsPureShear B ∧
        ‖velocityGradient u x₀ - B‖ <
          √(1 - shearFraction (velocityGradient u x₀)) * gradMag (velocityGradient u x₀) := by
  let E := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.toContinuousLinearMap
  let P0 := etrProj 0
  let P1 := etrProj 1
  let P2 := etrProj 2
  let u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ WithLp.toLp 2 ![-2 * x.ofLp 1, x.ofLp 0, x.ofLp 0 ^ 2 + 2 * x.ofLp 1 ^ 2]
  let p : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + 6 * x.ofLp 2
  have hu3 : ContDiff ℝ 3 u := by
    have heq : u = fun x ↦ E ![-2 * P1 x, P0 x, P0 x ^ 2 + 2 * P1 x ^ 2] := by
      ext x i; fin_cases i <;> rfl
    rw [heq]
    refine E.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact contDiff_const.mul P1.contDiff
    · exact P0.contDiff
    · exact (P0.contDiff.pow 2).add (contDiff_const.mul (P1.contDiff.pow 2))
  have hp2 : ContDiff ℝ 2 p := by
    change ContDiff ℝ 2 (fun x ↦ P0 x ^ 2 + P1 x ^ 2 + 6 * P2 x)
    exact ((P0.contDiff.pow 2).add (P1.contDiff.pow 2)).add (contDiff_const.mul P2.contDiff)
  have hd_u2 : ∀ y, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦
      z.ofLp 0 ^ 2 + 2 * z.ofLp 1 ^ 2) ((2 * y.ofLp 0) • P0 + (4 * y.ofLp 1) • P1) y := fun y ↦ by
    have h0 := (P0.hasFDerivAt (x := y)).mul (P0.hasFDerivAt (x := y))
    have h1 := ((P1.hasFDerivAt (x := y)).mul (P1.hasFDerivAt (x := y))).const_mul 2
    refine (h0.add h1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by dsimp [P0, P1, etrProj]; ring) |>.congr_fderiv ?_
    ext v; simp [P0, P1, etrProj]; ring
  have hgrad_u : ∀ y, velocityGradient u y =
      Matrix.of ![![0, -2, 0], ![1, 0, 0], ![2 * y.ofLp 0, 4 * y.ofLp 1, 0]] := fun y ↦ by
    let F : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ :=
      fun z i ↦ ![-2 * P1 z, P0 z, z.ofLp 0 ^ 2 + 2 * z.ofLp 1 ^ 2] i
    let L_pi : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ) :=
      ContinuousLinearMap.pi ![(-2 : ℝ) • P1, P0, (2 * y.ofLp 0) • P0 + (4 * y.ofLp 1) • P1]
    have hdF : HasFDerivAt F L_pi y := hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · simpa using (P1.hasFDerivAt (x := y)).const_mul (-2 : ℝ)
      · exact P0.hasFDerivAt (x := y)
      · exact hd_u2 y
    have hdu : HasFDerivAt u (E.comp L_pi) y := by
      have heq : u = fun z ↦ E (F z) := by ext z i; fin_cases i <;> rfl
      rw [heq]; exact E.hasFDerivAt.comp y hdF
    ext i j
    rw [velocityGradient_apply, hdu.fderiv]
    fin_cases i <;> fin_cases j <;> simp [E, L_pi, P0, P1, etrProj, basisVec_ofLp]
  have hdiv_u : ∀ y, divergence u y = 0 := fun y ↦ by
    rw [divergence_def, hgrad_u y, Matrix.trace]; simp [Fin.sum_univ_three]
  have hinc : IsIncompressible u := by
    rw [isIncompressible_def]; exact ⟨hu3.differentiable (by norm_num), hdiv_u⟩
  have hp_grad : ∀ y, pressureGrad p y = WithLp.toLp 2 ![2 * y.ofLp 0, 2 * y.ofLp 1, 6] :=
    fun y ↦ by
      have hdp : HasFDerivAt p ((2 * y.ofLp 0) • P0 + (2 * y.ofLp 1) • P1 + (6 : ℝ) • P2) y := by
        have h0 := (P0.hasFDerivAt (x := y)).mul (P0.hasFDerivAt (x := y))
        have h1 := (P1.hasFDerivAt (x := y)).mul (P1.hasFDerivAt (x := y))
        have h2 := (P2.hasFDerivAt (x := y)).const_mul 6
        refine ((h0.add h1).add h2).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z ↦ by dsimp [p, P0, P1, P2, etrProj]; ring)
          |>.congr_fderiv ?_
        ext v; simp [P0, P1, P2, etrProj]; ring
      ext i; rw [pressureGrad_ofLp, hdp.fderiv]
      fin_cases i <;> simp [P0, P1, P2, etrProj, basisVec_ofLp]
  have hvlap : ∀ y, vectorLaplacian u y = WithLp.toLp 2 ![0, 0, 6] := fun y ↦ by
    have hpg0 : pressureGrad (fun z ↦ (u z).ofLp 0) = fun _ ↦ WithLp.toLp 2 ![0, -2, 0] := by
      ext z j; rw [pressureGrad_ofLp]
      have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ -2 * P1 w) ((-2 : ℝ) • P1) z := by
        simpa using (P1.hasFDerivAt (x := z)).const_mul (-2 : ℝ)
      change fderiv ℝ (fun w ↦ -2 * P1 w) z (basisVec j) = _
      rw [hd.fderiv]; fin_cases j <;> simp [P1, etrProj, basisVec_ofLp]
    have hpg1 : pressureGrad (fun z ↦ (u z).ofLp 1) = fun _ ↦ WithLp.toLp 2 ![1, 0, 0] := by
      ext z j; rw [pressureGrad_ofLp]
      change fderiv ℝ P0 z (basisVec j) = _
      rw [P0.fderiv]; fin_cases j <;> simp [P0, etrProj, basisVec_ofLp]
    have hpg2 : pressureGrad (fun z ↦ (u z).ofLp 2) =
        fun z ↦ E ![2 * P0 z, 4 * P1 z, 0] := by
      ext z j; rw [pressureGrad_ofLp]
      change fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 0 ^ 2 + 2 * w.ofLp 1 ^ 2) z
        (basisVec j) = _
      rw [(hd_u2 z).fderiv]; fin_cases j <;> simp [E, P0, P1, etrProj, basisVec_ofLp]
    ext i; rw [vectorLaplacian_ofLp, scalarLaplacian_def, divergence_def]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · rw [hpg0, Matrix.trace]
      simp [velocityGradient_apply, (hasFDerivAt_const _ y).fderiv]
    · rw [hpg1, Matrix.trace]
      simp [velocityGradient_apply, (hasFDerivAt_const _ y).fderiv]
    · let L2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        E.comp (ContinuousLinearMap.pi ![(2 : ℝ) • P0, (4 : ℝ) • P1, 0])
      have hpg2_L : pressureGrad (fun z ↦ (u z).ofLp 2) = L2 := by
        rw [hpg2]; ext z k; fin_cases k <;> simp [L2, E]
      rw [hpg2_L, Matrix.trace, Fin.sum_univ_three]
      simp [velocityGradient_apply, L2, E, P0, P1, etrProj, basisVec_ofLp]
      norm_num
  have hmom : ∀ y, convectiveAccel u u y + pressureGrad p y = (1 : ℝ) • vectorLaplacian u y :=
    fun y ↦ by
      ext i
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul, convectiveAccel_ofLp, hgrad_u y,
        hp_grad y, hvlap y]
      fin_cases i <;> simp [u, Fin.sum_univ_three] <;> ring
  let x₀ := basisVec 0
  let A := velocityGradient u x₀
  have hA_eq : A = Matrix.of ![![0, -2, 0], ![1, 0, 0], ![2, 0, 0]] := by
    dsimp [A, x₀]; rw [hgrad_u]; simp [basisVec_ofLp]
  have hA_ne : A ≠ 0 := fun h ↦ by have h10 := congrFun (congrFun h 1) 0; simp [hA_eq] at h10
  have hA_tr : A.trace = 0 := by simp [hA_eq, Matrix.trace, Fin.sum_univ_three]
  have hA_magSq : gradMagSq A = 9 := by
    rw [gradMagSq_eq_sum_sq, hA_eq]
    simp [Fin.sum_univ_three]
    norm_num
  have hA_Q : secondInvariant A = 2 := by
    rw [secondInvariant_def, sq, Matrix.trace, hA_eq]
    simp [Fin.sum_univ_three]
    norm_num
  have hA_R : thirdInvariant A = 0 := by
    rw [thirdInvariant_def, hA_eq, Matrix.det_fin_three]; simp
  have hA_eig : eigenvalueMultiset A =
      {(0 : ℂ), ((√2 : ℝ) : ℂ) * Complex.I, -(((√2 : ℝ) : ℂ) * Complex.I)} := by
    refine etr_eigenvalueMultiset_of_vieta hA_tr (by ring) ?_ (by rw [hA_R]; simp)
    rw [hA_Q]
    have hsq2 : (((√2 : ℝ) : ℂ)) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by positivity)
    calc (0 : ℂ) * (((√2 : ℝ) : ℂ) * Complex.I) +
          (0 : ℂ) * (-(((√2 : ℝ) : ℂ) * Complex.I)) +
          (((√2 : ℝ) : ℂ) * Complex.I) * (-(((√2 : ℝ) : ℂ) * Complex.I))
        = -((((√2 : ℝ) : ℂ)) ^ 2 * Complex.I ^ 2) := by ring
      _ = ((2 : ℝ) : ℂ) := by rw [Complex.I_sq, hsq2]; norm_num
  have hsum_norm : ((eigenvalueMultiset A).map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum = 4 := by
    rw [hA_eig]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, norm_zero, norm_neg, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
    norm_num
  have hf_val : shearFraction A = 5 / 9 := by
    have h1 := one_sub_shearFraction_eq hA_ne
    rw [hsum_norm, hA_magSq] at h1
    linarith
  have hm_eq : invariantMetric A = 1 - shearFraction A := by
    refine (invariantMetric_eq_one_sub_shearFraction_iff hA_ne hA_tr).mpr (Or.inr fun z hz ↦ ?_)
    rw [hA_eig] at hz
    rcases by simpa using hz with rfl | rfl | rfl <;> simp
  have hm_val : invariantMetric A = 4 / 9 := by rw [hm_eq, hf_val]; norm_num
  have hm_pos : 0 < invariantMetric A := by rw [hm_val]; norm_num
  have hdiv_zero : ∀ y, divergence (fun _ : EuclideanSpace ℝ (Fin 3) ↦
      (0 : EuclideanSpace ℝ (Fin 3))) y = 0 := fun y ↦ by
    simp [divergence_def, velocityGradient_def, Matrix.trace]
  have hlap := scalarLaplacian_pressure_eq_half_enstrophy_sub_strainSq
    (u := u) (accel := fun _ ↦ 0) (p := p) (ν := 1) hu3 (differentiable_const 0) hdiv_u hdiv_zero
    (fun y ↦ by rw [zero_add, hmom y]) x₀
  have hlap_pos : 0 < scalarLaplacian p x₀ := by
    rw [hlap, ← neg_trace_sq_eq_half_enstrophy_sub_strainSq,
      neg_trace_sq_eq_two_mul_secondInvariant]
    change 0 < 2 * secondInvariant A
    rw [hA_Q]; norm_num
  have hcplx : ∃ z ∈ eigenvalueMultiset A, z.im ≠ 0 :=
    ⟨((√2 : ℝ) : ℂ) * Complex.I, by rw [hA_eig]; simp,
      by simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2)).ne']⟩
  refine ⟨u, p, x₀, hu3, hp2, hinc, hmom, hm_pos,
    by change 0 < shearFraction A; rw [hf_val]; norm_num,
    by change shearFraction A < 1; rw [hf_val]; norm_num,
    hm_eq.le,
    ?_,
    mul_lt_mul_of_pos_right wedgeUpperConstant_lt_three hm_pos,
    hlap, hlap_pos,
    exists_real_pureShear_dist_lt_of_complex_pair hA_ne hcplx⟩
  change 1 - shearFraction A < wedgeUpperConstant * invariantMetric A
  rw [← hm_eq]
  have hw_gt : 1 < wedgeUpperConstant := by linarith [wedgeUpperConstant_gt]
  nlinarith

end Papers.arxiv_2609_32543
