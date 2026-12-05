module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchuan Yang, Selim Esedoglu, "A
   Phase-Field Method for Curvature Flow of Networks with Triple Junction Drag",
   arXiv:2608.00293, https://arxiv.org/abs/2608.00293. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00293.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.RCLike.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Multi-Well Potentials, Jacobian Determinant, and Matrix-Valued Mobility

Geometric and algebraic properties of the symmetric three-well and four-well potentials,
full $D_3$ and $S_4$ well symmetries, the $2 \times 2$ Gram matrix and Jacobian junction
detector $J_u = \sqrt{\det(G^\top G)}$, and the Woodbury inverse and positive definiteness
of the matrix-valued mobility $M(\nabla u)$ for arbitrary $N \ge 3$ phases ($d = N - 1 \ge 2$).

## Main declarations

- `cubeRootWell_norm_sq`, `cubeRootWell_dist_sq`, `tripleWellPotential_nonneg`,
  `tripleWellPotential_eq_zero_iff`, `tripleWellPotential_rot120`,
  `tripleWellPotential_reflectX`: geometry and $D_3$ symmetry of the planar three-well
  potential.
- `tetrahedralWell_norm_sq`, `tetrahedralWell_dist_sq`, `fourPhasePotential_nonneg`,
  `fourPhasePotential_eq_zero_iff`, `tetrahedralWell_perm_isometry`,
  `fourPhasePotential_perm`: geometry and full $S_4$ symmetry of the regular tetrahedral
  four-phase potential.
- `gramMatrix_posSemidef`, `gramMatrix_isHermitian`, `gramMatrix_det_nonneg`,
  `jacobianDet_nonneg`, `jacobianDet_eq_zero_of_col_dep`, `jacobianDet_rankOne_eq_zero`,
  `jacobianDet_fin_two`: properties of the Jacobian detector $J_u$.
- `mobilityKernel_posDef`, `invMobilityMatrix_posDef`, `invMobilityMatrix_quad_ge_normSq`,
  `invMobilityMatrix_inv`, `mobilityMatrix_mul_invMobilityMatrix`,
  `invMobilityMatrix_mul_mobilityMatrix`, `mobilityMatrix_posDef`,
  `mobilityMatrix_quad_le_normSq`, `simplifiedInvMobilityMatrix_posDef`,
  `simplifiedMobilityMatrix_posDef`, `simplifiedMobilityMatrix_mul_inv`: Woodbury inverse
  identity (via `PaperLib.LinearAlgebra.Matrix.Woodbury`) and spectral bounds for
  $M(\nabla u)$ and its simplified $2 \times 2$ variant.

## Source correspondence

- `4-ourmodel.tex` (`\eqref{triplewellpotential}`,
  `\eqref{eq:mobility}`, `\eqref{eq:jacobian}`, `\eqref{eq:woodbury}`).
- `5-jacobian.tex` (`\eqref{eq:ntj}`).
- `7-asymptotics.tex` (`\eqref{eq:simplifiedmob}`).
- `8-numerics.tex` (`\eqref{eq:stability1}`).
- `9-generalization.tex` (`\eqref{eq:mobility4}`, line 72).
-/

@[expose] public section

namespace Papers.arxiv_2608_00293

open scoped BigOperators Matrix

/-! ### Private Euclidean Norm and Radical Helpers -/

private lemma euclidean_fin2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma euclidean_fin3_norm_sq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc]

private lemma sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

/-! ### Three-Well Potential and $D_3$ Symmetry (Section 4) -/

/-- Counterclockwise rotation by $2\pi / 3$ on $\mathbb{R}^2$. -/
noncomputable def rot120 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[-(1 / 2) * v 0 - (Real.sqrt 3 / 2) * v 1,
    (Real.sqrt 3 / 2) * v 0 - (1 / 2) * v 1]
  map_add' u v := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring

/-- Defining formula for `rot120`. -/
theorem rot120_def (v : EuclideanSpace ℝ (Fin 2)) :
    rot120 v = !₂[-(1 / 2) * v 0 - (Real.sqrt 3 / 2) * v 1,
      (Real.sqrt 3 / 2) * v 0 - (1 / 2) * v 1] := rfl

@[simp]
theorem rot120_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    rot120 v 0 = -(1 / 2) * v 0 - (Real.sqrt 3 / 2) * v 1 := rfl

@[simp]
theorem rot120_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    rot120 v 1 = (Real.sqrt 3 / 2) * v 0 - (1 / 2) * v 1 := rfl

/-- Reflection across the horizontal axis $(x_0, x_1) \mapsto (x_0, -x_1)$ on $\mathbb{R}^2$. -/
noncomputable def reflectX : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[v 0, -v 1]
  map_add' u v := by
    ext i
    fin_cases i <;> simp; ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

/-- Defining formula for `reflectX`. -/
theorem reflectX_def (v : EuclideanSpace ℝ (Fin 2)) : reflectX v = !₂[v 0, -v 1] := rfl

@[simp]
theorem reflectX_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : reflectX v 0 = v 0 := rfl

@[simp]
theorem reflectX_apply_one (v : EuclideanSpace ℝ (Fin 2)) : reflectX v 1 = -v 1 := rfl

/-- Each cube-root well $\alpha_i$ has unit Euclidean norm ($\|\alpha_i\|^2 = 1$). -/
theorem cubeRootWell_norm_sq (i : Fin 3) : ‖cubeRootWell i‖ ^ 2 = 1 := by
  fin_cases i <;> rw [euclidean_fin2_norm_sq]
  · simp [cubeRootWell_zero]
  · simp [cubeRootWell_one]
    linear_combination (1 / 4 : ℝ) * sq_sqrt_three
  · simp [cubeRootWell_two]
    linear_combination (1 / 4 : ℝ) * sq_sqrt_three

/-- Distinct cube-root wells satisfy $\|\alpha_i - \alpha_j\|^2 = 3$. -/
theorem cubeRootWell_dist_sq {i j : Fin 3} (hij : i ≠ j) :
    ‖cubeRootWell i - cubeRootWell j‖ ^ 2 = 3 := by
  rw [euclidean_fin2_norm_sq]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp [cubeRootWell_zero, cubeRootWell_one]
    linear_combination (1 / 4 : ℝ) * sq_sqrt_three
  · simp [cubeRootWell_zero, cubeRootWell_two]
    linear_combination (1 / 4 : ℝ) * sq_sqrt_three
  · simp [cubeRootWell_one, cubeRootWell_zero]
    linear_combination (1 / 4 : ℝ) * sq_sqrt_three
  · exact absurd rfl hij
  · simp [cubeRootWell_one, cubeRootWell_two]
    linear_combination sq_sqrt_three
  · simp [cubeRootWell_two, cubeRootWell_zero]
    linear_combination (1 / 4 : ℝ) * sq_sqrt_three
  · simp [cubeRootWell_two, cubeRootWell_one]
    linear_combination sq_sqrt_three
  · exact absurd rfl hij

/-- The three cube-root wells are pairwise distinct. -/
theorem cubeRootWell_injective : Function.Injective cubeRootWell := by
  intro i j h
  by_contra hij
  have hdist := cubeRootWell_dist_sq hij
  rw [h, sub_self, norm_zero] at hdist
  norm_num at hdist

/-- Nonnegativity of the symmetric triple-well potential $W_3(x) \ge 0$ when $C_\alpha \ge 0$. -/
theorem tripleWellPotential_nonneg {cAlpha : ℝ} (hc : 0 ≤ cAlpha)
    (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ tripleWellPotential cAlpha x := by
  rw [tripleWellPotential_def]
  exact mul_nonneg hc (Finset.prod_nonneg fun i _ ↦ sq_nonneg _)

/-- When $C_\alpha > 0$, $W_3(x) = 0$ if and only if $x$ equals one of the three wells
$\alpha_i$. -/
theorem tripleWellPotential_eq_zero_iff {cAlpha : ℝ} (hc : 0 < cAlpha)
    (x : EuclideanSpace ℝ (Fin 2)) :
    tripleWellPotential cAlpha x = 0 ↔ ∃ i : Fin 3, x = cubeRootWell i := by
  rw [tripleWellPotential_def, mul_eq_zero, Finset.prod_eq_zero_iff]
  simp [hc.ne', sub_eq_zero]

/-- Rotation by $2\pi / 3$ cyclically permutes the cube-root wells $\alpha_0, \alpha_1, \alpha_2$.
-/
theorem rot120_cubeRootWell (i : Fin 3) :
    rot120 (cubeRootWell i) = cubeRootWell (i + 1) := by
  fin_cases i <;> ext k <;> fin_cases k <;>
    simp [cubeRootWell_zero, cubeRootWell_one, cubeRootWell_two,
      rot120_apply_zero, rot120_apply_one]
  · ring
  · linear_combination -(1 / 4 : ℝ) * sq_sqrt_three
  · ring
  · linear_combination (1 / 4 : ℝ) * sq_sqrt_three
  · ring

/-- Rotation by $2\pi / 3$ preserves squared Euclidean norm on $\mathbb{R}^2$. -/
theorem rot120_norm_sq (v : EuclideanSpace ℝ (Fin 2)) : ‖rot120 v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [euclidean_fin2_norm_sq, euclidean_fin2_norm_sq, rot120_apply_zero, rot120_apply_one]
  linear_combination ((1 / 4 : ℝ) * (v 0 ^ 2 + v 1 ^ 2)) * sq_sqrt_three

/-- The triple-well potential is invariant under rotation by $2\pi / 3$. -/
theorem tripleWellPotential_rot120 (cAlpha : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    tripleWellPotential cAlpha (rot120 x) = tripleWellPotential cAlpha x := by
  have hterm : ∀ i : Fin 3,
      ‖rot120 x - cubeRootWell (i + 1)‖ ^ 2 = ‖x - cubeRootWell i‖ ^ 2 := by
    intro i
    rw [← rot120_cubeRootWell i, ← map_sub, rot120_norm_sq]
  rw [tripleWellPotential_def, tripleWellPotential_def, Fin.prod_univ_three, Fin.prod_univ_three]
  have h0 := hterm 0
  have h1 := hterm 1
  have h2 := hterm 2
  change cAlpha * (‖rot120 x - cubeRootWell 0‖ ^ 2 * ‖rot120 x - cubeRootWell 1‖ ^ 2 *
      ‖rot120 x - cubeRootWell 2‖ ^ 2) =
    cAlpha * (‖x - cubeRootWell 0‖ ^ 2 * ‖x - cubeRootWell 1‖ ^ 2 *
      ‖x - cubeRootWell 2‖ ^ 2)
  rw [← h0, ← h1, ← h2]
  simp only [Fin.reduceAdd]
  ring

/-- Reflection across the horizontal axis swaps $\alpha_1$ and $\alpha_2$ and fixes $\alpha_0$. -/
theorem reflectX_cubeRootWell :
    reflectX (cubeRootWell 0) = cubeRootWell 0 ∧
      reflectX (cubeRootWell 1) = cubeRootWell 2 ∧
      reflectX (cubeRootWell 2) = cubeRootWell 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext k <;> fin_cases k <;>
    simp [cubeRootWell_zero, cubeRootWell_one, cubeRootWell_two,
      reflectX_apply_zero, reflectX_apply_one] <;> ring

/-- Reflection across the horizontal axis preserves squared Euclidean norm on $\mathbb{R}^2$. -/
theorem reflectX_norm_sq (v : EuclideanSpace ℝ (Fin 2)) : ‖reflectX v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [euclidean_fin2_norm_sq, euclidean_fin2_norm_sq, reflectX_apply_zero, reflectX_apply_one]
  ring

/-- The triple-well potential is invariant under reflection across the horizontal axis. -/
theorem tripleWellPotential_reflectX (cAlpha : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    tripleWellPotential cAlpha (reflectX x) = tripleWellPotential cAlpha x := by
  obtain ⟨h0, h1, h2⟩ := reflectX_cubeRootWell
  have ht0 : ‖reflectX x - cubeRootWell 0‖ ^ 2 = ‖x - cubeRootWell 0‖ ^ 2 := by
    calc
      ‖reflectX x - cubeRootWell 0‖ ^ 2 = ‖reflectX x - reflectX (cubeRootWell 0)‖ ^ 2 := by
        rw [h0]
      _ = ‖x - cubeRootWell 0‖ ^ 2 := by rw [← map_sub, reflectX_norm_sq]
  have ht1 : ‖reflectX x - cubeRootWell 2‖ ^ 2 = ‖x - cubeRootWell 1‖ ^ 2 := by
    calc
      ‖reflectX x - cubeRootWell 2‖ ^ 2 = ‖reflectX x - reflectX (cubeRootWell 1)‖ ^ 2 := by
        rw [h1]
      _ = ‖x - cubeRootWell 1‖ ^ 2 := by rw [← map_sub, reflectX_norm_sq]
  have ht2 : ‖reflectX x - cubeRootWell 1‖ ^ 2 = ‖x - cubeRootWell 2‖ ^ 2 := by
    calc
      ‖reflectX x - cubeRootWell 1‖ ^ 2 = ‖reflectX x - reflectX (cubeRootWell 2)‖ ^ 2 := by
        rw [h2]
      _ = ‖x - cubeRootWell 2‖ ^ 2 := by rw [← map_sub, reflectX_norm_sq]
  rw [tripleWellPotential_def, tripleWellPotential_def, Fin.prod_univ_three, Fin.prod_univ_three,
    ht0, ht1, ht2]
  ring

/-! ### Four-Phase Regular Tetrahedral Potential (Section 9) -/

private lemma sq_sqrt_two : Real.sqrt 2 ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

/-- Each regular tetrahedral vertex $\beta_i \in \mathbb{R}^3$ satisfies $\|\beta_i\|^2 = 3/2$. -/
theorem tetrahedralWell_norm_sq (i : Fin 4) : ‖tetrahedralWell i‖ ^ 2 = 3 / 2 := by
  fin_cases i <;> rw [euclidean_fin3_norm_sq]
  · simp [tetrahedralWell_zero]
    ring_nf
    simp only [inv_pow, sq_sqrt_three, sq_sqrt_two]
    norm_num
  · simp [tetrahedralWell_one]
    ring_nf
    simp only [inv_pow, sq_sqrt_three, sq_sqrt_two]
    norm_num
  · simp [tetrahedralWell_two]
    ring_nf
    simp only [inv_pow, sq_sqrt_three, sq_sqrt_two]
    norm_num
  · simp [tetrahedralWell_three]
    ring_nf
    simp only [inv_pow, sq_sqrt_three, sq_sqrt_two]
    norm_num

/-- Distinct regular tetrahedral vertices satisfy $\|\beta_i - \beta_j\|^2 = 4$. -/
theorem tetrahedralWell_dist_sq {i j : Fin 4} (hij : i ≠ j) :
    ‖tetrahedralWell i - tetrahedralWell j‖ ^ 2 = 4 := by
  rw [euclidean_fin3_norm_sq]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp [tetrahedralWell_zero, tetrahedralWell_one]
    ring_nf; simp only [inv_pow, sq_sqrt_three]; norm_num
  · simp [tetrahedralWell_zero, tetrahedralWell_two]
    ring_nf; simp only [inv_pow, sq_sqrt_three]; norm_num
  · simp [tetrahedralWell_zero, tetrahedralWell_three]
    ring_nf; simp only [inv_pow, sq_sqrt_three, sq_sqrt_two]; norm_num
  · simp [tetrahedralWell_one, tetrahedralWell_zero]
    ring_nf; simp only [inv_pow, sq_sqrt_three]; norm_num
  · exact absurd rfl hij
  · simp [tetrahedralWell_one, tetrahedralWell_two]; norm_num
  · simp [tetrahedralWell_one, tetrahedralWell_three]
    ring_nf; simp only [inv_pow, sq_sqrt_three, sq_sqrt_two]; norm_num
  · simp [tetrahedralWell_two, tetrahedralWell_zero]
    ring_nf; simp only [inv_pow, sq_sqrt_three]; norm_num
  · simp [tetrahedralWell_two, tetrahedralWell_one]; norm_num
  · exact absurd rfl hij
  · simp [tetrahedralWell_two, tetrahedralWell_three]
    ring_nf; simp only [inv_pow, sq_sqrt_three, sq_sqrt_two]; norm_num
  · simp [tetrahedralWell_three, tetrahedralWell_zero]
    ring_nf; simp only [inv_pow, sq_sqrt_three, sq_sqrt_two]; norm_num
  · simp [tetrahedralWell_three, tetrahedralWell_one]
    ring_nf; simp only [inv_pow, sq_sqrt_three, sq_sqrt_two]; norm_num
  · simp [tetrahedralWell_three, tetrahedralWell_two]
    ring_nf; simp only [inv_pow, sq_sqrt_three, sq_sqrt_two]; norm_num
  · exact absurd rfl hij

/-- The four regular tetrahedral wells are pairwise distinct. -/
theorem tetrahedralWell_injective : Function.Injective tetrahedralWell := by
  intro i j h
  by_contra hij
  have hdist := tetrahedralWell_dist_sq hij
  rw [h, sub_self, norm_zero] at hdist
  norm_num at hdist

/-- Nonnegativity of the four-phase potential $W_4(x) \ge 0$ when $C_\beta \ge 0$. -/
theorem fourPhasePotential_nonneg {cBeta : ℝ} (hc : 0 ≤ cBeta)
    (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ fourPhasePotential cBeta x := by
  rw [fourPhasePotential_def]
  exact mul_nonneg hc (Finset.prod_nonneg fun i _ ↦ sq_nonneg _)

/-- When $C_\beta > 0$, $W_4(x) = 0$ if and only if $x$ equals one of the four wells $\beta_i$. -/
theorem fourPhasePotential_eq_zero_iff {cBeta : ℝ} (hc : 0 < cBeta)
    (x : EuclideanSpace ℝ (Fin 3)) :
    fourPhasePotential cBeta x = 0 ↔ ∃ i : Fin 4, x = tetrahedralWell i := by
  rw [fourPhasePotential_def, mul_eq_zero, Finset.prod_eq_zero_iff]
  simp [hc.ne', sub_eq_zero]

private lemma tetrahedralWell_inner {i j : Fin 4} :
    inner ℝ (tetrahedralWell i) (tetrahedralWell j) = if i = j then 3 / 2 else -(1 / 2) := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [real_inner_self_eq_norm_sq, tetrahedralWell_norm_sq]
  · simp only [hij, ↓reduceIte]
    have hnorm := tetrahedralWell_dist_sq hij
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, tetrahedralWell_norm_sq,
      tetrahedralWell_norm_sq, real_inner_comm (tetrahedralWell i) (tetrahedralWell j)] at hnorm
    linarith

private noncomputable def tetReflectDiff {i j : Fin 4} (hij : i ≠ j) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let u : EuclideanSpace ℝ (Fin 3) := tetrahedralWell i - tetrahedralWell j
  have hu2 : inner ℝ u u = 4 := by
    rw [real_inner_self_eq_norm_sq]
    exact tetrahedralWell_dist_sq hij
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun v ↦ v - (inner ℝ u v / 2) • u
      map_add' := fun x y ↦ by rw [inner_add_right, add_div, add_smul]; abel
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, smul_sub]
        rw [real_inner_smul_right, mul_div_assoc, ← smul_smul] }
  have hinv : ∀ v, L (L v) = v := fun v ↦ by
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [inner_sub_right, real_inner_smul_right, hu2, ← sub_add_eq_sub_sub, ← add_smul]
    have hz : inner ℝ u v / 2 + (inner ℝ u v - inner ℝ u v / 2 * 4) / 2 = 0 := by ring
    rw [hz, zero_smul, sub_zero]
  let E : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { L with
      invFun := L
      left_inv := hinv
      right_inv := hinv }
  { E with
    norm_map' := fun v ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      change inner ℝ (v - (inner ℝ u v / 2) • u) (v - (inner ℝ u v / 2) • u) = inner ℝ v v
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hu2,
        real_inner_comm v u]
      ring }

private lemma tetReflectDiff_well {i j : Fin 4} (hij : i ≠ j) (k : Fin 4) :
    tetReflectDiff hij (tetrahedralWell k) = tetrahedralWell (Equiv.swap i j k) := by
  change tetrahedralWell k -
      (inner ℝ (tetrahedralWell i - tetrahedralWell j) (tetrahedralWell k) / 2) •
        (tetrahedralWell i - tetrahedralWell j) =
    tetrahedralWell (Equiv.swap i j k)
  rw [inner_sub_left, tetrahedralWell_inner, tetrahedralWell_inner]
  by_cases hki : k = i
  · subst hki
    have hjk : j ≠ k := hij.symm
    simp [hjk, Equiv.swap_apply_left]
    norm_num
  · by_cases hkj : k = j
    · subst hkj
      simp [hij, Equiv.swap_apply_right]
      norm_num
    · have hswap : Equiv.swap i j k = k := Equiv.swap_apply_of_ne_of_ne hki hkj
      have hne1 : i ≠ k := fun h ↦ hki h.symm
      have hne2 : j ≠ k := fun h ↦ hkj h.symm
      simp [hne1, hne2, hswap]

/-- Every permutation $\sigma \in S_4$ of the four regular tetrahedral wells is realized by a
linear isometry of $\mathbb{R}^3$. -/
theorem tetrahedralWell_perm_isometry (σ : Equiv.Perm (Fin 4)) :
    ∃ T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      ∀ i : Fin 4, T (tetrahedralWell i) = tetrahedralWell (σ i) := by
  have hprod : ∀ l : List (Equiv.Perm (Fin 4)), (∀ g ∈ l, g.IsSwap) →
      ∃ T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
        ∀ i : Fin 4, T (tetrahedralWell i) = tetrahedralWell (l.prod i) := by
    intro l hl
    induction l with
    | nil =>
      exact ⟨LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)), fun i ↦ rfl⟩
    | cons g gs ih =>
      obtain ⟨Tg, hg_swap⟩ := hl g (List.mem_cons_self)
      rcases hl g List.mem_cons_self with ⟨a, b, hab, rfl⟩
      obtain ⟨Tgs, hgs⟩ := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
      refine ⟨Tgs.trans (tetReflectDiff hab), fun i ↦ ?_⟩
      simp only [LinearIsometryEquiv.trans_apply, List.prod_cons, Equiv.Perm.mul_apply]
      rw [hgs i, tetReflectDiff_well hab (gs.prod i)]
  have hs := Equiv.Perm.swapFactors σ
  obtain ⟨T, hT⟩ := hprod hs.1 hs.2.2
  refine ⟨T, fun i ↦ ?_⟩
  rw [hT i, hs.2.1]

/-- Full $S_4$ tetrahedral symmetry of the four-phase potential (`9-generalization.tex`, line 72):
every permutation $\sigma \in S_4$ of the four wells is induced by a Euclidean isometry $T$
preserving `fourPhasePotential cBeta`. -/
theorem fourPhasePotential_perm (cBeta : ℝ) (σ : Equiv.Perm (Fin 4)) :
    ∃ T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ i : Fin 4, T (tetrahedralWell i) = tetrahedralWell (σ i)) ∧
        ∀ x : EuclideanSpace ℝ (Fin 3),
          fourPhasePotential cBeta (T x) = fourPhasePotential cBeta x := by
  obtain ⟨T, hT⟩ := tetrahedralWell_perm_isometry σ
  refine ⟨T, hT, fun x ↦ ?_⟩
  rw [fourPhasePotential_def, fourPhasePotential_def]
  congr 1
  have hterm : ∀ i : Fin 4, ‖T x - tetrahedralWell (σ i)‖ ^ 2 = ‖x - tetrahedralWell i‖ ^ 2 := by
    intro i
    rw [← hT i, ← map_sub, T.norm_map]
  calc
    ∏ j : Fin 4, ‖T x - tetrahedralWell j‖ ^ 2
      = ∏ i : Fin 4, ‖T x - tetrahedralWell (σ i)‖ ^ 2 :=
          (Equiv.prod_comp σ (fun j ↦ ‖T x - tetrahedralWell j‖ ^ 2)).symm
    _ = ∏ i : Fin 4, ‖x - tetrahedralWell i‖ ^ 2 :=
          Finset.prod_congr rfl fun i _ ↦ hterm i

/-! ### Gram Matrix and Jacobian Determinant (Sections 4, 5, 9) -/

/-- The $2 \times 2$ Gram matrix $G^\top G$ of a spatial gradient matrix $G \in
\mathbb{R}^{d \times 2}$. -/
theorem gramMatrix_posSemidef {d : ℕ} (G : Matrix (Fin d) (Fin 2) ℝ) :
    (gramMatrix G).PosSemidef := by
  rw [gramMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self G

/-- The $2 \times 2$ Gram matrix $G^\top G$ is Hermitian (symmetric). -/
theorem gramMatrix_isHermitian {d : ℕ} (G : Matrix (Fin d) (Fin 2) ℝ) :
    (gramMatrix G).IsHermitian :=
  (gramMatrix_posSemidef G).isHermitian

/-- Nonnegativity $\det(G^\top G) \ge 0$ of the Gram determinant. -/
theorem gramMatrix_det_nonneg {d : ℕ} (G : Matrix (Fin d) (Fin 2) ℝ) :
    0 ≤ (gramMatrix G).det :=
  (gramMatrix_posSemidef G).det_nonneg

/-- Nonnegativity $J_u \ge 0$ of the Jacobian junction detector. -/
theorem jacobianDet_nonneg {d : ℕ} (G : Matrix (Fin d) (Fin 2) ℝ) :
    0 ≤ jacobianDet G := by
  rw [jacobianDet_def]
  exact Real.sqrt_nonneg _

/-- If both columns of $G \in \mathbb{R}^{d \times 2}$ are scalar multiples of a common vector
$v \in \mathbb{R}^d$, then the Jacobian determinant $J_u$ vanishes. -/
theorem jacobianDet_eq_zero_of_col_proportional {d : ℕ} (G : Matrix (Fin d) (Fin 2) ℝ)
    (v : Fin d → ℝ) (c₀ c₁ : ℝ)
    (hcol : ∀ i : Fin d, G i 0 = c₀ * v i ∧ G i 1 = c₁ * v i) :
    jacobianDet G = 0 := by
  have hgram : ∀ a b : Fin 2,
      gramMatrix G a b = (if a = 0 then c₀ else c₁) * (if b = 0 then c₀ else c₁) *
        ∑ i : Fin d, v i ^ 2 := by
    intro a b
    rw [gramMatrix_def, Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero] <;>
      rw [Finset.mul_sum] <;>
      refine Finset.sum_congr rfl fun i _ ↦ ?_
    · rw [(hcol i).1]; ring
    · rw [(hcol i).1, (hcol i).2]; ring
    · rw [(hcol i).1, (hcol i).2]; ring
    · rw [(hcol i).2]; ring
  have hdet : (gramMatrix G).det = 0 := by
    rw [Matrix.det_fin_two, hgram 0 0, hgram 1 1, hgram 0 1, hgram 1 0]
    simp only [↓reduceIte, one_ne_zero]
    ring
  rw [jacobianDet_def, hdet, Real.sqrt_zero]

/-- If the two columns of $G \in \mathbb{R}^{d \times 2}$ are linearly dependent, then
`jacobianDet G = 0`. -/
theorem jacobianDet_eq_zero_of_col_dep {d : ℕ} (G : Matrix (Fin d) (Fin 2) ℝ)
    (hdep : ¬ LinearIndependent ℝ (fun j : Fin 2 ↦ fun i : Fin d ↦ G i j)) :
    jacobianDet G = 0 := by
  rw [linearIndependent_fin2, not_and_or, not_ne_iff, not_forall] at hdep
  simp only [not_not] at hdep
  rcases hdep with hcol1 | ⟨a, ha⟩
  · refine jacobianDet_eq_zero_of_col_proportional G (fun i ↦ G i 0) 1 0 fun i ↦ ?_
    exact ⟨by ring, by simp [congr_fun hcol1 i]⟩
  · refine jacobianDet_eq_zero_of_col_proportional G (fun i ↦ G i 1) a 1 fun i ↦ ?_
    have hi := congr_fun ha i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    exact ⟨hi.symm, by ring⟩

/-- Along a one-dimensional diffuse interface where $G = v \otimes \nu$ has rank at most $1$,
the Jacobian detector vanishes identically. -/
theorem jacobianDet_rankOne_eq_zero {d : ℕ} (v : Fin d → ℝ) (ν : Fin 2 → ℝ) :
    jacobianDet (Matrix.of fun i : Fin d ↦ fun j : Fin 2 ↦ v i * ν j) = 0 := by
  refine jacobianDet_eq_zero_of_col_proportional _ v (ν 0) (ν 1) fun i ↦ ?_
  simp only [Matrix.of_apply]
  exact ⟨mul_comm _ _, mul_comm _ _⟩

/-- For square $2 \times 2$ gradient matrices ($N = 3$ phases), $J_u = |\det G|$. -/
theorem jacobianDet_fin_two (G : Matrix (Fin 2) (Fin 2) ℝ) :
    jacobianDet G = |G.det| := by
  rw [jacobianDet_def, gramMatrix_def, Matrix.det_mul, Matrix.det_transpose, ← sq,
    Real.sqrt_sq_eq_abs]

/-! ### Woodbury Identity and Positive Definiteness of $M(\nabla u)$ (Sections 4, 7, 8, 9) -/

/-- For every $G \in \mathbb{R}^{d \times 2}$, $G^\top G + I_2$ is positive definite. -/
theorem gramMatrix_add_one_posDef {d : ℕ} (G : Matrix (Fin d) (Fin 2) ℝ) :
    (gramMatrix G + (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add (gramMatrix_posSemidef G) Matrix.PosDef.one

/-- For every $G \in \mathbb{R}^{d \times 2}$, $(G^\top G + I_2)^2$ is positive definite. -/
theorem gramMatrix_add_one_sq_posDef {d : ℕ} (G : Matrix (Fin d) (Fin 2) ℝ) :
    ((gramMatrix G + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2).PosDef := by
  have hA := gramMatrix_add_one_posDef G
  have hH : (gramMatrix G + (1 : Matrix (Fin 2) (Fin 2) ℝ))ᴴ =
      gramMatrix G + (1 : Matrix (Fin 2) (Fin 2) ℝ) := hA.isHermitian.eq
  have hconj := Matrix.PosDef.conjTranspose_mul_self (gramMatrix G + (1 : Matrix (Fin 2) (Fin 2) ℝ))
    hA.mulVec_injective
  rwa [hH, ← sq] at hconj

/-- For $A_W, \varepsilon, m_{TJ} > 0$, the inner $2 \times 2$ mobility kernel
$\varepsilon m_{TJ} (G^\top G + I_2)^2 + \frac{J_u}{A_W} G^\top G$ is positive definite. -/
theorem mobilityKernel_posDef {d : ℕ} {A_W eps m_TJ : ℝ}
    (hA : 0 < A_W) (heps : 0 < eps) (hm : 0 < m_TJ) (G : Matrix (Fin d) (Fin 2) ℝ) :
    (mobilityKernel A_W eps m_TJ G).PosDef := by
  rw [mobilityKernel_def]
  refine ((gramMatrix_add_one_sq_posDef G).smul (mul_pos heps hm)).add_posSemidef ?_
  exact (gramMatrix_posSemidef G).smul (div_nonneg (jacobianDet_nonneg G) hA.le)

/-- Invertibility of the $2 \times 2$ mobility kernel for $A_W, \varepsilon, m_{TJ} > 0$. -/
theorem isUnit_mobilityKernel {d : ℕ} {A_W eps m_TJ : ℝ}
    (hA : 0 < A_W) (heps : 0 < eps) (hm : 0 < m_TJ) (G : Matrix (Fin d) (Fin 2) ℝ) :
    IsUnit (mobilityKernel A_W eps m_TJ G) :=
  (mobilityKernel_posDef hA heps hm G).isUnit

/-- The Woodbury inverse mobility matrix $M(\nabla u)^{-1}$ is positive definite for all
$d \ge 0$ and $A_W, \varepsilon, m_{TJ} > 0$. -/
theorem invMobilityMatrix_posDef {d : ℕ} {A_W eps m_TJ : ℝ}
    (hA : 0 < A_W) (heps : 0 < eps) (hm : 0 < m_TJ) (G : Matrix (Fin d) (Fin 2) ℝ) :
    (invMobilityMatrix A_W eps m_TJ G).PosDef := by
  rw [invMobilityMatrix_def]
  have hSinv : (((gramMatrix G + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹).PosSemidef :=
    (gramMatrix_add_one_sq_posDef G).inv.posSemidef
  have hconj :
      (G * ((gramMatrix G + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ * Gᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSinv.mul_mul_conjTranspose_same G
  have hc : 0 ≤ jacobianDet G / (eps * m_TJ * A_W) :=
    div_nonneg (jacobianDet_nonneg G) (mul_pos (mul_pos heps hm) hA).le
  exact Matrix.PosDef.one.add_posSemidef (hconj.smul hc)

/-- Symmetry (Hermitian property) of the Woodbury inverse mobility matrix $M(\nabla u)^{-1}$. -/
theorem invMobilityMatrix_isHermitian {d : ℕ} {A_W eps m_TJ : ℝ}
    (hA : 0 < A_W) (heps : 0 < eps) (hm : 0 < m_TJ) (G : Matrix (Fin d) (Fin 2) ℝ) :
    (invMobilityMatrix A_W eps m_TJ G).IsHermitian :=
  (invMobilityMatrix_posDef hA heps hm G).isHermitian

/-- Spectral lower bound $\langle M(\nabla u)^{-1} v, v \rangle \ge \|v\|^2$ showing all
eigenvalues of $M(\nabla u)^{-1}$ are bounded below by $1$. -/
theorem invMobilityMatrix_quad_ge_normSq {d : ℕ} {A_W eps m_TJ : ℝ}
    (hA : 0 < A_W) (heps : 0 < eps) (hm : 0 < m_TJ)
    (G : Matrix (Fin d) (Fin 2) ℝ) (v : Fin d → ℝ) :
    ∑ a : Fin d, v a ^ 2 ≤
      ∑ a : Fin d, ∑ b : Fin d, v a * invMobilityMatrix A_W eps m_TJ G a b * v b := by
  have hSinv : (((gramMatrix G + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹).PosSemidef :=
    (gramMatrix_add_one_sq_posDef G).inv.posSemidef
  have hconj :
      (G * ((gramMatrix G + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ * Gᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSinv.mul_mul_conjTranspose_same G
  have hc : 0 ≤ jacobianDet G / (eps * m_TJ * A_W) :=
    div_nonneg (jacobianDet_nonneg G) (mul_pos (mul_pos heps hm) hA).le
  have hquad := (hconj.smul hc).dotProduct_mulVec_nonneg v
  simp only [star_trivial, dotProduct, Matrix.mulVec] at hquad
  have hsum :
      ∑ a : Fin d, ∑ b : Fin d, v a * invMobilityMatrix A_W eps m_TJ G a b * v b =
        (∑ a : Fin d, v a ^ 2) +
          ∑ a : Fin d, v a *
            ∑ b : Fin d,
              ((jacobianDet G / (eps * m_TJ * A_W)) •
                (G * ((gramMatrix G + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ * Gᵀ)) a b *
                v b := by
    rw [invMobilityMatrix_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, add_mul,
      Finset.sum_add_distrib]
    congr 1
    · simp [Matrix.one_apply, sq]
    · simp only [Finset.mul_sum, mul_assoc]
  linarith

/-- Exact matrix inverse identification $(M(\nabla u)^{-1})^{-1} = M(\nabla u)$, proved directly
via the Woodbury matrix inversion theorem (`PaperLib.LinearAlgebra.Matrix.Woodbury`). -/
theorem invMobilityMatrix_inv {d : ℕ} {A_W eps m_TJ : ℝ}
    (hA : 0 < A_W) (heps : 0 < eps) (hm : 0 < m_TJ) (G : Matrix (Fin d) (Fin 2) ℝ) :
    (invMobilityMatrix A_W eps m_TJ G)⁻¹ = mobilityMatrix A_W eps m_TJ G := by
  by_cases hJ : jacobianDet G = 0
  · rw [invMobilityMatrix_def, mobilityMatrix_def, hJ]
    simp
  have hJpos : 0 < jacobianDet G := lt_of_le_of_ne (jacobianDet_nonneg G) (Ne.symm hJ)
  set S : Matrix (Fin 2) (Fin 2) ℝ := (gramMatrix G + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2
  have hS : S.PosDef := gramMatrix_add_one_sq_posDef G
  have hc_pos : 0 < jacobianDet G / (eps * m_TJ * A_W) :=
    div_pos hJpos (mul_pos (mul_pos heps hm) hA)
  set Q : Matrix (Fin 2) (Fin 2) ℝ := (jacobianDet G / (eps * m_TJ * A_W)) • S⁻¹
  have hQ : Q.PosDef := hS.inv.smul hc_pos
  have hW := (Matrix.PosDef.one (n := Fin d) (R := ℝ)).woodbury_inv_eq_sub' hQ G
  have hInvEq :
      invMobilityMatrix A_W eps m_TJ G =
        (1 : Matrix (Fin d) (Fin d) ℝ) + G * Q * Gᴴ := by
    rw [invMobilityMatrix_def]
    simp only [Q, S, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_smul, Matrix.smul_mul]
  have hQinv : Q⁻¹ = ((eps * m_TJ * A_W) / jacobianDet G) • S := by
    refine Matrix.inv_eq_right_inv ?_
    have hSunit : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul S hSunit]
    have hc : (jacobianDet G / (eps * m_TJ * A_W)) * (eps * m_TJ * A_W / jacobianDet G) = 1 := by
      field_simp [hJ, hA.ne', heps.ne', hm.ne']
    rw [hc, one_smul]
  have hCapEq :
      (Q⁻¹ + Gᴴ * (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ * G)⁻¹ =
        (jacobianDet G / A_W) • (mobilityKernel A_W eps m_TJ G)⁻¹ := by
    have hK : mobilityKernel A_W eps m_TJ G = (jacobianDet G / A_W) • (Q⁻¹ + Gᵀ * G) := by
      rw [mobilityKernel_def, hQinv, gramMatrix_def, smul_add, smul_smul]
      have hcoef : (jacobianDet G / A_W) * (eps * m_TJ * A_W / jacobianDet G) = eps * m_TJ := by
        field_simp [hJ, hA.ne']
      rw [hcoef]
      rfl
    have hCapSimpl : Q⁻¹ + Gᴴ * (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ * G = Q⁻¹ + Gᵀ * G := by
      simp [inv_one, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hPos : (Q⁻¹ + Gᵀ * G).PosDef :=
      hQ.inv.add_posSemidef (by simpa [gramMatrix_def] using gramMatrix_posSemidef G)
    have hUnit : IsUnit (Q⁻¹ + Gᵀ * G).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hPos.isUnit
    have hKeq : (mobilityKernel A_W eps m_TJ G)⁻¹ =
        (A_W / jacobianDet G) • (Q⁻¹ + Gᵀ * G)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hK, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.mul_nonsing_inv _ hUnit]
      have hc : (jacobianDet G / A_W) * (A_W / jacobianDet G) = 1 := by
        field_simp [hJ, hA.ne']
      rw [hc, one_smul]
    rw [hCapSimpl, hKeq, smul_smul]
    have hc : (jacobianDet G / A_W) * (A_W / jacobianDet G) = 1 := by
      field_simp [hJ, hA.ne']
    rw [hc, one_smul]
  rw [hInvEq, hW, hCapEq, mobilityMatrix_def]
  simp [inv_one, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_smul, Matrix.smul_mul]

/-- Right Woodbury matrix inverse identity $M(\nabla u) M(\nabla u)^{-1} = I_d$ for all
$d \ge 0$ and $A_W, \varepsilon, m_{TJ} > 0$. -/
theorem mobilityMatrix_mul_invMobilityMatrix {d : ℕ} {A_W eps m_TJ : ℝ}
    (hA : 0 < A_W) (heps : 0 < eps) (hm : 0 < m_TJ) (G : Matrix (Fin d) (Fin 2) ℝ) :
    mobilityMatrix A_W eps m_TJ G * invMobilityMatrix A_W eps m_TJ G = 1 := by
  rw [← invMobilityMatrix_inv hA heps hm G]
  exact Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (invMobilityMatrix_posDef hA heps hm G).isUnit)

/-- Left Woodbury matrix inverse identity $M(\nabla u)^{-1} M(\nabla u) = I_d$ for all
$d \ge 0$ and $A_W, \varepsilon, m_{TJ} > 0$. -/
theorem invMobilityMatrix_mul_mobilityMatrix {d : ℕ} {A_W eps m_TJ : ℝ}
    (hA : 0 < A_W) (heps : 0 < eps) (hm : 0 < m_TJ) (G : Matrix (Fin d) (Fin 2) ℝ) :
    invMobilityMatrix A_W eps m_TJ G * mobilityMatrix A_W eps m_TJ G = 1 := by
  rw [← invMobilityMatrix_inv hA heps hm G]
  exact Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (invMobilityMatrix_posDef hA heps hm G).isUnit)

/-- Positive definiteness of the matrix-valued mobility $M(\nabla u)$ for all $N = d + 1 \ge 3$
phases and $A_W, \varepsilon, m_{TJ} > 0$. -/
theorem mobilityMatrix_posDef {d : ℕ} {A_W eps m_TJ : ℝ}
    (hA : 0 < A_W) (heps : 0 < eps) (hm : 0 < m_TJ) (G : Matrix (Fin d) (Fin 2) ℝ) :
    (mobilityMatrix A_W eps m_TJ G).PosDef := by
  rw [← invMobilityMatrix_inv hA heps hm G]
  exact (invMobilityMatrix_posDef hA heps hm G).inv

/-- Symmetry (Hermitian property) of the matrix-valued mobility $M(\nabla u)$. -/
theorem mobilityMatrix_isHermitian {d : ℕ} {A_W eps m_TJ : ℝ}
    (hA : 0 < A_W) (heps : 0 < eps) (hm : 0 < m_TJ) (G : Matrix (Fin d) (Fin 2) ℝ) :
    (mobilityMatrix A_W eps m_TJ G).IsHermitian :=
  (mobilityMatrix_posDef hA heps hm G).isHermitian

/-- Nonnegativity $0 \le \langle M(\nabla u) v, v \rangle$ of the mobility quadratic form. -/
theorem mobilityMatrix_quad_nonneg {d : ℕ} {A_W eps m_TJ : ℝ}
    (hA : 0 < A_W) (heps : 0 < eps) (hm : 0 < m_TJ)
    (G : Matrix (Fin d) (Fin 2) ℝ) (v : Fin d → ℝ) :
    0 ≤ ∑ a : Fin d, ∑ b : Fin d, v a * mobilityMatrix A_W eps m_TJ G a b * v b := by
  have hquad := (mobilityMatrix_posDef hA heps hm G).posSemidef.dotProduct_mulVec_nonneg v
  simp only [star_trivial, dotProduct, Matrix.mulVec] at hquad
  simpa only [Finset.mul_sum, mul_assoc] using hquad

/-- Upper quadratic bound $\langle M(\nabla u) v, v \rangle \le \|v\|^2$ showing all
eigenvalues of $M(\nabla u)$ lie in $(0, 1]$. -/
theorem mobilityMatrix_quad_le_normSq {d : ℕ} {A_W eps m_TJ : ℝ}
    (hA : 0 < A_W) (heps : 0 < eps) (hm : 0 < m_TJ)
    (G : Matrix (Fin d) (Fin 2) ℝ) (v : Fin d → ℝ) :
    ∑ a : Fin d, ∑ b : Fin d, v a * mobilityMatrix A_W eps m_TJ G a b * v b ≤
      ∑ a : Fin d, v a ^ 2 := by
  have hKinv : ((mobilityKernel A_W eps m_TJ G)⁻¹).PosSemidef :=
    (mobilityKernel_posDef hA heps hm G).inv.posSemidef
  have hconj : (G * (mobilityKernel A_W eps m_TJ G)⁻¹ * Gᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hKinv.mul_mul_conjTranspose_same G
  have hc : 0 ≤ jacobianDet G / A_W :=
    div_nonneg (jacobianDet_nonneg G) hA.le
  have hquad := (hconj.smul hc).dotProduct_mulVec_nonneg v
  simp only [star_trivial, dotProduct, Matrix.mulVec] at hquad
  have hsum :
      ∑ a : Fin d, ∑ b : Fin d, v a * mobilityMatrix A_W eps m_TJ G a b * v b =
        (∑ a : Fin d, v a ^ 2) -
          ∑ a : Fin d, v a *
            ∑ b : Fin d,
              ((jacobianDet G / A_W) •
                (G * (mobilityKernel A_W eps m_TJ G)⁻¹ * Gᵀ)) a b * v b := by
    rw [mobilityMatrix_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [Matrix.sub_apply, Matrix.one_apply, sq, mul_sub, sub_mul, Finset.mul_sum, mul_assoc]
  linarith

/-! ### Simplified $2 \times 2$ Mobility for $N = 3$ Phases (Section 7 Remark) -/

/-- Positive definiteness of the simplified $2 \times 2$ inverse mobility matrix for $N = 3$
phases ($d = 2$). -/
theorem simplifiedInvMobilityMatrix_posDef {A_W eps m_TJ : ℝ}
    (hA : 0 < A_W) (heps : 0 < eps) (hm : 0 < m_TJ) (G : Matrix (Fin 2) (Fin 2) ℝ) :
    (simplifiedInvMobilityMatrix A_W eps m_TJ G).PosDef := by
  rw [simplifiedInvMobilityMatrix_def]
  have hGGT : (G * Gᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose G
  have hinv : ((G * Gᵀ + (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹).PosSemidef :=
    (Matrix.PosDef.posSemidef_add hGGT Matrix.PosDef.one).inv.posSemidef
  have hc : 0 ≤ jacobianDet G / (A_W * eps * m_TJ) :=
    div_nonneg (jacobianDet_nonneg G) (mul_pos (mul_pos hA heps) hm).le
  exact Matrix.PosDef.one.add_posSemidef (hinv.smul hc)

/-- Symmetry (Hermitian property) of the simplified $2 \times 2$ inverse mobility matrix. -/
theorem simplifiedInvMobilityMatrix_isHermitian {A_W eps m_TJ : ℝ}
    (hA : 0 < A_W) (heps : 0 < eps) (hm : 0 < m_TJ) (G : Matrix (Fin 2) (Fin 2) ℝ) :
    (simplifiedInvMobilityMatrix A_W eps m_TJ G).IsHermitian :=
  (simplifiedInvMobilityMatrix_posDef hA heps hm G).isHermitian

/-- Positive definiteness of the simplified $2 \times 2$ mobility matrix for $N = 3$ phases. -/
theorem simplifiedMobilityMatrix_posDef {A_W eps m_TJ : ℝ}
    (hA : 0 < A_W) (heps : 0 < eps) (hm : 0 < m_TJ) (G : Matrix (Fin 2) (Fin 2) ℝ) :
    (simplifiedMobilityMatrix A_W eps m_TJ G).PosDef := by
  rw [simplifiedMobilityMatrix_def]
  exact (simplifiedInvMobilityMatrix_posDef hA heps hm G).inv

/-- Symmetry (Hermitian property) of the simplified $2 \times 2$ mobility matrix. -/
theorem simplifiedMobilityMatrix_isHermitian {A_W eps m_TJ : ℝ}
    (hA : 0 < A_W) (heps : 0 < eps) (hm : 0 < m_TJ) (G : Matrix (Fin 2) (Fin 2) ℝ) :
    (simplifiedMobilityMatrix A_W eps m_TJ G).IsHermitian :=
  (simplifiedMobilityMatrix_posDef hA heps hm G).isHermitian

/-- Right inverse identity for the simplified $2 \times 2$ mobility matrix. -/
theorem simplifiedMobilityMatrix_mul_inv {A_W eps m_TJ : ℝ}
    (hA : 0 < A_W) (heps : 0 < eps) (hm : 0 < m_TJ) (G : Matrix (Fin 2) (Fin 2) ℝ) :
    simplifiedMobilityMatrix A_W eps m_TJ G * simplifiedInvMobilityMatrix A_W eps m_TJ G = 1 := by
  rw [simplifiedMobilityMatrix_def]
  exact Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (simplifiedInvMobilityMatrix_posDef hA heps hm G).isUnit)

/-- Left inverse identity for the simplified $2 \times 2$ mobility matrix. -/
theorem inv_mul_simplifiedMobilityMatrix {A_W eps m_TJ : ℝ}
    (hA : 0 < A_W) (heps : 0 < eps) (hm : 0 < m_TJ) (G : Matrix (Fin 2) (Fin 2) ℝ) :
    simplifiedInvMobilityMatrix A_W eps m_TJ G * simplifiedMobilityMatrix A_W eps m_TJ G = 1 := by
  rw [simplifiedMobilityMatrix_def]
  exact Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (simplifiedInvMobilityMatrix_posDef hA heps hm G).isUnit)

end Papers.arxiv_2608_00293
