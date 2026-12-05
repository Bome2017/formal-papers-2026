module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Miao, Changjian Xie,
   "Improved Energy Stable Symmetric Gauss-Seidel Projection Method for Micromagnetics
   Simulations", arXiv:2606.28113 (v1), https://arxiv.org/abs/2606.28113.
   Original paper copyright (c) 2026 Yingxi Miao and Changjian Xie, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_28113.BlockMatrixTheory

/-!
# Concrete Projection-Scheme Witnesses and Section 4 Sign Counterexample (`arXiv:2606.28113` §§3–4)

Concrete finite-grid witnesses for the projection schemes and Section 4 block-matrix theory of
Yingxi Miao and Changjian Xie, *Improved Energy Stable Symmetric Gauss-Seidel Projection Method for
Micromagnetics Simulations* (`arXiv:2606.28113v1`):
1. `thm_sgs_matrix_sign_counterexample`: explicit 2-node 1D Neumann grid counterexample refuting the
   printed `D + U` signs in `\eqref{SGS-matrix}` (`sgsBlockLhsPrinted`) while confirming the
   repaired `D - U` matrix (`sgsBlockLhsRepaired`).
2. `sgspm_3d_twoByTwoByTwo_witness`: concrete 8-node 3D `Fin 2 × Fin 2 × Fin 2` SGSPM full-step
   witness with nonzero anisotropy and external field.

## Main declarations

- `Papers.arxiv_2606_28113.thm_sgs_matrix_sign_counterexample`
- `Papers.arxiv_2606_28113.sgspm_3d_twoByTwoByTwo_witness`

## Source correspondence

Corresponds to `draft1_simulation_v1.tex`:
- Section 3.2 (`lines 460–530`): `sgspm_3d_twoByTwoByTwo_witness`.
- Section 4 (, `\eqref{eq-M}`, `\eqref{SGS-matrix}`, `lines 608–721`):
  `thm_sgs_matrix_sign_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` (Section 4, `\eqref{SGS-matrix}`, lines 660–664 and
697–701): `thm_sgs_matrix_sign_counterexample` demonstrates that `sgsBlockLhsPrinted` (`D + U`)
disagrees with the backward coordinate equations (`sgspmBackwardSweep`) while
`sgsBlockLhsRepaired` (`D - U`) holds identically.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2606_28113

/-! ### 1. Section 4 `\eqref{SGS-matrix}` sign-erratum counterexample -/

section SchemeWitnesses

/-- **Counterexample to negated `D + U` signs in the backward SGS matrix**:
on the 1D 2-node Neumann grid `Fin 2` with `h = 1`, `dt = 1`, and unit-norm initial
magnetization `m_n` equal to `(0, 3/5, 4/5)` at node `0` and `(1, 0, 0)` at node `1`, the
backward SGS iterate `m_ss` satisfies the repaired system with `sgsBlockLhsRepaired` (`D - U`),
whereas `sgsBlockLhsPrinted` (`D + U`) fails both the matrix equation and equality with
`D - U`. -/
theorem thm_sgs_matrix_sign_counterexample :
    let L := Matrix.neumannLaplacian1DScaled 2 1
    let dt : ℝ := 1
    let m_n : Fin 3 → Fin 2 → ℝ :=
      ![![0, 1], ![3 / 5, 0], ![4 / 5, 0]]
    let m_star := gspmStep1Exchange L dt m_n
    let m_ss := sgspmBackwardExchange L dt m_n m_star
    let g0s := helmholtzSolve L (1 * dt) (m_star 0 + dt • (0 : Fin 2 → ℝ))
    let g1s := helmholtzSolve L (1 * dt) (m_star 1 + dt • (0 : Fin 2 → ℝ))
    let g2ss := helmholtzSolve L (1 * dt) (m_ss 2 + dt • (0 : Fin 2 → ℝ))
    let g1ss := helmholtzSolve L (1 * dt) (m_ss 1 + dt • (0 : Fin 2 → ℝ))
    let lhsRep := sgsBlockLhsRepaired dt L g0s g1ss g2ss
    let lhsPrt := sgsBlockLhsPrinted dt L g0s g1ss g2ss
    let rhsSGS := sgsBlockRhs dt L g0s g1s g2ss
    (∀ p : Fin 2, vec3Norm (fun i ↦ m_n i p) = 1) ∧
      lhsRep *ᵥ packVec3 m_ss = rhsSGS *ᵥ packVec3 m_star + packVec3 m_n ∧
      lhsPrt *ᵥ packVec3 m_ss ≠ rhsSGS *ᵥ packVec3 m_star + packVec3 m_n ∧
      lhsPrt ≠ lhsRep := by
  intro L dt m_n m_star m_ss g0s g1s g2ss g1ss lhsRep lhsPrt rhsSGS
  have hunit : ∀ p : Fin 2, vec3Norm (fun i ↦ m_n i p) = 1 := fun p ↦ by
    rw [vec3Norm_eq_one_iff, vec3NormSq_eq_sum]
    fin_cases p <;> norm_num [m_n]
  have hrep := (sgspm_eq_SGS_matrix_repaired (Matrix.posSemidef_neumannLaplacian1DScaled 2 1)
    zero_le_one m_n).1
  have hL_inv :
      (helmholtzOp L (1 * dt))⁻¹ = Matrix.of ![![(2 / 3 : ℝ), 1 / 3], ![1 / 3, 2 / 3]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, dt, helmholtzOp_def, Matrix.neumannLaplacian1DScaled_apply,
        Matrix.neumannLaplacian1D_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hL_mul : ∀ v : Fin 2 → ℝ, ((-L) *ᵥ v) = ![v 1 - v 0, v 0 - v 1] := fun v ↦ by
    ext p
    fin_cases p <;>
      simp [L, Matrix.neumannLaplacian1DScaled_apply, Matrix.neumannLaplacian1D_apply,
        mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hg1n : helmholtzSolve L (1 * dt) (m_n 1 + dt • (0 : Fin 2 → ℝ)) = ![2 / 5, 1 / 5] := by
    rw [helmholtzSolve_def, hL_inv]
    ext p
    fin_cases p <;> simp [m_n, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hg2n : helmholtzSolve L (1 * dt) (m_n 2 + dt • (0 : Fin 2 → ℝ)) = ![8 / 15, 4 / 15] := by
    rw [helmholtzSolve_def, hL_inv]
    ext p
    fin_cases p <;> simp [m_n, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hm0s : m_star 0 = ![0, 1] := by
    rw [show m_star = gspmStep1 L 1 dt 0 0 m_n from gspmStep1Exchange_def L dt m_n,
      gspmStep1_apply_0]
    change m_n 0 + (helmholtzSolve L (1 * dt) (m_n 1 + dt • (0 : Fin 2 → ℝ)) * m_n 2 -
      helmholtzSolve L (1 * dt) (m_n 2 + dt • (0 : Fin 2 → ℝ)) * m_n 1) = ![0, 1]
    rw [hg1n, hg2n]
    ext p
    fin_cases p <;> norm_num [m_n]
  have hg0s : g0s = ![1 / 3, 2 / 3] := by
    dsimp only [g0s]
    rw [helmholtzSolve_def, hL_inv, hm0s]
    ext p
    fin_cases p <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hm1s : m_star 1 = ![1 / 3, 4 / 15] := by
    rw [show m_star = gspmStep1 L 1 dt 0 0 m_n from gspmStep1Exchange_def L dt m_n,
      gspmStep1_apply_1]
    change m_n 1 + (helmholtzSolve L (1 * dt) (m_n 2 + dt • (0 : Fin 2 → ℝ)) * m_star 0 -
      g0s * m_n 2) = ![1 / 3, 4 / 15]
    rw [hg2n, hm0s, hg0s]
    ext p
    fin_cases p <;> norm_num [m_n]
  have hg1s : g1s = ![14 / 45, 13 / 45] := by
    dsimp only [g1s]
    rw [helmholtzSolve_def, hL_inv, hm1s]
    ext p
    fin_cases p <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hm2ss : m_ss 2 = ![41 / 45, -1 / 9] := by
    rw [show m_ss = sgspmBackwardSweep L 1 dt 0 0 m_n m_star from
      sgspmBackwardExchange_def L dt m_n m_star, sgspmBackwardSweep_apply_2]
    change m_n 2 + (g0s * m_star 1 - g1s * m_star 0) = ![41 / 45, -1 / 9]
    rw [hg0s, hm1s, hg1s, hm0s]
    ext p
    fin_cases p <;> norm_num [m_n]
  have hneq_mul : lhsPrt *ᵥ packVec3 m_ss ≠ rhsSGS *ᵥ packVec3 m_star + packVec3 m_n := by
    intro heq
    have hrep' : lhsRep *ᵥ packVec3 m_ss = rhsSGS *ᵥ packVec3 m_star + packVec3 m_n := hrep
    have hdiff := congrFun (heq.trans hrep'.symm) ((1 : Fin 3), (0 : Fin 2))
    simp only [lhsPrt, lhsRep, sgsBlockLhsPrinted_def, sgsBlockLhsRepaired_def,
      block3x3Matrix_mulVec, Fin.sum_univ_three] at hdiff
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.zero_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, Pi.zero_apply, Pi.neg_apply,
      Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, zero_add] at hdiff
    have hL_mul' : ∀ (v : Fin 2 → ℝ) (p : Fin 2), -((L *ᵥ v) p) = ![v 1 - v 0, v 0 - v 1] p :=
      fun v p ↦ by simpa only [neg_mulVec, Pi.neg_apply] using congrFun (hL_mul v) p
    rw [hL_mul' g0s 0, hg0s, hm2ss] at hdiff
    simp only [dt, Matrix.cons_val_zero, Matrix.cons_val_one] at hdiff
    linarith
  have hneq_mat : lhsPrt ≠ lhsRep := by
    intro hmat
    have hent := congrFun (congrFun hmat ((1 : Fin 3), (0 : Fin 2))) ((2 : Fin 3), (0 : Fin 2))
    simp only [lhsPrt, lhsRep, sgsBlockLhsPrinted_def, sgsBlockLhsRepaired_def,
      block3x3Matrix_apply, Matrix.cons_val_one, Matrix.cons_val, Matrix.neg_apply,
      Matrix.diagonal_apply_eq, Pi.smul_apply, smul_eq_mul] at hent
    rw [hL_mul g0s, hg0s] at hent
    simp only [dt, Matrix.cons_val_zero, Matrix.cons_val_one] at hent
    linarith
  exact ⟨hunit, hrep, hneq_mul, hneq_mat⟩

/-! ### 2. 3D SGSPM full-step witness on `Fin 2 × Fin 2 × Fin 2` -/

private lemma helmholtzSolve_3D_liftX {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    helmholtzSolve (Matrix.neumannLaplacian3D 2 2 2 1 1 1) c
        (fun p ↦ if p.1 = 0 then a else b) =
      fun p ↦ if p.1 = 0 then ((1 + c) * a + c * b) / (1 + 2 * c)
        else (c * a + (1 + c) * b) / (1 + 2 * c) := by
  let L := Matrix.neumannLaplacian3D 2 2 2 1 1 1
  let u : Fin 2 × Fin 2 × Fin 2 → ℝ := fun p ↦
    if p.1 = 0 then ((1 + c) * a + c * b) / (1 + 2 * c)
      else (c * a + (1 + c) * b) / (1 + 2 * c)
  have hu : helmholtzOp L c *ᵥ u = fun p ↦ if p.1 = 0 then a else b := by
    have hden : 1 + 2 * c ≠ 0 := by linarith
    ext ⟨i, j, k⟩
    rw [helmholtzOp_def, add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.neumannLaplacian3D_mulVec]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      dsimp only [u] <;> norm_num <;> field_simp [hden] <;> ring
  have hunit := isUnit_helmholtzOp (Matrix.posSemidef_neumannLaplacian3D 2 2 2 1 1 1) hc
  have hsol := helmholtzOp_mulVec_helmholtzSolve
    (Matrix.posSemidef_neumannLaplacian3D 2 2 2 1 1 1) hc (fun p ↦ if p.1 = 0 then a else b)
  exact mulVec_injective_of_isUnit hunit (hsol.trans hu.symm)

private def liftX3D (a b : ℝ) : Fin 2 × Fin 2 × Fin 2 → ℝ :=
  fun p ↦ if p.1 = 0 then a else b

private lemma liftX3D_add (a0 a1 b0 b1 : ℝ) :
    liftX3D a0 a1 + liftX3D b0 b1 = liftX3D (a0 + b0) (a1 + b1) := by
  ext ⟨i, j, k⟩; fin_cases i <;> simp [liftX3D]

private lemma liftX3D_sub (a0 a1 b0 b1 : ℝ) :
    liftX3D a0 a1 - liftX3D b0 b1 = liftX3D (a0 - b0) (a1 - b1) := by
  ext ⟨i, j, k⟩; fin_cases i <;> simp [liftX3D]

private lemma liftX3D_mul (a0 a1 b0 b1 : ℝ) :
    liftX3D a0 a1 * liftX3D b0 b1 = liftX3D (a0 * b0) (a1 * b1) := by
  ext ⟨i, j, k⟩; fin_cases i <;> simp [liftX3D]

private lemma liftX3D_smul (r a0 a1 : ℝ) :
    r • liftX3D a0 a1 = liftX3D (r * a0) (r * a1) := by
  ext ⟨i, j, k⟩; fin_cases i <;> simp [liftX3D]

private lemma liftX3D_neg (a0 a1 : ℝ) :
    -liftX3D a0 a1 = liftX3D (-a0) (-a1) := by
  ext ⟨i, j, k⟩; fin_cases i <;> simp [liftX3D]

private lemma helmholtzSolve_3D_liftX3D {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    helmholtzSolve (Matrix.neumannLaplacian3D 2 2 2 1 1 1) c (liftX3D a b) =
      liftX3D (((1 + c) * a + c * b) / (1 + 2 * c))
        ((c * a + (1 + c) * b) / (1 + 2 * c)) :=
  helmholtzSolve_3D_liftX hc a b

/-- **3D SGSPM Non-Vacuity Witness on `Fin 2 × Fin 2 × Fin 2`**:
on the 8-node 3D box with unit grid spacings, parameters `ε = 1, dt = 1/4, α = 1/10, Q = 1/2`,
nonzero anisotropy/external field, and spatially varying unit-sphere initial data, all implicit
Helmholtz systems are positive definite (`IsUnit`), the pre-projection iterate `m^{***}` is
strictly nonzero at all 8 grid nodes, and Step 3 projects every node onto `S^2` unconditionally. -/
theorem sgspm_3d_twoByTwoByTwo_witness :
    let L := Matrix.neumannLaplacian3D 2 2 2 1 1 1
    let ε : ℝ := 1
    let dt : ℝ := 1 / 4
    let α : ℝ := 1 / 10
    let Q : ℝ := 1 / 2
    let h_e : Fin 3 → Fin 2 × Fin 2 × Fin 2 → ℝ :=
      fun i _ ↦ if i = 2 then 1 else 0
    let m_n : Fin 3 → Fin 2 × Fin 2 × Fin 2 → ℝ := fun i p ↦
      if p.1 = 0 then ![0, 0, 1] i else ![3 / 5, 0, 4 / 5] i
    let res := sgspmFullStep L ε dt α Q 0 0 0 h_e m_n
    IsUnit (helmholtzOp L (ε * dt)) ∧
      IsUnit (helmholtzOp L (α * ε * dt)) ∧
      (∀ p : Fin 2 × Fin 2 × Fin 2, vec3Norm (fun i ↦ m_n i p) = 1) ∧
      (∀ p : Fin 2 × Fin 2 × Fin 2, (fun i ↦ res.2.2.1 i p) ≠ 0) ∧
      (∀ p : Fin 2 × Fin 2 × Fin 2, vec3Norm (fun i ↦ res.2.2.2 i p) = 1) := by
  intro L ε dt α Q h_e m_n res
  have hunit1 : IsUnit (helmholtzOp L (ε * dt)) :=
    isUnit_helmholtzOp_3D 2 2 2 1 1 1 zero_le_one (by norm_num)
  have hunit2 : IsUnit (helmholtzOp L (α * ε * dt)) :=
    isUnit_helmholtzOp (Matrix.posSemidef_neumannLaplacian3D 2 2 2 1 1 1) (by norm_num)
  have hm_unit : ∀ p : Fin 2 × Fin 2 × Fin 2, vec3Norm (fun i ↦ m_n i p) = 1 := fun ⟨i, j, k⟩ ↦ by
    rw [vec3Norm_eq_one_iff, vec3NormSq_eq_sum]
    fin_cases i <;> norm_num [m_n]
  have hm0_eq : m_n 0 = liftX3D 0 (3 / 5) := by
    ext ⟨i, j, k⟩; fin_cases i <;> simp [m_n, liftX3D]
  have hm1_eq : m_n 1 = liftX3D 0 0 := by
    ext ⟨i, j, k⟩; fin_cases i <;> simp [m_n, liftX3D]
  have hm2_eq : m_n 2 = liftX3D 1 (4 / 5) := by
    ext ⟨i, j, k⟩; fin_cases i <;> simp [m_n, liftX3D]
  have he0_eq : h_e 0 = liftX3D 0 0 := by ext ⟨i, j, k⟩; simp [h_e, liftX3D]
  have he2_eq : h_e 2 = liftX3D 1 1 := by ext ⟨i, j, k⟩; simp [h_e, liftX3D]
  have hc1 : 0 ≤ ε * dt := by norm_num [ε, dt]
  have hc2 : 0 ≤ α * ε * dt := by norm_num [α, ε, dt]
  let f_n := anisotropyExplicitField Q 0 h_e m_n
  let g1n := helmholtzSolve L (ε * dt) (m_n 1 + dt • f_n 1)
  let g2n := helmholtzSolve L (ε * dt) (m_n 2 + dt • f_n 2)
  let m0s := m_n 0 + (g1n * m_n 2 - g2n * m_n 1)
  let g0s := helmholtzSolve L (ε * dt) (m0s + dt • ((0 : Fin 3 → Fin 2 × Fin 2 × Fin 2 → ℝ) 0 +
    h_e 0))
  let m1s := m_n 1 + (g2n * m0s - g0s * m_n 2)
  let g1s := helmholtzSolve L (ε * dt) (m1s + dt • (-(Q • m1s) +
    (0 : Fin 3 → Fin 2 × Fin 2 × Fin 2 → ℝ) 1 + h_e 1))
  have hfn1 : f_n 1 = liftX3D 0 0 := by
    ext ⟨i, j, k⟩
    dsimp only [f_n]
    rw [anisotropyExplicitField_apply]
    fin_cases i <;> simp [m_n, h_e, liftX3D]
  have hfn2 : f_n 2 = liftX3D (1 / 2) (3 / 5) := by
    ext ⟨i, j, k⟩
    dsimp only [f_n]
    rw [anisotropyExplicitField_apply]
    fin_cases i <;> simp [m_n, h_e, Q, liftX3D] <;> norm_num
  have hg1n : g1n = liftX3D 0 0 := by
    dsimp only [g1n]
    rw [hm1_eq, hfn1, liftX3D_smul, liftX3D_add, helmholtzSolve_3D_liftX3D hc1]
    simp [ε, dt]
  have hg2n : g2n = liftX3D (263 / 240) (47 / 48) := by
    dsimp only [g2n]
    rw [hm2_eq, hfn2, liftX3D_smul, liftX3D_add, helmholtzSolve_3D_liftX3D hc1]
    norm_num [ε, dt]
  have hm0s : m0s = liftX3D 0 (3 / 5) := by
    dsimp only [m0s]
    rw [hm0_eq, hg1n, hm2_eq, hg2n, hm1_eq, liftX3D_mul, liftX3D_mul, liftX3D_sub, liftX3D_add]
    norm_num
  have hg0s : g0s = liftX3D (1 / 10) (1 / 2) := by
    dsimp only [g0s]
    rw [show (0 : Fin 3 → Fin 2 × Fin 2 × Fin 2 → ℝ) 0 + h_e 0 = liftX3D 0 0 by
      rw [Pi.zero_apply, zero_add, he0_eq], hm0s, liftX3D_smul, liftX3D_add,
      helmholtzSolve_3D_liftX3D hc1]
    norm_num [ε, dt]
  have hm1s : m1s = liftX3D (-1 / 10) (3 / 16) := by
    dsimp only [m1s]
    rw [hm1_eq, hg2n, hm0s, hg0s, hm2_eq, liftX3D_mul, liftX3D_mul, liftX3D_sub, liftX3D_add]
    norm_num
  have hg1s : g1s = liftX3D (-35 / 768) (469 / 3840) := by
    dsimp only [g1s]
    have he1_eq : h_e 1 = liftX3D 0 0 := by ext ⟨i, j, k⟩; simp [h_e, liftX3D]
    have h01_eq : (0 : Fin 3 → Fin 2 × Fin 2 × Fin 2 → ℝ) 1 = liftX3D 0 0 := by
      ext ⟨i, j, k⟩; simp [liftX3D]
    rw [hm1s, liftX3D_smul, liftX3D_neg, h01_eq, he1_eq, liftX3D_add, liftX3D_add,
      liftX3D_smul, liftX3D_add, helmholtzSolve_3D_liftX3D hc1]
    norm_num [ε, dt, Q]
  have hm2ss : m_n 2 + (g0s * m1s - g1s * m0s) = liftX3D (99 / 100) (5251 / 6400) := by
    rw [hm2_eq, hg0s, hm1s, hg1s, hm0s, liftX3D_mul, liftX3D_mul, liftX3D_sub, liftX3D_add]
    norm_num
  have hres2 : res.2.2.1 2 = liftX3D (3067819 / 3072000) (2578019 / 3072000) := by
    have hform : res.2.2.1 2 = helmholtzSolve L (α * ε * dt)
        ((m_n 2 + (g0s * m1s - g1s * m0s)) + (α * dt) •
          (-(Q • (m_n 2 + (g0s * m1s - g1s * m0s))) +
            (0 : Fin 3 → Fin 2 × Fin 2 × Fin 2 → ℝ) 2 + h_e 2)) := rfl
    rw [hform, hm2ss, liftX3D_smul, liftX3D_neg,
      show (0 : Fin 3 → Fin 2 × Fin 2 × Fin 2 → ℝ) 2 = liftX3D 0 0 by
        ext ⟨i, j, k⟩; simp [liftX3D],
      he2_eq, liftX3D_add, liftX3D_add, liftX3D_smul, liftX3D_add,
      helmholtzSolve_3D_liftX3D hc2]
    norm_num [α, ε, dt, Q]
  have h_sss_pos : ∀ p : Fin 2 × Fin 2 × Fin 2, 0 < res.2.2.1 2 p := by
    intro ⟨i, j, k⟩
    rw [hres2]
    fin_cases i <;> simp [liftX3D]
  have hne : ∀ p : Fin 2 × Fin 2 × Fin 2, (fun i ↦ res.2.2.1 i p) ≠ 0 := fun p h0 ↦
    (h_sss_pos p).ne' (congrFun h0 2)
  exact ⟨hunit1, hunit2, hm_unit, hne, fun p ↦
    vec3Norm_sgspmFullStep_eq_one L ε dt α Q 0 0 0 h_e m_n p (hne p)⟩

end SchemeWitnesses

end Papers.arxiv_2606_28113
