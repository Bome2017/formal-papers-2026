module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Gryazin, Ron Gonzales, Xiaoye Sherry
   Li, "High-Resolution Solvers for 3D Helmholtz Scattering Problems Using PFFT and
   Eigenvector-Based Preconditioning", arXiv:2602.07711, https://arxiv.org/abs/2602.07711.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07711.OneDimModel
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# EigT and PFFT 3D Helmholtz Preconditioners

This module formalizes Section 4 of `arXiv:2602.07711` under standard Lean axioms:
- The non-Hermitian boundary-modified tridiagonal operator $\bar{\Lambda}_\nu$.
- The 3D second-order Kronecker-product preconditioning matrix $A_p$ and its equivalence to the
  horizontal-slice block-tridiagonal system.
- Horizontal block diagonalization $\bar{B}_l = (V_y^{-1} \otimes V_x^{-1}) B_l (V_y \otimes
  V_x)$, decoupling into $N_x \times N_y$ independent vertical tridiagonal systems, and exact
  correctness of the four-step EigT algorithm.
- Exact verification of the source erratum at line 498 where the grid aspect-ratio weights
  $\alpha_x, \alpha_y$ were omitted from $\bar{b}_{i,j,l}$.
- The FFT-based preconditioner $A_p^F$, exact algebraic correctness of the
  three-step PFFT solver, two-layer boundary support of
  $(A_p^F - A_p)\Theta$, and exact sparse forward and inverse boundary transforms.

## Main declarations

- `boundaryTridiag`, `precondMat3D`, `fftPrecondMat3D`, `precondBlockOp`, `precondDiagBlockOp`
- `precondMat3D_mulVec_iff_blockTridiag`, `horizontalBlock_diagonalization`, `eigTSolver_correct`
- `anisotropic_diag_entry_discrepancy`
- `pfftSolver_correct`, `precondDiff_boundary_layers`, `sparseForwardTransform_eq`,
  `sparseForwardTransform_zeta_one_eq`, `sparseInverseBoundaryTransform_eq`

## Source correspondence

- `LinAlgebra_2025_Revised_UNmarked.tex`:
  - Eq.: `boundaryTridiag`.
  - Eq. at line 440 and Eq.: `precondMat3D`, `precondBlockOp`,
    `precondMat3D_mulVec_iff_blockTridiag`.
  - Eqs.--: `horizontalBlock_diagonalization`,
    `eigTSolver_correct`, `anisotropic_diag_entry_discrepancy`.
  - Eqs.--: `fftPrecondMat3D`, `pfftSolver_correct`,
    `precondDiff_boundary_layers`, `sparseForwardTransform_eq`,
    `sparseForwardTransform_zeta_one_eq`, `sparseInverseBoundaryTransform_eq`.

## Formalization Notes

- At line 498, the paper defines $\bar{b}_{i,j,l} = d_{x,i} + d_{y,j} + h_z^2 k_0^2(z_l) -
  2(\alpha_x + \alpha_y + 1)$, omitting the grid aspect-ratio factors $\alpha_x, \alpha_y$ from
  Eq. at line 484 ($\alpha_y D_y \otimes I_x + \alpha_x I_y \otimes D_x$).
  `anisotropic_diag_entry_discrepancy` exhibits an explicit anisotropic counterexample.
- At lines 538–548, the piecewise formulas for $\Theta_l^x$ and $\Theta_l^y$ in
  $Y_l = (A_p^F - A_p)\Theta_l$ omit $\alpha_x, \alpha_y$ and place $(1 - \zeta_\nu)\Theta$ at the
  second layer ($i = 2, N_x - 1$) instead of coupling it into the boundary layer ($i = 1, N_x$).
  `precondDiff_boundary_layers` gives the exact formula and
  `precondDiff_boundary_discrepancy_counterexample` exhibits a concrete counterexample.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_07711

open scoped Kronecker Matrix

/-- Non-Hermitian tridiagonal operator $\bar{\Lambda}_\nu \in \mathbb{C}^{N \times N}$ with
absorbing boundary entries $\gamma$ and $\zeta$. -/
def boundaryTridiag (N : ℕ) (γ ζ : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 then
      if (j : ℕ) = 0 then γ else if (j : ℕ) = 1 then ζ else 0
    else if (i : ℕ) + 1 = N then
      if (j : ℕ) + 1 = N then γ else if (j : ℕ) + 2 = N then ζ else 0
    else
      if (i : ℕ) = (j : ℕ) + 1 ∨ (i : ℕ) + 1 = (j : ℕ) then 1 else 0

/-- For Dirichlet boundary parameters $\gamma = 0$ and $\zeta = 1$, $\bar{\Lambda}_\nu$ reduces to
the standard symmetric tridiagonal matrix $\Lambda_\nu$. -/
theorem boundaryTridiag_zero_one (N : ℕ) :
    boundaryTridiag N 0 1 = dirichletTridiag N := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  simp only [boundaryTridiag, dirichletTridiag_apply, Matrix.of_apply]
  by_cases hadj : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)
  · simp only [hadj, ↓reduceIte]
    rcases hadj with h1 | h2
    · split_ifs <;> first | rfl | (exfalso; omega)
    · split_ifs <;> first | rfl | (exfalso; omega)
  · simp only [hadj, ↓reduceIte]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- 3D second-order Kronecker-product preconditioning matrix $A_p$ (line 440):
$$A_p = I_z \otimes (\alpha_y \bar{\Lambda}_y \otimes I_x + \alpha_x I_y \otimes \bar{\Lambda}_x)
+ (\bar{\Lambda}_z + K_z - 2(\alpha_x + \alpha_y + 1) I_z) \otimes I_{xy}.$$ -/
def precondMat3D (N_x N_y N_z : ℕ) (α_x α_y hzSq : ℂ) (kzSq : Fin N_z → ℂ)
    (γ_x ζ_x γ_y ζ_y γ_z ζ_z : ℂ) :
    Matrix (Fin N_z × (Fin N_y × Fin N_x)) (Fin N_z × (Fin N_y × Fin N_x)) ℂ :=
  let Ix : Matrix (Fin N_x) (Fin N_x) ℂ := 1
  let Iy : Matrix (Fin N_y) (Fin N_y) ℂ := 1
  let Iz : Matrix (Fin N_z) (Fin N_z) ℂ := 1
  let Ixy : Matrix (Fin N_y × Fin N_x) (Fin N_y × Fin N_x) ℂ := Iy ⊗ₖ Ix
  let Lx := boundaryTridiag N_x γ_x ζ_x
  let Ly := boundaryTridiag N_y γ_y ζ_y
  let Lz := boundaryTridiag N_z γ_z ζ_z
  let Kz : Matrix (Fin N_z) (Fin N_z) ℂ := hzSq • Matrix.diagonal kzSq
  (Iz ⊗ₖ (α_y • (Ly ⊗ₖ Ix) + α_x • (Iy ⊗ₖ Lx))) +
    ((Lz + Kz - (2 * (α_x + α_y + 1)) • Iz) ⊗ₖ Ixy)

/-- FFT-based 3D second-order preconditioner $A_p^F$, replacing $\bar{\Lambda}_x$
and $\bar{\Lambda}_y$ with the Dirichlet tridiagonal matrices $\Lambda_x, \Lambda_y$. -/
def fftPrecondMat3D (N_x N_y N_z : ℕ) (α_x α_y hzSq : ℂ) (kzSq : Fin N_z → ℂ)
    (γ_z ζ_z : ℂ) :
    Matrix (Fin N_z × (Fin N_y × Fin N_x)) (Fin N_z × (Fin N_y × Fin N_x)) ℂ :=
  precondMat3D N_x N_y N_z α_x α_y hzSq kzSq 0 1 0 1 γ_z ζ_z

/-- Horizontal slice block operator $B_l$ (line 463). -/
def precondBlockOp (N_x N_y : ℕ) (α_x α_y hzSq kzSq_l γ_x ζ_x γ_y ζ_y : ℂ) :
    Matrix (Fin N_y × Fin N_x) (Fin N_y × Fin N_x) ℂ :=
  let Ix : Matrix (Fin N_x) (Fin N_x) ℂ := 1
  let Iy : Matrix (Fin N_y) (Fin N_y) ℂ := 1
  let Ixy : Matrix (Fin N_y × Fin N_x) (Fin N_y × Fin N_x) ℂ := Iy ⊗ₖ Ix
  let Lx := boundaryTridiag N_x γ_x ζ_x
  let Ly := boundaryTridiag N_y γ_y ζ_y
  α_y • (Ly ⊗ₖ Ix) + α_x • (Iy ⊗ₖ Lx) +
    (hzSq * kzSq_l - 2 * (α_x + α_y + 1)) • Ixy

/-- Transformed horizontal diagonal operator $\bar{B}_l$ (`\label{DIAGprec}`, line 484). -/
def precondDiagBlockOp (N_x N_y : ℕ) (α_x α_y hzSq kzSq_l : ℂ)
    (dx : Fin N_x → ℂ) (dy : Fin N_y → ℂ) :
    Matrix (Fin N_y × Fin N_x) (Fin N_y × Fin N_x) ℂ :=
  let Ix : Matrix (Fin N_x) (Fin N_x) ℂ := 1
  let Iy : Matrix (Fin N_y) (Fin N_y) ℂ := 1
  let Ixy : Matrix (Fin N_y × Fin N_x) (Fin N_y × Fin N_x) ℂ := Iy ⊗ₖ Ix
  α_y • (Matrix.diagonal dy ⊗ₖ Ix) + α_x • (Iy ⊗ₖ Matrix.diagonal dx) +
    (hzSq * kzSq_l - 2 * (α_x + α_y + 1)) • Ixy

/-- Horizontal slice extraction $U_l \in \mathbb{C}^{N_y \times N_x}$ from a 3D grid vector. -/
def sliceAt {N_x N_y N_z : ℕ}
    (U : Fin N_z × (Fin N_y × Fin N_x) → ℂ) (l : Fin N_z) :
    Fin N_y × Fin N_x → ℂ :=
  fun p ↦ U (l, p)

private lemma kronecker_one_one {α β : Type*} [DecidableEq α] [DecidableEq β] :
    ((1 : Matrix α α ℂ) ⊗ₖ (1 : Matrix β β ℂ)) = (1 : Matrix (α × β) (α × β) ℂ) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff, ha, hb]

private lemma precondMat3D_mulVec_slice {N_x N_y N_z : ℕ} (hNz : 2 ≤ N_z)
    (α_x α_y hzSq : ℂ) (kzSq : Fin N_z → ℂ) (γ_x ζ_x γ_y ζ_y γ_z ζ_z : ℂ)
    (U : Fin N_z × (Fin N_y × Fin N_x) → ℂ) (l : Fin N_z) :
    let A_p := precondMat3D N_x N_y N_z α_x α_y hzSq kzSq γ_x ζ_x γ_y ζ_y γ_z ζ_z
    let B := fun m : Fin N_z ↦ precondBlockOp N_x N_y α_x α_y hzSq (kzSq m) γ_x ζ_x γ_y ζ_y
    sliceAt (A_p *ᵥ U) l =
      if h0 : l.1 = 0 then
        (γ_z • (1 : Matrix (Fin N_y × Fin N_x) (Fin N_y × Fin N_x) ℂ) + B l) *ᵥ sliceAt U l +
          ζ_z • sliceAt U ⟨l.1 + 1, by omega⟩
      else if hlast : l.1 + 1 = N_z then
        ζ_z • sliceAt U ⟨l.1 - 1, by omega⟩ +
          (γ_z • (1 : Matrix (Fin N_y × Fin N_x) (Fin N_y × Fin N_x) ℂ) + B l) *ᵥ sliceAt U l
      else
        sliceAt U ⟨l.1 - 1, by omega⟩ + B l *ᵥ sliceAt U l +
          sliceAt U ⟨l.1 + 1, by omega⟩ := by
  intro A_p B
  ext p
  simp only [sliceAt, A_p, B, precondMat3D, precondBlockOp, kronecker_one_one,
    Matrix.add_mulVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
  have hdiag_z : ∀ q : Fin N_y × Fin N_x,
      (∑ m : Fin N_z,
        (if l = m then (1 : ℂ) else 0) *
          (α_y • (boundaryTridiag N_y γ_y ζ_y ⊗ₖ (1 : Matrix (Fin N_x) (Fin N_x) ℂ)) +
            α_x • ((1 : Matrix (Fin N_y) (Fin N_y) ℂ) ⊗ₖ boundaryTridiag N_x γ_x ζ_x)) p q *
          U (m, q)) =
      (α_y • (boundaryTridiag N_y γ_y ζ_y ⊗ₖ (1 : Matrix (Fin N_x) (Fin N_x) ℂ)) +
        α_x • ((1 : Matrix (Fin N_y) (Fin N_y) ℂ) ⊗ₖ boundaryTridiag N_x γ_x ζ_x)) p q *
        U (l, q) := by
    intro q
    simp [Finset.sum_ite_eq]
  have hOff_z : ∀ q : Fin N_y × Fin N_x,
      (∑ m : Fin N_z,
        (boundaryTridiag N_z γ_z ζ_z l m +
          (if l = m then hzSq * kzSq l else 0) -
          (if l = m then 2 * (α_x + α_y + 1) else 0)) *
          (if p = q then (1 : ℂ) else 0) * U (m, q)) =
      (if p = q then
        (∑ m : Fin N_z, boundaryTridiag N_z γ_z ζ_z l m * U (m, q)) +
          (hzSq * kzSq l - 2 * (α_x + α_y + 1)) * U (l, q)
      else 0) := by
    intro q
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, mul_one, add_mul, sub_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
      ring
    · simp [hpq]
  have hcomb :
      (∑ q : Fin N_y × Fin N_x,
        ((∑ m : Fin N_z,
          (if l = m then (1 : ℂ) else 0) *
            (α_y • (boundaryTridiag N_y γ_y ζ_y ⊗ₖ (1 : Matrix (Fin N_x) (Fin N_x) ℂ)) +
              α_x • ((1 : Matrix (Fin N_y) (Fin N_y) ℂ) ⊗ₖ boundaryTridiag N_x γ_x ζ_x)) p q *
            U (m, q)) +
        ∑ m : Fin N_z,
          (boundaryTridiag N_z γ_z ζ_z l m +
            (if l = m then hzSq * kzSq l else 0) -
            (if l = m then 2 * (α_x + α_y + 1) else 0)) *
            (if p = q then (1 : ℂ) else 0) * U (m, q))) =
      (∑ q : Fin N_y × Fin N_x,
        (α_y • (boundaryTridiag N_y γ_y ζ_y ⊗ₖ (1 : Matrix (Fin N_x) (Fin N_x) ℂ)) +
          α_x • ((1 : Matrix (Fin N_y) (Fin N_y) ℂ) ⊗ₖ boundaryTridiag N_x γ_x ζ_x)) p q *
          U (l, q)) +
      (∑ m : Fin N_z, boundaryTridiag N_z γ_z ζ_z l m * U (m, p)) +
      (hzSq * kzSq l - 2 * (α_x + α_y + 1)) * U (l, p) := by
    calc
      _ = ∑ q : Fin N_y × Fin N_x,
            ((α_y • (boundaryTridiag N_y γ_y ζ_y ⊗ₖ (1 : Matrix (Fin N_x) (Fin N_x) ℂ)) +
              α_x • ((1 : Matrix (Fin N_y) (Fin N_y) ℂ) ⊗ₖ boundaryTridiag N_x γ_x ζ_x)) p q *
              U (l, q) +
            if p = q then
              (∑ m : Fin N_z, boundaryTridiag N_z γ_z ζ_z l m * U (m, q)) +
                (hzSq * kzSq l - 2 * (α_x + α_y + 1)) * U (l, q)
            else 0) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [hdiag_z q, hOff_z q]
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          ring
  have hreord :
      (∑ x : Fin N_z, ∑ x_1 : Fin N_y, ∑ x_2 : Fin N_x,
        ((if l = x then (1 : ℂ) else 0) *
            (α_y * (boundaryTridiag N_y γ_y ζ_y p.1 x_1 * if p.2 = x_2 then 1 else 0) +
              α_x * ((if p.1 = x_1 then 1 else 0) * boundaryTridiag N_x γ_x ζ_x p.2 x_2)) +
          ((boundaryTridiag N_z γ_z ζ_z l x + hzSq * if l = x then kzSq l else 0) -
              2 * (α_x + α_y + 1) * if l = x then 1 else 0) *
            (if p = (x_1, x_2) then 1 else 0)) *
          U (x, (x_1, x_2))) =
      ∑ q : Fin N_y × Fin N_x,
        ((∑ m : Fin N_z,
          (if l = m then (1 : ℂ) else 0) *
            (α_y • (boundaryTridiag N_y γ_y ζ_y ⊗ₖ (1 : Matrix (Fin N_x) (Fin N_x) ℂ)) +
              α_x • ((1 : Matrix (Fin N_y) (Fin N_y) ℂ) ⊗ₖ boundaryTridiag N_x γ_x ζ_x)) p q *
            U (m, q)) +
        ∑ m : Fin N_z,
          (boundaryTridiag N_z γ_z ζ_z l m +
            (if l = m then hzSq * kzSq l else 0) -
            (if l = m then 2 * (α_x + α_y + 1) else 0)) *
            (if p = q then (1 : ℂ) else 0) * U (m, q)) := by
    symm
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, smul_eq_mul, add_mul]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_prod_type, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · refine Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_comm.trans
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring)
  rw [hreord, hcomb]
  split_ifs with h0 hlast
  · have hsum0 : (∑ m : Fin N_z, boundaryTridiag N_z γ_z ζ_z l m * U (m, p)) =
        γ_z * U (l, p) + ζ_z * U (⟨l.1 + 1, by omega⟩, p) := by
      let m0 : Fin N_z := l
      let m1 : Fin N_z := ⟨l.1 + 1, by omega⟩
      have hm01 : m0 ≠ m1 := by intro h; simp [m0, m1, Fin.ext_iff] at h
      have hsub_eq :
          (∑ m ∈ ({m0, m1} : Finset (Fin N_z)), boundaryTridiag N_z γ_z ζ_z l m * U (m, p)) =
            ∑ m : Fin N_z, boundaryTridiag N_z γ_z ζ_z l m * U (m, p) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        have hm_ne0 : m.1 ≠ 0 := fun h ↦ hm.1 (Fin.ext (by dsimp [m0]; omega))
        have hm_ne1 : m.1 ≠ 1 := fun h ↦ hm.2 (Fin.ext (by dsimp [m1]; omega))
        simp [boundaryTridiag, h0, hm_ne0, hm_ne1]
      rw [← hsub_eq, Finset.sum_pair hm01]
      simp [m0, m1, boundaryTridiag, h0]
    rw [hsum0]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, add_mul,
      Finset.sum_add_distrib, Matrix.mulVec, dotProduct, sliceAt, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, mul_ite, ite_mul, mul_zero, zero_mul, mul_one,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  · have hsum_last : (∑ m : Fin N_z, boundaryTridiag N_z γ_z ζ_z l m * U (m, p)) =
        ζ_z * U (⟨l.1 - 1, by omega⟩, p) + γ_z * U (l, p) := by
      let mprev : Fin N_z := ⟨l.1 - 1, by omega⟩
      let mlast : Fin N_z := l
      have hne : mprev ≠ mlast := by intro h; simp [mprev, mlast, Fin.ext_iff] at h; omega
      have hsub_eq :
          (∑ m ∈ ({mprev, mlast} : Finset (Fin N_z)),
              boundaryTridiag N_z γ_z ζ_z l m * U (m, p)) =
            ∑ m : Fin N_z, boundaryTridiag N_z γ_z ζ_z l m * U (m, p) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        have hl_ne0 : l.1 ≠ 0 := by omega
        have hm_ne_last : m.1 + 1 ≠ N_z := fun h ↦ hm.2 (Fin.ext (by dsimp [mlast]; omega))
        have hm_ne_prev : m.1 + 2 ≠ N_z := fun h ↦ hm.1 (Fin.ext (by dsimp [mprev]; omega))
        simp [boundaryTridiag, hl_ne0, hlast, hm_ne_last, hm_ne_prev]
      rw [← hsub_eq, Finset.sum_pair hne]
      have hl_ne0 : l.1 ≠ 0 := by omega
      have hmprev_eq : mprev.1 + 2 = N_z := by dsimp [mprev]; omega
      have hmprev_ne : mprev.1 + 1 ≠ N_z := by dsimp [mprev]; omega
      simp [mprev, mlast, boundaryTridiag, hl_ne0, hlast, hmprev_eq, hmprev_ne]
    rw [hsum_last]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, add_mul,
      Finset.sum_add_distrib, Matrix.mulVec, dotProduct, sliceAt, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, mul_ite, ite_mul, mul_zero, zero_mul, mul_one,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  · have hsum_mid : (∑ m : Fin N_z, boundaryTridiag N_z γ_z ζ_z l m * U (m, p)) =
        U (⟨l.1 - 1, by omega⟩, p) + U (⟨l.1 + 1, by omega⟩, p) := by
      let mprev : Fin N_z := ⟨l.1 - 1, by omega⟩
      let mnext : Fin N_z := ⟨l.1 + 1, by omega⟩
      have hne : mprev ≠ mnext := by intro h; simp [mprev, mnext, Fin.ext_iff] at h
      have hsub_eq :
          (∑ m ∈ ({mprev, mnext} : Finset (Fin N_z)),
              boundaryTridiag N_z γ_z ζ_z l m * U (m, p)) =
            ∑ m : Fin N_z, boundaryTridiag N_z γ_z ζ_z l m * U (m, p) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        have hnot_adj : ¬ (l.1 = m.1 + 1 ∨ l.1 + 1 = m.1) := by
          rintro (h1 | h2)
          · exact hm.1 (Fin.ext (by dsimp [mprev]; omega))
          · exact hm.2 (Fin.ext (by dsimp [mnext]; omega))
        simp [boundaryTridiag, h0, hlast, hnot_adj]
      rw [← hsub_eq, Finset.sum_pair hne]
      have hmprev1 : l.1 = mprev.1 + 1 ∨ l.1 + 1 = mprev.1 := Or.inl (by dsimp [mprev]; omega)
      simp [mprev, mnext, boundaryTridiag, h0, hlast, hmprev1]
    rw [hsum_mid]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, add_mul,
      Finset.sum_add_distrib, Matrix.mulVec, dotProduct, sliceAt, Pi.add_apply,
      smul_eq_mul, mul_ite, ite_mul, mul_zero, zero_mul, mul_one,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring

/-- **Block-tridiagonal slice equivalence**: for $N_z \ge 2$, the 3D
Kronecker system $A_p U = Y$ is equivalent to the coupled horizontal-slice block-tridiagonal
equations on $l = 0, \dots, N_z - 1$. -/
theorem precondMat3D_mulVec_iff_blockTridiag {N_x N_y N_z : ℕ} (hNz : 2 ≤ N_z)
    (α_x α_y hzSq : ℂ) (kzSq : Fin N_z → ℂ) (γ_x ζ_x γ_y ζ_y γ_z ζ_z : ℂ)
    (U Y : Fin N_z × (Fin N_y × Fin N_x) → ℂ) :
    let A_p := precondMat3D N_x N_y N_z α_x α_y hzSq kzSq γ_x ζ_x γ_y ζ_y γ_z ζ_z
    let B := fun m : Fin N_z ↦ precondBlockOp N_x N_y α_x α_y hzSq (kzSq m) γ_x ζ_x γ_y ζ_y
    A_p *ᵥ U = Y ↔
      ∀ l : Fin N_z,
        (if h0 : l.1 = 0 then
          (γ_z • (1 : Matrix (Fin N_y × Fin N_x) (Fin N_y × Fin N_x) ℂ) + B l) *ᵥ sliceAt U l +
            ζ_z • sliceAt U ⟨l.1 + 1, by omega⟩
        else if hlast : l.1 + 1 = N_z then
          ζ_z • sliceAt U ⟨l.1 - 1, by omega⟩ +
            (γ_z • (1 : Matrix (Fin N_y × Fin N_x) (Fin N_y × Fin N_x) ℂ) + B l) *ᵥ sliceAt U l
        else
          sliceAt U ⟨l.1 - 1, by omega⟩ + B l *ᵥ sliceAt U l +
            sliceAt U ⟨l.1 + 1, by omega⟩) = sliceAt Y l := by
  intro A_p B
  constructor
  · intro hU l
    rw [← precondMat3D_mulVec_slice hNz, hU]
  · intro hslice
    ext ⟨l, p⟩
    have hl := hslice l
    rw [← precondMat3D_mulVec_slice hNz] at hl
    exact congr_fun hl p

/-- **Horizontal block diagonalization**: when $V_x, V_y$ diagonalize
$\bar{\Lambda}_x, \bar{\Lambda}_y$, the Kronecker transformation $V_y \otimes V_x$ diagonalizes
each slice block operator $B_l$ to $\bar{B}_l$. -/
theorem horizontalBlock_diagonalization {N_x N_y : ℕ}
    (α_x α_y hzSq kzSq_l γ_x ζ_x γ_y ζ_y : ℂ)
    (Vx VxInv : Matrix (Fin N_x) (Fin N_x) ℂ) (dx : Fin N_x → ℂ)
    (hVx_inv : VxInv * Vx = 1)
    (hVx_diag : VxInv * boundaryTridiag N_x γ_x ζ_x * Vx = Matrix.diagonal dx)
    (Vy VyInv : Matrix (Fin N_y) (Fin N_y) ℂ) (dy : Fin N_y → ℂ)
    (hVy_inv : VyInv * Vy = 1)
    (hVy_diag : VyInv * boundaryTridiag N_y γ_y ζ_y * Vy = Matrix.diagonal dy) :
    (VyInv ⊗ₖ VxInv) *
      precondBlockOp N_x N_y α_x α_y hzSq kzSq_l γ_x ζ_x γ_y ζ_y *
      (Vy ⊗ₖ Vx) =
    precondDiagBlockOp N_x N_y α_x α_y hzSq kzSq_l dx dy := by
  simp only [precondBlockOp, precondDiagBlockOp]
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one VyInv, Matrix.mul_one VxInv,
    hVx_inv, hVy_inv, hVx_diag, hVy_diag]

/-- Entrywise evaluation of the transformed horizontal operator $\bar{B}_l$. -/
theorem precondDiagBlockOp_mulVec {N_x N_y : ℕ} (α_x α_y hzSq kzSq_l : ℂ)
    (dx : Fin N_x → ℂ) (dy : Fin N_y → ℂ) (v : Fin N_y × Fin N_x → ℂ)
    (j : Fin N_y) (i : Fin N_x) :
    (precondDiagBlockOp N_x N_y α_x α_y hzSq kzSq_l dx dy *ᵥ v) (j, i) =
      (α_x * dx i + α_y * dy j + hzSq * kzSq_l - 2 * (α_x + α_y + 1)) * v (j, i) := by
  dsimp [precondDiagBlockOp]
  rw [kronecker_one_one, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.diagonal_apply, Matrix.one_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hy : (∑ j' : Fin N_y, ∑ i' : Fin N_x,
      (if j = j' then dy j else 0) * (if i = i' then (1 : ℂ) else 0) * v (j', i')) =
      dy j * v (j, i) := by
    simp [Finset.sum_ite_eq]
  have hx : (∑ j' : Fin N_y, ∑ i' : Fin N_x,
      (if j = j' then (1 : ℂ) else 0) * (if i = i' then dx i else 0) * v (j', i')) =
      dx i * v (j, i) := by
    simp [Finset.sum_ite_eq]
  rw [hy, hx]
  ring

/-- **EigT algorithm correctness**: for
$N_z \ge 2$ and invertible horizontal eigenvector matrices $V_x, V_y$, solving $A_p U = Y$ is
equivalent to transforming $\bar{Y}_l = (V_y^{-1} \otimes V_x^{-1}) Y_l$, solving $N_x \times N_y$
decoupled vertical tridiagonal systems with corrected diagonal entries
$\bar{b}_{i,j,l}^{\mathrm{corr}} = \alpha_x d_{x,i} + \alpha_y d_{y,j} + h_z^2 k_0^2(z_l) -
2(\alpha_x + \alpha_y + 1)$, and inverting $U_l = (V_y \otimes V_x) \bar{U}_l$. -/
theorem eigTSolver_correct {N_x N_y N_z : ℕ} (hNz : 2 ≤ N_z)
    (α_x α_y hzSq : ℂ) (kzSq : Fin N_z → ℂ) (γ_x ζ_x γ_y ζ_y γ_z ζ_z : ℂ)
    (Vx VxInv : Matrix (Fin N_x) (Fin N_x) ℂ) (dx : Fin N_x → ℂ)
    (hVx_invL : VxInv * Vx = 1) (hVx_invR : Vx * VxInv = 1)
    (hVx_diag : VxInv * boundaryTridiag N_x γ_x ζ_x * Vx = Matrix.diagonal dx)
    (Vy VyInv : Matrix (Fin N_y) (Fin N_y) ℂ) (dy : Fin N_y → ℂ)
    (hVy_invL : VyInv * Vy = 1) (hVy_invR : Vy * VyInv = 1)
    (hVy_diag : VyInv * boundaryTridiag N_y γ_y ζ_y * Vy = Matrix.diagonal dy)
    (U Y : Fin N_z × (Fin N_y × Fin N_x) → ℂ) :
    let A_p := precondMat3D N_x N_y N_z α_x α_y hzSq kzSq γ_x ζ_x γ_y ζ_y γ_z ζ_z
    let T := Vy ⊗ₖ Vx
    let TInv := VyInv ⊗ₖ VxInv
    let Ubar : Fin N_z → Fin N_y × Fin N_x → ℂ := fun l ↦ TInv *ᵥ sliceAt U l
    let Ybar : Fin N_z → Fin N_y × Fin N_x → ℂ := fun l ↦ TInv *ᵥ sliceAt Y l
    let bbar : Fin N_x → Fin N_y → Fin N_z → ℂ := fun i j l ↦
      α_x * dx i + α_y * dy j + hzSq * kzSq l - 2 * (α_x + α_y + 1)
    A_p *ᵥ U = Y ↔
      (∀ l : Fin N_z, sliceAt U l = T *ᵥ Ubar l) ∧
      (∀ (i : Fin N_x) (j : Fin N_y) (l : Fin N_z),
        (if h0 : l.1 = 0 then
          (γ_z + bbar i j l) * Ubar l (j, i) + ζ_z * Ubar ⟨l.1 + 1, by omega⟩ (j, i)
        else if hlast : l.1 + 1 = N_z then
          ζ_z * Ubar ⟨l.1 - 1, by omega⟩ (j, i) + (γ_z + bbar i j l) * Ubar l (j, i)
        else
          Ubar ⟨l.1 - 1, by omega⟩ (j, i) + bbar i j l * Ubar l (j, i) +
            Ubar ⟨l.1 + 1, by omega⟩ (j, i)) = Ybar l (j, i)) := by
  intro A_p T TInv Ubar Ybar bbar
  have hTTInv : T * TInv = 1 := by
    dsimp [T, TInv]
    rw [← Matrix.mul_kronecker_mul, hVy_invR, hVx_invR, kronecker_one_one]
  have hTInvT : TInv * T = 1 := by
    dsimp [T, TInv]
    rw [← Matrix.mul_kronecker_mul, hVy_invL, hVx_invL, kronecker_one_one]
  have hinv_slice : ∀ l : Fin N_z, sliceAt U l = T *ᵥ Ubar l := by
    intro l
    dsimp [Ubar]
    rw [Matrix.mulVec_mulVec, hTTInv, Matrix.one_mulVec]
  have hiff :=
    precondMat3D_mulVec_iff_blockTridiag hNz α_x α_y hzSq kzSq γ_x ζ_x γ_y ζ_y γ_z ζ_z U Y
  simp only at hiff
  rw [hiff]
  constructor
  · intro hblocks
    refine ⟨hinv_slice, fun i j l ↦ ?_⟩
    have hmul := congr_arg (fun v ↦ (TInv *ᵥ v) (j, i)) (hblocks l)
    have hB_conj : ∀ m : Fin N_z,
        TInv *ᵥ (precondBlockOp N_x N_y α_x α_y hzSq (kzSq m) γ_x ζ_x γ_y ζ_y *ᵥ sliceAt U m) =
          precondDiagBlockOp N_x N_y α_x α_y hzSq (kzSq m) dx dy *ᵥ Ubar m := by
      intro m
      rw [hinv_slice m, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      exact horizontalBlock_diagonalization α_x α_y hzSq (kzSq m) γ_x ζ_x γ_y ζ_y
        Vx VxInv dx hVx_invL hVx_diag Vy VyInv dy hVy_invL hVy_diag
    split_ifs at hmul ⊢ with h0 hlast
    · simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hB_conj, precondDiagBlockOp_mulVec] at hmul
      dsimp [Ubar, Ybar, bbar] at hmul ⊢
      linear_combination hmul
    · simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hB_conj, precondDiagBlockOp_mulVec] at hmul
      dsimp [Ubar, Ybar, bbar] at hmul ⊢
      linear_combination hmul
    · simp only [Matrix.mulVec_add, Pi.add_apply,
        hB_conj, precondDiagBlockOp_mulVec] at hmul
      dsimp [Ubar, Ybar, bbar] at hmul ⊢
      linear_combination hmul
  · rintro ⟨_, htridiag⟩ l
    have hBT : ∀ m : Fin N_z,
        precondBlockOp N_x N_y α_x α_y hzSq (kzSq m) γ_x ζ_x γ_y ζ_y * T =
          T * precondDiagBlockOp N_x N_y α_x α_y hzSq (kzSq m) dx dy := by
      intro m
      have hconj := horizontalBlock_diagonalization α_x α_y hzSq (kzSq m) γ_x ζ_x γ_y ζ_y
        Vx VxInv dx hVx_invL hVx_diag Vy VyInv dy hVy_invL hVy_diag
      calc
        precondBlockOp N_x N_y α_x α_y hzSq (kzSq m) γ_x ζ_x γ_y ζ_y * T
          = (T * TInv) * (precondBlockOp N_x N_y α_x α_y hzSq (kzSq m) γ_x ζ_x γ_y ζ_y * T) := by
              rw [hTTInv, Matrix.one_mul]
        _ = T * (TInv * precondBlockOp N_x N_y α_x α_y hzSq (kzSq m) γ_x ζ_x γ_y ζ_y * T) := by
              simp only [Matrix.mul_assoc]
        _ = T * precondDiagBlockOp N_x N_y α_x α_y hzSq (kzSq m) dx dy := by rw [hconj]
    have hslice_bar : ∀ m : Fin N_z, sliceAt U m = T *ᵥ Ubar m := hinv_slice
    have hY_slice : sliceAt Y l = T *ᵥ Ybar l := by
      dsimp [Ybar]
      rw [Matrix.mulVec_mulVec, hTTInv, Matrix.one_mulVec]
    rw [hY_slice]
    split_ifs with h0 hlast
    · have hvec :
          (γ_z • Ubar l + precondDiagBlockOp N_x N_y α_x α_y hzSq (kzSq l) dx dy *ᵥ Ubar l) +
            ζ_z • Ubar ⟨l.1 + 1, by omega⟩ = Ybar l := by
        ext ⟨j, i⟩
        have hij := htridiag i j l
        simp only [h0, ↓reduceDIte] at hij
        simp only [h0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, precondDiagBlockOp_mulVec]
        dsimp [bbar] at hij
        linear_combination hij
      rw [hslice_bar l, hslice_bar ⟨l.1 + 1, by omega⟩,
        Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_mulVec (Ubar l), hBT l, ← Matrix.mulVec_mulVec (Ubar l),
        ← hvec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    · have hvec :
          ζ_z • Ubar ⟨l.1 - 1, by omega⟩ +
            (γ_z • Ubar l + precondDiagBlockOp N_x N_y α_x α_y hzSq (kzSq l) dx dy *ᵥ Ubar l) =
            Ybar l := by
        ext ⟨j, i⟩
        have hij := htridiag i j l
        simp only [h0, hlast, ↓reduceDIte] at hij
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, precondDiagBlockOp_mulVec]
        dsimp [bbar] at hij
        linear_combination hij
      rw [hslice_bar l, hslice_bar ⟨l.1 - 1, by omega⟩,
        Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_mulVec (Ubar l), hBT l, ← Matrix.mulVec_mulVec (Ubar l),
        ← hvec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    · have hvec :
          Ubar ⟨l.1 - 1, by omega⟩ +
            precondDiagBlockOp N_x N_y α_x α_y hzSq (kzSq l) dx dy *ᵥ Ubar l +
            Ubar ⟨l.1 + 1, by omega⟩ = Ybar l := by
        ext ⟨j, i⟩
        have hij := htridiag i j l
        simp only [h0, hlast, ↓reduceDIte] at hij
        simp only [Pi.add_apply, precondDiagBlockOp_mulVec]
        dsimp [bbar] at hij
        linear_combination hij
      rw [hslice_bar ⟨l.1 - 1, by omega⟩, hslice_bar l, hslice_bar ⟨l.1 + 1, by omega⟩,
        Matrix.mulVec_mulVec (Ubar l), hBT l, ← Matrix.mulVec_mulVec (Ubar l),
        ← hvec, Matrix.mulVec_add, Matrix.mulVec_add]

/-- **Erratum counterexample (line 498 anisotropic diagonal weight omission)**: on an anisotropic
grid ($\alpha_x = 4, \alpha_y = 1$) with $d_{x,0} = 1, d_{y,0} = 0$, the exact diagonal entry of
$\bar{B}_l$ from Eq. differs by $3 \ne 0$ from the unweighted formula
$d_{x,0} + d_{y,0} + h_z^2 k_0^2(z_l) - 2(\alpha_x + \alpha_y + 1)$ printed at line 498. -/
theorem anisotropic_diag_entry_discrepancy :
    let α_x : ℂ := 4
    let α_y : ℂ := 1
    let hzSq : ℂ := 1
    let kzSq : ℂ := 1
    let dx : Fin 1 → ℂ := fun _ ↦ 1
    let dy : Fin 1 → ℂ := fun _ ↦ 0
    let bbar_exact : ℂ := α_x * dx 0 + α_y * dy 0 + hzSq * kzSq - 2 * (α_x + α_y + 1)
    let bbar_paper498 : ℂ := dx 0 + dy 0 + hzSq * kzSq - 2 * (α_x + α_y + 1)
    (precondDiagBlockOp 1 1 α_x α_y hzSq kzSq dx dy) (0, 0) (0, 0) = bbar_exact ∧
      bbar_exact ≠ bbar_paper498 := by
  intro α_x α_y hzSq kzSq dx dy bbar_exact bbar_paper498
  refine ⟨?_, ?_⟩
  · have hmul := precondDiagBlockOp_mulVec α_x α_y hzSq kzSq dx dy (fun _ ↦ 1) 0 0
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, mul_one] at hmul
    exact hmul
  · dsimp [bbar_exact, bbar_paper498, α_x, α_y, hzSq, kzSq, dx, dy]
    norm_num

/-- **Three-step PFFT solver algebraic identity**: if
$A_p^F \Theta = Y$, $A_p W = (A_p^F - A_p)\Theta$, and
$A_p^F U = Y + (A_p^F - A_p)(\Theta + W)$, then $A_p^F U = A_p^F (\Theta + W)$ and
$A_p (\Theta + W) = Y$; when $A_p^F$ is invertible, $U = \Theta + W$ and $A_p U = Y$. -/
theorem pfftSolver_correct {n : Type*} [Fintype n] [DecidableEq n]
    (A_p A_pF : Matrix n n ℂ) (Y Θ W U : n → ℂ)
    (h1 : A_pF *ᵥ Θ = Y)
    (h2 : A_p *ᵥ W = (A_pF - A_p) *ᵥ Θ)
    (h3 : A_pF *ᵥ U = Y + (A_pF - A_p) *ᵥ (Θ + W)) :
    A_pF *ᵥ U = A_pF *ᵥ (Θ + W) ∧
      A_p *ᵥ (Θ + W) = Y ∧
      (IsUnit A_pF → U = Θ + W ∧ A_p *ᵥ U = Y) := by
  have h2' : A_p *ᵥ W = A_pF *ᵥ Θ - A_p *ᵥ Θ := by
    rw [h2, Matrix.sub_mulVec]
  have hAp_sum : A_p *ᵥ (Θ + W) = Y := by
    rw [Matrix.mulVec_add, h2']
    ext i
    have h1i := congr_fun h1 i
    simp only [Pi.add_apply, Pi.sub_apply]
    linear_combination h1i
  have hApF_U : A_pF *ᵥ U = A_pF *ᵥ (Θ + W) := by
    rw [h3, Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_add]
    ext i
    have h1i := congr_fun h1 i
    have h2i := congr_fun h2' i
    simp only [Pi.add_apply, Pi.sub_apply] at h1i h2i ⊢
    linear_combination -h1i - h2i
  refine ⟨hApF_U, hAp_sum, fun hunit ↦ ?_⟩
  have hdet : IsUnit A_pF.det := A_pF.isUnit_iff_isUnit_det.mp hunit
  have hU_eq : U = Θ + W := by
    calc
      U = (1 : Matrix n n ℂ) *ᵥ U := (Matrix.one_mulVec U).symm
      _ = (A_pF⁻¹ * A_pF) *ᵥ U := by rw [Matrix.nonsing_inv_mul _ hdet]
      _ = A_pF⁻¹ *ᵥ (A_pF *ᵥ U) := (Matrix.mulVec_mulVec U A_pF⁻¹ A_pF).symm
      _ = A_pF⁻¹ *ᵥ (A_pF *ᵥ (Θ + W)) := by rw [hApF_U]
      _ = (A_pF⁻¹ * A_pF) *ᵥ (Θ + W) := Matrix.mulVec_mulVec (Θ + W) A_pF⁻¹ A_pF
      _ = (1 : Matrix n n ℂ) *ᵥ (Θ + W) := by rw [Matrix.nonsing_inv_mul _ hdet]
      _ = Θ + W := Matrix.one_mulVec _
  exact ⟨hU_eq, hU_eq ▸ hAp_sum⟩

private lemma dirichlet_sub_boundaryTridiag {N : ℕ} (γ ζ : ℂ) (i j : Fin N) :
    (dirichletTridiag N - boundaryTridiag N γ ζ) i j =
      if i.1 = 0 then
        if j.1 = 0 then -γ else if j.1 = 1 then 1 - ζ else 0
      else if i.1 + 1 = N then
        if j.1 + 1 = N then -γ else if j.1 + 2 = N then 1 - ζ else 0
      else 0 := by
  have hilt : i.1 < N := i.2
  have hjlt : j.1 < N := j.2
  rw [Matrix.sub_apply, ← boundaryTridiag_zero_one]
  simp only [boundaryTridiag, Matrix.of_apply]
  by_cases hi0 : i.1 = 0
  · simp only [hi0, ↓reduceIte]
    split_ifs <;> ring
  · by_cases hilast : i.1 + 1 = N
    · simp only [hi0, hilast, ↓reduceIte]
      split_ifs <;> ring
    · simp only [hi0, hilast, ↓reduceIte, sub_self]

/-- **Boundary support of $(A_p^F - A_p)\Theta$ (lines 535–548)**: on grids with
$N_x, N_y \ge 4$, each horizontal slice $Y_l = ((A_p^F - A_p)\Theta)_l$ decomposes as
$Y_l = \Theta_l^x + \Theta_l^y$, where $\Theta_l^x$ is supported on the boundary columns
$i \in \{0, N_x - 1\}$ (coupling layers $i \in \{0, 1, N_x - 2, N_x - 1\}$) and $\Theta_l^y$
is supported on the boundary rows $j \in \{0, N_y - 1\}$ (coupling layers
$j \in \{0, 1, N_y - 2, N_y - 1\}$). -/
theorem precondDiff_boundary_layers {N_x N_y N_z : ℕ} (hNx : 4 ≤ N_x) (hNy : 4 ≤ N_y)
    (α_x α_y hzSq : ℂ) (kzSq : Fin N_z → ℂ) (γ_x ζ_x γ_y ζ_y γ_z ζ_z : ℂ)
    (Θ : Fin N_z × (Fin N_y × Fin N_x) → ℂ) (l : Fin N_z) (j : Fin N_y) (i : Fin N_x) :
    let A_p := precondMat3D N_x N_y N_z α_x α_y hzSq kzSq γ_x ζ_x γ_y ζ_y γ_z ζ_z
    let A_pF := fftPrecondMat3D N_x N_y N_z α_x α_y hzSq kzSq γ_z ζ_z
    let Θx : ℂ :=
      if i.1 = 0 then
        α_x * (-γ_x * Θ (l, (j, ⟨0, by omega⟩)) + (1 - ζ_x) * Θ (l, (j, ⟨1, by omega⟩)))
      else if i.1 + 1 = N_x then
        α_x * (-γ_x * Θ (l, (j, ⟨N_x - 1, by omega⟩)) +
          (1 - ζ_x) * Θ (l, (j, ⟨N_x - 2, by omega⟩)))
      else 0
    let Θy : ℂ :=
      if j.1 = 0 then
        α_y * (-γ_y * Θ (l, (⟨0, by omega⟩, i)) + (1 - ζ_y) * Θ (l, (⟨1, by omega⟩, i)))
      else if j.1 + 1 = N_y then
        α_y * (-γ_y * Θ (l, (⟨N_y - 1, by omega⟩, i)) +
          (1 - ζ_y) * Θ (l, (⟨N_y - 2, by omega⟩, i)))
      else 0
    ((A_pF - A_p) *ᵥ Θ) (l, (j, i)) = Θx + Θy := by
  intro A_p A_pF Θx Θy
  have hDiff_entry : ∀ (m : Fin N_z) (j' : Fin N_y) (i' : Fin N_x),
      (A_pF - A_p) (l, (j, i)) (m, (j', i')) =
        if l = m then
          α_y * ((dirichletTridiag N_y - boundaryTridiag N_y γ_y ζ_y) j j') *
            (if i = i' then 1 else 0) +
          α_x * (if j = j' then 1 else 0) *
            ((dirichletTridiag N_x - boundaryTridiag N_x γ_x ζ_x) i i')
        else 0 := by
    intro m j' i'
    simp only [A_pF, fftPrecondMat3D, A_p, precondMat3D, boundaryTridiag_zero_one,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases hlm : l = m
    · subst hlm
      simp only [↓reduceIte, one_mul]
      ring
    · simp [hlm]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [hDiff_entry]
  rw [Finset.sum_eq_single l]
  · simp only [↓reduceIte, add_mul, Finset.sum_add_distrib]
    have hy_sum :
        (∑ j' : Fin N_y, ∑ i' : Fin N_x,
          α_y * (dirichletTridiag N_y - boundaryTridiag N_y γ_y ζ_y) j j' *
            (if i = i' then (1 : ℂ) else 0) * Θ (l, (j', i'))) = Θy := by
      have hinner : ∀ j' : Fin N_y,
          (∑ i' : Fin N_x,
            α_y * (dirichletTridiag N_y - boundaryTridiag N_y γ_y ζ_y) j j' *
              (if i = i' then (1 : ℂ) else 0) * Θ (l, (j', i'))) =
          α_y * (dirichletTridiag N_y - boundaryTridiag N_y γ_y ζ_y) j j' *
            Θ (l, (j', i)) := by
        intro j'
        rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hii'; simp [Ne.symm hii']
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      simp_rw [hinner, dirichlet_sub_boundaryTridiag]
      dsimp [Θy]
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceIte]
        let j0 : Fin N_y := ⟨0, by omega⟩
        let j1 : Fin N_y := ⟨1, by omega⟩
        have hne : j0 ≠ j1 := by intro h; simp [j0, j1, Fin.ext_iff] at h
        rw [← Finset.sum_subset (Finset.subset_univ ({j0, j1} : Finset (Fin N_y)))]
        · rw [Finset.sum_pair hne]
          simp only [j0, j1, ↓reduceIte, one_ne_zero]
          ring
        · intro j' _ hm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          have h0' : j'.1 ≠ 0 := fun h ↦ hm.1 (Fin.ext h)
          have h1' : j'.1 ≠ 1 := fun h ↦ hm.2 (Fin.ext h)
          simp [h0', h1']
      · by_cases hjlast : j.1 + 1 = N_y
        · simp only [hj0, hjlast, ↓reduceIte]
          let jlast : Fin N_y := ⟨N_y - 1, by omega⟩
          let jpen : Fin N_y := ⟨N_y - 2, by omega⟩
          have hne : jlast ≠ jpen := by
            intro h; simp [jlast, jpen, Fin.ext_iff] at h; omega
          rw [← Finset.sum_subset (Finset.subset_univ ({jlast, jpen} : Finset (Fin N_y)))]
          · rw [Finset.sum_pair hne]
            have h1a : jlast.1 + 1 = N_y := by dsimp [jlast]; omega
            have h1b : ¬(jpen.1 + 1 = N_y) := by dsimp [jpen]; omega
            have h2b : jpen.1 + 2 = N_y := by dsimp [jpen]; omega
            simp only [h1a, h1b, h2b, ↓reduceIte]
            ring
          · intro j' _ hm
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
            have hlast' : ¬(j'.1 + 1 = N_y) := fun h ↦ hm.1 (Fin.ext (by dsimp [jlast]; omega))
            have hpen' : ¬(j'.1 + 2 = N_y) := fun h ↦ hm.2 (Fin.ext (by dsimp [jpen]; omega))
            simp [hlast', hpen']
        · simp only [hj0, hjlast, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]
    have hx_sum :
        (∑ j' : Fin N_y, ∑ i' : Fin N_x,
          α_x * (if j = j' then (1 : ℂ) else 0) *
            (dirichletTridiag N_x - boundaryTridiag N_x γ_x ζ_x) i i' *
            Θ (l, (j', i'))) = Θx := by
      rw [Finset.sum_comm]
      have hinner : ∀ i' : Fin N_x,
          (∑ j' : Fin N_y,
            α_x * (if j = j' then (1 : ℂ) else 0) *
              (dirichletTridiag N_x - boundaryTridiag N_x γ_x ζ_x) i i' *
              Θ (l, (j', i'))) =
          α_x * (dirichletTridiag N_x - boundaryTridiag N_x γ_x ζ_x) i i' *
            Θ (l, (j, i')) := by
        intro i'
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hjj'; simp [Ne.symm hjj']
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      simp_rw [hinner, dirichlet_sub_boundaryTridiag]
      dsimp [Θx]
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceIte]
        let i0 : Fin N_x := ⟨0, by omega⟩
        let i1 : Fin N_x := ⟨1, by omega⟩
        have hne : i0 ≠ i1 := by intro h; simp [i0, i1, Fin.ext_iff] at h
        rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin N_x)))]
        · rw [Finset.sum_pair hne]
          simp only [i0, i1, ↓reduceIte, one_ne_zero]
          ring
        · intro i' _ hm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          have h0' : i'.1 ≠ 0 := fun h ↦ hm.1 (Fin.ext h)
          have h1' : i'.1 ≠ 1 := fun h ↦ hm.2 (Fin.ext h)
          simp [h0', h1']
      · by_cases hilast : i.1 + 1 = N_x
        · simp only [hi0, hilast, ↓reduceIte]
          let ilast : Fin N_x := ⟨N_x - 1, by omega⟩
          let ipen : Fin N_x := ⟨N_x - 2, by omega⟩
          have hne : ilast ≠ ipen := by
            intro h; simp [ilast, ipen, Fin.ext_iff] at h; omega
          rw [← Finset.sum_subset (Finset.subset_univ ({ilast, ipen} : Finset (Fin N_x)))]
          · rw [Finset.sum_pair hne]
            have h1a : ilast.1 + 1 = N_x := by dsimp [ilast]; omega
            have h1b : ¬(ipen.1 + 1 = N_x) := by dsimp [ipen]; omega
            have h2b : ipen.1 + 2 = N_x := by dsimp [ipen]; omega
            simp only [h1a, h1b, h2b, ↓reduceIte]
            ring
          · intro i' _ hm
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
            have hlast' : ¬(i'.1 + 1 = N_x) := fun h ↦ hm.1 (Fin.ext (by dsimp [ilast]; omega))
            have hpen' : ¬(i'.1 + 2 = N_x) := fun h ↦ hm.2 (Fin.ext (by dsimp [ipen]; omega))
            simp [hlast', hpen']
        · simp only [hi0, hilast, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]
    rw [hy_sum, hx_sum, add_comm]
  · intro m _ hml
    simp [Ne.symm hml]
  · intro hmem; exact absurd (Finset.mem_univ l) hmem

/-- **Erratum counterexample (lines 538–548 boundary-layer placement)**: on a $4 \times 4 \times 2$
grid with $\alpha_x = \alpha_y = 1$, $\gamma_x = \gamma_y = \gamma_z = 0$, $\zeta_x = 2$,
$\zeta_y = \zeta_z = 1$, and $\Theta = \mathbf{e}_{(0,0,1)}$, the true residual entry
$((A_p^F - A_p)\Theta)_{0,0,0}$ equals $-1 \ne 0$, whereas the uncoupled formula
$-\gamma_x \Theta_{0,0,0} - \gamma_y \Theta_{0,0,0}$ printed at lines 539–544 evaluates to $0$. -/
theorem precondDiff_boundary_discrepancy_counterexample :
    let A_p := precondMat3D 4 4 2 1 1 1 (fun _ ↦ 0) 0 2 0 1 0 1
    let A_pF := fftPrecondMat3D 4 4 2 1 1 1 (fun _ ↦ 0) 0 1
    let Θ : Fin 2 × (Fin 4 × Fin 4) → ℂ := fun idx ↦ if idx = (0, (0, 1)) then 1 else 0
    ((A_pF - A_p) *ᵥ Θ) (0, (0, 0)) = -1 ∧
      (-((0 : ℂ) * Θ (0, (0, 0))) + -((0 : ℂ) * Θ (0, (0, 0)))) = 0 := by
  intro A_p A_pF Θ
  refine ⟨?_, by simp⟩
  rw [precondDiff_boundary_layers (by omega) (by omega)]
  simp only [Θ, Fin.val_zero, ↓reduceIte, neg_zero, zero_mul, zero_add, one_mul]
  have h10 : ((0 : Fin 2), ((0 : Fin 4), (⟨1, by omega⟩ : Fin 4))) = (0, (0, 1)) := rfl
  have h01 : ((0 : Fin 2), ((⟨1, by omega⟩ : Fin 4), (0 : Fin 4))) ≠ (0, (0, 1)) := by decide
  simp only [h10, h01, ↓reduceIte]
  norm_num

/-- **Sparse forward boundary transform (Steps 1–2, lines 551–555)**: when $Y_l$ vanishes on the
interior $\{2 \le i \le N_x - 3\} \times \{2 \le j \le N_y - 3\}$ ($N_x, N_y \ge 4$), the full 2D
transform $\bar{Y}_l = (V_y^{-1} \otimes V_x^{-1}) Y_l$ reduces to transforms on the four boundary
rows $m \in \{0, 1, N_y - 2, N_y - 1\}$ and four boundary columns
$\nu \in \{0, 1, N_x - 2, N_x - 1\}$. -/
theorem sparseForwardTransform_eq {N_x N_y : ℕ} (hNx : 4 ≤ N_x) (hNy : 4 ≤ N_y)
    (VxInv : Matrix (Fin N_x) (Fin N_x) ℂ) (VyInv : Matrix (Fin N_y) (Fin N_y) ℂ)
    (Yl : Fin N_y × Fin N_x → ℂ)
    (hsupp : ∀ (j : Fin N_y) (i : Fin N_x),
      2 ≤ j.1 → j.1 + 2 < N_y → 2 ≤ i.1 → i.1 + 2 < N_x → Yl (j, i) = 0)
    (j : Fin N_y) (i : Fin N_x) :
    let By : Finset (Fin N_y) :=
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨N_y - 2, by omega⟩, ⟨N_y - 1, by omega⟩}
    let Bx : Finset (Fin N_x) :=
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨N_x - 2, by omega⟩, ⟨N_x - 1, by omega⟩}
    let IyInt : Finset (Fin N_y) := Finset.univ.filter fun m ↦ 2 ≤ m.1 ∧ m.1 + 2 < N_y
    ((VyInv ⊗ₖ VxInv) *ᵥ Yl) (j, i) =
      (∑ m ∈ By, VyInv j m * (∑ ν : Fin N_x, VxInv i ν * Yl (m, ν))) +
        (∑ ν ∈ Bx, VxInv i ν * (∑ m ∈ IyInt, VyInv j m * Yl (m, ν))) := by
  intro By Bx IyInt
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  have hpartY : (Finset.univ : Finset (Fin N_y)) = By ∪ IyInt := by
    ext m
    simp only [By, IyInt, Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_filter, Fin.ext_iff, true_and, true_iff]
    omega
  have hdisjY : Disjoint By IyInt := by
    rw [Finset.disjoint_left]
    intro m hmB hmI
    simp only [By, IyInt, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Fin.ext_iff] at hmB hmI
    omega
  have hpartX : (Finset.univ : Finset (Fin N_x)) =
      Bx ∪ (Finset.univ.filter fun ν : Fin N_x ↦ 2 ≤ ν.1 ∧ ν.1 + 2 < N_x) := by
    ext ν
    simp only [Bx, Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_filter, Fin.ext_iff, true_and, true_iff]
    omega
  have hdisjX : Disjoint Bx (Finset.univ.filter fun ν : Fin N_x ↦ 2 ≤ ν.1 ∧ ν.1 + 2 < N_x) := by
    rw [Finset.disjoint_left]
    intro ν hB hI
    simp only [Bx, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Fin.ext_iff] at hB hI
    omega
  conv_lhs =>
    rw [hpartY, Finset.sum_union hdisjY]
  have hfirst :
      (∑ m ∈ By, ∑ ν : Fin N_x, VyInv j m * VxInv i ν * Yl (m, ν)) =
        ∑ m ∈ By, VyInv j m * (∑ ν : Fin N_x, VxInv i ν * Yl (m, ν)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ by ring
  have hsecond :
      (∑ m ∈ IyInt, ∑ ν : Fin N_x, VyInv j m * VxInv i ν * Yl (m, ν)) =
        ∑ ν ∈ Bx, VxInv i ν * (∑ m ∈ IyInt, VyInv j m * Yl (m, ν)) := by
    rw [Finset.sum_comm]
    rw [hpartX, Finset.sum_union hdisjX]
    have hzero :
        (∑ ν ∈ Finset.univ.filter (fun ν : Fin N_x ↦ 2 ≤ ν.1 ∧ ν.1 + 2 < N_x),
          ∑ m ∈ IyInt, VyInv j m * VxInv i ν * Yl (m, ν)) = 0 := by
      refine Finset.sum_eq_zero fun ν hν ↦ Finset.sum_eq_zero fun m hm ↦ ?_
      simp only [IyInt, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hν
      rw [hsupp m ν hm.1 hm.2 hν.1 hν.2]
      ring
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hfirst, hsecond]

/-- **Staggered-grid $\zeta_\nu = 1$ sparse forward transform (Step 2*, lines 557–560)**: when
$Y_l$ vanishes on the full interior $\{1 \le i \le N_x - 2\} \times \{1 \le j \le N_y - 2\}$
($N_x, N_y \ge 2$), the transform reduces to the outer boundary rows $m \in \{0, N_y - 1\}$ and
columns $\nu \in \{0, N_x - 1\}$. -/
theorem sparseForwardTransform_zeta_one_eq {N_x N_y : ℕ} (hNx : 2 ≤ N_x) (hNy : 2 ≤ N_y)
    (VxInv : Matrix (Fin N_x) (Fin N_x) ℂ) (VyInv : Matrix (Fin N_y) (Fin N_y) ℂ)
    (Yl : Fin N_y × Fin N_x → ℂ)
    (hsupp : ∀ (j : Fin N_y) (i : Fin N_x),
      1 ≤ j.1 → j.1 + 1 < N_y → 1 ≤ i.1 → i.1 + 1 < N_x → Yl (j, i) = 0)
    (j : Fin N_y) (i : Fin N_x) :
    let By : Finset (Fin N_y) := {⟨0, by omega⟩, ⟨N_y - 1, by omega⟩}
    let Bx : Finset (Fin N_x) := {⟨0, by omega⟩, ⟨N_x - 1, by omega⟩}
    let IyInt : Finset (Fin N_y) := Finset.univ.filter fun m ↦ 1 ≤ m.1 ∧ m.1 + 1 < N_y
    ((VyInv ⊗ₖ VxInv) *ᵥ Yl) (j, i) =
      (∑ m ∈ By, VyInv j m * (∑ ν : Fin N_x, VxInv i ν * Yl (m, ν))) +
        (∑ ν ∈ Bx, VxInv i ν * (∑ m ∈ IyInt, VyInv j m * Yl (m, ν))) := by
  intro By Bx IyInt
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  have hpartY : (Finset.univ : Finset (Fin N_y)) = By ∪ IyInt := by
    ext m
    simp only [By, IyInt, Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_filter, Fin.ext_iff, true_and, true_iff]
    omega
  have hdisjY : Disjoint By IyInt := by
    rw [Finset.disjoint_left]
    intro m hmB hmI
    simp only [By, IyInt, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Fin.ext_iff] at hmB hmI
    omega
  have hpartX : (Finset.univ : Finset (Fin N_x)) =
      Bx ∪ (Finset.univ.filter fun ν : Fin N_x ↦ 1 ≤ ν.1 ∧ ν.1 + 1 < N_x) := by
    ext ν
    simp only [Bx, Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_filter, Fin.ext_iff, true_and, true_iff]
    omega
  have hdisjX : Disjoint Bx (Finset.univ.filter fun ν : Fin N_x ↦ 1 ≤ ν.1 ∧ ν.1 + 1 < N_x) := by
    rw [Finset.disjoint_left]
    intro ν hB hI
    simp only [Bx, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Fin.ext_iff] at hB hI
    omega
  conv_lhs =>
    rw [hpartY, Finset.sum_union hdisjY]
  have hfirst :
      (∑ m ∈ By, ∑ ν : Fin N_x, VyInv j m * VxInv i ν * Yl (m, ν)) =
        ∑ m ∈ By, VyInv j m * (∑ ν : Fin N_x, VxInv i ν * Yl (m, ν)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ by ring
  have hsecond :
      (∑ m ∈ IyInt, ∑ ν : Fin N_x, VyInv j m * VxInv i ν * Yl (m, ν)) =
        ∑ ν ∈ Bx, VxInv i ν * (∑ m ∈ IyInt, VyInv j m * Yl (m, ν)) := by
    rw [Finset.sum_comm]
    rw [hpartX, Finset.sum_union hdisjX]
    have hzero :
        (∑ ν ∈ Finset.univ.filter (fun ν : Fin N_x ↦ 1 ≤ ν.1 ∧ ν.1 + 1 < N_x),
          ∑ m ∈ IyInt, VyInv j m * VxInv i ν * Yl (m, ν)) = 0 := by
      refine Finset.sum_eq_zero fun ν hν ↦ Finset.sum_eq_zero fun m hm ↦ ?_
      simp only [IyInt, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hν
      rw [hsupp m ν hm.1 hm.2 hν.1 hν.2]
      ring
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hfirst, hsecond]

/-- **Sparse inverse boundary transform (`\label{PFFT_INV}`, lines 562–566)**: the three-step
boundary inverse formula recovers $W_l = (V_y \otimes V_x) \bar{W}_l$ on all boundary rows
$j \in \{0, N_y - 1\}$ (Step 1) and boundary columns $i \in \{0, N_x - 1\}$ (Steps 2–3). -/
theorem sparseInverseBoundaryTransform_eq {N_x N_y : ℕ}
    (Vx : Matrix (Fin N_x) (Fin N_x) ℂ) (Vy : Matrix (Fin N_y) (Fin N_y) ℂ)
    (Wbar : Fin N_y × Fin N_x → ℂ) :
    let W := (Vy ⊗ₖ Vx) *ᵥ Wbar
    let s : Fin N_x → Fin N_y → ℂ := fun i j ↦ ∑ m : Fin N_x, Vx i m * Wbar (j, m)
    (∀ (j : Fin N_y) (i : Fin N_x),
      W (j, i) = ∑ ν : Fin N_x, Vx i ν * (∑ m : Fin N_y, Vy j m * Wbar (m, ν))) ∧
    (∀ (i : Fin N_x) (j : Fin N_y),
      W (j, i) = ∑ m : Fin N_y, s i m * Vy j m) := by
  intro W s
  refine ⟨fun j i ↦ ?_, fun i j ↦ ?_⟩
  · simp only [W, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  · simp only [W, s, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν _ ↦ by ring

end Papers.arxiv_2602_07711
