module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lea Fischer, Nicolas R. Gauger, Lisa Kusch,
   "One-Shot Optimization with Additional Inequality Constraints", arXiv:2606.02925v1,
   https://arxiv.org/abs/2606.02925v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02925.SecondOrderBlocks
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second-Order Subdifferential Analysis of the Doubly Augmented Lagrangian

Formalization of Sections 5.3 and 5.4 of Lea Fischer, Nicolas R. Gauger, and Lisa Kusch,
"One-Shot Optimization with Additional Inequality Constraints" (`arXiv:2606.02925`),
building on `Papers.«arxiv-2606.02925».SecondOrderBlocks` (Sections 5.1–5.2), together with
rigorous repairs and counterexamples for omissions in Section 5.

## Main declarations

- **Spectral bounds and Weyl perturbation**:
  - `Papers.«arxiv-2606.02925».minEigenvalue`,
    `Papers.«arxiv-2606.02925».minEigenvalue_pos`,
    `Papers.«arxiv-2606.02925».posDef_add_of_l2_opNorm_lt`,
    `Papers.«arxiv-2606.02925».minEigenvalue_sub_le_of_l2_opNorm_le`.
- **Section 5.3–5.4 (Higher-order remainder $\Phi''_3(D)$ and full generalized Hessian)**:
  - `Papers.«arxiv-2606.02925».phiThreeHessian`,
    `Papers.«arxiv-2606.02925».hTildeThreePhi`,
    `Papers.«arxiv-2606.02925».l2_opNorm_phiThreeHessian_le`,
    `Papers.«arxiv-2606.02925».l2_opNorm_hTildeThreePhi_le`.
  - `Papers.«arxiv-2606.02925».posDef_fullHessian_of_norm_lt`,
    `Papers.«arxiv-2606.02925».posDef_fullHessian_phiThree_of_z_norm_lt`,
    `Papers.«arxiv-2606.02925».exists_nhds_posDef_fullHessian_of_z_eq_zero`.
- **Source discrepancy counterexamples**:
  - `Papers.«arxiv-2606.02925».erratum_H1_missing_reduced_hessian`.
  - `Papers.«arxiv-2606.02925».erratum_fullhessian_strictly_active_counterexample`.
  - `Papers.«arxiv-2606.02925».erratum_true_hessian_inactive_indefinite`,
    `Papers.«arxiv-2606.02925».erratum_doublyAugLagReduced_not_localMin_inactive`.

## Source correspondence

Anchored to `main.tex` (Sections 5.3–5.4):
- Sections 5.1–5.2 are formalized in `Papers/arxiv-2606.02925/SecondOrderBlocks.lean`
  and re-exported here.
- Section 5.3–5.4 (`\label{thm:fullhessian}`): `phiThreeHessian`, `hTildeThreePhi`,
  `l2_opNorm_hTildeThreePhi_le`, and repaired Weyl perturbation results
  `posDef_fullHessian_of_norm_lt` and `exists_nhds_posDef_fullHessian_of_z_eq_zero`.

## Formalization notes

1. Proposition 4 and Theorem 2 omit the second-order sufficiency hypothesis
   $H_{\mathrm{red}} \succ 0$ on the reduced design Hessian (witnessed by
   `erratum_H1_missing_reduced_hessian`).
2. Theorem 3 assumes $\|z\| = \|\alpha k(y,u) + \mu\|$ becomes arbitrarily small in a
   neighborhood of any solution; at a strictly active KKT point ($k = 0$, $\mu^* > 0$),
   $\|z^*\| = \|\mu^*\| > 0$ does not vanish (witnessed by
   `erratum_fullhessian_strictly_active_counterexample`). Moreover, the full quadratic Hessian
   of $\mathcal{L}^a_{\mathrm{red}}$ including the $(\beta/2)\|\nabla_y \mathcal{L}\|^2$
   multiplier cross-terms is indefinite for $D = 0$ (witnessed by
   `erratum_true_hessian_inactive_indefinite` and
   `erratum_doublyAugLagReduced_not_localMin_inactive`).
-/

@[expose] public section

namespace Papers.arxiv_2606_02925

open Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

/-! ### Spectral Lower Bounds and Weyl Perturbation Lemmas -/

section SpectralWeyl

/-- Minimum eigenvalue of a real Hermitian matrix (defaulting to `1` on empty index types). -/
noncomputable def minEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) : ℝ :=
  if h : 0 < Fintype.card ι then
    Finset.univ.inf' (Finset.card_pos.mp (by simpa using h)) hA.eigenvalues
  else 1

lemma minEigenvalue_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    minEigenvalue A hA =
      if h : 0 < Fintype.card ι then
        Finset.univ.inf' (Finset.card_pos.mp (by simpa using h)) hA.eigenvalues
      else 1 :=
  rfl

/-- For a positive definite matrix, `minEigenvalue` is strictly positive. -/
theorem minEigenvalue_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    0 < minEigenvalue A hA.isHermitian := by
  rw [minEigenvalue_def]
  split_ifs with hne
  · rw [Finset.lt_inf'_iff]
    intro i _
    exact hA.eigenvalues_pos i
  · exact zero_lt_one

/-- Every eigenvalue of a Hermitian matrix is bounded below by `minEigenvalue`. -/
theorem minEigenvalue_le_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    minEigenvalue A hA ≤ hA.eigenvalues i := by
  have hne : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [minEigenvalue_def, dite_eq_left hne]
  exact Finset.inf'_le hA.eigenvalues (Finset.mem_univ i)

/-- Spectral shift `A - (minEigenvalue A) • I` is positive semidefinite for any Hermitian
matrix `A`. -/
theorem posSemidef_sub_minEigenvalue_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (A - minEigenvalue A hA • (1 : Matrix ι ι ℝ)).PosSemidef := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  have hUU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    have hs := hA.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hdiag : Matrix.diagonal hA.eigenvalues -
      minEigenvalue A hA • (1 : Matrix ι ι ℝ) =
      Matrix.diagonal (fun i ↦ hA.eigenvalues i - minEigenvalue A hA) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hsub : A - minEigenvalue A hA • (1 : Matrix ι ι ℝ) =
      U * Matrix.diagonal (fun i ↦ hA.eigenvalues i - minEigenvalue A hA) * Uᵀ := by
    calc A - minEigenvalue A hA • (1 : Matrix ι ι ℝ)
        = U * Matrix.diagonal hA.eigenvalues * Uᵀ -
            U * (minEigenvalue A hA • (1 : Matrix ι ι ℝ)) * Uᵀ := by
          conv_lhs => lhs; rw [hspec]
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
      _ = U * (Matrix.diagonal hA.eigenvalues -
            minEigenvalue A hA • (1 : Matrix ι ι ℝ)) * Uᵀ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal (fun i ↦ hA.eigenvalues i - minEigenvalue A hA) * Uᵀ := by
          rw [hdiag]
  rw [hsub]
  have hdiag_psd : (Matrix.diagonal (fun i ↦ hA.eigenvalues i - minEigenvalue A hA)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (minEigenvalue_le_eigenvalues hA i)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag_psd.mul_mul_conjTranspose_same U

/-- Uniform Rayleigh quotient lower bound $\lambda_{\min}(A) \|v\|^2 \le v^\top A v$. -/
theorem minEigenvalue_mul_dotProduct_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (v : ι → ℝ) :
    minEigenvalue A hA * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by
  have hpsd := (posSemidef_sub_minEigenvalue_smul_one hA).dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at hpsd
  linarith

/-- Adding any positive semidefinite matrix preserves the lower eigenvalue bound
$\lambda_{\min}(A) \le \lambda_i(A + B)$. -/
theorem minEigenvalue_le_eigenvalues_add_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.PosSemidef) (i : ι) :
    minEigenvalue A hA ≤ (hA.add hB.isHermitian).eigenvalues i := by
  let hAB := hA.add hB.isHermitian
  let v : ι → ℝ := (hAB.eigenvectorBasis i).ofLp
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 := congrArg (· ^ 2) (hAB.eigenvectorBasis.orthonormal.1 i)
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [v, dotProduct, sq] using h1
  have hv_eig : (A + B) *ᵥ v = hAB.eigenvalues i • v := by
    simpa [v] using hAB.mulVec_eigenvectorBasis i
  have h1 := minEigenvalue_mul_dotProduct_le hA v
  rw [hv_norm, mul_one] at h1
  have h2 : 0 ≤ v ⬝ᵥ (B *ᵥ v) := by simpa using hB.dotProduct_mulVec_nonneg v
  have h3 : v ⬝ᵥ ((A + B) *ᵥ v) = hAB.eigenvalues i := by
    rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
  rw [Matrix.add_mulVec, dotProduct_add] at h3
  linarith

/-- Weyl's eigenvalue perturbation theorem for positive definiteness: if `A` is positive definite,
`B` is positive semidefinite, and `E` is Hermitian with $\|E\|_2 < \lambda_{\min}(A)$, then
`A + B + E` is positive definite. -/
theorem posDef_add_of_l2_opNorm_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B E : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosSemidef) (hE : E.IsHermitian)
    (hnorm : ‖E‖ < minEigenvalue A hA.isHermitian) :
    (A + B + E).PosDef := by
  let hAB := hA.isHermitian.add hB.isHermitian
  let hABE := hAB.add hE
  rw [hABE.posDef_iff_eigenvalues_pos]
  intro i
  let k : Fin (Fintype.card ι) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm i
  have hweyl := hABE.abs_eigenvalues₀_sub_le_norm hAB k
  have hdiff : A + B + E - (A + B) = E := add_sub_cancel_left (A + B) E
  rw [hdiff] at hweyl
  have hle : minEigenvalue A hA.isHermitian ≤ hAB.eigenvalues₀ k := by
    simpa [Matrix.IsHermitian.eigenvalues, Equiv.apply_symm_apply] using
      minEigenvalue_le_eigenvalues_add_posSemidef hA.isHermitian hB
        (Fintype.equivOfCardEq (Fintype.card_fin _) k)
  have heig : hABE.eigenvalues i = hABE.eigenvalues₀ k := rfl
  rw [heig]
  linarith [(abs_le.mp hweyl).1]

/-- Quantitative spectral perturbation bound for `minEigenvalue`: if `A` is Hermitian and
$\|A - A_0\|_2 \le \delta$, then $\lambda_{\min}(A_0) - \delta \le \lambda_{\min}(A)$. -/
theorem minEigenvalue_sub_le_of_l2_opNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A₀ A : Matrix ι ι ℝ} (hA₀ : A₀.IsHermitian) (hA : A.IsHermitian) {δ : ℝ}
    (hdist : ‖A - A₀‖ ≤ δ) :
    minEigenvalue A₀ hA₀ - δ ≤ minEigenvalue A hA := by
  rw [minEigenvalue_def]
  split_ifs with hne
  · rw [minEigenvalue_def, dite_eq_left hne, Finset.le_inf'_iff]
    intro i _
    let k : Fin (Fintype.card ι) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm i
    have hweyl := hA.abs_eigenvalues₀_sub_le_norm hA₀ k
    have hle : minEigenvalue A₀ hA₀ ≤ hA₀.eigenvalues₀ k := by
      simpa [Matrix.IsHermitian.eigenvalues, Equiv.apply_symm_apply] using
        minEigenvalue_le_eigenvalues hA₀ (Fintype.equivOfCardEq (Fintype.card_fin _) k)
    rw [minEigenvalue_def, dite_eq_left hne] at hle
    have heig : hA.eigenvalues i = hA.eigenvalues₀ k := rfl
    rw [heig]
    linarith [(abs_le.mp hweyl).1]
  · rw [minEigenvalue_def, dite_eq_right hne]
    linarith [(norm_nonneg (A - A₀)).trans hdist]

end SpectralWeyl

/-! ### Section 5.3–5.4: Higher-Order Remainder $\Phi''_3(D)$ and Full Generalized Hessian -/

section HigherOrderRemainder

/-- Higher-order inequality remainder $\Phi''_3(D)$ on the $(y, u, \mu)$-variables:
$\begin{pmatrix} (\nabla_y k_y^\top) D z & (\nabla_u k_y^\top) D z & 0 \\
(\nabla_y k_u^\top) D z & (\nabla_u k_u^\top) D z & 0 \\
0 & 0 & 0 \end{pmatrix}$. -/
def phiThreeHessian {m n r : ℕ}
    (k_yy : Fin r → Matrix (Fin m) (Fin m) ℝ)
    (k_yu : Fin r → Matrix (Fin m) (Fin n) ℝ)
    (k_uy : Fin r → Matrix (Fin n) (Fin m) ℝ)
    (k_uu : Fin r → Matrix (Fin n) (Fin n) ℝ)
    (d z : Fin r → ℝ) :
    Matrix (PhiHessianIdx m n r) (PhiHessianIdx m n r) ℝ :=
  let w := Matrix.diagonal d *ᵥ z
  blockMatrix3
    (∑ l : Fin r, w l • k_yy l) (∑ l : Fin r, w l • k_yu l) 0
    (∑ l : Fin r, w l • k_uy l) (∑ l : Fin r, w l • k_uu l) 0
    0 0 0

lemma phiThreeHessian_def {m n r : ℕ}
    (k_yy : Fin r → Matrix (Fin m) (Fin m) ℝ)
    (k_yu : Fin r → Matrix (Fin m) (Fin n) ℝ)
    (k_uy : Fin r → Matrix (Fin n) (Fin m) ℝ)
    (k_uu : Fin r → Matrix (Fin n) (Fin n) ℝ)
    (d z : Fin r → ℝ) :
    phiThreeHessian k_yy k_yu k_uy k_uu d z =
      let w := Matrix.diagonal d *ᵥ z
      blockMatrix3
        (∑ l : Fin r, w l • k_yy l) (∑ l : Fin r, w l • k_yu l) 0
        (∑ l : Fin r, w l • k_uy l) (∑ l : Fin r, w l • k_uu l) 0
        0 0 0 :=
  rfl

/-- Symmetry of $\Phi''_3(D)$ when the second-derivative matrices of $k$ satisfy
$k_{yy}^\top = k_{yy}$, $k_{uu}^\top = k_{uu}$, and $k_{uy} = k_{yu}^\top$. -/
theorem isHermitian_phiThreeHessian {m n r : ℕ}
    {k_yy : Fin r → Matrix (Fin m) (Fin m) ℝ}
    {k_yu : Fin r → Matrix (Fin m) (Fin n) ℝ}
    {k_uy : Fin r → Matrix (Fin n) (Fin m) ℝ}
    {k_uu : Fin r → Matrix (Fin n) (Fin n) ℝ}
    (hk_yy : ∀ l, (k_yy l)ᵀ = k_yy l) (hk_uu : ∀ l, (k_uu l)ᵀ = k_uu l)
    (hk_uy : ∀ l, k_uy l = (k_yu l)ᵀ) (d z : Fin r → ℝ) :
    (phiThreeHessian k_yy k_yu k_uy k_uu d z).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  change (phiThreeHessian k_yy k_yu k_uy k_uu d z)ᵀ = phiThreeHessian k_yy k_yu k_uy k_uu d z
  rw [phiThreeHessian_def, blockMatrix3_transpose]
  simp only [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_zero, hk_yy, hk_uu,
    hk_uy, Matrix.transpose_transpose]

/-- Full 4-block embedding of $\Phi''_3(D)$ onto `HessianIdx m n r` (zeros in all $\lambda$-
and $\mu$-blocks). -/
def hTildeThreePhi {m n r : ℕ}
    (k_yy : Fin r → Matrix (Fin m) (Fin m) ℝ)
    (k_yu : Fin r → Matrix (Fin m) (Fin n) ℝ)
    (k_uy : Fin r → Matrix (Fin n) (Fin m) ℝ)
    (k_uu : Fin r → Matrix (Fin n) (Fin n) ℝ)
    (d z : Fin r → ℝ) :
    Matrix (HessianIdx m n r) (HessianIdx m n r) ℝ :=
  let w := Matrix.diagonal d *ᵥ z
  Matrix.fromBlocks
    (blockMatrix3
      (∑ l : Fin r, w l • k_yy l) (∑ l : Fin r, w l • k_yu l) 0
      (∑ l : Fin r, w l • k_uy l) (∑ l : Fin r, w l • k_uu l) 0
      0 0 0)
    0 0 0

lemma hTildeThreePhi_def {m n r : ℕ}
    (k_yy : Fin r → Matrix (Fin m) (Fin m) ℝ)
    (k_yu : Fin r → Matrix (Fin m) (Fin n) ℝ)
    (k_uy : Fin r → Matrix (Fin n) (Fin m) ℝ)
    (k_uu : Fin r → Matrix (Fin n) (Fin n) ℝ)
    (d z : Fin r → ℝ) :
    hTildeThreePhi k_yy k_yu k_uy k_uu d z =
      let w := Matrix.diagonal d *ᵥ z
      Matrix.fromBlocks
        (blockMatrix3
          (∑ l : Fin r, w l • k_yy l) (∑ l : Fin r, w l • k_yu l) 0
          (∑ l : Fin r, w l • k_uy l) (∑ l : Fin r, w l • k_uu l) 0
          0 0 0)
        0 0 0 :=
  rfl

/-- Symmetry of `hTildeThreePhi` when the second-derivative matrices of $k$ are symmetric. -/
theorem isHermitian_hTildeThreePhi {m n r : ℕ}
    {k_yy : Fin r → Matrix (Fin m) (Fin m) ℝ}
    {k_yu : Fin r → Matrix (Fin m) (Fin n) ℝ}
    {k_uy : Fin r → Matrix (Fin n) (Fin m) ℝ}
    {k_uu : Fin r → Matrix (Fin n) (Fin n) ℝ}
    (hk_yy : ∀ l, (k_yy l)ᵀ = k_yy l) (hk_uu : ∀ l, (k_uu l)ᵀ = k_uu l)
    (hk_uy : ∀ l, k_uy l = (k_yu l)ᵀ) (d z : Fin r → ℝ) :
    (hTildeThreePhi k_yy k_yu k_uy k_uu d z).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  change (hTildeThreePhi k_yy k_yu k_uy k_uu d z)ᵀ = hTildeThreePhi k_yy k_yu k_uy k_uu d z
  rw [hTildeThreePhi_def, Matrix.fromBlocks_transpose, blockMatrix3_transpose]
  simp only [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_zero, hk_yy, hk_uu,
    hk_uy, Matrix.transpose_transpose]

/-- Case 1 & Case 3 vanishing: whenever $z \le 0$ componentwise (in particular in Case 1 where
$z_i < 0$ for all $i$ and in Case 3 where $z = 0$), $\Phi''_3(D) = 0$ for every admissible
selection $D \in \partial \phi(z)$. -/
theorem phiThreeHessian_eq_zero_of_nonpos {m n r : ℕ}
    (k_yy : Fin r → Matrix (Fin m) (Fin m) ℝ)
    (k_yu : Fin r → Matrix (Fin m) (Fin n) ℝ)
    (k_uy : Fin r → Matrix (Fin n) (Fin m) ℝ)
    (k_uu : Fin r → Matrix (Fin n) (Fin n) ℝ)
    {d z : Fin r → ℝ} (hd : IsAdmissibleDiag z d) (hz : ∀ i, z i ≤ 0) :
    phiThreeHessian k_yy k_yu k_uy k_uu d z = 0 := by
  have hw : Matrix.diagonal d *ᵥ z = 0 := by
    rw [← posPartVec_eq_diagonal_mulVec hd]
    ext i
    simp [posPartVec_apply, max_eq_left (hz i)]
  rw [phiThreeHessian_def, hw]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
  ext i j
  rcases i with i | i | i <;> rcases j with j | j | j <;> rfl

/-- Full-space vanishing of `hTildeThreePhi` whenever $z \le 0$ componentwise and
$D \in \partial \phi(z)$. -/
theorem hTildeThreePhi_eq_zero_of_nonpos {m n r : ℕ}
    (k_yy : Fin r → Matrix (Fin m) (Fin m) ℝ)
    (k_yu : Fin r → Matrix (Fin m) (Fin n) ℝ)
    (k_uy : Fin r → Matrix (Fin n) (Fin m) ℝ)
    (k_uu : Fin r → Matrix (Fin n) (Fin n) ℝ)
    {d z : Fin r → ℝ} (hd : IsAdmissibleDiag z d) (hz : ∀ i, z i ≤ 0) :
    hTildeThreePhi k_yy k_yu k_uy k_uu d z = 0 := by
  have hw : Matrix.diagonal d *ᵥ z = 0 := by
    rw [← posPartVec_eq_diagonal_mulVec hd]
    ext i
    simp [posPartVec_apply, max_eq_left (hz i)]
  rw [hTildeThreePhi_def, hw]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
  ext i j
  rcases i with (i | i | i) | i <;> rcases j with (j | j | j) | j <;> rfl

/-- Case 2 specialization: when $0 < z_i$ for all $i$, every admissible $D \in \partial \phi(z)$
equals $I$ ($d = 1$) and $D z = z$. -/
theorem phiThreeHessian_of_pos {m n r : ℕ}
    (k_yy : Fin r → Matrix (Fin m) (Fin m) ℝ)
    (k_yu : Fin r → Matrix (Fin m) (Fin n) ℝ)
    (k_uy : Fin r → Matrix (Fin n) (Fin m) ℝ)
    (k_uu : Fin r → Matrix (Fin n) (Fin n) ℝ)
    {d z : Fin r → ℝ} (hd : IsAdmissibleDiag z d) (hz : ∀ i, 0 < z i) :
    d = 1 ∧ phiThreeHessian k_yy k_yu k_uy k_uu d z = phiThreeHessian k_yy k_yu k_uy k_uu 1 z := by
  have hd1 : d = 1 := by
    ext i
    exact ((isAdmissibleDiag_iff z d).mp hd i).2.2 (hz i)
  exact ⟨hd1, hd1 ▸ rfl⟩

private lemma sum_abs_posPartVec_le {r : ℕ} (z : Fin r → ℝ) :
    ∑ l : Fin r, |posPartVec z l| ≤ Real.sqrt r * ‖WithLp.toLp 2 z‖ := by
  have h1 : ∑ l : Fin r, |posPartVec z l| ≤ ∑ l : Fin r, |z l| := by
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [posPartVec_apply]
    rcases le_total 0 (z l) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, abs_zero]
      exact abs_nonneg _
  have h2 : ∑ l : Fin r, |z l| ≤ Real.sqrt r * ‖WithLp.toLp 2 z‖ := by
    simpa [Real.norm_eq_abs] using PiLp.sum_norm_le_sqrt_card_mul_norm (WithLp.toLp 2 z)
  exact h1.trans h2

private lemma norm_sum_w_smul_entry_le {a b r : ℕ}
    (H : Fin r → Matrix (Fin a) (Fin b) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hH : ∀ l i j, |H l i j| ≤ M) {d z : Fin r → ℝ} (hd : IsAdmissibleDiag z d)
    (i : Fin a) (j : Fin b) :
    |(∑ l : Fin r, (Matrix.diagonal d *ᵥ z) l • H l) i j| ≤
      M * Real.sqrt r * ‖WithLp.toLp 2 z‖ := by
  have hw : Matrix.diagonal d *ᵥ z = posPartVec z := (posPartVec_eq_diagonal_mulVec hd).symm
  rw [hw]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  calc |∑ l : Fin r, posPartVec z l * H l i j|
      ≤ ∑ l : Fin r, |posPartVec z l * H l i j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ l : Fin r, |posPartVec z l| * |H l i j| := by simp_rw [abs_mul]
    _ ≤ ∑ l : Fin r, |posPartVec z l| * M :=
        Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hH l i j) (abs_nonneg _)
    _ = M * ∑ l : Fin r, |posPartVec z l| := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ M * (Real.sqrt r * ‖WithLp.toLp 2 z‖) :=
        mul_le_mul_of_nonneg_left (sum_abs_posPartVec_le z) hM
    _ = M * Real.sqrt r * ‖WithLp.toLp 2 z‖ := by ring

/-- Uniform $L^2$ operator norm bound $\|\Phi''_3(D)\|_2 \le (m + n + r) M \sqrt{r}\,\|z\|_2$
for every admissible selection $D \in \partial \phi(z)$, assuming the second derivatives of $k$
are entrywise bounded by $M \ge 0$. -/
theorem l2_opNorm_phiThreeHessian_le {m n r : ℕ}
    {k_yy : Fin r → Matrix (Fin m) (Fin m) ℝ}
    {k_yu : Fin r → Matrix (Fin m) (Fin n) ℝ}
    {k_uy : Fin r → Matrix (Fin n) (Fin m) ℝ}
    {k_uu : Fin r → Matrix (Fin n) (Fin n) ℝ}
    {M : ℝ} (hM : 0 ≤ M)
    (hyy : ∀ l i j, |k_yy l i j| ≤ M) (hyu : ∀ l i j, |k_yu l i j| ≤ M)
    (huy : ∀ l i j, |k_uy l i j| ≤ M) (huu : ∀ l i j, |k_uu l i j| ≤ M)
    {d z : Fin r → ℝ} (hd : IsAdmissibleDiag z d) :
    ‖phiThreeHessian k_yy k_yu k_uy k_uu d z‖ ≤
      ((m + n + r : ℕ) : ℝ) * (M * Real.sqrt r * ‖WithLp.toLp 2 z‖) := by
  have hentry : ∀ a b,
      ‖phiThreeHessian k_yy k_yu k_uy k_uu d z a b‖ ≤ M * Real.sqrt r * ‖WithLp.toLp 2 z‖ := by
    intro a b
    rw [Real.norm_eq_abs]
    rcases a with a | a | a <;> rcases b with b | b | b
    · exact norm_sum_w_smul_entry_le k_yy hM hyy hd a b
    · exact norm_sum_w_smul_entry_le k_yu hM hyu hd a b
    · change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
    · exact norm_sum_w_smul_entry_le k_uy hM huy hd a b
    · exact norm_sum_w_smul_entry_le k_uu hM huu hd a b
    · change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
    · change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
    · change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
    · change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hbound := Matrix.norm_toEuclideanLin_le_of_entry_le_square hentry x
  have hcard : Fintype.card (PhiHessianIdx m n r) = m + n + r := by
    simp [Fintype.card_sum]; omega
  rwa [hcard] at hbound

/-- Uniform $L^2$ operator norm bound on the full 4-block embedding `hTildeThreePhi`:
$\|\tilde{H}_{3,\Phi}(D)\|_2 \le (2m + n + r) M \sqrt{r}\,\|z\|_2$. -/
theorem l2_opNorm_hTildeThreePhi_le {m n r : ℕ}
    {k_yy : Fin r → Matrix (Fin m) (Fin m) ℝ}
    {k_yu : Fin r → Matrix (Fin m) (Fin n) ℝ}
    {k_uy : Fin r → Matrix (Fin n) (Fin m) ℝ}
    {k_uu : Fin r → Matrix (Fin n) (Fin n) ℝ}
    {M : ℝ} (hM : 0 ≤ M)
    (hyy : ∀ l i j, |k_yy l i j| ≤ M) (hyu : ∀ l i j, |k_yu l i j| ≤ M)
    (huy : ∀ l i j, |k_uy l i j| ≤ M) (huu : ∀ l i j, |k_uu l i j| ≤ M)
    {d z : Fin r → ℝ} (hd : IsAdmissibleDiag z d) :
    ‖hTildeThreePhi k_yy k_yu k_uy k_uu d z‖ ≤
      ((2 * m + n + r : ℕ) : ℝ) * (M * Real.sqrt r * ‖WithLp.toLp 2 z‖) := by
  have hentry : ∀ a b,
      ‖hTildeThreePhi k_yy k_yu k_uy k_uu d z a b‖ ≤ M * Real.sqrt r * ‖WithLp.toLp 2 z‖ := by
    intro a b
    rw [Real.norm_eq_abs]
    rcases a with (a | a | a) | a <;> rcases b with (b | b | b) | b
    · exact norm_sum_w_smul_entry_le k_yy hM hyy hd a b
    · exact norm_sum_w_smul_entry_le k_yu hM hyu hd a b
    · change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
    · change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
    · exact norm_sum_w_smul_entry_le k_uy hM huy hd a b
    · exact norm_sum_w_smul_entry_le k_uu hM huu hd a b
    · change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
    · change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
    · change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
    · change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
    · change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
    · change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
    · change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
    · change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
    · change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
    · change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hbound := Matrix.norm_toEuclideanLin_le_of_entry_le_square hentry x
  have hcard : Fintype.card (HessianIdx m n r) = 2 * m + n + r := by
    simp [Fintype.card_sum]; omega
  rwa [hcard] at hbound

/-- General Weyl perturbation form of the second-order positive definiteness result: under state
contraction, reduced Hessian positivity, and $\alpha\beta$ spectral dominance, for any admissible
$D \in \partial \phi(z)$ and any Hermitian remainder $H_3$ with
$\|H_3\|_2 < \lambda_{\min}(\tilde{H}_1)$, the full generalized Hessian
$\tilde{H}_1 + \tilde{H}_2(D) + H_3$ is positive definite. -/
theorem posDef_fullHessian_of_norm_lt {m n r : ℕ} {alpha beta rho : ℝ}
    (hα : 0 < alpha) (hβ : 0 < beta)
    {N_yy : Matrix (Fin m) (Fin m) ℝ} (N_yu : Matrix (Fin m) (Fin n) ℝ)
    {N_uu : Matrix (Fin n) (Fin n) ℝ} {G_y : Matrix (Fin m) (Fin m) ℝ}
    (G_u : Matrix (Fin m) (Fin n) ℝ) (k_y : Matrix (Fin r) (Fin m) ℝ)
    (k_u : Matrix (Fin r) (Fin n) ℝ)
    (hNyy : N_yyᵀ = N_yy) (hNuu : N_uuᵀ = N_uu)
    (hG : ‖G_y‖ ≤ rho) (hρ : rho < 1)
    (hRed : (reducedHessian N_yy N_yu N_uu G_y G_u).PosDef)
    (hState : ((alpha * beta) • ((deltaJacobian G_y)ᵀ * deltaJacobian G_y) -
      (1 + beta • N_yy)).PosDef)
    (hk : ((alpha * beta) • (k_y * k_yᵀ) - (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef)
    {z d : Fin r → ℝ} (hd : IsAdmissibleDiag z d)
    {H₃ : Matrix (HessianIdx m n r) (HessianIdx m n r) ℝ} (hH₃ : H₃.IsHermitian)
    (hnorm : ‖H₃‖ < minEigenvalue (hTildeOne alpha beta N_yy N_yu N_uu G_y G_u k_y)
      (posDef_hTildeOne hα hβ N_yu G_u k_y hNyy hNuu hG hρ hRed hState hk).isHermitian) :
    (hTildeOne alpha beta N_yy N_yu N_uu G_y G_u k_y +
      hTildeTwo alpha k_y k_u d + H₃).PosDef :=
  posDef_add_of_l2_opNorm_lt
    (posDef_hTildeOne hα hβ N_yu G_u k_y hNyy hNuu hG hρ hRed hState hk)
    (posSemidef_hTildeTwo_of_admissible hα k_y k_u hd) hH₃ hnorm

/-- Specialization of `posDef_fullHessian_of_norm_lt` to $H_3 = \tilde{H}_{3,\Phi}(D)$ when
the second derivatives of $k$ are bounded by $M \ge 0$ and
$(2m + n + r) M \sqrt{r}\,\|z\|_2 < \lambda_{\min}(\tilde{H}_1)$. -/
theorem posDef_fullHessian_phiThree_of_z_norm_lt {m n r : ℕ} {alpha beta rho : ℝ}
    (hα : 0 < alpha) (hβ : 0 < beta)
    {N_yy : Matrix (Fin m) (Fin m) ℝ} (N_yu : Matrix (Fin m) (Fin n) ℝ)
    {N_uu : Matrix (Fin n) (Fin n) ℝ} {G_y : Matrix (Fin m) (Fin m) ℝ}
    (G_u : Matrix (Fin m) (Fin n) ℝ) (k_y : Matrix (Fin r) (Fin m) ℝ)
    (k_u : Matrix (Fin r) (Fin n) ℝ)
    (hNyy : N_yyᵀ = N_yy) (hNuu : N_uuᵀ = N_uu)
    (hG : ‖G_y‖ ≤ rho) (hρ : rho < 1)
    (hRed : (reducedHessian N_yy N_yu N_uu G_y G_u).PosDef)
    (hState : ((alpha * beta) • ((deltaJacobian G_y)ᵀ * deltaJacobian G_y) -
      (1 + beta • N_yy)).PosDef)
    (hk : ((alpha * beta) • (k_y * k_yᵀ) - (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef)
    {k_yy : Fin r → Matrix (Fin m) (Fin m) ℝ}
    {k_yu : Fin r → Matrix (Fin m) (Fin n) ℝ}
    {k_uy : Fin r → Matrix (Fin n) (Fin m) ℝ}
    {k_uu : Fin r → Matrix (Fin n) (Fin n) ℝ}
    (hk_yy : ∀ l, (k_yy l)ᵀ = k_yy l) (hk_uu : ∀ l, (k_uu l)ᵀ = k_uu l)
    (hk_uy : ∀ l, k_uy l = (k_yu l)ᵀ)
    {M : ℝ} (hM : 0 ≤ M)
    (hyy : ∀ l i j, |k_yy l i j| ≤ M) (hyu : ∀ l i j, |k_yu l i j| ≤ M)
    (huy : ∀ l i j, |k_uy l i j| ≤ M) (huu : ∀ l i j, |k_uu l i j| ≤ M)
    {z d : Fin r → ℝ} (hd : IsAdmissibleDiag z d)
    (hz : ((2 * m + n + r : ℕ) : ℝ) * (M * Real.sqrt r * ‖WithLp.toLp 2 z‖) <
      minEigenvalue (hTildeOne alpha beta N_yy N_yu N_uu G_y G_u k_y)
        (posDef_hTildeOne hα hβ N_yu G_u k_y hNyy hNuu hG hρ hRed hState hk).isHermitian) :
    (hTildeOne alpha beta N_yy N_yu N_uu G_y G_u k_y + hTildeTwo alpha k_y k_u d +
      hTildeThreePhi k_yy k_yu k_uy k_uu d z).PosDef :=
  posDef_fullHessian_of_norm_lt hα hβ N_yu G_u k_y k_u hNyy hNuu hG hρ hRed hState hk hd
    (isHermitian_hTildeThreePhi hk_yy hk_uu hk_uy d z)
    ((l2_opNorm_hTildeThreePhi_le hM hyy hyu huy huu hd).trans_lt hz)

/-- Local neighborhood second-order positive definiteness at a weakly active / zero-multiplier
point $z(x^*) = \alpha k(x^*) + \mu(x^*) = 0$: if the Hessian matrices vary continuously at $x^*$
and the second derivatives of $k$ are locally bounded near $x^*$, then there exists a neighborhood
$U \in \mathcal{N}(x^*)$ on which $\tilde{H}_1(x) + \tilde{H}_2(x, D) + \tilde{H}_{3,\Phi}(x, D)
\succ 0$ for every $x \in U$ and every $D \in \partial \phi(z(x))$. -/
theorem exists_nhds_posDef_fullHessian_of_z_eq_zero {X : Type*} [TopologicalSpace X]
    {m n r : ℕ} {alpha beta rho : ℝ} (hα : 0 < alpha) (hβ : 0 < beta)
    (N_yy : X → Matrix (Fin m) (Fin m) ℝ) (N_yu : X → Matrix (Fin m) (Fin n) ℝ)
    (N_uu : X → Matrix (Fin n) (Fin n) ℝ) (G_y : X → Matrix (Fin m) (Fin m) ℝ)
    (G_u : X → Matrix (Fin m) (Fin n) ℝ) (k_y : X → Matrix (Fin r) (Fin m) ℝ)
    (k_u : X → Matrix (Fin r) (Fin n) ℝ)
    (k_yy : X → Fin r → Matrix (Fin m) (Fin m) ℝ)
    (k_yu : X → Fin r → Matrix (Fin m) (Fin n) ℝ)
    (k_uy : X → Fin r → Matrix (Fin n) (Fin m) ℝ)
    (k_uu : X → Fin r → Matrix (Fin n) (Fin n) ℝ)
    (z_fn : X → Fin r → ℝ) {x₀ : X}
    (hNyy : ∀ x, (N_yy x)ᵀ = N_yy x) (hNuu : ∀ x, (N_uu x)ᵀ = N_uu x)
    (hk_yy : ∀ x l, (k_yy x l)ᵀ = k_yy x l) (hk_uu : ∀ x l, (k_uu x l)ᵀ = k_uu x l)
    (hk_uy : ∀ x l, k_uy x l = (k_yu x l)ᵀ)
    (hcontH1 : ContinuousAt (fun x ↦ hTildeOne alpha beta (N_yy x) (N_yu x) (N_uu x)
      (G_y x) (G_u x) (k_y x)) x₀)
    (hcontz : ContinuousAt z_fn x₀)
    (hz₀ : z_fn x₀ = 0)
    (hG₀ : ‖G_y x₀‖ ≤ rho) (hρ : rho < 1)
    (hRed₀ : (reducedHessian (N_yy x₀) (N_yu x₀) (N_uu x₀) (G_y x₀) (G_u x₀)).PosDef)
    (hState₀ : ((alpha * beta) • ((deltaJacobian (G_y x₀))ᵀ * deltaJacobian (G_y x₀)) -
      (1 + beta • N_yy x₀)).PosDef)
    (hk₀ : ((alpha * beta) • (k_y x₀ * (k_y x₀)ᵀ) - (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᶠ x in 𝓝 x₀, (∀ l i j, |k_yy x l i j| ≤ M) ∧
      (∀ l i j, |k_yu x l i j| ≤ M) ∧ (∀ l i j, |k_uy x l i j| ≤ M) ∧
      (∀ l i j, |k_uu x l i j| ≤ M)) :
    ∀ᶠ x in 𝓝 x₀, ∀ d : Fin r → ℝ, IsAdmissibleDiag (z_fn x) d →
      (hTildeOne alpha beta (N_yy x) (N_yu x) (N_uu x) (G_y x) (G_u x) (k_y x) +
        hTildeTwo alpha (k_y x) (k_u x) d +
        hTildeThreePhi (k_yy x) (k_yu x) (k_uy x) (k_uu x) d (z_fn x)).PosDef := by
  let H1 (x : X) := hTildeOne alpha beta (N_yy x) (N_yu x) (N_uu x) (G_y x) (G_u x) (k_y x)
  have hH1_herm (x : X) : (H1 x).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    change (H1 x)ᵀ = H1 x
    dsimp only [H1]
    rw [hTildeOne_def, Matrix.fromBlocks_transpose]
    have h11 : (hElevenBlock alpha beta (N_yy x) (N_yu x) (N_uu x) (G_y x) (G_u x))ᵀ =
        hElevenBlock alpha beta (N_yy x) (N_yu x) (N_uu x) (G_y x) (G_u x) :=
      (isHermitian_hElevenBlock alpha beta (N_yu x) (G_y x) (G_u x) (hNyy x) (hNuu x)).isSymm
    simp only [h11, Matrix.transpose_zero, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one]
  have hH1₀ : (H1 x₀).PosDef :=
    posDef_hTildeOne hα hβ (N_yu x₀) (G_u x₀) (k_y x₀) (hNyy x₀) (hNuu x₀)
      hG₀ hρ hRed₀ hState₀ hk₀
  let γ := minEigenvalue (H1 x₀) hH1₀.isHermitian
  have hγ : 0 < γ := minEigenvalue_pos hH1₀
  have hnearH1 : ∀ᶠ x in 𝓝 x₀, ‖H1 x - H1 x₀‖ < γ / 2 := by
    have hc : ContinuousAt (fun x ↦ ‖H1 x - H1 x₀‖) x₀ :=
      (hcontH1.sub continuousAt_const).norm
    have hv0 : ‖H1 x₀ - H1 x₀‖ = 0 := by simp
    exact hc.tendsto.eventually (by rw [hv0]; exact Iio_mem_nhds (half_pos hγ))
  have hcontzLp : ContinuousAt (fun x ↦ WithLp.toLp 2 (z_fn x)) x₀ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin r ↦ ℝ)).continuousAt.comp hcontz
  let C : ℝ := ((2 * m + n + r : ℕ) : ℝ) * (M * Real.sqrt r)
  have hC : 0 ≤ C := by positivity
  have hnearZ : ∀ᶠ x in 𝓝 x₀, C * ‖WithLp.toLp 2 (z_fn x)‖ < γ / 2 := by
    have hcontC : ContinuousAt (fun x ↦ C * ‖WithLp.toLp 2 (z_fn x)‖) x₀ :=
      continuousAt_const.mul hcontzLp.norm
    have hval0 : C * ‖WithLp.toLp 2 (z_fn x₀)‖ = 0 := by simp [hz₀]
    exact hcontC.tendsto.eventually (by rw [hval0]; exact Iio_mem_nhds (half_pos hγ))
  filter_upwards [hnearH1, hnearZ, hbound] with x hxH1 hxZ ⟨hyy, hyu, huy, huu⟩ d hd
  have hH1x_psd : (H1 x).PosDef := by
    have hdiff : H1 x = H1 x₀ + 0 + (H1 x - H1 x₀) := by simp
    rw [hdiff]
    exact posDef_add_of_l2_opNorm_lt hH1₀ Matrix.PosSemidef.zero
      ((hH1_herm x).sub hH1₀.isHermitian) (hxH1.trans (half_lt_self hγ))
  have hmin_ge : γ / 2 ≤ minEigenvalue (H1 x) hH1x_psd.isHermitian := by
    have h := minEigenvalue_sub_le_of_l2_opNorm_le hH1₀.isHermitian (hH1_herm x) hxH1.le
    dsimp only [γ] at h ⊢
    linarith
  have hnorm3 : ‖hTildeThreePhi (k_yy x) (k_yu x) (k_uy x) (k_uu x) d (z_fn x)‖ <
      minEigenvalue (H1 x) hH1x_psd.isHermitian := by
    have h1 := l2_opNorm_hTildeThreePhi_le hM hyy hyu huy huu hd
    have h2 : ((2 * m + n + r : ℕ) : ℝ) * (M * Real.sqrt r * ‖WithLp.toLp 2 (z_fn x)‖) =
        C * ‖WithLp.toLp 2 (z_fn x)‖ := by simp only [C, mul_assoc]
    linarith
  exact posDef_add_of_l2_opNorm_lt hH1x_psd (posSemidef_hTildeTwo_of_admissible hα _ _ hd)
    (isHermitian_hTildeThreePhi (hk_yy x) (hk_uu x) (hk_uy x) d (z_fn x)) hnorm3

end HigherOrderRemainder

/-! ### Source Discrepancy Counterexamples -/

section ErrataCounterexamples

private lemma posDef_two_sub_one_fin1 :
    ((2 * 1 : ℝ) • ((deltaJacobian (0 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ *
      deltaJacobian (0 : Matrix (Fin 1) (Fin 1) ℝ)) -
      (1 + (1 : ℝ) • (0 : Matrix (Fin 1) (Fin 1) ℝ))).PosDef := by
  have heq : (2 * 1 : ℝ) • ((deltaJacobian (0 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ *
      deltaJacobian 0) - (1 + (1 : ℝ) • 0) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [deltaJacobian_def]; norm_num
  rw [heq]
  exact Matrix.PosDef.one

private lemma posDef_two_one_mul_one_sub_one :
    ((2 * 1 : ℝ) • ((1 : Matrix (Fin 1) (Fin 1) ℝ) * (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ) -
      (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := by
  have heq : (2 * 1 : ℝ) • ((1 : Matrix (Fin 1) (Fin 1) ℝ) * 1ᵀ) - 1 =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  rw [heq]
  exact Matrix.PosDef.one

private lemma errata_gradYLag_zero_of_eq_const {f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ}
    {G : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    {k : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    {y₀ u₀ lam₀ mu₀ : Fin 1 → ℝ} (c : ℝ)
    (hfun : (fun y' : Fin 1 → ℝ ↦ lagrangian f G k y' u₀ lam₀ mu₀ 0) = fun _ ↦ c) :
    gradYLag f G k y₀ u₀ lam₀ mu₀ = 0 := by
  ext i
  have hconst : HasFDerivAt (fun _ : Fin 1 → ℝ ↦ c) (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) y₀ :=
    hasFDerivAt_const c y₀
  rw [gradYLag_apply, hfun, hconst.fderiv]
  simp

private lemma errata_gradULag_zero_of_eq_mul_sq {f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ}
    {G : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    {k : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    {y₀ lam₀ mu₀ : Fin 1 → ℝ} (c : ℝ)
    (hfun : (fun u' : Fin 1 → ℝ ↦ lagrangian f G k y₀ u' lam₀ mu₀ 0) =
      fun u' ↦ c * (u' 0) ^ 2) :
    gradULag f G k y₀ 0 lam₀ mu₀ = 0 := by
  ext j
  have hproj : HasFDerivAt (fun u' : Fin 1 → ℝ ↦ u' 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  have hder : HasFDerivAt (fun u' : Fin 1 → ℝ ↦ c * (u' 0) ^ 2)
      (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) (0 : Fin 1 → ℝ) := by
    simpa [sq] using (hproj.fun_mul hproj).const_mul c
  rw [gradULag_apply, hfun, hder.fderiv]
  simp

/-- Counterexample showing that omitting the reduced design Hessian assumption
$H_{\mathrm{red}} \succ 0$ allows $H_{11}$, $\tilde{H}_1$, and $\tilde{H}_1 + \tilde{H}_2(D)$ to
fail positive definiteness: on $m = n = r = 1$ with $\alpha = 2, \beta = 1$, $f(y, u) = -u_0^2$,
$G(y, u) = 0$, $k(y, u) = y$ at $(0, 0, 0, 0)$ (slack $l = 0$), all remaining assumptions hold
yet $H_{11}$, $\tilde{H}_1$, and $\tilde{H}_1 + \tilde{H}_2(D)$ are indefinite. -/
theorem erratum_H1_missing_reduced_hessian :
    let m : ℕ := 1
    let n : ℕ := 1
    let r : ℕ := 1
    let alpha : ℝ := 2
    let beta : ℝ := 1
    let rho : ℝ := 0
    let f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ := fun _ u ↦ -(u 0) ^ 2
    let G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) := fun _ _ ↦ 0
    let k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ) := fun y _ ↦ y
    let N_yy : Matrix (Fin m) (Fin m) ℝ := 0
    let N_yu : Matrix (Fin m) (Fin n) ℝ := 0
    let N_uu : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun _ ↦ -2
    let G_y : Matrix (Fin m) (Fin m) ℝ := 0
    let G_u : Matrix (Fin m) (Fin n) ℝ := 0
    let k_y : Matrix (Fin r) (Fin m) ℝ := 1
    let k_u : Matrix (Fin r) (Fin n) ℝ := 0
    r ≤ m ∧ 0 < alpha ∧ 0 < beta ∧ ‖G_y‖ ≤ rho ∧ rho < 1 ∧
      IsSlackKKTFirstOrder f G k 0 0 0 0 0 ∧
      Function.Injective k_y.vecMul ∧
      ((alpha * beta) • ((deltaJacobian G_y)ᵀ * deltaJacobian G_y) -
        (1 + beta • N_yy)).PosDef ∧
      ((alpha * beta) • (k_y * k_yᵀ) - (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef ∧
      ¬ (hElevenBlock alpha beta N_yy N_yu N_uu G_y G_u).PosDef ∧
      ¬ (hTildeOne alpha beta N_yy N_yu N_uu G_y G_u k_y).PosDef ∧
      (∀ d : Fin r → ℝ,
        ¬ (hTildeOne alpha beta N_yy N_yu N_uu G_y G_u k_y +
          hTildeTwo alpha k_y k_u d).PosDef) := by
  intro m n r alpha beta rho f G k N_yy N_yu N_uu G_y G_u k_y k_u
  have hkkt : IsSlackKKTFirstOrder f G k 0 0 0 0 0 := by
    rw [isSlackKKTFirstOrder_def]
    refine ⟨?_, ?_, by simp [G], by simp [k]⟩
    · exact errata_gradYLag_zero_of_eq_const 0 (by ext y'; simp [lagrangian_def, f, G, k])
    · exact errata_gradULag_zero_of_eq_mul_sq (-1)
        (by ext u'; simp [lagrangian_def, f, G, k])
  let vu : StateDesignLamIdx 1 1 → ℝ := Sum.elim 0 (Sum.elim 1 0)
  have hvu_ne : vu ≠ 0 := fun h ↦ by simpa [vu] using congr_fun h (Sum.inr (Sum.inl 0))
  have hH11_neg : vu ⬝ᵥ (hElevenBlock alpha beta N_yy N_yu N_uu G_y G_u *ᵥ vu) < 0 := by
    rw [hElevenBlock_def, dotProduct_blockMatrix3_mulVec]
    simp [vu, N_uu, G_u, N_yu, dotProduct, Matrix.mulVec_diagonal, Sum.elim_inl, Sum.elim_inr]
  have notH11 : ¬ (hElevenBlock alpha beta N_yy N_yu N_uu G_y G_u).PosDef := fun hpd ↦ by
    have hp := hpd.dotProduct_mulVec_pos hvu_ne
    simp only [star_trivial] at hp
    linarith
  let w : HessianIdx 1 1 1 → ℝ := Sum.elim vu 0
  have hw_ne : w ≠ 0 := fun h ↦ hvu_ne (funext fun i ↦ congr_fun h (Sum.inl i))
  have hH1_neg : w ⬝ᵥ (hTildeOne alpha beta N_yy N_yu N_uu G_y G_u k_y *ᵥ w) < 0 := by
    rw [hTildeOne_def, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    simpa [w] using hH11_neg
  have notH1 : ¬ (hTildeOne alpha beta N_yy N_yu N_uu G_y G_u k_y).PosDef := fun hpd ↦ by
    have hp := hpd.dotProduct_mulVec_pos hw_ne
    simp only [star_trivial] at hp
    linarith
  have notH12 : ∀ d : Fin 1 → ℝ,
      ¬ (hTildeOne alpha beta N_yy N_yu N_uu G_y G_u k_y +
        hTildeTwo alpha k_y k_u d).PosDef := by
    intro d hpd
    have hp := hpd.dotProduct_mulVec_pos hw_ne
    have h2zero : w ⬝ᵥ (hTildeTwo alpha k_y k_u d *ᵥ w) = 0 := by
      rw [dotProduct_hTildeTwo_mulVec_eq_phiTwoHessian, phiTwoHessian_def,
        dotProduct_blockMatrix3_mulVec]
      simp [projYUMu_def, w, vu, k_y, k_u, dotProduct, Matrix.mulVec, Matrix.diagonal_apply]
    rw [Matrix.add_mulVec, dotProduct_add, star_trivial, h2zero, add_zero] at hp
    linarith
  refine ⟨le_rfl, by norm_num, by norm_num, by simp [G_y, rho], by norm_num, hkkt, ?_,
    posDef_two_sub_one_fin1, posDef_two_one_mul_one_sub_one, notH11, notH1, notH12⟩
  intro x₁ x₂ hx
  simpa [k_y] using hx

/-- Counterexample at a strictly active strict global constrained minimizer
$(y^*, u^*, \lambda^*, \mu^*) = (0, 0, 0, 1)$ of $f(y, u) = -y_0 + 10 y_0^2 + u_0^2$,
$G(y, u) = 0$, $k(y, u) = (y_0 - 10 y_0^2)$ with $\alpha = 2, \beta = 1$: all positive
definiteness hypotheses on the dominant blocks hold and $k$ has globally constant second
derivatives, yet $z^* = 1 > 0$, $D = I$ is the unique admissible selection, and the $(y,y)$
entry of the full generalized Hessian is $-16 < 0$. -/
theorem erratum_fullhessian_strictly_active_counterexample :
    let m : ℕ := 1
    let n : ℕ := 1
    let r : ℕ := 1
    let alpha : ℝ := 2
    let beta : ℝ := 1
    let rho : ℝ := 0
    let f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ := fun y u ↦ -y 0 + 10 * (y 0) ^ 2 + (u 0) ^ 2
    let G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) := fun _ _ ↦ 0
    let k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ) := fun y _ _ ↦ y 0 - 10 * (y 0) ^ 2
    let y₀ : Fin m → ℝ := 0
    let u₀ : Fin n → ℝ := 0
    let lam₀ : Fin m → ℝ := 0
    let mu₀ : Fin r → ℝ := 1
    let z₀ : Fin r → ℝ := alpha • k y₀ u₀ + mu₀
    let N_yy : Matrix (Fin m) (Fin m) ℝ := 0
    let N_yu : Matrix (Fin m) (Fin n) ℝ := 0
    let N_uu : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun _ ↦ 2
    let G_y : Matrix (Fin m) (Fin m) ℝ := 0
    let G_u : Matrix (Fin m) (Fin n) ℝ := 0
    let k_y : Matrix (Fin r) (Fin m) ℝ := 1
    let k_u : Matrix (Fin r) (Fin n) ℝ := 0
    let k_yy : Fin r → Matrix (Fin m) (Fin m) ℝ := fun _ ↦ Matrix.diagonal fun _ ↦ -20
    let k_yu : Fin r → Matrix (Fin m) (Fin n) ℝ := 0
    let k_uy : Fin r → Matrix (Fin n) (Fin m) ℝ := 0
    let k_uu : Fin r → Matrix (Fin n) (Fin n) ℝ := 0
    r ≤ m ∧ 0 < alpha ∧ 0 < beta ∧ ‖G_y‖ ≤ rho ∧ rho < 1 ∧
      IsSlackKKTFirstOrder f G k y₀ u₀ lam₀ mu₀ 0 ∧ (0 < mu₀ 0) ∧
      (∀ y u, G y u = y → (∀ i, k y u i ≤ 0) → f y₀ u₀ ≤ f y u) ∧
      (reducedHessian N_yy N_yu N_uu G_y G_u).PosDef ∧
      ((alpha * beta) • ((deltaJacobian G_y)ᵀ * deltaJacobian G_y) -
        (1 + beta • N_yy)).PosDef ∧
      ((alpha * beta) • (k_y * k_yᵀ) - (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef ∧
      (∀ d : Fin r → ℝ, IsAdmissibleDiag z₀ d ↔ d = 1) ∧
      ¬ (hTildeOne alpha beta N_yy N_yu N_uu G_y G_u k_y + hTildeTwo alpha k_y k_u 1 +
        hTildeThreePhi k_yy k_yu k_uy k_uu 1 z₀).PosDef := by
  intro m n r alpha beta rho f G k y₀ u₀ lam₀ mu₀ z₀ N_yy N_yu N_uu G_y G_u
    k_y k_u k_yy k_yu k_uy k_uu
  have hkkt : IsSlackKKTFirstOrder f G k y₀ u₀ lam₀ mu₀ 0 := by
    rw [isSlackKKTFirstOrder_def]
    refine ⟨?_, ?_, by ext; simp [G, y₀], by ext; simp [k, y₀]⟩
    · exact errata_gradYLag_zero_of_eq_const 0
        (by ext y'; simp [lagrangian_def, f, G, k, u₀, lam₀, mu₀, dotProduct])
    · exact errata_gradULag_zero_of_eq_mul_sq 1
        (by ext u'; simp [lagrangian_def, f, G, k, y₀, lam₀, mu₀, dotProduct])
  have hmin : ∀ y u, G y u = y → (∀ i, k y u i ≤ 0) → f y₀ u₀ ≤ f y u := by
    intro y u hGeq _
    rw [show y = 0 from hGeq.symm]
    simp [f, y₀, u₀, sq_nonneg]
  have hRed : (reducedHessian N_yy N_yu N_uu G_y G_u).PosDef := by
    have heq : reducedHessian N_yy N_yu N_uu G_y G_u =
        (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j
      simp [reducedHessian_def, N_yy, N_yu, N_uu, stateSensitivity_def, G_u]
    rw [heq]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hadm : ∀ d : Fin 1 → ℝ, IsAdmissibleDiag z₀ d ↔ d = 1 := by
    intro d
    have hzpos : 0 < z₀ 0 := by simp [z₀, k, y₀, mu₀]
    rw [isAdmissibleDiag_iff]
    constructor
    · intro hd
      ext i
      rw [Subsingleton.elim i 0]
      exact (hd 0).2.2 hzpos
    · rintro rfl i
      rw [Subsingleton.elim i 0]
      exact ⟨fun h ↦ absurd h (by linarith), fun h ↦ absurd h hzpos.ne', fun _ ↦ rfl⟩
  have notPosDef : ¬ (hTildeOne alpha beta N_yy N_yu N_uu G_y G_u k_y +
      hTildeTwo alpha k_y k_u 1 + hTildeThreePhi k_yy k_yu k_uy k_uu 1 z₀).PosDef := by
    intro hpd
    let ey : HessianIdx 1 1 1 := Sum.inl (Sum.inl 0)
    have hdiag := hpd.diag_pos (i := ey)
    have hval : (hTildeOne alpha beta N_yy N_yu N_uu G_y G_u k_y +
        hTildeTwo alpha k_y k_u 1 + hTildeThreePhi k_yy k_yu k_uy k_uu 1 z₀) ey ey = -16 := by
      have hz0 : z₀ 0 = 1 := by simp [z₀, k, y₀, mu₀]
      simp only [ey, Matrix.add_apply, hTildeOne_def, hTildeTwo_def, hTildeThreePhi_def,
        hElevenBlock_def, blockMatrix3_def, Matrix.fromBlocks_apply₁₁]
      simp [alpha, beta, G_y, N_yy, deltaJacobian_def, k_y, k_yy, hz0]
      norm_num
    linarith
  exact ⟨le_rfl, by norm_num, by norm_num, by simp [G_y, rho], by norm_num, hkkt,
    by simp [mu₀], hmin, hRed, posDef_two_sub_one_fin1, posDef_two_one_mul_one_sub_one,
    hadm, notPosDef⟩

/-- Full quadratic Hessian of the slack-eliminated doubly augmented Lagrangian
$\mathcal{L}^a_{\mathrm{red}}$ including the $(\beta/2)\|\nabla_y \mathcal{L}\|^2$
cross-blocks between $(y, u, \lambda)$ and $\mu$ omitted from $\tilde{H}_1$. -/
noncomputable def hTrueQuadratic {m n r : ℕ} (alpha beta : ℝ)
    (N_yy : Matrix (Fin m) (Fin m) ℝ) (N_yu : Matrix (Fin m) (Fin n) ℝ)
    (N_uu : Matrix (Fin n) (Fin n) ℝ) (G_y : Matrix (Fin m) (Fin m) ℝ)
    (G_u : Matrix (Fin m) (Fin n) ℝ) (k_y : Matrix (Fin r) (Fin m) ℝ) :
    Matrix (HessianIdx m n r) (HessianIdx m n r) ℝ :=
  let dG := deltaJacobian G_y
  let C12 : Matrix (StateDesignLamIdx m n) (Fin r) ℝ :=
    Matrix.of (Sum.elim (fun i j ↦ (beta • (N_yy * k_yᵀ)) i j)
      (Sum.elim (fun i j ↦ (beta • (N_yuᵀ * k_yᵀ)) i j)
        (fun i j ↦ (beta • (dG * k_yᵀ)) i j)))
  let C21 : Matrix (Fin r) (StateDesignLamIdx m n) ℝ :=
    Matrix.of fun i ↦ Sum.elim (fun j ↦ (beta • (k_y * N_yy)) i j)
      (Sum.elim (fun j ↦ (beta • (k_y * N_yu)) i j) (fun j ↦ (beta • (k_y * dGᵀ)) i j))
  Matrix.fromBlocks
    (hElevenBlock alpha beta N_yy N_yu N_uu G_y G_u) C12
    C21 (beta • (k_y * k_yᵀ) - (1 / alpha) • (1 : Matrix (Fin r) (Fin r) ℝ))

lemma hTrueQuadratic_def {m n r : ℕ} (alpha beta : ℝ)
    (N_yy : Matrix (Fin m) (Fin m) ℝ) (N_yu : Matrix (Fin m) (Fin n) ℝ)
    (N_uu : Matrix (Fin n) (Fin n) ℝ) (G_y : Matrix (Fin m) (Fin m) ℝ)
    (G_u : Matrix (Fin m) (Fin n) ℝ) (k_y : Matrix (Fin r) (Fin m) ℝ) :
    hTrueQuadratic alpha beta N_yy N_yu N_uu G_y G_u k_y =
      let dG := deltaJacobian G_y
      let C12 : Matrix (StateDesignLamIdx m n) (Fin r) ℝ :=
        Matrix.of (Sum.elim (fun i j ↦ (beta • (N_yy * k_yᵀ)) i j)
          (Sum.elim (fun i j ↦ (beta • (N_yuᵀ * k_yᵀ)) i j)
            (fun i j ↦ (beta • (dG * k_yᵀ)) i j)))
      let C21 : Matrix (Fin r) (StateDesignLamIdx m n) ℝ :=
        Matrix.of fun i ↦ Sum.elim (fun j ↦ (beta • (k_y * N_yy)) i j)
          (Sum.elim (fun j ↦ (beta • (k_y * N_yu)) i j) (fun j ↦ (beta • (k_y * dGᵀ)) i j))
      Matrix.fromBlocks
        (hElevenBlock alpha beta N_yy N_yu N_uu G_y G_u) C12
        C21 (beta • (k_y * k_yᵀ) - (1 / alpha) • (1 : Matrix (Fin r) (Fin r) ℝ)) :=
  rfl

/-- Matrix indefiniteness of the true quadratic generalized Hessian
`hTrueQuadratic + hTildeTwo alpha k_y k_u 0` of $\mathcal{L}^a_{\mathrm{red}}$ at a strictly
inactive constraint ($D = 0$): it is never positive definite whenever $r \ge 1$, $\alpha > 0$, and
$\Delta G_y$ is invertible, since along
$v = (0, 0, -(\Delta G_y^\top)^{-1} k_y^\top v_\mu, v_\mu)$ the quadratic form evaluates to
$-\frac{1}{\alpha}\|v_\mu\|^2 < 0$. -/
theorem erratum_true_hessian_inactive_indefinite {m n r : ℕ} (hr : 0 < r)
    {alpha : ℝ} (hα : 0 < alpha) (beta : ℝ)
    (N_yy : Matrix (Fin m) (Fin m) ℝ) (N_yu : Matrix (Fin m) (Fin n) ℝ)
    (N_uu : Matrix (Fin n) (Fin n) ℝ) {G_y : Matrix (Fin m) (Fin m) ℝ}
    (G_u : Matrix (Fin m) (Fin n) ℝ) (k_y : Matrix (Fin r) (Fin m) ℝ)
    (k_u : Matrix (Fin r) (Fin n) ℝ) (hUnit : IsUnit (deltaJacobian G_y)) :
    ¬ (hTrueQuadratic alpha beta N_yy N_yu N_uu G_y G_u k_y +
      hTildeTwo alpha k_y k_u 0).PosDef := by
  let dG := deltaJacobian G_y
  have hdGT_unit : IsUnit dGᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det] at hUnit ⊢
    simpa [dG, Matrix.det_transpose] using hUnit
  have hdGT_inv : dGᵀ * (dGᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv dGᵀ ((Matrix.isUnit_iff_isUnit_det _).mp hdGT_unit)
  let i₀ : Fin r := ⟨0, hr⟩
  let vmu : Fin r → ℝ := Pi.single i₀ 1
  let vlam : Fin m → ℝ := -((dGᵀ)⁻¹ *ᵥ (k_yᵀ *ᵥ vmu))
  let v1 : StateDesignLamIdx m n → ℝ := Sum.elim 0 (Sum.elim 0 vlam)
  let v : HessianIdx m n r → ℝ := Sum.elim v1 vmu
  have hv_ne : v ≠ 0 := fun h ↦ by simpa [v, vmu] using congr_fun h (Sum.inr i₀)
  have hcancel : dGᵀ *ᵥ vlam + k_yᵀ *ᵥ vmu = 0 := by
    dsimp only [vlam]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hdGT_inv, Matrix.one_mulVec, neg_add_cancel]
  have hC12_mul : (Matrix.of (Sum.elim (fun i j ↦ (beta • (N_yy * k_yᵀ)) i j)
      (Sum.elim (fun i j ↦ (beta • (N_yuᵀ * k_yᵀ)) i j)
        (fun i j ↦ (beta • (dG * k_yᵀ)) i j)))) *ᵥ vmu =
      Sum.elim (beta • (N_yy *ᵥ (k_yᵀ *ᵥ vmu)))
        (Sum.elim (beta • (N_yuᵀ *ᵥ (k_yᵀ *ᵥ vmu))) (beta • (dG *ᵥ (k_yᵀ *ᵥ vmu)))) := by
    ext x
    rcases x with x | x | x
    · change (beta • ((N_yy * k_yᵀ) x)) ⬝ᵥ vmu = beta * (N_yy *ᵥ (k_yᵀ *ᵥ vmu)) x
      rw [smul_dotProduct, smul_eq_mul]
      change beta * ((N_yy * k_yᵀ) *ᵥ vmu) x = _
      rw [← Matrix.mulVec_mulVec]
    · change (beta • ((N_yuᵀ * k_yᵀ) x)) ⬝ᵥ vmu = beta * (N_yuᵀ *ᵥ (k_yᵀ *ᵥ vmu)) x
      rw [smul_dotProduct, smul_eq_mul]
      change beta * ((N_yuᵀ * k_yᵀ) *ᵥ vmu) x = _
      rw [← Matrix.mulVec_mulVec]
    · change (beta • ((dG * k_yᵀ) x)) ⬝ᵥ vmu = beta * (dG *ᵥ (k_yᵀ *ᵥ vmu)) x
      rw [smul_dotProduct, smul_eq_mul]
      change beta * ((dG * k_yᵀ) *ᵥ vmu) x = _
      rw [← Matrix.mulVec_mulVec]
  have h11_mul : hElevenBlock alpha beta N_yy N_yu N_uu G_y G_u *ᵥ v1 =
      Sum.elim (dGᵀ *ᵥ vlam + beta • (N_yy *ᵥ (dGᵀ *ᵥ vlam)))
        (Sum.elim (G_uᵀ *ᵥ vlam + beta • (N_yuᵀ *ᵥ (dGᵀ *ᵥ vlam)))
          (beta • (dG *ᵥ (dGᵀ *ᵥ vlam)))) := by
    rw [hElevenBlock_def, blockMatrix3_mulVec]
    simp only [v1, Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec_zero, zero_add,
      Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.add_mulVec]
    rfl
  have hv1_dot : v1 ⬝ᵥ (hElevenBlock alpha beta N_yy N_yu N_uu G_y G_u *ᵥ v1 +
      (Matrix.of (Sum.elim (fun i j ↦ (beta • (N_yy * k_yᵀ)) i j)
        (Sum.elim (fun i j ↦ (beta • (N_yuᵀ * k_yᵀ)) i j)
          (fun i j ↦ (beta • (dG * k_yᵀ)) i j)))) *ᵥ vmu) = 0 := by
    rw [h11_mul, hC12_mul, Matrix.dotProduct_block, Matrix.dotProduct_block]
    simp only [v1, Function.comp_def, Sum.elim_inl, Sum.elim_inr, zero_dotProduct, zero_add,
      Pi.add_apply]
    have hsum0 : beta • (dG *ᵥ (dGᵀ *ᵥ vlam)) + beta • (dG *ᵥ (k_yᵀ *ᵥ vmu)) = 0 := by
      rw [← smul_add, ← Matrix.mulVec_add, hcancel, Matrix.mulVec_zero, smul_zero]
    have heq : (fun x ↦ (beta • (dG *ᵥ (dGᵀ *ᵥ vlam))) x + (beta • (dG *ᵥ (k_yᵀ *ᵥ vmu))) x) =
        0 := by
      ext x
      exact congr_fun hsum0 x
    rw [heq, dotProduct_zero]
  have hC21_mul : (Matrix.of fun i ↦ Sum.elim (fun j ↦ (beta • (k_y * N_yy)) i j)
      (Sum.elim (fun j ↦ (beta • (k_y * N_yu)) i j)
        (fun j ↦ (beta • (k_y * dGᵀ)) i j))) *ᵥ v1 =
      beta • (k_y *ᵥ (dGᵀ *ᵥ vlam)) := by
    ext i
    simp only [Matrix.mulVec, Matrix.dotProduct_block, Matrix.of_apply, v1, Function.comp_def,
      Sum.elim_inl, Sum.elim_inr, dotProduct_zero, zero_add]
    change (beta • ((k_y * dGᵀ) i)) ⬝ᵥ vlam = beta * (k_y *ᵥ (dGᵀ *ᵥ vlam)) i
    rw [smul_dotProduct, smul_eq_mul]
    change beta * ((k_y * dGᵀ) *ᵥ vlam) i = _
    rw [← Matrix.mulVec_mulVec]
  have hvmu_dot : vmu ⬝ᵥ ((Matrix.of fun i ↦ Sum.elim (fun j ↦ (beta • (k_y * N_yy)) i j)
      (Sum.elim (fun j ↦ (beta • (k_y * N_yu)) i j)
        (fun j ↦ (beta • (k_y * dGᵀ)) i j))) *ᵥ v1 +
      (beta • (k_y * k_yᵀ) - (1 / alpha) • (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ vmu) =
      -(1 / alpha) := by
    rw [hC21_mul]
    have hsum : beta • (k_y *ᵥ (dGᵀ *ᵥ vlam)) +
        (beta • (k_y * k_yᵀ) - (1 / alpha) • (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ vmu =
        -(1 / alpha) • vmu := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec]
      have h1 : beta • (k_y *ᵥ (dGᵀ *ᵥ vlam)) + beta • (k_y *ᵥ (k_yᵀ *ᵥ vmu)) =
          beta • (k_y *ᵥ (dGᵀ *ᵥ vlam + k_yᵀ *ᵥ vmu)) := by rw [Matrix.mulVec_add, smul_add]
      calc beta • (k_y *ᵥ (dGᵀ *ᵥ vlam)) +
            (beta • (k_y *ᵥ (k_yᵀ *ᵥ vmu)) - (1 / alpha) • vmu)
          = (beta • (k_y *ᵥ (dGᵀ *ᵥ vlam)) + beta • (k_y *ᵥ (k_yᵀ *ᵥ vmu))) -
              (1 / alpha) • vmu := by abel
        _ = -(1 / alpha) • vmu := by
            rw [h1, hcancel, Matrix.mulVec_zero, smul_zero, zero_sub, neg_smul]
    rw [hsum, dotProduct_smul, smul_eq_mul]
    have hvv : vmu ⬝ᵥ vmu = 1 := by simp [vmu, dotProduct, Pi.single_apply]
    rw [hvv, mul_one]
  have h2zero : hTildeTwo alpha k_y k_u 0 = 0 := by
    ext a b
    rcases a with (a | a | a) | a <;> rcases b with (b | b | b) | b <;>
      dsimp [hTildeTwo_def, blockMatrix3_def] <;> simp
  have hquad : v ⬝ᵥ ((hTrueQuadratic alpha beta N_yy N_yu N_uu G_y G_u k_y +
      hTildeTwo alpha k_y k_u 0) *ᵥ v) = -(1 / alpha) := by
    rw [h2zero, add_zero, hTrueQuadratic_def, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    simp only [v, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
    rw [hv1_dot, hvmu_dot, zero_add]
  intro hpd
  have hpos := hpd.dotProduct_mulVec_pos hv_ne
  simp only [star_trivial] at hpos
  rw [hquad] at hpos
  have : 0 < 1 / alpha := one_div_pos.mpr hα
  linarith

/-- Function-level indefiniteness on `doublyAugLagReduced` near a strictly inactive KKT point:
on $m = n = r = 1$ with $\alpha = 2, \beta = 1$, $f(y, u) = \frac{1}{2} u_0^2$, $G(y, u) = 0$,
and affine inequality $k(y, u) = (y_0 - 1)$ at $(0, 0, 0, 0, 1)$,
$\mathcal{L}^a_{\mathrm{red}}(0, 0, t, t) = -t^2/4 < 0 =
\mathcal{L}^a_{\mathrm{red}}(0, 0, 0, 0)$ for all $0 < |t| \le 2$, so $(0, 0, 0, 0)$ is not a
local minimizer of $\mathcal{L}^a_{\mathrm{red}}$. -/
theorem erratum_doublyAugLagReduced_not_localMin_inactive :
    let m : ℕ := 1
    let n : ℕ := 1
    let r : ℕ := 1
    let alpha : ℝ := 2
    let beta : ℝ := 1
    let f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ := fun _ u ↦ (1 / 2 : ℝ) * (u 0) ^ 2
    let G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) := fun _ _ ↦ 0
    let k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ) := fun y _ _ ↦ y 0 - 1
    let l₀ : Fin r → ℝ := 1
    IsSlackKKTFirstOrder f G k 0 0 0 0 l₀ ∧
      (∀ t : ℝ, t ≠ 0 → |t| ≤ 2 →
        doublyAugLagReduced f G k alpha beta 0 0 (fun _ ↦ t) (fun _ ↦ t) <
          doublyAugLagReduced f G k alpha beta 0 0 0 0) ∧
      ¬ IsLocalMin (fun p : (Fin m → ℝ) × (Fin n → ℝ) × (Fin m → ℝ) × (Fin r → ℝ) ↦
        doublyAugLagReduced f G k alpha beta p.1 p.2.1 p.2.2.1 p.2.2.2) (0, 0, 0, 0) := by
  intro m n r alpha beta f G k l₀
  have hkkt : IsSlackKKTFirstOrder f G k 0 0 0 0 l₀ := by
    rw [isSlackKKTFirstOrder_def]
    refine ⟨?_, ?_, by simp [G], by ext i; simp [k, l₀]⟩
    · exact errata_gradYLag_zero_of_eq_const 0 (by ext y'; simp [lagrangian_def, f, G, k])
    · exact errata_gradULag_zero_of_eq_mul_sq (1 / 2)
        (by ext u'; simp [lagrangian_def, f, G, k])
  have hgradY (s : ℝ) : gradYLag f G k 0 0 (fun _ ↦ s) (fun _ ↦ s) = 0 :=
    errata_gradYLag_zero_of_eq_const (-s)
      (by ext y'; simp [lagrangian_def, f, G, k, dotProduct]; ring)
  have hval (s : ℝ) (hs : |s| ≤ 2) :
      doublyAugLagReduced f G k alpha beta 0 0 (fun _ ↦ s) (fun _ ↦ s) = -(s ^ 2 / 4) := by
    rw [doublyAugLagReduced_def, hgradY s]
    have hsle : alpha * (-1 : ℝ) + s ≤ 0 := by
      have := (abs_le.mp hs).2
      dsimp [alpha]
      linarith
    simp only [f, G, k, alpha, beta, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_sub, dotProduct, Fin.isValue, sub_self,
      max_eq_left hsle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hlt : ∀ t : ℝ, t ≠ 0 → |t| ≤ 2 →
      doublyAugLagReduced f G k alpha beta 0 0 (fun _ ↦ t) (fun _ ↦ t) <
        doublyAugLagReduced f G k alpha beta 0 0 0 0 := by
    intro t ht htb
    have h0 : doublyAugLagReduced f G k alpha beta 0 0 0 0 = 0 := by
      simpa [show (0 : Fin 1 → ℝ) = fun _ ↦ 0 from rfl] using hval 0 (by norm_num)
    rw [hval t htb, h0]
    have hsq : 0 < t ^ 2 := sq_pos_of_ne_zero ht
    linarith
  have hnotmin : ¬ IsLocalMin
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) × (Fin m → ℝ) × (Fin r → ℝ) ↦
        doublyAugLagReduced f G k alpha beta p.1 p.2.1 p.2.2.1 p.2.2.2) (0, 0, 0, 0) := by
    intro hmin
    let path : ℝ → (Fin m → ℝ) × (Fin n → ℝ) × (Fin m → ℝ) × (Fin r → ℝ) :=
      fun t ↦ (0, 0, fun _ ↦ t, fun _ ↦ t)
    have hcont : ContinuousAt path 0 :=
      continuousAt_const.prodMk (continuousAt_const.prodMk
        ((continuous_pi fun _ ↦ continuous_id).continuousAt.prodMk
          (continuous_pi fun _ ↦ continuous_id).continuousAt))
    have hpath0 : path 0 = (0, 0, 0, 0) := by ext <;> simp [path]
    have hev : ∀ᶠ t : ℝ in 𝓝 0,
        doublyAugLagReduced f G k alpha beta 0 0 0 0 ≤
          doublyAugLagReduced f G k alpha beta 0 0 (fun _ ↦ t) (fun _ ↦ t) := by
      simpa [path] using (hpath0 ▸ hcont.tendsto).eventually hmin
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hle⟩ := hev
    let t₀ : ℝ := min (ε / 2) 1
    have ht₀_pos : 0 < t₀ := lt_min (half_pos hε) one_pos
    have ht₀_dist : dist t₀ 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have ht₀_abs : |t₀| ≤ 2 := by
      rw [abs_of_pos ht₀_pos]
      exact (min_le_right _ _).trans (by norm_num)
    linarith [hlt t₀ ht₀_pos.ne' ht₀_abs, hle ht₀_dist]
  exact ⟨hkkt, hlt, hnotmin⟩

end ErrataCounterexamples

end Papers.arxiv_2606_02925
