module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Anastasios Kyrillidis,
   "Understanding the Subspace Stabilization of the Hessian and Gradient Covariance Matrix",
   arXiv:2609.31983 (v1), https://arxiv.org/abs/2609.31983. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Sqrt

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Bulk-Subspace Hessian Projection Bounds and Matrix Cauchy–Schwarz

Formalizes Lemma 1 (`\label{lem:matrix_cauchy}`, Appendix F) and Theorem 2
(`\label{thm:hessian_proj}`, Section 3.2 and Appendix C) of Fangshuo Liao and Anastasios Kyrillidis,
*Understanding the Subspace Stabilization of the Hessian and Gradient Covariance Matrix*
(`arXiv:2609.31983v1`), on canonical `Matrix` and `EuclideanSpace` carriers:

- `matrix_cauchy_schwarz`: for any symmetric positive semidefinite matrix `M` and matrices `Q, P`,
  `spectralNorm (Qᵀ * M * P) ^ 2 ≤ spectralNorm (Qᵀ * M * Q) * spectralNorm (Pᵀ * M * P)`;
- `minEigenvalue_ge_neg_iff_posSemidef_add_smul_one`: spectral characterization of
  `λ_min(H) ≥ -ν` via `PosSemidef (H + ν • 1)`;
- `thm_hessian_proj`: given `H = ∑_c (n_c / n) • H_c` with `λ_min(H_c) ≥ -ν` (`0 ≤ ν`),
  orthogonal projector `P`, and `ε ≥ spectralNorm ((1 - P) * H * (1 - P))`, establishes
  `λ_min(H) ≥ -ν`, `spectralNorm ((1 - P) * H) ≤ 2 * √((ε + ν) * (spectralNorm H + ν))`,
  and `spectralNorm ((1 - P) * H_c) ≤ (2 * n / n_c) * √((ε + ν) * (spectralNorm H + ν))`.

## Source correspondence

* `main.tex` (`arXiv:2609.31983v1`), Section 3.2, Appendices C & F:
  - `\label{lem:matrix_cauchy}` (Lemma 1) -> `matrix_cauchy_schwarz`
  - `\label{thm:hessian_proj}` (Theorem 2) -> `minEigenvalue_ge_neg_iff_posSemidef_add_smul_one`,
    `thm_hessian_proj`

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2609_31983

section MatrixCauchySchwarz

/-- **Lemma 1 (`lem:matrix_cauchy`)**: Let `M : Matrix d d ℝ` be symmetric positive semidefinite.
Then for all `Q : Matrix d m₁ ℝ` and `P : Matrix d m₂ ℝ`,
`spectralNorm (Qᵀ * M * P) ^ 2 ≤ spectralNorm (Qᵀ * M * Q) * spectralNorm (Pᵀ * M * P)`. -/
theorem matrix_cauchy_schwarz {d m₁ m₂ : Type*}
    [Fintype d] [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    {M : Matrix d d ℝ} (hM : M.PosSemidef)
    (Q : Matrix d m₁ ℝ) (P : Matrix d m₂ ℝ) :
    Matrix.spectralNorm (Qᵀ * M * P) ^ 2 ≤
      Matrix.spectralNorm (Qᵀ * M * Q) * Matrix.spectralNorm (Pᵀ * M * P) := by
  classical
  let S : Matrix d d ℝ := CFC.sqrt M
  have hS_symm : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian.eq]
  have hS_sq : S * S = M := by
    simpa [S, hS_symm] using hM.sqrt_mul_transpose_sqrt
  let A : Matrix d m₁ ℝ := S * Q
  let B : Matrix d m₂ ℝ := S * P
  have hQMP : Qᵀ * M * P = Aᵀ * B := by
    calc
      Qᵀ * M * P = Qᵀ * (S * S) * P := by rw [hS_sq]
      _ = (Qᵀ * Sᵀ) * (S * P) := by rw [hS_symm]; simp [Matrix.mul_assoc]
      _ = Aᵀ * B := by rw [Matrix.transpose_mul]
  have hQMQ : Qᵀ * M * Q = Aᵀ * A := by
    calc
      Qᵀ * M * Q = Qᵀ * (S * S) * Q := by rw [hS_sq]
      _ = (Qᵀ * Sᵀ) * (S * Q) := by rw [hS_symm]; simp [Matrix.mul_assoc]
      _ = Aᵀ * A := by rw [Matrix.transpose_mul]
  have hPMP : Pᵀ * M * P = Bᵀ * B := by
    calc
      Pᵀ * M * P = Pᵀ * (S * S) * P := by rw [hS_sq]
      _ = (Pᵀ * Sᵀ) * (S * P) := by rw [hS_symm]; simp [Matrix.mul_assoc]
      _ = Bᵀ * B := by rw [Matrix.transpose_mul]
  rw [hQMP, hQMQ, hPMP, Matrix.spectralNorm_transpose_mul_self,
    Matrix.spectralNorm_transpose_mul_self]
  have hmul : Matrix.spectralNorm (Aᵀ * B) ≤
      Matrix.spectralNorm A * Matrix.spectralNorm B := by
    simpa only [Matrix.spectralNorm_transpose] using Matrix.spectralNorm_mul_le Aᵀ B
  exact (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hmul 2).trans_eq (by ring)

end MatrixCauchySchwarz

section HessianProjectionBounds

variable {p C n : ℕ}

/-- Minimum eigenvalue `λ_min(H)` of a real symmetric matrix `H : Matrix (Fin p) (Fin p) ℝ`
(sorted in descending order via `Matrix.IsHermitian.eigenvalues₀`). -/
noncomputable def minEigenvalue {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.IsSymm) : ℝ :=
  if hp : 0 < p then
    (Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues₀ ⟨p - 1, by simp; omega⟩
  else 0

/-- For `0 < p` and symmetric `H`, `λ_min(H) ≥ -ν` is equivalent to `PosSemidef (H + ν • 1)`. -/
theorem minEigenvalue_ge_neg_iff_posSemidef_add_smul_one (hp : 0 < p)
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.IsSymm) (ν : ℝ) :
    -ν ≤ minEigenvalue hH ↔ (H + ν • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef := by
  have hHerm : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH
  have hHermShift : (H + ν • (1 : Matrix (Fin p) (Fin p) ℝ)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    have hHij : H j i = H i j := congrFun (congrFun hH i) j
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, eq_comm, hHij]
  simp only [minEigenvalue, hp, ↓reduceDIte]
  constructor
  · intro hmin
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHermShift, fun y ↦ ?_⟩
    let x : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 y
    let b := hHerm.eigenvectorBasis
    have hx : ∑ j : Fin p, b.repr x j • b j = x := b.sum_repr x
    have hbj : ∀ j : Fin p,
        (H + ν • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin (b j) =
          (hHerm.eigenvalues j + ν) • b j := by
      intro j
      ext i
      change ((H + ν • 1) *ᵥ (b j).ofLp) i = ((hHerm.eigenvalues j + ν) • b j).ofLp i
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      have heig_j : (H *ᵥ (b j).ofLp) i = hHerm.eigenvalues j * (b j).ofLp i :=
        congrFun (hHerm.mulVec_eigenvectorBasis j) i
      simp [heig_j, add_mul]
    have hTx : (H + ν • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin x =
        ∑ j : Fin p, (b.repr x j * (hHerm.eigenvalues j + ν)) • b j := by
      conv_lhs => rw [← hx]
      simp only [map_sum, map_smul, hbj, smul_smul]
    have hrepr_Tx : ∀ k : Fin p,
        (b.repr ((H + ν • 1).toEuclideanLin x)).ofLp k =
          b.repr x k * (hHerm.eigenvalues k + ν) := by
      intro k
      rw [hTx, map_sum]
      simp [b.repr_self, Pi.single_apply]
    have hinner_eq : ⟪x, (H + ν • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin x⟫_ℝ =
        ∑ j : Fin p, (b.repr x j) ^ 2 * (hHerm.eigenvalues j + ν) := by
      rw [← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, hrepr_Tx]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hquad_inner : star y ⬝ᵥ ((H + ν • 1) *ᵥ y) =
        ⟪x, (H + ν • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin x⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, star_trivial]
      rfl
    rw [hquad_inner, hinner_eq]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    let k : Fin (Fintype.card (Fin p)) :=
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))).symm j
    have heig : hHerm.eigenvalues j = hHerm.eigenvalues₀ k := rfl
    have hk : k.1 < p := by simpa [Fintype.card_fin] using k.2
    have hanti : hHerm.eigenvalues₀ ⟨p - 1, by rw [Fintype.card_fin]; omega⟩ ≤
        hHerm.eigenvalues₀ k :=
      hHerm.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr (by simp; omega))
    exact mul_nonneg (sq_nonneg _) (by linarith)
  · intro hpsd
    let kLast : Fin (Fintype.card (Fin p)) := ⟨p - 1, by rw [Fintype.card_fin]; omega⟩
    let jLast : Fin p := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))) kLast
    have heig : hHerm.eigenvalues jLast = hHerm.eigenvalues₀ kLast := by
      change hHerm.eigenvalues₀
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))).symm jLast) =
        hHerm.eigenvalues₀ kLast
      rw [Equiv.symm_apply_apply]
    let v : EuclideanSpace ℝ (Fin p) := hHerm.eigenvectorBasis jLast
    have hv_norm : ‖v‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 jLast
    have hv_eig : H *ᵥ v.ofLp = hHerm.eigenvalues jLast • v.ofLp := by
      simpa [v] using hHerm.mulVec_eigenvectorBasis jLast
    have hquad : 0 ≤ star v.ofLp ⬝ᵥ ((H + ν • 1) *ᵥ v.ofLp) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v.ofLp
    have hcalc : star v.ofLp ⬝ᵥ ((H + ν • 1) *ᵥ v.ofLp) = hHerm.eigenvalues jLast + ν := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        hv_eig, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hvv : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
        have h1 : ‖v‖ ^ 2 = star v.ofLp ⬝ᵥ v.ofLp := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [dotProduct, sq, Real.norm_eq_abs]
        linarith [show ‖v‖ ^ 2 = 1 by rw [hv_norm]; norm_num]
      rw [hvv]
      ring
    linarith

private theorem posSemidef_symm_mul_mul_same {M Q : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.PosSemidef) (hQT : Qᵀ = Q) : (Q * M * Q).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun y ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hQ1 : Q j k = Q k j := congrFun (congrFun hQT k) j
    have hQ2 : Q l i = Q i l := congrFun (congrFun hQT i) l
    have hM1 : M k l = M l k := congrFun (congrFun hM.isHermitian.eq l) k
    rw [hQ1, hQ2, hM1]; ring
  · have hquad : 0 ≤ star (Q *ᵥ y) ⬝ᵥ (M *ᵥ (Q *ᵥ y)) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (Q *ᵥ y)
    have heq : star y ⬝ᵥ ((Q * M * Q) *ᵥ y) = star (Q *ᵥ y) ⬝ᵥ (M *ᵥ (Q *ᵥ y)) := by
      calc
        star y ⬝ᵥ ((Q * M * Q) *ᵥ y) = star y ⬝ᵥ (Q *ᵥ ((M * Q) *ᵥ y)) := by
          rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = (star y ᵥ* Q) ⬝ᵥ ((M * Q) *ᵥ y) := Matrix.dotProduct_mulVec _ _ _
        _ = (Qᵀ *ᵥ star y) ⬝ᵥ (M *ᵥ (Q *ᵥ y)) := by
          rw [Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
        _ = star (Q *ᵥ y) ⬝ᵥ (M *ᵥ (Q *ᵥ y)) := by
          rw [hQT, star_trivial, star_trivial]
    rw [heq]
    exact hquad

private theorem spectralNorm_proj_le_one {P : Matrix (Fin p) (Fin p) ℝ}
    (hPT : Pᵀ = P) (hP2 : P * P = P) : Matrix.spectralNorm P ≤ 1 := by
  by_cases hP0 : P = 0
  · simp [hP0]
  · have hsp_pos : 0 < Matrix.spectralNorm P :=
      lt_of_le_of_ne (Matrix.spectralNorm_nonneg P)
        (Ne.symm (mt (Matrix.spectralNorm_eq_zero_iff P).mp hP0))
    have hsq : Matrix.spectralNorm P ^ 2 = Matrix.spectralNorm P := by
      calc
        Matrix.spectralNorm P ^ 2 = Matrix.spectralNorm (Pᵀ * P) :=
          (Matrix.spectralNorm_transpose_mul_self P).symm
        _ = Matrix.spectralNorm P := by rw [hPT, hP2]
    nlinarith

private theorem spectralNorm_posSemidef_le_of_quad_le
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hquad : ∀ y : EuclideanSpace ℝ (Fin p), star y.ofLp ⬝ᵥ (A *ᵥ y.ofLp) ≤ c * ‖y‖ ^ 2) :
    Matrix.spectralNorm A ≤ c := by
  classical
  let S : Matrix (Fin p) (Fin p) ℝ := CFC.sqrt A
  have hS_symm : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq]
  have hS_sq : S * S = A := by simpa [S, hS_symm] using hA.sqrt_mul_transpose_sqrt
  have hS_norm : Matrix.spectralNorm S ≤ Real.sqrt c := by
    rw [Matrix.spectralNorm_le_iff (Real.sqrt_nonneg c)]
    intro y
    have hSy_sq : ‖S.toEuclideanLin y‖ ^ 2 = star y.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
      calc
        ‖S.toEuclideanLin y‖ ^ 2 = ⟪S.toEuclideanLin y, S.toEuclideanLin y⟫_ℝ :=
          (real_inner_self_eq_norm_sq _).symm
        _ = (S *ᵥ y.ofLp) ⬝ᵥ (S *ᵥ y.ofLp) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          rfl
        _ = (Sᵀ *ᵥ y.ofLp) ⬝ᵥ (S *ᵥ y.ofLp) := by rw [hS_symm]
        _ = (y.ofLp ᵥ* S) ⬝ᵥ (S *ᵥ y.ofLp) := by rw [Matrix.mulVec_transpose]
        _ = y.ofLp ⬝ᵥ (S *ᵥ (S *ᵥ y.ofLp)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star y.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
          rw [star_trivial, Matrix.mulVec_mulVec, hS_sq]
    have hsq : ‖S.toEuclideanLin y‖ ^ 2 ≤ (Real.sqrt c * ‖y‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc, hSy_sq]
      exact hquad y
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  calc
    Matrix.spectralNorm A = Matrix.spectralNorm (Sᵀ * S) := by rw [hS_symm, hS_sq]
    _ = Matrix.spectralNorm S ^ 2 := Matrix.spectralNorm_transpose_mul_self S
    _ ≤ Real.sqrt c ^ 2 := pow_le_pow_left₀ (Matrix.spectralNorm_nonneg S) hS_norm 2
    _ = c := Real.sq_sqrt hc

private theorem spectralNorm_posSemidef_le_of_sub_posSemidef
    {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (hsub : (B - A).PosSemidef) :
    Matrix.spectralNorm A ≤ Matrix.spectralNorm B := by
  have hB : B.PosSemidef := by simpa using hA.add hsub
  refine spectralNorm_posSemidef_le_of_quad_le hA (Matrix.spectralNorm_nonneg B) fun y ↦ ?_
  have hquad_sub : 0 ≤ star y.ofLp ⬝ᵥ ((B - A) *ᵥ y.ofLp) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hsub).2 y.ofLp
  have hquad_le : star y.ofLp ⬝ᵥ (A *ᵥ y.ofLp) ≤ star y.ofLp ⬝ᵥ (B *ᵥ y.ofLp) := by
    rw [Matrix.sub_mulVec, dotProduct_sub] at hquad_sub
    linarith
  have hB_bound : star y.ofLp ⬝ᵥ (B *ᵥ y.ofLp) ≤ Matrix.spectralNorm B * ‖y‖ ^ 2 := by
    have hinner : star y.ofLp ⬝ᵥ (B *ᵥ y.ofLp) = ⟪y, B.toEuclideanLin y⟫_ℝ := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hinner]
    calc
      ⟪y, B.toEuclideanLin y⟫_ℝ ≤ ‖y‖ * ‖B.toEuclideanLin y‖ := real_inner_le_norm _ _
      _ ≤ ‖y‖ * (Matrix.spectralNorm B * ‖y‖) :=
        mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm B y) (norm_nonneg y)
      _ = Matrix.spectralNorm B * ‖y‖ ^ 2 := by ring
  exact hquad_le.trans hB_bound

private theorem spectralNorm_sub_posSemidef_le_of_le
    {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    {α : ℝ} (hαA : Matrix.spectralNorm A ≤ α) (hαB : Matrix.spectralNorm B ≤ α) :
    Matrix.spectralNorm (A - B) ≤ α := by
  have hα : 0 ≤ α := (Matrix.spectralNorm_nonneg A).trans hαA
  have hAB_symm : (A - B).IsSymm := by
    ext i j
    have hAij : A j i = A i j := congrFun (congrFun hA.isHermitian.eq i) j
    have hBij : B j i = B i j := congrFun (congrFun hB.isHermitian.eq i) j
    simp [Matrix.transpose_apply, Matrix.sub_apply, hAij, hBij]
  let T := (A - B).toEuclideanLin
  have hsymm_T : ∀ a b : EuclideanSpace ℝ (Fin p), ⟪a, T b⟫_ℝ = ⟪T a, b⟫_ℝ := by
    intro a b
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change star ((A - B) *ᵥ b.ofLp) ⬝ᵥ a.ofLp = star b.ofLp ⬝ᵥ ((A - B) *ᵥ a.ofLp)
    rw [star_trivial, star_trivial, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hAB_symm.eq, dotProduct_comm]
  have hsq : Matrix.spectralNorm (A - B) ^ 2 ≤ α ^ 2 := by
    rw [← Matrix.spectralNorm_transpose_mul_self (A - B), hAB_symm.eq]
    have hOne_psd : (1 : Matrix (Fin p) (Fin p) ℝ).PosSemidef := by
      have hd : (Matrix.diagonal (fun _ : Fin p ↦ (1 : ℝ))).PosSemidef :=
        Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ zero_le_one
      simpa using hd
    have hAA : ((A - B) * (A - B)).PosSemidef := by
      simpa using posSemidef_symm_mul_mul_same hOne_psd hAB_symm
    refine spectralNorm_posSemidef_le_of_quad_le hAA (sq_nonneg α) fun y ↦ ?_
    have hy_sq : star y.ofLp ⬝ᵥ (((A - B) * (A - B)) *ᵥ y.ofLp) = ‖T y‖ ^ 2 := by
      calc
        star y.ofLp ⬝ᵥ (((A - B) * (A - B)) *ᵥ y.ofLp) =
            star y.ofLp ⬝ᵥ ((A - B) *ᵥ ((A - B) *ᵥ y.ofLp)) := by
          rw [Matrix.mulVec_mulVec]
        _ = ((A - B)ᵀ *ᵥ star y.ofLp) ⬝ᵥ ((A - B) *ᵥ y.ofLp) := by
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        _ = star ((A - B) *ᵥ y.ofLp) ⬝ᵥ ((A - B) *ᵥ y.ofLp) := by
          rw [hAB_symm.eq, star_trivial, star_trivial]
        _ = ⟪T y, T y⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          rfl
        _ = ‖T y‖ ^ 2 := real_inner_self_eq_norm_sq _
    rw [hy_sq]
    have hpol : ∀ z : EuclideanSpace ℝ (Fin p), |⟪z, T z⟫_ℝ| ≤ α * ‖z‖ ^ 2 := by
      intro z
      have hqA : 0 ≤ star z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 z.ofLp
      have hqB : 0 ≤ star z.ofLp ⬝ᵥ (B *ᵥ z.ofLp) :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 z.ofLp
      have hqA_le : star z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) ≤ α * ‖z‖ ^ 2 := by
        have hinner : star z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) = ⟪z, A.toEuclideanLin z⟫_ℝ := by
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
        rw [hinner]
        calc
          ⟪z, A.toEuclideanLin z⟫_ℝ ≤ ‖z‖ * ‖A.toEuclideanLin z‖ := real_inner_le_norm _ _
          _ ≤ ‖z‖ * (Matrix.spectralNorm A * ‖z‖) :=
            mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm A z)
              (norm_nonneg z)
          _ ≤ ‖z‖ * (α * ‖z‖) := by gcongr
          _ = α * ‖z‖ ^ 2 := by ring
      have hqB_le : star z.ofLp ⬝ᵥ (B *ᵥ z.ofLp) ≤ α * ‖z‖ ^ 2 := by
        have hinner : star z.ofLp ⬝ᵥ (B *ᵥ z.ofLp) = ⟪z, B.toEuclideanLin z⟫_ℝ := by
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
        rw [hinner]
        calc
          ⟪z, B.toEuclideanLin z⟫_ℝ ≤ ‖z‖ * ‖B.toEuclideanLin z‖ := real_inner_le_norm _ _
          _ ≤ ‖z‖ * (Matrix.spectralNorm B * ‖z‖) :=
            mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm B z)
              (norm_nonneg z)
          _ ≤ ‖z‖ * (α * ‖z‖) := by gcongr
          _ = α * ‖z‖ ^ 2 := by ring
      have hinner_z : ⟪z, T z⟫_ℝ =
          star z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) - star z.ofLp ⬝ᵥ (B *ᵥ z.ofLp) := by
        simp [T, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sub_mul,
          Finset.sum_sub_distrib, mul_comm]
      rw [hinner_z, abs_le]
      constructor <;> linarith
    by_cases hy0 : y = 0
    · simp [T, hy0]
    · let w := T y
      by_cases hw0 : w = 0
      · change ‖w‖ ^ 2 ≤ α ^ 2 * ‖y‖ ^ 2
        rw [hw0]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        let t : ℝ := Real.sqrt (‖w‖ / ‖y‖)
        have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hw_pos hy_pos)
        have ht_sq : t ^ 2 = ‖w‖ / ‖y‖ := Real.sq_sqrt (div_nonneg hw_pos.le hy_pos.le)
        let u := t • y
        let v := t⁻¹ • w
        have hsymm_uv : ⟪u, T v⟫_ℝ = ⟪v, T u⟫_ℝ :=
          (hsymm_T u v).trans (real_inner_comm _ _)
        have h4 : 4 * ⟪u, T v⟫_ℝ = ⟪u + v, T (u + v)⟫_ℝ - ⟪u - v, T (u - v)⟫_ℝ := by
          rw [T.map_add, T.map_sub, inner_add_left, inner_add_right, inner_add_right,
            inner_sub_left, inner_sub_right, inner_sub_right, hsymm_uv]
          ring
        have h4_le : 4 * ⟪u, T v⟫_ℝ ≤ α * (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2) := by
          rw [h4]
          have hplus := (abs_le.mp (hpol (u + v))).2
          have hminus := (abs_le.mp (hpol (u - v))).1
          linarith
        have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) :=
          parallelogram_law_with_norm ℝ u v
        have huv_inner : ⟪u, T v⟫_ℝ = ‖w‖ ^ 2 := by
          simp only [u, v, T.map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
          rw [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul, hsymm_T]
          exact real_inner_self_eq_norm_sq w
        have hu_sq : ‖u‖ ^ 2 = ‖w‖ * ‖y‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow, ht_sq,
            div_mul_eq_mul_div, sq, ← mul_assoc, mul_div_cancel_right₀ _ hy_pos.ne']
        have hv_sq : ‖v‖ ^ 2 = ‖w‖ * ‖y‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), mul_pow, inv_pow,
            ht_sq, inv_div, div_mul_eq_mul_div, sq, mul_div_assoc,
            mul_div_cancel_right₀ _ hw_pos.ne', mul_comm]
        rw [hpar, huv_inner, hu_sq, hv_sq] at h4_le
        have hstep : 4 * ‖w‖ ^ 2 ≤ 4 * (α * ‖w‖ * ‖y‖) := by linarith
        have hw_le : ‖w‖ ≤ α * ‖y‖ := by nlinarith
        have hsq_w : ‖w‖ ^ 2 ≤ (α * ‖y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg w) hw_le 2
        exact hsq_w.trans_eq (by ring)
  exact (sq_le_sq₀ (Matrix.spectralNorm_nonneg _) hα).mp hsq

/-- **Theorem 2 (`thm:hessian_proj`)**: Suppose `H = ∑_{c=1}^C (n_c / n) • H_c` where each `H_c`
is symmetric with `λ_min(H_c) ≥ -ν` (`0 ≤ ν`) and `n_c > 0`, `∑_c n_c = n`. Let `P` be an
orthogonal projection matrix (`Pᵀ = P`, `P * P = P`) and `ε ≥ spectralNorm ((1 - P) * H * (1 - P))`.
Then:
1. `λ_min(H) ≥ -ν`;
2. `spectralNorm ((1 - P) * H) ≤ 2 * √((ε + ν) * (spectralNorm H + ν))`;
3. For every `c`,
   `spectralNorm ((1 - P) * H_c) ≤ (2 * n / n_c) * √((ε + ν) * (spectralNorm H + ν))`. -/
theorem thm_hessian_proj (hp : 0 < p) (hC : 0 < C)
    (nc : Fin C → ℕ) (hnc_pos : ∀ c : Fin C, 0 < nc c) (hsum_nc : ∑ c : Fin C, nc c = n)
    (Hc : Fin C → Matrix (Fin p) (Fin p) ℝ)
    (hHc_symm : ∀ c : Fin C, (Hc c).IsSymm)
    {P : Matrix (Fin p) (Fin p) ℝ} (hPT : Pᵀ = P) (hP2 : P * P = P)
    {ν ε : ℝ} (hν : 0 ≤ ν)
    (hmin_c : ∀ c : Fin C, -ν ≤ minEigenvalue (hHc_symm c))
    (heps : Matrix.spectralNorm ((1 - P) *
      (∑ c : Fin C, ((nc c : ℝ) / (n : ℝ)) • Hc c) * (1 - P)) ≤ ε) :
    let H := ∑ c : Fin C, ((nc c : ℝ) / (n : ℝ)) • Hc c
    ∃ (hH_symm : H.IsSymm),
      -ν ≤ minEigenvalue hH_symm ∧
      Matrix.spectralNorm ((1 - P) * H) ≤
        2 * Real.sqrt ((ε + ν) * (Matrix.spectralNorm H + ν)) ∧
      ∀ c : Fin C, Matrix.spectralNorm ((1 - P) * Hc c) ≤
        (2 * (n : ℝ) / (nc c : ℝ)) * Real.sqrt ((ε + ν) * (Matrix.spectralNorm H + ν)) := by
  classical
  intro H
  have hn_pos : 0 < n := by
    obtain ⟨c₀⟩ : Nonempty (Fin C) := Fin.pos_iff_nonempty.mp hC
    calc
      0 < nc c₀ := hnc_pos c₀
      _ ≤ ∑ c : Fin C, nc c := Finset.single_le_sum (fun c _ ↦ Nat.zero_le _) (Finset.mem_univ c₀)
      _ = n := hsum_nc
  have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hsum_w : ∑ c : Fin C, ((nc c : ℝ) / (n : ℝ)) = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, hsum_nc]
    field_simp [hnne]
  have hH_symm : H.IsSymm := by
    ext i j
    simp only [H, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.sum_apply, Matrix.smul_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hcij : (Hc c)ᵀ i j = Hc c i j := congrFun (congrFun (hHc_symm c) i) j
    rw [hcij]
  have hpsd_c : ∀ c : Fin C, (Hc c + ν • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef :=
    fun c ↦ (minEigenvalue_ge_neg_iff_posSemidef_add_smul_one hp (hHc_symm c) ν).mp (hmin_c c)
  have hshift_H : H + ν • (1 : Matrix (Fin p) (Fin p) ℝ) =
      ∑ c : Fin C, ((nc c : ℝ) / (n : ℝ)) • (Hc c + ν • 1) := by
    dsimp only [H]
    simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hsum_w, one_smul]
  have hpsd_H : (H + ν • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef := by
    rw [hshift_H]
    exact Matrix.posSemidef_sum Finset.univ fun c _ ↦
      Matrix.PosSemidef.smul (hpsd_c c) (by positivity)
  have hmin_H : -ν ≤ minEigenvalue hH_symm :=
    (minEigenvalue_ge_neg_iff_posSemidef_add_smul_one hp hH_symm ν).mpr hpsd_H
  refine ⟨hH_symm, hmin_H, ?_⟩
  let Q : Matrix (Fin p) (Fin p) ℝ := 1 - P
  have hQT : Qᵀ = Q := by simp [Q, hPT]
  have hQ2 : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP2]
    abel
  have hQ_le_one : Matrix.spectralNorm Q ≤ 1 := spectralNorm_proj_le_one hQT hQ2
  have hP_le_one : Matrix.spectralNorm P ≤ 1 := spectralNorm_proj_le_one hPT hP2
  let ε₀ : ℝ := Matrix.spectralNorm (Q * H * Q)
  have hε₀_le_ε : ε₀ ≤ ε := heps
  have hε₀_le_H : ε₀ ≤ Matrix.spectralNorm H := by
    calc
      ε₀ = Matrix.spectralNorm (Q * H * Q) := rfl
      _ ≤ Matrix.spectralNorm (Q * H) * Matrix.spectralNorm Q := Matrix.spectralNorm_mul_le _ _
      _ ≤ (Matrix.spectralNorm Q * Matrix.spectralNorm H) * Matrix.spectralNorm Q :=
        mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_nonneg _)
      _ ≤ (1 * Matrix.spectralNorm H) * 1 := by
        refine mul_le_mul ?_ hQ_le_one (Matrix.spectralNorm_nonneg _)
          (mul_nonneg zero_le_one (Matrix.spectralNorm_nonneg _))
        exact mul_le_mul_of_nonneg_right hQ_le_one (Matrix.spectralNorm_nonneg _)
      _ = Matrix.spectralNorm H := by ring
  have hε₀_nu : 0 ≤ ε₀ + ν := add_nonneg (Matrix.spectralNorm_nonneg _) hν
  have hH_nu : 0 ≤ Matrix.spectralNorm H + ν := add_nonneg (Matrix.spectralNorm_nonneg _) hν
  have hQ_shift_H_Q : Matrix.spectralNorm (Q * (H + ν • 1) * Q) ≤ ε₀ + ν := by
    have hdecomp : Q * (H + ν • 1) * Q = Q * H * Q + ν • Q := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hQ2]
    rw [hdecomp]
    calc
      Matrix.spectralNorm (Q * H * Q + ν • Q) ≤
          Matrix.spectralNorm (Q * H * Q) + Matrix.spectralNorm (ν • Q) :=
        Matrix.spectralNorm_add_le _ _
      _ = ε₀ + |ν| * Matrix.spectralNorm Q := by rw [Matrix.spectralNorm_smul]
      _ = ε₀ + ν * Matrix.spectralNorm Q := by rw [abs_of_nonneg hν]
      _ ≤ ε₀ + ν * 1 := by gcongr
      _ = ε₀ + ν := by ring
  have hP_shift_H_P : Matrix.spectralNorm (P * (H + ν • 1) * P) ≤ Matrix.spectralNorm H + ν := by
    have hdecomp : P * (H + ν • 1) * P = P * H * P + ν • P := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hP2]
    rw [hdecomp]
    have hPHP : Matrix.spectralNorm (P * H * P) ≤ Matrix.spectralNorm H := by
      calc
        Matrix.spectralNorm (P * H * P) ≤
            Matrix.spectralNorm (P * H) * Matrix.spectralNorm P := Matrix.spectralNorm_mul_le _ _
        _ ≤ (Matrix.spectralNorm P * Matrix.spectralNorm H) * Matrix.spectralNorm P :=
          mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_nonneg _)
        _ ≤ (1 * Matrix.spectralNorm H) * 1 := by
          refine mul_le_mul ?_ hP_le_one (Matrix.spectralNorm_nonneg _)
            (mul_nonneg zero_le_one (Matrix.spectralNorm_nonneg _))
          exact mul_le_mul_of_nonneg_right hP_le_one (Matrix.spectralNorm_nonneg _)
        _ = Matrix.spectralNorm H := by ring
    calc
      Matrix.spectralNorm (P * H * P + ν • P) ≤
          Matrix.spectralNorm (P * H * P) + Matrix.spectralNorm (ν • P) :=
        Matrix.spectralNorm_add_le _ _
      _ = Matrix.spectralNorm (P * H * P) + ν * Matrix.spectralNorm P := by
        rw [Matrix.spectralNorm_smul, abs_of_nonneg hν]
      _ ≤ Matrix.spectralNorm H + ν * 1 :=
        add_le_add hPHP (mul_le_mul_of_nonneg_left hP_le_one hν)
      _ = Matrix.spectralNorm H + ν := by ring
  have hε₀_sqrt : ε₀ + ν ≤ Real.sqrt ((ε₀ + ν) * (Matrix.spectralNorm H + ν)) := by
    have hsq : (ε₀ + ν) ^ 2 ≤ Real.sqrt ((ε₀ + ν) * (Matrix.spectralNorm H + ν)) ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg hε₀_nu hH_nu), sq]
      exact mul_le_mul_of_nonneg_left (by linarith) hε₀_nu
    exact (sq_le_sq₀ hε₀_nu (Real.sqrt_nonneg _)).mp hsq
  have hmono : Real.sqrt ((ε₀ + ν) * (Matrix.spectralNorm H + ν)) ≤
      Real.sqrt ((ε + ν) * (Matrix.spectralNorm H + ν)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) hH_nu)
  -- Part 2: bound spectralNorm (Q * H)
  have hQH_bound : Matrix.spectralNorm (Q * H) ≤
      2 * Real.sqrt ((ε + ν) * (Matrix.spectralNorm H + ν)) := by
    have hsplit : Q * H = Q * H * Q + Q * (H + ν • 1) * P := by
      have hPQ_add : Q + P = 1 := by simp [Q]
      have hQP : Q * P = 0 := by simp [Q, Matrix.sub_mul, hP2]
      calc
        Q * H = Q * H * (Q + P) := by rw [hPQ_add, Matrix.mul_one]
        _ = Q * H * Q + Q * H * P := Matrix.mul_add _ _ _
        _ = Q * H * Q + Q * (H + ν • 1) * P := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, hQP, smul_zero, add_zero]
    have hcauchy : Matrix.spectralNorm (Q * (H + ν • 1) * P) ≤
        Real.sqrt ((ε₀ + ν) * (Matrix.spectralNorm H + ν)) := by
      have hmc := matrix_cauchy_schwarz hpsd_H Q P
      rw [hQT, hPT] at hmc
      have hsq : Matrix.spectralNorm (Q * (H + ν • 1) * P) ^ 2 ≤
          Real.sqrt ((ε₀ + ν) * (Matrix.spectralNorm H + ν)) ^ 2 := by
        rw [Real.sq_sqrt (mul_nonneg hε₀_nu hH_nu)]
        exact hmc.trans (mul_le_mul hQ_shift_H_Q hP_shift_H_P (Matrix.spectralNorm_nonneg _) hε₀_nu)
      exact (sq_le_sq₀ (Matrix.spectralNorm_nonneg _) (Real.sqrt_nonneg _)).mp hsq
    calc
      Matrix.spectralNorm (Q * H) =
          Matrix.spectralNorm (Q * H * Q + Q * (H + ν • 1) * P) := by
        conv_lhs => rw [hsplit]
      _ ≤ Matrix.spectralNorm (Q * H * Q) + Matrix.spectralNorm (Q * (H + ν • 1) * P) :=
        Matrix.spectralNorm_add_le _ _
      _ ≤ ε₀ + ν + Real.sqrt ((ε₀ + ν) * (Matrix.spectralNorm H + ν)) := by linarith
      _ ≤ 2 * Real.sqrt ((ε₀ + ν) * (Matrix.spectralNorm H + ν)) := by linarith
      _ ≤ 2 * Real.sqrt ((ε + ν) * (Matrix.spectralNorm H + ν)) := by linarith
  refine ⟨hQH_bound, fun c ↦ ?_⟩
  -- Part 3: bound spectralNorm (Q * Hc c)
  have hwc_pos : (0 : ℝ) < (nc c : ℝ) / (n : ℝ) :=
    div_pos (Nat.cast_pos.mpr (hnc_pos c)) (Nat.cast_pos.mpr hn_pos)
  have hratio_ge_one : (1 : ℝ) ≤ (n : ℝ) / (nc c : ℝ) := by
    rw [one_le_div (Nat.cast_pos.mpr (hnc_pos c))]
    exact Nat.cast_le.mpr (hsum_nc ▸
      Finset.single_le_sum (fun c' _ ↦ Nat.zero_le _) (Finset.mem_univ c))
  have hdom : ((H + ν • 1) - ((nc c : ℝ) / (n : ℝ)) • (Hc c + ν • 1)).PosSemidef := by
    rw [hshift_H]
    have hsub : (∑ c' : Fin C, ((nc c' : ℝ) / (n : ℝ)) • (Hc c' + ν • 1)) -
        ((nc c : ℝ) / (n : ℝ)) • (Hc c + ν • 1) =
        ∑ c' ∈ Finset.univ.erase c, ((nc c' : ℝ) / (n : ℝ)) • (Hc c' + ν • 1) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
      abel
    rw [hsub]
    exact Matrix.posSemidef_sum _ fun c' _ ↦
      Matrix.PosSemidef.smul (hpsd_c c') (by positivity)
  have hQ_Hc_psd : (Q * (Hc c + ν • 1) * Q).PosSemidef :=
    posSemidef_symm_mul_mul_same (hpsd_c c) hQT
  have hP_Hc_psd : (P * (Hc c + ν • 1) * P).PosSemidef :=
    posSemidef_symm_mul_mul_same (hpsd_c c) hPT
  have hdom_Q : (Q * (H + ν • 1) * Q -
      ((nc c : ℝ) / (n : ℝ)) • (Q * (Hc c + ν • 1) * Q)).PosSemidef := by
    have h1 : Q * ((H + ν • 1) - ((nc c : ℝ) / (n : ℝ)) • (Hc c + ν • 1)) * Q =
        Q * (H + ν • 1) * Q - ((nc c : ℝ) / (n : ℝ)) • (Q * (Hc c + ν • 1) * Q) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [← h1]
    exact posSemidef_symm_mul_mul_same hdom hQT
  have hdom_P : (P * (H + ν • 1) * P -
      ((nc c : ℝ) / (n : ℝ)) • (P * (Hc c + ν • 1) * P)).PosSemidef := by
    have h1 : P * ((H + ν • 1) - ((nc c : ℝ) / (n : ℝ)) • (Hc c + ν • 1)) * P =
        P * (H + ν • 1) * P - ((nc c : ℝ) / (n : ℝ)) • (P * (Hc c + ν • 1) * P) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [← h1]
    exact posSemidef_symm_mul_mul_same hdom hPT
  have hQ_Hc_bound : Matrix.spectralNorm (Q * (Hc c + ν • 1) * Q) ≤
      ((n : ℝ) / (nc c : ℝ)) * (ε₀ + ν) := by
    have hle := spectralNorm_posSemidef_le_of_sub_posSemidef
      (Matrix.PosSemidef.smul hQ_Hc_psd hwc_pos.le) hdom_Q
    rw [Matrix.spectralNorm_smul, abs_of_pos hwc_pos] at hle
    have hle' : ((nc c : ℝ) / (n : ℝ)) * Matrix.spectralNorm (Q * (Hc c + ν • 1) * Q) ≤ ε₀ + ν :=
      hle.trans hQ_shift_H_Q
    calc
      Matrix.spectralNorm (Q * (Hc c + ν • 1) * Q) =
          ((n : ℝ) / (nc c : ℝ)) * (((nc c : ℝ) / (n : ℝ)) *
            Matrix.spectralNorm (Q * (Hc c + ν • 1) * Q)) := by
        field_simp [hnne, (Nat.cast_pos.mpr (hnc_pos c)).ne']
      _ ≤ ((n : ℝ) / (nc c : ℝ)) * (ε₀ + ν) :=
        mul_le_mul_of_nonneg_left hle' (by positivity)
  have hP_Hc_bound : Matrix.spectralNorm (P * (Hc c + ν • 1) * P) ≤
      ((n : ℝ) / (nc c : ℝ)) * (Matrix.spectralNorm H + ν) := by
    have hle := spectralNorm_posSemidef_le_of_sub_posSemidef
      (Matrix.PosSemidef.smul hP_Hc_psd hwc_pos.le) hdom_P
    rw [Matrix.spectralNorm_smul, abs_of_pos hwc_pos] at hle
    have hle' : ((nc c : ℝ) / (n : ℝ)) *
        Matrix.spectralNorm (P * (Hc c + ν • 1) * P) ≤ Matrix.spectralNorm H + ν :=
      hle.trans hP_shift_H_P
    calc
      Matrix.spectralNorm (P * (Hc c + ν • 1) * P) =
          ((n : ℝ) / (nc c : ℝ)) * (((nc c : ℝ) / (n : ℝ)) *
            Matrix.spectralNorm (P * (Hc c + ν • 1) * P)) := by
        field_simp [hnne, (Nat.cast_pos.mpr (hnc_pos c)).ne']
      _ ≤ ((n : ℝ) / (nc c : ℝ)) * (Matrix.spectralNorm H + ν) :=
        mul_le_mul_of_nonneg_left hle' (by positivity)
  have hcauchy_c : Matrix.spectralNorm (Q * (Hc c + ν • 1) * P) ≤
      ((n : ℝ) / (nc c : ℝ)) * Real.sqrt ((ε₀ + ν) * (Matrix.spectralNorm H + ν)) := by
    have hmc := matrix_cauchy_schwarz (hpsd_c c) Q P
    rw [hQT, hPT] at hmc
    have hprod : Matrix.spectralNorm (Q * (Hc c + ν • 1) * Q) *
        Matrix.spectralNorm (P * (Hc c + ν • 1) * P) ≤
        (((n : ℝ) / (nc c : ℝ)) * Real.sqrt ((ε₀ + ν) * (Matrix.spectralNorm H + ν))) ^ 2 := by
      calc
        Matrix.spectralNorm (Q * (Hc c + ν • 1) * Q) *
            Matrix.spectralNorm (P * (Hc c + ν • 1) * P)
            ≤ (((n : ℝ) / (nc c : ℝ)) * (ε₀ + ν)) *
                (((n : ℝ) / (nc c : ℝ)) * (Matrix.spectralNorm H + ν)) :=
              mul_le_mul hQ_Hc_bound hP_Hc_bound (Matrix.spectralNorm_nonneg _) (by positivity)
        _ = ((n : ℝ) / (nc c : ℝ)) ^ 2 * ((ε₀ + ν) * (Matrix.spectralNorm H + ν)) := by ring
        _ = (((n : ℝ) / (nc c : ℝ)) *
              Real.sqrt ((ε₀ + ν) * (Matrix.spectralNorm H + ν))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg hε₀_nu hH_nu)]
    exact (sq_le_sq₀ (Matrix.spectralNorm_nonneg _) (by positivity)).mp (hmc.trans hprod)
  have hnuQ_psd : (ν • Q).PosSemidef := by
    have hQQ : (Qᵀ * Q).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Q
    rw [hQT, hQ2] at hQQ
    exact Matrix.PosSemidef.smul hQQ hν
  have hnuQ_bound : Matrix.spectralNorm (ν • Q) ≤ ((n : ℝ) / (nc c : ℝ)) * (ε₀ + ν) := by
    rw [Matrix.spectralNorm_smul, abs_of_nonneg hν]
    calc
      ν * Matrix.spectralNorm Q ≤ ν * 1 := mul_le_mul_of_nonneg_left hQ_le_one hν
      _ ≤ 1 * (ε₀ + ν) := by linarith [Matrix.spectralNorm_nonneg (Q * H * Q)]
      _ ≤ ((n : ℝ) / (nc c : ℝ)) * (ε₀ + ν) :=
        mul_le_mul_of_nonneg_right hratio_ge_one hε₀_nu
  have hdiag_diff : Matrix.spectralNorm (Q * (Hc c + ν • 1) * Q - ν • Q) ≤
      ((n : ℝ) / (nc c : ℝ)) * (ε₀ + ν) :=
    spectralNorm_sub_posSemidef_le_of_le hQ_Hc_psd hnuQ_psd hQ_Hc_bound hnuQ_bound
  have hsplit_c : Q * Hc c = (Q * (Hc c + ν • 1) * Q - ν • Q) + Q * (Hc c + ν • 1) * P := by
    have hPQ_add : Q + P = 1 := by simp [Q]
    calc
      Q * Hc c = Q * (Hc c + ν • 1) * 1 - ν • Q := by
        simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]; abel
      _ = Q * (Hc c + ν • 1) * (Q + P) - ν • Q := by rw [hPQ_add]
      _ = (Q * (Hc c + ν • 1) * Q - ν • Q) + Q * (Hc c + ν • 1) * P := by
        rw [Matrix.mul_add]; abel
  calc
    Matrix.spectralNorm (Q * Hc c) ≤
        Matrix.spectralNorm (Q * (Hc c + ν • 1) * Q - ν • Q) +
          Matrix.spectralNorm (Q * (Hc c + ν • 1) * P) := by
      rw [hsplit_c]; exact Matrix.spectralNorm_add_le _ _
    _ ≤ ((n : ℝ) / (nc c : ℝ)) * (ε₀ + ν) +
          ((n : ℝ) / (nc c : ℝ)) * Real.sqrt ((ε₀ + ν) * (Matrix.spectralNorm H + ν)) :=
      add_le_add hdiag_diff hcauchy_c
    _ ≤ ((n : ℝ) / (nc c : ℝ)) * Real.sqrt ((ε₀ + ν) * (Matrix.spectralNorm H + ν)) +
          ((n : ℝ) / (nc c : ℝ)) * Real.sqrt ((ε₀ + ν) * (Matrix.spectralNorm H + ν)) := by
      gcongr
    _ = (2 * (n : ℝ) / (nc c : ℝ)) * Real.sqrt ((ε₀ + ν) * (Matrix.spectralNorm H + ν)) := by ring
    _ ≤ (2 * (n : ℝ) / (nc c : ℝ)) * Real.sqrt ((ε + ν) * (Matrix.spectralNorm H + ν)) :=
      mul_le_mul_of_nonneg_left hmono (by positivity)

end HessianProjectionBounds

end Papers.arxiv_2609_31983
