module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Meiling Wang and Yong Xia, "The Projected Hessian Quantification Theorem: An Exact Duality for
Constrained Eigenvalues", arXiv:2609.18538, https://arxiv.org/abs/2609.18538. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2609_18538.Attainability

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# First-Order Convergence Rate and Extrapolation

Formalization of Section 3.2 (`subsec:convergence_rate`) of Meiling Wang and Yong Xia's
*The Projected Hessian Quantification Theorem: An Exact Duality for Constrained Eigenvalues*
(`arXiv:2609.18538`).

## Main declarations

- **Algebraic identities for the first-order coupling constant**:
  `Papers.arxiv_2609_18538.couplingCoeff_eq_couplingConstant`,
  `Papers.arxiv_2609_18538.couplingCoeff_nonneg`,
  `Papers.arxiv_2609_18538.couplingCoeff_eq_zero_iff`,
  `Papers.arxiv_2609_18538.couplingCoeff_pos_of_not_attainable`,
  `Papers.arxiv_2609_18538.couplingCoeff_eq_of_isSimpleEigenvalue`.
- **First-order convergence rate (`thm:main_convergence`)**:
  `Papers.arxiv_2609_18538.thm_main_convergence`.
- **Finite-versus-asymptotic recovery dichotomy (`cor:convergence_patterns`)**:
  `Papers.arxiv_2609_18538.cor_convergence_patterns`,
  `Papers.arxiv_2609_18538.cor_convergence_patterns_zero`.
- **Two-level Richardson extrapolation (`cor:richardson_extrapolation`)**:
  `Papers.arxiv_2609_18538.cor_richardson_extrapolation`.

## Source correspondence

- `main5.tex`:
  - `thm:main_convergence` (Section 3.2)
  - `cor:convergence_patterns` (Section 3.2)
  - `cor:richardson_extrapolation` (Section 3.2)

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter Matrix Topology
open scoped Matrix

namespace Papers.arxiv_2609_18538

/-! ### 1. Algebraic Identities for the First-Order Coupling Constant -/

section AlgebraicIdentities

variable {m n : ℕ}

private lemma isSymm_smul_real {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) (c : ℝ) :
    (c • M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_smul, hM.eq]

private lemma isSymm_conj_real {p q : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsSymm)
    (V : Matrix (Fin p) (Fin q) ℝ) : (Vᵀ * M * V).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hM.eq, Matrix.mul_assoc]

private lemma mulVec_dotProduct_mulVec_aux {p q r : ℕ} (B : Matrix (Fin p) (Fin q) ℝ)
    (M : Matrix (Fin p) (Fin p) ℝ) (C : Matrix (Fin p) (Fin r) ℝ)
    (y : Fin q → ℝ) (z : Fin r → ℝ) :
    (B *ᵥ y) ⬝ᵥ (M *ᵥ (C *ᵥ z)) = y ⬝ᵥ ((Bᵀ * M * C) *ᵥ z) := by
  calc
    (B *ᵥ y) ⬝ᵥ (M *ᵥ (C *ᵥ z))
        = (M *ᵥ (C *ᵥ z)) ⬝ᵥ (B *ᵥ y) := dotProduct_comm _ _
    _ = ((M *ᵥ (C *ᵥ z)) ᵥ* B) ⬝ᵥ y := dotProduct_mulVec _ _ _
    _ = (Bᵀ *ᵥ (M *ᵥ (C *ᵥ z))) ⬝ᵥ y := by rw [← mulVec_transpose]
    _ = y ⬝ᵥ (Bᵀ *ᵥ (M *ᵥ (C *ᵥ z))) := dotProduct_comm _ _
    _ = y ⬝ᵥ ((Bᵀ * M * C) *ᵥ z) := by rw [mulVec_mulVec, mulVec_mulVec]

private lemma mulVec_dotProduct_mulVec_one_aux {p q r : ℕ} (B : Matrix (Fin p) (Fin q) ℝ)
    (C : Matrix (Fin p) (Fin r) ℝ) (y : Fin q → ℝ) (z : Fin r → ℝ) :
    (B *ᵥ y) ⬝ᵥ (C *ᵥ z) = y ⬝ᵥ ((Bᵀ * C) *ᵥ z) := by
  simpa only [Matrix.mul_one, one_mulVec] using mulVec_dotProduct_mulVec_aux B 1 C y z

private lemma posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) {v : Fin d → ℝ}
    (hv : v ⬝ᵥ (M *ᵥ v) = 0) : M *ᵥ v = 0 := by
  by_cases hv0 : v = 0
  · simp [hv0]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hv0
    let X : Matrix (Fin d) (Fin d) ℝ := Matrix.vecMulVec v v
    have hX : X.PosSemidef := by
      simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v
    have htr : Matrix.symmTraceInner M X = 0 := by
      rw [Matrix.symmTraceInner_def, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, X, Matrix.vecMulVec_apply]
      have hsum : ∑ i, ∑ k, M i k * (v k * v i) = v ⬝ᵥ (M *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum, hv]
    have hMX : M * X = 0 := (hM.symmTraceInner_eq_zero_iff_mul_eq_zero hX).mp htr
    ext i
    have hij := congrFun (congrFun hMX i) j
    simp only [Matrix.mul_apply, X, Matrix.vecMulVec_apply, Matrix.zero_apply] at hij
    have heq : (M *ᵥ v) i * v j = 0 := by
      calc (M *ᵥ v) i * v j
          = (∑ k, M i k * v k) * v j := rfl
        _ = ∑ k, M i k * (v k * v j) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = 0 := hij
    exact mul_eq_zero.mp heq |>.resolve_right hj

private lemma neZero_of_isOrthoBasis_minEigenspace {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (hmn : m < n) {Z : Matrix (Fin n) (Fin (n - m)) ℝ} {r : ℕ}
    {W : Matrix (Fin (n - m)) (Fin r) ℝ} (hW : IsOrthoBasis W (minEigenspace (Zᵀ * H * Z))) :
    NeZero r := by
  have : NeZero (n - m) := ⟨Nat.sub_ne_zero_of_lt hmn⟩
  have hD_symm : (Zᵀ * H * Z).IsSymm := isSymm_conj_real hH Z
  have hD_psd : (Zᵀ * H * Z - Matrix.minEigenvalue (Zᵀ * H * Z) •
      (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ)).PosSemidef := by
    have hsym := hD_symm.sub
      (isSymm_smul_real Matrix.isSymm_one (Matrix.minEigenvalue (Zᵀ * H * Z)))
    rw [← Matrix.minEigenvalue_nonneg_iff_posSemidef hsym, sub_eq_add_neg, ← neg_smul,
      Matrix.minEigenvalue_add_smul_one, add_neg_cancel]
  obtain ⟨w₀, hw₀_unit, hw₀_eq⟩ := Matrix.exists_unit_dotProduct_eq_minEigenvalue (Zᵀ * H * Z)
  have hw₀_mem : w₀ ∈ minEigenspace (Zᵀ * H * Z) := by
    have hmul0 : (Zᵀ * H * Z - Matrix.minEigenvalue (Zᵀ * H * Z) •
        (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ)) *ᵥ w₀ = 0 := by
      refine posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero hD_psd ?_
      rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        hw₀_eq, hw₀_unit, mul_one, sub_self]
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hmul0
    exact mem_minEigenspace_iff.mpr hmul0
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by simp [h0] at hw₀_unit
  have hpos : 0 < Module.finrank ℝ (minEigenspace (Zᵀ * H * Z)) :=
    Module.finrank_pos_iff.mpr ⟨⟨w₀, hw₀_mem⟩, 0, ne_of_apply_ne Subtype.val hw₀_ne⟩
  have hr_eq : r = Module.finrank ℝ (minEigenspace (Zᵀ * H * Z)) := by
    rw [← hW.2, ← Matrix.rank, hW.isOrthonormalCols.rank_eq]
  exact ⟨by omega⟩

private lemma aat_inv_isSymm (A : Matrix (Fin m) (Fin n) ℝ) : (A * Aᵀ)⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, Matrix.transpose_mul,
    Matrix.transpose_transpose]

private lemma couplingCoeff_matrix_eq_transpose_mul {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (A : Matrix (Fin m) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin (n - m)) ℝ) {r : ℕ}
    (W : Matrix (Fin (n - m)) (Fin r) ℝ) :
    let M := (A * Aᵀ)⁻¹ * A * H * Z * W
    Wᵀ * Zᵀ * H * Aᵀ * (A * Aᵀ)⁻¹ * (A * Aᵀ)⁻¹ * A * H * Z * W = Mᵀ * M := by
  intro M
  have hinv_symm : (A * Aᵀ)⁻¹.IsSymm := aat_inv_isSymm A
  dsimp only [M]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    hH.eq, hinv_symm.eq]
  simp only [Matrix.mul_assoc]

private lemma hasFullRowRank_mul_aat_inv_eq_zero_iff {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.HasFullRowRank) {U : Matrix (Fin n) (Fin m) ℝ} {Z : Matrix (Fin n) (Fin (n - m)) ℝ}
    (hU : IsOrthoBasis U (LinearMap.range Aᵀ.mulVecLin))
    (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) :
    A = blockSigma A U * Uᵀ ∧
      A * Aᵀ = blockSigma A U * (blockSigma A U)ᵀ ∧
      IsUnit (A * Aᵀ) ∧
      Aᵀ * (A * Aᵀ)⁻¹ * (A * Aᵀ)⁻¹ * A =
        U * ((blockSigma A U)ᵀ * blockSigma A U)⁻¹ * Uᵀ := by
  obtain ⟨_, hsum, hAZ, _⟩ := isOrthoBasis_compl_of_hasFullRowRank hA hU hZ
  obtain ⟨_, _, _, hSigmaUnit, hC⟩ := lem_orthogonal_interlacing_part1 hA hU hZ
  have hA_eq : A = blockSigma A U * Uᵀ := by
    calc A = A * (1 : Matrix (Fin n) (Fin n) ℝ) := (Matrix.mul_one A).symm
      _ = A * (U * Uᵀ + Z * Zᵀ) := by rw [hsum]
      _ = (A * U) * Uᵀ + (A * Z) * Zᵀ := by rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = blockSigma A U * Uᵀ := by rw [hAZ, Matrix.zero_mul, add_zero, blockSigma_def]
  have hAAt_eq : A * Aᵀ = blockSigma A U * (blockSigma A U)ᵀ := by
    calc A * Aᵀ = (blockSigma A U * Uᵀ) * (blockSigma A U * Uᵀ)ᵀ := by rw [← hA_eq]
      _ = blockSigma A U * (Uᵀ * U) * (blockSigma A U)ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
      _ = blockSigma A U * (blockSigma A U)ᵀ := by
          rw [hU.transpose_mul_self, Matrix.mul_one]
  let S := blockSigma A U
  have hdet2 : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hSigmaUnit
  have hdet3 : IsUnit Sᵀ.det := by simpa only [Matrix.det_transpose] using hdet2
  have hStUnit : IsUnit Sᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr hdet3
  have hAAt_unit : IsUnit (A * Aᵀ) := by
    rw [hAAt_eq]
    exact hSigmaUnit.mul hStUnit
  have hdet1 : IsUnit (A * Aᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hAAt_unit
  have hAAt_inv : (A * Aᵀ)⁻¹ = Sᵀ⁻¹ * S⁻¹ := by
    apply Matrix.inv_eq_right_inv
    calc (A * Aᵀ) * (Sᵀ⁻¹ * S⁻¹)
        = S * (Sᵀ * Sᵀ⁻¹) * S⁻¹ := by simp only [hAAt_eq, S, Matrix.mul_assoc]
      _ = S * 1 * S⁻¹ := by rw [Sᵀ.mul_nonsing_inv hdet3]
      _ = 1 := by rw [Matrix.mul_one, S.mul_nonsing_inv hdet2]
  have hC_inv : (Sᵀ * S)⁻¹ = S⁻¹ * Sᵀ⁻¹ := by
    apply Matrix.inv_eq_right_inv
    calc (Sᵀ * S) * (S⁻¹ * Sᵀ⁻¹)
        = Sᵀ * (S * S⁻¹) * Sᵀ⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Sᵀ * 1 * Sᵀ⁻¹ := by rw [S.mul_nonsing_inv hdet2]
      _ = 1 := by rw [Matrix.mul_one, Sᵀ.mul_nonsing_inv hdet3]
  have hconj : Aᵀ * (A * Aᵀ)⁻¹ * (A * Aᵀ)⁻¹ * A = U * (Sᵀ * S)⁻¹ * Uᵀ := by
    have hAt : Aᵀ = U * Sᵀ := by
      rw [hA_eq, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc Aᵀ * (A * Aᵀ)⁻¹ * (A * Aᵀ)⁻¹ * A
        = U * ((Sᵀ * Sᵀ⁻¹) * (S⁻¹ * Sᵀ⁻¹) * (S⁻¹ * S)) * Uᵀ := by
            rw [hAAt_inv, hAt, hA_eq]
            simp only [S, Matrix.mul_assoc]
      _ = U * (1 * (S⁻¹ * Sᵀ⁻¹) * 1) * Uᵀ := by
            rw [Sᵀ.mul_nonsing_inv hdet3, S.nonsing_inv_mul hdet2]
      _ = U * (Sᵀ * S)⁻¹ * Uᵀ := by
            rw [Matrix.one_mul, Matrix.mul_one, hC_inv]
  exact ⟨hA_eq, hAAt_eq, hAAt_unit, hconj⟩

/-- **Variational Identity for the First-Order Coupling Constant (`eq:c_constant_variational`)**:
for any orthonormal basis `W` of `ℰ_*`,
`c = λ_max(Wᵀ Zᵀ H Aᵀ (A Aᵀ)⁻² A H Z W) = sup { ‖(A Aᵀ)⁻¹ A H Z w‖² | w ∈ ℰ_*, ‖w‖ = 1 }`. -/
theorem couplingCoeff_eq_couplingConstant {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (_hA : A.HasFullRowRank) (hmn : m < n)
    {Z : Matrix (Fin n) (Fin (n - m)) ℝ} (_hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin))
    {r : ℕ} {W : Matrix (Fin (n - m)) (Fin r) ℝ}
    (hW : IsOrthoBasis W (minEigenspace (Zᵀ * H * Z))) :
    couplingCoeff H A Z W = couplingConstant H A Z := by
  have : NeZero r := neZero_of_isOrthoBasis_minEigenspace hH hmn hW
  let M : Matrix (Fin m) (Fin r) ℝ := (A * Aᵀ)⁻¹ * A * H * Z * W
  have hmat : Wᵀ * Zᵀ * H * Aᵀ * (A * Aᵀ)⁻¹ * (A * Aᵀ)⁻¹ * A * H * Z * W = Mᵀ * M :=
    couplingCoeff_matrix_eq_transpose_mul hH A Z W
  rw [couplingCoeff_def, hmat, maxEigenvalue_eq_sSup, couplingConstant_def]
  congr 1
  ext y
  simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
  constructor
  · rintro ⟨q, hq_unit, rfl⟩
    refine ⟨W *ᵥ q, ⟨?_, ?_⟩, ?_⟩
    · rw [← hW.2]
      exact ⟨q, rfl⟩
    · rw [mulVec_dotProduct_mulVec_one_aux W W q q, hW.transpose_mul_self, one_mulVec, hq_unit]
    · have hMv : (A * Aᵀ)⁻¹ *ᵥ (A *ᵥ (H *ᵥ (Z *ᵥ (W *ᵥ q)))) = M *ᵥ q := by
        simp only [M, ← Matrix.mulVec_mulVec]
      rw [euclidNorm_sq, hMv, mulVec_dotProduct_mulVec_one_aux M M q q]
  · rintro ⟨w, ⟨hw_mem, hw_unit⟩, rfl⟩
    have hw_range : w ∈ LinearMap.range W.mulVecLin := by rwa [hW.2]
    obtain ⟨q, hq⟩ := hw_range
    rw [mulVecLin_apply] at hq
    refine ⟨q, ?_, ?_⟩
    · rw [← hw_unit, ← hq, mulVec_dotProduct_mulVec_one_aux W W q q, hW.transpose_mul_self,
        one_mulVec]
    · have hMv : (A * Aᵀ)⁻¹ *ᵥ (A *ᵥ (H *ᵥ (Z *ᵥ (W *ᵥ q)))) = M *ᵥ q := by
        simp only [M, ← Matrix.mulVec_mulVec]
      rw [euclidNorm_sq, ← hq, hMv, mulVec_dotProduct_mulVec_one_aux M M q q]

/-- Nonnegativity of the first-order coupling constant `c ≥ 0`. -/
lemma couplingCoeff_nonneg {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (hmn : m < n) {A : Matrix (Fin m) (Fin n) ℝ} {Z : Matrix (Fin n) (Fin (n - m)) ℝ}
    {r : ℕ} {W : Matrix (Fin (n - m)) (Fin r) ℝ}
    (hW : IsOrthoBasis W (minEigenspace (Zᵀ * H * Z))) :
    0 ≤ couplingCoeff H A Z W := by
  have : NeZero r := neZero_of_isOrthoBasis_minEigenspace hH hmn hW
  let q₀ : Fin r → ℝ := Pi.single 0 1
  have hq₀ : q₀ ⬝ᵥ q₀ = 1 := by
    simp [q₀, dotProduct, Pi.single_apply]
  let M : Matrix (Fin m) (Fin r) ℝ := (A * Aᵀ)⁻¹ * A * H * Z * W
  have hmat : Wᵀ * Zᵀ * H * Aᵀ * (A * Aᵀ)⁻¹ * (A * Aᵀ)⁻¹ * A * H * Z * W = Mᵀ * M :=
    couplingCoeff_matrix_eq_transpose_mul hH A Z W
  rw [couplingCoeff_def, hmat]
  calc (0 : ℝ) ≤ (M *ᵥ q₀) ⬝ᵥ (M *ᵥ q₀) :=
        Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    _ = q₀ ⬝ᵥ ((Mᵀ * M) *ᵥ q₀) := mulVec_dotProduct_mulVec_one_aux M M q₀ q₀
    _ ≤ maxEigenvalue (Mᵀ * M) := dotProduct_le_maxEigenvalue (Mᵀ * M) hq₀

/-- **Zero-Coupling Characterization (`thm:main_convergence`)**:
`c = 0` if and only if `(H - λ_* Iₙ) Z w = 0` for every `w ∈ ℰ_*`. -/
theorem couplingCoeff_eq_zero_iff {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) (hmn : m < n)
    {Z : Matrix (Fin n) (Fin (n - m)) ℝ} (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin))
    {r : ℕ} {W : Matrix (Fin (n - m)) (Fin r) ℝ}
    (hW : IsOrthoBasis W (minEigenspace (Zᵀ * H * Z))) :
    couplingCoeff H A Z W = 0 ↔
      ∀ w ∈ minEigenspace (Zᵀ * H * Z),
        ((H - Matrix.minEigenvalue (Zᵀ * H * Z) •
          (1 : Matrix (Fin n) (Fin n) ℝ)) * Z) *ᵥ w = 0 := by
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_le m |>.trans_lt hmn)⟩
  have : NeZero (n - m) := ⟨Nat.sub_ne_zero_of_lt hmn⟩
  have : NeZero r := neZero_of_isOrthoBasis_minEigenspace hH hmn hW
  obtain ⟨U, hU⟩ := exists_isOrthoBasis_of_submodule (finrank_range_transpose_of_hasFullRowRank hA)
  obtain ⟨hUtZ, hsum, _, _⟩ := isOrthoBasis_compl_of_hasFullRowRank hA hU hZ
  obtain ⟨_, _, _, hSigmaUnit, _⟩ := lem_orthogonal_interlacing_part1 hA hU hZ
  obtain ⟨hA_eq, _, hAAt_unit, _⟩ := hasFullRowRank_mul_aat_inv_eq_zero_iff hA hU hZ
  let lamStar := Matrix.minEigenvalue (Zᵀ * H * Z)
  let K := H - lamStar • (1 : Matrix (Fin n) (Fin n) ℝ)
  let M : Matrix (Fin m) (Fin r) ℝ := (A * Aᵀ)⁻¹ * A * H * Z * W
  have hmat : Wᵀ * Zᵀ * H * Aᵀ * (A * Aᵀ)⁻¹ * (A * Aᵀ)⁻¹ * A * H * Z * W = Mᵀ * M :=
    couplingCoeff_matrix_eq_transpose_mul hH A Z W
  have hc_iff_M : couplingCoeff H A Z W = 0 ↔ M = 0 := by
    rw [couplingCoeff_def, hmat]
    constructor
    · intro h0
      ext i j
      let q : Fin r → ℝ := Pi.single j 1
      have hq : q ⬝ᵥ q = 1 := by simp [q, dotProduct, Pi.single_apply]
      have hle := dotProduct_le_maxEigenvalue (Mᵀ * M) hq
      rw [h0, ← mulVec_dotProduct_mulVec_one_aux M M q q] at hle
      have hi : (M *ᵥ q) i * (M *ᵥ q) i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ mul_self_nonneg _).mp
          (le_antisymm hle (Finset.sum_nonneg fun s _ ↦ mul_self_nonneg _)) i (Finset.mem_univ i)
      have hMi : (M *ᵥ q) i = 0 := mul_self_eq_zero.mp hi
      simpa [q, Matrix.mulVec, dotProduct, Pi.single_apply] using hMi
    · intro hM
      rw [hM, Matrix.mul_zero, maxEigenvalue_zero]
  have hM_iff_AHZW : M = 0 ↔ A * H * Z * W = 0 := by
    have hdet : IsUnit (A * Aᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hAAt_unit
    constructor
    · intro hM
      have hmul : (A * Aᵀ) * M = 0 := by rw [hM, Matrix.mul_zero]
      have heq : (A * Aᵀ) * M = A * H * Z * W := by
        calc (A * Aᵀ) * M
            = ((A * Aᵀ) * (A * Aᵀ)⁻¹) * (A * H * Z * W) := by simp only [M, Matrix.mul_assoc]
          _ = A * H * Z * W := by rw [(A * Aᵀ).mul_nonsing_inv hdet, Matrix.one_mul]
      rwa [heq] at hmul
    · intro hAHZW
      calc M = (A * Aᵀ)⁻¹ * (A * H * Z * W) := by simp only [M, Matrix.mul_assoc]
        _ = 0 := by rw [hAHZW, Matrix.mul_zero]
  have hAHZW_iff : A * H * Z * W = 0 ↔ ∀ w ∈ minEigenspace (Zᵀ * H * Z), (K * Z) *ᵥ w = 0 := by
    have hdetSigma : IsUnit (blockSigma A U).det := (Matrix.isUnit_iff_isUnit_det _).mp hSigmaUnit
    have hUtKZ : Uᵀ * (K * Z) = Uᵀ * H * Z := by
      calc Uᵀ * ((H - lamStar • (1 : Matrix (Fin n) (Fin n) ℝ)) * Z)
          = Uᵀ * (H * Z - lamStar • Z) := by
              rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
        _ = Uᵀ * H * Z - lamStar • (Uᵀ * Z) := by
              rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc]
        _ = Uᵀ * H * Z := by rw [hUtZ, smul_zero, sub_zero]
    have hKZ_vec : ∀ w ∈ minEigenspace (Zᵀ * H * Z), (K * Z) *ᵥ w = U *ᵥ ((Uᵀ * H * Z) *ᵥ w) := by
      intro w hw
      have hDw : (Zᵀ * H * Z) *ᵥ w = lamStar • w := mem_minEigenspace_iff.mp hw
      have hZtKZw : (Zᵀ * (K * Z)) *ᵥ w = 0 := by
        have hmatZ : Zᵀ * (K * Z) =
            Zᵀ * H * Z - lamStar • (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ) := by
          calc Zᵀ * ((H - lamStar • (1 : Matrix (Fin n) (Fin n) ℝ)) * Z)
              = Zᵀ * (H * Z - lamStar • Z) := by
                  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
            _ = Zᵀ * H * Z - lamStar • (Zᵀ * Z) := by
                  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc]
            _ = Zᵀ * H * Z - lamStar • (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ) := by
                  rw [hZ.transpose_mul_self]
        rw [hmatZ, sub_mulVec, smul_mulVec, one_mulVec, hDw, sub_self]
      calc (K * Z) *ᵥ w
          = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ ((K * Z) *ᵥ w) := (one_mulVec _).symm
        _ = (U * Uᵀ + Z * Zᵀ) *ᵥ ((K * Z) *ᵥ w) := by rw [hsum]
        _ = U *ᵥ ((Uᵀ * (K * Z)) *ᵥ w) + Z *ᵥ ((Zᵀ * (K * Z)) *ᵥ w) := by
              rw [add_mulVec]
              simp only [← Matrix.mulVec_mulVec]
        _ = U *ᵥ ((Uᵀ * H * Z) *ᵥ w) := by rw [hUtKZ, hZtKZw, mulVec_zero, add_zero]
    have hA_KZ : ∀ w : Fin (n - m) → ℝ,
        (A * H * Z) *ᵥ w = blockSigma A U *ᵥ ((Uᵀ * H * Z) *ᵥ w) := fun w ↦ by
      have hmat_eq : A * H * Z = blockSigma A U * (Uᵀ * H * Z) := by
        conv_lhs => rw [hA_eq]
        simp only [Matrix.mul_assoc]
      rw [hmat_eq, mulVec_mulVec]
    constructor
    · intro h0 w hw
      have hw_range : w ∈ LinearMap.range W.mulVecLin := by rwa [hW.2]
      obtain ⟨q, hq⟩ := hw_range
      rw [mulVecLin_apply] at hq
      have hAq0 : (A * H * Z) *ᵥ w = 0 := by
        rw [← hq, mulVec_mulVec, h0, zero_mulVec]
      rw [hA_KZ w] at hAq0
      have hUq0 : (Uᵀ * H * Z) *ᵥ w = 0 := by
        calc (Uᵀ * H * Z) *ᵥ w
            = ((blockSigma A U)⁻¹ * blockSigma A U) *ᵥ ((Uᵀ * H * Z) *ᵥ w) := by
                rw [(blockSigma A U).nonsing_inv_mul hdetSigma, one_mulVec]
          _ = (blockSigma A U)⁻¹ *ᵥ (blockSigma A U *ᵥ ((Uᵀ * H * Z) *ᵥ w)) := by
                simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
          _ = 0 := by rw [hAq0, mulVec_zero]
      rw [hKZ_vec w hw, hUq0, mulVec_zero]
    · intro hKZ
      ext i j
      let w := W *ᵥ Pi.single j (1 : ℝ)
      have hw_mem : w ∈ minEigenspace (Zᵀ * H * Z) := by
        rw [← hW.2]
        exact ⟨Pi.single j 1, rfl⟩
      have hKZw0 := hKZ w hw_mem
      rw [hKZ_vec w hw_mem] at hKZw0
      have hUw0 : (Uᵀ * H * Z) *ᵥ w = 0 :=
        hU.isOrthonormalCols.mulVec_injective (hKZw0.trans (mulVec_zero U).symm)
      have hAw0 : (A * H * Z) *ᵥ w = 0 := by rw [hA_KZ w, hUw0, mulVec_zero]
      have hi := congrFun hAw0 i
      simpa [w, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hi
  exact hc_iff_M.trans (hM_iff_AHZW.trans hAHZW_iff)

/-- Strict positivity `0 < c` in the nonattainable regime (`thm:main_convergence`). -/
theorem couplingCoeff_pos_of_not_attainable {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) (hmn : m < n)
    {Z : Matrix (Fin n) (Fin (n - m)) ℝ} (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin))
    {r : ℕ} {W : Matrix (Fin (n - m)) (Fin r) ℝ}
    (hW : IsOrthoBasis W (minEigenspace (Zᵀ * H * Z)))
    (hnot : ¬ ∃ ρStar : ℝ, penaltyPath H A ρStar = Matrix.minEigenvalue (Zᵀ * H * Z)) :
    0 < couplingCoeff H A Z W := by
  have hnn : 0 ≤ couplingCoeff H A Z W := couplingCoeff_nonneg hH hmn hW
  have hne : couplingCoeff H A Z W ≠ 0 := by
    intro h0
    have hKZ := (couplingCoeff_eq_zero_iff hH hA hmn hZ hW).mp h0
    exact hnot ((thm_attainability hH hA hmn hZ).1.mpr hKZ)
  exact lt_of_le_of_ne hnn hne.symm

/-- **Simple-Eigenvalue Formula (`eq:c_constant_simple`)**:
when `λ_*` is simple and `v_*` is a unit eigenvector of `Zᵀ H Z` at `λ_*` with `x_* = Z v_*`,
`c = (H x_*)ᵀ Aᵀ (A Aᵀ)⁻² A (H x_*) = ‖(A Aᵀ)⁻¹ A (H x_*)‖²`. -/
theorem couplingCoeff_eq_of_isSimpleEigenvalue {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) (hmn : m < n)
    {Z : Matrix (Fin n) (Fin (n - m)) ℝ} (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin))
    {r : ℕ} {W : Matrix (Fin (n - m)) (Fin r) ℝ}
    (hW : IsOrthoBasis W (minEigenspace (Zᵀ * H * Z)))
    (hsimple : IsSimpleEigenvalue (Zᵀ * H * Z) (Matrix.minEigenvalue (Zᵀ * H * Z)))
    {vStar : Fin (n - m) → ℝ} (hvStar_mem : vStar ∈ minEigenspace (Zᵀ * H * Z))
    (hvStar_unit : vStar ⬝ᵥ vStar = 1) :
    let xStar := Z *ᵥ vStar
    couplingCoeff H A Z W =
      (H *ᵥ xStar) ⬝ᵥ ((Aᵀ * (A * Aᵀ)⁻¹ * (A * Aᵀ)⁻¹ * A) *ᵥ (H *ᵥ xStar)) ∧
    couplingCoeff H A Z W = euclidNorm ((A * Aᵀ)⁻¹ *ᵥ (A *ᵥ (H *ᵥ xStar))) ^ 2 := by
  intro xStar
  have hvStar_ne : vStar ≠ 0 := fun h0 ↦ by simp [h0] at hvStar_unit
  have hspan : Submodule.span ℝ {vStar} = minEigenspace (Zᵀ * H * Z) := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvStar_mem)) ?_
    rw [finrank_span_singleton hvStar_ne]
    exact (isSimpleEigenvalue_iff.mp hsimple).symm
  have hset_eq : ((fun w : Fin (n - m) → ℝ ↦
        euclidNorm ((A * Aᵀ)⁻¹ *ᵥ (A *ᵥ (H *ᵥ (Z *ᵥ w)))) ^ 2) ''
      {w : Fin (n - m) → ℝ | w ∈ minEigenspace (Zᵀ * H * Z) ∧ w ⬝ᵥ w = 1}) =
      {euclidNorm ((A * Aᵀ)⁻¹ *ᵥ (A *ᵥ (H *ᵥ xStar))) ^ 2} := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, ⟨hw_mem, hw_unit⟩, rfl⟩
      rw [← hspan, Submodule.mem_span_singleton] at hw_mem
      obtain ⟨a, rfl⟩ := hw_mem
      have ha_sq : a ^ 2 = 1 := by
        have h1 : (a • vStar) ⬝ᵥ (a • vStar) = a ^ 2 * (vStar ⬝ᵥ vStar) := by
          rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sq]
          ring
        rw [h1, hvStar_unit, mul_one] at hw_unit
        exact hw_unit
      have hvec : (A * Aᵀ)⁻¹ *ᵥ (A *ᵥ (H *ᵥ (Z *ᵥ (a • vStar)))) =
          a • ((A * Aᵀ)⁻¹ *ᵥ (A *ᵥ (H *ᵥ xStar))) := by
        simp only [xStar, mulVec_smul]
      rw [hvec, euclidNorm_smul, mul_pow, sq_abs, ha_sq, one_mul]
    · rintro rfl
      exact ⟨vStar, ⟨hvStar_mem, hvStar_unit⟩, rfl⟩
  have hc_norm : couplingCoeff H A Z W =
      euclidNorm ((A * Aᵀ)⁻¹ *ᵥ (A *ᵥ (H *ᵥ xStar))) ^ 2 := by
    rw [couplingCoeff_eq_couplingConstant hH hA hmn hZ hW, couplingConstant_def, hset_eq,
      csSup_singleton]
  have hinv_symm : (A * Aᵀ)⁻¹.IsSymm := aat_inv_isSymm A
  have hc_quad : euclidNorm ((A * Aᵀ)⁻¹ *ᵥ (A *ᵥ (H *ᵥ xStar))) ^ 2 =
      (H *ᵥ xStar) ⬝ᵥ ((Aᵀ * (A * Aᵀ)⁻¹ * (A * Aᵀ)⁻¹ * A) *ᵥ (H *ᵥ xStar)) := by
    rw [euclidNorm_sq]
    let B := (A * Aᵀ)⁻¹ * A
    have hBtB : Bᵀ * B = Aᵀ * (A * Aᵀ)⁻¹ * (A * Aᵀ)⁻¹ * A := by
      simp only [B, Matrix.transpose_mul, hinv_symm.eq, Matrix.mul_assoc]
    calc ((A * Aᵀ)⁻¹ *ᵥ (A *ᵥ (H *ᵥ xStar))) ⬝ᵥ ((A * Aᵀ)⁻¹ *ᵥ (A *ᵥ (H *ᵥ xStar)))
        = (B *ᵥ (H *ᵥ xStar)) ⬝ᵥ (B *ᵥ (H *ᵥ xStar)) := by
            simp only [B, ← Matrix.mulVec_mulVec]
      _ = (H *ᵥ xStar) ⬝ᵥ ((Bᵀ * B) *ᵥ (H *ᵥ xStar)) :=
            mulVec_dotProduct_mulVec_one_aux B B _ _
      _ = (H *ᵥ xStar) ⬝ᵥ ((Aᵀ * (A * Aᵀ)⁻¹ * (A * Aᵀ)⁻¹ * A) *ᵥ (H *ᵥ xStar)) := by
            rw [hBtB]
  exact ⟨hc_norm.trans hc_quad, hc_norm⟩

private lemma couplingCoeff_eq_maxEigenvalue_conj_schur {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank)
    {U : Matrix (Fin n) (Fin m) ℝ} {Z : Matrix (Fin n) (Fin (n - m)) ℝ}
    (hU : IsOrthoBasis U (LinearMap.range Aᵀ.mulVecLin))
    (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin))
    {r : ℕ} (W : Matrix (Fin (n - m)) (Fin r) ℝ) :
    let E := Uᵀ * H * Z
    let C := (blockSigma A U)ᵀ * blockSigma A U
    Eᵀ * C⁻¹ * E = Zᵀ * H * Aᵀ * (A * Aᵀ)⁻¹ * (A * Aᵀ)⁻¹ * A * H * Z ∧
      couplingCoeff H A Z W = maxEigenvalue (Wᵀ * (Eᵀ * C⁻¹ * E) * W) := by
  intro E C
  obtain ⟨_, _, _, hconj⟩ := hasFullRowRank_mul_aat_inv_eq_zero_iff hA hU hZ
  have hG : Eᵀ * C⁻¹ * E = Zᵀ * H * Aᵀ * (A * Aᵀ)⁻¹ * (A * Aᵀ)⁻¹ * A * H * Z := by
    calc Eᵀ * C⁻¹ * E
        = Zᵀ * H * (U * C⁻¹ * Uᵀ) * H * Z := by
            simp only [E, C, Matrix.transpose_mul, Matrix.transpose_transpose, hH.eq,
              Matrix.mul_assoc]
      _ = Zᵀ * H * (Aᵀ * (A * Aᵀ)⁻¹ * (A * Aᵀ)⁻¹ * A) * H * Z := by rw [← hconj]
      _ = Zᵀ * H * Aᵀ * (A * Aᵀ)⁻¹ * (A * Aᵀ)⁻¹ * A * H * Z := by simp only [Matrix.mul_assoc]
  refine ⟨hG, ?_⟩
  rw [couplingCoeff_def, hG]
  simp only [Matrix.mul_assoc]

end AlgebraicIdentities

/-! ### 2. Asymptotic Upper and Lower Bounds for the Penalty Path -/

section AsymptoticBounds

variable {m n : ℕ}

private lemma dotProduct_mulVec_nonneg_of_posSemidef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (v : Fin d → ℝ) : 0 ≤ v ⬝ᵥ (M *ᵥ v) := by
  let x := Finsupp.equivFunOnFinite.symm v
  have hv := hM.2 x
  simp only [Finsupp.sum, star_trivial] at hv
  have hinner : ∀ i : Fin d,
      (∑ j ∈ x.support, x i * M i j * x j) = ∑ j : Fin d, v i * M i j * v j := fun i ↦ by
    rw [Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ by
      simp [Finsupp.notMem_support_iff.mp hj])]
    simp [x]
  simp_rw [hinner] at hv
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ by
    have hxi : v i = 0 := Finsupp.notMem_support_iff.mp hi
    simp [hxi])] at hv
  simpa only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hv

private lemma dotProduct_mulVec_comm_of_isSymm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (u v : Fin d → ℝ) : v ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ v) := by
  calc v ⬝ᵥ (M *ᵥ u) = (M *ᵥ u) ⬝ᵥ v := dotProduct_comm _ _
    _ = (Mᵀ *ᵥ u) ⬝ᵥ v := by rw [hM.eq]
    _ = (u ᵥ* M) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
    _ = u ⬝ᵥ (M *ᵥ v) := (Matrix.dotProduct_mulVec u M v).symm

private lemma frob_norm_sq_mulVec_le {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (x : Fin q → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ (∑ i : Fin p, ∑ j : Fin q, M i j ^ 2) * (x ⬝ᵥ x) := by
  have hi : ∀ i : Fin p,
      ((M *ᵥ x) i) ^ 2 ≤ (∑ j : Fin q, M i j ^ 2) * (x ⬝ᵥ x) := fun i ↦ by
    simpa only [Matrix.mulVec, dotProduct, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) x
  calc (M *ᵥ x) ⬝ᵥ (M *ᵥ x)
      = ∑ i : Fin p, ((M *ᵥ x) i) ^ 2 := by
          simp only [dotProduct, sq]
    _ ≤ ∑ i : Fin p, (∑ j : Fin q, M i j ^ 2) * (x ⬝ᵥ x) :=
          Finset.sum_le_sum fun i _ ↦ hi i
    _ = (∑ i : Fin p, ∑ j : Fin q, M i j ^ 2) * (x ⬝ᵥ x) := by
          rw [← Finset.sum_mul]

private lemma euclidNorm_mulVec_le_frob {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (x : Fin q → ℝ) :
    euclidNorm (M *ᵥ x) ≤ Real.sqrt (∑ i : Fin p, ∑ j : Fin q, M i j ^ 2) * euclidNorm x := by
  have hnonneg : 0 ≤ ∑ i : Fin p, ∑ j : Fin q, M i j ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  rw [euclidNorm_eq_sqrt_dotProduct, euclidNorm_eq_sqrt_dotProduct, ← Real.sqrt_mul hnonneg]
  exact Real.sqrt_le_sqrt (frob_norm_sq_mulVec_le M x)

private lemma dotProduct_mulVec_abs_le {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (u : Fin p → ℝ) (v : Fin q → ℝ) :
    |u ⬝ᵥ (M *ᵥ v)| ≤
      Real.sqrt (∑ i : Fin p, ∑ j : Fin q, M i j ^ 2) * euclidNorm u * euclidNorm v := by
  let uE : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 u
  let wE : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (M *ᵥ v)
  have hinner : @inner ℝ _ _ uE wE = u ⬝ᵥ (M *ᵥ v) := by
    simp [uE, wE, PiLp.inner_apply, dotProduct, mul_comm]
  have hcs : |u ⬝ᵥ (M *ᵥ v)| ≤ euclidNorm u * euclidNorm (M *ᵥ v) := by
    rw [← hinner, euclidNorm_def, euclidNorm_def]
    exact abs_real_inner_le_norm uE wE
  have hMv := euclidNorm_mulVec_le_frob M v
  calc |u ⬝ᵥ (M *ᵥ v)|
      ≤ euclidNorm u * euclidNorm (M *ᵥ v) := hcs
    _ ≤ euclidNorm u * (Real.sqrt (∑ i : Fin p, ∑ j : Fin q, M i j ^ 2) * euclidNorm v) :=
          mul_le_mul_of_nonneg_left hMv (euclidNorm_nonneg u)
    _ = Real.sqrt (∑ i : Fin p, ∑ j : Fin q, M i j ^ 2) * euclidNorm u * euclidNorm v := by
          ring

private lemma polarization_abs_le_of_posSemidef {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP_symm : P.IsSymm) (hP_psd : P.PosSemidef) (u v : Fin d → ℝ) :
    |u ⬝ᵥ (P *ᵥ v)| ≤ (1 / 2) * (u ⬝ᵥ (P *ᵥ u) + v ⬝ᵥ (P *ᵥ v)) := by
  have hcross : v ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ (P *ᵥ v) :=
    dotProduct_mulVec_comm_of_isSymm hP_symm u v
  have hplus : 0 ≤ (u + v) ⬝ᵥ (P *ᵥ (u + v)) :=
    dotProduct_mulVec_nonneg_of_posSemidef hP_psd (u + v)
  have hminus : 0 ≤ (u - v) ⬝ᵥ (P *ᵥ (u - v)) :=
    dotProduct_mulVec_nonneg_of_posSemidef hP_psd (u - v)
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcross] at hplus
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross] at hminus
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma dotProduct_inv_le_of_sub_smul_posSemidef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (_hM_symm : M.IsSymm) (hM_pd : M.PosDef) {α : ℝ} (hα : 0 < α)
    (hsub : (M - α • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) (y : Fin d → ℝ) :
    0 ≤ y ⬝ᵥ (M⁻¹ *ᵥ y) ∧ y ⬝ᵥ (M⁻¹ *ᵥ y) ≤ α⁻¹ * (y ⬝ᵥ y) := by
  have hnn : 0 ≤ y ⬝ᵥ (M⁻¹ *ᵥ y) :=
    dotProduct_mulVec_nonneg_of_posSemidef hM_pd.inv.posSemidef y
  refine ⟨hnn, ?_⟩
  let x := M⁻¹ *ᵥ y
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM_pd.isUnit
  have hMx : M *ᵥ x = y := by
    calc M *ᵥ x = (M * M⁻¹) *ᵥ y := by simp only [x, ← Matrix.mulVec_mulVec]
      _ = y := by rw [M.mul_nonsing_inv hdet, one_mulVec]
  have hx_quad : α * (x ⬝ᵥ x) ≤ x ⬝ᵥ y := by
    have h0 : 0 ≤ x ⬝ᵥ ((M - α • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x) :=
      dotProduct_mulVec_nonneg_of_posSemidef hsub x
    rw [sub_mulVec, smul_mulVec, one_mulVec, hMx, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      at h0
    linarith
  have hxy_eq : x ⬝ᵥ y = y ⬝ᵥ (M⁻¹ *ᵥ y) := by
    calc x ⬝ᵥ y = (M⁻¹ *ᵥ y) ⬝ᵥ y := rfl
      _ = y ⬝ᵥ (M⁻¹ *ᵥ y) := dotProduct_comm _ _
  have hcs : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    let xE : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    let yE : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 y
    have hinner : @inner ℝ _ _ xE yE = x ⬝ᵥ y := by
      simp [xE, yE, PiLp.inner_apply, dotProduct, mul_comm]
    have habs : |x ⬝ᵥ y| ≤ euclidNorm x * euclidNorm y := by
      rw [← hinner, euclidNorm_def, euclidNorm_def]
      exact abs_real_inner_le_norm xE yE
    have hsq : |x ⬝ᵥ y| ^ 2 ≤ (euclidNorm x * euclidNorm y) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    rwa [sq_abs, mul_pow, euclidNorm_sq, euclidNorm_sq] at hsq
  have hxy_nn : 0 ≤ x ⬝ᵥ y := hxy_eq ▸ hnn
  have hy_nn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hkey : α * (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ y) * (y ⬝ᵥ y) := by
    calc α * (x ⬝ᵥ y) ^ 2 ≤ α * ((x ⬝ᵥ x) * (y ⬝ᵥ y)) :=
          mul_le_mul_of_nonneg_left hcs hα.le
      _ = (α * (x ⬝ᵥ x)) * (y ⬝ᵥ y) := by ring
      _ ≤ (x ⬝ᵥ y) * (y ⬝ᵥ y) :=
          mul_le_mul_of_nonneg_right hx_quad hy_nn
  rw [← hxy_eq]
  rcases eq_or_lt_of_le hxy_nn with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (inv_nonneg.mpr hα.le) hy_nn
  · have hdiv : α * (x ⬝ᵥ y) ≤ y ⬝ᵥ y := by nlinarith
    calc x ⬝ᵥ y = α⁻¹ * (α * (x ⬝ᵥ y)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
      _ ≤ α⁻¹ * (y ⬝ᵥ y) := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hα.le)

private lemma resolvent_diff_identity {d : ℕ} {B C F : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (ht : t ≠ 0) (hC_pd : C.PosDef) (hF_pd : F.PosDef) (hF_eq : F = B + t⁻¹ • C) :
    t • C⁻¹ - F⁻¹ = t • (F⁻¹ * B * C⁻¹) := by
  have hdetF : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det _).mp hF_pd.isUnit
  have hdetC : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp hC_pd.isUnit
  have hCCinv : (t⁻¹ • C) * (t • C⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ht, one_smul,
      C.mul_nonsing_inv hdetC]
  calc t • C⁻¹ - F⁻¹
      = F⁻¹ * F * (t • C⁻¹) - F⁻¹ * ((t⁻¹ • C) * (t • C⁻¹)) := by
          rw [F.nonsing_inv_mul hdetF, Matrix.one_mul, hCCinv, Matrix.mul_one]
    _ = F⁻¹ * (F - t⁻¹ • C) * (t • C⁻¹) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc F⁻¹ (t⁻¹ • C) (t • C⁻¹)]
    _ = F⁻¹ * B * (t • C⁻¹) := by rw [hF_eq, add_sub_cancel_right]
    _ = t • (F⁻¹ * B * C⁻¹) := by rw [Matrix.mul_smul]

private lemma spectral_gap_quadratic_bound {p r : ℕ} [NeZero p] [NeZero r]
    {D G : Matrix (Fin p) (Fin p) ℝ} (hD_symm : D.IsSymm) (hG_symm : G.IsSymm)
    (hG_psd : G.PosSemidef)
    {W : Matrix (Fin p) (Fin r) ℝ} (hW : IsOrthoBasis W (minEigenspace D)) :
    ∃ C_pert t_pert : ℝ, 0 ≤ C_pert ∧ 0 < t_pert ∧
      ∀ (t : ℝ) (z : Fin p → ℝ), 0 < t → t ≤ t_pert →
        (Matrix.minEigenvalue D - t * maxEigenvalue (Wᵀ * G * W) - C_pert * t ^ 2) * (z ⬝ᵥ z) ≤
          z ⬝ᵥ ((D - t • G) *ᵥ z) := by
  let lamStar := Matrix.minEigenvalue D
  let c := maxEigenvalue (Wᵀ * G * W)
  have hr_le : r ≤ p := by
    calc r = W.rank := hW.isOrthonormalCols.rank_eq.symm
      _ ≤ Module.finrank ℝ (Fin p → ℝ) := Submodule.finrank_le _
      _ = p := Module.finrank_fin_fun ℝ
  by_cases hrp : r = p
  · subst hrp
    have hWWt : W * Wᵀ = 1 := mul_eq_one_comm.mp hW.transpose_mul_self
    refine ⟨0, 1, le_rfl, one_pos, fun t z ht _ ↦ ?_⟩
    have hz_mem : z ∈ minEigenspace D := by
      rw [← hW.2]
      refine ⟨Wᵀ *ᵥ z, ?_⟩
      rw [mulVecLin_apply, mulVec_mulVec, hWWt, one_mulVec]
    have hDz : D *ᵥ z = lamStar • z := mem_minEigenspace_iff.mp hz_mem
    have hGz : z ⬝ᵥ (G *ᵥ z) ≤ c * (z ⬝ᵥ z) := by
      have hz_eq : z = W *ᵥ (Wᵀ *ᵥ z) := by rw [mulVec_mulVec, hWWt, one_mulVec]
      have hquad : z ⬝ᵥ (G *ᵥ z) = (Wᵀ *ᵥ z) ⬝ᵥ ((Wᵀ * G * W) *ᵥ (Wᵀ *ᵥ z)) := by
        conv_lhs => rw [hz_eq]
        exact mulVec_dotProduct_mulVec_aux W G W (Wᵀ *ᵥ z) (Wᵀ *ᵥ z)
      have hnorm : (Wᵀ *ᵥ z) ⬝ᵥ (Wᵀ *ᵥ z) = z ⬝ᵥ z := by
        calc (Wᵀ *ᵥ z) ⬝ᵥ (Wᵀ *ᵥ z)
            = (Wᵀ *ᵥ z) ⬝ᵥ ((Wᵀ * W) *ᵥ (Wᵀ *ᵥ z)) := by rw [hW.transpose_mul_self, one_mulVec]
          _ = (W *ᵥ (Wᵀ *ᵥ z)) ⬝ᵥ (W *ᵥ (Wᵀ *ᵥ z)) :=
              (mulVec_dotProduct_mulVec_one_aux W W (Wᵀ *ᵥ z) (Wᵀ *ᵥ z)).symm
          _ = z ⬝ᵥ z := by rw [← hz_eq]
      rw [hquad, ← hnorm]
      exact dotProduct_le_maxEigenvalue_mul (Wᵀ * G * W) (Wᵀ *ᵥ z)
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hDz,
      dotProduct_smul, smul_eq_mul, zero_mul, sub_zero, sub_mul]
    nlinarith
  · have hr_lt : r < p := lt_of_le_of_ne hr_le hrp
    have : NeZero (p - r) := ⟨Nat.sub_ne_zero_of_lt hr_lt⟩
    have hWt_rank : Wᵀ.HasFullRowRank := by
      rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective, Matrix.transpose_transpose]
      exact hW.isOrthonormalCols.mulVec_injective
    have hW_range : IsOrthoBasis W (LinearMap.range Wᵀᵀ.mulVecLin) := by
      rw [Matrix.transpose_transpose]
      exact ⟨hW.1, rfl⟩
    obtain ⟨Wperp, hWperp⟩ :=
      exists_isOrthoBasis_of_submodule (finrank_ker_of_hasFullRowRank hWt_rank)
    obtain ⟨hWtWperp, hsumW, _, _⟩ :=
      isOrthoBasis_compl_of_hasFullRowRank hWt_rank hW_range hWperp
    let Dperp : Matrix (Fin (p - r)) (Fin (p - r)) ℝ := Wperpᵀ * D * Wperp
    have hDperp_symm : Dperp.IsSymm := isSymm_conj_real hD_symm Wperp
    let lam2 := Matrix.minEigenvalue Dperp
    have hlam_le : lamStar ≤ lam2 := by
      obtain ⟨u₀, hu₀_unit, hu₀_eq⟩ := Matrix.exists_unit_dotProduct_eq_minEigenvalue Dperp
      let w₀ := Wperp *ᵥ u₀
      have hw₀_unit : w₀ ⬝ᵥ w₀ = 1 := by
        rw [show w₀ = Wperp *ᵥ u₀ from rfl, mulVec_dotProduct_mulVec_one_aux Wperp Wperp u₀ u₀,
          hWperp.transpose_mul_self, one_mulVec, hu₀_unit]
      rw [show lam2 = u₀ ⬝ᵥ (Dperp *ᵥ u₀) from hu₀_eq.symm,
        ← mulVec_dotProduct_mulVec_aux Wperp D Wperp u₀ u₀]
      exact Matrix.minEigenvalue_le_dotProduct D hw₀_unit
    have hlam_ne : lamStar ≠ lam2 := by
      intro heq
      obtain ⟨u₀, hu₀_unit, hu₀_eq⟩ := Matrix.exists_unit_dotProduct_eq_minEigenvalue Dperp
      let w₀ := Wperp *ᵥ u₀
      have hw₀_unit : w₀ ⬝ᵥ w₀ = 1 := by
        rw [show w₀ = Wperp *ᵥ u₀ from rfl, mulVec_dotProduct_mulVec_one_aux Wperp Wperp u₀ u₀,
          hWperp.transpose_mul_self, one_mulVec, hu₀_unit]
      have hw₀_quad : w₀ ⬝ᵥ (D *ᵥ w₀) = lamStar := by
        rw [show w₀ = Wperp *ᵥ u₀ from rfl, mulVec_dotProduct_mulVec_aux Wperp D Wperp u₀ u₀,
          hu₀_eq]
        exact heq.symm
      have hD_psd : (D - lamStar • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef := by
        have hsym := hD_symm.sub (isSymm_smul_real Matrix.isSymm_one lamStar)
        rw [← Matrix.minEigenvalue_nonneg_iff_posSemidef hsym, sub_eq_add_neg, ← neg_smul,
          Matrix.minEigenvalue_add_smul_one, add_neg_cancel]
      have hmul0 : (D - lamStar • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ w₀ = 0 := by
        refine posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero hD_psd ?_
        rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
          hw₀_quad, hw₀_unit, mul_one, sub_self]
      rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hmul0
      have hw₀_mem : w₀ ∈ minEigenspace D := mem_minEigenspace_iff.mpr hmul0
      rw [← hW.2] at hw₀_mem
      obtain ⟨q₀, hq₀⟩ := hw₀_mem
      rw [mulVecLin_apply] at hq₀
      have hq₀_zero : q₀ = 0 := by
        calc q₀ = (Wᵀ * W) *ᵥ q₀ := by rw [hW.transpose_mul_self, one_mulVec]
          _ = Wᵀ *ᵥ (W *ᵥ q₀) := by rw [mulVec_mulVec]
          _ = Wᵀ *ᵥ (Wperp *ᵥ u₀) := by rw [hq₀]
          _ = (Wᵀ * Wperp) *ᵥ u₀ := by rw [← mulVec_mulVec]
          _ = 0 := by rw [hWtWperp, zero_mulVec]
      have hw₀_zero : w₀ = 0 := by rw [← hq₀, hq₀_zero, mulVec_zero]
      simp [hw₀_zero] at hw₀_unit
    let δ := lam2 - lamStar
    have hδ : 0 < δ := sub_pos.mpr (lt_of_le_of_ne hlam_le hlam_ne)
    let FG := Real.sqrt (∑ i : Fin p, ∑ j : Fin p, G i j ^ 2)
    have hFG_nn : 0 ≤ FG := Real.sqrt_nonneg _
    let C_pert := 2 * FG ^ 2 / δ
    let t_pert := δ / (2 * (FG + 1))
    refine ⟨C_pert, t_pert, div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hδ.le,
      div_pos hδ (by linarith), fun t z ht ht_le ↦ ?_⟩
    let q := Wᵀ *ᵥ z
    let u := Wperpᵀ *ᵥ z
    let z₁ := W *ᵥ q
    let z₂ := Wperp *ᵥ u
    have hz_eq : z = z₁ + z₂ := by
      calc z = (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ z := (one_mulVec z).symm
        _ = (W * Wᵀ + Wperp * Wperpᵀ) *ᵥ z := by rw [hsumW]
        _ = z₁ + z₂ := by rw [add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hz₁_mem : z₁ ∈ minEigenspace D := by
      rw [← hW.2]
      exact ⟨q, rfl⟩
    have hDz₁ : D *ᵥ z₁ = lamStar • z₁ := mem_minEigenspace_iff.mp hz₁_mem
    have horth12 : z₁ ⬝ᵥ z₂ = 0 := by
      calc z₁ ⬝ᵥ z₂ = q ⬝ᵥ ((Wᵀ * Wperp) *ᵥ u) :=
            mulVec_dotProduct_mulVec_one_aux W Wperp q u
        _ = 0 := by rw [hWtWperp, zero_mulVec, dotProduct_zero]
    have hnorm_sum : z ⬝ᵥ z = z₁ ⬝ᵥ z₁ + z₂ ⬝ᵥ z₂ := by
      calc z ⬝ᵥ z = (z₁ + z₂) ⬝ᵥ (z₁ + z₂) := by rw [← hz_eq]
        _ = z₁ ⬝ᵥ z₁ + z₁ ⬝ᵥ z₂ + (z₂ ⬝ᵥ z₁ + z₂ ⬝ᵥ z₂) := by
            rw [add_dotProduct, dotProduct_add, dotProduct_add]
        _ = z₁ ⬝ᵥ z₁ + z₂ ⬝ᵥ z₂ := by
            rw [dotProduct_comm z₂ z₁, horth12]
            ring
    have hz₁_nn : 0 ≤ z₁ ⬝ᵥ z₁ := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hz₂_nn : 0 ≤ z₂ ⬝ᵥ z₂ := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hDz : z ⬝ᵥ (D *ᵥ z) ≥ lamStar * (z ⬝ᵥ z) + δ * (z₂ ⬝ᵥ z₂) := by
      have h12 : z₁ ⬝ᵥ (D *ᵥ z₂) = 0 := by
        calc z₁ ⬝ᵥ (D *ᵥ z₂) = z₂ ⬝ᵥ (D *ᵥ z₁) :=
              dotProduct_mulVec_comm_of_isSymm hD_symm z₂ z₁
          _ = lamStar * (z₂ ⬝ᵥ z₁) := by rw [hDz₁, dotProduct_smul, smul_eq_mul]
          _ = 0 := by rw [dotProduct_comm, horth12, mul_zero]
      have h21 : z₂ ⬝ᵥ (D *ᵥ z₁) = 0 := by
        rw [hDz₁, dotProduct_smul, smul_eq_mul, dotProduct_comm, horth12, mul_zero]
      have h11 : z₁ ⬝ᵥ (D *ᵥ z₁) = lamStar * (z₁ ⬝ᵥ z₁) := by
        rw [hDz₁, dotProduct_smul, smul_eq_mul]
      have h22 : z₂ ⬝ᵥ (D *ᵥ z₂) ≥ (lamStar + δ) * (z₂ ⬝ᵥ z₂) := by
        have h1 : z₂ ⬝ᵥ (D *ᵥ z₂) = u ⬝ᵥ (Dperp *ᵥ u) :=
          mulVec_dotProduct_mulVec_aux Wperp D Wperp u u
        have h2 : z₂ ⬝ᵥ z₂ = u ⬝ᵥ u := by
          rw [show z₂ = Wperp *ᵥ u from rfl, mulVec_dotProduct_mulVec_one_aux Wperp Wperp u u,
            hWperp.transpose_mul_self, one_mulVec]
        have h3 := Matrix.minEigenvalue_mul_dotProduct_le Dperp u
        have hlam2_eq : lam2 = lamStar + δ := by simp [δ]
        rw [h1, h2]
        calc (lamStar + δ) * (u ⬝ᵥ u) = lam2 * (u ⬝ᵥ u) := by rw [hlam2_eq]
          _ ≤ u ⬝ᵥ (Dperp *ᵥ u) := h3
      have hexp : z ⬝ᵥ (D *ᵥ z) =
          z₁ ⬝ᵥ (D *ᵥ z₁) + z₁ ⬝ᵥ (D *ᵥ z₂) + z₂ ⬝ᵥ (D *ᵥ z₁) + z₂ ⬝ᵥ (D *ᵥ z₂) := by
        conv_lhs => rw [hz_eq]
        rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
        ring
      rw [hexp, h11, h12, h21, hnorm_sum]
      linarith
    have hc_nn : 0 ≤ c := by
      let q₀ : Fin r → ℝ := Pi.single 0 1
      have hq₀ : q₀ ⬝ᵥ q₀ = 1 := by simp [q₀, dotProduct, Pi.single_apply]
      have hq₀_nn : 0 ≤ q₀ ⬝ᵥ ((Wᵀ * G * W) *ᵥ q₀) := by
        rw [← mulVec_dotProduct_mulVec_aux W G W q₀ q₀]
        exact dotProduct_mulVec_nonneg_of_posSemidef hG_psd (W *ᵥ q₀)
      exact hq₀_nn.trans (dotProduct_le_maxEigenvalue (Wᵀ * G * W) hq₀)
    have hG11 : z₁ ⬝ᵥ (G *ᵥ z₁) ≤ c * (z ⬝ᵥ z) := by
      have h1 : z₁ ⬝ᵥ (G *ᵥ z₁) = q ⬝ᵥ ((Wᵀ * G * W) *ᵥ q) :=
        mulVec_dotProduct_mulVec_aux W G W q q
      have h2 : z₁ ⬝ᵥ z₁ = q ⬝ᵥ q := by
        rw [show z₁ = W *ᵥ q from rfl, mulVec_dotProduct_mulVec_one_aux W W q q,
          hW.transpose_mul_self, one_mulVec]
      have h3 := dotProduct_le_maxEigenvalue_mul (Wᵀ * G * W) q
      rw [h1]
      exact h3.trans (mul_le_mul_of_nonneg_left (by linarith [hnorm_sum, h2]) hc_nn)
    have hG22 : z₂ ⬝ᵥ (G *ᵥ z₂) ≤ FG * (z₂ ⬝ᵥ z₂) := by
      have h1 := (le_abs_self _).trans (dotProduct_mulVec_abs_le G z₂ z₂)
      have h2 : euclidNorm z₂ * euclidNorm z₂ = z₂ ⬝ᵥ z₂ := by
        rw [← sq, euclidNorm_sq]
      linarith [show FG * euclidNorm z₂ * euclidNorm z₂ = FG * (z₂ ⬝ᵥ z₂) by
        rw [mul_assoc, h2]]
    have hG12 : z₁ ⬝ᵥ (G *ᵥ z₂) ≤ FG * euclidNorm z₁ * euclidNorm z₂ :=
      (le_abs_self _).trans (dotProduct_mulVec_abs_le G z₁ z₂)
    have hG_cross : z₂ ⬝ᵥ (G *ᵥ z₁) = z₁ ⬝ᵥ (G *ᵥ z₂) :=
      dotProduct_mulVec_comm_of_isSymm hG_symm z₁ z₂
    have hG_exp : z ⬝ᵥ (G *ᵥ z) =
        z₁ ⬝ᵥ (G *ᵥ z₁) + 2 * (z₁ ⬝ᵥ (G *ᵥ z₂)) + z₂ ⬝ᵥ (G *ᵥ z₂) := by
      conv_lhs => rw [hz_eq]
      rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hG_cross]
      ring
    have htFG : t * FG ≤ δ / 2 := by
      have hden_pos : 0 < 2 * (FG + 1) := by linarith
      have h1 : t * (2 * (FG + 1)) ≤ δ := (le_div_iff₀ hden_pos).mp ht_le
      nlinarith
    have hamgm : 2 * t * (FG * euclidNorm z₁ * euclidNorm z₂) ≤
        (δ / 2) * (z₂ ⬝ᵥ z₂) + C_pert * t ^ 2 * (z₁ ⬝ᵥ z₁) := by
      have hsq : 0 ≤ (2 * t * FG * euclidNorm z₁ - δ * euclidNorm z₂) ^ 2 := sq_nonneg _
      have hC_eq : C_pert * δ = 2 * FG ^ 2 := div_mul_cancel₀ _ hδ.ne'
      have hstep : 2 * δ * t * (FG * euclidNorm z₁ * euclidNorm z₂) ≤
          (δ ^ 2 / 2) * (z₂ ⬝ᵥ z₂) + 2 * FG ^ 2 * t ^ 2 * (z₁ ⬝ᵥ z₁) := by
        rw [← euclidNorm_sq z₁, ← euclidNorm_sq z₂]
        nlinarith
      have hstep2 : δ * (2 * t * (FG * euclidNorm z₁ * euclidNorm z₂)) ≤
          δ * ((δ / 2) * (z₂ ⬝ᵥ z₂) + C_pert * t ^ 2 * (z₁ ⬝ᵥ z₁)) := by
        calc δ * (2 * t * (FG * euclidNorm z₁ * euclidNorm z₂))
            = 2 * δ * t * (FG * euclidNorm z₁ * euclidNorm z₂) := by ring
          _ ≤ (δ ^ 2 / 2) * (z₂ ⬝ᵥ z₂) + 2 * FG ^ 2 * t ^ 2 * (z₁ ⬝ᵥ z₁) := hstep
          _ = δ * ((δ / 2) * (z₂ ⬝ᵥ z₂) + C_pert * t ^ 2 * (z₁ ⬝ᵥ z₁)) := by
              rw [← hC_eq]
              ring
      exact le_of_mul_le_mul_left hstep2 hδ
    have hGz_bound : t * (z ⬝ᵥ (G *ᵥ z)) ≤
        t * c * (z ⬝ᵥ z) + δ * (z₂ ⬝ᵥ z₂) + C_pert * t ^ 2 * (z ⬝ᵥ z) := by
      have hC_nn : 0 ≤ C_pert := div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hδ.le
      have hC_term : C_pert * t ^ 2 * (z₁ ⬝ᵥ z₁) ≤ C_pert * t ^ 2 * (z ⬝ᵥ z) :=
        mul_le_mul_of_nonneg_left (by linarith [hnorm_sum]) (mul_nonneg hC_nn (sq_nonneg t))
      nlinarith
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    nlinarith

private lemma penaltyPath_upper_bound_asymptotic {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) (hmn : m < n)
    {Z : Matrix (Fin n) (Fin (n - m)) ℝ} (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin))
    {r : ℕ} {W : Matrix (Fin (n - m)) (Fin r) ℝ}
    (hW : IsOrthoBasis W (minEigenspace (Zᵀ * H * Z))) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ ρ : ℝ, 1 ≤ ρ →
      penaltyPath H A ρ - (Matrix.minEigenvalue (Zᵀ * H * Z) - couplingCoeff H A Z W / ρ) ≤
        M₁ * (1 / ρ) ^ 2 := by
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_le m |>.trans_lt hmn)⟩
  have : NeZero (n - m) := ⟨Nat.sub_ne_zero_of_lt hmn⟩
  have : NeZero r := neZero_of_isOrthoBasis_minEigenspace hH hmn hW
  let lamStar := Matrix.minEigenvalue (Zᵀ * H * Z)
  let c := couplingCoeff H A Z W
  by_cases hm : m = 0
  · subst hm
    refine ⟨0, le_rfl, fun ρ _ ↦ ?_⟩
    have hpen_le : penaltyPath H A ρ ≤ lamStar := penaltyPath_le_minEigenvalue hmn H hZ ρ
    have hc_nn : 0 ≤ c := couplingCoeff_nonneg hH hmn hW
    have hA0 : A = 0 := by
      ext i
      exact Fin.elim0 i
    have hc0 : c = 0 := by
      simp [c, couplingCoeff_def, hA0]
    dsimp only [c] at hc0 ⊢
    rw [hc0, zero_div, sub_zero, zero_mul]
    linarith
  · have : NeZero m := ⟨hm⟩
    obtain ⟨U, hU⟩ :=
      exists_isOrthoBasis_of_submodule (finrank_range_transpose_of_hasFullRowRank hA)
    obtain ⟨_, _, _, _, hC⟩ := lem_orthogonal_interlacing_part1 hA hU hZ
    let B := Uᵀ * H * U
    let E := Uᵀ * H * Z
    let D := Zᵀ * H * Z
    let C := (blockSigma A U)ᵀ * blockSigma A U
    let G := Eᵀ * C⁻¹ * E
    have hC_symm : C.IsSymm := hC.isHermitian.isSymm
    have hCinv_symm : C⁻¹.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hC_symm.eq]
    have hdetC : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit
    have hG_eq : c = maxEigenvalue (Wᵀ * G * W) :=
      (couplingCoeff_eq_maxEigenvalue_conj_schur hH hA hU hZ W).2
    obtain ⟨q, hq_unit, hq_max⟩ := exists_unit_dotProduct_eq_maxEigenvalue (Wᵀ * G * W)
    let w := W *ᵥ q
    have hw_unit : w ⬝ᵥ w = 1 := by
      rw [show w = W *ᵥ q from rfl, mulVec_dotProduct_mulVec_one_aux W W q q,
        hW.transpose_mul_self, one_mulVec, hq_unit]
    have hw_mem : w ∈ minEigenspace D := by
      rw [← hW.2]
      exact ⟨q, rfl⟩
    have hDw : D *ᵥ w = lamStar • w := mem_minEigenspace_iff.mp hw_mem
    have hwGw : w ⬝ᵥ (G *ᵥ w) = c := by
      rw [show w = W *ᵥ q from rfl, mulVec_dotProduct_mulVec_aux W G W q q, hq_max, ← hG_eq]
    let v := C⁻¹ *ᵥ (E *ᵥ w)
    have hv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hCv : C *ᵥ v = E *ᵥ w := by
      calc C *ᵥ v = (C * C⁻¹) *ᵥ (E *ᵥ w) := by simp only [v, ← Matrix.mulVec_mulVec]
        _ = E *ᵥ w := by rw [C.mul_nonsing_inv hdetC, one_mulVec]
    have hvEw : v ⬝ᵥ (E *ᵥ w) = c := by
      calc v ⬝ᵥ (E *ᵥ w) = (E *ᵥ w) ⬝ᵥ (C⁻¹ *ᵥ (E *ᵥ w)) := dotProduct_comm _ _
        _ = w ⬝ᵥ (G *ᵥ w) := mulVec_dotProduct_mulVec_aux E C⁻¹ E w w
        _ = c := hwGw
    let M₁ := |v ⬝ᵥ (B *ᵥ v)| + |penaltyPath H A 1| * (v ⬝ᵥ v)
    refine ⟨M₁, add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hv_nn), fun ρ hρ ↦ ?_⟩
    have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
    let t := 1 / ρ
    have ht_pos : 0 < t := one_div_pos.mpr hρ_pos
    have hρt : ρ * t = 1 := mul_one_div_cancel hρ_pos.ne'
    let y := (-t) • v
    let x := U *ᵥ y + Z *ᵥ w
    have hdecomp := lem_orthogonal_interlacing_part2 hA hU hZ x
    have hp_eq : (y, w) = (Uᵀ *ᵥ x, Zᵀ *ᵥ x) :=
      hdecomp.1.unique (rfl : x = U *ᵥ y + Z *ᵥ w) hdecomp.2.1
    have hUtx : Uᵀ *ᵥ x = y := (congrArg Prod.fst hp_eq).symm
    have hZtx : Zᵀ *ᵥ x = w := (congrArg Prod.snd hp_eq).symm
    have hx_norm_sq : x ⬝ᵥ x = 1 + t ^ 2 * (v ⬝ᵥ v) := by
      have hn := hdecomp.2.2.2
      rw [euclidNorm_sq, euclidNorm_sq, euclidNorm_sq, hUtx, hZtx, hw_unit] at hn
      have hy_sq : y ⬝ᵥ y = t ^ 2 * (v ⬝ᵥ v) := by
        simp only [y, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
      linarith
    have hx_pos : 0 < x ⬝ᵥ x := by nlinarith
    let α := (euclidNorm x)⁻¹
    let xHat := α • x
    have hxHat_unit : xHat ⬝ᵥ xHat = 1 := by
      have hxnorm_pos : 0 < euclidNorm x := by
        rw [euclidNorm_eq_sqrt_dotProduct]
        exact Real.sqrt_pos.mpr hx_pos
      rw [← euclidNorm_eq_one_iff_dotProduct, euclidNorm_smul,
        abs_of_pos (inv_pos.mpr hxnorm_pos), inv_mul_cancel₀ hxnorm_pos.ne']
    have hquad_x : x ⬝ᵥ ((H + ρ • (Aᵀ * A)) *ᵥ x) =
        lamStar - t * c + t ^ 2 * (v ⬝ᵥ (B *ᵥ v)) := by
      rw [lem_orthogonal_interlacing_part3 hA hH hU hZ y w ρ]
      have hyBy : y ⬝ᵥ ((B + ρ • C) *ᵥ y) =
          t ^ 2 * (v ⬝ᵥ (B *ᵥ v)) + t * c := by
        simp only [y, add_mulVec, smul_mulVec, mulVec_smul, dotProduct_add, dotProduct_smul,
          smul_dotProduct, smul_eq_mul, hCv, hvEw]
        calc (-t) * ((-t) * (v ⬝ᵥ (B *ᵥ v)) + ρ * (-t * c))
            = t ^ 2 * (v ⬝ᵥ (B *ᵥ v)) + (ρ * t) * (t * c) := by ring
          _ = t ^ 2 * (v ⬝ᵥ (B *ᵥ v)) + t * c := by rw [hρt, one_mul]
      have hyEw : 2 * (y ⬝ᵥ (E *ᵥ w)) = -2 * t * c := by
        simp only [y, smul_dotProduct, smul_eq_mul, hvEw]
        ring
      have hwDw : w ⬝ᵥ (D *ᵥ w) = lamStar := by
        rw [hDw, dotProduct_smul, smul_eq_mul, hw_unit, mul_one]
      rw [hyBy, hyEw, hwDw]
      ring
    have hpen_le : penaltyPath H A ρ * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((H + ρ • (Aᵀ * A)) *ᵥ x) := by
      have h1 := Matrix.minEigenvalue_le_dotProduct (H + ρ • (Aᵀ * A)) hxHat_unit
      rw [← penaltyPath_def] at h1
      have hα_sq : α ^ 2 * (x ⬝ᵥ x) = 1 := by
        dsimp only [α]
        rw [inv_pow, euclidNorm_sq, inv_mul_cancel₀ hx_pos.ne']
      have h2 : xHat ⬝ᵥ ((H + ρ • (Aᵀ * A)) *ᵥ xHat) =
          α ^ 2 * (x ⬝ᵥ ((H + ρ • (Aᵀ * A)) *ᵥ x)) := by
        simp only [xHat, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, sq]
        ring
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_right h1 hx_pos.le
      calc penaltyPath H A ρ * (x ⬝ᵥ x)
          = (penaltyPath H A ρ * 1) * (x ⬝ᵥ x) := by ring
        _ = (penaltyPath H A ρ * (α ^ 2 * (x ⬝ᵥ x))) * (x ⬝ᵥ x) := by rw [hα_sq]
        _ = (penaltyPath H A ρ * (x ⬝ᵥ x)) * (α ^ 2 * (x ⬝ᵥ x)) := by ring
        _ = (penaltyPath H A ρ * (x ⬝ᵥ x)) * 1 := by rw [hα_sq]
        _ ≤ (α ^ 2 * (x ⬝ᵥ ((H + ρ • (Aᵀ * A)) *ᵥ x))) * (x ⬝ᵥ x) := by
              simpa [mul_assoc] using h3
        _ = (x ⬝ᵥ ((H + ρ • (Aᵀ * A)) *ᵥ x)) * (α ^ 2 * (x ⬝ᵥ x)) := by ring
        _ = x ⬝ᵥ ((H + ρ • (Aᵀ * A)) *ᵥ x) := by rw [hα_sq, mul_one]
    have hmono : penaltyPath H A 1 ≤ penaltyPath H A ρ := penaltyPath_monotone H A hρ
    have hneg_pen : -penaltyPath H A ρ ≤ |penaltyPath H A 1| := by
      linarith [neg_le_abs (penaltyPath H A 1)]
    have hc_div : c / ρ = t * c := by
      dsimp only [t]
      ring
    rw [hc_div]
    rw [hx_norm_sq, hquad_x] at hpen_le
    have hvBv : v ⬝ᵥ (B *ᵥ v) ≤ |v ⬝ᵥ (B *ᵥ v)| := le_abs_self _
    have hpen_v : -penaltyPath H A ρ * (t ^ 2 * (v ⬝ᵥ v)) ≤
        |penaltyPath H A 1| * (v ⬝ᵥ v) * t ^ 2 := by
      calc -penaltyPath H A ρ * (t ^ 2 * (v ⬝ᵥ v))
          = (-penaltyPath H A ρ) * ((v ⬝ᵥ v) * t ^ 2) := by ring
        _ ≤ |penaltyPath H A 1| * ((v ⬝ᵥ v) * t ^ 2) :=
              mul_le_mul_of_nonneg_right hneg_pen (mul_nonneg hv_nn (sq_nonneg t))
        _ = |penaltyPath H A 1| * (v ⬝ᵥ v) * t ^ 2 := by ring
    have ht_sq_Bv : t ^ 2 * (v ⬝ᵥ (B *ᵥ v)) ≤ |v ⬝ᵥ (B *ᵥ v)| * t ^ 2 := by
      calc t ^ 2 * (v ⬝ᵥ (B *ᵥ v))
          = (v ⬝ᵥ (B *ᵥ v)) * t ^ 2 := by ring
        _ ≤ |v ⬝ᵥ (B *ᵥ v)| * t ^ 2 := mul_le_mul_of_nonneg_right hvBv (sq_nonneg t)
    dsimp only [M₁]
    linarith

private lemma penaltyPath_lower_bound_asymptotic {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) (hmn : m < n)
    {Z : Matrix (Fin n) (Fin (n - m)) ℝ} (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin))
    {r : ℕ} {W : Matrix (Fin (n - m)) (Fin r) ℝ}
    (hW : IsOrthoBasis W (minEigenspace (Zᵀ * H * Z))) :
    ∃ M₂ ρ₀ : ℝ, 0 ≤ M₂ ∧ 1 ≤ ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ →
      -M₂ * (1 / ρ) ^ 2 ≤
        penaltyPath H A ρ - (Matrix.minEigenvalue (Zᵀ * H * Z) - couplingCoeff H A Z W / ρ) := by
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_le m |>.trans_lt hmn)⟩
  have : NeZero (n - m) := ⟨Nat.sub_ne_zero_of_lt hmn⟩
  have : NeZero r := neZero_of_isOrthoBasis_minEigenspace hH hmn hW
  let lamStar := Matrix.minEigenvalue (Zᵀ * H * Z)
  let c := couplingCoeff H A Z W
  by_cases hm : m = 0
  · subst hm
    refine ⟨0, 1, le_rfl, le_rfl, fun ρ _ ↦ ?_⟩
    have hA0 : A = 0 := by
      ext i
      exact Fin.elim0 i
    have hc0 : c = 0 := by simp [c, couplingCoeff_def, hA0]
    have hmin_eq : penaltyPath H A ρ = lamStar := by
      have hpen : penaltyPath H A ρ = Matrix.minEigenvalue H := by simp [penaltyPath_def]
      have hpart5 := lem_orthogonal_interlacing_part5 hmn hH hZ
      obtain ⟨hrr, _⟩ := rayleigh_ritz_min hH
      have hset : {x : Fin n → ℝ | A *ᵥ x = 0 ∧ euclidNorm x = 1} =
          {x : Fin n → ℝ | euclidNorm x = 1} := by
        ext x
        simp only [Set.mem_ofPred_eq, hA0, zero_mulVec, true_and]
      rw [hset] at hpart5
      exact hpen.trans (by convert hrr.unique hpart5)
    dsimp only [lamStar, c] at hmin_eq hc0 ⊢
    rw [hmin_eq, hc0, zero_div, sub_zero, sub_self, neg_zero, zero_mul]
  · have : NeZero m := ⟨hm⟩
    obtain ⟨U, hU⟩ :=
      exists_isOrthoBasis_of_submodule (finrank_range_transpose_of_hasFullRowRank hA)
    obtain ⟨_, _, _, _, hC⟩ := lem_orthogonal_interlacing_part1 hA hU hZ
    let B := Uᵀ * H * U
    let E := Uᵀ * H * Z
    let D := Zᵀ * H * Z
    let C := (blockSigma A U)ᵀ * blockSigma A U
    let G := Eᵀ * C⁻¹ * E
    have hB_symm : B.IsSymm := isSymm_conj_real hH U
    have hD_symm : D.IsSymm := isSymm_conj_real hH Z
    have hC_symm : C.IsSymm := hC.isHermitian.isSymm
    have hCinv_symm : C⁻¹.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hC_symm.eq]
    have hG_symm : G.IsSymm := isSymm_conj_real hCinv_symm E
    have hG_psd : G.PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hC.inv.posSemidef.conjTranspose_mul_mul_same E
    have hc_eq : c = maxEigenvalue (Wᵀ * G * W) :=
      (couplingCoeff_eq_maxEigenvalue_conj_schur hH hA hU hZ W).2
    have hc_nn : 0 ≤ c := couplingCoeff_nonneg hH hmn hW
    obtain ⟨C_pert, t_pert, hCpert_nn, htpert_pos, hpert⟩ :=
      spectral_gap_quadratic_bound hD_symm hG_symm hG_psd hW
    let lamB := Matrix.minEigenvalue B
    let lamC := Matrix.minEigenvalue C
    have hlamC_pos : 0 < lamC := (Matrix.minEigenvalue_pos_iff_posDef hC_symm).mpr hC
    let B₀ := B - lamStar • (1 : Matrix (Fin m) (Fin m) ℝ)
    let FE := Real.sqrt (∑ i : Fin m, ∑ j : Fin (n - m), E i j ^ 2)
    let FB₀ := Real.sqrt (∑ i : Fin m, ∑ j : Fin m, B₀ i j ^ 2)
    let FCinv := Real.sqrt (∑ i : Fin m, ∑ j : Fin m, C⁻¹ i j ^ 2)
    let K_rem := (1 / lamC) * (FE ^ 2 + ((FB₀ + 1) * FCinv * FE) ^ 2)
    have hKrem_nn : 0 ≤ K_rem :=
      mul_nonneg (one_div_nonneg.mpr hlamC_pos.le) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    let M₂ := C_pert + K_rem
    have hM₂_nn : 0 ≤ M₂ := add_nonneg hCpert_nn hKrem_nn
    let t₀ := min (min t_pert 1)
      (min (lamC / (2 * (|lamB - lamStar| + 1))) (1 / (c + M₂ + 1)))
    have ht₀_pos : 0 < t₀ := by
      refine lt_min (lt_min htpert_pos zero_lt_one) (lt_min ?_ ?_)
      · exact div_pos hlamC_pos (by linarith [abs_nonneg (lamB - lamStar)])
      · exact one_div_pos.mpr (by linarith)
    let ρ₀ := max 1 t₀⁻¹
    refine ⟨M₂, ρ₀, hM₂_nn, le_max_left _ _, fun ρ hρ ↦ ?_⟩
    have hρ_ge_one : 1 ≤ ρ := (le_max_left _ _).trans hρ
    have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ_ge_one
    let t := 1 / ρ
    have ht_pos : 0 < t := one_div_pos.mpr hρ_pos
    have ht_le_t₀ : t ≤ t₀ := by
      have ht₀_inv_le : t₀⁻¹ ≤ ρ := (le_max_right _ _).trans hρ
      rw [show t = ρ⁻¹ by exact one_div ρ]
      exact inv_le_of_inv_le₀ ht₀_pos ht₀_inv_le
    have ht_le_tpert : t ≤ t_pert :=
      ht_le_t₀.trans ((min_le_left _ _).trans (min_le_left _ _))
    have ht_le_one : t ≤ 1 :=
      ht_le_t₀.trans ((min_le_left _ _).trans (min_le_right _ _))
    have ht_le_lamC : t ≤ lamC / (2 * (|lamB - lamStar| + 1)) :=
      ht_le_t₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    have ht_le_rem : t ≤ 1 / (c + M₂ + 1) :=
      ht_le_t₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    let γ := lamStar - t * c - M₂ * t ^ 2
    have hγ_gap : 0 ≤ lamStar - γ ∧ lamStar - γ ≤ 1 := by
      refine ⟨by nlinarith [sq_nonneg t], ?_⟩
      have ht_sq_le : t ^ 2 ≤ t := by nlinarith
      have h1 : t * c + M₂ * t ^ 2 ≤ t * (c + M₂ + 1) := by nlinarith
      have h2 : t * (c + M₂ + 1) ≤ 1 := (le_div_iff₀ (by linarith)).mp ht_le_rem
      linarith
    let F := B - γ • (1 : Matrix (Fin m) (Fin m) ℝ) + t⁻¹ • C
    have hF_symm : F.IsSymm :=
      (hB_symm.sub (isSymm_smul_real Matrix.isSymm_one γ)).add
        (isSymm_smul_real hC_symm t⁻¹)
    let α := (1 / 2) * t⁻¹ * lamC
    have hα_pos : 0 < α := mul_pos (mul_pos (by norm_num) (inv_pos.mpr ht_pos)) hlamC_pos
    have hF_sub_psd : (F - α • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef := by
      have hsym := hF_symm.sub (isSymm_smul_real Matrix.isSymm_one α)
      rw [← Matrix.minEigenvalue_nonneg_iff_posSemidef hsym]
      have hB_Herm : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB_symm
      have hC_Herm : (t⁻¹ • C).IsHermitian :=
        Matrix.isHermitian_iff_isSymm.mpr (isSymm_smul_real hC_symm t⁻¹)
      have hweyl := hB_Herm.le_minEigenvalue_add hC_Herm
      rw [← Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hB_Herm,
        ← Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hC_Herm,
        ← Matrix.minEigenvalue_eq_isHermitian_minEigenvalue (hB_Herm.add hC_Herm),
        Matrix.minEigenvalue_smul_of_nonneg C (inv_nonneg.mpr ht_pos.le)] at hweyl
      have hF_eq_shift : F - α • (1 : Matrix (Fin m) (Fin m) ℝ) =
          (B + t⁻¹ • C) + (-(γ + α)) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
        ext i j
        simp only [F, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hF_eq_shift, Matrix.minEigenvalue_add_smul_one]
      have hlamB_ge : lamStar - |lamB - lamStar| ≤ lamB := by
        linarith [neg_abs_le (lamB - lamStar)]
      have ht_mul_lamB : t * (2 * (|lamB - lamStar| + 1)) ≤ lamC :=
        (le_div_iff₀ (by linarith [abs_nonneg (lamB - lamStar)])).mp ht_le_lamC
      have hinv_lamC : 2 * |lamB - lamStar| ≤ t⁻¹ * lamC := by
        have hstep := mul_le_mul_of_nonneg_left ht_mul_lamB (inv_nonneg.mpr ht_pos.le)
        rw [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul] at hstep
        linarith
      dsimp only [α, lamB, lamC] at hweyl hlamB_ge hinv_lamC ⊢
      linarith [hγ_gap.1]
    have hF_pd : F.PosDef := by
      rw [← Matrix.minEigenvalue_pos_iff_posDef hF_symm]
      have hsym := hF_symm.sub (isSymm_smul_real Matrix.isSymm_one α)
      have h0 := (Matrix.minEigenvalue_nonneg_iff_posSemidef hsym).mpr hF_sub_psd
      rw [sub_eq_add_neg, ← neg_smul, Matrix.minEigenvalue_add_smul_one] at h0
      linarith
    have hFinv_symm : F⁻¹.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hF_symm.eq]
    have hSchur_psd : (D - γ • (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ) -
        Eᵀ * F⁻¹ * E).PosSemidef := by
      have hSchur_symm : (D - γ • (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ) -
          Eᵀ * F⁻¹ * E).IsSymm :=
        (hD_symm.sub (isSymm_smul_real Matrix.isSymm_one γ)).sub (isSymm_conj_real hFinv_symm E)
      rw [← Matrix.minEigenvalue_nonneg_iff_posSemidef hSchur_symm]
      obtain ⟨z, hz_unit, hz_eq⟩ := Matrix.exists_unit_dotProduct_eq_minEigenvalue
        (D - γ • (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ) - Eᵀ * F⁻¹ * E)
      rw [← hz_eq]
      have hres : Eᵀ * F⁻¹ * E = t • G - t • (Eᵀ * (F⁻¹ * (B - γ • 1) * C⁻¹) * E) := by
        have hres0 := resolvent_diff_identity ht_pos.ne' hC hF_pd (rfl : F = (B - γ • 1) + t⁻¹ • C)
        have h1 : t • C⁻¹ = t • (F⁻¹ * (B - γ • 1) * C⁻¹) + F⁻¹ :=
          sub_eq_iff_eq_add.mp hres0
        have hFinv_eq : F⁻¹ = t • C⁻¹ - t • (F⁻¹ * (B - γ • 1) * C⁻¹) := by
          calc F⁻¹ = t • (F⁻¹ * (B - γ • 1) * C⁻¹) + F⁻¹ -
                t • (F⁻¹ * (B - γ • 1) * C⁻¹) := by abel
            _ = t • C⁻¹ - t • (F⁻¹ * (B - γ • 1) * C⁻¹) := by rw [← h1]
        calc Eᵀ * F⁻¹ * E
            = Eᵀ * (t • C⁻¹ - t • (F⁻¹ * (B - γ • 1) * C⁻¹)) * E := by
                conv_lhs => rw [hFinv_eq]
          _ = t • (Eᵀ * C⁻¹ * E) - t • (Eᵀ * (F⁻¹ * (B - γ • 1) * C⁻¹) * E) := by
                rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
                  Matrix.mul_smul, Matrix.smul_mul]
      let u₁ := E *ᵥ z
      let u₂ := ((B - γ • (1 : Matrix (Fin m) (Fin m) ℝ)) * C⁻¹) *ᵥ u₁
      have hu₁_norm : euclidNorm u₁ ≤ FE := by
        have h1 := frob_norm_sq_mulVec_le E z
        rw [hz_unit, mul_one, ← euclidNorm_sq] at h1
        rw [euclidNorm_eq_sqrt_dotProduct, ← euclidNorm_sq]
        exact Real.sqrt_le_sqrt h1
      have hu₂_norm : euclidNorm u₂ ≤ (FB₀ + 1) * FCinv * FE := by
        have hCinv_norm : euclidNorm (C⁻¹ *ᵥ u₁) ≤ FCinv * euclidNorm u₁ :=
          euclidNorm_mulVec_le_frob C⁻¹ u₁
        have hu₂_split : u₂ =
            B₀ *ᵥ (C⁻¹ *ᵥ u₁) + (lamStar - γ) • (C⁻¹ *ᵥ u₁) := by
          have hB_split : B - γ • (1 : Matrix (Fin m) (Fin m) ℝ) =
              B₀ + (lamStar - γ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
            ext i j
            simp only [B₀, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
          dsimp only [u₂]
          rw [← mulVec_mulVec, hB_split, add_mulVec, smul_mulVec, one_mulVec]
        have hB₀_norm : euclidNorm (B₀ *ᵥ (C⁻¹ *ᵥ u₁)) ≤ FB₀ * euclidNorm (C⁻¹ *ᵥ u₁) :=
          euclidNorm_mulVec_le_frob B₀ (C⁻¹ *ᵥ u₁)
        have htri : euclidNorm u₂ ≤
            euclidNorm (B₀ *ᵥ (C⁻¹ *ᵥ u₁)) + euclidNorm ((lamStar - γ) • (C⁻¹ *ᵥ u₁)) := by
          rw [hu₂_split, euclidNorm_def, euclidNorm_def, euclidNorm_def]
          change ‖WithLp.toLp 2 (B₀ *ᵥ (C⁻¹ *ᵥ u₁)) +
              WithLp.toLp 2 ((lamStar - γ) • (C⁻¹ *ᵥ u₁))‖ ≤
            ‖WithLp.toLp 2 (B₀ *ᵥ (C⁻¹ *ᵥ u₁))‖ +
              ‖WithLp.toLp 2 ((lamStar - γ) • (C⁻¹ *ᵥ u₁))‖
          exact norm_add_le _ _
        rw [euclidNorm_smul, abs_of_nonneg hγ_gap.1] at htri
        have hFB₀_nn : 0 ≤ FB₀ := Real.sqrt_nonneg _
        have hFCinv_nn : 0 ≤ FCinv := Real.sqrt_nonneg _
        have hFE_nn : 0 ≤ FE := Real.sqrt_nonneg _
        calc euclidNorm u₂
            ≤ FB₀ * euclidNorm (C⁻¹ *ᵥ u₁) + (lamStar - γ) * euclidNorm (C⁻¹ *ᵥ u₁) := by
                linarith
          _ = (FB₀ + (lamStar - γ)) * euclidNorm (C⁻¹ *ᵥ u₁) := by ring
          _ ≤ (FB₀ + 1) * (FCinv * euclidNorm u₁) :=
                mul_le_mul (by linarith [hγ_gap.2]) hCinv_norm (euclidNorm_nonneg _)
                  (by linarith)
          _ ≤ (FB₀ + 1) * (FCinv * FE) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hu₁_norm hFCinv_nn) (by linarith)
          _ = (FB₀ + 1) * FCinv * FE := by ring
      have hrem_quad : |z ⬝ᵥ ((Eᵀ * (F⁻¹ * (B - γ • 1) * C⁻¹) * E) *ᵥ z)| ≤
          K_rem * t := by
        have hrew : z ⬝ᵥ ((Eᵀ * (F⁻¹ * (B - γ • 1) * C⁻¹) * E) *ᵥ z) =
            u₁ ⬝ᵥ (F⁻¹ *ᵥ u₂) := by
          calc z ⬝ᵥ ((Eᵀ * (F⁻¹ * (B - γ • 1) * C⁻¹) * E) *ᵥ z)
              = (E *ᵥ z) ⬝ᵥ ((F⁻¹ * (B - γ • 1) * C⁻¹) *ᵥ (E *ᵥ z)) :=
                  (mulVec_dotProduct_mulVec_aux E (F⁻¹ * (B - γ • 1) * C⁻¹) E z z).symm
            _ = u₁ ⬝ᵥ (F⁻¹ *ᵥ u₂) := by
                  simp only [u₁, u₂, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        rw [hrew]
        have hpol := polarization_abs_le_of_posSemidef hFinv_symm hF_pd.inv.posSemidef u₁ u₂
        have hb₁ := (dotProduct_inv_le_of_sub_smul_posSemidef hF_symm hF_pd hα_pos hF_sub_psd u₁).2
        have hb₂ := (dotProduct_inv_le_of_sub_smul_posSemidef hF_symm hF_pd hα_pos hF_sub_psd u₂).2
        have hα_inv : α⁻¹ = 2 * t / lamC := by
          dsimp only [α]
          field_simp
        rw [hα_inv] at hb₁ hb₂
        have hu₁_sq : u₁ ⬝ᵥ u₁ ≤ FE ^ 2 := by
          rw [← euclidNorm_sq]
          exact pow_le_pow_left₀ (euclidNorm_nonneg _) hu₁_norm 2
        have hu₂_sq : u₂ ⬝ᵥ u₂ ≤ ((FB₀ + 1) * FCinv * FE) ^ 2 := by
          rw [← euclidNorm_sq]
          exact pow_le_pow_left₀ (euclidNorm_nonneg _) hu₂_norm 2
        have hsum_sq : u₁ ⬝ᵥ u₁ + u₂ ⬝ᵥ u₂ ≤ FE ^ 2 + ((FB₀ + 1) * FCinv * FE) ^ 2 :=
          add_le_add hu₁_sq hu₂_sq
        have h2t_nn : 0 ≤ 2 * t / lamC := div_nonneg (by linarith) hlamC_pos.le
        calc |u₁ ⬝ᵥ (F⁻¹ *ᵥ u₂)|
            ≤ (1 / 2) * (u₁ ⬝ᵥ (F⁻¹ *ᵥ u₁) + u₂ ⬝ᵥ (F⁻¹ *ᵥ u₂)) := hpol
          _ ≤ (1 / 2) * ((2 * t / lamC) * (u₁ ⬝ᵥ u₁ + u₂ ⬝ᵥ u₂)) := by linarith
          _ ≤ (1 / 2) * ((2 * t / lamC) * (FE ^ 2 + ((FB₀ + 1) * FCinv * FE) ^ 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_sq h2t_nn) (by norm_num)
          _ = K_rem * t := by
                dsimp only [K_rem]
                ring
      have hpert_z := hpert t z ht_pos ht_le_tpert
      rw [hz_unit, mul_one, ← hc_eq, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul] at hpert_z
      rw [hres, sub_mulVec, sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, smul_mulVec,
        one_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_sub, dotProduct_smul,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hz_unit, mul_one]
      have habs_rem := abs_le.mp hrem_quad
      nlinarith [sq_nonneg t]
    have hblk_psd : (Matrix.fromBlocks F E Eᵀ
        (D - γ • (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ))).PosSemidef := by
      have hiff := Matrix.PosSemidef.fromBlocks_iff_of_posDef₁₁ hF_pd E
        (D - γ • (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ))
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hiff
      exact hiff.mpr hSchur_psd
    have hconj_one : (blockBasis U Z)ᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * blockBasis U Z =
        Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0
          (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ) := by
      rw [Matrix.mul_one, (lem_orthogonal_interlacing_part1 hA hU hZ).1, Matrix.fromBlocks_one]
    have hconj_eq : (blockBasis U Z)ᵀ * (H + ρ • (Aᵀ * A) - γ • (1 : Matrix (Fin n) (Fin n) ℝ)) *
        blockBasis U Z =
        Matrix.fromBlocks F E Eᵀ (D - γ • (1 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ)) := by
      have ht_inv : t⁻¹ = ρ := by
        dsimp only [t]
        rw [one_div, inv_inv]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        lem_orthogonal_interlacing_part4 hA hH hU hZ ρ, hconj_one,
        Matrix.fromBlocks_smul, sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
      simp only [F, B, E, D, C, ht_inv, smul_zero, neg_zero, add_zero]
      congr 1
      abel
    have hfull_psd : (H + ρ • (Aᵀ * A) - γ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
      rw [← posSemidef_conj_blockBasis_iff hA hU hZ, hconj_eq]
      exact hblk_psd
    have hfull_symm : (H + ρ • (Aᵀ * A) - γ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm :=
      (hH.add (isSymm_smul_real (by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.isSymm) ρ)).sub
        (isSymm_smul_real Matrix.isSymm_one γ)
    have hmin_ge : γ ≤ penaltyPath H A ρ := by
      have h0 := (Matrix.minEigenvalue_nonneg_iff_posSemidef hfull_symm).mpr hfull_psd
      rw [sub_eq_add_neg, ← neg_smul, Matrix.minEigenvalue_add_smul_one, ← penaltyPath_def] at h0
      linarith
    have hc_div : c / ρ = t * c := by
      dsimp only [t]
      ring
    rw [hc_div]
    dsimp only [γ] at hmin_ge
    linarith

end AsymptoticBounds

/-! ### 3. Main Convergence Theorem and Corollaries (`subsec:convergence_rate`) -/

section MainConvergenceAndCorollaries

variable {m n : ℕ}

/-- **First-Order Convergence Theorem (`thm:main_convergence`)**:
as `ρ → +∞`, `f(ρ) = λ_* - c / ρ + O(1 / ρ²)` where
`c = couplingCoeff H A Z W = couplingConstant H A Z ≥ 0`;
moreover `c = 0` iff finite attainment holds, `c > 0` with `λ_* - f(ρ) = c / ρ + O(1 / ρ²)` in the
nonattainable regime, and `c = (H x_*)ᵀ Aᵀ (A Aᵀ)⁻² A (H x_*) = ‖(A Aᵀ)⁻¹ A (H x_*)‖²` when `λ_*` is
simple. -/
theorem thm_main_convergence {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) (hmn : m < n)
    {Z : Matrix (Fin n) (Fin (n - m)) ℝ} (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin))
    {r : ℕ} {W : Matrix (Fin (n - m)) (Fin r) ℝ}
    (hW : IsOrthoBasis W (minEigenspace (Zᵀ * H * Z))) :
    let lamStar := Matrix.minEigenvalue (Zᵀ * H * Z)
    let c := couplingCoeff H A Z W
    Asymptotics.IsBigO Filter.atTop
      (fun ρ : ℝ ↦ penaltyPath H A ρ - (lamStar - c / ρ))
      (fun ρ : ℝ ↦ (1 / ρ) ^ 2) ∧
    c = couplingConstant H A Z ∧
    0 ≤ c ∧
    (c = 0 ↔ ∃ ρStar : ℝ, penaltyPath H A ρStar = lamStar) ∧
    ((¬ ∃ ρStar : ℝ, penaltyPath H A ρStar = lamStar) →
      0 < c ∧
      Asymptotics.IsBigO Filter.atTop
        (fun ρ : ℝ ↦ (lamStar - penaltyPath H A ρ) - c / ρ)
        (fun ρ : ℝ ↦ (1 / ρ) ^ 2)) ∧
    (IsSimpleEigenvalue (Zᵀ * H * Z) lamStar →
      ∀ vStar : Fin (n - m) → ℝ, vStar ∈ minEigenspace (Zᵀ * H * Z) → vStar ⬝ᵥ vStar = 1 →
        let xStar := Z *ᵥ vStar
        c = (H *ᵥ xStar) ⬝ᵥ ((Aᵀ * (A * Aᵀ)⁻¹ * (A * Aᵀ)⁻¹ * A) *ᵥ (H *ᵥ xStar)) ∧
        c = euclidNorm ((A * Aᵀ)⁻¹ *ᵥ (A *ᵥ (H *ᵥ xStar))) ^ 2) := by
  intro lamStar c
  obtain ⟨M₁, hM₁_nn, hub⟩ := penaltyPath_upper_bound_asymptotic hH hA hmn hZ hW
  obtain ⟨M₂, ρ₀, hM₂_nn, hρ₀_ge, hlb⟩ := penaltyPath_lower_bound_asymptotic hH hA hmn hZ hW
  have hbigO : Asymptotics.IsBigO Filter.atTop
      (fun ρ : ℝ ↦ penaltyPath H A ρ - (lamStar - c / ρ))
      (fun ρ : ℝ ↦ (1 / ρ) ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨max M₁ M₂, ?_⟩
    filter_upwards [eventually_ge_atTop ρ₀] with ρ hρ
    have h1 : penaltyPath H A ρ - (lamStar - c / ρ) ≤ max M₁ M₂ * (1 / ρ) ^ 2 :=
      (hub ρ (hρ₀_ge.trans hρ)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    have h2 : -(max M₁ M₂ * (1 / ρ) ^ 2) ≤ penaltyPath H A ρ - (lamStar - c / ρ) := by
      have h := hlb ρ hρ
      have hmax : M₂ * (1 / ρ) ^ 2 ≤ max M₁ M₂ * (1 / ρ) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      linarith
    have habs_rhs : |(1 / ρ) ^ 2| = (1 / ρ) ^ 2 := abs_of_nonneg (sq_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, habs_rhs]
    exact abs_le.mpr ⟨h2, h1⟩
  have hc_const : c = couplingConstant H A Z := couplingCoeff_eq_couplingConstant hH hA hmn hZ hW
  have hc_nn : 0 ≤ c := couplingCoeff_nonneg hH hmn hW
  have hc_zero_iff : c = 0 ↔ ∃ ρStar : ℝ, penaltyPath H A ρStar = lamStar :=
    (couplingCoeff_eq_zero_iff hH hA hmn hZ hW).trans (thm_attainability hH hA hmn hZ).1.symm
  have hnonatt : (¬ ∃ ρStar : ℝ, penaltyPath H A ρStar = lamStar) →
      0 < c ∧
      Asymptotics.IsBigO Filter.atTop
        (fun ρ : ℝ ↦ (lamStar - penaltyPath H A ρ) - c / ρ)
        (fun ρ : ℝ ↦ (1 / ρ) ^ 2) := by
    intro hnot
    refine ⟨couplingCoeff_pos_of_not_attainable hH hA hmn hZ hW hnot, ?_⟩
    have hneg : (fun ρ : ℝ ↦ (lamStar - penaltyPath H A ρ) - c / ρ) =
        fun ρ : ℝ ↦ -(penaltyPath H A ρ - (lamStar - c / ρ)) := by
      ext ρ
      ring
    rw [hneg]
    exact hbigO.neg_left
  have hsimple : IsSimpleEigenvalue (Zᵀ * H * Z) lamStar →
      ∀ vStar : Fin (n - m) → ℝ, vStar ∈ minEigenspace (Zᵀ * H * Z) → vStar ⬝ᵥ vStar = 1 →
        let xStar := Z *ᵥ vStar
        c = (H *ᵥ xStar) ⬝ᵥ ((Aᵀ * (A * Aᵀ)⁻¹ * (A * Aᵀ)⁻¹ * A) *ᵥ (H *ᵥ xStar)) ∧
        c = euclidNorm ((A * Aᵀ)⁻¹ *ᵥ (A *ᵥ (H *ᵥ xStar))) ^ 2 := fun hs vStar hmem hunit ↦
    couplingCoeff_eq_of_isSimpleEigenvalue hH hA hmn hZ hW hs hmem hunit
  exact ⟨hbigO, hc_const, hc_nn, hc_zero_iff, hnonatt, hsimple⟩

/-- **Finite-versus-Asymptotic Recovery Dichotomy (`cor:convergence_patterns`)**:
exactly one of two regimes holds:
(i) finite exact recovery (`c = 0`, `f(ρ) = λ_*` for all `ρ ≥ ρ̄ ≥ 0`), or
(ii) strict asymptotic recovery (`c > 0`, `f(ρ) < λ_*`, `StrictMono f`, `f(ρ) ↑ λ_*`, and
`λ_* - f(ρ) = c / ρ + O(1 / ρ²)`). -/
theorem cor_convergence_patterns {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) (hmn : m < n)
    {Z : Matrix (Fin n) (Fin (n - m)) ℝ} (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin))
    {r : ℕ} {W : Matrix (Fin (n - m)) (Fin r) ℝ}
    (hW : IsOrthoBasis W (minEigenspace (Zᵀ * H * Z))) :
    let lamStar := Matrix.minEigenvalue (Zᵀ * H * Z)
    let c := couplingCoeff H A Z W
    Xor
      ((∃ ρStar : ℝ, penaltyPath H A ρStar = lamStar) ∧
        c = 0 ∧
        ∃ ρBar : ℝ, 0 ≤ ρBar ∧ ∀ ρ : ℝ, ρBar ≤ ρ → penaltyPath H A ρ = lamStar)
      ((¬ ∃ ρStar : ℝ, penaltyPath H A ρStar = lamStar) ∧
        0 < c ∧
        (∀ ρ : ℝ, penaltyPath H A ρ < lamStar) ∧
        StrictMono (penaltyPath H A) ∧
        Filter.Tendsto (penaltyPath H A) Filter.atTop (𝓝 lamStar) ∧
        Asymptotics.IsBigO Filter.atTop
          (fun ρ : ℝ ↦ (lamStar - penaltyPath H A ρ) - c / ρ)
          (fun ρ : ℝ ↦ (1 / ρ) ^ 2)) := by
  intro lamStar c
  have hatt := thm_attainability hH hA hmn hZ
  have hconv := thm_main_convergence hH hA hmn hZ hW
  by_cases hex : ∃ ρStar : ℝ, penaltyPath H A ρStar = lamStar
  · left
    exact ⟨⟨hex, hconv.2.2.2.1.mpr hex, hatt.2.2.1 hex⟩, fun h ↦ h.1 hex⟩
  · right
    obtain ⟨hlt, hmono, htend⟩ := hatt.2.2.2 hex
    obtain ⟨hcpos, hbigO⟩ := hconv.2.2.2.2.1 hex
    exact ⟨⟨hex, hcpos, hlt, hmono, htend, hbigO⟩, fun h ↦ hex h.1⟩

/-- **Zero-Threshold Specialization (`cor:convergence_patterns`)**:
when `λ_* = 0`, either `f(ρ) = 0` for all sufficiently large `ρ ≥ ρ̄ ≥ 0`, or `f(ρ) < 0` for every
`ρ ∈ ℝ` with `f(ρ) = -c / ρ + O(1 / ρ²)` and `c > 0`. -/
theorem cor_convergence_patterns_zero {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) (hmn : m < n)
    {Z : Matrix (Fin n) (Fin (n - m)) ℝ} (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin))
    {r : ℕ} {W : Matrix (Fin (n - m)) (Fin r) ℝ}
    (hW : IsOrthoBasis W (minEigenspace (Zᵀ * H * Z)))
    (hzero : Matrix.minEigenvalue (Zᵀ * H * Z) = 0) :
    let c := couplingCoeff H A Z W
    Xor
      (∃ ρBar : ℝ, 0 ≤ ρBar ∧ ∀ ρ : ℝ, ρBar ≤ ρ → penaltyPath H A ρ = 0)
      ((∀ ρ : ℝ, penaltyPath H A ρ < 0) ∧
        StrictMono (penaltyPath H A) ∧
        Filter.Tendsto (penaltyPath H A) Filter.atTop (𝓝 0) ∧
        0 < c ∧
        Asymptotics.IsBigO Filter.atTop
          (fun ρ : ℝ ↦ penaltyPath H A ρ - (-c / ρ))
          (fun ρ : ℝ ↦ (1 / ρ) ^ 2)) := by
  intro c
  have hdich := cor_convergence_patterns hH hA hmn hZ hW
  dsimp only at hdich
  rw [hzero] at hdich
  rcases hdich with ⟨⟨_, _, h1⟩, hnot2⟩ | ⟨⟨_, hcpos, hlt, hmono, htend, hbigO⟩, hnot1⟩
  · left
    refine ⟨h1, fun h2 ↦ ?_⟩
    obtain ⟨ρBar, _, hρBar⟩ := h1
    linarith [h2.1 ρBar, hρBar ρBar le_rfl]
  · right
    have hbigO' : Asymptotics.IsBigO Filter.atTop
        (fun ρ : ℝ ↦ penaltyPath H A ρ - (-c / ρ)) (fun ρ : ℝ ↦ (1 / ρ) ^ 2) := by
      have heq : (fun ρ : ℝ ↦ penaltyPath H A ρ - (-c / ρ)) =
          fun ρ : ℝ ↦ -((0 - penaltyPath H A ρ) - c / ρ) := by ext ρ; ring
      rw [heq]; exact hbigO.neg_left
    refine ⟨⟨hlt, hmono, htend, hcpos, hbigO'⟩, fun h1 ↦ ?_⟩
    obtain ⟨ρBar, _, hρBar⟩ := h1
    linarith [hlt ρBar, hρBar ρBar le_rfl]

/-- **Two-Level Richardson Extrapolation (`cor:richardson_extrapolation`)**:
`2 f(2 ρ) - f(ρ) = λ_* + O(1 / ρ²)` as `ρ → +∞`, cancelling the leading `O(1 / ρ)` error term. -/
theorem cor_richardson_extrapolation {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.HasFullRowRank) (hmn : m < n)
    {Z : Matrix (Fin n) (Fin (n - m)) ℝ} (hZ : IsOrthoBasis Z (LinearMap.ker A.mulVecLin)) :
    Asymptotics.IsBigO Filter.atTop
      (fun ρ : ℝ ↦ (2 * penaltyPath H A (2 * ρ) - penaltyPath H A ρ) -
        Matrix.minEigenvalue (Zᵀ * H * Z))
      (fun ρ : ℝ ↦ (1 / ρ) ^ 2) := by
  let r := Module.finrank ℝ (minEigenspace (Zᵀ * H * Z))
  obtain ⟨W, hW⟩ :=
    exists_isOrthoBasis_of_submodule (rfl : Module.finrank ℝ (minEigenspace (Zᵀ * H * Z)) = r)
  have h1 := (thm_main_convergence hH hA hmn hZ hW).1
  have h2_raw := h1.comp_tendsto (Filter.tendsto_id.const_mul_atTop zero_lt_two)
  have hscale : Asymptotics.IsBigO Filter.atTop
      (fun ρ : ℝ ↦ (1 / (2 * ρ)) ^ 2) (fun ρ : ℝ ↦ (1 / ρ) ^ 2) := by
    have heq : (fun ρ : ℝ ↦ (1 / (2 * ρ)) ^ 2) = fun ρ : ℝ ↦ (1 / 4 : ℝ) * (1 / ρ) ^ 2 := by
      ext ρ; ring
    rw [heq]
    exact (Asymptotics.isBigO_refl (fun ρ : ℝ ↦ (1 / ρ) ^ 2) Filter.atTop).const_mul_left (1 / 4)
  have hcomb := ((h2_raw.trans hscale).const_mul_left 2).sub h1
  refine hcomb.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with ρ hρ
  dsimp only [Function.comp_def, id_eq]
  field_simp; ring

end MainConvergenceAndCorollaries

end Papers.arxiv_2609_18538
