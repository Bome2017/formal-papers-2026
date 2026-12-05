module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhe Wang, Hung-Hsu Chou, "Stability of
   Low-Rank Implicit Regularization in Perturbed Deep Matrix Factorization", arXiv:2605.28613,
   https://arxiv.org/abs/2605.28613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LowRankTangent
public import Papers.arxiv_2605_28613.GeneralRatesConvergence
public import Papers.arxiv_2605_28613.LowRankIntervals
public import Papers.arxiv_2605_28613.SpectralTools
public import Papers.arxiv_2605_28613.Stability

/-!
# Low-Rank Approximation Error (`arXiv:2605.28613`, Theorem 5.3)

Formalizes Theorem 5.3 (`thm:noise-approx`) of Wang and Chou (2026) under standard Lean axioms
using the canonical measurable best rank-`L` approximation `Matrix.bestRankApprox L` and the
canonical Frobenius/spectral norms `Matrix.matrixFrobNorm` / `Matrix.spectralNorm`:
- `matrixFrobNorm_bestRankApprox_le`: rank-`L` Frobenius norm bound
  `‖bestRankApprox L M‖_F ≤ √L · ‖M‖`.
- `bestRankApprox_conj_diagonal_eq`: exact spectral characterization of `Matrix.bestRankApprox L`
  under an orthogonal eigendecomposition with a strict spectral gap `d_L < d_{L-1}`.
- `thm_noise_approx`: both the perturbed effective-rank plateau guarantee
  (`eq:effective-rank-bound`) and the Frobenius norm bound on
  `‖bestRankApprox L W(k) - bestRankApprox L Ŵ‖_F` for general depth `N ≥ 2` and all
  `k ∈ [T̃_0, T̃_1]` without assuming `‖E‖ ≤ δ_s / 2` or sign alignment.
- `thm_noise_approx_two`: specialization to `N = 2` for `k ∈ [T̃_0, T̃_1]`.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2605_28613

/-! ### 1. Frobenius, Spectral, and Gap Helpers -/

private lemma matrixFrobNorm_isom_mul {m L p : Type*} [Fintype m] [Fintype L] [Fintype p]
    [DecidableEq L] {Q : Matrix m L ℝ} (hQ : Qᵀ * Q = 1) (X : Matrix L p ℝ) :
    Matrix.matrixFrobNorm (Q * X) = Matrix.matrixFrobNorm X := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.matrixFrobNorm_eq_frobenius_norm, Matrix.matrixFrobNorm_eq_frobenius_norm]
  exact (Matrix.isOrthonormalCols_iff.mpr hQ).frobenius_norm_mul_left_eq X

private lemma matrixFrobNorm_mul_isom_transpose {m L p : Type*} [Fintype m] [Fintype L] [Fintype p]
    [DecidableEq L] {Q : Matrix p L ℝ} (hQ : Qᵀ * Q = 1) (Y : Matrix m L ℝ) :
    Matrix.matrixFrobNorm (Y * Qᵀ) = Matrix.matrixFrobNorm Y := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.matrixFrobNorm_eq_frobenius_norm, Matrix.matrixFrobNorm_eq_frobenius_norm]
  exact (Matrix.isOrthonormalCols_iff.mpr hQ).frobenius_norm_mul_transpose_right Y

private lemma matrixFrobNorm_sub_le_of_cols {n L : ℕ} {A B : Matrix (Fin n) (Fin L) ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    (hcol : ∀ j : Fin L,
      ‖WithLp.toLp 2 (fun r : Fin n ↦ A r j) -
          WithLp.toLp 2 (fun r : Fin n ↦ B r j)‖ ≤ C) :
    Matrix.matrixFrobNorm (A - B) ≤ Real.sqrt L * C := by
  have hsq : Matrix.matrixFrobNorm (A - B) ^ 2 ≤ (Real.sqrt L * C) ^ 2 := by
    rw [Matrix.matrixFrobNorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg L), Finset.sum_comm]
    calc
      ∑ j : Fin L, ∑ r : Fin n, ‖(A - B) r j‖ ^ 2
          = ∑ j : Fin L,
              ‖WithLp.toLp 2 (fun r : Fin n ↦ A r j) -
                WithLp.toLp 2 (fun r : Fin n ↦ B r j)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ _j : Fin L, C ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcol j) 2
      _ = (L : ℝ) * C ^ 2 := by simp
  exact (sq_le_sq₀ (Matrix.matrixFrobNorm_nonneg _) (by positivity)).mp hsq

private lemma matrixFrobNorm_mul_diagonal_le {n L : ℕ} (Z : Matrix (Fin n) (Fin L) ℝ)
    {d : Fin L → ℝ} {M : ℝ} (hM : 0 ≤ M) (hd : ∀ j : Fin L, |d j| ≤ M) :
    Matrix.matrixFrobNorm (Z * Matrix.diagonal d) ≤ M * Matrix.matrixFrobNorm Z := by
  have hsq : Matrix.matrixFrobNorm (Z * Matrix.diagonal d) ^ 2 ≤
      (M * Matrix.matrixFrobNorm Z) ^ 2 := by
    rw [Matrix.matrixFrobNorm_sq, mul_pow, Matrix.matrixFrobNorm_sq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    calc
      ∑ r : Fin n, ∑ j : Fin L, ((Z * Matrix.diagonal d) r j) ^ 2
          = ∑ r : Fin n, ∑ j : Fin L, (Z r j) ^ 2 * |d j| ^ 2 := by
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            simp [Matrix.mul_diagonal, mul_pow, sq_abs]
      _ ≤ ∑ r : Fin n, ∑ j : Fin L, (Z r j) ^ 2 * M ^ 2 := by
          refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hd j) 2) (sq_nonneg _)
      _ = M ^ 2 * ∑ r : Fin n, ∑ j : Fin L, (Z r j) ^ 2 := by
          simp_rw [mul_comm _ (M ^ 2), ← Finset.mul_sum]
  exact (sq_le_sq₀ (Matrix.matrixFrobNorm_nonneg _)
    (mul_nonneg hM (Matrix.matrixFrobNorm_nonneg Z))).mp hsq

private lemma spectralGap_le_abs_sub {n : ℕ} {lams : Fin n → ℝ} {i j : Fin n} (hij : i ≠ j) :
    spectralGap lams ≤ |lams i - lams j| := by
  rw [spectralGap_def]
  refine csInf_le ⟨0, ?_⟩ ⟨i, j, hij, rfl⟩
  rintro _ ⟨_, _, _, rfl⟩
  exact abs_nonneg _

/-! ### 2. Best Rank-`L` Approximation Norm and Spectral Truncation Lemmas -/

/-- For every `L : ℕ` and matrix `M`, the best rank-`L` approximation satisfies
`‖bestRankApprox L M‖_F ≤ √L · ‖M‖`. -/
theorem matrixFrobNorm_bestRankApprox_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (L : ℕ) (M : Matrix m n ℝ) :
    Matrix.matrixFrobNorm (Matrix.bestRankApprox L M) ≤ Real.sqrt L * Matrix.spectralNorm M := by
  classical
  set B := Matrix.bestRankApprox L M
  have hB_rank : B.rank ≤ L := Matrix.rank_bestRankApprox_le L M
  have hquad : ∀ t : ℝ,
      0 ≤ 2 * t * (Bᵀ * (B - M)).trace + t ^ 2 * Matrix.matrixFrobNorm B ^ 2 := by
    intro t
    have hsmul_rk : ((1 + t) • B).rank ≤ L := by
      have hmul : (1 + t) • B = ((1 + t) • (1 : Matrix m m ℝ)) * B := by
        rw [Matrix.smul_mul, Matrix.one_mul]
      exact (hmul ▸ Matrix.rank_mul_le_right ((1 + t) • (1 : Matrix m m ℝ)) B).trans hB_rank
    have hopt := pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _)
      (Matrix.matrixFrobNorm_bestRankApprox_sub_le M hsmul_rk) 2
    have hsplit : (1 + t) • B - M = (B - M) + t • B := by
      rw [add_smul, one_smul]; abel
    rw [hsplit] at hopt
    have hfrob : ∀ A : Matrix m n ℝ, Matrix.matrixFrobNorm A ^ 2 = (Aᵀ * A).trace := fun A ↦ by
      rw [Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul]
      simp only [RCLike.re_to_real, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hfrob (B - M), hfrob ((B - M) + t • B)] at hopt
    rw [hfrob B]
    have htr_symm : ((B - M)ᵀ * B).trace = (Bᵀ * (B - M)).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hexp : (((B - M) + t • B)ᵀ * ((B - M) + t • B)).trace =
        ((B - M)ᵀ * (B - M)).trace + 2 * t * (Bᵀ * (B - M)).trace + t ^ 2 * (Bᵀ * B).trace := by
      simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        htr_symm]
      ring
    linarith
  have horth : (Bᵀ * (B - M)).trace = 0 := by
    set b := (Bᵀ * (B - M)).trace
    set a := Matrix.matrixFrobNorm B ^ 2
    have ha1 : 0 < a + 1 := by positivity
    have hq := hquad (-b / (a + 1))
    have hle : 2 * (-b / (a + 1)) * b + (-b / (a + 1)) ^ 2 * a ≤
        2 * (-b / (a + 1)) * b + (-b / (a + 1)) ^ 2 * (a + 1) := by
      gcongr; linarith
    have hid : 2 * (-b / (a + 1)) * b + (-b / (a + 1)) ^ 2 * (a + 1) = -b ^ 2 / (a + 1) := by
      field_simp [ha1.ne']; ring
    have hneg : 0 ≤ -b ^ 2 / (a + 1) := by linarith
    have hb2 : 0 ≤ -b ^ 2 := by
      have := mul_nonneg hneg ha1.le
      rwa [div_mul_cancel₀ _ ha1.ne'] at this
    have hb0 : b ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg b)
    exact sq_eq_zero_iff.mp hb0
  have hsq_eq : Matrix.matrixFrobNorm B ^ 2 = (Mᵀ * B).trace := by
    have hBM : (Bᵀ * B).trace = (Bᵀ * M).trace := by
      have hsub : (Bᵀ * B).trace - (Bᵀ * M).trace = 0 := by
        rw [← Matrix.trace_sub, ← Matrix.mul_sub]
        exact horth
      linarith
    have htr : (Bᵀ * M).trace = (Mᵀ * B).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul]
    simp only [RCLike.re_to_real, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hBM, htr]
  have hdual : (Mᵀ * B).trace ≤ Matrix.spectralNorm M * Matrix.matrixNuclearNorm B := by
    open scoped Matrix.Norms.L2Operator in
    have hre := Matrix.re_trace_conjTranspose_mul_le_l2_opNorm_mul_matrixNuclearNorm M B
    simpa only [RCLike.re_to_real, id_eq, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.spectralNorm_eq_l2OpNorm] using hre
  have hnuc : Matrix.matrixNuclearNorm B ≤ Real.sqrt L * Matrix.matrixFrobNorm B :=
    (Matrix.matrixNuclearNorm_le_sqrt_rank_mul_matrixFrobNorm B).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr hB_rank))
        (Matrix.matrixFrobNorm_nonneg B))
  have hprod : Matrix.matrixFrobNorm B ^ 2 ≤
      (Real.sqrt L * Matrix.spectralNorm M) * Matrix.matrixFrobNorm B := by
    calc
      Matrix.matrixFrobNorm B ^ 2 = (Mᵀ * B).trace := hsq_eq
      _ ≤ Matrix.spectralNorm M * Matrix.matrixNuclearNorm B := hdual
      _ ≤ Matrix.spectralNorm M * (Real.sqrt L * Matrix.matrixFrobNorm B) :=
          mul_le_mul_of_nonneg_left hnuc (Matrix.spectralNorm_nonneg M)
      _ = (Real.sqrt L * Matrix.spectralNorm M) * Matrix.matrixFrobNorm B := by ring
  rcases eq_or_lt_of_le (Matrix.matrixFrobNorm_nonneg B) with h0 | hpos
  · rw [← h0]; exact mul_nonneg (Real.sqrt_nonneg _) (Matrix.spectralNorm_nonneg M)
  · exact le_of_mul_le_mul_right (by simpa [sq] using hprod) hpos

/-- Exact best rank-`L` approximation of an orthogonally diagonalized PSD matrix `V diag(d) Vᵀ`
under a strict spectral gap `d_L < d_{L-1}`. -/
theorem bestRankApprox_conj_diagonal_eq {n L : ℕ} (hLn : L < n)
    {V : Matrix (Fin n) (Fin n) ℝ} (hVl : Vᵀ * V = 1) (hVr : V * Vᵀ = 1)
    {d : Fin n → ℝ} (hd_nonneg : ∀ i, 0 ≤ d i) (hd_anti : Antitone d)
    (hgap : d ⟨L, hLn⟩ < d ⟨L - 1, by omega⟩) :
    Matrix.bestRankApprox L (V * Matrix.diagonal d * Vᵀ) =
      V * Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < L then d i else 0) * Vᵀ := by
  have hL1 : 1 ≤ L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    subst hL0
    exact lt_irrefl _ hgap
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
  let dL : Fin n → ℝ := fun i ↦ if (i : ℕ) < L then d i else 0
  let DL : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal dL
  let M : Matrix (Fin n) (Fin n) ℝ := V * D * Vᵀ
  let ML : Matrix (Fin n) (Fin n) ℝ := V * DL * Vᵀ
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.bestRankApprox L M
  let X : Matrix (Fin n) (Fin n) ℝ := Vᵀ * B * V
  have hML_rank : ML.rank ≤ L := by
    have h1 : ML.rank ≤ DL.rank :=
      (Matrix.rank_mul_le_left (V * DL) Vᵀ).trans (Matrix.rank_mul_le_right V DL)
    have h2 : DL.rank = Fintype.card {i : Fin n // dL i ≠ 0} := Matrix.rank_diagonal dL
    have hinj : Function.Injective
        (fun i : {i : Fin n // dL i ≠ 0} ↦ (⟨i.1.1, by
          by_contra h
          exact i.2 (by dsimp only [dL]; simp [h])⟩ : Fin L)) :=
      fun a b hab ↦ Subtype.ext (Fin.ext (by simpa using congrArg Fin.val hab))
    exact h1.trans (h2 ▸ (Fintype.card_le_of_injective _ hinj).trans_eq (Fintype.card_fin L))
  have hX_rank : X.rank ≤ L := by
    have h1 : X.rank ≤ B.rank :=
      (Matrix.rank_mul_le_left (Vᵀ * B) V).trans (Matrix.rank_mul_le_right Vᵀ B)
    exact h1.trans (Matrix.rank_bestRankApprox_le L M)
  have hVt_orth : (Vᵀ)ᵀ * Vᵀ = 1 := by simpa using hVr
  have hX_sub_D : Vᵀ * (B - M) * V = X - D := by
    dsimp only [X, M]
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    calc
      Vᵀ * (V * D * Vᵀ) * V = (Vᵀ * V) * D * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [hVl, Matrix.one_mul, Matrix.mul_one]
  have hML_sub_M : ML - M = V * (DL - D) * Vᵀ := by
    dsimp only [ML, M]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  have hXD_frob : Matrix.matrixFrobNorm (X - D) ≤ Matrix.matrixFrobNorm (DL - D) := by
    have h1 : Matrix.matrixFrobNorm (X - D) = Matrix.matrixFrobNorm (B - M) := by
      rw [← hX_sub_D]
      have hswap : Vᵀ * (B - M) * V = Vᵀ * ((B - M) * (Vᵀ)ᵀ) := by
        rw [Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [hswap, matrixFrobNorm_isom_mul hVt_orth, matrixFrobNorm_mul_isom_transpose hVt_orth]
    have h2 : Matrix.matrixFrobNorm (ML - M) = Matrix.matrixFrobNorm (DL - D) := by
      rw [hML_sub_M, matrixFrobNorm_mul_isom_transpose hVl, matrixFrobNorm_isom_mul hVl]
    exact h1 ▸ h2 ▸ Matrix.matrixFrobNorm_bestRankApprox_sub_le M hML_rank
  have hDLD_sq : Matrix.matrixFrobNorm (DL - D) ^ 2 =
      ∑ i : Fin n, (if (i : ℕ) < L then 0 else d i ^ 2) := by
    have hdiag : DL - D = Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < L then 0 else -d i) := by
      ext i j
      by_cases hij : i = j
      · subst hij; by_cases h : (i : ℕ) < L <;> simp [DL, D, dL, h]
      · simp [DL, D, hij]
    rw [hdiag, Matrix.matrixFrobNorm_sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · by_cases h : (i : ℕ) < L <;> simp [h, Real.norm_eq_abs, sq_abs]
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hXD_sq_le : Matrix.matrixFrobNorm (X - D) ^ 2 ≤
      ∑ i : Fin n, (if (i : ℕ) < L then 0 else d i ^ 2) :=
    hDLD_sq ▸ pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _) hXD_frob 2
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.colProj X
  have hP_herm : P.IsHermitian := Matrix.isHermitian_colProj X
  have hPT : Pᵀ = P := by
    have h := hP_herm.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hPP : P * P = P := Matrix.colProj_mul_self X
  have hPX : P * X = X := Matrix.colProj_mul_self_matrix X
  have hP_rank : P.rank ≤ L := by simpa [P] using hX_rank
  have hP_trace : P.trace = (P.rank : ℝ) := by
    let U := eigMatrix hP_herm
    let eig := sortedEig hP_herm
    have hUl : Uᵀ * U = 1 := eigMatrix_transpose_mul_self hP_herm
    have hUr : U * Uᵀ = 1 := eigMatrix_mul_transpose_self hP_herm
    have hP_eq : P = U * Matrix.diagonal eig * Uᵀ := spectral_decomp_eigMatrix hP_herm
    have hP2_eq : P * P = U * Matrix.diagonal (fun i ↦ eig i ^ 2) * Uᵀ := by
      have hp := conj_diagonal_pow hUl hUr eig 2
      rw [← hP_eq, sq] at hp
      exact hp
    have heig_idem : ∀ i : Fin n, eig i = 0 ∨ eig i = 1 := fun i ↦ by
      have hdiag : Matrix.diagonal (fun j ↦ eig j ^ 2) = Matrix.diagonal eig := by
        have hm : Uᵀ * (P * P) * U = Uᵀ * P * U := by rw [hPP]
        rw [hP2_eq, hP_eq] at hm
        have hL1' : ∀ w : Fin n → ℝ, Uᵀ * (U * Matrix.diagonal w * Uᵀ) * U = Matrix.diagonal w :=
          fun w ↦ by
          calc Uᵀ * (U * Matrix.diagonal w * Uᵀ) * U
              = (Uᵀ * U) * Matrix.diagonal w * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
            _ = Matrix.diagonal w := by rw [hUl, Matrix.one_mul, Matrix.mul_one]
        simpa only [hL1'] using hm
      have hii := congrFun (congrFun hdiag i) i
      simp only [Matrix.diagonal_apply_eq] at hii
      rcases eq_or_ne (eig i) 0 with h0 | hne
      · exact Or.inl h0
      · exact Or.inr (mul_left_cancel₀ hne (by simpa [sq, mul_one] using hii))
    have htr : P.trace = ∑ i : Fin n, eig i := by
      rw [hP_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUl, Matrix.one_mul,
        Matrix.trace_diagonal]
    have hUorth : U.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hUl
    have hrk : P.rank = Fintype.card {i : Fin n // eig i ≠ 0} := by
      rw [hP_eq, Matrix.mul_assoc, hUorth.rank_mul_left, ← Matrix.rank_transpose,
        Matrix.transpose_mul, Matrix.transpose_transpose, hUorth.rank_mul_left,
        Matrix.rank_transpose, Matrix.rank_diagonal]
    rw [htr, hrk]
    have hsum_ite : ∑ i : Fin n, eig i =
        ∑ i : Fin n, (if eig i ≠ 0 then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases heig_idem i with h | h <;> simp [h]
    rw [hsum_ite, Finset.sum_boole, Fintype.card_subtype]
  have hsymm_idem_diag : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      Aᵀ = A → A * A = A → ∀ i : Fin n, A i i = ∑ j : Fin n, A i j ^ 2 := by
    intro A hAT hAA i
    conv_lhs => rw [← hAA]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : A j i = A i j := (congrFun (congrFun hAT j) i).symm
    rw [hji, sq]
  have hP_diag_ge : ∀ i : Fin n, 0 ≤ P i i := fun i ↦ by
    rw [hsymm_idem_diag P hPT hPP i]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hQ_idem : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP]; abel
  have hQT : (1 - P)ᵀ = 1 - P := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hPT]
  have hP_diag_le : ∀ i : Fin n, P i i ≤ 1 := fun i ↦ by
    have hii : 1 - P i i = ∑ j : Fin n, (1 - P) i j ^ 2 := by
      simpa using hsymm_idem_diag (1 - P) hQT hQ_idem i
    have hnn : 0 ≤ 1 - P i i := by rw [hii]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hXD_split : X - D = P * (X - D) - (1 - P) * D := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, hPX]; abel
  have hpyth : Matrix.matrixFrobNorm (X - D) ^ 2 =
      Matrix.matrixFrobNorm (P * (X - D)) ^ 2 + Matrix.matrixFrobNorm ((1 - P) * D) ^ 2 := by
    have hfrob : ∀ A : Matrix (Fin n) (Fin n) ℝ,
        Matrix.matrixFrobNorm A ^ 2 = (Aᵀ * A).trace := fun A ↦ by
      rw [Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul]
      simp only [RCLike.re_to_real, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hPQ : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
    let A := P * (X - D)
    let C := (1 - P) * D
    have hAC : Aᵀ * C = 0 := by
      calc Aᵀ * C
          = (X - D)ᵀ * (Pᵀ * (1 - P)) * D := by
            dsimp only [A, C]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hPT, hPQ, Matrix.mul_zero, Matrix.zero_mul]
    have hCA : Cᵀ * A = 0 := by
      rw [← Matrix.transpose_transpose (Cᵀ * A), Matrix.transpose_mul, Matrix.transpose_transpose,
        hAC, Matrix.transpose_zero]
    change Matrix.matrixFrobNorm (X - D) ^ 2 =
      Matrix.matrixFrobNorm A ^ 2 + Matrix.matrixFrobNorm C ^ 2
    have hXD_AC : X - D = A - C := hXD_split
    rw [hXD_AC, hfrob, hfrob, hfrob, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, hAC, hCA, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
    simp
  have hQD_sq : Matrix.matrixFrobNorm ((1 - P) * D) ^ 2 = ∑ i : Fin n, (1 - P i i) * d i ^ 2 := by
    rw [Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul]
    simp only [RCLike.re_to_real, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hDT : Dᵀ = D := Matrix.diagonal_transpose d
    have hmul : ((1 - P) * D)ᵀ * ((1 - P) * D) = D * ((1 - P) * D) := by
      rw [Matrix.transpose_mul, hDT, hQT, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - P), hQ_idem]
    rw [hmul, Matrix.trace_mul_comm, Matrix.mul_assoc]
    have hDD : D * D = Matrix.diagonal (fun i ↦ d i ^ 2) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext i; rw [sq]
    rw [hDD]
    simp [Matrix.trace, Matrix.mul_diagonal]
  let sTop := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < L)
  let sBot := Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < L)
  have hsplit_sum : ∀ f : Fin n → ℝ,
      ∑ i : Fin n, f i = (∑ i ∈ sTop, f i) + (∑ i ∈ sBot, f i) := fun f ↦
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < L) f).symm
  have hrhs_split : ∑ i : Fin n, (if (i : ℕ) < L then 0 else d i ^ 2) =
      ∑ i ∈ sBot, d i ^ 2 := by
    rw [hsplit_sum]
    have h1 : ∑ i ∈ sTop, (if (i : ℕ) < L then (0 : ℝ) else d i ^ 2) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    have h2 : ∑ i ∈ sBot, (if (i : ℕ) < L then (0 : ℝ) else d i ^ 2) = ∑ i ∈ sBot, d i ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [h1, h2, zero_add]
  have hlhs_split : ∑ i : Fin n, (1 - P i i) * d i ^ 2 =
      (∑ i ∈ sTop, (1 - P i i) * d i ^ 2) +
        ((∑ i ∈ sBot, d i ^ 2) - ∑ i ∈ sBot, P i i * d i ^ 2) := by
    rw [hsplit_sum]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hmain_ineq : Matrix.matrixFrobNorm (P * (X - D)) ^ 2 +
      ∑ i ∈ sTop, (1 - P i i) * d i ^ 2 ≤ ∑ i ∈ sBot, P i i * d i ^ 2 := by
    linarith [hXD_sq_le, hpyth, hQD_sq]
  have hsTop_card : sTop.card = L := by
    have hmap : sTop = Finset.univ.map ⟨Fin.castLE hLn.le, Fin.castLE_injective hLn.le⟩ := by
      ext i
      simp only [sTop, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
    rw [hmap, Finset.card_map, Finset.card_fin]
  let S_top := ∑ i ∈ sTop, P i i
  let S_bot := ∑ i ∈ sBot, P i i
  have hS_sum : S_top + S_bot ≤ (L : ℝ) := by
    have htr : S_top + S_bot = P.trace := by
      dsimp only [S_top, S_bot]
      rw [← hsplit_sum (fun i ↦ P i i)]
      rfl
    rw [htr, hP_trace]
    exact_mod_cast hP_rank
  have hS_top_complement : ∑ i ∈ sTop, (1 - P i i) = (L : ℝ) - S_top := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hsTop_card, nsmul_eq_mul, mul_one]
  have hS_top_nn : 0 ≤ (L : ℝ) - S_top := by
    rw [← hS_top_complement]
    exact Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hP_diag_le i)
  have hS_bot_le : S_bot ≤ (L : ℝ) - S_top := by linarith
  have htop_lb : ((L : ℝ) - S_top) * d ⟨L - 1, by omega⟩ ^ 2 ≤
      ∑ i ∈ sTop, (1 - P i i) * d i ^ 2 := by
    rw [← hS_top_complement, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hiL : (i : ℕ) < L := (Finset.mem_filter.mp hi).2
    have hle : i ≤ ⟨L - 1, by omega⟩ := Fin.le_def.mpr (by dsimp; omega)
    have hd_le : d ⟨L - 1, by omega⟩ ≤ d i := hd_anti hle
    have hsq_le : d ⟨L - 1, by omega⟩ ^ 2 ≤ d i ^ 2 :=
      pow_le_pow_left₀ (hd_nonneg _) hd_le 2
    exact mul_le_mul_of_nonneg_left hsq_le (sub_nonneg.mpr (hP_diag_le i))
  have hbot_ub : ∑ i ∈ sBot, P i i * d i ^ 2 ≤ ((L : ℝ) - S_top) * d ⟨L, hLn⟩ ^ 2 := by
    have h1 : ∑ i ∈ sBot, P i i * d i ^ 2 ≤ S_bot * d ⟨L, hLn⟩ ^ 2 := by
      dsimp only [S_bot]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hiL : ¬ (i : ℕ) < L := (Finset.mem_filter.mp hi).2
      have hle : ⟨L, hLn⟩ ≤ i := Fin.le_def.mpr (by dsimp; omega)
      have hd_le : d i ≤ d ⟨L, hLn⟩ := hd_anti hle
      have hsq_le : d i ^ 2 ≤ d ⟨L, hLn⟩ ^ 2 := pow_le_pow_left₀ (hd_nonneg _) hd_le 2
      exact mul_le_mul_of_nonneg_left hsq_le (hP_diag_ge i)
    exact h1.trans (mul_le_mul_of_nonneg_right hS_bot_le (sq_nonneg _))
  have hgap_sq : d ⟨L, hLn⟩ ^ 2 < d ⟨L - 1, by omega⟩ ^ 2 :=
    pow_lt_pow_left₀ hgap (hd_nonneg _) two_ne_zero
  have hdiff_zero : (L : ℝ) - S_top = 0 := by
    by_contra hne
    have hpos : 0 < (L : ℝ) - S_top := lt_of_le_of_ne hS_top_nn (Ne.symm hne)
    have hlt_mul : ((L : ℝ) - S_top) * d ⟨L, hLn⟩ ^ 2 <
        ((L : ℝ) - S_top) * d ⟨L - 1, by omega⟩ ^ 2 :=
      mul_lt_mul_of_pos_left hgap_sq hpos
    linarith [sq_nonneg (Matrix.matrixFrobNorm (P * (X - D)))]
  have hP_top : ∀ i ∈ sTop, P i i = 1 := by
    have hsum0 : ∑ i ∈ sTop, (1 - P i i) = 0 := by linarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ sub_nonneg.mpr (hP_diag_le i))).mp hsum0
    intro i hi
    linarith [hzero i hi]
  have hP_bot : ∀ i ∈ sBot, P i i = 0 := by
    have hSbot_nn : 0 ≤ S_bot := Finset.sum_nonneg fun i _ ↦ hP_diag_ge i
    have hSbot0 : S_bot = 0 := le_antisymm (by linarith) hSbot_nn
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hP_diag_ge i)).mp hSbot0
  have hP_eq_diag : P = Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < L then 1 else 0) := by
    ext i j
    by_cases hi : (i : ℕ) < L
    · have hi_mem : i ∈ sTop := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have hii : 1 - P i i = 0 := by linarith [hP_top i hi_mem]
      have hrow : ∑ c : Fin n, (1 - P) i c ^ 2 = 0 := by
        have hsq : 1 - P i i = ∑ c : Fin n, (1 - P) i c ^ 2 := by
          simpa using hsymm_idem_diag (1 - P) hQT hQ_idem i
        linarith
      have hc0 := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ ↦ sq_nonneg _)).mp hrow j
        (Finset.mem_univ j)
      have hij0 : (1 - P) i j = 0 := sq_eq_zero_iff.mp hc0
      by_cases hij : i = j
      · subst hij; simp [hi, hP_top i hi_mem]
      · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, zero_sub, neg_eq_zero] at hij0
        simp [hij, hij0]
    · have hi_mem : i ∈ sBot := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have hrow : ∑ c : Fin n, P i c ^ 2 = 0 := by
        rw [← hsymm_idem_diag P hPT hPP i]
        exact hP_bot i hi_mem
      have hc0 := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ ↦ sq_nonneg _)).mp hrow j
        (Finset.mem_univ j)
      have hij0 : P i j = 0 := sq_eq_zero_iff.mp hc0
      by_cases hij : i = j
      · subst hij; simp [hi, hP_bot i hi_mem]
      · simp [hij, hij0]
  have hPXD0 : P * (X - D) = 0 := by
    have hsq_le0 : Matrix.matrixFrobNorm (P * (X - D)) ^ 2 ≤ 0 := by
      have h1 : ((L : ℝ) - S_top) * d ⟨L - 1, by omega⟩ ^ 2 = 0 := by rw [hdiff_zero, zero_mul]
      have h2 : ((L : ℝ) - S_top) * d ⟨L, hLn⟩ ^ 2 = 0 := by rw [hdiff_zero, zero_mul]
      linarith
    have hnorm0 : Matrix.matrixFrobNorm (P * (X - D)) = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hsq_le0 (sq_nonneg _))
    exact Matrix.matrixFrobNorm_eq_zero_iff.mp hnorm0
  have hX_eq_DL : X = DL := by
    have hPD : P * X = P * D := sub_eq_zero.mp (by rw [← Matrix.mul_sub]; exact hPXD0)
    rw [hPX, hP_eq_diag] at hPD
    rw [hPD]
    dsimp only [DL, D, dL]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; split_ifs <;> simp
  calc B = (V * Vᵀ) * B * (V * Vᵀ) := by rw [hVr, Matrix.one_mul, Matrix.mul_one]
    _ = V * X * Vᵀ := by dsimp only [X]; simp only [Matrix.mul_assoc]
    _ = ML := by rw [hX_eq_DL]

/-! ### 3. Low-Rank Matrix Approximation Error (`thm:noise-approx`) -/

private lemma sortedEig_top_pos_and_gt_alpha_pow {N n L : ℕ} (hLn : L < n)
    {What E : Matrix (Fin n) (Fin n) ℝ} (hWtilde : (What + E).IsHermitian)
    {ε' α : ℝ} (hε'₀ : 0 < ε') (hε'₁ : ε' < 1)
    (hα : 0 < α) (hα_lt : α ^ N < ε' * max (sortedEig hWtilde ⟨L, hLn⟩) 0)
    (j : Fin L) :
    0 < sortedEig hWtilde (Fin.castLE (by omega : L ≤ n) j) ∧
      α ^ N < sortedEig hWtilde (Fin.castLE (by omega : L ≤ n) j) := by
  have hWtilde_anti : Antitone (sortedEig hWtilde) := sortedEig_antitone hWtilde
  have hmuL_pos : 0 < max (sortedEig hWtilde ⟨L, hLn⟩) 0 :=
    pos_of_mul_pos_right (lt_trans (pow_pos hα N) hα_lt) hε'₀.le
  let idx := Fin.castLE (by omega : L ≤ n) j
  have hidx_le : idx ≤ ⟨L, hLn⟩ := Fin.le_def.mpr j.2.le
  have hmui_ge : max (sortedEig hWtilde ⟨L, hLn⟩) 0 ≤ max (sortedEig hWtilde idx) 0 :=
    max_le_max_right 0 (hWtilde_anti hidx_le)
  have hmui_pos : 0 < max (sortedEig hWtilde idx) 0 := lt_of_lt_of_le hmuL_pos hmui_ge
  have hlami_pos : 0 < sortedEig hWtilde idx := by
    by_contra hle; push Not at hle; rw [max_eq_right hle] at hmui_pos; linarith
  have hα_lti : α ^ N < sortedEig hWtilde idx := by
    have : max (sortedEig hWtilde ⟨L, hLn⟩) 0 ≤ sortedEig hWtilde idx := by
      simpa [max_eq_left hlami_pos.le] using hmui_ge
    nlinarith
  exact ⟨hlami_pos, hα_lti⟩

private theorem thm_noise_approx_frob {N n L : ℕ} (hN : 2 ≤ N) (hL1 : 1 ≤ L) (hLn : L < n)
    {What E : Matrix (Fin n) (Fin n) ℝ}
    (hWhat : What.IsHermitian) (hE : E.IsHermitian) (hWtilde : (What + E).IsHermitian)
    (hnonneg : ∀ i, 0 ≤ sortedEig hWhat i)
    (hgap_pos : 0 < spectralGap (sortedEig hWhat))
    {ε ε' α η : ℝ} (hε₀ : 0 < ε) (hε'₀ : 0 < ε') (hε'₁ : ε' < cConst N)
    (hα : 0 < α) (hα_lt : α ^ N < ε' * max (sortedEig hWtilde ⟨L, hLn⟩) 0)
    (hη₀ : 0 < η)
    (hη₁ : η < 1 / ((3 * (N : ℝ) - 2) *
      (max α ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2)))
    {k : ℕ} (hk_pos : 1 ≤ k)
    (hk_pow_strict : ∀ j : Fin L,
      |(scalarRec N α η (sortedEig hWtilde (Fin.castLE (by omega) j)) k) ^ N -
          sortedEig hWtilde (Fin.castLE (by omega) j)| <
        (ε / 4) * sortedEig hWtilde (Fin.castLE (by omega) j)) :
    Matrix.matrixFrobNorm
        (Matrix.bestRankApprox L (dmfProdTraj N n α η (What + E) k) -
          Matrix.bestRankApprox L What) <
      (4 * Real.sqrt (2 * (L : ℝ)) / spectralGap (sortedEig hWhat) *
          sortedEig hWhat ⟨0, by omega⟩ + Real.sqrt L) * Matrix.spectralNorm E +
        ε * Real.sqrt L * (sortedEig hWhat ⟨0, by omega⟩ + Matrix.spectralNorm E) / 4 := by
  let Wk := dmfProdTraj N n α η (What + E) k
  let δs := spectralGap (sortedEig hWhat)
  let lam0 := sortedEig hWhat ⟨0, by omega⟩
  change Matrix.matrixFrobNorm (Matrix.bestRankApprox L Wk - Matrix.bestRankApprox L What) <
    (4 * Real.sqrt (2 * (L : ℝ)) / δs * lam0 + Real.sqrt L) * Matrix.spectralNorm E +
      ε * Real.sqrt L * (lam0 + Matrix.spectralNorm E) / 4
  have hn : 0 < n := by omega
  have hLn' : L ≤ n := by omega
  have hanti : Antitone (sortedEig hWhat) := sortedEig_antitone hWhat
  have hWtilde_anti : Antitone (sortedEig hWtilde) := sortedEig_antitone hWtilde
  have hVl := eigMatrix_transpose_mul_self hWhat
  have hVr := eigMatrix_mul_transpose_self hWhat
  have hVtl := eigMatrix_transpose_mul_self hWtilde
  have hVtr := eigMatrix_mul_transpose_self hWtilde
  have hlam0_nn : 0 ≤ lam0 := hnonneg ⟨0, hn⟩
  have hgap_sep : δs ≤ sortedEig hWhat ⟨L - 1, by omega⟩ - sortedEig hWhat ⟨L, hLn⟩ := by
    have hne : (⟨L - 1, by omega⟩ : Fin n) ≠ ⟨L, hLn⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hsep := spectralGap_le_abs_sub (lams := sortedEig hWhat) hne
    have hle : sortedEig hWhat ⟨L, hLn⟩ ≤ sortedEig hWhat ⟨L - 1, by omega⟩ :=
      hanti (Fin.le_def.mpr (by dsimp; omega))
    rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hsep
  have hgap_L : sortedEig hWhat ⟨L, hLn⟩ < sortedEig hWhat ⟨L - 1, by omega⟩ := by linarith
  have hlam0_ge_δs : δs ≤ lam0 := by
    have hne : (⟨0, hn⟩ : Fin n) ≠ ⟨L, hLn⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hsep := spectralGap_le_abs_sub (lams := sortedEig hWhat) hne
    have hle : sortedEig hWhat ⟨L, hLn⟩ ≤ lam0 := hanti (Fin.le_def.mpr (Nat.zero_le _))
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hsep
    linarith [hnonneg ⟨L, hLn⟩]
  have hlam0_pos : 0 < lam0 := lt_of_lt_of_le hgap_pos hlam0_ge_δs
  let d : Fin n → ℝ := fun i ↦ (scalarRec N α η (sortedEig hWtilde i) k) ^ N
  let M := max α ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / (N : ℝ)))
  have hαM : α ≤ M := le_max_left _ _
  have hmuM : ∀ i : Fin n, |sortedEig hWtilde i| ≤ M ^ N := fun i ↦ by
    have h1 : |sortedEig hWtilde i| ≤ Matrix.spectralNorm (What + E) :=
      spectralNorm_sortedEig_le hWtilde i
    have h2 : Matrix.spectralNorm (What + E) =
        ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / (N : ℝ))) ^ N :=
      (rpow_one_div_pow_nat (Matrix.spectralNorm_nonneg _) (by omega)).symm
    have h3 : ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / (N : ℝ))) ^ N ≤ M ^ N :=
      pow_le_pow_left₀ (Real.rpow_nonneg (Matrix.spectralNorm_nonneg _) _) (le_max_right _ _) N
    linarith
  have hd_pos : ∀ i : Fin n, 0 < scalarRec N α η (sortedEig hWtilde i) k := fun i ↦
    (scalarRec_pos_all hN hα hαM (hmuM i) hη₀ hη₁ k).1
  have hd_nn : ∀ i : Fin n, 0 ≤ d i := fun i ↦ pow_nonneg (hd_pos i).le N
  have hd_anti : Antitone d := fun i j hij ↦ by
    have hmu_le : sortedEig hWtilde j ≤ sortedEig hWtilde i := hWtilde_anti hij
    have hsc := scalarRec_mono_mu hN hα hαM (hmuM j) (hmuM i) hmu_le hη₀ hη₁ k
    exact pow_le_pow_left₀ (hd_pos j).le hsc N
  have hWk_eq : Wk = eigMatrix hWtilde * Matrix.diagonal d * (eigMatrix hWtilde)ᵀ :=
    lemma_dp_dynamics_prod N n α η hWtilde k
  have hmuL_pos : 0 < max (sortedEig hWtilde ⟨L, hLn⟩) 0 :=
    pos_of_mul_pos_right (lt_trans (pow_pos hα N) hα_lt) hε'₀.le
  have hcN_lt1 : cConst N < 1 := cConst_lt_one hN
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL1)
  have hEnn : 0 ≤ Matrix.spectralNorm E := Matrix.spectralNorm_nonneg E
  by_cases hE_lt : Matrix.spectralNorm E < δs / 2
  · -- Case 1 (small perturbation): `‖E‖ < δ_s / 2`; Lemma 2 identifies both best rank-`L` truncs.
    have hE_le : Matrix.spectralNorm E ≤ δs / 2 := hE_lt.le
    have hWhat_best : Matrix.bestRankApprox L What = rankLTrunc hWhat L := by
      conv_lhs => rw [spectral_decomp_eigMatrix hWhat]
      rw [bestRankApprox_conj_diagonal_eq hLn hVl hVr hnonneg hanti hgap_L, rankLTrunc_def]
    have hWtilde_gap : sortedEig hWtilde ⟨L, hLn⟩ < sortedEig hWtilde ⟨L - 1, by omega⟩ := by
      have hwL := abs_le.mp (weyl_eigenvalue_bound hWhat hE hWtilde ⟨L, hLn⟩)
      have hwLm := abs_le.mp (weyl_eigenvalue_bound hWhat hE hWtilde ⟨L - 1, by omega⟩)
      linarith
    have hd_gap : d ⟨L, hLn⟩ < d ⟨L - 1, by omega⟩ := by
      have hsc := scalarRec_strictMono_mu hN hα hαM (hmuM ⟨L, hLn⟩)
        (hmuM ⟨L - 1, by omega⟩) hWtilde_gap hη₀ hη₁ hk_pos
      exact pow_lt_pow_left₀ hsc (hd_pos ⟨L, hLn⟩).le (by omega)
    let VtildeL := topCols hLn' (eigMatrix hWtilde)
    let SigmaK := Matrix.diagonal (fun j : Fin L ↦ d (Fin.castLE hLn' j))
    have hWk_best : Matrix.bestRankApprox L Wk = VtildeL * SigmaK * VtildeLᵀ := by
      rw [hWk_eq, bestRankApprox_conj_diagonal_eq hLn hVtl hVtr hd_nn hd_anti hd_gap]
      exact conj_diagonal_ite_lt_eq_topCols hLn' (eigMatrix hWtilde) d
    let VL := topCols hLn' (eigMatrix hWhat)
    let SigmaL := Matrix.diagonal (fun j : Fin L ↦ sortedEig hWhat (Fin.castLE hLn' j))
    have hWhL : rankLTrunc hWhat L = VL * SigmaL * VLᵀ := rankLTrunc_eq_topCols hLn' hWhat
    have hVL_orth : VLᵀ * VL = 1 := topCols_transpose_mul_self hLn' hVl
    classical
    let s : Fin L → ℝ := fun j ↦
      Classical.choose (davis_kahan_eigvec_sign_bound hWhat hE hWtilde hgap_pos hE_le
        (Fin.castLE hLn' j))
    have hs_spec : ∀ j : Fin L, (s j = 1 ∨ s j = -1) ∧
        ‖WithLp.toLp 2 (⇑(sortedEigBasis hWhat (Fin.castLE hLn' j))) -
            s j • WithLp.toLp 2 (⇑(sortedEigBasis hWtilde (Fin.castLE hLn' j)))‖ ≤
          2 * Real.sqrt 2 * Matrix.spectralNorm E / δs :=
      fun j ↦ Classical.choose_spec
        (davis_kahan_eigvec_sign_bound hWhat hE hWtilde hgap_pos hE_le (Fin.castLE hLn' j))
    have hs2 : ∀ j : Fin L, s j * s j = 1 := fun j ↦ by
      rcases (hs_spec j).1 with h | h <;> simp [h]
    let VtildeS : Matrix (Fin n) (Fin L) ℝ := VtildeL * Matrix.diagonal s
    have hVtildeS_orth : VtildeSᵀ * VtildeS = 1 := by
      dsimp only [VtildeS]
      rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc VtildeLᵀ, topCols_transpose_mul_self hLn' hVtl, Matrix.one_mul,
        Matrix.diagonal_mul_diagonal,
        show (fun i ↦ s i * s i) = fun _ ↦ (1 : ℝ) from funext hs2, Matrix.diagonal_one]
    have hWkL_eq : VtildeL * SigmaK * VtildeLᵀ = VtildeS * SigmaK * VtildeSᵀ := by
      dsimp only [VtildeS]
      have hdiag : Matrix.diagonal s * SigmaK * (Matrix.diagonal s)ᵀ = SigmaK := by
        dsimp only [SigmaK]
        rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; ext j
        rw [mul_comm (s j), mul_assoc, hs2 j, mul_one]
      calc
        VtildeL * SigmaK * VtildeLᵀ
            = VtildeL * (Matrix.diagonal s * SigmaK * (Matrix.diagonal s)ᵀ) * VtildeLᵀ := by
              rw [hdiag]
        _ = VtildeL * Matrix.diagonal s * SigmaK * (VtildeL * Matrix.diagonal s)ᵀ := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    have hsplit : Matrix.bestRankApprox L Wk - Matrix.bestRankApprox L What =
        (VtildeS - VL) * SigmaL * VtildeSᵀ +
          VtildeS * (SigmaK - SigmaL) * VtildeSᵀ +
          VL * SigmaL * (VtildeS - VL)ᵀ := by
      rw [hWk_best, hWhat_best, hWhL, hWkL_eq]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub]
      abel
    have hlam_bound : ∀ j : Fin L, |sortedEig hWhat (Fin.castLE hLn' j)| ≤ lam0 := fun j ↦ by
      rw [abs_of_nonneg (hnonneg _)]
      exact hanti (Fin.le_def.mpr (Nat.zero_le _))
    have ht1 : Matrix.matrixFrobNorm ((VtildeS - VL) * SigmaL * VtildeSᵀ) ≤
        lam0 * Matrix.matrixFrobNorm (VtildeS - VL) := by
      rw [matrixFrobNorm_mul_isom_transpose hVtildeS_orth]
      exact matrixFrobNorm_mul_diagonal_le (VtildeS - VL) hlam0_nn hlam_bound
    have ht2 : Matrix.matrixFrobNorm (VtildeS * (SigmaK - SigmaL) * VtildeSᵀ) =
        Matrix.matrixFrobNorm (SigmaK - SigmaL) := by
      rw [matrixFrobNorm_mul_isom_transpose hVtildeS_orth, matrixFrobNorm_isom_mul hVtildeS_orth]
    have ht3 : Matrix.matrixFrobNorm (VL * SigmaL * (VtildeS - VL)ᵀ) ≤
        lam0 * Matrix.matrixFrobNorm (VtildeS - VL) := by
      have htr : (VL * SigmaL * (VtildeS - VL)ᵀ)ᵀ = (VtildeS - VL) * SigmaL * VLᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        simp [SigmaL]
      have htr_frob : ∀ A : Matrix (Fin n) (Fin n) ℝ,
          Matrix.matrixFrobNorm Aᵀ = Matrix.matrixFrobNorm A := fun A ↦ by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.matrixFrobNorm_conjTranspose A
      rw [← htr_frob (VL * SigmaL * (VtildeS - VL)ᵀ), htr,
        matrixFrobNorm_mul_isom_transpose hVL_orth]
      exact matrixFrobNorm_mul_diagonal_le (VtildeS - VL) hlam0_nn hlam_bound
    have hA1 : Matrix.matrixFrobNorm (VtildeS - VL) ≤
        2 * Real.sqrt (2 * (L : ℝ)) * Matrix.spectralNorm E / δs := by
      have hcol : ∀ j : Fin L,
          ‖WithLp.toLp 2 (fun r : Fin n ↦ VtildeS r j) -
              WithLp.toLp 2 (fun r : Fin n ↦ VL r j)‖ ≤
            2 * Real.sqrt 2 * Matrix.spectralNorm E / δs := fun j ↦ by
        have hVtildeS_col : WithLp.toLp 2 (fun r : Fin n ↦ VtildeS r j) =
            s j • WithLp.toLp 2 (⇑(sortedEigBasis hWtilde (Fin.castLE hLn' j))) := by
          ext r
          simp [VtildeS, VtildeL, Matrix.mul_diagonal, mul_comm]
        have hVL_col : WithLp.toLp 2 (fun r : Fin n ↦ VL r j) =
            WithLp.toLp 2 (⇑(sortedEigBasis hWhat (Fin.castLE hLn' j))) := by
          ext r
          simp [VL]
        rw [hVtildeS_col, hVL_col, norm_sub_rev]
        exact (hs_spec j).2
      have hnn_C : 0 ≤ 2 * Real.sqrt 2 * Matrix.spectralNorm E / δs := by positivity
      have hb := matrixFrobNorm_sub_le_of_cols hnn_C hcol
      have hsqrt_eq : Real.sqrt L * (2 * Real.sqrt 2 * Matrix.spectralNorm E / δs) =
          2 * Real.sqrt (2 * (L : ℝ)) * Matrix.spectralNorm E / δs := by
        have hm : Real.sqrt L * Real.sqrt 2 = Real.sqrt (2 * (L : ℝ)) := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg L), mul_comm]
        calc
          Real.sqrt L * (2 * Real.sqrt 2 * Matrix.spectralNorm E / δs)
              = 2 * (Real.sqrt L * Real.sqrt 2) * Matrix.spectralNorm E / δs := by ring
          _ = 2 * Real.sqrt (2 * (L : ℝ)) * Matrix.spectralNorm E / δs := by rw [hm]
      rwa [hsqrt_eq] at hb
    have hA2_entry : ∀ j : Fin L,
        |d (Fin.castLE hLn' j) - sortedEig hWhat (Fin.castLE hLn' j)| <
          ε * (lam0 + Matrix.spectralNorm E) / 4 + Matrix.spectralNorm E := fun j ↦ by
      let idx := Fin.castLE hLn' j
      have hlami_ub : sortedEig hWtilde idx ≤ lam0 + Matrix.spectralNorm E := by
        have hw0 := (abs_le.mp (weyl_eigenvalue_bound hWhat hE hWtilde ⟨0, hn⟩)).2
        have hanti0 : sortedEig hWtilde idx ≤ sortedEig hWtilde ⟨0, hn⟩ :=
          hWtilde_anti (Fin.le_def.mpr (Nat.zero_le _))
        linarith
      have hdiff_lt := hk_pow_strict j
      have hweyl_j := weyl_eigenvalue_bound hWhat hE hWtilde idx
      have htri := abs_sub_le (d idx) (sortedEig hWtilde idx) (sortedEig hWhat idx)
      nlinarith
    have hA2 : Matrix.matrixFrobNorm (SigmaK - SigmaL) <
        Real.sqrt L * (ε * (lam0 + Matrix.spectralNorm E) / 4 + Matrix.spectralNorm E) := by
      have hdiag_sub : SigmaK - SigmaL = Matrix.diagonal (fun j : Fin L ↦
          d (Fin.castLE hLn' j) - sortedEig hWhat (Fin.castLE hLn' j)) := by
        ext a b; by_cases hab : a = b <;> simp [SigmaK, SigmaL, hab]
      rw [hdiag_sub]
      let B := ε * (lam0 + Matrix.spectralNorm E) / 4 + Matrix.spectralNorm E
      have hB_pos : 0 < B := by dsimp only [B]; positivity
      have hsq : Matrix.matrixFrobNorm (Matrix.diagonal (fun j : Fin L ↦
          d (Fin.castLE hLn' j) - sortedEig hWhat (Fin.castLE hLn' j))) ^ 2 <
          (Real.sqrt L * B) ^ 2 := by
        rw [Matrix.matrixFrobNorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg L)]
        simp_rw [Real.norm_eq_abs, sq_abs]
        calc
          ∑ i : Fin L, ∑ j : Fin L,
              (Matrix.diagonal (fun m : Fin L ↦
                d (Fin.castLE hLn' m) - sortedEig hWhat (Fin.castLE hLn' m)) i j) ^ 2
              = ∑ i : Fin L, |d (Fin.castLE hLn' i) - sortedEig hWhat (Fin.castLE hLn' i)| ^ 2 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.sum_eq_single i]
                · simp [sq_abs]
                · intro j _ hji; simp [hji.symm]
                · intro hi; exact absurd (Finset.mem_univ i) hi
          _ < ∑ _i : Fin L, B ^ 2 :=
                Finset.sum_lt_sum
                  (fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hA2_entry i).le 2)
                  ⟨⟨0, hL1⟩, Finset.mem_univ _,
                    pow_lt_pow_left₀ (hA2_entry ⟨0, hL1⟩) (abs_nonneg _) (by omega)⟩
          _ = (L : ℝ) * B ^ 2 := by simp
      by_contra hge; push Not at hge
      change Real.sqrt L * B ≤ _ at hge
      have hge_sq := pow_le_pow_left₀ (by positivity) hge 2
      linarith
    rw [hsplit]
    have htri1 := Matrix.matrixFrobNorm_add_le
      ((VtildeS - VL) * SigmaL * VtildeSᵀ + VtildeS * (SigmaK - SigmaL) * VtildeSᵀ)
      (VL * SigmaL * (VtildeS - VL)ᵀ)
    have htri2 := Matrix.matrixFrobNorm_add_le
      ((VtildeS - VL) * SigmaL * VtildeSᵀ)
      (VtildeS * (SigmaK - SigmaL) * VtildeSᵀ)
    have h2lt1 : lam0 * Matrix.matrixFrobNorm (VtildeS - VL) ≤
        lam0 * (2 * Real.sqrt (2 * (L : ℝ)) * Matrix.spectralNorm E / δs) :=
      mul_le_mul_of_nonneg_left hA1 hlam0_nn
    have hcombine :
        2 * (lam0 * (2 * Real.sqrt (2 * (L : ℝ)) * Matrix.spectralNorm E / δs)) +
          Real.sqrt L * (ε * (lam0 + Matrix.spectralNorm E) / 4 + Matrix.spectralNorm E) =
        (4 * Real.sqrt (2 * (L : ℝ)) / δs * lam0 + Real.sqrt L) * Matrix.spectralNorm E +
          ε * Real.sqrt L * (lam0 + Matrix.spectralNorm E) / 4 := by ring
    linarith
  · -- Case 2 (large perturbation): `δ_s / 2 ≤ ‖E‖`; Lemma 1 bounds both `bestRankApprox L` terms.
    push Not at hE_lt
    have hWhat_spec : Matrix.spectralNorm What = lam0 := by
      conv_lhs => rw [spectral_decomp_eigMatrix hWhat]
      exact spectralNorm_conj_diagonal hn hVl hnonneg hanti
    have hWk_spec : Matrix.spectralNorm Wk = d ⟨0, hn⟩ := by
      rw [hWk_eq]
      exact spectralNorm_conj_diagonal hn hVtl hd_nn hd_anti
    have hmu0_pos : 0 < sortedEig hWtilde ⟨0, hn⟩ := by
      have h0L : sortedEig hWtilde ⟨L, hLn⟩ ≤ sortedEig hWtilde ⟨0, hn⟩ :=
        hWtilde_anti (Fin.le_def.mpr (Nat.zero_le _))
      have hL_pos : 0 < sortedEig hWtilde ⟨L, hLn⟩ := by
        by_contra hle; push Not at hle
        rw [max_eq_right hle] at hmuL_pos
        linarith
      linarith
    have hα_lt0 : α ^ N < sortedEig hWtilde ⟨0, hn⟩ := by
      have h0L : max (sortedEig hWtilde ⟨L, hLn⟩) 0 ≤ sortedEig hWtilde ⟨0, hn⟩ :=
        max_le (hWtilde_anti (Fin.le_def.mpr (Nat.zero_le _))) hmu0_pos.le
      nlinarith
    have hη_step0 : η < 1 / ((N : ℝ) * (sortedEig hWtilde ⟨0, hn⟩) ^ (2 - 2 / (N : ℝ))) := by
      have hspec_ge0 : |sortedEig hWtilde ⟨0, hn⟩| ≤ Matrix.spectralNorm (What + E) :=
        spectralNorm_sortedEig_le hWtilde ⟨0, hn⟩
      have hM_le : max α ((sortedEig hWtilde ⟨0, hn⟩) ^ ((1 : ℝ) / (N : ℝ))) ≤ M :=
        max_le_max_left α (Real.rpow_le_rpow hmu0_pos.le
          (le_trans (le_abs_self _) hspec_ge0) (by positivity))
      have hM_nn : 0 ≤ max α ((sortedEig hWtilde ⟨0, hn⟩) ^ ((1 : ℝ) / (N : ℝ))) :=
        le_trans hα.le (le_max_left _ _)
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h3N : (N : ℝ) ≤ 3 * (N : ℝ) - 2 := by linarith
      have hden_le : (N : ℝ) * (max α ((sortedEig hWtilde ⟨0, hn⟩) ^
          ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2) ≤ (3 * (N : ℝ) - 2) * M ^ (2 * N - 2) :=
        mul_le_mul h3N (pow_le_pow_left₀ hM_nn hM_le _) (pow_nonneg hM_nn _) (by linarith)
      have hpos1 : 0 < (N : ℝ) * (max α ((sortedEig hWtilde ⟨0, hn⟩) ^
          ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2) :=
        mul_pos (by positivity) (pow_pos (lt_of_lt_of_le hα (le_max_left _ _)) _)
      have hstep_max := lt_of_lt_of_le hη₁ (one_div_le_one_div_of_le hpos1 hden_le)
      have hαM0 : α ≤ (sortedEig hWtilde ⟨0, hn⟩) ^ ((1 : ℝ) / (N : ℝ)) := by
        by_contra hlt; push Not at hlt
        have : ((sortedEig hWtilde ⟨0, hn⟩) ^ ((1 : ℝ) / (N : ℝ))) ^ N < α ^ N :=
          pow_lt_pow_left₀ hlt (Real.rpow_nonneg hmu0_pos.le _) (by omega)
        rw [rpow_one_div_pow_nat hmu0_pos.le (by omega)] at this; linarith
      rwa [max_eq_right hαM0, rpow_one_div_pow_two_sub hmu0_pos.le hN] at hstep_max
    have hd0_ub : d ⟨0, hn⟩ ≤ lam0 + Matrix.spectralNorm E := by
      have hinv := scalarRec_mem_Icc_of_gt hN hα hα_lt0 hη₀ hη_step0 k
      have hd0_le_mu : d ⟨0, hn⟩ ≤ sortedEig hWtilde ⟨0, hn⟩ := by
        have hp := pow_le_pow_left₀ (le_trans hα.le hinv.1) hinv.2.2 N
        rwa [rpow_one_div_pow_nat hmu0_pos.le (by omega)] at hp
      have hw0 := (abs_le.mp (weyl_eigenvalue_bound hWhat hE hWtilde ⟨0, hn⟩)).2
      linarith
    have hfrob_ub : Matrix.matrixFrobNorm
        (Matrix.bestRankApprox L Wk - Matrix.bestRankApprox L What) ≤
        2 * Real.sqrt L * lam0 + Real.sqrt L * Matrix.spectralNorm E := by
      have htri : Matrix.matrixFrobNorm
          (Matrix.bestRankApprox L Wk - Matrix.bestRankApprox L What) ≤
          Matrix.matrixFrobNorm (Matrix.bestRankApprox L Wk) +
            Matrix.matrixFrobNorm (Matrix.bestRankApprox L What) := by
        rw [sub_eq_add_neg]
        refine (Matrix.matrixFrobNorm_add_le _ _).trans_eq ?_
        rw [Matrix.matrixFrobNorm_neg]
      have hb1 := (matrixFrobNorm_bestRankApprox_le L Wk).trans
        (mul_le_mul_of_nonneg_left (hWk_spec ▸ hd0_ub) (Real.sqrt_nonneg _))
      have hb2 := (matrixFrobNorm_bestRankApprox_le L What).trans_eq
        (congrArg (Real.sqrt L * ·) hWhat_spec)
      linarith
    have hE_pos : 0 < Matrix.spectralNorm E := by linarith
    have hsqrt_lt : Real.sqrt L < Real.sqrt (2 * (L : ℝ)) :=
      Real.sqrt_lt_sqrt (Nat.cast_nonneg L) (by
        have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
        linarith)
    have hcoeff_lt : 2 * Real.sqrt L * lam0 <
        4 * Real.sqrt (2 * (L : ℝ)) / δs * lam0 * Matrix.spectralNorm E := by
      have h1 : 2 * Real.sqrt L * lam0 = (4 * Real.sqrt L / δs * lam0) * (δs / 2) := by
        calc
          2 * Real.sqrt L * lam0
              = (4 * Real.sqrt L * lam0 / 2) * (δs / δs) := by
                rw [div_self hgap_pos.ne']; ring
          _ = (4 * Real.sqrt L / δs * lam0) * (δs / 2) := by ring
      have h2 : (4 * Real.sqrt L / δs * lam0) * (δs / 2) ≤
          (4 * Real.sqrt L / δs * lam0) * Matrix.spectralNorm E :=
        mul_le_mul_of_nonneg_left hE_lt (by positivity)
      have h3 : 4 * Real.sqrt L / δs * lam0 * Matrix.spectralNorm E <
          4 * Real.sqrt (2 * (L : ℝ)) / δs * lam0 * Matrix.spectralNorm E := by
        have hfactor : 0 < 4 / δs * lam0 * Matrix.spectralNorm E := by positivity
        have hlt := mul_lt_mul_of_pos_right hsqrt_lt hfactor
        linarith [show 4 * Real.sqrt L / δs * lam0 * Matrix.spectralNorm E =
            Real.sqrt L * (4 / δs * lam0 * Matrix.spectralNorm E) by ring,
          show 4 * Real.sqrt (2 * (L : ℝ)) / δs * lam0 * Matrix.spectralNorm E =
            Real.sqrt (2 * (L : ℝ)) * (4 / δs * lam0 * Matrix.spectralNorm E) by ring]
      linarith
    have htail_pos : 0 < ε * Real.sqrt L * (lam0 + Matrix.spectralNorm E) / 4 := by positivity
    linarith

/-- **Low-rank matrix approximation error under additive perturbation** (`main.tex` Theorem 5.3,
`thm:noise-approx`): for `N ≥ 2`, `1 ≤ L < n`, positive spectral gap
`δ_s = spectralGap (sortedEig hWhat) > 0`, `ε ∈ (0, 1)`, `ε' ∈ (0, c_N)`, `α^N < ε' (λ̃_{L+1})_+`,
global step-size bound `η`, and `k ∈ [T̃_0, T̃_1]`, both the effective-rank plateau bound
(`eq:effective-rank-bound`) and
`‖bestRankApprox L W(k) - bestRankApprox L Ŵ‖_F < ((4 √(2L) / δ_s) λ_1 + √L) ‖E‖ +
ε √L (λ_1 + ‖E‖) / 4` hold. -/
theorem thm_noise_approx {N n L : ℕ} (hN : 2 ≤ N) (hL1 : 1 ≤ L) (hLn : L < n)
    {What E : Matrix (Fin n) (Fin n) ℝ}
    (hWhat : What.IsHermitian) (hE : E.IsHermitian) (hWtilde : (What + E).IsHermitian)
    (hnonneg : ∀ i, 0 ≤ sortedEig hWhat i)
    (hgap_pos : 0 < spectralGap (sortedEig hWhat))
    {ε ε' α η : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hε'₀ : 0 < ε') (hε'₁ : ε' < cConst N)
    (hα : 0 < α) (hα_lt : α ^ N < ε' * max (sortedEig hWtilde ⟨L, hLn⟩) 0)
    (hη₀ : 0 < η)
    (hη₁ : η < 1 / ((3 * (N : ℝ) - 2) *
      (max α ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2)))
    {k : ℕ}
    (hk0 : t0ThresholdN N (by omega : 0 < L)
      (fun j : Fin L ↦ max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0) ε α η ≤ (k : ℝ))
    (hk1 : (k : ℝ) ≤ t1ThresholdN N (max (sortedEig hWtilde ⟨L, hLn⟩) 0) ε' α η) :
    let Wk := dmfProdTraj N n α η (What + E) k
    let δs := spectralGap (sortedEig hWhat)
    let lam0 := sortedEig hWhat ⟨0, by omega⟩
    let L' := (Finset.univ.filter
      (fun i : Fin n ↦ α ^ N < ε' * max (sortedEig hWtilde i) 0)).card
    let mu0 := max (sortedEig hWtilde ⟨0, by omega⟩) 0
    let muL := max (sortedEig hWtilde ⟨L, hLn⟩) 0
    let rWtildeL := nuclearEffectiveRank (rankLTrunc (posPart_isHermitian hWtilde) L)
    |nuclearEffectiveRank (rankLTrunc hWhat L) - nuclearEffectiveRank Wk| ≤
        2 * (L : ℝ) * (Matrix.spectralNorm E / lam0) +
          ε * rWtildeL +
          (2 * ((L' : ℝ) - (L : ℝ)) / cConst N) * (muL / mu0) * ε' +
          ((n : ℝ) - (L' : ℝ)) * (2 * α ^ N / (ε' * mu0)) ∧
      Matrix.matrixFrobNorm (Matrix.bestRankApprox L Wk - Matrix.bestRankApprox L What) <
        (4 * Real.sqrt (2 * (L : ℝ)) / δs * lam0 + Real.sqrt L) * Matrix.spectralNorm E +
          ε * Real.sqrt L * (lam0 + Matrix.spectralNorm E) / 4 := by
  have hn : 0 < n := by omega
  have hLn' : L ≤ n := by omega
  have hlam0_pos : 0 < sortedEig hWhat ⟨0, hn⟩ := by
    have hne : (⟨0, hn⟩ : Fin n) ≠ ⟨L, hLn⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hsep := spectralGap_le_abs_sub (lams := sortedEig hWhat) hne
    have hle : sortedEig hWhat ⟨L, hLn⟩ ≤ sortedEig hWhat ⟨0, hn⟩ :=
      sortedEig_antitone hWhat (Fin.le_def.mpr (Nat.zero_le _))
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hsep
    linarith [hnonneg ⟨L, hLn⟩]
  have hmuL_pos : 0 < max (sortedEig hWtilde ⟨L, hLn⟩) 0 :=
    pos_of_mul_pos_right (lt_trans (pow_pos hα N) hα_lt) hε'₀.le
  refine ⟨thm_gd_dp_ib hN hL1 hLn hWhat hE hWtilde hnonneg hlam0_pos hmuL_pos
    hε₀ hε₁ hε'₀ hε'₁ hα hα_lt hη₀ hη₁ hk0 hk1, ?_⟩
  have hcN_lt1 : cConst N < 1 := cConst_lt_one hN
  have hmu_gt : ∀ j : Fin L,
      0 < sortedEig hWtilde (Fin.castLE hLn' j) ∧
        α ^ N < sortedEig hWtilde (Fin.castLE hLn' j) :=
    sortedEig_top_pos_and_gt_alpha_pow hLn hWtilde hε'₀ (lt_trans hε'₁ hcN_lt1) hα hα_lt
  have hk_pos : 1 ≤ k := by
    let lams : Fin L → ℝ := fun j ↦ max (sortedEig hWtilde (Fin.castLE hLn' j)) 0
    have hl0_eq : lams ⟨0, hL1⟩ = sortedEig hWtilde ⟨0, hn⟩ :=
      max_eq_left (hmu_gt ⟨0, hL1⟩).1.le
    have hα_lt0 : α ^ N < lams ⟨0, hL1⟩ := hl0_eq ▸ (hmu_gt ⟨0, hL1⟩).2
    have hη_lt0 : η * (N : ℝ) * cConst N * (lams ⟨0, hL1⟩) ^ (2 - 2 / (N : ℝ)) < 1 := by
      have hlam0_pos' : 0 < lams ⟨0, hL1⟩ := lt_trans (pow_pos hα N) hα_lt0
      have hspec_ge0 : |sortedEig hWtilde ⟨0, hn⟩| ≤ Matrix.spectralNorm (What + E) :=
        spectralNorm_sortedEig_le hWtilde ⟨0, hn⟩
      have hM_le : (lams ⟨0, hL1⟩) ^ ((1 : ℝ) / (N : ℝ)) ≤
          max α ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / (N : ℝ))) := by
        rw [hl0_eq]
        exact le_trans (Real.rpow_le_rpow (hmu_gt ⟨0, hL1⟩).1.le
          (le_trans (le_abs_self _) hspec_ge0) (by positivity)) (le_max_right _ _)
      have hpow_le : (lams ⟨0, hL1⟩) ^ (2 - 2 / (N : ℝ)) ≤
          (max α ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2) := by
        rw [← rpow_one_div_pow_two_sub hlam0_pos'.le hN]
        exact pow_le_pow_left₀ (Real.rpow_nonneg hlam0_pos'.le _) hM_le _
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h3N : (N : ℝ) ≤ 3 * (N : ℝ) - 2 := by linarith
      have h3N2_pos : 0 < 3 * (N : ℝ) - 2 := by linarith
      have hM_pos : 0 < max α ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / (N : ℝ))) :=
        lt_of_lt_of_le hα (le_max_left _ _)
      have hden_pos : 0 < (3 * (N : ℝ) - 2) *
          (max α ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2) :=
        mul_pos h3N2_pos (pow_pos hM_pos _)
      have hη_mul : η * ((3 * (N : ℝ) - 2) *
          (max α ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2)) < 1 :=
        (lt_div_iff₀ hden_pos).mp hη₁
      have hNc_le : (N : ℝ) * cConst N ≤ 3 * (N : ℝ) - 2 := by
        nlinarith [cConst_pos hN, hcN_lt1]
      have hprod_le : (N : ℝ) * cConst N * (lams ⟨0, hL1⟩) ^ (2 - 2 / (N : ℝ)) ≤
          (3 * (N : ℝ) - 2) *
            (max α ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2) :=
        mul_le_mul hNc_le hpow_le (Real.rpow_nonneg hlam0_pos'.le _) (by linarith)
      nlinarith
    have ht0_pos : 0 < t0ThresholdN N hL1 lams ε α η :=
      t0ThresholdN_pos hN hL1 hε₀ hε₁ hα hη₀ hα_lt0 hη_lt0
    have hk_gt : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le ht0_pos hk0
    exact Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hk_gt)
  refine thm_noise_approx_frob hN hL1 hLn hWhat hE hWtilde hnonneg hgap_pos
    hε₀ hε'₀ hε'₁ hα hα_lt hη₀ hη₁ hk_pos fun j ↦ ?_
  let idx := Fin.castLE hLn' j
  obtain ⟨hlami_pos, hα_lti⟩ := hmu_gt j
  let epsj := (sortedEig hWtilde idx) ^ ((1 : ℝ) / (N : ℝ)) / (4 * (N : ℝ)) * ε
  have hepsj_pos : 0 < epsj := by positivity
  have hk_mode : tNId N (sortedEig hWtilde idx) epsj α η ≤ (k : ℝ) := by
    have hmode := t0ThresholdN_mode_le N hL1
      (fun m : Fin L ↦ max (sortedEig hWtilde (Fin.castLE hLn' m)) 0) ε α η j
    rw [max_eq_left hlami_pos.le] at hmode
    exact le_trans hmode hk0
  have hη_mode : η < 1 / ((3 * (N : ℝ) - 2) *
      (max α (|sortedEig hWtilde idx| ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2)) := by
    have hspec_ge : |sortedEig hWtilde idx| ≤ Matrix.spectralNorm (What + E) :=
      spectralNorm_sortedEig_le hWtilde idx
    have hM_le : max α (|sortedEig hWtilde idx| ^ ((1 : ℝ) / (N : ℝ))) ≤
        max α ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / (N : ℝ))) :=
      max_le_max_left α (Real.rpow_le_rpow (abs_nonneg _) hspec_ge (by positivity))
    have hM_nn : 0 ≤ max α (|sortedEig hWtilde idx| ^ ((1 : ℝ) / (N : ℝ))) :=
      le_trans hα.le (le_max_left _ _)
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hpos1 : 0 < (3 * (N : ℝ) - 2) *
        (max α (|sortedEig hWtilde idx| ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2) :=
      mul_pos (by linarith) (pow_pos (lt_of_lt_of_le hα (le_max_left _ _)) _)
    exact lt_of_lt_of_le hη₁ (one_div_le_one_div_of_le hpos1
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM_nn hM_le _) (by linarith)))
  have hlt := scalarRec_pow_close_lt_of_ge_tNId hN hα hepsj_pos hlami_pos hα_lti hη₀ hη_mode
    hk_mode
  have hrhs : epsj * (N : ℝ) * (sortedEig hWtilde idx) ^ (1 - 1 / (N : ℝ)) =
      (ε / 4) * sortedEig hWtilde idx := by
    dsimp only [epsj]
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    have hrpow_add : (sortedEig hWtilde idx) ^ ((1 : ℝ) / (N : ℝ)) *
        (sortedEig hWtilde idx) ^ (1 - 1 / (N : ℝ)) = sortedEig hWtilde idx := by
      rw [← Real.rpow_add hlami_pos]
      ring_nf
      exact Real.rpow_one _
    calc ((sortedEig hWtilde idx) ^ ((1 : ℝ) / (N : ℝ)) / (4 * (N : ℝ)) * ε) * (N : ℝ) *
          (sortedEig hWtilde idx) ^ (1 - 1 / (N : ℝ))
        = (ε * (N : ℝ) / (4 * (N : ℝ))) * ((sortedEig hWtilde idx) ^ ((1 : ℝ) / (N : ℝ)) *
            (sortedEig hWtilde idx) ^ (1 - 1 / (N : ℝ))) := by ring
      _ = (ε / 4) * sortedEig hWtilde idx := by rw [hrpow_add]; field_simp [hN_ne]
  rwa [hrhs] at hlt

/-- Specialization of `thm_noise_approx` to `N = 2` for `k ∈ [T̃_0, T̃_1]`
(`main.tex` Theorem 5.3). -/
theorem thm_noise_approx_two {n L : ℕ} (hL1 : 1 ≤ L) (hLn : L < n)
    {What E : Matrix (Fin n) (Fin n) ℝ}
    (hWhat : What.IsHermitian) (hE : E.IsHermitian) (hWtilde : (What + E).IsHermitian)
    (hnonneg : ∀ i, 0 ≤ sortedEig hWhat i)
    (hgap_pos : 0 < spectralGap (sortedEig hWhat))
    {ε ε' α η : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hε'₀ : 0 < ε') (hε'₁ : ε' < 1 / 3)
    (hα : 0 < α) (hα_lt : α ^ 2 < ε' * max (sortedEig hWtilde ⟨L, hLn⟩) 0)
    (hη₀ : 0 < η) (hη_spec : η < 1 / (4 * max 1 (Matrix.spectralNorm (What + E))))
    {k : ℕ}
    (hk0 : t0Threshold (by omega : 0 < L)
      (fun j : Fin L ↦ max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0) ε α η ≤ (k : ℝ))
    (hk1 : (k : ℝ) ≤ t1Threshold (max (sortedEig hWtilde ⟨L, hLn⟩) 0) ε' α η) :
    let Wk := dmfProdTraj 2 n α η (What + E) k
    let δs := spectralGap (sortedEig hWhat)
    let lam0 := sortedEig hWhat ⟨0, by omega⟩
    let L' := (Finset.univ.filter
      (fun i : Fin n ↦ α ^ 2 < ε' * max (sortedEig hWtilde i) 0)).card
    let mu0 := max (sortedEig hWtilde ⟨0, by omega⟩) 0
    let muL := max (sortedEig hWtilde ⟨L, hLn⟩) 0
    let rWtildeL := nuclearEffectiveRank (rankLTrunc (posPart_isHermitian hWtilde) L)
    |nuclearEffectiveRank (rankLTrunc hWhat L) - nuclearEffectiveRank Wk| ≤
        2 * (L : ℝ) * (Matrix.spectralNorm E / lam0) +
          ε * rWtildeL +
          (2 * ((L' : ℝ) - (L : ℝ)) / cConst 2) * (muL / mu0) * ε' +
          ((n : ℝ) - (L' : ℝ)) * (2 * α ^ 2 / (ε' * mu0)) ∧
      Matrix.matrixFrobNorm (Matrix.bestRankApprox L Wk - Matrix.bestRankApprox L What) <
        (4 * Real.sqrt (2 * (L : ℝ)) / δs * lam0 + Real.sqrt L) * Matrix.spectralNorm E +
          ε * Real.sqrt L * (lam0 + Matrix.spectralNorm E) / 4 := by
  have hn : 0 < n := by omega
  have hLn' : L ≤ n := by omega
  have hlam0_pos : 0 < sortedEig hWhat ⟨0, hn⟩ := by
    have hne : (⟨0, hn⟩ : Fin n) ≠ ⟨L, hLn⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hsep := spectralGap_le_abs_sub (lams := sortedEig hWhat) hne
    have hle : sortedEig hWhat ⟨L, hLn⟩ ≤ sortedEig hWhat ⟨0, hn⟩ :=
      sortedEig_antitone hWhat (Fin.le_def.mpr (Nat.zero_le _))
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hsep
    linarith [hnonneg ⟨L, hLn⟩]
  have hWtilde_anti : Antitone (sortedEig hWtilde) := sortedEig_antitone hWtilde
  have hc2 : cConst 2 = 1 / 3 := by rw [cConst_def]; norm_num
  have hmuL_pos : 0 < max (sortedEig hWtilde ⟨L, hLn⟩) 0 :=
    pos_of_mul_pos_right (lt_trans (sq_pos_of_pos hα) hα_lt) hε'₀.le
  refine ⟨thm_gd_dp_ib_two hL1 hLn hWhat hE hWtilde hnonneg hlam0_pos hmuL_pos
    hε₀ hε₁ hε'₀ hε'₁ hα hα_lt hη₀ hη_spec hk0 hk1, ?_⟩
  have hspec_ge :
      ∀ i : Fin n, |sortedEig hWtilde i| ≤ Matrix.spectralNorm (What + E) :=
    spectralNorm_sortedEig_le hWtilde
  have h4η_spec : 4 * η * max 1 (Matrix.spectralNorm (What + E)) < 1 := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * max 1 (Matrix.spectralNorm (What + E)))).mp
      hη_spec
    linarith
  have hη₁ : η < 1 / ((3 * (2 : ℝ) - 2) *
      (max α ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / (2 : ℝ)))) ^ (2 * 2 - 2)) := by
    have hsq : (max α ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / (2 : ℝ)))) ^ 2 ≤
        max 1 (Matrix.spectralNorm (What + E)) := by
      rcases le_total α ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / (2 : ℝ))) with hle | hge
      · rw [max_eq_right hle]
        have hr := rpow_one_div_pow_nat (Matrix.spectralNorm_nonneg (What + E)) (by omega : 1 ≤ 2)
        push_cast at hr
        rw [hr]
        exact le_max_right _ _
      · rw [max_eq_left hge]
        have hα_le : α ^ 2 ≤ Matrix.spectralNorm (What + E) := by
          have hmuL_le : max (sortedEig hWtilde ⟨L, hLn⟩) 0 ≤ Matrix.spectralNorm (What + E) :=
            max_le (le_trans (le_abs_self _) (hspec_ge ⟨L, hLn⟩)) (Matrix.spectralNorm_nonneg _)
          nlinarith
        exact le_trans hα_le (le_max_right _ _)
    have hpos : 0 < (3 * (2 : ℝ) - 2) *
        (max α ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / (2 : ℝ)))) ^ (2 * 2 - 2) := by
      norm_num; positivity
    have hmul : η * ((3 * (2 : ℝ) - 2) *
        (max α ((Matrix.spectralNorm (What + E)) ^ ((1 : ℝ) / (2 : ℝ)))) ^ (2 * 2 - 2)) < 1 := by
      norm_num; nlinarith
    exact (lt_div_iff₀ hpos).mpr hmul
  have hmu_mode : ∀ j : Fin L,
      0 < sortedEig hWtilde (Fin.castLE hLn' j) ∧
        α ^ 2 < sortedEig hWtilde (Fin.castLE hLn' j) ∧
        η < 1 / (4 * sortedEig hWtilde (Fin.castLE hLn' j)) := fun j ↦ by
    obtain ⟨hlami_pos, hα_lti⟩ := sortedEig_top_pos_and_gt_alpha_pow hLn hWtilde hε'₀
      (by linarith) hα hα_lt j
    have hη_lti : η < 1 / (4 * sortedEig hWtilde (Fin.castLE hLn' j)) := by
      have hle_spec : sortedEig hWtilde (Fin.castLE hLn' j) ≤
          max 1 (Matrix.spectralNorm (What + E)) :=
        le_trans (le_abs_self _) (le_trans (hspec_ge _) (le_max_right _ _))
      exact (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
    exact ⟨hlami_pos, hα_lti, hη_lti⟩
  have hk_pos : 1 ≤ k := by
    obtain ⟨hlam0_pos', hα_lt0, hη_lt0⟩ := hmu_mode ⟨0, hL1⟩
    let lam0' := sortedEig hWtilde ⟨0, hn⟩
    have hlam0'_pos : 0 < lam0' := hlam0_pos'
    have hα3 : 3 * α ^ 2 < lam0' := by
      have h0L : max (sortedEig hWtilde ⟨L, hLn⟩) 0 ≤ lam0' :=
        max_le (hWtilde_anti (Fin.le_def.mpr (Nat.zero_le _))) hlam0'_pos.le
      nlinarith
    have hA_pos : 0 < 1 / (2 * η * lam0') * (Real.log (lam0' / α ^ 2 - 1) - Real.log 2) := by
      have hgt2 : 2 < lam0' / α ^ 2 - 1 := by
        rw [lt_sub_iff_add_lt, lt_div_iff₀ (sq_pos_of_pos hα)]; linarith
      have hden : 0 < 1 / (2 * η * lam0') := div_pos one_pos (by positivity)
      exact mul_pos hden (sub_pos.mpr (Real.log_lt_log zero_lt_two hgt2))
    have hB_pos : 0 < (⌈Real.sqrt (lam0' / 3) * (1 / α)⌉ : ℝ) := by
      have harg : 0 < Real.sqrt (lam0' / 3) * (1 / α) :=
        mul_pos (Real.sqrt_pos.mpr (by linarith)) (one_div_pos.mpr hα)
      exact Int.cast_pos.mpr (Int.ceil_pos.mpr harg)
    have hC_nn : 0 ≤ (Real.log (Real.sqrt lam0' / (Real.sqrt lam0' / 8 * ε)) -
        |Real.log (1 - Real.sqrt (1 / 3))|) / |Real.log (1 - 2 * η * lam0' / 3)| := by
      have hsq_ne : Real.sqrt lam0' ≠ 0 := (Real.sqrt_pos.mpr hlam0'_pos).ne'
      have hnum_eq : Real.log (Real.sqrt lam0' / (Real.sqrt lam0' / 8 * ε)) -
          |Real.log (1 - Real.sqrt (1 / 3))| = kEps ε := by
        rw [kEps_def, show Real.sqrt lam0' / (Real.sqrt lam0' / 8 * ε) = 8 / ε by
          field_simp [hsq_ne, hε₀.ne']]
      rw [hnum_eq]
      exact div_nonneg (kEps_pos ⟨hε₀, hε₁⟩).le (abs_nonneg _)
    have ht0_ge : t2Id lam0' (Real.sqrt lam0' / 8 * ε) α η ≤ (k : ℝ) := by
      have hle_sup : t2Id (max lam0' 0) (Real.sqrt (max lam0' 0) / 8 * ε) α η ≤
          t0Threshold hL1
            (fun m : Fin L ↦ max (sortedEig hWtilde (Fin.castLE hLn' m)) 0) ε α η := by
        rw [t0Threshold_def]
        exact le_trans (Finset.le_sup'
          (fun m : Fin L ↦ t2Id (max (sortedEig hWtilde (Fin.castLE hLn' m)) 0)
            (Real.sqrt (max (sortedEig hWtilde (Fin.castLE hLn' m)) 0) / 8 * ε) α η)
          (Finset.mem_univ ⟨0, hL1⟩)) (le_max_right _ _)
      rw [max_eq_left hlam0'_pos.le] at hle_sup
      exact le_trans hle_sup hk0
    have ht2_pos : 0 < t2Id lam0' (Real.sqrt lam0' / 8 * ε) α η := by
      rw [t2Id_def]; linarith
    have hk_gt : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le ht2_pos ht0_ge
    exact Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hk_gt)
  refine thm_noise_approx_frob le_rfl hL1 hLn hWhat hE hWtilde hnonneg
    hgap_pos hε₀ hε'₀ (by rwa [hc2]) hα hα_lt hη₀ hη₁ hk_pos fun j ↦ ?_
  let idx := Fin.castLE hLn' j
  obtain ⟨hlami_pos, hα_lti, hη_lti⟩ := hmu_mode j
  have hmui_eq : max (sortedEig hWtilde idx) 0 = sortedEig hWtilde idx :=
    max_eq_left hlami_pos.le
  have hk_le_sup : t2Id (sortedEig hWtilde idx)
      (Real.sqrt (sortedEig hWtilde idx) / 8 * ε) α η ≤ (k : ℝ) := by
    have hle_sup : t2Id (max (sortedEig hWtilde idx) 0)
        (Real.sqrt (max (sortedEig hWtilde idx) 0) / 8 * ε) α η ≤
        t0Threshold hL1
          (fun m : Fin L ↦ max (sortedEig hWtilde (Fin.castLE hLn' m)) 0) ε α η := by
      rw [t0Threshold_def]
      exact le_trans (Finset.le_sup'
        (fun m : Fin L ↦ t2Id (max (sortedEig hWtilde (Fin.castLE hLn' m)) 0)
          (Real.sqrt (max (sortedEig hWtilde (Fin.castLE hLn' m)) 0) / 8 * ε) α η)
        (Finset.mem_univ j)) (le_max_right _ _)
    rw [hmui_eq] at hle_sup
    exact le_trans hle_sup hk0
  have hb := ((t2Id_mode_bounds hα hα_lti hε₀ hε₁ hε'₀ hε'₁ hη₀ hη_lti).1 k hk_le_sup).1
  have hη_bound : η < 1 / ((2 : ℕ) * (sortedEig hWtilde idx) ^ (2 - 2 / ((2 : ℕ) : ℝ))) := by
    have hpow : (sortedEig hWtilde idx) ^ (2 - 2 / ((2 : ℕ) : ℝ)) = sortedEig hWtilde idx := by
      norm_num
    rw [hpow]; push_cast
    exact lt_of_lt_of_le hη_lti (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hlt_sr := scalarRec_lt_of_gt le_rfl hα hα_lti hη₀ hη_bound k
  set d := scalarRec 2 α η (sortedEig hWtilde idx) k
  set Mj := Real.sqrt (sortedEig hWtilde idx)
  have hd_pos : 0 < d := lt_of_lt_of_le hα hlt_sr.1
  have hd_lt_Mj : d < Mj := by
    have h2 := hlt_sr.2.2
    have hrpow : (sortedEig hWtilde idx) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) = Mj := by
      dsimp only [Mj]; push_cast; rw [← Real.sqrt_eq_rpow]
    rwa [hrpow] at h2
  have hMj2 : Mj ^ 2 = sortedEig hWtilde idx := Real.sq_sqrt hlami_pos.le
  have hdiff_eq : |d ^ 2 - sortedEig hWtilde idx| = (Mj - d) * (Mj + d) := by
    rw [← hMj2, show d ^ 2 - Mj ^ 2 = -(Mj - d) * (Mj + d) by ring, abs_mul, abs_neg,
      abs_of_pos (sub_pos.mpr hd_lt_Mj), abs_of_pos (by positivity)]
  have hMj_d_le : Mj - d ≤ Mj / 8 * ε := by
    rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hd_lt_Mj)] at hb
  have hMj_d_pos : 0 < Mj - d := sub_pos.mpr hd_lt_Mj
  rw [hdiff_eq]
  calc (Mj - d) * (Mj + d)
      < (Mj - d) * (2 * Mj) := mul_lt_mul_of_pos_left (by linarith) hMj_d_pos
    _ ≤ (Mj / 8 * ε) * (2 * Mj) := mul_le_mul_of_nonneg_right hMj_d_le (by positivity)
    _ = (ε / 4) * Mj ^ 2 := by ring
    _ = (ε / 4) * sortedEig hWtilde idx := by rw [hMj2]

end Papers.arxiv_2605_28613
