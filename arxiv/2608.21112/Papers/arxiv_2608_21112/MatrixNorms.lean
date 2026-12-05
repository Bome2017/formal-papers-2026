module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Friedland, Assaf Naor, Pierre Youssef,
   "On the Banach--Mazur radius of $\ell_\infty^n$", arXiv:2608.21112,
   https://arxiv.org/abs/2608.21112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21112.Defs

/-!
# Matrix Norms, Quadratic Forms, and the $\gamma_{\mathbf{X}}$ Bound

This module develops basic matrix and operator-norm identities needed throughout the formalization
of Friedland, Naor, and Youssef (`arXiv:2608.21112`), including:

* rank-one outer product identities (`Matrix.vecMulVec`),
* quadratic-form characterizations and continuity of `invSqrtOpNorm`,
* the equivalence of the two formulations of $\gamma_{\mathbf{X}}$ in equation (1)
  (`ogParam_eq_sInf_subset`),
* the Banach–Mazur upper bound $d_{\mathrm{BM}}(\ell_1^n, \mathbf{X}) \le \gamma_{\mathbf{X}}
  \sqrt{n}$ from equation (2) (`banachMazurDist_piLp_one_le_ogParam_mul_sqrt`).
-/

public section

open scoped BigOperators RealInnerProductSpace Matrix
open Set Filter Topology

namespace Papers.arxiv_2608_21112

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

section RankOneMatrix

/-- Every Gram product $T T^\top$ decomposes as the sum of outer products of the columns of $T$:
$T T^\top = \sum_{i=1}^n (T e_i) \otimes (T e_i)$. -/
theorem mul_transpose_eq_sum_vecMulVec_col (T : Matrix (Fin n) (Fin n) ℝ) :
    T * Tᵀ = ∑ i : Fin n, Matrix.vecMulVec (T.col i) (T.col i) := by
  ext a b
  simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Matrix.col_apply,
    Matrix.sum_apply]

/-- Quadratic form of a rank-one outer product:
$v^\top (x \otimes x) v = \langle x, v \rangle^2$. -/
theorem dotProduct_vecMulVec_mulVec (x v : Fin n → ℝ) :
    v ⬝ᵥ Matrix.vecMulVec x x *ᵥ v = (x ⬝ᵥ v) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
  calc ∑ i : Fin n, v i * ∑ j : Fin n, x i * x j * v j
      = ∑ i : Fin n, ∑ j : Fin n, (x i * v i) * (x j * v j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ i : Fin n, x i * v i) * (∑ j : Fin n, x j * v j) :=
          (Finset.sum_mul_sum _ _ _ _).symm

/-- Every rank-one matrix $x \otimes x$ is positive semidefinite. -/
theorem posSemidef_vecMulVec_self (x : Fin n → ℝ) : (Matrix.vecMulVec x x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · simp only [star_trivial]
    rw [dotProduct_vecMulVec_mulVec]
    exact sq_nonneg _

/-- Action of a rank-one outer product on a vector:
$(x \otimes x) v = \langle x, v \rangle x$. -/
theorem vecMulVec_mulVec (x v : Fin n → ℝ) :
    Matrix.vecMulVec x x *ᵥ v = (x ⬝ᵥ v) • x := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑ j : Fin n, x i * x j * v j
      = ∑ j : Fin n, (x j * v j) * x i := Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ j : Fin n, x j * v j) * x i := (Finset.sum_mul _ _ _).symm

/-- Trace of a matrix times a rank-one outer product:
$\mathrm{tr}(A (x \otimes x)) = \langle x, A x \rangle$. -/
theorem trace_mul_vecMulVec (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    (A * Matrix.vecMulVec x x).trace = x ⬝ᵥ A *ᵥ x := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec]
  calc ∑ i : Fin n, ∑ j : Fin n, A i j * (x j * x i)
      = ∑ i : Fin n, x i * ∑ j : Fin n, A i j * x j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- A positive semidefinite real matrix is positive definite if and only if its determinant is
nonzero. -/
theorem posDef_iff_det_ne_zero_of_posSemidef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    A.PosDef ↔ A.det ≠ 0 := by
  constructor
  · intro hPD
    exact hPD.det_pos.ne'
  · intro hdet
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hA.isHermitian, fun x hx ↦ ?_⟩
    have hnn : 0 ≤ star x ⬝ᵥ A *ᵥ x :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.1 hA).2 x
    refine lt_of_le_of_ne hnn fun heq ↦ hx ?_
    have hzero : A *ᵥ x = 0 := hA.dotProduct_mulVec_zero_iff.1 heq.symm
    have h1 := congr_arg (fun v ↦ A⁻¹ *ᵥ v) hzero
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1

/-- Inner product of a matrix action on Euclidean space equals the real dot product. -/
private theorem inner_toEuclideanCLM_eq_dotProduct (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) :
    ⟪WithLp.toLp 2 x, Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 y)⟫ = x ⬝ᵥ A *ᵥ y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.toEuclideanCLM_apply_apply]
  simp [mul_comm]

/-- Quadratic form of the inverse of a positive definite matrix:
$\|A^{-1/2} x\|_2^2 = \langle x, A^{-1} x \rangle$. -/
theorem norm_sq_toEuclideanCLM_invSqrt {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (x : Fin n → ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) hA.invSqrt (WithLp.toLp 2 x)‖ ^ 2 = x ⬝ᵥ A⁻¹ *ᵥ x := by
  have hinner : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) hA.invSqrt (WithLp.toLp 2 x)‖ ^ 2 =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) hA.invSqrt (WithLp.toLp 2 x),
       Matrix.toEuclideanCLM (𝕜 := ℝ) hA.invSqrt (WithLp.toLp 2 x)⟫ :=
    (real_inner_self_eq_norm_sq _).symm
  rw [hinner]
  have hadj : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) hA.invSqrt (WithLp.toLp 2 x),
      Matrix.toEuclideanCLM (𝕜 := ℝ) hA.invSqrt (WithLp.toLp 2 x)⟫ =
      ⟪WithLp.toLp 2 x,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (hA.invSqrtᴴ * hA.invSqrt) (WithLp.toLp 2 x)⟫ := by
    simpa [Matrix.toEuclideanCLM_apply] using
      (Matrix.inner_toEuclideanLin_toEuclideanLin hA.invSqrt (1 : Matrix (Fin n) (Fin n) ℝ)
        (WithLp.toLp 2 x))
  rw [hadj]
  have hsymm : hA.invSqrtᴴ = hA.invSqrt := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isSymm_invSqrt.eq
  rw [hsymm, hA.invSqrt_mul_invSqrt, inner_toEuclideanCLM_eq_dotProduct]

/-- For an invertible matrix $M$, $\|M^{-1} x\|_2^2 = \langle x, (M M^\top)^{-1} x \rangle$. -/
theorem norm_sq_toEuclideanCLM_inv_eq_dotProduct_mul_transpose_inv
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (x : Fin n → ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
        (WithLp.toLp 2 x)‖ ^ 2 =
      x ⬝ᵥ (((M : Matrix (Fin n) (Fin n) ℝ) * (M : Matrix (Fin n) (Fin n) ℝ)ᵀ)⁻¹ *ᵥ x) := by
  let A : Matrix (Fin n) (Fin n) ℝ := (M : Matrix (Fin n) (Fin n) ℝ)
  let B : Matrix (Fin n) (Fin n) ℝ :=
    ((M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
  have hAB : A * B = 1 := by
    change ((M * M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1
    simp
  have hBA : B * A = 1 := by
    change ((M⁻¹ * M : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1
    simp
  have hinner : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B (WithLp.toLp 2 x)‖ ^ 2 =
      ⟪WithLp.toLp 2 x, Matrix.toEuclideanCLM (𝕜 := ℝ) (Bᴴ * B) (WithLp.toLp 2 x)⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    simpa [Matrix.toEuclideanCLM_apply] using
      (Matrix.inner_toEuclideanLin_toEuclideanLin B (1 : Matrix (Fin n) (Fin n) ℝ)
        (WithLp.toLp 2 x))
  have hinv : Bᴴ * B = (A * Aᵀ)⁻¹ := by
    have hBT : Bᴴ = Bᵀ := Matrix.conjTranspose_eq_transpose_of_trivial B
    rw [hBT]
    have hmul : (A * Aᵀ) * (Bᵀ * B) = 1 := by
      calc (A * Aᵀ) * (Bᵀ * B) = A * (Aᵀ * Bᵀ) * B := by simp [Matrix.mul_assoc]
        _ = A * (B * A)ᵀ * B := by rw [Matrix.transpose_mul]
        _ = A * 1 * B := by rw [hBA, Matrix.transpose_one]
        _ = 1 := by rw [Matrix.mul_one, hAB]
    exact (Matrix.inv_eq_right_inv hmul).symm
  change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B (WithLp.toLp 2 x)‖ ^ 2 = x ⬝ᵥ (A * Aᵀ)⁻¹ *ᵥ x
  rw [hinner, hinv, inner_toEuclideanCLM_eq_dotProduct]

end RankOneMatrix

section OpNormBridge

/-- Operator norm bound characterization on `coordUnitBall e`:
$\|A\|_{\mathbf{X} \to \ell_2^n} \le c$ iff $\|A x\|_2 \le c$ for all $x \in B_{\mathbf{X}}$. -/
theorem opNormToL2_le_iff (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    (A : Matrix (Fin n) (Fin n) ℝ) {c : ℝ} (hc : 0 ≤ c) :
    opNormToL2 e A ≤ c ↔
      ∀ x ∈ coordUnitBall e, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 x)‖ ≤ c := by
  rw [opNormToL2_def]
  constructor
  · intro hle x hx
    have hx' : ‖e (WithLp.toLp 2 x)‖ ≤ 1 := (mem_coordUnitBall_iff e x).1 hx
    have h1 := ContinuousLinearMap.le_opNorm
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).comp e.symm.toContinuousLinearMap)
      (e (WithLp.toLp 2 x))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] at h1
    exact h1.trans ((mul_le_of_le_one_right (norm_nonneg _) hx').trans hle)
  · intro hball
    refine ContinuousLinearMap.opNorm_le_bound _ hc fun y ↦ ?_
    by_cases hy : y = 0
    · simp [hy]
    · have hypos : 0 < ‖y‖ := norm_pos_iff.2 hy
      let x : Fin n → ℝ := WithLp.ofLp (e.symm (‖y‖⁻¹ • y))
      have hx : x ∈ coordUnitBall e := by
        rw [mem_coordUnitBall_iff]
        have hEq : WithLp.toLp 2 x = e.symm (‖y‖⁻¹ • y) := rfl
        rw [hEq, e.apply_symm_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hypos),
          inv_mul_cancel₀ hypos.ne']
      have hbd := hball x hx
      have hEq : WithLp.toLp 2 x = ‖y‖⁻¹ • e.symm y := by
        change e.symm (‖y‖⁻¹ • y) = ‖y‖⁻¹ • e.symm y
        exact map_smul e.symm ‖y‖⁻¹ y
      rw [hEq, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hypos)] at hbd
      have hmul := mul_le_mul_of_nonneg_right hbd hypos.le
      rw [inv_mul_eq_div, div_mul_cancel₀ _ hypos.ne'] at hmul
      simpa using hmul

/-- Pointwise bound for `opNormToL2`. -/
theorem norm_toEuclideanCLM_le_opNormToL2_mul (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 x)‖ ≤
      opNormToL2 e A * ‖e (WithLp.toLp 2 x)‖ := by
  have h1 := ContinuousLinearMap.le_opNorm
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).comp e.symm.toContinuousLinearMap)
    (e (WithLp.toLp 2 x))
  simpa [opNormToL2_def] using h1

/-- Quadratic form bound characterization for `invSqrtOpNorm`:
$\|A^{-1/2}\|_{\mathbf{X} \to \ell_2^n}^2 \le c$ iff
$\langle x, A^{-1} x \rangle \le c$ for all $x \in B_{\mathbf{X}}$. -/
theorem invSqrtOpNorm_sq_le_iff (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 ≤ c) :
    invSqrtOpNorm e hA ^ 2 ≤ c ↔ ∀ x ∈ coordUnitBall e, x ⬝ᵥ A⁻¹ *ᵥ x ≤ c := by
  have hsqrt : invSqrtOpNorm e hA ^ 2 ≤ c ↔ invSqrtOpNorm e hA ≤ Real.sqrt c := by
    constructor
    · intro h
      calc invSqrtOpNorm e hA = Real.sqrt (invSqrtOpNorm e hA ^ 2) :=
            (Real.sqrt_sq (invSqrtOpNorm_nonneg e hA)).symm
        _ ≤ Real.sqrt c := Real.sqrt_le_sqrt h
    · intro h
      calc invSqrtOpNorm e hA ^ 2 ≤ (Real.sqrt c) ^ 2 :=
            sq_le_sq' (by linarith [invSqrtOpNorm_nonneg e hA, Real.sqrt_nonneg c]) h
        _ = c := Real.sq_sqrt hc
  rw [hsqrt, invSqrtOpNorm_def, opNormToL2_le_iff e hA.invSqrt (Real.sqrt_nonneg c)]
  refine forall₂_congr fun x _ ↦ ?_
  rw [← norm_sq_toEuclideanCLM_invSqrt hA x]
  constructor
  · intro h
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) hA.invSqrt (WithLp.toLp 2 x)‖ ^ 2
        ≤ (Real.sqrt c) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) hA.invSqrt
            (WithLp.toLp 2 x)), Real.sqrt_nonneg c]) h
      _ = c := Real.sq_sqrt hc
  · intro h
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) hA.invSqrt (WithLp.toLp 2 x)‖
        = Real.sqrt (‖Matrix.toEuclideanCLM (𝕜 := ℝ) hA.invSqrt (WithLp.toLp 2 x)‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt c := Real.sqrt_le_sqrt h

/-- For every $x \in B_{\mathbf{X}}$, $\langle x, A^{-1} x \rangle \le
\|A^{-1/2}\|_{\mathbf{X} \to \ell_2^n}^2$. -/
theorem dotProduct_inv_le_invSqrtOpNorm_sq (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {x : Fin n → ℝ} (hx : x ∈ coordUnitBall e) :
    x ⬝ᵥ A⁻¹ *ᵥ x ≤ invSqrtOpNorm e hA ^ 2 :=
  (invSqrtOpNorm_sq_le_iff e hA (sq_nonneg _)).1 le_rfl x hx

/-- For every $x \in \mathbb{R}^n$,
$\|A^{-1/2} x\|_2^2 = \langle x, A^{-1} x \rangle \le
\|A^{-1/2}\|_{\mathbf{X} \to \ell_2^n}^2 \|x\|_{\mathbf{X}}^2$. -/
theorem dotProduct_inv_le_invSqrtOpNorm_sq_mul (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (x : Fin n → ℝ) :
    x ⬝ᵥ A⁻¹ *ᵥ x ≤ invSqrtOpNorm e hA ^ 2 * ‖e (WithLp.toLp 2 x)‖ ^ 2 := by
  rw [← norm_sq_toEuclideanCLM_invSqrt hA x, ← mul_pow, invSqrtOpNorm_def]
  have h := norm_toEuclideanCLM_le_opNormToL2_mul e hA.invSqrt x
  exact sq_le_sq'
    (by linarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) hA.invSqrt (WithLp.toLp 2 x)),
      mul_nonneg (opNormToL2_nonneg e hA.invSqrt) (norm_nonneg (e (WithLp.toLp 2 x)))]) h

/-- If $n > 0$ and $A$ is positive definite, then $\|A^{-1/2}\|_{\mathbf{X} \to \ell_2^n} > 0$. -/
theorem invSqrtOpNorm_pos (hn : 0 < n) (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    0 < invSqrtOpNorm e hA := by
  refine lt_of_le_of_ne (invSqrtOpNorm_nonneg e hA) fun hzero ↦ ?_
  let i0 : Fin n := ⟨0, hn⟩
  let v : Fin n → ℝ := Pi.single i0 (1 : ℝ)
  have hv : v ≠ 0 := by
    intro hv0
    have := congr_fun hv0 i0
    simp [v] at this
  have hpos : 0 < v ⬝ᵥ A⁻¹ *ᵥ v := by
    simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.1 hA.inv).2 hv
  have hle := dotProduct_inv_le_invSqrtOpNorm_sq_mul e hA v
  rw [← hzero] at hle
  simp at hle
  linarith

/-- If $A^{-1} \preceq B^{-1}$, then $\|A^{-1/2}\|_{\mathbf{X} \to \ell_2^n} \le
\|B^{-1/2}\|_{\mathbf{X} \to \ell_2^n}$. -/
theorem invSqrtOpNorm_le_of_dotProduct_inv_le (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (h : ∀ x : Fin n → ℝ, x ⬝ᵥ A⁻¹ *ᵥ x ≤ x ⬝ᵥ B⁻¹ *ᵥ x) :
    invSqrtOpNorm e hA ≤ invSqrtOpNorm e hB := by
  have hsq : invSqrtOpNorm e hA ^ 2 ≤ invSqrtOpNorm e hB ^ 2 := by
    rw [invSqrtOpNorm_sq_le_iff e hA (sq_nonneg _)]
    intro x hx
    exact (h x).trans (dotProduct_inv_le_invSqrtOpNorm_sq e hB hx)
  calc invSqrtOpNorm e hA = Real.sqrt (invSqrtOpNorm e hA ^ 2) :=
        (Real.sqrt_sq (invSqrtOpNorm_nonneg e hA)).symm
    _ ≤ Real.sqrt (invSqrtOpNorm e hB ^ 2) := Real.sqrt_le_sqrt hsq
    _ = invSqrtOpNorm e hB := Real.sqrt_sq (invSqrtOpNorm_nonneg e hB)

/-- For an invertible matrix $M \in \mathrm{GL}_n(\mathbb{R})$,
$\|M^{-1}\|_{\mathbf{X} \to \ell_2^n} = \|(M M^\top)^{-1/2}\|_{\mathbf{X} \to \ell_2^n}$. -/
theorem opNormToL2_inv_eq_invSqrtOpNorm (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (hMM : ((M : Matrix (Fin n) (Fin n) ℝ) * (M : Matrix (Fin n) (Fin n) ℝ)ᵀ).PosDef) :
    opNormToL2 e ((M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      invSqrtOpNorm e hMM := by
  have heq : ∀ x : Fin n → ℝ,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
          ((M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
          (WithLp.toLp 2 x)‖ =
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) hMM.invSqrt (WithLp.toLp 2 x)‖ := by
    intro x
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
        (WithLp.toLp 2 x)‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) hMM.invSqrt (WithLp.toLp 2 x)‖ ^ 2 := by
      rw [norm_sq_toEuclideanCLM_inv_eq_dotProduct_mul_transpose_inv M x,
        norm_sq_toEuclideanCLM_invSqrt hMM x]
    calc _ = Real.sqrt (_ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (_ ^ 2) := by rw [hsq]
      _ = _ := Real.sqrt_sq (norm_nonneg _)
  refine le_antisymm ?_ ?_
  · rw [opNormToL2_le_iff e _ (invSqrtOpNorm_nonneg e hMM)]
    intro x hx
    rw [heq x]
    exact (opNormToL2_le_iff e hMM.invSqrt (invSqrtOpNorm_nonneg e hMM)).1
      (le_of_eq (invSqrtOpNorm_def e hMM).symm) x hx
  · rw [invSqrtOpNorm_def, opNormToL2_le_iff e _ (opNormToL2_nonneg e _)]
    intro x hx
    rw [← heq x]
    exact (opNormToL2_le_iff e _ (opNormToL2_nonneg e _)).1 le_rfl x hx

/-- Every $M \in \mathrm{GL}_n(\mathbb{R})$ has $M M^\top$ positive definite. -/
theorem posDef_mul_transpose_of_gl (M : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    ((M : Matrix (Fin n) (Fin n) ℝ) * (M : Matrix (Fin n) (Fin n) ℝ)ᵀ).PosDef := by
  have hpsd : ((M : Matrix (Fin n) (Fin n) ℝ) * (M : Matrix (Fin n) (Fin n) ℝ)ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (M : Matrix (Fin n) (Fin n) ℝ)
  rw [posDef_iff_det_ne_zero_of_posSemidef hpsd, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero M.det_ne_zero M.det_ne_zero

/-- Continuity of matrix inversion at a matrix with nonzero determinant. -/
private theorem tendsto_matrix_inv {ι : Type*} {l : Filter ι}
    {A : ι → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
    (hdet : A₀.det ≠ 0) (hlim : Tendsto A l (𝓝 A₀)) :
    Tendsto (fun k ↦ (A k)⁻¹) l (𝓝 A₀⁻¹) := by
  have hdet_lim : Tendsto (fun k ↦ (A k).det) l (𝓝 A₀.det) :=
    (continuous_id.matrix_det.tendsto A₀).comp hlim
  have hinv_det : Tendsto (fun k ↦ (A k).det⁻¹) l (𝓝 A₀.det⁻¹) :=
    hdet_lim.inv₀ hdet
  have hadj_lim : Tendsto (fun k ↦ (A k).adjugate) l (𝓝 A₀.adjugate) :=
    (continuous_id.matrix_adjugate.tendsto A₀).comp hlim
  have hsmul : Tendsto (fun k ↦ (A k).det⁻¹ • (A k).adjugate) l (𝓝 (A₀.det⁻¹ • A₀.adjugate)) :=
    hinv_det.smul hadj_lim
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv'] using hsmul

/-- Continuity of `invSqrtOpNorm` along convergent sequences of positive definite matrices. -/
theorem tendsto_invSqrtOpNorm_of_tendsto {ι : Type*} {l : Filter ι}
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    {A : ι → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ k, (A k).PosDef) (hA₀ : A₀.PosDef) (hlim : Tendsto A l (𝓝 A₀)) :
    Tendsto (fun k ↦ invSqrtOpNorm e (hA k)) l (𝓝 (invSqrtOpNorm e hA₀)) := by
  have hinv_lim : Tendsto (fun k ↦ (A k)⁻¹) l (𝓝 A₀⁻¹) :=
    tendsto_matrix_inv hA₀.det_pos.ne' hlim
  have hB : ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ coordUnitBall e, ‖WithLp.toLp 2 x‖ ≤ R := by
    refine ⟨‖(e.symm : X →L[ℝ] EuclideanSpace ℝ (Fin n))‖, norm_nonneg _, fun x hx ↦ ?_⟩
    have hx' : ‖e (WithLp.toLp 2 x)‖ ≤ 1 := (mem_coordUnitBall_iff e x).1 hx
    have h1 := ContinuousLinearMap.le_opNorm (e.symm : X →L[ℝ] EuclideanSpace ℝ (Fin n))
      (e (WithLp.toLp 2 x))
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h1
    exact h1.trans (mul_le_of_le_one_right (norm_nonneg _) hx')
  obtain ⟨R, hR0, hR⟩ := hB
  have hsq_lim : Tendsto (fun k ↦ invSqrtOpNorm e (hA k) ^ 2) l (𝓝 (invSqrtOpNorm e hA₀ ^ 2)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let C : ℝ := (n : ℝ) * (n : ℝ) * R ^ 2 + 1
    have hCpos : 0 < C := by positivity
    have hentry : ∀ i j : Fin n, Tendsto (fun k ↦ (A k)⁻¹ i j) l (𝓝 (A₀⁻¹ i j)) := by
      intro i j
      exact ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp hinv_lim
    have hev : ∀ᶠ k in l, ∀ i j : Fin n, |(A k)⁻¹ i j - A₀⁻¹ i j| < ε / (2 * C) := by
      have hfin : ∀ i j : Fin n, ∀ᶠ k in l, |(A k)⁻¹ i j - A₀⁻¹ i j| < ε / (2 * C) := by
        intro i j
        have h := Metric.tendsto_nhds.1 (hentry i j) (ε / (2 * C)) (by positivity)
        filter_upwards [h] with k hk
        simpa [Real.dist_eq] using hk
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      exact fun j ↦ hfin i j
    filter_upwards [hev] with k hk
    have hdiff : ∀ x ∈ coordUnitBall e,
        |x ⬝ᵥ (A k)⁻¹ *ᵥ x - x ⬝ᵥ A₀⁻¹ *ᵥ x| ≤ ε / 2 := by
      intro x hx
      have hcoord : ∀ i : Fin n, |x i| ≤ R := fun i ↦ by
        have h1 : |x i| ≤ ‖WithLp.toLp 2 x‖ := PiLp.norm_apply_le (WithLp.toLp 2 x) i
        exact h1.trans (hR x hx)
      have hsub : x ⬝ᵥ (A k)⁻¹ *ᵥ x - x ⬝ᵥ A₀⁻¹ *ᵥ x =
          ∑ i : Fin n, ∑ j : Fin n, x i * (((A k)⁻¹ i j - A₀⁻¹ i j) * x j) := by
        simp only [dotProduct, Matrix.mulVec, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsub]
      calc |∑ i : Fin n, ∑ j : Fin n, x i * (((A k)⁻¹ i j - A₀⁻¹ i j) * x j)|
          ≤ ∑ i : Fin n, |∑ j : Fin n, x i * (((A k)⁻¹ i j - A₀⁻¹ i j) * x j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |x i * (((A k)⁻¹ i j - A₀⁻¹ i j) * x j)| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, R * ((ε / (2 * C)) * R) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul (hcoord i)
              (mul_le_mul (hk i j).le (hcoord j) (abs_nonneg _) (by positivity))
              (by positivity) hR0
        _ = (n : ℝ) * (n : ℝ) * R ^ 2 * (ε / (2 * C)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ ≤ C * (ε / (2 * C)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp [C]
            linarith
        _ = ε / 2 := by field_simp [hCpos.ne']
    have hupper : invSqrtOpNorm e (hA k) ^ 2 ≤ invSqrtOpNorm e hA₀ ^ 2 + ε / 2 := by
      rw [invSqrtOpNorm_sq_le_iff e (hA k) (by positivity)]
      intro x hx
      have h1 := (abs_sub_le_iff.1 (hdiff x hx)).1
      have h2 := dotProduct_inv_le_invSqrtOpNorm_sq e hA₀ hx
      linarith
    have hlower : invSqrtOpNorm e hA₀ ^ 2 ≤ invSqrtOpNorm e (hA k) ^ 2 + ε / 2 := by
      rw [invSqrtOpNorm_sq_le_iff e hA₀ (by positivity)]
      intro x hx
      have h1 := (abs_sub_le_iff.1 (hdiff x hx)).2
      have h2 := dotProduct_inv_le_invSqrtOpNorm_sq e (hA k) hx
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hcont := (Real.continuous_sqrt.tendsto _).comp hsq_lim
  simpa only [Function.comp_def, Real.sqrt_sq (invSqrtOpNorm_nonneg e _)] using hcont

end OpNormBridge

section OgParamBasic

/-- Each $T \in \mathrm{GL}_n(\mathbb{R})$ bounds `ogParam e` from above. -/
theorem ogParam_le (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    (T : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    ogParam e ≤
      Real.sqrt ((1 / (n : ℝ)) *
        ∑ i : Fin n, ‖e (WithLp.toLp 2 ((T : Matrix (Fin n) (Fin n) ℝ).col i))‖ ^ 2) *
        opNormToL2 e ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
  rw [ogParam_def]
  refine ciInf_le ⟨0, ?_⟩ T
  rintro _ ⟨S, rfl⟩
  exact mul_nonneg (Real.sqrt_nonneg _) (opNormToL2_nonneg _ _)

/-- Rescaled form of `ogParam_le`: for $n > 0$ and $T \in \mathrm{GL}_n(\mathbb{R})$,
$\gamma_{\mathbf{X}} \sqrt{n} \le
\left(\sum_{i=1}^n \|T e_i\|_{\mathbf{X}}^2\right)^{1/2} \|T^{-1}\|_{\mathbf{X} \to \ell_2^n}$. -/
theorem ogParam_mul_sqrt_le (hn : 0 < n) (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    (T : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    ogParam e * Real.sqrt (n : ℝ) ≤
      Real.sqrt (∑ i : Fin n, ‖e (WithLp.toLp 2 ((T : Matrix (Fin n) (Fin n) ℝ).col i))‖ ^ 2) *
        opNormToL2 e ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  calc ogParam e * Real.sqrt (n : ℝ)
      ≤ (Real.sqrt ((1 / (n : ℝ)) *
            ∑ i : Fin n, ‖e (WithLp.toLp 2 ((T : Matrix (Fin n) (Fin n) ℝ).col i))‖ ^ 2) *
          opNormToL2 e ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) *
          Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_right (ogParam_le e T) (Real.sqrt_nonneg _)
    _ = (Real.sqrt (1 / (n : ℝ)) * Real.sqrt (n : ℝ)) *
          Real.sqrt (∑ i : Fin n, ‖e (WithLp.toLp 2 ((T : Matrix (Fin n) (Fin n) ℝ).col i))‖ ^ 2) *
          opNormToL2 e ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
            Matrix (Fin n) (Fin n) ℝ) := by
        rw [Real.sqrt_mul (by positivity)]
        ring
    _ = _ := by
        rw [← Real.sqrt_mul (by positivity), one_div_mul_cancel hnpos.ne', Real.sqrt_one, one_mul]

/-- Equation (1) of the paper: the unconstrained infimum defining $\gamma_{\mathbf{X}}$ equals
the constrained infimum over $T \in \mathrm{GL}_n(\mathbb{R})$ with
$T B_{\ell_2^n} \supseteq B_{\mathbf{X}}$ (i.e. $\|T^{-1}\|_{\mathbf{X} \to \ell_2^n} \le 1$). -/
theorem ogParam_eq_sInf_subset (hn : 0 < n) (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) :
    ogParam e =
      sInf {r : ℝ | ∃ T : Matrix.GeneralLinearGroup (Fin n) ℝ,
        opNormToL2 e ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) ≤ 1 ∧
        r = Real.sqrt ((1 / (n : ℝ)) *
          ∑ i : Fin n, ‖e (WithLp.toLp 2 ((T : Matrix (Fin n) (Fin n) ℝ).col i))‖ ^ 2)} := by
  let S : Set ℝ := {r : ℝ | ∃ T : Matrix.GeneralLinearGroup (Fin n) ℝ,
    opNormToL2 e ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) ≤ 1 ∧
    r = Real.sqrt ((1 / (n : ℝ)) *
      ∑ i : Fin n, ‖e (WithLp.toLp 2 ((T : Matrix (Fin n) (Fin n) ℝ).col i))‖ ^ 2)}
  have hS_bdd : BddBelow S := ⟨0, by rintro r ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _⟩
  have hT_pos : ∀ T : Matrix.GeneralLinearGroup (Fin n) ℝ,
      0 < opNormToL2 e ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) := by
    intro T
    rw [opNormToL2_inv_eq_invSqrtOpNorm e T (posDef_mul_transpose_of_gl T)]
    exact invSqrtOpNorm_pos hn e (posDef_mul_transpose_of_gl T)
  have hS_ne : S.Nonempty := by
    let r : ℝ := opNormToL2 e (1 : Matrix (Fin n) (Fin n) ℝ)
    have hrpos : 0 < r := by
      simpa using hT_pos 1
    let u : ℝˣ := Units.mk0 r hrpos.ne'
    let T : Matrix.GeneralLinearGroup (Fin n) ℝ := Matrix.GeneralLinearGroup.scalar (Fin n) u
    have hTinv : ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
        r⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [T, u, Matrix.GeneralLinearGroup.scalar]
      · simp [T, u, Matrix.GeneralLinearGroup.scalar, hij]
    have hop : opNormToL2 e ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) ≤ 1 := by
      rw [hTinv, opNormToL2_def, map_smul, ContinuousLinearMap.smul_comp, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.2 hrpos), ← opNormToL2_def]
      exact le_of_eq (inv_mul_cancel₀ hrpos.ne')
    exact ⟨_, T, hop, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne ?_
    rintro _ ⟨T, hTle, rfl⟩
    exact (ogParam_le e T).trans
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) hTle)
  · rw [ogParam_def]
    refine le_ciInf fun T ↦ ?_
    let r : ℝ :=
      opNormToL2 e ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
    have hrpos : 0 < r := hT_pos T
    let u : ℝˣ := Units.mk0 r hrpos.ne'
    let T' : Matrix.GeneralLinearGroup (Fin n) ℝ :=
      Matrix.GeneralLinearGroup.scalar (Fin n) u * T
    have hT'_coe : (T' : Matrix (Fin n) (Fin n) ℝ) = r • (T : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      simp [T', u, Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Matrix.diagonal_apply]
    have hT'_inv : ((T'⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
        r⁻¹ • ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
      have hmul : (r • (T : Matrix (Fin n) (Fin n) ℝ)) *
          (r⁻¹ • ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
            Matrix (Fin n) (Fin n) ℝ)) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
        change ((T * T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1
        simp
      have hT'mul : (T' : Matrix (Fin n) (Fin n) ℝ) *
          ((T'⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1 := by
        change ((T' * T'⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1
        simp
      rw [hT'_coe] at hT'mul
      have h1 := Matrix.inv_eq_right_inv hT'mul
      have h2 := Matrix.inv_eq_right_inv hmul
      exact h1.symm.trans h2
    have hT'_op : opNormToL2 e ((T'⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) ≤ 1 := by
      rw [hT'_inv, opNormToL2_def, map_smul, ContinuousLinearMap.smul_comp, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.2 hrpos), ← opNormToL2_def]
      exact le_of_eq (inv_mul_cancel₀ hrpos.ne')
    have hmem : Real.sqrt ((1 / (n : ℝ)) *
        ∑ i : Fin n, ‖e (WithLp.toLp 2 ((T' : Matrix (Fin n) (Fin n) ℝ).col i))‖ ^ 2) ∈ S :=
      ⟨T', hT'_op, rfl⟩
    have hval : Real.sqrt ((1 / (n : ℝ)) *
        ∑ i : Fin n, ‖e (WithLp.toLp 2 ((T' : Matrix (Fin n) (Fin n) ℝ).col i))‖ ^ 2) =
        Real.sqrt ((1 / (n : ℝ)) *
          ∑ i : Fin n, ‖e (WithLp.toLp 2 ((T : Matrix (Fin n) (Fin n) ℝ).col i))‖ ^ 2) * r := by
      have hcol : ∀ i : Fin n,
          ‖e (WithLp.toLp 2 ((T' : Matrix (Fin n) (Fin n) ℝ).col i))‖ ^ 2 =
            r ^ 2 * ‖e (WithLp.toLp 2 ((T : Matrix (Fin n) (Fin n) ℝ).col i))‖ ^ 2 := by
        intro i
        have hc : WithLp.toLp 2 ((T' : Matrix (Fin n) (Fin n) ℝ).col i) =
            r • WithLp.toLp 2 ((T : Matrix (Fin n) (Fin n) ℝ).col i) := by
          ext j
          simp [hT'_coe, Matrix.col_apply]
        rw [hc, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, mul_pow]
      simp_rw [hcol, ← Finset.mul_sum]
      rw [mul_left_comm, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hrpos.le, mul_comm]
    exact (csInf_le hS_bdd hmem).trans_eq hval

/-- Equation (2) of the paper:
$d_{\mathrm{BM}}(\ell_1^n, \mathbf{X}) \le \gamma_{\mathbf{X}} \sqrt{n}$. -/
theorem banachMazurDist_piLp_one_le_ogParam_mul_sqrt (hn : 0 < n)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) :
    TauCeti.banachMazurDist ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ)) X ≤
      ogParam e * Real.sqrt (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  rw [ogParam_def, Real.iInf_mul_of_nonneg (Real.sqrt_nonneg _)]
  refine le_ciInf fun T ↦ ?_
  let v : Fin n → X := fun i ↦ e (WithLp.toLp 2 ((T : Matrix (Fin n) (Fin n) ℝ).col i))
  have hv_ne : ∀ i : Fin n, v i ≠ 0 := by
    intro i hv0
    have h1 : WithLp.toLp 2 ((T : Matrix (Fin n) (Fin n) ℝ).col i) = 0 :=
      e.injective (by simpa [v] using hv0)
    have h2 : (T : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single i (1 : ℝ) = 0 := by
      ext j
      have h3 := congr_arg (fun w : EuclideanSpace ℝ (Fin n) ↦ w j) h1
      simpa [Matrix.mulVec_single, Matrix.col_apply] using h3
    have h3 := congr_arg (fun w ↦
      ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ w) h2
    have hTA : ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
        (T : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      change ((T⁻¹ * T : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1
      simp
    rw [Matrix.mulVec_mulVec, hTA, Matrix.one_mulVec, Matrix.mulVec_zero] at h3
    have h4 := congr_fun h3 i
    simp at h4
  have hv_pos : ∀ i : Fin n, 0 < ‖v i‖ := fun i ↦ norm_pos_iff.2 (hv_ne i)
  let D : Matrix.GeneralLinearGroup (Fin n) ℝ :=
    { val := Matrix.diagonal (fun i ↦ ‖v i‖⁻¹)
      inv := Matrix.diagonal (fun i ↦ ‖v i‖)
      val_inv := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [inv_mul_cancel₀ (hv_pos i).ne']
        · simp [hij]
      inv_val := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [mul_inv_cancel₀ (hv_pos i).ne']
        · simp [hij] }
  let Smat : Matrix.GeneralLinearGroup (Fin n) ℝ := T * D
  let Slin : PiLp 1 (fun _ : Fin n ↦ ℝ) ≃L[ℝ] X :=
    (PiLp.idCLE ℝ (Fin n) 1 2).trans
      (((Smat : Matrix (Fin n) (Fin n) ℝ).toEuclideanCLE Smat.det_ne_zero).trans e)
  have hS_norm : ‖(Slin : PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] X)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    rw [one_mul]
    have hcol_S : ∀ i : Fin n,
        e (Matrix.toEuclideanCLM (𝕜 := ℝ) (Smat : Matrix (Fin n) (Fin n) ℝ)
          (EuclideanSpace.single i (1 : ℝ))) = ‖v i‖⁻¹ • v i := by
      intro i
      have hvec : Matrix.toEuclideanCLM (𝕜 := ℝ) (Smat : Matrix (Fin n) (Fin n) ℝ)
          (EuclideanSpace.single i (1 : ℝ)) =
          ‖v i‖⁻¹ • WithLp.toLp 2 ((T : Matrix (Fin n) (Fin n) ℝ).col i) := by
        ext j
        rw [Matrix.toEuclideanCLM_apply_apply]
        have hSentry : ∀ k : Fin n,
            (Smat : Matrix (Fin n) (Fin n) ℝ) j k =
              (T : Matrix (Fin n) (Fin n) ℝ) j k * ‖v k‖⁻¹ := fun k ↦ by
          change ((T : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun a ↦ ‖v a‖⁻¹)) j k = _
          simp [Matrix.mul_diagonal]
        simp only [hSentry, PiLp.smul_apply, smul_eq_mul, Matrix.col_apply]
        simp [mul_comm]
      rw [hvec, map_smul]
    have hdecomp : (Slin : PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] X) u =
        ∑ i : Fin n, u i • (‖v i‖⁻¹ • v i) := by
      have hu : PiLp.idCLE ℝ (Fin n) 1 2 u =
          ∑ i : Fin n, u i • EuclideanSpace.single i (1 : ℝ) := by
        ext j
        simp [EuclideanSpace.single, Pi.single_apply]
      have happly : (Slin : PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] X) u =
          e (Matrix.toEuclideanCLM (𝕜 := ℝ) (Smat : Matrix (Fin n) (Fin n) ℝ)
            (PiLp.idCLE ℝ (Fin n) 1 2 u)) := by
        simp [Slin, Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLM_apply]
      rw [happly, hu, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_smul, hcol_S i]
    rw [hdecomp]
    calc ‖∑ i : Fin n, u i • (‖v i‖⁻¹ • v i)‖
        ≤ ∑ i : Fin n, ‖u i • (‖v i‖⁻¹ • v i)‖ := norm_sum_le _ _
      _ = ∑ i : Fin n, |u i| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (inv_pos.2 (hv_pos i)), inv_mul_cancel₀ (hv_pos i).ne', mul_one]
      _ = ‖u‖ := by
          rw [PiLp.norm_eq_of_L1]
          simp [Real.norm_eq_abs]
  have hSinv_norm : ‖(Slin.symm : X →L[ℝ] PiLp 1 (fun _ : Fin n ↦ ℝ))‖ ≤
      Real.sqrt (∑ i : Fin n, ‖v i‖ ^ 2) *
        opNormToL2 e ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
    have hnn : 0 ≤ Real.sqrt (∑ i : Fin n, ‖v i‖ ^ 2) *
        opNormToL2 e ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) :=
      mul_nonneg (Real.sqrt_nonneg _) (opNormToL2_nonneg _ _)
    refine ContinuousLinearMap.opNorm_le_bound _ hnn fun x ↦ ?_
    have hcoord : ∀ i : Fin n,
        (Slin.symm x) i = ‖v i‖ *
          (Matrix.toEuclideanCLM (𝕜 := ℝ)
            ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
            (e.symm x)) i := by
      intro i
      have hSinv : (Smat : Matrix (Fin n) (Fin n) ℝ)⁻¹ =
          Matrix.diagonal (fun j ↦ ‖v j‖) *
          ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
        have hmul : (Smat : Matrix (Fin n) (Fin n) ℝ) *
            (Matrix.diagonal (fun j ↦ ‖v j‖) *
              ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
          change ((T : Matrix (Fin n) (Fin n) ℝ) * (D : Matrix (Fin n) (Fin n) ℝ)) *
            (((D⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
              ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) = 1
          change (((T * D) * (D⁻¹ * T⁻¹) : Matrix.GeneralLinearGroup (Fin n) ℝ) :
            Matrix (Fin n) (Fin n) ℝ) = 1
          simp [mul_assoc]
        exact Matrix.inv_eq_right_inv hmul
      have hsymm : (Slin.symm x) i =
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (Smat : Matrix (Fin n) (Fin n) ℝ)⁻¹ (e.symm x)) i := by
        simp [Slin, Matrix.toEuclideanCLE_symm_apply, Matrix.toEuclideanCLM_apply]
      rw [hsymm, hSinv, Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply]
      simp [Matrix.diagonal_mul, Finset.mul_sum, mul_assoc]
    rw [PiLp.norm_eq_of_L1]
    have hcs : ∑ i : Fin n, ‖(Slin.symm x) i‖ ≤
        Real.sqrt (∑ i : Fin n, ‖v i‖ ^ 2) *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
            ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
            (e.symm x)‖ := by
      let w : EuclideanSpace ℝ (Fin n) :=
        Matrix.toEuclideanCLM (𝕜 := ℝ)
          ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
          (e.symm x)
      have hsum : ∑ i : Fin n, ‖(Slin.symm x) i‖ = ∑ i : Fin n, ‖v i‖ * |w i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hcoord i, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
      rw [hsum, EuclideanSpace.norm_eq]
      have hsq : (∑ i : Fin n, ‖v i‖ * |w i|) ^ 2 ≤
          (∑ i : Fin n, ‖v i‖ ^ 2) * (∑ i : Fin n, ‖w i‖ ^ 2) := by
        simpa [Real.norm_eq_abs] using
          (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖v i‖) (fun i ↦ |w i|))
      calc ∑ i : Fin n, ‖v i‖ * |w i|
          = Real.sqrt ((∑ i : Fin n, ‖v i‖ * |w i|) ^ 2) :=
            (Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ by positivity)).symm
        _ ≤ Real.sqrt ((∑ i : Fin n, ‖v i‖ ^ 2) * (∑ i : Fin n, ‖w i‖ ^ 2)) :=
            Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (∑ i : Fin n, ‖v i‖ ^ 2) * Real.sqrt (∑ i : Fin n, ‖w i‖ ^ 2) :=
            Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
    have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) (e.symm x)‖ ≤
        opNormToL2 e ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
          ‖x‖ := by
      simpa [opNormToL2_def] using
        ContinuousLinearMap.le_opNorm
          ((Matrix.toEuclideanCLM (𝕜 := ℝ)
            ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)).comp
            e.symm.toContinuousLinearMap) x
    calc ∑ i : Fin n, ‖(Slin.symm x) i‖
        ≤ Real.sqrt (∑ i : Fin n, ‖v i‖ ^ 2) *
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
              ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
              (e.symm x)‖ := hcs
      _ ≤ Real.sqrt (∑ i : Fin n, ‖v i‖ ^ 2) *
            (opNormToL2 e ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
              Matrix (Fin n) (Fin n) ℝ) * ‖x‖) :=
          mul_le_mul_of_nonneg_left hop (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hbm : TauCeti.banachMazurDist ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ)) X ≤
      Real.sqrt (∑ i : Fin n, ‖v i‖ ^ 2) *
        opNormToL2 e ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
    calc TauCeti.banachMazurDist ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ)) X
        ≤ ‖(Slin : PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] X)‖ *
            ‖(Slin.symm : X →L[ℝ] PiLp 1 (fun _ : Fin n ↦ ℝ))‖ :=
          TauCeti.banachMazurDist_le Slin
      _ ≤ 1 * (Real.sqrt (∑ i : Fin n, ‖v i‖ ^ 2) *
            opNormToL2 e ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
              Matrix (Fin n) (Fin n) ℝ)) :=
          mul_le_mul hS_norm hSinv_norm (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  calc TauCeti.banachMazurDist ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ)) X
      ≤ Real.sqrt (∑ i : Fin n, ‖v i‖ ^ 2) *
          opNormToL2 e ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
            Matrix (Fin n) (Fin n) ℝ) := hbm
    _ = Real.sqrt ((1 / (n : ℝ)) * ∑ i : Fin n, ‖v i‖ ^ 2) *
          opNormToL2 e ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
            Matrix (Fin n) (Fin n) ℝ) * Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_mul (by positivity)]
        have h1 : Real.sqrt (1 / (n : ℝ)) * Real.sqrt (n : ℝ) = 1 := by
          rw [← Real.sqrt_mul (by positivity), one_div_mul_cancel hnpos.ne', Real.sqrt_one]
        calc Real.sqrt (∑ i : Fin n, ‖v i‖ ^ 2) *
              opNormToL2 e ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
                Matrix (Fin n) (Fin n) ℝ)
            = (Real.sqrt (1 / (n : ℝ)) * Real.sqrt (n : ℝ)) *
                Real.sqrt (∑ i : Fin n, ‖v i‖ ^ 2) *
                opNormToL2 e ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
                  Matrix (Fin n) (Fin n) ℝ) := by rw [h1, one_mul]
          _ = _ := by ring

end OgParamBasic

end Papers.arxiv_2608_21112
