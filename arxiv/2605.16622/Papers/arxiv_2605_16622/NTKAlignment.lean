module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Saether, Amir Kolic, Tomaso Poggio,
   Pierfrancesco Beneventano, "Does Weight Decay Enhance Training Stability?", arXiv:2605.16622
   (v1), https://arxiv.org/abs/2605.16622. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16622.Defs
public import PaperLib.Analysis.Matrix.RankOnePerturbation
public import PaperLib.Analysis.Matrix.AscendingWeyl
public import PaperLib.Analysis.Matrix.WeylInequalities
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Empirical NTK Weyl Spectral Bound and Rank-One Eigenvector Alignment Shift

Formalizes Section 5 and Appendix C of Marius Saether, Amir Kolic, Tomaso Poggio, and
Pierfrancesco Beneventano, *"Does Weight Decay Enhance Training Stability?"*
(`arXiv:2605.16622v1`), under standard Lean axioms:

1. **MSE Hessian Decomposition & Weyl Spectral Radius Bound**: equality of top eigenvalues
   `λ_max(Θ) = λ_max(Jᵀ J)` for the empirical NTK `Θ = J Jᵀ` and Gauss–Newton matrix `Jᵀ J`,
   and Weyl's perturbation bound `|λ_max(H) - λ_max(Θ)| ≤ ‖R‖₂` for `H = Jᵀ J + R`.
2. **Reduced Sharpness Threshold Increases `α_t`**: algebraic inversion `c*² = n S* / λ₁` and
   strict monotonicity of `α_t = ‖v_t‖² / c_t²` under depressed sharpness threshold `S_wd < S_base`
   and non-decreasing output norm `‖v_t‖²`.
3. **Rank-One NTK Alignment Shift**: orthogonal conjugation connecting `rankOneNTK` with
   `diagonal lam + α • vecMulVec b b`, exact orthonormal eigenvectors, and the spectral-gap band
   alignment shift showing that increasing `α` shifts the unique maximally target-aligned
   eigenvector strictly toward leading indices `j₁ < j₂`.
4. **Full Stability Chain**: end-to-end implication from weight-decay sharpness depression to
   restricted NTK spectral radius and improved leading-eigenvector target alignment.
-/

namespace Papers.arxiv_2605_16622

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix

/-! ### 1. MSE Hessian Decomposition & Weyl Spectral Radius Bound -/

section WeylNTKBound

/-- Top (largest) eigenvalue `λ_max(A)` of a real symmetric `m × m` matrix `A` (`m ≥ 1`),
defined as the last entry of the ascending eigenvalue enumeration `hA.eigenvaluesInc`. -/
@[expose] noncomputable def matrixTopEigenvalue {m : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) : ℝ :=
  hA.eigenvaluesInc ⟨m - 1, (Fintype.card_fin m).symm ▸ Nat.sub_lt (NeZero.pos m) zero_lt_one⟩

theorem matrixTopEigenvalue_def {m : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    matrixTopEigenvalue hA =
      hA.eigenvaluesInc
        ⟨m - 1, (Fintype.card_fin m).symm ▸ Nat.sub_lt (NeZero.pos m) zero_lt_one⟩ := rfl

theorem matrixTopEigenvalue_congr {m : ℕ} [NeZero m]
    {A B : Matrix (Fin m) (Fin m) ℝ} (hAB : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    matrixTopEigenvalue hA = matrixTopEigenvalue hB := by
  simp only [matrixTopEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_congr hAB hA hB]

/-- Identification of `matrixTopEigenvalue hA` with
`(Matrix.toEuclideanCLM (𝕜 := ℝ) A).maxEigenvalue`. -/
theorem matrixTopEigenvalue_eq_maxEigenvalue_toEuclideanCLM {m : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    matrixTopEigenvalue hA = (Matrix.toEuclideanCLM (𝕜 := ℝ) A).maxEigenvalue := by
  have hclm := ContinuousLinearMap.maxEigenvalue_toEuclideanCLM hA
  rw [hclm, matrixTopEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def]
  congr 1
  ext
  simp only [Fin.val_rev, Fintype.card_fin]
  have hm : 0 < m := NeZero.pos m
  omega

private lemma exists_ne_zero_mulVec_matrixTopEigenvalue {m : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    ∃ v : Fin m → ℝ, v ≠ 0 ∧ A *ᵥ v = matrixTopEigenvalue hA • v := by
  have hsymm : (Matrix.toEuclideanCLM (𝕜 := ℝ) A).toLinearMap.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  obtain ⟨u, hu_norm, hu_eig⟩ :=
    ContinuousLinearMap.exists_unit_eigenvector_maxEigenvalue hsymm
  refine ⟨u.ofLp, fun hv ↦ ?_, ?_⟩
  · have hu0 : u = 0 := WithLp.ofLp_injective 2 hv
    rw [hu0, norm_zero] at hu_norm
    exact zero_ne_one hu_norm
  · change WithLp.toLp 2 (A *ᵥ u.ofLp) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A).maxEigenvalue • u at hu_eig
    rw [matrixTopEigenvalue_eq_maxEigenvalue_toEuclideanCLM]
    exact congrArg WithLp.ofLp hu_eig

private lemma le_matrixTopEigenvalue_of_mulVec_eq_smul {m : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    {v : Fin m → ℝ} (hv : v ≠ 0) {μ : ℝ} (hAv : A *ᵥ v = μ • v) :
    μ ≤ matrixTopEigenvalue hA := by
  rw [matrixTopEigenvalue_eq_maxEigenvalue_toEuclideanCLM]
  let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun hx ↦ hv (congrArg WithLp.ofLp hx)
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
  have hTx : Matrix.toEuclideanCLM (𝕜 := ℝ) A x = μ • x := by
    change WithLp.toLp 2 (A *ᵥ v) = μ • WithLp.toLp 2 v
    rw [hAv]
    rfl
  have hsymm : (Matrix.toEuclideanCLM (𝕜 := ℝ) A).toLinearMap.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hle := ContinuousLinearMap.inner_apply_self_le_maxEigenvalue hsymm x
  rw [hTx, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at hle
  exact le_of_mul_le_mul_right hle hx_pos

/-- The empirical NTK `Θ = J * Jᵀ` is symmetric (`IsHermitian`). -/
theorem isHermitian_empiricalNTK {N P : Type*} [Fintype P] (J : Matrix N P ℝ) :
    (empiricalNTK J).IsHermitian := by
  rw [empiricalNTK_def, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The Gauss–Newton matrix `Jᵀ * J` is symmetric (`IsHermitian`). -/
theorem isHermitian_gaussNewtonMatrix {N P : Type*} [Fintype N] (J : Matrix N P ℝ) :
    (gaussNewtonMatrix J).IsHermitian := by
  rw [gaussNewtonMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma posSemidef_empiricalNTK {N P : ℕ} (J : Matrix (Fin N) (Fin P) ℝ) :
    (empiricalNTK J).PosSemidef := by
  rw [empiricalNTK_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose J

private lemma posSemidef_gaussNewtonMatrix {N P : ℕ} (J : Matrix (Fin N) (Fin P) ℝ) :
    (gaussNewtonMatrix J).PosSemidef := by
  rw [gaussNewtonMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self J

/-- Equality of top eigenvalues `λ_max(J * Jᵀ) = λ_max(Jᵀ * J)` between the empirical NTK and the
Gauss–Newton matrix (`arXiv:2605.16622v1`, Section 5). -/
theorem matrixTopEigenvalue_empiricalNTK_eq_gaussNewton {N P : ℕ} [NeZero N] [NeZero P]
    (J : Matrix (Fin N) (Fin P) ℝ) :
    matrixTopEigenvalue (isHermitian_empiricalNTK J) =
      matrixTopEigenvalue (isHermitian_gaussNewtonMatrix J) := by
  set lamTheta := matrixTopEigenvalue (isHermitian_empiricalNTK J)
  set lamG := matrixTopEigenvalue (isHermitian_gaussNewtonMatrix J)
  have hTheta_nonneg : 0 ≤ lamTheta :=
    (posSemidef_empiricalNTK J).eigenvaluesInc_nonneg _
  have hG_nonneg : 0 ≤ lamG :=
    (posSemidef_gaussNewtonMatrix J).eigenvaluesInc_nonneg _
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne lamTheta 0 with h0 | hne
    · rw [h0]; exact hG_nonneg
    · obtain ⟨u, hu_ne, hu_eig⟩ :=
        exists_ne_zero_mulVec_matrixTopEigenvalue (isHermitian_empiricalNTK J)
      conv_lhs at hu_eig => rw [empiricalNTK_def, ← Matrix.mulVec_mulVec]
      set w : Fin P → ℝ := Jᵀ *ᵥ u
      have hw_ne : w ≠ 0 := by
        intro hw0
        have h1 : J *ᵥ w = 0 := by rw [hw0, Matrix.mulVec_zero]
        rw [hu_eig] at h1
        exact smul_ne_zero hne hu_ne h1
      have hw_eig : gaussNewtonMatrix J *ᵥ w = lamTheta • w := by
        rw [gaussNewtonMatrix_def, ← Matrix.mulVec_mulVec, hu_eig, Matrix.mulVec_smul]
      exact le_matrixTopEigenvalue_of_mulVec_eq_smul (isHermitian_gaussNewtonMatrix J)
        hw_ne hw_eig
  · rcases eq_or_ne lamG 0 with h0 | hne
    · rw [h0]; exact hTheta_nonneg
    · obtain ⟨v, hv_ne, hv_eig⟩ :=
        exists_ne_zero_mulVec_matrixTopEigenvalue (isHermitian_gaussNewtonMatrix J)
      conv_lhs at hv_eig => rw [gaussNewtonMatrix_def, ← Matrix.mulVec_mulVec]
      set w : Fin N → ℝ := J *ᵥ v
      have hw_ne : w ≠ 0 := by
        intro hw0
        have h1 : Jᵀ *ᵥ w = 0 := by rw [hw0, Matrix.mulVec_zero]
        rw [hv_eig] at h1
        exact smul_ne_zero hne hv_ne h1
      have hw_eig : empiricalNTK J *ᵥ w = lamG • w := by
        rw [empiricalNTK_def, ← Matrix.mulVec_mulVec, hv_eig, Matrix.mulVec_smul]
      exact le_matrixTopEigenvalue_of_mulVec_eq_smul (isHermitian_empiricalNTK J)
        hw_ne hw_eig

private lemma matrixTopEigenvalue_le_l2OpNorm {m : ℕ} [NeZero m]
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.IsHermitian) :
    matrixTopEigenvalue hR ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) R‖ := by
  obtain ⟨v, hv_ne, hv_eig⟩ := exists_ne_zero_mulVec_matrixTopEigenvalue hR
  exact (le_abs_self _).trans (Matrix.norm_le_l2OpNorm_of_mulVec_eq_smul hv_ne hv_eig)

/-- **Weyl NTK spectral radius bound** (`arXiv:2605.16622v1`, Section 5, Eq. (4)):
under the MSE Hessian decomposition `H = Jᵀ J + R` with symmetric residual `R`,
`|λ_max(H) - λ_max(Θ)| ≤ ‖R‖₂`. -/
theorem weyl_ntk_hessian_bound {N P : ℕ} [NeZero N] [NeZero P]
    (J : Matrix (Fin N) (Fin P) ℝ) {R H : Matrix (Fin P) (Fin P) ℝ}
    (hR : R.IsHermitian) (hH_eq : H = gaussNewtonMatrix J + R) (hH : H.IsHermitian) :
    |matrixTopEigenvalue hH - matrixTopEigenvalue (isHermitian_empiricalNTK J)| ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) R‖ := by
  rw [matrixTopEigenvalue_empiricalNTK_eq_gaussNewton J, abs_sub_le_iff]
  have hP : 0 < Fintype.card (Fin P) := Fintype.card_pos
  have hG := isHermitian_gaussNewtonMatrix J
  refine ⟨?_, ?_⟩
  · have h1 := hG.eigenvaluesInc_last_add_le hR (hG.add hR) hP
    have hcongr := matrixTopEigenvalue_congr hH_eq hH (hG.add hR)
    have hR_norm := matrixTopEigenvalue_le_l2OpNorm hR
    simp only [matrixTopEigenvalue_def, Fintype.card_fin] at h1 hcongr hR_norm ⊢
    linarith
  · have hG_eq : gaussNewtonMatrix J = H + (-R) := by rw [hH_eq, add_neg_cancel_right]
    have h2 := hH.eigenvaluesInc_last_add_le hR.neg (hH.add hR.neg) hP
    have hcongr := matrixTopEigenvalue_congr hG_eq hG (hH.add hR.neg)
    have hnegR_norm : matrixTopEigenvalue hR.neg ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) R‖ := by
      simpa only [map_neg, norm_neg] using matrixTopEigenvalue_le_l2OpNorm hR.neg
    simp only [matrixTopEigenvalue_def, Fintype.card_fin] at h2 hcongr hnegR_norm ⊢
    linarith

/-- Upper bound on the empirical NTK top eigenvalue from an EoS Hessian threshold `λ_max(H) ≤ S*`
and a residual spectral-norm bound `‖R‖₂ ≤ ε_R`. -/
theorem ntk_maxEigenvalue_le_of_hessian_le {N P : ℕ} [NeZero N] [NeZero P]
    (J : Matrix (Fin N) (Fin P) ℝ) {R H : Matrix (Fin P) (Fin P) ℝ}
    (hR : R.IsHermitian) (hH_eq : H = gaussNewtonMatrix J + R) (hH : H.IsHermitian)
    {SStar εR : ℝ} (hS : matrixTopEigenvalue hH ≤ SStar)
    (hε : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) R‖ ≤ εR) :
    matrixTopEigenvalue (isHermitian_empiricalNTK J) ≤ SStar + εR := by
  have hweyl := (abs_sub_le_iff.mp (weyl_ntk_hessian_bound J hR hH_eq hH)).2
  linarith

end WeylNTKBound

/-! ### 2. Lemma 5.1 Part 1: Reduced Sharpness Threshold Increases `α_t` -/

section SharpnessThresholdRatio

/-- Inversion of the two-layer linear sharpness relation `S* = (λ₁ / n) * (c* )²`
(`arXiv:2605.16622v1`, Appendix C.2, Eq. (689)). -/
theorem cSq_of_sharpness_eq {SStar lam₁ n cSq : ℝ} (hlam : 0 < lam₁) (hn : 0 < n)
    (hS : SStar = (lam₁ / n) * cSq) :
    cSq = n * SStar / lam₁ := by
  rw [hS]
  field_simp

/-- A strictly lower EoS sharpness threshold `S_wd < S_base` implies a strictly smaller squared
sharpness component `cSq_wd < cSq_base`. -/
theorem cSq_lt_of_sharpness_lt {S_wd S_base lam₁ n cSq_wd cSq_base : ℝ}
    (hS_lt : S_wd < S_base) (hlam : 0 < lam₁) (hn : 0 < n)
    (hS_wd : S_wd = (lam₁ / n) * cSq_wd) (hS_base : S_base = (lam₁ / n) * cSq_base) :
    cSq_wd < cSq_base := by
  rw [cSq_of_sharpness_eq hlam hn hS_wd, cSq_of_sharpness_eq hlam hn hS_base]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hS_lt hn) hlam

/-- **Lemma 5.1 Part 1** (`arXiv:2605.16622v1`, Appendix C.2, Eq. (697)):
when `0 < cSq₂ < cSq₁` and `0 < vNormSq₁ ≤ vNormSq₂`, the NTK output ratio
`α_t = ‖v_t‖² / c_t²` strictly increases. -/
theorem ntkOutputRatio_strict_increase {vNormSq₁ vNormSq₂ cSq₁ cSq₂ : ℝ}
    (hc₂ : 0 < cSq₂) (hc : cSq₂ < cSq₁)
    (hv₁ : 0 < vNormSq₁) (hv : vNormSq₁ ≤ vNormSq₂) :
    ntkOutputRatio vNormSq₁ cSq₁ < ntkOutputRatio vNormSq₂ cSq₂ := by
  rw [ntkOutputRatio_def, ntkOutputRatio_def]
  exact (div_lt_div_of_pos_left hv₁ hc₂ hc).trans_le (div_le_div_of_nonneg_right hv hc₂.le)

/-- Symmetric form of Lemma 5.1 Part 1 when `0 < cSq₂ ≤ cSq₁` and `0 < vNormSq₁ < vNormSq₂`. -/
theorem ntkOutputRatio_strict_increase_of_vNormSq_lt {vNormSq₁ vNormSq₂ cSq₁ cSq₂ : ℝ}
    (hc₂ : 0 < cSq₂) (hc : cSq₂ ≤ cSq₁)
    (hv₁ : 0 < vNormSq₁) (hv : vNormSq₁ < vNormSq₂) :
    ntkOutputRatio vNormSq₁ cSq₁ < ntkOutputRatio vNormSq₂ cSq₂ := by
  rw [ntkOutputRatio_def, ntkOutputRatio_def]
  exact (div_le_div_of_nonneg_left hv₁.le hc₂ hc).trans_lt (div_lt_div_of_pos_right hv hc₂)

end SharpnessThresholdRatio

/-! ### 3. Lemma 5.1 Part 2: Increased `α_t` Shifts Target Alignment to Leading Eigenvectors -/

section RankOneAlignmentShift

private lemma conj_vecMulVec_eq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Q * Matrix.vecMulVec b b * Qᵀ = Matrix.vecMulVec (Q *ᵥ b) (Q *ᵥ b) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Orthogonal conjugation identity connecting `rankOneNTK X yHat cSq vNormSq` with the secular
rank-one perturbation `cSq • (Q * (diagonal lam + α • vecMulVec b b) * Qᵀ)`
(`arXiv:2605.16622v1`, Appendix C.3, Eq. (710)). -/
theorem rankOneNTK_eq_conj_rankOneAdd {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (yHat : Fin n → ℝ) {cSq : ℝ} (hc : 0 < cSq) (vNormSq : ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {lam b : Fin n → ℝ}
    (hX : Xᵀ * X = Q * Matrix.diagonal lam * Qᵀ)
    (hQ : Qᵀ * Q = 1) (hb_eq : b = Qᵀ *ᵥ yHat) :
    rankOneNTK X yHat cSq vNormSq =
      cSq • (Q * (Matrix.diagonal lam +
        ntkOutputRatio vNormSq cSq • Matrix.vecMulVec b b) * Qᵀ) := by
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hQb : Q *ᵥ b = yHat := by
    rw [hb_eq, Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec]
  have hyy : Matrix.vecMulVec yHat yHat = Q * Matrix.vecMulVec b b * Qᵀ := by
    rw [← hQb, conj_vecMulVec_eq]
  have hv_eq : vNormSq = cSq * ntkOutputRatio vNormSq cSq := by
    rw [ntkOutputRatio_def, mul_div_cancel₀ vNormSq hc.ne']
  conv_lhs => rw [rankOneNTK_def, hX, hyy, hv_eq]
  rw [← smul_smul, ← smul_add,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Exact eigenvector equation and orthonormality for `rankOneNTK X yHat cSq vNormSq` at the
Bunch–Nielsen–Sorensen secular roots `μ = Matrix.rankOneAddEig hlam hb hα`. -/
theorem rankOneNTK_mulVec_eigenvector {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (yHat : Fin n → ℝ) {cSq vNormSq : ℝ} (hc : 0 < cSq) (hv : 0 < vNormSq)
    {Q : Matrix (Fin n) (Fin n) ℝ} {lam b : Fin n → ℝ}
    (hX : Xᵀ * X = Q * Matrix.diagonal lam * Qᵀ)
    (hQ : Qᵀ * Q = 1) (hb_eq : b = Qᵀ *ᵥ yHat)
    (hlam : StrictAnti lam) (hb : ∀ l, b l ≠ 0) :
    let hα : 0 < ntkOutputRatio vNormSq cSq := div_pos hv hc
    let μ := Matrix.rankOneAddEig hlam hb hα
    let qTil := fun i ↦ Q *ᵥ Matrix.rankOneAddEigenvector lam b (μ i)
    (∀ j : Fin n, rankOneNTK X yHat cSq vNormSq *ᵥ qTil j = (cSq * μ j) • qTil j) ∧
      (∀ i j : Fin n, qTil i ⬝ᵥ qTil j = if i = j then 1 else 0) := by
  set α := ntkOutputRatio vNormSq cSq
  have hα : 0 < α := div_pos hv hc
  set μ := Matrix.rankOneAddEig hlam hb hα
  set qTil := fun i ↦ Q *ᵥ Matrix.rankOneAddEigenvector lam b (μ i)
  obtain ⟨hinj_anti, hpole⟩ := Matrix.rankOneAddEig_strictAnti hlam hb hα
  refine ⟨fun j ↦ ?_, fun i j ↦ ?_⟩
  · rw [rankOneNTK_eq_conj_rankOneAdd X yHat hc vNormSq hX hQ hb_eq,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hQtq : Qᵀ *ᵥ qTil j = Matrix.rankOneAddEigenvector lam b (μ j) := by
      dsimp only [qTil]
      rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
    rw [hQtq, Matrix.rankOneAdd_mulVec_eigenvector (hpole j)
      (Matrix.rankOneAddEig_secular hlam hb hα j), Matrix.mulVec_smul, smul_smul]
  · dsimp only [qTil]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ,
      Matrix.one_mulVec]
    have hb_ex : ∃ k, b k ≠ 0 := ⟨i, hb i⟩
    exact Matrix.dotProduct_rankOneAddEigenvector hb_ex hinj_anti.injective hpole
      (Matrix.rankOneAddEig_secular hlam hb hα) i j

/-- **Lemma 5.1 Part 2** (`arXiv:2605.16622v1`, Section 5 Lemma 5.1 and Appendix C.3,
Eqs. (716)–(742)): when `α₁` lies in the spectral-gap alignment band of index `j₂ < k` and `α₂`
lies in the spectral-gap alignment band of a strictly earlier index `j₁ < j₂`, we have `α₁ < α₂`
and the unique target-aligned eigenvector of `rankOneNTK` shifts strictly from `j₂` at `α₁` to
`j₁ < j₂` at `α₂`. -/
theorem lemma_ntk_connection_alignment_shift {n : ℕ}
    {lam b yHat : Fin n → ℝ} (hlam : StrictAnti lam) (hb : ∀ l, b l ≠ 0)
    (hyHat : yHat ⬝ᵥ yHat = 1) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) (hb_eq : b = Qᵀ *ᵥ yHat)
    {k : ℕ} (hk : k < n) {j₁ j₂ : Fin n} (hj₁₂ : j₁ < j₂) (hj₂k : j₂.1 < k)
    {ε₁ ε₂ α₁ α₂ : ℝ} (hε₁ : ε₁ ∈ Set.Ioo 0 1) (hε₂ : ε₂ ∈ Set.Ioo 0 1)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hband₁ : Matrix.IsSpectralGapBand lam k hk j₂ ε₁ ε₂ α₁)
    (hband₂ : Matrix.IsSpectralGapBand lam k hk j₁ ε₁ ε₂ α₂)
    {x₁_ x₁_hi : ℝ} (hx₁ : x₁_ < x₁_hi) (hx₁_lo : lam j₂ < x₁_)
    (hx₁_hi : ∀ hj : 0 < j₂.1, x₁_hi < lam ⟨j₂.1 - 1, by omega⟩)
    (hsec₁_lo : (1 - ε₁) / (lam j₂ - lam ⟨k, hk⟩) ≤
      Matrix.addRationalSecular lam (fun l ↦ b l ^ 2) x₁_)
    (hsec₁_hi : Matrix.addRationalSecular lam (fun l ↦ b l ^ 2) x₁_hi ≤
      (1 + ε₂) / (lam ⟨j₂.1 - 1, by omega⟩ - lam ⟨k, hk⟩))
    (hden₁ : α₁ ^ 2 * ((∑ l ∈ Finset.univ.filter (· < j₂), b l ^ 2 / (lam l - x₁_hi) ^ 2) +
      b j₂ ^ 2 / (x₁_ - lam j₂) ^ 2 +
      (∑ l ∈ Finset.univ.filter (j₂ < ·), b l ^ 2 / (x₁_ - lam l) ^ 2)) < 2)
    {x₂_ x₂_hi : ℝ} (hx₂ : x₂_ < x₂_hi) (hx₂_lo : lam j₁ < x₂_)
    (hx₂_hi : ∀ hj : 0 < j₁.1, x₂_hi < lam ⟨j₁.1 - 1, by omega⟩)
    (hsec₂_lo : (1 - ε₁) / (lam j₁ - lam ⟨k, hk⟩) ≤
      Matrix.addRationalSecular lam (fun l ↦ b l ^ 2) x₂_)
    (hsec₂_hi : if hj : 0 < j₁.1 then
        Matrix.addRationalSecular lam (fun l ↦ b l ^ 2) x₂_hi ≤
          (1 + ε₂) / (lam ⟨j₁.1 - 1, by omega⟩ - lam ⟨k, hk⟩)
      else Matrix.addRationalSecular lam (fun l ↦ b l ^ 2) x₂_hi < α₂⁻¹)
    (hden₂ : α₂ ^ 2 * ((∑ l ∈ Finset.univ.filter (· < j₁), b l ^ 2 / (lam l - x₂_hi) ^ 2) +
      b j₁ ^ 2 / (x₂_ - lam j₁) ^ 2 +
      (∑ l ∈ Finset.univ.filter (j₁ < ·), b l ^ 2 / (x₂_ - lam l) ^ 2)) < 2) :
    let μ₁ := Matrix.rankOneAddEig hlam hb hα₁
    let μ₂ := Matrix.rankOneAddEig hlam hb hα₂
    let qTil₁ := fun i ↦ Q *ᵥ Matrix.rankOneAddEigenvector lam b (μ₁ i)
    let qTil₂ := fun i ↦ Q *ᵥ Matrix.rankOneAddEigenvector lam b (μ₂ i)
    α₁ < α₂ ∧
      (∀ i ≠ j₂, |qTil₁ i ⬝ᵥ yHat| < |qTil₁ j₂ ⬝ᵥ yHat|) ∧
      (∀ i ≠ j₁, |qTil₂ i ⬝ᵥ yHat| < |qTil₂ j₁ ⬝ᵥ yHat|) ∧
      j₁ < j₂ := by
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hQb : Q *ᵥ b = yHat := by
    rw [hb_eq, Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec]
  have hb_unit : ∑ l, b l ^ 2 = 1 := by
    have hbb : b ⬝ᵥ b = 1 := by
      calc b ⬝ᵥ b = (Qᵀ *ᵥ yHat) ⬝ᵥ (Qᵀ *ᵥ yHat) := by rw [hb_eq]
        _ = (yHat ᵥ* Q) ⬝ᵥ (Qᵀ *ᵥ yHat) := by rw [Matrix.mulVec_transpose]
        _ = yHat ⬝ᵥ (Q *ᵥ (Qᵀ *ᵥ yHat)) := (Matrix.dotProduct_mulVec yHat Q (Qᵀ *ᵥ yHat)).symm
        _ = yHat ⬝ᵥ yHat := by rw [Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec]
        _ = 1 := hyHat
    simpa only [dotProduct, sq] using hbb
  have hshift := Matrix.rankOneAdd_leading_eigenvector_alignment_shift hlam hb hb_unit hk hj₁₂ hj₂k
    hε₁ hε₂ hα₁ hα₂ hband₁ hband₂ hQ hx₁ hx₁_lo hx₁_hi hsec₁_lo hsec₁_hi hden₁
    hx₂ hx₂_lo hx₂_hi hsec₂_lo hsec₂_hi hden₂
  dsimp only at hshift ⊢
  rw [hQb] at hshift
  exact ⟨hshift.1, hshift.2.1, hshift.2.2, hj₁₂⟩

end RankOneAlignmentShift

/-! ### 4. Full Chain of Reasoning and Concrete Non-Vacuity Witness -/

section StabilityChain

/-- **Full Weight-Decay Function-Space Stability Chain** (`arXiv:2605.16622v1`, Appendix C.5,
items (i)–(vi)): combining the depressed EoS sharpness threshold `S_wd < S_base`, non-decreasing
output norm `vNormSq_base ≤ vNormSq_wd`, rank-1 NTK alignment shift, and Weyl's Hessian–NTK
spectral bound yields simultaneously:
1. the restricted empirical NTK spectral radius bound `λ_max(Θ_wd) ≤ S_wd + ε_R`,
2. depressed sharpness coefficient `cSq_wd < cSq_base`,
3. inflated output-to-sharpness ratio `α_base < α_wd`, and
4. exact rank-1 NTK eigenvectors with strict alignment shift from `j₂` at baseline to the leading
   index `j₁ < j₂` under weight decay. -/
theorem weight_decay_stability_chain {N P d n : ℕ} [NeZero N] [NeZero P]
    (J_wd : Matrix (Fin N) (Fin P) ℝ) {R_wd H_wd : Matrix (Fin P) (Fin P) ℝ}
    (hR : R_wd.IsHermitian) (hH_eq : H_wd = gaussNewtonMatrix J_wd + R_wd) (hH : H_wd.IsHermitian)
    {S_wd S_base εR lam₁ nReal cSq_wd cSq_base vNormSq_wd vNormSq_base : ℝ}
    (hS_wd_bound : matrixTopEigenvalue hH ≤ S_wd)
    (hR_bound : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) R_wd‖ ≤ εR)
    (hS_lt : S_wd < S_base) (hS_wd_pos : 0 < S_wd)
    (hlam₁ : 0 < lam₁) (hnReal : 0 < nReal)
    (hS_wd_eq : S_wd = (lam₁ / nReal) * cSq_wd)
    (hS_base_eq : S_base = (lam₁ / nReal) * cSq_base)
    (hv_base_pos : 0 < vNormSq_base) (hv_le : vNormSq_base ≤ vNormSq_wd)
    (X : Matrix (Fin d) (Fin n) ℝ) {yHat : Fin n → ℝ} (hyHat : yHat ⬝ᵥ yHat = 1)
    {Q : Matrix (Fin n) (Fin n) ℝ} {lam b : Fin n → ℝ}
    (hX : Xᵀ * X = Q * Matrix.diagonal lam * Qᵀ)
    (hQ : Qᵀ * Q = 1) (hb_eq : b = Qᵀ *ᵥ yHat)
    (hlam : StrictAnti lam) (hb : ∀ l, b l ≠ 0)
    {k : ℕ} (hk : k < n) {j₁ j₂ : Fin n} (hj₁₂ : j₁ < j₂) (hj₂k : j₂.1 < k)
    {ε₁ ε₂ : ℝ} (hε₁ : ε₁ ∈ Set.Ioo 0 1) (hε₂ : ε₂ ∈ Set.Ioo 0 1)
    (hband_base : Matrix.IsSpectralGapBand lam k hk j₂ ε₁ ε₂
      (ntkOutputRatio vNormSq_base cSq_base))
    (hband_wd : Matrix.IsSpectralGapBand lam k hk j₁ ε₁ ε₂
      (ntkOutputRatio vNormSq_wd cSq_wd))
    {x₁_ x₁_hi : ℝ} (hx₁ : x₁_ < x₁_hi) (hx₁_lo : lam j₂ < x₁_)
    (hx₁_hi : ∀ hj : 0 < j₂.1, x₁_hi < lam ⟨j₂.1 - 1, by omega⟩)
    (hsec₁_lo : (1 - ε₁) / (lam j₂ - lam ⟨k, hk⟩) ≤
      Matrix.addRationalSecular lam (fun l ↦ b l ^ 2) x₁_)
    (hsec₁_hi : Matrix.addRationalSecular lam (fun l ↦ b l ^ 2) x₁_hi ≤
      (1 + ε₂) / (lam ⟨j₂.1 - 1, by omega⟩ - lam ⟨k, hk⟩))
    (hden₁ : (ntkOutputRatio vNormSq_base cSq_base) ^ 2 *
      ((∑ l ∈ Finset.univ.filter (· < j₂), b l ^ 2 / (lam l - x₁_hi) ^ 2) +
        b j₂ ^ 2 / (x₁_ - lam j₂) ^ 2 +
        (∑ l ∈ Finset.univ.filter (j₂ < ·), b l ^ 2 / (x₁_ - lam l) ^ 2)) < 2)
    {x₂_ x₂_hi : ℝ} (hx₂ : x₂_ < x₂_hi) (hx₂_lo : lam j₁ < x₂_)
    (hx₂_hi : ∀ hj : 0 < j₁.1, x₂_hi < lam ⟨j₁.1 - 1, by omega⟩)
    (hsec₂_lo : (1 - ε₁) / (lam j₁ - lam ⟨k, hk⟩) ≤
      Matrix.addRationalSecular lam (fun l ↦ b l ^ 2) x₂_)
    (hsec₂_hi : if hj : 0 < j₁.1 then
        Matrix.addRationalSecular lam (fun l ↦ b l ^ 2) x₂_hi ≤
          (1 + ε₂) / (lam ⟨j₁.1 - 1, by omega⟩ - lam ⟨k, hk⟩)
      else Matrix.addRationalSecular lam (fun l ↦ b l ^ 2) x₂_hi <
        (ntkOutputRatio vNormSq_wd cSq_wd)⁻¹)
    (hden₂ : (ntkOutputRatio vNormSq_wd cSq_wd) ^ 2 *
      ((∑ l ∈ Finset.univ.filter (· < j₁), b l ^ 2 / (lam l - x₂_hi) ^ 2) +
        b j₁ ^ 2 / (x₂_ - lam j₁) ^ 2 +
        (∑ l ∈ Finset.univ.filter (j₁ < ·), b l ^ 2 / (x₂_ - lam l) ^ 2)) < 2) :
    let hα_base : 0 < ntkOutputRatio vNormSq_base cSq_base := by
      have hc_base_pos : 0 < cSq_base := by
        rw [cSq_of_sharpness_eq hlam₁ hnReal hS_base_eq]
        exact div_pos (mul_pos hnReal (hS_wd_pos.trans hS_lt)) hlam₁
      exact div_pos hv_base_pos hc_base_pos
    let hα_wd : 0 < ntkOutputRatio vNormSq_wd cSq_wd := by
      have hc_wd_pos : 0 < cSq_wd := by
        rw [cSq_of_sharpness_eq hlam₁ hnReal hS_wd_eq]
        exact div_pos (mul_pos hnReal hS_wd_pos) hlam₁
      exact div_pos (hv_base_pos.trans_le hv_le) hc_wd_pos
    let μ_base := Matrix.rankOneAddEig hlam hb hα_base
    let μ_wd := Matrix.rankOneAddEig hlam hb hα_wd
    let qTil_base := fun i ↦ Q *ᵥ Matrix.rankOneAddEigenvector lam b (μ_base i)
    let qTil_wd := fun i ↦ Q *ᵥ Matrix.rankOneAddEigenvector lam b (μ_wd i)
    matrixTopEigenvalue (isHermitian_empiricalNTK J_wd) ≤ S_wd + εR ∧
      cSq_wd < cSq_base ∧
      ntkOutputRatio vNormSq_base cSq_base < ntkOutputRatio vNormSq_wd cSq_wd ∧
      (∀ i : Fin n,
        rankOneNTK X yHat cSq_base vNormSq_base *ᵥ qTil_base i =
          (cSq_base * μ_base i) • qTil_base i) ∧
      (∀ i : Fin n,
        rankOneNTK X yHat cSq_wd vNormSq_wd *ᵥ qTil_wd i =
          (cSq_wd * μ_wd i) • qTil_wd i) ∧
      (∀ i ≠ j₂, |qTil_base i ⬝ᵥ yHat| < |qTil_base j₂ ⬝ᵥ yHat|) ∧
      (∀ i ≠ j₁, |qTil_wd i ⬝ᵥ yHat| < |qTil_wd j₁ ⬝ᵥ yHat|) ∧
      j₁ < j₂ := by
  have hc_wd_pos : 0 < cSq_wd := by
    rw [cSq_of_sharpness_eq hlam₁ hnReal hS_wd_eq]
    exact div_pos (mul_pos hnReal hS_wd_pos) hlam₁
  have hc_lt : cSq_wd < cSq_base :=
    cSq_lt_of_sharpness_lt hS_lt hlam₁ hnReal hS_wd_eq hS_base_eq
  have hc_base_pos : 0 < cSq_base := hc_wd_pos.trans hc_lt
  have hα_lt : ntkOutputRatio vNormSq_base cSq_base < ntkOutputRatio vNormSq_wd cSq_wd :=
    ntkOutputRatio_strict_increase hc_wd_pos hc_lt hv_base_pos hv_le
  have hα_base : 0 < ntkOutputRatio vNormSq_base cSq_base :=
    div_pos hv_base_pos hc_base_pos
  have hα_wd : 0 < ntkOutputRatio vNormSq_wd cSq_wd :=
    div_pos (hv_base_pos.trans_le hv_le) hc_wd_pos
  have hntk_bound := ntk_maxEigenvalue_le_of_hessian_le J_wd hR hH_eq hH hS_wd_bound hR_bound
  have heig_base := (rankOneNTK_mulVec_eigenvector X yHat hc_base_pos hv_base_pos
    hX hQ hb_eq hlam hb).1
  have heig_wd := (rankOneNTK_mulVec_eigenvector X yHat hc_wd_pos (hv_base_pos.trans_le hv_le)
    hX hQ hb_eq hlam hb).1
  have halign := lemma_ntk_connection_alignment_shift hlam hb hyHat hQ hb_eq hk hj₁₂ hj₂k
    hε₁ hε₂ hα_base hα_wd hband_base hband_wd hx₁ hx₁_lo hx₁_hi hsec₁_lo hsec₁_hi hden₁
    hx₂ hx₂_lo hx₂_hi hsec₂_lo hsec₂_hi hden₂
  dsimp only at heig_base heig_wd halign ⊢
  exact ⟨hntk_bound, hc_lt, hα_lt, heig_base, heig_wd, halign.2.1, halign.2.2.1, hj₁₂⟩

/-- Concrete non-vacuity witness on `Fin 5`: lowering the EoS sharpness threshold from
`S_base = 1 / 10` to `S_wd = 1 / 60` (with `λ₁ = 1`, `n = 1`, `‖v‖² = 1`) inflates `α` from
`10` to `60` and shifts the unique maximally aligned rank-1 NTK eigenvector strictly from `j₂ = 2`
to `j₁ = 1`. -/
theorem ntkAlignment_finFive_nonvacuity_witness :
    let lam : Fin 5 → ℝ := ![100, 20, 4, 1, 1 / 2]
    let b : Fin 5 → ℝ :=
      ![1 / 10, 1 / 10, 1 / 10, Real.sqrt (97 / 200), Real.sqrt (97 / 200)]
    ∃ (hlam : StrictAnti lam) (hb : ∀ l, b l ≠ 0),
      let α_base := ntkOutputRatio 1 (1 / 10)
      let α_wd := ntkOutputRatio 1 (1 / 60)
      let μ_base := Matrix.rankOneAddEig hlam hb
        (by norm_num [ntkOutputRatio_def] : 0 < ntkOutputRatio 1 (1 / 10))
      let μ_wd := Matrix.rankOneAddEig hlam hb
        (by norm_num [ntkOutputRatio_def] : 0 < ntkOutputRatio 1 (1 / 60))
      α_base < α_wd ∧
        (∀ i : Fin 5, i ≠ 2 →
          |Matrix.rankOneAddEigenvector lam b (μ_base i) ⬝ᵥ b| <
            |Matrix.rankOneAddEigenvector lam b (μ_base 2) ⬝ᵥ b|) ∧
        (∀ i : Fin 5, i ≠ 1 →
          |Matrix.rankOneAddEigenvector lam b (μ_wd i) ⬝ᵥ b| <
            |Matrix.rankOneAddEigenvector lam b (μ_wd 1) ⬝ᵥ b|) := by
  obtain ⟨hlam, hb, h21, h10, _⟩ := Matrix.rankOneAdd_finFive_band_shift_witness
  have hα_base : ntkOutputRatio 1 (1 / 10) = 10 := by norm_num [ntkOutputRatio_def]
  have hα_wd : ntkOutputRatio 1 (1 / 60) = 60 := by norm_num [ntkOutputRatio_def]
  refine ⟨hlam, hb, ?_, ?_, ?_⟩
  · exact ntkOutputRatio_strict_increase (by norm_num) (by norm_num) (by norm_num) le_rfl
  · intro i hi
    simpa only [hα_base] using h21 i hi
  · intro i hi
    simpa only [hα_wd] using h10 i hi

end StabilityChain

end

end Papers.arxiv_2605_16622
