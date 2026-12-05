module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Xu, Pierfrancesco Beneventano, Isaac
   Chuang, Liu Ziyin, "Does SGD Seek Flatness or Sharpness? An Exactly Solvable Model",
   arXiv:2602.05065 (v1), https://arxiv.org/abs/2602.05065. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05065.Defs
public import Papers.arxiv_2602_05065.GeneralTheory
public import Papers.arxiv_2602_05065.VariationalTheory
public import Papers.arxiv_2602_05065.HessianSpectrum
public import Papers.arxiv_2602_05065.MinSharpnessAndSGD
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Shared Spectral, Matrix-Order, and Real-Power Helpers for Deep Linear Corollaries

This module provides reusable spectral, Loewner matrix-order, nuclear-norm, real-power, and
rank-deficient counterexample helper lemmas supporting the corollary modules of Xu, Beneventano,
Chuang, and Ziyin, *Does SGD Seek Flatness or Sharpness? An Exactly Solvable Model*
(`arXiv:2602.05065v1`), under standard Lean axioms.

## Main declarations

- **Matrix trace, Loewner order, and `CFC.sqrt` helpers**: `posSemidef_trace_nonneg`,
  `trace_le_of_le`, `trace_mul_le_trace_mul_of_le`, `posSemidef_mul_transpose'`,
  `cfc_sqrt_transpose`, `rank_pos_of_ne_zero'`, `isHermitian_spectral_decomp`,
  `conj_diag_mul_conj_diag'`, `dotProduct_transpose_mulVec'`, `posSemidef_conj_diagonal'`,
  `posDef_conj_diagonal'`, `sqrt_conj_diagonal'`, `inv_conj_diagonal'`, `trace_conj_diagonal'`,
  `cfc_sqrt_diagonal`, `cfc_sqrt_diag2`, `inv_diagonal_ne_zero`, `cfc_sqrt_smul`,
  `cfc_sqrt_trace_mul_transpose_eq_nuclearNorm`, `norm_toLp_e1`, `sqrt_le_sqrt_of_posSemidef`,
  `effectiveTeacher_mul_transpose`, `stdFrame'`, `stdFrame'_transpose_mul_self`.
- **Eigenvalue, condition-number, and nuclear-norm bounds**: `minEig_mul_dotProduct_le`,
  `smul_one_le_of_isHermitian`, `minEig_conj_diagonal`, `minEig_diagonal`, `maxEig_diagonal`,
  `maxEig_conj_diagonal`, `maxEigOn_le_trace`, `posDef_inv_and_sqrt_eq`,
  `maxEig_inv_eq_inv_minEig`, `trace_posDef_bounds`, `sqrt_maxEig_le_trace_sqrt`,
  `inv_mul_sqrt_eq_inv_sqrt`, `inv_sqrt_minEig_le_trace_inv_mul_sqrt`, `sqrt_inv_eq_inv_mul_sqrt`,
  `nuclearNorm_sqrt_mul_le`.
- **Real-power and rank-deficient example helpers**: `min_le_rpow`, `rpow_le_max`,
  `min_inv_le_rpow_neg`, `rpow_neg_le_max_inv`, `rpow_cancel_two`, `rpow_cancel_three`,
  `rpow_sqrt_mul`, `rpow_sq_eq`, `inv_one_add_inv_pow`, `rank_deficient_example_props`.

## Source correspondence

- `main.tex` (arXiv:2602.05065v1): supporting spectral,
  operator-monotone square-root, and real-exponent estimates for Corollary 1 (`964-1012`),
  Corollary 2 (`1014-1022`), and Corollary 3 (`1056-1126`).

## Formalization Notes

- `rank_deficient_example_props` packages the shared rank-deficient witness
  `V = ![![1], ![0]]`, `Sx = 1`, `Seps σ = diag(σ^2, 1)` used in Erratum 3(ii) and Corollary 3.
-/

public section

namespace Papers.arxiv_2602_05065

open Matrix
open scoped MatrixOrder

/-! ### Spectral, matrix-order, and real-power helpers -/

lemma posSemidef_trace_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) : 0 ≤ M.trace := by
  have htr : M.trace = ∑ i : Fin n, hM.isHermitian.eigenvalues i := by
    simpa using hM.isHermitian.trace_eq_sum_eigenvalues
  exact htr ▸ Finset.sum_nonneg fun i _ ↦ hM.eigenvalues_nonneg i

lemma trace_le_of_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hAB : A ≤ B) :
    A.trace ≤ B.trace := by
  have hnn := posSemidef_trace_nonneg (Matrix.le_iff.mp hAB)
  rw [Matrix.trace_sub] at hnn; linarith

lemma trace_mul_le_trace_mul_of_le {n : ℕ} [NeZero n]
    {A B C : Matrix (Fin n) (Fin n) ℝ} (hAB : A ≤ B) (hC : C.PosSemidef) :
    (C * A).trace ≤ (C * B).trace := by
  have hpsd : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  obtain ⟨i, hi⟩ := exists_eigenvalue_eq_minEig hC.isHermitian
  have hmin : 0 ≤ minEig hC.isHermitian := hi ▸ hC.eigenvalues_nonneg i
  have hbd := (trace_mul_bounds_of_posSemidef hC.isHermitian hpsd).1
  have hnn : 0 ≤ minEig hC.isHermitian * (B - A).trace :=
    mul_nonneg hmin (posSemidef_trace_nonneg hpsd)
  simp only [Matrix.mul_sub, Matrix.trace_sub] at hbd hnn; linarith

lemma posSemidef_mul_transpose' {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (A * Aᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose A

lemma cfc_sqrt_transpose {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  have hH : (CFC.sqrt S).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.isHermitian.eq

lemma rank_pos_of_ne_zero' {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} (hM : M ≠ 0) :
    0 < M.rank := by
  obtain ⟨L, R', σ, _, _, _, hSVD⟩ := Matrix.exists_compactSVD_pos M
  by_contra h0; have hr0 : M.rank = 0 := by omega
  apply hM; rw [hSVD]; ext i j; simp only [Matrix.mul_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun k _ ↦ absurd k.isLt (by omega)

lemma isHermitian_spectral_decomp {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) :
    let U : Matrix (Fin p) (Fin p) ℝ := (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
    U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ A = U * Matrix.diagonal hA.eigenvalues * Uᵀ :=
  ⟨by simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2,
   by simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2,
   by simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem⟩

lemma conj_diag_mul_conj_diag' {n d : ℕ} (Q : Matrix (Fin n) (Fin d) ℝ)
    (hQtQ : Qᵀ * Q = 1) (u v : Fin d → ℝ) :
    (Q * Matrix.diagonal u * Qᵀ) * (Q * Matrix.diagonal v * Qᵀ) =
      Q * Matrix.diagonal (fun i ↦ u i * v i) * Qᵀ := by
  calc _ = Q * Matrix.diagonal u * (Qᵀ * Q) * Matrix.diagonal v * Qᵀ := by
        simp only [Matrix.mul_assoc]
    _ = Q * (Matrix.diagonal u * Matrix.diagonal v) * Qᵀ := by
        rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.diagonal_mul_diagonal]

lemma dotProduct_transpose_mulVec' {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (u : α → ℝ) (v : β → ℝ) : (Aᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

lemma posSemidef_conj_diagonal' {n d : ℕ} (Q : Matrix (Fin n) (Fin d) ℝ)
    (v : Fin d → ℝ) (hv : ∀ i, 0 ≤ v i) : (Q * Matrix.diagonal v * Qᵀ).PosSemidef := by
  have hsq : Matrix.diagonal (fun i ↦ Real.sqrt (v i)) *
      Matrix.diagonal (fun i ↦ Real.sqrt (v i)) = Matrix.diagonal v := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; exact Real.mul_self_sqrt (hv i)
  have hfac : Q * Matrix.diagonal v * Qᵀ =
      (Q * Matrix.diagonal (fun i ↦ Real.sqrt (v i))) *
        (Q * Matrix.diagonal (fun i ↦ Real.sqrt (v i)))ᴴ := by
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _) Qᵀ, hsq]
  exact hfac ▸ Matrix.posSemidef_self_mul_conjTranspose _

lemma posDef_conj_diagonal' {n d : ℕ} (Q : Matrix (Fin n) (Fin d) ℝ)
    (hQQt : Q * Qᵀ = 1) (v : Fin d → ℝ) (hv : ∀ i, 0 < v i) :
    (Q * Matrix.diagonal v * Qᵀ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(posSemidef_conj_diagonal' Q v fun i ↦ (hv i).le).isHermitian, fun x hx ↦ ?_⟩
  set w : Fin d → ℝ := Qᵀ *ᵥ x
  have hquad : star x ⬝ᵥ ((Q * Matrix.diagonal v * Qᵀ) *ᵥ x) =
      ∑ i : Fin d, v i * (w i * w i) := by
    rw [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← dotProduct_transpose_mulVec']; simp only [dotProduct, Matrix.mulVec_diagonal, w]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hw0 : w ≠ 0 := fun h ↦ hx (by
    have := congrArg (Q *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec, Matrix.mulVec_zero] at this)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw0; rw [hquad]
  exact lt_of_lt_of_le (mul_pos (hv i₀) (mul_self_pos.mpr hi₀))
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hv i).le (mul_self_nonneg (w i)))
      (Finset.mem_univ i₀))

lemma sqrt_conj_diagonal' {n d : ℕ} (Q : Matrix (Fin n) (Fin d) ℝ) (hQtQ : Qᵀ * Q = 1)
    (v : Fin d → ℝ) (hv : ∀ i, 0 ≤ v i) :
    CFC.sqrt (Q * Matrix.diagonal v * Qᵀ) =
      Q * Matrix.diagonal (fun i ↦ Real.sqrt (v i)) * Qᵀ := by
  rw [CFC.sqrt_eq_iff _ _ (posSemidef_conj_diagonal' Q v hv).nonneg
    (posSemidef_conj_diagonal' Q _ fun i ↦ Real.sqrt_nonneg _).nonneg,
    conj_diag_mul_conj_diag' Q hQtQ]
  rw [show (fun i ↦ Real.sqrt (v i) * Real.sqrt (v i)) = v from
    funext fun i ↦ Real.mul_self_sqrt (hv i)]

lemma inv_conj_diagonal' {n d : ℕ} (Q : Matrix (Fin n) (Fin d) ℝ)
    (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1) (v : Fin d → ℝ) (hv : ∀ i, v i ≠ 0) :
    (Q * Matrix.diagonal v * Qᵀ)⁻¹ = Q * Matrix.diagonal (fun i ↦ (v i)⁻¹) * Qᵀ := by
  apply Matrix.inv_eq_right_inv; rw [conj_diag_mul_conj_diag' Q hQtQ]
  rw [show (fun i ↦ v i * (v i)⁻¹) = fun _ ↦ (1 : ℝ) from funext fun i ↦ mul_inv_cancel₀ (hv i),
    Matrix.diagonal_one, Matrix.mul_one, hQQt]

lemma trace_conj_diagonal' {n d : ℕ} (Q : Matrix (Fin n) (Fin d) ℝ)
    (hQtQ : Qᵀ * Q = 1) (v : Fin d → ℝ) :
    (Q * Matrix.diagonal v * Qᵀ).trace = ∑ i : Fin d, v i := by
  rw [Matrix.trace_mul_cycle, hQtQ, Matrix.one_mul, Matrix.trace_diagonal]

lemma cfc_sqrt_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ Real.sqrt (d i)) := by
  rw [CFC.sqrt_eq_iff _ _ (Matrix.PosSemidef.diagonal hd).nonneg
    (Matrix.PosSemidef.diagonal fun i ↦ Real.sqrt_nonneg (d i)).nonneg,
    Matrix.diagonal_mul_diagonal]
  congr 1; funext i; exact Real.mul_self_sqrt (hd i)

lemma cfc_sqrt_diag2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    CFC.sqrt (Matrix.diagonal ![a, b]) = Matrix.diagonal ![Real.sqrt a, Real.sqrt b] := by
  rw [cfc_sqrt_diagonal (fun i ↦ by fin_cases i <;> [exact ha; exact hb])]
  congr 1; funext i; fin_cases i <;> simp

lemma inv_diagonal_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  apply Matrix.inv_eq_right_inv; rw [Matrix.diagonal_mul_diagonal]
  rw [show (fun i ↦ d i * (d i)⁻¹) = fun _ ↦ (1 : ℝ) from funext fun i ↦ mul_inv_cancel₀ (hd i),
    Matrix.diagonal_one]

lemma cfc_sqrt_smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) : CFC.sqrt (c • M) = Real.sqrt c • CFC.sqrt M := by
  have h2 : (Real.sqrt c • CFC.sqrt M).PosSemidef :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).smul (Real.sqrt_nonneg c)
  rw [CFC.sqrt_eq_iff _ _ (hM.smul hc).nonneg h2.nonneg, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Real.mul_self_sqrt hc, CFC.sqrt_mul_sqrt_self M hM.nonneg]

lemma cfc_sqrt_trace_mul_transpose_eq_nuclearNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) : (CFC.sqrt (A * Aᵀ)).trace = Matrix.nuclearNorm A := by
  obtain ⟨L, R', σ, hL, hR', hσ, hSVD⟩ := Matrix.exists_compactSVD_pos A
  have hR : R'ᵀ * (R'ᵀ)ᵀ = 1 := by simpa using hR'
  rw [sqrt_mul_transpose_of_svd hL hR (fun i ↦ (hσ i).le) hSVD,
    nuclearNorm_of_svd_right hL hR (fun i ↦ (hσ i).le) hSVD, trace_conj_diagonal' L hL σ]

lemma norm_toLp_e1 {n : ℕ} {v : Fin n → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hsq : ∑ i : Fin n, v i ^ 2 = a ^ 2) : ‖WithLp.toLp 2 v‖ = a := by
  have h : ‖WithLp.toLp 2 v‖ ^ 2 = a ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simpa [Real.norm_eq_abs, sq_abs] using hsq
  nlinarith [norm_nonneg (WithLp.toLp 2 v)]

lemma minEig_mul_dotProduct_le {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (v : Fin n → ℝ) : minEig hM * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) := by
  obtain ⟨hUU, _, hSpec⟩ := isHermitian_spectral_decomp hM
  set U : Matrix (Fin n) (Fin n) ℝ := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set w : Fin n → ℝ := Uᵀ *ᵥ v
  have hquad : v ⬝ᵥ (M *ᵥ v) = ∑ i : Fin n, hM.eigenvalues i * (w i * w i) := by
    conv_lhs => rw [hSpec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← dotProduct_transpose_mulVec']; simp only [w, dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnorm : w ⬝ᵥ w = v ⬝ᵥ v := by
    dsimp only [w]; rw [dotProduct_transpose_mulVec', Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  rw [hquad, ← hnorm, dotProduct, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (minEig_le_eigenvalue hM i) (mul_self_nonneg (w i))

lemma smul_one_le_of_isHermitian {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : minEig hM • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hM.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)), fun v ↦ ?_⟩
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]; linarith [minEig_mul_dotProduct_le hM v]

lemma minEig_conj_diagonal {n d : ℕ} [NeZero n] [NeZero d]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (Q : Matrix (Fin n) (Fin d) ℝ) (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    (lam : Fin d → ℝ) (hMeq : M = Q * Matrix.diagonal lam * Qᵀ) :
    minEig hM = Finset.univ.inf' Finset.univ_nonempty lam := by
  subst hMeq; apply le_antisymm
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty lam
    have h1 : (Q *ᵥ Pi.single i₀ 1) ⬝ᵥ (Q *ᵥ Pi.single i₀ 1) = 1 := by
      rw [← dotProduct_transpose_mulVec', Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec]
      simp [dotProduct, Pi.single_apply]
    have h2 : (Q *ᵥ Pi.single i₀ 1) ⬝ᵥ
        ((Q * Matrix.diagonal lam * Qᵀ) *ᵥ (Q *ᵥ Pi.single i₀ 1)) = lam i₀ := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← dotProduct_transpose_mulVec', Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec]
      simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
    have h := minEig_mul_dotProduct_le hM (Q *ᵥ Pi.single i₀ 1)
    rw [h1, h2, mul_one, ← hi₀] at h; exact h
  · obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_minEig hM
    set v : Fin n → ℝ := ⇑(hM.eigenvectorBasis i₀)
    have hsq : ‖hM.eigenvectorBasis i₀‖ ^ 2 = 1 := by
      rw [hM.eigenvectorBasis.orthonormal.1 i₀]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hsq
    have hv1 : v ⬝ᵥ v = 1 := by simpa [v, dotProduct, sq] using hsq
    have hvM : v ⬝ᵥ ((Q * Matrix.diagonal lam * Qᵀ) *ᵥ v) = minEig hM := by
      simpa [v, hi₀] using (hM.eigenvalues_eq i₀).symm
    have hq : v ⬝ᵥ ((Q * Matrix.diagonal lam * Qᵀ) *ᵥ v) =
        ∑ i : Fin d, lam i * ((Qᵀ *ᵥ v) i * (Qᵀ *ᵥ v) i) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← dotProduct_transpose_mulVec']
      simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hn : (Qᵀ *ᵥ v) ⬝ᵥ (Qᵀ *ᵥ v) = 1 := by
      rw [dotProduct_transpose_mulVec', Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec, hv1]
    rw [← hvM, hq]
    calc Finset.univ.inf' Finset.univ_nonempty lam
        = Finset.univ.inf' Finset.univ_nonempty lam *
            ∑ i : Fin d, (Qᵀ *ᵥ v) i * (Qᵀ *ᵥ v) i := by
          simpa [dotProduct] using (mul_one _).symm.trans (congrArg (_ * ·) hn.symm)
      _ = ∑ i : Fin d, Finset.univ.inf' Finset.univ_nonempty lam *
            ((Qᵀ *ᵥ v) i * (Qᵀ *ᵥ v) i) := Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (Finset.inf'_le lam (Finset.mem_univ i)) (mul_self_nonneg _)

lemma minEig_diagonal {n : ℕ} [NeZero n] (d : Fin n → ℝ) :
    minEig (Matrix.isHermitian_diagonal d) = Finset.univ.inf' Finset.univ_nonempty d :=
  minEig_conj_diagonal _ 1 (by simp) (by simp) d (by simp)

lemma maxEig_diagonal {n : ℕ} [NeZero n] (d : Fin n → ℝ) :
    maxEig (Matrix.isHermitian_diagonal d) = Finset.univ.sup' Finset.univ_nonempty d := by
  rw [← maxEigOn_eq_maxEig, maxEigOn_diagonal]

lemma maxEig_conj_diagonal {n d : ℕ} [NeZero n] [NeZero d]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (Q : Matrix (Fin n) (Fin d) ℝ) (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    (lam : Fin d → ℝ) (hMeq : M = Q * Matrix.diagonal lam * Qᵀ) :
    maxEig hM = Finset.univ.sup' Finset.univ_nonempty lam := by
  subst hMeq; rw [← maxEigOn_eq_maxEig,
    maxEigOn_conj_orthogonal Q (Matrix.isHermitian_diagonal lam) hQtQ hQQt, maxEigOn_diagonal]

lemma maxEigOn_le_trace {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {H : Matrix α α ℝ} (hH : H.PosSemidef) : maxEigOn hH.isHermitian ≤ H.trace := by
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_maxEigOn hH.isHermitian
  have htr : H.trace = ∑ i : α, hH.isHermitian.eigenvalues i := by
    simpa using hH.isHermitian.trace_eq_sum_eigenvalues
  rw [htr, ← hi₀]
  exact Finset.single_le_sum (fun i _ ↦ hH.eigenvalues_nonneg i) (Finset.mem_univ i₀)

lemma posDef_inv_and_sqrt_eq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    let U : Matrix (Fin n) (Fin n) ℝ :=
      (hS.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    let lam := hS.isHermitian.eigenvalues
    U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ S⁻¹ = U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ ∧
      CFC.sqrt S = U * Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * Uᵀ := by
  obtain ⟨hUU, hUtU, hSpec⟩ := isHermitian_spectral_decomp hS.isHermitian
  refine ⟨hUU, hUtU, ?_, ?_⟩
  · conv_lhs => rw [hSpec]
    exact inv_conj_diagonal' _ hUtU hUU _ fun i ↦ (hS.eigenvalues_pos i).ne'
  · conv_lhs => rw [hSpec]
    exact sqrt_conj_diagonal' _ hUtU _ fun i ↦ (hS.eigenvalues_pos i).le

lemma maxEig_inv_eq_inv_minEig {n : ℕ} [NeZero n] {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) : maxEig hS.inv.isHermitian = (minEig hS.isHermitian)⁻¹ := by
  obtain ⟨hUU, hUtU, hSinv, _⟩ := posDef_inv_and_sqrt_eq hS
  rw [maxEig_conj_diagonal hS.inv.isHermitian _ hUtU hUU _ hSinv]; apply le_antisymm
  · rw [Finset.sup'_le_iff]; exact fun i _ ↦
      (inv_le_inv₀ (hS.eigenvalues_pos i) (minEig_pos_of_posDef hS)).mpr
        (minEig_le_eigenvalue hS.isHermitian i)
  · obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_minEig hS.isHermitian
    exact hi₀ ▸ Finset.le_sup' (fun i ↦ (hS.isHermitian.eigenvalues i)⁻¹) (Finset.mem_univ i₀)

lemma trace_posDef_bounds {n : ℕ} [NeZero n] {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) :
    minEig hS.isHermitian ≤ S.trace ∧ maxEig hS.isHermitian ≤ S.trace ∧
      S.trace ≤ (n : ℝ) * maxEig hS.isHermitian := by
  have htr : S.trace = ∑ i : Fin n, hS.isHermitian.eigenvalues i := by
    simpa using hS.isHermitian.trace_eq_sum_eigenvalues
  obtain ⟨i₀⟩ := Finset.univ_nonempty (α := Fin n)
  obtain ⟨i₁, hi₁⟩ := exists_eigenvalue_eq_maxEig hS.isHermitian
  refine ⟨htr ▸ le_trans (minEig_le_eigenvalue hS.isHermitian i₀) (Finset.single_le_sum
      (fun i _ ↦ (hS.eigenvalues_pos i).le) (Finset.mem_univ i₀)),
    htr ▸ hi₁ ▸ Finset.single_le_sum (fun i _ ↦ (hS.eigenvalues_pos i).le) (Finset.mem_univ i₁),
    ?_⟩
  rw [htr]
  calc ∑ i : Fin n, hS.isHermitian.eigenvalues i
      ≤ ∑ _i : Fin n, maxEig hS.isHermitian :=
        Finset.sum_le_sum fun i _ ↦ eigenvalue_le_maxEig hS.isHermitian i
    _ = (n : ℝ) * maxEig hS.isHermitian := by simp

lemma sqrt_maxEig_le_trace_sqrt {n : ℕ} [NeZero n] {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) : Real.sqrt (maxEig hS.isHermitian) ≤ (CFC.sqrt S).trace := by
  obtain ⟨_, hUtU, _, hsqrt⟩ := posDef_inv_and_sqrt_eq hS
  rw [hsqrt, trace_conj_diagonal' _ hUtU]
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_maxEig hS.isHermitian
  exact hi₀ ▸ Finset.single_le_sum (fun i _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ i₀)

lemma inv_mul_sqrt_eq_inv_sqrt {x : ℝ} (hx : 0 < x) :
    x⁻¹ * Real.sqrt x = (Real.sqrt x)⁻¹ := by
  have hp : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  calc x⁻¹ * Real.sqrt x = (Real.sqrt x * Real.sqrt x)⁻¹ * Real.sqrt x := by
        rw [Real.mul_self_sqrt hx.le]
    _ = (Real.sqrt x)⁻¹ := by field_simp [hp.ne']

lemma inv_sqrt_minEig_le_trace_inv_mul_sqrt {n : ℕ} [NeZero n]
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    (Real.sqrt (minEig hS.isHermitian))⁻¹ ≤ (S⁻¹ * CFC.sqrt S).trace := by
  set U : Matrix (Fin n) (Fin n) ℝ :=
    (hS.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  obtain ⟨_, hUtU, hSinv, hsqrt⟩ := posDef_inv_and_sqrt_eq hS
  have hmul : S⁻¹ * CFC.sqrt S =
      U * Matrix.diagonal (fun i ↦ (Real.sqrt (hS.isHermitian.eigenvalues i))⁻¹) * Uᵀ := by
    rw [hSinv, hsqrt, conj_diag_mul_conj_diag' U hUtU]
    congr 3; funext i; exact inv_mul_sqrt_eq_inv_sqrt (hS.eigenvalues_pos i)
  rw [hmul, trace_conj_diagonal' U hUtU]
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_minEig hS.isHermitian
  exact hi₀ ▸ Finset.single_le_sum (fun i _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Finset.mem_univ i₀)

lemma sqrt_inv_eq_inv_mul_sqrt {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    CFC.sqrt S⁻¹ = S⁻¹ * CFC.sqrt S := by
  set U : Matrix (Fin n) (Fin n) ℝ :=
    (hS.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  obtain ⟨_, hUtU, hSinv, hsqrt⟩ := posDef_inv_and_sqrt_eq hS
  have hsqrt_inv : CFC.sqrt S⁻¹ =
      U * Matrix.diagonal (fun i ↦ Real.sqrt (hS.isHermitian.eigenvalues i)⁻¹) * Uᵀ := by
    rw [hSinv]; exact sqrt_conj_diagonal' U hUtU _ fun i ↦ inv_nonneg.mpr (hS.eigenvalues_pos i).le
  rw [hsqrt_inv, hSinv, hsqrt, conj_diag_mul_conj_diag' U hUtU]
  congr 3; funext i; rw [Real.sqrt_inv, inv_mul_sqrt_eq_inv_sqrt (hS.eigenvalues_pos i)]

lemma nuclearNorm_sqrt_mul_le {m n : ℕ} [NeZero m]
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.nuclearNorm (CFC.sqrt S * A) ≤
      Real.sqrt (maxEig hS.isHermitian) * Matrix.nuclearNorm A := by
  classical
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨G, hG_norm, hG_tr⟩ := Matrix.exists_polar_factor_trace_eq (CFC.sqrt S * A)
  have hsqrtT : (CFC.sqrt S)ᵀ = CFC.sqrt S := cfc_sqrt_transpose S
  have hop : ‖CFC.sqrt S * G‖ ≤ Real.sqrt (maxEig hS.isHermitian) := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    set v := G.toEuclideanLin x
    have hlin : (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (CFC.sqrt S * G) x =
        (CFC.sqrt S).toEuclideanLin v := by
      simp [v, Matrix.toEuclideanLin, Matrix.toLpLin_mul (q := 2) (r := 2)]
    have hv_norm : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    have hSv : ‖(CFC.sqrt S).toEuclideanLin v‖ ^ 2 =
        ((CFC.sqrt S) *ᵥ v.ofLp) ⬝ᵥ ((CFC.sqrt S) *ᵥ v.ofLp) := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq, Matrix.toEuclideanLin]
    have hquad : ((CFC.sqrt S) *ᵥ v.ofLp) ⬝ᵥ ((CFC.sqrt S) *ᵥ v.ofLp) =
        v.ofLp ⬝ᵥ (S *ᵥ v.ofLp) := by
      rw [← dotProduct_transpose_mulVec', Matrix.mulVec_mulVec, hsqrtT,
        CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg, dotProduct_comm]
    have hv_le : ‖v‖ ≤ ‖x‖ :=
      (((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) G).le_opNorm x).trans
        (mul_le_of_le_one_left (norm_nonneg x) hG_norm)
    have hmax_nn : 0 ≤ maxEig hS.isHermitian := (maxEig_pos_of_posDef hS).le
    have hsq :
        ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (CFC.sqrt S * G) x‖ ^ 2 ≤
          (Real.sqrt (maxEig hS.isHermitian) * ‖x‖) ^ 2 := by
      rw [hlin, hSv, hquad]
      calc v.ofLp ⬝ᵥ (S *ᵥ v.ofLp)
          ≤ maxEig hS.isHermitian * (v.ofLp ⬝ᵥ v.ofLp) :=
            (dotProduct_mulVec_le_maxEigOn _ _).trans_eq (by rw [maxEigOn_eq_maxEig])
        _ = maxEig hS.isHermitian * ‖v‖ ^ 2 := by rw [hv_norm]
        _ ≤ maxEig hS.isHermitian * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv_le 2) hmax_nn
        _ = (Real.sqrt (maxEig hS.isHermitian) * ‖x‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hmax_nn]
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))
  calc Matrix.nuclearNorm (CFC.sqrt S * A) = (Gᵀ * (CFC.sqrt S * A)).trace := hG_tr.symm
    _ = ((CFC.sqrt S * G)ᵀ * A).trace := by rw [Matrix.transpose_mul, hsqrtT, Matrix.mul_assoc]
    _ ≤ |((CFC.sqrt S * G)ᵀ * A).trace| := le_abs_self _
    _ ≤ ‖CFC.sqrt S * G‖ * Matrix.nuclearNorm A :=
        Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm (CFC.sqrt S * G) A
    _ ≤ Real.sqrt (maxEig hS.isHermitian) * Matrix.nuclearNorm A :=
        mul_le_mul_of_nonneg_right hop (Matrix.nuclearNorm_nonneg A)

lemma min_le_rpow {a e : ℝ} (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e ≤ 1) : min a 1 ≤ a ^ e := by
  by_cases h : a ≤ 1
  · rw [min_eq_left h]
    exact (Real.rpow_one a).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge ha h he1)
  · push Not at h; rw [min_eq_right h.le]
    exact (Real.rpow_zero a).symm.trans_le (Real.rpow_le_rpow_of_exponent_le h.le he0)

lemma rpow_le_max {a e : ℝ} (ha : 0 ≤ a) (he0 : 0 ≤ e) (he1 : e ≤ 1) : a ^ e ≤ max a 1 :=
  (Real.rpow_le_rpow ha (le_max_left a 1) he0).trans
    ((Real.rpow_le_rpow_of_exponent_le (le_max_right a 1) he1).trans_eq (Real.rpow_one _))

lemma min_inv_le_rpow_neg {a e : ℝ} (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    min a⁻¹ 1 ≤ a ^ (-e) := by
  rw [Real.rpow_neg ha.le, ← Real.inv_rpow ha.le]; exact min_le_rpow (inv_pos.mpr ha) he0 he1

lemma rpow_neg_le_max_inv {a e : ℝ} (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    a ^ (-e) ≤ max a⁻¹ 1 := by
  rw [Real.rpow_neg ha.le, ← Real.inv_rpow ha.le]
  exact rpow_le_max (inv_nonneg.mpr ha.le) he0 he1

lemma rpow_cancel_two {x a b : ℝ} (hx : 0 < x) (hab : a + b = 0) : x ^ a * x ^ b = 1 := by
  rw [← Real.rpow_add hx, hab, Real.rpow_zero]

lemma rpow_cancel_three {x a b c : ℝ} (hx : 0 < x) (habc : a + b + c = 0) :
    x ^ a * x ^ b * x ^ c = 1 := by
  rw [← Real.rpow_add hx, ← Real.rpow_add hx, habc, Real.rpow_zero]

lemma rpow_sqrt_mul {a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a * b) ^ e = a ^ (e / 2) * b ^ e := by
  rw [Real.mul_rpow (Real.sqrt_nonneg _) hb, Real.sqrt_eq_rpow, ← Real.rpow_mul ha]; congr 2; ring

lemma rpow_sq_eq {a e : ℝ} (ha : 0 ≤ a) : (a ^ 2) ^ e = a ^ (2 * e) := by
  rw [← Real.rpow_two, ← Real.rpow_mul ha]

lemma inv_one_add_inv_pow {t e₁ e₂ : ℝ} (ht : 0 < t) :
    (1 + t⁻¹) ^ e₁ * (1 + (t⁻¹) ^ 2) ^ e₂ =
      (1 + t) ^ e₁ * (1 + t ^ 2) ^ e₂ * t ^ (-e₁ - 2 * e₂) := by
  have h1 : 1 + t⁻¹ = (1 + t) * t⁻¹ := by field_simp [ht.ne']; ring
  have h2 : 1 + (t⁻¹) ^ 2 = (1 + t ^ 2) * (t ^ 2)⁻¹ := by field_simp [ht.ne']; ring
  rw [h1, h2, Real.mul_rpow (by positivity) (inv_nonneg.mpr ht.le),
    Real.mul_rpow (by positivity) (inv_nonneg.mpr (sq_nonneg t)),
    show (t ^ 2)⁻¹ = t ^ (-2 : ℝ) by rw [Real.rpow_neg ht.le, Real.rpow_two],
    show t⁻¹ = t ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
    ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le]
  calc ((1 + t) ^ e₁ * t ^ (-1 * e₁)) * ((1 + t ^ 2) ^ e₂ * t ^ (-2 * e₂))
      = (1 + t) ^ e₁ * (1 + t ^ 2) ^ e₂ * (t ^ (-1 * e₁) * t ^ (-2 * e₂)) := by ring
    _ = _ := by rw [← Real.rpow_add ht]; congr 2; ring

lemma sqrt_le_sqrt_of_posSemidef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hAB : A ≤ B) : CFC.sqrt A ≤ CFC.sqrt B := by
  have hDiff : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hB : B.PosSemidef := (show B = A + (B - A) by abel) ▸ hA.add hDiff
  set RA := CFC.sqrt A; set RB := CFC.sqrt B; set S := RB - RA
  have hRA : RA.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hRB : RB.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hHerm : S.IsHermitian := hRB.isHermitian.sub hRA.isHermitian
  have hS_T : Sᵀ = S := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hHerm.eq
  rw [Matrix.le_iff]; change S.PosSemidef; rw [hHerm.posSemidef_iff_eigenvalues_nonneg]
  intro i; by_contra hlt; push Not at hlt; change hHerm.eigenvalues i < 0 at hlt
  set v : Fin n → ℝ := (hHerm.eigenvectorBasis i).ofLp
  have hv1 : v ⬝ᵥ v = 1 := by
    have hsq : ‖hHerm.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hHerm.eigenvectorBasis.orthonormal.1 i]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hsq; simpa [v, dotProduct, sq] using hsq
  have hSv : S *ᵥ v = hHerm.eigenvalues i • v := hHerm.mulVec_eigenvectorBasis i
  have hBA_eq : B - A = RB * S + S * RA := by
    rw [← CFC.sqrt_mul_sqrt_self B hB.nonneg, ← CFC.sqrt_mul_sqrt_self A hA.nonneg]
    dsimp only [S]; noncomm_ring
  have hquad : v ⬝ᵥ ((B - A) *ᵥ v) =
      hHerm.eigenvalues i * (v ⬝ᵥ (RB *ᵥ v) + v ⬝ᵥ (RA *ᵥ v)) := by
    calc v ⬝ᵥ ((B - A) *ᵥ v)
        = v ⬝ᵥ (RB *ᵥ (S *ᵥ v)) + v ⬝ᵥ (S *ᵥ (RA *ᵥ v)) := by
          rw [hBA_eq, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec]
      _ = (RBᵀ *ᵥ v) ⬝ᵥ (hHerm.eigenvalues i • v) + (Sᵀ *ᵥ v) ⬝ᵥ (RA *ᵥ v) := by
          rw [hSv, ← dotProduct_transpose_mulVec', ← dotProduct_transpose_mulVec']
      _ = hHerm.eigenvalues i * (v ⬝ᵥ (RB *ᵥ v) + v ⬝ᵥ (RA *ᵥ v)) := by
          rw [cfc_sqrt_transpose B, hS_T, hSv, dotProduct_smul, smul_dotProduct, smul_eq_mul,
            smul_eq_mul, dotProduct_comm (RB *ᵥ v) v]; ring
  have hBA_nn : 0 ≤ v ⬝ᵥ ((B - A) *ᵥ v) := by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hDiff).2 v
  have hRB_nn : 0 ≤ v ⬝ᵥ (RB *ᵥ v) := by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hRB).2 v
  have hRA_nn : 0 ≤ v ⬝ᵥ (RA *ᵥ v) := by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hRA).2 v
  have hsum_le : v ⬝ᵥ (RB *ᵥ v) + v ⬝ᵥ (RA *ᵥ v) ≤ 0 := by nlinarith
  have hvS : v ⬝ᵥ (S *ᵥ v) = hHerm.eigenvalues i := by
    rw [hSv, dotProduct_smul, smul_eq_mul, hv1, mul_one]
  have hvS0 : v ⬝ᵥ (S *ᵥ v) = 0 := by
    dsimp only [S]; rw [Matrix.sub_mulVec, dotProduct_sub]; linarith
  linarith

lemma effectiveTeacher_mul_transpose {d_x d_y : ℕ}
    (V : Matrix (Fin d_y) (Fin d_x) ℝ) {Sx : Matrix (Fin d_x) (Fin d_x) ℝ}
    {Seps : Matrix (Fin d_y) (Fin d_y) ℝ} (hSx : Sx.PosSemidef) (_hSeps : Seps.PosSemidef) :
    effectiveTeacher V Sx Seps * (effectiveTeacher V Sx Seps)ᵀ =
      CFC.sqrt Seps * (V * Sx * Vᵀ) * CFC.sqrt Seps := by
  rw [effectiveTeacher_def, Matrix.transpose_mul, Matrix.transpose_mul, cfc_sqrt_transpose,
    cfc_sqrt_transpose]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (CFC.sqrt Sx) (CFC.sqrt Sx), CFC.sqrt_mul_sqrt_self Sx hSx.nonneg]

/-- Standard `d × r` rectangular frame matrix with `1` on the main diagonal and `0` elsewhere. -/
def stdFrame' (d r : ℕ) : Matrix (Fin d) (Fin r) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0

lemma stdFrame'_transpose_mul_self {d r : ℕ} (hr : r ≤ d) :
    (stdFrame' d r)ᵀ * stdFrame' d r = 1 := by
  ext j₁ j₂; simp only [Matrix.mul_apply, Matrix.transpose_apply, stdFrame', Matrix.of_apply]
  rw [Finset.sum_eq_single ⟨j₁.val, by omega⟩]
  · by_cases h : j₁ = j₂
    · subst h; simp
    · have hv : j₁.val ≠ j₂.val := fun e ↦ h (Fin.ext e); simp [hv, Matrix.one_apply_ne h]
  · intro k _ hne; have hv : k.val ≠ j₁.val := fun e ↦ hne (Fin.ext e); simp [hv]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Shared spectral and SGD-sharpness properties of the rank-deficient witness
`V = ![![1], ![0]]`, `Sx = 1`, `Seps σ = diag(σ^2, 1)` used in Erratum 3(ii) and Corollary 3. -/
lemma rank_deficient_example_props :
    let V : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![0]]
    let Sx : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Seps : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun σ ↦ Matrix.diagonal ![σ ^ 2, 1]
    Sx.PosDef ∧ (V * CFC.sqrt Sx).rank = 1 ∧
      (∀ σ : ℝ, (V * Vᵀ) * Seps σ = Seps σ * (V * Vᵀ)) ∧
      (Vᵀ * V) * Sx = Sx * (Vᵀ * V) ∧
      (∀ σ : ℝ, 1 ≤ σ →
        ∃ hSeps : (Seps σ).PosDef,
          Real.sqrt (condNum hSeps.isHermitian) = σ ∧
          ∀ D : ℕ, 2 ≤ D → sgdSharpnessFormula D V Sx (Seps σ) ≤ 2 * (D : ℝ)) := by
  intro V Sx Seps
  have hrank : (V * CFC.sqrt Sx).rank = 1 := by
    rw [show Sx = 1 from rfl, CFC.sqrt_one, Matrix.mul_one]
    have hpos := rank_pos_of_ne_zero' (M := V) fun h ↦ by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 1) ℝ ↦ M 0 0) h; simp [V] at this
    have hle : V.rank ≤ 1 := by simpa using V.rank_le_card_width
    omega
  have hVVt : V * Vᵀ = Matrix.diagonal ![1, 0] := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [V]
  refine ⟨Matrix.PosDef.one, hrank, fun σ ↦ ?_, by simp [Sx], fun σ hσ ↦ ?_⟩
  · rw [hVVt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i <;> simp
  · have hσ_pos : 0 < σ := by linarith
    have hSeps : (Seps σ).PosDef := Matrix.PosDef.diagonal fun i ↦ by
      fin_cases i <;> [exact sq_pos_of_pos hσ_pos; exact zero_lt_one]
    have hcond : Real.sqrt (condNum hSeps.isHermitian) = σ := by
      have h1le : 1 ≤ σ ^ 2 := by nlinarith
      have hu : Finset.univ = ({0, 1} : Finset (Fin 2)) := by decide
      have hmax : maxEig hSeps.isHermitian = σ ^ 2 := by
        rw [show maxEig hSeps.isHermitian =
          maxEig (Matrix.isHermitian_diagonal ![σ ^ 2, (1 : ℝ)]) from rfl, maxEig_diagonal]
        simp [hu, h1le]
      have hmin : minEig hSeps.isHermitian = 1 := by
        rw [show minEig hSeps.isHermitian =
          minEig (Matrix.isHermitian_diagonal ![σ ^ 2, (1 : ℝ)]) from rfl, minEig_diagonal]
        simp [hu, h1le]
      rw [condNum_def, hmax, hmin, div_one, Real.sqrt_sq hσ_pos.le]
    refine ⟨hSeps, hcond, fun D hD ↦ ?_⟩
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hsqrtSeps : CFC.sqrt (Seps σ) = Matrix.diagonal ![σ, 1] := by
      rw [show Seps σ = Matrix.diagonal ![σ ^ 2, (1 : ℝ)] from rfl,
        cfc_sqrt_diag2 (sq_nonneg σ) zero_le_one, Real.sqrt_sq hσ_pos.le, Real.sqrt_one]
    have hV' : effectiveTeacher V Sx (Seps σ) = Matrix.vecMulVec ![σ, 0] ![1] := by
      rw [effectiveTeacher_def, hsqrtSeps, show Sx = 1 from rfl, CFC.sqrt_one, Matrix.mul_one]
      ext i j; rw [Matrix.diagonal_mul]; fin_cases i <;> fin_cases j <;> simp [V]
    have hnn : Matrix.nuclearNorm (effectiveTeacher V Sx (Seps σ)) = σ := by
      rw [hV', Matrix.nuclearNorm_vecMulVec,
        norm_toLp_e1 hσ_pos.le (by simp [Fin.sum_univ_two]),
        norm_toLp_e1 zero_le_one (by simp), mul_one]
    have hLSLt : CFC.sqrt (effectiveTeacher V Sx (Seps σ) *
        (effectiveTeacher V Sx (Seps σ))ᵀ) = Matrix.diagonal ![σ, 0] := by
      have hmul : effectiveTeacher V Sx (Seps σ) * (effectiveTeacher V Sx (Seps σ))ᵀ =
          Matrix.diagonal ![σ ^ 2, 0] := by
        rw [hV']; ext i j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
          Fin.sum_univ_one]
        fin_cases i <;> fin_cases j <;> simp [sq]
      rw [hmul, cfc_sqrt_diag2 (sq_nonneg σ) le_rfl, Real.sqrt_sq hσ_pos.le, Real.sqrt_zero]
    have hSeps_inv : (Seps σ)⁻¹ = Matrix.diagonal ![(σ ^ 2)⁻¹, 1] := by
      rw [show Seps σ = Matrix.diagonal ![σ ^ 2, (1 : ℝ)] from rfl,
        inv_diagonal_ne_zero (fun i ↦ by fin_cases i <;>
          [exact (sq_pos_of_pos hσ_pos).ne'; exact one_ne_zero])]
      congr 1; funext i; fin_cases i <;> simp
    have htr_inv : ((Seps σ)⁻¹ * CFC.sqrt (effectiveTeacher V Sx (Seps σ) *
        (effectiveTeacher V Sx (Seps σ))ᵀ)).trace = σ⁻¹ := by
      rw [hSeps_inv, hLSLt, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
      field_simp [hσ_pos.ne']
    have hpow_split : σ ^ (((D : ℝ) - 2) / (D : ℝ)) * σ⁻¹ = (σ ^ 2) ^ (-(1 : ℝ) / (D : ℝ)) := by
      rw [← Real.rpow_neg_one σ, ← Real.rpow_add hσ_pos,
        show (((D : ℝ) - 2) / (D : ℝ)) + (-1 : ℝ) = 2 * (-(1 : ℝ) / (D : ℝ)) by
          field_simp [hDpos.ne']; ring, rpow_sq_eq hσ_pos.le]
    have hratio_base : (σ ^ 2 + 1) / σ ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hσ_pos)]; nlinarith [sq_nonneg (σ - 1)]
    have hratio_le : ((σ ^ 2 + 1) / σ ^ 2) ^ ((1 : ℝ) / (D : ℝ)) ≤ 2 :=
      (Real.rpow_le_rpow (by positivity) hratio_base (div_nonneg zero_le_one hDpos.le)).trans
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (div_le_one_of_le₀ (by linarith) hDpos.le)).trans_eq (Real.rpow_one 2))
    have hterm1 : ((D : ℝ) - 1) * σ ^ (((D : ℝ) - 2) / (D : ℝ)) *
        ((σ ^ 2 + 1) * 1) ^ ((1 : ℝ) / (D : ℝ)) * σ⁻¹ ≤ 2 * ((D : ℝ) - 1) := by
      have hcomb : (σ ^ 2 + 1) ^ ((1 : ℝ) / (D : ℝ)) * (σ ^ 2) ^ (-(1 : ℝ) / (D : ℝ)) =
          ((σ ^ 2 + 1) / σ ^ 2) ^ ((1 : ℝ) / (D : ℝ)) := by
        rw [neg_div, Real.rpow_neg (sq_pos_of_pos hσ_pos).le, ← div_eq_mul_inv,
          Real.div_rpow (by positivity) (sq_pos_of_pos hσ_pos).le]
      calc _ = ((D : ℝ) - 1) * ((σ ^ 2 + 1) ^ ((1 : ℝ) / (D : ℝ)) *
              (σ ^ (((D : ℝ) - 2) / (D : ℝ)) * σ⁻¹)) := by rw [mul_one]; ring
        _ = ((D : ℝ) - 1) * ((σ ^ 2 + 1) / σ ^ 2) ^ ((1 : ℝ) / (D : ℝ)) := by
            rw [hpow_split, hcomb]
        _ ≤ ((D : ℝ) - 1) * 2 := mul_le_mul_of_nonneg_left hratio_le (by linarith)
        _ = 2 * ((D : ℝ) - 1) := by ring
    have hterm2 : (2 : ℝ) * σ ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
        ((1 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) / (σ ^ 2 + 1) ^ (((D : ℝ) - 1) / (D : ℝ))) ≤ 2 := by
      have hdiv : σ ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) /
          (σ ^ 2 + 1) ^ (((D : ℝ) - 1) / (D : ℝ)) ≤ 1 := by
        rw [show 2 * ((D : ℝ) - 1) / (D : ℝ) = 2 * (((D : ℝ) - 1) / (D : ℝ)) by ring,
          ← rpow_sq_eq hσ_pos.le, div_le_one (Real.rpow_pos_of_pos (by positivity) _)]
        exact Real.rpow_le_rpow (sq_nonneg σ) (by linarith) (div_nonneg (by linarith) hDpos.le)
      rw [Real.one_rpow, mul_one_div, mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left hdiv zero_le_two).trans_eq (mul_one 2)
    rw [sgdSharpnessFormula_def]; dsimp only
    rw [hnn, show (Seps σ).trace = σ ^ 2 + 1 by simp [Seps, Fin.sum_univ_two],
      show Sx.trace = 1 by simp [Sx], htr_inv]
    norm_num at hterm1 hterm2 ⊢; linarith

end Papers.arxiv_2602_05065

end
