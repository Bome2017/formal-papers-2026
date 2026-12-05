module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolu Wang, Jiang Hu, Hoi-To Wai,
   "Incremental Aggregation on the Grassmannian for Asynchronous Eigenspace Computation",
   arXiv:2608.04406, https://arxiv.org/abs/2608.04406. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04406.EigenspaceGeometry

import PaperLib.Analysis.Matrix.VanLoanGsvd
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Tight Angle-Dependent Riemannian PL Inequality (`lem:localPL`)

Formalization of Lemma 3 and Appendix A.3 from
`grassia-arxiv.tex` (`arXiv:2608.04406`): the angle-dependent
gradient dominance inequality `(1 / 2) ‖grad F(W)‖_F^2 ≥ 2 δ cos^2(θ_k(W, W*)) (F(W) - F*)`,
its uniform PL specialization on `𝒱_α`, comparison against the Alimisis–Vandereycken geodesic PL
factor `(4 / π^2) (θ / tan θ)^2`, and pointwise tightness on `d = 2, k = 1`.

## Main declarations

* `angle_dependent_gradient_dominance`: pointwise angle-dependent Riemannian PL inequality
  `(1 / 2) ‖grad F(W)‖_F^2 ≥ 2 δ cos^2(θ_k(W, W*)) (F(W) - F*)` for `W ∈ St(d, k)`.
* `angle_dependent_gradient_dominance_of_isMin`: version for an arbitrary global minimizer `W*`
  under `δ > 0`.
* `uniform_pl_on_angularNeighborhood`: uniform PL bound with constant `2 δ cos^2 α` on `𝒱_α`.
* `four_div_pi_sq_mul_div_tan_sq_le_cos_sq`: comparison `(4 / π^2) (θ / tan θ)^2 ≤ cos^2 θ` on
  `[0, π / 2)`.
* `angle_dependent_gradient_dominance_tightness`, `angle_dependent_gradient_dominance_coeff_le`:
  explicit `2 × 2` attainment witness and optimality of the pointwise coefficient `2 δ cos^2 θ`.

## Source correspondence

Corresponds to `grassia-arxiv.tex`:
* `\label{lem:localPL}`, `\label{eq:localPL}` (Section 3.1 & Appendix A.3):
  `angle_dependent_gradient_dominance`, `angle_dependent_gradient_dominance_of_isMin`,
  `uniform_pl_on_angularNeighborhood`, `four_div_pi_sq_mul_div_tan_sq_le_cos_sq`,
  `angle_dependent_gradient_dominance_tightness`, `angle_dependent_gradient_dominance_coeff_le`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2608_04406

private lemma frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ r : m, ∑ c : n, A r c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  have htr : ⟪A, A⟫_ℝ = (Aᵀ * A).trace := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul A A
  rw [htr, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [Finset.sum_comm]

private lemma diagonal_mul_sub_mul_diagonal_apply {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    (Matrix.diagonal a * M - M * Matrix.diagonal b) i j = (a i - b j) * M i j := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single i (fun _ _ hne ↦ by simp [hne.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single j (fun _ _ hne ↦ by simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [ite_true]; ring

private lemma trace_diagonal_mul_self_mul_transpose {m n : ℕ} (a : Fin m → ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) :
    (Matrix.diagonal a * (P * Pᵀ)).trace = ∑ i : Fin m, ∑ j : Fin n, a i * P i j ^ 2 := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single i (fun _ _ hne ↦ by simp [hne.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [ite_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Angle-dependent gradient dominance**:
for every `W ∈ St(d, k)` and canonical leading eigenspace basis `W*`,
`(1 / 2) ‖grad F(W)‖_F^2 ≥ 2 δ cos^2(θ_k(W, W*)) (F(W) - F*)`. -/
theorem angle_dependent_gradient_dominance {d k n : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA : (avgMatrix A_comp).IsHermitian)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : IsOrderedEigenbasis (avgMatrix A_comp) hA U)
    {W : Matrix (Fin d) (Fin k) ℝ} (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    let W_star := leadingEigenspaceBasis k (le_of_lt hkd) U
    2 * eigengap k hk1 hkd hA * Real.cos (Matrix.principalAngle W W_star (k - 1)) ^ 2 *
        (totalObj A_comp W - optObjValue k (le_of_lt hkd) hA) ≤
      (1 / 2 : ℝ) * ‖totalRiemGrad A_comp W‖ ^ 2 := by
  intro W_star
  let δ := eigengap k hk1 hkd hA
  have hδ : 0 ≤ δ := eigengap_nonneg k hk1 hkd hA
  let P₁₂ := spectralProjBlock12 (le_of_lt hkd) U W
  have hge := gradient_energy_identity (le_of_lt hkd) hA hU hW
  have hoff_le : ‖leadingEigendiag k (le_of_lt hkd) hA * P₁₂ -
      P₁₂ * tailEigendiag k (le_of_lt hkd) hA‖ ^ 2 ≤
      (1 / 4 : ℝ) * ‖totalRiemGrad A_comp W‖ ^ 2 := by
    dsimp only [P₁₂]
    linarith [sq_nonneg ‖matComm (leadingEigendiag k (le_of_lt hkd) hA)
        (spectralProjBlock11 (le_of_lt hkd) U W)‖,
      sq_nonneg ‖matComm (tailEigendiag k (le_of_lt hkd) hA)
        (spectralProjBlock22 (le_of_lt hkd) U W)‖]
  have hcomm_ge : δ *
      ((leadingEigendiag k (le_of_lt hkd) hA * (P₁₂ * P₁₂ᵀ)).trace -
        (tailEigendiag k (le_of_lt hkd) hA * (P₁₂ᵀ * P₁₂)).trace) ≤
      ‖leadingEigendiag k (le_of_lt hkd) hA * P₁₂ -
        P₁₂ * tailEigendiag k (le_of_lt hkd) hA‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq]
    have ht1 := trace_diagonal_mul_self_mul_transpose
      (fun i : Fin k ↦ orderedEigenvalue hA ⟨i.1, Nat.lt_of_lt_of_le i.2 (le_of_lt hkd)⟩) P₁₂
    have ht2 := trace_diagonal_mul_self_mul_transpose
      (fun j : Fin (d - k) ↦ orderedEigenvalue hA ⟨k + j.1, by omega⟩) P₁₂ᵀ
    rw [Matrix.transpose_transpose, Finset.sum_comm] at ht2
    rw [leadingEigendiag_def, tailEigendiag_def, ht1, ht2,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [diagonal_mul_sub_mul_diagonal_apply, Matrix.transpose_apply]
    have hgap_ij : δ ≤ orderedEigenvalue hA ⟨i.1, Nat.lt_of_lt_of_le i.2 (le_of_lt hkd)⟩ -
        orderedEigenvalue hA ⟨k + j.1, by omega⟩ := by
      have h1 := orderedEigenvalue_antitone hA (Fin.mk_le_mk.mpr (by omega) :
        (⟨i.1, Nat.lt_of_lt_of_le i.2 (le_of_lt hkd)⟩ : Fin d) ≤ ⟨k - 1, by omega⟩)
      have h2 := orderedEigenvalue_antitone hA (Fin.mk_le_mk.mpr (by omega) :
        (⟨k, hkd⟩ : Fin d) ≤ ⟨k + j.1, by omega⟩)
      dsimp only [δ]; rw [eigengap_eq_sub_orderedEigenvalue]; linarith
    have hsq : δ * (orderedEigenvalue hA ⟨i.1, Nat.lt_of_lt_of_le i.2 (le_of_lt hkd)⟩ -
        orderedEigenvalue hA ⟨k + j.1, by omega⟩) ≤
        (orderedEigenvalue hA ⟨i.1, Nat.lt_of_lt_of_le i.2 (le_of_lt hkd)⟩ -
          orderedEigenvalue hA ⟨k + j.1, by omega⟩) ^ 2 := by nlinarith
    rw [mul_pow, ← mul_sub_right_distrib, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  obtain ⟨Q₁, _, Q₂, _, _, _, _, _, _, _, _, _, hgap, hdiag, hcs_trace⟩ :=
    exists_csDecomposition_value_gap (le_of_lt hkd) hA hU hW
  have hcos_bound : Real.cos (Matrix.principalAngle W W_star (k - 1)) ^ 2 *
      (totalObj A_comp W - optObjValue k (le_of_lt hkd) hA) ≤
      (leadingEigendiag k (le_of_lt hkd) hA * (P₁₂ * P₁₂ᵀ)).trace -
        (tailEigendiag k (le_of_lt hkd) hA * (P₁₂ᵀ * P₁₂)).trace := by
    rw [hcs_trace, hgap, Matrix.trace, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hM_nn : 0 ≤ (Q₁ᵀ * leadingEigendiag k (le_of_lt hkd) hA * Q₁ -
        csTargetMiddleMatrix k (le_of_lt hkd) hA Q₂) i i := hδ.trans (hdiag hk1 hkd i).1
    have hcos_le : Real.cos (Matrix.principalAngle W W_star (k - 1)) ≤
        Real.cos (Matrix.principalAngle W W_star i) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (Matrix.principalAngle_nonneg _ _ _)
        (by linarith [Matrix.principalAngle_le_pi_div_two W W_star (k - 1), Real.pi_pos])
        (Matrix.principalAngle_monotone W W_star (by omega))
    have hcos_nn : 0 ≤ Real.cos (Matrix.principalAngle W W_star (k - 1)) :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Matrix.principalAngle_nonneg W W_star (k - 1), Real.pi_pos],
          Matrix.principalAngle_le_pi_div_two W W_star (k - 1)⟩
    have hcos_sq_le := pow_le_pow_left₀ hcos_nn hcos_le 2
    dsimp only [W_star] at hcos_sq_le ⊢
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcos_sq_le (sq_nonneg _)) hM_nn
  have hquarter : δ * (Real.cos (Matrix.principalAngle W W_star (k - 1)) ^ 2 *
      (totalObj A_comp W - optObjValue k (le_of_lt hkd) hA)) ≤
      (1 / 4 : ℝ) * ‖totalRiemGrad A_comp W‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hcos_bound hδ).trans (hcomm_ge.trans hoff_le)
  linarith

/-- **Angle-dependent gradient dominance for any global minimizer `W*`**:
under `δ > 0`, for any `W* ∈ St(d, k)` with `F(W*) = F*` and any `W ∈ St(d, k)`,
`(1 / 2) ‖grad F(W)‖_F^2 ≥ 2 δ cos^2(θ_k(W, W*)) (F(W) - F*)`. -/
theorem angle_dependent_gradient_dominance_of_isMin {d k n : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA : (avgMatrix A_comp).IsHermitian)
    (hδ : 0 < eigengap k hk1 hkd hA)
    {W_star : Matrix (Fin d) (Fin k) ℝ}
    (hW_star : W_star ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hmin : totalObj A_comp W_star = optObjValue k (le_of_lt hkd) hA)
    {W : Matrix (Fin d) (Fin k) ℝ} (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    2 * eigengap k hk1 hkd hA * Real.cos (Matrix.principalAngle W W_star (k - 1)) ^ 2 *
        (totalObj A_comp W - optObjValue k (le_of_lt hkd) hA) ≤
      (1 / 2 : ℝ) * ‖totalRiemGrad A_comp W‖ ^ 2 := by
  obtain ⟨U, hU⟩ := exists_isOrderedEigenbasis hA
  let U_star := leadingEigenspaceBasis k (le_of_lt hkd) U
  have hU_star := leadingEigenspaceBasis_mem_stiefelMatrixSet (le_of_lt hkd)
    ((isOrderedEigenbasis_iff _ _ _).mp hU).1
  have hP_eq := orthonormalProjMat_eq_of_totalObj_eq_optObjValue hk1 hkd hA hδ hU hW_star hmin
  rw [Matrix.principalAngle_eq_of_orthonormalProjMat_eq hW hW hW_star hU_star rfl hP_eq (k - 1)]
  exact angle_dependent_gradient_dominance hk1 hkd hA hU hW

/-- **Uniform PL inequality on `𝒱_α`**: for `α ∈ [0, π / 2)` and `W ∈ 𝒱_α`,
`(1 / 2) ‖grad F(W)‖_F^2 ≥ 2 δ cos^2(α) (F(W) - F*)`. -/
theorem uniform_pl_on_angularNeighborhood {d k n : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA : (avgMatrix A_comp).IsHermitian)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : IsOrderedEigenbasis (avgMatrix A_comp) hA U)
    {α : ℝ} (hα_nn : 0 ≤ α) (hα_lt : α < Real.pi / 2)
    {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ angularNeighborhood (leadingEigenspaceBasis k (le_of_lt hkd) U) α) :
    2 * eigengap k hk1 hkd hA * Real.cos α ^ 2 *
        (totalObj A_comp W - optObjValue k (le_of_lt hkd) hA) ≤
      (1 / 2 : ℝ) * ‖totalRiemGrad A_comp W‖ ^ 2 := by
  let W_star := leadingEigenspaceBasis k (le_of_lt hkd) U
  obtain ⟨hW_st, hW_ang⟩ := mem_angularNeighborhood_iff.mp hW
  have hcos_le : Real.cos α ≤ Real.cos (Matrix.principalAngle W W_star (k - 1)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (Matrix.principalAngle_nonneg _ _ _)
      (by linarith [Real.pi_pos]) hW_ang
  have hcos_nn : 0 ≤ Real.cos α :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hα_lt.le⟩
  have hcos_sq := pow_le_pow_left₀ hcos_nn hcos_le 2
  have hgap_nn := totalObj_sub_optObjValue_nonneg hk1 hkd hA hW_st
  have hδ_nn := eigengap_nonneg k hk1 hkd hA
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcos_sq (mul_nonneg (by norm_num) hδ_nn)) hgap_nn).trans
    (angle_dependent_gradient_dominance hk1 hkd hA hU hW_st)

/-- **Comparison with Alimisis–Vandereycken coefficient**: for `θ ∈ [0, π / 2)`,
`(4 / π^2) (θ / tan θ)^2 ≤ cos^2 θ`. -/
theorem four_div_pi_sq_mul_div_tan_sq_le_cos_sq {θ : ℝ}
    (hθ_nn : 0 ≤ θ) (hθ_lt : θ < Real.pi / 2) :
    (4 / Real.pi ^ 2) * (θ / Real.tan θ) ^ 2 ≤ Real.cos θ ^ 2 := by
  by_cases hθ0 : θ = 0
  · subst hθ0; simp
  · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ_nn (Ne.symm hθ0)
    have hsin_ge : 2 / Real.pi * θ ≤ Real.sin θ := Real.mul_le_sin hθ_nn hθ_lt.le
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo ⟨hθ_pos, by linarith [Real.pi_pos]⟩
    have htan_eq : θ / Real.tan θ = Real.cos θ * (θ / Real.sin θ) := by
      rw [Real.tan_eq_sin_div_cos]; field_simp
    have h1 : 2 * θ ≤ Real.pi * Real.sin θ := by
      have hmul := mul_le_mul_of_nonneg_left hsin_ge Real.pi_pos.le
      have hpi : Real.pi * (2 / Real.pi * θ) = 2 * θ := by field_simp
      linarith
    have hratio : 4 * θ ^ 2 ≤ Real.pi ^ 2 * Real.sin θ ^ 2 := by nlinarith [Real.pi_pos]
    rw [htan_eq, mul_pow, div_pow, ← mul_assoc, mul_comm (4 / Real.pi ^ 2) (Real.cos θ ^ 2),
      mul_assoc]
    have hfrac_le : (4 / Real.pi ^ 2) * (θ ^ 2 / Real.sin θ ^ 2) ≤ 1 := by
      rw [div_mul_div_comm,
        div_le_one (mul_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hsin_pos))]
      linarith
    nlinarith [sq_nonneg (Real.cos θ)]

/-- **Pointwise tightness of `2 δ cos^2 θ_k`**: for every `δ > 0` and
`θ ∈ [0, π / 2]`, there exist `d = 2, k = 1, n = 1`, `A_comp`, `W*`, and `W ∈ St(2, 1)` with
eigengap `δ` and principal angle `θ` attaining equality
`(1 / 2) ‖grad F(W)‖_F^2 = 2 δ cos^2 θ (F(W) - F*)`. -/
theorem angle_dependent_gradient_dominance_tightness {δ θ : ℝ}
    (hδ : 0 < δ) (hθ_nn : 0 ≤ θ) (hθ_le : θ ≤ Real.pi / 2) :
    ∃ (A_comp : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (hA : (avgMatrix A_comp).IsHermitian)
      (W_star W : Matrix (Fin 2) (Fin 1) ℝ),
      W_star ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
      W ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
      eigengap 1 le_rfl (by omega) hA = δ ∧
      totalObj A_comp W_star = optObjValue 1 (by omega) hA ∧
      Matrix.principalAngle W W_star 0 = θ ∧
      totalObj A_comp W - optObjValue 1 (by omega) hA = δ * Real.sin θ ^ 2 ∧
      ‖totalRiemGrad A_comp W‖ ^ 2 = 4 * δ ^ 2 * Real.sin θ ^ 2 * Real.cos θ ^ 2 ∧
      (1 / 2 : ℝ) * ‖totalRiemGrad A_comp W‖ ^ 2 =
        2 * δ * Real.cos θ ^ 2 * (totalObj A_comp W - optObjValue 1 (by omega) hA) := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![δ, 0]
  let A_comp : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ A₀
  have havg : avgMatrix A_comp = A₀ := by ext i j; simp [avgMatrix_def, A_comp]
  have hA : (avgMatrix A_comp).IsHermitian := havg ▸ Matrix.isHermitian_diagonal ![δ, 0]
  have heig_le : hA.eigenvalues₀ ⟨0, by simp⟩ ≤ δ := by
    have h0 := Matrix.eigenvalues₀_zero_diagonal_le (d := ![δ, 0]) (C := δ) fun i ↦ by
      fin_cases i <;> simp [hδ.le]
    simpa [havg] using h0
  have heig_ge : 0 ≤ hA.eigenvalues₀ ⟨1, by simp⟩ := by
    have h1 := Matrix.le_eigenvalues₀_last_diagonal (d := ![δ, 0]) (c := 0) fun i ↦ by
      fin_cases i <;> simp [hδ.le]
    simpa [havg] using h1
  have hdiag_le : δ ≤ hA.eigenvalues₀ ⟨0, by simp⟩ := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hup := hA.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq e₀
    have hAe₀ : (avgMatrix A_comp).toEuclideanLin e₀ = δ • e₀ := by
      ext j; fin_cases j <;> simp [havg, A₀, e₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hAe₀, real_inner_smul_right, real_inner_self_eq_norm_sq, show ‖e₀‖ = 1 by simp [e₀]]
      at hup; linarith
  have hdiag_ge : hA.eigenvalues₀ ⟨1, by simp⟩ ≤ 0 := by
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hlo := hA.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin e₁
    have hAe₁ : (avgMatrix A_comp).toEuclideanLin e₁ = (0 : ℝ) • e₁ := by
      ext j; fin_cases j <;> simp [havg, A₀, e₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hAe₁, real_inner_smul_right, real_inner_self_eq_norm_sq, show ‖e₁‖ = 1 by simp [e₁]]
      at hlo; simpa using hlo
  have heig0 : hA.eigenvalues₀ ⟨0, by simp⟩ = δ := le_antisymm heig_le hdiag_le
  have heig1 : hA.eigenvalues₀ ⟨1, by simp⟩ = 0 := le_antisymm hdiag_ge heig_ge
  let W_star : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![Real.cos θ], ![Real.sin θ]]
  have hW_star : W_star ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j; simp [W_star, Matrix.mul_apply, Fin.sum_univ_two]
  have hW : W ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j
    simp [W, Matrix.mul_apply, Fin.sum_univ_two, ← sq, Real.cos_sq_add_sin_sq]
  have hgap_val : eigengap 1 le_rfl (by omega) hA = δ := by
    rw [eigengap_def,
      show (⟨1 - 1, by rw [Fintype.card_fin]; omega⟩ : Fin _) = ⟨0, by simp⟩ from rfl,
      show (⟨1, by rw [Fintype.card_fin]; omega⟩ : Fin _) = ⟨1, by simp⟩ from rfl,
      heig0, heig1, sub_zero]
  have hopt_val : optObjValue 1 (by omega) hA = -δ := by
    rw [optObjValue_def, Fin.sum_univ_one]; exact congrArg Neg.neg heig0
  have hobj_star : totalObj A_comp W_star = optObjValue 1 (by omega) hA := by
    rw [hopt_val, totalObj_def, havg, Matrix.trace]
    simp [W_star, A₀, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hcos_nn : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_le⟩
  have hsv0 : (Wᵀ * W_star).singularValue 0 = Real.cos θ := by
    have hprod : Wᵀ * W_star = Matrix.diagonal (fun _ : Fin 1 ↦ Real.cos θ) := by
      ext i j; fin_cases i; fin_cases j; simp [W, W_star, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hprod]
    simpa using Matrix.singularValue_diagonal_of_antitone (fun _ ↦ hcos_nn)
      (fun _ _ _ ↦ le_rfl) ⟨0, Nat.one_pos⟩
  have hang : Matrix.principalAngle W W_star 0 = θ := by
    rw [Matrix.principalAngle_def, hsv0,
      Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hobj_W : totalObj A_comp W - optObjValue 1 (by omega) hA = δ * Real.sin θ ^ 2 := by
    rw [hopt_val, totalObj_def, havg, Matrix.trace]
    simp only [W, A₀, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_two, Fin.isValue, Fin.sum_univ_one]
    have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    norm_num; nlinarith
  have hgrad_W : ‖totalRiemGrad A_comp W‖ ^ 2 =
      4 * δ ^ 2 * Real.sin θ ^ 2 * Real.cos θ ^ 2 := by
    rw [totalRiemGrad_def, havg, frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [W, A₀, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue]
    have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    norm_num
    have hcos4 : Real.cos θ ^ 4 = Real.cos θ ^ 2 * (1 - Real.sin θ ^ 2) := by nlinarith
    have hcos6 : Real.cos θ ^ 6 = Real.cos θ ^ 4 * (1 - Real.sin θ ^ 2) := by nlinarith
    nlinarith [sq_nonneg (Real.cos θ * Real.sin θ * δ)]
  refine ⟨A_comp, hA, W_star, W, hW_star, hW, hgap_val, hobj_star, hang, hobj_W, hgrad_W, ?_⟩
  rw [hgrad_W, hobj_W]; ring

/-- **Optimality of the pointwise PL coefficient `2 δ cos^2 θ`**:
any pointwise coefficient `ρ : ℝ → ℝ → ℝ` satisfying
`(1 / 2) ‖grad F(W)‖_F^2 ≥ ρ δ θ_k (F(W) - F*)` across all symmetric instances with positive
eigengap `δ > 0` and largest principal angle `θ_k ∈ (0, π / 2)`
satisfies `ρ δ θ ≤ 2 δ cos^2 θ`. -/
theorem angle_dependent_gradient_dominance_coeff_le {ρ : ℝ → ℝ → ℝ}
    (hρ : ∀ {d k n : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
      {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
      (hA : (avgMatrix A_comp).IsHermitian)
      {W_star W : Matrix (Fin d) (Fin k) ℝ},
      W_star ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) →
      W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) →
      totalObj A_comp W_star = optObjValue k (le_of_lt hkd) hA →
      0 < eigengap k hk1 hkd hA →
      ρ (eigengap k hk1 hkd hA) (Matrix.principalAngle W W_star (k - 1)) *
          (totalObj A_comp W - optObjValue k (le_of_lt hkd) hA) ≤
        (1 / 2 : ℝ) * ‖totalRiemGrad A_comp W‖ ^ 2)
    {δ θ : ℝ} (hδ : 0 < δ) (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 2) :
    ρ δ θ ≤ 2 * δ * Real.cos θ ^ 2 := by
  obtain ⟨A_comp, hA, W_star, W, hW_star, hW, hgap_val, hobj_star, hang, hobj_W, _, htight⟩ :=
    angle_dependent_gradient_dominance_tightness hδ hθ_pos.le hθ_lt.le
  have hbound := hρ le_rfl (by omega : 1 < 2) hA hW_star hW hobj_star (hgap_val.symm ▸ hδ)
  rw [hgap_val, show Matrix.principalAngle W W_star (1 - 1) = θ from hang, htight] at hbound
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo ⟨hθ_pos, by linarith [Real.pi_pos]⟩
  exact le_of_mul_le_mul_right hbound (by rw [hobj_W]; exact mul_pos hδ (sq_pos_of_pos hsin_pos))

end Papers.arxiv_2608_04406
