module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Su, Yukuan Hu, Xin Liu, Guanghui
   Hu, "A Damped Subspace Splitting Algorithm for Constrained Density Functional Theory",
   arXiv:2608.05682v1, https://arxiv.org/abs/2608.05682v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05682.Formulation
public import Mathlib.Analysis.Matrix.Spectrum

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Eigengap Definition and Rayleigh–Stiefel Curvature Inequalities

Formalization in Lean 4 under standard Lean axioms of the $p$-th eigengap of a symmetric matrix and
first-principles proofs of the Frobenius and spectral-norm Rayleigh–Stiefel eigengap curvature
inequalities of Liu–Wen–Zhang (2014) used in the $X$-subproblem descent analysis of
`arXiv:2608.05682`.

## Main declarations

- **Eigengap**: `eigengap`, `eigengap_def`, `eigengap_eq_of_pos_of_lt`, `eigengap_nonneg`.
- **Rayleigh–Stiefel eigengap curvature**:
  `half_eigengap_curv_le_trace_sub_of_isRayleighStiefelMax`,
  `spectralNorm_eigengap_curv_le_trace_sub_of_isRayleighStiefelMax`,
  `div_card_eigengap_curv_le_trace_sub_of_isRayleighStiefelMax`.

## Source correspondence

`main.tex` (`arXiv:2608.05682`): `\label{assumption}`,
`\label{lemma:decrease in X step}`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2608_05682

/-! ### 1. Eigengap and Rayleigh–Stiefel Curvature Bounds -/

section EigengapCurvature

variable {n p : ℕ}

/-- $p$-th eigengap $\lambda_p(A) - \lambda_{p+1}(A)$ of $A \in \mathbb{S}^n$ (in decreasing
1-based indexing), returning `0` outside the valid range $1 \le p < n$. -/
def eigengap (p : ℕ) (A : Matrix.SymmFrobenius (Fin n)) : ℝ :=
  if h : 0 < p ∧ p < n then
    A.isHermitian_toMatrix.eigenvalues₀ ⟨p - 1, by simp; omega⟩ -
      A.isHermitian_toMatrix.eigenvalues₀ ⟨p, by simp; omega⟩
  else 0

/-- Definitional expansion of `eigengap`. -/
theorem eigengap_def (p : ℕ) (A : Matrix.SymmFrobenius (Fin n)) :
    eigengap p A = if h : 0 < p ∧ p < n then
      A.isHermitian_toMatrix.eigenvalues₀ ⟨p - 1, by simp; omega⟩ -
        A.isHermitian_toMatrix.eigenvalues₀ ⟨p, by simp; omega⟩
    else 0 := rfl

/-- Evaluation formula for `eigengap` when `0 < p` and `p < n`. -/
theorem eigengap_eq_of_pos_of_lt {p : ℕ} (hp : 0 < p) (hpn : p < n)
    (A : Matrix.SymmFrobenius (Fin n)) :
    eigengap p A = A.isHermitian_toMatrix.eigenvalues₀ ⟨p - 1, by simp; omega⟩ -
      A.isHermitian_toMatrix.eigenvalues₀ ⟨p, by simp; omega⟩ := by
  rw [eigengap_def, dite_eq_left_of_eq_true (eq_true ⟨hp, hpn⟩)]

/-- Nonnegativity of `eigengap p A`. -/
theorem eigengap_nonneg (p : ℕ) (A : Matrix.SymmFrobenius (Fin n)) : 0 ≤ eigengap p A := by
  rw [eigengap_def]; split_ifs with h
  · exact sub_nonneg.mpr
      (A.isHermitian_toMatrix.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega)))
  · exact le_rfl

private lemma frobenius_norm_sq_eq_trace_aux {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma frobenius_norm_sq_eq_sum_sq_aux {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    ‖M‖ ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [sq]

private lemma mul_toEuclideanLin_eq_aux {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (B : Matrix (Fin b) (Fin c) ℝ) (x : EuclideanSpace ℝ (Fin c)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma posSemidef_of_isSymm_mul_self {M : Matrix (Fin n) (Fin n) ℝ}
    (hMs : M.IsSymm) (hMp : M * M = M) : M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hMs) fun x ↦ ?_
  have hid : star x ⬝ᵥ (M *ᵥ x) = ‖WithLp.toLp 2 (M *ᵥ x)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    have hmul : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
      rw [Matrix.dotProduct_mulVec, ← hMs.eq, Matrix.vecMul_transpose, hMs.eq, Matrix.mulVec_mulVec,
        hMp, dotProduct_comm]
    simpa only [RCLike.inner_apply, conj_trivial, star_trivial, dotProduct, mul_comm] using
      hmul.symm
  rw [hid]; exact sq_nonneg _

private lemma norm_toEuclideanLin_sq_of_symm_idem {P : Matrix (Fin n) (Fin n) ℝ}
    (hPs : P.IsSymm) (hPp : P * P = P) (x : EuclideanSpace ℝ (Fin n)) :
    ‖P.toEuclideanLin x‖ ^ 2 = inner ℝ x (P.toEuclideanLin x) := by
  rw [← real_inner_self_eq_norm_sq]
  have h1 : inner ℝ (P.toEuclideanLin x) (P.toEuclideanLin x) =
      inner ℝ x ((Pᵀ * P).toEuclideanLin x) := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [h1, hPs.eq, hPp]

private lemma two_mul_spectralNorm_proj_sub_sq_le_frobenius_sq
    {P Q : Matrix (Fin n) (Fin n) ℝ} (hPs : P.IsSymm) (hQs : Q.IsSymm)
    (hPp : P * P = P) (hQp : Q * Q = Q) (htr : P.trace = Q.trace) :
    2 * Matrix.spectralNorm (P - Q) ^ 2 ≤ ‖P - Q‖ ^ 2 := by
  classical
  let D : Matrix (Fin n) (Fin n) ℝ := P - Q
  change 2 * Matrix.spectralNorm D ^ 2 ≤ ‖D‖ ^ 2
  rcases (Matrix.spectralNorm_nonneg D).eq_or_lt with h0 | hpos
  · rw [← h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact sq_nonneg _
  have hn : Nonempty (Fin n) := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have hD0 : D = 0 := Subsingleton.elim D 0
    rw [hD0, Matrix.spectralNorm_zero] at hpos; exact lt_irrefl 0 hpos
  have hDs : D.IsSymm := hPs.sub hQs
  have hDh : D.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hDs
  have hnorm_eq : Matrix.spectralNorm D = ‖hDh.eigenvalues‖ := by
    simpa only [Matrix.spectralNorm_eq_l2OpNorm] using hDh.l2_opNorm_eq_norm_eigenvalues
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ :
    Finset (Fin n)).Nonempty) (fun j : Fin n ↦ ‖hDh.eigenvalues j‖₊)
  have hi_eq : |hDh.eigenvalues i| = Matrix.spectralNorm D := by
    rw [hnorm_eq, Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty
      (fun j ↦ ‖hDh.eigenvalues j‖₊), hi]
    exact (Real.norm_eq_abs _).symm
  let μ : ℝ := hDh.eigenvalues i
  let v : EuclideanSpace ℝ (Fin n) := hDh.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hDh.eigenvectorBasis.norm_eq_one i
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by
    dsimp [μ] at h0; rw [h0, abs_zero] at hi_eq; linarith
  have hDv : D.toEuclideanLin v = μ • v := by
    ext j
    change (D *ᵥ v.ofLp) j = μ * v.ofLp j
    rw [congrFun (hDh.mulVec_eigenvectorBasis i) j, Pi.smul_apply, smul_eq_mul]
  let S : Matrix (Fin n) (Fin n) ℝ := P + Q - 1
  have hDS_sum : D * D + S * S = 1 := by
    simp only [D, S, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, hPp, hQp]; abel
  have hDS_anti : D * S + S * D = 0 := by
    simp only [D, S, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, hPp, hQp]; abel
  have hpyth : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖D.toEuclideanLin x‖ ^ 2 + ‖S.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := fun x ↦ by
    have hDsym : Dᵀ = D := hDs.eq
    have hSsym : Sᵀ = S := (hPs.add hQs).sub Matrix.isSymm_one
    have h1 : ‖D.toEuclideanLin x‖ ^ 2 = inner ℝ x ((D * D).toEuclideanLin x) := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, hDsym]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    have h2 : ‖S.toEuclideanLin x‖ ^ 2 = inner ℝ x ((S * S).toEuclideanLin x) := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, hSsym]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [h1, h2, ← inner_add_right, ← LinearMap.add_apply, ← map_add, hDS_sum]
    rw [show (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x from by
      ext j; exact congrFun (Matrix.one_mulVec x.ofLp) j, real_inner_self_eq_norm_sq]
  have hμ_sq_le : μ ^ 2 ≤ 1 := by
    have h := hpyth v
    rw [hDv, norm_smul, Real.norm_eq_abs, hv_norm, mul_one, sq_abs, one_pow] at h
    linarith [sq_nonneg ‖S.toEuclideanLin v‖]
  have hμ_abs_le : |μ| ≤ 1 := (sq_le_one_iff₀ (abs_nonneg μ)).mp (by simpa [sq_abs] using hμ_sq_le)
  rw [← hi_eq, sq_abs]
  rcases hμ_abs_le.eq_or_lt with h1 | hlt
  · have hcase : ∀ (P' Q' : Matrix (Fin n) (Fin n) ℝ), P'.IsSymm → Q'.IsSymm → P' * P' = P' →
        Q' * Q' = Q' → P'.trace = Q'.trace → (P' - Q').toEuclideanLin v = v →
        (2 : ℝ) ≤ ‖P' - Q'‖ ^ 2 := by
      intro P' Q' hP's hQ's hP'p hQ'p htr' hPQv
      have hsub_inner : ‖P'.toEuclideanLin v‖ ^ 2 - ‖Q'.toEuclideanLin v‖ ^ 2 = 1 := by
        rw [norm_toEuclideanLin_sq_of_symm_idem hP's hP'p,
          norm_toEuclideanLin_sq_of_symm_idem hQ's hQ'p, ← inner_sub_right,
          ← LinearMap.sub_apply, ← map_sub, hPQv, real_inner_self_eq_norm_sq, hv_norm, one_pow]
      have h1m : (1 - P') * (1 - P') = 1 - P' := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP'p]; abel
      have hsum : ‖P'.toEuclideanLin v‖ ^ 2 + ‖(1 - P').toEuclideanLin v‖ ^ 2 = 1 := by
        rw [norm_toEuclideanLin_sq_of_symm_idem hP's hP'p,
          norm_toEuclideanLin_sq_of_symm_idem (Matrix.isSymm_one.sub hP's) h1m,
          ← inner_add_right, ← LinearMap.add_apply, ← map_add, add_sub_cancel,
          show (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v from by
            ext j; exact congrFun (Matrix.one_mulVec v.ofLp) j,
          real_inner_self_eq_norm_sq, hv_norm, one_pow]
      have hP'v_le : ‖P'.toEuclideanLin v‖ ^ 2 ≤ 1 := by
        linarith [sq_nonneg ‖(1 - P').toEuclideanLin v‖]
      have hQ'v0 : Q'.toEuclideanLin v = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖Q'.toEuclideanLin v‖]))
      have hP'v1 : ‖P'.toEuclideanLin v‖ ^ 2 = 1 := by linarith [sq_nonneg ‖Q'.toEuclideanLin v‖]
      have hP'v : P'.toEuclideanLin v = v := by
        have h0 : (1 - P').toEuclideanLin v = 0 :=
          norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
        have h0' : v - P'.toEuclideanLin v = 0 := by
          simpa [map_sub, show (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v from by
            ext j; exact congrFun (Matrix.one_mulVec v.ofLp) j] using h0
        exact (sub_eq_zero.mp h0').symm
      let vv : Matrix (Fin n) (Fin n) ℝ := (Matrix.SymmFrobenius.outerSelf v).toMatrix
      have hvvs : vv.IsSymm := (Matrix.SymmFrobenius.outerSelf v).isSymm_toMatrix
      have hdot : ∑ k, v.ofLp k * v.ofLp k = 1 := by
        have h1 := congrArg (· ^ 2) hv_norm
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, one_pow] at h1
        simpa only [RCLike.inner_apply, conj_trivial] using h1
      have hvvp : vv * vv = vv := by
        ext a b
        simp only [vv, Matrix.mul_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
        calc ∑ k, (v.ofLp a * v.ofLp k) * (v.ofLp k * v.ofLp b)
            = (v.ofLp a * v.ofLp b) * ∑ k, v.ofLp k * v.ofLp k := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          _ = v.ofLp a * v.ofLp b := by rw [hdot, mul_one]
      have hvv_tr : vv.trace = 1 := by
        have h := Matrix.SymmFrobenius.norm_outerSelf v
        rw [hv_norm, one_pow] at h
        have hsq := Matrix.SymmFrobenius.norm_sq_eq_trace_sq (Matrix.SymmFrobenius.outerSelf v)
        rw [h, one_pow] at hsq
        simpa only [vv, hvvp] using hsq.symm
      have hP'vv : P' * vv = vv := by
        ext a b
        have ha : (P' *ᵥ v.ofLp) a = v.ofLp a := by
          simpa only [Matrix.toLpLin_apply] using congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦
            z.ofLp a) hP'v
        simp only [vv, Matrix.mul_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
        calc ∑ k, P' a k * (v.ofLp k * v.ofLp b)
            = (∑ k, P' a k * v.ofLp k) * v.ofLp b := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          _ = v.ofLp a * v.ofLp b := by rw [← ha]; rfl
      have hvvP' : vv * P' = vv := by
        rw [← Matrix.transpose_transpose (vv * P'), Matrix.transpose_mul, hP's.eq, hvvs.eq, hP'vv,
          hvvs.eq]
      have hvvQ' : vv * Q' = 0 := by
        ext a b
        have hb : (Q' *ᵥ v.ofLp) b = 0 := by
          simpa only [Matrix.toLpLin_apply, WithLp.ofLp_zero, Pi.zero_apply] using
            congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp b) hQ'v0
        simp only [vv, Matrix.mul_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
          Matrix.zero_apply]
        calc ∑ k, (v.ofLp a * v.ofLp k) * Q' k b
            = v.ofLp a * ∑ k, Q' b k * v.ofLp k := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hQ's.apply b k]; ring
          _ = 0 := by rw [show ∑ k, Q' b k * v.ofLp k = (Q' *ᵥ v.ofLp) b from rfl, hb, mul_zero]
      have hP₁p : (P' - vv) * (P' - vv) = P' - vv := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP'p, hP'vv, hvvP', hvvp]; abel
      have hP₁_psd : (P' - vv).PosSemidef := posSemidef_of_isSymm_mul_self (hP's.sub hvvs) hP₁p
      have hQ₁_psd : (1 - Q').PosSemidef :=
        posSemidef_of_isSymm_mul_self (Matrix.isSymm_one.sub hQ's) (by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hQ'p]; abel)
      have htr_prod : ((P' - vv) * (1 - Q')).trace ≥ 0 := hP₁_psd.trace_mul_nonneg hQ₁_psd
      have hPQ_tr : (P' * Q').trace ≤ P'.trace - 1 := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hvvQ', sub_zero,
          Matrix.trace_sub, Matrix.trace_sub, hvv_tr] at htr_prod
        linarith
      have hnorm : ‖P' - Q'‖ ^ 2 = P'.trace + Q'.trace - 2 * (P' * Q').trace := by
        rw [frobenius_norm_sq_eq_trace_aux, Matrix.transpose_sub, hP's.eq, hQ's.eq,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP'p, hQ'p,
          Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
          Matrix.trace_mul_comm Q' P']
        ring
      linarith
    rcases abs_eq zero_le_one |>.mp h1 with hμ1 | hμm1
    · have hsq1 : hDh.eigenvalues i ^ 2 = 1 := by rw [show hDh.eigenvalues i = 1 from hμ1, one_pow]
      rw [hsq1, mul_one]
      exact hcase P Q hPs hQs hPp hQp htr (by rw [hDv, hμ1, one_smul])
    · have hsq1 : hDh.eigenvalues i ^ 2 = 1 := by
        rw [show hDh.eigenvalues i = -1 from hμm1, neg_one_sq]
      rw [hsq1, mul_one, ← norm_neg, neg_sub]
      refine hcase Q P hQs hPs hQp hPp htr.symm ?_
      rw [← neg_sub P Q, map_neg, LinearMap.neg_apply, hDv, hμm1, neg_one_smul, neg_neg]
  · let w : EuclideanSpace ℝ (Fin n) := S.toEuclideanLin v
    have hw_sq : ‖w‖ ^ 2 = 1 - μ ^ 2 := by
      have h := hpyth v
      rw [hDv, norm_smul, Real.norm_eq_abs, hv_norm, mul_one, sq_abs, one_pow] at h
      linarith
    have hw_pos : 0 < ‖w‖ := by
      have hlt' : μ ^ 2 < 1 := by
        simpa [sq_abs] using (sq_lt_one_iff₀ (abs_nonneg μ)).mpr hlt
      exact norm_pos_iff.mpr fun h0 ↦ by rw [h0, norm_zero, zero_pow two_ne_zero] at hw_sq; linarith
    have hDw : D.toEuclideanLin w = -(μ • w) := by
      have hcomp : D.toEuclideanLin w = -(S.toEuclideanLin (D.toEuclideanLin v)) := by
        dsimp [w]
        rw [← mul_toEuclideanLin_eq_aux,
          show D * S = -(S * D) from eq_neg_of_add_eq_zero_left hDS_anti,
          map_neg, LinearMap.neg_apply, mul_toEuclideanLin_eq_aux]
      rw [hcomp, hDv, map_smul]
    have hvw : inner ℝ v w = 0 := by
      have h1 : inner ℝ (D.toEuclideanLin v) w = inner ℝ v (D.toEuclideanLin w) := by
        rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial, hDs.eq]
      rw [hDv, hDw, real_inner_smul_left, inner_neg_right, real_inner_smul_right] at h1
      have h2 : 2 * μ * inner ℝ v w = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hμ_ne)
    let u₂ : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
    have hu₂_norm : ‖u₂‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp hw_pos)
    have hvu₂ : inner ℝ v u₂ = 0 := by dsimp [u₂]; rw [real_inner_smul_right, hvw, mul_zero]
    let U : Matrix (Fin n) (Fin 2) ℝ := Matrix.of fun a b ↦ if b = 0 then v.ofLp a else u₂.ofLp a
    have hv_dot : ∑ k, v.ofLp k * v.ofLp k = 1 := by
      have h1 := congrArg (· ^ 2) hv_norm
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, one_pow] at h1
      simpa only [RCLike.inner_apply, conj_trivial] using h1
    have hu₂_dot : ∑ k, u₂.ofLp k * u₂.ofLp k = 1 := by
      have h1 := congrArg (· ^ 2) hu₂_norm
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, one_pow] at h1
      simpa only [RCLike.inner_apply, conj_trivial] using h1
    have hU : U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin 2) := by
      rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
      ext a b; fin_cases a <;> fin_cases b <;> simp only [U, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, Fin.isValue, ite_true]
      · exact hv_dot
      · simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using hvu₂
      · simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] using hvu₂
      · exact hu₂_dot
    have hcomp_psd : (Matrix.orthonormalComplProjMat U).PosSemidef :=
      posSemidef_of_isSymm_mul_self (Matrix.isSymm_orthonormalComplProjMat U)
        (Matrix.orthonormalComplProjMat_mul_self hU)
    have hD2_psd : (Dᵀ * D).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (Matrix.isHermitian_iff_isSymm.mpr (by rw [Matrix.IsSymm, Matrix.transpose_mul,
          Matrix.transpose_transpose])) fun x ↦ ?_
      have hid : star x ⬝ᵥ ((Dᵀ * D) *ᵥ x) = (D *ᵥ x) ⬝ᵥ (D *ᵥ x) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp only [star_trivial]
      rw [hid]
      exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
    have htr0 : 0 ≤ (Matrix.orthonormalComplProjMat U * (Dᵀ * D)).trace :=
      hcomp_psd.trace_mul_nonneg hD2_psd
    rw [Matrix.orthonormalComplProjMat_def, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.mul_assoc U Uᵀ, Matrix.trace_mul_comm U (Uᵀ * (Dᵀ * D)),
      ← Matrix.mul_assoc Uᵀ, ← frobenius_norm_sq_eq_trace_aux] at htr0
    have htr_U : (Uᵀ * (Dᵀ * D) * U).trace = 2 * μ ^ 2 := by
      have hDu₂ : D.toEuclideanLin u₂ = -(μ • u₂) := by
        dsimp [u₂]; rw [map_smul, hDw, smul_neg, smul_comm]
      have hcol : ∀ (z : EuclideanSpace ℝ (Fin n)) (b : Fin 2),
          (∀ a, U a b = z.ofLp a) → ‖D.toEuclideanLin z‖ ^ 2 = ∑ a, (D * U) a b ^ 2 := by
        intro z b hb
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Real.norm_eq_abs, sq_abs]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [hb k]
      have htr_eq : (Uᵀ * (Dᵀ * D) * U).trace = ‖D * U‖ ^ 2 := by
        rw [frobenius_norm_sq_eq_trace_aux, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      have hnorm_DU : ‖D * U‖ ^ 2 = 2 * μ ^ 2 := by
        rw [frobenius_norm_sq_eq_sum_sq_aux]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
          (t := (Finset.univ : Finset (Fin 2)))]
        rw [Fin.sum_univ_two]
        have hc0 := (hcol v 0 (fun a ↦ by simp [U])).symm
        have hc1 := (hcol u₂ 1 (fun a ↦ by simp [U])).symm
        rw [hc0, hc1, hDv, hDu₂, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, hv_norm,
          hu₂_norm]
        simp only [mul_one, sq_abs]; ring
      rw [htr_eq, hnorm_DU]
    linarith [show (Uᵀ * (Dᵀ * D) * U).trace = (Uᵀ * Dᵀ * D * U).trace by
      simp only [Matrix.mul_assoc]]

private lemma frobenius_norm_sq_le_card_mul_spectralNorm_sq_symm
    {M : Matrix (Fin n) (Fin n) ℝ} (hMs : M.IsSymm) :
    ‖M‖ ^ 2 ≤ (n : ℝ) * Matrix.spectralNorm M ^ 2 := by
  classical
  have hMh : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hMs
  have hnorm_eq : Matrix.spectralNorm M = ‖hMh.eigenvalues‖ := by
    simpa only [Matrix.spectralNorm_eq_l2OpNorm] using hMh.l2_opNorm_eq_norm_eigenvalues
  have htr : ‖M‖ ^ 2 = ∑ i : Fin n, hMh.eigenvalues i ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_aux, hMs.eq]
    have hMM : M * M = Unitary.conjStarAlgAut ℝ _ hMh.eigenvectorUnitary
        (Matrix.diagonal (fun i ↦ hMh.eigenvalues i ^ 2)) := by
      conv_lhs => rw [hMh.spectral_theorem]
      rw [← map_mul, Matrix.diagonal_mul_diagonal]
      congr 1; congr 1; ext i; simp [sq]
    rw [hMM, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
  rw [htr]
  calc ∑ i : Fin n, hMh.eigenvalues i ^ 2
      ≤ ∑ _i : Fin n, Matrix.spectralNorm M ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : |hMh.eigenvalues i| ≤ Matrix.spectralNorm M := by
          rw [hnorm_eq, ← Real.norm_eq_abs]; exact norm_le_pi_norm hMh.eigenvalues i
        exact ((sq_le_sq₀ (abs_nonneg _)
          (Matrix.spectralNorm_nonneg M)).mpr h1).trans_eq' (sq_abs _)
    _ = (n : ℝ) * Matrix.spectralNorm M ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Eigengap curvature inequality (Frobenius form with factor `γ / 2`, Liu–Wen–Zhang 2014):
for symmetric `A`, Rayleigh–Stiefel maximizer `X'`, arbitrary `X ∈ stiefelMatrixSet`, and
`0 ≤ γ ≤ eigengap p A`, `(γ / 2) * ‖symmProjector X' - symmProjector X‖ ^ 2 ≤
(X'ᵀ * A.toMatrix * X').trace - (Xᵀ * A.toMatrix * X).trace`. -/
theorem half_eigengap_curv_le_trace_sub_of_isRayleighStiefelMax
    (A : Matrix.SymmFrobenius (Fin n)) {X' X : Matrix (Fin n) (Fin p) ℝ}
    (hX' : Matrix.IsRayleighStiefelMax A.toMatrix X')
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p)) {γ : ℝ} (hγ : 0 ≤ γ)
    (hgap : γ ≤ eigengap p A) :
    (γ / 2) * ‖symmProjector X' - symmProjector X‖ ^ 2 ≤
      (X'ᵀ * A.toMatrix * X').trace - (Xᵀ * A.toMatrix * X).trace := by
  have htr_ge : 0 ≤ (X'ᵀ * A.toMatrix * X').trace - (Xᵀ * A.toMatrix * X).trace :=
    sub_nonneg.mpr (hX'.trace_le hX)
  rcases hγ.eq_or_lt with rfl | hγpos
  · simpa using htr_ge
  have hpn_pos : 0 < p ∧ p < n := by
    by_contra hnot
    have h0 : eigengap p A = 0 := by rw [eigengap_def, dite_eq_right_of_eq_false (eq_false hnot)]
    linarith
  have hp : 0 < p := hpn_pos.1
  have hpn : p < n := hpn_pos.2
  classical
  let hA := A.isHermitian_toMatrix
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let castIdx : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  let b : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ hA.eigenvectorBasis (e (castIdx i))
  let lam : Fin n → ℝ := fun i ↦ hA.eigenvalues₀ (castIdx i)
  have hAb : ∀ i : Fin n, A.toMatrix.toEuclideanLin (b i) = lam i • b i := fun i ↦ by
    ext j
    have hmv := hA.mulVec_eigenvectorBasis (e (castIdx i))
    rw [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] at hmv
    change (A.toMatrix *ᵥ (b i).ofLp) j = lam i * (b i).ofLp j
    rw [congrFun hmv j, Pi.smul_apply, smul_eq_mul]
  have hb_orth : Orthonormal ℝ b :=
    hA.eigenvectorBasis.orthonormal.comp (e ∘ castIdx) (e.injective.comp castIdx.injective)
  have hb_span : ⊤ ≤ Submodule.span ℝ (Set.range b) := by
    rw [show Set.range b = Set.range hA.eigenvectorBasis from by
      change Set.range (hA.eigenvectorBasis ∘ (e ∘ castIdx)) = Set.range hA.eigenvectorBasis
      exact (e.surjective.comp castIdx.surjective).range_comp hA.eigenvectorBasis]
    exact hA.eigenvectorBasis.toBasis.span_eq.ge
  let bon : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    OrthonormalBasis.mk hb_orth hb_span
  have hbon_apply : ∀ i, bon i = b i := fun i ↦ OrthonormalBasis.coe_mk hb_orth hb_span ▸ rfl
  let weights : Matrix (Fin n) (Fin p) ℝ → Fin n → ℝ := fun U i ↦
    ∑ j : Fin p, inner ℝ (b i) (WithLp.toLp 2 (U.col j)) ^ 2
  have hU_orth : ∀ {U : Matrix (Fin n) (Fin p) ℝ}, U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p) →
      Orthonormal ℝ (fun j : Fin p ↦ WithLp.toLp 2 (U.col j)) := by
    intro U hU
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    have hdot := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hU) j₁) j₂
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.col_apply, mul_comm, Matrix.one_apply, eq_comm] using hdot
  have hU_trace : ∀ {U : Matrix (Fin n) (Fin p) ℝ},
      (Uᵀ * A.toMatrix * U).trace = ∑ i : Fin n, lam i * weights U i := by
    intro U
    have h1 : (Uᵀ * A.toMatrix * U).trace =
        ∑ j : Fin p, inner ℝ (WithLp.toLp 2 (U.col j))
          (A.toMatrix.toEuclideanLin (WithLp.toLp 2 (U.col j))) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Matrix.col_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [A.isSymm_toMatrix.apply l k]; ring
    have h2 : ∀ u : EuclideanSpace ℝ (Fin n),
        inner ℝ u (A.toMatrix.toEuclideanLin u) = ∑ i : Fin n, lam i * inner ℝ (b i) u ^ 2 := by
      intro u
      have hu : u = ∑ i : Fin n, inner ℝ (b i) u • b i := by
        simpa only [hbon_apply, OrthonormalBasis.repr_apply_apply] using (bon.sum_repr' u).symm
      conv_lhs => rw [hu]
      simp only [map_sum, map_smul, hAb, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right, (orthonormal_iff_ite.mp hb_orth)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [sq]; ring
    simp_rw [h1, h2, weights, Finset.mul_sum]
    exact Finset.sum_comm
  have hweights_props : ∀ {U : Matrix (Fin n) (Fin p) ℝ},
      U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p) →
      (∀ i, 0 ≤ weights U i ∧ weights U i ≤ 1) ∧ ∑ i : Fin n, weights U i = (p : ℝ) := by
    intro U hU
    have hu := hU_orth hU
    refine ⟨fun i ↦ ⟨Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, ?_⟩, ?_⟩
    · simpa [weights, real_inner_comm, hb_orth.norm_eq_one i] using
        hu.sum_inner_products_le (s := Finset.univ) (b i)
    · simp_rw [weights]; rw [Finset.sum_comm]
      calc ∑ j : Fin p, ∑ i : Fin n, inner ℝ (b i) (WithLp.toLp 2 (U.col j)) ^ 2
          = ∑ j : Fin p, ‖WithLp.toLp 2 (U.col j)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simpa only [hbon_apply, OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
              using bon.sum_sq_norm_inner_right (WithLp.toLp 2 (U.col j))
        _ = ∑ _j : Fin p, (1 : ℝ) := Finset.sum_congr rfl fun j _ ↦ by
            rw [hu.norm_eq_one j, one_pow]
        _ = (p : ℝ) := by simp
  let U₀ : Matrix (Fin n) (Fin p) ℝ := Matrix.of fun a j ↦ (b (Fin.castLE hpn.le j)).ofLp a
  have hU₀ : U₀ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext j₁ j₂
    have hj : inner ℝ (b (Fin.castLE hpn.le j₁)) (b (Fin.castLE hpn.le j₂)) =
        if j₁ = j₂ then 1 else 0 := by
      rw [orthonormal_iff_ite.mp hb_orth]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (Fin.ext (by simpa only [Fin.val_castLE] using congrArg Fin.val h1)) h2
      · exact absurd (congrArg (Fin.castLE hpn.le) h2) h1
      · rfl
    simpa [U₀, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.one_apply, mul_comm] using hj
  have hU₀_trace : (U₀ᵀ * A.toMatrix * U₀).trace =
      ∑ i : Fin p, lam (Fin.castLE hpn.le i) := by
    have h1 : (U₀ᵀ * A.toMatrix * U₀).trace =
        ∑ j : Fin p, inner ℝ (b (Fin.castLE hpn.le j))
          (A.toMatrix.toEuclideanLin (b (Fin.castLE hpn.le j))) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, U₀, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [A.isSymm_toMatrix.apply l k]; ring
    rw [h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hAb, real_inner_smul_right, orthonormal_iff_ite.mp hb_orth]
    simp only [ite_true, mul_one]
  let idx_p1 : Fin n := ⟨p - 1, by omega⟩
  let idx_p : Fin n := ⟨p, hpn⟩
  have hgap_lam : γ ≤ lam idx_p1 - lam idx_p := by
    have hidx1 : castIdx idx_p1 = ⟨p - 1, by simp; omega⟩ := by ext; rfl
    have hidx2 : castIdx idx_p = ⟨p, by simp; omega⟩ := by ext; rfl
    dsimp [lam]; rw [hidx1, hidx2, ← eigengap_eq_of_pos_of_lt hp hpn A]; exact hgap
  have hkyfan_gap : ∀ {U : Matrix (Fin n) (Fin p) ℝ},
      U ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p) →
      (lam idx_p1 - lam idx_p) * (∑ j : Fin p, (1 - weights U (Fin.castLE hpn.le j))) ≤
        (U₀ᵀ * A.toMatrix * U₀).trace - (Uᵀ * A.toMatrix * U).trace := by
    intro U hU
    obtain ⟨hw01, hwsum⟩ := hweights_props hU
    let S₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < p
    let S₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ p ≤ (i : ℕ)
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : S₁ ∪ S₂ = Finset.univ := by
      ext i
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge (i : ℕ) p
    have hS₁_sum : ∀ g : Fin n → ℝ, ∑ i ∈ S₁, g i = ∑ j : Fin p, g (Fin.castLE hpn.le j) := by
      intro g
      refine (Finset.sum_bij (fun (j : Fin p) _ ↦ Fin.castLE hpn.le j) ?_ ?_ ?_
        (fun _ _ ↦ rfl)).symm
      · intro j _; simp [S₁, j.isLt]
      · intro j₁ _ j₂ _ h
        exact Fin.ext (by simpa only [Fin.val_castLE] using congrArg Fin.val h)
      · intro i hi; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
    have hsum_split : ∑ j : Fin p, (1 - weights U (Fin.castLE hpn.le j)) =
        ∑ i ∈ S₂, weights U i := by
      rw [← hS₁_sum (fun i ↦ 1 - weights U i), Finset.sum_sub_distrib, Finset.sum_const,
        show S₁.card = p from by
          have := hS₁_sum (fun _ ↦ (1 : ℝ))
          simpa [Finset.sum_const, nsmul_eq_mul] using this,
        nsmul_eq_mul, mul_one]
      have htot : ∑ i ∈ S₁, weights U i + ∑ i ∈ S₂, weights U i = (p : ℝ) := by
        rw [← Finset.sum_union hdisj, hunion, hwsum]
      linarith
    have hlow₁ : lam idx_p1 * ∑ i ∈ S₁, (1 - weights U i) ≤
        ∑ i ∈ S₁, lam i * (1 - weights U i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro i hi
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact mul_le_mul_of_nonneg_right
        (hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by
          change (i : ℕ) ≤ p - 1; omega))) (sub_nonneg.mpr (hw01 i).2)
    have hupp₂ : ∑ i ∈ S₂, lam i * weights U i ≤ lam idx_p * ∑ i ∈ S₂, weights U i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro i hi
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact mul_le_mul_of_nonneg_right
        (hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hi)) (hw01 i).1
    have hsum₁ : ∑ i ∈ S₁, (1 - weights U i) = ∑ i ∈ S₂, weights U i := by
      rw [hS₁_sum (fun i ↦ 1 - weights U i), hsum_split]
    have htot_lam : ∑ i : Fin n, lam i * weights U i =
        ∑ i ∈ S₁, lam i * weights U i + ∑ i ∈ S₂, lam i * weights U i := by
      rw [← hunion, Finset.sum_union hdisj]
    have hdiff : ∑ i ∈ S₁, lam i - (∑ i ∈ S₁, lam i * weights U i + ∑ i ∈ S₂, lam i * weights U i) =
        ∑ i ∈ S₁, lam i * (1 - weights U i) - ∑ i ∈ S₂, lam i * weights U i := by
      have hsub : ∑ i ∈ S₁, lam i * (1 - weights U i) =
          ∑ i ∈ S₁, lam i - ∑ i ∈ S₁, lam i * weights U i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    rw [hU₀_trace, hU_trace, htot_lam, ← hS₁_sum lam, hdiff, hsum_split, ← hsum₁, sub_mul]
    linarith [show lam idx_p * ∑ i ∈ S₁, (1 - weights U i) = lam idx_p * ∑ i ∈ S₂, weights U i by
      rw [hsum₁]]
  have hX'_gap := hkyfan_gap hX'.mem_stiefelMatrixSet
  have hX'_max : (X'ᵀ * A.toMatrix * X').trace = (U₀ᵀ * A.toMatrix * U₀).trace := by
    refine le_antisymm ?_ (hX'.trace_le hU₀)
    have hnn : 0 ≤ (lam idx_p1 - lam idx_p) *
        ∑ j : Fin p, (1 - weights X' (Fin.castLE hpn.le j)) :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun j _ ↦
        sub_nonneg.mpr ((hweights_props hX'.mem_stiefelMatrixSet).1 _).2)
    have h0 : 0 ≤ (U₀ᵀ * A.toMatrix * U₀).trace - (X'ᵀ * A.toMatrix * X').trace :=
      hnn.trans hX'_gap
    linarith
  have hX'_w : ∑ j : Fin p, (1 - weights X' (Fin.castLE hpn.le j)) = 0 := by
    have hnn : 0 ≤ ∑ j : Fin p, (1 - weights X' (Fin.castLE hpn.le j)) :=
      Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr ((hweights_props hX'.mem_stiefelMatrixSet).1 _).2
    rw [hX'_max, sub_self] at hX'_gap
    nlinarith [mul_le_mul_of_nonneg_right hgap_lam hnn]
  have hU₀X'_norm : ‖U₀ᵀ * X'‖ ^ 2 = (p : ℝ) := by
    have hcalc : ‖U₀ᵀ * X'‖ ^ 2 = ∑ j : Fin p, weights X' (Fin.castLE hpn.le j) := by
      rw [frobenius_norm_sq_eq_sum_sq_aux]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [weights, Matrix.mul_apply, Matrix.transpose_apply, U₀, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.col_apply]
      exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    rw [hcalc]
    have hsum1 : ∑ j : Fin p, (1 : ℝ) = (p : ℝ) := by simp
    linarith [Finset.sum_sub_distrib (s := Finset.univ) (f := fun _ : Fin p ↦ (1 : ℝ))
      (g := fun j ↦ weights X' (Fin.castLE hpn.le j))]
  have hproj_eq : symmProjector X' = symmProjector U₀ := by
    apply Matrix.SymmFrobenius.toMatrix_injective
    rw [toMatrix_symmProjector, toMatrix_symmProjector, ← Matrix.orthonormalProjMat_def,
      ← Matrix.orthonormalProjMat_def, ← Matrix.grassmannChordalDistSq_eq_zero_iff,
      Matrix.grassmannChordalDistSq_comm,
      Matrix.grassmannChordalDistSq_eq_two_mul_card_sub hU₀ hX'.mem_stiefelMatrixSet,
      Fintype.card_fin, hU₀X'_norm]
    ring
  have hU₀X_norm : ‖U₀ᵀ * X‖ ^ 2 = ∑ j : Fin p, weights X (Fin.castLE hpn.le j) := by
    rw [frobenius_norm_sq_eq_sum_sq_aux]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [weights, Matrix.mul_apply, Matrix.transpose_apply, U₀, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.col_apply]
    exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  have hdist_sq : ‖symmProjector X' - symmProjector X‖ ^ 2 =
      2 * ∑ j : Fin p, (1 - weights X (Fin.castLE hpn.le j)) := by
    rw [hproj_eq]
    change Matrix.grassmannChordalDistSq U₀ X =
      2 * ∑ j : Fin p, (1 - weights X (Fin.castLE hpn.le j))
    rw [Matrix.grassmannChordalDistSq_eq_two_mul_card_sub hU₀ hX, Fintype.card_fin, hU₀X_norm,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]; ring
  have hX_gap := hkyfan_gap hX
  rw [← hX'_max] at hX_gap
  have hsum_nn : 0 ≤ ∑ j : Fin p, (1 - weights X (Fin.castLE hpn.le j)) :=
    Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr ((hweights_props hX).1 _).2
  calc (γ / 2) * ‖symmProjector X' - symmProjector X‖ ^ 2
      = γ * ∑ j : Fin p, (1 - weights X (Fin.castLE hpn.le j)) := by rw [hdist_sq]; ring
    _ ≤ (lam idx_p1 - lam idx_p) * ∑ j : Fin p, (1 - weights X (Fin.castLE hpn.le j)) :=
        mul_le_mul_of_nonneg_right hgap_lam hsum_nn
    _ ≤ (X'ᵀ * A.toMatrix * X').trace - (Xᵀ * A.toMatrix * X).trace := hX_gap

/-- Spectral-norm form of the eigengap curvature inequality (Liu–Wen–Zhang 2014):
`γ * spectralNorm (X' * X'ᵀ - X * Xᵀ) ^ 2 ≤ (X'ᵀ * A * X').trace - (Xᵀ * A * X).trace`. -/
theorem spectralNorm_eigengap_curv_le_trace_sub_of_isRayleighStiefelMax
    (A : Matrix.SymmFrobenius (Fin n)) {X' X : Matrix (Fin n) (Fin p) ℝ}
    (hX' : Matrix.IsRayleighStiefelMax A.toMatrix X')
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p)) {γ : ℝ} (hγ : 0 ≤ γ)
    (hgap : γ ≤ eigengap p A) :
    γ * Matrix.spectralNorm (symmProjector X' - symmProjector X).toMatrix ^ 2 ≤
      (X'ᵀ * A.toMatrix * X').trace - (Xᵀ * A.toMatrix * X).trace := by
  have h2 := two_mul_spectralNorm_proj_sub_sq_le_frobenius_sq
    (Matrix.isSymm_orthonormalProjMat X') (Matrix.isSymm_orthonormalProjMat X)
    (Matrix.orthonormalProjMat_mul_self hX'.mem_stiefelMatrixSet)
    (Matrix.orthonormalProjMat_mul_self hX)
    (by rw [Matrix.trace_orthonormalProjMat hX'.mem_stiefelMatrixSet,
      Matrix.trace_orthonormalProjMat hX])
  have h1 := half_eigengap_curv_le_trace_sub_of_isRayleighStiefelMax A hX' hX hγ hgap
  have hnorm_eq : (symmProjector X' - symmProjector X).toMatrix =
      Matrix.orthonormalProjMat X' - Matrix.orthonormalProjMat X := rfl
  rw [hnorm_eq]
  change γ * Matrix.spectralNorm (Matrix.orthonormalProjMat X' - Matrix.orthonormalProjMat X) ^ 2 ≤
    _
  have hF : ‖Matrix.orthonormalProjMat X' - Matrix.orthonormalProjMat X‖ ^ 2 =
      ‖symmProjector X' - symmProjector X‖ ^ 2 := rfl
  nlinarith [mul_le_mul_of_nonneg_left h2 (div_nonneg hγ zero_le_two)]

/-- Frobenius `γ / n` form of the eigengap curvature inequality (Liu–Wen–Zhang 2014):
`(γ / n) * ‖symmProjector X' - symmProjector X‖ ^ 2 ≤ (X'ᵀ * A * X').trace - (Xᵀ * A * X).trace`. -/
theorem div_card_eigengap_curv_le_trace_sub_of_isRayleighStiefelMax
    (A : Matrix.SymmFrobenius (Fin n)) {X' X : Matrix (Fin n) (Fin p) ℝ}
    (hX' : Matrix.IsRayleighStiefelMax A.toMatrix X')
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p)) {γ : ℝ} (hγ : 0 ≤ γ)
    (hgap : γ ≤ eigengap p A) :
    (γ / (n : ℝ)) * ‖symmProjector X' - symmProjector X‖ ^ 2 ≤
      (X'ᵀ * A.toMatrix * X').trace - (Xᵀ * A.toMatrix * X).trace := by
  have hspec := spectralNorm_eigengap_curv_le_trace_sub_of_isRayleighStiefelMax A hX' hX hγ hgap
  by_cases hn : n = 0
  · subst hn; simp only [Nat.cast_zero, div_zero, zero_mul]
    exact sub_nonneg.mpr (hX'.trace_le hX)
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hfr := frobenius_norm_sq_le_card_mul_spectralNorm_sq_symm
      (symmProjector X' - symmProjector X).isSymm_toMatrix
    have hF : ‖(symmProjector X' - symmProjector X).toMatrix‖ ^ 2 =
        ‖symmProjector X' - symmProjector X‖ ^ 2 := rfl
    rw [hF] at hfr
    have hdiv : ‖symmProjector X' - symmProjector X‖ ^ 2 / (n : ℝ) ≤
        Matrix.spectralNorm (symmProjector X' - symmProjector X).toMatrix ^ 2 :=
      (div_le_iff₀ hn_pos).mpr (by linarith)
    calc (γ / (n : ℝ)) * ‖symmProjector X' - symmProjector X‖ ^ 2
        = γ * (‖symmProjector X' - symmProjector X‖ ^ 2 / (n : ℝ)) := by ring
      _ ≤ γ * Matrix.spectralNorm (symmProjector X' - symmProjector X).toMatrix ^ 2 :=
          mul_le_mul_of_nonneg_left hdiv hγ
      _ ≤ (X'ᵀ * A.toMatrix * X').trace - (Xᵀ * A.toMatrix * X).trace := hspec

end EigengapCurvature

end Papers.arxiv_2608_05682
