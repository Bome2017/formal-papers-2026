module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marc Aurèle Gilles and Heather Wilber, "Low-Rank Approximation by Randomly Pivoted LU",
arXiv:2601.22344, https://arxiv.org/abs/2601.22344. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Papers.arxiv_2601_22344.Defs
public import Papers.arxiv_2601_22344.TraceRatio

import PaperLib.Analysis.InnerProductSpace.RayleighTrace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Randomly Pivoted Cholesky (RPCholesky) and PSD Nuclear-Norm Trace Identities

This module formalizes PSD Schur-complement updates, the discrete `PMF` Markov model for Randomly
Pivoted Cholesky (RPCholesky) and its expected one-step Schur complement `Phi(C)` (Equation (6)),
and PSD nuclear-norm and truncated-SVD trace identities of Gilles and Wilber, *Low-Rank
Approximation by Randomly Pivoted LU* (`arXiv:2601.22344v1`), proved unconditionally under
standard Lean axioms. The RPCholesky doubling bound (Lemma 2), matrix Jensen chains (Equations
(12)–(13)), and oversampled bound (Theorem 3) are formalized in `RPCholeskyBounds.lean`.

## Main declarations

- **PSD Schur-complement updates**:
  `exists_isHermitian_mul_self_of_posSemidef`, `posSemidef_mul_idem_mul`,
  `posSemidef_sub_mul_idem_mul`, `entry_eq_zero_of_posSemidef_diag_eq_zero`,
  `posSemidef_luStep_diag`, `luStep_diag_le_self`.
- **RPCholesky `PMF` Markov model & Equation (6)**:
  `rpcholPivotPMF`, `rpcholStateStepPMF`, `rpcholStatePMF`, `rpcholStepPMF`,
  `rpcholResidualPMF`, `rpcholApproxPMF`, `mem_support_rpcholStatePMF`,
  `rpcholResidualPMF_succ_eq_bind`, `rpcholResidualPMF_succ_eq_step_bind`,
  `integral_rpcholStepPMF`, `integral_rpcholApproxPMF_trace_sub`, `integral_rpcholStepPMF_id`.
- **PSD nuclear norm & truncated SVD tail trace**:
  `tailTrace`, `re_trace_eq_sum_singularValues_of_posSemidef`,
  `re_trace_eq_schattenNorm_one_of_posSemidef`,
  `toEuclideanLin_apply_rightSingularBasis_of_posSemidef`,
  `posSemidef_sub_truncatedSVD_of_posSemidef`, `re_trace_sub_truncatedSVD_of_posSemidef`.

## Source correspondence

- Section 2.1 (`paper.tex`, line 162, `arXiv:2601.22344v1`):
  `re_trace_eq_schattenNorm_one_of_posSemidef`, `re_trace_sub_truncatedSVD_of_posSemidef`.
- Section 2.3.5 (lines 289–322): `rpcholPivotPMF`, `rpcholStatePMF`, `rpcholResidualPMF`,
  `rpcholApproxPMF`.
- Section 3.1, `\label{eq:rpchol_schur_complement}` (lines 335–339):
  `integral_rpcholStepPMF_id`.

## Formalization Notes
None.
-/

public section

noncomputable section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2601_22344

/-! ### 1. PSD Schur-complement updates and Hermitian square-root factorization -/

section PosSemidefSchur

variable {n : Type*} [Fintype n]

/-- Every complex positive semidefinite matrix `C` admits a Hermitian square root `S` satisfying
`S.IsHermitian` and `S * S = C`. -/
theorem exists_isHermitian_mul_self_of_posSemidef {C : Matrix n n ℂ} (hC : C.PosSemidef) :
    ∃ S : Matrix n n ℂ, S.IsHermitian ∧ S * S = C := by
  classical
  let hH := hC.isHermitian
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  let d := hH.eigenvalues
  let D : Matrix n n ℂ := Matrix.diagonal fun k ↦ ((Real.sqrt (d k) : ℝ) : ℂ)
  have hD : D.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  refine ⟨U * D * Uᴴ, ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hD.eq, Matrix.mul_assoc]
  · have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
    have hDD : D * D = Matrix.diagonal fun k ↦ (d k : ℂ) := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        dsimp only [d]
        rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (hC.eigenvalues_nonneg i)]
      · simp [hij]
    calc (U * D * Uᴴ) * (U * D * Uᴴ)
        = U * (D * (Uᴴ * U) * D) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal fun k ↦ (d k : ℂ)) * Uᴴ := by rw [hU, Matrix.mul_one, hDD]
      _ = C := by
          conv_rhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
          rfl

/-- If `S` and `Q` are Hermitian and `Q` is idempotent (`Q * Q = Q`), then `S * Q * S` is positive
semidefinite. -/
theorem posSemidef_mul_idem_mul {S Q : Matrix n n ℂ} (hS : S.IsHermitian) (hQ : Q.IsHermitian)
    (hQ2 : Q * Q = Q) : (S * Q * S).PosSemidef := by
  have heq : S * Q * S = (S * Q) * (S * Q)ᴴ := by
    rw [Matrix.conjTranspose_mul, hQ.eq, hS.eq]
    calc S * Q * S = S * (Q * Q) * S := by rw [hQ2]
      _ = (S * Q) * (Q * S) := by simp only [Matrix.mul_assoc]
  rw [heq]
  exact Matrix.posSemidef_self_mul_conjTranspose (S * Q)

/-- If `S` is Hermitian with `S * S = C` and `Q` is Hermitian idempotent (`Q * Q = Q`), then
`C - S * Q * S` is positive semidefinite. -/
theorem posSemidef_sub_mul_idem_mul {C S Q : Matrix n n ℂ} (hS : S.IsHermitian) (hSC : S * S = C)
    (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q) : (C - S * Q * S).PosSemidef := by
  classical
  have h1Q : (1 - Q).IsHermitian := Matrix.isHermitian_one.sub hQ
  have h1Q2 : (1 - Q) * (1 - Q) = 1 - Q := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hQ2]
    abel
  have heq : C - S * Q * S = S * (1 - Q) * S := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hSC]
  rw [heq]
  exact posSemidef_mul_idem_mul hS h1Q h1Q2

omit [Fintype n] in
/-- Diagonal entries of a Hermitian matrix equal their real parts cast to `ℂ`. -/
theorem diag_eq_ofReal_re_of_isHermitian {C : Matrix n n ℂ} (hC : C.IsHermitian) (i : n) :
    ((C i i).re : ℂ) = C i i := by
  have him : (C i i).im = 0 := by
    have h := congrArg Complex.im (hC.apply i i)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  exact Complex.ext rfl him.symm

/-- The trace of a Hermitian matrix equals its real part cast to `ℂ`. -/
theorem trace_eq_ofReal_re_of_isHermitian {C : Matrix n n ℂ} (hC : C.IsHermitian) :
    ((C.trace).re : ℂ) = C.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ diag_eq_ofReal_re_of_isHermitian hC i

omit [Fintype n] in
/-- Diagonal entries of a positive semidefinite matrix have nonnegative real part. -/
theorem re_diag_nonneg_of_posSemidef [Finite n] {C : Matrix n n ℂ} (hC : C.PosSemidef) (i : n) :
    0 ≤ (C i i).re := by
  have := Fintype.ofFinite n
  obtain ⟨S, hS, hSC⟩ := exists_isHermitian_mul_self_of_posSemidef hC
  have hdiag : (C i i).re = ∑ k : n, Complex.normSq (S k i) := by
    rw [← hSC, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : S i k = star (S k i) := (hS.apply i k).symm
    rw [hk, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  rw [hdiag]
  exact Finset.sum_nonneg fun k _ ↦ Complex.normSq_nonneg (S k i)

omit [Fintype n] in
/-- If a positive semidefinite matrix `C` has `C i i = 0`, then column `i` and row `i` of `C`
vanish identically. -/
theorem entry_eq_zero_of_posSemidef_diag_eq_zero [Finite n] {C : Matrix n n ℂ} (hC : C.PosSemidef)
    {i : n} (hi : C i i = 0) (r : n) : C r i = 0 ∧ C i r = 0 := by
  have := Fintype.ofFinite n
  obtain ⟨S, hS, hSC⟩ := exists_isHermitian_mul_self_of_posSemidef hC
  have hsum : ∑ k : n, Complex.normSq (S k i) = 0 := by
    have hdiag : ((∑ k : n, Complex.normSq (S k i) : ℝ) : ℂ) = C i i := by
      rw [← hSC, Matrix.mul_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [(hS.apply i k).symm, Complex.star_def, Complex.normSq_eq_conj_mul_self]
    rw [hi] at hdiag
    exact Complex.ofReal_eq_zero.mp hdiag
  have hSki (k : n) : S k i = 0 :=
    Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Complex.normSq_nonneg _).mp hsum k (Finset.mem_univ k))
  have hcol : C r i = 0 := by
    rw [← hSC, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hSki k, mul_zero]
  refine ⟨hcol, ?_⟩
  rw [← hC.isHermitian.apply i r, hcol, star_zero]

/-- The real part of the trace of a positive semidefinite matrix is nonnegative. -/
theorem re_trace_nonneg_of_posSemidef {C : Matrix n n ℂ} (hC : C.PosSemidef) :
    0 ≤ (C.trace).re := by
  rw [Matrix.trace, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ re_diag_nonneg_of_posSemidef hC i

/-- For a positive semidefinite matrix `C`, `(C.trace).re = 0` if and only if `C = 0`. -/
theorem re_trace_eq_zero_iff_of_posSemidef {C : Matrix n n ℂ} (hC : C.PosSemidef) :
    (C.trace).re = 0 ↔ C = 0 := by
  refine ⟨fun htr ↦ ?_, fun h0 ↦ by simp [h0]⟩
  rw [Matrix.trace, Complex.re_sum] at htr
  have hdiag (i : n) : C i i = 0 := by
    have hre := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      re_diag_nonneg_of_posSemidef hC j).mp htr i (Finset.mem_univ i)
    rw [← diag_eq_ofReal_re_of_isHermitian hC.isHermitian i, hre, Complex.ofReal_zero]
  ext r i
  exact (entry_eq_zero_of_posSemidef_diag_eq_zero hC (hdiag i) r).1

/-- For a nonzero positive semidefinite matrix `C`, `0 < (C.trace).re`. -/
theorem re_trace_pos_of_posSemidef {C : Matrix n n ℂ} (hC : C.PosSemidef) (h0 : C ≠ 0) :
    0 < (C.trace).re :=
  lt_of_le_of_ne (re_trace_nonneg_of_posSemidef hC)
    (Ne.symm ((re_trace_eq_zero_iff_of_posSemidef hC).not.mpr h0))

/-- For a positive semidefinite matrix `C`, `C.trace = 0` if and only if `C = 0`. -/
theorem trace_eq_zero_iff_of_posSemidef {C : Matrix n n ℂ} (hC : C.PosSemidef) :
    C.trace = 0 ↔ C = 0 := by
  rw [← trace_eq_ofReal_re_of_isHermitian hC.isHermitian, Complex.ofReal_eq_zero,
    re_trace_eq_zero_iff_of_posSemidef hC]

omit [Fintype n] in
/-- Diagonal rank-one Gaussian elimination update `rankOneUpdate C i i` of a PSD matrix `C` is
positive semidefinite. -/
theorem posSemidef_rankOneUpdate_diag [Finite n] {C : Matrix n n ℂ} (hC : C.PosSemidef) (i : n) :
    (rankOneUpdate C i i).PosSemidef := by
  by_cases hi : C i i = 0
  · rw [rankOneUpdate_of_entry_eq_zero hi]
    exact Matrix.PosSemidef.zero
  · have hpos : 0 < (C i i).re := lt_of_le_of_ne (re_diag_nonneg_of_posSemidef hC i) fun h0 ↦
      hi (by rw [← diag_eq_ofReal_re_of_isHermitian hC.isHermitian i, ← h0, Complex.ofReal_zero])
    let L : Matrix n Unit ℂ := Matrix.of fun r _ ↦ C r i
    have heq : rankOneUpdate C i i = ((C i i).re)⁻¹ • (L * Lᴴ) := by
      ext r c
      simp only [rankOneUpdate_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_unique,
        Matrix.conjTranspose_apply, L, Matrix.of_apply, Complex.real_smul, Complex.ofReal_inv]
      rw [diag_eq_ofReal_re_of_isHermitian hC.isHermitian i]
      congr 2
      exact (hC.isHermitian.apply i c).symm
    rw [heq]
    exact (Matrix.posSemidef_self_mul_conjTranspose L).smul (inv_nonneg.mpr hpos.le)

omit [Fintype n] in
/-- Diagonal Schur-complement step `luStep C i i` of a PSD matrix satisfies `luStep C i i ≤ C` in
the Loewner order. -/
theorem luStep_diag_le_self [Finite n] {C : Matrix n n ℂ} (hC : C.PosSemidef) (i : n) :
    luStep C i i ≤ C := by
  rw [Matrix.le_iff, luStep_def, sub_sub_cancel]
  exact posSemidef_rankOneUpdate_diag hC i

omit [Fintype n] in
/-- Diagonal Schur-complement step `luStep C i i` preserves positive semidefiniteness. -/
theorem posSemidef_luStep_diag [Finite n] {C : Matrix n n ℂ} (hC : C.PosSemidef) (i : n) :
    (luStep C i i).PosSemidef := by
  have := Fintype.ofFinite n
  classical
  by_cases hi : C i i = 0
  · rw [luStep_of_entry_eq_zero hi]
    exact hC
  · obtain ⟨S, hS, hSC⟩ := exists_isHermitian_mul_self_of_posSemidef hC
    have hpos : 0 < (C i i).re := lt_of_le_of_ne (re_diag_nonneg_of_posSemidef hC i) fun h0 ↦
      hi (by rw [← diag_eq_ofReal_re_of_isHermitian hC.isHermitian i, ← h0, Complex.ofReal_zero])
    let c : ℝ := (Real.sqrt (C i i).re)⁻¹
    let w : Matrix n Unit ℂ := Matrix.of fun k _ ↦ (c : ℂ) * S k i
    have hww : wᴴ * w = 1 := by
      ext a b
      rw [Subsingleton.elim a (), Subsingleton.elim b ()]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, w,
        Matrix.of_apply, star_mul', RCLike.star_def, Complex.conj_ofReal]
      have hterm (k : n) :
          (c : ℂ) * (starRingEnd ℂ) (S k i) * ((c : ℂ) * S k i) =
            ((c ^ 2 : ℝ) : ℂ) * (S i k * S k i) := by
        have hk : (starRingEnd ℂ) (S k i) = S i k := hS.apply i k
        rw [hk]
        push_cast
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hSS : ∑ k : n, S i k * S k i = ((C i i).re : ℂ) := by
        have hm := congrFun (congrFun hSC i) i
        rw [Matrix.mul_apply] at hm
        rw [hm, diag_eq_ofReal_re_of_isHermitian hC.isHermitian i]
      have hc2 : c ^ 2 * (C i i).re = 1 := by
        dsimp only [c]
        rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      rw [hSS, ← Complex.ofReal_mul, hc2, Complex.ofReal_one]
    let Q : Matrix n n ℂ := w * wᴴ
    have hQ : Q.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self w
    have hQ2 : Q * Q = Q := by
      calc (w * wᴴ) * (w * wᴴ)
          = w * (wᴴ * w) * wᴴ := by simp only [Matrix.mul_assoc]
        _ = Q := by rw [hww, Matrix.mul_one]
    have hSQS : S * Q * S = rankOneUpdate C i i := by
      have hSw (r : n) : (S * w) r () = (c : ℂ) * C r i := by
        simp only [w, Matrix.mul_apply, Matrix.of_apply]
        simp_rw [← mul_assoc, mul_comm (S r _) (c : ℂ), mul_assoc, ← Finset.mul_sum]
        congr 1
        exact congrFun (congrFun hSC r) i
      have hc_inv : ((c ^ 2 : ℝ) : ℂ) = (C i i)⁻¹ := by
        dsimp only [c]
        rw [inv_pow, Real.sq_sqrt hpos.le, Complex.ofReal_inv,
          diag_eq_ofReal_re_of_isHermitian hC.isHermitian i]
      ext r s
      have heq : (S * Q * S) r s = ((S * w) * (S * w)ᴴ) r s := by
        simp only [Q, Matrix.conjTranspose_mul, hS.eq, Matrix.mul_assoc]
      rw [heq, Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply, hSw r, hSw s,
        star_mul', RCLike.star_def, Complex.conj_ofReal, show (starRingEnd ℂ) (C s i) = C i s from
        hC.isHermitian.apply i s, rankOneUpdate_apply, ← hc_inv]
      push_cast
      ring
    rw [luStep_def, ← hSQS]
    exact posSemidef_sub_mul_idem_mul hS hSC hQ hQ2

end PosSemidefSchur

/-! ### 2. Discrete `PMF` Markov model for RPCholesky and Equation (6) -/

section RpcholPMF

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n]

private lemma sum_re_diag_div_re_trace {C : Matrix n n ℂ} (hC : C.PosSemidef) (h0 : C ≠ 0) :
    ∑ i : n, (C i i).re / (C.trace).re = 1 := by
  rw [← Finset.sum_div, show ∑ i : n, (C i i).re = (C.trace).re by simp [Matrix.trace],
    div_self (re_trace_pos_of_posSemidef hC h0).ne']

/-- One-step diagonal pivot distribution of RPCholesky from a nonzero PSD matrix `C`:
index `i` is sampled with probability `(C i i).re / (C.trace).re`. -/
def rpcholPivotPMF (C : Matrix n n ℂ) (hC : C.PosSemidef) (h0 : C ≠ 0) : PMF n :=
  PMF.ofFintype (fun i : n ↦ ENNReal.ofReal ((C i i).re / (C.trace).re)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        div_nonneg (re_diag_nonneg_of_posSemidef hC i) (re_trace_nonneg_of_posSemidef hC),
      sum_re_diag_div_re_trace hC h0, ENNReal.ofReal_one]

/-- Definitional formula for `rpcholPivotPMF`. -/
theorem rpcholPivotPMF_def (C : Matrix n n ℂ) (hC : C.PosSemidef) (h0 : C ≠ 0)
    (hsum : ∑ i : n, ENNReal.ofReal ((C i i).re / (C.trace).re) = 1) :
    rpcholPivotPMF C hC h0 =
      PMF.ofFintype (fun i : n ↦ ENNReal.ofReal ((C i i).re / (C.trace).re)) hsum := by rfl

@[simp]
theorem rpcholPivotPMF_apply (C : Matrix n n ℂ) (hC : C.PosSemidef) (h0 : C ≠ 0) (i : n) :
    rpcholPivotPMF C hC h0 i = ENNReal.ofReal ((C i i).re / (C.trace).re) := by rfl

/-- Diagonal index `i` lies in the support of `rpcholPivotPMF C hC h0` iff `C i i ≠ 0`. -/
theorem mem_support_rpcholPivotPMF_iff (C : Matrix n n ℂ) (hC : C.PosSemidef) (h0 : C ≠ 0)
    (i : n) : i ∈ (rpcholPivotPMF C hC h0).support ↔ C i i ≠ 0 := by
  rw [PMF.mem_support_iff, rpcholPivotPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le,
    div_pos_iff_of_pos_right (re_trace_pos_of_posSemidef hC h0)]
  refine ⟨fun hpos hzero ↦ by simp [hzero] at hpos, fun hne ↦ ?_⟩
  exact lt_of_le_of_ne (re_diag_nonneg_of_posSemidef hC i) fun hre ↦
    hne (by rw [← diag_eq_ofReal_re_of_isHermitian hC.isHermitian i, ← hre, Complex.ofReal_zero])

/-- One-step state transition `(Ahat, R) ↦ (Ahat + rankOneUpdate R i i, luStep R i i)` for
RPCholesky, absorbing when `¬ (R.PosSemidef ∧ R ≠ 0)`. -/
def rpcholStateStepPMF (s : Matrix n n ℂ × Matrix n n ℂ) :
    PMF (Matrix n n ℂ × Matrix n n ℂ) :=
  @dite _ (s.2.PosSemidef ∧ s.2 ≠ 0) (Classical.propDecidable _)
    (fun h ↦ (rpcholPivotPMF s.2 h.1 h.2).map fun i ↦ (s.1 + rankOneUpdate s.2 i i, luStep s.2 i i))
    (fun _ ↦ PMF.pure s)

/-- Definitional formula for `rpcholStateStepPMF`. -/
theorem rpcholStateStepPMF_def (s : Matrix n n ℂ × Matrix n n ℂ) :
    rpcholStateStepPMF s =
      @dite _ (s.2.PosSemidef ∧ s.2 ≠ 0) (Classical.propDecidable _)
        (fun h ↦ (rpcholPivotPMF s.2 h.1 h.2).map
          fun i ↦ (s.1 + rankOneUpdate s.2 i i, luStep s.2 i i))
        (fun _ ↦ PMF.pure s) := by rfl

/-- Expansion of `rpcholStateStepPMF s` when `s.2` is nonzero and positive semidefinite. -/
theorem rpcholStateStepPMF_of_posSemidef_ne_zero {s : Matrix n n ℂ × Matrix n n ℂ}
    (hC : s.2.PosSemidef) (h0 : s.2 ≠ 0) :
    rpcholStateStepPMF s =
      (rpcholPivotPMF s.2 hC h0).map fun i ↦ (s.1 + rankOneUpdate s.2 i i, luStep s.2 i i) := by
  have h : s.2.PosSemidef ∧ s.2 ≠ 0 := ⟨hC, h0⟩
  rw [rpcholStateStepPMF_def]
  split_ifs
  rfl

/-- Absorbing branch of `rpcholStateStepPMF s` when `¬ (s.2.PosSemidef ∧ s.2 ≠ 0)`. -/
theorem rpcholStateStepPMF_of_not {s : Matrix n n ℂ × Matrix n n ℂ}
    (h : ¬ (s.2.PosSemidef ∧ s.2 ≠ 0)) :
    rpcholStateStepPMF s = PMF.pure s := by
  rw [rpcholStateStepPMF_def]
  split_ifs
  rfl

/-- Joint state distribution `(Ahat^{(k)}, C^{(k)})` after `k` steps of RPCholesky from `C`. -/
def rpcholStatePMF (C : Matrix n n ℂ) : ℕ → PMF (Matrix n n ℂ × Matrix n n ℂ)
  | 0 => PMF.pure (0, C)
  | k + 1 => (rpcholStatePMF C k).bind rpcholStateStepPMF

/-- Definitional recursion formula for `rpcholStatePMF`. -/
theorem rpcholStatePMF_def (C : Matrix n n ℂ) (k : ℕ) :
    rpcholStatePMF C k = match k with
      | 0 => PMF.pure (0, C)
      | k' + 1 => (rpcholStatePMF C k').bind rpcholStateStepPMF := by
  cases k <;> rfl

@[simp]
theorem rpcholStatePMF_zero (C : Matrix n n ℂ) :
    rpcholStatePMF C 0 = PMF.pure (0, C) := by rfl

@[simp]
theorem rpcholStatePMF_succ (C : Matrix n n ℂ) (k : ℕ) :
    rpcholStatePMF C (k + 1) = (rpcholStatePMF C k).bind rpcholStateStepPMF := by rfl

/-- One-step residual distribution of RPCholesky applied to `C`, absorbing when
`¬ (C.PosSemidef ∧ C ≠ 0)`. -/
def rpcholStepPMF (C : Matrix n n ℂ) : PMF (Matrix n n ℂ) :=
  @dite _ (C.PosSemidef ∧ C ≠ 0) (Classical.propDecidable _)
    (fun h ↦ (rpcholPivotPMF C h.1 h.2).map fun i ↦ luStep C i i)
    (fun _ ↦ PMF.pure C)

/-- Definitional formula for `rpcholStepPMF`. -/
theorem rpcholStepPMF_def (C : Matrix n n ℂ) :
    rpcholStepPMF C =
      @dite _ (C.PosSemidef ∧ C ≠ 0) (Classical.propDecidable _)
        (fun h ↦ (rpcholPivotPMF C h.1 h.2).map fun i ↦ luStep C i i)
        (fun _ ↦ PMF.pure C) := by rfl

@[simp]
theorem rpcholStepPMF_zero : rpcholStepPMF (0 : Matrix n n ℂ) = PMF.pure 0 := by
  have h : ¬ ((0 : Matrix n n ℂ).PosSemidef ∧ (0 : Matrix n n ℂ) ≠ 0) := fun h' ↦ h'.2 rfl
  rw [rpcholStepPMF_def]
  split_ifs
  rfl

/-- Explicit `PMF.map` formula for `rpcholStepPMF C` when `C` is PSD and nonzero. -/
theorem rpcholStepPMF_of_posSemidef_ne_zero {C : Matrix n n ℂ} (hC : C.PosSemidef) (h0 : C ≠ 0) :
    rpcholStepPMF C = (rpcholPivotPMF C hC h0).map fun i ↦ luStep C i i := by
  have h : C.PosSemidef ∧ C ≠ 0 := ⟨hC, h0⟩
  rw [rpcholStepPMF_def]
  split_ifs
  rfl

/-- Absorbing branch of `rpcholStepPMF C` when `¬ (C.PosSemidef ∧ C ≠ 0)`. -/
theorem rpcholStepPMF_of_not {C : Matrix n n ℂ} (h : ¬ (C.PosSemidef ∧ C ≠ 0)) :
    rpcholStepPMF C = PMF.pure C := by
  rw [rpcholStepPMF_def]
  split_ifs
  rfl

@[simp]
theorem rpcholStateStepPMF_map_snd (s : Matrix n n ℂ × Matrix n n ℂ) :
    (rpcholStateStepPMF s).map Prod.snd = rpcholStepPMF s.2 := by
  by_cases h : s.2.PosSemidef ∧ s.2 ≠ 0
  · rw [rpcholStateStepPMF_of_posSemidef_ne_zero h.1 h.2, PMF.map_comp,
      rpcholStepPMF_of_posSemidef_ne_zero h.1 h.2]
    rfl
  · rw [rpcholStateStepPMF_of_not h, PMF.pure_map, rpcholStepPMF_of_not h]

/-- Marginal distribution of the `k`-step residual matrix `C^{(k)}` of RPCholesky. -/
def rpcholResidualPMF (C : Matrix n n ℂ) (k : ℕ) : PMF (Matrix n n ℂ) :=
  (rpcholStatePMF C k).map Prod.snd

/-- Definitional formula for `rpcholResidualPMF`. -/
theorem rpcholResidualPMF_def (C : Matrix n n ℂ) (k : ℕ) :
    rpcholResidualPMF C k = (rpcholStatePMF C k).map Prod.snd := by rfl

@[simp]
theorem rpcholResidualPMF_zero (C : Matrix n n ℂ) :
    rpcholResidualPMF C 0 = PMF.pure C := by
  rw [rpcholResidualPMF_def, rpcholStatePMF_zero, PMF.pure_map]

/-- One-step residual marginal agrees with `rpcholStepPMF`. -/
theorem rpcholResidualPMF_one (C : Matrix n n ℂ) :
    rpcholResidualPMF C 1 = rpcholStepPMF C := by
  rw [rpcholResidualPMF_def, rpcholStatePMF_succ, rpcholStatePMF_zero, PMF.pure_bind,
    rpcholStateStepPMF_map_snd]

/-- Markov property of `rpcholResidualPMF`: step `k + 1` binds step `k` with `rpcholStepPMF`. -/
theorem rpcholResidualPMF_succ_eq_bind (C : Matrix n n ℂ) (k : ℕ) :
    rpcholResidualPMF C (k + 1) = (rpcholResidualPMF C k).bind rpcholStepPMF := by
  rw [rpcholResidualPMF_def, rpcholStatePMF_succ, PMF.map_bind, rpcholResidualPMF_def,
    PMF.bind_map]
  simp_rw [rpcholStateStepPMF_map_snd]
  rfl

/-- **Chapman–Kolmogorov relation** for the RPCholesky residual chain. -/
theorem rpcholResidualPMF_succ_eq_step_bind (C : Matrix n n ℂ) (k : ℕ) :
    rpcholResidualPMF C (k + 1) = (rpcholStepPMF C).bind (fun B ↦ rpcholResidualPMF B k) := by
  induction k generalizing C with
  | zero => simp [rpcholResidualPMF_one]
  | succ k ih =>
    rw [rpcholResidualPMF_succ_eq_bind, ih, PMF.bind_bind]
    exact congrArg _ (funext fun B ↦ (rpcholResidualPMF_succ_eq_bind B k).symm)

/-- Marginal distribution of the `k`-step Nyström approximant `\hat{A}^{(k)}` of RPCholesky. -/
def rpcholApproxPMF (C : Matrix n n ℂ) (k : ℕ) : PMF (Matrix n n ℂ) :=
  (rpcholStatePMF C k).map Prod.fst

/-- Definitional formula for `rpcholApproxPMF`. -/
theorem rpcholApproxPMF_def (C : Matrix n n ℂ) (k : ℕ) :
    rpcholApproxPMF C k = (rpcholStatePMF C k).map Prod.fst := by rfl

@[simp]
theorem rpcholApproxPMF_zero (C : Matrix n n ℂ) :
    rpcholApproxPMF C 0 = PMF.pure 0 := by
  rw [rpcholApproxPMF_def, rpcholStatePMF_zero, PMF.pure_map]

/-- Every state `(Ahat, R)` in the support of `rpcholStatePMF C k` satisfies `Ahat + R = C`,
`Ahat.rank ≤ k`, and `(C.PosSemidef → R.PosSemidef)`. -/
theorem mem_support_rpcholStatePMF (C : Matrix n n ℂ) (k : ℕ) :
    ∀ s ∈ (rpcholStatePMF C k).support,
      s.1 + s.2 = C ∧ s.1.rank ≤ k ∧ (C.PosSemidef → s.2.PosSemidef) := by
  induction k with
  | zero =>
    intro s hs
    rw [rpcholStatePMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hs
    subst hs
    simp
  | succ k ih =>
    intro s hs
    rw [rpcholStatePMF_succ, PMF.mem_support_bind_iff] at hs
    obtain ⟨t, ht, hst⟩ := hs
    obtain ⟨ht_add, ht_rank, ht_psd⟩ := ih t ht
    by_cases h : t.2.PosSemidef ∧ t.2 ≠ 0
    · rw [rpcholStateStepPMF_of_posSemidef_ne_zero h.1 h.2, PMF.mem_support_map_iff] at hst
      obtain ⟨i, _, rfl⟩ := hst
      exact ⟨by simp only [luStep_def, add_assoc, add_sub_cancel, ht_add],
        (Matrix.rank_add_le _ _).trans (Nat.add_le_add ht_rank (rank_rankOneUpdate_le_one ..)),
        fun _ ↦ posSemidef_luStep_diag h.1 i⟩
    · rw [rpcholStateStepPMF_of_not h, PMF.support_pure, Set.mem_singleton_iff] at hst
      subst hst
      exact ⟨ht_add, ht_rank.trans (Nat.le_succ k), ht_psd⟩

/-- Every residual `R` in the support of `rpcholResidualPMF C k` is positive semidefinite when `C`
is positive semidefinite. -/
theorem posSemidef_of_mem_support_rpcholResidualPMF {C : Matrix n n ℂ} (hC : C.PosSemidef) (k : ℕ)
    {R : Matrix n n ℂ} (hR : R ∈ (rpcholResidualPMF C k).support) : R.PosSemidef := by
  rw [rpcholResidualPMF_def, PMF.mem_support_map_iff] at hR
  obtain ⟨s, hs, rfl⟩ := hR
  exact (mem_support_rpcholStatePMF C k s hs).2.2 hC

/-- Every approximant `Ahat` in the support of `rpcholApproxPMF C k` has rank at most `k`. -/
theorem rank_le_of_mem_support_rpcholApproxPMF (C : Matrix n n ℂ) (k : ℕ)
    {Ahat : Matrix n n ℂ} (hAhat : Ahat ∈ (rpcholApproxPMF C k).support) : Ahat.rank ≤ k := by
  rw [rpcholApproxPMF_def, PMF.mem_support_map_iff] at hAhat
  obtain ⟨s, hs, rfl⟩ := hAhat
  exact (mem_support_rpcholStatePMF C k s hs).2.1

/-- `rpcholStepPMF C` has finite support. -/
theorem finite_support_rpcholStepPMF (C : Matrix n n ℂ) : (rpcholStepPMF C).support.Finite := by
  by_cases h : C.PosSemidef ∧ C ≠ 0
  · rw [rpcholStepPMF_of_posSemidef_ne_zero h.1 h.2, PMF.support_map]
    exact (Set.toFinite _).image _
  · rw [rpcholStepPMF_of_not h, PMF.support_pure]
    exact Set.finite_singleton _

/-- `rpcholStatePMF C k` has finite support. -/
theorem finite_support_rpcholStatePMF (C : Matrix n n ℂ) (k : ℕ) :
    (rpcholStatePMF C k).support.Finite := by
  induction k with
  | zero => rw [rpcholStatePMF_zero, PMF.support_pure]; exact Set.finite_singleton _
  | succ k ih =>
    rw [rpcholStatePMF_succ, PMF.support_bind]
    refine ih.biUnion fun s _ ↦ ?_
    by_cases h : s.2.PosSemidef ∧ s.2 ≠ 0
    · rw [rpcholStateStepPMF_of_posSemidef_ne_zero h.1 h.2, PMF.support_map]
      exact (Set.toFinite _).image _
    · rw [rpcholStateStepPMF_of_not h, PMF.support_pure]
      exact Set.finite_singleton _

/-- `rpcholResidualPMF C k` has finite support. -/
theorem finite_support_rpcholResidualPMF (C : Matrix n n ℂ) (k : ℕ) :
    (rpcholResidualPMF C k).support.Finite := by
  rw [rpcholResidualPMF_def, PMF.support_map]
  exact (finite_support_rpcholStatePMF C k).image _

/-- `rpcholApproxPMF C k` has finite support. -/
theorem finite_support_rpcholApproxPMF (C : Matrix n n ℂ) (k : ℕ) :
    (rpcholApproxPMF C k).support.Finite := by
  rw [rpcholApproxPMF_def, PMF.support_map]
  exact (finite_support_rpcholStatePMF C k).image _

private lemma integral_pure_pmf {α E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (a : α) (f : α → E) :
    ∫ x, f x ∂(PMF.pure a).toMeasure = f a := by
  rw [PMF.integral_eq_tsum _ f (integrable_of_finite_support_pmf (PMF.pure a)
    (by rw [PMF.support_pure]; exact Set.finite_singleton _) f),
    tsum_eq_single a (fun b hb ↦ by simp [PMF.pure_apply_of_ne a b hb])]
  simp

private lemma integral_pmf_eq_sum_toFinset {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : PMF α) (hp : p.support.Finite) (f : α → E) :
    ∫ a, f a ∂p.toMeasure = ∑ a ∈ hp.toFinset, (p a).toReal • f a := by
  rw [PMF.integral_eq_tsum _ f (integrable_of_finite_support_pmf p hp f),
    tsum_eq_sum (s := hp.toFinset) fun a ha ↦ by
      rw [p.apply_eq_zero_iff a |>.mpr (by simpa using ha), ENNReal.toReal_zero, zero_smul]]

private lemma integral_bind_pmf {α β E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : PMF α) (hp : p.support.Finite) (q : α → PMF β)
    (hq : ∀ a ∈ p.support, (q a).support.Finite) (f : β → E) :
    ∫ b, f b ∂(p.bind q).toMeasure = ∫ a, (∫ b, f b ∂(q a).toMeasure) ∂p.toMeasure := by
  have hbind_fin : (p.bind q).support.Finite := by rw [PMF.support_bind]; exact hp.biUnion hq
  rw [integral_pmf_eq_sum_toFinset (p.bind q) hbind_fin f,
    integral_pmf_eq_sum_toFinset p hp _]
  let S : Finset β := hbind_fin.toFinset
  let A : Finset α := hp.toFinset
  have hbind_toReal (b : β) : ((p.bind q) b).toReal = ∑ a ∈ A, (p a).toReal * (q a b).toReal := by
    rw [PMF.bind_apply, tsum_eq_sum (s := A) fun a ha ↦ by
        rw [p.apply_eq_zero_iff a |>.mpr (by simpa [A] using ha), zero_mul],
      ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b)]
    exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
  simp_rw [hbind_toReal, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_supp : a ∈ p.support := hp.mem_toFinset.mp ha
  rw [PMF.integral_eq_tsum _ f (integrable_of_finite_support_pmf (q a) (hq a ha_supp) f),
    tsum_eq_sum (s := S) fun b hb ↦ ?_]
  · dsimp only [S]
    simp_rw [← smul_smul, ← Finset.smul_sum]
  · have hb' : b ∉ (p.bind q).support := by simpa [S] using hb
    rw [(q a).apply_eq_zero_iff b |>.mpr (fun hmem ↦ hb' ((PMF.mem_support_bind_iff p q b).mpr
      ⟨a, ha_supp, hmem⟩)), ENNReal.toReal_zero, zero_smul]

private lemma integral_map_pmf {α β E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : PMF α) (hp : p.support.Finite) (g : α → β) (f : β → E) :
    ∫ b, f b ∂(p.map g).toMeasure = ∫ a, f (g a) ∂p.toMeasure := by
  change ∫ b, f b ∂(p.bind (fun a ↦ PMF.pure (g a))).toMeasure = _
  rw [integral_bind_pmf p hp _ fun a _ ↦ by
    rw [PMF.support_pure]; exact Set.finite_singleton _]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a ↦
    integral_pure_pmf (g a) f)

/-- Commutation of `(·.trace).re` with Bochner integration against a finite-support `PMF`. -/
theorem re_trace_integral_pmf {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (hp : p.support.Finite) (f : α → Matrix n n ℂ) :
    ((∫ a, f a ∂p.toMeasure).trace).re = ∫ a, ((f a).trace).re ∂p.toMeasure := by
  rw [integral_pmf_eq_sum_toFinset p hp f, integral_pmf_eq_sum_toFinset p hp _]
  simp only [Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul]

/-- Expectation under `rpcholStepPMF 0` evaluates at `0`. -/
theorem integral_rpcholStepPMF_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Matrix n n ℂ → E) :
    ∫ B, f B ∂(rpcholStepPMF (0 : Matrix n n ℂ)).toMeasure = f 0 := by
  rw [rpcholStepPMF_zero, integral_pure_pmf]

/-- Exact one-step expectation formula for `rpcholStepPMF C` when `C` is PSD and nonzero. -/
theorem integral_rpcholStepPMF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {C : Matrix n n ℂ} (hC : C.PosSemidef) (h0 : C ≠ 0)
    (f : Matrix n n ℂ → E) :
    ∫ B, f B ∂(rpcholStepPMF C).toMeasure =
      ∑ i : n, ((C i i).re / (C.trace).re) • f (luStep C i i) := by
  let _ : MeasurableSpace n := ⊤
  have _ : MeasurableSingletonClass n := ⟨fun _ ↦ trivial⟩
  rw [rpcholStepPMF_of_posSemidef_ne_zero hC h0,
    integral_map_pmf (rpcholPivotPMF C hC h0) (Set.toFinite _) _ f,
    PMF.integral_eq_sum (rpcholPivotPMF C hC h0)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [rpcholPivotPMF_apply, ENNReal.toReal_ofReal
      (div_nonneg (re_diag_nonneg_of_posSemidef hC i) (re_trace_nonneg_of_posSemidef hC))]

/-- Expectation form of Chapman–Kolmogorov for `rpcholResidualPMF`. -/
theorem integral_rpcholResidualPMF_succ_eq_step {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (C : Matrix n n ℂ) (k : ℕ) (f : Matrix n n ℂ → E) :
    ∫ B, f B ∂(rpcholResidualPMF C (k + 1)).toMeasure =
      ∫ B, (∫ R, f R ∂(rpcholResidualPMF B k).toMeasure) ∂(rpcholStepPMF C).toMeasure := by
  rw [rpcholResidualPMF_succ_eq_step_bind]
  exact integral_bind_pmf (rpcholStepPMF C) (finite_support_rpcholStepPMF C)
    (fun B ↦ rpcholResidualPMF B k) (fun B _ ↦ finite_support_rpcholResidualPMF B k) f

/-- Markov-step expectation decomposition for `rpcholResidualPMF`. -/
theorem integral_rpcholResidualPMF_succ_eq_bind {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (C : Matrix n n ℂ) (k : ℕ) (f : Matrix n n ℂ → E) :
    ∫ B, f B ∂(rpcholResidualPMF C (k + 1)).toMeasure =
      ∫ R, (∫ B, f B ∂(rpcholStepPMF R).toMeasure) ∂(rpcholResidualPMF C k).toMeasure := by
  rw [rpcholResidualPMF_succ_eq_bind]
  exact integral_bind_pmf (rpcholResidualPMF C k) (finite_support_rpcholResidualPMF C k)
    rpcholStepPMF (fun R _ ↦ finite_support_rpcholStepPMF R) f

/-- Bridge between the expected trace error `𝔼[tr(C - Ahat)]` under `rpcholApproxPMF C k` and
`𝔼[tr(R)]` under `rpcholResidualPMF C k`. -/
theorem integral_rpcholApproxPMF_trace_sub (C : Matrix n n ℂ) (k : ℕ) :
    ∫ Ahat, ((C - Ahat).trace).re ∂(rpcholApproxPMF C k).toMeasure =
      ∫ R, (R.trace).re ∂(rpcholResidualPMF C k).toMeasure := by
  rw [rpcholApproxPMF_def, rpcholResidualPMF_def,
    integral_map_pmf _ (finite_support_rpcholStatePMF C k),
    integral_map_pmf _ (finite_support_rpcholStatePMF C k),
    integral_pmf_eq_sum_toFinset _ (finite_support_rpcholStatePMF C k),
    integral_pmf_eq_sum_toFinset _ (finite_support_rpcholStatePMF C k)]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_supp : s ∈ (rpcholStatePMF C k).support :=
    (finite_support_rpcholStatePMF C k).mem_toFinset.mp hs
  rw [sub_eq_of_eq_add' (mem_support_rpcholStatePMF C k s hs_supp).1.symm]

/-- **Equation (6)**: for any PSD matrix `C`, the expected
residual after one step of RPCholesky equals `phiMap C = C - (tr C)⁻¹ • (C * C)`. -/
theorem integral_rpcholStepPMF_id {C : Matrix n n ℂ} (hC : C.PosSemidef) :
    ∫ B, B ∂(rpcholStepPMF C).toMeasure = phiMap C := by
  by_cases h0 : C = 0
  · subst h0
    rw [integral_rpcholStepPMF_zero, phiMap_zero]
  · have htr_pos := re_trace_pos_of_posSemidef hC h0
    have htr_ne : C.trace ≠ 0 := (trace_eq_zero_iff_of_posSemidef hC).not.mpr h0
    rw [integral_rpcholStepPMF hC h0 (fun B ↦ B), phiMap_eq_sub htr_ne]
    ext r c
    simp only [luStep_def, smul_sub, Finset.sum_sub_distrib, Matrix.sub_apply,
      Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, rankOneUpdate_apply,
      Matrix.mul_apply, smul_eq_mul]
    have h1 : ∑ i : n, (((C i i).re / (C.trace).re : ℝ) : ℂ) * C r c = C r c := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_re_diag_div_re_trace hC h0,
        Complex.ofReal_one, one_mul]
    have h2 : ∑ i : n, (((C i i).re / (C.trace).re : ℝ) : ℂ) * ((C i i)⁻¹ * (C r i * C i c)) =
        (C.trace)⁻¹ * ∑ i : n, C r i * C i c := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : C i i = 0
      · have hri := (entry_eq_zero_of_posSemidef_diag_eq_zero hC hi r).1
        simp [hi, hri]
      · have htr_c_ne : ((C.trace).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htr_pos.ne'
        have hii_ne : ((C i i).re : ℂ) ≠ 0 := by
          rw [diag_eq_ofReal_re_of_isHermitian hC.isHermitian i]
          exact hi
        have h11 : (C i i)⁻¹ = (((C i i).re : ℂ))⁻¹ := by
          rw [diag_eq_ofReal_re_of_isHermitian hC.isHermitian i]
        have h22 : (C.trace)⁻¹ = (((C.trace).re : ℂ))⁻¹ := by
          rw [trace_eq_ofReal_re_of_isHermitian hC.isHermitian]
        rw [h11, h22, Complex.ofReal_div]
        field_simp [hii_ne, htr_c_ne]
    rw [h1, h2]

end RpcholPMF

/-! ### 3. PSD nuclear norm and truncated SVD tail trace -/

section NuclearNormAndTailTrace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For a positive semidefinite matrix `A`, `(A.trace).re` equals the sum of its singular values. -/
theorem re_trace_eq_sum_singularValues_of_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (A.trace).re = ∑ j : Fin (Fintype.card n), A.toEuclideanLin.singularValues j := by
  have htr : (A.trace).re = ∑ i : n, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp
  rw [htr]
  symm
  refine Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) _ _
    fun j ↦ ?_
  rw [hA.isHermitian.eigenvalues_apply_equivOfCardEq,
    Matrix.singularValues_toEuclideanLin_of_posSemidef hA j]

/-- For a positive semidefinite matrix `A`, `(A.trace).re` equals the nuclear norm
`A.schattenNorm 1` (Section 2.1, line 162). -/
theorem re_trace_eq_schattenNorm_one_of_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (A.trace).re = A.schattenNorm 1 := by
  rw [Matrix.schattenNorm_one, re_trace_eq_sum_singularValues_of_posSemidef hA]

private lemma re_inner_toEuclideanLin_nonneg_of_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (x : EuclideanSpace ℂ n) : 0 ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_ℂ := by
  have hid : star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = ⟪x, A.toEuclideanLin x⟫_ℂ := by
    rw [dotProduct_comm (star x.ofLp), ← EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  simpa only [hid] using hA.re_dotProduct_nonneg x.ofLp

/-- Every vector of `A.toEuclideanLin.rightSingularBasis` is an eigenvector of a PSD matrix `A`
with eigenvalue equal to the corresponding singular value. -/
theorem toEuclideanLin_apply_rightSingularBasis_of_posSemidef {A : Matrix n n ℂ}
    (hA : A.PosSemidef) (j : Fin (Module.finrank ℂ (EuclideanSpace ℂ n))) :
    A.toEuclideanLin (A.toEuclideanLin.rightSingularBasis j) =
      (A.toEuclideanLin.singularValues j : ℂ) • A.toEuclideanLin.rightSingularBasis j := by
  let T := A.toEuclideanLin
  let v := T.rightSingularBasis
  let σ := T.singularValues j
  rcases eq_or_lt_of_le (T.singularValues_nonneg j) with h0 | hpos
  · have hz : T (v j) = 0 := T.apply_rightSingularBasis_eq_zero_iff.mpr h0.symm
    simp [T, v, hz, ← h0]
  · have hadj : LinearMap.adjoint T = T := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.isHermitian.eq]
    have hTT : T (T (v j)) = ((σ ^ 2 : ℝ) : ℂ) • v j := by
      have h := T.adjoint_comp_self_rightSingularBasis j
      rwa [hadj, LinearMap.comp_apply] at h
    let w : EuclideanSpace ℂ n := T (v j) - (σ : ℂ) • v j
    have hTw : T w = -((σ : ℂ) • w) := by
      apply eq_neg_of_add_eq_zero_left
      dsimp only [w]
      rw [map_sub, LinearMap.map_smul, hTT, smul_sub, smul_smul, ← Complex.ofReal_mul, ← sq]
      abel
    have hnn := re_inner_toEuclideanLin_nonneg_of_posSemidef hA w
    have hneg : ⟪w, T w⟫_ℂ = ((-(σ * ‖w‖ ^ 2) : ℝ) : ℂ) := by
      rw [hTw, inner_neg_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow]
      rfl
    rw [show A.toEuclideanLin w = T w from rfl, hneg, RCLike.re_to_complex, Complex.ofReal_re]
      at hnn
    have hw0 : ‖w‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖w‖]) (sq_nonneg ‖w‖)
    have hw_eq : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hw0)
    exact sub_eq_zero.mp hw_eq

private lemma toEuclideanLin_sub_truncatedSVD_rightSingularBasis {A : Matrix n n ℂ}
    (hA : A.PosSemidef) (r : ℕ) (j : Fin (Module.finrank ℂ (EuclideanSpace ℂ n))) :
    (A - A.truncatedSVD r).toEuclideanLin (A.toEuclideanLin.rightSingularBasis j) =
      ((if r ≤ (j : ℕ) then A.toEuclideanLin.singularValues j else 0 : ℝ) : ℂ) •
        A.toEuclideanLin.rightSingularBasis j := by
  let v := A.toEuclideanLin.rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < r}
  have htr : (A.truncatedSVD r).toEuclideanLin (v j) =
      A.toEuclideanLin (V.starProjection (v j)) := by
    simp [Matrix.truncatedSVD_def, v, V]
  rw [map_sub, LinearMap.sub_apply, htr]
  by_cases hj : (j : ℕ) < r
  · have hmem : v j ∈ V := v.mem_spanIndices_of_mem hj
    rw [Submodule.starProjection_eq_self_iff.mpr hmem, sub_self,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hj), Complex.ofReal_zero, zero_smul]
  · have horth : v j ∈ Vᗮ := v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem hj
    rw [(Submodule.starProjection_apply_eq_zero_iff V).mpr horth, map_zero, sub_zero,
      ite_eq_left_iff.mpr fun h ↦ absurd (not_lt.mp hj) h,
      toEuclideanLin_apply_rightSingularBasis_of_posSemidef hA j]

/-- For any positive semidefinite matrix `A` and rank `r`, the SVD residual `A - A.truncatedSVD r`
is positive semidefinite. -/
theorem posSemidef_sub_truncatedSVD_of_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) (r : ℕ) :
    (A - A.truncatedSVD r).PosSemidef := by
  let v := A.toEuclideanLin.rightSingularBasis
  let μ : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)) → ℝ :=
    fun j ↦ if r ≤ (j : ℕ) then A.toEuclideanLin.singularValues j else 0
  let S := (A - A.truncatedSVD r).toEuclideanLin
  have hS (j : Fin (Module.finrank ℂ (EuclideanSpace ℂ n))) : S (v j) = (μ j : ℂ) • v j :=
    toEuclideanLin_sub_truncatedSVD_rightSingularBasis hA r j
  have hμ_nn (j : Fin (Module.finrank ℂ (EuclideanSpace ℂ n))) : 0 ≤ μ j := by
    dsimp only [μ]
    split_ifs
    · exact A.toEuclideanLin.singularValues_nonneg j
    · exact le_rfl
  have hsym : S.IsSymmetric := by
    intro x y
    conv_lhs => rw [← v.sum_repr' x]
    conv_rhs => rw [← v.sum_repr' y]
    simp only [map_sum, LinearMap.map_smul_of_tower, hS, inner_sum, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [inner_conj_symm]
    ring
  have hHerm : (A - A.truncatedSVD r).IsHermitian :=
    Matrix.isSymmetric_toEuclideanLin_iff.mp hsym
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun x ↦ ?_⟩
  let xE : EuclideanSpace ℂ n := WithLp.toLp 2 x
  have hid : star x ⬝ᵥ ((A - A.truncatedSVD r) *ᵥ x) = ⟪xE, S xE⟫_ℂ := by
    rw [dotProduct_comm (star x), ← EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  rw [hid, Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · have hre : RCLike.re ⟪xE, S xE⟫_ℂ = ∑ j, μ j * ‖v.repr xE j‖ ^ 2 := by
      rw [← inner_conj_symm, RCLike.conj_re,
        LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis S v hS xE]
      rfl
    rw [show (⟪xE, S xE⟫_ℂ).re = RCLike.re ⟪xE, S xE⟫_ℂ from rfl, hre]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hμ_nn j) (sq_nonneg _)
  · exact (Complex.conj_eq_iff_im.mp (by
      rw [inner_conj_symm]
      exact hsym xE xE)).symm

/-- Tail sum of singular values `∑_{j ≥ r} σ_j(A)` of a square matrix `A`. -/
def tailTrace (A : Matrix n n ℂ) (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ r ≤ (j : ℕ)),
    A.toEuclideanLin.singularValues j

/-- Definitional formula for `tailTrace`. -/
theorem tailTrace_def (A : Matrix n n ℂ) (r : ℕ) :
    tailTrace A r =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ r ≤ (j : ℕ)),
        A.toEuclideanLin.singularValues j := by rfl

@[simp]
theorem tailTrace_zero_matrix (r : ℕ) : tailTrace (0 : Matrix n n ℂ) r = 0 := by
  simp [tailTrace_def]

/-- `tailTrace A r` is nonnegative. -/
theorem tailTrace_nonneg (A : Matrix n n ℂ) (r : ℕ) : 0 ≤ tailTrace A r :=
  Finset.sum_nonneg fun j _ ↦ A.toEuclideanLin.singularValues_nonneg j

/-- At rank cutoff `0`, `tailTrace A 0` equals `(A.trace).re` for any PSD matrix `A`. -/
theorem tailTrace_zero_of_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    tailTrace A 0 = (A.trace).re := by
  rw [tailTrace_def, re_trace_eq_sum_singularValues_of_posSemidef hA]
  simp

/-- When `Fintype.card n ≤ r`, `tailTrace A r = 0`. -/
theorem tailTrace_eq_zero_of_card_le (A : Matrix n n ℂ) {r : ℕ} (hr : Fintype.card n ≤ r) :
    tailTrace A r = 0 := by
  rw [tailTrace_def,
    Finset.filter_eq_empty_iff.mpr fun j _ ↦ not_le_of_gt (lt_of_lt_of_le j.isLt hr)]
  simp

private lemma trace_eq_sum_re_inner_orthonormalBasis (M : Matrix n n ℂ)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ n)) :
    M.trace = ∑ j : ι, ⟪b j, M.toEuclideanLin (b j)⟫_ℂ := by
  have hdiag (i : n) :
      M i i = ⟪EuclideanSpace.single i 1, M.toEuclideanLin (EuclideanSpace.single i 1)⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [Matrix.toLpLin_apply, dotProduct, EuclideanSpace.single, Pi.single_apply]
  have he (i : n) :
      ⟪EuclideanSpace.single i 1, M.toEuclideanLin (EuclideanSpace.single i 1)⟫_ℂ =
        ∑ j : ι, ⟪EuclideanSpace.single i 1, M.toEuclideanLin (b j)⟫_ℂ *
          ⟪b j, EuclideanSpace.single i 1⟫_ℂ := by
    have hrepr := congrArg (fun z ↦ ⟪EuclideanSpace.single i (1 : ℂ), M.toEuclideanLin z⟫_ℂ)
      (b.sum_repr' (EuclideanSpace.single i (1 : ℂ)))
    rw [← hrepr]
    simp only [map_sum, LinearMap.map_smul_of_tower, inner_sum, inner_smul_right]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  calc M.trace
      = ∑ i : n, ∑ j : ι, ⟪EuclideanSpace.single i 1, M.toEuclideanLin (b j)⟫_ℂ *
          ⟪b j, EuclideanSpace.single i 1⟫_ℂ :=
        Finset.sum_congr rfl fun i _ ↦ (hdiag i).trans (he i)
    _ = ∑ j : ι, ∑ i : n, ⟪b j, EuclideanSpace.single i (1 : ℂ)⟫_ℂ *
          ⟪EuclideanSpace.single i (1 : ℂ), M.toEuclideanLin (b j)⟫_ℂ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    _ = ∑ j : ι, ⟪b j, M.toEuclideanLin (b j)⟫_ℂ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hbasis : ∀ x : EuclideanSpace ℂ n,
            ∑ i : n, x i • EuclideanSpace.single i (1 : ℂ) = x := fun x ↦ by
          ext k
          simp [EuclideanSpace.single, Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [← hbasis (M.toEuclideanLin (b j))]
        rw [inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_right]
        have hcoord : (M.toEuclideanLin (b j)) i =
            ⟪EuclideanSpace.single i (1 : ℂ), M.toEuclideanLin (b j)⟫_ℂ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [EuclideanSpace.single, dotProduct, Pi.single_apply]
        rw [hcoord, mul_comm]

/-- Exact truncated-SVD tail trace formula for PSD matrices (`paper.tex:300, 315`):
`((A - A.truncatedSVD r).trace).re = tailTrace A r`. -/
theorem re_trace_sub_truncatedSVD_of_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) (r : ℕ) :
    ((A - A.truncatedSVD r).trace).re = tailTrace A r := by
  let v := A.toEuclideanLin.rightSingularBasis
  have htr : (A - A.truncatedSVD r).trace =
      ∑ j : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)),
        ⟪v j, (A - A.truncatedSVD r).toEuclideanLin (v j)⟫_ℂ :=
    trace_eq_sum_re_inner_orthonormalBasis (A - A.truncatedSVD r) v
  rw [htr, Complex.re_sum]
  have hterm (j : Fin (Module.finrank ℂ (EuclideanSpace ℂ n))) :
      (⟪v j, (A - A.truncatedSVD r).toEuclideanLin (v j)⟫_ℂ).re =
        if r ≤ (j : ℕ) then A.toEuclideanLin.singularValues j else 0 := by
    have heq : ⟪v j, (A - A.truncatedSVD r).toEuclideanLin (v j)⟫_ℂ =
        ((if r ≤ (j : ℕ) then A.toEuclideanLin.singularValues j else 0 : ℝ) : ℂ) := by
      rw [toEuclideanLin_sub_truncatedSVD_rightSingularBasis hA r j, inner_smul_right,
        inner_self_eq_norm_sq_to_K, v.orthonormal.1 j]
      push_cast
      ring
    rw [heq, Complex.ofReal_re]
  simp_rw [hterm, tailTrace_def]
  rw [Finset.sum_filter]
  have hN : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := finrank_euclideanSpace
  exact Finset.sum_bij (fun j _ ↦ Fin.cast hN j)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.cast_injective hN h)
    (fun i _ ↦ ⟨Fin.cast hN.symm i, Finset.mem_univ _, by ext; rfl⟩)
    fun j _ ↦ by simp only [Fin.val_cast]

end NuclearNormAndTailTrace

end Papers.arxiv_2601_22344

end
