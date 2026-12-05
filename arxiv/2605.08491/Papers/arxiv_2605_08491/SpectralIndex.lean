module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marina Palaisti, "Local Nonconvexity
   Indices for \(C^{1,1}\) Functions via Generalized Hessians", arXiv:2605.08491,
   https://arxiv.org/abs/2605.08491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SpectralPart
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Smooth Local Nonconvexity Indices and Distance to the PSD Cone

Formalization of Section 2 ("The smooth local index") of Marina Palaisti,
*Local Nonconvexity Indices for \(C^{1,1}\) Functions via Generalized Hessians*
(`arXiv:2605.08491`).

## Main declarations

* `posPart`, `negPart`: unbundled positive and negative spectral parts on
  `Matrix (Fin d) (Fin d) ℝ`, with `posPart_def`, `negPart_def`, `posPart_eq_of_isHermitian`,
  `negPart_eq_of_isHermitian`, `posPart_eq_of_isSymm`, `negPart_eq_of_isSymm`,
  `posPart_sub_negPart`, `posPart_posSemidef`, `negPart_posSemidef`,
  `posPart_eq_spectral_conj`, `negPart_eq_spectral_conj`, `posPart_isHermitian`,
  `negPart_isHermitian`, `posPart_zero`, `negPart_zero`, `posPart_neg`, `negPart_neg`,
  `negPart_eq_zero_of_posSemidef`, and `posPart_eq_self_of_posSemidef`.
* `spectralNonconvexity`: the spectral nonconvexity functional `\ell(Q) = \|Q^-\|_*`, with
  `spectralNonconvexity_def`, `spectralNonconvexity_nonneg`, `spectralNonconvexity_zero`,
  `spectralNonconvexity_eq_trace_negPart`, `spectralNonconvexity_eq_sum_negPart_eigenvalues`,
  `spectralNonconvexity_eq_half_traceNorm_sub_trace`, `spectralNonconvexity_le_traceNorm`,
  `spectralNonconvexity_eq_zero_of_posSemidef`, `spectralNonconvexity_posSemidef_iff`,
  `spectralNonconvexity_orth_conj`, `spectralNonconvexity_orth_conj'`,
  `continuousOn_spectralNonconvexity`, and `spectralNonconvexity_add_le`.
* Distance from the positive semidefinite cone: `traceNorm_sub_posPart_eq`,
  `spectralNonconvexity_le_traceNorm_sub_of_posSemidef`,
  `bddBelow_image_traceNorm_sub_posSemidef`, and `inf_traceNorm_sub_posSemidef_eq`.
* Smooth Hessian and local indices: `hessianMatrix`, `hessianMatrix_def`,
  `isHermitian_hessianMatrix`, `isSymm_hessianMatrix`, `smoothLoc`, `smoothLoc_def`,
  `smoothNloc`, `smoothNloc_def`, `smoothConv`, `smoothConv_def`,
  `smoothNloc_eq_zero_of_hessian_eq_zero`, `smoothNloc_eq_div_of_hessian_ne_zero`,
  `smoothLoc_nonneg`, `smoothNloc_nonneg`, `smoothNloc_le_one`, `smoothConv_nonneg`, and
  `smoothConv_le_one`.
* Benchmark witness: `spectralNonconvexity_diagonal_fin_two`.

## Source correspondence

Corresponds to Section 2 of `arXiv:2605.08491`:
* Spectral parts `Q^+`, `Q^-` and Jordan decomposition `Q = Q^+ - Q^-`:
  `posPart`, `negPart`, `posPart_sub_negPart`, `posPart_posSemidef`, `negPart_posSemidef`,
  `posPart_eq_spectral_conj`, `negPart_eq_spectral_conj`.
* Spectral nonconvexity functional `\ell(Q) = \|Q^-\|_*`:
  `spectralNonconvexity`, `spectralNonconvexity_eq_sum_negPart_eigenvalues`,
  `spectralNonconvexity_eq_half_traceNorm_sub_trace`, `spectralNonconvexity_posSemidef_iff`,
  `spectralNonconvexity_orth_conj`, `continuousOn_spectralNonconvexity`,
  `spectralNonconvexity_add_le`.
* `\label{lem:distance}` (Distance from the positive semidefinite cone):
  `traceNorm_sub_posPart_eq`, `spectralNonconvexity_le_traceNorm_sub_of_posSemidef`,
  `bddBelow_image_traceNorm_sub_posSemidef`, `inf_traceNorm_sub_posSemidef_eq`.
* Smooth local indices `\LOC_{\mathrm{DMZ}}`, `\NLOC_{\mathrm{DMZ}}`, `\CONV_{\mathrm{DMZ}}`:
  `hessianMatrix`, `isHermitian_hessianMatrix`, `smoothLoc`, `smoothNloc`, `smoothConv`,
  `smoothLoc_nonneg`, `smoothNloc_nonneg`, `smoothNloc_le_one`.
-/

@[expose] public section

open Filter Set
open scoped Topology Matrix InnerProductSpace

namespace Papers.arxiv_2605_08491

/-! ### Positive and Negative Spectral Parts -/

/-- Positive spectral part `Q⁺` of a real `d × d` matrix `Q` (zero off the symmetric locus). -/
noncomputable def posPart {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  if hQ : Q.IsHermitian then hQ.posPart else 0

/-- Negative spectral part `Q⁻` of a real `d × d` matrix `Q` (zero off the symmetric locus). -/
noncomputable def negPart {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  if hQ : Q.IsHermitian then hQ.negPart else 0

/-- Definitional unfolding of `posPart`. -/
theorem posPart_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    posPart Q = if hQ : Q.IsHermitian then hQ.posPart else 0 := rfl

/-- Definitional unfolding of `negPart`. -/
theorem negPart_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    negPart Q = if hQ : Q.IsHermitian then hQ.negPart else 0 := rfl

/-- On a Hermitian matrix `Q`, `posPart Q` agrees with `hQ.posPart`. -/
theorem posPart_eq_of_isHermitian {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsHermitian) : posPart Q = hQ.posPart := by
  rw [posPart_def]
  split_ifs
  rfl

/-- On a Hermitian matrix `Q`, `negPart Q` agrees with `hQ.negPart`. -/
theorem negPart_eq_of_isHermitian {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsHermitian) : negPart Q = hQ.negPart := by
  rw [negPart_def]
  split_ifs
  rfl

/-- On a real symmetric matrix `Q`, `posPart Q` agrees with the Hermitian positive part. -/
@[simp, grind =]
theorem posPart_eq_of_isSymm {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) :
    posPart Q = (Matrix.isHermitian_iff_isSymm.mpr hQ).posPart :=
  posPart_eq_of_isHermitian (Matrix.isHermitian_iff_isSymm.mpr hQ)

/-- On a real symmetric matrix `Q`, `negPart Q` agrees with the Hermitian negative part. -/
@[simp, grind =]
theorem negPart_eq_of_isSymm {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) :
    negPart Q = (Matrix.isHermitian_iff_isSymm.mpr hQ).negPart :=
  negPart_eq_of_isHermitian (Matrix.isHermitian_iff_isSymm.mpr hQ)

/-- Jordan decomposition `Q⁺ - Q⁻ = Q` for every real Hermitian matrix `Q`. -/
theorem posPart_sub_negPart {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsHermitian) :
    posPart Q - negPart Q = Q := by
  rw [posPart_eq_of_isHermitian hQ, negPart_eq_of_isHermitian hQ]
  exact hQ.posPart_sub_negPart

/-- The positive spectral part `posPart Q` is always positive semidefinite. -/
theorem posPart_posSemidef {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    (posPart Q).PosSemidef := by
  by_cases hQ : Q.IsHermitian
  · rw [posPart_eq_of_isHermitian hQ]
    exact hQ.posPart_posSemidef
  · rw [posPart_def]
    split_ifs
    exact Matrix.PosSemidef.zero

/-- The negative spectral part `negPart Q` is always positive semidefinite. -/
theorem negPart_posSemidef {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    (negPart Q).PosSemidef := by
  by_cases hQ : Q.IsHermitian
  · rw [negPart_eq_of_isHermitian hQ]
    exact hQ.negPart_posSemidef
  · rw [negPart_def]
    split_ifs
    exact Matrix.PosSemidef.zero

/-- The positive spectral part `posPart Q` is always Hermitian. -/
theorem posPart_isHermitian {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    (posPart Q).IsHermitian :=
  (posPart_posSemidef Q).1

/-- The negative spectral part `negPart Q` is always Hermitian. -/
theorem negPart_isHermitian {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    (negPart Q).IsHermitian :=
  (negPart_posSemidef Q).1

/-- Spectral diagonalization formula `Q⁺ = U diag(max(λᵢ(Q), 0)) U⋆`. -/
theorem posPart_eq_spectral_conj {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsHermitian) :
    posPart Q = (hQ.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
      Matrix.diagonal (fun i ↦ max (hQ.eigenvalues i) 0) *
      star (hQ.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) := by
  rw [posPart_eq_of_isHermitian hQ, hQ.posPart_def, hQ.cfc_eq,
    Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

/-- Spectral diagonalization formula `Q⁻ = U diag(max(-λᵢ(Q), 0)) U⋆`. -/
theorem negPart_eq_spectral_conj {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsHermitian) :
    negPart Q = (hQ.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
      Matrix.diagonal (fun i ↦ max (-hQ.eigenvalues i) 0) *
      star (hQ.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) := by
  rw [negPart_eq_of_isHermitian hQ, hQ.negPart_def, hQ.cfc_eq,
    Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

/-- Positive spectral part of the zero matrix. -/
theorem posPart_zero {d : ℕ} : posPart (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  rw [posPart_eq_of_isHermitian Matrix.isHermitian_zero, Matrix.IsHermitian.posPart_zero]

/-- Negative spectral part of the zero matrix. -/
theorem negPart_zero {d : ℕ} : negPart (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  rw [negPart_eq_of_isHermitian Matrix.isHermitian_zero, Matrix.IsHermitian.negPart_zero]

/-- Positive spectral part of `-Q` equals the negative spectral part of `Q`. -/
theorem posPart_neg {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsHermitian) :
    posPart (-Q) = negPart Q := by
  rw [posPart_eq_of_isHermitian hQ.neg, negPart_eq_of_isHermitian hQ, hQ.posPart_neg]

/-- Negative spectral part of `-Q` equals the positive spectral part of `Q`. -/
theorem negPart_neg {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsHermitian) :
    negPart (-Q) = posPart Q := by
  rw [negPart_eq_of_isHermitian hQ.neg, posPart_eq_of_isHermitian hQ, hQ.negPart_neg]

/-- For a positive semidefinite matrix `Q`, `negPart Q = 0`. -/
theorem negPart_eq_zero_of_posSemidef {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosSemidef) : negPart Q = 0 := by
  rw [negPart_eq_spectral_conj hQ.isHermitian]
  have hdiag : Matrix.diagonal (fun i ↦ max (-hQ.isHermitian.eigenvalues i) 0) = 0 := by
    rw [← Matrix.diagonal_zero]
    congr 1
    ext i
    exact max_eq_right (neg_nonpos.mpr (hQ.eigenvalues_nonneg i))
  rw [hdiag, Matrix.mul_zero, Matrix.zero_mul]

/-- For a positive semidefinite matrix `Q`, `posPart Q = Q`. -/
theorem posPart_eq_self_of_posSemidef {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosSemidef) : posPart Q = Q := by
  have hsub := posPart_sub_negPart hQ.isHermitian
  rwa [negPart_eq_zero_of_posSemidef hQ, sub_zero] at hsub

/-! ### Spectral Nonconvexity Functional -/

/-- Spectral nonconvexity functional `\ell(Q) = \|Q^-\|_*` on `Matrix (Fin d) (Fin d) ℝ`. -/
noncomputable def spectralNonconvexity {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (negPart Q).traceNorm

/-- Definitional unfolding of `spectralNonconvexity`. -/
theorem spectralNonconvexity_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    spectralNonconvexity Q = (negPart Q).traceNorm := rfl

/-- Nonnegativity of `spectralNonconvexity Q`. -/
theorem spectralNonconvexity_nonneg {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ spectralNonconvexity Q :=
  Matrix.traceNorm_nonneg (negPart Q)

/-- Spectral nonconvexity of the zero matrix vanishes. -/
@[simp, grind =]
theorem spectralNonconvexity_zero {d : ℕ} :
    spectralNonconvexity (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  rw [spectralNonconvexity_def, negPart_zero, Matrix.traceNorm_zero]

/-- Since `negPart Q` is positive semidefinite, `\ell(Q) = \mathrm{tr}(Q^-)`. -/
theorem spectralNonconvexity_eq_trace_negPart {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    spectralNonconvexity Q = (negPart Q).trace := by
  rw [spectralNonconvexity_def]
  exact (negPart_posSemidef Q).traceNorm_eq_trace_real

/-- Eigenvalue sum formula `\ell(Q) = \sum_i \max(-\lambda_i(Q), 0)` for Hermitian `Q`. -/
theorem spectralNonconvexity_eq_sum_negPart_eigenvalues {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsHermitian) :
    spectralNonconvexity Q = ∑ i : Fin d, max (-hQ.eigenvalues i) 0 := by
  rw [spectralNonconvexity_eq_trace_negPart, negPart_eq_of_isHermitian hQ,
    hQ.negPart_def, hQ.trace_cfc]
  rfl

/-- Trace-norm difference identity `\ell(Q) = (\|Q\|_* - \mathrm{tr}(Q)) / 2` for Hermitian `Q`.
-/
theorem spectralNonconvexity_eq_half_traceNorm_sub_trace {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsHermitian) :
    spectralNonconvexity Q = (Q.traceNorm - Q.trace) / 2 := by
  rw [spectralNonconvexity_eq_sum_negPart_eigenvalues hQ,
    hQ.traceNorm_eq_sum_abs_eigenvalues, hQ.trace_eq_sum_eigenvalues,
    ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rcases le_total (hQ.eigenvalues i) 0 with hi | hi
  · rw [max_eq_left (neg_nonneg.mpr hi), abs_of_nonpos hi]
    ring
  · rw [max_eq_right (neg_nonpos.mpr hi), abs_of_nonneg hi]
    ring

/-- Spectral nonconvexity is bounded above by the trace norm: `\ell(Q) \le \|Q\|_*`. -/
theorem spectralNonconvexity_le_traceNorm {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    spectralNonconvexity Q ≤ Q.traceNorm := by
  by_cases hQ : Q.IsHermitian
  · rw [spectralNonconvexity_eq_half_traceNorm_sub_trace hQ]
    have htr : -Q.trace ≤ Q.traceNorm := by
      simpa using Matrix.trace_le_traceNorm (-Q)
    linarith
  · rw [spectralNonconvexity_def, negPart_def]
    split_ifs
    rw [Matrix.traceNorm_zero]
    exact Matrix.traceNorm_nonneg Q

/-- Spectral nonconvexity vanishes for every positive semidefinite matrix. -/
theorem spectralNonconvexity_eq_zero_of_posSemidef {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef) :
    spectralNonconvexity Q = 0 := by
  rw [spectralNonconvexity_eq_half_traceNorm_sub_trace hQ.isHermitian,
    hQ.traceNorm_eq_trace_real, sub_self, zero_div]

/-- A real Hermitian matrix `Q` has zero spectral nonconvexity iff `Q` is positive semidefinite.
-/
theorem spectralNonconvexity_posSemidef_iff {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsHermitian) : spectralNonconvexity Q = 0 ↔ Q.PosSemidef := by
  rw [spectralNonconvexity_eq_half_traceNorm_sub_trace hQ,
    Matrix.posSemidef_iff_trace_eq_traceNorm]
  constructor <;> intro h <;> linarith

/-- Orthogonal conjugation invariance `\ell(Uᵀ Q U) = \ell(Q)` for Hermitian `Q`. -/
theorem spectralNonconvexity_orth_conj {d : ℕ}
    (U : Matrix.orthogonalGroup (Fin d) ℝ) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsHermitian) :
    spectralNonconvexity
        ((U : Matrix (Fin d) (Fin d) ℝ)ᵀ * Q * (U : Matrix (Fin d) (Fin d) ℝ)) =
      spectralNonconvexity Q := by
  let Um : Matrix (Fin d) (Fin d) ℝ := U
  have hU_star :
      Umᵀ = ((star U : Matrix.unitaryGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) := by
    simp [Um, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hQ' : (Umᵀ * Q * Um).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.conjTranspose_eq_transpose_of_trivial Q, hQ.eq, Matrix.mul_assoc]
  rw [spectralNonconvexity_eq_half_traceNorm_sub_trace hQ',
    spectralNonconvexity_eq_half_traceNorm_sub_trace hQ]
  have htn : (Umᵀ * Q * Um).traceNorm = Q.traceNorm := by
    rw [hU_star, Matrix.traceNorm_mul_unitary, Matrix.traceNorm_unitary_mul]
  have htr : (Umᵀ * Q * Um).trace = Q.trace := by
    rw [Matrix.trace_mul_cycle, hU_star, Unitary.coe_mul_star_self, Matrix.one_mul]
  rw [htn, htr]

/-- Orthogonal conjugation invariance `\ell(U Q Uᵀ) = \ell(Q)` for Hermitian `Q`. -/
theorem spectralNonconvexity_orth_conj' {d : ℕ}
    (U : Matrix.orthogonalGroup (Fin d) ℝ) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsHermitian) :
    spectralNonconvexity
        ((U : Matrix (Fin d) (Fin d) ℝ) * Q * (U : Matrix (Fin d) (Fin d) ℝ)ᵀ) =
      spectralNonconvexity Q := by
  have h := spectralNonconvexity_orth_conj (star U) hQ
  simpa [Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Continuity of `spectralNonconvexity` on the subspace of real Hermitian matrices. -/
theorem continuousOn_spectralNonconvexity {d : ℕ} :
    ContinuousOn (spectralNonconvexity (d := d)) {Q | Q.IsHermitian} := by
  have htr : Continuous (Matrix.trace : Matrix (Fin d) (Fin d) ℝ → ℝ) :=
    continuous_id.matrix_trace
  have hcfc : ContinuousOn
      (fun Q : Matrix (Fin d) (Fin d) ℝ ↦ (cfc (fun x : ℝ ↦ max (-x) 0) Q).trace)
      {Q | Q.IsHermitian} :=
    htr.comp_continuousOn
      (TauCeti.continuousOn_matrix_cfc (n := Fin d) (𝕜 := ℝ) (by fun_prop))
  refine hcfc.congr fun Q (hQ : Q.IsHermitian) ↦ ?_
  rw [spectralNonconvexity_eq_trace_negPart, negPart_eq_of_isHermitian hQ, hQ.negPart_def]

/-! ### Distance from the Positive Semidefinite Cone -/

private noncomputable def unitaryConjSign {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℝ)
    (s : Fin d → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    Matrix.unitaryGroup (Fin d) ℝ :=
  U * ⟨Matrix.diagonal s, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose]
    have hstar : star s = s := funext fun i ↦ star_trivial (s i)
    rw [hstar, Matrix.diagonal_mul_diagonal]
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · rcases hs i with h | h <;> simp [h]
    · simp [hij]⟩ * star U

/-- Upper bound witness for distance to the PSD cone: `\|Q - Q^+\|_* = \ell(Q)`. -/
theorem traceNorm_sub_posPart_eq {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsHermitian) :
    (Q - posPart Q).traceNorm = spectralNonconvexity Q := by
  have hsub : Q - posPart Q = -negPart Q := by
    calc Q - posPart Q = (posPart Q - negPart Q) - posPart Q := by
          rw [posPart_sub_negPart hQ]
      _ = -negPart Q := by abel
  rw [hsub, Matrix.traceNorm_neg, spectralNonconvexity_def]

/-- Lower bound for distance to the PSD cone: `\ell(Q) \le \|Q - M\|_*` for all `M \succeq 0`. -/
theorem spectralNonconvexity_le_traceNorm_sub_of_posSemidef {d : ℕ}
    {Q M : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsHermitian) (hM : M.PosSemidef) :
    spectralNonconvexity Q ≤ (Q - M).traceNorm := by
  let U := hQ.eigenvectorUnitary
  let Um : Matrix (Fin d) (Fin d) ℝ := U
  let s₁ : Fin d → ℝ := fun i ↦ if hQ.eigenvalues i < 0 then -1 else 1
  let s₂ : Fin d → ℝ := fun _ ↦ -1
  let p : Fin d → ℝ := fun i ↦ if hQ.eigenvalues i < 0 then 1 else 0
  let V₁ := unitaryConjSign U s₁ (fun i ↦ by dsimp [s₁]; split_ifs <;> simp)
  let V₂ := unitaryConjSign U s₂ (fun _ ↦ Or.inr rfl)
  let P : Matrix (Fin d) (Fin d) ℝ := Um * Matrix.diagonal p * star Um
  have hVsum :
      (V₁ : Matrix (Fin d) (Fin d) ℝ) + (V₂ : Matrix (Fin d) (Fin d) ℝ) = (-2 : ℝ) • P := by
    have hs : Matrix.diagonal s₁ + Matrix.diagonal s₂ = (-2 : ℝ) • Matrix.diagonal p := by
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
          smul_eq_mul, s₁, s₂, p]
        split_ifs <;> ring
      · simp [hij]
    calc (V₁ : Matrix (Fin d) (Fin d) ℝ) + (V₂ : Matrix (Fin d) (Fin d) ℝ)
        = Um * Matrix.diagonal s₁ * star Um + Um * Matrix.diagonal s₂ * star Um := rfl
      _ = Um * (Matrix.diagonal s₁ + Matrix.diagonal s₂) * star Um := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = (-2 : ℝ) • P := by
          rw [hs, Matrix.mul_smul, Matrix.smul_mul]
  have hPQ_tr : (P * Q).trace = -spectralNonconvexity Q := by
    have hQspec : Q = Um * Matrix.diagonal hQ.eigenvalues * star Um := by
      simpa [Um, Unitary.conjStarAlgAut_apply] using hQ.spectral_theorem
    have hPQ : P * Q = Um * Matrix.diagonal (fun i ↦ p i * hQ.eigenvalues i) * star Um := by
      calc P * Q
          = (Um * Matrix.diagonal p * star Um) *
              (Um * Matrix.diagonal hQ.eigenvalues * star Um) := by
            conv_lhs => rw [hQspec]
        _ = Um * Matrix.diagonal p * (star Um * Um) *
              Matrix.diagonal hQ.eigenvalues * star Um := by
            simp only [Matrix.mul_assoc]
        _ = Um * (Matrix.diagonal p * Matrix.diagonal hQ.eigenvalues) * star Um := by
            rw [Unitary.coe_star_mul_self, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = Um * Matrix.diagonal (fun i ↦ p i * hQ.eigenvalues i) * star Um := by
            rw [Matrix.diagonal_mul_diagonal]
    rw [hPQ, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
      Matrix.trace_diagonal, spectralNonconvexity_eq_sum_negPart_eigenvalues hQ,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [p]
    split_ifs with hi
    · rw [one_mul, max_eq_left (neg_pos.mpr hi).le, neg_neg]
    · push Not at hi
      rw [zero_mul, max_eq_right (neg_nonpos.mpr hi), neg_zero]
  have hPM_nonneg : 0 ≤ (P * M).trace := by
    have hD : (Matrix.diagonal p).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i ↦ by dsimp [p]; split_ifs <;> norm_num
    have hP_psd : P.PosSemidef := by
      simpa [P, Matrix.star_eq_conjTranspose] using hD.mul_mul_conjTranspose_same Um
    exact Matrix.trace_mul_nonneg_of_posSemidef hP_psd hM
  have htr_id :
      ((V₁ : Matrix (Fin d) (Fin d) ℝ) * (Q - M)).trace +
        ((V₂ : Matrix (Fin d) (Fin d) ℝ) * (Q - M)).trace =
        2 * spectralNonconvexity Q + 2 * (P * M).trace := by
    calc ((V₁ : Matrix (Fin d) (Fin d) ℝ) * (Q - M)).trace +
          ((V₂ : Matrix (Fin d) (Fin d) ℝ) * (Q - M)).trace
        = (((V₁ : Matrix (Fin d) (Fin d) ℝ) + (V₂ : Matrix (Fin d) (Fin d) ℝ)) *
            (Q - M)).trace := by
          rw [← Matrix.trace_add, ← add_mul]
      _ = ((-2 : ℝ) • P * (Q - M)).trace := by rw [hVsum]
      _ = -2 * (P * Q - P * M).trace := by
          rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_sub]
      _ = 2 * spectralNonconvexity Q + 2 * (P * M).trace := by
          rw [Matrix.trace_sub, hPQ_tr]
          ring
  have h1 : ((V₁ : Matrix (Fin d) (Fin d) ℝ) * (Q - M)).trace ≤ (Q - M).traceNorm :=
    Matrix.re_trace_unitary_mul_le_traceNorm (Q - M) V₁.2
  have h2 : ((V₂ : Matrix (Fin d) (Fin d) ℝ) * (Q - M)).trace ≤ (Q - M).traceNorm :=
    Matrix.re_trace_unitary_mul_le_traceNorm (Q - M) V₂.2
  linarith

/-- The set of trace-norm distances `\{\|Q - M\|_* \mid M \succeq 0\}` is bounded below. -/
theorem bddBelow_image_traceNorm_sub_posSemidef {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    BddBelow
      ((fun M ↦ (Q - M).traceNorm) '' {M : Matrix (Fin d) (Fin d) ℝ | M.PosSemidef}) :=
  ⟨0, by rintro _ ⟨M, -, rfl⟩; exact Matrix.traceNorm_nonneg _⟩

/-- Distance from the positive semidefinite cone: `\inf_{M \succeq 0} \|Q - M\|_* = \ell(Q)`. -/
theorem inf_traceNorm_sub_posSemidef_eq {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsHermitian) :
    sInf ((fun M ↦ (Q - M).traceNorm) '' {M : Matrix (Fin d) (Fin d) ℝ | M.PosSemidef}) =
      spectralNonconvexity Q := by
  refine le_antisymm ?_ ?_
  · refine csInf_le (bddBelow_image_traceNorm_sub_posSemidef Q) ?_
    exact ⟨posPart Q, posPart_posSemidef Q, traceNorm_sub_posPart_eq hQ⟩
  · refine le_csInf ⟨(Q - posPart Q).traceNorm, posPart Q, posPart_posSemidef Q, rfl⟩ ?_
    rintro _ ⟨M, hM, rfl⟩
    exact spectralNonconvexity_le_traceNorm_sub_of_posSemidef hQ hM

/-- Subadditivity of `spectralNonconvexity` on Hermitian matrices:
`\ell(Q_1 + Q_2) \le \ell(Q_1) + \ell(Q_2)`. -/
theorem spectralNonconvexity_add_le {d : ℕ} {Q₁ Q₂ : Matrix (Fin d) (Fin d) ℝ}
    (hQ₁ : Q₁.IsHermitian) (hQ₂ : Q₂.IsHermitian) :
    spectralNonconvexity (Q₁ + Q₂) ≤ spectralNonconvexity Q₁ + spectralNonconvexity Q₂ := by
  have hM : (posPart Q₁ + posPart Q₂).PosSemidef :=
    (posPart_posSemidef Q₁).add (posPart_posSemidef Q₂)
  have hle := spectralNonconvexity_le_traceNorm_sub_of_posSemidef (hQ₁.add hQ₂) hM
  have hsplit : Q₁ + Q₂ - (posPart Q₁ + posPart Q₂) =
      (Q₁ - posPart Q₁) + (Q₂ - posPart Q₂) := by abel
  rw [hsplit] at hle
  calc spectralNonconvexity (Q₁ + Q₂)
      ≤ ((Q₁ - posPart Q₁) + (Q₂ - posPart Q₂)).traceNorm := hle
    _ ≤ (Q₁ - posPart Q₁).traceNorm + (Q₂ - posPart Q₂).traceNorm :=
        Matrix.traceNorm_add_le _ _
    _ = spectralNonconvexity Q₁ + spectralNonconvexity Q₂ := by
        rw [traceNorm_sub_posPart_eq hQ₁, traceNorm_sub_posPart_eq hQ₂]

/-! ### Smooth Hessian and Local Nonconvexity Indices -/

/-- Hessian matrix `D^2 h(x)` represented via the canonical Euclidean CLM-to-matrix isomorphism. -/
noncomputable def hessianMatrix {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  VariationalAnalysis.euclideanCLMToMatrix d d (fderiv ℝ (gradient h) x)

/-- Definitional unfolding of `hessianMatrix`. -/
theorem hessianMatrix_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix h x =
      VariationalAnalysis.euclideanCLMToMatrix d d (fderiv ℝ (gradient h) x) := rfl

/-- Symmetry (Hermitian property) of `hessianMatrix h x` when `h` is differentiable near `x`
and `gradient h` is differentiable at `x`. -/
theorem isHermitian_hessianMatrix {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hh : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ h y)
    (hg : DifferentiableAt ℝ (gradient h) x) :
    (hessianMatrix h x).IsHermitian := by
  let E := EuclideanSpace ℝ (Fin d)
  let T : E →L[ℝ] StrongDual ℝ E :=
    (InnerProductSpace.toDual ℝ E).toLinearIsometry.toContinuousLinearMap
  have hfd : HasFDerivAt (fderiv ℝ h) (T.comp (fderiv ℝ (gradient h) x)) x := by
    have hcomp : ⇑T ∘ gradient h = fderiv ℝ h := funext fun y ↦ toDual_gradient
    exact hcomp ▸ T.hasFDerivAt.comp x hg.hasFDerivAt
  have hsymm := second_derivative_symmetric_of_eventually
    (hh.mono fun _ hy ↦ hy.hasFDerivAt) hfd
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial, hessianMatrix_def,
    VariationalAnalysis.euclideanCLMToMatrix_apply,
    VariationalAnalysis.euclideanCLMToMatrix_apply]
  have hij := hsymm (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  change (InnerProductSpace.toDual ℝ E (fderiv ℝ (gradient h) x (EuclideanSpace.single i 1)))
      (EuclideanSpace.single j 1) =
    (InnerProductSpace.toDual ℝ E (fderiv ℝ (gradient h) x (EuclideanSpace.single j 1)))
      (EuclideanSpace.single i 1) at hij
  rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right] at hij
  simpa using hij

/-- Symmetry (`IsSymm`) of `hessianMatrix h x` when `h` is differentiable near `x` and
`gradient h` is differentiable at `x`. -/
theorem isSymm_hessianMatrix {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hh : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ h y)
    (hg : DifferentiableAt ℝ (gradient h) x) :
    (hessianMatrix h x).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_hessianMatrix hh hg)

/-- Smooth local nonconvexity index `\LOC_{\mathrm{DMZ}}(h; x) = \ell(D^2 h(x))`. -/
noncomputable def smoothLoc {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  spectralNonconvexity (hessianMatrix h x)

/-- Definitional unfolding of `smoothLoc`. -/
theorem smoothLoc_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    smoothLoc h x = spectralNonconvexity (hessianMatrix h x) := rfl

/-- Normalized smooth local nonconvexity index `\NLOC_{\mathrm{DMZ}}(h; x)`. -/
noncomputable def smoothNloc {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if hessianMatrix h x = 0 then 0 else smoothLoc h x / (hessianMatrix h x).traceNorm

/-- Definitional unfolding of `smoothNloc`. -/
theorem smoothNloc_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    smoothNloc h x =
      if hessianMatrix h x = 0 then 0 else smoothLoc h x / (hessianMatrix h x).traceNorm := rfl

/-- Smooth local convexity index `\CONV_{\mathrm{DMZ}}(h; x) = 1 - \NLOC_{\mathrm{DMZ}}(h; x)`. -/
noncomputable def smoothConv {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 - smoothNloc h x

/-- Definitional unfolding of `smoothConv`. -/
theorem smoothConv_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    smoothConv h x = 1 - smoothNloc h x := rfl

/-- At a flat Hessian `D^2 h(x) = 0`, `smoothNloc h x = 0`. -/
@[simp]
theorem smoothNloc_eq_zero_of_hessian_eq_zero {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : hessianMatrix h x = 0) :
    smoothNloc h x = 0 := by
  rw [smoothNloc_def]
  split_ifs
  rfl

/-- At a nonzero Hessian `D^2 h(x) ≠ 0`, `smoothNloc h x = smoothLoc h x / \|D^2 h(x)\|_*`. -/
@[simp]
theorem smoothNloc_eq_div_of_hessian_ne_zero {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : hessianMatrix h x ≠ 0) :
    smoothNloc h x = smoothLoc h x / (hessianMatrix h x).traceNorm := by
  rw [smoothNloc_def]
  split_ifs with h0
  · exact absurd h0 hx
  · rfl

/-- Nonnegativity of `smoothLoc h x`. -/
theorem smoothLoc_nonneg {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ smoothLoc h x :=
  spectralNonconvexity_nonneg (hessianMatrix h x)

/-- Nonnegativity of `smoothNloc h x`. -/
theorem smoothNloc_nonneg {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ smoothNloc h x := by
  by_cases hx : hessianMatrix h x = 0
  · rw [smoothNloc_eq_zero_of_hessian_eq_zero hx]
  · rw [smoothNloc_eq_div_of_hessian_ne_zero hx]
    exact div_nonneg (smoothLoc_nonneg h x) (Matrix.traceNorm_nonneg _)

/-- Upper bound `smoothNloc h x ≤ 1`. -/
theorem smoothNloc_le_one {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : smoothNloc h x ≤ 1 := by
  by_cases hx : hessianMatrix h x = 0
  · rw [smoothNloc_eq_zero_of_hessian_eq_zero hx]
    exact zero_le_one
  · rw [smoothNloc_eq_div_of_hessian_ne_zero hx]
    have hpos : 0 < (hessianMatrix h x).traceNorm :=
      Matrix.traceNorm_pos_iff_ne_zero.mpr hx
    exact (div_le_one hpos).mpr (spectralNonconvexity_le_traceNorm (hessianMatrix h x))

/-- Nonnegativity of `smoothConv h x`. -/
theorem smoothConv_nonneg {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ smoothConv h x := by
  rw [smoothConv_def]
  linarith [smoothNloc_le_one h x]

/-- Upper bound `smoothConv h x ≤ 1`. -/
theorem smoothConv_le_one {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : smoothConv h x ≤ 1 := by
  rw [smoothConv_def]
  linarith [smoothNloc_nonneg h x]

/-! ### Benchmark Witness -/

/-- Explicit `2 × 2` indefinite diagonal witness: `\ell(\mathrm{diag}(1, -2)) = 2`. -/
theorem spectralNonconvexity_diagonal_fin_two :
    spectralNonconvexity (Matrix.diagonal ![1, (-2 : ℝ)]) = 2 := by
  have hQ : (Matrix.diagonal ![1, (-2 : ℝ)]).IsHermitian :=
    Matrix.isHermitian_diagonal_iff.mpr fun i ↦ by
      fin_cases i <;> exact isSelfAdjoint_iff.mpr rfl
  rw [spectralNonconvexity_eq_half_traceNorm_sub_trace hQ, Matrix.traceNorm_diagonal,
    Matrix.trace_diagonal, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num

end Papers.arxiv_2605_08491
