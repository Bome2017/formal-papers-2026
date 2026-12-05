module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Bretto, Alain Faisant,
   "Characteristic adjacency matrix associated with a hypergraph", arXiv:2608.18747,
   https://arxiv.org/abs/2608.18747. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18747.Defs
public import Mathlib.RingTheory.Algebraic.Defs

import PaperLib.Combinatorics.MixedGraph.DegreeBound
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.Algebraic.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Spectral Properties, Variational Bounds, Moments, and Subhypergraph Interlacing

This module formalizes the fundamental spectral properties, variational characterizations,
combinatorial degree and rank bounds, spectral moments, parity identity, subhypergraph eigenvalue
interlacing, and uniform hypergraph bounds for the characteristic adjacency matrix $A_H$ and
endomorphism $\mathfrak{A}_H$ from Alain Bretto and Alain Faisant, *Characteristic adjacency matrix
associated with a hypergraph* (`arXiv:2608.18747`), under standard Lean axioms.

## Main declarations

- **Canonical sorted eigenvalues, extreme eigenvalues, and Rayleigh quotient**:
  `charEigenvalues₀`, `charEigenvalues₀_antitone`, `charpoly_adjEndo_eq_charpoly_adjMatrix`,
  `charpoly_adjMatrixLex_eq_charpoly_adjMatrix`, `eigenvalues₀_adjMatrixRevLex`,
  `eigenvalues₀_adjMatrixLex`, `lambdaMax`, `lambdaMin`, `lambdaMin_le_charEigenvalues₀`,
  `charEigenvalues₀_le_lambdaMax`, `lambdaMin_le_lambdaMax`, `hermitianRayleigh`,
  `inner_adjEndo_self_eq_symm`, `im_inner_adjEndo_self`, `ofReal_re_inner_adjEndo_self`,
  `inner_adjEndo_flagBasis`.
- **Algebraic spectrum, Rayleigh characterization, degree/rank bounds, moments, and parity**:
  `exists_int_charpoly_adjEndo`, `exists_int_charpoly_adjMatrix`, `isIntegral_int_charEigenvalues₀`,
  `isAlgebraic_rat_charEigenvalues₀`, `im_eq_zero_and_isAlgebraic_of_mem_spectrum_adjEndo`,
  `inner_eq_zero_of_mem_eigenspace_adjEndo`, `lambdaMin_le_re_inner_adjEndo`,
  `re_inner_adjEndo_le_lambdaMax`, `lambdaMin_le_hermitianRayleigh`,
  `hermitianRayleigh_le_lambdaMax`, `lambdaMin_eq_sInf_unit_sphere`,
  `lambdaMax_eq_sSup_unit_sphere`, `lambdaMin_le_neg_one_and_one_le_lambdaMax`,
  `rank_sub_one_le_lambdaMax`, `lambdaMax_le_max_degree_add_card_sub_two`,
  `max_degree_add_card_sub_two_le_rank_add_maxDegree_sub_two`, `prop_firstProperties_iv`,
  `sum_charEigenvalues₀`, `sum_sq_charEigenvalues₀`, `sum_sq_charEigenvalues₀_eq_natCast`,
  `even_sum_degree_add_card_inc`.
- **Subhypergraph principal submatrices and Cauchy interlacing bounds**:
  `traceSubhypergraphFlagEmb`, `submatrix_adjMatrix_traceSubhypergraphFlagEmb`,
  `partialSubhypergraphFlagEmb`, `submatrix_adjMatrix_partialSubhypergraphFlagEmb`,
  `lambdaMin_and_lambdaMax_traceSubhypergraph`, `lambdaMin_and_lambdaMax_partialSubhypergraph`.

## Source correspondence

- `articleJLAAA2026.tex`:
  - Section 4 Remark 4 (lines 461–463) and Proposition 4.3 (`\label{firstProperties}`, lines
    465–557): `hermitianRayleigh`, `exists_int_charpoly_adjEndo`, `exists_int_charpoly_adjMatrix`,
    `isIntegral_int_charEigenvalues₀`, `isAlgebraic_rat_charEigenvalues₀`,
    `im_eq_zero_and_isAlgebraic_of_mem_spectrum_adjEndo`, `inner_eq_zero_of_mem_eigenspace_adjEndo`,
    `lambdaMin_le_re_inner_adjEndo`, `re_inner_adjEndo_le_lambdaMax`,
    `lambdaMin_eq_sInf_unit_sphere`, `lambdaMax_eq_sSup_unit_sphere`,
    `lambdaMin_le_neg_one_and_one_le_lambdaMax`, `rank_sub_one_le_lambdaMax`,
    `lambdaMax_le_max_degree_add_card_sub_two`,
    `max_degree_add_card_sub_two_le_rank_add_maxDegree_sub_two`, `prop_firstProperties_iv`,
    `sum_charEigenvalues₀`, `sum_sq_charEigenvalues₀`, `even_sum_degree_add_card_inc`.
  - Section 4 Corollary 4.4 (lines 583–610): `traceSubhypergraphFlagEmb`,
    `submatrix_adjMatrix_traceSubhypergraphFlagEmb`, `partialSubhypergraphFlagEmb`,
    `submatrix_adjMatrix_partialSubhypergraphFlagEmb`,
    `lambdaMin_and_lambdaMax_traceSubhypergraph`, `lambdaMin_and_lambdaMax_partialSubhypergraph`.
-/

@[expose] public section

open scoped Finset InnerProductSpace Matrix Polynomial

namespace Papers.arxiv_2608_18747

/-! ### 1. Canonical Spectral API, Extreme Eigenvalues, and Rayleigh Quotients -/

section SpectralAPI

variable {V E : Type*}

/-- Decreasingly sorted real eigenvalues $\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_{|VE|}$ of
the characteristic adjacency matrix $A_H$, indexed by `Fin #H.flags`. -/
noncomputable def charEigenvalues₀ (H : MultiHypergraph V E) [LinearOrder E] :
    Fin #H.flags → ℝ :=
  let _ := Classical.decEq H.flags
  (isHermitian_adjMatrix H).eigenvalues₀ ∘ finCongr (Fintype.card_coe H.flags).symm
/-- Definitional unfolding of `charEigenvalues₀`. -/
lemma charEigenvalues₀_def (H : MultiHypergraph V E) [LinearOrder E] :
    charEigenvalues₀ H = (let _ := Classical.decEq H.flags
      (isHermitian_adjMatrix H).eigenvalues₀ ∘ finCongr (Fintype.card_coe H.flags).symm) := rfl
private lemma charEigenvalues₀_eq_of_decidableEq (H : MultiHypergraph V E) [LinearOrder E]
    [DecidableEq H.flags] (i : Fin #H.flags) :
    charEigenvalues₀ H i =
      (isHermitian_adjMatrix H).eigenvalues₀ (finCongr (Fintype.card_coe H.flags).symm i) := by
  unfold charEigenvalues₀
  rw [Subsingleton.elim (Classical.decEq H.flags) inferInstance]; rfl
/-- `charEigenvalues₀ H` is antitone (decreasingly sorted). -/
theorem charEigenvalues₀_antitone (H : MultiHypergraph V E) [LinearOrder E] :
    Antitone (charEigenvalues₀ H) := by
  let _ := Classical.decEq H.flags
  intro i j hij
  exact (isHermitian_adjMatrix H).eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr hij)
private lemma eigenvalues₀_eq_of_charpoly_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hchar : A.charpoly = B.charpoly)
    (hcard : Fintype.card m = Fintype.card n) (i : Fin (Fintype.card n)) :
    hA.eigenvalues₀ (finCongr hcard.symm i) = hB.eigenvalues₀ i := by
  have hlist : List.ofFn hA.eigenvalues₀ = List.ofFn hB.eigenvalues₀ := by
    rw [← hA.sort_roots_charpoly_eq_eigenvalues₀,
      ← hB.sort_roots_charpoly_eq_eigenvalues₀, hchar]
  have hi : (i : ℕ) < Fintype.card m := by rw [hcard]; exact i.2
  have hget := congrArg (fun l : List ℝ ↦ l[i.1]?) hlist
  have hval : hA.eigenvalues₀ ⟨i.1, hi⟩ = hB.eigenvalues₀ i := by
    simpa [List.getElem?_ofFn, hi, i.2] using hget
  exact (congrArg hA.eigenvalues₀ rfl).trans hval
/-- Under `[DecidableEq H.flags]`, `(adjEndo H).charpoly` equals `(adjMatrix H).charpoly`. -/
theorem charpoly_adjEndo_eq_charpoly_adjMatrix (H : MultiHypergraph V E) [LinearOrder E]
    [DecidableEq H.flags] :
    (adjEndo H).charpoly = (adjMatrix H).charpoly := by
  have hEndo : adjEndo H =
      (WithLp.linearEquiv 2 ℂ (H.flags → ℂ)).symm.conj (adjMatrix H).mulVecLin := by
    rw [adjEndo_def, Subsingleton.elim (Classical.decEq H.flags) inferInstance]
    ext ξ p; simp [LinearEquiv.conj_apply, Matrix.mulVec, dotProduct]
  rw [hEndo, LinearEquiv.charpoly_conj, Matrix.charpoly_mulVecLin]
/-- `adjMatrixLex H` and `adjMatrix H` share the exact same characteristic polynomial. -/
theorem charpoly_adjMatrixLex_eq_charpoly_adjMatrix (H : MultiHypergraph V E)
    [LinearOrder V] [LinearOrder E] :
    (adjMatrixLex H).charpoly = (adjMatrix H).charpoly :=
  (charpoly_adjMatrixLex_eq_charpoly_adjMatrixRevLex H).trans
    (charpoly_adjMatrixRevLex_eq_charpoly_adjMatrix H)
/-- `adjMatrixRevLex H` and `adjEndo H` share the exact same characteristic polynomial. -/
theorem charpoly_adjMatrixRevLex_eq_charpoly_adjEndo (H : MultiHypergraph V E)
    [LinearOrder V] [LinearOrder E] :
    (adjMatrixRevLex H).charpoly = (adjEndo H).charpoly :=
  (charpoly_adjMatrixRevLex_eq_charpoly_adjMatrix H).trans
    (charpoly_adjEndo_eq_charpoly_adjMatrix H).symm
/-- `adjMatrixLex H` and `adjEndo H` share the exact same characteristic polynomial. -/
theorem charpoly_adjMatrixLex_eq_charpoly_adjEndo (H : MultiHypergraph V E)
    [LinearOrder V] [LinearOrder E] :
    (adjMatrixLex H).charpoly = (adjEndo H).charpoly :=
  (charpoly_adjMatrixLex_eq_charpoly_adjMatrix H).trans
    (charpoly_adjEndo_eq_charpoly_adjMatrix H).symm
/-- Sorted eigenvalues of `adjMatrixRevLex H` coincide with `charEigenvalues₀ H`. -/
theorem eigenvalues₀_adjMatrixRevLex (H : MultiHypergraph V E) [LinearOrder V] [LinearOrder E]
    (i : Fin #H.flags) :
    (isHermitian_adjMatrixRevLex H).eigenvalues₀ (finCongr (Fintype.card_fin #H.flags).symm i) =
      charEigenvalues₀ H i := by
  rw [charEigenvalues₀_eq_of_decidableEq]
  exact eigenvalues₀_eq_of_charpoly_eq (isHermitian_adjMatrixRevLex H) (isHermitian_adjMatrix H)
    (charpoly_adjMatrixRevLex_eq_charpoly_adjMatrix H)
    ((Fintype.card_fin #H.flags).trans (Fintype.card_coe H.flags).symm)
    (finCongr (Fintype.card_coe H.flags).symm i)
/-- Sorted eigenvalues of `adjMatrixLex H` coincide with `charEigenvalues₀ H`. -/
theorem eigenvalues₀_adjMatrixLex (H : MultiHypergraph V E) [LinearOrder V] [LinearOrder E]
    (i : Fin #H.flags) :
    (isHermitian_adjMatrixLex H).eigenvalues₀ (finCongr (Fintype.card_fin #H.flags).symm i) =
      charEigenvalues₀ H i := by
  rw [charEigenvalues₀_eq_of_decidableEq]
  exact eigenvalues₀_eq_of_charpoly_eq (isHermitian_adjMatrixLex H) (isHermitian_adjMatrix H)
    (charpoly_adjMatrixLex_eq_charpoly_adjMatrix H)
    ((Fintype.card_fin #H.flags).trans (Fintype.card_coe H.flags).symm)
    (finCongr (Fintype.card_coe H.flags).symm i)
/-- Largest eigenvalue $\lambda_{\max}(H)$ of $A_H$ (`0` when `H.flags` is empty). -/
noncomputable def lambdaMax (H : MultiHypergraph V E) [LinearOrder E] : ℝ :=
  if h : 0 < #H.flags then charEigenvalues₀ H ⟨0, h⟩ else 0
/-- Definitional unfolding of `lambdaMax`. -/
lemma lambdaMax_def (H : MultiHypergraph V E) [LinearOrder E] :
    lambdaMax H = if h : 0 < #H.flags then charEigenvalues₀ H ⟨0, h⟩ else 0 := rfl
/-- When `H.flags` is nonempty, `lambdaMax H` equals the top eigenvalue `charEigenvalues₀ H 0`. -/
theorem lambdaMax_eq_of_nonempty {H : MultiHypergraph V E} [LinearOrder E]
    (h : H.flags.Nonempty) :
    lambdaMax H = charEigenvalues₀ H ⟨0, h.card_pos⟩ := by
  rw [lambdaMax_def]; split_ifs with hp
  · rfl
  · exact False.elim (hp h.card_pos)
/-- When `H.flags = ∅`, `lambdaMax H = 0`. -/
@[simp] theorem lambdaMax_of_flags_eq_empty {H : MultiHypergraph V E} [LinearOrder E]
    (h : H.flags = ∅) : lambdaMax H = 0 := by simp [lambdaMax_def, h]
/-- Smallest eigenvalue $\lambda_{\min}(H)$ of $A_H$ (`0` when `H.flags` is empty). -/
noncomputable def lambdaMin (H : MultiHypergraph V E) [LinearOrder E] : ℝ :=
  if h : 0 < #H.flags then charEigenvalues₀ H ⟨#H.flags - 1, Nat.sub_lt h Nat.one_pos⟩ else 0
/-- Definitional unfolding of `lambdaMin`. -/
lemma lambdaMin_def (H : MultiHypergraph V E) [LinearOrder E] :
    lambdaMin H =
      if h : 0 < #H.flags then charEigenvalues₀ H ⟨#H.flags - 1, Nat.sub_lt h Nat.one_pos⟩
      else 0 := rfl
/-- When `H.flags` is nonempty, `lambdaMin H` is the bottom sorted eigenvalue at `#H.flags - 1`. -/
theorem lambdaMin_eq_of_nonempty {H : MultiHypergraph V E} [LinearOrder E]
    (h : H.flags.Nonempty) :
    lambdaMin H = charEigenvalues₀ H ⟨#H.flags - 1, Nat.sub_lt h.card_pos Nat.one_pos⟩ := by
  rw [lambdaMin_def]; split_ifs with hp
  · rfl
  · exact False.elim (hp h.card_pos)
/-- When `H.flags = ∅`, `lambdaMin H = 0`. -/
@[simp] theorem lambdaMin_of_flags_eq_empty {H : MultiHypergraph V E} [LinearOrder E]
    (h : H.flags = ∅) : lambdaMin H = 0 := by simp [lambdaMin_def, h]
/-- Every sorted eigenvalue of `H` is bounded below by `lambdaMin H`. -/
theorem lambdaMin_le_charEigenvalues₀ (H : MultiHypergraph V E) [LinearOrder E]
    (i : Fin #H.flags) : lambdaMin H ≤ charEigenvalues₀ H i := by
  have hpos : 0 < #H.flags := Nat.zero_lt_of_lt i.2
  rw [lambdaMin_eq_of_nonempty (Finset.card_pos.mp hpos)]
  exact charEigenvalues₀_antitone H (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt i.2))
/-- Every sorted eigenvalue of `H` is bounded above by `lambdaMax H`. -/
theorem charEigenvalues₀_le_lambdaMax (H : MultiHypergraph V E) [LinearOrder E]
    (i : Fin #H.flags) : charEigenvalues₀ H i ≤ lambdaMax H := by
  have hpos : 0 < #H.flags := Nat.zero_lt_of_lt i.2
  rw [lambdaMax_eq_of_nonempty (Finset.card_pos.mp hpos)]
  exact charEigenvalues₀_antitone H (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
/-- `lambdaMin H` never exceeds `lambdaMax H`. -/
theorem lambdaMin_le_lambdaMax (H : MultiHypergraph V E) [LinearOrder E] :
    lambdaMin H ≤ lambdaMax H := by
  by_cases h : 0 < #H.flags
  · rw [lambdaMax_eq_of_nonempty (Finset.card_pos.mp h)]
    exact lambdaMin_le_charEigenvalues₀ H ⟨0, h⟩
  · simp [lambdaMin_def, lambdaMax_def, h]
/-- The *Rayleigh quotient* $R(\mathfrak{A}_H, \xi) = \mathrm{Re}\langle \mathfrak{A}_H(\xi), \xi
\rangle / \|\xi\|^2$ of `adjEndo H` at a flag-space vector `ξ`. -/
noncomputable def hermitianRayleigh (H : MultiHypergraph V E) [LinearOrder E]
    (ξ : EuclideanSpace ℂ H.flags) : ℝ :=
  RCLike.re ⟪adjEndo H ξ, ξ⟫_ℂ / ‖ξ‖ ^ 2
/-- Definitional unfolding of `hermitianRayleigh`. -/
lemma hermitianRayleigh_def (H : MultiHypergraph V E) [LinearOrder E]
    (ξ : EuclideanSpace ℂ H.flags) :
    hermitianRayleigh H ξ = RCLike.re ⟪adjEndo H ξ, ξ⟫_ℂ / ‖ξ‖ ^ 2 := rfl
/-- On unit vectors `‖ξ‖ = 1`, `hermitianRayleigh H ξ` equals `RCLike.re ⟪adjEndo H ξ, ξ⟫_ℂ`. -/
theorem hermitianRayleigh_of_norm_eq_one {H : MultiHypergraph V E} [LinearOrder E]
    {ξ : EuclideanSpace ℂ H.flags} (hξ : ‖ξ‖ = 1) :
    hermitianRayleigh H ξ = RCLike.re ⟪adjEndo H ξ, ξ⟫_ℂ := by
  rw [hermitianRayleigh_def, hξ, one_pow, div_one]
/-- Symmetry of the quadratic inner product: `⟪adjEndo H ξ, ξ⟫_ℂ = ⟪ξ, adjEndo H ξ⟫_ℂ`. -/
theorem inner_adjEndo_self_eq_symm (H : MultiHypergraph V E) [LinearOrder E]
    (ξ : EuclideanSpace ℂ H.flags) :
    ⟪adjEndo H ξ, ξ⟫_ℂ = ⟪ξ, adjEndo H ξ⟫_ℂ := isSymmetric_adjEndo H ξ ξ
/-- For every `ξ`, the quadratic inner product `⟪adjEndo H ξ, ξ⟫_ℂ` has zero imaginary part. -/
@[simp] theorem im_inner_adjEndo_self (H : MultiHypergraph V E) [LinearOrder E]
    (ξ : EuclideanSpace ℂ H.flags) :
    (⟪adjEndo H ξ, ξ⟫_ℂ).im = 0 := by
  have hconj : starRingEnd ℂ ⟪adjEndo H ξ, ξ⟫_ℂ = ⟪adjEndo H ξ, ξ⟫_ℂ := by
    rw [inner_conj_symm, ← inner_adjEndo_self_eq_symm]
  exact Complex.conj_eq_iff_im.mp hconj
/-- The complex inner product `⟪adjEndo H ξ, ξ⟫_ℂ` equals the coercion of its real part. -/
theorem ofReal_re_inner_adjEndo_self (H : MultiHypergraph V E) [LinearOrder E]
    (ξ : EuclideanSpace ℂ H.flags) :
    ((RCLike.re ⟪adjEndo H ξ, ξ⟫_ℂ : ℝ) : ℂ) = ⟪adjEndo H ξ, ξ⟫_ℂ :=
  Complex.ext rfl (im_inner_adjEndo_self H ξ).symm
/-- Nonzero scalar invariance of `hermitianRayleigh H`. -/
theorem hermitianRayleigh_smul (H : MultiHypergraph V E) [LinearOrder E] {c : ℂ} (hc : c ≠ 0)
    (ξ : EuclideanSpace ℂ H.flags) :
    hermitianRayleigh H (c • ξ) = hermitianRayleigh H ξ := by
  have hnc : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  rw [hermitianRayleigh_def, hermitianRayleigh_def, map_smul, inner_smul_left, inner_smul_right,
    norm_smul, mul_pow, ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow,
    RCLike.re_eq_complex_re, Complex.re_ofReal_mul, mul_div_mul_left _ _ hnc]
/-- Matrix entries of `adjMatrix H` coincide with inner products of `adjEndo H` in `flagBasis H`. -/
@[simp] theorem inner_adjEndo_flagBasis (H : MultiHypergraph V E) [LinearOrder E]
    (p q : H.flags) :
    ⟪adjEndo H (flagBasis H p), flagBasis H q⟫_ℂ = adjMatrix H p q := by
  classical
  have hbp : flagBasis H p = EuclideanSpace.single p 1 := by simp [flagBasis_def]
  have hbq : flagBasis H q = EuclideanSpace.single q 1 := by simp [flagBasis_def]
  rw [hbp, hbq, PiLp.inner_apply]
  simp only [RCLike.inner_apply, PiLp.ofLp_single]
  rw [Finset.sum_eq_single q (fun r _ hrq ↦ by simp [hrq])
    (fun hq ↦ False.elim (hq (Finset.mem_univ q)))]
  simp only [Pi.single_eq_same, one_mul, adjEndo_apply]
  rw [Finset.sum_eq_single p (fun r _ hrp ↦ by simp [hrp])
    (fun hp ↦ False.elim (hp (Finset.mem_univ p)))]
  simpa [PiLp.single_apply] using (isHermitian_adjMatrix H).apply p q

end SpectralAPI

/-! ### 2. Algebraic Spectrum, Variational Bounds, Degree Bounds, Moments & Parity -/

section FirstProperties

variable {V E : Type*}

/-- The characteristic polynomial of `adjEndo H` is monic. -/
theorem monic_charpoly_adjEndo (H : MultiHypergraph V E) [LinearOrder E] :
    (adjEndo H).charpoly.Monic := LinearMap.charpoly_monic (adjEndo H)
/-- Under `[DecidableEq H.flags]`, the characteristic polynomial of `adjMatrix H` is monic. -/
theorem monic_charpoly_adjMatrix (H : MultiHypergraph V E) [LinearOrder E]
    [DecidableEq H.flags] :
    (adjMatrix H).charpoly.Monic := Matrix.charpoly_monic (adjMatrix H)
/-- **Integrality of the characteristic polynomial of $\mathfrak{A}_H$.** There exists a monic
integer polynomial $p \in \mathbb{Z}[X]$ mapping to `(adjEndo H).charpoly` over $\mathbb{C}$. -/
theorem exists_int_charpoly_adjEndo (H : MultiHypergraph V E) [LinearOrder E] :
    ∃ p : Polynomial ℤ, p.Monic ∧ p.map (Int.castRingHom ℂ) = (adjEndo H).charpoly := by
  let _ := Classical.decEq H.flags
  rw [charpoly_adjEndo_eq_charpoly_adjMatrix]
  have hA := isHermitian_adjMatrix H
  let q : Polynomial GaussianInt := (adjMatrixGaussian H).charpoly
  have hq_map : q.map GaussianInt.toComplex = (adjMatrix H).charpoly := by
    rw [← Matrix.charpoly_map, map_toComplex_adjMatrixGaussian]
  let rPoly : Polynomial ℝ := ∏ p : H.flags, (Polynomial.X - Polynomial.C (hA.eigenvalues p))
  have hr_map : rPoly.map (algebraMap ℝ ℂ) = (adjMatrix H).charpoly := by
    rw [hA.charpoly_eq, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp
  have him_zero : ∀ k : ℕ, (q.coeff k).im = 0 := fun k ↦ by
    have hc : GaussianInt.toComplex (q.coeff k) = (rPoly.coeff k : ℂ) := by
      have h1 : (q.map GaussianInt.toComplex).coeff k =
          (rPoly.map (algebraMap ℝ ℂ)).coeff k := by rw [hq_map, hr_map]
      simpa [Polynomial.coeff_map] using h1
    have him := congrArg Complex.im hc
    simp only [GaussianInt.toComplex_def, Complex.add_im, Complex.intCast_im, Complex.mul_im,
      Complex.intCast_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
      Complex.ofReal_im] at him
    exact Int.cast_eq_zero.mp him
  let p : Polynomial ℤ := ∑ k ∈ q.support, Polynomial.monomial k (q.coeff k).re
  have hp_coeff : ∀ k : ℕ, p.coeff k = (q.coeff k).re := fun k ↦ by
    have hsum := map_sum (Polynomial.lcoeff ℤ k)
      (fun j ↦ Polynomial.monomial j (q.coeff j).re) q.support
    change (Polynomial.lcoeff ℤ k) p = (q.coeff k).re
    rw [hsum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with hk
    · rfl
    · rw [Polynomial.notMem_support_iff.mp hk]; rfl
  have hp_map : p.map (Int.castRingHom ℂ) = (adjMatrix H).charpoly := by
    rw [← hq_map]; ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_map, hp_coeff, GaussianInt.toComplex_def,
      him_zero k]
    simp
  have hp_monic : p.Monic :=
    Polynomial.monic_of_injective Int.cast_injective (hp_map.symm ▸ Matrix.charpoly_monic _)
  exact ⟨p, hp_monic, hp_map⟩
/-- **Integrality of the characteristic polynomial of $A_H$.** Under `[DecidableEq H.flags]`,
`(adjMatrix H).charpoly` is the image of a monic integer polynomial $p \in \mathbb{Z}[X]$. -/
theorem exists_int_charpoly_adjMatrix (H : MultiHypergraph V E) [LinearOrder E]
    [DecidableEq H.flags] :
    ∃ p : Polynomial ℤ, p.Monic ∧ p.map (Int.castRingHom ℂ) = (adjMatrix H).charpoly := by
  rw [← charpoly_adjEndo_eq_charpoly_adjMatrix]; exact exists_int_charpoly_adjEndo H
/-- In $VE^{rl}$ flag order, `(adjMatrixRevLex H).charpoly` has monic integer coefficients. -/
theorem exists_int_charpoly_adjMatrixRevLex (H : MultiHypergraph V E)
    [LinearOrder V] [LinearOrder E] :
    ∃ p : Polynomial ℤ, p.Monic ∧ p.map (Int.castRingHom ℂ) = (adjMatrixRevLex H).charpoly := by
  rw [charpoly_adjMatrixRevLex_eq_charpoly_adjEndo]; exact exists_int_charpoly_adjEndo H
private lemma ofReal_aeval_int_eq_eval_map (p : Polynomial ℤ) (r : ℝ) :
    ((Polynomial.aeval r p : ℝ) : ℂ) = Polynomial.eval (r : ℂ) (p.map (Int.castRingHom ℂ)) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | monomial n a => simp
/-- **Algebraic-integer property of eigenvalues.** Every sorted eigenvalue `charEigenvalues₀ H i`
is integral over $\mathbb{Z}$. -/
theorem isIntegral_int_charEigenvalues₀ (H : MultiHypergraph V E) [LinearOrder E]
    (i : Fin #H.flags) : IsIntegral ℤ (charEigenvalues₀ H i) := by
  let _ := Classical.decEq H.flags
  obtain ⟨p, hp_monic, hp_map⟩ := exists_int_charpoly_adjMatrix H
  have hmem : ((charEigenvalues₀ H i : ℝ) : ℂ) ∈ (adjMatrix H).charpoly.roots := by
    rw [(isHermitian_adjMatrix H).roots_charpoly_eq_eigenvalues₀,
      charEigenvalues₀_eq_of_decidableEq]
    exact Multiset.mem_map.mpr ⟨_, Finset.mem_def.mp (Finset.mem_univ _), rfl⟩
  have hroot : Polynomial.eval ((charEigenvalues₀ H i : ℝ) : ℂ)
      (p.map (Int.castRingHom ℂ)) = 0 := by
    rw [hp_map]; exact Polynomial.isRoot_of_mem_roots hmem
  refine ⟨p, hp_monic, Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_zero, ← Polynomial.aeval_def, ofReal_aeval_int_eq_eval_map, hroot]
/-- **Algebraicity over $\mathbb{Q}$ of sorted eigenvalues.** Every `charEigenvalues₀ H i` is
algebraic over $\mathbb{Q}$. -/
theorem isAlgebraic_rat_charEigenvalues₀ (H : MultiHypergraph V E) [LinearOrder E]
    (i : Fin #H.flags) : IsAlgebraic ℚ (charEigenvalues₀ H i) := by
  obtain ⟨p, hp_monic, hp_eval⟩ := isIntegral_int_charEigenvalues₀ H i
  refine ⟨p.map (algebraMap ℤ ℚ), (hp_monic.map (algebraMap ℤ ℚ)).ne_zero, ?_⟩
  rwa [Polynomial.aeval_map_algebraMap]
/-- **Reality and algebraicity of the spectrum of $\mathfrak{A}_H$.** Every spectral value
$\mu \in \mathrm{Spec}_{\mathbb{C}}(\mathfrak{A}_H)$ satisfies $\mathrm{Im}(\mu) = 0$ and is
algebraic over $\mathbb{Q}$ (indeed integral over $\mathbb{Z}$). -/
theorem im_eq_zero_and_isAlgebraic_of_mem_spectrum_adjEndo (H : MultiHypergraph V E)
    [LinearOrder E] {μ : ℂ} (hμ : μ ∈ spectrum ℂ (adjEndo H)) :
    μ.im = 0 ∧ IsAlgebraic ℚ μ := by
  let _ := Classical.decEq H.flags
  have hspec : μ ∈ spectrum ℂ (adjMatrix H) := by
    have hEndo : adjEndo H = (adjMatrix H).toEuclideanLin := by
      rw [adjEndo_def, Subsingleton.elim (Classical.decEq H.flags) inferInstance]
    rw [hEndo] at hμ
    exact (Matrix.spectrum_toLpLin (A := adjMatrix H) 2) ▸ hμ
  have him : μ.im = 0 := by
    rw [(isHermitian_adjMatrix H).spectrum_eq_image_range] at hspec
    obtain ⟨_, _, rfl⟩ := hspec; exact Complex.ofReal_im _
  obtain ⟨p, hp_monic, hp_map⟩ := exists_int_charpoly_adjMatrix H
  have hroot : Polynomial.IsRoot (adjMatrix H).charpoly μ :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mp hspec
  refine ⟨him, p.map (algebraMap ℤ ℚ), (hp_monic.map (algebraMap ℤ ℚ)).ne_zero, ?_⟩
  rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  exact hp_map.symm ▸ hroot
/-- **Pairwise orthogonality of eigenspaces of $\mathfrak{A}_H$.** Eigenvectors belonging to
distinct eigenvalues $\mu_1 \neq \mu_2$ of `adjEndo H` are orthogonal. -/
theorem inner_eq_zero_of_mem_eigenspace_adjEndo (H : MultiHypergraph V E) [LinearOrder E]
    {μ₁ μ₂ : ℂ} (hne : μ₁ ≠ μ₂) {u v : EuclideanSpace ℂ H.flags}
    (hu : u ∈ Module.End.eigenspace (adjEndo H) μ₁)
    (hv : v ∈ Module.End.eigenspace (adjEndo H) μ₂) :
    ⟪u, v⟫_ℂ = 0 := by
  by_cases hu0 : u = 0
  · subst hu0; exact inner_zero_left v
  · have hu_eq : adjEndo H u = μ₁ • u := Module.End.mem_eigenspace_iff.mp hu
    have hv_eq : adjEndo H v = μ₂ • v := Module.End.mem_eigenspace_iff.mp hv
    have hμ₁_real : starRingEnd ℂ μ₁ = μ₁ := by
      have hself : starRingEnd ℂ μ₁ * ⟪u, u⟫_ℂ = μ₁ * ⟪u, u⟫_ℂ :=
        calc starRingEnd ℂ μ₁ * ⟪u, u⟫_ℂ
            = ⟪μ₁ • u, u⟫_ℂ := (inner_smul_left u u μ₁).symm
          _ = ⟪adjEndo H u, u⟫_ℂ := by rw [hu_eq]
          _ = ⟪u, adjEndo H u⟫_ℂ := isSymmetric_adjEndo H u u
          _ = ⟪u, μ₁ • u⟫_ℂ := by rw [hu_eq]
          _ = μ₁ * ⟪u, u⟫_ℂ := inner_smul_right u u μ₁
      exact mul_right_cancel₀ (inner_self_ne_zero.mpr hu0) hself
    have hprod : μ₁ * ⟪u, v⟫_ℂ = μ₂ * ⟪u, v⟫_ℂ :=
      calc μ₁ * ⟪u, v⟫_ℂ
          = starRingEnd ℂ μ₁ * ⟪u, v⟫_ℂ := by rw [hμ₁_real]
        _ = ⟪μ₁ • u, v⟫_ℂ := (inner_smul_left u v μ₁).symm
        _ = ⟪adjEndo H u, v⟫_ℂ := by rw [hu_eq]
        _ = ⟪u, adjEndo H v⟫_ℂ := isSymmetric_adjEndo H u v
        _ = ⟪u, μ₂ • v⟫_ℂ := by rw [hv_eq]
        _ = μ₂ * ⟪u, v⟫_ℂ := inner_smul_right u v μ₂
    have hsub : (μ₁ - μ₂) * ⟪u, v⟫_ℂ = 0 := by linear_combination hprod
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
private lemma exists_fin_orthonormal_eigenbasis (H : MultiHypergraph V E) [LinearOrder E] :
    ∃ b : OrthonormalBasis (Fin #H.flags) ℂ (EuclideanSpace ℂ H.flags),
      ∀ i : Fin #H.flags, adjEndo H (b i) = (charEigenvalues₀ H i : ℂ) • b i := by
  let _ := Classical.decEq H.flags
  have hS : (adjMatrix H).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_adjMatrix H)
  let e : Fin (Fintype.card H.flags) ≃ Fin #H.flags := finCongr (Fintype.card_coe H.flags)
  let b : OrthonormalBasis (Fin #H.flags) ℂ (EuclideanSpace ℂ H.flags) :=
    (hS.eigenvectorBasis finrank_euclideanSpace).reindex e
  refine ⟨b, fun i ↦ ?_⟩
  have hEndo : adjEndo H = (adjMatrix H).toEuclideanLin := by
    rw [adjEndo_def, Subsingleton.elim (Classical.decEq H.flags) inferInstance]
  rw [hEndo, charEigenvalues₀_eq_of_decidableEq]
  simp [b, OrthonormalBasis.reindex_apply, Matrix.IsHermitian.eigenvalues₀, e,
    hS.apply_eigenvectorBasis finrank_euclideanSpace]
/-- Quadratic-form lower bound: `lambdaMin H * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪adjEndo H ξ, ξ⟫_ℂ`. -/
theorem lambdaMin_mul_norm_sq_le_re_inner_adjEndo (H : MultiHypergraph V E) [LinearOrder E]
    (ξ : EuclideanSpace ℂ H.flags) :
    lambdaMin H * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪adjEndo H ξ, ξ⟫_ℂ := by
  obtain ⟨b, hb⟩ := exists_fin_orthonormal_eigenbasis H
  have hparseval : ∑ i : Fin #H.flags, ‖b.repr ξ i‖ ^ 2 = ‖ξ‖ ^ 2 := by
    simp_rw [b.repr_apply_apply]; exact b.sum_sq_norm_inner_right ξ
  rw [LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis (adjEndo H) b hb ξ,
    ← hparseval, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (lambdaMin_le_charEigenvalues₀ H i) (sq_nonneg _)
/-- Quadratic-form upper bound: `RCLike.re ⟪adjEndo H ξ, ξ⟫_ℂ ≤ lambdaMax H * ‖ξ‖ ^ 2`. -/
theorem re_inner_adjEndo_le_lambdaMax_mul_norm_sq (H : MultiHypergraph V E) [LinearOrder E]
    (ξ : EuclideanSpace ℂ H.flags) :
    RCLike.re ⟪adjEndo H ξ, ξ⟫_ℂ ≤ lambdaMax H * ‖ξ‖ ^ 2 := by
  obtain ⟨b, hb⟩ := exists_fin_orthonormal_eigenbasis H
  have hparseval : ∑ i : Fin #H.flags, ‖b.repr ξ i‖ ^ 2 = ‖ξ‖ ^ 2 := by
    simp_rw [b.repr_apply_apply]; exact b.sum_sq_norm_inner_right ξ
  rw [LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis (adjEndo H) b hb ξ,
    ← hparseval, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (charEigenvalues₀_le_lambdaMax H i) (sq_nonneg _)
/-- **Unit-sphere Rayleigh lower bound.** Every unit vector `ξ` (`‖ξ‖ = 1`) satisfies
`lambdaMin H ≤ RCLike.re ⟪adjEndo H ξ, ξ⟫_ℂ`. -/
theorem lambdaMin_le_re_inner_adjEndo (H : MultiHypergraph V E) [LinearOrder E]
    {ξ : EuclideanSpace ℂ H.flags} (hξ : ‖ξ‖ = 1) :
    lambdaMin H ≤ RCLike.re ⟪adjEndo H ξ, ξ⟫_ℂ := by
  simpa [hξ] using lambdaMin_mul_norm_sq_le_re_inner_adjEndo H ξ
/-- **Unit-sphere Rayleigh upper bound.** Every unit vector `ξ` (`‖ξ‖ = 1`) satisfies
`RCLike.re ⟪adjEndo H ξ, ξ⟫_ℂ ≤ lambdaMax H`. -/
theorem re_inner_adjEndo_le_lambdaMax (H : MultiHypergraph V E) [LinearOrder E]
    {ξ : EuclideanSpace ℂ H.flags} (hξ : ‖ξ‖ = 1) :
    RCLike.re ⟪adjEndo H ξ, ξ⟫_ℂ ≤ lambdaMax H := by
  simpa [hξ] using re_inner_adjEndo_le_lambdaMax_mul_norm_sq H ξ
/-- **Scale-invariant Rayleigh lower bound** for any nonzero `ξ : EuclideanSpace ℂ H.flags`. -/
theorem lambdaMin_le_hermitianRayleigh (H : MultiHypergraph V E) [LinearOrder E]
    {ξ : EuclideanSpace ℂ H.flags} (hξ : ξ ≠ 0) :
    lambdaMin H ≤ hermitianRayleigh H ξ := by
  rw [hermitianRayleigh_def, le_div_iff₀ (pow_pos (norm_pos_iff.mpr hξ) 2)]
  exact lambdaMin_mul_norm_sq_le_re_inner_adjEndo H ξ
/-- **Scale-invariant Rayleigh upper bound** for any nonzero `ξ : EuclideanSpace ℂ H.flags`. -/
theorem hermitianRayleigh_le_lambdaMax (H : MultiHypergraph V E) [LinearOrder E]
    {ξ : EuclideanSpace ℂ H.flags} (hξ : ξ ≠ 0) :
    hermitianRayleigh H ξ ≤ lambdaMax H := by
  rw [hermitianRayleigh_def, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hξ) 2)]
  exact re_inner_adjEndo_le_lambdaMax_mul_norm_sq H ξ
/-- Attainment of `charEigenvalues₀ H i` on the unit sphere of `EuclideanSpace ℂ H.flags`. -/
theorem exists_unit_re_inner_adjEndo_eq_charEigenvalues₀ (H : MultiHypergraph V E)
    [LinearOrder E] (i : Fin #H.flags) :
    ∃ ξ : EuclideanSpace ℂ H.flags,
      ‖ξ‖ = 1 ∧ RCLike.re ⟪adjEndo H ξ, ξ⟫_ℂ = charEigenvalues₀ H i := by
  obtain ⟨b, hb⟩ := exists_fin_orthonormal_eigenbasis H
  refine ⟨b i, b.orthonormal.1 i, ?_⟩
  rw [hb i, inner_smul_left, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
/-- **Variational characterization of $\lambda_{\min}(H)$ on the unit sphere.** -/
theorem lambdaMin_eq_sInf_unit_sphere {H : MultiHypergraph V E} [LinearOrder E]
    (hne : H.flags.Nonempty) :
    lambdaMin H = sInf {r : ℝ |
      ∃ ξ : EuclideanSpace ℂ H.flags, ‖ξ‖ = 1 ∧ RCLike.re ⟪adjEndo H ξ, ξ⟫_ℂ = r} := by
  symm
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · rw [lambdaMin_eq_of_nonempty hne]
    exact exists_unit_re_inner_adjEndo_eq_charEigenvalues₀ H
      ⟨#H.flags - 1, Nat.sub_lt hne.card_pos Nat.one_pos⟩
  · rintro r ⟨ξ, hξ, rfl⟩; exact lambdaMin_le_re_inner_adjEndo H hξ
/-- **Variational characterization of $\lambda_{\max}(H)$ on the unit sphere.** -/
theorem lambdaMax_eq_sSup_unit_sphere {H : MultiHypergraph V E} [LinearOrder E]
    (hne : H.flags.Nonempty) :
    lambdaMax H = sSup {r : ℝ |
      ∃ ξ : EuclideanSpace ℂ H.flags, ‖ξ‖ = 1 ∧ RCLike.re ⟪adjEndo H ξ, ξ⟫_ℂ = r} := by
  symm
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · rw [lambdaMax_eq_of_nonempty hne]
    exact exists_unit_re_inner_adjEndo_eq_charEigenvalues₀ H ⟨0, hne.card_pos⟩
  · rintro r ⟨ξ, hξ, rfl⟩; exact re_inner_adjEndo_le_lambdaMax H hξ
/-- **Eigenvalue separation when a hyperedge has size $\ge 2$.** If some `e ∈ H.edges` satisfies
`2 ≤ #(H.inc e)`, then `lambdaMin H ≤ -1 < 1 ≤ lambdaMax H`. -/
theorem lambdaMin_le_neg_one_and_one_le_lambdaMax {H : MultiHypergraph V E} [LinearOrder E]
    (h : ∃ e ∈ H.edges, 2 ≤ #(H.inc e)) :
    lambdaMin H ≤ -1 ∧ (-1 : ℝ) < 1 ∧ 1 ≤ lambdaMax H := by
  obtain ⟨e, he, hcard⟩ := h
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hcard)
  let p : H.flags := ⟨(x, e), MultiHypergraph.mem_flags_iff.mpr ⟨he, hx⟩⟩
  let q : H.flags := ⟨(y, e), MultiHypergraph.mem_flags_iff.mpr ⟨he, hy⟩⟩
  have hpq : p ≠ q := fun heq ↦ hxy (congrArg (fun r : H.flags ↦ r.1.1) heq)
  have hnorm_p : ‖flagBasis H p‖ = 1 := (flagBasis H).orthonormal.1 p
  have hnorm_q : ‖flagBasis H q‖ = 1 := (flagBasis H).orthonormal.1 q
  have horth : ⟪flagBasis H p, flagBasis H q⟫_ℂ = 0 := (flagBasis H).orthonormal.2 hpq
  have horth' : ⟪flagBasis H q, flagBasis H p⟫_ℂ = 0 := (flagBasis H).orthonormal.2 hpq.symm
  have hpq_adj : adjMatrix H p q = 1 := adjMatrix_apply_same_edge (p := p) (q := q) hxy rfl
  have hqp_adj : adjMatrix H q p = 1 := adjMatrix_apply_same_edge (p := q) (q := p) hxy.symm rfl
  let ξPlus : EuclideanSpace ℂ H.flags := flagBasis H p + flagBasis H q
  let ξMinus : EuclideanSpace ℂ H.flags := flagBasis H p - flagBasis H q
  have hnorm_plus : ‖ξPlus‖ ^ 2 = 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    have hinner : ⟪ξPlus, ξPlus⟫_ℂ = (2 : ℂ) := by
      change ⟪flagBasis H p + flagBasis H q, flagBasis H p + flagBasis H q⟫_ℂ = 2
      rw [inner_add_left, inner_add_right, inner_add_right, horth, horth',
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hnorm_p, hnorm_q]
      norm_num
    rw [hinner]; norm_num
  have hnorm_minus : ‖ξMinus‖ ^ 2 = 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    have hinner : ⟪ξMinus, ξMinus⟫_ℂ = (2 : ℂ) := by
      change ⟪flagBasis H p - flagBasis H q, flagBasis H p - flagBasis H q⟫_ℂ = 2
      rw [inner_sub_left, inner_sub_right, inner_sub_right, horth, horth',
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hnorm_p, hnorm_q]
      norm_num
    rw [hinner]; norm_num
  have hplus_ne : ξPlus ≠ 0 := fun h0 ↦ by simp [h0] at hnorm_plus
  have hminus_ne : ξMinus ≠ 0 := fun h0 ↦ by simp [h0] at hnorm_minus
  have hray_plus : RCLike.re ⟪adjEndo H ξPlus, ξPlus⟫_ℂ = 2 := by
    have hval : ⟪adjEndo H ξPlus, ξPlus⟫_ℂ = (2 : ℂ) := by
      change ⟪adjEndo H (flagBasis H p + flagBasis H q), flagBasis H p + flagBasis H q⟫_ℂ = 2
      rw [map_add, inner_add_left, inner_add_right, inner_add_right]
      simp only [inner_adjEndo_flagBasis, adjMatrix_apply_self, hpq_adj, hqp_adj]
      norm_num
    rw [hval]; norm_num
  have hray_minus : RCLike.re ⟪adjEndo H ξMinus, ξMinus⟫_ℂ = -2 := by
    have hval : ⟪adjEndo H ξMinus, ξMinus⟫_ℂ = (-2 : ℂ) := by
      change ⟪adjEndo H (flagBasis H p - flagBasis H q), flagBasis H p - flagBasis H q⟫_ℂ = -2
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
      simp only [inner_adjEndo_flagBasis, adjMatrix_apply_self, hpq_adj, hqp_adj]
      norm_num
    rw [hval]; norm_num
  refine ⟨?_, by norm_num, ?_⟩
  · have hle := lambdaMin_le_hermitianRayleigh H hminus_ne
    rw [hermitianRayleigh_def, hray_minus, hnorm_minus] at hle; linarith
  · have hle := hermitianRayleigh_le_lambdaMax H hplus_ne
    rw [hermitianRayleigh_def, hray_plus, hnorm_plus] at hle; linarith
/-- Every flag `(x, e) ∈ H.flags` satisfies `1 ≤ H.degree x`, `1 ≤ #(H.inc e)`, and
`2 ≤ H.degree x + #(H.inc e)`. -/
theorem two_le_degree_add_card_inc_of_mem_flags {H : MultiHypergraph V E} {p : V × E}
    (hp : p ∈ H.flags) :
    1 ≤ H.degree p.1 ∧ 1 ≤ #(H.inc p.2) ∧ 2 ≤ H.degree p.1 + #(H.inc p.2) := by
  obtain ⟨he, hx⟩ := MultiHypergraph.mem_flags_iff.mp hp
  have hdeg : 1 ≤ H.degree p.1 := by
    rw [MultiHypergraph.degree_def]
    exact Finset.card_pos.mpr ⟨p.2, MultiHypergraph.mem_incEdges_iff.mpr ⟨he, hx⟩⟩
  have hinc : 1 ≤ #(H.inc p.2) := Finset.card_pos.mpr ⟨p.1, hx⟩
  exact ⟨hdeg, hinc, by omega⟩
/-- Neighbor-set cardinality of a flag `p` in `(associatedMixedGraph H).underlyingGraph`. -/
theorem ncard_neighborSet_associatedMixedGraph (H : MultiHypergraph V E) [LinearOrder E]
    (p : H.flags) :
    ((associatedMixedGraph H).underlyingGraph.neighborSet p).ncard =
      H.degree p.1.1 + #(H.inc p.1.2) - 2 := by
  have hpart : (associatedMixedGraph H).underlyingGraph.neighborSet p =
      {q : H.flags | adjMatrix H p q = 1} ∪
        {q : H.flags | adjMatrix H p q = Complex.I ∨ adjMatrix H p q = -Complex.I} := by
    ext q
    simp only [SimpleGraph.mem_neighborSet, ← adjMatrix_ne_zero_iff, Set.mem_union,
      Set.mem_ofPred_eq]
    refine ⟨fun hne ↦ ?_, ?_⟩
    · classical
      rw [adjMatrix_apply_of_decidableEq] at hne ⊢
      split_ifs at hne ⊢ <;> simp_all
    · rintro (h | h | h) <;> rw [h]
      · exact one_ne_zero
      · exact Complex.I_ne_zero
      · exact neg_ne_zero.mpr Complex.I_ne_zero
  have hdisj : Disjoint {q : H.flags | adjMatrix H p q = 1}
      {q : H.flags | adjMatrix H p q = Complex.I ∨ adjMatrix H p q = -Complex.I} := by
    rw [Set.disjoint_left]
    rintro q (hq1 : adjMatrix H p q = 1) (hqI | hqnI)
    · have := congrArg Complex.re (hq1.symm.trans hqI); norm_num at this
    · have := congrArg Complex.re (hq1.symm.trans hqnI); norm_num at this
  rw [hpart, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    ncard_row_eq_one, ncard_row_eq_I_or_neg_I]
  obtain ⟨hdeg, hinc, _⟩ := two_le_degree_add_card_inc_of_mem_flags p.2
  omega
/-- Under decidable relations on `associatedMixedGraph H`, flag `p` has mixed-graph degree
`H.degree p.1.1 + #(H.inc p.1.2) - 2`. -/
theorem degree_associatedMixedGraph (H : MultiHypergraph V E) [LinearOrder E]
    [DecidableRel (associatedMixedGraph H).digon.Adj]
    [DecidableRel (associatedMixedGraph H).arc] (p : H.flags) :
    (associatedMixedGraph H).degree p = H.degree p.1.1 + #(H.inc p.1.2) - 2 := by
  rw [MixedGraph.degree_def, ← SimpleGraph.ncard_neighborSet,
    ncard_neighborSet_associatedMixedGraph]
/-- **Rank lower bound on $\lambda_{\max}(H)$.** When `H.flags` is nonempty,
`(rank H : ℝ) - 1 ≤ lambdaMax H`. -/
theorem rank_sub_one_le_lambdaMax {H : MultiHypergraph V E} [LinearOrder E]
    (hne : H.flags.Nonempty) :
    (rank H : ℝ) - 1 ≤ lambdaMax H := by
  obtain ⟨p₀, hp₀⟩ := id hne
  have hedges : H.edges.Nonempty := ⟨p₀.2, (MultiHypergraph.mem_flags_iff.mp hp₀).1⟩
  obtain ⟨e, he, hrank⟩ := exists_eq_rank hedges
  have hpos_rank : 1 ≤ rank H :=
    (two_le_degree_add_card_inc_of_mem_flags hp₀).2.1.trans (card_inc_le_rank H p₀.2)
  have hpos_e : 1 ≤ #(H.inc e) := hrank.symm ▸ hpos_rank
  let S : Finset H.flags := Finset.univ.filter fun p : H.flags ↦ p.1.2 = e
  have hcard_S : #S = #(H.inc e) := by
    refine Finset.card_bij (fun p _ ↦ p.1.1)
      (fun p hp ↦ (Finset.mem_filter.mp hp).2 ▸ (MultiHypergraph.mem_flags_iff.mp p.2).2)
      (fun p₁ hp₁ p₂ hp₂ hv ↦ Subtype.ext (Prod.ext hv
        ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)))
      (fun x hx ↦ ⟨⟨(x, e), MultiHypergraph.mem_flags_iff.mpr ⟨he, hx⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
  let η : EuclideanSpace ℂ H.flags := ∑ p ∈ S, flagBasis H p
  have hnorm_η : ‖η‖ ^ 2 = (#S : ℝ) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    have hinner : ⟪η, η⟫_ℂ = (#S : ℂ) := by
      classical
      change ⟪∑ p ∈ S, flagBasis H p, ∑ q ∈ S, flagBasis H q⟫_ℂ = (#S : ℂ)
      rw [sum_inner]
      have hterm : ∀ p ∈ S, ⟪flagBasis H p, ∑ q ∈ S, flagBasis H q⟫_ℂ = (1 : ℂ) := fun p hp ↦ by
        rw [inner_sum, Finset.sum_eq_single p]
        · rw [inner_self_eq_norm_sq_to_K, (flagBasis H).orthonormal.1 p]; norm_num
        · intro q _ hqp; exact (flagBasis H).orthonormal.2 (Ne.symm hqp)
        · intro hp'; exact False.elim (hp' hp)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hinner]; simp
  have hη_ne : η ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm_η
    have hc : #S = 0 := Nat.cast_eq_zero.mp hnorm_η.symm
    omega
  have hquad_η : RCLike.re ⟪adjEndo H η, η⟫_ℂ = (#S : ℝ) * ((#S : ℝ) - 1) := by
    have hinner : ⟪adjEndo H η, η⟫_ℂ = (#S : ℂ) * ((#S - 1 : ℕ) : ℂ) := by
      classical
      change ⟪adjEndo H (∑ p ∈ S, flagBasis H p), ∑ q ∈ S, flagBasis H q⟫_ℂ = _
      rw [map_sum, sum_inner]
      have hterm : ∀ p ∈ S, ⟪adjEndo H (flagBasis H p), ∑ q ∈ S, flagBasis H q⟫_ℂ =
          ((#S - 1 : ℕ) : ℂ) := fun p hp ↦ by
        have hp_e : p.1.2 = e := (Finset.mem_filter.mp hp).2
        rw [inner_sum]
        simp_rw [inner_adjEndo_flagBasis]
        rw [← Finset.add_sum_erase S _ hp, adjMatrix_apply_self, zero_add]
        have h1 : ∀ q ∈ S.erase p, adjMatrix H p q = 1 := fun q hq ↦ by
          have hqp : q ≠ p := Finset.ne_of_mem_erase hq
          have hq_e : q.1.2 = e := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2
          have hv_ne : p.1.1 ≠ q.1.1 := fun hv ↦
            hqp.symm (Subtype.ext (Prod.ext hv (hp_e.trans hq_e.symm)))
          exact adjMatrix_apply_same_edge (p := p) (q := q) hv_ne (hp_e.trans hq_e.symm)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem hp,
          nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hpos_S : 1 ≤ #S := hcard_S.symm ▸ hpos_e
    rw [hinner]; simp [Nat.cast_sub hpos_S]
  have hray := hermitianRayleigh_le_lambdaMax H hη_ne
  have hS_ne : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hermitianRayleigh_def, hquad_η, hnorm_η, mul_div_cancel_left₀ _ hS_ne, hcard_S, hrank] at hray
  exact hray
/-- **Spectral-radius bound by maximum flag degree.** When `H.flags` is nonempty, every sorted
eigenvalue satisfies `|charEigenvalues₀ H i| ≤ max_{p ∈ H.flags} (d(p.1) + |ε(p.2)| - 2)`. -/
theorem abs_charEigenvalues₀_le_max_degree_add_card_sub_two {H : MultiHypergraph V E}
    [LinearOrder E] (hne : H.flags.Nonempty) (i : Fin #H.flags) :
    |charEigenvalues₀ H i| ≤
      ((H.flags.sup' hne fun p ↦ H.degree p.1 + #(H.inc p.2) - 2 : ℕ) : ℝ) := by
  let _ := Classical.decEq H.flags
  let _ : DecidableRel (associatedMixedGraph H).digon.Adj := Classical.decRel _
  let _ : DecidableRel (associatedMixedGraph H).arc := Classical.decRel _
  have _ : Nonempty H.flags := hne.to_subtype
  let j : Fin (Fintype.card H.flags) := finCongr (Fintype.card_coe H.flags).symm i
  have heq : charEigenvalues₀ H i =
      (associatedMixedGraph H).hermitianEigenvalues₀ Complex.I j := by
    rw [charEigenvalues₀_eq_of_decidableEq, MixedGraph.hermitianEigenvalues₀_def]
    exact eigenvalues₀_eq_of_charpoly_eq (isHermitian_adjMatrix H)
      ((associatedMixedGraph H).isHermitian_hermitianAdjMatrix Complex.I)
      (congrArg Matrix.charpoly (adjMatrix_eq_hermitianAdjMatrix H)) rfl j
  rw [heq]
  refine ((associatedMixedGraph H).abs_hermitianEigenvalues₀_le_maxDegree Complex.norm_I j).trans ?_
  refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
  rw [degree_associatedMixedGraph]
  exact Nat.cast_le.mpr
    (Finset.le_sup' (fun q : V × E ↦ H.degree q.1 + #(H.inc q.2) - 2) p.2)
/-- **Maximum-flag-degree upper bound on $\lambda_{\max}(H)$.** -/
theorem lambdaMax_le_max_degree_add_card_sub_two {H : MultiHypergraph V E} [LinearOrder E]
    (hne : H.flags.Nonempty) :
    lambdaMax H ≤ ((H.flags.sup' hne fun p ↦ H.degree p.1 + #(H.inc p.2) - 2 : ℕ) : ℝ) := by
  rw [lambdaMax_eq_of_nonempty hne]
  exact (le_abs_self _).trans
    (abs_charEigenvalues₀_le_max_degree_add_card_sub_two hne ⟨0, hne.card_pos⟩)
/-- Combinatorial upper bound `max_{p ∈ VE} (d(p.1) + |ε(p.2)| - 2) ≤ (r(H) - 1) + (Δ(H) - 1)`. -/
theorem max_degree_add_card_sub_two_le_rank_add_maxDegree_sub_two {H : MultiHypergraph V E}
    (hne : H.flags.Nonempty) :
    ((H.flags.sup' hne fun p ↦ H.degree p.1 + #(H.inc p.2) - 2 : ℕ) : ℝ) ≤
      ((rank H : ℝ) - 1) + ((maxDegree H : ℝ) - 1) := by
  obtain ⟨p₀, hp₀⟩ := id hne
  obtain ⟨hd₀, hi₀, _⟩ := two_le_degree_add_card_inc_of_mem_flags hp₀
  have hmaxD : 1 ≤ maxDegree H := hd₀.trans (degree_le_maxDegree H p₀.1)
  have hrank : 1 ≤ rank H := hi₀.trans (card_inc_le_rank H p₀.2)
  have hnat : H.flags.sup' hne (fun p ↦ H.degree p.1 + #(H.inc p.2) - 2) ≤
      (rank H - 1) + (maxDegree H - 1) := by
    refine Finset.sup'_le hne _ fun p _ ↦ ?_
    have hd := degree_le_maxDegree H p.1
    have hr := card_inc_le_rank H p.2
    omega
  calc ((H.flags.sup' hne fun p ↦ H.degree p.1 + #(H.inc p.2) - 2 : ℕ) : ℝ)
      ≤ (((rank H - 1) + (maxDegree H - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    _ = ((rank H : ℝ) - 1) + ((maxDegree H : ℝ) - 1) := by
        rw [Nat.cast_add, Nat.cast_sub hrank, Nat.cast_sub hmaxD, Nat.cast_one]
/-- **Three-step inequality chain for $\lambda_{\max}(H)$.** When `H.flags` is nonempty:
$r(H) - 1 \le \lambda_{\max}(H) \le \max_{xe \in VE}\{d(x) + |\varepsilon(e)| - 2\}
\le (r(H) - 1) + (\Delta(H) - 1)$. -/
theorem prop_firstProperties_iv {H : MultiHypergraph V E} [LinearOrder E]
    (hne : H.flags.Nonempty) :
    (rank H : ℝ) - 1 ≤ lambdaMax H ∧
      lambdaMax H ≤ ((H.flags.sup' hne fun p ↦ H.degree p.1 + #(H.inc p.2) - 2 : ℕ) : ℝ) ∧
      ((H.flags.sup' hne fun p ↦ H.degree p.1 + #(H.inc p.2) - 2 : ℕ) : ℝ) ≤
        ((rank H : ℝ) - 1) + ((maxDegree H : ℝ) - 1) :=
  ⟨rank_sub_one_le_lambdaMax hne, lambdaMax_le_max_degree_add_card_sub_two hne,
    max_degree_add_card_sub_two_le_rank_add_maxDegree_sub_two hne⟩
/-- **First spectral moment.** The sum of all eigenvalues of $A_H$ vanishes:
$\sum_{i} \lambda_i = 0$. -/
@[simp] theorem sum_charEigenvalues₀ (H : MultiHypergraph V E) [LinearOrder E] :
    ∑ i : Fin #H.flags, charEigenvalues₀ H i = 0 := by
  let _ := Classical.decEq H.flags
  let _ : DecidableRel (associatedMixedGraph H).digon.Adj := Classical.decRel _
  let _ : DecidableRel (associatedMixedGraph H).arc := Classical.decRel _
  have heq : ∀ i : Fin #H.flags, charEigenvalues₀ H i =
      (associatedMixedGraph H).hermitianEigenvalues₀ Complex.I
        (finCongr (Fintype.card_coe H.flags).symm i) := fun i ↦ by
    rw [charEigenvalues₀_eq_of_decidableEq, MixedGraph.hermitianEigenvalues₀_def]
    exact eigenvalues₀_eq_of_charpoly_eq (isHermitian_adjMatrix H)
      ((associatedMixedGraph H).isHermitian_hermitianAdjMatrix Complex.I)
      (congrArg Matrix.charpoly (adjMatrix_eq_hermitianAdjMatrix H)) rfl
      (finCongr (Fintype.card_coe H.flags).symm i)
  simp_rw [heq]
  rw [Equiv.sum_comp (finCongr (Fintype.card_coe H.flags).symm)]
  exact (associatedMixedGraph H).sum_hermitianEigenvalues₀ Complex.I
/-- **Second spectral moment ($\mathbb{N}$-cast form).** -/
theorem sum_sq_charEigenvalues₀_eq_natCast (H : MultiHypergraph V E) [LinearOrder E] :
    ∑ i : Fin #H.flags, (charEigenvalues₀ H i) ^ 2 =
      ((∑ p ∈ H.flags, (H.degree p.1 + #(H.inc p.2) - 2) : ℕ) : ℝ) := by
  let _ := Classical.decEq H.flags
  let _ : DecidableRel (associatedMixedGraph H).digon.Adj := Classical.decRel _
  let _ : DecidableRel (associatedMixedGraph H).arc := Classical.decRel _
  have heq : ∀ i : Fin #H.flags, charEigenvalues₀ H i =
      (associatedMixedGraph H).hermitianEigenvalues₀ Complex.I
        (finCongr (Fintype.card_coe H.flags).symm i) := fun i ↦ by
    rw [charEigenvalues₀_eq_of_decidableEq, MixedGraph.hermitianEigenvalues₀_def]
    exact eigenvalues₀_eq_of_charpoly_eq (isHermitian_adjMatrix H)
      ((associatedMixedGraph H).isHermitian_hermitianAdjMatrix Complex.I)
      (congrArg Matrix.charpoly (adjMatrix_eq_hermitianAdjMatrix H)) rfl
      (finCongr (Fintype.card_coe H.flags).symm i)
  simp_rw [heq]
  rw [Equiv.sum_comp (finCongr (Fintype.card_coe H.flags).symm)
    (fun j ↦ (associatedMixedGraph H).hermitianEigenvalues₀ Complex.I j ^ 2),
    (associatedMixedGraph H).sum_sq_hermitianEigenvalues₀_of_norm_eq_one Complex.norm_I]
  have hhand : (2 * ((associatedMixedGraph H).edgeCount : ℝ)) =
      ((∑ p : H.flags, (associatedMixedGraph H).degree p : ℕ) : ℝ) := by
    exact_mod_cast (associatedMixedGraph H).sum_degree_eq_two_mul_edgeCount.symm
  rw [hhand]; congr 1
  simp_rw [degree_associatedMixedGraph]
  exact Finset.sum_coe_sort H.flags (fun p ↦ H.degree p.1 + #(H.inc p.2) - 2)
/-- **Second spectral moment.**
$\sum_{i} \lambda_i^2 = \sum_{xe \in VE} (d_H(x) + |\varepsilon(e)| - 2)$. -/
theorem sum_sq_charEigenvalues₀ (H : MultiHypergraph V E) [LinearOrder E] :
    ∑ i : Fin #H.flags, (charEigenvalues₀ H i) ^ 2 =
      ∑ p ∈ H.flags, ((H.degree p.1 : ℝ) + #(H.inc p.2) - 2) := by
  rw [sum_sq_charEigenvalues₀_eq_natCast, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨_, _, h2⟩ := two_le_degree_add_card_inc_of_mem_flags hp
  rw [Nat.cast_sub h2, Nat.cast_add, Nat.cast_ofNat]
private lemma sum_flags_degree_eq_sum_verts_sq (H : MultiHypergraph V E) :
    ∑ p ∈ H.flags, H.degree p.1 = ∑ x ∈ H.verts, H.degree x ^ 2 := by
  classical
  have hflags : H.flags = H.verts.biUnion fun x ↦
      (H.incEdges x).map ⟨fun e ↦ (x, e), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    ext ⟨x, e⟩
    rw [MultiHypergraph.mem_flags_iff_mem_verts_and_edges, Finset.mem_biUnion]
    exact ⟨fun ⟨hx, he, hxe⟩ ↦ ⟨x, hx, Finset.mem_map.mpr
        ⟨e, MultiHypergraph.mem_incEdges_iff.mpr ⟨he, hxe⟩, rfl⟩⟩,
      fun ⟨_, hx', hp⟩ ↦ by
        rcases Finset.mem_map.mp hp with ⟨_, he', hpe⟩
        cases hpe
        exact ⟨hx', (MultiHypergraph.mem_incEdges_iff.mp he').1,
          (MultiHypergraph.mem_incEdges_iff.mp he').2⟩⟩
  rw [hflags, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_map]
    change ∑ _e ∈ H.incEdges x, H.degree x = H.degree x ^ 2
    rw [Finset.sum_const, smul_eq_mul, ← MultiHypergraph.degree_def, sq]
  · intro x₁ _ x₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hp₂ with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).1.symm
/-- Parity of the shifted flag degree sum $\sum_{xe \in VE} (d_H(x) + |\varepsilon(e)| - 2)$. -/
theorem even_sum_degree_add_card_inc_sub_two (H : MultiHypergraph V E) :
    Even (∑ p ∈ H.flags, (H.degree p.1 + #(H.inc p.2) - 2)) := by
  have hsum_deg := sum_flags_degree_eq_sum_verts_sq H
  have hsum_inc : ∑ p ∈ H.flags, #(H.inc p.2) = ∑ e ∈ H.edges, #(H.inc e) ^ 2 := by
    have hdual : ∑ p ∈ H.flags, #(H.inc p.2) = ∑ q ∈ H.dual.flags, H.dual.degree q.1 :=
      Finset.sum_bij (fun p hp ↦ (H.flagsDualEquiv ⟨p, hp⟩).1)
        (fun p hp ↦ (H.flagsDualEquiv ⟨p, hp⟩).2)
        (fun _ _ _ _ h ↦ congrArg Subtype.val (H.flagsDualEquiv.injective (Subtype.ext h)))
        (fun q hq ↦ ⟨(H.flagsDualEquiv.symm ⟨q, hq⟩).1, (H.flagsDualEquiv.symm ⟨q, hq⟩).2, by
          change (H.flagsDualEquiv (H.flagsDualEquiv.symm ⟨q, hq⟩)).1 = q; simp⟩)
        (fun _ _ ↦ by simp)
    simpa using hdual.trans (sum_flags_degree_eq_sum_verts_sq H.dual)
  have hsq_even : ∀ n : ℕ, Even (n ^ 2 + n) := fun _ ↦
    Nat.even_add.mpr (Nat.even_pow' two_ne_zero)
  have heven_tot : Even ((∑ x ∈ H.verts, (H.degree x ^ 2 + H.degree x)) +
      (∑ e ∈ H.edges, (#(H.inc e) ^ 2 + #(H.inc e)))) :=
    Even.add (even_iff_two_dvd.mpr (Finset.dvd_sum fun _ _ ↦ even_iff_two_dvd.mp (hsq_even _)))
      (even_iff_two_dvd.mpr (Finset.dvd_sum fun _ _ ↦ even_iff_two_dvd.mp (hsq_even _)))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hsum_deg, ← hsum_inc,
    H.sum_degree_eq_card_flags, H.sum_card_inc_eq_card_flags] at heven_tot
  have hsplit : (∑ p ∈ H.flags, (H.degree p.1 + #(H.inc p.2) - 2)) + 2 * #H.flags =
      (∑ p ∈ H.flags, H.degree p.1) + (∑ p ∈ H.flags, #(H.inc p.2)) := by
    have hadd : (∑ p ∈ H.flags, (H.degree p.1 + #(H.inc p.2) - 2)) +
        ∑ _p ∈ H.flags, 2 = ∑ p ∈ H.flags, (H.degree p.1 + #(H.inc p.2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have := (two_le_degree_add_card_inc_of_mem_flags hp).2.2; omega
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at hadd
    rw [hadd, Finset.sum_add_distrib]
  have heven_sum : Even ((∑ p ∈ H.flags, H.degree p.1) + (∑ p ∈ H.flags, #(H.inc p.2))) := by
    have h1 : ((∑ p ∈ H.flags, H.degree p.1) + #H.flags) +
        ((∑ p ∈ H.flags, #(H.inc p.2)) + #H.flags) =
        ((∑ p ∈ H.flags, H.degree p.1) + (∑ p ∈ H.flags, #(H.inc p.2))) + 2 * #H.flags := by ring
    rw [h1] at heven_tot
    exact (Nat.even_add.mp heven_tot).mpr (even_two_mul #H.flags)
  rw [← hsplit] at heven_sum
  exact (Nat.even_add.mp heven_sum).mpr (even_two_mul #H.flags)
/-- **Parity identity for hypergraph flag sums.**
$\sum_{xe \in VE} (d_H(x) + |\varepsilon(e)|)$ is always even. -/
theorem even_sum_degree_add_card_inc (H : MultiHypergraph V E) :
    Even (∑ p ∈ H.flags, (H.degree p.1 + #(H.inc p.2))) := by
  have hadd : ∑ p ∈ H.flags, (H.degree p.1 + #(H.inc p.2)) =
      (∑ p ∈ H.flags, (H.degree p.1 + #(H.inc p.2) - 2)) + 2 * #H.flags := by
    have h2sum : 2 * #H.flags = ∑ _p ∈ H.flags, 2 := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h2sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have := (two_le_degree_add_card_inc_of_mem_flags hp).2.2; omega
  rw [hadd]
  exact (even_sum_degree_add_card_inc_sub_two H).add (even_two_mul #H.flags)

end FirstProperties

/-! ### 3. Subhypergraph Principal Submatrices and Eigenvalue Interlacing -/

section SubhypergraphInterlacing

variable {V E : Type*}

/-- Canonical flag inclusion `(traceSubhypergraph H V').flags ↪ H.flags`. -/
def traceSubhypergraphFlagEmb (H : MultiHypergraph V E) (V' : Finset V) :
    (traceSubhypergraph H V').flags ↪ H.flags where
  toFun p := ⟨p.1, by
    let q : V × E := p.1
    have hq : q ∈ (traceSubhypergraph H V').flags := p.2
    rw [flags_traceSubhypergraph] at hq
    exact ((@Finset.mem_filter (V × E) _ (Classical.decPred _) H.flags q).mp hq).1⟩
  inj' _ _ h := Subtype.ext (Subtype.mk.inj h)
/-- Underlying pair of `traceSubhypergraphFlagEmb H V' p`. -/
@[simp] theorem coe_traceSubhypergraphFlagEmb (H : MultiHypergraph V E) (V' : Finset V)
    (p : (traceSubhypergraph H V').flags) :
    (traceSubhypergraphFlagEmb H V' p).1 = p.1 := rfl
/-- **Principal submatrix property of trace subhypergraphs.** Restricting `adjMatrix H` along
`traceSubhypergraphFlagEmb H V'` yields `adjMatrix (traceSubhypergraph H V')`. -/
@[simp] theorem submatrix_adjMatrix_traceSubhypergraphFlagEmb (H : MultiHypergraph V E)
    [LinearOrder E] (V' : Finset V) :
    (adjMatrix H).submatrix (traceSubhypergraphFlagEmb H V')
      (traceSubhypergraphFlagEmb H V') = adjMatrix (traceSubhypergraph H V') := by
  classical
  ext p q
  rw [Matrix.submatrix_apply, adjMatrix_apply_of_decidableEq, adjMatrix_apply_of_decidableEq]
  rfl
/-- Canonical flag inclusion `(partialSubhypergraph H E').flags ↪ H.flags`. -/
def partialSubhypergraphFlagEmb (H : MultiHypergraph V E) (E' : Finset E) :
    (partialSubhypergraph H E').flags ↪ H.flags where
  toFun p := ⟨p.1, by
    let q : V × E := p.1
    have hq : q ∈ (partialSubhypergraph H E').flags := p.2
    rw [flags_partialSubhypergraph] at hq
    exact ((@Finset.mem_filter (V × E) _ (Classical.decPred _) H.flags q).mp hq).1⟩
  inj' _ _ h := Subtype.ext (Subtype.mk.inj h)
/-- Underlying pair of `partialSubhypergraphFlagEmb H E' p`. -/
@[simp] theorem coe_partialSubhypergraphFlagEmb (H : MultiHypergraph V E) (E' : Finset E)
    (p : (partialSubhypergraph H E').flags) :
    (partialSubhypergraphFlagEmb H E' p).1 = p.1 := rfl
/-- **Principal submatrix property of partial subhypergraphs.** Restricting `adjMatrix H` along
`partialSubhypergraphFlagEmb H E'` yields `adjMatrix (partialSubhypergraph H E')`. -/
@[simp] theorem submatrix_adjMatrix_partialSubhypergraphFlagEmb (H : MultiHypergraph V E)
    [LinearOrder E] (E' : Finset E) :
    (adjMatrix H).submatrix (partialSubhypergraphFlagEmb H E')
      (partialSubhypergraphFlagEmb H E') = adjMatrix (partialSubhypergraph H E') := by
  classical
  ext p q
  rw [Matrix.submatrix_apply, adjMatrix_apply_of_decidableEq, adjMatrix_apply_of_decidableEq]
  rfl
/-- Cauchy interlacing upper bound for any hypergraph `H'` whose `adjMatrix` is a principal
submatrix of `adjMatrix H` along `f : H'.flags ↪ H.flags`. -/
theorem charEigenvalues₀_le_of_submatrix_adjMatrix {H H' : MultiHypergraph V E} [LinearOrder E]
    (f : H'.flags ↪ H.flags) (hf : (adjMatrix H).submatrix f f = adjMatrix H')
    (hle : #H'.flags ≤ #H.flags) (i : Fin #H'.flags) :
    charEigenvalues₀ H' i ≤ charEigenvalues₀ H (Fin.castLE hle i) := by
  let _ := Classical.decEq H.flags
  let _ := Classical.decEq H'.flags
  have hA := isHermitian_adjMatrix H
  let i' : Fin (Fintype.card H'.flags) := finCongr (Fintype.card_coe H'.flags).symm i
  have hsub_eq : (hA.submatrix f).eigenvalues₀ i' = charEigenvalues₀ H' i := by
    rw [charEigenvalues₀_eq_of_decidableEq]
    exact eigenvalues₀_eq_of_charpoly_eq (hA.submatrix f) (isHermitian_adjMatrix H')
      (congrArg Matrix.charpoly hf) rfl i'
  have htop_eq : hA.eigenvalues₀ (Fin.castLE (Fintype.card_le_of_embedding f) i') =
      charEigenvalues₀ H (Fin.castLE hle i) := by
    rw [charEigenvalues₀_eq_of_decidableEq]; rfl
  rw [← hsub_eq, ← htop_eq]
  exact hA.eigenvalues₀_submatrix_le f i'
/-- Cauchy interlacing lower bound for any hypergraph `H'` whose `adjMatrix` is a principal
submatrix of `adjMatrix H` along `f : H'.flags ↪ H.flags`. -/
theorem le_charEigenvalues₀_of_submatrix_adjMatrix {H H' : MultiHypergraph V E} [LinearOrder E]
    (f : H'.flags ↪ H.flags) (hf : (adjMatrix H).submatrix f f = adjMatrix H')
    (hle : #H'.flags ≤ #H.flags) (i : Fin #H'.flags) :
    charEigenvalues₀ H
      (Fin.cast (Nat.add_sub_of_le hle) (i.addNat (#H.flags - #H'.flags))) ≤
      charEigenvalues₀ H' i := by
  let _ := Classical.decEq H.flags
  let _ := Classical.decEq H'.flags
  have hA := isHermitian_adjMatrix H
  let i' : Fin (Fintype.card H'.flags) := finCongr (Fintype.card_coe H'.flags).symm i
  have hsub_eq : (hA.submatrix f).eigenvalues₀ i' = charEigenvalues₀ H' i := by
    rw [charEigenvalues₀_eq_of_decidableEq]
    exact eigenvalues₀_eq_of_charpoly_eq (hA.submatrix f) (isHermitian_adjMatrix H')
      (congrArg Matrix.charpoly hf) rfl i'
  have hbot_eq :
      hA.eigenvalues₀ (Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f))
        (i'.addNat (Fintype.card H.flags - Fintype.card H'.flags))) =
      charEigenvalues₀ H
        (Fin.cast (Nat.add_sub_of_le hle) (i.addNat (#H.flags - #H'.flags))) := by
    rw [charEigenvalues₀_eq_of_decidableEq]; congr 1; ext; simp [i', Fintype.card_coe]
  rw [← hsub_eq, ← hbot_eq]
  exact hA.eigenvalues₀_le_eigenvalues₀_submatrix f i'
private lemma lambdaMin_and_lambdaMax_of_submatrix {H H' : MultiHypergraph V E} [LinearOrder E]
    (f : H'.flags ↪ H.flags) (hf : (adjMatrix H).submatrix f f = adjMatrix H')
    (hne : H'.flags.Nonempty) :
    lambdaMin H ≤ lambdaMin H' ∧ lambdaMin H' ≤ lambdaMax H' ∧ lambdaMax H' ≤ lambdaMax H := by
  have hle : #H'.flags ≤ #H.flags := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_embedding f
  have hpos' : 0 < #H'.flags := hne.card_pos
  have hpos : 0 < #H.flags := Nat.lt_of_lt_of_le hpos' hle
  have hneH : H.flags.Nonempty := Finset.card_pos.mp hpos
  refine ⟨?_, lambdaMin_le_lambdaMax H', ?_⟩
  · rw [lambdaMin_eq_of_nonempty hneH, lambdaMin_eq_of_nonempty hne]
    let idx' : Fin #H'.flags := ⟨#H'.flags - 1, Nat.sub_lt hpos' Nat.one_pos⟩
    have hlow := le_charEigenvalues₀_of_submatrix_adjMatrix f hf hle idx'
    have hidx : Fin.cast (Nat.add_sub_of_le hle) (idx'.addNat (#H.flags - #H'.flags)) =
        ⟨#H.flags - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by
      ext; simp only [Fin.val_cast, Fin.val_addNat, idx']; omega
    rwa [hidx] at hlow
  · rw [lambdaMax_eq_of_nonempty hne, lambdaMax_eq_of_nonempty hneH]
    exact charEigenvalues₀_le_of_submatrix_adjMatrix f hf hle ⟨0, hpos'⟩
/-- **Extreme eigenvalue interlacing for trace subhypergraphs.** When
`(traceSubhypergraph H V').flags` is nonempty:
$\lambda_{\min}(H) \le \lambda_{\min}(H'') \le \lambda_{\max}(H'') \le \lambda_{\max}(H)$. -/
theorem lambdaMin_and_lambdaMax_traceSubhypergraph (H : MultiHypergraph V E) [LinearOrder E]
    (V' : Finset V) (hne : (traceSubhypergraph H V').flags.Nonempty) :
    lambdaMin H ≤ lambdaMin (traceSubhypergraph H V') ∧
      lambdaMin (traceSubhypergraph H V') ≤ lambdaMax (traceSubhypergraph H V') ∧
      lambdaMax (traceSubhypergraph H V') ≤ lambdaMax H :=
  lambdaMin_and_lambdaMax_of_submatrix (traceSubhypergraphFlagEmb H V')
    (submatrix_adjMatrix_traceSubhypergraphFlagEmb H V') hne
/-- **Extreme eigenvalue interlacing for partial subhypergraphs.** When
`(partialSubhypergraph H E').flags` is nonempty:
$\lambda_{\min}(H) \le \lambda_{\min}(H') \le \lambda_{\max}(H') \le \lambda_{\max}(H)$. -/
theorem lambdaMin_and_lambdaMax_partialSubhypergraph (H : MultiHypergraph V E) [LinearOrder E]
    (E' : Finset E) (hne : (partialSubhypergraph H E').flags.Nonempty) :
    lambdaMin H ≤ lambdaMin (partialSubhypergraph H E') ∧
      lambdaMin (partialSubhypergraph H E') ≤ lambdaMax (partialSubhypergraph H E') ∧
      lambdaMax (partialSubhypergraph H E') ≤ lambdaMax H :=
  lambdaMin_and_lambdaMax_of_submatrix (partialSubhypergraphFlagEmb H E')
    (submatrix_adjMatrix_partialSubhypergraphFlagEmb H E') hne

end SubhypergraphInterlacing


end Papers.arxiv_2608_18747
