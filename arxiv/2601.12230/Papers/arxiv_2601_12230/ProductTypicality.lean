module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Koki Takahashi, Shun Watanabe, "Classical-Quantum Channel Resolvability Using Matrix Multiplicative
Weight Update Algorithm", arXiv:2601.12230 (v1), https://arxiv.org/abs/2601.12230.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_12230.TypesAndChebyshev

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Product Eigenbases and Generalized Frequency-Typical Projectors

This module establishes the product eigenbasis spectral decomposition and generalized Winter
frequency-typical projector `productTypicalProj` used in Section V of `arXiv:2601.12230v1`:

- Orthonormal eigenproduct basis `prodEigenVec` and spectral decomposition of `Matrix.piKronecker`
- Generalized frequency-typical subspace index predicate `IsTypicalEigenTuple` and projector
  `productTypicalProj`
- Projection (`isStarProjection_productTypicalProj`), commutation, Chebyshev trace lower bound
  (`re_trace_productTypicalProj_mul_piKronecker_ge`), rank bound (`re_trace_productTypicalProj_le`),
  and Loewner upper bound (`productTypicalProj_mul_piKronecker_mul_productTypicalProj_le`).

## Main declarations

- `Papers.arxiv_2601_12230.IsTypicalEigenTuple`,
  `Papers.arxiv_2601_12230.productTypicalProj`,
  `Papers.arxiv_2601_12230.isStarProjection_productTypicalProj`,
  `Papers.arxiv_2601_12230.commute_productTypicalProj_piKronecker`,
  `Papers.arxiv_2601_12230.re_trace_productTypicalProj_mul_piKronecker_ge`,
  `Papers.arxiv_2601_12230.re_trace_productTypicalProj_le`,
  `Papers.arxiv_2601_12230.productTypicalProj_mul_piKronecker_mul_productTypicalProj_le`
-/

public section

noncomputable section

open Matrix ProbabilityTheory Set
open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Papers.arxiv_2601_12230

/-! ### 1. Product Eigenbases and Generalized Frequency-Typical Projectors -/

section ProductTypicalProj

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma inner_self_eq_one_of_norm_eq_one {ι : Type*} [Fintype ι] {u : EuclideanSpace ℂ ι}
    (hu : ‖u‖ = 1) : ⟪u, u⟫_ℂ = 1 := by
  simp [inner_self_eq_norm_sq_to_K, hu]

private lemma sum_star_mul_eq_one_of_norm_eq_one {ι : Type*} [Fintype ι]
    {u : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) :
    ∑ x : ι, (starRingEnd ℂ) (u.ofLp x) * u.ofLp x = 1 := by
  simpa only [PiLp.inner_apply, RCLike.inner_apply'] using inner_self_eq_one_of_norm_eq_one hu

private lemma trace_vecMulVec_self {ι : Type*} [Fintype ι] {u : EuclideanSpace ℂ ι}
    (hu : ‖u‖ = 1) : (vecMulVec u.ofLp (star u.ofLp)).trace = 1 := by
  rw [trace_vecMulVec]
  calc u.ofLp ⬝ᵥ star u.ofLp
      = ∑ x : ι, (starRingEnd ℂ) (u.ofLp x) * u.ofLp x := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [RCLike.star_def, mul_comm]
    _ = 1 := sum_star_mul_eq_one_of_norm_eq_one hu

private lemma sum_vecMulVec_eq_one_of_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → EuclideanSpace ℂ ι} (hu : Orthonormal ℂ u) :
    (∑ i : ι, vecMulVec (u i).ofLp (star (u i).ofLp) : Matrix ι ι ℂ) = 1 := by
  let S : Matrix ι ι ℂ := ∑ i : ι, vecMulVec (u i).ofLp (star (u i).ofLp)
  have hP : IsStarProjection S := Matrix.isStarProjection_sum_vecMulVec hu
  have htr : RCLike.re S.trace = (Fintype.card ι : ℝ) := by
    rw [trace_sum, map_sum]
    calc ∑ i : ι, RCLike.re (vecMulVec (u i).ofLp (star (u i).ofLp)).trace
        = ∑ _i : ι, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [trace_vecMulVec_self (hu.1 i), RCLike.one_re]
      _ = Fintype.card ι := by simp
  have hdiff : (1 - S).PosSemidef := by
    have hP1 := hP.one_sub
    have h := posSemidef_conjTranspose_mul_self (1 - S)
    rwa [hP1.isHermitian.eq, hP1.isIdempotentElem.eq] at h
  have hdiff_tr : RCLike.re (1 - S).trace = 0 := by
    rw [trace_sub, trace_one, map_sub, RCLike.natCast_re, htr, sub_self]
  exact (sub_eq_zero.mp (hdiff.re_trace_eq_zero_iff.mp hdiff_tr)).symm

private lemma trace_mul_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (v : EuclideanSpace ℂ ι) :
    (A * vecMulVec v.ofLp (star v.ofLp)).trace = ⟪v, A.toEuclideanLin v⟫_ℂ := by
  simp only [trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply,
    PiLp.inner_apply, RCLike.inner_apply', RCLike.star_def, toLpLin_apply, Matrix.mulVec,
    dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

theorem sum_eigenvectorBasis_re_inner_eq_re_trace {A B : Matrix d d ℂ}
    (hB : B.IsHermitian) :
    ∑ c : d, RCLike.re ⟪hB.eigenvectorBasis c, A.toEuclideanLin (hB.eigenvectorBasis c)⟫_ℂ =
      RCLike.re A.trace := by
  have hsum : ∑ c : d, vecMulVec (hB.eigenvectorBasis c).ofLp
      (star (hB.eigenvectorBasis c).ofLp) = 1 :=
    sum_vecMulVec_eq_one_of_orthonormal hB.eigenvectorBasis.orthonormal
  calc ∑ c : d, RCLike.re ⟪hB.eigenvectorBasis c, A.toEuclideanLin (hB.eigenvectorBasis c)⟫_ℂ
      = RCLike.re (∑ c : d, (A * vecMulVec (hB.eigenvectorBasis c).ofLp
          (star (hB.eigenvectorBasis c).ofLp)).trace) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun c _ ↦ by rw [trace_mul_vecMulVec A (hB.eigenvectorBasis c)]
    _ = RCLike.re (A * ∑ c : d, vecMulVec (hB.eigenvectorBasis c).ofLp
          (star (hB.eigenvectorBasis c).ofLp)).trace := by
        rw [← trace_sum, ← Finset.mul_sum]
    _ = RCLike.re A.trace := by rw [hsum, mul_one]

private lemma piKronecker_diagonal_mul_eigenvector {n : ℕ}
    (ρ : Fin n → Matrix d d ℂ) (hρ : ∀ k, (ρ k).IsHermitian) (σ : Fin n → d) :
    let v : (Fin n → d) → ℂ := fun τ ↦ ∏ k, ((hρ k).eigenvectorBasis (σ k)).ofLp (τ k)
    Matrix.piKronecker ρ *ᵥ v = (∏ k, ((hρ k).eigenvalues (σ k) : ℂ)) • v := by
  intro v
  ext τ
  simp only [Matrix.mulVec, dotProduct, Matrix.piKronecker_apply, Pi.smul_apply, smul_eq_mul, v]
  calc ∑ τ' : Fin n → d,
        (∏ k, ρ k (τ k) (τ' k)) * ∏ k, ((hρ k).eigenvectorBasis (σ k)).ofLp (τ' k)
      = ∑ τ' : Fin n → d, ∏ k, ρ k (τ k) (τ' k) * ((hρ k).eigenvectorBasis (σ k)).ofLp (τ' k) :=
        Finset.sum_congr rfl fun τ' _ ↦ (Finset.prod_mul_distrib).symm
    _ = ∏ k, ∑ a : d, ρ k (τ k) a * ((hρ k).eigenvectorBasis (σ k)).ofLp a :=
        (Fintype.prod_sum fun k a ↦ ρ k (τ k) a * ((hρ k).eigenvectorBasis (σ k)).ofLp a).symm
    _ = ∏ k, (((hρ k).eigenvalues (σ k) : ℂ) * ((hρ k).eigenvectorBasis (σ k)).ofLp (τ k)) := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hk := congrFun ((hρ k).mulVec_eigenvectorBasis (σ k)) (τ k)
        simpa [Matrix.mulVec, dotProduct, RCLike.real_smul_eq_coe_mul] using hk
    _ = (∏ k, ((hρ k).eigenvalues (σ k) : ℂ)) * ∏ k, ((hρ k).eigenvectorBasis (σ k)).ofLp (τ k) :=
        Finset.prod_mul_distrib

/-- Eigenproduct vectors `τ ↦ ∏ k, (eigenvectorBasis (σ k)) (τ k)` in
`EuclideanSpace ℂ (Fin n → d)` for a family `ρ : Fin n → Matrix d d ℂ` of Hermitian matrices. -/
def prodEigenVec {n : ℕ} (ρ : Fin n → Matrix d d ℂ) (hρ : ∀ k, (ρ k).IsHermitian)
    (σ : Fin n → d) : EuclideanSpace ℂ (Fin n → d) :=
  WithLp.toLp 2 (fun τ ↦ ∏ k, ((hρ k).eigenvectorBasis (σ k)).ofLp (τ k))

private lemma orthonormal_prodEigenVec {n : ℕ} (ρ : Fin n → Matrix d d ℂ)
    (hρ : ∀ k, (ρ k).IsHermitian) : Orthonormal ℂ (prodEigenVec ρ hρ) := by
  rw [orthonormal_iff_ite]
  intro σ₁ σ₂
  have hinner :
      ⟪prodEigenVec ρ hρ σ₁, prodEigenVec ρ hρ σ₂⟫_ℂ =
        ∏ k : Fin n, ⟪(hρ k).eigenvectorBasis (σ₁ k), (hρ k).eigenvectorBasis (σ₂ k)⟫_ℂ := by
    simp only [PiLp.inner_apply, prodEigenVec, RCLike.inner_apply']
    calc ∑ τ : Fin n → d,
          (starRingEnd ℂ) (∏ k, ((hρ k).eigenvectorBasis (σ₁ k)).ofLp (τ k)) *
            ∏ k, ((hρ k).eigenvectorBasis (σ₂ k)).ofLp (τ k)
        = ∑ τ : Fin n → d, ∏ k,
            (starRingEnd ℂ) (((hρ k).eigenvectorBasis (σ₁ k)).ofLp (τ k)) *
              ((hρ k).eigenvectorBasis (σ₂ k)).ofLp (τ k) := by
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [map_prod, Finset.prod_mul_distrib]
      _ = ∏ k : Fin n, ∑ a : d,
            (starRingEnd ℂ) (((hρ k).eigenvectorBasis (σ₁ k)).ofLp a) *
              ((hρ k).eigenvectorBasis (σ₂ k)).ofLp a :=
          (Fintype.prod_sum fun k a ↦
            (starRingEnd ℂ) (((hρ k).eigenvectorBasis (σ₁ k)).ofLp a) *
              ((hρ k).eigenvectorBasis (σ₂ k)).ofLp a).symm
  rw [hinner]
  by_cases h : σ₁ = σ₂
  · subst h
    simp only [↓reduceIte]
    exact Finset.prod_eq_one fun k _ ↦
      inner_self_eq_one_of_norm_eq_one ((hρ k).eigenvectorBasis.orthonormal.1 (σ₁ k))
  · simp only [h, ↓reduceIte]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k) ((hρ k).eigenvectorBasis.orthonormal.2 hk)

private lemma rankOne_vecMulVec_mulVec {ι : Type*} [Fintype ι] (u : EuclideanSpace ℂ ι)
    (x : ι → ℂ) :
    vecMulVec u.ofLp (star u.ofLp) *ᵥ x = ⟪u, WithLp.toLp 2 x⟫_ℂ • u.ofLp := by
  ext a
  simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply']
  calc ∑ b : ι, u.ofLp a * star (u.ofLp b) * x b
      = u.ofLp a * ∑ b : ι, (starRingEnd ℂ) (u.ofLp b) * x b := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by simp [RCLike.star_def, mul_assoc]
    _ = (∑ b : ι, (starRingEnd ℂ) (u.ofLp b) * x b) * u.ofLp a := mul_comm _ _

theorem prodEigenVec_sum_vecMulVec_eq_one {n : ℕ} (ρ : Fin n → Matrix d d ℂ)
    (hρ : ∀ k, (ρ k).IsHermitian) :
    (∑ σ : Fin n → d, vecMulVec (prodEigenVec ρ hρ σ).ofLp (star (prodEigenVec ρ hρ σ).ofLp) :
      Matrix (Fin n → d) (Fin n → d) ℂ) = 1 :=
  sum_vecMulVec_eq_one_of_orthonormal (orthonormal_prodEigenVec ρ hρ)

private lemma piKronecker_eq_sum_vecMulVec {n : ℕ} (ρ : Fin n → Matrix d d ℂ)
    (hρ : ∀ k, (ρ k).IsHermitian) :
    Matrix.piKronecker ρ =
      ∑ σ : Fin n → d,
        ((∏ k, (hρ k).eigenvalues (σ k) : ℝ) : ℂ) •
          vecMulVec (prodEigenVec ρ hρ σ).ofLp (star (prodEigenVec ρ hρ σ).ofLp) := by
  have horth := orthonormal_prodEigenVec ρ hρ
  let u := prodEigenVec ρ hρ
  have hspan_one := prodEigenVec_sum_vecMulVec_eq_one ρ hρ
  have hcomplete : ∀ σ : Fin n → d,
      Matrix.piKronecker ρ *ᵥ (u σ).ofLp =
        (∑ τ : Fin n → d, ((∏ k, (hρ k).eigenvalues (τ k) : ℝ) : ℂ) •
          vecMulVec (u τ).ofLp (star (u τ).ofLp)) *ᵥ (u σ).ofLp := by
    intro σ
    have hpi : Matrix.piKronecker ρ *ᵥ (u σ).ofLp =
        (∏ k, ((hρ k).eigenvalues (σ k) : ℂ)) • (u σ).ofLp :=
      piKronecker_diagonal_mul_eigenvector ρ hρ σ
    rw [hpi, sum_mulVec]
    have hterm : ∀ τ : Fin n → d,
        (((∏ k, (hρ k).eigenvalues (τ k) : ℝ) : ℂ) • vecMulVec (u τ).ofLp (star (u τ).ofLp)) *ᵥ
            (u σ).ofLp =
          if τ = σ then
            (∏ k, ((hρ k).eigenvalues (σ k) : ℂ)) • (u σ).ofLp
          else 0 := by
      intro τ
      rw [smul_mulVec, rankOne_vecMulVec_mulVec]
      by_cases hτσ : τ = σ
      · subst hτσ
        have h1 : ⟪u τ, u τ⟫_ℂ = 1 := inner_self_eq_one_of_norm_eq_one (horth.1 τ)
        rw [h1]; simp
      · have h0 : ⟪u τ, u σ⟫_ℂ = 0 := horth.2 hτσ
        simp [hτσ, h0]
    have hsum_ite :
        (∑ τ : Fin n → d, (((∏ k, (hρ k).eigenvalues (τ k) : ℝ) : ℂ) •
            vecMulVec (u τ).ofLp (star (u τ).ofLp)) *ᵥ (u σ).ofLp) =
          (∏ k, ((hρ k).eigenvalues (σ k) : ℂ)) • (u σ).ofLp := by
      rw [Finset.sum_congr rfl fun τ _ ↦ hterm τ, Finset.sum_ite_eq']
      simp
    exact hsum_ite.symm
  ext i j
  have hbasis : Pi.single j (1 : ℂ) =
      ∑ σ : Fin n → d, ⟪u σ, WithLp.toLp 2 (Pi.single j 1)⟫_ℂ • (u σ).ofLp := by
    have h1 : (1 : Matrix (Fin n → d) (Fin n → d) ℂ) *ᵥ Pi.single j 1 = Pi.single j 1 :=
      one_mulVec _
    conv_lhs => rw [← h1, ← hspan_one, sum_mulVec]
    exact Finset.sum_congr rfl fun σ _ ↦ rankOne_vecMulVec_mulVec (u σ) (Pi.single j 1)
  have hcol : Matrix.piKronecker ρ *ᵥ Pi.single j 1 =
      (∑ σ : Fin n → d, ((∏ k, (hρ k).eigenvalues (σ k) : ℝ) : ℂ) •
        vecMulVec (u σ).ofLp (star (u σ).ofLp)) *ᵥ Pi.single j 1 := by
    conv_lhs => rw [hbasis, mulVec_sum]
    conv_rhs => rw [hbasis, mulVec_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [mulVec_smul, mulVec_smul, hcomplete σ]
  have hij := congrFun hcol i
  simpa [mulVec_single] using hij

theorem re_inner_piKronecker_prodEigenVec {n : ℕ}
    (ρ σbar : Fin n → Matrix d d ℂ) (hρ : ∀ k, (ρ k).IsHermitian)
    (hσbar : ∀ k, (σbar k).IsHermitian) (τ : Fin n → d) :
    RCLike.re ⟪prodEigenVec σbar hσbar τ,
        (Matrix.piKronecker ρ).toEuclideanLin (prodEigenVec σbar hσbar τ)⟫_ℂ =
      ∏ k : Fin n, RCLike.re ⟪(hσbar k).eigenvectorBasis (τ k),
        (ρ k).toEuclideanLin ((hσbar k).eigenvectorBasis (τ k))⟫_ℂ := by
  let b := fun k ↦ (hσbar k).eigenvectorBasis
  have hpi :
      ((Matrix.piKronecker ρ).toEuclideanLin (prodEigenVec σbar hσbar τ)).ofLp =
        fun s ↦ ∏ k : Fin n, ((ρ k).toEuclideanLin (b k (τ k))).ofLp (s k) := by
    ext s
    simp only [toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.piKronecker_apply, prodEigenVec]
    calc ∑ s' : Fin n → d, (∏ k, ρ k (s k) (s' k)) * ∏ k, (b k (τ k)).ofLp (s' k)
        = ∑ s' : Fin n → d, ∏ k, ρ k (s k) (s' k) * (b k (τ k)).ofLp (s' k) :=
          Finset.sum_congr rfl fun s' _ ↦ (Finset.prod_mul_distrib).symm
      _ = ∏ k, ∑ a : d, ρ k (s k) a * (b k (τ k)).ofLp a :=
          (Fintype.prod_sum fun k a ↦ ρ k (s k) a * (b k (τ k)).ofLp a).symm
  have hinner :
      ⟪prodEigenVec σbar hσbar τ,
          (Matrix.piKronecker ρ).toEuclideanLin (prodEigenVec σbar hσbar τ)⟫_ℂ =
        ∏ k : Fin n, ⟪b k (τ k), (ρ k).toEuclideanLin (b k (τ k))⟫_ℂ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply', hpi]
    calc ∑ s : Fin n → d,
          (starRingEnd ℂ) ((prodEigenVec σbar hσbar τ).ofLp s) *
            ∏ k, ((ρ k).toEuclideanLin (b k (τ k))).ofLp (s k)
        = ∑ s : Fin n → d, ∏ k,
            (starRingEnd ℂ) ((b k (τ k)).ofLp (s k)) *
              ((ρ k).toEuclideanLin (b k (τ k))).ofLp (s k) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          change (starRingEnd ℂ) (∏ k, (b k (τ k)).ofLp (s k)) *
              ∏ k, ((ρ k).toEuclideanLin (b k (τ k))).ofLp (s k) = _
          rw [map_prod, Finset.prod_mul_distrib]
      _ = ∏ k, ∑ a : d,
            (starRingEnd ℂ) ((b k (τ k)).ofLp a) * ((ρ k).toEuclideanLin (b k (τ k))).ofLp a :=
          (Fintype.prod_sum fun k a ↦
            (starRingEnd ℂ) ((b k (τ k)).ofLp a) *
              ((ρ k).toEuclideanLin (b k (τ k))).ofLp a).symm
  have hreal : ∀ k : Fin n,
      ⟪b k (τ k), (ρ k).toEuclideanLin (b k (τ k))⟫_ℂ =
        (RCLike.re ⟪b k (τ k), (ρ k).toEuclideanLin (b k (τ k))⟫_ℂ : ℂ) := by
    intro k
    have hsym := isSymmetric_toEuclideanLin_iff.mpr (hρ k)
    have hconj : (starRingEnd ℂ) ⟪b k (τ k), (ρ k).toEuclideanLin (b k (τ k))⟫_ℂ =
        ⟪b k (τ k), (ρ k).toEuclideanLin (b k (τ k))⟫_ℂ := by
      rw [inner_conj_symm, hsym (b k (τ k)) (b k (τ k))]
    have him : (⟪b k (τ k), (ρ k).toEuclideanLin (b k (τ k))⟫_ℂ).im = 0 := by
      have him' := congrArg Complex.im hconj
      simp only [Complex.conj_im] at him'
      linarith
    exact Complex.ext rfl (by simpa using him)
  rw [hinner]
  calc RCLike.re (∏ k : Fin n, ⟪b k (τ k), (ρ k).toEuclideanLin (b k (τ k))⟫_ℂ)
      = RCLike.re (∏ k : Fin n,
          (RCLike.re ⟪b k (τ k), (ρ k).toEuclideanLin (b k (τ k))⟫_ℂ : ℂ)) := by
        congr 1; exact Finset.prod_congr rfl fun k _ ↦ hreal k
    _ = RCLike.re ((∏ k : Fin n, RCLike.re ⟪b k (τ k), (ρ k).toEuclideanLin (b k (τ k))⟫_ℂ : ℝ) :
          ℂ) := by rw [Complex.ofReal_prod]
    _ = ∏ k : Fin n, RCLike.re ⟪b k (τ k), (ρ k).toEuclideanLin (b k (τ k))⟫_ℂ :=
        RCLike.ofReal_re _

/-- Predicate defining Winter's frequency-typical eigen-tuple index set for a Hermitian family
`ρ : Fin n → Matrix d d ℂ` and threshold `δ : ℝ`:
$|\sum_{k} (-\ln \lambda_{\sigma_k}(\rho_k) - H(\rho_k))| \le \delta$,
with all factor eigenvalues strictly positive. -/
def IsTypicalEigenTuple {n : ℕ} (ρ : Fin n → Matrix d d ℂ) (hρ : ∀ k, (ρ k).IsHermitian)
    (δ : ℝ) (σ : Fin n → d) : Prop :=
  (∀ k, 0 < (hρ k).eigenvalues (σ k)) ∧
    |∑ k, (-Real.log ((hρ k).eigenvalues (σ k)) - (ρ k).vonNeumannEntropy)| ≤ δ

theorem isTypicalEigenTuple_def {n : ℕ} (ρ : Fin n → Matrix d d ℂ) (hρ : ∀ k, (ρ k).IsHermitian)
    (δ : ℝ) (σ : Fin n → d) :
    IsTypicalEigenTuple ρ hρ δ σ =
      ((∀ k, 0 < (hρ k).eigenvalues (σ k)) ∧
        |∑ k, (-Real.log ((hρ k).eigenvalues (σ k)) - (ρ k).vonNeumannEntropy)| ≤ δ) := by
  rfl

@[simp]
theorem isTypicalEigenTuple_iff {n : ℕ} (ρ : Fin n → Matrix d d ℂ) (hρ : ∀ k, (ρ k).IsHermitian)
    (δ : ℝ) (σ : Fin n → d) :
    IsTypicalEigenTuple ρ hρ δ σ ↔
      (∀ k, 0 < (hρ k).eigenvalues (σ k)) ∧
        |∑ k, (-Real.log ((hρ k).eigenvalues (σ k)) - (ρ k).vonNeumannEntropy)| ≤ δ := by
  rfl

/-- Classical decidability instance for `IsTypicalEigenTuple`. -/
scoped instance decidablePred_isTypicalEigenTuple {n : ℕ}
    (ρ : Fin n → Matrix d d ℂ) (hρ : ∀ k, (ρ k).IsHermitian) (δ : ℝ) :
    DecidablePred (IsTypicalEigenTuple ρ hρ δ) :=
  Classical.decPred _

/-- Generalized Winter frequency-typical subspace projector $\Pi$ for a sequence of matrices
`ρ : Fin n → Matrix d d ℂ` with half-width tolerance `δ : ℝ`. -/
def productTypicalProj {n : ℕ} (ρ : Fin n → Matrix d d ℂ) (δ : ℝ) :
    Matrix (Fin n → d) (Fin n → d) ℂ :=
  if hρ : ∀ k, (ρ k).IsHermitian then
    ∑ σ ∈ Finset.univ.filter (IsTypicalEigenTuple ρ hρ δ),
      vecMulVec (prodEigenVec ρ hρ σ).ofLp (star (prodEigenVec ρ hρ σ).ofLp)
  else 0

theorem productTypicalProj_of_isHermitian {n : ℕ} {ρ : Fin n → Matrix d d ℂ}
    (hρ : ∀ k, (ρ k).IsHermitian) (δ : ℝ) :
    productTypicalProj ρ δ =
      ∑ σ ∈ Finset.univ.filter (IsTypicalEigenTuple ρ hρ δ),
        vecMulVec (prodEigenVec ρ hρ σ).ofLp (star (prodEigenVec ρ hρ σ).ofLp) := by
  classical
  simp [productTypicalProj, hρ]

/-- `productTypicalProj ρ δ` is always an orthogonal projector (`IsStarProjection`). -/
theorem isStarProjection_productTypicalProj {n : ℕ} (ρ : Fin n → Matrix d d ℂ) (δ : ℝ) :
    IsStarProjection (productTypicalProj ρ δ) := by
  classical
  by_cases hρ : ∀ k, (ρ k).IsHermitian
  · rw [productTypicalProj_of_isHermitian hρ]
    let S := Finset.univ.filter (IsTypicalEigenTuple ρ hρ δ)
    have horth := (orthonormal_prodEigenVec ρ hρ).comp (fun s : S ↦ s.1) Subtype.val_injective
    have hP := Matrix.isStarProjection_sum_vecMulVec horth
    rwa [← Finset.sum_coe_sort S]
  · simp [productTypicalProj, hρ]

private lemma vecMulVec_prodEigenVec_mul {n : ℕ} (ρ : Fin n → Matrix d d ℂ)
    (hρ : ∀ k, (ρ k).IsHermitian) (σ τ : Fin n → d) :
    vecMulVec (prodEigenVec ρ hρ σ).ofLp (star (prodEigenVec ρ hρ σ).ofLp) *
        vecMulVec (prodEigenVec ρ hρ τ).ofLp (star (prodEigenVec ρ hρ τ).ofLp) =
      if σ = τ then vecMulVec (prodEigenVec ρ hρ σ).ofLp (star (prodEigenVec ρ hρ σ).ofLp)
      else 0 := by
  have horth := orthonormal_prodEigenVec ρ hρ
  let u := prodEigenVec ρ hρ
  ext a b
  by_cases h : σ = τ
  · subst h
    simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, ↓reduceIte]
    calc ∑ c : Fin n → d,
          (u σ).ofLp a * star ((u σ).ofLp c) * ((u σ).ofLp c * star ((u σ).ofLp b))
        = ((u σ).ofLp a * star ((u σ).ofLp b)) *
            ∑ c, (starRingEnd ℂ) ((u σ).ofLp c) * (u σ).ofLp c := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by simp [RCLike.star_def]; ring
      _ = (u σ).ofLp a * star ((u σ).ofLp b) := by
          rw [sum_star_mul_eq_one_of_norm_eq_one (horth.1 σ), mul_one]
  · have h0 : ⟪u σ, u τ⟫_ℂ = 0 := horth.2 h
    have h0' : ∑ c : Fin n → d, (starRingEnd ℂ) ((u σ).ofLp c) * (u τ).ofLp c = 0 := by
      simpa only [PiLp.inner_apply, RCLike.inner_apply'] using h0
    simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, h, ↓reduceIte, Matrix.zero_apply]
    calc ∑ c : Fin n → d,
          (u σ).ofLp a * star ((u σ).ofLp c) * ((u τ).ofLp c * star ((u τ).ofLp b))
        = ((u σ).ofLp a * star ((u τ).ofLp b)) *
            ∑ c, (starRingEnd ℂ) ((u σ).ofLp c) * (u τ).ofLp c := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by simp [RCLike.star_def]; ring
      _ = 0 := by rw [h0', mul_zero]

/-- `productTypicalProj ρ δ` commutes with $\bigotimes_k \rho_k$ whenever each `ρ k` is Hermitian.
-/
theorem commute_productTypicalProj_piKronecker {n : ℕ} {ρ : Fin n → Matrix d d ℂ}
    (hρ : ∀ k, (ρ k).IsHermitian) (δ : ℝ) :
    Commute (productTypicalProj ρ δ) (Matrix.piKronecker ρ) := by
  classical
  rw [productTypicalProj_of_isHermitian hρ, piKronecker_eq_sum_vecMulVec ρ hρ]
  have hcomm_each : ∀ σ τ : Fin n → d,
      vecMulVec (prodEigenVec ρ hρ σ).ofLp (star (prodEigenVec ρ hρ σ).ofLp) *
        vecMulVec (prodEigenVec ρ hρ τ).ofLp (star (prodEigenVec ρ hρ τ).ofLp) =
      vecMulVec (prodEigenVec ρ hρ τ).ofLp (star (prodEigenVec ρ hρ τ).ofLp) *
        vecMulVec (prodEigenVec ρ hρ σ).ofLp (star (prodEigenVec ρ hρ σ).ofLp) := by
    intro σ τ
    rw [vecMulVec_prodEigenVec_mul ρ hρ σ τ, vecMulVec_prodEigenVec_mul ρ hρ τ σ]
    by_cases h : σ = τ <;> simp [h, eq_comm]
  rw [Commute, SemiconjBy, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, hcomm_each σ τ]

theorem re_trace_productTypicalProj_mul_piKronecker {n : ℕ}
    {ρ : Fin n → Matrix d d ℂ} (hρ : ∀ k, (ρ k).IsHermitian) (δ : ℝ) :
    RCLike.re (productTypicalProj ρ δ * Matrix.piKronecker ρ).trace =
      ∑ σ ∈ Finset.univ.filter (IsTypicalEigenTuple ρ hρ δ), ∏ k, (hρ k).eigenvalues (σ k) := by
  classical
  have htr_pair (σ τ : Fin n → d) :
      (vecMulVec (prodEigenVec ρ hρ σ).ofLp (star (prodEigenVec ρ hρ σ).ofLp) *
        vecMulVec (prodEigenVec ρ hρ τ).ofLp (star (prodEigenVec ρ hρ τ).ofLp)).trace =
        if σ = τ then (1 : ℂ) else 0 := by
    rw [vecMulVec_prodEigenVec_mul]
    split_ifs with h
    · exact trace_vecMulVec_self ((orthonormal_prodEigenVec ρ hρ).1 σ)
    · exact trace_zero _ _
  rw [productTypicalProj_of_isHermitian hρ, piKronecker_eq_sum_vecMulVec ρ hρ,
    Finset.sum_mul, trace_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum, trace_sum, map_sum]
  have hterm : ∀ τ : Fin n → d,
      RCLike.re (vecMulVec (prodEigenVec ρ hρ σ).ofLp (star (prodEigenVec ρ hρ σ).ofLp) *
          (((∏ k, (hρ k).eigenvalues (τ k) : ℝ) : ℂ) •
            vecMulVec (prodEigenVec ρ hρ τ).ofLp (star (prodEigenVec ρ hρ τ).ofLp))).trace =
        if τ = σ then ∏ k, (hρ k).eigenvalues (σ k) else 0 := fun τ ↦ by
    rw [mul_smul_comm, trace_smul, htr_pair σ τ]
    by_cases hτσ : τ = σ
    · subst hτσ; simp only [↓reduceIte, smul_eq_mul, mul_one]; rfl
    · simp [Ne.symm hτσ, hτσ]
  rw [Finset.sum_congr rfl fun τ _ ↦ hterm τ, Finset.sum_ite_eq']
  simp

/-- Trace lower bound for generalized Winter product typical projector:
if each `ρ k` is a density matrix and `0 < δ`, then
$1 - \frac{n (\dim \mathcal{H})^3}{e^2 \delta^2} \le
\mathrm{Re}\mathrm{Tr}(\Pi \bigotimes_k \rho_k)$. -/
theorem re_trace_productTypicalProj_mul_piKronecker_ge {n : ℕ}
    {ρ : Fin n → Matrix d d ℂ} (hρ : ∀ k, (ρ k).IsDensityMatrix) {δ : ℝ} (hδ : 0 < δ) :
    1 - (n : ℝ) * (Fintype.card d : ℝ) ^ 3 / ((Real.exp 1) ^ 2 * δ ^ 2) ≤
      RCLike.re (productTypicalProj ρ δ * Matrix.piKronecker ρ).trace := by
  classical
  have hH : ∀ k, (ρ k).IsHermitian := fun k ↦ (hρ k).isHermitian
  rw [re_trace_productTypicalProj_mul_piKronecker hH δ]
  let w : Fin n → d → ℝ := fun k a ↦ (hH k).eigenvalues a
  have hw0 : ∀ k a, 0 ≤ w k a := fun k a ↦ (hρ k).posSemidef.eigenvalues_nonneg a
  have hw1 : ∀ k, ∑ a, w k a = 1 := fun k ↦ by
    have htr := (hρ k).re_trace
    rw [(hH k).trace_eq_sum_eigenvalues, map_sum] at htr
    simpa [w] using htr
  have hsum_all : ∑ σ : Fin n → d, ∏ k, w k (σ k) = 1 := by
    rw [← Fintype.prod_sum w]
    simp [hw1]
  have hcompl_eq :
      ∑ σ ∈ Finset.univ.filter (fun σ ↦ ¬ IsTypicalEigenTuple ρ hH δ σ), ∏ k, w k (σ k) ≤
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → d ↦
          δ ≤ |∑ k, (-Real.log (w k (σ k)) - ∑ b, w k b * (-Real.log (w k b)))|),
          ∏ k, w k (σ k) := by
    let s1 := (Finset.univ.filter (fun σ ↦ ¬ IsTypicalEigenTuple ρ hH δ σ)).filter
      (fun σ ↦ ∏ k, w k (σ k) ≠ 0)
    have hs1_eq :
        ∑ σ ∈ Finset.univ.filter (fun σ ↦ ¬ IsTypicalEigenTuple ρ hH δ σ), ∏ k, w k (σ k) =
          ∑ σ ∈ s1, ∏ k, w k (σ k) :=
      (Finset.sum_filter_of_ne fun _ _ h ↦ h).symm
    rw [hs1_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun σ hσ1 ↦ ?_)
      (fun σ _ _ ↦ Finset.prod_nonneg fun k _ ↦ hw0 k (σ k))
    obtain ⟨hσ1', hnz⟩ := Finset.mem_filter.mp hσ1
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hpos : ∀ k, 0 < w k (σ k) := fun k ↦ by
      by_contra hle
      have hk0 : w k (σ k) = 0 := le_antisymm (not_lt.mp hle) (hw0 k (σ k))
      exact hnz (Finset.prod_eq_zero (Finset.mem_univ k) hk0)
    have hnot := (Finset.mem_filter.mp hσ1').2
    have hgt : δ < |∑ k, (-Real.log (w k (σ k)) - (ρ k).vonNeumannEntropy)| :=
      lt_of_not_ge fun hle ↦ hnot ⟨hpos, hle⟩
    have hvn : ∀ k, (ρ k).vonNeumannEntropy = ∑ b, w k b * (-Real.log (w k b)) := fun k ↦ by
      rw [(hH k).vonNeumannEntropy_eq_sum_negMulLog]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Real.negMulLog_def]; ring
    simp_rw [hvn] at hgt
    exact hgt.le
  have hcheb := sum_piProd_filter_ge_le w hw0 hw1 (fun k a ↦ -Real.log (w k a)) hδ
  have hvar_bd :
      (∑ k : Fin n, ∑ a, w k a * (-Real.log (w k a) - ∑ b, w k b * (-Real.log (w k b))) ^ 2) /
          δ ^ 2 ≤
        (n : ℝ) * (Fintype.card d : ℝ) ^ 3 / ((Real.exp 1) ^ 2 * δ ^ 2) := by
    have hsum_var :
        ∑ k : Fin n, ∑ a, w k a * (-Real.log (w k a) - ∑ b, w k b * (-Real.log (w k b))) ^ 2 ≤
          (n : ℝ) * ((Fintype.card d : ℝ) ^ 3 / (Real.exp 1) ^ 2) := by
      calc ∑ k : Fin n,
              ∑ a, w k a * (-Real.log (w k a) - ∑ b, w k b * (-Real.log (w k b))) ^ 2
          ≤ ∑ _k : Fin n, ((Fintype.card d : ℝ) ^ 3 / (Real.exp 1) ^ 2) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have h := sum_mul_negLog_sub_entropy_sq_le (hw0 k) (hw1 k)
            refine h.trans_eq' ?_
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            congr 2; congr 1
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Real.negMulLog_def]; ring
        _ = (n : ℝ) * ((Fintype.card d : ℝ) ^ 3 / (Real.exp 1) ^ 2) := by simp
    calc (∑ k : Fin n,
            ∑ a, w k a * (-Real.log (w k a) - ∑ b, w k b * (-Real.log (w k b))) ^ 2) / δ ^ 2
        ≤ ((n : ℝ) * ((Fintype.card d : ℝ) ^ 3 / (Real.exp 1) ^ 2)) / δ ^ 2 :=
          div_le_div_of_nonneg_right hsum_var (sq_nonneg δ)
      _ = (n : ℝ) * (Fintype.card d : ℝ) ^ 3 / ((Real.exp 1) ^ 2 * δ ^ 2) := by ring
  have hsplit :
      (∑ σ ∈ Finset.univ.filter (IsTypicalEigenTuple ρ hH δ), ∏ k, w k (σ k)) +
          ∑ σ ∈ Finset.univ.filter (fun σ ↦ ¬ IsTypicalEigenTuple ρ hH δ σ),
            ∏ k, w k (σ k) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, hsum_all]
  linarith

/-- Rank / trace upper bound for generalized Winter product typical projector:
if each `ρ k` is a density matrix, then
$\mathrm{Re}\mathrm{Tr}(\Pi) \le \exp\bigl(\sum_k H(\rho_k) + \delta\bigr)$. -/
theorem re_trace_productTypicalProj_le {n : ℕ}
    {ρ : Fin n → Matrix d d ℂ} (hρ : ∀ k, (ρ k).IsDensityMatrix) (δ : ℝ) :
    RCLike.re (productTypicalProj ρ δ).trace ≤
      Real.exp ((∑ k : Fin n, (ρ k).vonNeumannEntropy) + δ) := by
  classical
  have hH : ∀ k, (ρ k).IsHermitian := fun k ↦ (hρ k).isHermitian
  rw [productTypicalProj_of_isHermitian hH, trace_sum, map_sum]
  have hcard :
      ∑ σ ∈ Finset.univ.filter (IsTypicalEigenTuple ρ hH δ),
          RCLike.re (vecMulVec (prodEigenVec ρ hH σ).ofLp
            (star (prodEigenVec ρ hH σ).ofLp)).trace =
        (Finset.univ.filter (IsTypicalEigenTuple ρ hH δ)).card := by
    calc ∑ σ ∈ Finset.univ.filter (IsTypicalEigenTuple ρ hH δ),
            RCLike.re (vecMulVec (prodEigenVec ρ hH σ).ofLp
              (star (prodEigenVec ρ hH σ).ofLp)).trace
        = ∑ _σ ∈ Finset.univ.filter (IsTypicalEigenTuple ρ hH δ), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [trace_vecMulVec_self ((orthonormal_prodEigenVec ρ hH).1 σ), RCLike.one_re]
      _ = (Finset.univ.filter (IsTypicalEigenTuple ρ hH δ)).card := by simp
  rw [hcard]
  have hlower :
      ((Finset.univ.filter (IsTypicalEigenTuple ρ hH δ)).card : ℝ) *
          Real.exp (-((∑ k : Fin n, (ρ k).vonNeumannEntropy) + δ)) ≤
        ∑ σ ∈ Finset.univ.filter (IsTypicalEigenTuple ρ hH δ),
          ∏ k, (hH k).eigenvalues (σ k) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun σ hσ ↦ ?_
    obtain ⟨hpos, hdev⟩ := (Finset.mem_filter.mp hσ).2
    have hupper := (abs_le.mp hdev).2
    have hsum_le :
        -((∑ k : Fin n, (ρ k).vonNeumannEntropy) + δ) ≤
          ∑ k : Fin n, Real.log ((hH k).eigenvalues (σ k)) := by
      have hsub :
          ∑ k : Fin n, (-Real.log ((hH k).eigenvalues (σ k)) - (ρ k).vonNeumannEntropy) =
            -(∑ k : Fin n, Real.log ((hH k).eigenvalues (σ k))) -
              ∑ k : Fin n, (ρ k).vonNeumannEntropy := by
        simp [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      linarith
    calc Real.exp (-((∑ k : Fin n, (ρ k).vonNeumannEntropy) + δ))
        ≤ Real.exp (∑ k : Fin n, Real.log ((hH k).eigenvalues (σ k))) :=
          Real.exp_le_exp.mpr hsum_le
      _ = ∏ k : Fin n, Real.exp (Real.log ((hH k).eigenvalues (σ k))) := Real.exp_sum _ _
      _ = ∏ k : Fin n, (hH k).eigenvalues (σ k) :=
          Finset.prod_congr rfl fun k _ ↦ Real.exp_log (hpos k)
  have hsum_le1 :
      ∑ σ ∈ Finset.univ.filter (IsTypicalEigenTuple ρ hH δ),
          ∏ k, (hH k).eigenvalues (σ k) ≤ 1 := by
    calc ∑ σ ∈ Finset.univ.filter (IsTypicalEigenTuple ρ hH δ),
            ∏ k, (hH k).eigenvalues (σ k)
        ≤ ∑ σ : Fin n → d, ∏ k, (hH k).eigenvalues (σ k) :=
          Finset.sum_le_univ_sum_of_nonneg fun σ ↦
            Finset.prod_nonneg fun k _ ↦ (hρ k).posSemidef.eigenvalues_nonneg (σ k)
      _ = ∏ k : Fin n, ∑ a : d, (hH k).eigenvalues a := (Fintype.prod_sum _).symm
      _ = ∏ k : Fin n, (1 : ℝ) := by
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          have htr := (hρ k).re_trace
          rw [(hH k).trace_eq_sum_eigenvalues, map_sum] at htr
          simpa using htr
      _ = 1 := Finset.prod_const_one
  have hcomb := hlower.trans hsum_le1
  have hexp_pos : 0 < Real.exp ((∑ k : Fin n, (ρ k).vonNeumannEntropy) + δ) := Real.exp_pos _
  calc ((Finset.univ.filter (IsTypicalEigenTuple ρ hH δ)).card : ℝ)
      = (((Finset.univ.filter (IsTypicalEigenTuple ρ hH δ)).card : ℝ) *
          Real.exp (-((∑ k : Fin n, (ρ k).vonNeumannEntropy) + δ))) *
            Real.exp ((∑ k : Fin n, (ρ k).vonNeumannEntropy) + δ) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp ((∑ k : Fin n, (ρ k).vonNeumannEntropy) + δ) :=
        mul_le_mul_of_nonneg_right hcomb hexp_pos.le
    _ = Real.exp ((∑ k : Fin n, (ρ k).vonNeumannEntropy) + δ) := one_mul _

/-- Loewner operator upper bound for generalized Winter product typical projector:
$\Pi \bigl(\bigotimes_k \rho_k\bigr) \Pi \preceq
\exp\bigl(-\sum_k H(\rho_k) + \delta\bigr) \Pi$. -/
theorem productTypicalProj_mul_piKronecker_mul_productTypicalProj_le {n : ℕ}
    {ρ : Fin n → Matrix d d ℂ} (hρ : ∀ k, (ρ k).IsHermitian) (δ : ℝ) :
    productTypicalProj ρ δ * Matrix.piKronecker ρ * productTypicalProj ρ δ ≤
      Real.exp (-(∑ k : Fin n, (ρ k).vonNeumannEntropy) + δ) • productTypicalProj ρ δ := by
  classical
  let c : ℝ := Real.exp (-(∑ k : Fin n, (ρ k).vonNeumannEntropy) + δ)
  let S := Finset.univ.filter (IsTypicalEigenTuple ρ hρ δ)
  let u := prodEigenVec ρ hρ
  have hmid :
      productTypicalProj ρ δ * Matrix.piKronecker ρ * productTypicalProj ρ δ =
        ∑ σ ∈ S, ((∏ k, (hρ k).eigenvalues (σ k) : ℝ) : ℂ) •
          vecMulVec (u σ).ofLp (star (u σ).ofLp) := by
    rw [productTypicalProj_of_isHermitian hρ, piKronecker_eq_sum_vecMulVec ρ hρ]
    change (∑ σ ∈ S, vecMulVec (u σ).ofLp (star (u σ).ofLp)) *
        (∑ τ : Fin n → d, ((∏ k, (hρ k).eigenvalues (τ k) : ℝ) : ℂ) •
          vecMulVec (u τ).ofLp (star (u τ).ofLp)) *
        (∑ σ ∈ S, vecMulVec (u σ).ofLp (star (u σ).ofLp)) = _
    have hleft :
        (∑ σ ∈ S, vecMulVec (u σ).ofLp (star (u σ).ofLp)) *
            ∑ τ : Fin n → d, ((∏ k, (hρ k).eigenvalues (τ k) : ℝ) : ℂ) •
              vecMulVec (u τ).ofLp (star (u τ).ofLp) =
          ∑ σ ∈ S, ((∏ k, (hρ k).eigenvalues (σ k) : ℝ) : ℂ) •
            vecMulVec (u σ).ofLp (star (u σ).ofLp) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.mul_sum]
      have hterm : ∀ τ : Fin n → d,
          vecMulVec (u σ).ofLp (star (u σ).ofLp) *
              (((∏ k, (hρ k).eigenvalues (τ k) : ℝ) : ℂ) •
                vecMulVec (u τ).ofLp (star (u τ).ofLp)) =
            if τ = σ then ((∏ k, (hρ k).eigenvalues (σ k) : ℝ) : ℂ) •
              vecMulVec (u σ).ofLp (star (u σ).ofLp) else 0 := fun τ ↦ by
        rw [mul_smul_comm, vecMulVec_prodEigenVec_mul ρ hρ σ τ]
        by_cases hτσ : τ = σ
        · subst hτσ; simp [u]
        · simp [Ne.symm hτσ, hτσ]
      rw [Finset.sum_congr rfl fun τ _ ↦ hterm τ, Finset.sum_ite_eq']
      simp
    rw [hleft, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [Finset.mul_sum]
    have hterm2 : ∀ τ ∈ S,
        (((∏ k, (hρ k).eigenvalues (σ k) : ℝ) : ℂ) • vecMulVec (u σ).ofLp (star (u σ).ofLp)) *
            vecMulVec (u τ).ofLp (star (u τ).ofLp) =
          if τ = σ then ((∏ k, (hρ k).eigenvalues (σ k) : ℝ) : ℂ) •
            vecMulVec (u σ).ofLp (star (u σ).ofLp) else 0 := fun τ _ ↦ by
      rw [smul_mul_assoc, vecMulVec_prodEigenVec_mul ρ hρ σ τ]
      by_cases hτσ : τ = σ
      · subst hτσ; simp [u]
      · simp [Ne.symm hτσ, hτσ]
    calc ∑ τ ∈ S, (((∏ k, (hρ k).eigenvalues (σ k) : ℝ) : ℂ) •
            vecMulVec (u σ).ofLp (star (u σ).ofLp)) *
            vecMulVec (u τ).ofLp (star (u τ).ofLp)
        = ∑ τ ∈ S, (if τ = σ then ((∏ k, (hρ k).eigenvalues (σ k) : ℝ) : ℂ) •
            vecMulVec (u σ).ofLp (star (u σ).ofLp) else 0) :=
          Finset.sum_congr rfl hterm2
      _ = ((∏ k, (hρ k).eigenvalues (σ k) : ℝ) : ℂ) •
            vecMulVec (u σ).ofLp (star (u σ).ofLp) := by simp [hσ]
  rw [Matrix.le_iff, hmid, productTypicalProj_of_isHermitian hρ, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  refine posSemidef_sum S fun σ hσ ↦ ?_
  have hcoef :
      (c : ℂ) • vecMulVec (u σ).ofLp (star (u σ).ofLp) -
          ((∏ k, (hρ k).eigenvalues (σ k) : ℝ) : ℂ) •
            vecMulVec (u σ).ofLp (star (u σ).ofLp) =
        (c - ∏ k, (hρ k).eigenvalues (σ k)) • vecMulVec (u σ).ofLp (star (u σ).ofLp) := by
    rw [← sub_smul, ← Complex.ofReal_sub]; rfl
  change (c : ℂ) • vecMulVec (u σ).ofLp (star (u σ).ofLp) -
      ((∏ k, (hρ k).eigenvalues (σ k) : ℝ) : ℂ) •
        vecMulVec (u σ).ofLp (star (u σ).ofLp) |>.PosSemidef
  rw [hcoef]
  have hle_eig : ∏ k, (hρ k).eigenvalues (σ k) ≤ c := by
    obtain ⟨hpos, hdev⟩ := (Finset.mem_filter.mp hσ).2
    have hlow := (abs_le.mp hdev).1
    have hsum_le :
        ∑ k : Fin n, Real.log ((hρ k).eigenvalues (σ k)) ≤
          -(∑ k : Fin n, (ρ k).vonNeumannEntropy) + δ := by
      have hsub :
          ∑ k : Fin n, (-Real.log ((hρ k).eigenvalues (σ k)) - (ρ k).vonNeumannEntropy) =
            -(∑ k : Fin n, Real.log ((hρ k).eigenvalues (σ k))) -
              ∑ k : Fin n, (ρ k).vonNeumannEntropy := by
        simp [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      linarith
    calc ∏ k : Fin n, (hρ k).eigenvalues (σ k)
        = ∏ k : Fin n, Real.exp (Real.log ((hρ k).eigenvalues (σ k))) :=
          Finset.prod_congr rfl fun k _ ↦ (Real.exp_log (hpos k)).symm
      _ = Real.exp (∑ k : Fin n, Real.log ((hρ k).eigenvalues (σ k))) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (-(∑ k : Fin n, (ρ k).vonNeumannEntropy) + δ) := Real.exp_le_exp.mpr hsum_le
  exact (posSemidef_vecMulVec_self_star (u σ).ofLp).smul (sub_nonneg.mpr hle_eig)

end ProductTypicalProj

end Papers.arxiv_2601_12230
