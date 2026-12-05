module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Oehme, "Randomized Methods for
   Kernelized DMD", arXiv:2601.22867, https://arxiv.org/abs/2601.22867. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22867.Defs

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Fundamentals of SVD-Based DMD and Extended DMD (EDMD)

This module formalizes Section 2.1 (SVD-based Dynamic Mode Decomposition) and Section 2.2
(Extended Dynamic Mode Decomposition) of Peter Oehme, *Randomized Methods for Kernelized DMD*
(`arXiv:2601.22867`, `paper.tex`).

## Main declarations

- `Papers.arxiv_2601_22867.thinSvd_pinv`,
  `Papers.arxiv_2601_22867.thinSvd_pinv_of_isThinSVD`,
  `Papers.arxiv_2601_22867.exists_thinSVD_of_posSingularValues`: constructive rank-`A.rank` thin
  singular value decomposition `A = U * Σ * Vᴴ` with positive diagonal singular values and its
  Moore–Penrose pseudoinverse `A⁺ = V * Σ⁺ * Uᴴ`.
- `Papers.arxiv_2601_22867.svdDmdOperator`: reduced `R × R` DMD operator `K = Uᴴ * Y * V * Σ⁺`.
- `Papers.arxiv_2601_22867.svdDmdMode`: DMD mode `ξ = U *ᵥ w` associated with a right
  eigenvector `w` of `K`.
- `Papers.arxiv_2601_22867.svdDmdResidual`: data-driven DMD residual
  `‖Y * V * Σ⁺ *ᵥ w - λ • ξ‖₂`.
- `Papers.arxiv_2601_22867.svdDmdResidual_eq_norm_sub`,
  `Papers.arxiv_2601_22867.svdDmdResidual_of_rightEig`,
  `Papers.arxiv_2601_22867.svdDmdMode_norm_eq`: orthogonal projection residual decomposition and
  mode norm isometry.
- `Papers.arxiv_2601_22867.edmdOperator`: EDMD operator `K = Ψ_X⁺ * Ψ_Y`.
- `Papers.arxiv_2601_22867.edmdMode`, `Papers.arxiv_2601_22867.edmdEigenfunction`,
  `Papers.arxiv_2601_22867.edmdEigenfunctionVec`, `Papers.arxiv_2601_22867.edmdReconstruction`,
  `Papers.arxiv_2601_22867.edmdResidual`: EDMD modes, Koopman eigenfunctions, snapshot
  reconstruction, and data-driven residuals.
- `Papers.arxiv_2601_22867.biorthogonal_outer_product_eq_one`,
  `Papers.arxiv_2601_22867.edmdReconstruction_eq_mul_pinv_mul_transpose`,
  `Papers.arxiv_2601_22867.edmdReconstruction_conjTranspose_eq_mul_pinv_mul_conjTranspose`,
  `Papers.arxiv_2601_22867.edmdReconstruction_eq_self`: biorthogonal outer-product identity and
  exact snapshot reconstruction under dictionary completeness.

## Source correspondence

- `paper.tex`, Section 2.1 (`SVD-Based DMD`, lines 40–55):
  - Truncated thin SVD `X = U Σ V^*` (`paper.tex:46`): `exists_thinSVD_of_posSingularValues`,
    `thinSvd_pinv`, `thinSvd_pinv_of_isThinSVD`.
  - Eq. `\label{eq:svd-dmd-K}`: `svdDmdOperator`.
  - DMD mode definition `ξ_i = U w_i`: `svdDmdMode`, `svdDmdMode_norm_eq`.
  - Eq. `\label{eq:dmd-residual}`: `svdDmdResidual`, `svdDmdResidual_eq_norm_sub`,
    `svdDmdResidual_of_rightEig`.
- `paper.tex`, Section 2.2 (`EDMD`, lines 56–89):
  - Observable matrices `Ψ_X, Ψ_Y`: `observableSnapshotMatrix` (imported from `Defs.lean`).
  - Eq. `\label{eq:edmd-K}`: `edmdOperator`.
  - Biorthogonal scaling `w_i^* η_j = δ_{ij}` (`paper.tex:76`):
    `biorthogonal_outer_product_eq_one`.
  - DMD modes `ξ_i = (X * U * Σ⁺ * Vᴴ) *ᵥ w_i` and eigenfunctions `φ_i(z) = Ψ(z) η_i`:
    `edmdMode`, `edmdEigenfunction`, `edmdEigenfunctionVec`.
  - Eq. `\label{eq:reconstruction}`: `edmdReconstruction`,
    `edmdReconstruction_eq_mul_pinv_mul_transpose`,
    `edmdReconstruction_conjTranspose_eq_mul_pinv_mul_conjTranspose`, `edmdReconstruction_eq_self`.
  - EDMD data-driven residual `r(i) = ‖Ψ_Yᴴ *ᵥ û_i - star λ_i • w_i‖₂`: `edmdResidual`.
-/

public section

open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2601_22867

open Matrix

/-! ### 0. Thin SVD Existence and Moore–Penrose Pseudoinverse -/

section ThinSvd

/-- If `A = U * Σ * Vᴴ` is a thin singular value decomposition (`Uᴴ * U = 1`, `Vᴴ * V = 1`, and
`Sigma` invertible), then `A⁺ = V * Σ⁺ * Uᴴ`. -/
theorem thinSvd_pinv {M L R : ℕ}
    {A : Matrix (Fin M) (Fin L) ℂ}
    {U : Matrix (Fin M) (Fin R) ℂ} {Sigma : Matrix (Fin R) (Fin R) ℂ}
    {V : Matrix (Fin L) (Fin R) ℂ}
    (hsvd : A = U * Sigma * (V)ᴴ) (hU : (U)ᴴ * U = 1) (hV : (V)ᴴ * V = 1)
    (hSigma : IsUnit Sigma) :
    A.pinv = V * Sigma.pinv * (U)ᴴ := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [isMoorePenroseInverse_iff, hsvd, hSigma.pinv_eq_inv]
  have hdet : IsUnit Sigma.det := (Matrix.isUnit_iff_isUnit_det Sigma).mp hSigma
  have h1 : U * Sigma * (V)ᴴ * (V * Sigma⁻¹ * (U)ᴴ) = U * (U)ᴴ := by
    calc
      U * Sigma * (V)ᴴ * (V * Sigma⁻¹ * (U)ᴴ)
          = U * (Sigma * (((V)ᴴ * V) * Sigma⁻¹)) * (U)ᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (U)ᴴ := by rw [hV, Matrix.one_mul, Sigma.mul_nonsing_inv hdet, Matrix.mul_one]
  have h2 : V * Sigma⁻¹ * (U)ᴴ * (U * Sigma * (V)ᴴ) = V * (V)ᴴ := by
    calc
      V * Sigma⁻¹ * (U)ᴴ * (U * Sigma * (V)ᴴ)
          = V * (Sigma⁻¹ * (((U)ᴴ * U) * Sigma)) * (V)ᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (V)ᴴ := by rw [hU, Matrix.one_mul, Sigma.nonsing_inv_mul hdet, Matrix.mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]
    calc
      U * (U)ᴴ * (U * Sigma * (V)ᴴ) = U * ((U)ᴴ * U) * Sigma * (V)ᴴ := by
        simp only [Matrix.mul_assoc]
      _ = U * Sigma * (V)ᴴ := by rw [hU, Matrix.mul_one]
  · rw [h2]
    calc
      V * (V)ᴴ * (V * Sigma⁻¹ * (U)ᴴ) = V * ((V)ᴴ * V) * Sigma⁻¹ * (U)ᴴ := by
        simp only [Matrix.mul_assoc]
      _ = V * Sigma⁻¹ * (U)ᴴ := by rw [hV, Matrix.mul_one]
  · rw [h1]
    exact isHermitian_mul_conjTranspose_self U
  · rw [h2]
    exact isHermitian_mul_conjTranspose_self V

/-- Bundled version of `thinSvd_pinv` taking `IsThinSVD A U Sigma V`. -/
theorem thinSvd_pinv_of_isThinSVD {M L R : ℕ}
    {A : Matrix (Fin M) (Fin L) ℂ}
    {U : Matrix (Fin M) (Fin R) ℂ} {Sigma : Matrix (Fin R) (Fin R) ℂ}
    {V : Matrix (Fin L) (Fin R) ℂ}
    (h : IsThinSVD A U Sigma V) :
    A.pinv = V * Sigma.pinv * (U)ᴴ :=
  thinSvd_pinv h.1 h.2.1 h.2.2.1 h.2.2.2.2

/-- **Constructive thin-SVD existence (`paper.tex:46, 72`)**:
Every matrix `A : Matrix (Fin M) (Fin L) ℂ` admits a rank-`A.rank` thin singular value
decomposition `A = U * Σ * Vᴴ` (`IsThinSVD A U Sigma V`) where `Σ` is diagonal with strictly
positive nonincreasing real diagonal entries. -/
theorem exists_thinSVD_of_posSingularValues {M L : ℕ} (A : Matrix (Fin M) (Fin L) ℂ) :
    ∃ (U : Matrix (Fin M) (Fin A.rank) ℂ)
      (Sigma : Matrix (Fin A.rank) (Fin A.rank) ℂ)
      (V : Matrix (Fin L) (Fin A.rank) ℂ),
      IsThinSVD A U Sigma V ∧
      ∃ d : Fin A.rank → ℝ, (∀ k, 0 < d k) ∧ Antitone d ∧
        Sigma = Matrix.diagonal fun k ↦ (d k : ℂ) := by
  let T := A.toEuclideanLin
  have hfinL : Module.finrank ℂ (EuclideanSpace ℂ (Fin L)) = L := finrank_euclideanSpace_fin
  have hrank : A.rank = Module.finrank ℂ (LinearMap.range T) :=
    A.rank_eq_finrank_range_toEuclideanLin
  have hrank_le : A.rank ≤ L := by simpa using A.rank_le_card_width
  let idxL : Fin A.rank ↪ Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin L))) :=
    ⟨fun k ↦ ⟨k.1, lt_of_lt_of_le k.2 (hrank_le.trans hfinL.symm.le)⟩,
      fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  let d : Fin A.rank → ℝ := fun k ↦ T.singularValues k.1
  have hd_pos : ∀ k : Fin A.rank, 0 < d k := fun k ↦
    (T.singularValues_pos_iff_lt_finrank_range (n := k.1)).mpr (hrank ▸ k.2)
  have hd_anti : Antitone d := fun a b hab ↦ T.singularValues_antitone hab
  let U : Matrix (Fin M) (Fin A.rank) ℂ :=
    Matrix.of fun i k ↦ T.leftSingularVector (idxL k) i
  let V : Matrix (Fin L) (Fin A.rank) ℂ :=
    Matrix.of fun j k ↦ T.rightSingularBasis (idxL k) j
  let Sigma : Matrix (Fin A.rank) (Fin A.rank) ℂ := Matrix.diagonal fun k ↦ (d k : ℂ)
  have hU : (U)ᴴ * U = 1 := by
    ext a b
    have hinner := T.inner_leftSingularVector (idxL a) (idxL b)
    have hne : T.singularValues (idxL a) ≠ 0 := (hd_pos a).ne'
    simp only [PiLp.inner_apply, RCLike.inner_apply', ← Complex.star_def] at hinner
    simp only [U, Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply]
    rw [hinner]
    simp [idxL.injective.eq_iff, hne]
  have hV : (V)ᴴ * V = 1 := by
    ext a b
    have hinner := (orthonormal_iff_ite.mp T.rightSingularBasis.orthonormal) (idxL a) (idxL b)
    simp only [PiLp.inner_apply, RCLike.inner_apply', ← Complex.star_def] at hinner
    simp only [V, Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply]
    simp only [hinner, idxL.injective.eq_iff]
  have hSigmaH : Sigma.IsHermitian := by
    rw [isHermitian_diagonal_iff]
    intro k
    simp [IsSelfAdjoint]
  have hSigmaUnit : IsUnit Sigma := by
    rw [Matrix.isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro k _
    exact Complex.ofReal_ne_zero.mpr (hd_pos k).ne'
  have hsvd : A = U * Sigma * (V)ᴴ := by
    ext i j
    let ej : EuclideanSpace ℂ (Fin L) := EuclideanSpace.single j (1 : ℂ)
    have hTej : T ej i = A i j := by
      simp [T, ej, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hsum := congrArg (fun v : EuclideanSpace ℂ (Fin M) ↦ v i)
      (T.apply_eq_sum_singularValues_smul ej)
    rw [hTej] at hsum
    have hsub :
        (∑ m : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin L))),
          ((T.singularValues m : ℝ) : ℂ) • ⟪T.rightSingularBasis m, ej⟫_ℂ •
            T.leftSingularVector m) i =
        ∑ k : Fin A.rank, (d k : ℂ) * star (V j k) * U i k := by
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map idxL))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hinner_ej : ⟪T.rightSingularBasis (idxL k), ej⟫_ℂ = star (V j k) := by
          simp [ej, EuclideanSpace.inner_single_right, V]
        rw [hinner_ej]
        change (d k : ℂ) * (star (V j k) * U i k) = (d k : ℂ) * star (V j k) * U i k
        ring
      · intro m _ hm
        have hnotlt : ¬ (m : ℕ) < A.rank := by
          intro hlt
          exact hm (Finset.mem_map.mpr
            ⟨⟨m, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        have hzero : T.singularValues m = 0 := by
          by_contra hne
          have hpos : 0 < T.singularValues m :=
            lt_of_le_of_ne (T.singularValues_nonneg m) (Ne.symm hne)
          have hlt := (T.singularValues_pos_iff_lt_finrank_range (n := m)).mp hpos
          exact hnotlt (hrank ▸ hlt)
        simp [hzero]
    rw [hsum.trans hsub]
    simp only [U, V, Sigma, Matrix.mul_apply, diagonal_apply, conjTranspose_apply, of_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  exact ⟨U, Sigma, V, ⟨hsvd, hU, hV, hSigmaH, hSigmaUnit⟩, d, hd_pos, hd_anti, rfl⟩

end ThinSvd

/-! ### 1. SVD-Based Dynamic Mode Decomposition (Section 2.1) -/

section SvdDmd

/-- The reduced `R × R` DMD operator `K = Uᴴ * Y * V * Σ⁺` formed from the rank-`R` truncated SVD
factors `U : Matrix (Fin N) (Fin R) ℂ`, `Σ : Matrix (Fin R) (Fin R) ℂ`,
`V : Matrix (Fin M) (Fin R) ℂ` of `X` and the shifted snapshot matrix
`Y : Matrix (Fin N) (Fin M) ℂ`. -/
@[expose]
noncomputable def svdDmdOperator {N M R : ℕ}
    (U : Matrix (Fin N) (Fin R) ℂ) (Y : Matrix (Fin N) (Fin M) ℂ)
    (V : Matrix (Fin M) (Fin R) ℂ) (Sigma : Matrix (Fin R) (Fin R) ℂ) :
    Matrix (Fin R) (Fin R) ℂ :=
  (U)ᴴ * Y * V * Sigma.pinv

/-- Definitional expansion of `svdDmdOperator`. -/
theorem svdDmdOperator_def {N M R : ℕ}
    (U : Matrix (Fin N) (Fin R) ℂ) (Y : Matrix (Fin N) (Fin M) ℂ)
    (V : Matrix (Fin M) (Fin R) ℂ) (Sigma : Matrix (Fin R) (Fin R) ℂ) :
    svdDmdOperator U Y V Sigma = (U)ᴴ * Y * V * Sigma.pinv := rfl

/-- The DMD mode `ξ = U *ᵥ w : Fin N → ℂ` associated with a right eigenvector `w : Fin R → ℂ` of
the reduced operator `K`. -/
@[expose]
def svdDmdMode {N R : ℕ} (U : Matrix (Fin N) (Fin R) ℂ) (w : Fin R → ℂ) : Fin N → ℂ :=
  U *ᵥ w

/-- Definitional expansion of `svdDmdMode`. -/
theorem svdDmdMode_def {N R : ℕ} (U : Matrix (Fin N) (Fin R) ℂ) (w : Fin R → ℂ) :
    svdDmdMode U w = U *ᵥ w := rfl

/-- Entrywise evaluation of `svdDmdMode`. -/
@[simp, grind =]
theorem svdDmdMode_apply {N R : ℕ} (U : Matrix (Fin N) (Fin R) ℂ) (w : Fin R → ℂ) (i : Fin N) :
    svdDmdMode U w i = (U *ᵥ w) i := rfl

private lemma sum_three_comm {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) :
    (∑ i : α, ∑ j : β, ∑ k : γ, f i j k) = ∑ j : β, ∑ k : γ, ∑ i : α, f i j k := by
  rw [Finset.sum_comm (f := fun i j ↦ ∑ k : γ, f i j k)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact Finset.sum_comm (f := fun i k ↦ f i j k)

/-- The Euclidean `ℓ²`-norm of a DMD mode `ξ = U *ᵥ w` equals `‖w‖₂` whenever `U` has
orthonormal columns (`Uᴴ * U = 1`). -/
theorem svdDmdMode_norm_eq {N R : ℕ} {U : Matrix (Fin N) (Fin R) ℂ}
    (hU : (U)ᴴ * U = 1) (w : Fin R → ℂ) :
    ‖WithLp.toLp 2 (svdDmdMode U w)‖ = ‖WithLp.toLp 2 w‖ := by
  have hsq : ‖WithLp.toLp 2 (svdDmdMode U w)‖ ^ 2 = ‖WithLp.toLp 2 w‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, ← Complex.normSq_eq_norm_sq]
    have hsum :
        ∑ i : Fin N, Complex.normSq (∑ j : Fin R, U i j * w j) =
          ∑ j : Fin R, Complex.normSq (w j) := by
      apply Complex.ofReal_injective
      push_cast
      have hrewrite :
          (∑ i : Fin N, ((Complex.normSq (∑ j : Fin R, U i j * w j) : ℝ) : ℂ)) =
            ∑ i : Fin N,
              (∑ j : Fin R, starRingEnd ℂ (U i j) * starRingEnd ℂ (w j)) *
                ∑ k : Fin R, U i k * w k :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Complex.normSq_eq_conj_mul_self, map_sum]
          exact congrArg (· * ∑ k : Fin R, U i k * w k)
            (Finset.sum_congr rfl fun j _ ↦ map_mul _ _ _)
      rw [hrewrite]
      calc
        ∑ i : Fin N,
            (∑ j : Fin R, starRingEnd ℂ (U i j) * starRingEnd ℂ (w j)) *
              ∑ k : Fin R, U i k * w k
            = ∑ i : Fin N, ∑ j : Fin R, ∑ k : Fin R,
                (starRingEnd ℂ (U i j) * starRingEnd ℂ (w j)) * (U i k * w k) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
        _ = ∑ j : Fin R, ∑ k : Fin R, ∑ i : Fin N,
              (starRingEnd ℂ (U i j) * starRingEnd ℂ (w j)) * (U i k * w k) :=
              sum_three_comm _
        _ = ∑ j : Fin R, ∑ k : Fin R,
              starRingEnd ℂ (w j) * (∑ i : Fin N, starRingEnd ℂ (U i j) * U i k) * w k := by
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
        _ = ∑ j : Fin R, ∑ k : Fin R,
              starRingEnd ℂ (w j) * (1 : Matrix (Fin R) (Fin R) ℂ) j k * w k := by
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
              have hjk : ((U)ᴴ * U) j k = (1 : Matrix (Fin R) (Fin R) ℂ) j k :=
                congr_fun (congr_fun hU j) k
              simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def] at hjk
              rw [hjk]
        _ = ∑ j : Fin R, ((Complex.normSq (w j) : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Complex.normSq_eq_conj_mul_self]
              simp [Matrix.one_apply]
    simpa [svdDmdMode_apply, mulVec, dotProduct] using hsum
  nlinarith [norm_nonneg (WithLp.toLp (p := 2) (svdDmdMode U w)),
    norm_nonneg (WithLp.toLp (p := 2) w)]

/-- The data-driven DMD residual `r = ‖Y * V * Σ⁺ *ᵥ w - λ • ξ‖₂` for a candidate Ritz pair
`(λ, w)` with DMD mode `ξ = U *ᵥ w`. -/
@[expose]
noncomputable def svdDmdResidual {N M R : ℕ}
    (U : Matrix (Fin N) (Fin R) ℂ) (Y : Matrix (Fin N) (Fin M) ℂ)
    (V : Matrix (Fin M) (Fin R) ℂ) (Sigma : Matrix (Fin R) (Fin R) ℂ)
    (w : Fin R → ℂ) (lam : ℂ) : ℝ :=
  ‖WithLp.toLp 2 ((Y * V * Sigma.pinv) *ᵥ w - lam • svdDmdMode U w)‖

/-- Definitional expansion of `svdDmdResidual`. -/
theorem svdDmdResidual_def {N M R : ℕ}
    (U : Matrix (Fin N) (Fin R) ℂ) (Y : Matrix (Fin N) (Fin M) ℂ)
    (V : Matrix (Fin M) (Fin R) ℂ) (Sigma : Matrix (Fin R) (Fin R) ℂ)
    (w : Fin R → ℂ) (lam : ℂ) :
    svdDmdResidual U Y V Sigma w lam =
      ‖WithLp.toLp 2 ((Y * V * Sigma.pinv) *ᵥ w - lam • svdDmdMode U w)‖ := rfl

/-- Decomposition of the SVD-based DMD residual into the reduced eigenvalue residual
`U *ᵥ (K *ᵥ w - λ • w)` and the orthogonal complement residual
`(1 - U * Uᴴ) *ᵥ (Y * V * Σ⁺ *ᵥ w)`. -/
theorem svdDmdResidual_eq_norm_sub {N M R : ℕ}
    (U : Matrix (Fin N) (Fin R) ℂ) (Y : Matrix (Fin N) (Fin M) ℂ)
    (V : Matrix (Fin M) (Fin R) ℂ) (Sigma : Matrix (Fin R) (Fin R) ℂ)
    (w : Fin R → ℂ) (lam : ℂ) :
    svdDmdResidual U Y V Sigma w lam =
      ‖WithLp.toLp 2 (U *ᵥ (svdDmdOperator U Y V Sigma *ᵥ w - lam • w) +
        (1 - U * (U)ᴴ) *ᵥ ((Y * V * Sigma.pinv) *ᵥ w))‖ := by
  rw [svdDmdResidual_def]
  congr 2
  rw [svdDmdOperator_def, svdDmdMode_def, mulVec_sub, mulVec_smul, sub_mulVec, one_mulVec]
  simp only [← mulVec_mulVec, Matrix.mul_assoc]
  abel

/-- When `(λ, w)` is an exact right eigenpair of the reduced operator `K = Uᴴ * Y * V * Σ⁺`,
the data-driven DMD residual simplifies to the orthogonal projection error
`‖(1 - U * Uᴴ) *ᵥ (Y * V * Σ⁺ *ᵥ w)‖₂`. -/
theorem svdDmdResidual_of_rightEig {N M R : ℕ}
    (U : Matrix (Fin N) (Fin R) ℂ) (Y : Matrix (Fin N) (Fin M) ℂ)
    (V : Matrix (Fin M) (Fin R) ℂ) (Sigma : Matrix (Fin R) (Fin R) ℂ)
    {w : Fin R → ℂ} {lam : ℂ} (heig : svdDmdOperator U Y V Sigma *ᵥ w = lam • w) :
    svdDmdResidual U Y V Sigma w lam =
      ‖WithLp.toLp 2 ((1 - U * (U)ᴴ) *ᵥ ((Y * V * Sigma.pinv) *ᵥ w))‖ := by
  rw [svdDmdResidual_eq_norm_sub, heig, sub_self, mulVec_zero, zero_add]

/-- If `(λ, w)` is an exact right eigenpair of `K` and `Y * V * Σ⁺ *ᵥ w` lies in the column
space of `U` (e.g. `Y * V * Σ⁺ *ᵥ w = U *ᵥ c`), then the data-driven residual vanishes. -/
theorem svdDmdResidual_eq_zero_of_mem_range {N M R : ℕ}
    {U : Matrix (Fin N) (Fin R) ℂ} (hU : (U)ᴴ * U = 1) (Y : Matrix (Fin N) (Fin M) ℂ)
    (V : Matrix (Fin M) (Fin R) ℂ) (Sigma : Matrix (Fin R) (Fin R) ℂ)
    {w : Fin R → ℂ} {lam : ℂ} (heig : svdDmdOperator U Y V Sigma *ᵥ w = lam • w)
    {c : Fin R → ℂ} (hrange : (Y * V * Sigma.pinv) *ᵥ w = U *ᵥ c) :
    svdDmdResidual U Y V Sigma w lam = 0 := by
  rw [svdDmdResidual_of_rightEig U Y V Sigma heig, hrange, sub_mulVec, one_mulVec,
    mulVec_mulVec c (U * (U)ᴴ) U, Matrix.mul_assoc U (U)ᴴ U, hU, Matrix.mul_one, sub_self]
  simp

end SvdDmd

/-! ### 2. Extended Dynamic Mode Decomposition (Section 2.2) -/

section Edmd

/-- The `L × L` finite-dimensional Koopman approximation `K = Ψ_X⁺ * Ψ_Y` in EDMD. -/
@[expose]
noncomputable def edmdOperator {M L : ℕ}
    (PsiX PsiY : Matrix (Fin M) (Fin L) ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  PsiX.pinv * PsiY

/-- Definitional expansion of `edmdOperator`. -/
theorem edmdOperator_def {M L : ℕ} (PsiX PsiY : Matrix (Fin M) (Fin L) ℂ) :
    edmdOperator PsiX PsiY = PsiX.pinv * PsiY := rfl

/-- The EDMD mode `ξ_i = (X * U * Σ⁺ * Vᴴ) *ᵥ w_i : Fin N → ℂ` computed from a left eigenvector
`w_i : Fin L → ℂ` of `K` and the thin SVD factors `Ψ_X = U * Σ * Vᴴ`. -/
@[expose]
noncomputable def edmdMode {N M L R : ℕ}
    (X : Matrix (Fin N) (Fin M) ℂ) (U : Matrix (Fin M) (Fin R) ℂ)
    (Sigma : Matrix (Fin R) (Fin R) ℂ) (V : Matrix (Fin L) (Fin R) ℂ)
    (w : Fin L → ℂ) : Fin N → ℂ :=
  (X * U * Sigma.pinv * (V)ᴴ) *ᵥ w

/-- Definitional expansion of `edmdMode`. -/
theorem edmdMode_def {N M L R : ℕ}
    (X : Matrix (Fin N) (Fin M) ℂ) (U : Matrix (Fin M) (Fin R) ℂ)
    (Sigma : Matrix (Fin R) (Fin R) ℂ) (V : Matrix (Fin L) (Fin R) ℂ)
    (w : Fin L → ℂ) :
    edmdMode X U Sigma V w = (X * U * Sigma.pinv * (V)ᴴ) *ᵥ w := rfl

/-- When `Ψ_X = U * Σ * Vᴴ` is a thin SVD (`Uᴴ * U = 1`, `Vᴴ * V = 1`, `Sigma` Hermitian and
invertible), `(Ψ_X⁺)ᴴ = U * Σ⁺ * Vᴴ`, so `edmdMode` simplifies to `(X * Ψ_X⁺ᴴ) *ᵥ w`. -/
theorem edmdMode_eq_mul_pinv_conjTranspose_mulVec {N M L R : ℕ}
    (X : Matrix (Fin N) (Fin M) ℂ) {PsiX : Matrix (Fin M) (Fin L) ℂ}
    {U : Matrix (Fin M) (Fin R) ℂ} {Sigma : Matrix (Fin R) (Fin R) ℂ}
    {V : Matrix (Fin L) (Fin R) ℂ}
    (hsvd : PsiX = U * Sigma * (V)ᴴ) (hU : (U)ᴴ * U = 1) (hV : (V)ᴴ * V = 1)
    (hSigmaH : Sigma.IsHermitian) (hSigma : IsUnit Sigma) (w : Fin L → ℂ) :
    edmdMode X U Sigma V w = (X * PsiX.pinvᴴ) *ᵥ w := by
  have hpinv : PsiX.pinv = V * Sigma.pinv * (U)ᴴ := thinSvd_pinv hsvd hU hV hSigma
  have hpinvH : PsiX.pinvᴴ = U * Sigma.pinv * (V)ᴴ := by
    calc
      PsiX.pinvᴴ = (V * Sigma.pinv * (U)ᴴ)ᴴ := congrArg conjTranspose hpinv
      _ = U * Sigma.pinvᴴ * (V)ᴴ := by simp [conjTranspose_mul, Matrix.mul_assoc]
      _ = U * Sigma.pinv * (V)ᴴ := by rw [← pinv_conjTranspose, hSigmaH.eq]
  rw [edmdMode_def, hpinvH, Matrix.mul_assoc X U, Matrix.mul_assoc X (U * Sigma.pinv)]

/-- Bundled version of `edmdMode_eq_mul_pinv_conjTranspose_mulVec` taking `IsThinSVD`. -/
theorem edmdMode_eq_mul_pinv_conjTranspose_mulVec_of_isThinSVD {N M L R : ℕ}
    (X : Matrix (Fin N) (Fin M) ℂ) {PsiX : Matrix (Fin M) (Fin L) ℂ}
    {U : Matrix (Fin M) (Fin R) ℂ} {Sigma : Matrix (Fin R) (Fin R) ℂ}
    {V : Matrix (Fin L) (Fin R) ℂ}
    (h : IsThinSVD PsiX U Sigma V) (w : Fin L → ℂ) :
    edmdMode X U Sigma V w = (X * PsiX.pinvᴴ) *ᵥ w :=
  edmdMode_eq_mul_pinv_conjTranspose_mulVec X h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 w

/-- The Koopman eigenfunction `φ_i(z) = Ψ(z) · η_i : ℂ` associated with a right eigenvector
`η_i : Fin L → ℂ` of `K`. -/
@[expose]
def edmdEigenfunction {N L : ℕ}
    (Psi : (Fin N → ℂ) → Fin L → ℂ) (eta : Fin L → ℂ) (z : Fin N → ℂ) : ℂ :=
  dotProduct (Psi z) eta

/-- Definitional expansion of `edmdEigenfunction`. -/
theorem edmdEigenfunction_def {N L : ℕ}
    (Psi : (Fin N → ℂ) → Fin L → ℂ) (eta : Fin L → ℂ) (z : Fin N → ℂ) :
    edmdEigenfunction Psi eta z = dotProduct (Psi z) eta := rfl

/-- The vector `φ_i(X) = Ψ_X *ᵥ η_i : Fin M → ℂ` of Koopman eigenfunction evaluations on the
snapshot columns of `X`. -/
@[expose]
def edmdEigenfunctionVec {M L : ℕ}
    (PsiX : Matrix (Fin M) (Fin L) ℂ) (eta : Fin L → ℂ) : Fin M → ℂ :=
  PsiX *ᵥ eta

/-- Definitional expansion of `edmdEigenfunctionVec`. -/
theorem edmdEigenfunctionVec_def {M L : ℕ}
    (PsiX : Matrix (Fin M) (Fin L) ℂ) (eta : Fin L → ℂ) :
    edmdEigenfunctionVec PsiX eta = PsiX *ᵥ eta := rfl

/-- Entrywise agreement between `edmdEigenfunctionVec` and `edmdEigenfunction` evaluated at each
snapshot column `X.col m`. -/
@[simp, grind =]
theorem edmdEigenfunctionVec_apply {N M L : ℕ}
    (Psi : (Fin N → ℂ) → Fin L → ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    (eta : Fin L → ℂ) (m : Fin M) :
    edmdEigenfunctionVec (observableSnapshotMatrix Psi X) eta m =
      edmdEigenfunction Psi eta (X.col m) := rfl

/-- Snapshot reconstruction `X̂ = ∑ i, ξ_i ⊗ φ_i(X)` from modes `ξ_i` and evaluated
eigenfunctions `φ_i(X)`. -/
@[expose]
def edmdReconstruction {N M KIdx : ℕ}
    (xi : Fin KIdx → Fin N → ℂ) (phiX : Fin KIdx → Fin M → ℂ) :
    Matrix (Fin N) (Fin M) ℂ :=
  ∑ i : Fin KIdx, Matrix.vecMulVec (xi i) (phiX i)

/-- Definitional expansion of `edmdReconstruction`. -/
theorem edmdReconstruction_def {N M KIdx : ℕ}
    (xi : Fin KIdx → Fin N → ℂ) (phiX : Fin KIdx → Fin M → ℂ) :
    edmdReconstruction xi phiX = ∑ i : Fin KIdx, Matrix.vecMulVec (xi i) (phiX i) := rfl

private lemma matrix_mul_eq_one_symm {R : ℕ} {A B : Matrix (Fin R) (Fin R) ℂ}
    (h : A * B = 1) : B * A = 1 := by
  let _ : Invertible B := invertibleOfLeftInverse B A h
  have hA : A = ⅟B := by
    calc
      A = A * (B * ⅟B) := by rw [mul_invOf_self, Matrix.mul_one]
      _ = (A * B) * ⅟B := by simp only [Matrix.mul_assoc]
      _ = ⅟B := by rw [h, Matrix.one_mul]
  rw [hA, mul_invOf_self]

private lemma transpose_vecMulVec {m n : ℕ} (u : Fin m → ℂ) (v : Fin n → ℂ) :
    (Matrix.vecMulVec u v)ᵀ = Matrix.vecMulVec v u := by
  ext i j
  simp [vecMulVec_apply, mul_comm]

private lemma mul_conjTranspose_eq_sum_vecMulVec {R : ℕ}
    (A B : Matrix (Fin R) (Fin R) ℂ) :
    A * (B)ᴴ = ∑ i : Fin R, Matrix.vecMulVec (A.col i) (star (B.col i)) := by
  ext a b
  simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]

private lemma mul_transpose_eq_sum_vecMulVec {R : ℕ}
    (A B : Matrix (Fin R) (Fin R) ℂ) :
    A * Bᵀ = ∑ i : Fin R, Matrix.vecMulVec (A.col i) (B.col i) := by
  ext a b
  simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]

/-- **Biorthogonality outer-product equivalence (`paper.tex:76, 133`)**:
For square `R × R` matrices `W, V` whose columns `w_i = W.col i` and `η_i = V.col i` satisfy
`(W)ᴴ * V = 1` (`w_i^* η_j = δ_{ij}`), `(W)ᴴ` is the two-sided inverse of `V` (`V * (W)ᴴ = 1`),
and the outer-product resolutions of the identity `∑ i, η_i ⊗ star w_i = 1`,
`∑ i, star w_i ⊗ η_i = 1`, and `∑ i, w_i ⊗ star η_i = 1` all hold. -/
theorem biorthogonal_outer_product_eq_one {R : ℕ}
    (W V : Matrix (Fin R) (Fin R) ℂ) (hbiorth : (W)ᴴ * V = 1) :
    V * (W)ᴴ = 1 ∧
      (∑ i : Fin R, Matrix.vecMulVec (V.col i) (star (W.col i))) = 1 ∧
      (∑ i : Fin R, Matrix.vecMulVec (star (W.col i)) (V.col i)) = 1 ∧
      (∑ i : Fin R, Matrix.vecMulVec (W.col i) (star (V.col i))) = 1 := by
  have hVW : V * (W)ᴴ = 1 := matrix_mul_eq_one_symm hbiorth
  have hsum1 : (∑ i : Fin R, Matrix.vecMulVec (V.col i) (star (W.col i))) = 1 := by
    rw [← mul_conjTranspose_eq_sum_vecMulVec, hVW]
  have hsum2 : (∑ i : Fin R, Matrix.vecMulVec (star (W.col i)) (V.col i)) = 1 := by
    have ht := congrArg Matrix.transpose hsum1
    simpa [Matrix.transpose_sum, transpose_vecMulVec] using ht
  have hVHW : (V)ᴴ * W = 1 := by
    have hh := congrArg Matrix.conjTranspose hbiorth
    simpa [conjTranspose_mul] using hh
  have hWVH : W * (V)ᴴ = 1 := matrix_mul_eq_one_symm hVHW
  have hsum3 : (∑ i : Fin R, Matrix.vecMulVec (W.col i) (star (V.col i))) = 1 := by
    rw [← mul_conjTranspose_eq_sum_vecMulVec, hWVH]
  exact ⟨hVW, hsum1, hsum2, hsum3⟩

/-- **Transpose biorthogonality outer-product equivalence (`paper.tex:76, 82`)**:
For square `R × R` matrices `W, V` satisfying `Wᵀ * V = 1`, we have `V * Wᵀ = 1` and
`∑ i, W.col i ⊗ V.col i = 1`. -/
theorem transpose_biorthogonal_outer_product_eq_one {R : ℕ}
    (W V : Matrix (Fin R) (Fin R) ℂ) (hbiorth : Wᵀ * V = 1) :
    V * Wᵀ = 1 ∧
      (∑ i : Fin R, Matrix.vecMulVec (W.col i) (V.col i)) = 1 := by
  have hVW : V * Wᵀ = 1 := matrix_mul_eq_one_symm hbiorth
  have hVTW : Vᵀ * W = 1 := by
    have ht := congrArg Matrix.transpose hbiorth
    simpa [transpose_mul] using ht
  have hWVT : W * Vᵀ = 1 := matrix_mul_eq_one_symm hVTW
  exact ⟨hVW, by rw [← mul_transpose_eq_sum_vecMulVec, hWVT]⟩

/-- Snapshot reconstruction `X̂ = ∑ i, ξ_i ⊗ φ_i(X)` equals
`X * Ψ_X⁺ᴴ * Ψ_Xᵀ` whenever `ξ_i = (X * Ψ_X⁺ᴴ) *ᵥ w_i`, `φ_i(X) = Ψ_X *ᵥ η_i`, and
`∑ i, w_i ⊗ η_i = 1`. -/
theorem edmdReconstruction_eq_mul_pinv_mul_transpose {N M L : ℕ}
    (X : Matrix (Fin N) (Fin M) ℂ) (PsiX : Matrix (Fin M) (Fin L) ℂ)
    (w eta : Fin L → Fin L → ℂ)
    (hbiorth : (∑ i : Fin L, Matrix.vecMulVec (w i) (eta i)) = 1) :
    edmdReconstruction (fun i ↦ (X * PsiX.pinvᴴ) *ᵥ w i)
      (fun i ↦ edmdEigenfunctionVec PsiX (eta i)) =
      X * PsiX.pinvᴴ * PsiXᵀ := by
  ext n m
  simp only [edmdReconstruction_def, edmdEigenfunctionVec_def, Matrix.sum_apply, vecMulVec_apply,
    mulVec, dotProduct]
  have hentry :
      (∑ i : Fin L, (∑ k : Fin L, (X * PsiX.pinvᴴ) n k * w i k) *
        ∑ l : Fin L, PsiX m l * eta i l) =
      ∑ k : Fin L, ∑ l : Fin L,
        (X * PsiX.pinvᴴ) n k * (∑ i : Fin L, w i k * eta i l) * PsiX m l := by
    calc
      (∑ i : Fin L, (∑ k : Fin L, (X * PsiX.pinvᴴ) n k * w i k) *
          ∑ l : Fin L, PsiX m l * eta i l)
          = ∑ i : Fin L, ∑ k : Fin L, ∑ l : Fin L,
              ((X * PsiX.pinvᴴ) n k * w i k) * (PsiX m l * eta i l) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
      _ = ∑ k : Fin L, ∑ l : Fin L, ∑ i : Fin L,
            ((X * PsiX.pinvᴴ) n k * w i k) * (PsiX m l * eta i l) :=
            sum_three_comm _
      _ = ∑ k : Fin L, ∑ l : Fin L,
            (X * PsiX.pinvᴴ) n k * (∑ i : Fin L, w i k * eta i l) * PsiX m l := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
  rw [hentry]
  have hsum :
      (∑ k : Fin L, ∑ l : Fin L,
        (X * PsiX.pinvᴴ) n k * (∑ i : Fin L, w i k * eta i l) * PsiX m l) =
      ∑ k : Fin L, (X * PsiX.pinvᴴ) n k * PsiX m k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrow :
        (∑ l : Fin L, (X * PsiX.pinvᴴ) n k * (∑ i : Fin L, w i k * eta i l) * PsiX m l) =
        ∑ l : Fin L, (X * PsiX.pinvᴴ) n k * (1 : Matrix (Fin L) (Fin L) ℂ) k l * PsiX m l := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hkl : (∑ i : Fin L, Matrix.vecMulVec (w i) (eta i)) k l =
          (1 : Matrix (Fin L) (Fin L) ℂ) k l := congr_fun (congr_fun hbiorth k) l
      simp only [Matrix.sum_apply, vecMulVec_apply] at hkl
      rw [hkl]
    rw [hrow]
    simp [Matrix.one_apply]
  rw [hsum, Matrix.mul_apply]
  rfl

/-- Conjugate-transpose snapshot reconstruction `∑ i, ξ_i ⊗ star (φ_i(X))` equals
`X * Ψ_X⁺ᴴ * Ψ_Xᴴ` whenever `ξ_i = (X * Ψ_X⁺ᴴ) *ᵥ w_i`, `φ_i(X) = Ψ_X *ᵥ η_i`, and
`∑ i, w_i ⊗ star (η_i) = 1`. -/
theorem edmdReconstruction_conjTranspose_eq_mul_pinv_mul_conjTranspose {N M L : ℕ}
    (X : Matrix (Fin N) (Fin M) ℂ) (PsiX : Matrix (Fin M) (Fin L) ℂ)
    (w eta : Fin L → Fin L → ℂ)
    (hbiorth : (∑ i : Fin L, Matrix.vecMulVec (w i) (star (eta i))) = 1) :
    edmdReconstruction (fun i ↦ (X * PsiX.pinvᴴ) *ᵥ w i)
      (fun i ↦ star (edmdEigenfunctionVec PsiX (eta i))) =
      X * PsiX.pinvᴴ * (PsiX)ᴴ := by
  ext n m
  simp only [edmdReconstruction_def, edmdEigenfunctionVec_def, Matrix.sum_apply, vecMulVec_apply,
    mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
  have hentry :
      (∑ i : Fin L, (∑ k : Fin L, (X * PsiX.pinvᴴ) n k * w i k) *
        ∑ l : Fin L, star (PsiX m l) * star (eta i l)) =
      ∑ k : Fin L, ∑ l : Fin L,
        (X * PsiX.pinvᴴ) n k * (∑ i : Fin L, w i k * star (eta i l)) * star (PsiX m l) := by
    calc
      (∑ i : Fin L, (∑ k : Fin L, (X * PsiX.pinvᴴ) n k * w i k) *
          ∑ l : Fin L, star (PsiX m l) * star (eta i l))
          = ∑ i : Fin L, ∑ k : Fin L, ∑ l : Fin L,
              ((X * PsiX.pinvᴴ) n k * w i k) * (star (PsiX m l) * star (eta i l)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
      _ = ∑ k : Fin L, ∑ l : Fin L, ∑ i : Fin L,
            ((X * PsiX.pinvᴴ) n k * w i k) * (star (PsiX m l) * star (eta i l)) :=
            sum_three_comm _
      _ = ∑ k : Fin L, ∑ l : Fin L,
            (X * PsiX.pinvᴴ) n k * (∑ i : Fin L, w i k * star (eta i l)) * star (PsiX m l) := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
  rw [hentry]
  have hsum :
      (∑ k : Fin L, ∑ l : Fin L,
        (X * PsiX.pinvᴴ) n k * (∑ i : Fin L, w i k * star (eta i l)) * star (PsiX m l)) =
      ∑ k : Fin L, (X * PsiX.pinvᴴ) n k * star (PsiX m k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrow :
        (∑ l : Fin L, (X * PsiX.pinvᴴ) n k * (∑ i : Fin L, w i k * star (eta i l)) *
          star (PsiX m l)) =
        ∑ l : Fin L, (X * PsiX.pinvᴴ) n k * (1 : Matrix (Fin L) (Fin L) ℂ) k l *
          star (PsiX m l) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hkl : (∑ i : Fin L, Matrix.vecMulVec (w i) (star (eta i))) k l =
          (1 : Matrix (Fin L) (Fin L) ℂ) k l := congr_fun (congr_fun hbiorth k) l
      simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply] at hkl
      rw [hkl]
    rw [hrow]
    simp [Matrix.one_apply]
  rw [hsum, Matrix.mul_apply]
  rfl

/-- **Exact EDMD snapshot reconstruction under dictionary completeness (`paper.tex:82, 288`)**:
When the state coordinates lie in the span of the dictionary observables (`X = C * (PsiX)ᴴ`),
`X * PsiX.pinvᴴ * (PsiX)ᴴ = X`. -/
theorem edmdReconstruction_eq_self {N M L : ℕ}
    (X : Matrix (Fin N) (Fin M) ℂ) (PsiX : Matrix (Fin M) (Fin L) ℂ)
    (C : Matrix (Fin N) (Fin L) ℂ) (hspan : X = C * (PsiX)ᴴ) :
    X * PsiX.pinvᴴ * (PsiX)ᴴ = X := by
  rw [hspan]
  calc
    C * (PsiX)ᴴ * PsiX.pinvᴴ * (PsiX)ᴴ
        = C * (PsiX * PsiX.pinv * PsiX)ᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = C * (PsiX)ᴴ := by rw [Matrix.mul_pinv_mul_self]

/-- Full-row-rank specialization of `edmdReconstruction_eq_self`: when `PsiX * PsiX.pinv = 1`,
`X * PsiX.pinvᴴ * (PsiX)ᴴ = X`. -/
theorem edmdReconstruction_eq_self_of_mul_pinv {N M L : ℕ}
    (X : Matrix (Fin N) (Fin M) ℂ) (PsiX : Matrix (Fin M) (Fin L) ℂ)
    (hfull : PsiX * PsiX.pinv = 1) :
    X * PsiX.pinvᴴ * (PsiX)ᴴ = X := by
  have hH : PsiX.pinvᴴ * (PsiX)ᴴ = 1 := by
    rw [← conjTranspose_mul, hfull, conjTranspose_one]
  rw [Matrix.mul_assoc, hH, Matrix.mul_one]

/-- Real/transpose specialization of `edmdReconstruction_eq_self`: when `(PsiX)ᴴ = PsiXᵀ` and
`X = C * PsiXᵀ`, `X * PsiX.pinvᴴ * PsiXᵀ = X`. -/
theorem edmdReconstruction_transpose_eq_self {N M L : ℕ}
    (X : Matrix (Fin N) (Fin M) ℂ) (PsiX : Matrix (Fin M) (Fin L) ℂ)
    (C : Matrix (Fin N) (Fin L) ℂ) (hreal : (PsiX)ᴴ = PsiXᵀ)
    (hspan : X = C * PsiXᵀ) :
    X * PsiX.pinvᴴ * PsiXᵀ = X := by
  rw [← hreal] at hspan ⊢
  exact edmdReconstruction_eq_self X PsiX C hspan

/-- End-to-end conjugate-transpose EDMD snapshot reconstruction (`paper.tex:76, 288`):
for biorthogonal eigenbases `(W)ᴴ * V = 1` and dictionary-complete states `X = C * (PsiX)ᴴ`,
`edmdReconstruction` recovers `X` identically. -/
theorem edmdReconstruction_conjTranspose_eq_self {N M L : ℕ}
    (X : Matrix (Fin N) (Fin M) ℂ) (PsiX : Matrix (Fin M) (Fin L) ℂ)
    (C : Matrix (Fin N) (Fin L) ℂ) (W V : Matrix (Fin L) (Fin L) ℂ)
    (hbiorth : (W)ᴴ * V = 1) (hspan : X = C * (PsiX)ᴴ) :
    edmdReconstruction (fun i ↦ (X * PsiX.pinvᴴ) *ᵥ W.col i)
      (fun i ↦ star (edmdEigenfunctionVec PsiX (V.col i))) = X := by
  rw [edmdReconstruction_conjTranspose_eq_mul_pinv_mul_conjTranspose X PsiX
    W.col V.col (biorthogonal_outer_product_eq_one W V hbiorth).2.2.2]
  exact edmdReconstruction_eq_self X PsiX C hspan

/-- End-to-end transpose EDMD snapshot reconstruction (`\label{eq:reconstruction}`, `paper.tex:82`):
for transpose-biorthogonal eigenbases `Wᵀ * V = 1` and real-dictionary-complete states
`(PsiX)ᴴ = PsiXᵀ` with `X = C * PsiXᵀ`, `edmdReconstruction` recovers `X` identically. -/
theorem edmdReconstruction_transpose_eq_self_of_biorth {N M L : ℕ}
    (X : Matrix (Fin N) (Fin M) ℂ) (PsiX : Matrix (Fin M) (Fin L) ℂ)
    (C : Matrix (Fin N) (Fin L) ℂ) (W V : Matrix (Fin L) (Fin L) ℂ)
    (hbiorth : Wᵀ * V = 1) (hreal : (PsiX)ᴴ = PsiXᵀ) (hspan : X = C * PsiXᵀ) :
    edmdReconstruction (fun i ↦ (X * PsiX.pinvᴴ) *ᵥ W.col i)
      (fun i ↦ edmdEigenfunctionVec PsiX (V.col i)) = X := by
  rw [edmdReconstruction_eq_mul_pinv_mul_transpose X PsiX
    W.col V.col (transpose_biorthogonal_outer_product_eq_one W V hbiorth).2]
  exact edmdReconstruction_transpose_eq_self X PsiX C hreal hspan

/-- Data-driven EDMD residual `r(i) = ‖Ψ_Yᴴ *ᵥ û_i - star λ_i • w_i‖₂` evaluated on the
snapshot-space coefficient vector `û_i = (Ψ_X⁺ᴴ) *ᵥ w_i ∈ ℂ^M`. -/
@[expose]
noncomputable def edmdResidual {M L : ℕ}
    (PsiY : Matrix (Fin M) (Fin L) ℂ) (uHat : Fin M → ℂ) (w : Fin L → ℂ) (lam : ℂ) : ℝ :=
  ‖WithLp.toLp 2 ((PsiY)ᴴ *ᵥ uHat - star lam • w)‖

/-- Definitional expansion of `edmdResidual`. -/
theorem edmdResidual_def {M L : ℕ}
    (PsiY : Matrix (Fin M) (Fin L) ℂ) (uHat : Fin M → ℂ) (w : Fin L → ℂ) (lam : ℂ) :
    edmdResidual PsiY uHat w lam = ‖WithLp.toLp 2 ((PsiY)ᴴ *ᵥ uHat - star lam • w)‖ := rfl

/-- When `û = Ψ_X⁺ᴴ *ᵥ w`, the EDMD data-driven residual `‖Ψ_Yᴴ *ᵥ û - star λ • w‖₂` equals
the left eigenvalue residual `‖Kᴴ *ᵥ w - star λ • w‖₂` for `K = Ψ_X⁺ * Ψ_Y`. -/
theorem edmdResidual_eq_op_sub {M L : ℕ}
    (PsiX PsiY : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) (lam : ℂ) :
    edmdResidual PsiY (PsiX.pinvᴴ *ᵥ w) w lam =
      ‖WithLp.toLp 2 ((edmdOperator PsiX PsiY)ᴴ *ᵥ w - star lam • w)‖ := by
  rw [edmdResidual_def, edmdOperator_def, conjTranspose_mul, mulVec_mulVec]

end Edmd

end Papers.arxiv_2601_22867
