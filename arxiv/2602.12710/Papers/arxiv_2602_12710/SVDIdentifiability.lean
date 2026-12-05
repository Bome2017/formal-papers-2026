module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurtulus Kidik and Dietmar Bauer, "On the
   relation between Global VAR Models and Matrix Time Series Models with Multiple Terms",
   arXiv:2602.12710 (v1), https://arxiv.org/abs/2602.12710. Original paper copyright (c) 2026
   Kurtulus Kidik and Dietmar Bauer, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.KroneckerRearrangement
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD
public import Papers.arxiv_2602_12710.Identifiability

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# SVD Identifiability of Multi-Term Matrix Autoregressive Factor Matrices

This module formalizes reduced singular-value identifiability of multi-term matrix autoregressive
($\mathrm{MAR}_j(p)$) Kronecker factorizations via the Van Loan–Pitsianis rearrangement
operator: canonical `IsSVDIdentifiedFin` factorizations, their reindexing equivalence with
`Matrix.IsUnitaryReducedSVD`, unconditional existence for every rank-$J$ rearrangement, and
uniqueness up to $\pm 1$ column signs when the $J$ singular values are strictly decreasing, proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_12710.IsSVDIdentifiedFin`,
  `Papers.arxiv_2602_12710.isSVDIdentifiedFin_iff_isUnitaryReducedSVD`: SVD factor
  identifiability predicate on `Fin M` / `Fin N` and bridge to `Matrix.IsUnitaryReducedSVD`.
- `Papers.arxiv_2602_12710.exists_svd_kronecker_factors_of_rank_eq`: unconditional reduced-SVD
  Kronecker decomposition $C = \sum_{j=1}^J B_j \otimes A_j$ for any matrix whose rearrangement
  has rank $J$.
- `Papers.arxiv_2602_12710.svd_kronecker_factors_unique_up_to_sign`: uniqueness of
  $(\sigma, U, V)$ up to $\pm 1$ column signs under strictly decreasing singular values
  $\sigma_1 > \dots > \sigma_J > 0$.

## Source correspondence

Corresponds to `main.tex`, Section 3 (`\label{sec:MArJP}`, Tool 1,
lines 352–356).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2602_12710

/-! ### 1. SVD Identifiability of $\mathrm{MAR}_j(p)$ Factor Matrices -/

section SVDIdentifiability

/-- SVD identifiability predicate on `Fin M` / `Fin N` for a `J`-term Kronecker factorization:
`U` and `V` have orthonormal columns (`Uᵀ * U = 1`, `Vᵀ * V = 1`), and `σ : Fin J → ℝ` is strictly
positive and antitone ($\sigma_1 \ge \dots \ge \sigma_J > 0$). -/
def IsSVDIdentifiedFin {M N J : ℕ}
    (U : Matrix (Fin M × Fin M) (Fin J) ℝ) (σ : Fin J → ℝ)
    (V : Matrix (Fin N × Fin N) (Fin J) ℝ) : Prop :=
  Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ j : Fin J, 0 < σ j) ∧ Antitone σ

/-- Definitional expansion of `IsSVDIdentifiedFin`. -/
theorem isSVDIdentifiedFin_def {M N J : ℕ}
    (U : Matrix (Fin M × Fin M) (Fin J) ℝ) (σ : Fin J → ℝ)
    (V : Matrix (Fin N × Fin N) (Fin J) ℝ) :
    IsSVDIdentifiedFin U σ V =
      (Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ j : Fin J, 0 < σ j) ∧ Antitone σ) := rfl

/-- Logical characterization of `IsSVDIdentifiedFin`. -/
@[simp, grind =]
theorem isSVDIdentifiedFin_iff {M N J : ℕ}
    {U : Matrix (Fin M × Fin M) (Fin J) ℝ} {σ : Fin J → ℝ}
    {V : Matrix (Fin N × Fin N) (Fin J) ℝ} :
    IsSVDIdentifiedFin U σ V ↔
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ j : Fin J, 0 < σ j) ∧ Antitone σ := Iff.rfl

private lemma reindex_conjTranspose_mul_eq_one_iff {α α' : Type*} {J : ℕ}
    [Fintype α] [Fintype α'] (e : α ≃ α') (M : Matrix α (Fin J) ℝ) :
    (M.reindex e (Equiv.refl (Fin J)))ᴴ * (M.reindex e (Equiv.refl (Fin J))) = 1 ↔ Mᵀ * M = 1 := by
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
  · ext i j
    have hij := congr_fun (congr_fun h i) j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, ← e.symm.sum_comp] using hij

private lemma rank_reindex_fin_eq {α β α' β' K : Type*} [Field K] [Fintype β] [Fintype β']
    (e₁ : α ≃ α') (e₂ : β ≃ β') (M : Matrix α β K) :
    (M.reindex e₁ e₂).rank = M.rank := by
  refine le_antisymm (Matrix.rank_submatrix_le M e₁.symm e₂.symm) ?_
  have hback : M = (M.reindex e₁ e₂).submatrix e₁ e₂ := by ext i j; simp
  conv_lhs => rw [hback]
  exact Matrix.rank_submatrix_le (M.reindex e₁ e₂) e₁ e₂

/-- Reindexing bridge between `IsSVDIdentifiedFin` and `Matrix.IsUnitaryReducedSVD`. -/
theorem isSVDIdentifiedFin_iff_isUnitaryReducedSVD {M N J : ℕ}
    (C : Matrix (Fin N × Fin M) (Fin N × Fin M) ℝ)
    (U : Matrix (Fin M × Fin M) (Fin J) ℝ) (σ : Fin J → ℝ)
    (V : Matrix (Fin N × Fin N) (Fin J) ℝ) :
    (IsSVDIdentifiedFin U σ V ∧
        Matrix.kroneckerRearrange ℝ (Fin N) (Fin M) (Fin N) (Fin M) C =
          U * (V * Matrix.diagonal σ)ᵀ) ↔
      Matrix.IsUnitaryReducedSVD
        ((Matrix.kroneckerRearrange ℝ (Fin N) (Fin M) (Fin N) (Fin M) C).reindex
          finProdFinEquiv finProdFinEquiv)
        (U.reindex finProdFinEquiv (Equiv.refl (Fin J)))
        σ
        (V.reindex finProdFinEquiv (Equiv.refl (Fin J))) := by
  let eM : Fin M × Fin M ≃ Fin (M * M) := finProdFinEquiv
  let eN : Fin N × Fin N ≃ Fin (N * N) := finProdFinEquiv
  let RC := Matrix.kroneckerRearrange ℝ (Fin N) (Fin M) (Fin N) (Fin M) C
  rw [isSVDIdentifiedFin_iff, Matrix.isUnitaryReducedSVD_iff,
    reindex_conjTranspose_mul_eq_one_iff eM U, reindex_conjTranspose_mul_eq_one_iff eN V]
  have hprod : RC = U * (V * Matrix.diagonal σ)ᵀ ↔
      RC.reindex eM eN =
        U.reindex eM (Equiv.refl (Fin J)) * Matrix.diagonal σ *
          (V.reindex eN (Equiv.refl (Fin J)))ᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.diagonal_transpose, ← Matrix.mul_assoc]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · ext r c
      simpa [Matrix.mul_apply] using congr_fun (congr_fun h (eM.symm r)) (eN.symm c)
    · ext p q
      simpa [Matrix.mul_apply] using congr_fun (congr_fun h (eM p)) (eN q)
  tauto

/-- Every matrix $C \in \mathbb{R}^{(N \times M) \times (N \times M)}$ whose rearrangement has rank
$J$ admits an SVD-identified Kronecker representation $C = \sum_{j=1}^J B_j \otimes A_j$ with
$U$ orthonormal, $V$ orthonormal, and $\sigma_1 \ge \dots \ge \sigma_J > 0$. -/
theorem exists_svd_kronecker_factors_of_rank_eq {M N J : ℕ}
    (C : Matrix (Fin N × Fin M) (Fin N × Fin M) ℝ)
    (hrank : (Matrix.kroneckerRearrange ℝ (Fin N) (Fin M) (Fin N) (Fin M) C).rank = J) :
    ∃ (U : Matrix (Fin M × Fin M) (Fin J) ℝ) (σ : Fin J → ℝ)
      (V : Matrix (Fin N × Fin N) (Fin J) ℝ),
      IsSVDIdentifiedFin U σ V ∧
      Matrix.kroneckerRearrange ℝ (Fin N) (Fin M) (Fin N) (Fin M) C =
        U * (V * Matrix.diagonal σ)ᵀ ∧
      C = ∑ j : Fin J, marUnfactorB (V * Matrix.diagonal σ) j ⊗ₖ marUnfactorA U j := by
  let eM : Fin M × Fin M ≃ Fin (M * M) := finProdFinEquiv
  let eN : Fin N × Fin N ≃ Fin (N * N) := finProdFinEquiv
  let RC := Matrix.kroneckerRearrange ℝ (Fin N) (Fin M) (Fin N) (Fin M) C
  let X : Matrix (Fin (M * M)) (Fin (N * N)) ℝ := RC.reindex eM eN
  have hX_rank : X.rank = J := (rank_reindex_fin_eq eM eN RC).trans hrank
  obtain ⟨U₁, V₁, σ₁, hSVD, -⟩ := Matrix.exists_unitary_reduced_svd X
  let ec : Fin X.rank ≃ Fin J := finCongr hX_rank
  let U : Matrix (Fin M × Fin M) (Fin J) ℝ := U₁.submatrix eM ec.symm
  let V : Matrix (Fin N × Fin N) (Fin J) ℝ := V₁.submatrix eN ec.symm
  let σ : Fin J → ℝ := σ₁ ∘ ec.symm
  have hSVD_re : Matrix.IsUnitaryReducedSVD X
      (U.reindex eM (Equiv.refl (Fin J))) σ (V.reindex eN (Equiv.refl (Fin J))) := by
    rw [Matrix.isUnitaryReducedSVD_iff] at hSVD ⊢
    obtain ⟨hU₁, hV₁, hpos₁, hanti₁, hX₁⟩ := hSVD
    refine ⟨?_, ?_, fun j ↦ hpos₁ (ec.symm j), fun a b hab ↦ hanti₁ hab, ?_⟩
    · ext i j
      simpa only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, Equiv.apply_symm_apply,
        Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq] using
        congr_fun (congr_fun hU₁ (ec.symm i)) (ec.symm j)
    · ext i j
      simpa only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, Equiv.apply_symm_apply,
        Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq] using
        congr_fun (congr_fun hV₁ (ec.symm i)) (ec.symm j)
    · ext r c
      have h := congr_fun (congr_fun hX₁ r) c
      rw [h]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply]
      rw [← ec.symm.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single (ec.symm j), Finset.sum_eq_single j]
      · simp [U, V, σ]
      · intro k _ hk; simp [Matrix.diagonal_apply_ne _ hk]
      · intro hj; exact absurd (Finset.mem_univ _) hj
      · intro k _ hk; simp [Matrix.diagonal_apply_ne _ hk]
      · intro hj; exact absurd (Finset.mem_univ _) hj
  obtain ⟨hId, hCre⟩ := (isSVDIdentifiedFin_iff_isUnitaryReducedSVD C U σ V).mpr hSVD_re
  refine ⟨U, σ, V, hId, hCre, ?_⟩
  rw [← (Matrix.kroneckerRearrange ℝ (Fin N) (Fin M) (Fin N) (Fin M)).symm_apply_apply C,
    hCre, kroneckerUnrearrange_mul_transpose_eq_sum_kronecker]

private lemma strictMono_fin_eq_id {J : ℕ} {φ : Fin J → Fin J} (hφ : StrictMono φ) :
    ∀ k : Fin J, φ k = k := by
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ.injective, rfl⟩
  let e : Fin J ≃ Fin J := Equiv.ofBijective φ hbij
  have hle : ∀ k : Fin J, (k : ℕ) ≤ (φ k : ℕ) := fun k ↦ hφ.id_le k
  have hsum : ∑ k : Fin J, (k : ℕ) = ∑ k : Fin J, (φ k : ℕ) :=
    (e.sum_comp (fun k : Fin J ↦ (k : ℕ))).symm
  have heq := (Finset.sum_eq_sum_iff_of_le (fun k _ ↦ hle k)).mp hsum
  exact fun k ↦ Fin.ext (heq k (Finset.mem_univ k)).symm

private lemma orthogonal_intertwine_diagonal_of_strictAnti {J : ℕ}
    {σ₁ σ₂ : Fin J → ℝ} {W : Matrix (Fin J) (Fin J) ℝ}
    (hW_orth : Wᵀ * W = 1) (hpos₁ : ∀ j, 0 < σ₁ j) (hpos₂ : ∀ j, 0 < σ₂ j)
    (hstrict₁ : StrictAnti σ₁) (hanti₂ : Antitone σ₂)
    (hinter : Matrix.diagonal (fun j ↦ σ₁ j ^ 2) * W = W * Matrix.diagonal (fun j ↦ σ₂ j ^ 2)) :
    σ₁ = σ₂ ∧ ∃ s : Fin J → ℝ, (∀ j, s j = 1 ∨ s j = -1) ∧ W = Matrix.diagonal s := by
  have heig : ∀ i k : Fin J, W i k ≠ 0 → σ₁ i = σ₂ k := fun i k hne ↦ by
    have hik := congr_fun (congr_fun hinter i) k
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hik
    exact (sq_eq_sq₀ (hpos₁ i).le (hpos₂ k).le).mp
      (mul_right_cancel₀ hne (hik.trans (mul_comm _ _)))
  have hcol_ne : ∀ k : Fin J, ∃ i : Fin J, W i k ≠ 0 := fun k ↦ by
    by_contra! hall
    have hkk := congr_fun (congr_fun hW_orth k) k
    simp [Matrix.mul_apply, hall] at hkk
  choose φ hφ using hcol_ne
  have hW_uniq : ∀ i k : Fin J, W i k ≠ 0 → i = φ k := fun i k hik ↦
    hstrict₁.injective ((heig i k hik).trans (heig (φ k) k (hφ k)).symm)
  have hφ_inj : Function.Injective φ := fun k₁ k₂ heq ↦ by
    by_contra hne
    have hk_orth : (Wᵀ * W) k₁ k₂ = 0 := by rw [hW_orth, Matrix.one_apply_ne hne]
    rw [Matrix.mul_apply, Finset.sum_eq_single (φ k₁)] at hk_orth
    · simp only [Matrix.transpose_apply, mul_eq_zero] at hk_orth
      rcases hk_orth with h0 | h0
      · exact hφ k₁ h0
      · exact hφ k₂ (heq ▸ h0)
    · intro i _ hi
      by_cases h0 : W i k₁ = 0
      · simp [h0]
      · exact absurd (hW_uniq i k₁ h0) hi
    · intro hi; exact absurd (Finset.mem_univ _) hi
  have hφ_mono : StrictMono φ := fun k₁ k₂ hk ↦ by
    have hle : σ₁ (φ k₂) ≤ σ₁ (φ k₁) := by
      rw [heig (φ k₂) k₂ (hφ k₂), heig (φ k₁) k₁ (hφ k₁)]; exact hanti₂ hk.le
    have hle_φ : φ k₁ ≤ φ k₂ := by
      by_contra hnot
      exact (hstrict₁ (lt_of_not_ge hnot)).not_ge hle
    exact lt_of_le_of_ne hle_φ fun heq ↦ hk.ne (hφ_inj heq)
  have hφ_id : ∀ k : Fin J, φ k = k := strictMono_fin_eq_id hφ_mono
  have hσ_eq : σ₁ = σ₂ := funext fun k ↦ by simpa [hφ_id k] using heig (φ k) k (hφ k)
  have hW_diag : W = Matrix.diagonal (fun k ↦ W k k) := by
    ext i k; rcases eq_or_ne i k with rfl | hik
    · simp
    · rw [Matrix.diagonal_apply_ne _ hik]
      by_contra hne; exact hik (by simpa [hφ_id k] using hW_uniq i k hne)
  refine ⟨hσ_eq, fun j ↦ W j j, fun j ↦ ?_, hW_diag⟩
  have hjj := congr_fun (congr_fun hW_orth j) j
  rw [hW_diag, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal] at hjj
  simp only [Matrix.one_apply_eq] at hjj
  exact sq_eq_one_iff.mp (by simpa [sq] using hjj)

/-- Uniqueness of SVD-identified Kronecker factors up to column signs when the $J$ singular
values are strictly decreasing ($\sigma_1 > \dots > \sigma_J > 0$). -/
theorem svd_kronecker_factors_unique_up_to_sign {M N J : ℕ}
    {U₁ U₂ : Matrix (Fin M × Fin M) (Fin J) ℝ}
    {V₁ V₂ : Matrix (Fin N × Fin N) (Fin J) ℝ}
    {σ₁ σ₂ : Fin J → ℝ}
    (h₁ : IsSVDIdentifiedFin U₁ σ₁ V₁) (h₂ : IsSVDIdentifiedFin U₂ σ₂ V₂)
    (hstrict₁ : StrictAnti σ₁)
    (hprod : U₁ * (V₁ * Matrix.diagonal σ₁)ᵀ = U₂ * (V₂ * Matrix.diagonal σ₂)ᵀ) :
    σ₁ = σ₂ ∧
      ∃ s : Fin J → ℝ,
        (∀ j : Fin J, s j = 1 ∨ s j = -1) ∧
        U₂ = U₁ * Matrix.diagonal s ∧
        V₂ = V₁ * Matrix.diagonal s := by
  obtain ⟨hU₁, hV₁, hpos₁, -⟩ := h₁
  obtain ⟨hU₂, hV₂, hpos₂, hanti₂⟩ := h₂
  have hX : U₁ * Matrix.diagonal σ₁ * V₁ᵀ = U₂ * Matrix.diagonal σ₂ * V₂ᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc] using hprod
  let W : Matrix (Fin J) (Fin J) ℝ := U₁ᵀ * U₂
  let M_mat : Matrix (Fin J) (Fin J) ℝ :=
    Matrix.diagonal σ₁ * V₁ᵀ * V₂ * Matrix.diagonal (fun j ↦ (σ₂ j)⁻¹)
  have hD₂_inv : Matrix.diagonal σ₂ * Matrix.diagonal (fun j ↦ (σ₂ j)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one with j
    exact mul_inv_cancel₀ (hpos₂ j).ne'
  have hU₂_eq_mul : U₂ = U₁ * M_mat := by
    calc U₂ = U₂ * (Matrix.diagonal σ₂ * Matrix.diagonal (fun j ↦ (σ₂ j)⁻¹)) := by
          rw [hD₂_inv, Matrix.mul_one]
      _ = (U₂ * Matrix.diagonal σ₂ * (V₂ᵀ * V₂)) * Matrix.diagonal (fun j ↦ (σ₂ j)⁻¹) := by
          rw [hV₂, Matrix.mul_one, Matrix.mul_assoc]
      _ = (U₂ * Matrix.diagonal σ₂ * V₂ᵀ) * V₂ * Matrix.diagonal (fun j ↦ (σ₂ j)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = (U₁ * Matrix.diagonal σ₁ * V₁ᵀ) * V₂ * Matrix.diagonal (fun j ↦ (σ₂ j)⁻¹) := by
          rw [hX]
      _ = U₁ * M_mat := by simp only [M_mat, Matrix.mul_assoc]
  have hU₂_eq : U₂ = U₁ * W := by
    have hW_eq_M : W = M_mat := by
      calc W = U₁ᵀ * (U₁ * M_mat) := by rw [← hU₂_eq_mul]
        _ = (U₁ᵀ * U₁) * M_mat := (Matrix.mul_assoc _ _ _).symm
        _ = M_mat := by rw [hU₁, Matrix.one_mul]
    exact hW_eq_M ▸ hU₂_eq_mul
  have hW_orth : Wᵀ * W = 1 := by
    calc Wᵀ * W = Wᵀ * (U₁ᵀ * U₁) * W := by rw [hU₁, Matrix.mul_one]
      _ = (U₁ * W)ᵀ * (U₁ * W) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [← hU₂_eq, hU₂]
  have hgram_sq (U : Matrix (Fin M × Fin M) (Fin J) ℝ) (V : Matrix (Fin N × Fin N) (Fin J) ℝ)
      (hV : Vᵀ * V = 1) (σ : Fin J → ℝ) :
      (U * Matrix.diagonal σ * Vᵀ) * (U * Matrix.diagonal σ * Vᵀ)ᵀ =
        U * Matrix.diagonal (fun j ↦ σ j ^ 2) * Uᵀ := by
    have hD_sq : Matrix.diagonal σ * Matrix.diagonal σ = Matrix.diagonal (fun j ↦ σ j ^ 2) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; funext j; exact (sq (σ j)).symm
    calc (U * Matrix.diagonal σ * Vᵀ) * (U * Matrix.diagonal σ * Vᵀ)ᵀ
        = U * Matrix.diagonal σ * (Vᵀ * V) * Matrix.diagonal σ * Uᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun j ↦ σ j ^ 2) * Uᵀ := by
            rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc, ← hD_sq]
  have hXXt :
      U₁ * Matrix.diagonal (fun j ↦ σ₁ j ^ 2) * U₁ᵀ =
        U₂ * Matrix.diagonal (fun j ↦ σ₂ j ^ 2) * U₂ᵀ := by
    rw [← hgram_sq U₁ V₁ hV₁ σ₁, hX, hgram_sq U₂ V₂ hV₂ σ₂]
  have hinter : Matrix.diagonal (fun j ↦ σ₁ j ^ 2) * W =
      W * Matrix.diagonal (fun j ↦ σ₂ j ^ 2) := by
    have hmul := congrArg (fun M ↦ U₁ᵀ * (M * U₂)) hXXt
    calc Matrix.diagonal (fun j ↦ σ₁ j ^ 2) * W
        = (U₁ᵀ * U₁) * Matrix.diagonal (fun j ↦ σ₁ j ^ 2) * (U₁ᵀ * U₂) := by
            rw [hU₁, Matrix.one_mul]
      _ = U₁ᵀ * ((U₁ * Matrix.diagonal (fun j ↦ σ₁ j ^ 2) * U₁ᵀ) * U₂) := by
            simp only [Matrix.mul_assoc]
      _ = U₁ᵀ * ((U₂ * Matrix.diagonal (fun j ↦ σ₂ j ^ 2) * U₂ᵀ) * U₂) := hmul
      _ = W * Matrix.diagonal (fun j ↦ σ₂ j ^ 2) := by
            simp only [W, Matrix.mul_assoc, hU₂, Matrix.mul_one]
  obtain ⟨hσ, s, hs, hW_diag⟩ :=
    orthogonal_intertwine_diagonal_of_strictAnti hW_orth hpos₁ hpos₂ hstrict₁ hanti₂ hinter
  have hU₂_diag : U₂ = U₁ * Matrix.diagonal s := hW_diag ▸ hU₂_eq
  have hD₁_inv : Matrix.diagonal (fun j ↦ (σ₁ j)⁻¹) * Matrix.diagonal σ₁ = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one with j
    exact inv_mul_cancel₀ (hpos₁ j).ne'
  have hV₁t_eq : V₁ᵀ = Matrix.diagonal s * V₂ᵀ := by
    have hstep : U₁ * Matrix.diagonal σ₁ * V₁ᵀ =
        U₁ * Matrix.diagonal s * Matrix.diagonal σ₁ * V₂ᵀ := by
      simpa only [hU₂_diag, hσ, Matrix.mul_assoc] using hX
    have hmul := congrArg (fun M ↦ Matrix.diagonal (fun j ↦ (σ₁ j)⁻¹) * (U₁ᵀ * M)) hstep
    have hcomm : Matrix.diagonal s * Matrix.diagonal σ₁ =
        Matrix.diagonal σ₁ * Matrix.diagonal s := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext j; exact mul_comm _ _
    calc V₁ᵀ = Matrix.diagonal (fun j ↦ (σ₁ j)⁻¹) *
            ((U₁ᵀ * U₁) * Matrix.diagonal σ₁ * V₁ᵀ) := by
          rw [hU₁, Matrix.one_mul, ← Matrix.mul_assoc, hD₁_inv, Matrix.one_mul]
      _ = Matrix.diagonal (fun j ↦ (σ₁ j)⁻¹) *
            ((U₁ᵀ * U₁) * (Matrix.diagonal s * Matrix.diagonal σ₁) * V₂ᵀ) := by
          simpa only [Matrix.mul_assoc] using hmul
      _ = Matrix.diagonal s * V₂ᵀ := by
          rw [hU₁, Matrix.one_mul, hcomm]; simp only [← Matrix.mul_assoc, hD₁_inv, Matrix.one_mul]
  have hDs_sq : Matrix.diagonal s * Matrix.diagonal s = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one with j
    rcases hs j with hj | hj <;> simp [hj]
  have hV₂_diag : V₂ = V₁ * Matrix.diagonal s := by
    have hV₁_eq : V₁ = V₂ * Matrix.diagonal s := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose] using
        congrArg Matrix.transpose hV₁t_eq
    calc V₂ = V₂ * (Matrix.diagonal s * Matrix.diagonal s) := by rw [hDs_sq, Matrix.mul_one]
      _ = V₁ * Matrix.diagonal s := by rw [← Matrix.mul_assoc, ← hV₁_eq]
  exact ⟨hσ, s, hs, hU₂_diag, hV₂_diag⟩

end SVDIdentifiability

end Papers.arxiv_2602_12710
