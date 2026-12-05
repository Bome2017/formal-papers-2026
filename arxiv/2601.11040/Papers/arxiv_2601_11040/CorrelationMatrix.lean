module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao Yi, "Certifying unknown-basis
   pure-state entanglement dimensionality with few measurement settings", arXiv:2601.11040,
   https://arxiv.org/abs/2601.11040. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2601_11040.PauliBasis
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Bipartite Pure States, Schmidt Rank, and Correlation Matrix Decomposition

This module formalizes Section 2 and Appendix C (`main.tex:222-247, 469-500`) of
`arXiv:2601.11040`:

## Main definitions
- `bipartiteMatrix`, `schmidtRank`: bipartite amplitude matrix and Schmidt rank of a pure state.
- `correlationMatrix`, `projectedCM`: the full correlation matrix $T$ and projected correlation
  matrix $T_{\mathcal{S}}$.
- `schmidtWeightMatrix`: the diagonal weight matrix $\Lambda_\Psi$.

## Main results
- `exists_schmidtDecomposition`: exact Schmidt decomposition of any bipartite pure state via
  the SVD in `TauCeti.Analysis.Matrix.SingularValues`.
- `correlationMatrix_eq_card_mul`: exact unitary factorization $T = d U_L \Lambda_\Psi U_R$.
- `rank_correlationMatrix_eq_sq`: **Lemma 1** (`lem: Tdecomposition`), $\mathrm{rank}(T) = \chi^2$.
- `rank_projectedCM_le_sq`, `schmidtRank_gt_of_rank_projectedCM_gt`: entanglement dimensionality
  certification criterion (`main.tex:246`).
-/

public section

noncomputable section

open Matrix Finset Complex
open scoped Kronecker InnerProductSpace

namespace Papers.arxiv_2601_11040

/-! ### Section 3: Bipartite pure states, Schmidt rank,
  and Correlation Matrix (Section 2 & Appendix C)
-/

/-- Reshaping a bipartite state `ψ ∈ ℂ^{ι × ι}` into its `ι × ι` amplitude matrix
`(bipartiteMatrix ψ) i j = ψ_{(i,j)}`. -/
@[expose] def bipartiteMatrix {ι : Type*} (ψ : EuclideanSpace ℂ (ι × ι)) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ ψ.ofLp (i, j)

/-- Entry evaluation of `bipartiteMatrix`. -/
@[simp]
theorem bipartiteMatrix_apply {ι : Type*} (ψ : EuclideanSpace ℂ (ι × ι)) (i j : ι) :
    bipartiteMatrix ψ i j = ψ.ofLp (i, j) := rfl

/-- The **Schmidt rank** of a bipartite pure state `ψ ∈ ℂ^{ι × ι}`, defined canonically as the
matrix rank of its reshaped amplitude matrix `bipartiteMatrix ψ`. -/
@[expose] def schmidtRank {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ (ι × ι)) : ℕ :=
  (bipartiteMatrix ψ).rank

private theorem rank_mul_of_inj {l m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix l m ℂ} {B : Matrix m n ℂ} (hA : Function.Injective A.mulVecLin) :
    (A * B).rank = B.rank := by
  have hmul : (A * B).mulVecLin = A.mulVecLin.comp B.mulVecLin := by
    ext v i; simp [Matrix.mulVec_mulVec]
  rw [Matrix.rank, Matrix.rank, hmul, LinearMap.range_comp]
  have heq : (B.mulVecLin.range).map A.mulVecLin =
      (A.mulVecLin.domRestrict B.mulVecLin.range).range := by
    ext x; simp [Submodule.mem_map]
  rw [heq]
  exact (LinearEquiv.ofInjective (A.mulVecLin.domRestrict B.mulVecLin.range)
    (hA.comp Subtype.val_injective)).finrank_eq.symm

private theorem rank_mul_of_surj {l m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix l m ℂ} {B : Matrix m n ℂ} (hB : Function.Surjective B.mulVecLin) :
    (A * B).rank = A.rank := by
  have hmul : (A * B).mulVecLin = A.mulVecLin.comp B.mulVecLin := by
    ext v i; simp [Matrix.mulVec_mulVec]
  rw [Matrix.rank, Matrix.rank, hmul, LinearMap.range_comp, LinearMap.range_eq_top.mpr hB,
    Submodule.map_top]

private theorem rank_smul_of_ne_zero {m n : Type*} [Fintype n]
    (A : Matrix m n ℂ) {c : ℂ} (hc : c ≠ 0) : (c • A).rank = A.rank := by
  have hsmul : (c • A).mulVecLin = c • A.mulVecLin := by
    ext v i; simp
  have hrange : (c • A.mulVecLin).range = A.mulVecLin.range := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.smul_apply]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨c • v, by rw [map_smul]⟩
    · rintro ⟨v, rfl⟩
      exact ⟨c⁻¹ • v, by rw [map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]⟩
  rw [Matrix.rank, Matrix.rank, hsmul, hrange]

/-- A Schmidt decomposition with `χ` strictly positive weights `lam` and orthonormal Schmidt bases
`l, r` forces `schmidtRank ψ = χ`. -/
theorem schmidtRank_eq_of_schmidtDecomposition {ι : Type*} [Fintype ι] {χ : ℕ}
    {ψ : EuclideanSpace ℂ (ι × ι)} {lam : Fin χ → ℝ} {l r : Fin χ → EuclideanSpace ℂ ι}
    (hlam : ∀ i, 0 < lam i) (hl : Orthonormal ℂ l) (hr : Orthonormal ℂ r)
    (hψ : ψ = ∑ i : Fin χ, (Real.sqrt (lam i) : ℂ) • Cslib.Quantum.prodState (l i) (r i)) :
    schmidtRank ψ = χ := by
  classical
  let L : Matrix ι (Fin χ) ℂ := Matrix.of fun a i ↦ (l i).ofLp a
  let R : Matrix (Fin χ) ι ℂ := Matrix.of fun i b ↦ (r i).ofLp b
  let D : Matrix (Fin χ) (Fin χ) ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (lam i) : ℂ)
  have hM : bipartiteMatrix ψ = L * D * R := by
    ext a b
    simp only [bipartiteMatrix_apply, hψ, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Cslib.Quantum.prodState_apply, Matrix.mul_apply, D,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      L, R, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hLL : Lᴴ * L = 1 := by
    ext i j
    have hij := orthonormal_iff_ite.mp hl i j
    simpa [L, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm, eq_comm] using hij
  have hRR : R * Rᴴ = 1 := by
    ext i j
    have hij := orthonormal_iff_ite.mp hr j i
    simp only [R, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm, eq_comm] using hij
  have hLinj : Function.Injective L.mulVecLin := by
    intro x y hxy
    have h := congr_arg (Lᴴ *ᵥ ·) hxy
    simpa [Matrix.mulVec_mulVec, hLL] using h
  have hRsurj : Function.Surjective R.mulVecLin := by
    intro y
    refine ⟨Rᴴ *ᵥ y, ?_⟩
    simp [Matrix.mulVec_mulVec, hRR]
  have hDdet : IsUnit D.det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    exact_mod_cast (Real.sqrt_pos.mpr (hlam i)).ne'
  have hDunit : D.rank = χ := by
    rw [Matrix.rank_of_isUnit D (Matrix.isUnit_iff_isUnit_det D |>.mpr hDdet), Fintype.card_fin]
  have hrank : (L * D * R).rank = D.rank := by
    rw [Matrix.mul_assoc, rank_mul_of_inj hLinj, rank_mul_of_surj hRsurj]
  rw [schmidtRank, hM, hrank, hDunit]

/-- Existence of a Schmidt decomposition for any bipartite pure state `ψ` on `Fin d × Fin d`. -/
theorem exists_schmidtDecomposition {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d × Fin d)) :
    ∃ (lam : Fin (schmidtRank ψ) → ℝ) (l r : Fin (schmidtRank ψ) → EuclideanSpace ℂ (Fin d)),
      (∀ i, 0 < lam i) ∧ Orthonormal ℂ l ∧ Orthonormal ℂ r ∧
      (∑ i, lam i = ‖ψ‖ ^ 2) ∧
      ψ = ∑ i, (Real.sqrt (lam i) : ℂ) • Cslib.Quantum.prodState (l i) (r i) := by
  let M := bipartiteMatrix ψ
  obtain ⟨U, V, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary M
  set σ : Fin d → ℝ := fun i ↦ (Matrix.toEuclideanLin M).singularValues i
  have hσ_nn : ∀ i, 0 ≤ σ i := fun i ↦ (Matrix.toEuclideanLin M).singularValues_nonneg i
  have hσ_anti : Antitone σ := fun i j hij ↦
    (Matrix.toEuclideanLin M).singularValues_antitone hij
  -- Count strictly positive singular values: equals `M.rank = schmidtRank ψ`.
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i ↦ (σ i : ℂ)
  have hSVD' : M = (U : Matrix (Fin d) (Fin d) ℂ) * D * (V : Matrix (Fin d) (Fin d) ℂ) := hSVD
  have hDrank : M.rank = D.rank := by
    rw [hSVD', Matrix.mul_assoc]
    have hUinj : Function.Injective (U : Matrix (Fin d) (Fin d) ℂ).mulVecLin := by
      intro x y hxy
      have h := congr_arg ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ *ᵥ ·) hxy
      have hU' : (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp U.2
      simpa [Matrix.mulVec_mulVec, hU'] using h
    have hVsurj : Function.Surjective (V : Matrix (Fin d) (Fin d) ℂ).mulVecLin := fun y ↦ by
      have hV' : (V : Matrix (Fin d) (Fin d) ℂ) * (V : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp V.2
      exact ⟨(V : Matrix (Fin d) (Fin d) ℂ)ᴴ *ᵥ y, by simp [Matrix.mulVec_mulVec, hV']⟩
    rw [rank_mul_of_inj hUinj, rank_mul_of_surj hVsurj]
  have hDrank_card : D.rank = (Finset.univ.filter fun i : Fin d ↦ σ i ≠ 0).card := by
    have h := Matrix.rank_diagonal (fun i : Fin d ↦ (σ i : ℂ))
    rw [Fintype.card_subtype] at h
    simpa [D, Complex.ofReal_eq_zero] using h
  have hχ_le : schmidtRank ψ ≤ d := by
    rw [schmidtRank, hDrank, hDrank_card]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
  -- Since `σ` is antitone and nonnegative, `σ i ≠ 0 ↔ i.val < schmidtRank ψ`.
  have hpos_iff (i : Fin d) : 0 < σ i ↔ i.val < schmidtRank ψ := by
    have hcard : (Finset.univ.filter fun j : Fin d ↦ 0 < σ j).card = schmidtRank ψ := by
      rw [schmidtRank, hDrank, hDrank_card]
      congr 1; ext j; simp [lt_iff_le_and_ne, hσ_nn j, ne_comm]
    constructor
    · intro hi
      have hsub : (Finset.univ.filter fun j : Fin d ↦ j.val ≤ i.val) ⊆
          (Finset.univ.filter fun j : Fin d ↦ 0 < σ j) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact lt_of_lt_of_le hi (hσ_anti hj)
      have hle := Finset.card_le_card hsub
      rw [hcard] at hle
      have hcard_le : (Finset.univ.filter fun j : Fin d ↦ j.val ≤ i.val).card = i.val + 1 := by
        have hbij : (Finset.univ.filter fun j : Fin d ↦ j.val ≤ i.val) =
            Finset.image (fun k : Fin (i.val + 1) ↦ ⟨k.val, lt_of_lt_of_le k.isLt i.isLt⟩)
              Finset.univ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hj
            exact ⟨⟨j.val, Nat.lt_succ_of_le hj⟩, rfl⟩
          · rintro ⟨k, rfl⟩
            exact Nat.lt_succ_iff.mp k.isLt
        rw [hbij, Finset.card_image_of_injective _ (fun a b hab ↦ Fin.ext (by simpa using hab)),
          Finset.card_univ, Fintype.card_fin]
      omega
    · intro hi
      by_contra hle
      push Not at hle
      have hzero : σ i = 0 := le_antisymm hle (hσ_nn i)
      have hsub : (Finset.univ.filter fun j : Fin d ↦ 0 < σ j) ⊆
          (Finset.univ.filter fun j : Fin d ↦ j.val < i.val) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hge
        push Not at hge
        have : σ j ≤ σ i := hσ_anti hge
        linarith
      have hle_card := Finset.card_le_card hsub
      rw [hcard] at hle_card
      have hcard_lt : (Finset.univ.filter fun j : Fin d ↦ j.val < i.val).card = i.val := by
        have hbij : (Finset.univ.filter fun j : Fin d ↦ j.val < i.val) =
            Finset.image (fun k : Fin i.val ↦ ⟨k.val, lt_trans k.isLt i.isLt⟩) Finset.univ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
          · rintro ⟨k, rfl⟩; exact k.isLt
        rw [hbij, Finset.card_image_of_injective _ (fun a b hab ↦ Fin.ext (by simpa using hab)),
          Finset.card_univ, Fintype.card_fin]
      omega
  let embed : Fin (schmidtRank ψ) → Fin d := fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hχ_le⟩
  let lam : Fin (schmidtRank ψ) → ℝ := fun i ↦ (σ (embed i)) ^ 2
  let l : Fin (schmidtRank ψ) → EuclideanSpace ℂ (Fin d) :=
    fun i ↦ WithLp.toLp 2 fun a ↦ (U : Matrix (Fin d) (Fin d) ℂ) a (embed i)
  let r : Fin (schmidtRank ψ) → EuclideanSpace ℂ (Fin d) :=
    fun i ↦ WithLp.toLp 2 fun b ↦ (V : Matrix (Fin d) (Fin d) ℂ) (embed i) b
  have hlam : ∀ i, 0 < lam i := fun i ↦ sq_pos_of_pos ((hpos_iff (embed i)).mpr i.isLt)
  have hl : Orthonormal ℂ l := by
    have hUcols := (Matrix.mem_unitaryGroup_iff_orthonormal_cols _).mp U.2
    exact hUcols.comp embed (fun a b hab ↦ Fin.ext (by simpa [embed] using hab))
  have hr : Orthonormal ℂ r := by
    have hVrows := (Matrix.mem_unitaryGroup_iff_orthonormal_rows _).mp V.2
    exact hVrows.comp embed (fun a b hab ↦ Fin.ext (by simpa [embed] using hab))
  have hψ_eq : ψ = ∑ i : Fin (schmidtRank ψ),
      (Real.sqrt (lam i) : ℂ) • Cslib.Quantum.prodState (l i) (r i) := by
    ext ⟨a, b⟩
    have hMab := congr_fun (congr_fun hSVD' a) b
    simp only [M, D, bipartiteMatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hMab
    rw [hMab]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Cslib.Quantum.prodState_apply, l, r, lam]
    have hsum_zero : ∑ k : Fin d,
        (U : Matrix (Fin d) (Fin d) ℂ) a k * (σ k : ℂ) *
          (V : Matrix (Fin d) (Fin d) ℂ) k b =
        ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.val < schmidtRank ψ),
          (U : Matrix (Fin d) (Fin d) ℂ) a k * (σ k : ℂ) *
            (V : Matrix (Fin d) (Fin d) ℂ) k b := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · rfl
      · have h0 : σ k = 0 := le_antisymm (not_lt.mp fun h ↦ hk ((hpos_iff k).mp h)) (hσ_nn k)
        simp [h0]
    rw [hsum_zero]
    refine (Finset.sum_nbij (fun i : Fin (schmidtRank ψ) ↦ embed i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun a _ b _ hab ↦ Fin.ext (by simpa [embed] using hab))
      (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, by ext; rfl⟩)
      (fun i _ ↦ ?_)).symm
    rw [Real.sqrt_sq (hσ_nn (embed i))]
    ring
  have hnorm : ∑ i, lam i = ‖ψ‖ ^ 2 := by
    have hinner : ⟪ψ, ψ⟫_ℂ = ∑ i, (lam i : ℂ) := by
      conv_lhs => rw [hψ_eq]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      rw [Finset.sum_eq_single i]
      · rw [inner_smul_left, inner_smul_right, Cslib.Quantum.inner_prodState,
          orthonormal_iff_ite.mp hl i i, orthonormal_iff_ite.mp hr i i]
        simp only [↓reduceIte, mul_one, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam i).le]
      · intro j _ hji
        rw [inner_smul_left, inner_smul_right, Cslib.Quantum.inner_prodState,
          hl.2 hji.symm, zero_mul, mul_zero, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [inner_self_eq_norm_sq_to_K] at hinner
    have hre := congr_arg Complex.re hinner
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.re_sum] at hre
    exact hre.symm
  exact ⟨lam, l, r, hlam, hl, hr, hnorm, hψ_eq⟩

/-- The full correlation matrix (CM) of a bipartite pure state `ψ` with respect to an operator
family `P : κ → Matrix ι ι ℂ` (`main.tex:231-235`):
`T_{a,b} = ⟨ψ | (P_a ⊗ P_b) | ψ⟩`. -/
@[expose] def correlationMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (P : κ → Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ (ι × ι)) : Matrix κ κ ℂ :=
  Matrix.of fun a b ↦ ⟪ψ, (P a ⊗ₖ P b).toEuclideanLin ψ⟫_ℂ

/-- Entry evaluation of `correlationMatrix`. -/
@[simp]
theorem correlationMatrix_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (P : κ → Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ (ι × ι)) (a b : κ) :
    correlationMatrix P ψ a b = ⟪ψ, (P a ⊗ₖ P b).toEuclideanLin ψ⟫_ℂ := rfl

/-- The projected correlation matrix `T_S` restricted to a subset `S ⊆ κ` (`main.tex:244`). -/
@[expose] def projectedCM {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (P : κ → Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ (ι × ι)) (S : Finset κ) :
    Matrix S S ℂ :=
  (correlationMatrix P ψ).submatrix Subtype.val Subtype.val

/-- Entry evaluation of `projectedCM`. -/
@[simp]
theorem projectedCM_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (P : κ → Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ (ι × ι)) (S : Finset κ) (a b : S) :
    projectedCM P ψ S a b = ⟪ψ, (P a.1 ⊗ₖ P b.1).toEuclideanLin ψ⟫_ℂ := rfl

/-- For a state in Schmidt form `ψ = ∑_i √λ_i |l_i⟩ ⊗ |r_i⟩`, the correlation matrix entry
expands as `T_{a,b} = ∑_{i,j} √(λ_i λ_j) ⟨l_i | P_a | l_j⟩ ⟨r_i | P_b | r_j⟩`. -/
theorem correlationMatrix_apply_of_schmidt {ι κ : Type*} [Fintype ι] [DecidableEq ι] {χ : ℕ}
    (P : κ → Matrix ι ι ℂ) {ψ : EuclideanSpace ℂ (ι × ι)}
    {lam : Fin χ → ℝ} {l r : Fin χ → EuclideanSpace ℂ ι}
    (hψ : ψ = ∑ i : Fin χ, (Real.sqrt (lam i) : ℂ) • Cslib.Quantum.prodState (l i) (r i))
    (a b : κ) :
    correlationMatrix P ψ a b =
      ∑ i : Fin χ, ∑ j : Fin χ,
        ((Real.sqrt (lam i) * Real.sqrt (lam j) : ℝ) : ℂ) *
          ⟪l i, (P a).toEuclideanLin (l j)⟫_ℂ *
          ⟪r i, (P b).toEuclideanLin (r j)⟫_ℂ := by
  rw [correlationMatrix_apply, hψ, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hkron : (P a ⊗ₖ P b).toEuclideanLin (Cslib.Quantum.prodState (l j) (r j)) =
      Cslib.Quantum.prodState ((P a).toEuclideanLin (l j)) ((P b).toEuclideanLin (r j)) := by
    ext p
    simpa [Matrix.toLpLin_apply, Cslib.Quantum.prodState_apply] using
      congr_fun (Cslib.Quantum.kronecker_mulVec_prodState (P a) (P b) (l j) (r j)) p
  rw [hkron, Cslib.Quantum.inner_prodState, Complex.ofReal_mul]
  ring

/-- The diagonal Schmidt weight matrix `Λ_Ψ` (`main.tex:477`) on `Fin χ × Fin χ`. -/
@[expose] def schmidtWeightMatrix {χ : ℕ} (lam : Fin χ → ℝ) :
    Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℂ :=
  Matrix.diagonal fun p ↦ ((Real.sqrt (lam p.1) * Real.sqrt (lam p.2) : ℝ) : ℂ)

/-- Entry evaluation of `schmidtWeightMatrix`. -/
theorem schmidtWeightMatrix_apply {χ : ℕ} (lam : Fin χ → ℝ) (p q : Fin χ × Fin χ) :
    schmidtWeightMatrix lam p q =
      if p = q then ((Real.sqrt (lam p.1) * Real.sqrt (lam p.2) : ℝ) : ℂ) else 0 := by
  simp [schmidtWeightMatrix, Matrix.diagonal_apply]

/-- `schmidtWeightMatrix lam` is invertible whenever all Schmidt weights `lam i` are positive. -/
theorem isUnit_schmidtWeightMatrix {χ : ℕ} {lam : Fin χ → ℝ} (hlam : ∀ i, 0 < lam i) :
    IsUnit (schmidtWeightMatrix lam) := by
  rw [schmidtWeightMatrix, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  intro p _
  exact_mod_cast (mul_pos (Real.sqrt_pos.mpr (hlam p.1)) (Real.sqrt_pos.mpr (hlam p.2))).ne'

/-- **Unitary factorization of the full correlation matrix** (Appendix C, `main.tex:477-500`):
for a bipartite state with Schmidt decomposition on extended orthonormal bases `l, r`,
`T = d • (U_L * Λ_Ψ * U_R)` where `U_L` and `U_R` are unitary. -/
theorem correlationMatrix_unitary_factorization
    {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : κ → Matrix (Fin d) (Fin d) ℂ} {idIdx : κ}
    (hP : IsHermitianOperatorBasis P idIdx)
    {χ : ℕ} (hχ : χ ≤ d) {ψ : EuclideanSpace ℂ (Fin d × Fin d)}
    {lam : Fin χ → ℝ} {l r : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))}
    (hψ : ψ = ∑ i : Fin χ, (Real.sqrt (lam i) : ℂ) •
      Cslib.Quantum.prodState (l (Fin.castLE hχ i)) (r (Fin.castLE hχ i))) :
    let Λ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
      Matrix.diagonal fun p ↦
        if h1 : p.1.val < χ then
          if h2 : p.2.val < χ then
            ((Real.sqrt (lam ⟨p.1.val, h1⟩) * Real.sqrt (lam ⟨p.2.val, h2⟩) : ℝ) : ℂ)
          else 0
        else 0
    correlationMatrix P ψ =
      (d : ℂ) • (leftUnitaryMatrix P l * Λ * rightUnitaryMatrix P r) := by
  intro Λ
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : IsEmpty κ := Fintype.card_eq_zero_iff.mp (by simp [hP.card_eq])
    exact Subsingleton.elim _ _
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hsqrt_cancel : (d : ℂ) * (((Real.sqrt d : ℝ) : ℂ)⁻¹ * ((Real.sqrt d : ℝ) : ℂ)⁻¹) = 1 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le, Complex.ofReal_natCast]
    exact mul_inv_cancel₀ (by exact_mod_cast hd_pos.ne')
  ext a b
  rw [correlationMatrix_apply_of_schmidt P hψ a b]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, leftUnitaryMatrix_apply,
    rightUnitaryMatrix_apply, Λ, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fintype.sum_prod_type, Fintype.card_fin]
  have hrew :
      (d : ℂ) * ∑ i : Fin d, ∑ j : Fin d,
        (((Real.sqrt d : ℝ) : ℂ)⁻¹ * ⟪l j, (P a).toEuclideanLin (l i)⟫_ℂ *
          (if h1 : i.val < χ then
            if h2 : j.val < χ then
              ((Real.sqrt (lam ⟨i.val, h1⟩) * Real.sqrt (lam ⟨j.val, h2⟩) : ℝ) : ℂ)
            else 0
          else 0)) *
        (((Real.sqrt d : ℝ) : ℂ)⁻¹ * ⟪r j, (P b).toEuclideanLin (r i)⟫_ℂ) =
      ∑ i : Fin d, ∑ j : Fin d,
        if h1 : i.val < χ then
          if h2 : j.val < χ then
            ((Real.sqrt (lam ⟨i.val, h1⟩) * Real.sqrt (lam ⟨j.val, h2⟩) : ℝ) : ℂ) *
              ⟪l j, (P a).toEuclideanLin (l i)⟫_ℂ *
              ⟪r j, (P b).toEuclideanLin (r i)⟫_ℂ
          else 0
        else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h1 h2
    · calc
        (d : ℂ) * ((((Real.sqrt d : ℝ) : ℂ)⁻¹ * ⟪l j, (P a).toEuclideanLin (l i)⟫_ℂ *
            ((Real.sqrt (lam ⟨i.val, h1⟩) * Real.sqrt (lam ⟨j.val, h2⟩) : ℝ) : ℂ)) *
          (((Real.sqrt d : ℝ) : ℂ)⁻¹ * ⟪r j, (P b).toEuclideanLin (r i)⟫_ℂ))
          = ((d : ℂ) * (((Real.sqrt d : ℝ) : ℂ)⁻¹ * ((Real.sqrt d : ℝ) : ℂ)⁻¹)) *
              (((Real.sqrt (lam ⟨i.val, h1⟩) * Real.sqrt (lam ⟨j.val, h2⟩) : ℝ) : ℂ) *
                ⟪l j, (P a).toEuclideanLin (l i)⟫_ℂ *
                ⟪r j, (P b).toEuclideanLin (r i)⟫_ℂ) := by ring
        _ = _ := by rw [hsqrt_cancel, one_mul]
    · ring
    · ring
  rw [hrew]
  -- Swap dummy indices `i ↔ j` and restrict sums to `Fin χ`.
  have hdite_sum (g : (i : Fin d) → i.val < χ → ℂ) :
      (∑ i : Fin d, if h : i.val < χ then g i h else 0) =
        ∑ i : Fin χ, g (Fin.castLE hχ i) i.isLt := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ i.val < χ)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ i.val < χ),
        (if h : i.val < χ then g i h else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦
        dite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hi).2
    rw [hzero, add_zero]
    refine (Finset.sum_nbij (fun i : Fin χ ↦ Fin.castLE hχ i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun a _ b _ hab ↦ Fin.ext (by simpa [Fin.castLE] using hab))
      (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, by ext; rfl⟩)
      (fun i _ ↦ by simp [i.isLt])).symm
  have houter :
      (∑ i : Fin d, ∑ j : Fin d,
        if h1 : i.val < χ then
          if h2 : j.val < χ then
            ((Real.sqrt (lam ⟨i.val, h1⟩) * Real.sqrt (lam ⟨j.val, h2⟩) : ℝ) : ℂ) *
              ⟪l j, (P a).toEuclideanLin (l i)⟫_ℂ *
              ⟪r j, (P b).toEuclideanLin (r i)⟫_ℂ
          else 0
        else 0) =
      ∑ i : Fin χ, ∑ j : Fin χ,
        ((Real.sqrt (lam i) * Real.sqrt (lam j) : ℝ) : ℂ) *
          ⟪l (Fin.castLE hχ j), (P a).toEuclideanLin (l (Fin.castLE hχ i))⟫_ℂ *
          ⟪r (Fin.castLE hχ j), (P b).toEuclideanLin (r (Fin.castLE hχ i))⟫_ℂ := by
    have hsplit : ∀ i : Fin d,
        (∑ j : Fin d,
          if h1 : i.val < χ then
            if h2 : j.val < χ then
              ((Real.sqrt (lam ⟨i.val, h1⟩) * Real.sqrt (lam ⟨j.val, h2⟩) : ℝ) : ℂ) *
                ⟪l j, (P a).toEuclideanLin (l i)⟫_ℂ *
                ⟪r j, (P b).toEuclideanLin (r i)⟫_ℂ
            else 0
          else 0) =
        if h1 : i.val < χ then
          ∑ j : Fin χ,
            ((Real.sqrt (lam ⟨i.val, h1⟩) * Real.sqrt (lam j) : ℝ) : ℂ) *
              ⟪l (Fin.castLE hχ j), (P a).toEuclideanLin (l i)⟫_ℂ *
              ⟪r (Fin.castLE hχ j), (P b).toEuclideanLin (r i)⟫_ℂ
        else 0 := by
      intro i
      split_ifs with h1
      · exact hdite_sum fun j h2 ↦
          ((Real.sqrt (lam ⟨i.val, h1⟩) * Real.sqrt (lam ⟨j.val, h2⟩) : ℝ) : ℂ) *
            ⟪l j, (P a).toEuclideanLin (l i)⟫_ℂ *
            ⟪r j, (P b).toEuclideanLin (r i)⟫_ℂ
      · simp
    simp_rw [hsplit]
    exact hdite_sum fun i h1 ↦
      ∑ j : Fin χ,
        ((Real.sqrt (lam ⟨i.val, h1⟩) * Real.sqrt (lam j) : ℝ) : ℂ) *
          ⟪l (Fin.castLE hχ j), (P a).toEuclideanLin (l i)⟫_ℂ *
          ⟪r (Fin.castLE hχ j), (P b).toEuclideanLin (r i)⟫_ℂ
  rw [houter, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.ofReal_mul]
  ring

/-- **Lemma 1** (`lem: Tdecomposition`, `main.tex:238-240`, proof `main.tex:469-500`):
If a bipartite pure state `ψ` on `ℂ^d ⊗ ℂ^d` has Schmidt rank `χ`, then its full correlation
matrix `T` with respect to any Hermitian operator basis `{P_a}` has `rank(T) = χ²`. -/
theorem rank_correlationMatrix_eq_sq
    {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : κ → Matrix (Fin d) (Fin d) ℂ} {idIdx : κ}
    (hP : IsHermitianOperatorBasis P idIdx)
    (ψ : EuclideanSpace ℂ (Fin d × Fin d)) :
    (correlationMatrix P ψ).rank = (schmidtRank ψ) ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : IsEmpty κ := Fintype.card_eq_zero_iff.mp (by simp [hP.card_eq])
    have h1 : (correlationMatrix P ψ).rank = 0 := by
      rw [Matrix.rank]
      have hbot : (correlationMatrix P ψ).mulVecLin.range = ⊥ :=
        (Submodule.eq_bot_iff _).mpr fun x _ ↦ Subsingleton.elim x 0
      rw [hbot, finrank_bot]
    have h2 : schmidtRank ψ = 0 := by
      rw [schmidtRank, Matrix.rank]
      have hbot : (bipartiteMatrix ψ).mulVecLin.range = ⊥ :=
        (Submodule.eq_bot_iff _).mpr fun x _ ↦ Subsingleton.elim x 0
      rw [hbot, finrank_bot]
    rw [h1, h2]; norm_num
  set χ := schmidtRank ψ
  obtain ⟨lam, l₀, r₀, hlam, hl₀, hr₀, _, hψ⟩ := exists_schmidtDecomposition ψ
  have hχ : χ ≤ d := by
    have h := Matrix.rank_le_width (bipartiteMatrix ψ)
    simpa [χ, schmidtRank] using h
  -- Extend orthonormal families `l₀, r₀` to orthonormal bases `l, r` of `ℂ^d`.
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) = Fintype.card (Fin d) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  let s : Set (Fin d) := {i : Fin d | i.val < χ}
  let vl : Fin d → EuclideanSpace ℂ (Fin d) := fun i ↦ if h : i.val < χ then l₀ ⟨i.val, h⟩ else 0
  let vr : Fin d → EuclideanSpace ℂ (Fin d) := fun i ↦ if h : i.val < χ then r₀ ⟨i.val, h⟩ else 0
  have hvl : Orthonormal ℂ (s.domRestrict vl) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    have hii : s.domRestrict vl ⟨i, hi⟩ = l₀ ⟨i.val, hi⟩ := by simp [vl, show i.val < χ from hi]
    have hjj : s.domRestrict vl ⟨j, hj⟩ = l₀ ⟨j.val, hj⟩ := by simp [vl, show j.val < χ from hj]
    rw [hii, hjj, orthonormal_iff_ite.mp hl₀]
    congr 1; exact propext ⟨fun h ↦ Subtype.ext (Fin.ext (congr_arg (fun x : Fin χ ↦ x.val) h)),
      fun h ↦ Fin.ext (congr_arg (fun x : s ↦ x.1.val) h)⟩
  have hvr : Orthonormal ℂ (s.domRestrict vr) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    have hii : s.domRestrict vr ⟨i, hi⟩ = r₀ ⟨i.val, hi⟩ := by simp [vr, show i.val < χ from hi]
    have hjj : s.domRestrict vr ⟨j, hj⟩ = r₀ ⟨j.val, hj⟩ := by simp [vr, show j.val < χ from hj]
    rw [hii, hjj, orthonormal_iff_ite.mp hr₀]
    congr 1; exact propext ⟨fun h ↦ Subtype.ext (Fin.ext (congr_arg (fun x : Fin χ ↦ x.val) h)),
      fun h ↦ Fin.ext (congr_arg (fun x : s ↦ x.1.val) h)⟩
  obtain ⟨l, hl_ext⟩ := hvl.exists_orthonormalBasis_extension_of_card_eq hfin
  obtain ⟨r, hr_ext⟩ := hvr.exists_orthonormalBasis_extension_of_card_eq hfin
  have hψ' : ψ = ∑ i : Fin χ, (Real.sqrt (lam i) : ℂ) •
      Cslib.Quantum.prodState (l (Fin.castLE hχ i)) (r (Fin.castLE hχ i)) := by
    rw [hψ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hli : l (Fin.castLE hχ i) = l₀ i := by
      have h := hl_ext (Fin.castLE hχ i) i.isLt
      simpa [vl, i.isLt] using h
    have hri : r (Fin.castLE hχ i) = r₀ i := by
      have h := hr_ext (Fin.castLE hχ i) i.isLt
      simpa [vr, i.isLt] using h
    rw [hli, hri]
  have hfact := correlationMatrix_unitary_factorization hP hχ hψ'
  dsimp only at hfact
  set Λ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    Matrix.diagonal fun p ↦
      if h1 : p.1.val < χ then
        if h2 : p.2.val < χ then
          ((Real.sqrt (lam ⟨p.1.val, h1⟩) * Real.sqrt (lam ⟨p.2.val, h2⟩) : ℝ) : ℂ)
        else 0
      else 0
  have hUL := hP.leftUnitaryMatrix_mem_unitaryGroup l
  have hUR_base := hP.leftUnitaryMatrix_mem_unitaryGroup r
  have hUR_mul : rightUnitaryMatrix P r * (rightUnitaryMatrix P r)ᴴ = 1 := by
    ext p q
    have h := congr_fun (congr_fun hUR_base.2 q) p
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      rightUnitaryMatrix_apply, leftUnitaryMatrix_apply] at h ⊢
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte] at h ⊢
      rw [← h]
      refine Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
    · have hqp : q ≠ p := Ne.symm hpq
      simp only [hpq, hqp, ↓reduceIte] at h ⊢
      rw [← h]
      refine Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  have hUL_inj : Function.Injective (leftUnitaryMatrix P l).mulVecLin := by
    intro x y hxy
    have h := congr_arg ((leftUnitaryMatrix P l)ᴴ *ᵥ ·) hxy
    simpa [Matrix.mulVec_mulVec, hUL.2] using h
  have hUR_surj : Function.Surjective (rightUnitaryMatrix P r).mulVecLin := fun y ↦
    ⟨(rightUnitaryMatrix P r)ᴴ *ᵥ y, by simp [Matrix.mulVec_mulVec, hUR_mul]⟩
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [hfact, rank_smul_of_ne_zero _ hd_ne, Matrix.mul_assoc,
    rank_mul_of_inj hUL_inj, rank_mul_of_surj hUR_surj]
  have hΛrank : Λ.rank = (Finset.univ.filter fun p : Fin d × Fin d ↦
      p.1.val < χ ∧ p.2.val < χ).card := by
    have h := Matrix.rank_diagonal (fun p : Fin d × Fin d ↦
      if h1 : p.1.val < χ then
        if h2 : p.2.val < χ then
          ((Real.sqrt (lam ⟨p.1.val, h1⟩) * Real.sqrt (lam ⟨p.2.val, h2⟩) : ℝ) : ℂ)
        else 0
      else 0)
    rw [Fintype.card_subtype] at h
    rw [h]
    congr 1
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h1 h2
    · simp only [ne_eq, Complex.ofReal_eq_zero, mul_eq_zero, not_or, h1, h2, and_self, iff_true]
      exact ⟨(Real.sqrt_pos.mpr (hlam _)).ne', (Real.sqrt_pos.mpr (hlam _)).ne'⟩
    · simp [h1, h2]
    · simp [h1]
  rw [hΛrank]
  have hcard : (Finset.univ.filter fun p : Fin d × Fin d ↦ p.1.val < χ ∧ p.2.val < χ).card =
      χ ^ 2 := by
    have hbij : (Finset.univ.filter fun p : Fin d × Fin d ↦ p.1.val < χ ∧ p.2.val < χ) =
        Finset.image (fun p : Fin χ × Fin χ ↦ (Fin.castLE hχ p.1, Fin.castLE hχ p.2))
          Finset.univ := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hi, hj⟩
        exact ⟨(⟨i.val, hi⟩, ⟨j.val, hj⟩), by simp [Fin.castLE]⟩
      · rintro ⟨⟨a, b⟩, rfl, rfl⟩
        exact ⟨a.isLt, b.isLt⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b hab ↦ by
      rcases Prod.mk.inj hab with ⟨h1, h2⟩
      exact Prod.ext (Fin.ext (by simpa [Fin.castLE] using h1))
        (Fin.ext (by simpa [Fin.castLE] using h2))),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  exact hcard

/-- Principal submatrix bound (`main.tex:246`): `rank(T_S) ≤ rank(T) = χ²`. -/
theorem rank_projectedCM_le_sq
    {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : κ → Matrix (Fin d) (Fin d) ℂ} {idIdx : κ}
    (hP : IsHermitianOperatorBasis P idIdx)
    (ψ : EuclideanSpace ℂ (Fin d × Fin d)) (S : Finset κ) :
    (projectedCM P ψ S).rank ≤ (schmidtRank ψ) ^ 2 := by
  rw [← rank_correlationMatrix_eq_sq hP ψ]
  exact Matrix.rank_submatrix_le _ _ _

/-- **Schmidt-number certification criterion** (`main.tex:246`): observing `rank(T_S) > k²`
certifies that the Schmidt rank of `ψ` exceeds `k`. -/
theorem schmidtRank_gt_of_rank_projectedCM_gt
    {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : κ → Matrix (Fin d) (Fin d) ℂ} {idIdx : κ}
    (hP : IsHermitianOperatorBasis P idIdx)
    (ψ : EuclideanSpace ℂ (Fin d × Fin d)) (S : Finset κ) {k : ℕ}
    (hgt : k ^ 2 < (projectedCM P ψ S).rank) :
    k < schmidtRank ψ := by
  have hle := rank_projectedCM_le_sq hP ψ S
  nlinarith


end Papers.arxiv_2601_11040
