module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Semrl, "Order embeddings of real
   matrix domains", arXiv:2606.20126, https://arxiv.org/abs/2606.20126. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20126.RankOneAlpha
public import Papers.arxiv_2606_20126.ProjectiveSpace

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Order Embeddings on the Unit Matrix Interval `[0, I]`

Formalization of the initial unit-interval lemmas and corollaries in Section 2 of Peter Šemrl's
paper (rank preservation from continuity at `0`, complementary rank-one preservation at `I`, and
induced rank-one projection maps with ray functions `f_P`), all proved under standard Lean axioms.

## Main declarations

* `zero_le_one_symm`, `zero_mem_Icc_zero_one`, `one_mem_Icc_zero_one`, `half_one_mem_Icc_zero_one`,
  `one_sub_mem_Icc_zero_one_iff`, `proj_mem_Icc_zero_one`, `smul_proj_mem_Icc_zero_one`,
  `add_proj_mem_Icc_zero_one_of_ortho`, `half_smul_add_proj_mem_Icc_zero_one_of_ortho`:
  membership API for `Set.Icc (0 : SymmetricMatrix n) 1`.
* `strictlyLoewnerLT_zero_of_nonneg_of_rank_eq`, `isProj_of_le_one_of_rank_two`: positivity from
  full rank and orthogonal-projection rigidity for rank-two upper bounds of distinct projections.
* `lemma_nicce`, `strictlyLoewnerLT_zero_of_orderEmbedding_Icc`: injectivity, rank invariance, and
  strict positivity preservation for order embeddings on `[0, I]` continuous at `0`.
* `corollary_posle1`, `corollary_posl2`: complementary rank-one action at `I` and induced
  projection map `varphi : P_n^1 → P_n^1` with strictly increasing ray functions `f P`.

## Source correspondence

Citing `orderembedreal.tex` (`arXiv:2606.20126`, Section 2):
* Lemma `\ref{nicce}` (lines 410–434): `lemma_nicce`,
  `strictlyLoewnerLT_zero_of_orderEmbedding_Icc`.
* Corollary `\ref{posle1}` (lines 437–444): `corollary_posle1`.
* Corollary `\ref{posl2}` (lines 447–462): `corollary_posl2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20126

open Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

section UnitIntervalAPI

/-- `0 ≤ 1` in the Loewner order on `SymmetricMatrix n`. -/
theorem zero_le_one_symm {n : ℕ} : (0 : SymmetricMatrix n) ≤ 1 :=
  strictlyLoewnerLT_zero_one.le

/-- `0` lies in the closed unit matrix interval `[0, 1]`. -/
theorem zero_mem_Icc_zero_one {n : ℕ} :
    (0 : SymmetricMatrix n) ∈ Set.Icc (0 : SymmetricMatrix n) 1 :=
  Set.left_mem_Icc.mpr zero_le_one_symm

/-- `1` lies in the closed unit matrix interval `[0, 1]`. -/
theorem one_mem_Icc_zero_one {n : ℕ} :
    (1 : SymmetricMatrix n) ∈ Set.Icc (0 : SymmetricMatrix n) 1 :=
  Set.right_mem_Icc.mpr zero_le_one_symm

private lemma smul_nonneg_symm {n : ℕ} {X : SymmetricMatrix n} (hX : 0 ≤ X) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t • X := by
  rw [symm_le_iff, coe_smul_symm, coe_zero_symm, sub_zero]
  exact (by simpa using symm_le_iff.mp hX : (X : Matrix (Fin n) (Fin n) ℝ).PosSemidef).smul ht

private lemma smul_le_smul_of_nonneg_left {n : ℕ} {X : SymmetricMatrix n} (hX : 0 ≤ X)
    {a b : ℝ} (hab : a ≤ b) : a • X ≤ b • X := by
  rw [symm_le_iff, coe_smul_symm, coe_smul_symm, ← sub_smul]
  exact (by simpa using symm_le_iff.mp hX : (X : Matrix (Fin n) (Fin n) ℝ).PosSemidef).smul
    (sub_nonneg.mpr hab)

private lemma smul_le_smul_of_nonneg_right {n : ℕ} {X Y : SymmetricMatrix n} (hXY : X ≤ Y)
    {t : ℝ} (ht : 0 ≤ t) : t • X ≤ t • Y := by
  rw [symm_le_iff, coe_smul_symm, coe_smul_symm, ← smul_sub]
  exact (symm_le_iff.mp hXY).smul ht

/-- If `X ∈ [0, 1]` and `t ∈ [0, 1]`, then `t • X ∈ [0, 1]`. -/
theorem smul_mem_Icc_zero_one {n : ℕ} {X : SymmetricMatrix n}
    (hX : X ∈ Set.Icc (0 : SymmetricMatrix n) 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t • X ∈ Set.Icc (0 : SymmetricMatrix n) 1 :=
  ⟨smul_nonneg_symm hX.1 ht.1, (smul_le_smul_of_nonneg_left hX.1 ht.2).trans (by simpa using hX.2)⟩

/-- `(1 / 2) • 1` lies in the closed unit matrix interval `[0, 1]`. -/
theorem half_one_mem_Icc_zero_one {n : ℕ} :
    ((1 / 2 : ℝ) • (1 : SymmetricMatrix n)) ∈ Set.Icc (0 : SymmetricMatrix n) 1 :=
  smul_mem_Icc_zero_one one_mem_Icc_zero_one ⟨by norm_num, by norm_num⟩

/-- `1 - X ∈ [0, 1]` if and only if `X ∈ [0, 1]`. -/
theorem one_sub_mem_Icc_zero_one_iff {n : ℕ} {X : SymmetricMatrix n} :
    1 - X ∈ Set.Icc (0 : SymmetricMatrix n) 1 ↔ X ∈ Set.Icc (0 : SymmetricMatrix n) 1 := by
  simp only [Set.mem_Icc, sub_nonneg, sub_le_self_iff]
  exact and_comm

/-- Every rank-one projection `P ∈ P_n^1` lies in `[0, 1]`. -/
theorem proj_mem_Icc_zero_one {n : ℕ} (P : RankOneProj n) :
    P.1 ∈ Set.Icc (0 : SymmetricMatrix n) 1 :=
  ⟨P.2.nonneg, P.2.le_one⟩

/-- For `P ∈ P_n^1` and `t ∈ [0, 1]`, `t • P ∈ [0, 1]`. -/
theorem smul_proj_mem_Icc_zero_one {n : ℕ} (P : RankOneProj n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t • P.1 ∈ Set.Icc (0 : SymmetricMatrix n) 1 :=
  smul_mem_Icc_zero_one (proj_mem_Icc_zero_one P) ht

private lemma le_one_of_sq_eq_self {n : ℕ} {M : SymmetricMatrix n}
    (hM : (M : Matrix (Fin n) (Fin n) ℝ) * M = M) : M ≤ 1 := by
  rw [symm_le_iff, coe_one_symm]
  let MM : Matrix (Fin n) (Fin n) ℝ := M
  have hidem : (1 - MM) * (1 - MM) = 1 - MM := by
    calc (1 - MM) * (1 - MM)
      _ = 1 - MM - MM + MM * MM := by noncomm_ring
      _ = 1 - MM := by rw [hM]; abel
  have hsym : (1 - MM).IsHermitian := Matrix.isHermitian_one.sub (symm_isHermitian M)
  have h2 : (1 : Matrix (Fin n) (Fin n) ℝ) - MM = (1 - MM)ᴴ * (1 - MM) := by
    rw [hsym.eq, hidem]
  change ((1 : Matrix (Fin n) (Fin n) ℝ) - MM).PosSemidef
  rw [h2]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma mul_symm_eq_zero_of_mul_eq_zero {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : (A : Matrix (Fin n) (Fin n) ℝ) * B = 0) :
    (B : Matrix (Fin n) (Fin n) ℝ) * A = 0 := by
  have hT := congr_arg Matrix.transpose hAB
  rwa [Matrix.transpose_mul, Matrix.transpose_zero, (symm_isSymm A).eq, (symm_isSymm B).eq] at hT

/-- For orthogonal rank-one projections `P ⊥ Q`, their sum `P + Q` lies in `[0, 1]`. -/
theorem add_proj_mem_Icc_zero_one_of_ortho {n : ℕ} {P Q : RankOneProj n}
    (hPQ : AreOrthogonalProj P Q) :
    P.1 + Q.1 ∈ Set.Icc (0 : SymmetricMatrix n) 1 := by
  refine ⟨add_nonneg P.2.nonneg Q.2.nonneg, le_one_of_sq_eq_self ?_⟩
  have h1 : (P.1 : Matrix (Fin n) (Fin n) ℝ) * Q.1 = 0 := areOrthogonalProj_iff.mp hPQ
  have h2 : (Q.1 : Matrix (Fin n) (Fin n) ℝ) * P.1 = 0 := mul_symm_eq_zero_of_mul_eq_zero h1
  rw [coe_add_symm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    (isRankOneProj_iff.mp P.2).1, (isRankOneProj_iff.mp Q.2).1, h1, h2, add_zero, zero_add]

/-- For orthogonal rank-one projections `P ⊥ Q`, `(1 / 2) • P + Q` lies in `[0, 1]`. -/
theorem half_smul_add_proj_mem_Icc_zero_one_of_ortho {n : ℕ} {P Q : RankOneProj n}
    (hPQ : AreOrthogonalProj P Q) :
    (1 / 2 : ℝ) • P.1 + Q.1 ∈ Set.Icc (0 : SymmetricMatrix n) 1 := by
  have hhalf : (1 / 2 : ℝ) • P.1 ∈ Set.Icc (0 : SymmetricMatrix n) 1 :=
    smul_proj_mem_Icc_zero_one P ⟨by norm_num, by norm_num⟩
  refine ⟨add_nonneg hhalf.1 Q.2.nonneg, ?_⟩
  have hsmul : (1 / 2 : ℝ) • P.1 ≤ P.1 :=
    (smul_le_smul_of_nonneg_left P.2.nonneg (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
      (one_smul ℝ P.1)
  have hle : (1 / 2 : ℝ) • P.1 + Q.1 ≤ P.1 + Q.1 := add_le_add hsmul le_rfl
  exact hle.trans (add_proj_mem_Icc_zero_one_of_ortho hPQ).2

/-- For orthogonal rank-one projections `P ⊥ Q`, `(1 / 2) • (P + Q)` lies in `[0, 1]`. -/
theorem half_sum_proj_mem_Icc_zero_one_of_ortho {n : ℕ} {P Q : RankOneProj n}
    (hPQ : AreOrthogonalProj P Q) :
    (1 / 2 : ℝ) • (P.1 + Q.1) ∈ Set.Icc (0 : SymmetricMatrix n) 1 :=
  smul_mem_Icc_zero_one (add_proj_mem_Icc_zero_one_of_ortho hPQ) ⟨by norm_num, by norm_num⟩

/-- If `0 ≤ X` in `S_n` and `rank X = n`, then `0 < X` in the strict Loewner order. -/
theorem strictlyLoewnerLT_zero_of_nonneg_of_rank_eq {n : ℕ} {X : SymmetricMatrix n}
    (hX0 : 0 ≤ X) (hrank : (X : Matrix (Fin n) (Fin n) ℝ).rank = n) :
    StrictlyLoewnerLT 0 X := by
  have hX_pd : (X : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
    simpa using symm_le_iff.mp hX0
  rw [strictlyLoewnerLT_iff, coe_zero_symm, sub_zero, hX_pd.posDef_iff_mulVec_injective]
  change Function.Injective (X : Matrix (Fin n) (Fin n) ℝ).mulVecLin
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  have hrn := LinearMap.finrank_range_add_finrank_ker (X : Matrix (Fin n) (Fin n) ℝ).mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  change (X : Matrix (Fin n) (Fin n) ℝ).rank + _ = n at hrn
  omega

private lemma symm_le_iff_dotProduct_u {n : ℕ} {A B : SymmetricMatrix n} :
    A ≤ B ↔ ∀ v : Fin n → ℝ,
      v ⬝ᵥ (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ v ≤ v ⬝ᵥ (B : Matrix (Fin n) (Fin n) ℝ) *ᵥ v := by
  rw [symm_le_iff]
  have hH : ((B : Matrix (Fin n) (Fin n) ℝ) - A).IsHermitian :=
    (symm_isHermitian B).sub (symm_isHermitian A)
  refine ⟨fun hP v ↦ ?_, fun hv ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_⟩
  · have hq := hP.dotProduct_mulVec_nonneg v
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hq
    linarith
  · simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
    linarith [hv v]

private lemma posSemidef_mulVec_eq_zero_of_dotProduct {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) {v : Fin n → ℝ}
    (hv : v ⬝ᵥ M *ᵥ v = 0) : M *ᵥ v = 0 := by
  have hH := hM.isHermitian
  have hspec := hH.spectral_theorem
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  let w : Fin n → ℝ := Uᵀ *ᵥ v
  have hstar : (star hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = Uᵀ := by
    simp [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hsum : ∑ i : Fin n, hH.eigenvalues i * w i ^ 2 = 0 := by
    have h1 : v ⬝ᵥ M *ᵥ v = ∑ i : Fin n, hH.eigenvalues i * w i ^ 2 := by
      conv_lhs => rw [hspec, Unitary.conjStarAlgAut_apply]
      rw [hstar, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose U v]
      simp [w, dotProduct, Matrix.mulVec_diagonal, mul_left_comm, sq]
    linarith
  have hterm : ∀ i : Fin n, hH.eigenvalues i * w i = 0 := fun i ↦ by
    have h0 : hH.eigenvalues i * w i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hM.eigenvalues_nonneg j) (sq_nonneg _)).mp hsum i (Finset.mem_univ i)
    rcases mul_eq_zero.mp h0 with h1 | h2
    · simp [h1]
    · simp [sq_eq_zero_iff.mp h2]
  rw [hspec, Unitary.conjStarAlgAut_apply, hstar, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) :
      Matrix (Fin n) (Fin n) ℝ) *ᵥ w = 0 := by
    ext i; simp [Matrix.mulVec_diagonal, hterm i]
  rw [hdiag, Matrix.mulVec_zero]

private lemma eq_of_isProj_of_range_eq {n : ℕ} {R S : SymmetricMatrix n}
    (hR : (R : Matrix (Fin n) (Fin n) ℝ) * R = R)
    (hS : (S : Matrix (Fin n) (Fin n) ℝ) * S = S)
    (hrange : LinearMap.range (R : Matrix (Fin n) (Fin n) ℝ).mulVecLin =
      LinearMap.range (S : Matrix (Fin n) (Fin n) ℝ).mulVecLin) : R = S := by
  apply ext_symm; ext i j
  have hmul : ∀ v : Fin n → ℝ,
      (R : Matrix (Fin n) (Fin n) ℝ) *ᵥ v = (S : Matrix (Fin n) (Fin n) ℝ) *ᵥ v := fun v ↦ by
    let d : Fin n → ℝ := (R : Matrix (Fin n) (Fin n) ℝ) *ᵥ v - S *ᵥ v
    have hmem : ∀ u ∈ LinearMap.range (R : Matrix (Fin n) (Fin n) ℝ).mulVecLin,
        (R : Matrix (Fin n) (Fin n) ℝ) *ᵥ u = u ∧ (S : Matrix (Fin n) (Fin n) ℝ) *ᵥ u = u := by
      rintro _ ⟨w, rfl⟩
      have huS : (R : Matrix (Fin n) (Fin n) ℝ).mulVecLin w ∈
          LinearMap.range (S : Matrix (Fin n) (Fin n) ℝ).mulVecLin :=
        hrange ▸ ⟨w, rfl⟩
      rcases huS with ⟨z, hz⟩
      refine ⟨?_, ?_⟩
      · rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hR]
      · rw [← hz, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hS]
    have hd_mem : d ∈ LinearMap.range (R : Matrix (Fin n) (Fin n) ℝ).mulVecLin :=
      Submodule.sub_mem _ ⟨v, rfl⟩ (hrange ▸ ⟨v, rfl⟩)
    have hd_dot : d ⬝ᵥ d = 0 := by
      have hRd : (R : Matrix (Fin n) (Fin n) ℝ) *ᵥ d = d := (hmem d hd_mem).1
      have hSd : (S : Matrix (Fin n) (Fin n) ℝ) *ᵥ d = d := (hmem d hd_mem).2
      have h1 : (R : Matrix (Fin n) (Fin n) ℝ) *ᵥ ((R : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) =
          (R : Matrix (Fin n) (Fin n) ℝ) *ᵥ v := by
        rw [Matrix.mulVec_mulVec, hR]
      have h2 : (S : Matrix (Fin n) (Fin n) ℝ) *ᵥ ((S : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) =
          (S : Matrix (Fin n) (Fin n) ℝ) *ᵥ v := by
        rw [Matrix.mulVec_mulVec, hS]
      have hsymR : ((R : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) ⬝ᵥ d =
          v ⬝ᵥ ((R : Matrix (Fin n) (Fin n) ℝ) *ᵥ d) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec]
        conv_lhs => rw [← (symm_isSymm R).eq]
        rw [Matrix.vecMul_transpose, dotProduct_comm]
      have hsymS : ((S : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) ⬝ᵥ d =
          v ⬝ᵥ ((S : Matrix (Fin n) (Fin n) ℝ) *ᵥ d) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec]
        conv_lhs => rw [← (symm_isSymm S).eq]
        rw [Matrix.vecMul_transpose, dotProduct_comm]
      calc d ⬝ᵥ d
        _ = ((R : Matrix (Fin n) (Fin n) ℝ) *ᵥ v - S *ᵥ v) ⬝ᵥ d := rfl
        _ = ((R : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) ⬝ᵥ d - (S *ᵥ v) ⬝ᵥ d := by rw [sub_dotProduct]
        _ = v ⬝ᵥ ((R : Matrix (Fin n) (Fin n) ℝ) *ᵥ d) -
              v ⬝ᵥ ((S : Matrix (Fin n) (Fin n) ℝ) *ᵥ d) := by rw [hsymR, hsymS]
        _ = 0 := by rw [hRd, hSd, sub_self]
    have hd0 : d = 0 := by
      ext k
      have hsum : ∑ m : Fin n, d m ^ 2 = 0 := by simpa [dotProduct, sq] using hd_dot
      have hle := Finset.single_le_sum (fun m _ ↦ sq_nonneg (d m)) (Finset.mem_univ k)
      rw [hsum] at hle
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg (d k)))
    exact sub_eq_zero.mp hd0
  simpa [Matrix.mulVec_single] using congr_fun (hmul (Pi.single j 1)) i

/-- If `R₁ ≠ R₂` in `P_n^1` satisfy `R₁, R₂ ≤ M ≤ 1` and `rank M = 2`, then `M` is an orthogonal
projection of rank `2` with `Im M = Im R₁ ⊔ Im R₂`. -/
theorem isProj_of_le_one_of_rank_two {n : ℕ} {R₁ R₂ : RankOneProj n} (hne : R₁ ≠ R₂)
    {M : SymmetricMatrix n} (h₁ : R₁.1 ≤ M) (h₂ : R₂.1 ≤ M) (hM1 : M ≤ 1)
    (hrank : (M : Matrix (Fin n) (Fin n) ℝ).rank = 2) :
    (M : Matrix (Fin n) (Fin n) ℝ) * M = M ∧
      LinearMap.range (M : Matrix (Fin n) (Fin n) ℝ).mulVecLin =
        LinearMap.range (R₁.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ⊔
          LinearMap.range (R₂.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin := by
  have hr1 : LinearMap.range (R₁.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ≤
      LinearMap.range (M : Matrix (Fin n) (Fin n) ℝ).mulVecLin :=
    (lemma_trvtrv R₁.2.nonneg h₁).1
  have hr2 : LinearMap.range (R₂.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ≤
      LinearMap.range (M : Matrix (Fin n) (Fin n) ℝ).mulVecLin :=
    (lemma_trvtrv R₂.2.nonneg h₂).1
  have hsup_le : LinearMap.range (R₁.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ⊔
      LinearMap.range (R₂.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ≤
      LinearMap.range (M : Matrix (Fin n) (Fin n) ℝ).mulVecLin :=
    sup_le hr1 hr2
  have hrange_ne : LinearMap.range (R₁.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ≠
      LinearMap.range (R₂.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin := fun heq ↦
    hne (Subtype.ext (eq_of_isProj_of_range_eq
      (isRankOneProj_iff.mp R₁.2).1 (isRankOneProj_iff.mp R₂.2).1 heq))
  have hinf_bot : LinearMap.range (R₁.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ⊓
      LinearMap.range (R₂.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin = ⊥ := by
    by_contra hne_bot
    have hpos : 0 < Module.finrank ℝ ↥(LinearMap.range (R₁.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ⊓
        LinearMap.range (R₂.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin) :=
      Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hne_bot)
    have hle1 : Module.finrank ℝ ↥(LinearMap.range (R₁.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ⊓
        LinearMap.range (R₂.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin) ≤ 1 := by
      calc Module.finrank ℝ ↥(LinearMap.range (R₁.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ⊓
          LinearMap.range (R₂.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin)
        _ ≤ Module.finrank ℝ (LinearMap.range (R₁.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin) :=
            Submodule.finrank_mono inf_le_left
        _ = 1 := (isRankOneProj_iff.mp R₁.2).2
    have heq1 : LinearMap.range (R₁.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ⊓
        LinearMap.range (R₂.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin =
        LinearMap.range (R₁.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (by
        have hr : Module.finrank ℝ
            (LinearMap.range (R₁.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin) = 1 :=
          (isRankOneProj_iff.mp R₁.2).2
        omega)
    have hle_12 : LinearMap.range (R₁.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ≤
        LinearMap.range (R₂.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin :=
      heq1 ▸ inf_le_right
    exact hrange_ne (Submodule.eq_of_le_of_finrank_eq hle_12 (by
      have h1 : Module.finrank ℝ
          (LinearMap.range (R₁.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin) = 1 :=
        (isRankOneProj_iff.mp R₁.2).2
      have h2 : Module.finrank ℝ
          (LinearMap.range (R₂.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin) = 1 :=
        (isRankOneProj_iff.mp R₂.2).2
      omega))
  have hfin_sup : Module.finrank ℝ
      ↥(LinearMap.range (R₁.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ⊔
        LinearMap.range (R₂.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin) = 2 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (R₁.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin)
      (LinearMap.range (R₂.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin)
    rw [hinf_bot, finrank_bot, add_zero] at h
    have hr1_eq : Module.finrank ℝ
        (LinearMap.range (R₁.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin) = 1 :=
      (isRankOneProj_iff.mp R₁.2).2
    have hr2_eq : Module.finrank ℝ
        (LinearMap.range (R₂.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin) = 1 :=
      (isRankOneProj_iff.mp R₂.2).2
    omega
  have hrange_eq : LinearMap.range (M : Matrix (Fin n) (Fin n) ℝ).mulVecLin =
      LinearMap.range (R₁.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ⊔
        LinearMap.range (R₂.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin :=
    (Submodule.eq_of_le_of_finrank_eq hsup_le (by
      change _ = Module.finrank ℝ (LinearMap.range (M : Matrix (Fin n) (Fin n) ℝ).mulVecLin)
      rw [hfin_sup]; exact hrank.symm)).symm
  refine ⟨?_, hrange_eq⟩
  have hfix_of_le : ∀ {R : RankOneProj n}, R.1 ≤ M →
      ∀ u ∈ LinearMap.range (R.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin,
        (M : Matrix (Fin n) (Fin n) ℝ) *ᵥ u = u := by
    intro R hRM u ⟨w, hw⟩
    have hRu : (R.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ u = u := by
      rw [← hw, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, (isRankOneProj_iff.mp R.2).1]
    have h1 := symm_le_iff_dotProduct_u.mp hRM u
    have h2 := symm_le_iff_dotProduct_u.mp hM1 u
    rw [hRu] at h1
    rw [coe_one_symm, Matrix.one_mulVec] at h2
    have hdot0 : u ⬝ᵥ (((1 : SymmetricMatrix n) - M : SymmetricMatrix n) :
        Matrix (Fin n) (Fin n) ℝ) *ᵥ u = 0 := by
      rw [coe_sub_symm, coe_one_symm, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      linarith
    have hps : (((1 : SymmetricMatrix n) - M : SymmetricMatrix n) :
        Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
      simpa using symm_le_iff.mp hM1
    have hsub0 := posSemidef_mulVec_eq_zero_of_dotProduct hps hdot0
    rw [coe_sub_symm, coe_one_symm, Matrix.sub_mulVec, Matrix.one_mulVec] at hsub0
    exact (sub_eq_zero.mp hsub0).symm
  have hfix_range : ∀ u ∈ LinearMap.range (M : Matrix (Fin n) (Fin n) ℝ).mulVecLin,
      (M : Matrix (Fin n) (Fin n) ℝ) *ᵥ u = u := by
    intro u hu
    rw [hrange_eq, Submodule.mem_sup] at hu
    rcases hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    rw [Matrix.mulVec_add, hfix_of_le h₁ u₁ hu₁, hfix_of_le h₂ u₂ hu₂]
  ext i j
  have hm := hfix_range ((M : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single j 1) ⟨Pi.single j 1, rfl⟩
  rw [Matrix.mulVec_mulVec] at hm
  simpa [Matrix.mulVec_single] using congr_fun hm i

end UnitIntervalAPI

section LemmaNicceAndRankOneMaps

private noncomputable def specConjugate {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) (d : Fin n → ℝ) : SymmetricMatrix n :=
  symmOf
    (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hX.eigenvectorUnitary
      (Matrix.diagonal d))
    (by
      have hD : (Matrix.diagonal d).IsHermitian := Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ rfl
      rw [Matrix.IsHermitian, Unitary.conjStarAlgAut_apply, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
        hD.eq]
      simp [Matrix.mul_assoc])

private lemma coe_specConjugate {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) (d : Fin n → ℝ) :
    (specConjugate hX d : Matrix (Fin n) (Fin n) ℝ) =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hX.eigenvectorUnitary
        (Matrix.diagonal d) :=
  rfl

private lemma specConjugate_eigenvalues {n : ℕ} (X : SymmetricMatrix n) :
    specConjugate (symm_isHermitian X) (symm_isHermitian X).eigenvalues = X := by
  apply ext_symm; rw [coe_specConjugate]
  have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ (symm_isHermitian X).eigenvalues) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (symm_isHermitian X).eigenvalues := by
    ext i j; simp
  rw [← hdiag, ← (symm_isHermitian X).spectral_theorem]

private lemma specConjugate_mono {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian)
    {d₁ d₂ : Fin n → ℝ} (hd : ∀ i, d₁ i ≤ d₂ i) :
    specConjugate hX d₁ ≤ specConjugate hX d₂ := by
  rw [symm_le_iff, coe_specConjugate, coe_specConjugate, Unitary.conjStarAlgAut_apply,
    Unitary.conjStarAlgAut_apply]
  let U : Matrix (Fin n) (Fin n) ℝ := hX.eigenvectorUnitary
  have hdiff : U * Matrix.diagonal d₂ * (star hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) -
      U * Matrix.diagonal d₁ * (star hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) =
      U * Matrix.diagonal (fun i ↦ d₂ i - d₁ i) * Uᴴ := by
    rw [Matrix.star_eq_conjTranspose, ← Matrix.sub_mul, ← Matrix.mul_sub,
      Matrix.diagonal_sub]
  rw [hdiff]
  exact (Matrix.posSemidef_diagonal_iff.mpr fun i ↦
    sub_nonneg.mpr (hd i)).mul_mul_conjTranspose_same U

private lemma rank_specConjugate {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian)
    (d : Fin n → ℝ) :
    (specConjugate hX d : Matrix (Fin n) (Fin n) ℝ).rank =
      Fintype.card {i : Fin n // d i ≠ 0} := by
  classical
  rw [coe_specConjugate, Unitary.conjStarAlgAut_apply]
  let U : Matrix (Fin n) (Fin n) ℝ := hX.eigenvectorUnitary
  have hU_unit : IsUnit U :=
    ⟨⟨U, star hX.eigenvectorUnitary, hX.eigenvectorUnitary.2.2, hX.eigenvectorUnitary.2.1⟩, rfl⟩
  have hU_star_unit : IsUnit (star hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) :=
    ⟨⟨star hX.eigenvectorUnitary, U, hX.eigenvectorUnitary.2.1, hX.eigenvectorUnitary.2.2⟩, rfl⟩
  have hmul_left : ∀ A : Matrix (Fin n) (Fin n) ℝ, (U * A).rank = A.rank := fun A ↦ by
    let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
      LinearEquiv.ofBijective U.mulVecLin
        ⟨fun v₁ v₂ hv ↦ by
          have hv' : U *ᵥ v₁ = U *ᵥ v₂ := hv
          have := congr_arg (fun w ↦ (U⁻¹) *ᵥ w) hv'
          rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU_unit),
            Matrix.one_mulVec, Matrix.one_mulVec] at this,
         fun w ↦ ⟨U⁻¹ *ᵥ w, by
          rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU_unit),
            Matrix.one_mulVec]⟩⟩
    rw [Matrix.rank, Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp]
    exact LinearEquiv.finrank_map_eq e _
  have hmul_right : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      (A * (star hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)).rank = A.rank := fun A ↦ by
    have hsurj : Function.Surjective
        (star hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).mulVecLin := fun w ↦
      ⟨(star hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)⁻¹ *ᵥ w, by
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU_star_unit),
          Matrix.one_mulVec]⟩
    rw [Matrix.rank, Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]
  rw [hmul_right, hmul_left, Matrix.rank_diagonal]

private lemma eigenvalues_mem_Icc_of_mem_Icc {n : ℕ} {X : SymmetricMatrix n}
    (hX : X ∈ Set.Icc (0 : SymmetricMatrix n) 1) (i : Fin n) :
    (symm_isHermitian X).eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ (symm_isHermitian X).eigenvalues i :=
    (by simpa using symm_le_iff.mp hX.1 :
      (X : Matrix (Fin n) (Fin n) ℝ).PosSemidef).eigenvalues_nonneg i
  have h1 : (symm_isHermitian X).eigenvalues i ≤ 1 := by
    let v : EuclideanSpace ℝ (Fin n) := (symm_isHermitian X).eigenvectorBasis i
    have hv1 : ‖v‖ = 1 := (symm_isHermitian X).eigenvectorBasis.orthonormal.1 i
    have hvdot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have h := real_inner_self_eq_norm_sq v
      rw [hv1, one_pow, EuclideanSpace.inner_eq_star_dotProduct] at h
      simpa [dotProduct] using h
    have hmul : (X : Matrix (Fin n) (Fin n) ℝ) *ᵥ v.ofLp =
        (symm_isHermitian X).eigenvalues i • v.ofLp :=
      (symm_isHermitian X).mulVec_eigenvectorBasis i
    have hq := symm_le_iff_dotProduct_u.mp hX.2 v.ofLp
    rw [hmul, dotProduct_smul, smul_eq_mul, coe_one_symm, Matrix.one_mulVec, hvdot, mul_one] at hq
    exact hq
  exact ⟨h0, h1⟩

private lemma exists_min_pos_eigenvalue_bound {n : ℕ} {A : SymmetricMatrix n} (hA0 : 0 ≤ A)
    (hrank : 0 < (A : Matrix (Fin n) (Fin n) ℝ).rank) :
    ∃ s : ℝ, 0 < s ∧ ∀ M : SymmetricMatrix n, 0 ≤ M →
      LinearMap.range (M : Matrix (Fin n) (Fin n) ℝ).mulVecLin ≤
        LinearMap.range (A : Matrix (Fin n) (Fin n) ℝ).mulVecLin →
      M ≤ s • 1 → M ≤ A := by
  classical
  let H := symm_isHermitian A
  have hA_pd : (A : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
    simpa using symm_le_iff.mp hA0
  let posSet : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < H.eigenvalues i
  have hne : posSet.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hzero : ∀ i : Fin n, H.eigenvalues i = 0 := fun i ↦ by
      have hni : i ∉ posSet := by rw [hempty]; simp
      simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hni
      exact le_antisymm hni (hA_pd.eigenvalues_nonneg i)
    have hr0 : (A : Matrix (Fin n) (Fin n) ℝ).rank = 0 := by
      rw [H.rank_eq_rank_diagonal, Matrix.rank_diagonal]
      simp [hzero]
    omega
  let s : ℝ := posSet.inf' hne H.eigenvalues
  have hs_pos : 0 < s := by
    rw [Finset.lt_inf'_iff]
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  refine ⟨s, hs_pos, fun M hM0 hrange hMs ↦ ?_⟩
  rw [symm_le_iff_dotProduct_u]; intro v
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  let b := H.eigenvectorBasis
  let y₁ : EuclideanSpace ℝ (Fin n) := ∑ i ∈ posSet, ⟪b i, y⟫_ℝ • b i
  let y₂ : EuclideanSpace ℝ (Fin n) := ∑ i ∈ Finset.univ \ posSet, ⟪b i, y⟫_ℝ • b i
  have hy_split : y₁ + y₂ = y := by
    dsimp only [y₁, y₂]
    rw [← Finset.compl_eq_univ_sdiff, Finset.sum_add_sum_compl, b.sum_repr']
  have hAy₂ : (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ y₂.ofLp = 0 := by
    have hlin : (A : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin y₂ = 0 := by
      dsimp only [y₂]
      rw [map_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [map_smul]
      have hni : i ∉ posSet := (Finset.mem_sdiff.mp hi).2
      simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hni
      have heig0 : H.eigenvalues i = 0 := le_antisymm hni (hA_pd.eigenvalues_nonneg i)
      have hbi : (A : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (b i) = 0 := PiLp.ext fun k ↦ by
        have hmul := congr_fun (H.mulVec_eigenvectorBasis i) k
        simpa [b, H, heig0, Matrix.toLpLin_apply] using hmul
      rw [hbi, smul_zero]
    ext k
    simpa [Matrix.toLpLin_apply] using
      congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp k) hlin
  have hMy₂ : (M : Matrix (Fin n) (Fin n) ℝ) *ᵥ y₂.ofLp = 0 := by
    have hM_pd : (M : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
      simpa using symm_le_iff.mp hM0
    refine posSemidef_mulVec_eq_zero_of_dotProduct hM_pd ?_
    obtain ⟨z, hz⟩ := hrange ⟨y₂.ofLp, rfl⟩
    rw [Matrix.mulVecLin_apply] at hz
    have hsymA : (A : Matrix (Fin n) (Fin n) ℝ)ᵀ = A := (symm_isSymm A).eq
    calc y₂.ofLp ⬝ᵥ (M : Matrix (Fin n) (Fin n) ℝ) *ᵥ y₂.ofLp
      _ = ((M : Matrix (Fin n) (Fin n) ℝ) *ᵥ y₂.ofLp) ⬝ᵥ y₂.ofLp := dotProduct_comm _ _
      _ = ((M : Matrix (Fin n) (Fin n) ℝ).mulVecLin y₂.ofLp) ⬝ᵥ y₂.ofLp := rfl
      _ = ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ z) ⬝ᵥ y₂.ofLp := by rw [← hz]
      _ = z ⬝ᵥ ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ y₂.ofLp) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec]
          conv_lhs => rw [← hsymA]
          rw [Matrix.vecMul_transpose, dotProduct_comm]
      _ = 0 := by rw [hAy₂, dotProduct_zero]
  have hv_M : v ⬝ᵥ (M : Matrix (Fin n) (Fin n) ℝ) *ᵥ v =
      y₁.ofLp ⬝ᵥ (M : Matrix (Fin n) (Fin n) ℝ) *ᵥ y₁.ofLp := by
    have hy_ofLp : v = y₁.ofLp + y₂.ofLp := by
      have := congr_arg WithLp.ofLp hy_split
      exact this.symm
    have hsymM : y₂.ofLp ⬝ᵥ ((M : Matrix (Fin n) (Fin n) ℝ) *ᵥ y₁.ofLp) = 0 := by
      rw [Matrix.dotProduct_mulVec]
      conv_lhs => rw [← (symm_isSymm M).eq]
      rw [Matrix.vecMul_transpose, hMy₂, zero_dotProduct]
    conv_lhs => rw [hy_ofLp]
    rw [Matrix.mulVec_add, hMy₂, add_zero, add_dotProduct, hsymM, add_zero]
  have hy₁_bound : y₁.ofLp ⬝ᵥ (M : Matrix (Fin n) (Fin n) ℝ) *ᵥ y₁.ofLp ≤
      s * (y₁.ofLp ⬝ᵥ y₁.ofLp) := by
    have hq := symm_le_iff_dotProduct_u.mp hMs y₁.ofLp
    simpa [coe_smul_symm, coe_one_symm, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul] using hq
  have hy₁_norm : y₁.ofLp ⬝ᵥ y₁.ofLp = ∑ i ∈ posSet, ⟪b i, y⟫_ℝ ^ 2 := by
    have h1 : y₁.ofLp ⬝ᵥ y₁.ofLp = ⟪y₁, y₁⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct]
    have h_inner_y1 : ⟪y₁, y₁⟫_ℝ = ∑ i ∈ posSet, ⟪b i, y⟫_ℝ ^ 2 := by
      dsimp only [y₁]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [sum_inner]
      have hcol : ∀ j : Fin n, ⟪⟪b j, y⟫_ℝ • b j, ⟪b i, y⟫_ℝ • b i⟫_ℝ =
          if i = j then ⟪b i, y⟫_ℝ ^ 2 else 0 := fun j ↦ by
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        split_ifs with hij
        · subst hij
          rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
        · rw [b.orthonormal.2 (Ne.symm hij), mul_zero, mul_zero]
      simp_rw [hcol]
      simp [Finset.sum_ite_eq, hi]
    exact h1.trans h_inner_y1
  have hv_A : v ⬝ᵥ (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ v =
      ∑ i ∈ posSet, H.eigenvalues i * ⟪b i, y⟫_ℝ ^ 2 := by
    have hinner : v ⬝ᵥ (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ v =
        ⟪y, (A : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin y⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    have hspec_sum : ⟪y, (A : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin y⟫_ℝ =
        ∑ i : Fin n, H.eigenvalues i * ⟪b i, y⟫_ℝ ^ 2 := by
      calc ⟪y, (A : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin y⟫_ℝ
        _ = ⟪∑ i : Fin n, ⟪b i, y⟫_ℝ • b i,
              (A : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (∑ j : Fin n, ⟪b j, y⟫_ℝ • b j)⟫_ℝ := by
            rw [b.sum_repr' y]
        _ = ∑ i : Fin n, ⟪⟪b i, y⟫_ℝ • b i,
              ∑ j : Fin n, (A : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (⟪b j, y⟫_ℝ • b j)⟫_ℝ := by
            rw [map_sum, sum_inner]
        _ = ∑ i : Fin n, H.eigenvalues i * ⟪b i, y⟫_ℝ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [inner_sum]
            have hcol : ∀ j : Fin n, ⟪b i, (A : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin
                (⟪b j, y⟫_ℝ • b j)⟫_ℝ = if i = j then H.eigenvalues i * ⟪b i, y⟫_ℝ else 0 :=
              fun j ↦ by
                rw [map_smul, inner_smul_right]
                have hbj : (A : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (b j) =
                    H.eigenvalues j • b j :=
                  PiLp.ext fun k ↦ by
                    simpa [b, H, Matrix.toLpLin_apply] using
                      congr_fun (H.mulVec_eigenvectorBasis j) k
                rw [hbj, inner_smul_right]
                split_ifs with hij
                · subst hij
                  rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
                · rw [b.orthonormal.2 hij, mul_zero, mul_zero]
            simp_rw [inner_smul_left, RCLike.conj_to_real, hcol]
            rw [← Finset.mul_sum, Finset.sum_ite_eq]
            simp only [Finset.mem_univ, ↓reduceIte]
            ring
    rw [hinner, hspec_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ posSet)]
    have hzero_sum : ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ posSet),
        H.eigenvalues i * ⟪b i, y⟫_ℝ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hni := (Finset.mem_filter.mp hi).2
      simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hni
      have heig0 : H.eigenvalues i = 0 := le_antisymm hni (hA_pd.eigenvalues_nonneg i)
      rw [heig0, zero_mul]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] at hzero_sum ⊢
    rw [hzero_sum, add_zero]
  have hsum_le : s * ∑ i ∈ posSet, ⟪b i, y⟫_ℝ ^ 2 ≤
      ∑ i ∈ posSet, H.eigenvalues i * ⟪b i, y⟫_ℝ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le H.eigenvalues hi) (sq_nonneg _)
  rw [hy₁_norm] at hy₁_bound
  linarith

private lemma rank_smul_symm_of_ne_zero {n : ℕ} {c : ℝ} (hc : c ≠ 0) (A : SymmetricMatrix n) :
    ((c • A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ).rank =
      (A : Matrix (Fin n) (Fin n) ℝ).rank := by
  rw [coe_smul_symm]
  have hrange : LinearMap.range (c • (A : Matrix (Fin n) (Fin n) ℝ)).mulVecLin =
      LinearMap.range (A : Matrix (Fin n) (Fin n) ℝ).mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    refine ⟨fun ⟨v, hv⟩ ↦ ⟨c • v, by rw [Matrix.mulVec_smul, hv]⟩,
      fun ⟨v, hv⟩ ↦ ⟨c⁻¹ • v, by
        rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, hv]⟩⟩
  change Module.finrank ℝ _ = Module.finrank ℝ _
  rw [hrange]

private lemma rank_strict_mono_of_le_of_rank_lt {n : ℕ}
    {φ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n}
    (hφ : IsOrderEmbeddingOn (Set.Icc 0 1) φ)
    (h0 : φ ⟨0, zero_mem_Icc_zero_one⟩ = 0)
    (hcont0 : ContinuousAt φ ⟨0, zero_mem_Icc_zero_one⟩)
    {X Y : Set.Icc (0 : SymmetricMatrix n) 1} (hXY : X ≤ Y)
    (hrank : (X.1 : Matrix (Fin n) (Fin n) ℝ).rank < (Y.1 : Matrix (Fin n) (Fin n) ℝ).rank) :
    (φ X : Matrix (Fin n) (Fin n) ℝ).rank < (φ Y : Matrix (Fin n) (Fin n) ℝ).rank := by
  have h0X : 0 ≤ φ X := by
    calc (0 : SymmetricMatrix n) = φ ⟨0, zero_mem_Icc_zero_one⟩ := h0.symm
      _ ≤ φ X := (isOrderEmbeddingOn_iff.mp hφ ⟨0, zero_mem_Icc_zero_one⟩ X).mp X.2.1
  have hφXY : φ X ≤ φ Y := (isOrderEmbeddingOn_iff.mp hφ X Y).mp hXY
  obtain ⟨hrange_le, hrank_le⟩ := lemma_trvtrv h0X hφXY
  refine lt_of_le_of_ne hrank_le fun heq ↦ ?_
  by_cases hr0 : (φ X : Matrix (Fin n) (Fin n) ℝ).rank = 0
  · have hrY0 : (φ Y : Matrix (Fin n) (Fin n) ℝ).rank = 0 := by omega
    have hφY0 : φ Y = 0 := by
      apply ext_symm; ext i j
      have hrg : LinearMap.range (φ Y : Matrix (Fin n) (Fin n) ℝ).mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp hrY0
      have hmem : (φ Y : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single j 1 ∈
          LinearMap.range (φ Y : Matrix (Fin n) (Fin n) ℝ).mulVecLin := ⟨Pi.single j 1, rfl⟩
      rw [hrg, Submodule.mem_bot] at hmem
      simpa [Matrix.mulVec_single] using congr_fun hmem i
    have hY0 : Y = ⟨0, zero_mem_Icc_zero_one⟩ := hφ.injective (hφY0.trans h0.symm)
    have hrY_orig : (Y.1 : Matrix (Fin n) (Fin n) ℝ).rank = 0 := by
      rw [hY0]; simp
    omega
  · have hr_pos : 0 < (φ X : Matrix (Fin n) (Fin n) ℝ).rank := Nat.pos_of_ne_zero hr0
    have hrange_eq : LinearMap.range (φ X : Matrix (Fin n) (Fin n) ℝ).mulVecLin =
        LinearMap.range (φ Y : Matrix (Fin n) (Fin n) ℝ).mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hrange_le heq
    obtain ⟨s, hs_pos, hs_bound⟩ := exists_min_pos_eigenvalue_bound h0X hr_pos
    rw [Metric.continuousAt_iff] at hcont0
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont0 s hs_pos
    let t : ℝ := min (1 / 2) (δ / (2 * (‖(Y.1 : Matrix (Fin n) (Fin n) ℝ)‖ + 1)))
    have ht_pos : 0 < t := by
      have hden : 0 < 2 * (‖(Y.1 : Matrix (Fin n) (Fin n) ℝ)‖ + 1) := by positivity
      exact lt_min (by norm_num) (div_pos hδ_pos hden)
    have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht_le_one⟩
    let Z : Set.Icc (0 : SymmetricMatrix n) 1 := ⟨t • Y.1, smul_mem_Icc_zero_one Y.2 ht_mem⟩
    have hZ_dist : dist Z ⟨0, zero_mem_Icc_zero_one⟩ < δ := by
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm]
      simp only [Z, coe_smul_symm, coe_zero_symm, sub_zero, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      have ht_le : t ≤ δ / (2 * (‖(Y.1 : Matrix (Fin n) (Fin n) ℝ)‖ + 1)) := min_le_right _ _
      have hpos_den : 0 < ‖(Y.1 : Matrix (Fin n) (Fin n) ℝ)‖ + 1 := by positivity
      calc t * ‖(Y.1 : Matrix (Fin n) (Fin n) ℝ)‖
        _ ≤ (δ / (2 * (‖(Y.1 : Matrix (Fin n) (Fin n) ℝ)‖ + 1))) *
              ‖(Y.1 : Matrix (Fin n) (Fin n) ℝ)‖ :=
            mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
        _ < δ := by
            have h1 : ‖(Y.1 : Matrix (Fin n) (Fin n) ℝ)‖ <
                2 * (‖(Y.1 : Matrix (Fin n) (Fin n) ℝ)‖ + 1) := by
              linarith [norm_nonneg (Y.1 : Matrix (Fin n) (Fin n) ℝ)]
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            exact mul_lt_mul_of_pos_left h1 hδ_pos
    have hφZ_norm : ‖(φ Z : Matrix (Fin n) (Fin n) ℝ)‖ ≤ s := by
      have hd := hδ hZ_dist
      rw [h0, Subtype.dist_eq, dist_eq_norm, coe_zero_symm, sub_zero] at hd
      exact hd.le
    have hφZ_le_s : φ Z ≤ s • 1 := by
      have h := (norm_sub_le_iff_Icc_smul_one hs_pos.le (X := φ Z) (A := 0)).mp
        (by simpa using hφZ_norm)
      simpa using h.2
    have h0Z : 0 ≤ φ Z := by
      calc (0 : SymmetricMatrix n) = φ ⟨0, zero_mem_Icc_zero_one⟩ := h0.symm
        _ ≤ φ Z := (isOrderEmbeddingOn_iff.mp hφ ⟨0, zero_mem_Icc_zero_one⟩ Z).mp Z.2.1
    have hZY : Z ≤ Y := by
      change t • Y.1 ≤ Y.1
      simpa using smul_le_smul_of_nonneg_left Y.2.1 ht_le_one
    have hφZY : φ Z ≤ φ Y := (isOrderEmbeddingOn_iff.mp hφ Z Y).mp hZY
    have hrange_Z : LinearMap.range (φ Z : Matrix (Fin n) (Fin n) ℝ).mulVecLin ≤
        LinearMap.range (φ X : Matrix (Fin n) (Fin n) ℝ).mulVecLin := by
      rw [hrange_eq]
      exact (lemma_trvtrv h0Z hφZY).1
    have hφZX : φ Z ≤ φ X := hs_bound (φ Z) h0Z hrange_Z hφZ_le_s
    have hZX : Z ≤ X := (isOrderEmbeddingOn_iff.mp hφ Z X).mpr hφZX
    have hrZ_le : (Z.1 : Matrix (Fin n) (Fin n) ℝ).rank ≤ (X.1 : Matrix (Fin n) (Fin n) ℝ).rank :=
      (lemma_trvtrv Z.2.1 hZX).2
    rw [show (Z.1 : Matrix (Fin n) (Fin n) ℝ).rank = (Y.1 : Matrix (Fin n) (Fin n) ℝ).rank from
      rank_smul_symm_of_ne_zero ht_pos.ne' Y.1] at hrZ_le
    omega

/-- **Lemma `nicce`**: Any order embedding `φ : [0, I] → S_n` with `φ 0 = 0` that is continuous
at `0` is injective and preserves matrix rank (`rank (φ X) = rank X` for all `X ∈ [0, I]`),
generalizing the paper's standing `n ≥ 2` assumption to arbitrary `n : ℕ`. -/
theorem lemma_nicce {n : ℕ}
    {φ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n}
    (hφ : IsOrderEmbeddingOn (Set.Icc 0 1) φ)
    (h0 : φ ⟨0, zero_mem_Icc_zero_one⟩ = 0)
    (hcont0 : ContinuousAt φ ⟨0, zero_mem_Icc_zero_one⟩) :
    Function.Injective φ ∧
      ∀ X : Set.Icc (0 : SymmetricMatrix n) 1,
        (φ X : Matrix (Fin n) (Fin n) ℝ).rank = (X.1 : Matrix (Fin n) (Fin n) ℝ).rank := by
  classical
  refine ⟨hφ.injective, fun X ↦ ?_⟩
  let H := symm_isHermitian X.1
  have hEig : ∀ i : Fin n, H.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 :=
    eigenvalues_mem_Icc_of_mem_Icc X.2
  let E : Finset (Fin n) := Finset.univ.filter fun i ↦ H.eigenvalues i ≠ 0
  have hrankX : (X.1 : Matrix (Fin n) (Fin n) ℝ).rank = E.card := by
    rw [H.rank_eq_rank_diagonal, Matrix.rank_diagonal, Fintype.card_subtype]
  have h0_spec : (0 : SymmetricMatrix n) = specConjugate H 0 := by
    apply ext_symm; rw [coe_specConjugate]; simp
  have h1_spec : specConjugate H 1 = 1 := by
    apply ext_symm; rw [coe_specConjugate]; simp
  let projMat : Finset (Fin n) → Set.Icc (0 : SymmetricMatrix n) 1 := fun S ↦
    ⟨specConjugate H (fun i ↦ if i ∈ S then 1 else 0),
      ⟨le_trans (le_of_eq h0_spec) (specConjugate_mono H fun i ↦ by split_ifs <;> norm_num),
       (specConjugate_mono H fun i ↦ by split_ifs <;> norm_num).trans_eq h1_spec⟩⟩
  have hrank_proj : ∀ S : Finset (Fin n),
      ((projMat S).1 : Matrix (Fin n) (Fin n) ℝ).rank = S.card := fun S ↦ by
    change (specConjugate H (fun i ↦ if i ∈ S then 1 else 0) : Matrix (Fin n) (Fin n) ℝ).rank = _
    rw [rank_specConjugate]
    simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, Decidable.not_not]
    rw [Fintype.card_subtype]
    simp
  have hupper_aux : ∀ m : ℕ, ∀ S : Finset (Fin n), n - S.card = m →
      (φ (projMat S) : Matrix (Fin n) (Fin n) ℝ).rank ≤ S.card := fun m ↦ by
    induction m with
    | zero =>
      intro S hS
      have hcard_n : n ≤ S.card := by omega
      have hle_n : (φ (projMat S) : Matrix (Fin n) (Fin n) ℝ).rank ≤ n := by
        simpa [Matrix.rank] using
          Submodule.finrank_le
            (LinearMap.range (φ (projMat S) : Matrix (Fin n) (Fin n) ℝ).mulVecLin)
      exact hle_n.trans hcard_n
    | succ m ih =>
      intro S hS
      have hlt_n : S.card < n := by omega
      have hne_univ : S ≠ Finset.univ := fun heq ↦ by
        rw [heq, Finset.card_univ, Fintype.card_fin] at hlt_n; omega
      have hex : ∃ j : Fin n, j ∉ S := by
        by_contra hall; push Not at hall
        exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨j, hj⟩ := hex
      let S' := insert j S
      have hS'_card : S'.card = S.card + 1 := Finset.card_insert_of_notMem hj
      have hSS' : projMat S ≤ projMat S' := by
        change specConjugate H _ ≤ specConjugate H _
        exact specConjugate_mono H fun i ↦ by
          by_cases hi : i ∈ S
          · simp [S', hi, Finset.mem_insert]
          · simp only [hi, ↓reduceIte]; split_ifs <;> norm_num
      have hrank_lt : ((projMat S).1 : Matrix (Fin n) (Fin n) ℝ).rank <
          ((projMat S').1 : Matrix (Fin n) (Fin n) ℝ).rank := by
        rw [hrank_proj S, hrank_proj S', hS'_card]; omega
      have hstrict := rank_strict_mono_of_le_of_rank_lt hφ h0 hcont0 hSS' hrank_lt
      have hih := ih S' (by omega)
      omega
  have hX_le_projE : X ≤ projMat E := by
    change X.1 ≤ (projMat E).1
    rw [show X.1 = specConjugate H H.eigenvalues from (specConjugate_eigenvalues X.1).symm]
    change specConjugate H H.eigenvalues ≤ specConjugate H _
    exact specConjugate_mono H fun i ↦ by
      by_cases hi : H.eigenvalues i = 0
      · simp [E, hi]
      · simp [E, hi, (hEig i).2]
  have hupper : (φ X : Matrix (Fin n) (Fin n) ℝ).rank ≤ (X.1 : Matrix (Fin n) (Fin n) ℝ).rank := by
    have h0X : 0 ≤ φ X := by
      calc (0 : SymmetricMatrix n) = φ ⟨0, zero_mem_Icc_zero_one⟩ := h0.symm
        _ ≤ φ X := (isOrderEmbeddingOn_iff.mp hφ ⟨0, zero_mem_Icc_zero_one⟩ X).mp X.2.1
    have hle := (lemma_trvtrv h0X ((isOrderEmbeddingOn_iff.mp hφ X (projMat E)).mp hX_le_projE)).2
    rw [hrankX]
    exact hle.trans (hupper_aux (n - E.card) E rfl)
  let truncMat : Finset (Fin n) → Set.Icc (0 : SymmetricMatrix n) 1 := fun S ↦
    ⟨specConjugate H (fun i ↦ if i ∈ S then H.eigenvalues i else 0),
      ⟨le_trans (le_of_eq h0_spec) (specConjugate_mono H fun i ↦ by
          split_ifs
          · exact (hEig i).1
          · exact le_rfl),
       (specConjugate_mono H fun i ↦ by
          split_ifs
          · exact (hEig i).2
          · norm_num).trans_eq h1_spec⟩⟩
  have hrank_trunc : ∀ S : Finset (Fin n), S ⊆ E →
      ((truncMat S).1 : Matrix (Fin n) (Fin n) ℝ).rank = S.card := fun S hSE ↦ by
    change (specConjugate H (fun i ↦ if i ∈ S then H.eigenvalues i else 0) :
      Matrix (Fin n) (Fin n) ℝ).rank = _
    rw [rank_specConjugate, Fintype.card_subtype]
    have hfilt : Finset.univ.filter
        (fun i : Fin n ↦ (if i ∈ S then H.eigenvalues i else 0) ≠ 0) = S := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      refine ⟨fun h ↦ ?_, fun hi ↦ ?_⟩
      · by_contra hni; simp [hni] at h
      · have hne0 : H.eigenvalues i ≠ 0 := (Finset.mem_filter.mp (hSE hi)).2
        simpa [hi] using hne0
    rw [hfilt]
  have hlower_aux : ∀ m : ℕ, ∀ S : Finset (Fin n), S ⊆ E → S.card = m →
      S.card ≤ (φ (truncMat S) : Matrix (Fin n) (Fin n) ℝ).rank := fun m ↦ by
    induction m with
    | zero => intro S _ hS; omega
    | succ m ih =>
      intro S hSE hS
      have hne_S : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j, hj⟩ := hne_S
      let S' := S.erase j
      have hS'E : S' ⊆ E := (Finset.erase_subset j S).trans hSE
      have hS'_card : S'.card = m := by rw [Finset.card_erase_of_mem hj]; omega
      have hS'S : truncMat S' ≤ truncMat S := by
        change specConjugate H _ ≤ specConjugate H _
        exact specConjugate_mono H fun i ↦ by
          by_cases hi : i ∈ S'
          · have hiS : i ∈ S := Finset.erase_subset j S hi
            simp [hi, hiS]
          · simp only [hi, ↓reduceIte]; split_ifs
            · exact (hEig i).1
            · exact le_rfl
      have hrank_lt : ((truncMat S').1 : Matrix (Fin n) (Fin n) ℝ).rank <
          ((truncMat S).1 : Matrix (Fin n) (Fin n) ℝ).rank := by
        rw [hrank_trunc S' hS'E, hrank_trunc S hSE]; omega
      have hstrict := rank_strict_mono_of_le_of_rank_lt hφ h0 hcont0 hS'S hrank_lt
      have hih := ih S' hS'E hS'_card
      omega
  have htruncE : truncMat E = X := by
    apply Subtype.ext
    rw [show X.1 = specConjugate H H.eigenvalues from (specConjugate_eigenvalues X.1).symm]
    apply ext_symm; rw [coe_specConjugate, coe_specConjugate]
    congr 1; ext i j
    by_cases hi : H.eigenvalues i = 0
    · simp [Matrix.diagonal, E, hi]
    · simp [Matrix.diagonal, E, hi]
  have hlower : (X.1 : Matrix (Fin n) (Fin n) ℝ).rank ≤ (φ X : Matrix (Fin n) (Fin n) ℝ).rank := by
    have h := hlower_aux E.card E Finset.Subset.rfl rfl
    rw [htruncE] at h
    exact hrankX ▸ h
  exact le_antisymm hupper hlower

/-- If `φ : [0, I] → S_n` is an order embedding with `φ 0 = 0` and continuous at `0`, then
`0 < X` implies `0 < φ X` in the strict Loewner order. -/
theorem strictlyLoewnerLT_zero_of_orderEmbedding_Icc {n : ℕ}
    {φ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n}
    (hφ : IsOrderEmbeddingOn (Set.Icc 0 1) φ)
    (h0 : φ ⟨0, zero_mem_Icc_zero_one⟩ = 0)
    (hcont0 : ContinuousAt φ ⟨0, zero_mem_Icc_zero_one⟩)
    {X : Set.Icc (0 : SymmetricMatrix n) 1} (hX : StrictlyLoewnerLT 0 X.1) :
    StrictlyLoewnerLT 0 (φ X) := by
  have h0_le : 0 ≤ φ X := by
    calc (0 : SymmetricMatrix n) = φ ⟨0, zero_mem_Icc_zero_one⟩ := h0.symm
      _ ≤ φ X := (isOrderEmbeddingOn_iff.mp hφ ⟨0, zero_mem_Icc_zero_one⟩ X).mp X.2.1
  have hsurj : Function.Surjective (X.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin := fun w ↦ by
    have hdet : IsUnit (X.1 : Matrix (Fin n) (Fin n) ℝ).det :=
      isUnit_iff_ne_zero.mpr (by simpa using hX.det_pos.ne')
    refine ⟨(X.1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ *ᵥ w, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  have hrankX : (X.1 : Matrix (Fin n) (Fin n) ℝ).rank = n := by
    rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi,
      Fintype.card_fin]
  have hrankφX := (lemma_nicce hφ h0 hcont0).2 X
  exact strictlyLoewnerLT_zero_of_nonneg_of_rank_eq h0_le (hrankφX.trans hrankX)

/-- **Corollary `posle1`**: For an order embedding `φ : [0, I] → S_n` with `φ 0 = 0`, `φ I = I`,
continuous at `I`, and any rank-one matrix `X ∈ [0, I]`, `φ (I - X) = I - R` for some
rank-one matrix `R ∈ [0, I]`. (Continuity at `0` is not needed here since `Z ↦ I - φ(I - Z)`
inherits continuity at `0` from continuity of `φ` at `I`, strictly generalizing `posle1`.) -/
theorem corollary_posle1 {n : ℕ}
    {φ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n}
    (hφ : IsOrderEmbeddingOn (Set.Icc 0 1) φ)
    (h0 : φ ⟨0, zero_mem_Icc_zero_one⟩ = 0)
    (h1 : φ ⟨1, one_mem_Icc_zero_one⟩ = 1)
    (hcont1 : ContinuousAt φ ⟨1, one_mem_Icc_zero_one⟩)
    (X : Set.Icc (0 : SymmetricMatrix n) 1)
    (hrank : (X.1 : Matrix (Fin n) (Fin n) ℝ).rank = 1) :
    ∃ R ∈ Set.Icc (0 : SymmetricMatrix n) 1,
      (R : Matrix (Fin n) (Fin n) ℝ).rank = 1 ∧
      φ ⟨1 - X.1, one_sub_mem_Icc_zero_one_iff.mpr X.2⟩ = 1 - R := by
  let ψ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n :=
    fun Z ↦ 1 - φ ⟨1 - Z.1, one_sub_mem_Icc_zero_one_iff.mpr Z.2⟩
  have hψ_emb : IsOrderEmbeddingOn (Set.Icc 0 1) ψ := by
    rw [isOrderEmbeddingOn_iff]; intro Z₁ Z₂
    dsimp only [ψ]
    rw [sub_le_sub_iff_left, ← isOrderEmbeddingOn_iff.mp hφ]
    change (Z₁ : SymmetricMatrix n) ≤ Z₂ ↔ 1 - (Z₂ : SymmetricMatrix n) ≤ 1 - Z₁
    rw [sub_le_sub_iff_left]
  have hψ0 : ψ ⟨0, zero_mem_Icc_zero_one⟩ = 0 := by
    dsimp only [ψ]
    have heq : (⟨1 - (0 : SymmetricMatrix n),
        one_sub_mem_Icc_zero_one_iff.mpr zero_mem_Icc_zero_one⟩ :
        Set.Icc (0 : SymmetricMatrix n) 1) = ⟨1, one_mem_Icc_zero_one⟩ := by
      apply Subtype.ext; exact sub_zero 1
    rw [heq, h1, sub_self]
  have hψ_cont0 : ContinuousAt ψ ⟨0, zero_mem_Icc_zero_one⟩ := by
    let invMap : Set.Icc (0 : SymmetricMatrix n) 1 → Set.Icc (0 : SymmetricMatrix n) 1 :=
      fun Z ↦ ⟨1 - Z.1, one_sub_mem_Icc_zero_one_iff.mpr Z.2⟩
    have hinv_cont : Continuous invMap :=
      Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
    have hinv0 : invMap ⟨0, zero_mem_Icc_zero_one⟩ = ⟨1, one_mem_Icc_zero_one⟩ := by
      apply Subtype.ext; exact sub_zero 1
    have hcomp : ContinuousAt (fun Z ↦ φ (invMap Z)) ⟨0, zero_mem_Icc_zero_one⟩ :=
      ContinuousAt.comp (hinv0 ▸ hcont1) hinv_cont.continuousAt
    exact continuousAt_const.sub hcomp
  have hψ_rank := (lemma_nicce hψ_emb hψ0 hψ_cont0).2 X
  have h0ψ : 0 ≤ ψ X := by
    calc (0 : SymmetricMatrix n) = ψ ⟨0, zero_mem_Icc_zero_one⟩ := hψ0.symm
      _ ≤ ψ X := (isOrderEmbeddingOn_iff.mp hψ_emb ⟨0, zero_mem_Icc_zero_one⟩ X).mp X.2.1
  have hψ1 : ψ X ≤ 1 := by
    have hle : 0 ≤ φ ⟨1 - X.1, one_sub_mem_Icc_zero_one_iff.mpr X.2⟩ := by
      calc (0 : SymmetricMatrix n) = φ ⟨0, zero_mem_Icc_zero_one⟩ := h0.symm
        _ ≤ φ ⟨1 - X.1, one_sub_mem_Icc_zero_one_iff.mpr X.2⟩ :=
            (isOrderEmbeddingOn_iff.mp hφ ⟨0, zero_mem_Icc_zero_one⟩ _).mp
              (one_sub_mem_Icc_zero_one_iff.mpr X.2).1
    dsimp only [ψ]; exact sub_le_self 1 hle
  refine ⟨ψ X, ⟨h0ψ, hψ1⟩, hψ_rank.trans hrank, ?_⟩
  dsimp only [ψ]; abel

private lemma exists_smul_rankOneProj_of_nonneg_of_rank_one {n : ℕ} {M : SymmetricMatrix n}
    (hM0 : 0 ≤ M) (hrank : (M : Matrix (Fin n) (Fin n) ℝ).rank = 1) :
    ∃ (R : RankOneProj n) (s : ℝ), 0 < s ∧ M = s • R.1 := by
  classical
  let H := symm_isHermitian M
  have hM_pd : (M : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
    simpa using symm_le_iff.mp hM0
  have hcard1 : Fintype.card {i : Fin n // H.eigenvalues i ≠ 0} = 1 := by
    rw [← Matrix.rank_diagonal, ← H.rank_eq_rank_diagonal]; exact hrank
  obtain ⟨⟨i₀, hi₀⟩, huniq⟩ := Fintype.card_eq_one_iff.mp hcard1
  let x : EuclideanSpace ℝ (Fin n) := H.eigenvectorBasis i₀
  have hx : ‖x‖ = 1 := H.eigenvectorBasis.orthonormal.1 i₀
  let R : RankOneProj n := rankOneProjOfUnitVec x hx
  have hs_pos : 0 < H.eigenvalues i₀ :=
    lt_of_le_of_ne (hM_pd.eigenvalues_nonneg i₀) hi₀.symm
  refine ⟨R, H.eigenvalues i₀, hs_pos, ?_⟩
  apply ext_symm; rw [coe_smul_symm]; dsimp only [R]; rw [coe_rankOneProjOfUnitVec]
  apply Matrix.toEuclideanLin.injective; apply LinearMap.ext; intro z
  have hspec_diag : ∀ j : Fin n, H.eigenvalues j = if j = i₀ then H.eigenvalues i₀ else 0 :=
    fun j ↦ by
      split_ifs with hj
      · subst hj; rfl
      · by_contra hne0
        have := huniq ⟨j, hne0⟩
        exact hj (congrArg Subtype.val this)
  have hM_exp : (M : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin z =
      (H.eigenvalues i₀ * ⟪x, z⟫_ℝ) • x := by
    conv_lhs => rhs; rw [← H.eigenvectorBasis.sum_repr' z]
    rw [map_sum]
    have hterm : ∀ j : Fin n,
        (M : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin
          (⟪H.eigenvectorBasis j, z⟫_ℝ • H.eigenvectorBasis j) =
          if j = i₀ then (H.eigenvalues i₀ * ⟪x, z⟫_ℝ) • x else 0 := fun j ↦ by
      rw [map_smul]
      have hbj : (M : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (H.eigenvectorBasis j) =
          H.eigenvalues j • H.eigenvectorBasis j := PiLp.ext fun k ↦ by
        simpa [H, Matrix.toLpLin_apply] using congr_fun (H.mulVec_eigenvectorBasis j) k
      rw [hbj, smul_smul, hspec_diag j]
      split_ifs with hj
      · subst hj; rw [mul_comm]
      · rw [mul_zero, zero_smul]
    simp_rw [hterm]
    simp
  rw [hM_exp]
  apply PiLp.ext; intro i
  have hinner : ⟪x, z⟫_ℝ = x.ofLp ⬝ᵥ z.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp
  simp only [Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul, hinner, Matrix.smul_mulVec]
  change (H.eigenvalues i₀ * (x.ofLp ⬝ᵥ z.ofLp)) * x.ofLp i =
    (H.eigenvalues i₀ • (Matrix.vecMulVec x.ofLp x.ofLp *ᵥ z.ofLp)) i
  rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, dotProduct,
    Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.vecMulVec_apply]; ring

private lemma eq_smul_rankOneProj_of_le {n : ℕ} {R : RankOneProj n} {M : SymmetricMatrix n}
    (h0M : 0 ≤ M) (hMR : M ≤ R.1) :
    ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧ M = t • R.1 := by
  obtain ⟨x, hx, rfl⟩ := exists_rankOneProjOfUnitVec R
  let R₀ := rankOneProjOfUnitVec x hx
  have hx_dot : x.ofLp ⬝ᵥ x.ofLp = 1 := by
    have h := real_inner_self_eq_norm_sq x
    rw [hx, one_pow, EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dotProduct] using h
  have hRx : (R₀.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp = x.ofLp := by
    ext i
    simp only [R₀, coe_rankOneProjOfUnitVec, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
    have : ∑ j : Fin n, x.ofLp i * x.ofLp j * x.ofLp j =
        x.ofLp i * ∑ j : Fin n, x.ofLp j * x.ofLp j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [this]; change x.ofLp i * (x.ofLp ⬝ᵥ x.ofLp) = x.ofLp i; rw [hx_dot, mul_one]
  have hMx_mem : (M : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp ∈
      LinearMap.range (R₀.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin :=
    (lemma_trvtrv h0M hMR).1 ⟨x.ofLp, rfl⟩
  rw [range_mulVecLin_rankOneProjOfUnitVec, Submodule.mem_span_singleton] at hMx_mem
  obtain ⟨t, ht⟩ := hMx_mem
  have ht_bounds : t ∈ Set.Icc (0 : ℝ) 1 := by
    have hq0 := symm_le_iff_dotProduct_u.mp h0M x.ofLp
    have hq1 := symm_le_iff_dotProduct_u.mp hMR x.ofLp
    rw [coe_zero_symm, Matrix.zero_mulVec, dotProduct_zero] at hq0
    rw [← ht, dotProduct_smul, smul_eq_mul, hx_dot, mul_one] at hq0 hq1
    rw [hRx, hx_dot] at hq1
    exact ⟨hq0, hq1⟩
  refine ⟨t, ht_bounds, ?_⟩
  apply ext_symm; rw [coe_smul_symm, coe_rankOneProjOfUnitVec]
  ext i j
  have hmul : ∀ v : Fin n → ℝ, (M : Matrix (Fin n) (Fin n) ℝ) *ᵥ v =
      t • (Matrix.vecMulVec x.ofLp x.ofLp *ᵥ v) := fun v ↦ by
    let c : ℝ := x.ofLp ⬝ᵥ v
    let w : Fin n → ℝ := v - c • x.ofLp
    have hRw : (R₀.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ w = 0 := by
      ext k
      simp only [R₀, coe_rankOneProjOfUnitVec, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, w]
      have h1 : ∑ l : Fin n, x.ofLp k * x.ofLp l * (v - c • x.ofLp) l =
          ∑ l : Fin n, (x.ofLp k * x.ofLp l * v l - x.ofLp k * x.ofLp l * (c * x.ofLp l)) :=
        Finset.sum_congr rfl fun l _ ↦ by simp [mul_sub]
      rw [h1, Finset.sum_sub_distrib]
      have ha : ∑ l : Fin n, x.ofLp k * x.ofLp l * v l = x.ofLp k * c := by
        dsimp only [c, dotProduct]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      have hb : ∑ l : Fin n, x.ofLp k * x.ofLp l * (c * x.ofLp l) = x.ofLp k * c := by
        calc ∑ l : Fin n, x.ofLp k * x.ofLp l * (c * x.ofLp l)
          _ = x.ofLp k * c * ∑ l : Fin n, x.ofLp l * x.ofLp l := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
          _ = x.ofLp k * c := by change x.ofLp k * c * (x.ofLp ⬝ᵥ x.ofLp) = _; rw [hx_dot, mul_one]
      rw [ha, hb, sub_self]; rfl
    have hw_dot : w ⬝ᵥ (M : Matrix (Fin n) (Fin n) ℝ) *ᵥ w = 0 := by
      have hq0 := symm_le_iff_dotProduct_u.mp h0M w
      have hq1 := symm_le_iff_dotProduct_u.mp hMR w
      rw [coe_zero_symm, Matrix.zero_mulVec, dotProduct_zero] at hq0
      rw [hRw, dotProduct_zero] at hq1
      linarith
    have hM_pd : (M : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
      simpa using symm_le_iff.mp h0M
    have hMw : (M : Matrix (Fin n) (Fin n) ℝ) *ᵥ w = 0 :=
      posSemidef_mulVec_eq_zero_of_dotProduct hM_pd hw_dot
    have hv : v = c • x.ofLp + w := by simp [w]
    have hvec : Matrix.vecMulVec x.ofLp x.ofLp = (R₀.1 : Matrix (Fin n) (Fin n) ℝ) :=
      (coe_rankOneProjOfUnitVec x hx).symm
    have hRxv : Matrix.vecMulVec x.ofLp x.ofLp *ᵥ v = c • x.ofLp := by
      rw [hvec, hv, Matrix.mulVec_add, Matrix.mulVec_smul, hRx, hRw, add_zero]
    calc (M : Matrix (Fin n) (Fin n) ℝ) *ᵥ v
      _ = (M : Matrix (Fin n) (Fin n) ℝ) *ᵥ (c • x.ofLp + w) := by rw [hv]
      _ = c • ((M : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp) +
            (M : Matrix (Fin n) (Fin n) ℝ) *ᵥ w := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      _ = c • (t • x.ofLp) + 0 := by rw [ht, hMw]
      _ = t • (c • x.ofLp) := by rw [add_zero, smul_comm]
      _ = t • (Matrix.vecMulVec x.ofLp x.ofLp *ᵥ v) := by rw [hRxv]
  simpa [Matrix.mulVec_single, Matrix.smul_mulVec] using congr_fun (hmul (Pi.single j 1)) i

private lemma proj_le_smul_one_iff {n : ℕ} (P : RankOneProj n) {c : ℝ} :
    P.1 ≤ c • (1 : SymmetricMatrix n) ↔ 1 ≤ c := by
  obtain ⟨x, hx, rfl⟩ := exists_rankOneProjOfUnitVec P
  have hx_dot : x.ofLp ⬝ᵥ x.ofLp = 1 := by
    have h := real_inner_self_eq_norm_sq x
    rw [hx, one_pow, EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dotProduct] using h
  refine ⟨fun hle ↦ ?_, fun hc ↦ ?_⟩
  · have hq := symm_le_iff_dotProduct_u.mp hle x.ofLp
    have hPx : ((rankOneProjOfUnitVec x hx).1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp = x.ofLp := by
      ext i; simp only [coe_rankOneProjOfUnitVec, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
      have : ∑ j : Fin n, x.ofLp i * x.ofLp j * x.ofLp j =
          x.ofLp i * ∑ j : Fin n, x.ofLp j * x.ofLp j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [this]; change x.ofLp i * (x.ofLp ⬝ᵥ x.ofLp) = _; rw [hx_dot, mul_one]
    rw [hPx, coe_smul_symm, coe_one_symm, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul, hx_dot, mul_one] at hq
    exact hq
  · calc (rankOneProjOfUnitVec x hx).1
      _ ≤ (1 : SymmetricMatrix n) := (rankOneProjOfUnitVec x hx).2.le_one
      _ = (1 : ℝ) • (1 : SymmetricMatrix n) := (one_smul ℝ 1).symm
      _ ≤ c • (1 : SymmetricMatrix n) := smul_le_smul_of_nonneg_left zero_le_one_symm hc

/-- **Corollary `posl2`**: An order embedding `φ : [0, I] → S_n` with `φ 0 = 0`, `φ I = I`,
continuous at `0` and `I`, induces an injective map `varphi : P_n^1 → P_n^1` and strictly
increasing ray functions `f_P : [0, 1] → [0, 1]` satisfying `φ(P) = varphi(P)` and
`φ(t P) = f_P(t) varphi(P)`. -/
theorem corollary_posl2 {n : ℕ}
    {φ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n}
    (hφ : IsOrderEmbeddingOn (Set.Icc 0 1) φ)
    (h0 : φ ⟨0, zero_mem_Icc_zero_one⟩ = 0)
    (h1 : φ ⟨1, one_mem_Icc_zero_one⟩ = 1)
    (hcont0 : ContinuousAt φ ⟨0, zero_mem_Icc_zero_one⟩)
    (hcont1 : ContinuousAt φ ⟨1, one_mem_Icc_zero_one⟩) :
    ∃ (varphi : RankOneProj n → RankOneProj n) (f : RankOneProj n → ℝ → ℝ),
      Function.Injective varphi ∧
      (∀ P : RankOneProj n,
        StrictMonoOn (f P) (Set.Icc 0 1) ∧
        Set.MapsTo (f P) (Set.Icc 0 1) (Set.Icc 0 1) ∧
        f P 0 = 0 ∧ f P 1 = 1 ∧
        φ ⟨P.1, proj_mem_Icc_zero_one P⟩ = (varphi P).1 ∧
        ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
          φ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ = f P t • (varphi P).1) := by
  classical
  have hproj_ex : ∀ P : RankOneProj n, ∃ R : RankOneProj n,
      φ ⟨P.1, proj_mem_Icc_zero_one P⟩ = R.1 := fun P ↦ by
    have h0P : 0 ≤ φ ⟨P.1, proj_mem_Icc_zero_one P⟩ := by
      calc (0 : SymmetricMatrix n) = φ ⟨0, zero_mem_Icc_zero_one⟩ := h0.symm
        _ ≤ φ ⟨P.1, proj_mem_Icc_zero_one P⟩ :=
            (isOrderEmbeddingOn_iff.mp hφ ⟨0, zero_mem_Icc_zero_one⟩ _).mp P.2.nonneg
    have hrankP : (φ ⟨P.1, proj_mem_Icc_zero_one P⟩ : Matrix (Fin n) (Fin n) ℝ).rank = 1 :=
      ((lemma_nicce hφ h0 hcont0).2 ⟨P.1, proj_mem_Icc_zero_one P⟩).trans
        (isRankOneProj_iff.mp P.2).2
    obtain ⟨R, s, hs_pos, hEq⟩ := exists_smul_rankOneProj_of_nonneg_of_rank_one h0P hrankP
    have hs_le_one : s ≤ 1 := by
      have hle1 : φ ⟨P.1, proj_mem_Icc_zero_one P⟩ ≤ 1 := by
        calc φ ⟨P.1, proj_mem_Icc_zero_one P⟩ ≤ φ ⟨1, one_mem_Icc_zero_one⟩ :=
            (isOrderEmbeddingOn_iff.mp hφ _ ⟨1, one_mem_Icc_zero_one⟩).mp P.2.le_one
          _ = 1 := h1
      rw [hEq] at hle1
      obtain ⟨x, hx, hRx⟩ := exists_rankOneProjOfUnitVec R
      have hq := symm_le_iff_dotProduct_u.mp hle1 x.ofLp
      have hx_dot : x.ofLp ⬝ᵥ x.ofLp = 1 := by
        have h := real_inner_self_eq_norm_sq x
        rw [hx, one_pow, EuclideanSpace.inner_eq_star_dotProduct] at h
        simpa [dotProduct] using h
      have hRxx : (R.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp = x.ofLp := by
        rw [hRx]
        ext i
        simp only [coe_rankOneProjOfUnitVec, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
        have : ∑ j : Fin n, x.ofLp i * x.ofLp j * x.ofLp j =
            x.ofLp i * ∑ j : Fin n, x.ofLp j * x.ofLp j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [this]; change x.ofLp i * (x.ofLp ⬝ᵥ x.ofLp) = _; rw [hx_dot, mul_one]
      rw [coe_smul_symm, coe_one_symm, Matrix.smul_mulVec, Matrix.one_mulVec, hRxx, dotProduct_smul,
        smul_eq_mul, hx_dot, mul_one] at hq
      exact hq
    have hs_eq : s = 1 := by
      refine le_antisymm hs_le_one ?_
      by_contra hs_lt; push Not at hs_lt
      have h1s : 0 < 1 - s := sub_pos.mpr hs_lt
      rw [Metric.continuousAt_iff] at hcont1
      obtain ⟨δ, hδ_pos, hδ⟩ := hcont1 (1 - s) h1s
      let ε : ℝ := min (δ / 2) (1 / 2)
      have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
      have hε_lt_1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
      have hε_mem : 1 - ε ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      let A : Set.Icc (0 : SymmetricMatrix n) 1 :=
        ⟨(1 - ε) • 1, smul_mem_Icc_zero_one one_mem_Icc_zero_one hε_mem⟩
      have hA_dist : dist A ⟨1, one_mem_Icc_zero_one⟩ < δ := by
        rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm]
        have hsub : (A.1 : Matrix (Fin n) (Fin n) ℝ) -
            ((1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
            (-ε) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          simp only [A, coe_smul_symm, coe_one_symm]; ext i j; simp; ring
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hε_pos]
        have hnorm1 : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
          by_cases hn0 : Nonempty (Fin n)
          · exact le_of_eq (norm_one (α := Matrix (Fin n) (Fin n) ℝ))
          · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn0
            have h10 : (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := Subsingleton.elim _ _
            rw [h10, norm_zero]; norm_num
        calc ε * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ ε * 1 :=
              mul_le_mul_of_nonneg_left hnorm1 hε_pos.le
          _ = ε := mul_one ε
          _ ≤ δ / 2 := min_le_left _ _
          _ < δ := half_lt_self hδ_pos
      have hφA_norm : ‖(φ A : Matrix (Fin n) (Fin n) ℝ) - 1‖ < 1 - s := by
        have hd := hδ hA_dist
        rwa [h1, Subtype.dist_eq, dist_eq_norm, coe_one_symm] at hd
      have hφA_int := (mem_openMatrixInterval_smul_one_iff h1s (A := 1) (C := φ A)).mpr hφA_norm
      have hs_lt_φA : s • (1 : SymmetricMatrix n) ≤ φ A := by
        have hlo := (mem_openMatrixInterval_iff.mp hφA_int).1.le
        have h1s_eq : (1 : SymmetricMatrix n) - (1 - s) • 1 = s • 1 := by
          apply ext_symm; ext i j; simp; ring
        rwa [h1s_eq] at hlo
      have hPR_le : φ ⟨P.1, proj_mem_Icc_zero_one P⟩ ≤ φ A := by
        rw [hEq]
        exact (smul_le_smul_of_nonneg_right R.2.le_one hs_pos.le).trans hs_lt_φA
      have hPA : P.1 ≤ (1 - ε) • (1 : SymmetricMatrix n) :=
        (isOrderEmbeddingOn_iff.mp hφ ⟨P.1, proj_mem_Icc_zero_one P⟩ A).mpr hPR_le
      have h1ε := (proj_le_smul_one_iff P).mp hPA
      linarith
    refine ⟨R, ?_⟩
    rw [hEq, hs_eq, one_smul]
  let varphi : RankOneProj n → RankOneProj n := fun P ↦ Classical.choose (hproj_ex P)
  have hvarphi_spec : ∀ P : RankOneProj n, φ ⟨P.1, proj_mem_Icc_zero_one P⟩ = (varphi P).1 :=
    fun P ↦ Classical.choose_spec (hproj_ex P)
  let f : RankOneProj n → ℝ → ℝ := fun P t ↦
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then
      (φ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ : Matrix (Fin n) (Fin n) ℝ).trace
    else t
  refine ⟨varphi, f, ?_, fun P ↦ ?_⟩
  · intro P Q hPQ
    have hφeq : φ ⟨P.1, proj_mem_Icc_zero_one P⟩ = φ ⟨Q.1, proj_mem_Icc_zero_one Q⟩ := by
      rw [hvarphi_spec P, hvarphi_spec Q, hPQ]
    have hsub : (⟨P.1, proj_mem_Icc_zero_one P⟩ : Set.Icc (0 : SymmetricMatrix n) 1) =
        ⟨Q.1, proj_mem_Icc_zero_one Q⟩ :=
      (lemma_nicce hφ h0 hcont0).1 hφeq
    exact Subtype.ext (congrArg (fun Z : Set.Icc (0 : SymmetricMatrix n) 1 ↦ Z.1) hsub)
  · have hf_eq : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
        φ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ = f P t • (varphi P).1 := fun t ht ↦ by
      have h0t : 0 ≤ φ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ := by
        calc (0 : SymmetricMatrix n) = φ ⟨0, zero_mem_Icc_zero_one⟩ := h0.symm
          _ ≤ φ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ :=
              (isOrderEmbeddingOn_iff.mp hφ ⟨0, zero_mem_Icc_zero_one⟩ _).mp
                (smul_proj_mem_Icc_zero_one P ht).1
      have htP : φ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ ≤ (varphi P).1 := by
        calc φ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩
          _ ≤ φ ⟨P.1, proj_mem_Icc_zero_one P⟩ :=
              (isOrderEmbeddingOn_iff.mp hφ _ _).mp
                ((smul_le_smul_of_nonneg_left P.2.nonneg ht.2).trans_eq (one_smul ℝ P.1))
          _ = (varphi P).1 := hvarphi_spec P
      obtain ⟨r, hr, hr_eq⟩ := eq_smul_rankOneProj_of_le h0t htP
      have htr : (φ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ :
          Matrix (Fin n) (Fin n) ℝ).trace = r := by
        rw [hr_eq, coe_smul_symm, Matrix.trace_smul, smul_eq_mul,
          trace_rankOneProj (varphi P), mul_one]
      have hf_val : f P t = r := by
        dsimp only [f]; split_ifs
        exact htr
      rw [hf_val, hr_eq]
    have hf0 : f P 0 = 0 := by
      have h := hf_eq 0 ⟨le_rfl, zero_le_one⟩
      have h0_eq : (⟨(0 : ℝ) • P.1, smul_proj_mem_Icc_zero_one P ⟨le_rfl, zero_le_one⟩⟩ :
          Set.Icc (0 : SymmetricMatrix n) 1) = ⟨0, zero_mem_Icc_zero_one⟩ := by
        apply Subtype.ext; exact zero_smul ℝ P.1
      rw [h0_eq, h0] at h
      have htr := congr_arg (fun M : SymmetricMatrix n ↦ (M : Matrix (Fin n) (Fin n) ℝ).trace) h
      simp only [coe_zero_symm, Matrix.trace_zero, coe_smul_symm, Matrix.trace_smul, smul_eq_mul,
        trace_rankOneProj (varphi P), mul_one] at htr
      exact htr.symm
    have hf1 : f P 1 = 1 := by
      have h := hf_eq 1 ⟨zero_le_one, le_rfl⟩
      have h1_eq : (⟨(1 : ℝ) • P.1, smul_proj_mem_Icc_zero_one P ⟨zero_le_one, le_rfl⟩⟩ :
          Set.Icc (0 : SymmetricMatrix n) 1) = ⟨P.1, proj_mem_Icc_zero_one P⟩ := by
        apply Subtype.ext; exact one_smul ℝ P.1
      rw [h1_eq, hvarphi_spec P] at h
      have htr := congr_arg (fun M : SymmetricMatrix n ↦ (M : Matrix (Fin n) (Fin n) ℝ).trace) h
      simp only [coe_smul_symm, Matrix.trace_smul, smul_eq_mul,
        trace_rankOneProj (varphi P), mul_one] at htr
      exact htr.symm
    have hf_maps : Set.MapsTo (f P) (Set.Icc 0 1) (Set.Icc 0 1) := fun t ht ↦ by
      have h0t : 0 ≤ φ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ := by
        calc (0 : SymmetricMatrix n) = φ ⟨0, zero_mem_Icc_zero_one⟩ := h0.symm
          _ ≤ φ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ :=
              (isOrderEmbeddingOn_iff.mp hφ ⟨0, zero_mem_Icc_zero_one⟩ _).mp
                (smul_proj_mem_Icc_zero_one P ht).1
      have htP : φ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ ≤ (varphi P).1 := by
        calc φ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩
          _ ≤ φ ⟨P.1, proj_mem_Icc_zero_one P⟩ :=
              (isOrderEmbeddingOn_iff.mp hφ _ _).mp
                ((smul_le_smul_of_nonneg_left P.2.nonneg ht.2).trans_eq (one_smul ℝ P.1))
          _ = (varphi P).1 := hvarphi_spec P
      obtain ⟨r, hr, hr_eq⟩ := eq_smul_rankOneProj_of_le h0t htP
      have htr : f P t = r := by
        dsimp only [f]; split_ifs
        rw [hr_eq, coe_smul_symm, Matrix.trace_smul, smul_eq_mul,
          trace_rankOneProj (varphi P), mul_one]
      exact htr ▸ hr
    have hf_strict : StrictMonoOn (f P) (Set.Icc 0 1) := fun a ha b hb hab ↦ by
      have hle_ab : (⟨a • P.1, smul_proj_mem_Icc_zero_one P ha⟩ :
          Set.Icc (0 : SymmetricMatrix n) 1) ≤
          ⟨b • P.1, smul_proj_mem_Icc_zero_one P hb⟩ :=
        smul_le_smul_of_nonneg_left P.2.nonneg hab.le
      have hφ_le := (isOrderEmbeddingOn_iff.mp hφ _ _).mp hle_ab
      rw [hf_eq a ha, hf_eq b hb] at hφ_le
      have hne_ab : (⟨a • P.1, smul_proj_mem_Icc_zero_one P ha⟩ :
          Set.Icc (0 : SymmetricMatrix n) 1) ≠
          ⟨b • P.1, smul_proj_mem_Icc_zero_one P hb⟩ := fun heq ↦ by
        have hsub : (b - a) • P.1 = 0 := by
          have := congrArg Subtype.val heq
          dsimp only at this
          rw [sub_smul, this, sub_self]
        have hba : b - a = 0 := by
          by_contra hne0
          have hP0 : P.1 = 0 := by
            have := congr_arg ((b - a)⁻¹ • ·) hsub
            rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul, smul_zero] at this
          exact P.2.ne_zero hP0
        linarith
      have hφ_ne : f P a • (varphi P).1 ≠ f P b • (varphi P).1 := by
        rw [← hf_eq a ha, ← hf_eq b hb]
        exact (lemma_nicce hφ h0 hcont0).1.ne hne_ab
      have hle_f : f P a ≤ f P b := by
        obtain ⟨y, hy, hy_eq⟩ := exists_rankOneProjOfUnitVec (varphi P)
        have hq := symm_le_iff_dotProduct_u.mp hφ_le y.ofLp
        have hy_dot : y.ofLp ⬝ᵥ y.ofLp = 1 := by
          have h := real_inner_self_eq_norm_sq y
          rw [hy, one_pow, EuclideanSpace.inner_eq_star_dotProduct] at h
          simpa [dotProduct] using h
        have hRy : ((varphi P).1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ y.ofLp = y.ofLp := by
          rw [hy_eq]
          ext i
          simp only [coe_rankOneProjOfUnitVec, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
          have : ∑ j : Fin n, y.ofLp i * y.ofLp j * y.ofLp j =
              y.ofLp i * ∑ j : Fin n, y.ofLp j * y.ofLp j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [this]; change y.ofLp i * (y.ofLp ⬝ᵥ y.ofLp) = _; rw [hy_dot, mul_one]
        simp only [coe_smul_symm, Matrix.smul_mulVec, hRy, dotProduct_smul, smul_eq_mul, hy_dot,
          mul_one] at hq
        exact hq
      exact lt_of_le_of_ne hle_f fun heq ↦ hφ_ne (by rw [heq])
    exact ⟨hf_strict, hf_maps, hf0, hf1, hvarphi_spec P, hf_eq⟩

end LemmaNicceAndRankOneMaps

end Papers.arxiv_2606_20126
