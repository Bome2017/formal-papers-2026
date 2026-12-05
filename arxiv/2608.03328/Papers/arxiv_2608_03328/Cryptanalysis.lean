module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Hung Le, "Breaking ACDGV MinRank
   Gabidulin encryption schemes over matrix codes", arXiv:2608.03328 (v2),
   https://arxiv.org/abs/2608.03328v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03328.HybridModeling

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Cryptanalysis of EGMC-McEliece and EGMC-Niederreiter

Formalizes Section 5 (`article_asiacrypt.tex:1146-1241`) and Appendix C
(`article_asiacrypt.tex:1651-1762`) of *Breaking ACDGV MinRank Gabidulin encryption schemes over
matrix codes* (`arXiv:2608.03328v2`): rank-metric unique Gabidulin decoding, EGMC-McEliece and
EGMC-Niederreiter honest decryption, key-recovery decryption from an equivalent trapdoor, and a
concrete non-vacuity witness.

## Main declarations

* `rank_compress_le`, `rank_add_le`, `rank_neg`, `rank_sub_le`, `unique_gabidulin_decoding`.
* `egmcMcElieceEncrypt`, `egmcNiederreiterEncrypt`, `egmcNiederreiterEncrypt_eq_sum_col`,
  `ker_mulVecLin_eq_map_vecMat_iff`, `exists_parityCheckMatrix`, `exists_parityCheckMatrix_egmc`,
  `egmcMcEliece_decrypt_topLeft`, `egmcMcEliece_decrypt_fullBlock_residual`,
  `egmcNiederreiter_decrypt_syndrome`.
* `EGMCSecret.toEquivalentTrapdoor`, `trapdoorCompressHom`, `trapdoorCompressEquiv`,
  `trapdoorCompress_injOn`, `trapdoor_compressed_basis_linearIndependent`,
  `trapdoor_break_egmcMcEliece`, `trapdoor_break_egmcMcEliece_unique_message`,
  `trapdoor_break_egmcNiederreiter_decoding`, `trapdoor_break_egmcNiederreiter_error`,
  `trapdoor_break_egmcNiederreiter`, `exists_nondegenerate_egmc_cryptanalysis`.

## Source correspondence

* `article_asiacrypt.tex`: Section 5
  (`\label{sec:decoding_ciphertext}`, lines 1146–1241) and Appendix C
  (`\label{appendix:McEliece_Niederreiter_encryption_framework}`, lines 1651–1762).

## Implementation notes

* Appendix C (`fig:egmc_mceliece`, `article_asiacrypt.tex:1708`, and `fig:egmc_niederreiter`,
  `article_asiacrypt.tex:1753-1755`) writes `Y - (E' | N) * Q = ∑ μ_i M_i`, omitting the left
  scrambler `P` and bottom `ℓ₁` rows `(N' | N'')` of `P⁻¹ E Q⁻¹`.
  `egmcMcEliece_decrypt_fullBlock_residual` and `egmcNiederreiter_decrypt_syndrome` verify the
  sound full-block residual and error recovery.
-/

open scoped Matrix Finset

public section

namespace Papers.arxiv_2608_03328

section UniqueGabidulinDecoding

/-- Matrix compression does not increase rank: `rank (U * E * V) ≤ rank E`
(`article_asiacrypt.tex`, §5). -/
theorem rank_compress_le {F : Type*} [Field F] {m₀ m₁ n₀ n₁ : Type*}
    [Fintype m₀] [Fintype n₀] [Fintype n₁]
    (U : Matrix m₁ m₀ F) (E : Matrix m₀ n₀ F) (V : Matrix n₀ n₁ F) :
    (U * E * V).rank ≤ E.rank :=
  (Matrix.rank_mul_le_left (U * E) V).trans (Matrix.rank_mul_le_right U E)

/-- Subadditivity of matrix rank: `rank (A + B) ≤ rank A + rank B`. -/
theorem rank_add_le {F : Type*} [Field F] {μ ν : Type*} [Fintype ν]
    (A B : Matrix μ ν F) : (A + B).rank ≤ A.rank + B.rank := by
  have hltA := Module.rank_lt_aleph0 F (LinearMap.range A.mulVecLin)
  have hltB := Module.rank_lt_aleph0 F (LinearMap.range B.mulVecLin)
  have hadd : LinearMap.rank (A + B).mulVecLin ≤
      LinearMap.rank A.mulVecLin + LinearMap.rank B.mulVecLin := by
    rw [Matrix.mulVecLin_add]; exact LinearMap.rank_add_le A.mulVecLin B.mulVecLin
  have htoNat := Cardinal.toNat_le_toNat hadd (Cardinal.add_lt_aleph0 hltA hltB)
  rwa [Cardinal.toNat_add hltA hltB] at htoNat

/-- Negation preserves matrix rank: `rank (-A) = rank A`. -/
theorem rank_neg {F : Type*} [Field F] {μ ν : Type*} [Fintype ν]
    (A : Matrix μ ν F) : (-A).rank = A.rank := by
  simpa using Matrix.rank_smul_of_mem_nonZeroDivisors A
    (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr (one_ne_zero (α := F))))

/-- Rank triangle inequality for matrix differences: `rank (A - B) ≤ rank A + rank B`. -/
theorem rank_sub_le {F : Type*} [Field F] {μ ν : Type*} [Fintype ν]
    (A B : Matrix μ ν F) : (A - B).rank ≤ A.rank + B.rank := by
  rw [sub_eq_add_neg]; exact (rank_add_le A (-B)).trans_eq (by rw [rank_neg])

/-- **Unique Gabidulin decoding** up to `2 * r < n - k + 1`
(`article_asiacrypt.tex`, §2.2, §5): if `C₁ + E₁ = C₂ + E₂` with `C₁, C₂` in
`matrixGabidulinCode γ g k` and `E₁.rank, E₂.rank ≤ r`, then `C₁ = C₂` and `E₁ = E₂`. -/
theorem unique_gabidulin_decoding {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {k m n r : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (γ : Module.Basis (Fin m) F E)
    {g : Fin n → E} (hg : LinearIndependent F g) {C₁ C₂ : Matrix (Fin m) (Fin n) F}
    (hC₁ : C₁ ∈ RankMetric.matrixGabidulinCode γ g k)
    (hC₂ : C₂ ∈ RankMetric.matrixGabidulinCode γ g k)
    {E₁ E₂ : Matrix (Fin m) (Fin n) F} (hE₁ : E₁.rank ≤ r) (hE₂ : E₂.rank ≤ r)
    (hr : 2 * r < n - k + 1) (heq : C₁ + E₁ = C₂ + E₂) :
    C₁ = C₂ ∧ E₁ = E₂ := by
  have hC : C₁ = C₂ := by
    by_contra hne
    have hdiff : C₁ - C₂ = E₂ - E₁ :=
      eq_sub_of_add_eq (by rw [sub_add_eq_add_sub, heq, add_sub_cancel_left])
    have hlow : n - k + 1 ≤ (C₁ - C₂).rank := by
      simpa [Fintype.card_fin] using RankMetric.le_rank_of_mem_matrixGabidulinCode γ hg hk
        (by simpa using hkn) (Submodule.sub_mem _ hC₁ hC₂) (sub_ne_zero.mpr hne)
    have hup : (C₁ - C₂).rank ≤ 2 * r := by
      rw [hdiff]; exact (rank_sub_le E₂ E₁).trans (by omega)
    omega
  refine ⟨hC, ?_⟩
  subst hC; exact add_left_cancel heq

end UniqueGabidulinDecoding

section AppendixDSchemesAndDecryption

private lemma gl_mul_cancel {F : Type*} [Field F] {a b : ℕ}
    (L : GL (Fin a) F) (R : GL (Fin b) F) (X : Matrix (Fin a) (Fin b) F) :
    L⁻¹.val * (L.val * X * R.val) * R⁻¹.val = X := by
  rw [Matrix.mul_assoc L⁻¹.val, Matrix.mul_assoc (L.val * X), ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Matrix.mul_one, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.one_mul]

private lemma gl_mul_cancel_inv {F : Type*} [Field F] {a b : ℕ}
    (L : GL (Fin a) F) (R : GL (Fin b) F) (X : Matrix (Fin a) (Fin b) F) :
    L.val * (L⁻¹.val * X * R⁻¹.val) * R.val = X := by
  rw [Matrix.mul_assoc L.val, Matrix.mul_assoc (L⁻¹.val * X), ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.mul_one, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Matrix.one_mul]

private lemma sum_smul_eq_of_li {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {ι : Type*} [Fintype ι] {b : ι → M} (hb : LinearIndependent F b) {u v : ι → F}
    (heq : ∑ i : ι, u i • b i = ∑ i : ι, v i • b i) : u = v := by
  have h0 : ∑ i : ι, (u i - v i) • b i = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, heq, sub_self]
  ext i
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hb (fun j ↦ u j - v j) h0 i)

private lemma topLeft_eq_compressMap {F : Type*} [Field F] {m n ℓ₁ ℓ₂ : ℕ}
    (P : GL (Fin (m + ℓ₁)) F) (Q : GL (Fin (n + ℓ₂)) F)
    (Z : Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F) :
    rowTrunc m ℓ₁ F * (P⁻¹.val * Z * Q⁻¹.val) *
        colExtend n ℓ₂ (1 : Matrix (Fin n) (Fin n) F) =
      compressMap (rowTrunc m ℓ₁ F * P⁻¹.val)
        (Q⁻¹.val * colExtend n ℓ₂ (1 : Matrix (Fin n) (Fin n) F)) Z := by
  rw [compressMap_apply]; simp only [Matrix.mul_assoc]

private lemma rowTrunc_mul_colExtend_one_apply {F : Type*} [Field F] {m n ℓ₁ ℓ₂ : ℕ}
    (X : Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F) (i : Fin m) (j : Fin n) :
    (rowTrunc m ℓ₁ F * X * colExtend n ℓ₂ (1 : Matrix (Fin n) (Fin n) F)) i j =
      X (Fin.castAdd ℓ₁ i) (Fin.castAdd ℓ₂ j) := by
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  have hz₁ : ∑ s : Fin ℓ₂, (rowTrunc m ℓ₁ F * X) i (Fin.natAdd n s) *
      colExtend n ℓ₂ (1 : Matrix (Fin n) (Fin n) F) (Fin.natAdd n s) j = 0 := by
    simp [colExtend_natAdd]
  rw [hz₁, add_zero, Finset.sum_eq_single j]
  · rw [colExtend_castAdd, Matrix.one_apply_eq, mul_one, Matrix.mul_apply, Fin.sum_univ_add]
    have hz₂ : ∑ r : Fin ℓ₁, rowTrunc m ℓ₁ F i (Fin.natAdd m r) *
        X (Fin.natAdd m r) (Fin.castAdd ℓ₂ j) = 0 := by simp [rowTrunc_natAdd]
    rw [hz₂, add_zero, Finset.sum_eq_single i]
    · simp [rowTrunc_castAdd]
    · intro r _ hri; simp [rowTrunc_castAdd, hri.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro s _ hsj; simp [colExtend_castAdd, hsj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma blockEmbed_topLeft_eq {F : Type*} [Field F] {m n ℓ₁ ℓ₂ : ℕ}
    (X : Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F) :
    blockEmbed (rowTrunc m ℓ₁ F * X * colExtend n ℓ₂ (1 : Matrix (Fin n) (Fin n) F))
      (Matrix.of fun i j ↦ X (Fin.castAdd ℓ₁ i) (Fin.natAdd n j))
      (Matrix.of fun i j ↦ X (Fin.natAdd m i) (Fin.castAdd ℓ₂ j))
      (Matrix.of fun i j ↦ X (Fin.natAdd m i) (Fin.natAdd n j)) = X := by
  ext r s
  refine Fin.addCases (m := m) (n := ℓ₁) (fun r₀ ↦ Fin.addCases (m := n) (n := ℓ₂)
    (fun s₀ ↦ by
      rw [blockEmbed_castAdd_castAdd]; exact rowTrunc_mul_colExtend_one_apply X r₀ s₀)
    (fun _ ↦ by simp) s)
    (fun r₁ ↦ Fin.addCases (m := n) (n := ℓ₂) (fun _ ↦ by simp) (fun _ ↦ by simp) s) r

private lemma rrcTransform_topLeft {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {k m n ℓ₁ ℓ₂ : ℕ} (sk : EGMCSecret F E k m n ℓ₁ ℓ₂) (i : Fin (k * m)) :
    compressMap (rowTrunc m ℓ₁ F * sk.P⁻¹.val)
        (sk.Q⁻¹.val * colExtend n ℓ₂ (1 : Matrix (Fin n) (Fin n) F))
        (rrcTransform sk.P sk.Q sk.B sk.R sk.R' sk.R'' i) = sk.B i := by
  rw [← topLeft_eq_compressMap, rrcTransform_apply, gl_mul_cancel,
    rowTrunc_mul_blockEmbed_mul_colExtend, Matrix.mul_one]

section EncryptionAndParityCheck

variable {F : Type*} [Field F]

/-- **EGMC-McEliece encryption** (`article_asiacrypt.tex`, §5.1, `fig:egmc_mceliece`): given
public-key basis
`M`, message `μ`, and low-rank error `Err`, outputs `(∑ i, μ i • M i) + Err`. -/
def egmcMcElieceEncrypt {K a b : ℕ} (M : Fin K → Matrix (Fin a) (Fin b) F)
    (μ : Fin K → F) (Err : Matrix (Fin a) (Fin b) F) : Matrix (Fin a) (Fin b) F :=
  (∑ i : Fin K, μ i • M i) + Err

theorem egmcMcElieceEncrypt_def {K a b : ℕ} (M : Fin K → Matrix (Fin a) (Fin b) F)
    (μ : Fin K → F) (Err : Matrix (Fin a) (Fin b) F) :
    egmcMcElieceEncrypt M μ Err = (∑ i : Fin K, μ i • M i) + Err := by rfl

/-- **EGMC-Niederreiter encryption** (`article_asiacrypt.tex`, §5.2, `fig:egmc_niederreiter`): given
parity-check
matrix `Hbar` and low-rank error `Err`, outputs the syndrome `Hbar *ᵥ vecMat a b Err`. -/
noncomputable def egmcNiederreiterEncrypt {p a b : ℕ} (Hbar : Matrix (Fin p) (Fin (a * b)) F)
    (Err : Matrix (Fin a) (Fin b) F) : Fin p → F :=
  Hbar *ᵥ vecMat a b Err

theorem egmcNiederreiterEncrypt_def {p a b : ℕ} (Hbar : Matrix (Fin p) (Fin (a * b)) F)
    (Err : Matrix (Fin a) (Fin b) F) :
    egmcNiederreiterEncrypt Hbar Err = Hbar *ᵥ vecMat a b Err := by rfl

/-- Column-sum expansion of `egmcNiederreiterEncrypt` (`article_asiacrypt.tex`,
`fig:egmc_niederreiter`). -/
theorem egmcNiederreiterEncrypt_eq_sum_col {p a b : ℕ}
    (Hbar : Matrix (Fin p) (Fin (a * b)) F) (Err : Matrix (Fin a) (Fin b) F) :
    egmcNiederreiterEncrypt Hbar Err = ∑ i : Fin (a * b), vecMat a b Err i • Hbar.col i := by
  ext r
  rw [egmcNiederreiterEncrypt_def, Matrix.mulVec, dotProduct, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, Matrix.col_apply, mul_comm]

/-- A matrix `Hbar` has `ker Hbar.mulVecLin = C.map (vecMat a b)` iff it is a parity-check
matrix for `C` (`article_asiacrypt.tex`, §5.2, `fig:egmc_niederreiter`). -/
theorem ker_mulVecLin_eq_map_vecMat_iff {a b p : ℕ}
    (C : Submodule F (Matrix (Fin a) (Fin b) F)) (Hbar : Matrix (Fin p) (Fin (a * b)) F) :
    LinearMap.ker Hbar.mulVecLin = C.map (vecMat a b).toLinearMap ↔
      ∀ X : Matrix (Fin a) (Fin b) F, Hbar *ᵥ vecMat a b X = 0 ↔ X ∈ C := by
  constructor
  · intro h X
    have hmem : vecMat a b X ∈ LinearMap.ker Hbar.mulVecLin ↔
        vecMat a b X ∈ C.map (vecMat a b).toLinearMap := by rw [h]
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_map] at hmem
    refine hmem.trans ⟨?_, fun hX ↦ ⟨X, hX, rfl⟩⟩
    rintro ⟨Y, hY, hYX⟩; rwa [← (vecMat a b).injective hYX]
  · intro h; ext v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_map]
    constructor
    · intro hv; refine ⟨matVec a b v, ?_, vecMat_matVec a b v⟩; rw [← h, vecMat_matVec]; exact hv
    · rintro ⟨X, hX, rfl⟩; exact (h X).mpr hX

private lemma sub_mem_of_syndrome_eq {a b p : ℕ}
    {C : Submodule F (Matrix (Fin a) (Fin b) F)} {Hbar : Matrix (Fin p) (Fin (a * b)) F}
    (hH : LinearMap.ker Hbar.mulVecLin = C.map (vecMat a b).toLinearMap)
    {Err Y : Matrix (Fin a) (Fin b) F}
    (hY : Hbar *ᵥ vecMat a b Y = egmcNiederreiterEncrypt Hbar Err) : Y - Err ∈ C := by
  rw [← (ker_mulVecLin_eq_map_vecMat_iff C Hbar).mp hH, map_sub, Matrix.mulVec_sub, hY,
    egmcNiederreiterEncrypt_def, sub_self]

/-- Every matrix code `C ≤ Matrix (Fin a) (Fin b) F` admits a parity-check matrix of exact
dimension `(a * b - finrank F C) × (a * b)`. -/
theorem exists_parityCheckMatrix {a b : ℕ} (C : Submodule F (Matrix (Fin a) (Fin b) F)) :
    ∃ Hbar : Matrix (Fin (a * b - Module.finrank F C)) (Fin (a * b)) F,
      LinearMap.ker Hbar.mulVecLin = C.map (vecMat a b).toLinearMap := by
  let W : Submodule F (Fin (a * b) → F) := C.map (vecMat a b).toLinearMap
  have hfin : Module.finrank F ((Fin (a * b) → F) ⧸ W) = a * b - Module.finrank F C := by
    have hq := Submodule.finrank_quotient_add_finrank W
    have hW : Module.finrank F W = Module.finrank F C := LinearEquiv.finrank_map_eq _ C
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hW] at hq; omega
  let bQ := Module.finBasisOfFinrankEq F ((Fin (a * b) → F) ⧸ W) hfin
  let φ : (Fin (a * b) → F) →ₗ[F] (Fin (a * b - Module.finrank F C) → F) :=
    bQ.equivFun.toLinearMap.comp W.mkQ
  refine ⟨LinearMap.toMatrix' φ, ?_⟩
  rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  ext v; simp [φ, W]

end EncryptionAndParityCheck

section HonestDecryption

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]

/-- Existence of a `((m + ℓ₁) * (n + ℓ₂) - k * m) × ((m + ℓ₁) * (n + ℓ₂))` parity-check matrix
for any EGMC secret `sk` (`article_asiacrypt.tex`, `fig:egmc_niederreiter`). -/
theorem exists_parityCheckMatrix_egmc {k m n ℓ₁ ℓ₂ : ℕ} (sk : EGMCSecret F E k m n ℓ₁ ℓ₂) :
    ∃ Hbar : Matrix (Fin ((m + ℓ₁) * (n + ℓ₂) - k * m)) (Fin ((m + ℓ₁) * (n + ℓ₂))) F,
      LinearMap.ker Hbar.mulVecLin = sk.code.map (vecMat (m + ℓ₁) (n + ℓ₂)).toLinearMap := by
  rw [← sk.finrank_code]; exact exists_parityCheckMatrix sk.code

/-- **Honest EGMC-McEliece secret-key decryption** (`article_asiacrypt.tex`, `fig:egmc_mceliece`):
when `1 ≤ k ≤ m`
and `2 * r < m - k + 1`, projecting `P⁻¹ * Y * Q⁻¹` to its top-left `m × m` block recovers
`C_top = ∑ i, μ i • sk.B i`, `E_top`, and `μ` via unique Gabidulin decoding. -/
theorem egmcMcEliece_decrypt_topLeft {k m ℓ₁ ℓ₂ r : ℕ} (sk : EGMCSecret F E k m m ℓ₁ ℓ₂)
    (hk : 1 ≤ k) (hkm : k ≤ m) (μ : Fin (k * m) → F)
    (Err : Matrix (Fin (m + ℓ₁)) (Fin (m + ℓ₂)) F)
    (hErr : Err.rank ≤ r) (hr : 2 * r < m - k + 1) :
    let M := rrcTransform sk.P sk.Q sk.B sk.R sk.R' sk.R''
    let Y := egmcMcElieceEncrypt M μ Err
    let Y_top := rowTrunc m ℓ₁ F * (sk.P⁻¹.val * Y * sk.Q⁻¹.val) *
      colExtend m ℓ₂ (1 : Matrix (Fin m) (Fin m) F)
    let C_top := ∑ i : Fin (k * m), μ i • sk.B i
    let E_top := rowTrunc m ℓ₁ F * (sk.P⁻¹.val * Err * sk.Q⁻¹.val) *
      colExtend m ℓ₂ (1 : Matrix (Fin m) (Fin m) F)
    Y_top = C_top + E_top ∧
      C_top ∈ RankMetric.matrixGabidulinCode sk.γ sk.g k ∧
      E_top.rank ≤ r ∧
      (∀ C' ∈ RankMetric.matrixGabidulinCode sk.γ sk.g k, ∀ E' : Matrix (Fin m) (Fin m) F,
        E'.rank ≤ r → Y_top = C' + E' → C' = C_top ∧ E' = E_top) ∧
      (∀ μ' : Fin (k * m) → F, ∑ i : Fin (k * m), μ' i • sk.B i = C_top → μ' = μ) := by
  intro M Y Y_top C_top E_top
  have hY_eq : Y_top = C_top + E_top := by
    dsimp only [Y_top, E_top]
    rw [topLeft_eq_compressMap, topLeft_eq_compressMap]
    dsimp only [Y]; rw [egmcMcElieceEncrypt_def, map_add, map_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, rrcTransform_topLeft])
  have hC_mem : C_top ∈ RankMetric.matrixGabidulinCode sk.γ sk.g k := by
    rw [← sk.hB_span]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hE_rk : E_top.rank ≤ r := by
    dsimp only [E_top]; rw [topLeft_eq_compressMap, compressMap_apply]
    exact (rank_compress_le _ Err _).trans hErr
  refine ⟨hY_eq, hC_mem, hE_rk, ?_, ?_⟩
  · intro C' hC' E' hE' heq
    exact unique_gabidulin_decoding hk hkm sk.γ sk.hg hC' hC_mem hE' hE_rk hr (heq.symm.trans hY_eq)
  · intro μ' hμ'; exact sum_smul_eq_of_li sk.hB_li hμ'

/-- **Sound full-block residual for EGMC-McEliece** (`article_asiacrypt.tex:1708`,
`fig:egmc_mceliece`): contrasting Appendix C's `fig:egmc_mceliece` (which omits `P` and the bottom
`ℓ₁` rows), the full-block residual `Y - P * blockEmbed E' N N' N'' * Q = ∑ i, μ i • M i` holds
for the remaining blocks `(N, N', N'')` of `P⁻¹ * Err * Q⁻¹`, and for fixed `E'` uniquely
determines `(μ, N, N', N'')`. -/
theorem egmcMcEliece_decrypt_fullBlock_residual {k m ℓ₁ ℓ₂ : ℕ}
    (sk : EGMCSecret F E k m m ℓ₁ ℓ₂) (μ : Fin (k * m) → F)
    (Err : Matrix (Fin (m + ℓ₁)) (Fin (m + ℓ₂)) F) :
    let M := rrcTransform sk.P sk.Q sk.B sk.R sk.R' sk.R''
    let Y := egmcMcElieceEncrypt M μ Err
    let E' := rowTrunc m ℓ₁ F * (sk.P⁻¹.val * Err * sk.Q⁻¹.val) *
      colExtend m ℓ₂ (1 : Matrix (Fin m) (Fin m) F)
    (∃ (N : Matrix (Fin m) (Fin ℓ₂) F) (N' : Matrix (Fin ℓ₁) (Fin m) F)
        (N'' : Matrix (Fin ℓ₁) (Fin ℓ₂) F),
      Y - sk.P.val * blockEmbed E' N N' N'' * sk.Q.val = ∑ i : Fin (k * m), μ i • M i) ∧
      (∀ (μ' : Fin (k * m) → F) (N : Matrix (Fin m) (Fin ℓ₂) F)
        (N' : Matrix (Fin ℓ₁) (Fin m) F) (N'' : Matrix (Fin ℓ₁) (Fin ℓ₂) F),
        Y - sk.P.val * blockEmbed E' N N' N'' * sk.Q.val = ∑ i : Fin (k * m), μ' i • M i →
        μ' = μ ∧ blockEmbed E' N N' N'' = sk.P⁻¹.val * Err * sk.Q⁻¹.val) := by
  intro M Y E'
  let X := sk.P⁻¹.val * Err * sk.Q⁻¹.val
  let π := compressMap (rowTrunc m ℓ₁ F * sk.P⁻¹.val)
    (sk.Q⁻¹.val * colExtend m ℓ₂ (1 : Matrix (Fin m) (Fin m) F))
  constructor
  · refine ⟨Matrix.of fun i j ↦ X (Fin.castAdd ℓ₁ i) (Fin.natAdd m j),
      Matrix.of fun i j ↦ X (Fin.natAdd m i) (Fin.castAdd ℓ₂ j),
      Matrix.of fun i j ↦ X (Fin.natAdd m i) (Fin.natAdd m j), ?_⟩
    rw [blockEmbed_topLeft_eq X, gl_mul_cancel_inv sk.P sk.Q Err]; simp [Y, egmcMcElieceEncrypt_def]
  · intro μ' N N' N'' hres
    have hμ' : μ' = μ := by
      have hproj := congrArg π hres
      have hπ_sum : ∀ c : Fin (k * m) → F, π (∑ i, c i • M i) = ∑ i, c i • sk.B i := fun c ↦ by
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, rrcTransform_topLeft]
      have hπ_blk : π (sk.P.val * blockEmbed E' N N' N'' * sk.Q.val) = E' := by
        dsimp only [π]
        rw [← topLeft_eq_compressMap, gl_mul_cancel, rowTrunc_mul_blockEmbed_mul_colExtend,
          Matrix.mul_one]
      have hπ_Y : π Y = (∑ i, μ i • sk.B i) + E' := by
        dsimp only [Y]; rw [egmcMcElieceEncrypt_def, map_add, hπ_sum]
        exact congrArg _ (topLeft_eq_compressMap sk.P sk.Q Err).symm
      rw [map_sub, hπ_Y, hπ_blk, add_sub_cancel_right, hπ_sum] at hproj
      exact (sum_smul_eq_of_li sk.hB_li hproj).symm
    refine ⟨hμ', ?_⟩
    have hEeq : sk.P.val * blockEmbed E' N N' N'' * sk.Q.val = Err := by
      rw [hμ'] at hres; dsimp only [Y] at hres; rw [egmcMcElieceEncrypt_def] at hres
      exact (add_left_cancel (sub_eq_iff_eq_add.mp hres)).symm
    rw [← hEeq, gl_mul_cancel]

/-- **Honest EGMC-Niederreiter secret-key decryption** (`article_asiacrypt.tex`,
`fig:egmc_niederreiter`): for any
syndrome preimage `Y`, `Y - Err ∈ sk.code`, Gabidulin decoding recovers `E_top`, and the joint
linear system uniquely determines the entire error matrix `Err`. -/
theorem egmcNiederreiter_decrypt_syndrome {k m ℓ₁ ℓ₂ p r : ℕ}
    (sk : EGMCSecret F E k m m ℓ₁ ℓ₂) (hk : 1 ≤ k) (hkm : k ≤ m)
    (Hbar : Matrix (Fin p) (Fin ((m + ℓ₁) * (m + ℓ₂))) F)
    (hH : LinearMap.ker Hbar.mulVecLin = sk.code.map (vecMat (m + ℓ₁) (m + ℓ₂)).toLinearMap)
    (Err : Matrix (Fin (m + ℓ₁)) (Fin (m + ℓ₂)) F) (hErr : Err.rank ≤ r)
    (hr : 2 * r < m - k + 1) (Y : Matrix (Fin (m + ℓ₁)) (Fin (m + ℓ₂)) F)
    (hY : Hbar *ᵥ vecMat (m + ℓ₁) (m + ℓ₂) Y = egmcNiederreiterEncrypt Hbar Err) :
    let Y_top := rowTrunc m ℓ₁ F * (sk.P⁻¹.val * Y * sk.Q⁻¹.val) *
      colExtend m ℓ₂ (1 : Matrix (Fin m) (Fin m) F)
    let E_top := rowTrunc m ℓ₁ F * (sk.P⁻¹.val * Err * sk.Q⁻¹.val) *
      colExtend m ℓ₂ (1 : Matrix (Fin m) (Fin m) F)
    Y - Err ∈ sk.code ∧
      (∃ C_top ∈ RankMetric.matrixGabidulinCode sk.γ sk.g k,
        Y_top = C_top + E_top ∧ E_top.rank ≤ r) ∧
      (∀ C' ∈ RankMetric.matrixGabidulinCode sk.γ sk.g k, ∀ E' : Matrix (Fin m) (Fin m) F,
        E'.rank ≤ r → Y_top = C' + E' → E' = E_top) ∧
      (∀ E_hat : Matrix (Fin (m + ℓ₁)) (Fin (m + ℓ₂)) F,
        Hbar *ᵥ vecMat (m + ℓ₁) (m + ℓ₂) E_hat = egmcNiederreiterEncrypt Hbar Err →
        rowTrunc m ℓ₁ F * (sk.P⁻¹.val * E_hat * sk.Q⁻¹.val) *
          colExtend m ℓ₂ (1 : Matrix (Fin m) (Fin m) F) = E_top →
        E_hat = Err) := by
  intro Y_top E_top
  let π := compressMap (rowTrunc m ℓ₁ F * sk.P⁻¹.val)
    (sk.Q⁻¹.val * colExtend m ℓ₂ (1 : Matrix (Fin m) (Fin m) F))
  have hYE := sub_mem_of_syndrome_eq hH hY
  obtain ⟨A, R, R', R'', hA, hdecomp⟩ := sk.mem_code_exists_block hYE
  have hC_eq : π (Y - Err) = A := by
    dsimp only [π]
    rw [← topLeft_eq_compressMap, hdecomp, gl_mul_cancel, rowTrunc_mul_blockEmbed_mul_colExtend,
      Matrix.mul_one]
  have hY_split : Y_top = A + E_top := by
    dsimp only [Y_top, E_top]
    rw [topLeft_eq_compressMap, topLeft_eq_compressMap, ← hC_eq, map_sub, sub_add_cancel]
  have hE_rk : E_top.rank ≤ r := by
    dsimp only [E_top]; rw [topLeft_eq_compressMap, compressMap_apply]
    exact (rank_compress_le _ Err _).trans hErr
  refine ⟨hYE, ⟨A, hA, hY_split, hE_rk⟩, ?_, ?_⟩
  · intro C' hC' E' hE' heq
    exact (unique_gabidulin_decoding hk hkm sk.γ sk.hg hC' hA hE' hE_rk hr
      (heq.symm.trans hY_split)).2
  · intro E_hat hE_hat_syn hE_hat_top
    have hdiff_mem := sub_mem_of_syndrome_eq hH hE_hat_syn
    rw [EGMCSecret.code_def, rrcCode_def] at hdiff_mem
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hdiff_mem
    have hsum_diff : ∑ i : Fin (k * m),
        c i • rrcTransform sk.P sk.Q sk.B sk.R sk.R' sk.R'' i = E_hat - Err := by
      rw [← hc]
      exact (Finsupp.sum_fintype c
        (fun i a ↦ a • rrcTransform sk.P sk.Q sk.B sk.R sk.R' sk.R'' i)
        (fun _ ↦ zero_smul _ _)).symm
    have htop0 : ∑ i : Fin (k * m), c i • sk.B i = 0 := by
      calc ∑ i : Fin (k * m), c i • sk.B i
          = π (∑ i, c i • rrcTransform sk.P sk.Q sk.B sk.R sk.R' sk.R'' i) := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, rrcTransform_topLeft]
        _ = π E_hat - π Err := by rw [hsum_diff, map_sub]
        _ = 0 := by
            dsimp only [π]; rw [← topLeft_eq_compressMap, ← topLeft_eq_compressMap, hE_hat_top]
            exact sub_self _
    have hc0 : ∀ i, c i = 0 := Fintype.linearIndependent_iff.mp sk.hB_li c htop0
    exact sub_eq_zero.mp (by rw [← hsum_diff]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hc0 i])

end HonestDecryption

end AppendixDSchemesAndDecryption

section EquivalentTrapdoorCryptanalysis

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]

/-- Every `EGMCSecret` induces a canonical `EGMCSearchEquivalentTrapdoor` via
`U₀ = [I_m | 0] P⁻¹` and `V₀ = Q⁻¹ [I_n; 0]`. -/
noncomputable def EGMCSecret.toEquivalentTrapdoor {k m n ℓ₁ ℓ₂ : ℕ}
    (sk : EGMCSecret F E k m n ℓ₁ ℓ₂) :
    EGMCSearchEquivalentTrapdoor F E k m n ℓ₁ ℓ₂ sk.code where
  γ := sk.γ
  g := sk.g
  hg := sk.hg
  U₀ := rowTrunc m ℓ₁ F * sk.P⁻¹.val
  V₀ := sk.Q⁻¹.val * colExtend n ℓ₂ (1 : Matrix (Fin n) (Fin n) F)
  hU₀_rank := by
    have hmul : (rowTrunc m ℓ₁ F * sk.P⁻¹.val).rank = (rowTrunc m ℓ₁ F).rank := by
      refine le_antisymm (Matrix.rank_mul_le_left _ _) ?_
      calc (rowTrunc m ℓ₁ F).rank
          = ((rowTrunc m ℓ₁ F * sk.P⁻¹.val) * sk.P.val).rank := by
            rw [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
        _ ≤ (rowTrunc m ℓ₁ F * sk.P⁻¹.val).rank := Matrix.rank_mul_le_left _ _
    rw [hmul, rank_rowTrunc]
  hV₀_rank := by
    have hmul : (sk.Q⁻¹.val * colExtend n ℓ₂ (1 : Matrix (Fin n) (Fin n) F)).rank =
        (colExtend n ℓ₂ (1 : Matrix (Fin n) (Fin n) F)).rank := by
      refine le_antisymm (Matrix.rank_mul_le_right _ _) ?_
      calc (colExtend n ℓ₂ (1 : Matrix (Fin n) (Fin n) F)).rank
          = (sk.Q.val * (sk.Q⁻¹.val * colExtend n ℓ₂ (1 : Matrix (Fin n) (Fin n) F))).rank := by
            rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
        _ ≤ (sk.Q⁻¹.val * colExtend n ℓ₂ (1 : Matrix (Fin n) (Fin n) F)).rank :=
            Matrix.rank_mul_le_right _ _
    rw [hmul, rank_colExtend_eq, Matrix.rank_one, Fintype.card_fin]
  hcomp := by
    ext Y; rw [Submodule.mem_map]
    constructor
    · rintro ⟨X, hX, rfl⟩
      obtain ⟨A, R, R', R'', hA, rfl⟩ := sk.mem_code_exists_block hX
      rwa [← topLeft_eq_compressMap, gl_mul_cancel sk.P sk.Q,
        rowTrunc_mul_blockEmbed_mul_colExtend, Matrix.mul_one]
    · intro hY; rw [← sk.hB_span] at hY
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hY
      refine ⟨∑ i : Fin (k * m), c i • rrcTransform sk.P sk.Q sk.B sk.R sk.R' sk.R'' i, ?_, ?_⟩
      · rw [EGMCSecret.code_def, rrcCode_def]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · rw [map_sum]
        calc ∑ i : Fin (k * m), compressMap (rowTrunc m ℓ₁ F * sk.P⁻¹.val)
              (sk.Q⁻¹.val * colExtend n ℓ₂ (1 : Matrix (Fin n) (Fin n) F))
              (c i • rrcTransform sk.P sk.Q sk.B sk.R sk.R' sk.R'' i)
            = ∑ i : Fin (k * m), c i • sk.B i :=
              Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, rrcTransform_topLeft]
          _ = Y := by
              rw [← hc]
              exact (Finsupp.sum_fintype c (fun i a ↦ a • sk.B i) (fun _ ↦ zero_smul _ _)).symm

/-- Restricted `F`-linear map `C →ₗ[F] matrixGabidulinCode td.γ td.g k` induced by an
equivalent trapdoor `td` (`article_asiacrypt.tex`, §5.1). -/
noncomputable def trapdoorCompressHom {k m n ℓ₁ ℓ₂ : ℕ}
    {C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)}
    (td : EGMCSearchEquivalentTrapdoor F E k m n ℓ₁ ℓ₂ C) :
    C →ₗ[F] RankMetric.matrixGabidulinCode td.γ td.g k :=
  LinearMap.codRestrict (RankMetric.matrixGabidulinCode td.γ td.g k)
    ((compressMap td.U₀ td.V₀).comp C.subtype) fun X ↦ by
      rw [← td.hcomp]; exact Submodule.mem_map_of_mem X.2

@[simp]
theorem trapdoorCompressHom_apply {k m n ℓ₁ ℓ₂ : ℕ}
    {C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)}
    (td : EGMCSearchEquivalentTrapdoor F E k m n ℓ₁ ℓ₂ C) (X : C) :
    (trapdoorCompressHom td X : Matrix (Fin m) (Fin n) F) = td.U₀ * X.1 * td.V₀ := by
  change compressMap td.U₀ td.V₀ X.1 = td.U₀ * X.1 * td.V₀
  exact compressMap_apply td.U₀ td.V₀ X.1

/-- When `finrank F C = k * m` and `k ≤ n`, `trapdoorCompressHom td` is bijective
(`article_asiacrypt.tex`, §5.1). -/
theorem trapdoorCompressHom_bijective {k m n ℓ₁ ℓ₂ : ℕ}
    {C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)}
    (td : EGMCSearchEquivalentTrapdoor F E k m n ℓ₁ ℓ₂ C)
    (hdim : Module.finrank F C = k * m) (hkn : k ≤ n) :
    Function.Bijective (trapdoorCompressHom td) := by
  have hsurj : Function.Surjective (trapdoorCompressHom td) := by
    rintro ⟨Y, hY⟩; rw [← td.hcomp, Submodule.mem_map] at hY
    rcases hY with ⟨X, hX, hXY⟩; exact ⟨⟨X, hX⟩, Subtype.ext hXY⟩
  have hfin_eq : Module.finrank F C =
      Module.finrank F (RankMetric.matrixGabidulinCode td.γ td.g k) := by
    rw [hdim, RankMetric.finrank_matrixGabidulinCode td.γ td.hg (by simpa using hkn),
      Fintype.card_fin, mul_comm]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mpr hsurj, hsurj⟩

/-- `F`-linear isomorphism `C ≃ₗ[F] matrixGabidulinCode td.γ td.g k` induced by an equivalent
trapdoor `td` whenever `finrank F C = k * m` and `k ≤ n` (`article_asiacrypt.tex`, §5.1). -/
noncomputable def trapdoorCompressEquiv {k m n ℓ₁ ℓ₂ : ℕ}
    {C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)}
    (td : EGMCSearchEquivalentTrapdoor F E k m n ℓ₁ ℓ₂ C)
    (hdim : Module.finrank F C = k * m) (hkn : k ≤ n) :
    C ≃ₗ[F] RankMetric.matrixGabidulinCode td.γ td.g k :=
  LinearEquiv.ofBijective (trapdoorCompressHom td) (trapdoorCompressHom_bijective td hdim hkn)

@[simp]
theorem trapdoorCompressEquiv_apply {k m n ℓ₁ ℓ₂ : ℕ}
    {C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)}
    (td : EGMCSearchEquivalentTrapdoor F E k m n ℓ₁ ℓ₂ C)
    (hdim : Module.finrank F C = k * m) (hkn : k ≤ n) (X : C) :
    (trapdoorCompressEquiv td hdim hkn X : Matrix (Fin m) (Fin n) F) = td.U₀ * X.1 * td.V₀ := by
  exact trapdoorCompressHom_apply td X

/-- Injectivity of `compressMap td.U₀ td.V₀` on `C` when `finrank F C = k * m` and `k ≤ n`. -/
theorem trapdoorCompress_injOn {k m n ℓ₁ ℓ₂ : ℕ}
    {C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)}
    (td : EGMCSearchEquivalentTrapdoor F E k m n ℓ₁ ℓ₂ C)
    (hdim : Module.finrank F C = k * m) (hkn : k ≤ n) :
    Set.InjOn (compressMap td.U₀ td.V₀) (C : Set (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)) := by
  intro X hX Y hY hXY
  exact congrArg Subtype.val ((trapdoorCompressHom_bijective td hdim hkn).1
    (Subtype.ext hXY : trapdoorCompressHom td ⟨X, hX⟩ = trapdoorCompressHom td ⟨Y, hY⟩))

private lemma compressed_sum_mem_gabidulin {k m n ℓ₁ ℓ₂ : ℕ}
    {C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)}
    (td : EGMCSearchEquivalentTrapdoor F E k m n ℓ₁ ℓ₂ C)
    {M : Fin (k * m) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F}
    (hM_span : Submodule.span F (Set.range M) = C) (μ : Fin (k * m) → F) :
    ∑ i : Fin (k * m), μ i • (td.U₀ * M i * td.V₀) ∈
      RankMetric.matrixGabidulinCode td.γ td.g k := by
  rw [← td.hcomp, Submodule.mem_map]
  refine ⟨∑ i : Fin (k * m), μ i • M i, ?_, ?_⟩
  · rw [← hM_span]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, compressMap_apply]

/-- Compressing a basis `M` of `C` via an equivalent trapdoor `td` produces an `F`-linearly
independent family in `matrixGabidulinCode td.γ td.g k` (`article_asiacrypt.tex`, §5.1). -/
theorem trapdoor_compressed_basis_linearIndependent {k m n ℓ₁ ℓ₂ : ℕ}
    {C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)}
    (td : EGMCSearchEquivalentTrapdoor F E k m n ℓ₁ ℓ₂ C) (hkn : k ≤ n)
    {M : Fin (k * m) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F}
    (hM_li : LinearIndependent F M) (hM_span : Submodule.span F (Set.range M) = C) :
    LinearIndependent F (fun i ↦ td.U₀ * M i * td.V₀) := by
  have hdim : Module.finrank F C = k * m := by
    rw [← hM_span, finrank_span_eq_card hM_li, Fintype.card_fin]
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hsum_mem : ∑ j : Fin (k * m), c j • M j ∈ C := by
    rw [← hM_span]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hcomp0 : compressMap td.U₀ td.V₀ (∑ j : Fin (k * m), c j • M j) =
      compressMap td.U₀ td.V₀ 0 := by
    rw [map_sum, map_zero]; simpa [compressMap_apply, map_smul] using hc
  exact Fintype.linearIndependent_iff.mp hM_li c
    (trapdoorCompress_injOn td hdim hkn hsum_mem C.zero_mem hcomp0) i

/-- **Breaking EGMC-McEliece** (`article_asiacrypt.tex`, §5.1): given a basis `M` of `C` and
`Y = (∑ i, μ i • M i) + Err` (`Err.rank ≤ r`, `2 * r < n - k + 1`), `td.U₀ * Y * td.V₀` uniquely
decodes to `Cstar = ∑ i, μ i • (td.U₀ * M i * td.V₀)`, uniquely recovering `μ`. -/
theorem trapdoor_break_egmcMcEliece {k m n ℓ₁ ℓ₂ r : ℕ}
    {C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)}
    (td : EGMCSearchEquivalentTrapdoor F E k m n ℓ₁ ℓ₂ C) (hk : 1 ≤ k) (hkn : k ≤ n)
    (M : Fin (k * m) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (hM_li : LinearIndependent F M) (hM_span : Submodule.span F (Set.range M) = C)
    (μ : Fin (k * m) → F) (Err : Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (hErr : Err.rank ≤ r) (hr : 2 * r < n - k + 1) :
    let Y := egmcMcElieceEncrypt M μ Err
    let Cstar := ∑ i : Fin (k * m), μ i • (td.U₀ * M i * td.V₀)
    td.U₀ * Y * td.V₀ = Cstar + td.U₀ * Err * td.V₀ ∧
      Cstar ∈ RankMetric.matrixGabidulinCode td.γ td.g k ∧
      (td.U₀ * Err * td.V₀).rank ≤ r ∧
      (∀ C' ∈ RankMetric.matrixGabidulinCode td.γ td.g k, ∀ E' : Matrix (Fin m) (Fin n) F,
        E'.rank ≤ r → td.U₀ * Y * td.V₀ = C' + E' → C' = Cstar ∧ E' = td.U₀ * Err * td.V₀) ∧
      (∀ μ' : Fin (k * m) → F, ∑ i : Fin (k * m), μ' i • (td.U₀ * M i * td.V₀) = Cstar →
        μ' = μ) := by
  intro Y Cstar
  have hY_eq : td.U₀ * Y * td.V₀ = Cstar + td.U₀ * Err * td.V₀ := by
    have hcomp : compressMap td.U₀ td.V₀ Y = Cstar + td.U₀ * Err * td.V₀ := by
      dsimp only [Y, Cstar]
      rw [egmcMcElieceEncrypt_def, map_add, map_sum, compressMap_apply td.U₀ td.V₀ Err]
      exact congrArg (· + td.U₀ * Err * td.V₀)
        (Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, compressMap_apply])
    rwa [← compressMap_apply td.U₀ td.V₀ Y]
  have hC_mem := compressed_sum_mem_gabidulin td hM_span μ
  have hE_rk : (td.U₀ * Err * td.V₀).rank ≤ r := (rank_compress_le td.U₀ Err td.V₀).trans hErr
  have hli := trapdoor_compressed_basis_linearIndependent td hkn hM_li hM_span
  refine ⟨hY_eq, hC_mem, hE_rk, ?_, ?_⟩
  · intro C' hC' E' hE' heq
    exact unique_gabidulin_decoding hk hkn td.γ td.hg hC' hC_mem hE' hE_rk hr (heq.symm.trans hY_eq)
  · intro μ' hμ'; exact sum_smul_eq_of_li hli hμ'

/-- End-to-end uniqueness of EGMC-McEliece message recovery under an equivalent trapdoor
(`article_asiacrypt.tex`, §5.1). -/
theorem trapdoor_break_egmcMcEliece_unique_message {k m n ℓ₁ ℓ₂ r : ℕ}
    {C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)}
    (td : EGMCSearchEquivalentTrapdoor F E k m n ℓ₁ ℓ₂ C) (hk : 1 ≤ k) (hkn : k ≤ n)
    (M : Fin (k * m) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (hM_li : LinearIndependent F M) (hM_span : Submodule.span F (Set.range M) = C)
    (μ : Fin (k * m) → F) (Err : Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (hErr : Err.rank ≤ r) (hr : 2 * r < n - k + 1)
    (μ' : Fin (k * m) → F) (E' : Matrix (Fin m) (Fin n) F) (hE' : E'.rank ≤ r)
    (heq : td.U₀ * egmcMcElieceEncrypt M μ Err * td.V₀ =
      (∑ i : Fin (k * m), μ' i • (td.U₀ * M i * td.V₀)) + E') :
    μ' = μ := by
  have hbrk := trapdoor_break_egmcMcEliece td hk hkn M hM_li hM_span μ Err hErr hr
  exact hbrk.2.2.2.2 μ'
    (hbrk.2.2.2.1 _ (compressed_sum_mem_gabidulin td hM_span μ') E' hE' heq).1

/-- **Breaking EGMC-Niederreiter, Step 1** (`article_asiacrypt.tex`, §5.2): for any syndrome
preimage
`Y`, `Y - Err ∈ C` and Gabidulin decoding of `td.U₀ * Y * td.V₀` uniquely determines
`td.U₀ * Err * td.V₀`. -/
theorem trapdoor_break_egmcNiederreiter_decoding {k m n ℓ₁ ℓ₂ p r : ℕ}
    {C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)}
    (td : EGMCSearchEquivalentTrapdoor F E k m n ℓ₁ ℓ₂ C) (hk : 1 ≤ k) (hkn : k ≤ n)
    (Hbar : Matrix (Fin p) (Fin ((m + ℓ₁) * (n + ℓ₂))) F)
    (hH : LinearMap.ker Hbar.mulVecLin = C.map (vecMat (m + ℓ₁) (n + ℓ₂)).toLinearMap)
    (Err : Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F) (hErr : Err.rank ≤ r)
    (hr : 2 * r < n - k + 1) (Y : Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (hY : Hbar *ᵥ vecMat (m + ℓ₁) (n + ℓ₂) Y = egmcNiederreiterEncrypt Hbar Err) :
    Y - Err ∈ C ∧
      td.U₀ * Y * td.V₀ = td.U₀ * (Y - Err) * td.V₀ + td.U₀ * Err * td.V₀ ∧
      td.U₀ * (Y - Err) * td.V₀ ∈ RankMetric.matrixGabidulinCode td.γ td.g k ∧
      (td.U₀ * Err * td.V₀).rank ≤ r ∧
      (∀ C₀' ∈ RankMetric.matrixGabidulinCode td.γ td.g k, ∀ E' : Matrix (Fin m) (Fin n) F,
        E'.rank ≤ r → td.U₀ * Y * td.V₀ = C₀' + E' →
        C₀' = td.U₀ * (Y - Err) * td.V₀ ∧ E' = td.U₀ * Err * td.V₀) := by
  have hYE := sub_mem_of_syndrome_eq hH hY
  have hsplit : td.U₀ * Y * td.V₀ = td.U₀ * (Y - Err) * td.V₀ + td.U₀ * Err * td.V₀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_cancel]
  have hC₀ : td.U₀ * (Y - Err) * td.V₀ ∈ RankMetric.matrixGabidulinCode td.γ td.g k := by
    rw [← td.hcomp, Submodule.mem_map]; exact ⟨Y - Err, hYE, compressMap_apply td.U₀ td.V₀ _⟩
  have hErk : (td.U₀ * Err * td.V₀).rank ≤ r := (rank_compress_le td.U₀ Err td.V₀).trans hErr
  refine ⟨hYE, hsplit, hC₀, hErk, ?_⟩
  intro C₀' hC₀' E' hE' heq
  exact unique_gabidulin_decoding hk hkn td.γ td.hg hC₀' hC₀ hE' hErk hr (heq.symm.trans hsplit)

/-- **Breaking EGMC-Niederreiter, Step 2** (`article_asiacrypt.tex`, §5.2): the joint linear system
`(Hbar *ᵥ vec(E') = c ∧ td.U₀ * E' * td.V₀ = Estar)` has the unique solution `E' = Err`. -/
theorem trapdoor_break_egmcNiederreiter_error {k m n ℓ₁ ℓ₂ p : ℕ}
    {C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)}
    (td : EGMCSearchEquivalentTrapdoor F E k m n ℓ₁ ℓ₂ C)
    (hdim : Module.finrank F C = k * m) (hkn : k ≤ n)
    (Hbar : Matrix (Fin p) (Fin ((m + ℓ₁) * (n + ℓ₂))) F)
    (hH : LinearMap.ker Hbar.mulVecLin = C.map (vecMat (m + ℓ₁) (n + ℓ₂)).toLinearMap)
    (Err E' : Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (hE'c : Hbar *ᵥ vecMat (m + ℓ₁) (n + ℓ₂) E' = egmcNiederreiterEncrypt Hbar Err)
    (hE'comp : td.U₀ * E' * td.V₀ = td.U₀ * Err * td.V₀) : E' = Err := by
  have hmem := sub_mem_of_syndrome_eq hH hE'c
  have hcomp0 : compressMap td.U₀ td.V₀ (E' - Err) = compressMap td.U₀ td.V₀ 0 := by
    rw [compressMap_apply, compressMap_apply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_sub, Matrix.sub_mul, hE'comp, sub_self]
  exact sub_eq_zero.mp (trapdoorCompress_injOn td hdim hkn hmem C.zero_mem hcomp0)

/-- End-to-end **EGMC-Niederreiter decryption via equivalent trapdoor** (`article_asiacrypt.tex`,
§5.2):
Gabidulin decoding from `Y` plus solving the joint linear system uniquely recovers `Err` and
`vecMat _ _ Err`. -/
theorem trapdoor_break_egmcNiederreiter {k m n ℓ₁ ℓ₂ p r : ℕ}
    {C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)}
    (td : EGMCSearchEquivalentTrapdoor F E k m n ℓ₁ ℓ₂ C)
    (hdim : Module.finrank F C = k * m) (hk : 1 ≤ k) (hkn : k ≤ n)
    (Hbar : Matrix (Fin p) (Fin ((m + ℓ₁) * (n + ℓ₂))) F)
    (hH : LinearMap.ker Hbar.mulVecLin = C.map (vecMat (m + ℓ₁) (n + ℓ₂)).toLinearMap)
    (Err : Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F) (hErr : Err.rank ≤ r)
    (hr : 2 * r < n - k + 1) (Y E' : Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (hY : Hbar *ᵥ vecMat (m + ℓ₁) (n + ℓ₂) Y = egmcNiederreiterEncrypt Hbar Err)
    (C₀' : Matrix (Fin m) (Fin n) F) (hC₀' : C₀' ∈ RankMetric.matrixGabidulinCode td.γ td.g k)
    (hE'rk : (td.U₀ * E' * td.V₀).rank ≤ r)
    (heq : td.U₀ * Y * td.V₀ = C₀' + td.U₀ * E' * td.V₀)
    (hE'c : Hbar *ᵥ vecMat (m + ℓ₁) (n + ℓ₂) E' = egmcNiederreiterEncrypt Hbar Err) :
    E' = Err ∧ vecMat (m + ℓ₁) (n + ℓ₂) E' = vecMat (m + ℓ₁) (n + ℓ₂) Err := by
  have hdec := trapdoor_break_egmcNiederreiter_decoding td hk hkn Hbar hH Err hErr hr Y hY
  have hE := trapdoor_break_egmcNiederreiter_error td hdim hkn Hbar hH Err E' hE'c
    (hdec.2.2.2.2 C₀' hC₀' (td.U₀ * E' * td.V₀) hE'rk heq).2
  exact ⟨hE, congrArg (vecMat (m + ℓ₁) (n + ℓ₂)) hE⟩

end EquivalentTrapdoorCryptanalysis

section ConcreteNonVacuity

/-- **Non-vacuity witness** (`ZMod 2`, `GaloisField 2 3`, `k = 1`, `m = n = 3`, `ℓ₁ = ℓ₂ = 1`,
`r = 1`): the EGMC code, equivalent trapdoor, parity-check matrix, nonzero message, nonzero
rank-1 error, and Section 5 cryptanalytic decoding hypotheses hold jointly. -/
theorem exists_nondegenerate_egmc_cryptanalysis :
    ∃ (C : Submodule (ZMod 2) (Matrix (Fin (3 + 1)) (Fin (3 + 1)) (ZMod 2)))
      (td : EGMCSearchEquivalentTrapdoor (ZMod 2) (GaloisField 2 3) 1 3 3 1 1 C)
      (M : Fin (1 * 3) → Matrix (Fin (3 + 1)) (Fin (3 + 1)) (ZMod 2))
      (Hbar : Matrix (Fin ((3 + 1) * (3 + 1) - 1 * 3)) (Fin ((3 + 1) * (3 + 1))) (ZMod 2))
      (μ : Fin (1 * 3) → ZMod 2)
      (Err : Matrix (Fin (3 + 1)) (Fin (3 + 1)) (ZMod 2)),
      IsEGMCCode (ZMod 2) (GaloisField 2 3) 1 3 3 1 1 C ∧
      Module.finrank (ZMod 2) C = 1 * 3 ∧
      LinearIndependent (ZMod 2) M ∧ Submodule.span (ZMod 2) (Set.range M) = C ∧
      LinearMap.ker Hbar.mulVecLin = C.map (vecMat (3 + 1) (3 + 1)).toLinearMap ∧
      μ ≠ 0 ∧ Err ≠ 0 ∧ Err.rank ≤ 1 ∧ 2 * 1 < 3 - 1 + 1 ∧
      (∀ (μ' : Fin (1 * 3) → ZMod 2) (E' : Matrix (Fin 3) (Fin 3) (ZMod 2)), E'.rank ≤ 1 →
        td.U₀ * egmcMcElieceEncrypt M μ Err * td.V₀ =
          (∑ i : Fin (1 * 3), μ' i • (td.U₀ * M i * td.V₀)) + E' → μ' = μ) ∧
      (∀ E' : Matrix (Fin (3 + 1)) (Fin (3 + 1)) (ZMod 2),
        Hbar *ᵥ vecMat (3 + 1) (3 + 1) E' = egmcNiederreiterEncrypt Hbar Err →
        td.U₀ * E' * td.V₀ = td.U₀ * Err * td.V₀ → E' = Err) := by
  have hm : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 :=
    GaloisField.finrank (p := 2) (n := 3) (by decide)
  obtain ⟨s⟩ := nonempty_egmcSample (F := ZMod 2) (E := GaloisField 2 3)
    (k := 1) (ℓ₁ := 1) (ℓ₂ := 1) hm le_rfl
  let sk := s.toSecret hm (by omega)
  let td := sk.toEquivalentTrapdoor
  let M := rrcTransform sk.P sk.Q sk.B sk.R sk.R' sk.R''
  obtain ⟨Hbar, hH⟩ := exists_parityCheckMatrix_egmc sk
  let μ : Fin (1 * 3) → ZMod 2 := fun _ ↦ 1
  let Err : Matrix (Fin (3 + 1)) (Fin (3 + 1)) (ZMod 2) :=
    Matrix.vecMulVec (Pi.single 0 (1 : ZMod 2)) (Pi.single 0 (1 : ZMod 2))
  have hM_li := linearIndependent_rrcTransform sk.P sk.Q sk.hB_li sk.R sk.R' sk.R''
  have hM_span : Submodule.span (ZMod 2) (Set.range M) = sk.code := by
    rw [EGMCSecret.code_def, rrcCode_def]
  have hμ_ne : μ ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [μ] at h0
  have hErr_ne : Err ≠ 0 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0; simp [Err, Matrix.vecMulVec_apply] at h00
  have hErr_rk : Err.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  refine ⟨sk.code, td, M, Hbar, μ, Err, (isEGMCCode_def _ _ _ _ _ _ _ _).mpr ⟨sk, rfl⟩,
    sk.finrank_code, hM_li, hM_span, hH, hμ_ne, hErr_ne, hErr_rk, by decide, ?_, ?_⟩
  · exact fun μ' E' hE' heq ↦ trapdoor_break_egmcMcEliece_unique_message td (by decide) (by decide)
      M hM_li hM_span μ Err hErr_rk (by decide) μ' E' hE' heq
  · exact fun E' hE'c hE'comp ↦ trapdoor_break_egmcNiederreiter_error td sk.finrank_code
      (by decide) Hbar hH Err E' hE'c hE'comp

end ConcreteNonVacuity

end Papers.arxiv_2608_03328
