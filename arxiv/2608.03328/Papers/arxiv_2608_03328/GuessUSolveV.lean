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

public import Papers.arxiv_2608_03328.HybridExtraction
public import Mathlib.LinearAlgebra.BilinearForm.Properties

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Trace.Basic

/-!
# Guess-`U`-Solve-`V` Distinguisher and Random-Slicing Alternative

Formalizes Section 3.2 (`article_asiacrypt.tex:824-954`) and the v1 random-slicing appendix of
*Breaking ACDGV MinRank Gabidulin encryption schemes over matrix codes* (`arXiv:2608.03328v2`):

* Phase 1 (`article_asiacrypt.tex:831-834`): valid row compressions `IsValidRowComp`, construction
  from `EGMCSecret` via `L * [I_m | 0] * P⁻¹`, Grassmannian row-space characterization, and exact
  success probability `1 / qBinom q (m + ℓ₁) m ≤ q⁻¹ ^ (m * ℓ₁)`.
* Phase 2 (`article_asiacrypt.tex:835-913`): coordinate-wise row expansion `rowExpand`, trace-dual
  Gabidulin code theorem via `(Algebra.traceForm F E).dualBasis` and Frobenius invariance of the
  trace, systematic MDS parity-check normalization `H = [I_s | B]`, bilinear-to-linearized system
  `systemMatrixGuessU`, scalar extension of its kernel `kerSystemGuessUE`, and exact kernel
  dimension `ρ_H = m + ℓ₂ * (1 + k * (m - k))` under full row rank.
* Phase 4 (`article_asiacrypt.tex:934-954`): row-compression extraction `rowVOfVec` and soundness
  theorem `guessU_phase4_soundness` recovering `V` of rank `m` and `B` annihilating
  `rowExpand γ (U M V)`.
* Random-slicing alternative (from `v1` Appendix C): linearized system `systemMatrixSlicing`,
  kernel dimension `ρ_U = m * (N - k)`, and linear-cut independence probability
  `∏_{j=1}^{d_U} (1 - q⁻¹ ^ j)`.
* Concrete witness over `ZMod 2` and `GaloisField 2 3` with `k = 2, m = 3, ℓ₁ = ℓ₂ = 1`.

## Main declarations

* `IsValidRowComp`, `compressedCode_egmc_left_eq`, `isValidRowComp_of_gl_mul_rowTrunc_mul_inv`,
  `rowSpace_gl_mul_rowTrunc_mul_inv`, `grassmannian_valid_rowSpace_prob`.
* `rowExpand`, `rowExpand_apply`, `rowExpand_mul_right`, `traceDualColBlock`, `traceDualEvalVec`,
  `traceDual_gabidulin_compressedCode`.
* `parityCheckMatrixOfB`, `firstBlock_isUnit_of_ker_eq_gabidulinCode`,
  `exists_unique_systematic_parityCheckMatrix_gabidulinCode`, `hVecOfB`, `systemMatrixGuessU`,
  `kerSystemGuessUF`, `kerSystemGuessUE`, `parityCheck_eq_systemMatrixGuessU_iff`,
  `finrank_kerSystemGuessUE_of_fullRowRank`.
* `rowVOfVec`, `rowVOfVec_fullRank_iff`, `guessU_phase4_soundness`.
* `systemMatrixSlicing`, `kerSystemSlicingF`, `kerSystemSlicingE`,
  `hyperplane_rowExpand_eq_systemMatrixSlicing_iff`, `finrank_kerSystemSlicingE_of_fullRowRank`,
  `random_slicing_cut_prob`.
* `exists_guessU_traceDual_witness`.

## Source correspondence

* `article_asiacrypt.tex`: Section 3.2
  (`\label{sec:guess_U_solve_V_rank1}`, lines 824–954).
-/

open scoped Matrix Finset

public section

namespace Papers.arxiv_2608_03328

section Phase1GuessingU

/-- Valid row compression `U ∈ F^{m × (m + ℓ₁)}` in the guess-`U`-solve-`V` direction
(`article_asiacrypt.tex`, §3.2): full rank `m`, with a full-rank `V ∈ F^{(n + ℓ₂) × n}`, basis `γ`,
and
`F`-linearly independent `g : Fin n → E` such that `S_{U,V}` is equivalent to a `[n, k]`
Gabidulin matrix code over `E`. -/
def IsValidRowComp (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]
    (k m n ℓ₁ ℓ₂ : ℕ) (C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F))
    (U : Matrix (Fin m) (Fin (m + ℓ₁)) F) : Prop :=
  U.rank = m ∧
    ∃ (V : Matrix (Fin (n + ℓ₂)) (Fin n) F) (γ : Module.Basis (Fin m) F E)
      (g : Fin n → E),
      V.rank = n ∧ LinearIndependent F g ∧
        IsMatrixCodeEquiv (compressedCode C U V) (RankMetric.matrixGabidulinCode γ g k)

/-- Unfolding equivalence for `IsValidRowComp`. -/
theorem isValidRowComp_def (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]
    (k m n ℓ₁ ℓ₂ : ℕ) (C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F))
    (U : Matrix (Fin m) (Fin (m + ℓ₁)) F) :
    IsValidRowComp F E k m n ℓ₁ ℓ₂ C U ↔
      U.rank = m ∧
        ∃ (V : Matrix (Fin (n + ℓ₂)) (Fin n) F) (γ : Module.Basis (Fin m) F E)
          (g : Fin n → E),
          V.rank = n ∧ LinearIndependent F g ∧
            IsMatrixCodeEquiv (compressedCode C U V) (RankMetric.matrixGabidulinCode γ g k) :=
  Iff.rfl

private lemma rank_mul_gl_left_gen {K : Type*} [Field K] {a b : ℕ}
    (G : GL (Fin a) K) (M : Matrix (Fin a) (Fin b) K) : (G.val * M).rank = M.rank :=
  le_antisymm (Matrix.rank_mul_le_right G.val M)
    (by simpa [← Matrix.mul_assoc] using Matrix.rank_mul_le_right G⁻¹.val (G.val * M))

private lemma rank_mul_gl_right_gen {K : Type*} [Field K] {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) K) (G : GL (Fin b) K) : (M * G.val).rank = M.rank :=
  le_antisymm (Matrix.rank_mul_le_left M G.val)
    (by simpa [Matrix.mul_assoc] using Matrix.rank_mul_le_left (M * G.val) G⁻¹.val)

private lemma blockEmbed_sum_fintype_left {K : Type*} [CommRing K] {m ℓ₁ n ℓ₂ Cnt : ℕ}
    (c : Fin Cnt → K) (A : Fin Cnt → Matrix (Fin m) (Fin n) K)
    (R : Fin Cnt → Matrix (Fin m) (Fin ℓ₂) K) (R' : Fin Cnt → Matrix (Fin ℓ₁) (Fin n) K)
    (R'' : Fin Cnt → Matrix (Fin ℓ₁) (Fin ℓ₂) K) :
    blockEmbed (∑ i, c i • A i) (∑ i, c i • R i) (∑ i, c i • R' i) (∑ i, c i • R'' i) =
      ∑ i, c i • blockEmbed (A i) (R i) (R' i) (R'' i) := by
  ext r s; rw [Matrix.sum_apply]
  refine Fin.addCases (fun _ ↦ Fin.addCases (fun _ ↦ by simp [Matrix.sum_apply, smul_eq_mul])
      (fun _ ↦ by simp [Matrix.sum_apply, smul_eq_mul]) s)
    (fun _ ↦ Fin.addCases (fun _ ↦ by simp [Matrix.sum_apply, smul_eq_mul])
      (fun _ ↦ by simp [Matrix.sum_apply, smul_eq_mul]) s) r

/-- Compressing `sk.code` by `L * [I_m | 0] * P⁻¹` on the left and `Q⁻¹ * [V''; 0]` on the right
equals `(L · _ · V'') '' Ψ_γ(G_g(n, k, m))` (`article_asiacrypt.tex`, §3.2). -/
theorem compressedCode_egmc_left_eq {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {k m n n' ℓ₁ ℓ₂ : ℕ} (sk : EGMCSecret F E k m n ℓ₁ ℓ₂)
    (L : GL (Fin m) F) (V'' : Matrix (Fin n) (Fin n') F) :
    compressedCode sk.code (L.val * rowTrunc m ℓ₁ F * sk.P⁻¹.val)
        (sk.Q⁻¹.val * colExtend n ℓ₂ V'') =
      (RankMetric.matrixGabidulinCode sk.γ sk.g k).map (compressMap L.val V'') := by
  have hcomp_elem : ∀ (A : Matrix (Fin m) (Fin n) F) (R : Matrix (Fin m) (Fin ℓ₂) F)
      (R' : Matrix (Fin ℓ₁) (Fin n) F) (R'' : Matrix (Fin ℓ₁) (Fin ℓ₂) F),
      (L.val * rowTrunc m ℓ₁ F * sk.P⁻¹.val) * (sk.P.val * blockEmbed A R R' R'' * sk.Q.val) *
        (sk.Q⁻¹.val * colExtend n ℓ₂ V'') = L.val * A * V'' := by
    intro A R R' R''
    have hP : sk.P⁻¹.val * (sk.P.val * blockEmbed A R R' R'') = blockEmbed A R R' R'' := by
      rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    have hQ : sk.Q.val * (sk.Q⁻¹.val * colExtend n ℓ₂ V'') = colExtend n ℓ₂ V'' := by
      rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
    calc (L.val * rowTrunc m ℓ₁ F * sk.P⁻¹.val) *
          (sk.P.val * blockEmbed A R R' R'' * sk.Q.val) * (sk.Q⁻¹.val * colExtend n ℓ₂ V'')
        = L.val * (rowTrunc m ℓ₁ F * (sk.P⁻¹.val * (sk.P.val * blockEmbed A R R' R'')) *
            (sk.Q.val * (sk.Q⁻¹.val * colExtend n ℓ₂ V''))) := by simp only [Matrix.mul_assoc]
      _ = L.val * (rowTrunc m ℓ₁ F * blockEmbed A R R' R'' * colExtend n ℓ₂ V'') := by rw [hP, hQ]
      _ = L.val * A * V'' := by rw [rowTrunc_mul_blockEmbed_mul_colExtend, Matrix.mul_assoc]
  ext Y
  simp only [mem_compressedCode_iff, Submodule.mem_map, compressMap_apply]
  constructor
  · rintro ⟨M, hM, rfl⟩
    obtain ⟨A, R, R', R'', hA, rfl⟩ := sk.mem_code_exists_block hM
    exact ⟨A, hA, (hcomp_elem A R R' R'').symm⟩
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (sk.hB_span.symm ▸ hA)
    have hA_eq : A = ∑ i : Fin (k * m), c i • sk.B i := by
      rw [← hc]; exact Finsupp.sum_fintype c (fun i a ↦ a • sk.B i) (fun _ ↦ zero_smul _ _)
    let M : Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F :=
      ∑ i : Fin (k * m), c i • rrcTransform sk.P sk.Q sk.B sk.R sk.R' sk.R'' i
    refine ⟨M, by rw [EGMCSecret.code_def, rrcCode_def]; exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), ?_⟩
    have hM_eq : M = sk.P.val *
        blockEmbed A (∑ i, c i • sk.R i) (∑ i, c i • sk.R' i) (∑ i, c i • sk.R'' i) *
          sk.Q.val := by
      rw [hA_eq, blockEmbed_sum_fintype_left, Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [rrcTransform_apply, Matrix.mul_smul, Matrix.smul_mul]
    rw [hM_eq, hcomp_elem]

/-- For any `EGMCSecret` and `L : GL (Fin m) F`, `U = L.val * rowTrunc m ℓ₁ F * sk.P⁻¹.val`
is a valid row compression (`article_asiacrypt.tex`, §3.2 Phase 1). -/
theorem isValidRowComp_of_gl_mul_rowTrunc_mul_inv {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {k m n ℓ₁ ℓ₂ : ℕ}
    (sk : EGMCSecret F E k m n ℓ₁ ℓ₂) (L : GL (Fin m) F) :
    IsValidRowComp F E k m n ℓ₁ ℓ₂ sk.code (L.val * rowTrunc m ℓ₁ F * sk.P⁻¹.val) := by
  refine ⟨?_, sk.Q⁻¹.val * colExtend n ℓ₂ (1 : Matrix (Fin n) (Fin n) F), sk.γ, sk.g, ?_,
    sk.hg, ?_⟩
  · rw [rank_mul_gl_right_gen, rank_mul_gl_left_gen, rank_rowTrunc]
  · rw [rank_mul_gl_left_gen, rank_colExtend_eq, Matrix.rank_one, Fintype.card_fin]
  · refine isMatrixCodeEquiv_symm ?_
    rw [isMatrixCodeEquiv_def]
    refine ⟨L, 1, ?_⟩
    ext X
    simp only [compressedCode_egmc_left_eq sk L 1, Submodule.mem_map, compressMap_apply,
      mulLeftRightMap_apply, Units.val_one]

/-- Every `U = L * [I_m | 0] * P⁻¹` spans the fixed `m`-dimensional row subspace
`W_P ≤ F^{m + ℓ₁}` (`article_asiacrypt.tex`, §3.2 Phase 1). -/
theorem rowSpace_gl_mul_rowTrunc_mul_inv (F : Type*) [Field F] {m ℓ₁ : ℕ}
    (L : GL (Fin m) F) (P : GL (Fin (m + ℓ₁)) F) :
    let W₀ : Submodule F (Fin (m + ℓ₁) → F) :=
      Submodule.span F
        (Set.range (fun i : Fin m ↦ Pi.single (M := fun _ ↦ F) (Fin.castAdd ℓ₁ i) (1 : F)))
    let W_P : Submodule F (Fin (m + ℓ₁) → F) := W₀.map (P⁻¹.val)ᵀ.mulVecLin
    Submodule.span F (Set.range (L.val * rowTrunc m ℓ₁ F * P⁻¹.val).row) = W_P ∧
      Module.finrank F W_P = m := by
  intro W₀ W_P
  have hli : LinearIndependent F
      (fun i : Fin m ↦ Pi.single (M := fun _ ↦ F) (Fin.castAdd ℓ₁ i) (1 : F)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi := congrFun hc (Fin.castAdd ℓ₁ i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hj
      have hne : Fin.castAdd ℓ₁ i ≠ Fin.castAdd ℓ₁ j := fun h ↦
        hj (Fin.ext (by simp only [Fin.ext_iff, Fin.val_castAdd] at h; exact h.symm))
      simp [Pi.single_eq_of_ne hne]
    · intro hi'; exact (hi' (Finset.mem_univ i)).elim
  have hinjP : Function.Injective (P⁻¹.val)ᵀ.mulVecLin := fun x y hxy ↦ by
    have h := congrArg P.valᵀ.mulVecLin hxy
    dsimp only [Matrix.mulVecLin_apply] at h
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.transpose_one, Matrix.one_mulVec,
      Matrix.one_mulVec] at h
  have hdim_WP : Module.finrank F W_P = m := by
    rw [(W₀.equivMapOfInjective _ hinjP).finrank_eq.symm, finrank_span_eq_card hli,
      Fintype.card_fin]
  have hrow₀ : ∀ i : Fin m, (rowTrunc m ℓ₁ F * P⁻¹.val).row i =
      (P⁻¹.val)ᵀ *ᵥ Pi.single (M := fun _ ↦ F) (Fin.castAdd ℓ₁ i) (1 : F) := fun i ↦ by
    ext j; rw [Matrix.row_apply, Matrix.mul_apply, Fin.sum_univ_add]
    have hz : ∑ s : Fin ℓ₁, rowTrunc m ℓ₁ F i (Fin.natAdd m s) * P⁻¹.val (Fin.natAdd m s) j =
        0 := by simp [rowTrunc_natAdd]
    rw [hz, add_zero, Finset.sum_eq_single i]
    · simp [rowTrunc_castAdd, Matrix.mulVec_single]
    · intro r _ hri; simp [rowTrunc_castAdd, hri.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hspan₀ : Submodule.span F (Set.range (rowTrunc m ℓ₁ F * P⁻¹.val).row) = W_P := by
    dsimp only [W_P]; rw [Submodule.map_span, ← Set.range_comp]; congr 1; ext v
    simp only [Set.mem_range, Function.comp_apply, Matrix.mulVecLin_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (hrow₀ i).symm.trans hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, (hrow₀ i).trans hi⟩⟩
  have hrowL : ∀ i : Fin m, (L.val * rowTrunc m ℓ₁ F * P⁻¹.val).row i =
      ∑ r : Fin m, L.val i r • (rowTrunc m ℓ₁ F * P⁻¹.val).row r := fun i ↦ by
    ext j; rw [Matrix.row_apply, Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [Matrix.row_apply, smul_eq_mul]
  have hle : Submodule.span F (Set.range (L.val * rowTrunc m ℓ₁ F * P⁻¹.val).row) ≤ W_P := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; rw [hrowL i, ← hspan₀]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  have hU_rank : (L.val * rowTrunc m ℓ₁ F * P⁻¹.val).rank = m := by
    rw [rank_mul_gl_right_gen, rank_mul_gl_left_gen, rank_rowTrunc]
  have hspan_dim : Module.finrank F
      (Submodule.span F (Set.range (L.val * rowTrunc m ℓ₁ F * P⁻¹.val).row)) = m := by
    rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols] at hU_rank
    have hrange : Set.range (L.val * rowTrunc m ℓ₁ F * P⁻¹.val)ᵀ.col =
        Set.range (L.val * rowTrunc m ℓ₁ F * P⁻¹.val).row := by
      ext v; simp [Matrix.col, Matrix.row]
    rwa [hrange] at hU_rank
  exact ⟨Submodule.eq_of_le_of_finrank_eq hle (hspan_dim.trans hdim_WP.symm), hdim_WP⟩

/-- In the Grassmannian `Gr(m, m + ℓ₁)`, the fraction of `m`-dimensional subspaces matching the
target row space `W_P` equals `1 / qBinom q (m + ℓ₁) m` and is at most `q⁻¹ ^ (m * ℓ₁)`
(`article_asiacrypt.tex`, §3.2 Phase 1). -/
theorem grassmannian_valid_rowSpace_prob (F : Type*) [Field F] [Fintype F] (m ℓ₁ : ℕ)
    (P : GL (Fin (m + ℓ₁)) F) :
    let W₀ : Submodule F (Fin (m + ℓ₁) → F) :=
      Submodule.span F
        (Set.range (fun i : Fin m ↦ Pi.single (M := fun _ ↦ F) (Fin.castAdd ℓ₁ i) (1 : F)))
    let W_P : Submodule F (Fin (m + ℓ₁) → F) := W₀.map (P⁻¹.val)ᵀ.mulVecLin
    let prob : ℝ :=
      (Nat.card {S : Submodule F (Fin (m + ℓ₁) → F) //
          S ≤ W_P ∧ Module.finrank F S = m} : ℝ) /
        (Nat.card {S : Submodule F (Fin (m + ℓ₁) → F) //
          Module.finrank F S = m} : ℝ)
    prob = 1 / qBinom (Fintype.card F : ℝ) (m + ℓ₁) m ∧
      prob ≤ (Fintype.card F : ℝ)⁻¹ ^ (m * ℓ₁) := by
  intro W₀ W_P prob
  have hdim_WP : Module.finrank F W_P = m := (rowSpace_gl_mul_rowTrunc_mul_inv F 1 P).2
  have hnum : Nat.card {S : Submodule F (Fin (m + ℓ₁) → F) //
      S ≤ W_P ∧ Module.finrank F S = m} = 1 := by
    rw [Submodule.natCard_le_and_finrank_eq W_P m, hdim_WP, qBinom_self]
  have hden : Nat.card {S : Submodule F (Fin (m + ℓ₁) → F) //
      Module.finrank F S = m} = qBinom (Nat.card F) (m + ℓ₁) m := by
    simpa [Module.finrank_pi, Fintype.card_fin] using
      Submodule.natCard_finrank_eq (F := F) (V := Fin (m + ℓ₁) → F) m
  have hprob_eq : prob = 1 / qBinom (Fintype.card F : ℝ) (m + ℓ₁) m := by
    dsimp only [prob]; rw [hnum, hden, Nat.card_eq_fintype_card, Nat.cast_one, qBinom_natCast]
  refine ⟨hprob_eq, ?_⟩
  rw [hprob_eq, ← qBinom_self (Fintype.card F : ℝ) m]
  exact qBinom_div_le_inv_pow (by exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F))
    m ℓ₁ m

end Phase1GuessingU

section RowExpansion

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Coordinate-wise inverse row expansion `row_{F_{q^m}} = (Ψ_γ⁻¹)^{⊕ r}` sending a matrix
`M ∈ F^{r × m}` row-by-row to `E^r` (`article_asiacrypt.tex`, §3.2 Phase 2). -/
noncomputable def rowExpand {m r : ℕ} (γ : Module.Basis (Fin m) F E) :
    Matrix (Fin r) (Fin m) F ≃ₗ[F] (Fin r → E) where
  toFun M := colExpand γ Mᵀ
  invFun y := (RankMetric.basisCoordMatrix γ y)ᵀ
  left_inv M := by
    dsimp only
    rw [basisCoordMatrix_colExpand, Matrix.transpose_transpose]
  right_inv y := by
    dsimp only
    rw [Matrix.transpose_transpose, colExpand_basisCoordMatrix]
  map_add' M N := by rw [Matrix.transpose_add, map_add]
  map_smul' c M := by rw [Matrix.transpose_smul, map_smul, RingHom.id_apply]

/-- Definitional unfolding of `rowExpand` in terms of `colExpand` on the transpose. -/
theorem rowExpand_def {m r : ℕ} (γ : Module.Basis (Fin m) F E) (M : Matrix (Fin r) (Fin m) F) :
    rowExpand γ M = colExpand γ Mᵀ := by rfl

@[simp]
theorem rowExpand_apply {m r : ℕ} (γ : Module.Basis (Fin m) F E) (M : Matrix (Fin r) (Fin m) F)
    (a : Fin r) : rowExpand γ M a = ∑ s : Fin m, M a s • γ s := by
  rw [rowExpand_def, colExpand_apply]
  simp only [Matrix.transpose_apply]

@[simp]
theorem rowExpand_symm_apply {m r : ℕ} (γ : Module.Basis (Fin m) F E) (y : Fin r → E) :
    (rowExpand γ).symm y = (RankMetric.basisCoordMatrix γ y)ᵀ := by rfl

/-- Linear expansion of `rowExpand γ (E_mat * V)` in terms of the rows of `V`
(`article_asiacrypt.tex`, §3.2 Phase 2). -/
theorem rowExpand_mul_right {m r N : ℕ} (γ : Module.Basis (Fin m) F E)
    (E_mat : Matrix (Fin r) (Fin N) F) (V : Matrix (Fin N) (Fin m) F) (a : Fin r) :
    rowExpand γ (E_mat * V) a =
      ∑ j : Fin N, algebraMap F E (E_mat a j) * rowExpand γ V j := by
  simp only [rowExpand_apply, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Algebra.smul_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_smul]

end RowExpansion

section TraceDualGabidulin

/-- Nondegeneracy of `Algebra.traceForm F E` for any finite field extension `E / F`. -/
theorem traceForm_nondegenerate_of_finite (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Finite E] : (Algebra.traceForm F E).Nondegenerate := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  exact traceForm_nondegenerate F E

private lemma trace_algEquiv {K L : Type*} [Field K] [Field L] [Algebra K L]
    (e : L ≃ₐ[K] L) (x : L) : Algebra.trace K L (e x) = Algebra.trace K L x := by
  have hconj : Algebra.lmul K L (e x) = e.toLinearEquiv.conj (Algebra.lmul K L x) := by
    ext z; simp [LinearEquiv.conj_apply]
  rw [Algebra.trace_apply, hconj, LinearMap.trace_conj', ← Algebra.trace_apply]

private lemma trace_mul_frobenius_pow (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]
    [Finite E] (t : ℕ) (y z : E) :
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F E
    Algebra.trace F E (y * (σ ^ t) z) = Algebra.trace F E ((σ⁻¹ ^ t) y * z) := by
  intro σ
  have hid : (σ ^ t) ((σ⁻¹ ^ t) y) = y := by
    rw [inv_pow, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  calc Algebra.trace F E (y * (σ ^ t) z)
      = Algebra.trace F E ((σ ^ t) ((σ⁻¹ ^ t) y * z)) := by rw [map_mul (σ ^ t), hid]
    _ = Algebra.trace F E ((σ⁻¹ ^ t) y * z) := trace_algEquiv (σ ^ t) _

/-- Periodicity of inverse Frobenius powers over finite field extensions: `σ⁻¹ ^ r` agrees with
`x ↦ x ^ (q ^ ((m - r % m) % m))` when `m =
  Module.finrank F E` (`article_asiacrypt.tex`, §3.2 Phase 2). -/
theorem frobeniusAlgEquiv_inv_pow_eq_pow (F E : Type*) [Field F] [Fintype F] [Field E]
    [Algebra F E] [Finite E] (r : ℕ) (x : E) :
    let m := Module.finrank F E
    ((FiniteField.frobeniusAlgEquivOfAlgebraic F E)⁻¹ ^ r) x =
      x ^ (Fintype.card F ^ ((m - r % m) % m)) := by
  intro m
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  have hm_pos : 0 < m := Module.finrank_pos
  have hord : orderOf σ = m := FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic F E
  have hdvd : m ∣ (m - r % m) % m + r := by
    have hmod_lt : r % m < m := Nat.mod_lt r hm_pos
    have hdiv := Nat.div_add_mod r m
    by_cases h0 : r % m = 0
    · rw [h0, Nat.sub_zero, Nat.mod_self, zero_add]; exact ⟨r / m, by omega⟩
    · rw [Nat.mod_eq_of_lt (by omega : m - r % m < m)]
      have hsub := Nat.sub_add_cancel hmod_lt.le
      exact ⟨r / m + 1, by linarith⟩
  rcases hdvd with ⟨q₀, hq₀⟩
  have hpow1 : σ ^ ((m - r % m) % m + r) = 1 := by
    rw [hq₀, pow_mul, ← hord, pow_orderOf_eq_one, one_pow]
  have hinv_eq : σ⁻¹ ^ r = σ ^ ((m - r % m) % m) := by
    rw [inv_pow]
    exact inv_eq_of_mul_eq_one_left (show σ ^ ((m - r % m) % m) * σ ^ r = 1 by
      rw [← pow_add, hpow1])
  rw [hinv_eq, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]

/-- Trace-dual column compression block `V_* ∈ F^{m × m}` whose rows are the `sk.γ`-coordinates of
the trace-dual basis `g^*` of `sk.g` (`article_asiacrypt.tex`, §3.2 Phase 2). -/
noncomputable def traceDualColBlock {k m ℓ₁ ℓ₂ : ℕ} (sk : EGMCSecret F E k m m ℓ₁ ℓ₂) :
    Matrix (Fin m) (Fin m) F :=
  have : FiniteDimensional F E := Module.Finite.of_basis sk.γ
  have : Finite E := Module.finite_of_finite F
  have hm : Module.finrank F E = m := by rw [Module.finrank_eq_card_basis sk.γ, Fintype.card_fin]
  let gBasis : Module.Basis (Fin m) F E :=
    basisOfLinearIndependentOfCardEqFinrank' sk.g sk.hg (by rw [hm, Fintype.card_fin])
  let g_star : Module.Basis (Fin m) F E :=
    (Algebra.traceForm F E).dualBasis (traceForm_nondegenerate_of_finite F E) gBasis
  (rowExpand sk.γ).symm g_star

/-- Unfolding characterization of `traceDualColBlock`. -/
theorem traceDualColBlock_def {k m ℓ₁ ℓ₂ : ℕ} (sk : EGMCSecret F E k m m ℓ₁ ℓ₂) :
    let _ : FiniteDimensional F E := Module.Finite.of_basis sk.γ
    let _ : Finite E := Module.finite_of_finite F
    let gBasis : Module.Basis (Fin m) F E :=
      basisOfLinearIndependentOfCardEqFinrank' sk.g sk.hg
        (by rw [Module.finrank_eq_card_basis sk.γ, Fintype.card_fin])
    traceDualColBlock sk = (rowExpand sk.γ).symm
      ((Algebra.traceForm F E).dualBasis (traceForm_nondegenerate_of_finite F E) gBasis) := by
  rfl

/-- Applying `rowExpand sk.γ` to `traceDualColBlock sk` recovers the trace-dual basis `g^*` of
`sk.g`. -/
@[simp]
theorem rowExpand_traceDualColBlock {k m ℓ₁ ℓ₂ : ℕ} (sk : EGMCSecret F E k m m ℓ₁ ℓ₂) :
    let _ : FiniteDimensional F E := Module.Finite.of_basis sk.γ
    let _ : Finite E := Module.finite_of_finite F
    let gBasis : Module.Basis (Fin m) F E :=
      basisOfLinearIndependentOfCardEqFinrank' sk.g sk.hg
        (by rw [Module.finrank_eq_card_basis sk.γ, Fintype.card_fin])
    rowExpand sk.γ (traceDualColBlock sk) =
      ((Algebra.traceForm F E).dualBasis (traceForm_nondegenerate_of_finite F E) gBasis :
        Fin m → E) := by
  rw [traceDualColBlock_def]
  exact (rowExpand sk.γ).apply_symm_apply _

/-- Trace-dual Gabidulin evaluation vector `h' : Fin m → E` associated to `sk` and `L : GL_m(F)`,
given by `h'_a = ∑ r, L_{a,r} • (σ⁻¹ ^ (k - 1)) (γ^*_r)` (`article_asiacrypt.tex`, §3.2 Phase 2). -/
noncomputable def traceDualEvalVec {k m ℓ₁ ℓ₂ : ℕ} (sk : EGMCSecret F E k m m ℓ₁ ℓ₂)
    (L : GL (Fin m) F) : Fin m → E :=
  have : FiniteDimensional F E := Module.Finite.of_basis sk.γ
  have : Finite E := Module.finite_of_finite F
  let γ_star : Module.Basis (Fin m) F E :=
    (Algebra.traceForm F E).dualBasis (traceForm_nondegenerate_of_finite F E) sk.γ
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  fun a ↦ ∑ r : Fin m, L.val a r • (σ⁻¹ ^ (k - 1)) (γ_star r)

/-- Unfolding characterization of `traceDualEvalVec`. -/
theorem traceDualEvalVec_def {k m ℓ₁ ℓ₂ : ℕ} (sk : EGMCSecret F E k m m ℓ₁ ℓ₂)
    (L : GL (Fin m) F) :
    let _ : FiniteDimensional F E := Module.Finite.of_basis sk.γ
    let _ : Finite E := Module.finite_of_finite F
    traceDualEvalVec sk L = fun a ↦ ∑ r : Fin m, L.val a r •
      ((FiniteField.frobeniusAlgEquivOfAlgebraic F E)⁻¹ ^ (k - 1))
        ((Algebra.traceForm F E).dualBasis (traceForm_nondegenerate_of_finite F E) sk.γ r) := by
  rfl

@[simp]
theorem traceDualEvalVec_apply {k m ℓ₁ ℓ₂ : ℕ} (sk : EGMCSecret F E k m m ℓ₁ ℓ₂)
    (L : GL (Fin m) F) (a : Fin m) :
    let _ : FiniteDimensional F E := Module.Finite.of_basis sk.γ
    let _ : Finite E := Module.finite_of_finite F
    traceDualEvalVec sk L a = ∑ r : Fin m, L.val a r •
      ((FiniteField.frobeniusAlgEquivOfAlgebraic F E)⁻¹ ^ (k - 1))
        ((Algebra.traceForm F E).dualBasis (traceForm_nondegenerate_of_finite F E) sk.γ r) := by
  rfl

/-- `traceDualEvalVec sk L` is `F`-linearly independent for every `L : GL_m(F)`. -/
theorem linearIndependent_traceDualEvalVec {k m ℓ₁ ℓ₂ : ℕ}
    (sk : EGMCSecret F E k m m ℓ₁ ℓ₂) (L : GL (Fin m) F) :
    LinearIndependent F (traceDualEvalVec sk L) := by
  have : FiniteDimensional F E := Module.Finite.of_basis sk.γ
  have : Finite E := Module.finite_of_finite F
  let γ_star := (Algebra.traceForm F E).dualBasis (traceForm_nondegenerate_of_finite F E) sk.γ
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  let φ : E ≃ₗ[F] E := (σ⁻¹ ^ (k - 1)).toLinearEquiv
  have hli_star : LinearIndependent F (fun a : Fin m ↦ ∑ r : Fin m, L.val a r • γ_star r) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : ∑ r : Fin m, (∑ a : Fin m, c a * L.val a r) • γ_star r = 0 := by
      calc ∑ r : Fin m, (∑ a : Fin m, c a * L.val a r) • γ_star r
          = ∑ a : Fin m, c a • (∑ r : Fin m, L.val a r • γ_star r) := by
            simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]; exact Finset.sum_comm
        _ = 0 := hc
    have hcoeff := Fintype.linearIndependent_iff.mp γ_star.linearIndependent _ hsum
    have hvec : L.valᵀ *ᵥ c = 0 := by
      ext r; simpa [Matrix.mulVec, dotProduct, mul_comm] using hcoeff r
    have hc0 : c = 0 := by
      have h1 := congrArg (L⁻¹.valᵀ *ᵥ ·) hvec
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, Matrix.transpose_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    exact fun a ↦ congrFun hc0 a
  have hcomp : traceDualEvalVec sk L = fun a ↦ φ (∑ r : Fin m, L.val a r • γ_star r) := by
    ext a
    rw [traceDualEvalVec_apply]
    dsimp only [φ]
    simp only [map_sum, map_smul, AlgEquiv.toLinearEquiv_apply]
    rfl
  rw [hcomp]
  exact hli_star.map' φ.toLinearMap φ.ker

/-- **Trace-dual Gabidulin theorem** (`article_asiacrypt.tex`, §3.2 Phase 2): for
`sk : EGMCSecret F E k m m ℓ₁ ℓ₂` with `1 ≤ k`, `L : GL_m(F)`, `U = L * [I_m | 0] * P⁻¹`, and
`V = Q⁻¹ * [V_*; 0]`, we have `V.rank = m` and `rowExpand sk.γ (compressedCode sk.code U V)`
equals `RankMetric.gabidulinCode F (traceDualEvalVec sk L) k` (restricted to `F`). -/
theorem traceDual_gabidulin_compressedCode {k m ℓ₁ ℓ₂ : ℕ}
    (sk : EGMCSecret F E k m m ℓ₁ ℓ₂) (hk : 1 ≤ k) (L : GL (Fin m) F) :
    let U := L.val * rowTrunc m ℓ₁ F * sk.P⁻¹.val
    let V := sk.Q⁻¹.val * colExtend m ℓ₂ (traceDualColBlock sk)
    let h' := traceDualEvalVec sk L
    V.rank = m ∧ LinearIndependent F h' ∧
      (compressedCode sk.code U V).map (rowExpand sk.γ).toLinearMap =
        (RankMetric.gabidulinCode F h' k).restrictScalars F := by
  intro U V h'
  have : FiniteDimensional F E := Module.Finite.of_basis sk.γ
  have : Finite E := Module.finite_of_finite F
  have hm : Module.finrank F E = m := by rw [Module.finrank_eq_card_basis sk.γ, Fintype.card_fin]
  let hnd := traceForm_nondegenerate_of_finite F E
  let γ_star := (Algebra.traceForm F E).dualBasis hnd sk.γ
  let gBasis : Module.Basis (Fin m) F E :=
    basisOfLinearIndependentOfCardEqFinrank' sk.g sk.hg (by rw [hm, Fintype.card_fin])
  let g_star := (Algebra.traceForm F E).dualBasis hnd gBasis
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  have hV_star_rk : (traceDualColBlock sk).rank = m := by
    have hV_eq : traceDualColBlock sk = (RankMetric.basisCoordMatrix sk.γ g_star)ᵀ := by
      rw [traceDualColBlock_def, rowExpand_symm_apply]
    rw [hV_eq, RankMetric.rank_transpose_basisCoordMatrix, RankMetric.vectorRankWeight_def,
      g_star.span_eq, finrank_top, hm]
  have hV_rk : V.rank = m := by
    dsimp only [V]; rw [rank_mul_gl_left_gen, rank_colExtend_eq, hV_star_rk]
  have hdual_repr : ∀ y r, sk.γ.repr y r = Algebra.trace F E (y * γ_star r) := by
    intro y r
    have hsym : (Algebra.traceForm F E).IsSymm := Algebra.traceForm_isSymm F
    have hdd : (Algebra.traceForm F E).dualBasis hnd γ_star = sk.γ :=
      LinearMap.BilinForm.dualBasis_dualBasis hnd hsym sk.γ
    have hrep := LinearMap.BilinForm.dualBasis_repr_apply hnd γ_star y r
    rw [hdd] at hrep
    exact hrep.trans (Algebra.traceForm_apply F y (γ_star r))
  have hg_repr : ∀ y s, g_star.repr y s = Algebra.trace F E (y * sk.g s) := by
    intro y s
    have hcoe : (gBasis : Fin m → E) = sk.g :=
      coe_basisOfLinearIndependentOfCardEqFinrank' sk.g sk.hg (by rw [hm, Fintype.card_fin])
    simpa only [g_star, Algebra.traceForm_apply, hcoe] using
      LinearMap.BilinForm.dualBasis_repr_apply hnd gBasis y s
  let u : Fin m → E := fun a ↦ ∑ r : Fin m, L.val a r • γ_star r
  have hcomp_eval : ∀ (f : Fin k → E),
      rowExpand sk.γ
          (L.val * RankMetric.basisCoordMatrix sk.γ (RankMetric.gabidulinEvalMap F sk.g k f) *
            traceDualColBlock sk) =
        RankMetric.gabidulinEvalMap F h' k
          (fun j : Fin k ↦ (σ⁻¹ ^ (k - 1 - (j : ℕ))) (f ⟨k - 1 - (j : ℕ), by omega⟩)) := by
    intro f; ext a
    let x := RankMetric.gabidulinEvalMap F sk.g k f
    have hmul_row :
        rowExpand sk.γ
            ((L.val * RankMetric.basisCoordMatrix sk.γ x) * traceDualColBlock sk) a =
          ∑ s : Fin m, algebraMap F E ((L.val * RankMetric.basisCoordMatrix sk.γ x) a s) *
            g_star s := by
      rw [rowExpand_mul_right]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [rowExpand_traceDualColBlock]
    rw [hmul_row]
    have hLX : ∀ s : Fin m, (L.val * RankMetric.basisCoordMatrix sk.γ x) a s =
        Algebra.trace F E (x s * u a) := by
      intro s
      rw [Matrix.mul_apply]
      simp_rw [RankMetric.basisCoordMatrix_apply, hdual_repr (x s)]
      calc ∑ r : Fin m, L.val a r * Algebra.trace F E (x s * γ_star r)
          = ∑ r : Fin m, Algebra.trace F E (L.val a r • (x s * γ_star r)) :=
            Finset.sum_congr rfl fun r _ ↦ by rw [LinearMap.map_smul, smul_eq_mul]
        _ = Algebra.trace F E (∑ r : Fin m, L.val a r • (x s * γ_star r)) := by rw [← map_sum]
        _ = Algebra.trace F E (x s * u a) := by
            congr 1; simp only [u, Finset.mul_sum, mul_smul_comm]
    have hx_sum : ∀ s : Fin m,
        Algebra.trace F E (x s * u a) =
          ∑ i : Fin k, g_star.repr ((σ⁻¹ ^ (i : ℕ)) (f i * u a)) s := by
      intro s
      have hx_s : x s = ∑ i : Fin k, f i * (σ ^ (i : ℕ)) (sk.g s) := by
        simp only [x, RankMetric.gabidulinEvalMap_apply, RankMetric.qPolyEval_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
      rw [hx_s, Finset.sum_mul, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [mul_right_comm, trace_mul_frobenius_pow, hg_repr]
    calc ∑ s : Fin m, algebraMap F E ((L.val * RankMetric.basisCoordMatrix sk.γ x) a s) *
            g_star s
        = ∑ s : Fin m, (∑ i : Fin k, g_star.repr ((σ⁻¹ ^ (i : ℕ)) (f i * u a)) s) •
            g_star s :=
          Finset.sum_congr rfl fun s _ ↦ by rw [hLX s, hx_sum s, Algebra.smul_def]
      _ = ∑ i : Fin k, ∑ s : Fin m, g_star.repr ((σ⁻¹ ^ (i : ℕ)) (f i * u a)) s • g_star s := by
          simp_rw [Finset.sum_smul]; exact Finset.sum_comm
      _ = ∑ i : Fin k, (σ⁻¹ ^ (i : ℕ)) (f i * u a) :=
          Finset.sum_congr rfl fun i _ ↦ g_star.sum_repr _
      _ = ∑ i : Fin k, (σ⁻¹ ^ (i : ℕ)) (f i) *
            (h' a) ^ (Fintype.card F ^ (k - 1 - (i : ℕ))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul]
          congr 1
          have hha : h' a = (σ⁻¹ ^ (k - 1)) (u a) := by
            dsimp only [h', u]; rw [traceDualEvalVec_apply]
            dsimp only [γ_star, σ]; simp only [map_sum, map_smul]
          have hpow : (σ ^ (k - 1 - (i : ℕ))) (h' a) = (σ⁻¹ ^ (i : ℕ)) (u a) := by
            rw [hha, show (σ⁻¹ ^ (k - 1)) (u a) =
              (σ⁻¹ ^ (k - 1 - (i : ℕ)) * σ⁻¹ ^ (i : ℕ)) (u a) from by
                rw [← pow_add]
                exact congrArg (fun n ↦ (σ⁻¹ ^ n) (u a)) (by have := i.isLt; omega)]
            rw [AlgEquiv.mul_apply, ← AlgEquiv.mul_apply (σ ^ _), inv_pow, mul_inv_cancel,
              AlgEquiv.one_apply]
          rw [← hpow, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
      _ = ∑ j : Fin k, (σ⁻¹ ^ (k - 1 - (j : ℕ))) (f ⟨k - 1 - (j : ℕ), by omega⟩) *
            (h' a) ^ (Fintype.card F ^ (j : ℕ)) := by
          refine Finset.sum_bij (fun i _ ↦ ⟨k - 1 - (i : ℕ), by omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun i₁ _ i₂ _ h ↦ Fin.ext (by
              have := congrArg Fin.val h; dsimp at this
              have := i₁.isLt; have := i₂.isLt; omega))
            (fun j _ ↦ ⟨⟨k - 1 - (j : ℕ), by omega⟩, Finset.mem_univ _,
              Fin.ext (by dsimp; have := j.isLt; omega)⟩)
            (fun i _ ↦ by
              have h1 : (⟨k - 1 - (k - 1 - (i : ℕ)), by omega⟩ : Fin k) = i :=
                Fin.ext (by dsimp; have := i.isLt; omega)
              have h2 : k - 1 - (k - 1 - (i : ℕ)) = (i : ℕ) := by have := i.isLt; omega
              dsimp only; rw [h1, h2])
      _ = RankMetric.gabidulinEvalMap F h' k
            (fun j : Fin k ↦ (σ⁻¹ ^ (k - 1 - (j : ℕ))) (f ⟨k - 1 - (j : ℕ), by omega⟩)) a := by
          simp only [RankMetric.gabidulinEvalMap_apply, RankMetric.qPolyEval_apply]
  refine ⟨hV_rk, linearIndependent_traceDualEvalVec sk L, ?_⟩
  have hcode : compressedCode sk.code U V =
      (RankMetric.matrixGabidulinCode sk.γ sk.g k).map
        (compressMap L.val (traceDualColBlock sk)) :=
    compressedCode_egmc_left_eq sk L (traceDualColBlock sk)
  ext w
  rw [Submodule.mem_map, Submodule.restrictScalars_mem, RankMetric.mem_gabidulinCode_iff]
  simp only [LinearEquiv.coe_toLinearMap, hcode, Submodule.mem_map, compressMap_apply,
    RankMetric.mem_matrixGabidulinCode_iff]
  constructor
  · rintro ⟨_, ⟨_, ⟨y, ⟨f, hf⟩, rfl⟩, rfl⟩, rfl⟩
    subst hf
    exact ⟨fun j : Fin k ↦ (σ⁻¹ ^ (k - 1 - (j : ℕ))) (f ⟨k - 1 - (j : ℕ), by omega⟩),
      fun a ↦ (congrFun (hcomp_eval f) a).symm⟩
  · rintro ⟨f', hf'⟩
    let f : Fin k → E := fun i ↦ (σ ^ (i : ℕ)) (f' ⟨k - 1 - (i : ℕ), by omega⟩)
    refine ⟨L.val * RankMetric.basisCoordMatrix sk.γ (RankMetric.gabidulinEvalMap F sk.g k f) *
        traceDualColBlock sk,
      ⟨RankMetric.basisCoordMatrix sk.γ (RankMetric.gabidulinEvalMap F sk.g k f),
        ⟨_, ⟨f, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    rw [hcomp_eval f]
    ext a
    have hj : ∀ j : Fin k,
        (σ⁻¹ ^ (k - 1 - (j : ℕ))) (f ⟨k - 1 - (j : ℕ), by omega⟩) = f' j := by
      intro j
      have hidx : (⟨k - 1 - (k - 1 - (j : ℕ)), by omega⟩ : Fin k) = j :=
        Fin.ext (by dsimp; have := j.isLt; omega)
      dsimp only [f]
      rw [hidx, inv_pow, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    simp_rw [hj]
    exact hf' a

end TraceDualGabidulin

section SystematicParityCheckAndLinearization

/-- Systematic parity-check matrix `H = [I_s | B] : Matrix (Fin (m - k)) (Fin m) E` for `k ≤ m`
and `B : Matrix (Fin (m - k)) (Fin k) E` (`article_asiacrypt.tex`, §3.2 Phase 2). -/
def parityCheckMatrixOfB {E : Type*} [CommRing E] {m k : ℕ} (hkm : k ≤ m)
    (B : Matrix (Fin (m - k)) (Fin k) E) : Matrix (Fin (m - k)) (Fin m) E :=
  Matrix.of fun b j ↦
    if h : (j : ℕ) < m - k then
      if b.1 = j.1 then 1 else 0
    else
      B b ⟨j.1 - (m - k), by omega⟩

/-- Unfolding characterization of `parityCheckMatrixOfB`. -/
theorem parityCheckMatrixOfB_def {E : Type*} [CommRing E] {m k : ℕ} (hkm : k ≤ m)
    (B : Matrix (Fin (m - k)) (Fin k) E) (b : Fin (m - k)) (j : Fin m) :
    parityCheckMatrixOfB hkm B b j =
      if h : (j : ℕ) < m - k then
        if b.1 = j.1 then 1 else 0
      else
        B b ⟨j.1 - (m - k), by omega⟩ := by rfl

@[simp]
theorem parityCheckMatrixOfB_castLE {E : Type*} [CommRing E] {m k : ℕ} (hkm : k ≤ m)
    (B : Matrix (Fin (m - k)) (Fin k) E) (b b₀ : Fin (m - k)) :
    parityCheckMatrixOfB hkm B b (Fin.castLE (Nat.sub_le m k) b₀) = if b = b₀ then 1 else 0 := by
  simp [parityCheckMatrixOfB_def, b₀.isLt, Fin.ext_iff]

@[simp]
theorem parityCheckMatrixOfB_right {E : Type*} [CommRing E] {m k : ℕ} (hkm : k ≤ m)
    (B : Matrix (Fin (m - k)) (Fin k) E) (b : Fin (m - k)) (a : Fin k) :
    parityCheckMatrixOfB hkm B b ⟨(m - k) + a.1, by omega⟩ = B b a := by
  have hge : ¬ ((m - k) + a.1 < m - k) := by omega
  simp [parityCheckMatrixOfB_def, hge]

/-- Action of `parityCheckMatrixOfB hkm B` on `y : Fin m → E` (`article_asiacrypt.tex`,
`eq:matrixH_bilinear`). -/
theorem parityCheckMatrixOfB_mulVec {E : Type*} [CommRing E] {m k : ℕ} (hkm : k ≤ m)
    (B : Matrix (Fin (m - k)) (Fin k) E) (y : Fin m → E) (b : Fin (m - k)) :
    (parityCheckMatrixOfB hkm B *ᵥ y) b =
      y ⟨b.1, by omega⟩ + ∑ a : Fin k, B b a * y ⟨(m - k) + a.1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (finCongr (Nat.sub_add_cancel hkm)),
    Fin.sum_univ_add]
  congr 1
  · rw [Finset.sum_eq_single b]
    · have hcast : (finCongr (Nat.sub_add_cancel hkm)) (Fin.castAdd k b) =
          Fin.castLE (Nat.sub_le m k) b := rfl
      rw [hcast, parityCheckMatrixOfB_castLE]; simp [Fin.castLE]
    · intro b₀ _ hb₀
      have hcast : (finCongr (Nat.sub_add_cancel hkm)) (Fin.castAdd k b₀) =
          Fin.castLE (Nat.sub_le m k) b₀ := rfl
      rw [hcast, parityCheckMatrixOfB_castLE, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hb₀),
        zero_mul]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hcast : (finCongr (Nat.sub_add_cancel hkm)) (Fin.natAdd (m - k) a) =
        ⟨(m - k) + a.1, by omega⟩ := rfl
    rw [hcast, parityCheckMatrixOfB_right]

/-- Any parity-check matrix `H : Matrix (Fin (m - k)) (Fin m) E` of a `[m, k]` Gabidulin code
has invertible first `(m - k) × (m - k)` block (`article_asiacrypt.tex`, §3.2 Phase 2). -/
theorem firstBlock_isUnit_of_ker_eq_gabidulinCode {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {m k : ℕ} (hkm : k ≤ m) {h' : Fin m → E}
    (hh' : LinearIndependent F h') (H : Matrix (Fin (m - k)) (Fin m) E)
    (hH : LinearMap.ker H.mulVecLin = RankMetric.gabidulinCode F h' k) :
    IsUnit (Matrix.of fun i j : Fin (m - k) ↦ H i (Fin.castLE (Nat.sub_le m k) j)) := by
  let H₁ : Matrix (Fin (m - k)) (Fin (m - k)) E :=
    Matrix.of fun i j ↦ H i (Fin.castLE (Nat.sub_le m k) j)
  rw [← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective H₁.mulVecLin
  rw [injective_iff_map_eq_zero]
  intro v hv
  let w : Fin m → E := fun j ↦ if h : (j : ℕ) < m - k then v ⟨j.1, h⟩ else 0
  have hw_ker : w ∈ LinearMap.ker H.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (finCongr (Nat.sub_add_cancel hkm)),
      Fin.sum_univ_add]
    have hz : ∑ a : Fin k,
        H i (finCongr (Nat.sub_add_cancel hkm) (Fin.natAdd (m - k) a)) *
          w (finCongr (Nat.sub_add_cancel hkm) (Fin.natAdd (m - k) a)) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by simp [w]
    have hlhs : ∑ b : Fin (m - k),
        H i (finCongr (Nat.sub_add_cancel hkm) (Fin.castAdd k b)) *
          w (finCongr (Nat.sub_add_cancel hkm) (Fin.castAdd k b)) = (H₁ *ᵥ v) i := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hfin : finCongr (Nat.sub_add_cancel hkm) (Fin.castAdd k b) =
          Fin.castLE (Nat.sub_le m k) b := Fin.ext rfl
      rw [hfin]
      simp only [H₁, Matrix.of_apply, w, Fin.val_castLE, b.isLt, dite_true, Fin.eta]
    have hvi : (H₁ *ᵥ v) i = 0 := congrFun hv i
    rw [hz, add_zero, hlhs, hvi, Pi.zero_apply]
  rw [hH] at hw_ker
  rcases RankMetric.mem_gabidulinCode_iff.mp hw_ker with ⟨f, hf⟩
  have hw_eq : w = RankMetric.gabidulinEvalMap F h' k f := funext fun j ↦ (hf j).symm
  by_cases hv0 : v = 0
  · exact hv0
  · exfalso
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hv0
    have hw_ne : w ≠ 0 := fun h0 ↦ ht (by
      have hwt := congrFun h0 ⟨t.1, by omega⟩
      simpa [w, t.isLt] using hwt)
    have hf_ne : f ≠ 0 := fun h0 ↦ hw_ne (by rw [hw_eq, h0, map_zero])
    have hk_pos : 1 ≤ k := by
      obtain ⟨i, _⟩ := Function.ne_iff.mp hf_ne
      exact Nat.pos_of_ne_zero (Fin.pos i).ne'
    have hwt_ge : m - k + 1 ≤ RankMetric.vectorRankWeight F w := by
      rw [hw_eq]
      simpa using RankMetric.le_vectorRankWeight_gabidulinEvalMap hh' hk_pos
        (by simpa using hkm) hf_ne
    have hsub : Submodule.span F (Set.range w) ≤ Submodule.span F (Set.range v) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hlt : (j : ℕ) < m - k
      · simp only [w, hlt, dite_true]; exact Submodule.subset_span ⟨⟨j.1, hlt⟩, rfl⟩
      · simp only [w, hlt, dite_false]; exact Submodule.zero_mem _
    have hwt_le : RankMetric.vectorRankWeight F w ≤ m - k := by
      rw [RankMetric.vectorRankWeight_def]
      calc Module.finrank F (Submodule.span F (Set.range w))
          ≤ Module.finrank F (Submodule.span F (Set.range v)) := Submodule.finrank_mono hsub
        _ ≤ Fintype.card (Fin (m - k)) := finrank_range_le_card v
        _ = m - k := Fintype.card_fin (m - k)
    omega

/-- **Systematic MDS parity check** (`article_asiacrypt.tex`, §3.2 Phase 2): every `[m, k]`
Gabidulin code over
`E / F` (`k ≤ m`) admits a unique systematic parity-check matrix `H = [I_{m - k} | B]` with
`LinearMap.ker H.mulVecLin = RankMetric.gabidulinCode F h' k`. -/
theorem exists_unique_systematic_parityCheckMatrix_gabidulinCode {F E : Type*} [Field F]
    [Fintype F] [Field E] [Algebra F E] [FiniteDimensional F E] {m k : ℕ} (hkm : k ≤ m)
    {h' : Fin m → E} (hh' : LinearIndependent F h') :
    ∃! B : Matrix (Fin (m - k)) (Fin k) E,
      LinearMap.ker (parityCheckMatrixOfB hkm B).mulVecLin = RankMetric.gabidulinCode F h' k := by
  classical
  let C : Submodule E (Fin m → E) := RankMetric.gabidulinCode F h' k
  have hC_dim : Module.finrank E C = k :=
    RankMetric.finrank_gabidulinCode hh' (by simpa using hkm)
  have hQ_dim : Module.finrank E ((Fin m → E) ⧸ C) = m - k := by
    have hq := Submodule.finrank_quotient_add_finrank C
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hC_dim] at hq; omega
  let bQ := Module.finBasisOfFinrankEq E ((Fin m → E) ⧸ C) hQ_dim
  let H : Matrix (Fin (m - k)) (Fin m) E :=
    LinearMap.toMatrix' (bQ.equivFun.toLinearMap.comp C.mkQ)
  have hH_ker : LinearMap.ker H.mulVecLin = C := by
    change LinearMap.ker (Matrix.toLin' H) = C
    rw [Matrix.toLin'_toMatrix']
    ext v; simp [C]
  let H₁ : Matrix (Fin (m - k)) (Fin (m - k)) E :=
    Matrix.of fun i j ↦ H i (Fin.castLE (Nat.sub_le m k) j)
  obtain ⟨U₁, hU₁⟩ := firstBlock_isUnit_of_ker_eq_gabidulinCode hkm hh' H hH_ker
  let H' : Matrix (Fin (m - k)) (Fin m) E := U₁⁻¹.val * H
  let B : Matrix (Fin (m - k)) (Fin k) E :=
    Matrix.of fun b a ↦ H' b ⟨(m - k) + a.1, by omega⟩
  have hH'_eq : H' = parityCheckMatrixOfB hkm B := by
    ext b j
    by_cases hlt : (j : ℕ) < m - k
    · have hj : j = Fin.castLE (Nat.sub_le m k) ⟨j.1, hlt⟩ := Fin.ext rfl
      rw [hj, parityCheckMatrixOfB_castLE]
      have hU₁' : U₁.val = H₁ := hU₁
      have hid : (U₁⁻¹.val * H₁) b ⟨j.1, hlt⟩ =
          (1 : Matrix (Fin (m - k)) (Fin (m - k)) E) b ⟨j.1, hlt⟩ := by
        rw [← hU₁', ← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hmul : ∑ i : Fin (m - k),
          U₁⁻¹.val b i * H i (Fin.castLE (Nat.sub_le m k) ⟨j.1, hlt⟩) =
          (U₁⁻¹.val * H₁) b ⟨j.1, hlt⟩ := by
        rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [H₁]
      dsimp only [H']; rw [Matrix.mul_apply, hmul, hid, Matrix.one_apply]
    · let a : Fin k := ⟨j.1 - (m - k), by omega⟩
      have hj : j = ⟨(m - k) + a.1, by omega⟩ := Fin.ext (by dsimp [a]; omega)
      rw [hj, parityCheckMatrixOfB_right]; rfl
  have hH'_ker : LinearMap.ker (parityCheckMatrixOfB hkm B).mulVecLin = C := by
    rw [← hH'_eq]
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, H', ← Matrix.mulVec_mulVec]
    refine ⟨fun hv ↦ ?_, fun hv ↦ by
      have hv0 : H *ᵥ v = 0 := by rwa [← hH_ker] at hv
      rw [hv0, Matrix.mulVec_zero]⟩
    have h2 := congrArg (U₁.val *ᵥ ·) hv
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h2
    rwa [← hH_ker]
  refine ⟨B, hH'_ker, fun B' hB' ↦ ?_⟩
  ext b a
  let v : Fin m → E := Pi.single (M := fun _ ↦ E) ⟨(m - k) + a.1, by omega⟩ (1 : E) -
    ∑ b₀ : Fin (m - k),
      B b₀ a • Pi.single (M := fun _ ↦ E) (Fin.castLE (Nat.sub_le m k) b₀) (1 : E)
  have hv_left : ∀ b₀ : Fin (m - k), v ⟨b₀.1, by omega⟩ = -B b₀ a := by
    intro b₀
    simp only [v, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hne : (⟨b₀.1, by omega⟩ : Fin m) ≠ ⟨(m - k) + a.1, by omega⟩ := by
      intro h; simp only [Fin.ext_iff] at h; omega
    rw [Pi.single_eq_of_ne hne, zero_sub, Finset.sum_eq_single b₀]
    · have heq : (⟨b₀.1, by omega⟩ : Fin m) = Fin.castLE (Nat.sub_le m k) b₀ := rfl
      rw [heq, Pi.single_eq_same, mul_one]
    · intro b₁ _ hb₁
      have hne' : (⟨b₀.1, by omega⟩ : Fin m) ≠ Fin.castLE (Nat.sub_le m k) b₁ := fun h ↦
        hb₁ (Fin.ext (congrArg Fin.val h).symm)
      rw [Pi.single_eq_of_ne hne', mul_zero]
    · intro hb; exact (hb (Finset.mem_univ b₀)).elim
  have hv_right : ∀ a' : Fin k, v ⟨(m - k) + a'.1, by omega⟩ = if a' = a then 1 else 0 := by
    intro a'
    simp only [v, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsum0 : ∑ b₀ : Fin (m - k), B b₀ a *
        Pi.single (M := fun _ ↦ E) (Fin.castLE (Nat.sub_le m k) b₀) (1 : E)
          ⟨(m - k) + a'.1, by omega⟩ = 0 := Finset.sum_eq_zero fun b₁ _ ↦ by
      have hne : (⟨(m - k) + a'.1, by omega⟩ : Fin m) ≠ Fin.castLE (Nat.sub_le m k) b₁ := by
        intro h; have h1 := congrArg Fin.val h; dsimp [Fin.castLE] at h1; omega
      rw [Pi.single_eq_of_ne hne, mul_zero]
    rw [hsum0, sub_zero]
    by_cases haa' : a' = a
    · subst haa'; simp
    · have hne : (⟨(m - k) + a'.1, by omega⟩ : Fin m) ≠ ⟨(m - k) + a.1, by omega⟩ := by
        intro h; apply haa'; ext; have h1 := congrArg Fin.val h; dsimp at h1; omega
      rw [Pi.single_eq_of_ne hne, ite_eq_right_iff.mpr (fun h ↦ absurd h haa')]
  have hv_mem : v ∈ C := by
    rw [← hH'_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext b₀
    rw [parityCheckMatrixOfB_mulVec, hv_left b₀]
    simp_rw [hv_right]
    rw [Finset.sum_eq_single a (fun a' _ ha' ↦ by simp [ha'])
      (fun ha ↦ (ha (Finset.mem_univ a)).elim)]
    simp
  have hv_mem' : (parityCheckMatrixOfB hkm B' *ᵥ v) b = 0 := by
    dsimp only [C] at hv_mem
    rw [← hB', LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv_mem
    exact congrFun hv_mem b
  rw [parityCheckMatrixOfB_mulVec, hv_left b] at hv_mem'
  simp_rw [hv_right] at hv_mem'
  rw [Finset.sum_eq_single a (fun a' _ ha' ↦ by simp [ha'])
    (fun ha ↦ (ha (Finset.mem_univ a)).elim)] at hv_mem'
  simp only [↓reduceIte, mul_one] at hv_mem'
  exact sub_eq_zero.mp (by linear_combination hv_mem')

/-- Column-rank-1 factor vector `(1, vec(B)) : Fin (s * k + 1) → E` encoding `H = [I_s | B]`
(`article_asiacrypt.tex`, `eq:matrixH_linear`). -/
def hVecOfB {E : Type*} [One E] {s k : ℕ} (B : Matrix (Fin s) (Fin k) E) : Fin (s * k + 1) → E :=
  Fin.cons 1 (fun idx ↦ let p := finProdFinEquiv.symm idx; B p.1 p.2)

/-- Unfolding characterization of `hVecOfB`. -/
theorem hVecOfB_def {E : Type*} [One E] {s k : ℕ} (B : Matrix (Fin s) (Fin k) E) :
    hVecOfB B = Fin.cons 1 (fun idx ↦ let p := finProdFinEquiv.symm idx; B p.1 p.2) := by rfl

@[simp]
theorem hVecOfB_zero {E : Type*} [One E] {s k : ℕ} (B : Matrix (Fin s) (Fin k) E) :
    hVecOfB B 0 = 1 := by
  rw [hVecOfB_def, Fin.cons_zero]

@[simp]
theorem hVecOfB_succ {E : Type*} [One E] {s k : ℕ} (B : Matrix (Fin s) (Fin k) E)
    (b : Fin s) (a : Fin k) :
    hVecOfB B (Fin.succ (finProdFinEquiv (b, a))) = B b a := by
  rw [hVecOfB_def, Fin.cons_succ, finProdFinEquiv.symm_apply_apply]

/-- Linearized coefficient matrix of `(eq:matrixH_linear)` in the guess-`U`-solve-`V` direction
(`article_asiacrypt.tex`, `eq:matrixH_linear`). -/
noncomputable def systemMatrixGuessU {F : Type*} [CommRing F] {m k ℓ₁ ℓ₂ : ℕ} (hkm : k ≤ m)
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (m + ℓ₂)) F)
    (U : Matrix (Fin m) (Fin (m + ℓ₁)) F) :
    Matrix (Fin ((m * k) * (m - k))) (Fin (((m - k) * k + 1) * (m + ℓ₂))) F :=
  Matrix.of fun eqIdx colIdx ↦
    let eqP := finProdFinEquiv.symm eqIdx
    let colP := finProdFinEquiv.symm colIdx
    let E_i := U * c eqP.1
    Fin.cases
      (E_i ⟨eqP.2.1, by omega⟩ colP.2)
      (fun idx ↦
        let ba := finProdFinEquiv.symm idx
        if ba.1 = eqP.2 then E_i ⟨(m - k) + ba.2.1, by omega⟩ colP.2 else 0)
      colP.1

/-- Unfolding characterization of `systemMatrixGuessU`. -/
theorem systemMatrixGuessU_def {F : Type*} [CommRing F] {m k ℓ₁ ℓ₂ : ℕ} (hkm : k ≤ m)
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (m + ℓ₂)) F)
    (U : Matrix (Fin m) (Fin (m + ℓ₁)) F) :
    systemMatrixGuessU hkm c U =
      Matrix.of fun eqIdx colIdx ↦
        let eqP := finProdFinEquiv.symm eqIdx
        let colP := finProdFinEquiv.symm colIdx
        let E_i := U * c eqP.1
        Fin.cases
          (E_i ⟨eqP.2.1, by omega⟩ colP.2)
          (fun idx ↦
            let ba := finProdFinEquiv.symm idx
            if ba.1 = eqP.2 then E_i ⟨(m - k) + ba.2.1, by omega⟩ colP.2 else 0)
          colP.1 := by rfl

@[simp]
theorem systemMatrixGuessU_apply_zero {F : Type*} [CommRing F] {m k ℓ₁ ℓ₂ : ℕ} (hkm : k ≤ m)
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (m + ℓ₂)) F)
    (U : Matrix (Fin m) (Fin (m + ℓ₁)) F)
    (i : Fin (m * k)) (b : Fin (m - k)) (r : Fin (m + ℓ₂)) :
    systemMatrixGuessU hkm c U (finProdFinEquiv (i, b)) (finProdFinEquiv (0, r)) =
      (U * c i) ⟨b.1, by omega⟩ r := by
  simp only [systemMatrixGuessU_def, Matrix.of_apply, finProdFinEquiv.symm_apply_apply,
    Fin.cases_zero]

@[simp]
theorem systemMatrixGuessU_apply_succ {F : Type*} [CommRing F] {m k ℓ₁ ℓ₂ : ℕ} (hkm : k ≤ m)
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (m + ℓ₂)) F)
    (U : Matrix (Fin m) (Fin (m + ℓ₁)) F)
    (i : Fin (m * k)) (b b' : Fin (m - k)) (a : Fin k) (r : Fin (m + ℓ₂)) :
    systemMatrixGuessU hkm c U (finProdFinEquiv (i, b))
        (finProdFinEquiv (Fin.succ (finProdFinEquiv (b', a)), r)) =
      if b' = b then (U * c i) ⟨(m - k) + a.1, by omega⟩ r else 0 := by
  simp only [systemMatrixGuessU_def, Matrix.of_apply, finProdFinEquiv.symm_apply_apply,
    Fin.cases_succ]

/-- Base-field right kernel `ker_F(systemMatrixGuessU)` (`article_asiacrypt.tex`, §3.2 Phase 2). -/
noncomputable def kerSystemGuessUF {F : Type*} [Field F] {m k ℓ₁ ℓ₂ : ℕ} (hkm : k ≤ m)
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (m + ℓ₂)) F)
    (U : Matrix (Fin m) (Fin (m + ℓ₁)) F) :
    Submodule F (Fin (((m - k) * k + 1) * (m + ℓ₂)) → F) :=
  LinearMap.ker (Matrix.mulVecLin (systemMatrixGuessU hkm c U))

/-- Unfolding characterization of `kerSystemGuessUF`. -/
theorem kerSystemGuessUF_def {F : Type*} [Field F] {m k ℓ₁ ℓ₂ : ℕ} (hkm : k ≤ m)
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (m + ℓ₂)) F)
    (U : Matrix (Fin m) (Fin (m + ℓ₁)) F) :
    kerSystemGuessUF hkm c U = LinearMap.ker (Matrix.mulVecLin (systemMatrixGuessU hkm c U)) := by
  rfl

@[simp]
theorem mem_kerSystemGuessUF_iff {F : Type*} [Field F] {m k ℓ₁ ℓ₂ : ℕ} (hkm : k ≤ m)
    {c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (m + ℓ₂)) F}
    {U : Matrix (Fin m) (Fin (m + ℓ₁)) F}
    {w : Fin (((m - k) * k + 1) * (m + ℓ₂)) → F} :
    w ∈ kerSystemGuessUF hkm c U ↔ systemMatrixGuessU hkm c U *ᵥ w = 0 := by
  rw [kerSystemGuessUF_def, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- Extension-field right kernel `ker_E(systemMatrixGuessU)` (`article_asiacrypt.tex`, §3.2 Phase
2). -/
noncomputable def kerSystemGuessUE {F : Type*} (E : Type*) [Field F] [Field E] [Algebra F E]
    {m k ℓ₁ ℓ₂ : ℕ} (hkm : k ≤ m)
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (m + ℓ₂)) F)
    (U : Matrix (Fin m) (Fin (m + ℓ₁)) F) :
    Submodule E (Fin (((m - k) * k + 1) * (m + ℓ₂)) → E) :=
  LinearMap.ker (Matrix.mulVecLin ((systemMatrixGuessU hkm c U).map (algebraMap F E)))

/-- Unfolding characterization of `kerSystemGuessUE`. -/
theorem kerSystemGuessUE_def {F : Type*} (E : Type*) [Field F] [Field E] [Algebra F E]
    {m k ℓ₁ ℓ₂ : ℕ} (hkm : k ≤ m)
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (m + ℓ₂)) F)
    (U : Matrix (Fin m) (Fin (m + ℓ₁)) F) :
    kerSystemGuessUE E hkm c U =
      LinearMap.ker (Matrix.mulVecLin ((systemMatrixGuessU hkm c U).map (algebraMap F E))) := by
  rfl

@[simp]
theorem mem_kerSystemGuessUE_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {m k ℓ₁ ℓ₂ : ℕ} (hkm : k ≤ m)
    {c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (m + ℓ₂)) F}
    {U : Matrix (Fin m) (Fin (m + ℓ₁)) F}
    {w : Fin (((m - k) * k + 1) * (m + ℓ₂)) → E} :
    w ∈ kerSystemGuessUE E hkm c U ↔
      ((systemMatrixGuessU hkm c U).map (algebraMap F E)) *ᵥ w = 0 := by
  rw [kerSystemGuessUE_def, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- Equivalence between the bilinear parity-check constraint `H *ᵥ rowExpand γ (U * c_i * V) = 0`
(`article_asiacrypt.tex`, `eq:matrixH_bilinear`) and membership of `vec((1, B) yᵀ)` in
`ker_E(systemMatrixGuessU)`
(`article_asiacrypt.tex`, `eq:matrixH_linear`). -/
theorem parityCheck_eq_systemMatrixGuessU_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {m k ℓ₁ ℓ₂ : ℕ} (hkm : k ≤ m) (γ : Module.Basis (Fin m) F E)
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (m + ℓ₂)) F)
    (U : Matrix (Fin m) (Fin (m + ℓ₁)) F) (V : Matrix (Fin (m + ℓ₂)) (Fin m) F)
    (B : Matrix (Fin (m - k)) (Fin k) E) :
    (∀ i : Fin (m * k), parityCheckMatrixOfB hkm B *ᵥ rowExpand γ (U * c i * V) = 0) ↔
      ((systemMatrixGuessU hkm c U).map (algebraMap F E)) *ᵥ
        vecMat ((m - k) * k + 1) (m + ℓ₂) (Matrix.vecMulVec (hVecOfB B) (rowExpand γ V)) = 0 := by
  let Z : Matrix (Fin ((m - k) * k + 1)) (Fin (m + ℓ₂)) E :=
    Matrix.vecMulVec (hVecOfB B) (rowExpand γ V)
  have heq : ∀ (i : Fin (m * k)) (b : Fin (m - k)),
      (((systemMatrixGuessU hkm c U).map (algebraMap F E)) *ᵥ
          vecMat ((m - k) * k + 1) (m + ℓ₂) Z) (finProdFinEquiv (i, b)) =
        (parityCheckMatrixOfB hkm B *ᵥ rowExpand γ (U * c i * V)) b := by
    intro i b
    rw [Matrix.mulVec, dotProduct]
    simp_rw [Matrix.map_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_succ]
    have h0 : ∑ r : Fin (m + ℓ₂),
        algebraMap F E (systemMatrixGuessU hkm c U (finProdFinEquiv (i, b))
          (finProdFinEquiv (0, r))) *
        vecMat ((m - k) * k + 1) (m + ℓ₂) Z (finProdFinEquiv (0, r)) =
        rowExpand γ (U * c i * V) ⟨b.1, by omega⟩ := by
      simp only [systemMatrixGuessU_apply_zero, vecMat_apply_prod, Z, Matrix.vecMulVec_apply,
        hVecOfB_zero, one_mul]
      exact (rowExpand_mul_right γ (U * c i) V ⟨b.1, by omega⟩).symm
    have hsucc : ∑ idx : Fin ((m - k) * k), ∑ r : Fin (m + ℓ₂),
        algebraMap F E (systemMatrixGuessU hkm c U (finProdFinEquiv (i, b))
          (finProdFinEquiv (Fin.succ idx, r))) *
        vecMat ((m - k) * k + 1) (m + ℓ₂) Z (finProdFinEquiv (Fin.succ idx, r)) =
        ∑ a : Fin k, B b a * rowExpand γ (U * c i * V) ⟨(m - k) + a.1, by omega⟩ := by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single b]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [systemMatrixGuessU_apply_succ, ↓reduceIte, vecMat_apply_prod, Z,
          Matrix.vecMulVec_apply, hVecOfB_succ]
        rw [rowExpand_mul_right γ (U * c i) V, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      · intro b' _ hb'
        exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun r _ ↦ by
          simp [systemMatrixGuessU_apply_succ, hb']
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    rw [h0, hsucc, parityCheckMatrixOfB_mulVec]
  constructor
  · intro hh; ext eqIdx
    rw [← finProdFinEquiv.apply_symm_apply eqIdx, heq, hh, Pi.zero_apply, Pi.zero_apply]
  · intro hh i; ext b
    have h1 := congrFun hh (finProdFinEquiv (i, b))
    rwa [heq i b, Pi.zero_apply] at h1

/-- Scalar extension preserves kernel dimension: `dim_E ker_E = dim_F ker_F`
(`article_asiacrypt.tex`, §3.2 Phase 2). -/
theorem finrank_kerSystemGuessUE_eq {F : Type*} (E : Type*) [Field F] [Field E] [Algebra F E]
    {m k ℓ₁ ℓ₂ : ℕ} (hkm : k ≤ m)
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (m + ℓ₂)) F)
    (U : Matrix (Fin m) (Fin (m + ℓ₁)) F) :
    Module.finrank E (kerSystemGuessUE E hkm c U) =
      Module.finrank F (kerSystemGuessUF hkm c U) := by
  have hF := LinearMap.finrank_range_add_finrank_ker
    (Matrix.mulVecLin (systemMatrixGuessU hkm c U))
  have hE := LinearMap.finrank_range_add_finrank_ker
    (Matrix.mulVecLin ((systemMatrixGuessU hkm c U).map (algebraMap F E)))
  rw [Module.finrank_pi, Fintype.card_fin] at hF hE
  change (systemMatrixGuessU hkm c U).rank + Module.finrank F (kerSystemGuessUF hkm c U) = _ at hF
  change ((systemMatrixGuessU hkm c U).map (algebraMap F E)).rank +
    Module.finrank E (kerSystemGuessUE E hkm c U) = _ at hE
  rw [RankMetric.rank_map_ringHom] at hE
  omega

/-- Kernel dimension `ρ_H = m + ℓ₂ * (1 + k * (m - k))` when `systemMatrixGuessU` has full row
rank `(m * k) * (m - k)` (`article_asiacrypt.tex`, §3.2 Phase 2). -/
theorem finrank_kerSystemGuessUE_of_fullRowRank {F : Type*} (E : Type*) [Field F] [Field E]
    [Algebra F E] {m k ℓ₁ ℓ₂ : ℕ} (hkm : k ≤ m)
    {c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (m + ℓ₂)) F}
    {U : Matrix (Fin m) (Fin (m + ℓ₁)) F}
    (hrank : (systemMatrixGuessU hkm c U).rank = (m * k) * (m - k)) :
    Module.finrank E (kerSystemGuessUE E hkm c U) = m + ℓ₂ * (1 + k * (m - k)) := by
  have hF := LinearMap.finrank_range_add_finrank_ker
    (Matrix.mulVecLin (systemMatrixGuessU hkm c U))
  rw [Module.finrank_pi, Fintype.card_fin] at hF
  change (systemMatrixGuessU hkm c U).rank + Module.finrank F (kerSystemGuessUF hkm c U) = _ at hF
  rw [← finrank_kerSystemGuessUE_eq (E := E), hrank] at hF
  have harith : ((m - k) * k + 1) * (m + ℓ₂) =
      (m * k) * (m - k) + (m + ℓ₂ * (1 + k * (m - k))) := by ring
  omega

end SystematicParityCheckAndLinearization

section GuessUPhase4Reconstruction

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Candidate column-compression matrix `V(y) ∈ F^{N × m}` obtained by expanding each entry of
`y : Fin N → E` as a row in the `F`-basis `γ` (`article_asiacrypt.tex`, §3.2 Phase 4). -/
noncomputable def rowVOfVec {m N : ℕ} (γ : Module.Basis (Fin m) F E) (y : Fin N → E) :
    Matrix (Fin N) (Fin m) F :=
  (rowExpand γ).symm y

/-- Unfolding characterization of `rowVOfVec`. -/
theorem rowVOfVec_def {m N : ℕ} (γ : Module.Basis (Fin m) F E) (y : Fin N → E) :
    rowVOfVec γ y = (rowExpand γ).symm y := by rfl

@[simp]
theorem rowVOfVec_apply {m N : ℕ} (γ : Module.Basis (Fin m) F E) (y : Fin N → E)
    (r : Fin N) (s : Fin m) : rowVOfVec γ y r s = γ.repr (y r) s := by
  rw [rowVOfVec_def, rowExpand_symm_apply, Matrix.transpose_apply,
    RankMetric.basisCoordMatrix_apply]

@[simp]
theorem rowExpand_rowVOfVec {m N : ℕ} (γ : Module.Basis (Fin m) F E) (y : Fin N → E) :
    rowExpand γ (rowVOfVec γ y) = y :=
  (rowExpand γ).apply_symm_apply y

/-- Full-rank check (`article_asiacrypt.tex`, §3.2 Phase 4): `V(y)` has rank `m` iff the entries of
`y` span `E`. -/
theorem rowVOfVec_fullRank_iff {m N : ℕ} (γ : Module.Basis (Fin m) F E) (y : Fin N → E) :
    (rowVOfVec γ y).rank = m ↔ Submodule.span F (Set.range y) = ⊤ := by
  have : FiniteDimensional F E := Module.Finite.of_basis γ
  have hm : Module.finrank F E = m := by rw [Module.finrank_eq_card_basis γ, Fintype.card_fin]
  rw [rowVOfVec_def, rowExpand_symm_apply, RankMetric.rank_transpose_basisCoordMatrix,
    RankMetric.vectorRankWeight_def]
  exact ⟨fun hr ↦ Submodule.eq_top_of_finrank_eq (hr.trans hm.symm),
    fun htop ↦ by rw [htop, finrank_top, hm]⟩

/-- **Guess-`U`-solve-`V` Phase 4 soundness** (`article_asiacrypt.tex`, §3.2 Phase 4): any rank-`≤
1` kernel
matrix `Z ∈ kerSystemGuessUE` with nonzero pivot `Z 0 r₀ ≠ 0` and full-rank
`V = rowVOfVec γ (Z.row 0)` recovers `V` of rank `m` and
`B b a = Z (Fin.succ (finProdFinEquiv (b, a))) r₀ / Z 0 r₀` such that `[I_{m-k} | B]`
annihilates `rowExpand γ (U * M * V)` for every `M ∈ C`. -/
theorem guessU_phase4_soundness {m k ℓ₁ ℓ₂ : ℕ} (hkm : k ≤ m)
    {C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (m + ℓ₂)) F)}
    {c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (m + ℓ₂)) F}
    (hC : C ≤ Submodule.span F (Set.range c))
    (U : Matrix (Fin m) (Fin (m + ℓ₁)) F) (γ : Module.Basis (Fin m) F E)
    (Z : Matrix (Fin ((m - k) * k + 1)) (Fin (m + ℓ₂)) E) {r₀ : Fin (m + ℓ₂)}
    (hZ_ker : vecMat ((m - k) * k + 1) (m + ℓ₂) Z ∈ kerSystemGuessUE E hkm c U)
    (hZ_nz : Z 0 r₀ ≠ 0) (hZ_rank : Z.rank ≤ 1)
    (hV_rank : (rowVOfVec γ (Z.row 0)).rank = m) :
    let V := rowVOfVec γ (Z.row 0)
    let B : Matrix (Fin (m - k)) (Fin k) E :=
      Matrix.of fun b a ↦ Z (Fin.succ (finProdFinEquiv (b, a))) r₀ / Z 0 r₀
    V.rank = m ∧
      ∀ M ∈ C, parityCheckMatrixOfB hkm B *ᵥ rowExpand γ (U * M * V) = 0 := by
  classical
  intro V B
  have hminors := (rank_le_one_iff_twoByTwoMinor_eq_zero Z).mp hZ_rank
  have hvec_eq : Matrix.vecMulVec (hVecOfB B) (rowExpand γ V) = Z := by
    have hfac := vecMulVec_factorRankOneMatrix hZ_nz hminors
    have h1 : (factorRankOneMatrix Z 0 r₀).1 = hVecOfB B := by
      ext row
      refine Fin.cases ?_ (fun idx ↦ ?_) row
      · simp [factorRankOneMatrix_fst, div_self hZ_nz]
      · rw [← finProdFinEquiv.apply_symm_apply idx, hVecOfB_succ]
        simp [B, factorRankOneMatrix_fst]
    have h2 : (factorRankOneMatrix Z 0 r₀).2 = rowExpand γ V := by
      ext r; simp [V, factorRankOneMatrix_snd, Matrix.row_apply]
    rwa [← h1, ← h2]
  have hci : ∀ i : Fin (m * k),
      parityCheckMatrixOfB hkm B *ᵥ rowExpand γ (U * c i * V) = 0 := by
    rw [parityCheck_eq_systemMatrixGuessU_iff, hvec_eq]
    exact (mem_kerSystemGuessUE_iff hkm).mp hZ_ker
  refine ⟨hV_rank, fun M hM ↦ ?_⟩
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp (hC hM)
  have hcomp : rowExpand γ (U * M * V) =
      ∑ i : Fin (m * k), algebraMap F E (a i) • rowExpand γ (U * c i * V) := by
    rw [← ha, Matrix.mul_sum, Matrix.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, map_smul, algebraMap_smul]
  rw [hcomp, Matrix.mulVec_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [Matrix.mulVec_smul, hci i, smul_zero]

end GuessUPhase4Reconstruction

section AppendixCRandomSlicing

/-- Linearized coefficient matrix `A_U ∈ F^{(m * k) × (m * N)}` for the Appendix C random-slicing
method (v1 random-slicing appendix). -/
noncomputable def systemMatrixSlicing {F : Type*} [CommRing F] {m N k ℓ₁ : ℕ}
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin N) F)
    (U : Matrix (Fin m) (Fin (m + ℓ₁)) F) :
    Matrix (Fin (m * k)) (Fin (m * N)) F :=
  Matrix.of fun i col ↦
    let p := finProdFinEquiv.symm col
    (U * c i) p.1 p.2

/-- Unfolding characterization of `systemMatrixSlicing`. -/
theorem systemMatrixSlicing_def {F : Type*} [CommRing F] {m N k ℓ₁ : ℕ}
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin N) F)
    (U : Matrix (Fin m) (Fin (m + ℓ₁)) F) :
    systemMatrixSlicing c U = Matrix.of fun i col ↦
      let p := finProdFinEquiv.symm col
      (U * c i) p.1 p.2 := by rfl

@[simp]
theorem systemMatrixSlicing_apply {F : Type*} [CommRing F] {m N k ℓ₁ : ℕ}
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin N) F)
    (U : Matrix (Fin m) (Fin (m + ℓ₁)) F) (i : Fin (m * k)) (a : Fin m) (r : Fin N) :
    systemMatrixSlicing c U i (finProdFinEquiv (a, r)) = (U * c i) a r := by
  rw [systemMatrixSlicing_def, Matrix.of_apply, finProdFinEquiv.symm_apply_apply]

/-- Base-field kernel `ker_F(A_U)` of `systemMatrixSlicing c U` (v1 random-slicing appendix). -/
noncomputable def kerSystemSlicingF {F : Type*} [Field F] {m N k ℓ₁ : ℕ}
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin N) F)
    (U : Matrix (Fin m) (Fin (m + ℓ₁)) F) :
    Submodule F (Fin (m * N) → F) :=
  LinearMap.ker (Matrix.mulVecLin (systemMatrixSlicing c U))

/-- Unfolding characterization of `kerSystemSlicingF`. -/
theorem kerSystemSlicingF_def {F : Type*} [Field F] {m N k ℓ₁ : ℕ}
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin N) F)
    (U : Matrix (Fin m) (Fin (m + ℓ₁)) F) :
    kerSystemSlicingF c U = LinearMap.ker (Matrix.mulVecLin (systemMatrixSlicing c U)) := by rfl

@[simp]
theorem mem_kerSystemSlicingF_iff {F : Type*} [Field F] {m N k ℓ₁ : ℕ}
    {c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin N) F}
    {U : Matrix (Fin m) (Fin (m + ℓ₁)) F} {w : Fin (m * N) → F} :
    w ∈ kerSystemSlicingF c U ↔ systemMatrixSlicing c U *ᵥ w = 0 := by
  rw [kerSystemSlicingF_def, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- Extension-field kernel `ker_E(A_U)` of `systemMatrixSlicing c U` (v1 random-slicing appendix).
-/
noncomputable def kerSystemSlicingE {F : Type*} (E : Type*) [Field F] [Field E] [Algebra F E]
    {m N k ℓ₁ : ℕ} (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin N) F)
    (U : Matrix (Fin m) (Fin (m + ℓ₁)) F) :
    Submodule E (Fin (m * N) → E) :=
  LinearMap.ker (Matrix.mulVecLin ((systemMatrixSlicing c U).map (algebraMap F E)))

/-- Unfolding characterization of `kerSystemSlicingE`. -/
theorem kerSystemSlicingE_def {F : Type*} (E : Type*) [Field F] [Field E] [Algebra F E]
    {m N k ℓ₁ : ℕ} (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin N) F)
    (U : Matrix (Fin m) (Fin (m + ℓ₁)) F) :
    kerSystemSlicingE E c U =
      LinearMap.ker (Matrix.mulVecLin ((systemMatrixSlicing c U).map (algebraMap F E))) := by rfl

@[simp]
theorem mem_kerSystemSlicingE_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {m N k ℓ₁ : ℕ} {c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin N) F}
    {U : Matrix (Fin m) (Fin (m + ℓ₁)) F} {w : Fin (m * N) → E} :
    w ∈ kerSystemSlicingE E c U ↔
      ((systemMatrixSlicing c U).map (algebraMap F E)) *ᵥ w = 0 := by
  rw [kerSystemSlicingE_def, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- Equivalence between the bilinear hyperplane constraint `h ⬝ᵥ rowExpand γ (U * c_i * V) = 0`
(v1 random-slicing appendix) and `A_U *ᵥ vec(h yᵀ) = 0` (v1 random-slicing appendix). -/
theorem hyperplane_rowExpand_eq_systemMatrixSlicing_iff {F E : Type*} [Field F] [Field E]
    [Algebra F E] {m N k ℓ₁ : ℕ} (γ : Module.Basis (Fin m) F E)
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin N) F)
    (U : Matrix (Fin m) (Fin (m + ℓ₁)) F) (V : Matrix (Fin N) (Fin m) F)
    (h : Fin m → E) :
    (∀ i : Fin (m * k), h ⬝ᵥ rowExpand γ (U * c i * V) = 0) ↔
      ((systemMatrixSlicing c U).map (algebraMap F E)) *ᵥ
        vecMat m N (Matrix.vecMulVec h (rowExpand γ V)) = 0 := by
  have heq : ∀ i : Fin (m * k),
      (((systemMatrixSlicing c U).map (algebraMap F E)) *ᵥ
          vecMat m N (Matrix.vecMulVec h (rowExpand γ V))) i =
        h ⬝ᵥ rowExpand γ (U * c i * V) := by
    intro i
    rw [Matrix.mulVec, dotProduct]
    simp_rw [Matrix.map_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp_rw [systemMatrixSlicing_apply, vecMat_apply_prod, Matrix.vecMulVec_apply]
    rw [rowExpand_mul_right γ (U * c i) V a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  constructor
  · intro hh; ext i; rw [heq i, hh i, Pi.zero_apply]
  · intro hh i; have hi := congrFun hh i; rwa [heq i, Pi.zero_apply] at hi

/-- Scalar extension preserves kernel dimension for `systemMatrixSlicing`
(v1 random-slicing appendix). -/
theorem finrank_kerSystemSlicingE_eq {F : Type*} (E : Type*) [Field F] [Field E] [Algebra F E]
    {m N k ℓ₁ : ℕ} (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin N) F)
    (U : Matrix (Fin m) (Fin (m + ℓ₁)) F) :
    Module.finrank E (kerSystemSlicingE E c U) =
      Module.finrank F (kerSystemSlicingF c U) := by
  have hF := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (systemMatrixSlicing c U))
  have hE := LinearMap.finrank_range_add_finrank_ker
    (Matrix.mulVecLin ((systemMatrixSlicing c U).map (algebraMap F E)))
  rw [Module.finrank_pi, Fintype.card_fin] at hF hE
  change (systemMatrixSlicing c U).rank + Module.finrank F (kerSystemSlicingF c U) = _ at hF
  change ((systemMatrixSlicing c U).map (algebraMap F E)).rank +
    Module.finrank E (kerSystemSlicingE E c U) = _ at hE
  rw [RankMetric.rank_map_ringHom] at hE
  omega

/-- Kernel dimension `ρ_U = m * (N - k)` when `systemMatrixSlicing c U` has full row rank
`m * k` and `k ≤ N` (v1 random-slicing appendix). -/
theorem finrank_kerSystemSlicingE_of_fullRowRank {F : Type*} (E : Type*) [Field F] [Field E]
    [Algebra F E] {m N k ℓ₁ : ℕ} (hkN : k ≤ N)
    {c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin N) F}
    {U : Matrix (Fin m) (Fin (m + ℓ₁)) F}
    (hrank : (systemMatrixSlicing c U).rank = m * k) :
    Module.finrank E (kerSystemSlicingE E c U) = m * (N - k) := by
  have hF := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (systemMatrixSlicing c U))
  rw [Module.finrank_pi, Fintype.card_fin] at hF
  change (systemMatrixSlicing c U).rank + Module.finrank F (kerSystemSlicingF c U) = _ at hF
  rw [← finrank_kerSystemSlicingE_eq (E := E), hrank] at hF
  have harith : m * N = m * k + m * (N - k) := by rw [← Nat.mul_add, Nat.add_sub_of_le hkN]
  omega

/-- Exact independence probability `|GL_{d_U}(F_q)| / q^{d_U^2} = ∏_{j=1}^{d_U} (1 - q⁻¹ ^ j)`
for `d_U` random affine equations on a `d_U`-dimensional family (v1 random-slicing appendix). -/
theorem random_slicing_cut_prob (F : Type*) [Field F] [Fintype F] (d_U : ℕ) :
    ((Nat.card (GL (Fin d_U) F) : ℝ) / (Fintype.card F : ℝ) ^ (d_U * d_U)) =
      ∏ j ∈ Finset.Icc 1 d_U, (1 - (Fintype.card F : ℝ)⁻¹ ^ j) := by
  rw [card_GL_fin, Nat.cast_prod]
  have hden : (Fintype.card F : ℝ) ^ (d_U * d_U) =
      ∏ _i : Fin d_U, (Fintype.card F : ℝ) ^ d_U := by
    rw [Finset.prod_const, Finset.card_fin, ← pow_mul]
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : 1 ≤ Fintype.card F := Nat.succ_le_of_lt Fintype.card_pos
  rw [hden, ← Finset.prod_div_distrib]
  have hterm : ∀ i : Fin d_U,
      (((Fintype.card F ^ d_U - Fintype.card F ^ (i : ℕ) : ℕ) : ℝ) /
        (Fintype.card F : ℝ) ^ d_U) =
        1 - (Fintype.card F : ℝ)⁻¹ ^ (d_U - (i : ℕ)) := by
    intro i
    rw [Nat.cast_sub (Nat.pow_le_pow_right hq1 i.isLt.le), Nat.cast_pow, Nat.cast_pow, sub_div,
      div_self (pow_pos hqpos d_U).ne']
    congr 1
    have hpow : (Fintype.card F : ℝ) ^ d_U =
        (Fintype.card F : ℝ) ^ (i : ℕ) * (Fintype.card F : ℝ) ^ (d_U - (i : ℕ)) := by
      rw [← pow_add, Nat.add_sub_of_le i.isLt.le]
    rw [hpow, div_mul_cancel_left₀ (pow_pos hqpos (i : ℕ)).ne', inv_pow]
  simp_rw [hterm]
  refine Finset.prod_bij (fun i _ ↦ d_U - (i : ℕ))
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le d_U i.1⟩)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (by have := i₁.isLt; have := i₂.isLt; omega))
    (fun j hj ↦ let hj' := Finset.mem_Icc.mp hj
      ⟨⟨d_U - j, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩)
    (fun _ _ ↦ rfl)

end AppendixCRandomSlicing

section ConcreteWitness

/-- Concrete non-vacuity witness over `F = ZMod 2`, `E = GaloisField 2 3` (`k = 2, m = 3,
ℓ₁ = ℓ₂ = 1`): jointly inhabits `sk`, `L = 1`, valid row compression `U` of rank `3`, trace-dual
column compression `V` of rank `3`, systematic parity-check block `B`, full row rank `6` of
`systemMatrixGuessU`, exact kernel dimension `6`, `kerSystemGuessUE` satisfaction, and full
annihilation of `rowExpand sk.γ (U * M * V)` for all `M ∈ sk.code`. -/
theorem exists_guessU_traceDual_witness :
    ∃ (sk : EGMCSecret (ZMod 2) (GaloisField 2 3) 2 3 3 1 1)
      (L : GL (Fin 3) (ZMod 2))
      (U : Matrix (Fin 3) (Fin 4) (ZMod 2))
      (V : Matrix (Fin 4) (Fin 3) (ZMod 2))
      (B : Matrix (Fin (3 - 2)) (Fin 2) (GaloisField 2 3)),
      U = L.val * rowTrunc 3 1 (ZMod 2) * sk.P⁻¹.val ∧
      V = sk.Q⁻¹.val * colExtend 3 1 (traceDualColBlock sk) ∧
      IsValidRowComp (ZMod 2) (GaloisField 2 3) 2 3 3 1 1 sk.code U ∧
      U.rank = 3 ∧ V.rank = 3 ∧
      (systemMatrixGuessU (by omega : 2 ≤ 3)
        (rrcTransform sk.P sk.Q sk.B sk.R sk.R' sk.R'') U).rank = (3 * 2) * (3 - 2) ∧
      Module.finrank (GaloisField 2 3)
        (kerSystemGuessUE (E := GaloisField 2 3) (by omega : 2 ≤ 3)
          (rrcTransform sk.P sk.Q sk.B sk.R sk.R' sk.R'') U) = 3 + 1 * (1 + 2 * (3 - 2)) ∧
      vecMat ((3 - 2) * 2 + 1) (3 + 1)
        (Matrix.vecMulVec (hVecOfB B) (rowExpand sk.γ V)) ∈
          kerSystemGuessUE (E := GaloisField 2 3) (by omega : 2 ≤ 3)
            (rrcTransform sk.P sk.Q sk.B sk.R sk.R' sk.R'') U ∧
      ∀ M ∈ sk.code,
        parityCheckMatrixOfB (by omega : 2 ≤ 3) B *ᵥ rowExpand sk.γ (U * M * V) = 0 := by
  classical
  have hm : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 :=
    GaloisField.finrank (p := 2) (n := 3) (by decide)
  let γ := Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 3) hm
  let sk : EGMCSecret (ZMod 2) (GaloisField 2 3) 2 3 3 1 1 :=
    { γ := γ, g := γ, hg := γ.linearIndependent, B := gabidulinMatrixBasis γ γ,
      hB_li := linearIndependent_gabidulinMatrixBasis γ γ.linearIndependent (by omega),
      hB_span := span_gabidulinMatrixBasis γ γ.linearIndependent (by omega),
      P := 1, Q := 1, R := 0, R' := 0, R'' := 0 }
  let L : GL (Fin 3) (ZMod 2) := 1
  let U : Matrix (Fin 3) (Fin 4) (ZMod 2) := L.val * rowTrunc 3 1 (ZMod 2) * sk.P⁻¹.val
  let V : Matrix (Fin 4) (Fin 3) (ZMod 2) := sk.Q⁻¹.val * colExtend 3 1 (traceDualColBlock sk)
  have hvalid := isValidRowComp_of_gl_mul_rowTrunc_mul_inv sk L
  obtain ⟨hV_rk, hh'_li, hcode_eq⟩ :=
    traceDual_gabidulin_compressedCode sk (by omega : 1 ≤ 2) L
  have : FiniteDimensional (ZMod 2) (GaloisField 2 3) := Module.Finite.of_basis sk.γ
  obtain ⟨B, hB_ker, -⟩ :=
    exists_unique_systematic_parityCheckMatrix_gabidulinCode (by omega : 2 ≤ 3) hh'_li
  have hann : ∀ M ∈ sk.code,
      parityCheckMatrixOfB (by omega : 2 ≤ 3) B *ᵥ rowExpand sk.γ (U * M * V) = 0 := by
    intro M hM
    have hmem : rowExpand sk.γ (U * M * V) ∈
        (RankMetric.gabidulinCode (ZMod 2) (traceDualEvalVec sk L) 2).restrictScalars
          (ZMod 2) := by
      rw [← hcode_eq, Submodule.mem_map]
      exact ⟨U * M * V, (mem_compressedCode_iff).mpr ⟨M, hM, rfl⟩, rfl⟩
    rw [Submodule.restrictScalars_mem, ← hB_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      at hmem
    exact hmem
  let c := rrcTransform sk.P sk.Q sk.B sk.R sk.R' sk.R''
  have hker : vecMat ((3 - 2) * 2 + 1) (3 + 1)
      (Matrix.vecMulVec (hVecOfB B) (rowExpand sk.γ V)) ∈
        kerSystemGuessUE (E := GaloisField 2 3) (by omega : 2 ≤ 3) c U := by
    rw [mem_kerSystemGuessUE_iff, ← parityCheck_eq_systemMatrixGuessU_iff]
    exact fun i ↦ hann (c i) (by
      rw [EGMCSecret.code_def, rrcCode_def]; exact Submodule.subset_span ⟨i, rfl⟩)
  have hfull : (systemMatrixGuessU (by omega : 2 ≤ 3) c U).rank = (3 * 2) * (3 - 2) := by
    have hUc : ∀ (i : Fin (3 * 2)) (r j : Fin 3),
        (U * c i) r (Fin.castAdd 1 j) = sk.B i r j := by
      intro i r j
      have hci : c i = blockEmbed (sk.B i) (sk.R i) (sk.R' i) (sk.R'' i) := by
        simp [c, rrcTransform_apply, sk]
      have hU : U = rowTrunc 3 1 (ZMod 2) := by simp [U, L, sk]
      rw [hU, hci, Matrix.mul_apply, Fin.sum_univ_add]
      have hz : ∑ t : Fin 1, rowTrunc 3 1 (ZMod 2) r (Fin.natAdd 3 t) *
          blockEmbed (sk.B i) (sk.R i) (sk.R' i) (sk.R'' i)
            (Fin.natAdd 3 t) (Fin.castAdd 1 j) = 0 := by simp [rowTrunc_natAdd]
      rw [hz, add_zero, Finset.sum_eq_single r]
      · simp [rowTrunc_castAdd]
      · intro r' _ hr'; simp [rowTrunc_castAdd, hr'.symm]
      · intro hr; exact (hr (Finset.mem_univ r)).elim
    have hrow_li : LinearIndependent (ZMod 2)
        (systemMatrixGuessU (by omega : 2 ≤ 3) c U).row := by
      rw [Fintype.linearIndependent_iff]
      intro w hw eqIdx
      have hsum_col : ∀ (col : Fin (((3 - 2) * 2 + 1) * (3 + 1))) (r j : Fin 3),
          (∀ i : Fin (3 * 2),
            systemMatrixGuessU (by omega : 2 ≤ 3) c U (finProdFinEquiv (i, (0 : Fin (3 - 2))))
              col = sk.B i r j) →
          ∑ i : Fin (3 * 2), w (finProdFinEquiv (i, (0 : Fin (3 - 2)))) * sk.B i r j = 0 := by
        intro col r j hcol_eq
        have hcol := congrFun hw col
        simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul,
          Pi.zero_apply] at hcol
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type] at hcol
        refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hcol
        rw [Finset.sum_eq_single (0 : Fin (3 - 2))]
        · rw [hcol_eq i]
        · intro b _ hb; exact (hb (Fin.ext (by omega))).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hB_sum : ∑ i : Fin (3 * 2),
          w (finProdFinEquiv (i, (0 : Fin (3 - 2)))) • sk.B i = 0 := by
        ext r j
        rw [Matrix.sum_apply, Matrix.zero_apply]
        simp_rw [Matrix.smul_apply, smul_eq_mul]
        rcases show r = 0 ∨ r = 1 ∨ r = 2 by fin_cases r <;> simp with rfl | rfl | rfl
        · exact hsum_col (finProdFinEquiv (0, Fin.castAdd 1 j)) 0 j fun i ↦ by
            rw [systemMatrixGuessU_apply_zero]; exact hUc i 0 j
        · exact hsum_col
            (finProdFinEquiv (Fin.succ (finProdFinEquiv ((0 : Fin (3 - 2)), (0 : Fin 2))),
              Fin.castAdd 1 j)) 1 j fun i ↦ by
            simp only [systemMatrixGuessU_apply_succ, ↓reduceIte]; exact hUc i 1 j
        · exact hsum_col
            (finProdFinEquiv (Fin.succ (finProdFinEquiv ((0 : Fin (3 - 2)), (1 : Fin 2))),
              Fin.castAdd 1 j)) 2 j fun i ↦ by
            simp only [systemMatrixGuessU_apply_succ, ↓reduceIte]; exact hUc i 2 j
      have hli := Fintype.linearIndependent_iff.mp sk.hB_li _ hB_sum
      have heq_idx :
          eqIdx = finProdFinEquiv ((finProdFinEquiv.symm eqIdx).1, (0 : Fin (3 - 2))) := by
        have h0 : (finProdFinEquiv.symm eqIdx).2 = 0 := Fin.ext (by omega)
        rw [← h0, finProdFinEquiv.apply_symm_apply]
      rw [heq_idx]
      exact hli (finProdFinEquiv.symm eqIdx).1
    rw [hrow_li.rank_matrix, Fintype.card_fin]
  exact ⟨sk, L, U, V, B, rfl, rfl, hvalid, hvalid.1, hV_rk, hfull,
    finrank_kerSystemGuessUE_of_fullRowRank (GaloisField 2 3) (by omega : 2 ≤ 3) hfull,
    hker, hann⟩

end ConcreteWitness

end Papers.arxiv_2608_03328
